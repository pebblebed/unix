-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Tactics
import concurrency.adaptive_spec

/-!
# proc/mm_calls.lean

The memory calls' discipline on a space that several thread groups
share (PLAN.md, m6): one mm lock a space, held from a call's lookup
to the vm call that relies on it.

The emitted `space_unmap_run` and `space_protect` (vm/space.lean)
panic on an entry that reads zero, and the trusted `space_map_zero`
on one that does not: each takes its caller's word, from a lookup in
an earlier section of the space's lock, that the page is mapped or
is not. vm/space.lean proves those paths dead of a test in which one
CPU maps and unmaps a space's pages; in the kernel the callers are
proc/sys.c's calls, any number of threads at once, and what keeps a
lookup true until its call is the lock they hold across both. Until
m6 that lock was a thread group's, and clone with CLONE_VM and
without CLONE_THREAD puts two groups on one space. This module is
the callers as a program, proved with one lock and refuted with two.

The program (`client`). Every CPU, forever, picks a page `v` and one
of four things. A memory call (`mmCall`): under the mm lock, the
lookup (a section of the space's lock that loads the entry into `x`:
space_lookup, unmap_kind, the walks of sys_mprotect and mmap_own),
then by the call and by `x` either nothing or the vm call, a second
section of the space's lock that loads the entry again and panics or
stores: a map where the lookup read zero (`space_bad_map` if the
entry is not zero, else a store of a word that is not), an unmap
where it read a mapping (`space_bad_unmap` if the entry is zero,
else a store of zero), a protect likewise (`space_bad_protect`, else
a store of another word that is not zero). Or a fault, under the
space's lock alone and no mm lock, as the kernel's is (space_fault:
the first touch of an untouched page, the copy-on-write step): it
stores a word that is not zero over an entry that is not zero, and
leaves a zero entry alone. `pte[v]` is the entry of page `v`: zero,
or a word of any kind (untouched, mapped, kept), which is all the
panics ask. The locks are the adaptive lock's specification
(concurrency/adaptive_spec.lean, `absAcquire` and `absRelease`): the
space's is lock 1 of the model and the mm's lock 2.

`prog` is the program with one mm lock, the kernel since m6
(proc/mm.h: the lock is the mm's, and a space has one mm).
`progC` is `prog` with the lock's real bodies for its specification.
`progTwo` is the same text with the mm lock chosen by the CPU's
parity, a lock a group, the kernel before m6.

Proved, for any number of CPUs (`Inv`, `inv_step`):
* `one_lock_never_bad`: no reachable state of `prog` has a CPU at a
  panic.
* `lookup_stands`: from a call's lookup to its vm call's load the
  entry is zero exactly if the lookup read zero.
* `one_lock_never_bad_c`: the first again of `progC`, the program
  with the adaptive lock's real bodies inlined (465 instructions),
  carried from the specification by model/Refine.lean's
  `Reach_refines`.
* `two_locks_bad`: a state of `progTwo` on two CPUs with CPU 0 at
  `space_bad_protect` is reachable, by the run `sched`: CPU 0 maps
  page 0 and looks it up for a protect, CPU 1 under the other lock
  unmaps it, CPU 0's vm call reads zero. Checked by the kernel's
  evaluation of the 109 steps.

What this is and is not. A model of trusted C, bound to it by
reading (arch/x86_64/INVARIANTS.md, "proc/mm.c" and "proc/sys.c"):
that every memory call of proc/sys.c holds its mm's lock from its
first lookup to its last vm call, that the fork's walk holds it too,
and that no other code stores zero over an entry that is not, or the
reverse, in a space with a thread (exec and fork build theirs before
any thread has it) is read, not proved; the program is not emitted
and nothing of proc/sys.c is. The bookkeeping (the break, the mmap
area's next address, the reservations), which m6 moved to the mm
with the lock so that two groups do not hand out one address twice,
is not in the model: the lookup stands for it. Neither are the page
tables (vm/space_trim_sim.py has the trim and the fork's walk under
the one lock, on executions) or the TLB (vm/space.lean). The
semantics is sequential consistency (model/Sem.lean). For x86-TSO
the argument is model/DRF.lean's shape and is not made a theorem
here: every entry is stored inside a section of a lock whose release
is an exchange, which empties the releasing CPU's store buffer
before another CPU's section begins.
-/

set_option warningAsError true

namespace Proc.MmCalls
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

def SP : Expr := .sym "SPACE" 1
def MM : Expr := .sym "MM" 2
def NPAGES : Nat := 4
def pteOf (v : Expr) : Ref := Ref.at "pte" v

/-- A section of the space's lock that reads the entry and acts. -/
def section_ (acq rel : Stmt) (x : String) (body : Stmt) : Stmt :=
  .seq (.assign "l" SP)
  (.seq (.call "adaptive_acquire(l)" acq)
  (.seq (.load x (pteOf (.var "v")))
  (.seq body (.call "adaptive_release(l)" rel))))

def mapBody : Stmt :=
  .ite (.ne (.var "y") (.lit 0)) (.label "space_bad_map") (.store (pteOf (.var "v")) (.lit 1))
def unmapBody : Stmt :=
  .ite (.eq (.var "y") (.lit 0)) (.label "space_bad_unmap") (.store (pteOf (.var "v")) (.lit 0))
def protectBody : Stmt :=
  .ite (.eq (.var "y") (.lit 0)) (.label "space_bad_protect") (.store (pteOf (.var "v")) (.lit 2))
def faultBody : Stmt :=
  .ite (.ne (.var "y") (.lit 0)) (.store (pteOf (.var "v")) (.lit 3)) .skip

/-- A memory call: under the mm lock `mm`, the lookup and then the vm call. -/
def mmCall (acq rel : Stmt) (mm : Expr) : Stmt :=
  .seq (.assign "l" mm) (.seq (.call "adaptive_acquire(l)" acq)
  (.seq (section_ acq rel "x" .skip)
  (.seq (.ite (.eq (.var "op") (.lit 0))
          (.ite (.eq (.var "x") (.lit 0)) (section_ acq rel "y" mapBody) .skip)
          (.ite (.eq (.var "op") (.lit 1))
            (.ite (.ne (.var "x") (.lit 0)) (section_ acq rel "y" unmapBody) .skip)
            (.ite (.ne (.var "x") (.lit 0)) (section_ acq rel "y" protectBody) .skip)))
  (.seq (.assign "l" mm) (.call "adaptive_release(l)" rel)))))

def client (acq rel : Stmt) (mm : Expr) : Stmt :=
  .seq initCpu
    (.«while» .tt
      (.seq (.choose "op" (.lit 4))
      (.seq (.choose "v" (.lit NPAGES))
            (.ite (.ne (.var "op") (.lit 3)) (mmCall acq rel mm) (section_ acq rel "y" faultBody)))))

/-- One mm lock a space, the locks by their specification. -/
def prog : List Instr := compile (client absAcquire absRelease MM) 0
/-- A lock a group: the mm lock is 2 or 3 by the CPU's parity. -/
def progTwo : List Instr := compile (client absAcquire absRelease (.add (.lit 2) (.mod .cpu (.lit 2)))) 0
/-- One mm lock a space, the adaptive lock's real bodies inlined. -/
def progC : List Instr := compile (client acquire release MM) 0


set_option maxRecDepth 4000 in
theorem prog_eq : prog =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 99,   -- 2
      .choose "op" (.lit 4),   -- 3
      .choose "v" (.lit 4),   -- 4
      .br (.ne (.var "op") (.lit 3)) 84,   -- 5
      .assign "l" (.sym "MM" 2),   -- 6
      .assign "me" .cpu,   -- 7
      .load "self" (Ref.at "current" (.var "me")),   -- 8
      .br .tt 15,   -- 9
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 10
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 14,   -- 11
      .jmp 15,   -- 12
      .jmp 14,   -- 13
      .jmp 9,   -- 14
      .assign "l" (.sym "SPACE" 1),   -- 15
      .assign "me" .cpu,   -- 16
      .load "self" (Ref.at "current" (.var "me")),   -- 17
      .br .tt 24,   -- 18
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 19
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 23,   -- 20
      .jmp 24,   -- 21
      .jmp 23,   -- 22
      .jmp 18,   -- 23
      .load "x" (Ref.at "pte" (.var "v")),   -- 24
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 25
      .br (.eq (.var "op") (.lit 0)) 45,   -- 26
      .br (.eq (.var "x") (.lit 0)) 44,   -- 27
      .assign "l" (.sym "SPACE" 1),   -- 28
      .assign "me" .cpu,   -- 29
      .load "self" (Ref.at "current" (.var "me")),   -- 30
      .br .tt 37,   -- 31
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 32
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 36,   -- 33
      .jmp 37,   -- 34
      .jmp 36,   -- 35
      .jmp 31,   -- 36
      .load "y" (Ref.at "pte" (.var "v")),   -- 37
      .br (.ne (.var "y") (.lit 0)) 41,   -- 38
      .label "space_bad_map",   -- 39
      .jmp 42,   -- 40
      .store (Ref.at "pte" (.var "v")) (.lit 1),   -- 41
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 42
      .jmp 44,   -- 43
      .jmp 81,   -- 44
      .br (.eq (.var "op") (.lit 1)) 64,   -- 45
      .br (.ne (.var "x") (.lit 0)) 63,   -- 46
      .assign "l" (.sym "SPACE" 1),   -- 47
      .assign "me" .cpu,   -- 48
      .load "self" (Ref.at "current" (.var "me")),   -- 49
      .br .tt 56,   -- 50
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 51
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 55,   -- 52
      .jmp 56,   -- 53
      .jmp 55,   -- 54
      .jmp 50,   -- 55
      .load "y" (Ref.at "pte" (.var "v")),   -- 56
      .br (.eq (.var "y") (.lit 0)) 60,   -- 57
      .label "space_bad_unmap",   -- 58
      .jmp 61,   -- 59
      .store (Ref.at "pte" (.var "v")) (.lit 0),   -- 60
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 61
      .jmp 63,   -- 62
      .jmp 81,   -- 63
      .br (.ne (.var "x") (.lit 0)) 81,   -- 64
      .assign "l" (.sym "SPACE" 1),   -- 65
      .assign "me" .cpu,   -- 66
      .load "self" (Ref.at "current" (.var "me")),   -- 67
      .br .tt 74,   -- 68
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 69
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 73,   -- 70
      .jmp 74,   -- 71
      .jmp 73,   -- 72
      .jmp 68,   -- 73
      .load "y" (Ref.at "pte" (.var "v")),   -- 74
      .br (.eq (.var "y") (.lit 0)) 78,   -- 75
      .label "space_bad_protect",   -- 76
      .jmp 79,   -- 77
      .store (Ref.at "pte" (.var "v")) (.lit 2),   -- 78
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 79
      .jmp 81,   -- 80
      .assign "l" (.sym "MM" 2),   -- 81
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 82
      .jmp 98,   -- 83
      .assign "l" (.sym "SPACE" 1),   -- 84
      .assign "me" .cpu,   -- 85
      .load "self" (Ref.at "current" (.var "me")),   -- 86
      .br .tt 93,   -- 87
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 88
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 92,   -- 89
      .jmp 93,   -- 90
      .jmp 92,   -- 91
      .jmp 87,   -- 92
      .load "y" (Ref.at "pte" (.var "v")),   -- 93
      .br (.ne (.var "y") (.lit 0)) 97,   -- 94
      .store (Ref.at "pte" (.var "v")) (.lit 3),   -- 95
      .jmp 97,   -- 96
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 97
      .jmp 2   -- 98
    ] := by
  decide

variable {n m : Nat} {s : Sys n}

/-- The CPU's thread owns the mm lock. -/
def holdsMM (c : Cpu) : Prop :=
  (c.pc = 11 ∧ c.l "old" = 0) ∨ c.pc = 12 ∨ (15 ≤ c.pc ∧ c.pc ≤ 82)

/-- The CPU's thread owns the space's lock. -/
def holdsSP (c : Cpu) : Prop :=
  ((c.pc = 20 ∨ c.pc = 33 ∨ c.pc = 52 ∨ c.pc = 70 ∨ c.pc = 89) ∧ c.l "old" = 0) ∨
  c.pc = 21 ∨ c.pc = 34 ∨ c.pc = 53 ∨ c.pc = 71 ∨ c.pc = 90 ∨
  (24 ≤ c.pc ∧ c.pc ≤ 25) ∨ (37 ≤ c.pc ∧ c.pc ≤ 42) ∨ (56 ≤ c.pc ∧ c.pc ≤ 61) ∨
  (74 ≤ c.pc ∧ c.pc ≤ 79) ∨ (93 ≤ c.pc ∧ c.pc ≤ 97)

/-- The pcs at which `l` names the space's lock. -/
def inSP (p : Nat) : Prop :=
  (16 ≤ p ∧ p ≤ 25) ∨ (29 ≤ p ∧ p ≤ 42) ∨ (48 ≤ p ∧ p ≤ 61) ∨ (66 ≤ p ∧ p ≤ 79) ∨ (85 ≤ p ∧ p ≤ 97)

/-- From the lookup's load to the call's: the caller relies on `x`. -/
def relies (p : Nat) : Prop :=
  (25 ≤ p ∧ p ≤ 37) ∨ (45 ≤ p ∧ p ≤ 56) ∨ (64 ≤ p ∧ p ≤ 74)

structure CpuOK (g : Store) (c : Cpu) : Prop where
  cur  : 1 ≤ c.pc → g "current" c.id = c.id + 1
  me   : c.pc = 8 ∨ c.pc = 17 ∨ c.pc = 30 ∨ c.pc = 49 ∨ c.pc = 67 ∨ c.pc = 86 → c.l "me" = c.id
  self : (9 ≤ c.pc ∧ c.pc ≤ 83) ∨ 87 ≤ c.pc → c.l "self" = c.id + 1
  lmm  : (7 ≤ c.pc ∧ c.pc ≤ 14) ∨ c.pc = 82 → c.l "l" = 2
  lsp  : inSP c.pc → c.l "l" = 1
  hmm  : holdsMM c → g "owner" 2 = c.id + 1
  hsp  : holdsSP c → g "owner" 1 = c.id + 1
  xok  : relies c.pc → (c.l "x" = 0 ↔ g "pte" (c.l "v") = 0)
  xz   : 28 ≤ c.pc ∧ c.pc ≤ 37 → c.l "x" = 0
  xnz  : (47 ≤ c.pc ∧ c.pc ≤ 56) ∨ (65 ≤ c.pc ∧ c.pc ≤ 74) → c.l "x" ≠ 0
  ymap : c.pc = 38 ∨ c.pc = 41 → c.l "y" = 0
  ynz  : c.pc = 57 ∨ c.pc = 60 ∨ c.pc = 75 ∨ c.pc = 78 → c.l "y" ≠ 0
  yf   : c.pc = 94 → c.l "y" = g "pte" (c.l "v")
  y95  : c.pc = 95 → g "pte" (c.l "v") ≠ 0
  nobad : c.pc ≠ 39 ∧ c.pc ≠ 40 ∧ c.pc ≠ 58 ∧ c.pc ≠ 59 ∧ c.pc ≠ 76 ∧ c.pc ≠ 77

structure Inv (s : Sys n) : Prop where
  ids : ∀ c, (s.cpu c).id = c.val
  cpu : ∀ c, CpuOK s.g (s.cpu c)

theorem inv_init : Inv (init n) where
  ids := fun _ => rfl
  cpu := fun c => by constructor <;> simp [init, holdsMM, holdsSP, inSP, relies]

theorem CpuOK.frame {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (hcur : g' "current" c.id = g "current" c.id)
    (hmm : holdsMM c → g' "owner" 2 = g "owner" 2)
    (hsp : holdsSP c → g' "owner" 1 = g "owner" 1)
    (hz : relies c.pc ∨ c.pc = 95 → (g' "pte" (c.l "v") = 0 ↔ g "pte" (c.l "v") = 0))
    (hy : c.pc = 94 → g' "pte" (c.l "v") = g "pte" (c.l "v")) : CpuOK g' c where
  cur := fun hp => by rw [hcur]; exact h.cur hp
  me := h.me
  self := h.self
  lmm := h.lmm
  lsp := h.lsp
  hmm := fun hh => by rw [hmm hh]; exact h.hmm hh
  hsp := fun hh => by rw [hsp hh]; exact h.hsp hh
  xok := fun hh => by rw [hz (Or.inl hh)]; exact h.xok hh
  xz := h.xz
  xnz := h.xnz
  ymap := h.ymap
  ynz := h.ynz
  yf := fun hh => by rw [hy hh]; exact h.yf hh
  y95 := fun hh => by rw [Ne, hz (Or.inr hh)]; exact h.y95 hh
  nobad := h.nobad

theorem ids_upd' (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id) :
    ∀ c, (upd s.cpu k c' c).id = c.val := by
  intro c; by_cases hck : c = k
  · subst hck; simp [upd_same, hid, h.ids]
  · simp [upd_ne _ _ _ _ hck, h.ids]

theorem id_ne (h : Inv s) {c k : Fin n} (hck : c ≠ k) : (s.cpu c).id ≠ (s.cpu k).id := by
  rw [h.ids, h.ids]; exact fun e => hck (Fin.ext e)

/-- Two holders of the mm lock are one CPU. -/
theorem mutex_mm (h : Inv s) {c k : Fin n} (hc : holdsMM (s.cpu c)) (hk : holdsMM (s.cpu k)) : c = k := by
  have h1 := (h.cpu c).hmm hc
  have h2 := (h.cpu k).hmm hk
  rw [h2, h.ids, h.ids] at h1
  exact Fin.ext (by omega)

/-- Two holders of the space's lock are one CPU. -/
theorem mutex_sp (h : Inv s) {c k : Fin n} (hc : holdsSP (s.cpu c)) (hk : holdsSP (s.cpu k)) : c = k := by
  have h1 := (h.cpu c).hsp hc
  have h2 := (h.cpu k).hsp hk
  rw [h2, h.ids, h.ids] at h1
  exact Fin.ext (by omega)

set_option hygiene false in
/-- The mover's own clauses at a pc, by arithmetic. -/
macro "own_clauses " hp:ident : tactic =>
  `(tactic| (have ⟨kcur, kme, kself, klmm, klsp, khmm, khsp, kxok, kxz, kxnz, kymap, kynz, kyf, ky95, knobad⟩ := hk
             constructor <;>
               (try simp only [$hp:ident, holdsMM, holdsSP, inSP, relies, upd_apply, Store.set_def, String.reduceEq,
                          ↓reduceIte, ite_true, ite_false, true_and, and_true, false_and, and_false,
                          false_or, or_false, ne_eq, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, NPAGES]
                 at kcur kme kself klmm klsp khmm khsp kxok kxz kxnz kymap kynz kyf ky95 knobad ⊢) <;>
               (try intro hh) <;> (try simp_all) <;> (try omega)))

set_option hygiene false in
/-- A pc that stores to no shared word the invariant reads. -/
macro "plain " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [curOf, ownerOf, pteOf, stateOf, cNONE]
             refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
             by_cases hck : c = k
             · rw [hck]; simp only [upd_same]
               own_clauses $hp
             · simp only [upd_ne _ _ _ _ hck]
               exact (h.cpu c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
                 (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
                 (fun _ => by simp [Store.set_def])))

set_option hygiene false in
/-- pc 0: this CPU's `current` word. -/
macro "cur_case " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [curOf, ownerOf, pteOf, stateOf, cNONE]
             refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
             by_cases hck : c = k
             · rw [hck]; simp only [upd_same]
               constructor <;>
                 first
                   | (intro hh; simp [$hp:ident, holdsMM, holdsSP, inSP, relies, upd_apply, Store.set_def] at hh ⊢)
                   | simp [$hp:ident]
             · simp only [upd_ne _ _ _ _ hck]
               exact (h.cpu c).frame (by simp [Store.set_def, id_ne h hck]) (fun _ => by simp [Store.set_def])
                 (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
                 (fun _ => by simp [Store.set_def])))

set_option hygiene false in
/-- A lock's CAS; `$lk` is the clause that says which lock `l` names. -/
macro "cas_case " hp:ident lk:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [curOf, ownerOf, pteOf, stateOf, cNONE]
             have kself := hk.self (by omega)
             have kl := hk.$lk (by first | omega | (simp only [inSP]; omega))
             simp only [kl] at ⊢
             by_cases e : s.g "owner" ((s.cpu k).l "l") = 0
             all_goals (
               rw [kl] at e
               simp only [e, ite_true, ite_false]
               refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
               by_cases hck : c = k
               · rw [hck]; simp only [upd_same]
                 own_clauses $hp
               · simp only [upd_ne _ _ _ _ hck]
                 refine (h.cpu c).frame (by simp [Store.set_def]) (fun hh => ?_) (fun hh => ?_)
                   (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
                 · have hc := (h.cpu c).hmm hh
                   simp [Store.set_def] <;> omega
                 · have hc := (h.cpu c).hsp hh
                   simp [Store.set_def] <;> omega)))

set_option hygiene false in
/-- The release of the space's lock. -/
macro "rel_sp " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [curOf, ownerOf, pteOf, stateOf, cNONE]
             have kl := hk.lsp (by simp only [inSP]; omega)
             have ksp := hk.hsp (by simp only [holdsSP]; omega)
             simp only [kl] at ⊢
             refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
             by_cases hck : c = k
             · rw [hck]; simp only [upd_same]
               own_clauses $hp
             · simp only [upd_ne _ _ _ _ hck]
               have hne := id_ne h hck
               refine (h.cpu c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (fun hh => ?_)
                 (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
               have hc := (h.cpu c).hsp hh
               omega))

set_option hygiene false in
/-- The release of the mm lock. -/
macro "rel_mm " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [curOf, ownerOf, pteOf, stateOf, cNONE]
             have kl := hk.lmm (by omega)
             have kmm := hk.hmm (by simp only [holdsMM]; omega)
             simp only [kl] at ⊢
             refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
             by_cases hck : c = k
             · rw [hck]; simp only [upd_same]
               own_clauses $hp
             · simp only [upd_ne _ _ _ _ hck]
               have hne := id_ne h hck
               refine (h.cpu c).frame (by simp [Store.set_def]) (fun hh => ?_) (fun _ => by simp [Store.set_def])
                 (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
               have hc := (h.cpu c).hmm hh
               omega))

set_option hygiene false in
/-- A memory call's store of an entry: its CPU holds the mm lock and
the space's, so no other CPU relies on a lookup or is in a section. -/
macro "store_case " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [curOf, ownerOf, pteOf, stateOf, cNONE]
             have kmm : holdsMM (s.cpu k) := by simp only [holdsMM]; omega
             have ksp : holdsSP (s.cpu k) := by simp only [holdsSP]; omega
             refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
             by_cases hck : c = k
             · rw [hck]; simp only [upd_same]
               own_clauses $hp
             · simp only [upd_ne _ _ _ _ hck]
               refine (h.cpu c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
                 (fun _ => by simp [Store.set_def]) (fun hh => ?_) (fun hh => ?_)
               · rcases hh with hh | hh
                 · exact absurd (mutex_mm h (by simp only [holdsMM, relies] at hh ⊢; omega) kmm) hck
                 · exact absurd (mutex_sp h (by simp only [holdsSP]; omega) ksp) hck
               · exact absurd (mutex_sp h (by simp only [holdsSP]; omega) ksp) hck))

set_option hygiene false in
/-- A fault's store, under the space's lock alone: over an entry that
is not zero, a word that is not zero. -/
macro "fault_case " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [curOf, ownerOf, pteOf, stateOf, cNONE]
             have ksp : holdsSP (s.cpu k) := by simp only [holdsSP]; omega
             have knz := hk.y95 $hp
             refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
             by_cases hck : c = k
             · rw [hck]; simp only [upd_same]
               own_clauses $hp
             · simp only [upd_ne _ _ _ _ hck]
               refine (h.cpu c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
                 (fun _ => by simp [Store.set_def]) (fun _ => ?_) (fun hh => ?_)
               · by_cases hv : (s.cpu c).l "v" = (s.cpu k).l "v"
                 · simp [Store.set_def, hv, knz]
                 · simp [Store.set_def, hv]
               · exact absurd (mutex_sp h (by simp only [holdsSP]; omega) ksp) hck))

set_option maxHeartbeats 4000000 in
theorem inv_step_a (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 0 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 25) : Inv (step prog s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  pc_cases (s.cpu k).pc : 0 .. 25 with hp
  · omega
  · cur_case hp   -- 0
  · plain hp   -- 1
  · plain hp   -- 2
  · plain hp   -- 3
  · plain hp   -- 4
  · by_cases e : (s.cpu k).l "op" = 3 <;> plain hp   -- 5
  · plain hp   -- 6
  · plain hp   -- 7
  · plain hp   -- 8
  · plain hp   -- 9
  · cas_case hp lmm   -- 10
  · by_cases e : (s.cpu k).l "old" = 0 <;> plain hp   -- 11
  · plain hp   -- 12
  · plain hp   -- 13
  · plain hp   -- 14
  · plain hp   -- 15
  · plain hp   -- 16
  · plain hp   -- 17
  · plain hp   -- 18
  · cas_case hp lsp   -- 19
  · by_cases e : (s.cpu k).l "old" = 0 <;> plain hp   -- 20
  · plain hp   -- 21
  · plain hp   -- 22
  · plain hp   -- 23
  · plain hp   -- 24
  · omega

set_option maxHeartbeats 4000000 in
theorem inv_step_b (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 25 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 50) : Inv (step prog s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  pc_cases (s.cpu k).pc : 25 .. 50 with hp
  · omega
  · rel_sp hp   -- 25
  · by_cases e : (s.cpu k).l "op" = 0 <;> plain hp   -- 26
  · by_cases e : (s.cpu k).l "x" = 0 <;> plain hp   -- 27
  · plain hp   -- 28
  · plain hp   -- 29
  · plain hp   -- 30
  · plain hp   -- 31
  · cas_case hp lsp   -- 32
  · by_cases e : (s.cpu k).l "old" = 0 <;> plain hp   -- 33
  · plain hp   -- 34
  · plain hp   -- 35
  · plain hp   -- 36
  · plain hp   -- 37
  · plain hp   -- 38
  · plain hp   -- 39
  · plain hp   -- 40
  · store_case hp   -- 41
  · rel_sp hp   -- 42
  · plain hp   -- 43
  · plain hp   -- 44
  · by_cases e : (s.cpu k).l "op" = 1 <;> plain hp   -- 45
  · by_cases e : (s.cpu k).l "x" = 0 <;> plain hp   -- 46
  · plain hp   -- 47
  · plain hp   -- 48
  · plain hp   -- 49
  · omega

set_option maxHeartbeats 4000000 in
theorem inv_step_c (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 50 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 75) : Inv (step prog s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  pc_cases (s.cpu k).pc : 50 .. 75 with hp
  · omega
  · plain hp   -- 50
  · cas_case hp lsp   -- 51
  · by_cases e : (s.cpu k).l "old" = 0 <;> plain hp   -- 52
  · plain hp   -- 53
  · plain hp   -- 54
  · plain hp   -- 55
  · plain hp   -- 56
  · plain hp   -- 57
  · plain hp   -- 58
  · plain hp   -- 59
  · store_case hp   -- 60
  · rel_sp hp   -- 61
  · plain hp   -- 62
  · plain hp   -- 63
  · by_cases e : (s.cpu k).l "x" = 0 <;> plain hp   -- 64
  · plain hp   -- 65
  · plain hp   -- 66
  · plain hp   -- 67
  · plain hp   -- 68
  · cas_case hp lsp   -- 69
  · by_cases e : (s.cpu k).l "old" = 0 <;> plain hp   -- 70
  · plain hp   -- 71
  · plain hp   -- 72
  · plain hp   -- 73
  · plain hp   -- 74
  · omega

set_option maxHeartbeats 4000000 in
theorem inv_step_d (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 75 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 99) : Inv (step prog s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  pc_cases (s.cpu k).pc : 75 .. 99 with hp
  · omega
  · plain hp   -- 75
  · plain hp   -- 76
  · plain hp   -- 77
  · store_case hp   -- 78
  · rel_sp hp   -- 79
  · plain hp   -- 80
  · plain hp   -- 81
  · rel_mm hp   -- 82
  · plain hp   -- 83
  · plain hp   -- 84
  · plain hp   -- 85
  · plain hp   -- 86
  · plain hp   -- 87
  · cas_case hp lsp   -- 88
  · by_cases e : (s.cpu k).l "old" = 0 <;> plain hp   -- 89
  · plain hp   -- 90
  · plain hp   -- 91
  · plain hp   -- 92
  · plain hp   -- 93
  · by_cases e : (s.cpu k).l "y" = 0 <;> plain hp   -- 94
  · fault_case hp   -- 95
  · plain hp   -- 96
  · rel_sp hp   -- 97
  · plain hp   -- 98
  · omega

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  by_cases h99 : 99 ≤ (s.cpu k).pc
  · step_halted prog prog_eq h (s.cpu k).pc
  by_cases h25 : (s.cpu k).pc < 25
  · exact inv_step_a s k v h (by omega) h25
  by_cases h50 : (s.cpu k).pc < 50
  · exact inv_step_b s k v h (by omega) h50
  by_cases h75 : (s.cpu k).pc < 75
  · exact inv_step_c s k v h (by omega) h75
  · exact inv_step_d s k v h (by omega) (by omega)

theorem inv_reach {s : Sys n} (h : Reach prog (init n) s) : Inv s :=
  Reach.inv inv_init (fun s k v hs => inv_step s k v hs) h

/-- A CPU is at one of the three panics: `space_map_zero` found the
page mapped, `space_unmap_run` or `space_protect` found it not. -/
def atBad (c : Cpu) : Prop := c.pc = 39 ∨ c.pc = 58 ∨ c.pc = 76

/-- With one mm lock a space, no call of any CPU reaches a panic:
what a call looked up is what its vm call finds. -/
theorem one_lock_never_bad {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) : ¬ atBad (s.cpu c) := by
  have hb := ((inv_reach h).cpu c).nobad
  simp only [atBad]; omega

/-- Between a call's lookup and its vm call the entry is zero exactly
if the lookup read zero, on every CPU at once. -/
theorem lookup_stands {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) (hp : relies (s.cpu c).pc) :
    ((s.cpu c).l "x" = 0 ↔ s.g "pte" ((s.cpu c).l "v") = 0) :=
  ((inv_reach h).cpu c).xok hp

/-! ## The same of the program with the real lock -/

/-- The pc map: the calls' own instructions shift by the bodies'
sizes, the bodies go by their maps (adaptive_spec.lean). -/
def phiTable : List Nat :=
  let acqAt : List Nat := [7, 16, 29, 48, 66, 85]
  let relAt : List Nat := [25, 42, 61, 79, 82, 97]
  let rec go (fuel p : Nat) : List Nat :=
    match fuel with
    | 0 => []
    | fuel + 1 =>
      if p ≥ 99 then [99]
      else if acqAt.contains p then acquireMap.map (· + p) ++ go fuel (p + 8)
      else if relAt.contains p then releaseMap.map (· + p) ++ go fuel (p + 1)
      else p :: go fuel (p + 1)
  go 100 0

def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "owner" || w == "pte"
    keepL := fun x => x == "l" || x == "me" || x == "self" || x == "old" || x == "op" || x == "v" ||
                      x == "x" || x == "y"
    φ := fun p => phiTable.getD p 99 }

set_option maxRecDepth 100000 in
theorem respects_ok : respects rmap prog = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem sim_ok : simOK rmap progC prog = true := by decide +kernel

/-- A CPU of the program with the real lock is at one of the three
panics: concrete pcs 160, 240 and 319 are the labels. -/
def atBadC (c : Cpu) : Prop := c.pc = 160 ∨ c.pc = 240 ∨ c.pc = 319

theorem phi_bad {p : Nat} (h : p = 160 ∨ p = 240 ∨ p = 319) :
    rmap.φ p = 39 ∨ rmap.φ p = 58 ∨ rmap.φ p = 76 := by
  rcases h with e | e | e <;> subst e <;> decide

/-- With one mm lock a space, the adaptive lock's real bodies
inlined, no call of any CPU reaches a panic: proved against the
lock's specification and carried over by refinement. -/
theorem one_lock_never_bad_c {s : Sys n} (h : Reach progC (init n) s) (c : Fin n) : ¬ atBadC (s.cpu c) := by
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok rfl h
  intro hb
  have hpc := refines_pc rmap he c
  have := phi_bad hb
  rw [hpc] at this
  exact one_lock_never_bad hr c this

/-- info: 'Proc.MmCalls.one_lock_never_bad_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one_lock_never_bad_c

/-! ## Two mm locks on one space: the kernel before m6 -/

/-- A run: the CPUs and the environment's values, first step first. -/
def run (p : List Instr) (s : Sys m) : List (Fin m × Nat) → Sys m
  | [] => s
  | (i, v) :: rest => run p (step p s i v) rest

theorem reach_run {p : List Instr} {s0 s : Sys m} (h : Reach p s0 s) (l : List (Fin m × Nat)) :
    Reach p s0 (run p s l) := by
  induction l generalizing s with
  | nil => exact h
  | cons a rest ih => exact ih (Reach.next a.1 a.2 h)

/-- CPU 0, of one group, maps page 0 and then looks it up for a
protect; CPU 1, of the other group and under the other lock, unmaps
it; CPU 0's vm call finds it gone. -/
def sched : List (Fin 2 × Nat) :=
  (List.replicate 41 ((0 : Fin 2), 0)) ++
  [(0, 0), (0, 2)] ++ List.replicate 21 ((0 : Fin 2), 0) ++
  List.replicate 3 ((1 : Fin 2), 0) ++ [(1, 1)] ++ List.replicate 32 ((1 : Fin 2), 0) ++
  List.replicate 9 ((0 : Fin 2), 0)

set_option maxRecDepth 100000 in
theorem sched_bad : ((run progTwo (init 2) sched).cpu 0).pc = 76 := by decide +kernel

/-- With a lock a group, two groups on one space reach the panic. -/
theorem two_locks_bad : ∃ s : Sys 2, Reach progTwo (init 2) s ∧ atBad (s.cpu 0) :=
  ⟨_, reach_run Reach.refl sched, Or.inr (Or.inr sched_bad)⟩

/-- info: 'Proc.MmCalls.one_lock_never_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one_lock_never_bad
/-- info: 'Proc.MmCalls.two_locks_bad' depends on axioms: [propext] -/
#guard_msgs in #print axioms two_locks_bad

end Proc.MmCalls
