-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import model.Tactics
import concurrency.adaptive_spec
import vm.tlb

/-!
# vm/kva.lean

Map and unmap on the kernel virtual area (PLAN.md, item 9, the first
emitted vm code), as vm/kva.c: `kva_map(va, f)` writes the leaf entry
of page `va` to name frame `f`; `kva_unmap(va)` clears it and runs the
shootdown protocol of vm/tlb.lean, then returns the frame, which is by
then in no TLB and no table (`unmap_clean` below). Both run under the
adaptive lock `kva_lock`, through its specification
(concurrency/adaptive_spec.lean), as memory_management/page_alloc/
frame.lean uses it.

The words. `pte[e]` is the leaf entry `e` names (`pte_t *` in the C,
`e[0]`): 0, or the frame it maps. `opframe` is the frame of the one
in-flight unmap of the kernel half, `kva_op.frame`, FRAME_NONE when
there is none: this is tlb.lean's `detached` status made concrete, as
PLAN.md asks: a frame is reachable when some entry names it, detached
when `opframe` names it and no entry does, free otherwise (`absStatus`).
`kcpus` is `kernel_cpus` (vm/space.h), read once by the unmap as its
snapshot of the set.

The trusted primitives this module calls, each named by the call's
text and modelled by the statement inside the call (arch/x86_64/
INVARIANTS.md, "vm/kva_prims.h"): `e = mmu_kpte(va)` returns the leaf
entry of `va`, making the tables above it, and the model names the
entry by its page (`e = va`); `word = kva_word(f)` and `f = kva_frame(x)`
are the encoding of a present entry and its inverse, and the model
identifies the word with the frame; `tlb_unmap_fence()` is the
HAL's fence (`.fence` to the proofs); `xcall(XCALL_TLB_FLUSH, va,
members)` flushes `va` on every CPU of the snapshot and returns when
each has acknowledged (concurrency/INVARIANTS.md, "Cross-call"), a
`prim` to the program and the `ack` steps of every CPU to the TLB
machine.

Two proofs. First, in the style of frame.lean, over the program with
the lock's specification inlined: a page is mapped by the CPU that
holds its frame and by no other, the bad paths are dead, and at most
one unmap is in flight (`Inv`, `inv_step`). Second, the link to the
TLB machine, which is what the module is for: `abs` reads a program
state and any TLB contents as a state of vm/tlb.lean (the kernel root,
the kernel virtual area's table, the frames as pages), and every
instruction of the program is a stutter or a run of the machine's
steps (`sim`): the entry store is `map`, the clear is `unmap`, the
set's load is `snapshot`, the cross-call is every CPU's `ack`, the
clearing of `opframe` is `done`. tlb.lean's invariant therefore holds
of every state the kernel and the hardware together can reach
(`CReach`, `creach_inv`; `CReachC`, `creachC_inv` for the program with
the real lock, which is the one the C has), the program is never
asked for a step the machine forbids (`creachC_sim`), and
`unmap_clean_c` reads off `free_uncached` and `free_unreferenced`:
the frame `kva_unmap` returns is in no CPU's TLB and in no table.

The test program: each CPU owns one page of the area and one frame,
both numbered cpu + 1, and maps and unmaps at random; `held` is the
ghost record of the frame while it is unmapped. Pages are disjoint
between CPUs because a page of the area has one owner (vm/INVARIANTS.md,
"Kernel virtual area"); what the CPUs share is the lock and the
in-flight record.

Assumptions. The frame is unmapped at most at the one page the owner
mapped it at, hence the test's one page per CPU. Memory ordering: the
entry store and `opframe` are plain stores under the lock (the DRF
theorem is owed, PLAN.md "Memory model"); the one ordering the
protocol itself needs, the clear before the set's load, is the fence,
which the proofs see and model/TSO.lean would supply. The TLB machine
is sequentially consistent. The C compiler. No wrap.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Kva
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec
open Classical

variable {n : Nat} {s : Sys n}

/-- No frame: the null pointer. -/
def fNONE : Expr := .sym "FRAME_NONE" 0
/-- The area's lock, lock 1 of the model. -/
def lockSym : Expr := .sym "&kva_lock" 1

def pteOf (e : Expr) : Ref := Ref.at "pte" e
def opRef : Ref := Ref.scalar "opframe"
def kcpusRef : Ref := Ref.scalar "kcpus"

def acquireCall (acq : Stmt) : Stmt := .call "adaptive_acquire(l)" acq
def releaseCall (rel : Stmt) : Stmt := .call "adaptive_release(l)" rel

/-- `kva_map(va, f)`: the entry of an unmapped page comes to name `f`.
No flush: a CPU holds no pair for an entry that was empty
(vm/INVARIANTS.md; tlb.lean `map`). -/
def map (acq rel : Stmt) : Stmt :=
  .seq (.assign "l" lockSym)
  (.seq (acquireCall acq)
  (.seq (.call "e = mmu_kpte(va)" (.assign "e" (.var "va")))
  (.seq (.load "x" (pteOf (.var "e")))
  (.seq (.ite (.ne (.var "x") (.lit 0))
          (.prim "kva_bad_map")
          (.seq (.call "word = kva_word(f)" (.assign "word" (.var "f")))
                (.store (pteOf (.var "e")) (.var "word"))))
        (releaseCall rel)))))

/-- `kva_unmap(va)`: the protocol. Record the frame as detached, clear
the entry, fence, read the kernel set, flush every member by
cross-call, mark the frame free; return it. -/
def unmap (acq rel : Stmt) : Stmt :=
  .seq (.assign "l" lockSym)
  (.seq (acquireCall acq)
  (.seq (.call "e = mmu_kpte(va)" (.assign "e" (.var "va")))
  (.seq (.load "x" (pteOf (.var "e")))
  (.seq (.ite (.eq (.var "x") (.lit 0))
          (.seq (.prim "kva_bad_unmap") (.assign "f" fNONE))
          (.seq (.call "f = kva_frame(x)" (.assign "f" (.var "x")))
          (.seq (.store opRef (.var "f"))
          (.seq (.store (pteOf (.var "e")) (.lit 0))
          (.seq (.call "tlb_unmap_fence()" .fence)
          (.seq (.load "members" kcpusRef)
          (.seq (.prim "kva_flush")
                (.store opRef fNONE))))))))
        (releaseCall rel)))))

/-- What every CPU in the proof runs, forever: its page and its frame
are both cpu + 1; it maps the frame it holds, or unmaps its page. -/
def test (acq rel : Stmt) : Stmt :=
  .seq initCpu
  (.seq (.ghost (.assign "held" (.add .cpu (.lit 1))))
  (.seq (.assign "va" (.add .cpu (.lit 1)))
  (.«while» .tt
    (.seq (.choose "op" (.lit 2))
    (.ite (.eq (.var "op") (.lit 0))
      (.ite (.ne (.var "held") (.lit 0))
        (.seq (.assign "f" (.var "held"))
        (.seq (.call "kva_map(va, f)" (map acq rel))
              (.ghost (.assign "held" (.lit 0)))))
        .skip)
      (.ite (.eq (.var "held") (.lit 0))
        (.seq (.call "f = kva_unmap(va)" (unmap acq rel))
              (.ghost (.assign "held" (.var "f"))))
        .skip))))))

/-- The program as the C has it, the real lock inlined. -/
def progC : List Instr := compile (test acquire release) 0
/-- The program the proof is over, the lock's specification inlined. -/
def progA : List Instr := compile (test absAcquire absRelease) 0

theorem progA_eq : progA =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .assign "held" (.add .cpu (.lit 1)),   -- 2
      .assign "va" (.add .cpu (.lit 1)),   -- 3
      .br .tt 56,   -- 4
      .choose "op" (.lit 2),   -- 5
      .br (.eq (.var "op") (.lit 0)) 29,   -- 6
      .br (.ne (.var "held") (.lit 0)) 28,   -- 7
      .assign "f" (.var "held"),   -- 8
      .assign "l" (.sym "&kva_lock" 1),   -- 9
      .assign "me" .cpu,   -- 10
      .load "self" (Ref.at "current" (.var "me")),   -- 11
      .br .tt 18,   -- 12
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 13
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 17,   -- 14
      .jmp 18,   -- 15
      .jmp 17,   -- 16
      .jmp 12,   -- 17
      .assign "e" (.var "va"),   -- 18
      .load "x" (Ref.at "pte" (.var "e")),   -- 19
      .br (.ne (.var "x") (.lit 0)) 23,   -- 20
      .prim "kva_bad_map",   -- 21
      .jmp 25,   -- 22
      .assign "word" (.var "f"),   -- 23
      .store (Ref.at "pte" (.var "e")) (.var "word"),   -- 24
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 25
      .assign "held" (.lit 0),   -- 26
      .jmp 28,   -- 27
      .jmp 55,   -- 28
      .br (.eq (.var "held") (.lit 0)) 55,   -- 29
      .assign "l" (.sym "&kva_lock" 1),   -- 30
      .assign "me" .cpu,   -- 31
      .load "self" (Ref.at "current" (.var "me")),   -- 32
      .br .tt 39,   -- 33
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 34
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 38,   -- 35
      .jmp 39,   -- 36
      .jmp 38,   -- 37
      .jmp 33,   -- 38
      .assign "e" (.var "va"),   -- 39
      .load "x" (Ref.at "pte" (.var "e")),   -- 40
      .br (.eq (.var "x") (.lit 0)) 45,   -- 41
      .prim "kva_bad_unmap",   -- 42
      .assign "f" (.sym "FRAME_NONE" 0),   -- 43
      .jmp 52,   -- 44
      .assign "f" (.var "x"),   -- 45
      .store (Ref.scalar "opframe") (.var "f"),   -- 46
      .store (Ref.at "pte" (.var "e")) (.lit 0),   -- 47
      .fence,   -- 48
      .load "members" (Ref.scalar "kcpus"),   -- 49
      .prim "kva_flush",   -- 50
      .store (Ref.scalar "opframe") (.sym "FRAME_NONE" 0),   -- 51
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 52
      .assign "held" (.var "f"),   -- 53
      .jmp 55,   -- 54
      .jmp 4   -- 55
    ] := by
  decide

/-! ## Roles by pc -/

/-- This CPU's thread owns the area's lock: from a successful CAS to
the release, in the map path and in the unmap path. -/
def holdsL (c : Cpu) : Prop :=
  (c.pc = 14 ∧ c.l "old" = 0) ∨ c.pc = 15 ∨ (18 ≤ c.pc ∧ c.pc ≤ 25) ∨
  (c.pc = 35 ∧ c.l "old" = 0) ∨ c.pc = 36 ∨ (39 ≤ c.pc ∧ c.pc ≤ 52)

/-- An unmap is in flight on this CPU: from the clear of the entry to
the clearing of the in-flight record. tlb.lean: `ops .kern ≠ none`. -/
def inOp (c : Cpu) : Prop := 47 ≤ c.pc ∧ c.pc ≤ 51

/-! ## The invariant -/

structure CpuOK (g : Store) (c : Cpu) : Prop where
  pcMax : c.pc ≤ 56
  dead : c.pc ≠ 16 ∧ c.pc ≠ 21 ∧ c.pc ≠ 22 ∧ c.pc ≠ 37 ∧ c.pc ≠ 42 ∧ c.pc ≠ 43 ∧ c.pc ≠ 44
  cur : 1 ≤ c.pc → g "current" c.id = c.id + 1
  me : ((11 ≤ c.pc ∧ c.pc ≤ 27) ∨ (32 ≤ c.pc ∧ c.pc ≤ 54)) → c.l "me" = c.id
  self : ((12 ≤ c.pc ∧ c.pc ≤ 27) ∨ (33 ≤ c.pc ∧ c.pc ≤ 54)) → c.l "self" = c.id + 1
  lOne : ((10 ≤ c.pc ∧ c.pc ≤ 27) ∨ (31 ≤ c.pc ∧ c.pc ≤ 54)) → c.l "l" = 1
  holds : holdsL c → g "owner" 1 = c.id + 1
  va : 4 ≤ c.pc → c.l "va" = c.id + 1
  heldInit : c.pc ≤ 2 → c.l "held" = 0
  heldVal : c.l "held" = 0 ∨ c.l "held" = c.id + 1
  eVa : ((19 ≤ c.pc ∧ c.pc ≤ 27) ∨ (40 ≤ c.pc ∧ c.pc ≤ 54)) → c.l "e" = c.id + 1
  mapHeld : (8 ≤ c.pc ∧ c.pc ≤ 26) → c.l "held" = c.id + 1
  mapF : (9 ≤ c.pc ∧ c.pc ≤ 26) → c.l "f" = c.id + 1
  xMap : c.pc = 20 → c.l "x" = g "pte" (c.id + 1)
  wF : c.pc = 24 → c.l "word" = c.id + 1
  mapped : (25 ≤ c.pc ∧ c.pc ≤ 26) → g "pte" (c.id + 1) = c.id + 1
  unHeld0 : (30 ≤ c.pc ∧ c.pc ≤ 53) → c.l "held" = 0
  xUn : (41 ≤ c.pc ∧ c.pc ≤ 45) → c.l "x" = g "pte" (c.id + 1)
  fUn : (46 ≤ c.pc ∧ c.pc ≤ 54) → c.l "f" = c.id + 1
  cleared : (48 ≤ c.pc ∧ c.pc ≤ 53) → g "pte" (c.id + 1) = 0
  opMine : inOp c → g "opframe" 0 = c.id + 1
  pteUnborn : c.pc ≤ 2 → g "pte" (c.id + 1) = 0
  /-- The frame is held or mapped, except in the two windows between
  the entry write and the ghost's update. -/
  own : 3 ≤ c.pc → ¬ (25 ≤ c.pc ∧ c.pc ≤ 26) → ¬ (48 ≤ c.pc ∧ c.pc ≤ 53) →
    (c.l "held" = 0 → g "pte" (c.id + 1) = c.id + 1) ∧ (c.l "held" ≠ 0 → g "pte" (c.id + 1) = 0)

structure Inv (s : Sys n) : Prop where
  ids : ∀ c, (s.cpu c).id = c.val
  cpu : ∀ c, CpuOK s.g (s.cpu c)
  /-- An entry that names a frame is some CPU's page. -/
  pteCpu : ∀ v, s.g "pte" v ≠ 0 → ∃ c : Fin n, v = c.val + 1
  /-- No unmap in flight: no frame is detached. -/
  opNone : (∀ c, ¬ inOp (s.cpu c)) → s.g "opframe" 0 = 0

theorem inv_init : Inv (init n) where
  ids := fun _ => rfl
  cpu := fun c => by constructor <;> simp [init, holdsL, inOp]
  pteCpu := fun v hv => absurd rfl hv
  opNone := fun _ => rfl

theorem Inv.id_ne (h : Inv s) {c k : Fin n} (hck : c ≠ k) : (s.cpu c).id ≠ (s.cpu k).id := by
  rw [h.ids, h.ids]; exact fun e => hck (Fin.ext e)

theorem Inv.thread_eq (h : Inv s) {c c' : Fin n} (e : (s.cpu c).id + 1 = (s.cpu c').id + 1) : c = c' := by
  rw [h.ids, h.ids] at e; exact Fin.ext (by omega)

/-- Two holders of the lock are one CPU. -/
theorem Inv.mutex (h : Inv s) (c c' : Fin n) (hc : holdsL (s.cpu c)) (hc' : holdsL (s.cpu c')) : c = c' := by
  have h1 := (h.cpu c).holds hc
  have h2 := (h.cpu c').holds hc'
  exact h.thread_eq (h1.symm.trans h2)

theorem Inv.not_holding (h : Inv s) {k c : Fin n} (hck : c ≠ k) (hk : holdsL (s.cpu k)) : ¬ holdsL (s.cpu c) :=
  fun hc => hck (h.mutex c k hc hk)

/-- An in-flight unmap is inside the lock's section. -/
theorem inOp_holds {c : Cpu} (h : inOp c) : holdsL c := by unfold inOp holdsL at *; omega

theorem ids_upd' (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id) :
    ∀ c, (upd s.cpu k c' c).id = c.val := by
  intro c; by_cases hck : c = k
  · subst hck; simp [upd_same, hid, h.ids]
  · simp [upd_ne _ _ _ _ hck, h.ids]

/-- The words the invariant reads. -/
def relevant (w : String) : Prop :=
  w = "current" ∨ w = "owner" ∨ w = "pte" ∨ w = "opframe"

/-- CpuOK survives a change of globals that leaves this CPU's `current`
word, the lock word while it holds, its own entry, and the in-flight
record while its unmap is in flight alone. -/
theorem CpuOK.frame {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (hcur : g' "current" c.id = g "current" c.id)
    (hown : holdsL c → g' "owner" 1 = g "owner" 1)
    (hpte : g' "pte" (c.id + 1) = g "pte" (c.id + 1))
    (hop : inOp c → g' "opframe" 0 = g "opframe" 0) : CpuOK g' c where
  pcMax := h.pcMax
  dead := h.dead
  cur := fun hp => by rw [hcur]; exact h.cur hp
  me := h.me
  self := h.self
  lOne := h.lOne
  holds := fun hh => by rw [hown hh]; exact h.holds hh
  va := h.va
  heldInit := h.heldInit
  heldVal := h.heldVal
  eVa := h.eVa
  mapHeld := h.mapHeld
  mapF := h.mapF
  xMap := fun hp => by rw [hpte]; exact h.xMap hp
  wF := h.wF
  mapped := fun hp => by rw [hpte]; exact h.mapped hp
  unHeld0 := h.unHeld0
  xUn := fun hp => by rw [hpte]; exact h.xUn hp
  fUn := h.fUn
  cleared := fun hp => by rw [hpte]; exact h.cleared hp
  opMine := fun hp => by rw [hop hp]; exact h.opMine hp
  pteUnborn := fun hp => by rw [hpte]; exact h.pteUnborn hp
  own := fun h1 h2 h3 => by rw [hpte]; exact h.own h1 h2 h3

/-- A step that changes none of the relevant words but this CPU's
`current` and, for no other holder, the lock word. -/
theorem Inv.local (k : Fin n) (c' : Cpu) (g' : Store) (h : Inv s)
    (hid : c'.id = (s.cpu k).id)
    (hg : ∀ w i, relevant w → ¬ (w = "current" ∧ i = (s.cpu k).id) → w ≠ "owner" → g' w i = s.g w i)
    (hown : ∀ c, c ≠ k → holdsL (s.cpu c) → g' "owner" 1 = s.g "owner" 1)
    (hok : CpuOK g' c')
    (hop : inOp c' ↔ inOp (s.cpu k)) :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  refine ⟨ids_upd' h k c' hid, fun c => ?_, fun v hv => ?_, fun hno => ?_⟩
  · by_cases hck : c = k
    · subst hck; simpa [upd_same] using hok
    · simp only [upd_ne _ _ _ _ hck]
      have hne := h.id_ne hck
      exact (h.cpu c).frame (hg _ _ (by simp [relevant]) (fun e => hne e.2) (by simp)) (hown c hck)
        (hg _ _ (by simp [relevant]) (by simp) (by simp)) (fun _ => hg _ _ (by simp [relevant]) (by simp) (by simp))
  · exact h.pteCpu v (by rw [← hg "pte" v (by simp [relevant]) (by simp) (by simp)]; exact hv)
  · show g' "opframe" 0 = 0
    rw [hg "opframe" 0 (by simp [relevant]) (by simp) (by simp)]
    refine h.opNone fun c => ?_
    by_cases hck : c = k
    · subst hck; have := hno c; simp only [upd_same] at this; exact fun hc => this (hop.2 hc)
    · have := hno c; simp only [upd_ne _ _ _ _ hck] at this; exact this

/-! ## Closers -/

set_option hygiene false in
/-- `k`'s CpuOK at a plain pc: the ranges by arithmetic, the rest from
its old clauses and the instruction. -/
macro "kv_ok " hp:ident : tactic =>
  `(tactic| (have ⟨kpcMax, kdead, kcur, kme, kself, klOne, kholds, kva, kheldInit, kheldVal, keVa, kmapHeld,
                   kmapF, kxMap, kwF, kmapped, kunHeld0, kxUn, kfUn, kcleared, kopMine, kpteUnborn, kown⟩ := hk
             constructor <;> (try intro hh) <;> (try intro hh2) <;> (try intro hh3) <;>
               simp only [$hp:ident, holdsL, inOp, upd_apply, Store.set_def, String.reduceEq, ↓reduceIte,
                          ite_true, ite_false, true_and, and_true, false_and, and_false, false_or, or_false,
                          Nat.add_eq, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff, ne_eq,
                          true_implies, false_implies, imp_self, forall_const, not_true_eq_false,
                          not_false_eq_true] at * <;> omega))

set_option hygiene false in
/-- The obligations of `Inv.local` at a pc that writes no relevant
word; `k`'s CpuOK by `kv_ok`. -/
macro "kv_close " hp:ident : tactic =>
  `(tactic| (refine Inv.local k _ _ h rfl ?hg ?hown ?hok ?hop
             case hg => intro w i hw _ _; first | rfl | (rcases hw with rfl|rfl|rfl|rfl <;> simp [Store.set_def])
             case hown => intro c _ _; first | rfl | simp [Store.set_def]
             case hop => simp [inOp, $hp:ident, upd_apply] <;> omega
             case hok => kv_ok $hp))

set_option hygiene false in
macro "kv_local " hp:ident : tactic =>
  `(tactic| (step_simp $hp progA_eq with [pteOf, opRef, kcpusRef, curOf, ownerOf, stateOf]
             kv_close $hp))

set_option hygiene false in
macro "kv_branch " hp:ident hc:ident : tactic =>
  `(tactic| (step_simp $hp progA_eq with [pteOf, opRef, kcpusRef, curOf, ownerOf, stateOf]
             simp only [$hc:ident, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
                        Nat.add_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
                        Bool.and_eq_true, and_true, and_false, true_and, false_and, Bool.or_eq_true]
             kv_close $hp))

/-! ## The special steps -/

/-- pc 0: this CPU's `current` word. -/
theorem Inv.cur0 (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 0) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  step_simp hp progA_eq with [pteOf, opRef, kcpusRef, curOf, ownerOf, stateOf]
  refine Inv.local k _ _ h rfl ?_ (fun _ _ _ => by simp [Store.set_def]) ?_ (by simp [inOp, hp])
  · intro w i hw hne _
    rcases hw with rfl|rfl|rfl|rfl
    · simp only [Store.set_def, true_and]
      by_cases e : i = (s.cpu k).id
      · exact absurd ⟨rfl, e⟩ hne
      · simp [e]
    all_goals simp [Store.set_def]
  · kv_ok hp

/-- The CAS on the lock word, at pc 13 and pc 34: if the lock was free
this CPU is the holder, and nobody else was holding it. -/
theorem Inv.cas (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 13 ∨ (s.cpu k).pc = 34) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hl1 := hk.lOne (by omega)
  have hself := hk.self (by omega)
  have hnone : ∀ c, c ≠ k → holdsL (s.cpu c) → s.g "owner" 1 ≠ 0 := fun c _ hc => by
    have := (h.cpu c).holds hc; omega
  rcases hp with hp | hp
  all_goals
    step_simp hp progA_eq with [pteOf, opRef, kcpusRef, curOf, ownerOf, stateOf]
    simp only [hl1]
    by_cases e : s.g "owner" 1 = 0
    · simp only [e, ite_true]
      refine Inv.local k _ _ h rfl (fun w i _ _ ho => by simp [Store.set_def, ho])
        (fun c hck hc => absurd e (hnone c hck hc)) ?_ (by simp [inOp, hp])
      kv_ok hp
    · simp only [e, ite_false]
      refine Inv.local k _ _ h rfl (fun w i _ _ _ => rfl) (fun _ _ _ => rfl) ?_ (by simp [inOp, hp])
      kv_ok hp

/-- The release, at pc 25 and pc 52: nobody else holds the lock. -/
theorem Inv.release (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 25 ∨ (s.cpu k).pc = 52) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hl1 := hk.lOne (by omega)
  have hhold : holdsL (s.cpu k) := by unfold holdsL; omega
  rcases hp with hp | hp
  all_goals
    step_simp hp progA_eq with [pteOf, opRef, kcpusRef, curOf, ownerOf, stateOf]
    simp only [hl1]
    refine Inv.local k _ _ h rfl (fun w i _ _ ho => by simp [Store.set_def, ho])
      (fun c hck hc => absurd hc (h.not_holding hck hhold)) ?_ (by simp [inOp, hp])
    kv_ok hp

/-- pc 11 and pc 32: `self` is this CPU's thread, read through `me`. -/
theorem Inv.loadSelf (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 11 ∨ (s.cpu k).pc = 32) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hme := hk.me (by omega)
  rcases hp with hp | hp
  all_goals
    step_simp hp progA_eq with [pteOf, opRef, kcpusRef, curOf, ownerOf, stateOf]
    simp only [hme]
    kv_close hp

/-- pc 19 and pc 40: the entry is read through `e`, this CPU's page. -/
theorem Inv.loadX (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 19 ∨ (s.cpu k).pc = 40) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have he := hk.eVa (by omega)
  rcases hp with hp | hp
  all_goals
    step_simp hp progA_eq with [pteOf, opRef, kcpusRef, curOf, ownerOf, stateOf]
    simp only [he]
    kv_close hp

/-- pc 24: the entry of this CPU's page comes to name its frame. -/
theorem Inv.storeMap (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 24) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have he := hk.eVa (by omega)
  have hw := hk.wF hp
  step_simp hp progA_eq with [pteOf, opRef, kcpusRef, curOf, ownerOf, stateOf]
  simp only [he, hw]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_, fun hno => ?_⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]; kv_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      have hne := h.id_ne hck
      exact (h.cpu c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (by simp [Store.set_def]; omega) (fun _ => by simp [Store.set_def])
  · simp only [Store.set_def] at hv
    by_cases e : v = (s.cpu k).id + 1
    · exact ⟨k, by rw [e, hidk]⟩
    · simp [e] at hv; exact h.pteCpu v hv
  · simp only [Store.set_def, String.reduceEq, false_and, ite_false]
    refine h.opNone fun c => ?_
    by_cases hck : c = k
    · subst hck; simp [inOp, hp]
    · have := hno c; simp only [upd_ne _ _ _ _ hck] at this; exact this

/-- pc 47: the clear. -/
theorem Inv.storeClear (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 47) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have he := hk.eVa (by omega)
  step_simp hp progA_eq with [pteOf, opRef, kcpusRef, curOf, ownerOf, stateOf]
  simp only [he]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_, fun hno => ?_⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]; kv_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      have hne := h.id_ne hck
      exact (h.cpu c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (by simp [Store.set_def]; omega) (fun _ => by simp [Store.set_def])
  · simp only [Store.set_def] at hv
    by_cases e : v = (s.cpu k).id + 1
    · simp [e] at hv
    · simp [e] at hv; exact h.pteCpu v hv
  · exfalso; have := hno k; simp [inOp, hp] at this

/-- pc 46: the frame is recorded as detached. No other unmap is in
flight: this CPU holds the lock. -/
theorem Inv.opSet (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 46) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hf := hk.fUn (by omega)
  have hhold : holdsL (s.cpu k) := by unfold holdsL; omega
  step_simp hp progA_eq with [pteOf, opRef, kcpusRef, curOf, ownerOf, stateOf]
  simp only [hf]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_, fun hno => ?_⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]; kv_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      exact (h.cpu c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (by simp [Store.set_def]) (fun hc => absurd (inOp_holds hc) (h.not_holding hck hhold))
  · simp only [Store.set_def, String.reduceEq, false_and, ite_false] at hv; exact h.pteCpu v hv
  · exfalso; have := hno k; simp [inOp, hp] at this

/-- pc 51: the frame is free again; this was the one unmap in flight. -/
theorem Inv.opClear (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 51) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hhold : holdsL (s.cpu k) := by unfold holdsL; omega
  step_simp hp progA_eq with [pteOf, opRef, kcpusRef, curOf, ownerOf, stateOf]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_, fun _ => ?_⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]; kv_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      exact (h.cpu c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (by simp [Store.set_def]) (fun hc => absurd (inOp_holds hc) (h.not_holding hck hhold))
  · simp only [Store.set_def, String.reduceEq, false_and, ite_false] at hv; exact h.pteCpu v hv
  · simp [Store.set_def]

/-! ## The step theorem -/

set_option maxHeartbeats 1000000 in
theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  by_cases h56 : 56 ≤ (s.cpu k).pc
  · step_halted progA progA_eq h (s.cpu k).pc
  pc_cases (s.cpu k).pc : 56 with hp
  · exact Inv.cur0 k v h hp   -- pc 0
  · kv_local hp   -- pc 1
  · kv_local hp   -- pc 2
  · kv_local hp   -- pc 3
  · kv_local hp   -- pc 4
  · kv_local hp   -- pc 5
  · by_cases hc : (s.cpu k).l "op" = 0   -- pc 6
    · kv_branch hp hc
    · kv_branch hp hc
  · by_cases hc : (s.cpu k).l "held" = 0   -- pc 7
    · kv_branch hp hc
    · kv_branch hp hc
  · kv_local hp   -- pc 8
  · kv_local hp   -- pc 9
  · kv_local hp   -- pc 10
  · exact Inv.loadSelf k v h (Or.inl hp)   -- pc 11
  · kv_local hp   -- pc 12
  · exact Inv.cas k v h (Or.inl hp)   -- pc 13
  · by_cases hc : (s.cpu k).l "old" = 0   -- pc 14
    · kv_branch hp hc
    · kv_branch hp hc
  · kv_local hp   -- pc 15
  · exact absurd hp hk.dead.1   -- pc 16
  · kv_local hp   -- pc 17
  · kv_local hp   -- pc 18
  · exact Inv.loadX k v h (Or.inl hp)   -- pc 19
  · by_cases hc : (s.cpu k).l "x" = 0   -- pc 20
    · kv_branch hp hc
    · kv_branch hp hc
  · exact absurd hp hk.dead.2.1   -- pc 21
  · exact absurd hp hk.dead.2.2.1   -- pc 22
  · kv_local hp   -- pc 23
  · exact Inv.storeMap k v h hp   -- pc 24
  · exact Inv.release k v h (Or.inl hp)   -- pc 25
  · kv_local hp   -- pc 26
  · kv_local hp   -- pc 27
  · kv_local hp   -- pc 28
  · by_cases hc : (s.cpu k).l "held" = 0   -- pc 29
    · kv_branch hp hc
    · kv_branch hp hc
  · kv_local hp   -- pc 30
  · kv_local hp   -- pc 31
  · exact Inv.loadSelf k v h (Or.inr hp)   -- pc 32
  · kv_local hp   -- pc 33
  · exact Inv.cas k v h (Or.inr hp)   -- pc 34
  · by_cases hc : (s.cpu k).l "old" = 0   -- pc 35
    · kv_branch hp hc
    · kv_branch hp hc
  · kv_local hp   -- pc 36
  · exact absurd hp hk.dead.2.2.2.1   -- pc 37
  · kv_local hp   -- pc 38
  · kv_local hp   -- pc 39
  · exact Inv.loadX k v h (Or.inr hp)   -- pc 40
  · by_cases hc : (s.cpu k).l "x" = 0   -- pc 41
    · kv_branch hp hc
    · kv_branch hp hc
  · exact absurd hp hk.dead.2.2.2.2.1   -- pc 42
  · exact absurd hp hk.dead.2.2.2.2.2.1   -- pc 43
  · exact absurd hp hk.dead.2.2.2.2.2.2   -- pc 44
  · kv_local hp   -- pc 45
  · exact Inv.opSet k v h hp   -- pc 46
  · exact Inv.storeClear k v h hp   -- pc 47
  · kv_local hp   -- pc 48
  · kv_local hp   -- pc 49
  · kv_local hp   -- pc 50
  · exact Inv.opClear k v h hp   -- pc 51
  · exact Inv.release k v h (Or.inr hp)   -- pc 52
  · kv_local hp   -- pc 53
  · kv_local hp   -- pc 54
  · kv_local hp   -- pc 55
  · omega

theorem inv_reach {s : Sys n} (h : Model.Reach progA (init n) s) : Inv s :=
  Model.Reach.inv inv_init (fun s k v hs => inv_step s k v hs) h

/-! ## Consequences of the invariant used below -/

/-- An entry names its own page's frame or nothing. -/
theorem Inv.pte_diag (h : Inv s) (v : Nat) : s.g "pte" v = 0 ∨ s.g "pte" v = v := by
  by_cases hv : s.g "pte" v = 0
  · exact Or.inl hv
  · obtain ⟨c, rfl⟩ := h.pteCpu v hv
    have hc := h.cpu c
    have hid := h.ids c
    rw [← hid] at hv ⊢
    right
    by_cases hp2 : (s.cpu c).pc ≤ 2
    · exact absurd (hc.pteUnborn hp2) hv
    · by_cases hm : 25 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 26
      · exact hc.mapped hm
      · by_cases hcl : 48 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 53
        · exact absurd (hc.cleared hcl) hv
        · rcases hc.heldVal with h0 | h1
          · exact (hc.own (by omega) hm hcl).1 h0
          · exact absurd ((hc.own (by omega) hm hcl).2 (by omega)) hv

/-- A frame is mapped at its own page only. -/
theorem Inv.pte_unique (h : Inv s) (v f : Nat) (hv : s.g "pte" v = f) (hf : f ≠ 0) : v = f := by
  rcases h.pte_diag v with h0 | h1
  · rw [h0] at hv; exact absurd hv.symm hf
  · rw [h1] at hv; exact hv

/-- The in-flight record names the frame of the CPU in the window, or nothing. -/
theorem Inv.op_cases (h : Inv s) :
    s.g "opframe" 0 = 0 ∨ ∃ c : Fin n, inOp (s.cpu c) ∧ s.g "opframe" 0 = (s.cpu c).id + 1 := by
  by_cases hno : ∀ c, ¬ inOp (s.cpu c)
  · exact Or.inl (h.opNone hno)
  · right
    have : ∃ c, inOp (s.cpu c) := Classical.byContradiction fun hne => hno fun c hc => hne ⟨c, hc⟩
    obtain ⟨c, hc⟩ := this
    exact ⟨c, hc, (h.cpu c).opMine hc⟩

/-- At most one CPU is in the window. -/
theorem Inv.op_unique (h : Inv s) {c c' : Fin n} (hc : inOp (s.cpu c)) (hc' : inOp (s.cpu c')) : c = c' :=
  h.mutex c c' (inOp_holds hc) (inOp_holds hc')

/-! ## The link to the TLB machine

A program state, read as a state of vm/tlb.lean. The pages are the
kernel root, the kernel virtual area's table (standing for the whole
of the area's paging structures, which the HAL makes and never frees),
the user root that the machine insists on and that nothing here uses,
and the frames. The split is 1 and the area is top-level index 1, so
page `va` of the area is the path `[1, va]`: a kernel path. -/

inductive KPage where
  | kroot
  | ktab
  | uroot
  | frame (f : Nat)

/-! No `DecidableEq` for `KPage`: tlb.lean decides equality of pages
classically, and the `if`s this file states must carry the same
instance to be the machine's. -/

/-- The tables: the root names the area's table at index 1; the table's
entry `v` names the frame `pte[v]` when there is one. -/
def memOf (s : Sys n) : KPage → Nat → Option KPage
  | .kroot, i => if i = 1 then some .ktab else none
  | .ktab, i => if s.g "pte" i = 0 then none else some (.frame (s.g "pte" i))
  | _, _ => none

/-- `pte[v] = f` for some entry: `f` is reachable. -/
def mappedIn (s : Sys n) (f : Nat) : Prop := f ≠ 0 ∧ ∃ v, s.g "pte" v = f

/-- The status: reachable when some entry names the frame, detached
when the in-flight record does and no entry, free otherwise. -/
noncomputable def statusOf (s : Sys n) : KPage → Status Unit
  | .frame f => if mappedIn s f then .reachable
                else if s.g "opframe" 0 = f ∧ f ≠ 0 then .detached .kern else .free
  | _ => .reachable

/-- The phase of the in-flight operation, from the pc of the CPU in
the window: 1 between the clear and the snapshot, 2 at the cross-call
(the set is read), 3 after it (every CPU has acknowledged), 0 outside. -/
def winOf (c : Cpu) : Nat :=
  if 48 ≤ c.pc ∧ c.pc ≤ 49 then 1 else if c.pc = 50 then 2 else if c.pc = 51 then 3 else 0

/-- The operation is in flight on this CPU: from the clear to the
done, one pc later than `inOp`, which starts at the record's store. -/
def inWin (c : Cpu) : Prop := 48 ≤ c.pc ∧ c.pc ≤ 51

theorem inWin_inOp {c : Cpu} (h : inWin c) : inOp c := by unfold inWin inOp at *; omega

/-- In flight iff the phase is nonzero. -/
theorem winOf_pos {c : Cpu} : inWin c ↔ winOf c ≠ 0 := by
  unfold inWin winOf
  constructor
  · intro h; (repeat' split) <;> omega
  · intro h; (repeat' split at h) <;> omega

/-- The kernel owner's operation agrees with the program. -/
def OpsOK (s : Sys n) (o : Option (Op (Fin n))) : Prop :=
  (o = none ∧ ∀ c, winOf (s.cpu c) = 0) ∨
  (∃ c, winOf (s.cpu c) = 1 ∧ o = some { path := [1, (s.cpu c).id + 1], phase := .written }) ∨
  (∃ c r, winOf (s.cpu c) = 2 ∧ (∀ c', r c') ∧ o = some { path := [1, (s.cpu c).id + 1], phase := .flushing r }) ∨
  (∃ c r, winOf (s.cpu c) = 3 ∧ (∀ c', ¬ r c') ∧ o = some { path := [1, (s.cpu c).id + 1], phase := .flushing r })

/-- `st` is the program state `s` with some TLB contents. -/
structure Abs (s : Sys n) (st : St KPage Unit (Fin n)) : Prop where
  split : st.split = 1
  root : ∀ S, st.root S = .uroot
  kroot : st.kroot = .kroot
  mem : st.mem = memOf s
  cr3 : ∀ c, st.cr3 c = ()
  joined : ∀ c, st.joined c = none
  cpuset : ∀ S c, st.cpuset S c
  status : st.status = statusOf s
  opsUser : ∀ S, st.ops (.user S) = none
  opsKern : OpsOK s (st.ops .kern)

/-- The TLB machine's state for `s` with TLB contents `t`, no
operation in flight. -/
noncomputable def absOf (s : Sys n) (t : Fin n → Path → KPage → Prop) : St KPage Unit (Fin n) :=
  { split := 1, root := fun _ => .uroot, kroot := .kroot, mem := memOf s, cr3 := fun _ => (),
    joined := fun _ => none, tlb := t, cpuset := fun _ _ => True, status := statusOf s,
    ops := fun _ => none }

theorem absOf_abs (hno : ∀ c, winOf (s.cpu c) = 0) (t : Fin n → Path → KPage → Prop) : Abs s (absOf s t) where
  split := rfl
  root := fun _ => rfl
  kroot := rfl
  mem := rfl
  cr3 := fun _ => rfl
  joined := fun _ => rfl
  cpuset := fun _ _ => trivial
  status := rfl
  opsUser := fun _ => rfl
  opsKern := Or.inl ⟨rfl, hno⟩

/-- The machine's invariant holds of the initial program state with an
empty TLB: the one table entry is the root's, every frame is free. -/
theorem abs_init_inv : VM.Inv (absOf (init n) (fun _ _ _ => False)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c p x h; exact absurd h id
  · intro c; trivial
  · intro c S' h; cases h
  · intro S; rfl
  · rfl
  · intro P i x hP hx
    cases P with
    | kroot => simp only [absOf, memOf] at hx; split at hx <;> cases hx; rfl
    | ktab => simp [absOf, memOf, init] at hx
    | uroot => simp [absOf, memOf] at hx
    | frame f => simp [absOf, memOf] at hx
  · intro P i x o hP hx
    cases P with
    | frame f =>
      have h1 : ¬ mappedIn (init n) f := fun ⟨a, _, b⟩ => a b.symm
      have h2 : ¬ ((init n).g "opframe" 0 = f ∧ f ≠ 0) := fun ⟨a, b⟩ => b a.symm
      simp only [absOf, statusOf, h1, h2, ite_false] at hP
      cases hP
    | _ => simp [absOf, statusOf] at hP
  · intro P i x o hx ho
    cases x with
    | frame f =>
      have h1 : ¬ mappedIn (init n) f := fun ⟨a, _, b⟩ => a b.symm
      have h2 : ¬ ((init n).g "opframe" 0 = f ∧ f ≠ 0) := fun ⟨a, b⟩ => b a.symm
      simp only [absOf, statusOf, h1, h2, ite_false] at ho
      cases ho
    | _ => simp [absOf, statusOf] at ho
  · intro x hx P i hP
    cases P with
    | kroot => simp only [absOf, memOf] at hP; split at hP <;> cases hP; simp [absOf, statusOf] at hx
    | _ => simp [absOf, memOf, init] at hP
  · intro x hx i
    cases x with
    | kroot => simp [absOf, statusOf] at hx
    | ktab => simp [absOf, statusOf] at hx
    | uroot => simp [absOf, statusOf] at hx
    | frame f => rfl
  · intro P i P' i' x hP hP'
    cases P <;> cases P' <;> simp [absOf, memOf, init] at hP hP' <;> simp [hP, hP']
  · intro S P i hP; cases P <;> simp [absOf, memOf, init] at hP
  · intro P i hP; cases P <;> simp [absOf, memOf, init] at hP
  · intro S S' _; rfl
  · intro S; simp [absOf]
  · intro op h; simp [absOf] at h
  · intro S op h; simp [absOf] at h

/-! ### Stutters -/

/-- The machine's state is unchanged by a program step that leaves the
entries, the record, and every CPU's window alone. -/
theorem Abs.stutter {s s' : Sys n} {st : St KPage Unit (Fin n)} (hA : Abs s st)
    (hpte : ∀ v, s'.g "pte" v = s.g "pte" v) (hop : s'.g "opframe" 0 = s.g "opframe" 0)
    (hwin : ∀ c, winOf (s'.cpu c) = winOf (s.cpu c)) (hid : ∀ c, (s'.cpu c).id = (s.cpu c).id) :
    Abs s' st := by
  have hmem : memOf s' = memOf s := by
    funext pg i; cases pg <;> simp [memOf, hpte]
  have hmapped : ∀ f, mappedIn s' f ↔ mappedIn s f := fun f => by simp [mappedIn, hpte]
  have hstatus : statusOf s' = statusOf s := by
    funext pg; cases pg with
    | frame f =>
      by_cases hmm : mappedIn s f
      · simp only [statusOf, hmm, (hmapped f).2 hmm, ite_true]
      · simp only [statusOf, hmm, mt (hmapped f).1 hmm, ite_false, hop]
    | _ => rfl
  refine ⟨hA.split, hA.root, hA.kroot, hA.mem.trans hmem.symm, hA.cr3, hA.joined, hA.cpuset,
          hA.status.trans hstatus.symm, hA.opsUser, ?_⟩
  rcases hA.opsKern with ⟨h1, h2⟩ | ⟨c, h1, h2⟩ | ⟨c, r, h1, h2, h3⟩ | ⟨c, r, h1, h2, h3⟩
  · exact Or.inl ⟨h1, fun c => (hwin c).trans (h2 c)⟩
  · exact Or.inr (Or.inl ⟨c, (hwin c).trans h1, by rw [h2, hid]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c, r, (hwin c).trans h1, h2, by rw [h3, hid]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨c, r, (hwin c).trans h1, h2, by rw [h3, hid]⟩))

/-- `k`'s window after a plain step: the same, when the pc moves
within a window or outside every window. -/
theorem winOf_same {c c' : Cpu}
    (h : (c'.pc = c.pc + 1 ∧ c.pc ≠ 47 ∧ c.pc ≠ 49 ∧ c.pc ≠ 50 ∧ c.pc ≠ 51) ∨ c'.pc = c.pc ∨
         (¬ (48 ≤ c'.pc ∧ c'.pc ≤ 51) ∧ ¬ (48 ≤ c.pc ∧ c.pc ≤ 51))) :
    winOf c' = winOf c := by
  unfold winOf
  rcases h with ⟨e, a, b, d, f⟩ | e | ⟨a, b⟩
  · rw [e]; (repeat' split) <;> omega
  · rw [e]
  · (repeat' split) <;> omega

/-- An `if` in function position, applied. -/
theorem kv_ite_app {α β : Type} {P : Prop} [Decidable P] (f g : α → β) (a : α) :
    (if P then f else g) a = if P then f a else g a := by split <;> rfl

set_option hygiene false in
/-- Close a stutter goal after `step_simp`: the post-state's entries,
record and windows are the old ones. -/
macro "kv_stutter " hpc:ident : tactic =>
  `(tactic| (refine hA.stutter (fun v => by first | (simp only [kv_ite_app]; simp [Store.set_def]) | simp [Store.set_def])
                               (by first | (simp only [kv_ite_app]; simp [Store.set_def]) | simp [Store.set_def])
               (fun c => ?_) (fun c => ?_)
             · by_cases hck : c = k
               · subst hck; simp only [upd_same]
                 (try split) <;> (apply winOf_same; (try simp only [$hpc:ident, true_and]) <;> omega)
               · simp [upd_ne _ _ _ _ hck]
             · by_cases hck : c = k
               · subst hck; simp
               · simp [upd_ne _ _ _ _ hck]))

/-- A step by `k` from a pc that is none of the protocol's five (the
entry write at 24, the clear at 47, the snapshot at 49, the cross-call
at 50, the done at 51) nor the record's store at 46 is a stutter of
the machine. -/
theorem stutter_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Unit (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc ≠ 24 ∧ (s.cpu k).pc ≠ 46 ∧ (s.cpu k).pc ≠ 47 ∧ (s.cpu k).pc ≠ 49 ∧
          (s.cpu k).pc ≠ 50 ∧ (s.cpu k).pc ≠ 51) :
    Abs (step progA s k v) st := by
  have hk := h.cpu k
  by_cases h56 : 56 ≤ (s.cpu k).pc
  · have hnone : progA[(s.cpu k).pc]? = none := by
      rw [progA_eq]; apply List.getElem?_eq_none; simp; omega
    simp only [step, hnone]; exact hA
  -- the two CAS pcs: the lock word's write is to an irrelevant word either way
  by_cases hcas : (s.cpu k).pc = 13 ∨ (s.cpu k).pc = 34
  · rcases hcas with hpc | hpc
    all_goals
      step_simp hpc progA_eq with [pteOf, opRef, kcpusRef, curOf, ownerOf, stateOf]
      by_cases e : s.g "owner" ((s.cpu k).l "l") = 0
      · simp only [e, eq_self_iff_true, ite_true]
        kv_stutter hpc
      · simp only [e, ite_false]
        kv_stutter hpc
  pc_cases (s.cpu k).pc : 56 with hpc
  all_goals first
    | omega
    | (step_simp hpc progA_eq with [pteOf, opRef, kcpusRef, curOf, ownerOf, stateOf]
       kv_stutter hpc)

/-! ### The protocol's steps -/

/-- `OpsOK` depends on the windows and ids alone. -/
theorem OpsOK.same {s s' : Sys n} {o : Option (Op (Fin n))} (h : OpsOK s o)
    (hwin : ∀ c, winOf (s'.cpu c) = winOf (s.cpu c)) (hid : ∀ c, (s'.cpu c).id = (s.cpu c).id) : OpsOK s' o := by
  rcases h with ⟨h1, h2⟩ | ⟨c, h1, h2⟩ | ⟨c, r, h1, h2, h3⟩ | ⟨c, r, h1, h2, h3⟩
  · exact Or.inl ⟨h1, fun c => (hwin c).trans (h2 c)⟩
  · exact Or.inr (Or.inl ⟨c, (hwin c).trans h1, by rw [h2, hid]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c, r, (hwin c).trans h1, h2, by rw [h3, hid]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨c, r, (hwin c).trans h1, h2, by rw [h3, hid]⟩))

/-- While `k` holds the lock outside the window, the record is empty. -/
theorem Inv.op_zero_holding (h : Inv s) (k : Fin n) (hk : holdsL (s.cpu k)) (hnk : ¬ inOp (s.cpu k)) :
    s.g "opframe" 0 = 0 := by
  rcases h.op_cases with h0 | ⟨c, hc, _⟩
  · exact h0
  · exact absurd hc (by rw [h.mutex c k (inOp_holds hc) hk]; exact hnk)

/-- While `k` holds the lock, nobody else is in a window. -/
theorem Inv.win_zero_other (h : Inv s) (k : Fin n) (hk : holdsL (s.cpu k)) (c : Fin n) (hck : c ≠ k) :
    winOf (s.cpu c) = 0 := by
  have : ¬ inOp (s.cpu c) := fun hc => hck (h.mutex c k (inOp_holds hc) hk)
  exact Classical.byContradiction fun hne => this (inWin_inOp (winOf_pos.2 hne))

/-- Not mapped when its own entry is empty. -/
theorem Inv.not_mapped (h : Inv s) (f : Nat) (hf : s.g "pte" f = 0) : ¬ mappedIn s f := by
  rintro ⟨hf0, v, hv⟩
  have := h.pte_unique v f hv hf0
  subst this; rw [hf] at hv; exact hf0 hv.symm

/-- The walk to the area's table, and the owner of a path below it. -/
theorem parent_ktab {st : St KPage Unit (Fin n)} (hA : Abs s st) (j : Nat) :
    st.parent () [1] j = some .ktab := by
  simp [St.parent, hd, St.base, hA.split, hA.kroot, hA.mem, walkFrom, memOf]

theorem ownerOf_kern {st : St KPage Unit (Fin n)} (hA : Abs s st) (j : Nat) :
    st.ownerOf () [1, j] = .kern := by
  simp [St.ownerOf, hA.split]

/-- A frame's subtree is itself. -/
theorem inSub_frame (m : KPage → Nat → Option KPage) (hm : ∀ f i, m (.frame f) i = none) (f : Nat) (y : KPage) :
    inSub m (.frame f) y ↔ y = .frame f := by
  constructor
  · rintro ⟨r, hr⟩
    cases r with
    | nil => simp [walkFrom] at hr; exact hr.symm
    | cons i r' => simp [walkFrom, hm] at hr
  · rintro rfl; exact ⟨[], rfl⟩

/-- The kernel owner's operation is `k`'s when `k` is in a window. -/
theorem OpsOK.of_win (h : Inv s) {o : Option (Op (Fin n))} (ho : OpsOK s o) (k : Fin n) (hk : inWin (s.cpu k)) :
    (winOf (s.cpu k) = 1 ∧ o = some { path := [1, (s.cpu k).id + 1], phase := .written }) ∨
    (∃ r, winOf (s.cpu k) = 2 ∧ (∀ c', r c') ∧ o = some { path := [1, (s.cpu k).id + 1], phase := .flushing r }) ∨
    (∃ r, winOf (s.cpu k) = 3 ∧ (∀ c', ¬ r c') ∧ o = some { path := [1, (s.cpu k).id + 1], phase := .flushing r }) := by
  have hkw : winOf (s.cpu k) ≠ 0 := winOf_pos.1 hk
  rcases ho with ⟨-, h2⟩ | ⟨c, h1, h2⟩ | ⟨c, r, h1, h2, h3⟩ | ⟨c, r, h1, h2, h3⟩
  · exact absurd (h2 k) hkw
  all_goals
    have hc : inWin (s.cpu c) := winOf_pos.2 (by omega)
    have := h.op_unique (inWin_inOp hc) (inWin_inOp hk)
    subst this
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inl ⟨r, h1, h2, h3⟩)
  · exact Or.inr (Or.inr ⟨r, h1, h2, h3⟩)

/-! The tables and statuses after each write, stated on any `s'` whose
words are the old ones but for the write, so that the step lemmas
apply them to the post-state the semantics produces. -/

theorem mappedIn_set {s s' : Sys n} (a w : Nat) (hg : ∀ v, s'.g "pte" v = if v = a then w else s.g "pte" v)
    (f : Nat) : mappedIn s' f ↔ f ≠ 0 ∧ (f = w ∨ ∃ v, v ≠ a ∧ s.g "pte" v = f) := by
  constructor
  · rintro ⟨hf, v, hv⟩
    rw [hg] at hv
    refine ⟨hf, ?_⟩
    by_cases hva : v = a
    · left; simp only [hva, ite_true] at hv; exact hv.symm
    · right; simp only [hva, ite_false] at hv; exact ⟨v, hva, hv⟩
  · rintro ⟨hf, hw | ⟨v, hva, hv⟩⟩
    · exact ⟨hf, a, by rw [hg]; simp [hw]⟩
    · exact ⟨hf, v, by rw [hg]; simp [hva, hv]⟩

theorem mappedIn_same {s s' : Sys n} (hg : ∀ v, s'.g "pte" v = s.g "pte" v) (f : Nat) :
    mappedIn s' f ↔ mappedIn s f := by simp [mappedIn, hg]

theorem memOf_same {s s' : Sys n} (hg : ∀ v, s'.g "pte" v = s.g "pte" v) : memOf s' = memOf s := by
  funext pg i; cases pg <;> simp [memOf, hg]

theorem statusOf_same {s s' : Sys n} (hg : ∀ v, s'.g "pte" v = s.g "pte" v)
    (hop : s'.g "opframe" 0 = s.g "opframe" 0) : statusOf s' = statusOf s := by
  funext pg; cases pg with
  | frame f =>
    by_cases hmm : mappedIn s f
    · simp only [statusOf, hmm, (mappedIn_same hg f).2 hmm, ite_true]
    · simp only [statusOf, hmm, mt (mappedIn_same hg f).1 hmm, ite_false, hop]
  | kroot => rfl
  | uroot => rfl
  | ktab => rfl

/-- After `map`: entry `a` names frame `a`. -/
theorem memOf_map {s s' : Sys n} (a : Nat) (ha : a ≠ 0) (hg : ∀ v, s'.g "pte" v = if v = a then a else s.g "pte" v) :
    memOf s' = fun pg i => if pg = .ktab ∧ i = a then some (.frame a) else memOf s pg i := by
  funext pg i
  cases pg with
  | ktab =>
    simp only [memOf, hg]
    by_cases hi : i = a
    · subst hi; simp [ha]
    · simp [hi]
  | kroot => simp [memOf]
  | uroot => simp [memOf]
  | frame f => simp [memOf]

theorem statusOf_map {s s' : Sys n} (a : Nat) (ha : a ≠ 0) (hpte : s.g "pte" a = 0)
    (hg : ∀ v, s'.g "pte" v = if v = a then a else s.g "pte" v) (hop : s'.g "opframe" 0 = s.g "opframe" 0)
    (y : KPage) : statusOf s' y = if y = .frame a then .reachable else statusOf s y := by
  cases y with
  | frame f =>
    by_cases hf : f = a
    · subst hf
      have hm : mappedIn s' f := (mappedIn_set f f hg f).2 ⟨ha, Or.inl rfl⟩
      simp [statusOf, hm]
    · have hm : mappedIn s' f ↔ mappedIn s f := by
        rw [mappedIn_set a a hg f]
        constructor
        · rintro ⟨hf0, hfa | ⟨v, _, hv⟩⟩
          · exact absurd hfa hf
          · exact ⟨hf0, v, hv⟩
        · rintro ⟨hf0, v, hv⟩
          refine ⟨hf0, Or.inr ⟨v, ?_, hv⟩⟩
          rintro rfl; rw [hpte] at hv; exact hf0 hv.symm
      simp only [KPage.frame.injEq, hf, ite_false, statusOf, hop]
      by_cases hmm : mappedIn s f
      · simp only [hmm, hm.2 hmm, ite_true]
      · simp only [hmm, mt hm.1 hmm, ite_false]
  | kroot => simp [statusOf]
  | uroot => simp [statusOf]
  | ktab => simp [statusOf]

/-- After the clear: entry `a` is empty. -/
theorem memOf_unmap {s s' : Sys n} (a : Nat) (hg : ∀ v, s'.g "pte" v = if v = a then 0 else s.g "pte" v) :
    memOf s' = fun pg i => if pg = .ktab ∧ i = a then none else memOf s pg i := by
  funext pg i
  cases pg with
  | ktab =>
    simp only [memOf, hg]
    by_cases hi : i = a
    · subst hi; simp
    · simp [hi]
  | kroot => simp [memOf]
  | uroot => simp [memOf]
  | frame f => simp [memOf]

theorem statusOf_unmap {s s' : Sys n} (h : Inv s) (a : Nat) (ha : a ≠ 0) (hpte : s.g "pte" a = a)
    (hop : s.g "opframe" 0 = a) (hg : ∀ v, s'.g "pte" v = if v = a then 0 else s.g "pte" v)
    (hop' : s'.g "opframe" 0 = a) (y : KPage) :
    statusOf s' y = if y = .frame a then .detached .kern else statusOf s y := by
  cases y with
  | frame f =>
    by_cases hf : f = a
    · subst hf
      have hm : ¬ mappedIn s' f := by
        rw [mappedIn_set f 0 hg f]
        rintro ⟨hf0, h0 | ⟨v, hvf, hv⟩⟩
        · exact hf0 h0
        · exact hvf (h.pte_unique v f hv hf0)
      simp [statusOf, hm, hop', ha]
    · have hm : mappedIn s' f ↔ mappedIn s f := by
        rw [mappedIn_set a 0 hg f]
        constructor
        · rintro ⟨hf0, h0 | ⟨v, _, hv⟩⟩
          · exact absurd h0 hf0
          · exact ⟨hf0, v, hv⟩
        · rintro ⟨hf0, v, hv⟩
          refine ⟨hf0, Or.inr ⟨v, ?_, hv⟩⟩
          rintro rfl; rw [hpte] at hv; exact hf hv.symm
      simp only [KPage.frame.injEq, hf, ite_false, statusOf, hop, hop']
      by_cases hmm : mappedIn s f
      · simp only [hmm, hm.2 hmm, ite_true]
      · simp only [hmm, mt hm.1 hmm, ite_false]
  | kroot => simp [statusOf]
  | uroot => simp [statusOf]
  | ktab => simp [statusOf]

/-- After the record's store, while its frame is still mapped: no
status changes. -/
theorem statusOf_opset {s s' : Sys n} (a : Nat) (ha : a ≠ 0) (hpte : s.g "pte" a = a) (hop : s.g "opframe" 0 = 0)
    (hg : ∀ v, s'.g "pte" v = s.g "pte" v) (hop' : s'.g "opframe" 0 = a) : statusOf s' = statusOf s := by
  funext y
  cases y with
  | frame f =>
    have hm := mappedIn_same hg f
    simp only [statusOf, hop, hop']
    by_cases hmm : mappedIn s f
    · simp only [hmm, hm.2 hmm, ite_true]
    · have hfa : f ≠ a := fun e => hmm (by rw [e]; exact ⟨ha, a, hpte⟩)
      have h1 : ¬ (a = f ∧ f ≠ 0) := fun ⟨e, _⟩ => hfa e.symm
      have h2 : ¬ ((0 : Nat) = f ∧ f ≠ 0) := fun ⟨e, b⟩ => b e.symm
      simp only [hmm, mt hm.1 hmm, ite_false, h1, h2]
  | kroot => rfl
  | uroot => rfl
  | ktab => rfl

/-- After `done`: the detached frame is free; the machine also clears
the detached pages' entries, of which a frame has none. -/
theorem statusOf_done {s s' : Sys n} (hg : ∀ v, s'.g "pte" v = s.g "pte" v) (hop' : s'.g "opframe" 0 = 0) :
    statusOf s' = fun y => if statusOf s y = .detached .kern then .free else statusOf s y := by
  funext y
  cases y with
  | frame f =>
    have hm := mappedIn_same hg f
    have h2 : ¬ ((0 : Nat) = f ∧ f ≠ 0) := fun ⟨e, b⟩ => b e.symm
    simp only [statusOf, hop', h2, ite_false]
    by_cases hmm : mappedIn s f
    · simp [hmm, hm.2 hmm]
    · simp only [hmm, mt hm.1 hmm, ite_false]
      by_cases hd : s.g "opframe" 0 = f ∧ f ≠ 0
      · simp [hd]
      · simp [hd]
  | kroot => simp [statusOf]
  | uroot => simp [statusOf]
  | ktab => simp [statusOf]

theorem memOf_done {s s' : Sys n} (hg : ∀ v, s'.g "pte" v = s.g "pte" v) :
    (fun pg i => if statusOf s pg = .detached .kern then none else memOf s pg i) = memOf s' := by
  funext pg i
  rw [memOf_same hg]
  cases pg with
  | frame f => simp [memOf]
  | kroot => simp [statusOf]
  | uroot => simp [statusOf]
  | ktab => simp [statusOf]

/-- The windows after a step by `k` to a pc outside every window, with
`k` outside them before too or leaving by `done`. -/
theorem wins_zero {s : Sys n} (h : Inv s) (k : Fin n) (hk : holdsL (s.cpu k)) (c' : Cpu)
    (hc' : winOf c' = 0) : ∀ c, winOf (upd s.cpu k c' c) = 0 := by
  intro c
  by_cases hck : c = k
  · subst hck; simpa [upd_same] using hc'
  · simp only [upd_ne _ _ _ _ hck]; exact h.win_zero_other k hk c hck

theorem ids_same (s : Sys n) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id) :
    ∀ c, (upd s.cpu k c' c).id = (s.cpu c).id := by
  intro c
  by_cases hck : c = k
  · subst hck; simp [upd_same, hid]
  · simp [upd_ne _ _ _ _ hck]

/-- pc 24, the entry write: tlb.lean's `map`. -/
theorem map_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Unit (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 24) : ∃ st', VM.Step st st' ∧ Abs (step progA s k v) st' := by
  have hk := h.cpu k
  have he := hk.eVa (by omega)
  have hw := hk.wF hp
  have hheld := hk.mapHeld (by omega)
  have hpte : s.g "pte" ((s.cpu k).id + 1) = 0 := (hk.own (by omega) (by omega) (by omega)).2 (by omega)
  have hhold : holdsL (s.cpu k) := by unfold holdsL; omega
  have hop0 : s.g "opframe" 0 = 0 := h.op_zero_holding k hhold (by unfold inOp; omega)
  have hnm := h.not_mapped _ hpte
  have hfree : st.status (.frame ((s.cpu k).id + 1)) = .free := by
    have h2 : ¬ (s.g "opframe" 0 = (s.cpu k).id + 1 ∧ (s.cpu k).id + 1 ≠ 0) := by rw [hop0]; omega
    rw [hA.status]; simp only [statusOf, hnm, h2, ite_false]
  refine ⟨_, VM.Step.map () [1] ((s.cpu k).id + 1) .ktab (.frame ((s.cpu k).id + 1)) (parent_ktab hA _) ?_ hfree
            (fun h => by cases h), ?_⟩
  · rw [hA.mem]; simp [memOf, hpte]
  step_simp hp progA_eq with [pteOf, opRef, kcpusRef, curOf, ownerOf, stateOf]
  simp only [he, hw]
  refine ⟨hA.split, hA.root, hA.kroot, ?_, hA.cr3, hA.joined, hA.cpuset, ?_, hA.opsUser, ?_⟩
  · rw [hA.mem]
    refine (memOf_map ((s.cpu k).id + 1) (by omega) ?_).symm
    intro v; simp [Store.set_def]
  · funext y
    rw [hA.status]
    refine (statusOf_map ((s.cpu k).id + 1) (by omega) hpte ?_ ?_ y).symm
    · intro v; simp [Store.set_def]
    · simp [Store.set_def]
  · refine hA.opsKern.same (fun c => ?_) (ids_same s k _ rfl)
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; apply winOf_same; simp [hp]
    · simp [upd_ne _ _ _ _ hck]

/-- pc 46, the record's store: a stutter; the frame is still mapped. -/
theorem opset_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Unit (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 46) : Abs (step progA s k v) st := by
  have hk := h.cpu k
  have hf := hk.fUn (by omega)
  have hheld := hk.unHeld0 (by omega)
  have hpte : s.g "pte" ((s.cpu k).id + 1) = (s.cpu k).id + 1 := (hk.own (by omega) (by omega) (by omega)).1 hheld
  have hhold : holdsL (s.cpu k) := by unfold holdsL; omega
  have hop0 : s.g "opframe" 0 = 0 := h.op_zero_holding k hhold (by unfold inOp; omega)
  step_simp hp progA_eq with [pteOf, opRef, kcpusRef, curOf, ownerOf, stateOf]
  simp only [hf]
  refine ⟨hA.split, hA.root, hA.kroot, ?_, hA.cr3, hA.joined, hA.cpuset, ?_, hA.opsUser, ?_⟩
  · rw [hA.mem]; refine (memOf_same ?_).symm; intro v; simp [Store.set_def]
  · rw [hA.status]
    refine (statusOf_opset ((s.cpu k).id + 1) (by omega) hpte hop0 ?_ ?_).symm
    · intro v; simp [Store.set_def]
    · simp [Store.set_def]
  · refine hA.opsKern.same (fun c => ?_) (ids_same s k _ rfl)
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; apply winOf_same; simp [hp]
    · simp [upd_ne _ _ _ _ hck]

/-- pc 47, the clear: tlb.lean's `unmap`. No operation is in flight,
since this CPU holds the lock. -/
theorem unmap_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Unit (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 47) : ∃ st', VM.Step st st' ∧ Abs (step progA s k v) st' := by
  have hk := h.cpu k
  have he := hk.eVa (by omega)
  have hheld := hk.unHeld0 (by omega)
  have hpte : s.g "pte" ((s.cpu k).id + 1) = (s.cpu k).id + 1 := (hk.own (by omega) (by omega) (by omega)).1 hheld
  have hhold : holdsL (s.cpu k) := by unfold holdsL; omega
  have hop : s.g "opframe" 0 = (s.cpu k).id + 1 := hk.opMine (by unfold inOp; omega)
  have hnone : st.ops .kern = none := by
    rcases hA.opsKern with ⟨h1, -⟩ | ⟨c, h1, -⟩ | ⟨c, r, h1, -, -⟩ | ⟨c, r, h1, -, -⟩
    · exact h1
    all_goals
      exfalso
      have hc : inWin (s.cpu c) := winOf_pos.2 (by omega)
      have := h.mutex c k (inOp_holds (inWin_inOp hc)) hhold
      subst this
      unfold inWin at hc; omega
  have hmf : ∀ f i, st.mem (.frame f) i = none := fun f i => by rw [hA.mem]; rfl
  refine ⟨_, VM.Step.unmap () [1] ((s.cpu k).id + 1) .ktab (.frame ((s.cpu k).id + 1)) (parent_ktab hA _) ?_
            (by show st.ops (st.ownerOf () [1, (s.cpu k).id + 1]) = none; rw [ownerOf_kern hA]; exact hnone)
            (fun h => by cases h), ?_⟩
  · rw [hA.mem]; simp [memOf, hpte]
  step_simp hp progA_eq with [pteOf, opRef, kcpusRef, curOf, ownerOf, stateOf]
  simp only [he]
  refine ⟨hA.split, hA.root, hA.kroot, ?_, hA.cr3, hA.joined, hA.cpuset, ?_, ?_, ?_⟩
  · rw [hA.mem]
    refine (memOf_unmap ((s.cpu k).id + 1) ?_).symm
    intro v; simp [Store.set_def]
  · funext y
    simp only [hA.status, List.cons_append, List.nil_append, ownerOf_kern hA, inSub_frame st.mem hmf]
    refine (statusOf_unmap h ((s.cpu k).id + 1) (by omega) hpte hop ?_ ?_ y).symm
    · intro v; simp [Store.set_def]
    · simp [Store.set_def, hop]
  · intro S; simp [ownerOf_kern hA, hA.opsUser]
  · refine Or.inr (Or.inl ⟨k, ?_, ?_⟩)
    · simp [winOf, upd_same]
    · simp [ownerOf_kern hA, upd_same]

/-- pc 49, the set's load: tlb.lean's `snapshot`. -/
theorem snapshot_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Unit (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 49) : ∃ st', VM.Step st st' ∧ Abs (step progA s k v) st' := by
  have hin : inWin (s.cpu k) := by unfold inWin; omega
  rcases hA.opsKern.of_win h k hin with ⟨-, ho⟩ | ⟨r, hw, -, -⟩ | ⟨r, hw, -, -⟩
  all_goals try (exfalso; unfold winOf at hw; simp [hp] at hw)
  refine ⟨_, VM.Step.snapshot .kern _ ho rfl, ?_⟩
  step_simp hp progA_eq with [pteOf, opRef, kcpusRef, curOf, ownerOf, stateOf]
  refine ⟨hA.split, hA.root, hA.kroot, ?_, hA.cr3, hA.joined, hA.cpuset, ?_, ?_, ?_⟩
  · rw [hA.mem]; refine (memOf_same ?_).symm; intro v; rfl
  · rw [hA.status]; refine (statusOf_same ?_ ?_).symm
    · intro v; rfl
    · rfl
  · intro S; simp [hA.opsUser]
  · refine Or.inr (Or.inr (Or.inl ⟨k, st.members .kern, ?_, fun c' => trivial, ?_⟩))
    · simp [winOf, upd_same]
    · simp [upd_same]

/-- Reach composes. -/
theorem reach_trans {a b c : St KPage Unit (Fin n)} (h1 : VM.Reach a b) (h2 : VM.Reach b c) : VM.Reach a c := by
  induction h2 with
  | refl => exact h1
  | step _ hs ih => exact VM.Reach.step ih hs

/-- Every CPU of a list acknowledges in turn: the operation's pending
set loses the list, and nothing but the TLBs and the operation
changes. -/
theorem acks (st : St KPage Unit (Fin n)) (path : Path) (r : Fin n → Prop)
    (hop : st.ops .kern = some { path := path, phase := .flushing r }) :
    ∀ (L : List (Fin n)), L.Nodup → (∀ c ∈ L, r c) →
    ∃ st', VM.Reach st st' ∧ st'.split = st.split ∧ st'.root = st.root ∧ st'.kroot = st.kroot ∧
      st'.mem = st.mem ∧ st'.cr3 = st.cr3 ∧ st'.joined = st.joined ∧ st'.cpuset = st.cpuset ∧
      st'.status = st.status ∧ (∀ S, st'.ops (.user S) = st.ops (.user S)) ∧
      st'.ops .kern = some { path := path, phase := .flushing (fun c => r c ∧ c ∉ L) } := by
  intro L
  induction L generalizing st r with
  | nil =>
    intro _ _
    refine ⟨st, VM.Reach.refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
    rw [hop]
    have : (fun c => r c ∧ c ∉ ([] : List (Fin n))) = r :=
      funext fun c => propext ⟨fun h => h.1, fun h => ⟨h, by simp⟩⟩
    rw [this]
  | cons c L' ih =>
    intro hnd hr
    have hc : r c := hr c (List.mem_cons.2 (Or.inl rfl))
    have hnd' : L'.Nodup := (List.nodup_cons.1 hnd).2
    have hcL : c ∉ L' := (List.nodup_cons.1 hnd).1
    let st1 : St KPage Unit (Fin n) :=
      { st with tlb := fun c' p x => st.tlb c' p x ∧ ¬ (c' = c ∧ touches path p),
                ops := fun o' => if o' = .kern
                  then some { path := path, phase := .flushing (fun c' => r c' ∧ c' ≠ c) }
                  else st.ops o' }
    have hs1 : VM.Step st st1 := VM.Step.ack .kern { path := path, phase := .flushing r } r c hop rfl hc
    have hop1 : st1.ops .kern = some { path := path, phase := .flushing (fun c' => r c' ∧ c' ≠ c) } := by
      simp [st1]
    obtain ⟨st', hre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
      ih st1 (fun c' => r c' ∧ c' ≠ c) hop1 hnd'
        (fun c' hc' => ⟨hr c' (List.mem_cons.2 (Or.inr hc')), fun e => hcL (e ▸ hc')⟩)
    refine ⟨st', reach_trans (VM.Reach.step VM.Reach.refl hs1) hre,
            h1, h2, h3, h4, h5, h6, h7, h8, fun S => (h9 S).trans (by simp [st1]), ?_⟩
    rw [h10]
    have hfun : (fun c' => (r c' ∧ c' ≠ c) ∧ c' ∉ L') = fun c' => r c' ∧ c' ∉ c :: L' := by
      funext c'
      apply propext
      constructor
      · rintro ⟨⟨hr', hne⟩, hnm⟩
        refine ⟨hr', fun hm => ?_⟩
        rcases List.mem_cons.1 hm with e | e
        · exact hne e
        · exact hnm e
      · rintro ⟨hr', hnm⟩
        exact ⟨⟨hr', fun e => hnm (List.mem_cons.2 (Or.inl e))⟩, fun hm => hnm (List.mem_cons.2 (Or.inr hm))⟩
    rw [hfun]

/-- pc 50, the cross-call: every CPU's `ack`. On return every member
of the snapshot, which is every CPU, has flushed. -/
theorem flush_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Unit (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 50) : ∃ st', VM.Reach st st' ∧ Abs (step progA s k v) st' := by
  have hin : inWin (s.cpu k) := by unfold inWin; omega
  rcases hA.opsKern.of_win h k hin with ⟨hw, -⟩ | ⟨r, -, hr, ho⟩ | ⟨r, hw, -, -⟩
  all_goals try (exfalso; unfold winOf at hw; simp [hp] at hw)
  obtain ⟨st', hre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    acks st [1, (s.cpu k).id + 1] r ho (List.finRange n) (List.nodup_finRange n) (fun c _ => hr c)
  refine ⟨st', hre, ?_⟩
  step_simp hp progA_eq with [pteOf, opRef, kcpusRef, curOf, ownerOf, stateOf]
  refine ⟨h1.trans hA.split, fun S => (congrFun h2 S).trans (hA.root S), h3.trans hA.kroot, ?_,
          fun c => (congrFun h5 c).trans (hA.cr3 c), fun c => (congrFun h6 c).trans (hA.joined c),
          fun S c => by rw [h7]; exact hA.cpuset S c, ?_, fun S => (h9 S).trans (hA.opsUser S), ?_⟩
  · rw [h4, hA.mem]; refine (memOf_same ?_).symm; intro v; rfl
  · rw [h8, hA.status]; refine (statusOf_same ?_ ?_).symm
    · intro v; rfl
    · rfl
  · refine Or.inr (Or.inr (Or.inr ⟨k, fun c => r c ∧ c ∉ List.finRange n, ?_, ?_, ?_⟩))
    · simp [winOf, upd_same]
    · intro c' hc'; exact hc'.2 (List.mem_finRange c')
    · rw [h10]; simp [upd_same]

/-- pc 51, the record's clear: tlb.lean's `done`. -/
theorem done_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Unit (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 51) : ∃ st', VM.Step st st' ∧ Abs (step progA s k v) st' := by
  have hin : inWin (s.cpu k) := by unfold inWin; omega
  have hhold : holdsL (s.cpu k) := by unfold holdsL; omega
  rcases hA.opsKern.of_win h k hin with ⟨hw, -⟩ | ⟨r, hw, -, -⟩ | ⟨r, -, hr, ho⟩
  all_goals try (exfalso; unfold winOf at hw; simp [hp] at hw)
  refine ⟨_, VM.Step.done .kern _ r ho rfl hr, ?_⟩
  step_simp hp progA_eq with [pteOf, opRef, kcpusRef, curOf, ownerOf, stateOf]
  refine ⟨hA.split, hA.root, hA.kroot, ?_, hA.cr3, hA.joined, hA.cpuset, ?_, ?_, ?_⟩
  · rw [hA.status, hA.mem]; refine memOf_done ?_; intro v; simp [Store.set_def]
  · rw [hA.status]
    refine (statusOf_done ?_ ?_).symm
    · intro v; simp [Store.set_def]
    · simp [Store.set_def]
  · intro S; simp [hA.opsUser]
  · refine Or.inl ⟨by simp, wins_zero h k hhold _ (by simp [winOf])⟩

/-- Every step of the program is a run of the machine. -/
theorem sim (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Unit (Fin n)} (hA : Abs s st) :
    ∃ st', VM.Reach st st' ∧ Abs (step progA s k v) st' := by
  by_cases h24 : (s.cpu k).pc = 24
  · obtain ⟨st', hs, hA'⟩ := map_step k v h hA h24; exact ⟨st', VM.Reach.step VM.Reach.refl hs, hA'⟩
  by_cases h46 : (s.cpu k).pc = 46
  · exact ⟨st, VM.Reach.refl, opset_step k v h hA h46⟩
  by_cases h47 : (s.cpu k).pc = 47
  · obtain ⟨st', hs, hA'⟩ := unmap_step k v h hA h47; exact ⟨st', VM.Reach.step VM.Reach.refl hs, hA'⟩
  by_cases h49 : (s.cpu k).pc = 49
  · obtain ⟨st', hs, hA'⟩ := snapshot_step k v h hA h49; exact ⟨st', VM.Reach.step VM.Reach.refl hs, hA'⟩
  by_cases h50 : (s.cpu k).pc = 50
  · exact flush_step k v h hA h50
  by_cases h51 : (s.cpu k).pc = 51
  · obtain ⟨st', hs, hA'⟩ := done_step k v h hA h51; exact ⟨st', VM.Reach.step VM.Reach.refl hs, hA'⟩
  exact ⟨st, VM.Reach.refl, stutter_step k v h hA ⟨h24, h46, h47, h49, h50, h51⟩⟩

/-! ## The kernel and the hardware together

A combined trace: the program's steps, each with the machine's run that
`sim` provides, interleaved with the hardware's fills and evictions on
the TLBs, which touch nothing the program sees. -/

inductive CReach : Sys n → St KPage Unit (Fin n) → Prop
  | start : CReach (init n) (absOf (init n) (fun _ _ _ => False))
  | soft {s : Sys n} {st st' : St KPage Unit (Fin n)} (k : Fin n) (v : Nat) :
      CReach s st → VM.Reach st st' → Abs (step progA s k v) st' → CReach (step progA s k v) st'
  | fill {s : Sys n} {st : St KPage Unit (Fin n)} (c : Fin n) (p : Path) (x : KPage) (hd : st.derivable c p x) :
      CReach s st → CReach s { st with tlb := fun c' p' x' => st.tlb c' p' x' ∨ (c' = c ∧ p' = p ∧ x' = x) }
  | evict {s : Sys n} {st : St KPage Unit (Fin n)} (c : Fin n) (p : Path) (x : KPage) :
      CReach s st → CReach s { st with tlb := fun c' p' x' => st.tlb c' p' x' ∧ ¬ (c' = c ∧ p' = p ∧ x' = x) }

/-- `Abs` says nothing about the TLBs. -/
theorem Abs.tlb {s : Sys n} {st : St KPage Unit (Fin n)} (hA : Abs s st) (t : Fin n → Path → KPage → Prop) :
    Abs s { st with tlb := t } :=
  ⟨hA.split, hA.root, hA.kroot, hA.mem, hA.cr3, hA.joined, hA.cpuset, hA.status, hA.opsUser, hA.opsKern⟩

/-- Along every combined trace the program is reachable, the machine's
state is the program's, and the machine's invariant holds. -/
theorem creach_inv {s : Sys n} {st : St KPage Unit (Fin n)} (h : CReach s st) :
    Model.Reach progA (init n) s ∧ Abs s st ∧ VM.Inv st := by
  induction h with
  | start => exact ⟨Model.Reach.refl, absOf_abs (fun c => by simp [winOf, init]) _, abs_init_inv⟩
  | soft k v _ hre hA ih => exact ⟨Model.Reach.next k v ih.1, hA, VM.inv_reach hre ih.2.2⟩
  | fill c p x hd _ ih => exact ⟨ih.1, ih.2.1.tlb _, VM.inv_step (VM.Step.fill c p x hd) ih.2.2⟩
  | evict c p x _ ih => exact ⟨ih.1, ih.2.1.tlb _, VM.inv_step (VM.Step.evict c p x) ih.2.2⟩

/-- The program never asks the machine for a step it forbids: from any
combined state, every program step has its run. -/
theorem creach_sim {s : Sys n} {st : St KPage Unit (Fin n)} (h : CReach s st) (k : Fin n) (v : Nat) :
    ∃ st', CReach (step progA s k v) st' := by
  obtain ⟨hr, hA, -⟩ := creach_inv h
  obtain ⟨st', hre, hA'⟩ := sim k v (inv_reach hr) hA
  exact ⟨st', CReach.soft k v h hre hA'⟩

/-- At pc 53, where `kva_unmap` returns `f`: the frame is free to the
machine, so in no CPU's TLB and in no table (tlb.lean, free_uncached,
free_unreferenced). -/
theorem clean_of_abs {s : Sys n} {st : St KPage Unit (Fin n)} (h : Inv s) (hA : Abs s st) (hI : VM.Inv st)
    (k : Fin n) (hp : (s.cpu k).pc = 53) :
    (∀ c p, ¬ st.tlb c p (.frame ((s.cpu k).l "f"))) ∧ (∀ P i, st.mem P i ≠ some (.frame ((s.cpu k).l "f"))) := by
  have hk := h.cpu k
  have hf := hk.fUn (by omega)
  have hpte := hk.cleared (by omega)
  have hnm := h.not_mapped _ hpte
  have hop : s.g "opframe" 0 ≠ (s.cpu k).id + 1 := by
    rcases h.op_cases with h0 | ⟨c, hc, hco⟩
    · rw [h0]; omega
    · rw [hco]
      intro e
      have := h.thread_eq e
      subst this
      unfold inOp at hc; omega
  have hfree : st.status (.frame ((s.cpu k).l "f")) = .free := by
    rw [hA.status, hf]
    have h2 : ¬ (s.g "opframe" 0 = (s.cpu k).id + 1 ∧ (s.cpu k).id + 1 ≠ 0) := fun ⟨e, _⟩ => hop e
    simp only [statusOf, hnm, h2, ite_false]
  exact ⟨fun c p => VM.free_uncached hI _ hfree c p, fun P i => VM.free_unreferenced hI _ hfree P i⟩

theorem unmap_clean {s : Sys n} {st : St KPage Unit (Fin n)} (h : CReach s st) (k : Fin n) (hp : (s.cpu k).pc = 53) :
    (∀ c p, ¬ st.tlb c p (.frame ((s.cpu k).l "f"))) ∧ (∀ P i, st.mem P i ≠ some (.frame ((s.cpu k).l "f"))) := by
  obtain ⟨hr, hA, hI⟩ := creach_inv h
  exact clean_of_abs (inv_reach hr) hA hI k hp

/-! ## The same, read off the concrete program

The pc map of the whole concrete program: the client's own
instructions shift by the bodies' sizes, the bodies by their maps
(concurrency/adaptive_spec.lean). Concrete 10..47 and 92..129 are
`acquire`, 55..86 and 143..174 are `release`. -/
def phiTable : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] ++ acquireMap.map (· + 10) ++ [18, 19, 20, 21, 22, 23, 24] ++
  releaseMap.map (· + 25) ++ [26, 27, 28, 29, 30] ++ acquireMap.map (· + 31) ++
  [39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51] ++ releaseMap.map (· + 52) ++ [53, 54, 55]

def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "owner" || w == "pte" || w == "opframe" || w == "kcpus"
    keepL := fun x => x == "l" || x == "me" || x == "self" || x == "old" || x == "va" || x == "f" || x == "e" ||
                      x == "x" || x == "word" || x == "members" || x == "op" || x == "held"
    φ := fun p => phiTable.getD p 56 }

theorem respects_ok : respects rmap progA = true := by decide
set_option maxRecDepth 100000 in
theorem sim_ok : simOK rmap progC progA = true := by decide

/-- `Abs` reads the entries, the record, the pcs and the ids: what the
projection keeps. -/
theorem Abs.congr {s s' : Sys n} {st : St KPage Unit (Fin n)}
    (hpte : ∀ v, s'.g "pte" v = s.g "pte" v) (hop : s'.g "opframe" 0 = s.g "opframe" 0)
    (hpc : ∀ c, (s'.cpu c).pc = (s.cpu c).pc) (hid : ∀ c, (s'.cpu c).id = (s.cpu c).id) :
    Abs s' st ↔ Abs s st := by
  have hmem := memOf_same hpte
  have hst := statusOf_same hpte hop
  have hwin : ∀ c, winOf (s'.cpu c) = winOf (s.cpu c) := fun c => by simp [winOf, hpc]
  constructor
  · intro hA
    exact ⟨hA.split, hA.root, hA.kroot, hA.mem.trans hmem, hA.cr3, hA.joined, hA.cpuset, hA.status.trans hst,
           hA.opsUser, hA.opsKern.same (fun c => (hwin c).symm) (fun c => (hid c).symm)⟩
  · intro hA
    exact ⟨hA.split, hA.root, hA.kroot, hA.mem.trans hmem.symm, hA.cr3, hA.joined, hA.cpuset,
           hA.status.trans hst.symm, hA.opsUser, hA.opsKern.same hwin hid⟩

theorem Abs.proj {s : Sys n} {st : St KPage Unit (Fin n)} : Abs (rmap.projS s) st ↔ Abs s st :=
  Abs.congr (fun v => by simp [RMap.projS, RMap.store, rmap]) (by simp [RMap.projS, RMap.store, rmap])
    (fun c => rfl) (fun c => rfl)

/-- The combined trace of the concrete program: its steps, each with a
run of the machine, and the hardware's. -/
inductive CReachC : Sys n → St KPage Unit (Fin n) → Prop
  | start : CReachC (init n) (absOf (init n) (fun _ _ _ => False))
  | soft {s : Sys n} {st st' : St KPage Unit (Fin n)} (k : Fin n) (v : Nat) :
      CReachC s st → VM.Reach st st' → Abs (rmap.absS (step progC s k v)) st' → CReachC (step progC s k v) st'
  | fill {s : Sys n} {st : St KPage Unit (Fin n)} (c : Fin n) (p : Path) (x : KPage) (hd : st.derivable c p x) :
      CReachC s st → CReachC s { st with tlb := fun c' p' x' => st.tlb c' p' x' ∨ (c' = c ∧ p' = p ∧ x' = x) }
  | evict {s : Sys n} {st : St KPage Unit (Fin n)} (c : Fin n) (p : Path) (x : KPage) :
      CReachC s st → CReachC s { st with tlb := fun c' p' x' => st.tlb c' p' x' ∧ ¬ (c' = c ∧ p' = p ∧ x' = x) }

theorem phi_zero : rmap.φ 0 = 0 := by decide

theorem absS_init : rmap.absS (init n) = init n := by
  have hl : rmap.locals (fun _ => 0) = fun _ => 0 := by funext x; simp [RMap.locals]
  apply Sys.ext'
  · funext w i; simp [RMap.absS, RMap.store, init]
  · funext c; simp only [RMap.absS, RMap.abs, init, phi_zero, hl]
  · funext t; simp only [RMap.absS, RMap.absT, init, phi_zero, hl]

theorem creachC_inv {s : Sys n} {st : St KPage Unit (Fin n)} (h : CReachC s st) :
    Model.Reach progC (init n) s ∧ Abs (rmap.absS s) st ∧ VM.Inv st := by
  induction h with
  | start =>
    refine ⟨Model.Reach.refl, ?_, abs_init_inv⟩
    rw [absS_init]; exact absOf_abs (fun c => by simp [winOf, init]) _
  | soft k v _ hre hA ih => exact ⟨Model.Reach.next k v ih.1, hA, VM.inv_reach hre ih.2.2⟩
  | fill c p x hd _ ih => exact ⟨ih.1, ih.2.1.tlb _, VM.inv_step (VM.Step.fill c p x hd) ih.2.2⟩
  | evict c p x _ ih => exact ⟨ih.1, ih.2.1.tlb _, VM.inv_step (VM.Step.evict c p x) ih.2.2⟩

/-- Every step of the concrete program, the one the C has, has its run
of the machine. -/
theorem creachC_sim {s : Sys n} {st : St KPage Unit (Fin n)} (h : CReachC s st) (k : Fin n) (v : Nat) :
    ∃ st', CReachC (step progC s k v) st' := by
  obtain ⟨hr, hA, -⟩ := creachC_inv h
  obtain ⟨s', hr', he⟩ := Reach_refines rmap respects_ok sim_ok phi_zero hr
  rcases sim_step rmap sim_ok s k v with h1 | h2
  · exact ⟨st, CReachC.soft k v h VM.Reach.refl (by rw [h1]; exact hA)⟩
  · rw [he] at hA
    obtain ⟨st', hre, hA'⟩ := sim k v (inv_reach hr') (Abs.proj.1 hA)
    refine ⟨st', CReachC.soft k v h hre ?_⟩
    rw [h2, he, ← projS_step rmap respects_ok]
    exact Abs.proj.2 hA'

/-- The theorem the C has: when `kva_unmap` is about to return `f`
(concrete pc 175, after the release), `f` is in no CPU's TLB and in
no table. -/
theorem unmap_clean_c {s : Sys n} {st : St KPage Unit (Fin n)} (h : CReachC s st) (k : Fin n)
    (hp : (s.cpu k).pc = 175) :
    (∀ c p, ¬ st.tlb c p (.frame ((s.cpu k).l "f"))) ∧ (∀ P i, st.mem P i ≠ some (.frame ((s.cpu k).l "f"))) := by
  obtain ⟨hr, hA, hI⟩ := creachC_inv h
  obtain ⟨s', hr', he⟩ := Reach_refines rmap respects_ok sim_ok phi_zero hr
  rw [he] at hA
  have hpc : (s'.cpu k).pc = 53 := by rw [← refines_pc rmap he k, hp]; decide
  have hf : (s'.cpu k).l "f" = (s.cpu k).l "f" := (refines_local rmap he k (by decide)).symm
  rw [← hf]
  exact clean_of_abs (inv_reach hr') (Abs.proj.1 hA) hI k hpc

/-- info: 'VM.Kva.unmap_clean' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms unmap_clean

/-- info: 'VM.Kva.unmap_clean_c' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms unmap_clean_c

/-- info: 'VM.Kva.creachC_sim' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms creachC_sim

end VM.Kva
