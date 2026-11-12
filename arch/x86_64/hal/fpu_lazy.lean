-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Tactics
import model.Sim
import arch.x86_64.hal.fpu_tso

/-!
# arch/x86_64/hal/fpu_lazy.lean

The lazy restore, as a second refinement: a program that skips
FXRSTOR64 at a return to ring 3 when the CPU's registers are still
the thread's, proved to refine hal/fpu_entry.lean's program, which
loads at every return. hal/fpu_gen.lean prints hal/fpu.c from the
statements here (`restore`, `areaInit`, `areaCopy`) and from
fpu_entry.lean's `save`. PLAN.md, item 12 ("a lazy switch ... as a
refinement"), row S4 of the plan board.

Since 2026-11-12 hal/fpu.c is printed from hal/fpu_defer.lean, the
save deferred to the switch ("Not this scheme", below, is that one).
Of this module's statements it still prints `restore`, unchanged:
fpu_user_return. `areaInit` and `areaCopy` here are the ones the C
had, without the forced save that hal/fpu_defer.lean's begin with,
and the program is the scheme with the save at every entry, which
stays as proved.

## The scheme

Two words beside the eager program's. `owner[c]`: the thread whose
area CPU `c`'s registers were last loaded from. `fcpu[t]`, the mark:
the CPU `t`'s area was last loaded on, plus one, or 0 once anything
but the save has written the area since. At a return, `restore` (the
body of fpu_user_return) reads both and skips the load when
`owner[c] = t` and `fcpu[t] = c + 1`; otherwise it sets the owner,
loads, and sets the mark, in that order. `areaInit` and `areaCopy`
(fpu_area_init, fpu_area_copy: exec's reset, rt_sigreturn's image,
clone's and a signal frame's copies) clear the calling thread's mark
before they write, and a new thread's mark is cleared before it is
published (`spawn`'s store at 47: in the C the child's own first
act, user_thread_start's copy into its area).

The save is as it was: FXSAVE64 at every entry from ring 3, so rule 1
of hal/fpu.lean (no switch between an entry and its save) and
`area_is_state` stand, and nothing here touches the switch. What is
saved is the load, on every return of a thread to the CPU it last ran
on with no other thread's return between: a system call that does
not block, an interrupt that does not preempt.

Why the test is sound: both words must agree. Another thread that
returns on `c` sets `owner[c]`; this thread's return on another CPU
sets `fcpu[t]`; a write of the area clears `fcpu[t]`. A thread id
freed and made again (a recycled record) starts with its mark
cleared, though `owner[c]` may still name it.

Not this scheme: deferring the save to the switch (the registers
stay live in the kernel and are saved only when another thread wants
the CPU), which saves the FXSAVE64 too, needs a hook in the switch
and makes the area stale inside the kernel; and CR0.TS, which leaves
another thread's registers in the CPU while a thread runs in ring 3.

## What is proved

`lazy_refines`, the refinement: every state the lazy program reaches
projects (`rm`: the eager program's words and locals, each pc mapped
by `phi`) to a state the eager program reaches. Each lazy instruction
is the eager one at its mapped pc, or a stutter (`classes`, checked
on the text by `decide`: model/Refine.lean's `stutterOK` and
`matchOK`), but one: the skip's jump (pc 60), which stands for the
eager load's store of the area into the registers. That store
changes nothing (`sim_skip`) because the registers hold the area
already (`skip_sound`), which is the invariant `V`: an owner word
and a mark that name each other imply registers equal to area,
outside the two windows where the thread itself is between a write
of one and the write that levels the other. `V_step` keeps `V` over
every instruction, with the eager program's invariant read through
the refinement for who runs what.

Hence the eager program's theorems of the lazy one:
`user_registers_lazy` (a thread in ring 3 has its own registers, on
whichever CPU, whatever ran between, loaded there or found there)
and `area_is_state_lazy`. Under x86-TSO: hal/fpu_lazy_tso.lean.

hal/fpu_lazy_sim.py ran the clauses of `V` on random interleavings
first, and runs the program without the clear of a new thread's mark
to the bug it prevents: a thread made from a recycled id returns to
ring 3 with its predecessor's registers.

## What is read, not proved

fpu_entry.lean's list, and: that every write of a thread's area but
the save is by fpu_area_init or fpu_area_copy called by that thread
itself (proc/exec.c, hal/fpu_image.c's copy_in_fpu and
scheduler/sched.c's user_thread_start; the other callers write a
start block or a signal frame, and clearing the caller's mark there
costs one load and breaks nothing), which is how "the calling
thread's mark" is the mark of the area written; that the C's `self`
in those two is the calling thread (threads/thread_prims.h,
thread_self: ccb.current read masked); and the primitives' storage (the owner
word per CPU, the mark in the thread's area frame past the image).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Arch.FpuLazy
open Model Arch.FpuEntry

/-! ## The program -/

/-- `owner[c]`: the thread whose area CPU `c`'s registers were last
loaded from; 0 is none. -/
def ownerOf (c : Expr) : Ref := Ref.at "owner" c
/-- `fcpu[t]`: the CPU thread `t`'s area was last loaded on, plus one;
0 once the area has been written since. -/
def fcpuOf (t : Expr) : Ref := Ref.at "fcpu" t

/-- fpu_user_return's body. The registers are loaded unless this CPU
last loaded this thread's area and the area was last loaded here and
has not been written since by anything but the save. -/
def restore : Stmt :=
  .seq (.load "o" (ownerOf .cpu))
  (.seq (.load "f" (fcpuOf (.var "self")))
        (.ite (.and (.eq (.var "o") (.var "self")) (.eq (.var "f") (.add .cpu (.lit 1))))
          (.seq (.label "this CPU's registers are the thread's")
                (.ghost (.load "a" (areaOf (.var "self")))))
          (.seq (.store (ownerOf .cpu) (.var "self"))
          (.seq (.call "fpu_fxrstor(fpu_area_of(self))"
                  (.seq (.load "a" (areaOf (.var "self")))
                        (.store (regOf (.var "me")) (.var "a"))))
                (.store (fcpuOf (.var "self")) (.add .cpu (.lit 1)))))))

/-- fpu_area_init's body: the calling thread's mark is cleared, then
the reset image written. -/
def areaInit : Stmt :=
  .seq (.call "self = thread_self()" .skip)
  (.seq (.call "fpu_mark_clear(self)" (.store (fcpuOf (.var "self")) (.lit 0)))
        (.call "fpu_image_reset(area)"
          (.seq (.store (areaOf (.var "self")) (.var "v"))
                (.ghost (.store (valOf (.var "self")) (.var "v"))))))

/-- fpu_area_copy's body: the calling thread's mark is cleared, then
the image copied. -/
def areaCopy : Stmt :=
  .seq (.call "self = thread_self()" .skip)
  (.seq (.call "fpu_mark_clear(self)" (.store (fcpuOf (.var "self")) (.lit 0)))
        (.call "fpu_image_copy(dst, src)"
          (.seq (.load "a" (areaOf (.var "self")))
          (.seq (.store (areaOf (.var "u")) (.var "a"))
                (.ghost (.store (valOf (.var "u")) (.var "a")))))))

def exec : Stmt := .seq (.choose "v" (.lit VALS)) areaInit

def spawn (resume : Nat) : Stmt :=
  .seq (.choose "u" (.lit NWORK))
  (.seq (.assign "u" (.add (.var "u") (.lit (NCPU + 1))))
  (.seq (.cas "old" (stOf (.var "u")) (.lit FREE) (.lit MAKING))
        (.ite (.eq (.var "old") (.lit FREE))
          (.seq areaCopy
          (.seq (.store (fcpuOf (.var "u")) (.lit 0))
          (.seq (.ghost (.assign "fresh" (.lit 1)))
          (.seq (.ctxinit (.var "u") resume)
          (.seq (.ghost (.assign "fresh" (.lit 0)))
                (.xchg "_" (stOf (.var "u")) (.lit PARKED)))))))
          .skip)))

def load : Stmt := .seq restore (.label "leave")

def worker (resume : Nat) : Stmt :=
  .seq user
  (.seq save
  (.seq (.label "sti")
  (.seq (.choose "op" (.lit 4))
  (.seq (.ite (.eq (.var "op") (.lit 2)) park .skip)
  (.seq (.ite (.eq (.var "op") (.lit 1)) exec
          (.ite (.eq (.var "op") (.lit 3)) (spawn resume) .skip))
  (.seq (.label "cli")
        load))))))

def test (resume : Nat) : Stmt :=
  .seq initCpu
       (.«while» .tt
         (.seq (.ite (.eq (.var "self") (.add (.var "me") (.lit 1))) idle (worker resume))
               reap))

def prog : List Instr := compile (test RESUME) 0

theorem prog_length : prog.length = 70 := by decide

theorem prog_eq : prog =
    [
      .assign "me" .cpu,   -- 0
      .assign "self" (.add .cpu (.lit 1)),   -- 1
      .assign "fresh" (.lit 0),   -- 2
      .br .tt 70,   -- 3
      .br (.eq (.var "self") (.add (.var "me") (.lit 1))) 14,   -- 4
      .choose "t" (.lit 4),   -- 5
      .assign "t" (.add (.var "t") (.lit 3)),   -- 6
      .cas "old" (Ref.at "st" (.var "t")) (.lit 1) (.add (.var "me") (.lit 3)),   -- 7
      .br (.eq (.var "old") (.lit 1)) 13,   -- 8
      .switch (.var "self") (.var "t"),   -- 9
      .load "p" (Ref.at "prev" (.var "me")),   -- 10
      .xchg "_" (Ref.at "st" (.var "p")) (.lit 1),   -- 11
      .jmp 13,   -- 12
      .jmp 66,   -- 13
      .choose "v" (.lit 4),   -- 14
      .store (Ref.at "reg" (.var "me")) (.var "v"),   -- 15
      .store (Ref.at "val" (.var "self")) (.var "v"),   -- 16
      .label "enter",   -- 17
      .load "r" (Ref.at "reg" (.var "me")),   -- 18
      .store (Ref.at "area" (.var "self")) (.var "r"),   -- 19
      .label "sti",   -- 20
      .choose "op" (.lit 4),   -- 21
      .br (.eq (.var "op") (.lit 2)) 32,   -- 22
      .xchg "_" (Ref.at "prev" (.var "me")) (.var "self"),   -- 23
      .switch (.var "self") (.add (.var "me") (.lit 1)),   -- 24
      .br (.eq (.var "fresh") (.lit 1)) 30,   -- 25
      .assign "self" (.var "u"),   -- 26
      .assign "fresh" (.lit 0),   -- 27
      .assign "op" (.lit 0),   -- 28
      .jmp 30,   -- 29
      .assign "me" .cpu,   -- 30
      .jmp 32,   -- 31
      .br (.eq (.var "op") (.lit 1)) 38,   -- 32
      .choose "v" (.lit 4),   -- 33
      .store (Ref.at "fcpu" (.var "self")) (.lit 0),   -- 34
      .store (Ref.at "area" (.var "self")) (.var "v"),   -- 35
      .store (Ref.at "val" (.var "self")) (.var "v"),   -- 36
      .jmp 54,   -- 37
      .br (.eq (.var "op") (.lit 3)) 54,   -- 38
      .choose "u" (.lit 4),   -- 39
      .assign "u" (.add (.var "u") (.lit 3)),   -- 40
      .cas "old" (Ref.at "st" (.var "u")) (.lit 0) (.lit 2),   -- 41
      .br (.eq (.var "old") (.lit 0)) 53,   -- 42
      .store (Ref.at "fcpu" (.var "self")) (.lit 0),   -- 43
      .load "a" (Ref.at "area" (.var "self")),   -- 44
      .store (Ref.at "area" (.var "u")) (.var "a"),   -- 45
      .store (Ref.at "val" (.var "u")) (.var "a"),   -- 46
      .store (Ref.at "fcpu" (.var "u")) (.lit 0),   -- 47
      .assign "fresh" (.lit 1),   -- 48
      .ctxinit (.var "u") 25,   -- 49
      .assign "fresh" (.lit 0),   -- 50
      .xchg "_" (Ref.at "st" (.var "u")) (.lit 1),   -- 51
      .jmp 53,   -- 52
      .jmp 54,   -- 53
      .label "cli",   -- 54
      .load "o" (Ref.at "owner" .cpu),   -- 55
      .load "f" (Ref.at "fcpu" (.var "self")),   -- 56
      .br (.and (.eq (.var "o") (.var "self")) (.eq (.var "f") (.add .cpu (.lit 1)))) 61,   -- 57
      .label "this CPU's registers are the thread's",   -- 58
      .load "a" (Ref.at "area" (.var "self")),   -- 59
      .jmp 65,   -- 60
      .store (Ref.at "owner" .cpu) (.var "self"),   -- 61
      .load "a" (Ref.at "area" (.var "self")),   -- 62
      .store (Ref.at "reg" (.var "me")) (.var "a"),   -- 63
      .store (Ref.at "fcpu" (.var "self")) (.add .cpu (.lit 1)),   -- 64
      .label "leave",   -- 65
      .choose "t" (.lit 4),   -- 66
      .assign "t" (.add (.var "t") (.lit 3)),   -- 67
      .cas "old" (Ref.at "st" (.var "t")) (.lit 1) (.lit 0),   -- 68
      .jmp 3   -- 69
    ] := by
  decide


/-! ## The map onto the eager program -/

/-- The pc map: the mark's stores, the test and the skip stutter at the
eager instruction they stand before; the rest is the eager program's
instruction, shifted. -/
def phi (p : Nat) : Nat :=
  if p ≤ 33 then p else if p ≤ 35 then 34 else if p ≤ 42 then p - 1 else if p ≤ 44 then 42
  else if p ≤ 46 then p - 2 else if p ≤ 48 then 45 else if p ≤ 54 then p - 3
  else if p ≤ 59 then 52 else if p = 60 then 53 else if p ≤ 62 then 52 else if p = 63 then 53
  else if p = 64 then 54 else p - 11

/-- What the eager program has: its words, and every local but the two
the test reads the owner and the mark into. -/
def rm : RMap where
  keepW := fun w => w == "reg" || w == "area" || w == "val" || w == "st" || w == "prev"
  keepL := fun x => !(x == "o" || x == "f")
  φ := phi

/-- A pc whose instruction has no eager step. -/
def chkS (p : Nat) : Bool :=
  match prog[p]? with
  | some ins => stutterOK rm p ins
  | none => false

/-- A pc whose instruction is the eager program's at `phi p`. -/
def chkM (p : Nat) : Bool :=
  match prog[p]? with
  | some ins => matchOK rm FpuEntry.prog p ins
  | none => false

/-- Every pc stutters or matches, but the two switches, the ctxinit
and the skip's jump. -/
theorem classes : ∀ p, p < 70 →
    (chkS p || chkM p || p == 9 || p == 24 || p == 49 || p == 60) = true := by
  decide +kernel

variable {n : Nat}

theorem sim_stutter {c a : Sys n} {k : Fin n} {v : Nat} (he : rm.absS c = rm.projS a)
    (h : chkS (c.cpu k).pc = true) : rm.absS (step prog c k v) = rm.projS a := by
  unfold chkS at h
  cases hins : prog[(c.cpu k).pc]? with
  | none => rw [hins] at h; cases h
  | some ins => rw [hins] at h; exact stutter_rel rm he hins h

theorem sim_match {c a : Sys n} {k : Fin n} {v : Nat} (he : rm.absS c = rm.projS a)
    (h : chkM (c.cpu k).pc = true) :
    rm.absS (step prog c k v) = rm.projS (step FpuEntry.prog a k v) := by
  unfold chkM at h
  cases hins : prog[(c.cpu k).pc]? with
  | none => rw [hins] at h; cases h
  | some ins =>
    rw [hins] at h
    obtain ⟨insA, hA, hk⟩ := matchOK_abs h
    have hA' : FpuEntry.prog[(a.cpu k).pc]? = some insA := by rw [rel_pc rm he k]; exact hA
    exact match_rel rm he hins h hA' hk

/-- The skip: the lazy program jumps where the eager one stores the
area into the registers, and the registers hold it already. -/
theorem sim_skip {c a : Sys n} {k : Fin n} {v : Nat} (he : rm.absS c = rm.projS a)
    (hp : (c.cpu k).pc = 60)
    (hreg : a.g "reg" ((a.cpu k).l "me") = (a.cpu k).l "a") :
    rm.absS (step prog c k v) = rm.projS (step FpuEntry.prog a k v) := by
  have hpa : (a.cpu k).pc = 53 := by rw [rel_pc rm he k, hp]; rfl
  have hc : step prog c k v = { c with cpu := upd c.cpu k { c.cpu k with pc := 65 } } := by
    step_simp hp prog_eq
  have hg : a.g.set "reg" ((a.cpu k).l "me") ((a.cpu k).l "a") = a.g := by
    funext w i
    simp only [Store.set_def]
    split
    · rename_i h; rw [h.1, h.2]; exact hreg.symm
    · rfl
  have ha : step FpuEntry.prog a k v = { a with cpu := upd a.cpu k { a.cpu k with pc := 53 + 1 } } := by
    step_simp hpa FpuEntry.prog_eq
    rw [hg]
  rw [hc, ha]
  refine Sys.ext' ?_ ?_ ?_
  · show rm.store c.g = rm.store a.g
    exact rel_g rm he
  rotate_left
  · funext t; exact rel_ctx rm he t
  funext i
  by_cases hik : i = k
  · subst hik
    simp only [RMap.absS, RMap.projS, upd_same]
    refine Cpu.ext' ?_ ?_ ?_
    · show phi 65 = 53 + 1
      decide
    · exact (rel_id rm he i).symm
    · exact (rel_locals rm he i).symm
  · simp only [RMap.absS, RMap.projS, upd_ne _ _ _ _ hik]; exact rel_cpu rm he i


theorem prog_none {p : Nat} (h : 70 ≤ p) : prog[p]? = none := by
  apply List.getElem?_eq_none; rw [prog_length]; exact h

/-- A step that is not a stutter is the eager program's step at the
mapped pc, given that at the skip the registers hold the area. -/
theorem sim_right {c a : Sys n} (k : Fin n) (v : Nat) (he : rm.absS c = rm.projS a)
    (hreg : (c.cpu k).pc = 60 → a.g "reg" ((a.cpu k).l "me") = (a.cpu k).l "a")
    (hlt : (c.cpu k).pc < 70) (hns : chkS (c.cpu k).pc = false) :
    rm.absS (step prog c k v) = rm.projS (step FpuEntry.prog a k v) := by
  have hcl := classes _ hlt
  simp only [Bool.or_eq_true, beq_iff_eq, hns, Bool.false_eq_true, false_or] at hcl
  rcases hcl with (((hm | hp) | hp) | hp) | hp
  · exact sim_match he hm
  · refine switch_rel rm he (sv := .var "self") (ld := .var "t") ?_ ?_ (by decide) (by decide) ?_
    · rw [hp, prog_eq]; rfl
    · rw [rel_pc rm he k, hp]; show FpuEntry.prog[9]? = _; rw [FpuEntry.prog_eq]; rfl
    · rw [hp]; decide
  · refine switch_rel rm he (sv := .var "self") (ld := .add (.var "me") (.lit 1)) ?_ ?_
      (by decide) (by decide) ?_
    · rw [hp, prog_eq]; rfl
    · rw [rel_pc rm he k, hp]; show FpuEntry.prog[24]? = _; rw [FpuEntry.prog_eq]; rfl
    · rw [hp]; decide
  · refine ctxinit_rel rm he (t := .var "u") (p0 := 25) (p0' := 25) ?_ ?_ (by decide) (by decide) ?_
    · rw [hp, prog_eq]; rfl
    · rw [rel_pc rm he k, hp]; show FpuEntry.prog[46]? = _; rw [FpuEntry.prog_eq]; rfl
    · rw [hp]; decide
  · exact sim_skip he hp (hreg hp)

/-- Every step of the lazy program is the eager program's step at the
mapped pc, or none. -/
theorem sim {c a : Sys n} (k : Fin n) (v : Nat) (he : rm.absS c = rm.projS a)
    (hreg : (c.cpu k).pc = 60 → a.g "reg" ((a.cpu k).l "me") = (a.cpu k).l "a") :
    rm.absS (step prog c k v) = rm.projS a ∨
      rm.absS (step prog c k v) = rm.projS (step FpuEntry.prog a k v) := by
  by_cases hlt : (c.cpu k).pc < 70
  · by_cases hs : chkS (c.cpu k).pc = true
    · exact Or.inl (sim_stutter he hs)
    · exact Or.inr (sim_right k v he hreg hlt (by simpa using hs))
  · left
    have hnone := prog_none (p := (c.cpu k).pc) (by omega)
    simp only [step, hnone]; exact he

/-- Where the lazy instruction does not drain the store buffer and is
not a stutter, the eager instruction it stands for does not drain
either. -/
theorem drain_tbl : ∀ p, p < 70 →
    (match prog[p]?, FpuEntry.prog[phi p]? with
     | some i, some ia => i.drains || !ia.drains || chkS p
     | _, _ => false) = true := by
  decide +kernel

/-! ## What the eager program's invariant says of a lazy state -/

theorem phi_tbl : ∀ p, p < 70 →
    ((phi p = 25 ↔ p = 25) ∧ (phi p = 26 ↔ p = 26)) ∧
    ((14 ≤ p ∧ p ≤ 65) → (14 ≤ phi p ∧ phi p ≤ 54)) ∧
    ((43 ≤ p ∧ p ≤ 51) → (42 ≤ phi p ∧ phi p ≤ 48)) ∧
    (((1 ≤ p ∧ p ≤ 24) ∨ 31 ≤ p) → ((1 ≤ phi p ∧ phi p ≤ 24) ∨ 31 ≤ phi p)) ∧
    (34 ≤ p → 34 ≤ phi p) := by
  decide +kernel

theorem phi_big {p : Nat} (h : 70 ≤ p) : phi p = p - 11 := by
  unfold phi
  repeat (first | omega | split)

section facts
-- every fact is called with the relation and the invariant, used or not
set_option linter.unusedSectionVars false
variable {c a : Sys n} (he : rm.absS c = rm.projS a) (hI : FpuEntry.Inv a)
include he hI

theorem cid (k : Fin n) : (c.cpu k).id = k.val := by
  rw [← rel_id rm he k]; exact hI.ids k

theorem cpc_lt (k : Fin n) : (c.cpu k).pc < 70 := by
  have h1 := (hI.cpu k).pcMax
  rw [rel_pc rm he k] at h1
  show (c.cpu k).pc < 70
  refine Nat.lt_of_not_le fun h => ?_
  have h2 : rm.φ (c.cpu k).pc = (c.cpu k).pc - 11 := phi_big h
  omega

theorem lself (k : Fin n) : (a.cpu k).l "self" = (c.cpu k).l "self" := rel_local rm he k (by decide)
theorem lu (k : Fin n) : (a.cpu k).l "u" = (c.cpu k).l "u" := rel_local rm he k (by decide)
theorem lme (k : Fin n) : (a.cpu k).l "me" = (c.cpu k).l "me" := rel_local rm he k (by decide)
theorem la (k : Fin n) : (a.cpu k).l "a" = (c.cpu k).l "a" := rel_local rm he k (by decide)
theorem lr (k : Fin n) : (a.cpu k).l "r" = (c.cpu k).l "r" := rel_local rm he k (by decide)
theorem lold (k : Fin n) : (a.cpu k).l "old" = (c.cpu k).l "old" := rel_local rm he k (by decide)
theorem lt (k : Fin n) : (a.cpu k).l "t" = (c.cpu k).l "t" := rel_local rm he k (by decide)
theorem lp (k : Fin n) : (a.cpu k).l "p" = (c.cpu k).l "p" := rel_local rm he k (by decide)
theorem wst (i : Nat) : a.g "st" i = c.g "st" i := rel_word rm he (by decide) i
theorem wreg (i : Nat) : a.g "reg" i = c.g "reg" i := rel_word rm he (by decide) i
theorem warea (i : Nat) : a.g "area" i = c.g "area" i := rel_word rm he (by decide) i
theorem wprev (i : Nat) : a.g "prev" i = c.g "prev" i := rel_word rm he (by decide) i

/-- Outside a fresh context's first two instructions, the thread a CPU
runs is `self`. -/
theorem arun (k : Fin n) (h25 : (c.cpu k).pc ≠ 25) (h26 : (c.cpu k).pc ≠ 26) :
    run (a.cpu k) = (c.cpu k).l "self" := by
  have ht := (phi_tbl _ (cpc_lt he hI k)).1
  have hpc := rel_pc rm he k
  have e : rm.φ (c.cpu k).pc = phi (c.cpu k).pc := rfl
  unfold run
  have h1 : ¬ ((a.cpu k).pc = 25 ∨ (a.cpu k).pc = 26) := by
    rw [hpc, e]; intro h; rcases h with h | h
    · exact h25 (ht.1.1 h)
    · exact h26 (ht.2.1 h)
  simp only [h1, false_and, ite_false]; exact lself he hI k

/-- A CPU at a worker pc runs a worker. -/
theorem worker_self (k : Fin n) (hpc : 14 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 65)
    (h25 : (c.cpu k).pc ≠ 25) (h26 : (c.cpu k).pc ≠ 26) : isWorker ((c.cpu k).l "self") := by
  have ht := (phi_tbl _ (cpc_lt he hI k)).2.1 hpc
  have hw := (hI.cpu k).workPc (by rw [rel_pc rm he k]; exact ht)
  rwa [arun he hI k h25 h26] at hw

/-- A CPU holds the worker it runs. -/
theorem self_holds (k : Fin n) (hw : isWorker ((c.cpu k).l "self"))
    (h25 : (c.cpu k).pc ≠ 25) (h26 : (c.cpu k).pc ≠ 26) : holds a k ((c.cpu k).l "self") := by
  have hr := arun he hI k h25 h26
  exact Or.inl (hr ▸ hI.run_st k (hr ▸ hw))

/-- A CPU holds the thread it is making. -/
theorem u_holds (k : Fin n) (hpc : 43 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 51) :
    holds a k ((c.cpu k).l "u") := by
  have ht := (phi_tbl _ (cpc_lt he hI k)).2.2.1 hpc
  have hcr : creating (a.cpu k) ((c.cpu k).l "u") :=
    ⟨lu he hI k, Or.inr (by rw [rel_pc rm he k]; exact ht)⟩
  exact Or.inr ⟨hI.crS k _ hcr, hcr⟩

theorem me_id (k : Fin n) (hpc : (1 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 24) ∨ 31 ≤ (c.cpu k).pc) :
    (c.cpu k).l "me" = k.val := by
  have ht := (phi_tbl _ (cpc_lt he hI k)).2.2.2.1 hpc
  have := (hI.cpu k).me (by rw [rel_pc rm he k]; exact ht)
  rw [lme he hI k, hI.ids k] at this; exact this

/-- The one thread whose `st` names a CPU at a worker pc is its
`self`. -/
theorem on_self (k : Fin n) (hpc : 14 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 65)
    (h25 : (c.cpu k).pc ≠ 25) (h26 : (c.cpu k).pc ≠ 26) {t : Nat}
    (ht : c.g "st" t = ON + k.val) : t = (c.cpu k).l "self" := by
  have hr := (phi_tbl _ (cpc_lt he hI k)).2.1 hpc
  have := hI.held_run k (τ := t) (by rw [wst he hI]; exact ht)
    (by rw [rel_pc rm he k]; show 14 ≤ phi (c.cpu k).pc ∧ phi (c.cpu k).pc ≤ 58
        exact ⟨hr.1, by have := hr.2; omega⟩)
  rw [this]; exact arun he hI k h25 h26

/-- The worker a CPU runs has `st` naming the CPU. -/
theorem self_on (k : Fin n) (hw : isWorker ((c.cpu k).l "self"))
    (h25 : (c.cpu k).pc ≠ 25) (h26 : (c.cpu k).pc ≠ 26) :
    c.g "st" ((c.cpu k).l "self") = ON + k.val := by
  have hr := arun he hI k h25 h26
  have := hI.run_st k (hr ▸ hw)
  rw [hr, wst he hI] at this; exact this

/-- The thread a CPU is making has `st` MAKING. -/
theorem u_making (k : Fin n) (hpc : 43 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 51) :
    c.g "st" ((c.cpu k).l "u") = MAKING := by
  have ht := (phi_tbl _ (cpc_lt he hI k)).2.2.1 hpc
  have hcr : creating (a.cpu k) ((c.cpu k).l "u") :=
    ⟨lu he hI k, Or.inr (by rw [rel_pc rm he k]; exact ht)⟩
  have := hI.crS k _ hcr
  rw [wst he hI] at this; exact this

/-- A saved context's pc, through the map. -/
theorem ctx_pc (τ : Nat) : phi (c.ctx τ).pc = (a.ctx τ).pc :=
  congrArg Ctxt.pc (rel_ctx rm he τ)

end facts

theorem phi_eq_25 {p : Nat} (h : phi p = 25) : p = 25 := by
  by_cases hlt : p < 70
  · exact (phi_tbl p hlt).1.1.1 h
  · rw [phi_big (by omega)] at h; omega

theorem phi_eq_10 {p : Nat} (h : phi p = 10) : p = 10 := by
  by_cases hlt : p ≤ 33
  · simpa [phi, hlt] using h
  · by_cases hlt' : p < 70
    · have := (phi_tbl p hlt').2.2.2.2 (by omega); omega
    · rw [phi_big (by omega)] at h; omega

/-! ## The owner and the mark: the invariant

`V` is what the skip relies on. `main`: if CPU `k`'s owner word names
`t` and `t`'s mark names `k`, and `t` is a thread (not free, not being
made), then `k`'s registers are `t`'s area, unless `t` is on `k`
between a write of the registers and the write that brings the other
side level (`dirtyPc`: from ring 3's instruction to the save, and in
the load). The per-CPU clauses say when the two words are known: a
worker from its return to its next save has both naming it (`own`);
the test's locals are the words (`oLoc`, `fLoc`); the mark is 0 from
its clear to the write of the area it guards (`cleared`), and a new
thread's until it is published (`clearedU`); in the load the owner is
set first (`owned`) and the registers are the area before the mark
is (`loaded`). -/

def dirtyPc (pc : Nat) : Prop := (16 ≤ pc ∧ pc ≤ 19) ∨ (62 ≤ pc ∧ pc ≤ 64)

def ownPc (pc : Nat) : Prop :=
  pc = 3 ∨ pc = 4 ∨ (14 ≤ pc ∧ pc ≤ 19) ∨ (58 ≤ pc ∧ pc ≤ 60) ∨ (65 ≤ pc ∧ pc ≤ 69)

structure VCpu (g : Store) (c : Cpu) : Prop where
  own : ownPc c.pc → isWorker (c.l "self") →
    g "owner" c.id = c.l "self" ∧ g "fcpu" (c.l "self") = c.id + 1
  oLoc : (c.pc = 56 ∨ c.pc = 57) → c.l "o" = g "owner" c.id
  fLoc : c.pc = 57 → c.l "f" = g "fcpu" (c.l "self")
  cleared : c.pc = 35 → g "fcpu" (c.l "self") = 0
  clearedU : (48 ≤ c.pc ∧ c.pc ≤ 51) → g "fcpu" (c.l "u") = 0
  owned : (62 ≤ c.pc ∧ c.pc ≤ 64) → g "owner" c.id = c.l "self"
  loaded : c.pc = 64 → g "reg" c.id = g "area" (c.l "self")
  /-- The boot context is the idle. -/
  boot : c.pc = 2 → c.l "self" = c.id + 1

structure V (s : Sys n) : Prop where
  cpu : ∀ k, VCpu s.g (s.cpu k)
  main : ∀ (k : Fin n) (t : Nat), s.g "owner" k.val = t → s.g "fcpu" t = k.val + 1 →
    s.g "st" t ≠ FREE → s.g "st" t ≠ MAKING →
    s.g "reg" k.val = s.g "area" t ∨ (s.g "st" t = ON + k.val ∧ dirtyPc (s.cpu k).pc)

/-- `VCpu` reads memory at this CPU's owner and registers, at its
thread's mark and area, and at the mark of the thread it is making. -/
theorem VCpu.congr {g g' : Store} {c : Cpu} (h : VCpu g c)
    (ho : g' "owner" c.id = g "owner" c.id) (hr : g' "reg" c.id = g "reg" c.id)
    (hfs : ((ownPc c.pc ∧ isWorker (c.l "self")) ∨ c.pc = 57 ∨ c.pc = 35) →
      g' "fcpu" (c.l "self") = g "fcpu" (c.l "self"))
    (hfu : (48 ≤ c.pc ∧ c.pc ≤ 51) → g' "fcpu" (c.l "u") = g "fcpu" (c.l "u"))
    (ha : c.pc = 64 → g' "area" (c.l "self") = g "area" (c.l "self")) : VCpu g' c where
  own := fun hp hw => by rw [ho, hfs (Or.inl ⟨hp, hw⟩)]; exact h.own hp hw
  oLoc := fun hp => by rw [ho]; exact h.oLoc hp
  fLoc := fun hp => by rw [hfs (Or.inr (Or.inl hp))]; exact h.fLoc hp
  cleared := fun hp => by rw [hfs (Or.inr (Or.inr hp))]; exact h.cleared hp
  clearedU := fun hp => by rw [hfu hp]; exact h.clearedU hp
  owned := fun hp => by rw [ho]; exact h.owned hp
  loaded := fun hp => by rw [hr, ha hp]; exact h.loaded hp
  boot := h.boot

/-- A store by `k` to its own owner or registers, or to the mark or
area of a thread it holds, is at a word no other CPU's clauses read. -/
theorem other_ok {c a : Sys n} (he : rm.absS c = rm.projS a) (hI : FpuEntry.Inv a) (hV : V c)
    (k c' : Fin n) (hck : c' ≠ k) (name : String) (i v : Nat)
    (h1 : name = "owner" ∨ name = "reg" → i = k.val)
    (h2 : name = "fcpu" ∨ name = "area" → holds a k i) :
    VCpu (c.g.set name i v) (c.cpu c') := by
  have hid := cid he hI c'
  have hne : (c.cpu c').id ≠ k.val := fun e => hck (Fin.ext (hid.symm.trans e))
  have hselfH : ((ownPc (c.cpu c').pc ∧ isWorker ((c.cpu c').l "self")) ∨ (c.cpu c').pc = 57 ∨
      (c.cpu c').pc = 35 ∨ (c.cpu c').pc = 64) → holds a c' ((c.cpu c').l "self") := by
    intro hh
    rcases hh with ⟨hp, hw⟩ | hp | hp | hp
    · unfold ownPc at hp
      exact self_holds he hI c' hw (by omega) (by omega)
    · exact self_holds he hI c' (worker_self he hI c' (by omega) (by omega) (by omega)) (by omega) (by omega)
    · exact self_holds he hI c' (worker_self he hI c' (by omega) (by omega) (by omega)) (by omega) (by omega)
    · exact self_holds he hI c' (worker_self he hI c' (by omega) (by omega) (by omega)) (by omega) (by omega)
  refine (hV.cpu c').congr ?_ ?_ ?_ ?_ ?_
  · simp only [Store.set_def]; split
    · rename_i h; exact absurd (h.2.trans (h1 (Or.inl h.1.symm))) hne
    · rfl
  · simp only [Store.set_def]; split
    · rename_i h; exact absurd (h.2.trans (h1 (Or.inr h.1.symm))) hne
    · rfl
  · intro hh; simp only [Store.set_def]; split
    · rename_i h
      have hs := hselfH (by rcases hh with hh | hh | hh <;> simp [hh])
      exact (holds_apart hI hck (h.2 ▸ hs) (h2 (Or.inl h.1.symm))).elim
    · rfl
  · intro hh; simp only [Store.set_def]; split
    · rename_i h
      have hs := u_holds he hI c' ⟨by omega, hh.2⟩
      exact (holds_apart hI hck (h.2 ▸ hs) (h2 (Or.inl h.1.symm))).elim
    · rfl
  · intro hh; simp only [Store.set_def]; split
    · rename_i h
      have hs := hselfH (Or.inr (Or.inr (Or.inr hh)))
      exact (holds_apart hI hck (h.2 ▸ hs) (h2 (Or.inr h.1.symm))).elim
    · rfl


/-- A step that changes only CPU `k`'s pc and locals, and words `V`
does not read. -/
theorem V.local {s : Sys n} (hV : V s) (k : Fin n) (c' : Cpu) (g' : Store) (ctx' : Nat → Ctxt)
    (ho : ∀ i, g' "owner" i = s.g "owner" i) (hf : ∀ i, g' "fcpu" i = s.g "fcpu" i)
    (hr : ∀ i, g' "reg" i = s.g "reg" i) (ha : ∀ i, g' "area" i = s.g "area" i)
    (hs : ∀ i, g' "st" i = s.g "st" i)
    (hk : VCpu s.g c')
    (hd : dirtyPc (s.cpu k).pc → dirtyPc c'.pc) :
    V { g := g', cpu := upd s.cpu k c', ctx := ctx' } := by
  constructor
  · intro j
    show VCpu g' (upd s.cpu k c' j)
    by_cases hjk : j = k
    · subst hjk; rw [upd_same]
      exact hk.congr (ho _) (hr _) (fun _ => hf _) (fun _ => hf _) (fun _ => ha _)
    · rw [upd_ne _ _ _ _ hjk]
      exact (hV.cpu j).congr (ho _) (hr _) (fun _ => hf _) (fun _ => hf _) (fun _ => ha _)
  · intro j t h1 h2 h3 h4
    show g' "reg" j.val = g' "area" t ∨ (g' "st" t = ON + j.val ∧ dirtyPc (upd s.cpu k c' j).pc)
    replace h1 : g' "owner" j.val = t := h1
    replace h2 : g' "fcpu" t = j.val + 1 := h2
    replace h3 : g' "st" t ≠ FREE := h3
    replace h4 : g' "st" t ≠ MAKING := h4
    rw [hr, ha, hs]
    rw [ho] at h1; rw [hf] at h2; rw [hs] at h3 h4
    rcases hV.main j t h1 h2 h3 h4 with h | ⟨hst, hdp⟩
    · exact Or.inl h
    · refine Or.inr ⟨hst, ?_⟩
      by_cases hjk : j = k
      · subst hjk; rw [upd_same]; exact hd hdp
      · rw [upd_ne _ _ _ _ hjk]; exact hdp

/-- A write of `st[x]` by a CPU not in a dirty window: the pairs that
name `x` are the caller's to argue. -/
theorem V.setSt {s : Sys n} (hV : V s) (k : Fin n) (c' : Cpu) (x nv : Nat)
    (hk : VCpu s.g c') (hnd : ¬ dirtyPc (s.cpu k).pc)
    (hx : ∀ j : Fin n, s.g "owner" j.val = x → s.g "fcpu" x = j.val + 1 → nv ≠ FREE →
      nv ≠ MAKING → s.g "reg" j.val = s.g "area" x) :
    V { g := s.g.set "st" x nv, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hst : ∀ c : Cpu, VCpu s.g c → VCpu (s.g.set "st" x nv) c := fun c h =>
    h.congr (by simp [Store.set_def]) (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
  constructor
  · intro j
    show VCpu (s.g.set "st" x nv) (upd s.cpu k c' j)
    by_cases hjk : j = k
    · subst hjk; rw [upd_same]; exact hst _ hk
    · rw [upd_ne _ _ _ _ hjk]; exact hst _ (hV.cpu j)
  · intro j t h1 h2 h3 h4
    show (s.g.set "st" x nv) "reg" j.val = (s.g.set "st" x nv) "area" t ∨
      ((s.g.set "st" x nv) "st" t = ON + j.val ∧ dirtyPc (upd s.cpu k c' j).pc)
    replace h1 : (s.g.set "st" x nv) "owner" j.val = t := h1
    replace h2 : (s.g.set "st" x nv) "fcpu" t = j.val + 1 := h2
    replace h3 : (s.g.set "st" x nv) "st" t ≠ FREE := h3
    replace h4 : (s.g.set "st" x nv) "st" t ≠ MAKING := h4
    simp only [Store.set_def] at h1 h2 h3 h4 ⊢
    simp at h1 h2 h3 h4 ⊢
    by_cases htx : t = x
    · subst htx; simp at h3 h4; left; exact hx j h1 h2 h3 h4
    · simp [htx] at h3 h4 ⊢
      rcases hV.main j t h1 h2 h3 h4 with h | ⟨hst', hdp⟩
      · exact Or.inl h
      · refine Or.inr ⟨hst', ?_⟩
        by_cases hjk : j = k
        · subst hjk; exact absurd hdp hnd
        · rw [upd_ne _ _ _ _ hjk]; exact hdp

/-- A store by `k` to a word of `V` other than `st`: the other CPUs'
clauses are untouched (`other_ok`), and the pairs are the caller's. -/
theorem V.store {c a : Sys n} (he : rm.absS c = rm.projS a) (hI : FpuEntry.Inv a) (hV : V c)
    (k : Fin n) (c' : Cpu) (name : String) (i v : Nat)
    (hname : name = "reg" ∨ name = "area" ∨ name = "owner" ∨ name = "fcpu")
    (h1 : name = "owner" ∨ name = "reg" → i = k.val)
    (h2 : name = "fcpu" ∨ name = "area" → holds a k i)
    (hk : VCpu (c.g.set name i v) c')
    (hmain : ∀ (j : Fin n) (t : Nat), (c.g.set name i v) "owner" j.val = t →
      (c.g.set name i v) "fcpu" t = j.val + 1 → c.g "st" t ≠ FREE → c.g "st" t ≠ MAKING →
      (c.g.set name i v) "reg" j.val = (c.g.set name i v) "area" t ∨
        (c.g "st" t = ON + j.val ∧ dirtyPc (if j = k then c'.pc else (c.cpu j).pc))) :
    V { g := c.g.set name i v, cpu := upd c.cpu k c', ctx := c.ctx } := by
  have hst : ∀ x, (c.g.set name i v) "st" x = c.g "st" x := by
    intro x; rcases hname with h | h | h | h <;> simp [Store.set_def, h]
  constructor
  · intro j
    show VCpu (c.g.set name i v) (upd c.cpu k c' j)
    by_cases hjk : j = k
    · subst hjk; rw [upd_same]; exact hk
    · rw [upd_ne _ _ _ _ hjk]; exact other_ok he hI hV k j hjk name i v h1 h2
  · intro j t g1 g2 g3 g4
    show (c.g.set name i v) "reg" j.val = (c.g.set name i v) "area" t ∨
      ((c.g.set name i v) "st" t = ON + j.val ∧ dirtyPc (upd c.cpu k c' j).pc)
    replace g3 : (c.g.set name i v) "st" t ≠ FREE := g3
    replace g4 : (c.g.set name i v) "st" t ≠ MAKING := g4
    rw [hst] at g3 g4 ⊢
    have := hmain j t g1 g2 g3 g4
    by_cases hjk : j = k
    · subst hjk; rw [upd_same]; simpa using this
    · rw [upd_ne _ _ _ _ hjk]; simpa [hjk] using this

/-- A pair `V.main` already has, across a step of `k` that leaves its
words alone: it stays, unless `k` leaves a dirty window. -/
theorem V.keep {c : Sys n} (hV : V c) (k : Fin n) (pc' : Nat) (j : Fin n) (t : Nat)
    (h1 : c.g "owner" j.val = t) (h2 : c.g "fcpu" t = j.val + 1)
    (h3 : c.g "st" t ≠ FREE) (h4 : c.g "st" t ≠ MAKING)
    (hd : j = k → c.g "st" t = ON + k.val → dirtyPc (c.cpu k).pc → dirtyPc pc') :
    c.g "reg" j.val = c.g "area" t ∨
      (c.g "st" t = ON + j.val ∧ dirtyPc (if j = k then pc' else (c.cpu j).pc)) := by
  rcases hV.main j t h1 h2 h3 h4 with h | ⟨hst, hdp⟩
  · exact Or.inl h
  · refine Or.inr ⟨hst, ?_⟩
    by_cases hjk : j = k
    · subst hjk; simp only [ite_true]; exact hd rfl hst hdp
    · simp only [hjk, ite_false]; exact hdp

/-! ## Every step keeps `V`

`vlocal` is a step that writes none of `V`'s words: it computes the
post-state, applies `V.local` and closes the stepping CPU's clauses
from its own at the known pc. The fifteen instructions that write a
word of `V` are argued one by one. The macros name the theorem's
variables, hence `hygiene false`. -/

set_option hygiene false in
macro "vk_facts " hp:ident : tactic =>
  `(tactic| (obtain ⟨hown, hoL, hfL, hcl, hclU, howned, hld, hboot⟩ := hV.cpu k
             simp only [$hp:ident, ownPc, hid] at hown hoL hfL hcl hclU howned hld hboot
             (try simp at hown hoL hfL hcl hclU howned hld hboot)))

set_option hygiene false in
macro "vk_close" : tactic =>
  `(tactic| (constructor <;> first
      | (intro hh; simp [ownPc] at hh; done)
      | (intro hh hw; simp [hid, upd_apply] at hw ⊢; exact hown hw)
      | (simp [*, upd_apply]; done)
      | (simp [*, upd_apply] <;> omega)))

set_option hygiene false in
macro "vfinish " hp:ident : tactic =>
  `(tactic| (refine V.local hV k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first
      | (intro i; rfl)
      | (intro i; simp [Store.set_def]; done)
      | (intro hd; simp [dirtyPc, $hp:ident] at hd ⊢; done)
      | vk_close))

set_option hygiene false in
macro "vlocal " hp:ident : tactic =>
  `(tactic| (vk_facts $hp; step_simp $hp prog_eq; vfinish $hp))

set_option hygiene false in
macro "vbranch " hp:ident hc:ident : tactic =>
  `(tactic| (vk_facts $hp; step_simp $hp prog_eq
             simp only [$hc:ident, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false]
             vfinish $hp))

theorem V_step {c a : Sys n} (he : rm.absS c = rm.projS a) (hI : FpuEntry.Inv a) (hV : V c)
    (k : Fin n) (v : Nat) : V (step prog c k v) := by
  have hid := cid he hI k
  pc_cases (c.cpu k).pc : 70 with hp
  · vlocal hp                                  -- 0
  · vlocal hp                                  -- 1
  · vk_facts hp; step_simp hp prog_eq                         -- 2  the boot context is no worker
    have hnw : ¬ isWorker ((c.cpu k).l "self") := by
      rw [hboot]; have := hI.small; have := k.isLt; unfold isWorker NCPU at *; omega
    refine V.local hV k _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) ?_ (by simp [dirtyPc, hp])
    constructor <;> first
      | (intro hh; simp [ownPc] at hh; done)
      | (intro hh hw; simp [upd_apply] at hw; exact absurd hw hnw)
  · vlocal hp                                  -- 3
  · by_cases hd : (c.cpu k).l "self" = (c.cpu k).l "me" + 1   -- 4
    · vbranch hp hd
    · vbranch hp hd
  · vlocal hp                                  -- 5
  · vlocal hp                                  -- 6
  · by_cases h1 : c.g "st" ((c.cpu k).l "t") = 1              -- 7  the claim
    · vk_facts hp; step_simp hp prog_eq; simp only [h1, ite_true]
      refine V.setSt hV k _ _ _ ?_ (by simp [dirtyPc, hp]) ?_
      · vk_close
      · intro j ho hf _ _
        rcases hV.main j _ ho hf (by rw [h1]; decide) (by rw [h1]; decide) with h | ⟨hst, _⟩
        · exact h
        · rw [h1] at hst; unfold ON at hst; omega
    · vk_facts hp; step_simp hp prog_eq; simp only [h1, ite_false]; vfinish hp
  · by_cases hold : (c.cpu k).l "old" = 1                     -- 8
    · vbranch hp hold
    · vbranch hp hold
  · vk_facts hp                                               -- 9  the switch to the worker
    have hpa : (a.cpu k).pc = 9 := by rw [rel_pc rm he k, hp]; rfl
    have hpre := (hI.prepO k ((a.cpu k).l "t") (Or.inl ⟨rfl, Or.inr hpa⟩)).1
    have htw := (hI.cpu k).tWorker (by omega)
    have hidle := (hI.cpu k).idlePc (by omega)
    rw [arun he hI k (by omega) (by omega), hI.ids k] at hidle
    rw [lt he hI] at hpre htw
    have hne : (c.cpu k).l "t" ≠ (c.cpu k).l "self" := fun e => by
      rw [e, hidle] at htw; have := hI.small; have := k.isLt; unfold isWorker NCPU at *; omega
    have hpc : (c.ctx ((c.cpu k).l "t")).pc = 25 := phi_eq_25 ((ctx_pc he hI _).trans hpre)
    step_simp hp prog_eq
    simp only [upd_ne _ _ _ _ hne]
    refine V.local hV k _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) ?_ (by simp [dirtyPc, hp])
    constructor <;> (intro hh; simp only [hpc] at hh; simp [ownPc] at hh)
  · vlocal hp                                  -- 10
  · vk_facts hp                                               -- 11 the publish
    have hpa : (a.cpu k).pc = 11 := by rw [rel_pc rm he k, hp]; rfl
    have hst := hI.ownS k _ (Or.inr (Or.inr (Or.inr ⟨hpa, rfl⟩)))
    rw [wst he hI, lp he hI] at hst
    step_simp hp prog_eq
    refine V.setSt hV k _ _ _ ?_ (by simp [dirtyPc, hp]) ?_
    · vk_close
    · intro j ho hf _ _
      rcases hV.main j _ ho hf (by rw [hst]; unfold ON FREE; omega)
        (by rw [hst]; unfold ON MAKING; omega) with h | ⟨hst', hdp⟩
      · exact h
      · have hjk : j = k := Fin.ext (by rw [hst] at hst'; omega)
        subst hjk; simp [dirtyPc, hp] at hdp
  · vlocal hp                                  -- 12
  · vk_facts hp; step_simp hp prog_eq                         -- 13 the idle is no worker
    have hnw : ¬ isWorker ((c.cpu k).l "self") := by
      have h1 := (hI.cpu k).idlePc (by rw [rel_pc rm he k, hp]; decide)
      rw [arun he hI k (by omega) (by omega), hI.ids k] at h1
      rw [h1]; have := hI.small; have := k.isLt; unfold isWorker NCPU at *; omega
    refine V.local hV k _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) ?_ (by simp [dirtyPc, hp])
    constructor <;> first
      | (intro hh; simp [ownPc] at hh; done)
      | (intro hh hw; exact absurd hw hnw)
  · vlocal hp                                  -- 14
  · vk_facts hp                                               -- 15 ring 3 writes the registers
    have hme := me_id he hI k (Or.inl ⟨by omega, by omega⟩)
    have hw := worker_self he hI k ⟨by omega, by omega⟩ (by omega) (by omega)
    have hst := self_on he hI k hw (by omega) (by omega)
    obtain ⟨ho, hf⟩ := hown hw
    step_simp hp prog_eq
    refine V.store he hI hV k _ _ _ _ (by simp) (fun _ => hme) (by simp) ?_ ?_
    · constructor <;> first
        | (intro hh; simp [ownPc] at hh; done)
        | (intro _ _; simp [Store.set_def, hid]; exact ⟨ho, hf⟩)
    · intro j t g1 g2 g3 g4
      simp [Store.set_def] at g1 g2 ⊢
      by_cases hjk : j = k
      · subst hjk
        have hts : t = (c.cpu j).l "self" := g1.symm.trans ho
        subst hts; right; exact ⟨hst, by simp [dirtyPc]⟩
      · have hne : ¬ (j.val = (c.cpu k).l "me") := fun e => hjk (Fin.ext (e.trans hme))
        simp only [hne, ite_false]
        exact V.keep hV k _ j t g1 g2 g3 g4 (fun e => absurd e hjk)
  · vlocal hp                                  -- 16
  · vlocal hp                                  -- 17
  · vlocal hp                                  -- 18
  · vk_facts hp                                               -- 19 the save
    have hpa : (a.cpu k).pc = 19 := by rw [rel_pc rm he k, hp]; rfl
    have hr := (hI.cpu k).rLoc hpa
    rw [lr he hI, hI.ids k, wreg he hI] at hr
    have hw := worker_self he hI k ⟨by omega, by omega⟩ (by omega) (by omega)
    have hh := self_holds he hI k hw (by omega) (by omega)
    obtain ⟨ho, hf⟩ := hown hw
    step_simp hp prog_eq
    refine V.store he hI hV k _ _ _ _ (by simp) (by simp) (fun _ => hh) ?_ ?_
    · constructor <;> first
        | (intro hh; simp [ownPc] at hh; done)
        | (simp [Store.set_def]; done)
    · intro j t g1 g2 g3 g4
      simp [Store.set_def] at g1 g2 ⊢
      by_cases hts : t = (c.cpu k).l "self"
      · subst hts
        have hjk : j = k := Fin.ext (by rw [hf] at g2; omega)
        subst hjk; left; simp [hr]
      · simp only [hts, ite_false]
        refine V.keep hV k _ j t g1 g2 g3 g4 (fun _ hst _ => ?_)
        exact absurd (on_self he hI k ⟨by omega, by omega⟩ (by omega) (by omega) hst) hts
  · vlocal hp                                  -- 20
  · vlocal hp                                  -- 21
  · by_cases hop : (c.cpu k).l "op" = 2                       -- 22
    · vbranch hp hop
    · vbranch hp hop
  · vlocal hp                                  -- 23
  · vk_facts hp                                               -- 24 the switch to the idle
    have hme := me_id he hI k (Or.inl ⟨by omega, by omega⟩)
    have hw := worker_self he hI k ⟨by omega, by omega⟩ (by omega) (by omega)
    have hwa : isWorker (run (a.cpu k)) := by
      rw [arun he hI k (by omega) (by omega)]; exact hw
    have hidle := (hI.idle k hwa).1
    have hne : (c.cpu k).l "me" + 1 ≠ (c.cpu k).l "self" := fun e => by
      rw [← e, hme] at hw; have := hI.small; have := k.isLt; unfold isWorker NCPU at *; omega
    have hpc : (c.ctx ((c.cpu k).l "me" + 1)).pc = 10 := by
      rw [hme]; exact phi_eq_10 ((ctx_pc he hI _).trans hidle)
    step_simp hp prog_eq
    simp only [upd_ne _ _ _ _ hne]
    refine V.local hV k _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) ?_ (by simp [dirtyPc, hp])
    constructor <;> (intro hh; simp only [hpc] at hh; simp [ownPc] at hh)
  · by_cases hf : (c.cpu k).l "fresh" = 1                     -- 25
    · vbranch hp hf
    · vbranch hp hf
  · vlocal hp                                  -- 26
  · vlocal hp                                  -- 27
  · vlocal hp                                  -- 28
  · vlocal hp                                  -- 29
  · vlocal hp                                  -- 30
  · vlocal hp                                  -- 31
  · by_cases hop : (c.cpu k).l "op" = 1                       -- 32
    · vbranch hp hop
    · vbranch hp hop
  · vlocal hp                                  -- 33
  · vk_facts hp                                               -- 34 the mark cleared (exec)
    have hw := worker_self he hI k ⟨by omega, by omega⟩ (by omega) (by omega)
    have hh := self_holds he hI k hw (by omega) (by omega)
    step_simp hp prog_eq
    refine V.store he hI hV k _ _ _ _ (by simp) (by simp) (fun _ => hh) ?_ ?_
    · constructor <;> first
        | (intro hh; simp [ownPc] at hh; done)
        | (simp [Store.set_def]; done)
    · intro j t g1 g2 g3 g4
      simp [Store.set_def] at g1 g2 ⊢
      by_cases hts : t = (c.cpu k).l "self"
      · simp [hts] at g2
      · simp [hts] at g2
        exact V.keep hV k _ j t g1 g2 g3 g4 (fun _ _ hd => by simp [dirtyPc, hp] at hd)
  · vk_facts hp                                               -- 35 the area written (exec)
    have hw := worker_self he hI k ⟨by omega, by omega⟩ (by omega) (by omega)
    have hh := self_holds he hI k hw (by omega) (by omega)
    step_simp hp prog_eq
    refine V.store he hI hV k _ _ _ _ (by simp) (by simp) (fun _ => hh) ?_ ?_
    · constructor <;> first
        | (intro hh; simp [ownPc] at hh; done)
        | (simp [Store.set_def]; done)
    · intro j t g1 g2 g3 g4
      simp [Store.set_def] at g1 g2 ⊢
      by_cases hts : t = (c.cpu k).l "self"
      · rw [hts, hcl] at g2; omega
      · simp only [hts, ite_false]
        exact V.keep hV k _ j t g1 g2 g3 g4 (fun _ _ hd => by simp [dirtyPc, hp] at hd)
  · vlocal hp                                  -- 36
  · vlocal hp                                  -- 37
  · by_cases hop : (c.cpu k).l "op" = 3                       -- 38
    · vbranch hp hop
    · vbranch hp hop
  · vlocal hp                                  -- 39
  · vlocal hp                                  -- 40
  · by_cases h0 : c.g "st" ((c.cpu k).l "u") = 0              -- 41 the claim of a free thread
    · vk_facts hp; step_simp hp prog_eq; simp only [h0, ite_true]
      refine V.setSt hV k _ _ _ ?_ (by simp [dirtyPc, hp]) ?_
      · vk_close
      · intro j _ _ _ h4; exact absurd rfl h4
    · vk_facts hp; step_simp hp prog_eq; simp only [h0, ite_false]; vfinish hp
  · by_cases hold : (c.cpu k).l "old" = 0                     -- 42
    · vbranch hp hold
    · vbranch hp hold
  · vk_facts hp                                               -- 43 the mark cleared (clone)
    have hw := worker_self he hI k ⟨by omega, by omega⟩ (by omega) (by omega)
    have hh := self_holds he hI k hw (by omega) (by omega)
    step_simp hp prog_eq
    refine V.store he hI hV k _ _ _ _ (by simp) (by simp) (fun _ => hh) ?_ ?_
    · constructor <;> first
        | (intro hh; simp [ownPc] at hh; done)
        | (simp [Store.set_def]; done)
    · intro j t g1 g2 g3 g4
      simp [Store.set_def] at g1 g2 ⊢
      by_cases hts : t = (c.cpu k).l "self"
      · simp [hts] at g2
      · simp [hts] at g2
        exact V.keep hV k _ j t g1 g2 g3 g4 (fun _ _ hd => by simp [dirtyPc, hp] at hd)
  · vlocal hp                                  -- 44
  · vk_facts hp                                               -- 45 the new thread's area written
    have hh := u_holds he hI k ⟨by omega, by omega⟩
    have hmk := u_making he hI k ⟨by omega, by omega⟩
    step_simp hp prog_eq
    refine V.store he hI hV k _ _ _ _ (by simp) (by simp) (fun _ => hh) ?_ ?_
    · constructor <;> first
        | (intro hh; simp [ownPc] at hh; done)
        | (simp [Store.set_def]; done)
    · intro j t g1 g2 g3 g4
      simp [Store.set_def] at g1 g2 ⊢
      by_cases hts : t = (c.cpu k).l "u"
      · rw [hts] at g4; exact absurd hmk g4
      · simp only [hts, ite_false]
        exact V.keep hV k _ j t g1 g2 g3 g4 (fun _ _ hd => by simp [dirtyPc, hp] at hd)
  · vlocal hp                                  -- 46
  · vk_facts hp                                               -- 47 the new thread's mark cleared
    have hh := u_holds he hI k ⟨by omega, by omega⟩
    step_simp hp prog_eq
    refine V.store he hI hV k _ _ _ _ (by simp) (by simp) (fun _ => hh) ?_ ?_
    · constructor <;> first
        | (intro hh; simp [ownPc] at hh; done)
        | (simp [Store.set_def]; done)
    · intro j t g1 g2 g3 g4
      simp [Store.set_def] at g1 g2 ⊢
      by_cases hts : t = (c.cpu k).l "u"
      · simp [hts] at g2
      · simp [hts] at g2
        exact V.keep hV k _ j t g1 g2 g3 g4 (fun _ _ hd => by simp [dirtyPc, hp] at hd)
  · vlocal hp                                  -- 48
  · vlocal hp                                  -- 49
  · vlocal hp                                  -- 50
  · vk_facts hp; step_simp hp prog_eq                         -- 51 the publish of a new thread
    refine V.setSt hV k _ _ _ ?_ (by simp [dirtyPc, hp]) ?_
    · vk_close
    · intro j _ hf _ _; rw [hclU] at hf; omega
  · vlocal hp                                  -- 52
  · vlocal hp                                  -- 53
  · vlocal hp                                  -- 54
  · vlocal hp                                  -- 55
  · vlocal hp                                  -- 56
  · vk_facts hp                                               -- 57 the test
    by_cases hc : (c.cpu k).l "o" = (c.cpu k).l "self" ∧ (c.cpu k).l "f" = (c.cpu k).id + 1
    · have hcb : ((c.cpu k).l "o" == (c.cpu k).l "self" && (c.cpu k).l "f" == (c.cpu k).id + 1) = true := by
        simp [hc.1, hc.2]
      step_simp hp prog_eq; simp only [hcb, ↓reduceIte]
      refine V.local hV k _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) ?_ (by simp [dirtyPc, hp])
      constructor <;> first
        | (intro hh; simp [ownPc] at hh; done)
        | (intro _ _; simp only [hid]; rw [← hoL, ← hfL, hc.1, hc.2, hid]; exact ⟨rfl, rfl⟩)
    · have hcb : ((c.cpu k).l "o" == (c.cpu k).l "self" && (c.cpu k).l "f" == (c.cpu k).id + 1) = false :=
        Bool.eq_false_iff.2 (fun h => hc (by simpa using h))
      step_simp hp prog_eq; simp only [hcb, Bool.false_eq_true, ↓reduceIte]
      refine V.local hV k _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) ?_ (by simp [dirtyPc, hp])
      constructor <;> (intro hh; simp [ownPc] at hh)
  · vlocal hp                                  -- 58
  · vlocal hp                                  -- 59
  · vlocal hp                                  -- 60
  · vk_facts hp                                               -- 61 the owner set
    have hw := worker_self he hI k ⟨by omega, by omega⟩ (by omega) (by omega)
    have hst := self_on he hI k hw (by omega) (by omega)
    step_simp hp prog_eq
    refine V.store he hI hV k _ _ _ _ (by simp) (fun _ => hid) (by simp) ?_ ?_
    · constructor <;> first
        | (intro hh; simp [ownPc] at hh; done)
        | (simp [Store.set_def]; done)
    · intro j t g1 g2 g3 g4
      simp [Store.set_def, hid] at g1 g2 ⊢
      by_cases hjk : j = k
      · subst hjk; simp at g1
        subst g1; right; exact ⟨hst, by simp [dirtyPc]⟩
      · have hne : ¬ (j.val = k.val) := fun e => hjk (Fin.ext e)
        simp only [hne, ite_false] at g1
        exact V.keep hV k _ j t g1 g2 g3 g4 (fun e => absurd e hjk)
  · vlocal hp                                               -- 62
  · vk_facts hp                                               -- 63 the load
    have hpa : (a.cpu k).pc = 53 := by rw [rel_pc rm he k, hp]; rfl
    have ha := (hI.cpu k).aLoc (Or.inl hpa)
    rw [la he hI, arun he hI k (by omega) (by omega), warea he hI] at ha
    have hme := me_id he hI k (Or.inr (by omega))
    have hw := worker_self he hI k ⟨by omega, by omega⟩ (by omega) (by omega)
    have hst := self_on he hI k hw (by omega) (by omega)
    step_simp hp prog_eq
    refine V.store he hI hV k _ _ _ _ (by simp) (fun _ => hme) (by simp) ?_ ?_
    · constructor <;> first
        | (intro hh; simp [ownPc] at hh; done)
        | (simp [Store.set_def, hid, hme, howned, ha]; done)
    · intro j t g1 g2 g3 g4
      simp [Store.set_def] at g1 g2 ⊢
      by_cases hjk : j = k
      · subst hjk
        have hts : t = (c.cpu j).l "self" := g1.symm.trans howned
        subst hts; right; exact ⟨hst, by simp [dirtyPc]⟩
      · have hne : ¬ (j.val = (c.cpu k).l "me") := fun e => hjk (Fin.ext (e.trans hme))
        simp only [hne, ite_false]
        exact V.keep hV k _ j t g1 g2 g3 g4 (fun e => absurd e hjk)
  · vk_facts hp                                               -- 64 the mark set
    have hw := worker_self he hI k ⟨by omega, by omega⟩ (by omega) (by omega)
    have hh := self_holds he hI k hw (by omega) (by omega)
    step_simp hp prog_eq
    refine V.store he hI hV k _ _ _ _ (by simp) (by simp) (fun _ => hh) ?_ ?_
    · constructor <;> first
        | (intro hh; simp [ownPc] at hh; done)
        | (intro _ _; simp [Store.set_def, hid]; exact howned)
    · intro j t g1 g2 g3 g4
      simp [Store.set_def, hid] at g1 g2 ⊢
      by_cases hts : t = (c.cpu k).l "self"
      · subst hts; simp at g2
        have hjk : j = k := Fin.ext g2.symm
        subst hjk; left; exact hld
      · simp only [hts, ite_false] at g2
        refine V.keep hV k _ j t g1 g2 g3 g4 (fun _ hst _ => ?_)
        exact absurd (on_self he hI k ⟨by omega, by omega⟩ (by omega) (by omega) hst) hts
  · vlocal hp                                  -- 65
  · vlocal hp                                  -- 66
  · vlocal hp                                  -- 67
  · by_cases h1 : c.g "st" ((c.cpu k).l "t") = 1              -- 68 the reap
    · vk_facts hp; step_simp hp prog_eq; simp only [h1, ite_true]
      refine V.setSt hV k _ _ _ ?_ (by simp [dirtyPc, hp]) ?_
      · vk_close
      · intro j _ _ h3 _; exact absurd rfl h3
    · vk_facts hp; step_simp hp prog_eq; simp only [h1, ite_false]; vfinish hp
  · vlocal hp                                  -- 69
  · have hnone := prog_none (p := (c.cpu k).pc) (by omega)
    simp only [step, hnone]; exact hV


/-! ## The refinement -/

theorem V_init (n : Nat) : V (init0 n) where
  cpu := fun k => by
    constructor <;> (intro hh; simp [init0, initAt, ownPc] at hh)
  main := fun k t _ h2 _ _ => by
    simp [init0, initAt] at h2

theorem rel_init (n : Nat) : rm.absS (init0 n) = rm.projS (init0 n) := by
  refine Sys.ext' rfl ?_ ?_
  · funext i; rfl
  · funext t
    show rm.absT ((init0 n).ctx t) = rm.projT ((init0 n).ctx t)
    simp only [init0, initAt]
    split <;> rfl

/-- At the skip the registers are the area: what the eager program's
load would store is there already. -/
theorem skip_sound {c a : Sys n} (he : rm.absS c = rm.projS a) (hI : FpuEntry.Inv a) (hV : V c)
    (k : Fin n) (hp : (c.cpu k).pc = 60) :
    c.g "reg" k.val = c.g "area" ((c.cpu k).l "self") := by
  have hid := cid he hI k
  have hw := worker_self he hI k ⟨by omega, by omega⟩ (by omega) (by omega)
  have hst := self_on he hI k hw (by omega) (by omega)
  obtain ⟨ho, hf⟩ := (hV.cpu k).own (by simp [ownPc, hp]) hw
  rw [hid] at ho hf
  rcases hV.main k _ ho hf (by rw [hst]; unfold ON FREE; omega)
    (by rw [hst]; unfold ON MAKING; omega) with h | ⟨_, hd⟩
  · exact h
  · simp [dirtyPc, hp] at hd

/-- The same, as the eager program's state has it: the store its load
would make changes nothing. -/
theorem skip_reg {c a : Sys n} (he : rm.absS c = rm.projS a) (hI : FpuEntry.Inv a) (hV : V c)
    (k : Fin n) (hp : (c.cpu k).pc = 60) :
    a.g "reg" ((a.cpu k).l "me") = (a.cpu k).l "a" := by
  have hpa : (a.cpu k).pc = 53 := by rw [rel_pc rm he k, hp]; rfl
  have h1 := (hI.cpu k).aLoc (Or.inl hpa)
  have h2 := (hI.cpu k).me (Or.inr (by omega))
  rw [arun he hI k (by omega) (by omega), warea he hI] at h1
  rw [h2, hI.ids k, wreg he hI, h1]
  exact skip_sound he hI hV k hp

/-- **The second refinement.** Every state the lazy program reaches
projects to a state the eager program reaches: the same registers,
areas, ghosts and thread states, each CPU at the eager instruction
its pc maps to. The eager program is the specification; `V` is what
makes the skipped load a step of it. -/
theorem lazy_refines (hn : n ≤ NCPU) {c : Sys n} (h : Reach prog (init0 n) c) :
    ∃ a, Reach FpuEntry.prog (init0 n) a ∧ rm.absS c = rm.projS a ∧ V c := by
  induction h with
  | refl => exact ⟨init0 n, Reach.refl, rel_init n, V_init n⟩
  | next k v _ ih =>
    obtain ⟨a, ha, he, hV⟩ := ih
    have hI := (abs_reach hn ha).1
    have hV' := V_step he hI hV k v
    rcases sim k v he (skip_reg he hI hV k) with e | e
    · exact ⟨a, ha, e, hV'⟩
    · exact ⟨_, Reach.next k v ha, e, hV'⟩

/-! ## The theorems, of the lazy program -/

/-- The pcs at which a worker of the lazy program is in ring 3, or
past the test or the load and about to leave. -/
def ring3 (pc : Nat) : Prop :=
  pc = 3 ∨ pc = 4 ∨ pc = 14 ∨ pc = 15 ∨ pc = 17 ∨ (65 ≤ pc ∧ pc ≤ 69)

theorem ring3_phi {p : Nat} (h : ring3 p) : FpuEntry.ring3 (phi p) := by
  unfold ring3 at h
  have hlt : p < 70 := by omega
  have key : ∀ q, q < 70 → (q = 3 ∨ q = 4 ∨ q = 14 ∨ q = 15 ∨ q = 17 ∨ (65 ≤ q ∧ q ≤ 69)) →
      (phi q = 3 ∨ phi q = 4 ∨ phi q = 14 ∨ phi q = 15 ∨ phi q = 17 ∨ phi q = 54 ∨
        (55 ≤ phi q ∧ phi q ≤ 58)) := by decide +kernel
  exact key p hlt h

/-- A thread in ring 3 has its own registers, on whichever CPU,
whatever ran between, loaded there or found there. -/
theorem user_registers_lazy (hn : n ≤ NCPU) {c : Sys n} (h : Reach prog (init0 n) c) (k : Fin n)
    (hpc : ring3 (c.cpu k).pc) (hw : isWorker ((c.cpu k).l "self")) :
    c.g "reg" k.val = c.g "val" ((c.cpu k).l "self") := by
  obtain ⟨a, ha, he, _⟩ := lazy_refines hn h
  have hI := (abs_reach hn ha).1
  have h25 : (c.cpu k).pc ≠ 25 ∧ (c.cpu k).pc ≠ 26 := by unfold ring3 at hpc; omega
  have hr := arun he hI k h25.1 h25.2
  have := user_registers_prog hn ha k (by rw [rel_pc rm he k]; exact ring3_phi hpc) (hr ▸ hw)
  rw [hr, wreg he hI, rel_word rm he (by decide)] at this
  exact this

/-- A thread in the kernel after its save has its registers in its
area: what clone and a signal frame copy. -/
theorem area_is_state_lazy (hn : n ≤ NCPU) {c : Sys n} (h : Reach prog (init0 n) c) (k : Fin n)
    (hpc : 20 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 63 ∧ (c.cpu k).pc ≠ 36)
    (h25 : (c.cpu k).pc ≠ 25 ∧ (c.cpu k).pc ≠ 26) :
    c.g "area" ((c.cpu k).l "self") = c.g "val" ((c.cpu k).l "self") := by
  obtain ⟨a, ha, he, _⟩ := lazy_refines hn h
  have hI := (abs_reach hn ha).1
  have hr := arun he hI k h25.1 h25.2
  have key : ∀ q, q < 70 → (20 ≤ q ∧ q ≤ 63 ∧ ¬ q = 36) →
      (20 ≤ phi q ∧ phi q ≤ 53 ∧ ¬ phi q = 35) := by
    decide +kernel
  have := area_is_state_prog hn ha k (by
    rw [rel_pc rm he k]; exact key _ (by omega) hpc)
  rw [hr, warea he hI, rel_word rm he (by decide)] at this
  exact this

/-- info: 'Arch.FpuLazy.lazy_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lazy_refines

/-- info: 'Arch.FpuLazy.user_registers_lazy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms user_registers_lazy

end Arch.FpuLazy
