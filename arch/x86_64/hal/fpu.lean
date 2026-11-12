-- Copyright 2026 Pebblebed Management Company, LLC.

/-!
# arch/x86_64/hal/fpu.lean

The user floating-point state, as an abstract machine. This file is
the specification hal/fpu.c and the entry code (hal/entry.S,
hal/user_entry.S, hal/trap.c, hal/user.c) are written against;
nothing here emits C. PLAN.md, item 12. (The machine's steps are the
scheme that saves at every entry, which hal/fpu_entry.lean's program
refines. Since 2026-11-12 the C defers the save to the switch,
hal/fpu_defer.lean: of that program the theorems below,
`user_registers` and `val_step`, are proved directly, with the
thread's state in the registers of the CPU that holds it where this
machine has it in the area.)

## The machine

Each CPU has one set of floating-point registers (`reg c`: x87, SSE
and MXCSR, taken whole as a value). Each thread has a save area
(`area t`). A thread is in one of these phases:

* `free`: not a thread yet;
* `user c`: running in ring 3 on CPU `c`;
* `kernel saved on`: in the kernel, having saved its registers since
  it crossed (`saved`) or not, and running on a CPU (`on = some c`)
  or switched out (`on = none`);
* `loaded c`: on `c`, its area loaded into the registers, about to
  cross to ring 3.

The steps are the ones the code has: ring 3 computes (`compute`,
any new value); a crossing into the kernel (`enter`: an interrupt, an
exception or a syscall); FXSAVE64 into the thread's area (`save`); a
switch out and a switch in on any idle CPU, which is also migration
(`switchOut`, `switchIn`); a write of the area by the thread's own
call (`store`: exec's reset, rt_sigreturn's image); clone's copy to a
new thread (`spawn`); the thread's end (`exit`: it is free, and its
area and ghost are whatever the next use of its record finds there);
FXRSTOR64 from the area (`load`); and the crossing back (`leave`).

Two rules are in the shape of the steps, and are what the code must
keep by masking interrupts:

1. no switch between `enter` and `save`: `switchOut` wants
   `saved = true`;
2. no switch between `load` and `leave`: a `loaded` thread has only
   `leave`.

What the kernel's own code does to the registers is nothing: it is
compiled without them, so no step but `compute` and `load` writes
`reg`. That, and the two rules, are the axiom entries of
arch/x86_64/INVARIANTS.md ("hal/fpu.c").

`val t` is a ghost: the registers thread `t` logically has, set by
its own `compute` in ring 3 and by a `store` or `spawn` naming it.

## The theorems

* `user_registers`: in every reachable state a thread in ring 3 on
  `c` has `reg c = val t`: it returned with the registers it entered
  with (or the ones its own exec or rt_sigreturn asked for), on
  whichever CPU, however many times it was switched out or moved.
* `area_is_state`: a thread in the kernel after its save has
  `area t = val t`: what a signal frame or clone copies from the
  area is the thread's registers.
* `val_step`: the specification. `val` is a register file of each
  thread's own: a step changes it only by the thread's own
  instruction in ring 3, its own request in the kernel (exec,
  rt_sigreturn), its making (the maker's registers) or its end.
  With `user_registers`: at every instruction of `t` in ring 3 the
  registers are what `t` last left there, or what it was made with.
* `val_changes`: a step changes `val t` only when `t` is in ring 3,
  is in the kernel after its save, is free, or ends at that step;
  with `user_registers`, no thread ever sees another's registers.
* `lax_breaks`: rule 1 is needed. With a switch allowed before the
  save, two threads on one CPU reach a state where one is in ring 3
  holding the other's registers. This is the bug the syscall path
  had (it unmasked before the save; PLAN.md, item 12).

## Not here

Nothing records whether the registers changed since the load or
which thread's state a CPU holds: the save and the load are
unconditional. A lazy scheme is a refinement of this machine and is
owed. XSAVE's larger state is the same machine with a larger value.
The link from these steps to the instructions of the entry code is
by reading, not by proof.
-/

namespace Fpu

/-- `f` with `a` sent to `b`. -/
def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β :=
  fun x => if x = a then b else f x

theorem upd_apply {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) (x : α) :
    upd f a b x = if x = a then b else f x := rfl

@[simp] theorem upd_same {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) :
    upd f a b a = b := by simp [upd]

@[simp] theorem upd_other {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) (x : α)
    (h : x ≠ a) : upd f a b x = f x := by simp [upd, h]

/-- Where a thread is. -/
inductive Phase (Cpu : Type) where
  | free
  | user (c : Cpu)
  | kernel (saved : Bool) (on : Option Cpu)
  | loaded (c : Cpu)
  deriving DecidableEq

/-- The CPU a thread occupies, if any. -/
def Phase.cpu {Cpu : Type} : Phase Cpu → Option Cpu
  | .free => none
  | .user c => some c
  | .kernel _ on => on
  | .loaded c => some c

structure St (Cpu Thread Val : Type) where
  /-- The floating-point registers of each CPU. -/
  reg : Cpu → Val
  /-- Each thread's save area. -/
  area : Thread → Val
  phase : Thread → Phase Cpu
  /-- Ghost: the registers each thread logically has. -/
  val : Thread → Val

set_option linter.unusedSectionVars false

variable {Cpu Thread Val : Type} [DecidableEq Cpu] [DecidableEq Thread]

/-- The steps. `lax` allows a switch before the save; the code's
machine is `Step False`. -/
inductive Step (lax : Prop) (s : St Cpu Thread Val) : St Cpu Thread Val → Prop
  | compute (t : Thread) (c : Cpu) (v : Val) (h : s.phase t = .user c) :
      Step lax s { s with reg := upd s.reg c v, val := upd s.val t v }
  | enter (t : Thread) (c : Cpu) (h : s.phase t = .user c) :
      Step lax s { s with phase := upd s.phase t (.kernel false (some c)) }
  | save (t : Thread) (c : Cpu) (h : s.phase t = .kernel false (some c)) :
      Step lax s { s with area := upd s.area t (s.reg c),
                          phase := upd s.phase t (.kernel true (some c)) }
  | switchOut (t : Thread) (c : Cpu) (b : Bool) (h : s.phase t = .kernel b (some c))
      (hb : b = true ∨ lax) :
      Step lax s { s with phase := upd s.phase t (.kernel b none) }
  | switchIn (t : Thread) (c : Cpu) (b : Bool) (h : s.phase t = .kernel b none)
      (idle : ∀ u, (s.phase u).cpu ≠ some c) :
      Step lax s { s with phase := upd s.phase t (.kernel b (some c)) }
  | store (t : Thread) (o : Option Cpu) (v : Val) (h : s.phase t = .kernel true o) :
      Step lax s { s with area := upd s.area t v, val := upd s.val t v }
  | spawn (t u : Thread) (o : Option Cpu) (h : s.phase t = .kernel true o)
      (hu : s.phase u = .free) :
      Step lax s { s with area := upd s.area u (s.area t), val := upd s.val u (s.area t),
                          phase := upd s.phase u (.kernel true none) }
  | exit (t : Thread) (b : Bool) (o : Option Cpu) (a v : Val) (h : s.phase t = .kernel b o) :
      Step lax s { s with area := upd s.area t a, val := upd s.val t v,
                          phase := upd s.phase t .free }
  | load (t : Thread) (c : Cpu) (h : s.phase t = .kernel true (some c)) :
      Step lax s { s with reg := upd s.reg c (s.area t), phase := upd s.phase t (.loaded c) }
  | leave (t : Thread) (c : Cpu) (h : s.phase t = .loaded c) :
      Step lax s { s with phase := upd s.phase t (.user c) }

/-- At the start every thread is free, or in the kernel, switched
out, with its area holding its state (a new thread's reset image). -/
def Init (s : St Cpu Thread Val) : Prop :=
  ∀ t, s.phase t = .free ∨ (s.phase t = .kernel true none ∧ s.area t = s.val t)

inductive Reach (lax : Prop) : St Cpu Thread Val → Prop
  | init (s : St Cpu Thread Val) (h : Init s) : Reach lax s
  | step (s s' : St Cpu Thread Val) (h : Reach lax s) (st : Step lax s s') : Reach lax s'

/-- Where a thread's state is, by phase; one thread per CPU; and no
thread switched out before its save. -/
structure Inv (s : St Cpu Thread Val) : Prop where
  user : ∀ t c, s.phase t = .user c → s.reg c = s.val t
  unsaved : ∀ t c, s.phase t = .kernel false (some c) → s.reg c = s.val t
  saved : ∀ t o, s.phase t = .kernel true o → s.area t = s.val t
  loaded : ∀ t c, s.phase t = .loaded c → s.reg c = s.val t
  one : ∀ t u c, (s.phase t).cpu = some c → (s.phase u).cpu = some c → t = u
  strict : ∀ t, s.phase t ≠ .kernel false none

theorem Init.inv {s : St Cpu Thread Val} (h : Init s) : Inv s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t c ht; rcases h t with h | ⟨h, _⟩ <;> simp [h] at ht
  · intro t c ht; rcases h t with h | ⟨h, _⟩ <;> simp [h] at ht
  · intro t o ht; rcases h t with h | ⟨_, h⟩
    · simp [h] at ht
    · exact h
  · intro t c ht; rcases h t with h | ⟨h, _⟩ <;> simp [h] at ht
  · intro t u c ht; rcases h t with h | ⟨h, _⟩ <;> simp [h, Phase.cpu] at ht
  · intro t ht; rcases h t with h | ⟨h, _⟩ <;> simp [h] at ht

/-- A step that moves one thread between phases on the same CPU keeps
the occupancy. -/
theorem one_same_cpu {s : St Cpu Thread Val} (I : Inv s) (t : Thread) (p : Phase Cpu)
    (hp : p.cpu = (s.phase t).cpu) :
    ∀ a b c, ((upd s.phase t p) a).cpu = some c → ((upd s.phase t p) b).cpu = some c → a = b := by
  intro a b c ha hb
  have ha' : (s.phase a).cpu = some c := by
    by_cases h : a = t
    · subst h; rw [upd_same, hp] at ha; exact ha
    · rw [upd_other _ _ _ _ h] at ha; exact ha
  have hb' : (s.phase b).cpu = some c := by
    by_cases h : b = t
    · subst h; rw [upd_same, hp] at hb; exact hb
    · rw [upd_other _ _ _ _ h] at hb; exact hb
  exact I.one a b c ha' hb'

/-- A step that takes one thread off its CPU keeps the occupancy. -/
theorem one_off_cpu {s : St Cpu Thread Val} (I : Inv s) (t : Thread) (p : Phase Cpu)
    (hp : p.cpu = none) :
    ∀ a b c, ((upd s.phase t p) a).cpu = some c → ((upd s.phase t p) b).cpu = some c → a = b := by
  intro a b c ha hb
  have ha' : (s.phase a).cpu = some c := by
    by_cases h : a = t
    · subst h; rw [upd_same, hp] at ha; simp at ha
    · rw [upd_other _ _ _ _ h] at ha; exact ha
  have hb' : (s.phase b).cpu = some c := by
    by_cases h : b = t
    · subst h; rw [upd_same, hp] at hb; simp at hb
    · rw [upd_other _ _ _ _ h] at hb; exact hb
  exact I.one a b c ha' hb'

/-- The invariant is kept by every step of the code's machine. -/
theorem Step.inv {s s' : St Cpu Thread Val} (I : Inv s) (st : Step False s s') : Inv s' := by
  cases st with
  | compute t c v h =>
    have other : ∀ u c', u ≠ t → (s.phase u).cpu = some c' → c' ≠ c := by
      intro u c' hu hc hcc
      subst hcc
      exact hu (I.one u t c' hc (by simp [h, Phase.cpu]))
    refine ⟨?_, ?_, ?_, ?_, I.one, I.strict⟩
    · intro u c' hu
      replace hu : s.phase u = _ := hu
      show upd s.reg c v c' = upd s.val t v u
      by_cases hut : u = t
      · subst hut; rw [h] at hu; cases hu; simp
      · rw [upd_other _ _ _ _ hut, upd_other _ _ _ _ (other u c' hut (by simp [hu, Phase.cpu]))]
        exact I.user u c' hu
    · intro u c' hu
      replace hu : s.phase u = _ := hu
      show upd s.reg c v c' = upd s.val t v u
      by_cases hut : u = t
      · subst hut; rw [h] at hu; cases hu
      · rw [upd_other _ _ _ _ hut, upd_other _ _ _ _ (other u c' hut (by simp [hu, Phase.cpu]))]
        exact I.unsaved u c' hu
    · intro u o hu
      show s.area u = upd s.val t v u
      by_cases hut : u = t
      · subst hut; rw [h] at hu; cases hu
      · rw [upd_other _ _ _ _ hut]; exact I.saved u o hu
    · intro u c' hu
      replace hu : s.phase u = _ := hu
      show upd s.reg c v c' = upd s.val t v u
      by_cases hut : u = t
      · subst hut; rw [h] at hu; cases hu
      · rw [upd_other _ _ _ _ hut, upd_other _ _ _ _ (other u c' hut (by simp [hu, Phase.cpu]))]
        exact I.loaded u c' hu
  | enter t c h =>
    refine ⟨?_, ?_, ?_, ?_, one_same_cpu I t _ (by simp [h, Phase.cpu]), ?_⟩
    · intro u c' hu
      by_cases hut : u = t
      · subst hut; simp at hu
      · simp [upd_other _ _ _ _ hut] at hu; exact I.user u c' hu
    · intro u c' hu
      by_cases hut : u = t
      · subst hut; simp at hu; subst hu; exact I.user u c h
      · simp [upd_other _ _ _ _ hut] at hu; exact I.unsaved u c' hu
    · intro u o hu
      by_cases hut : u = t
      · subst hut; simp at hu
      · simp [upd_other _ _ _ _ hut] at hu; exact I.saved u o hu
    · intro u c' hu
      by_cases hut : u = t
      · subst hut; simp at hu
      · simp [upd_other _ _ _ _ hut] at hu; exact I.loaded u c' hu
    · intro u hu
      by_cases hut : u = t
      · subst hut; simp at hu
      · simp [upd_other _ _ _ _ hut] at hu; exact I.strict u hu
  | save t c h =>
    refine ⟨?_, ?_, ?_, ?_, one_same_cpu I t _ (by simp [h, Phase.cpu]), ?_⟩
    · intro u c' hu
      by_cases hut : u = t
      · subst hut; simp at hu
      · simp [upd_other _ _ _ _ hut] at hu; exact I.user u c' hu
    · intro u c' hu
      by_cases hut : u = t
      · subst hut; simp at hu
      · simp [upd_other _ _ _ _ hut] at hu; exact I.unsaved u c' hu
    · intro u o hu
      show upd s.area t (s.reg c) u = s.val u
      by_cases hut : u = t
      · subst hut; rw [upd_same]; exact I.unsaved u c h
      · simp [upd_other _ _ _ _ hut] at hu ⊢; exact I.saved u o hu
    · intro u c' hu
      by_cases hut : u = t
      · subst hut; simp at hu
      · simp [upd_other _ _ _ _ hut] at hu; exact I.loaded u c' hu
    · intro u hu
      by_cases hut : u = t
      · subst hut; simp at hu
      · simp [upd_other _ _ _ _ hut] at hu; exact I.strict u hu
  | switchOut t c b h hb =>
    have hb : b = true := by rcases hb with hb | hb; exact hb; exact hb.elim
    subst hb
    refine ⟨?_, ?_, ?_, ?_, one_off_cpu I t _ (by simp [Phase.cpu]), ?_⟩
    · intro u c' hu
      by_cases hut : u = t
      · subst hut; simp at hu
      · simp [upd_other _ _ _ _ hut] at hu; exact I.user u c' hu
    · intro u c' hu
      by_cases hut : u = t
      · subst hut; simp at hu
      · simp [upd_other _ _ _ _ hut] at hu; exact I.unsaved u c' hu
    · intro u o hu
      show s.area u = s.val u
      by_cases hut : u = t
      · subst hut; exact I.saved u _ h
      · simp [upd_other _ _ _ _ hut] at hu; exact I.saved u o hu
    · intro u c' hu
      by_cases hut : u = t
      · subst hut; simp at hu
      · simp [upd_other _ _ _ _ hut] at hu; exact I.loaded u c' hu
    · intro u hu
      by_cases hut : u = t
      · subst hut; simp at hu
      · simp [upd_other _ _ _ _ hut] at hu; exact I.strict u hu
  | switchIn t c b h idle =>
    have hb : b = true := by
      cases b
      · exact (I.strict t h).elim
      · rfl
    subst hb
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u c' hu
      by_cases hut : u = t
      · subst hut; simp at hu
      · simp [upd_other _ _ _ _ hut] at hu; exact I.user u c' hu
    · intro u c' hu
      by_cases hut : u = t
      · subst hut; simp at hu
      · simp [upd_other _ _ _ _ hut] at hu; exact I.unsaved u c' hu
    · intro u o hu
      show s.area u = s.val u
      by_cases hut : u = t
      · subst hut; exact I.saved u _ h
      · simp [upd_other _ _ _ _ hut] at hu; exact I.saved u o hu
    · intro u c' hu
      by_cases hut : u = t
      · subst hut; simp at hu
      · simp [upd_other _ _ _ _ hut] at hu; exact I.loaded u c' hu
    · intro a b' c' ha hb'
      replace ha : (upd s.phase t (.kernel true (some c)) a).cpu = some c' := ha
      replace hb' : (upd s.phase t (.kernel true (some c)) b').cpu = some c' := hb'
      by_cases hat : a = t
      · by_cases hbt : b' = t
        · rw [hat, hbt]
        · subst hat
          simp [Phase.cpu] at ha
          subst ha
          rw [upd_other _ _ _ _ hbt] at hb'
          exact (idle b' hb').elim
      · by_cases hbt : b' = t
        · subst hbt
          simp [Phase.cpu] at hb'
          subst hb'
          rw [upd_other _ _ _ _ hat] at ha
          exact (idle a ha).elim
        · rw [upd_other _ _ _ _ hat] at ha
          rw [upd_other _ _ _ _ hbt] at hb'
          exact I.one a b' c' ha hb'
    · intro u hu
      by_cases hut : u = t
      · subst hut; simp at hu
      · simp [upd_other _ _ _ _ hut] at hu; exact I.strict u hu
  | store t o v h =>
    refine ⟨?_, ?_, ?_, ?_, I.one, I.strict⟩
    · intro u c' hu
      show s.reg c' = upd s.val t v u
      by_cases hut : u = t
      · subst hut; rw [h] at hu; cases hu
      · rw [upd_other _ _ _ _ hut]; exact I.user u c' hu
    · intro u c' hu
      show s.reg c' = upd s.val t v u
      by_cases hut : u = t
      · subst hut; rw [h] at hu; cases hu
      · rw [upd_other _ _ _ _ hut]; exact I.unsaved u c' hu
    · intro u o' hu
      show upd s.area t v u = upd s.val t v u
      by_cases hut : u = t
      · subst hut; simp
      · rw [upd_other _ _ _ _ hut, upd_other _ _ _ _ hut]; exact I.saved u o' hu
    · intro u c' hu
      show s.reg c' = upd s.val t v u
      by_cases hut : u = t
      · subst hut; rw [h] at hu; cases hu
      · rw [upd_other _ _ _ _ hut]; exact I.loaded u c' hu
  | spawn t u o h hfree =>
    refine ⟨?_, ?_, ?_, ?_, one_off_cpu I u _ (by simp [Phase.cpu]), ?_⟩
    · intro w c' hw
      show s.reg c' = upd s.val u (s.area t) w
      by_cases hwu : w = u
      · subst hwu; simp at hw
      · simp [upd_other _ _ _ _ hwu] at hw ⊢; exact I.user w c' hw
    · intro w c' hw
      show s.reg c' = upd s.val u (s.area t) w
      by_cases hwu : w = u
      · subst hwu; simp at hw
      · simp [upd_other _ _ _ _ hwu] at hw ⊢; exact I.unsaved w c' hw
    · intro w o' hw
      show upd s.area u (s.area t) w = upd s.val u (s.area t) w
      by_cases hwu : w = u
      · subst hwu; simp
      · simp [upd_other _ _ _ _ hwu] at hw ⊢; exact I.saved w o' hw
    · intro w c' hw
      show s.reg c' = upd s.val u (s.area t) w
      by_cases hwu : w = u
      · subst hwu; simp at hw
      · simp [upd_other _ _ _ _ hwu] at hw ⊢; exact I.loaded w c' hw
    · intro w hw
      by_cases hwu : w = u
      · subst hwu; simp at hw
      · simp [upd_other _ _ _ _ hwu] at hw; exact I.strict w hw
  | exit t b o a v h =>
    refine ⟨?_, ?_, ?_, ?_, one_off_cpu I t _ (by simp [Phase.cpu]), ?_⟩
    · intro u c' hu
      show s.reg c' = upd s.val t v u
      by_cases hut : u = t
      · subst hut; simp at hu
      · simp [upd_other _ _ _ _ hut] at hu ⊢; exact I.user u c' hu
    · intro u c' hu
      show s.reg c' = upd s.val t v u
      by_cases hut : u = t
      · subst hut; simp at hu
      · simp [upd_other _ _ _ _ hut] at hu ⊢; exact I.unsaved u c' hu
    · intro u o' hu
      show upd s.area t a u = upd s.val t v u
      by_cases hut : u = t
      · subst hut; simp at hu
      · simp [upd_other _ _ _ _ hut] at hu ⊢; exact I.saved u o' hu
    · intro u c' hu
      show s.reg c' = upd s.val t v u
      by_cases hut : u = t
      · subst hut; simp at hu
      · simp [upd_other _ _ _ _ hut] at hu ⊢; exact I.loaded u c' hu
    · intro u hu
      by_cases hut : u = t
      · subst hut; simp at hu
      · simp [upd_other _ _ _ _ hut] at hu; exact I.strict u hu
  | load t c h =>
    have other : ∀ u c', u ≠ t → (s.phase u).cpu = some c' → c' ≠ c := by
      intro u c' hu hc hcc
      subst hcc
      exact hu (I.one u t c' hc (by simp [h, Phase.cpu]))
    refine ⟨?_, ?_, ?_, ?_, one_same_cpu I t _ (by simp [h, Phase.cpu]), ?_⟩
    · intro u c' hu
      show upd s.reg c (s.area t) c' = s.val u
      by_cases hut : u = t
      · subst hut; simp at hu
      · simp [upd_other _ _ _ _ hut] at hu
        rw [upd_other _ _ _ _ (other u c' hut (by simp [hu, Phase.cpu]))]
        exact I.user u c' hu
    · intro u c' hu
      show upd s.reg c (s.area t) c' = s.val u
      by_cases hut : u = t
      · subst hut; simp at hu
      · simp [upd_other _ _ _ _ hut] at hu
        rw [upd_other _ _ _ _ (other u c' hut (by simp [hu, Phase.cpu]))]
        exact I.unsaved u c' hu
    · intro u o hu
      by_cases hut : u = t
      · subst hut; simp at hu
      · simp [upd_other _ _ _ _ hut] at hu; exact I.saved u o hu
    · intro u c' hu
      show upd s.reg c (s.area t) c' = s.val u
      by_cases hut : u = t
      · subst hut; simp at hu; subst hu; rw [upd_same]; exact I.saved u _ h
      · simp [upd_other _ _ _ _ hut] at hu
        rw [upd_other _ _ _ _ (other u c' hut (by simp [hu, Phase.cpu]))]
        exact I.loaded u c' hu
    · intro u hu
      by_cases hut : u = t
      · subst hut; simp at hu
      · simp [upd_other _ _ _ _ hut] at hu; exact I.strict u hu
  | leave t c h =>
    refine ⟨?_, ?_, ?_, ?_, one_same_cpu I t _ (by simp [h, Phase.cpu]), ?_⟩
    · intro u c' hu
      by_cases hut : u = t
      · subst hut; simp at hu; subst hu; exact I.loaded u c h
      · simp [upd_other _ _ _ _ hut] at hu; exact I.user u c' hu
    · intro u c' hu
      by_cases hut : u = t
      · subst hut; simp at hu
      · simp [upd_other _ _ _ _ hut] at hu; exact I.unsaved u c' hu
    · intro u o hu
      by_cases hut : u = t
      · subst hut; simp at hu
      · simp [upd_other _ _ _ _ hut] at hu; exact I.saved u o hu
    · intro u c' hu
      by_cases hut : u = t
      · subst hut; simp at hu
      · simp [upd_other _ _ _ _ hut] at hu; exact I.loaded u c' hu
    · intro u hu
      by_cases hut : u = t
      · subst hut; simp at hu
      · simp [upd_other _ _ _ _ hut] at hu; exact I.strict u hu

theorem Reach.inv {s : St Cpu Thread Val} (h : Reach False s) : Inv s := by
  induction h with
  | init s h => exact h.inv
  | step s s' _ st ih => exact st.inv ih

/-! ## The theorems -/

/-- A thread in ring 3 has its own registers, on whichever CPU. -/
theorem user_registers {s : St Cpu Thread Val} (h : Reach False s) (t : Thread) (c : Cpu)
    (ht : s.phase t = .user c) : s.reg c = s.val t :=
  h.inv.user t c ht

/-- A thread in the kernel after its save has its registers in its
area, running or switched out. -/
theorem area_is_state {s : St Cpu Thread Val} (h : Reach False s) (t : Thread) (o : Option Cpu)
    (ht : s.phase t = .kernel true o) : s.area t = s.val t :=
  h.inv.saved t o ht

/-- A thread about to cross has them loaded. -/
theorem loaded_registers {s : St Cpu Thread Val} (h : Reach False s) (t : Thread) (c : Cpu)
    (ht : s.phase t = .loaded c) : s.reg c = s.val t :=
  h.inv.loaded t c ht

/-- No thread is switched out with its registers unsaved. -/
theorem saved_before_switch {s : St Cpu Thread Val} (h : Reach False s) (t : Thread) :
    s.phase t ≠ .kernel false none :=
  h.inv.strict t

/-- What a thread's registers logically are changes only by its own
computing in ring 3, by a store while it is in the kernel after its
save, when it is made, or when it ends. -/
theorem val_changes {lax : Prop} {s s' : St Cpu Thread Val} (st : Step lax s s') (t : Thread) :
    s'.val t = s.val t ∨ (∃ c, s.phase t = .user c) ∨ (∃ o, s.phase t = .kernel true o) ∨
      s.phase t = .free ∨ s'.phase t = .free := by
  cases st with
  | compute u c v h =>
    by_cases htu : t = u
    · subst htu; exact .inr (.inl ⟨c, h⟩)
    · exact .inl (upd_other _ _ _ _ htu)
  | store u o v h =>
    by_cases htu : t = u
    · subst htu; exact .inr (.inr (.inl ⟨o, h⟩))
    · exact .inl (upd_other _ _ _ _ htu)
  | spawn u w o h hfree =>
    by_cases htw : t = w
    · subst htw; exact .inr (.inr (.inr (.inl hfree)))
    · exact .inl (upd_other _ _ _ _ htw)
  | exit u b o a v h =>
    by_cases htu : t = u
    · subst htu; exact .inr (.inr (.inr (.inr (upd_same _ _ _))))
    · exact .inl (upd_other _ _ _ _ htu)
  | enter | save | switchOut | switchIn | load | leave => exact .inl rfl

/-- The specification, whole: `val` is a register file of each
thread's own. A step changes it in one of four ways and no other: the
thread's own instruction in ring 3 (and `user_registers` says the
value it then reads back is that one); its own request in the kernel
(exec's reset, rt_sigreturn's image); its making, when it gets its
maker's registers; its end. So at every instruction of `t` in ring 3
the CPU's registers are what `t` last left there, or what it was
made with, on whichever CPU and whatever ran between. -/
theorem val_step {s s' : St Cpu Thread Val} (h : Reach False s) (st : Step False s s') :
    s'.val = s.val ∨
    (∃ t c v, s.phase t = .user c ∧ s'.val = upd s.val t v ∧ s'.reg c = v) ∨
    (∃ t o v, s.phase t = .kernel true o ∧ s'.val = upd s.val t v) ∨
    (∃ t u o, s.phase t = .kernel true o ∧ s.phase u = .free ∧ s'.val = upd s.val u (s.val t)) ∨
    (∃ t v, s'.phase t = .free ∧ s'.val = upd s.val t v) := by
  cases st with
  | compute t c v ht => exact .inr (.inl ⟨t, c, v, ht, rfl, upd_same _ _ _⟩)
  | store t o v ht => exact .inr (.inr (.inl ⟨t, o, v, ht, rfl⟩))
  | spawn t u o ht hu =>
    refine .inr (.inr (.inr (.inl ⟨t, u, o, ht, hu, ?_⟩)))
    show upd s.val u (s.area t) = upd s.val u (s.val t)
    rw [h.inv.saved t o ht]
  | exit t b o a v ht => exact .inr (.inr (.inr (.inr ⟨t, v, upd_same _ _ _, rfl⟩)))
  | enter | save | switchOut | switchIn | load | leave => exact .inl rfl

/-! ## Rule 1 is needed

One CPU, two threads `false` and `true` whose registers are their
names. With a switch allowed before the save, `false` enters the
kernel and is switched out unsaved, `true` runs in ring 3 and leaves
its registers in the CPU, and `false` resumes, saves those, and
returns to ring 3 with them. -/

/-- The start: both threads switched out, each area its thread's
name. -/
def start : St Unit Bool Bool :=
  { reg := fun _ => false, area := fun t => t, phase := fun _ => .kernel true none,
    val := fun t => t }

theorem idle_of (s : St Unit Bool Bool) (h0 : (s.phase false).cpu = none)
    (h1 : (s.phase true).cpu = none) : ∀ u, (s.phase u).cpu ≠ some () := by
  intro u
  cases u
  · rw [h0]; simp
  · rw [h1]; simp

theorem lax_breaks :
    ∃ s : St Unit Bool Bool, Reach True s ∧ s.phase false = .user () ∧
      s.reg () = s.val true ∧ s.val true ≠ s.val false := by
  have r0 : Reach True start := .init _ (fun _ => .inr ⟨rfl, rfl⟩)
  have r1 := Reach.step _ _ r0 (.switchIn false () true rfl (idle_of _ rfl rfl))
  have r2 := Reach.step _ _ r1 (.load false () rfl)
  have r3 := Reach.step _ _ r2 (.leave false () rfl)
  have r4 := Reach.step _ _ r3 (.enter false () rfl)
  have r5 := Reach.step _ _ r4 (.switchOut false () false rfl (.inr trivial))
  have r6 := Reach.step _ _ r5 (.switchIn true () true rfl (idle_of _ rfl rfl))
  have r7 := Reach.step _ _ r6 (.load true () rfl)
  have r8 := Reach.step _ _ r7 (.leave true () rfl)
  have r9 := Reach.step _ _ r8 (.enter true () rfl)
  have r10 := Reach.step _ _ r9 (.save true () rfl)
  have r11 := Reach.step _ _ r10 (.switchOut true () true rfl (.inl rfl))
  have r12 := Reach.step _ _ r11 (.switchIn false () false rfl (idle_of _ rfl rfl))
  have r13 := Reach.step _ _ r12 (.save false () rfl)
  have r14 := Reach.step _ _ r13 (.load false () rfl)
  have r15 := Reach.step _ _ r14 (.leave false () rfl)
  exact ⟨_, r15, rfl, rfl, by decide⟩

end Fpu
