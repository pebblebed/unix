-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.space_switch

/-!
# vm/space_switch_inv.lean

The interrupt discipline and the invariant of vm/space_switch.lean's
program (PLAN.md, v7c, step 2). The step theorem is
vm/space_switch_step.lean; what follows from the invariant
(`evicted`, `check_dead`) is vm/space_switch_thm.lean.

Agent `thr c` is CPU `c`'s thread level and `stub c` its interrupt
level. `Allowed M`: a stub leaves pc 0 only while its thread level is
outside `M`, takes the stub's arm and names its own CPU; a thread
level steps only while its stub is at pc 0 and takes the thread's
arm. `masked` is the two stretches a thread level's switch masks:
after the `intr_off` of pc 27 to the `intr_on` of pc 36 (the copy's
switch) and after pc 65 to pc 74 (the initiator's own handler's).
The stub's switch, pcs 105 to 114, is the interrupt level's and is
masked by being there.

The invariant, a CPU at a time (`A` its thread level, `B` its stub).

* `Thr`, `Stub`: where each level can be, that `me` is the CPU, what
  `T` is in each copy of the switch (the thread's space, or the
  kernel space), and the handler's own clauses: the request's space
  is the one its initiator pushed, and once the handler is past its
  switch, or has found another space recorded, ccb.space is not the
  request's space.
* `Holds A X`: space `X`'s thread is this thread level's, by pc; then
  `own[X]` names this CPU (`Thr.hold`). A space's thread is on one
  CPU, so no CPU joins a space whose last thread is inside its put.
* `SwAt`, `Out`: vm/space_evict.lean's `CpuOK`, by pc. Outside a
  switch's middle the CPU's column of the masks has one bit, at
  ccb.space, and CR3 is ccb.space (`Out`); from the join's exchange
  to the leave's (offsets 4 to 7 of a copy) the column has the old
  space's bit and the target's. A switch has to do with its old
  space up to the leave's exchange, not up to the unmask
  (vm/space_evict_sim.py found the difference).
* `Ev`: the eviction, vm/space_evict.lean's `PhaseOK` by pc. A CPU in
  `S`'s mask has not been read yet, or is in the copy; then it has
  not been pushed to yet, or is the initiator, or owes; after the
  initiator's own leave it is not the initiator; and the wait has
  seen `owe` zero only for CPUs out of the mask.
* `Owes`: a target owes only inside its initiator's cross-call,
  between the push and the wait's look at it, and what it owes is
  the initiator's `S`.
* `Zc`, `Zm`: no bit of a CPU that does not exist.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Switch
open Model

variable {n : Nat}

def thr (c : Fin n) : Fin (n + n) := ⟨c.val, by omega⟩
def stub (c : Fin n) : Fin (n + n) := ⟨n + c.val, by omega⟩

theorem thr_ne_stub (c c' : Fin n) : thr c ≠ stub c' := fun e => by
  have := congrArg Fin.val e; simp [thr, stub] at this; omega
theorem thr_inj {c c' : Fin n} (e : thr c = thr c') : c = c' :=
  Fin.ext (by have := congrArg Fin.val e; simpa [thr] using this)
theorem stub_inj {c c' : Fin n} (e : stub c = stub c') : c = c' :=
  Fin.ext (by have := congrArg Fin.val e; simp [stub] at this; omega)
theorem thr_or_stub (a : Fin (n + n)) : (∃ c : Fin n, a = thr c) ∨ (∃ c : Fin n, a = stub c) := by
  by_cases h : a.val < n
  · exact Or.inl ⟨⟨a.val, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨a.val - n, by omega⟩, Fin.ext (by simp [stub]; omega)⟩

/-- The thread-level pcs with interrupts masked. -/
def masked (pc : Nat) : Prop := (28 ≤ pc ∧ pc ≤ 36) ∨ (66 ≤ pc ∧ pc ≤ 74)

/-- Whether agent `a` may step with choice `v`. -/
def Allowed (M : Nat → Prop) (s : Sys (n + n)) (a : Fin (n + n)) (v : Nat) : Prop :=
  (∃ c : Fin n, a = thr c ∧ (s.cpu (stub c)).pc = 0 ∧ ((s.cpu a).pc = 1 → v = 0)) ∨
  (∃ c : Fin n, a = stub c ∧ ((s.cpu a).pc = 0 → ¬ M (s.cpu (thr c)).pc) ∧
    ((s.cpu a).pc = 1 → v = 1) ∧ ((s.cpu a).pc = 98 → v = c.val))

inductive IReach (M : Nat → Prop) : Sys (n + n) → Prop
  | init : IReach M (init (n + n))
  | next {s : Sys (n + n)} (a : Fin (n + n)) (v : Nat) :
      IReach M s → Allowed M s a v → IReach M (Model.step prog s a v)

/-! ## A CPU's column -/

/-- Outside a switch's middle: CR3 is ccb.space, and the CPU's bit is
in that space's mask and no other. -/
def Out (g : Store) (c : Nat) : Prop :=
  g "cr3" c = g "space" c ∧ ∀ X, 1 ≤ X → g "cpus" (X * 4096 + c) = if X = g "space" c then 1 else 0

/-- The column from the join to the leave: the old space's bit and
the target's. -/
def Two (g : Store) (c T old : Nat) : Prop :=
  ∀ X, 1 ≤ X → g "cpus" (X * 4096 + c) = if X = old ∨ X = T then 1 else 0

/-- A copy of the switch at offset `k`, with its `T` and `old`. -/
structure SwAt (g : Store) (c k T old : Nat) : Prop where
  o23 : k = 2 ∨ k = 3 → old = g "space" c
  o4 : k = 4 → g "space" c = old ∧ g "cr3" c = old ∧ Two g c T old
  o5 : k = 5 → g "space" c = T ∧ g "cr3" c = old ∧ Two g c T old
  o67 : k = 6 ∨ k = 7 → g "space" c = T ∧ g "cr3" c = T ∧ Two g c T old
  o7 : k = 7 → old ≠ 0 ∧ old ≠ T

/-- Space `X`'s thread is thread level `A`'s. -/
def Holds (A : Cpu) (X : Nat) : Prop :=
  X ≠ 0 ∧ (A.l "att" = X ∨ (A.pc = 10 ∧ A.l "o" = 0 ∧ A.l "X" = X) ∨ (A.pc = 11 ∧ A.l "X" = X) ∨
    (A.pc = 19 ∧ A.l "h" = X) ∨ (43 ≤ A.pc ∧ A.pc ≤ 94 ∧ A.l "S" = X))

/-- A thread level. -/
structure Thr (g : Store) (c : Nat) (A : Cpu) : Prop where
  at_ : A.pc ≤ 97 ∨ A.pc = 118
  idc : A.id = c
  do_ : A.pc = 2 → A.l "do" = 0
  me : 4 ≤ A.pc → A.pc ≤ 97 → A.l "me" = c
  tE : 27 ≤ A.pc → A.pc ≤ 36 → A.l "T" = A.l "att"
  attN : (17 ≤ A.pc ∧ A.pc ≤ 18) ∨ (24 ≤ A.pc ∧ A.pc ≤ 38) ∨ (41 ≤ A.pc ∧ A.pc ≤ 42) → A.l "att" ≠ 0
  tS : 65 ≤ A.pc → A.pc ≤ 74 → A.l "T" = 1
  x2 : 9 ≤ A.pc → A.pc ≤ 11 → 2 ≤ A.l "X"
  h18 : A.pc = 18 → A.l "h" = A.l "att"
  h19 : A.pc = 19 → A.l "h" ≠ 0 ∧ A.l "att" = 0
  s42 : A.pc = 42 → A.l "S" = A.l "att"
  sN : 43 ≤ A.pc → A.pc ≤ 94 → A.l "S" ≠ 0
  hold : ∀ X, Holds A X → g "own" X = c + 1 ∧ 2 ≤ X
  okE : SwAt g c (A.pc - 27) (A.l "T") (A.l "old")
  okS : SwAt g c (A.pc - 65) (A.l "T") (A.l "old")
  argS : 62 ≤ A.pc → A.pc ≤ 76 → A.l "arg" = A.l "S"
  curS : A.pc = 63 → A.l "cur" ≠ A.l "arg" → g "space" c ≠ A.l "arg"
  postS : 70 ≤ A.pc → A.pc ≤ 76 → g "space" c ≠ A.l "S"

/-- An interrupt level. -/
structure Stub (g : Store) (c : Nat) (B : Cpu) : Prop where
  at_ : B.pc ≤ 2 ∨ 98 ≤ B.pc
  do_ : B.pc = 2 → B.l "do" = 1
  me : 99 ≤ B.pc → B.pc ≤ 117 → B.l "me" = c
  tI : 105 ≤ B.pc → B.pc ≤ 114 → B.l "T" = 1
  okI : SwAt g c (B.pc - 105) (B.l "T") (B.l "old")
  argI : 101 ≤ B.pc → B.pc ≤ 116 → B.l "arg" ≠ 0 → B.l "arg" = g "owe" (B.l "q" * 4096 + c)
  argN : 102 ≤ B.pc → B.pc ≤ 116 → B.l "arg" ≠ 0
  curI : B.pc = 103 → B.l "cur" = g "space" c
  postI : 110 ≤ B.pc → B.pc ≤ 116 → g "space" c ≠ B.l "arg"

/-- The two levels of a CPU together. -/
structure Pair (g : Store) (c : Nat) (A B : Cpu) : Prop where
  disc : B.pc ≠ 0 → ¬ masked A.pc
  okO : (B.pc < 109 ∨ 112 < B.pc) → (A.pc < 31 ∨ 34 < A.pc) → (A.pc < 69 ∨ 72 < A.pc) → Out g c

/-! ## The eviction -/

/-- The first cell the read has not copied. -/
def rdF (A : Cpu) : Nat :=
  if A.pc ≤ 48 then A.l "t" else if A.pc = 49 then A.l "t" + 1 else if A.pc = 50 then A.l "t" else 4096
/-- The first CPU the pushes have not come to. -/
def pf (A : Cpu) : Nat :=
  if A.pc ≤ 51 then 0 else if A.pc ≤ 55 then A.l "t" else if A.pc ≤ 57 then A.l "t" + 1
  else if A.pc = 58 then A.l "t" else 4096
/-- The first CPU the wait has not seen owe nothing. -/
def wf (A : Cpu) : Nat :=
  if A.pc ≤ 77 then 0 else if A.pc ≤ 83 then A.l "t" else if A.pc = 84 then A.l "t" + 1
  else if A.pc = 85 then A.l "t" else 4096

/-- The eviction's clauses of initiator `c`. -/
structure Ev (n : Nat) (g : Store) (c : Nat) (A : Cpu) : Prop where
  rd : 46 ≤ A.pc → A.pc ≤ 94 → ∀ d, d < n → g "cpus" (A.l "S" * 4096 + d) ≠ 0 →
    rdF A ≤ d ∨ g "members" (c * 4096 + d) ≠ 0
  rdx : A.pc = 48 → g "cpus" (A.l "S" * 4096 + A.l "t") ≠ 0 → A.l "x" ≠ 0
  rdn : A.pc = 48 → A.l "x" ≠ 0 → A.l "t" < n
  tlt : (47 ≤ A.pc ∧ A.pc ≤ 49) ∨ (53 ≤ A.pc ∧ A.pc ≤ 57) ∨ (79 ≤ A.pc ∧ A.pc ≤ 84) ∨
    (88 ≤ A.pc ∧ A.pc ≤ 92) → A.l "t" < 4096
  pu : 51 ≤ A.pc → A.pc ≤ 94 → ∀ d, d < n → g "cpus" (A.l "S" * 4096 + d) ≠ 0 →
    pf A ≤ d ∨ d = c ∨ g "owe" (c * 4096 + d) = A.l "S"
  pux : A.pc = 54 ∨ A.pc = 55 → A.l "x" = g "members" (c * 4096 + A.l "t")
  pu55 : A.pc = 55 → A.l "t" ≠ c ∧ A.l "x" ≠ 0
  sx : A.pc = 60 → A.l "x" = g "members" (c * 4096 + c)
  sf : 77 ≤ A.pc → A.pc ≤ 94 → g "cpus" (A.l "S" * 4096 + c) = 0
  wt : 77 ≤ A.pc → A.pc ≤ 94 → ∀ d, d < n → d < wf A → g "owe" (c * 4096 + d) = 0
  wd : A.pc = 80 ∨ A.pc = 83 → A.l "d" = 0 → g "owe" (c * 4096 + A.l "t") = 0
  dx : A.pc = 89 → A.l "x" = 0
  dead : A.pc ≠ 90

/-- Where an initiator stands while target `d` owes it `val`. -/
structure ORng (A : Cpu) (d val : Nat) : Prop where
  lo : 52 ≤ A.pc
  hi : A.pc ≤ 85
  val : val = A.l "S"
  pushed : A.pc ≤ 58 → d < pf A
  waited : 77 ≤ A.pc → wf A ≤ d

/-- A nonzero `owe` is a target's of an initiator in its call. -/
def Owes (s : Sys (n + n)) : Prop :=
  ∀ i, s.g "owe" i ≠ 0 → ∃ q d : Fin n, i = q.val * 4096 + d.val ∧ q.val ≠ d.val ∧ 2 ≤ s.g "owe" i ∧
    ORng (s.cpu (thr q)) d.val (s.g "owe" i)

/-- No bit of a CPU that does not exist: in a mask, in a copy. -/
def Zc (n : Nat) (g : Store) : Prop := ∀ X d, n ≤ d → d < 4096 → g "cpus" (X * 4096 + d) = 0
def Zm (n : Nat) (g : Store) : Prop := ∀ r d, n ≤ d → d < 4096 → g "members" (r * 4096 + d) = 0

structure Inv (s : Sys (n + n)) : Prop where
  thrs : ∀ c : Fin n, Thr s.g c.val (s.cpu (thr c))
  stubs : ∀ c : Fin n, Stub s.g c.val (s.cpu (stub c))
  pairs : ∀ c : Fin n, Pair s.g c.val (s.cpu (thr c)) (s.cpu (stub c))
  evs : ∀ c : Fin n, Ev n s.g c.val (s.cpu (thr c))
  owes : Owes s
  zc : Zc n s.g
  zm : Zm n s.g

/-! ## The initial state -/

theorem swAt_zero (g : Store) (c T old : Nat) : SwAt g c 0 T old :=
  ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem inv_init : Inv (init (n + n)) := by
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_, ?_, ?_, ?_⟩
  · refine ⟨Or.inl (Nat.zero_le _), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, swAt_zero .., swAt_zero ..,
      ?_, ?_, ?_⟩ <;>
      simp [init, Holds, eq_comm, thr]
  · refine ⟨Or.inl (Nat.zero_le _), ?_, ?_, ?_, swAt_zero .., ?_, ?_, ?_, ?_⟩ <;> simp [init]
  · exact ⟨fun h => absurd rfl h, fun _ _ _ => ⟨rfl, fun X hX => by
      have : X ≠ 0 := by omega
      simp [init, this]⟩⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [init]
  · intro i h; simp [init] at h
  · intro X d _ _; rfl
  · intro r d _ _; rfl

end VM.Switch
