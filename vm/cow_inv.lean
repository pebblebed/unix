-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.cow

/-!
# vm/cow_inv.lean

The invariant of vm/cow.lean's program, stated, with its initial case
and the first lemmas. vm/cow_step.lean proves it of every reachable
state (the module's header, vm/cow.lean, has the order of what
follows). vm/cow_prog_sim.py checks every clause below on executions
of the program's text (`clauses`, `hold_by_pc`, `check`): the ranges
here are the ranges there, and a clause the step theorem needed was
checked there before it was added here.

A reference to a frame is an entry that names it, a box that names
it, or one a CPU holds in hand (`H`, by pc): a frame allocated or
taken from a box and not yet mapped (`n`), a reference shared and not
yet boxed or one out of a box or out of an unmapped entry and not yet
dropped (`f`), a fault's old frame between its section and its drop
(`g`). The count (`Inv.cnt`) is share.lean's equation with the
entries and two boxes added. What the count's words need beyond it is
share.lean's too: a dropper's reading (`win`, `last`, `rest`, `fr`,
one set for each of the five places the drop is inlined), the sole
holder's (`so1`, `so2`, `so3`), and that at most one CPU is a frame's
latest dropper (`Inv.recent`). What the entries need: a space's
entries are read and written by the holder of its lock (`holds`), and
the facts a section keeps about its own entry between its load and
its store. `Inv.wsingle` is the first headline as a clause: an entry
that maps a frame writable is its only reference, since the frame's
two words are equal.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Cow
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat} {s : Sys n}

/-- Entries below this index are the test's: space `S` in 1..2, page
below 2, entry `S * 2 + va`. -/
def NE : Nat := 6

/-- The references CPU `c` holds in hand on frame `x`. -/
def H (x : Nat) (c : Cpu) : Nat :=
  (if c.l "n" = x ∧ (((c.pc = 11 ∨ c.pc = 141) ∧ c.l "al" = 0) ∨ c.pc = 12 ∨ (14 ≤ c.pc ∧ c.pc ≤ 30) ∨
        (33 ≤ c.pc ∧ c.pc ≤ 35) ∨ (86 ≤ c.pc ∧ c.pc ≤ 100) ∨ (103 ≤ c.pc ∧ c.pc ≤ 105) ∨ c.pc = 142 ∨
        (144 ≤ c.pc ∧ c.pc ≤ 152)) then 1 else 0) +
  (if c.l "f" = x ∧ (c.pc = 36 ∨ c.pc = 40 ∨ (70 ≤ c.pc ∧ c.pc ≤ 74) ∨ c.pc = 78 ∨ c.pc = 106 ∨ c.pc = 110 ∨
        (148 ≤ c.pc ∧ c.pc ≤ 153) ∨ c.pc = 160 ∨ c.pc = 164 ∨ (182 ≤ c.pc ∧ c.pc ≤ 184) ∨
        (186 ≤ c.pc ∧ c.pc ≤ 188) ∨ c.pc = 192) then 1 else 0) +
  (if c.l "g" = x ∧ (154 ≤ c.pc ∧ c.pc ≤ 159) then 1 else 0)

/-- The boxes' references. -/
def B (g : Store) (x : Nat) : Nat := (if g "box" 0 = x then 1 else 0) + (if g "box" 1 = x then 1 else 0)

/-- The drop's window, at each of the five places it is inlined: the
count moved and the reading not concluded. -/
def inWin (pc : Nat) : Prop :=
  (37 ≤ pc ∧ pc ≤ 39) ∨ (75 ≤ pc ∧ pc ≤ 77) ∨ (107 ≤ pc ∧ pc ≤ 109) ∨ (161 ≤ pc ∧ pc ≤ 163) ∨ (189 ≤ pc ∧ pc ≤ 191)

/-- CPU `c` is the latest to have counted a drop of its `f`. -/
def T (g : Store) (c : Cpu) : Prop := inWin c.pc ∧ c.l "d" + 1 = g "dropped" (c.l "f")

/-- This CPU's thread holds its space's lock. -/
def holdsL (c : Cpu) : Prop :=
  ((c.pc = 22 ∨ c.pc = 51 ∨ c.pc = 92 ∨ c.pc = 122 ∨ c.pc = 173) ∧ c.l "old" = 0) ∨
  c.pc = 23 ∨ c.pc = 52 ∨ c.pc = 93 ∨ c.pc = 123 ∨ c.pc = 174 ∨
  (26 ≤ c.pc ∧ c.pc ≤ 33) ∨ (55 ≤ c.pc ∧ c.pc ≤ 70) ∨ (96 ≤ c.pc ∧ c.pc ≤ 103) ∨ (126 ≤ c.pc ∧ c.pc ≤ 157) ∨
  (177 ≤ c.pc ∧ c.pc ≤ 186)

/-- A permission code of the test: read-only, writable, copy-on-write. -/
def Code3 (p : Nat) : Prop := p = 0 ∨ p = 1 ∨ p = 8

structure CpuOK (g : Store) (c : Cpu) : Prop where
  pcMax : c.pc ≤ 196
  cur : 1 ≤ c.pc → g "current" c.id = c.id + 1
  sR0 : c.pc = 3 → c.l "S" < 2
  sR : 4 ≤ c.pc → 1 ≤ c.l "S" ∧ c.l "S" ≤ 2
  vaR : 7 ≤ c.pc → c.l "va" < 2
  lS : ((18 ≤ c.pc ∧ c.pc ≤ 33) ∨ (47 ≤ c.pc ∧ c.pc ≤ 70) ∨ (88 ≤ c.pc ∧ c.pc ≤ 103) ∨ (118 ≤ c.pc ∧ c.pc ≤ 157) ∨
        (169 ≤ c.pc ∧ c.pc ≤ 186)) → c.l "l" = c.l "S"
  me : ((19 ≤ c.pc ∧ c.pc ≤ 33) ∨ (48 ≤ c.pc ∧ c.pc ≤ 70) ∨ (89 ≤ c.pc ∧ c.pc ≤ 103) ∨ (119 ≤ c.pc ∧ c.pc ≤ 157) ∨
        (170 ≤ c.pc ∧ c.pc ≤ 186)) → c.l "me" = c.id
  self : ((20 ≤ c.pc ∧ c.pc ≤ 33) ∨ (49 ≤ c.pc ∧ c.pc ≤ 70) ∨ (90 ≤ c.pc ∧ c.pc ≤ 103) ∨ (120 ≤ c.pc ∧ c.pc ≤ 157) ∨
          (171 ≤ c.pc ∧ c.pc ≤ 186)) → c.l "self" = c.id + 1
  holds : holdsL c → g "owner" (c.l "S") = c.id + 1
  eE : ((27 ≤ c.pc ∧ c.pc ≤ 30) ∨ (56 ≤ c.pc ∧ c.pc ≤ 69) ∨ (97 ≤ c.pc ∧ c.pc ≤ 100) ∨ (127 ≤ c.pc ∧ c.pc ≤ 152) ∨
        (178 ≤ c.pc ∧ c.pc ≤ 184)) → c.l "e" = c.l "S" * 2 + c.l "va"
  -- the two maps: a frame in hand, an entry found empty
  nNe : ((16 ≤ c.pc ∧ c.pc ≤ 30) ∨ c.pc = 35 ∨ (87 ≤ c.pc ∧ c.pc ≤ 100) ∨ c.pc = 105 ∨ (146 ≤ c.pc ∧ c.pc ≤ 152)) →
    c.l "n" ≠ 0
  mpX : (c.pc = 28 ∨ c.pc = 98) → c.l "x" = g "pte" (c.l "e")
  empty : (c.pc = 29 ∨ c.pc = 30 ∨ c.pc = 99 ∨ c.pc = 100 ∨ (148 ≤ c.pc ∧ c.pc ≤ 152)) → g "pte" (c.l "e") = 0
  mapProt : (17 ≤ c.pc ∧ c.pc ≤ 30) → c.l "prot" < 2
  kR : (85 ≤ c.pc ∧ c.pc ≤ 100) → c.l "k" < 2
  bxPrm : c.pc = 100 → g "prm" (c.l "e") = c.l "k" * 8
  nGone : (c.pc = 32 ∨ c.pc = 102) → c.l "n" = 0
  fGone : c.pc = 59 → c.l "f" = 0
  /-- A frame fresh from the allocator: its two words stay equal while
  it is in hand, so the entry that maps it writable is its one
  reference. -/
  nFresh : ((((c.pc = 11 ∨ c.pc = 141) ∧ c.l "al" = 0) ∨ c.pc = 12 ∨ (14 ≤ c.pc ∧ c.pc ≤ 30) ∨ c.pc = 142 ∨
            (144 ≤ c.pc ∧ c.pc ≤ 152)) ∧ c.l "n" ≠ 0) → g "shared" (c.l "n") = g "dropped" (c.l "n")
  -- the share
  shF : (61 ≤ c.pc ∧ c.pc ≤ 69) → g "pte" (c.l "e") = c.l "f" ∧ c.l "f" ≠ 0
  shX : (c.pc = 57 ∨ c.pc = 60) → c.l "x" = g "pte" (c.l "e")
  shXn : c.pc = 60 → c.l "x" ≠ 0
  shProt : (c.pc = 62 ∨ c.pc = 69) → g "prm" (c.l "e") = c.l "prot"
  shW : c.pc = 63 → g "prm" (c.l "e") = 1
  shCow : (64 ≤ c.pc ∧ c.pc ≤ 68) → c.l "prot" = 8
  shWord : c.pc = 65 → c.l "word" = 8
  shDone : (66 ≤ c.pc ∧ c.pc ≤ 68) → g "prm" (c.l "e") = 8
  shCode : (69 ≤ c.pc ∧ c.pc ≤ 72) → c.l "f" ≠ 0 → c.l "prot" = 0 ∨ c.l "prot" = 8
  -- the fault
  g0 : (117 ≤ c.pc ∧ c.pc ≤ 152) → c.l "g" = 0
  cwX0 : c.pc = 128 → c.l "x" = g "pte" (c.l "e")
  cwX : (129 ≤ c.pc ∧ c.pc ≤ 147) → g "pte" (c.l "e") = c.l "x" ∧ c.l "x" ≠ 0
  cwP : c.pc = 130 → c.l "prot" = g "prm" (c.l "e")
  cwCow : ((131 ≤ c.pc ∧ c.pc ≤ 136) ∨ (138 ≤ c.pc ∧ c.pc ≤ 147)) → g "prm" (c.l "e") = 8
  cwF : (132 ≤ c.pc ∧ c.pc ≤ 153) → c.l "f" = c.l "x" ∧ c.l "f" ≠ 0
  so1 : c.pc = 133 → c.l "d" ≤ g "dropped" (c.l "f")
  so2 : c.pc = 134 → c.l "s" = c.l "d" →
    g "shared" (c.l "f") = c.l "d" ∧ g "dropped" (c.l "f") = c.l "d"
  so3 : (c.pc = 135 ∨ c.pc = 136) → g "shared" (c.l "f") = g "dropped" (c.l "f")
  cwW1 : c.pc = 136 → c.l "word" = 1
  cwWord : (c.pc = 151 ∨ c.pc = 152) → c.l "word" = c.l "n"
  cwPrm : c.pc = 152 → g "prm" (c.l "e") = 1
  gNe : c.pc = 159 → c.l "g" ≠ 0
  -- the unmap
  unX0 : c.pc = 179 → c.l "x" = g "pte" (c.l "e")
  unX : (c.pc = 180 ∨ c.pc = 181) → g "pte" (c.l "e") = c.l "x" ∧ c.l "x" ≠ 0
  unF : c.pc = 181 → c.l "f" = c.l "x"
  unE : (182 ≤ c.pc ∧ c.pc ≤ 184) → g "pte" (c.l "e") = 0
  -- a drop, at each place it is inlined
  dropF : (c.pc = 36 ∨ c.pc = 72 ∨ c.pc = 74 ∨ c.pc = 106 ∨ c.pc = 160 ∨ c.pc = 188 ∨ inWin c.pc ∨
           c.pc = 40 ∨ c.pc = 78 ∨ c.pc = 110 ∨ c.pc = 164 ∨ c.pc = 192 ∨ (182 ≤ c.pc ∧ c.pc ≤ 184)) → c.l "f" ≠ 0
  win : (c.pc = 37 ∨ c.pc = 38 ∨ c.pc = 75 ∨ c.pc = 76 ∨ c.pc = 107 ∨ c.pc = 108 ∨ c.pc = 161 ∨ c.pc = 162 ∨
         c.pc = 189 ∨ c.pc = 190) → c.l "d" + 1 ≤ g "dropped" (c.l "f")
  last : (c.pc = 38 ∨ c.pc = 76 ∨ c.pc = 108 ∨ c.pc = 162 ∨ c.pc = 190) → c.l "s" = c.l "d" →
    g "shared" (c.l "f") = c.l "d" ∧ g "dropped" (c.l "f") = c.l "d" + 1
  rest : (c.pc = 39 ∨ c.pc = 77 ∨ c.pc = 109 ∨ c.pc = 163 ∨ c.pc = 191) →
    g "shared" (c.l "f") = c.l "d" ∧ g "dropped" (c.l "f") = c.l "d" + 1
  fr : (c.pc = 40 ∨ c.pc = 78 ∨ c.pc = 110 ∨ c.pc = 164 ∨ c.pc = 192) →
    g "shared" (c.l "f") = g "dropped" (c.l "f")

structure Inv (s : Sys n) : Prop where
  ids : ∀ c, (s.cpu c).id = c.val
  cpu : ∀ c, CpuOK s.g (s.cpu c)
  /-- The count: a frame's `shared`, and one if it is live, is its
  `dropped` and its references: the entries that name it, the boxes,
  and what the CPUs hold in hand. -/
  cnt : ∀ x, x ≠ 0 → s.g "shared" x + s.g "live" x =
    s.g "dropped" x + countBelow s.g "pte" x NE + cpuSum s.cpu (H x) + B s.g x
  free : ∀ x, x ≠ 0 → s.g "live" x = 0 → s.g "shared" x = s.g "dropped" x
  liveB : ∀ x, s.g "live" x ≤ 1
  recent : ∀ c c', c ≠ c' → T s.g (s.cpu c) → T s.g (s.cpu c') → (s.cpu c).l "f" ≠ (s.cpu c').l "f"
  /-- A frame mapped writable has one reference. -/
  wsingle : ∀ e, e < NE → s.g "pte" e ≠ 0 → s.g "prm" e = 1 →
    s.g "shared" (s.g "pte" e) = s.g "dropped" (s.g "pte" e)
  prmC : ∀ e, Code3 (s.g "prm" e)
  /-- No entry beyond the test's is mapped. -/
  entB : ∀ e, NE ≤ e → s.g "pte" e = 0

theorem inv_init : Inv (init n) where
  ids := fun _ => rfl
  cpu := fun c => by constructor <;> simp [init, holdsL, inWin]
  cnt := fun x hx => by
    have h1 : cpuSum (init n).cpu (H x) = 0 := cpuSum_eq_zero (fun c => by simp [H, init, Ne.symm hx])
    have h2 : countBelow (init n).g "pte" x NE = 0 := by simp [countBelow, NE, init, Ne.symm hx]
    rw [h1, h2]; simp [init, B, Ne.symm hx]
  free := fun _ _ _ => rfl
  liveB := fun _ => Nat.zero_le _
  recent := fun c c' _ h => by simp [T, inWin, init] at h
  wsingle := fun e _ h => absurd rfl h
  prmC := fun _ => Or.inl rfl
  entB := fun _ _ => rfl

/-! ## The count's first consequences -/

/-- Two entries that name a frame are two references. -/
theorem countBelow_two (g : Store) (w : String) (x : Nat) :
    ∀ m i j, i < j → j < m → g w i = x → g w j = x → 2 ≤ countBelow g w x m
  | 0, _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | m + 1, i, j, hij, hjm, ei, ej => by
    simp only [countBelow]
    by_cases hj : j = m
    · subst hj
      have := countBelow_pos g w x j i hij ei
      simp only [ej, ite_true]; omega
    · have := countBelow_two g w x m i j hij (by omega) ei ej
      omega

/-- A frame with a reference is live: none is freed while mapped, in a
box or in hand. -/
theorem Inv.ref_live (h : Inv s) (x : Nat) (hx : x ≠ 0)
    (hr : 1 ≤ countBelow s.g "pte" x NE + cpuSum s.cpu (H x) + B s.g x) : s.g "live" x = 1 := by
  have h1 := h.cnt x hx
  have h3 := h.liveB x
  have h4 := h.free x hx
  by_cases e : s.g "live" x = 0
  · have := h4 e; omega
  · omega

/-- A mapped frame is live. -/
theorem Inv.mapped_live (h : Inv s) (e : Nat) (he : s.g "pte" e ≠ 0) : s.g "live" (s.g "pte" e) = 1 := by
  have hlt : e < NE := by
    refine Classical.byContradiction fun hn => he (h.entB e (by omega))
  have := countBelow_pos s.g "pte" (s.g "pte" e) NE e hlt rfl
  exact h.ref_live _ he (by omega)

/-- A frame mapped writable is mapped by that entry alone, is in no
box and in no CPU's hand. -/
theorem Inv.writable_single (h : Inv s) (e : Nat) (he : s.g "pte" e ≠ 0) (hw : s.g "prm" e = 1) :
    countBelow s.g "pte" (s.g "pte" e) NE = 1 ∧ cpuSum s.cpu (H (s.g "pte" e)) = 0 ∧ B s.g (s.g "pte" e) = 0 := by
  have hlt : e < NE := by
    refine Classical.byContradiction fun hn => he (h.entB e (by omega))
  have h1 := h.cnt _ he
  have h2 := h.wsingle e hlt he hw
  have h3 := h.liveB (s.g "pte" e)
  have h4 := countBelow_pos s.g "pte" (s.g "pte" e) NE e hlt rfl
  omega

end VM.Cow
