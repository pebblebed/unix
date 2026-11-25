-- Copyright 2026 Pebblebed Management Company, LLC.
import files.flight
import model.Cut
import model.TSO

/-!
# files/flight_inv.lean

Descriptors in flight (files/flight.lean): the invariant, its step
theorem, and what they say of a run.

A CPU `holds` file `x` once for the reference in its hand (`f`),
twice between the `file_get` and the hand-over of the second
reference, once for a file it has made or taken back and not yet put
in its hand (`x`), and once for a file `flight_drop` took out of a
cell and has not yet put (`g`); it holds nothing from the exchange
that gave its reference away (the park that succeeded, the add to the
references kept elsewhere, `file_put`'s compare-and-swap that
succeeded) to the assignment that empties the hand.

The invariant `Inv`:

* `cnt`: for every file, its count is the references kept elsewhere,
  plus the cells that name it, plus what the CPUs hold;
* each CPU's facts at its pc (`CpuOK`): its hand is empty where the
  text takes a file into it, the cell it names is a cell, and the
  count of references kept elsewhere it is about to take one from is
  not zero.

Proved of every reachable state (`Inv_reach`), whence:

* `flight_count`: the equation, of any number of CPUs;
* `freed_unnamed`: at count zero no cell names the file, no CPU holds
  it, and none is kept elsewhere: a file is freed (vnode.c's file_put,
  at the exchange that replaced a one) only when nothing is in
  flight;
* `cell_live`: a file a cell names has a count of at least one, so
  it is not freed while it is in flight;
* `held_live`: so has a file a CPU holds;
* `take_empties`, `park_fills`, `park_refused`: `flight_take`'s
  exchange leaves the cell empty and the hand with what it held;
  `flight_park`'s compare-and-swap of an empty cell leaves the cell
  with the hand's file and answers 0, and of a taken cell changes
  nothing. With `flight_count`: a reference parked is taken once;
* `flight_tso`: the program has no plain store, so every state an
  x86-TSO run reaches is one a sequentially consistent run reaches
  with every buffer empty, and the theorems hold of it.

Relied on, not proved here: `file_put` is the decrement (files/fdg.lean
has it so too; the release at zero is files/vnode.lean's); a count
does not wrap.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Flight
open Model

variable {n : Nat}

/-- The hand's file is a reference the CPU holds. -/
def handOK (c : Cpu) : Prop :=
  ¬ (c.pc = 45 ∨ c.pc = 51 ∨ c.pc = 60 ∨ (c.pc = 50 ∧ c.l "old" = 0) ∨
     ((c.pc = 56 ∨ c.pc = 59) ∧ c.l "sn" = c.l "ov"))

instance (c : Cpu) : Decidable (handOK c) := by unfold handOK; exact inferInstance

/-- A file made or taken back, not yet in the hand. -/
def newOK (c : Cpu) : Prop :=
  (c.pc = 7 ∧ c.l "old" = 0) ∨ c.pc = 8 ∨ (c.pc = 18 ∧ c.l "old" = c.l "e") ∨ c.pc = 19

instance (c : Cpu) : Decidable (newOK c) := by unfold newOK; exact inferInstance

/-- A file `flight_drop` took and has not yet put. -/
def dropOK (c : Cpu) : Prop :=
  c.pc = 30 ∨ c.pc = 31 ∨ c.pc = 32 ∨ c.pc = 34 ∨ c.pc = 35 ∨
    ((c.pc = 33 ∨ c.pc = 36) ∧ c.l "sn" ≠ c.l "ov")

instance (c : Cpu) : Decidable (dropOK c) := by unfold dropOK; exact inferInstance

/-- The references to `x` the CPU holds. -/
def holds (x : Nat) (c : Cpu) : Nat :=
  (if c.l "f" = x ∧ handOK c then 1 else 0) + (if c.l "f" = x ∧ c.pc = 41 then 1 else 0) +
  (if c.l "x" = x ∧ newOK c then 1 else 0) + (if c.l "g" = x ∧ dropOK c then 1 else 0)

/-- A CPU's facts at its pc. -/
structure CpuOK (g : Store) (c : Cpu) : Prop where
  fz  : (3 ≤ c.pc ∧ c.pc ≤ 8) ∨ (12 ≤ c.pc ∧ c.pc ≤ 19) ∨ (24 ≤ c.pc ∧ c.pc ≤ 26) ∨
        (28 ≤ c.pc ∧ c.pc ≤ 37) → c.l "f" = 0
  cb  : c.pc = 26 ∨ c.pc = 29 ∨ c.pc = 49 → c.l "c" < NC
  enz : c.pc = 17 → c.l "e" ≠ 0

structure Inv (s : Sys n) : Prop where
  cnt : ∀ x, x ≠ 0 →
    s.g "refs" x = s.g "ext" x + countBelow s.g "cell" x NC + cpuSum s.cpu (holds x)
  cpu : ∀ k, CpuOK s.g (s.cpu k)

theorem CpuOK.other {g g' : Store} {c : Cpu} (hc : CpuOK g c) : CpuOK g' c :=
  ⟨hc.fz, hc.cb, hc.enz⟩

/-- A file a CPU holds is counted. -/
theorem Inv.held_le {s : Sys n} (h : Inv s) (k : Fin n) (x : Nat) (hx : x ≠ 0) :
    holds x (s.cpu k) ≤ s.g "refs" x := by
  have := h.cnt x hx
  have := cpuSum_ge s.cpu (holds x) k
  omega

/-- The step, in one form: the stepping CPU's new record and the new
memory keep, for every file, the balance of the count against the
references kept elsewhere, the cells and what this CPU holds. -/
theorem Inv.move {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hk : CpuOK g' c')
    (hb : ∀ x, x ≠ 0 →
      g' "refs" x + s.g "ext" x + countBelow s.g "cell" x NC + holds x (s.cpu k) =
      s.g "refs" x + g' "ext" x + countBelow g' "cell" x NC + holds x c') :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine ⟨fun x hx => ?_, fun j => ?_⟩
  · have h1 := h.cnt x hx
    have h2 := hb x hx
    have h3 := cpuSum_upd s.cpu k c' (holds x)
    simp only at *
    omega
  · by_cases hjk : j = k
    · subst hjk; simpa [upd_apply] using hk
    · simpa [upd_apply, hjk] using (h.cpu j).other

theorem Inv_init : Inv (init n) := by
  refine ⟨fun x hx => ?_, fun k => ?_⟩
  · have hz : cpuSum (init n).cpu (holds x) = 0 := by
      apply cpuSum_eq_zero
      intro c
      simp [holds, init, handOK, newOK, dropOK, Ne.symm hx]
    have hc : ∀ m, countBelow (init n).g "cell" x m = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        have h0 : (init n).g "cell" m = 0 := rfl
        simp [countBelow, ih, h0, Ne.symm hx]
    rw [hz, hc]; simp [init]
  · constructor <;> simp [init]

theorem NC_eq : NC = 3 := rfl

theorem cnt_refs (g : Store) (i u x m : Nat) :
    countBelow (g.set "refs" i u) "cell" x m = countBelow g "cell" x m :=
  countBelow_set_other g "cell" "refs" (by decide) x i u m

theorem cnt_ext (g : Store) (i u x m : Nat) :
    countBelow (g.set "ext" i u) "cell" x m = countBelow g "cell" x m :=
  countBelow_set_other g "cell" "ext" (by decide) x i u m

set_option hygiene false in
/-- The stepping CPU's facts at the new pc. -/
macro "fcl " hp:ident : tactic =>
  `(tactic| (have hk := h.cpu k
             obtain ⟨c1, c2, c3⟩ := hk
             cut_clauses [$hp:ident, upd_apply, NC_eq, Nat.reduceAdd] <;>
               (try simp_all) <;>
               (try simp only [decide_eq_false_iff_not, decide_eq_true_eq] at *) <;> (try omega) <;>
               (try (by_cases hv : v < 3 <;> simp [hv] <;> omega))))

set_option hygiene false in
/-- The balance of a step that writes no word: the CPU holds what it
held. -/
macro "fhold " hp:ident : tactic =>
  `(tactic| (intro x hx
             have hx' : ¬ 0 = x := fun e => hx e.symm
             have hf := (h.cpu k).fz
             simp only [holds, handOK, newOK, dropOK, $hp:ident, upd_apply, Nat.reduceEqDiff,
               Nat.reduceLeDiff, false_or, or_false, and_false, false_and, or_self, true_and,
               and_true, not_false_eq_true, true_or, or_true, true_implies, false_implies,
               not_true_eq_false, ite_true, ite_false, ↓reduceIte] at hf ⊢ <;>
             (try simp_all) <;> (try omega)))

set_option hygiene false in
/-- The balance of a step that stores to a count or to the references
kept elsewhere of the file `t` names. -/
macro "fbal " hp:ident " with " t:term : tactic =>
  `(tactic| (intro x hx
             have hx' : ¬ 0 = x := fun e => hx e.symm
             have hf := (h.cpu k).fz
             have hen := (h.cpu k).enz
             have hle := h.held_le k x hx
             by_cases he : $t = x <;>
             simp only [holds, handOK, newOK, dropOK, $hp:ident, upd_apply, Store.set_def, cnt_refs, cnt_ext,
               Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.reduceAdd, false_or, or_false, and_false, false_and,
               or_self, true_and, and_true, not_false_eq_true, true_or, or_true, true_implies, false_implies,
               not_true_eq_false, ite_true, ite_false, ↓reduceIte, he, String.reduceEq, reduceCtorEq] at hf hen hle ⊢ <;>
             (try simp_all) <;> (try omega)))

set_option hygiene false in
/-- The balance of a step that stores `u` to the CPU's cell, for the
file `t` names. -/
macro "fbalc " hp:ident " with " u:term ", " t:term : tactic =>
  `(tactic| (intro x hx
             have hx' : ¬ 0 = x := fun e => hx e.symm
             have hf := (h.cpu k).fz
             have hle := h.held_le k x hx
             have hcs := countBelow_set s.g "cell" x ((s.cpu k).l "c") $u NC
               ((h.cpu k).cb (by simp only [$hp:ident]; decide))
             by_cases he : $t = x <;>
             simp only [holds, handOK, newOK, dropOK, $hp:ident, upd_apply, Store.set_def,
               Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.reduceAdd, false_or, or_false, and_false, false_and,
               or_self, true_and, and_true, not_false_eq_true, true_or, or_true, true_implies, false_implies,
               not_true_eq_false, ite_true, ite_false, ↓reduceIte, he, String.reduceEq, reduceCtorEq] at hf hle hcs ⊢ <;>
             (try simp_all) <;> (try omega)))

set_option hygiene false in
/-- A compare-and-swap of a count or of the references kept
elsewhere: `cond` is that it succeeds. -/
macro "fcas " hp:ident " if " cond:term " with " t:term : tactic =>
  `(tactic| (step_simp $hp prog_eq
             by_cases hc : $cond <;> simp only [hc, ite_true, ite_false] <;>
             (refine Inv.move h k _ _ ?_ ?_
              · fcl $hp
              · fbal $hp with $t)))

set_option hygiene false in
/-- An atomic add. -/
macro "fadd " hp:ident " with " t:term : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine Inv.move h k _ _ ?_ ?_
             · fcl $hp
             · fbal $hp with $t))

set_option hygiene false in
/-- An exchange of the CPU's cell for empty. -/
macro "fxchg " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine Inv.move h k _ _ ?_ ?_
             · fcl $hp
             · fbalc $hp with 0, s.g "cell" ((s.cpu k).l "c")))

set_option hygiene false in
/-- An instruction that writes no word. -/
macro "floc " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine Inv.move h k _ _ ?_ ?_
             · fcl $hp
             · fhold $hp))

set_option hygiene false in
/-- A branch. -/
macro "fbr " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             (try split) <;> (try (rename_i hc; first | (replace hc := of_decide_eq_true hc) | (replace hc := fun hx => hc (decide_eq_true hx)) | (simp at hc) | skip)) <;>
             (refine Inv.move h k _ _ ?_ ?_
              · fcl $hp
              · fhold $hp)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem Inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 62 with hp
  · fbr hp        -- 0
  · floc hp        -- 1
  · fbr hp        -- 2
  · fbr hp        -- 3
  · floc hp        -- 4
  · fbr hp        -- 5
  · fcas hp if s.g "refs" ((s.cpu k).l "x") = 0 with (s.cpu k).l "x"        -- 6
  · fbr hp        -- 7
  · floc hp        -- 8
  · floc hp        -- 9
  · floc hp        -- 10
  · floc hp        -- 11
  · fbr hp        -- 12
  · floc hp        -- 13
  · fbr hp        -- 14
  · floc hp        -- 15
  · fbr hp        -- 16
  · fcas hp if s.g "ext" ((s.cpu k).l "x") = (s.cpu k).l "e" with (s.cpu k).l "x"        -- 17
  · fbr hp        -- 18
  · floc hp        -- 19
  · floc hp        -- 20
  · floc hp        -- 21
  · floc hp        -- 22
  · floc hp        -- 23
  · fbr hp        -- 24
  · floc hp        -- 25
  · fxchg hp        -- 26
  · floc hp        -- 27
  · floc hp        -- 28
  · fxchg hp        -- 29
  · fbr hp        -- 30
  · floc hp        -- 31
  · fcas hp if s.g "refs" ((s.cpu k).l "g") = (s.cpu k).l "ov" with (s.cpu k).l "g"        -- 32
  · fbr hp        -- 33
  · floc hp        -- 34
  · fcas hp if s.g "refs" ((s.cpu k).l "g") = (s.cpu k).l "ov" with (s.cpu k).l "g"        -- 35
  · floc hp        -- 36
  · floc hp        -- 37
  · floc hp        -- 38
  · fbr hp        -- 39
  · fadd hp with (s.cpu k).l "f"        -- 40
  · fadd hp with (s.cpu k).l "f"        -- 41
  · floc hp        -- 42
  · fbr hp        -- 43
  · fadd hp with (s.cpu k).l "f"        -- 44
  · floc hp        -- 45
  · floc hp        -- 46
  · fbr hp        -- 47
  · floc hp        -- 48
  · step_simp hp prog_eq        -- 49
    by_cases hc : s.g "cell" ((s.cpu k).l "c") = 0 <;> simp only [hc, ite_true, ite_false] <;>
    refine Inv.move h k _ _ ?_ ?_
    · fcl hp
    · fbalc hp with (s.cpu k).l "f", (s.cpu k).l "f"
    · fcl hp
    · fbal hp with (s.cpu k).l "f"
  · fbr hp        -- 50
  · floc hp        -- 51
  · floc hp        -- 52
  · floc hp        -- 53
  · floc hp        -- 54
  · fcas hp if s.g "refs" ((s.cpu k).l "f") = (s.cpu k).l "ov" with (s.cpu k).l "f"        -- 55
  · fbr hp        -- 56
  · floc hp        -- 57
  · fcas hp if s.g "refs" ((s.cpu k).l "f") = (s.cpu k).l "ov" with (s.cpu k).l "f"        -- 58
  · floc hp        -- 59
  · floc hp        -- 60
  · floc hp        -- 61
  · step_halted prog prog_eq h (s.cpu k).pc

theorem Inv_reach {s : Sys n} (hr : Reach prog (init n) s) : Inv s :=
  Reach.inv Inv_init (fun s i v h => Inv_step s i v h) hr

/-! ## What the invariant says of a run -/

/-- A file's count is the references kept elsewhere, the cells that
name it and what the CPUs hold: a reference in flight is counted. -/
theorem flight_count {s : Sys n} (hr : Reach prog (init n) s) (x : Nat) (hx : x ≠ 0) :
    s.g "refs" x = s.g "ext" x + countBelow s.g "cell" x NC + cpuSum s.cpu (holds x) :=
  (Inv_reach hr).cnt x hx

/-- A file a cell names is not freed: its count is at least one. -/
theorem cell_live {s : Sys n} (hr : Reach prog (init n) s) (i x : Nat) (hi : i < NC) (hx : x ≠ 0)
    (hc : s.g "cell" i = x) : 1 ≤ s.g "refs" x := by
  have h1 := flight_count hr x hx
  have h2 := countBelow_pos s.g "cell" x NC i hi hc
  omega

/-- A file a CPU holds is not freed. -/
theorem held_live {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n) (x : Nat) (hx : x ≠ 0) :
    holds x (s.cpu k) ≤ s.g "refs" x :=
  (Inv_reach hr).held_le k x hx

/-- At count zero nothing is left: no reference kept elsewhere, no
cell naming the file, no CPU holding it. So the free at zero is of a
file with nothing in flight. -/
theorem freed_unnamed {s : Sys n} (hr : Reach prog (init n) s) (x : Nat) (hx : x ≠ 0)
    (hz : s.g "refs" x = 0) :
    s.g "ext" x = 0 ∧ (∀ i, i < NC → s.g "cell" i ≠ x) ∧ ∀ k, holds x (s.cpu k) = 0 := by
  have h1 := flight_count hr x hx
  refine ⟨by omega, fun i hi hc => ?_, fun k => ?_⟩
  · have := cell_live hr i x hi hx hc; omega
  · have := held_live hr k x hx; omega

/-- `flight_take`'s exchange leaves the cell empty and the hand with
what the cell held. -/
theorem take_empties (s : Sys n) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 26) :
    (step prog s k v).g "cell" ((s.cpu k).l "c") = 0 ∧
      ((step prog s k v).cpu k).l "f" = s.g "cell" ((s.cpu k).l "c") := by
  step_simp hp prog_eq
  simp [Store.set_def, upd_apply]

/-- `flight_park`'s compare-and-swap of an empty cell leaves the cell
with the hand's file and answers 0. -/
theorem park_fills (s : Sys n) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 49)
    (he : s.g "cell" ((s.cpu k).l "c") = 0) :
    (step prog s k v).g "cell" ((s.cpu k).l "c") = (s.cpu k).l "f" ∧
      ((step prog s k v).cpu k).l "old" = 0 := by
  step_simp hp prog_eq
  simp [Store.set_def, upd_apply, he]

/-- A cell that is taken answers the hand's park with its file and is
left as it was: the caller keeps its reference. -/
theorem park_refused (s : Sys n) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 49)
    (he : s.g "cell" ((s.cpu k).l "c") ≠ 0) :
    (step prog s k v).g = s.g ∧ ((step prog s k v).cpu k).l "old" ≠ 0 := by
  step_simp hp prog_eq
  simp [Store.set_def, upd_apply, he]

/-! ## x86-TSO -/

/-- The program has no plain store. -/
theorem prog_storeFree : storeFree prog = true := by
  rw [prog_eq]; decide

/-- Every state an x86-TSO run reaches is one a sequentially
consistent run reaches, with every store buffer empty. -/
theorem flight_tso {T : SysT n} (h : ReachT prog (initT n) T) :
    Reach prog (init n) T.toSC ∧ ∀ j, T.buf j = [] :=
  ReachT_storeFree prog_storeFree h

theorem flight_count_tso {T : SysT n} (h : ReachT prog (initT n) T) (x : Nat) (hx : x ≠ 0) :
    T.g "refs" x = T.g "ext" x + countBelow T.g "cell" x NC + cpuSum T.cpu (holds x) :=
  flight_count (flight_tso h).1 x hx

theorem freed_unnamed_tso {T : SysT n} (h : ReachT prog (initT n) T) (x : Nat) (hx : x ≠ 0)
    (hz : T.g "refs" x = 0) :
    T.g "ext" x = 0 ∧ (∀ i, i < NC → T.g "cell" i ≠ x) ∧ ∀ k, holds x (T.cpu k) = 0 :=
  freed_unnamed (flight_tso h).1 x hx hz

theorem cell_live_tso {T : SysT n} (h : ReachT prog (initT n) T) (i x : Nat) (hi : i < NC) (hx : x ≠ 0)
    (hc : T.g "cell" i = x) : 1 ≤ T.g "refs" x :=
  cell_live (flight_tso h).1 i x hi hx hc

/-- info: 'Files.Flight.Inv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Inv_reach
/-- info: 'Files.Flight.freed_unnamed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms freed_unnamed
/-- info: 'Files.Flight.flight_tso' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms flight_tso

end Files.Flight
