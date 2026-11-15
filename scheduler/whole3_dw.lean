-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole3_j
import scheduler.dlist
import model.Frame

/-!
# scheduler/whole3_dw.lean

The third family's twin of scheduler/whole2_dw.lean (PLAN.md, X12b):
that module's statements and proofs over scheduler/whole3.lean's
program, the scheduler loop with the wake list's drain in batches, at
that program's pcs (scheduler/whole3_renum.py is the map), in
`Scheduler.Whole3`. What follows is that module's account with the
names and the pcs this family's: where it says "the second family" it
is this one that is meant, and where it says what the drain does
(that it takes its CPU's whole list and empties it), scheduler/
whole3_live.lean's header is the account that holds: a pass takes the
remainder or the list and makes at most a batch runnable.

The two facts scheduler/whole3_d.lean needs of every instruction of
the loop's program (scheduler/whole3.lean), read off its text: each
is a Bool of one instruction and its pc, one lemma that an
instruction which passes keeps the fact, and the check run over the
249 instructions by `decide +kernel` (model/Frame.lean; HACKING.md,
"A step theorem by table"). Two instructions fail the roles' check
and are evaluated at their pcs (`RX`). The module was a `simp` an
instruction, twice over, and the slowest but one of scheduler/
(235 s where this takes 5; PLAN.md, X6).

    nw_step      an instruction that is not one of the fourteen
                 stores of `qprev`, `qof` and `qlv` (`WR`) leaves
                 those three words as they were
    role_step    an instruction that is none of those, nor one of
                 the seven that change the witness (`WIT`: the link
                 stores and the pop), nor the switch, keeps its
                 CPU's roles: an excuse it had it has, an enqueue
                 before its link is still one for the same thread,
                 and it is at no pc where a clause speaks of a
                 store just made
    role_switch  the switch resumes a context that is in no enqueue
                 and no pick (`JQ`'s `ctx`), so in no role

The roles are the excuses of scheduler/dlist.lean's `DL`, as pcs and
locals of this program: `prevX`, `linkX`, `unlX`; the tail's is
whole3_j.lean's `stale`.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 2000

namespace Scheduler.Whole3
open Model Scheduler.Fifo

variable {n : Nat} {s : Sys n}

/-! ## The excuses, as roles of this program's CPUs -/

/-- The pick popped the thread before `b` and has not yet cleared
`b`'s `qprev`. -/
def prevX (c : Cpu) (b : Nat) : Prop := c.l "nx" = b ∧ b ≠ 0 ∧ (c.pc = 150 ∨ c.pc = 151)

/-- An enqueue linked `τ` and has not yet written its `qof`. -/
def linkX (c : Cpu) (τ : Nat) : Prop :=
  c.l "et" = τ ∧ (c.pc = 52 ∨ c.pc = 56 ∨ c.pc = 57 ∨ c.pc = 58 ∨
                  c.pc = 101 ∨ c.pc = 105 ∨ c.pc = 106 ∨ c.pc = 107 ∨
                  c.pc = 227 ∨ c.pc = 231 ∨ c.pc = 232 ∨ c.pc = 233)

/-- The pick popped `τ` and has not yet cleared its `qof`; or `τ` is
being linked. -/
def unlX (c : Cpu) (τ : Nat) : Prop :=
  (c.l "next" = τ ∧ τ ≠ 0 ∧ 150 ≤ c.pc ∧ c.pc ≤ 153) ∨ linkX c τ

/-- The pcs whose instruction stores to `qprev`, `qof` or `qlv`. -/
def WR (p : Nat) : Prop :=
  p = 50 ∨ p = 54 ∨ p = 57 ∨ p = 58 ∨ p = 99 ∨ p = 103 ∨ p = 106 ∨ p = 107 ∨
  p = 225 ∨ p = 229 ∨ p = 232 ∨ p = 233 ∨ p = 151 ∨ p = 153

/-- The pcs whose instruction changes the witness: the two link
stores of each enqueue, and the pop. -/
def WIT (p : Nat) : Prop :=
  p = 51 ∨ p = 55 ∨ p = 100 ∨ p = 104 ∨ p = 226 ∨ p = 230 ∨ p = 149

/-- A compare-and-swap of another word. -/
theorem ite_set_ne {c : Prop} [Decidable c] (g : Store) (a w : String) (i v x : Nat)
    (h : w ≠ a) : (if c then g.set a i v else g) w x = g w x := by
  split <;> simp [Store.set_def, h]

/-! ## The three words, by a table of the text -/

instance : DecidablePred WR := fun p => by unfold WR; infer_instance

/-- The instruction stores to none of `qprev`, `qof` and `qlv`. -/
def nwOK (_ : Nat) (ins : Instr) : Bool :=
  ins.keepsW "qprev" && ins.keepsW "qof" && ins.keepsW "qlv"

set_option maxRecDepth 100000 in
/-- Every instruction outside `WR` stores to none of them: the
program's text, read by the kernel. -/
theorem nw_tbl : allPcs progL 249 (fun p => decide (WR p)) nwOK = true := by decide +kernel

/-- Every other instruction leaves the three new words as they
were. -/
theorem nw_step (s : Sys n) (k : Fin n) (v : Nat) (hw : ¬ WR (s.cpu k).pc) :
    ∀ x, (step prog s k v).g "qprev" x = s.g "qprev" x ∧
         (step prog s k v).g "qof" x = s.g "qof" x ∧
         (step prog s k v).g "qlv" x = s.g "qlv" x := by
  have hf : ∀ ins, prog[(s.cpu k).pc]? = some ins → nwOK (s.cpu k).pc ins = true := by
    intro ins hi
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.1 hi
    rw [prog_length] at hlt
    obtain ⟨i, hi', hk⟩ := allPcs_get nw_tbl hlt (decide_eq_false hw)
    rw [prog_eq, hi'] at hi
    cases hi; exact hk
  simp only [nwOK, Bool.and_eq_true] at hf
  exact fun x => ⟨step_keepsW (fun i hi => (hf i hi).1.1) x, step_keepsW (fun i hi => (hf i hi).1.2) x,
    step_keepsW (fun i hi => (hf i hi).2) x⟩

/-- The pcs at which a clause speaks of an enqueue's own stores. -/
def PV (p : Nat) : Prop :=
  p = 51 ∨ p = 55 ∨ p = 58 ∨ p = 100 ∨ p = 104 ∨ p = 107 ∨ p = 226 ∨ p = 230 ∨ p = 233

/-- What a step that writes no new word and keeps the witness does
to its CPU's roles: none ends, and none begins. -/
def RoleKeep (c c' : Cpu) : Prop :=
  (∀ b, prevX c b → prevX c' b) ∧ (∀ τ, linkX c τ → linkX c' τ) ∧ (∀ τ, unlX c τ → unlX c' τ) ∧
  (siteWin c → siteWin c' ∧ c'.l "et" = c.l "et") ∧
  ¬ PV c'.pc ∧
  ((c'.pc = 150 ∨ c'.pc = 151) →
    c.pc = 150 ∧ c'.l "nx" = c.l "nx" ∧ c'.l "pi" = c.l "pi" ∧ c'.l "q" = c.l "q")

/-! ## The roles, by a table of the text

A role is a class of the pc and a local or two. An instruction
keeps a role its CPU has if every pc it can go to is in the role's
class and it assigns none of the role's locals; and it begins none
that `RoleKeep` forbids if it goes to no pc of `PV`, and to the
pick's window only from 150, with the window's locals as they
were. That is a Bool of the instruction and its pc (`rkOK`);
`rk_of_ok` is the one argument, and `rk_tbl` runs the check over
the text. -/

/-- The classes of the pc: `prevX`'s, `linkX`'s, the pick's half of
`unlX`, and `siteWin`'s. -/
abbrev pvP (p : Nat) : Prop := p = 150 ∨ p = 151
abbrev lkP (p : Nat) : Prop :=
  p = 52 ∨ p = 56 ∨ p = 57 ∨ p = 58 ∨ p = 101 ∨ p = 105 ∨ p = 106 ∨ p = 107 ∨
  p = 227 ∨ p = 231 ∨ p = 232 ∨ p = 233
abbrev unP (p : Nat) : Prop := 150 ≤ p ∧ p ≤ 153
abbrev stP (p : Nat) : Prop :=
  (33 ≤ p ∧ p ≤ 51) ∨ p = 53 ∨ p = 54 ∨ p = 55 ∨
  (82 ≤ p ∧ p ≤ 100) ∨ p = 102 ∨ p = 103 ∨ p = 104 ∨
  (208 ≤ p ∧ p ≤ 226) ∨ p = 228 ∨ p = 229 ∨ p = 230

instance : DecidablePred WIT := fun p => by unfold WIT; infer_instance
instance : DecidablePred PV := fun p => by unfold PV; infer_instance

/-- The instruction at `p` keeps its CPU's roles, by its text. -/
def rkOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain &&
  (ins.nextPcs p).all fun q =>
    decide (pvP p → pvP q ∧ ins.def? ≠ some "nx") &&
    decide (lkP p → lkP q ∧ ins.def? ≠ some "et") &&
    decide (unP p → unP q ∧ ins.def? ≠ some "next") &&
    decide (stP p → stP q ∧ ins.def? ≠ some "et") &&
    decide (¬ PV q) &&
    decide (pvP q → p = 150 ∧ ins.def? ≠ some "nx" ∧ ins.def? ≠ some "pi" ∧ ins.def? ≠ some "q")

/-- An instruction that passes the check keeps the roles. -/
theorem rk_of_ok {g : Store} {c : Cpu} {v : Nat} {ins : Instr} (h : rkOK c.pc ins = true) :
    RoleKeep c (execInstr g c v ins).2 := by
  simp only [rkOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h.2 _ (Wait.exec_pc_mem g c v ins)
  have hl : ∀ y, ins.def? ≠ some y → (execInstr g c v ins).2.l y = c.l y :=
    fun y hy => Wait.exec_keeps g c v hy
  refine ⟨fun b hb => ?_, fun τ ht => ?_, fun τ ht => ?_, fun hs => ?_, h5, fun hq => ?_⟩
  · obtain ⟨e, b0, hp⟩ := hb
    obtain ⟨hq, hn⟩ := h1 hp
    exact ⟨(hl _ hn).trans e, b0, hq⟩
  · obtain ⟨e, hp⟩ := ht
    obtain ⟨hq, hn⟩ := h2 hp
    exact ⟨(hl _ hn).trans e, hq⟩
  · rcases ht with ⟨e, t0, hp⟩ | ⟨e, hp⟩
    · obtain ⟨hq, hn⟩ := h3 hp
      exact Or.inl ⟨(hl _ hn).trans e, t0, hq⟩
    · obtain ⟨hq, hn⟩ := h2 hp
      exact Or.inr ⟨(hl _ hn).trans e, hq⟩
  · obtain ⟨hq, hn⟩ := h4 hs
    exact ⟨hq, hl _ hn⟩
  · obtain ⟨hp, n1, n2, n3⟩ := h6 hq
    exact ⟨hp, hl _ n1, hl _ n2, hl _ n3⟩

/-- The pcs that fail the check and get a case each: 28 jumps into
`siteWin` and 150 assigns `nx` inside the pick's window. -/
def RX (p : Nat) : Prop := p = 28 ∨ p = 150

instance : DecidablePred RX := fun p => by unfold RX; infer_instance

set_option maxRecDepth 100000 in
/-- Every instruction but the stores of the new words, the link
stores, the pop, the switch and the two of `RX` passes: the
program's text, read by the kernel. -/
theorem rk_tbl :
    allPcs progL 249 (fun p => decide (WR p ∨ WIT p ∨ p = 192 ∨ RX p)) rkOK = true := by
  decide +kernel

set_option hygiene false in
/-- An instruction of `RX`, by evaluation at its pc. -/
macro "rk_k " hp:ident : tactic => `(tactic| (
  unfold RoleKeep
  step_simp $hp prog_eq with [progL]
  first
  | (simp [prevX, linkX, unlX, siteWin, PV, upd_apply, $hp:ident]; done)
  | (simp [prevX, linkX, unlX, siteWin, PV, upd_apply, $hp:ident] <;> omega)
  | (split <;> simp_all [prevX, linkX, unlX, siteWin, PV, upd_apply, $hp:ident]; done)
  | (split <;> simp_all [prevX, linkX, unlX, siteWin, PV, upd_apply, $hp:ident] <;> omega)))

/-- Every instruction but the stores of the new words, the link
stores, the pop and the switch keeps its CPU's roles. -/
theorem role_step (s : Sys n) (k : Fin n) (v : Nat)
    (hw : ¬ WR (s.cpu k).pc) (hwit : ¬ WIT (s.cpu k).pc) (hsw : (s.cpu k).pc ≠ 192) :
    RoleKeep (s.cpu k) ((step prog s k v).cpu k) := by
  by_cases hh : 249 ≤ (s.cpu k).pc
  · have hnone : prog[(s.cpu k).pc]? = none := by
      apply List.getElem?_eq_none; rw [prog_length]; omega
    simp only [step, hnone]
    refine ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => ⟨h, rfl⟩, ?_, ?_⟩
    · unfold PV; omega
    · omega
  by_cases hp : (s.cpu k).pc = 28
  · rk_k hp
  by_cases hp' : (s.cpu k).pc = 150
  · rk_k hp'
  obtain ⟨ins, hi, hk⟩ := allPcs_get rk_tbl (Nat.lt_of_not_le hh)
    (decide_eq_false (fun h => h.elim hw (fun h => h.elim hwit (fun h => h.elim hsw
      (fun h => h.elim hp hp')))))
  rw [← prog_eq] at hi
  have hpl : ins.plain = true := by
    simp only [rkOK, Bool.and_eq_true] at hk; exact hk.1
  rw [step_cpu hi hpl]
  exact rk_of_ok hk

/-- The switch resumes a context that is in no enqueue and no pick,
so in no role. -/
theorem role_switch (s : Sys n) (k : Fin n) (v : Nat) (hctx : ∀ t, ¬ jreg (s.ctx t).pc)
    (hp : (s.cpu k).pc = 192) : RoleKeep (s.cpu k) ((step prog s k v).cpu k) := by
  have hc' : ¬ jreg ((step prog s k v).cpu k).pc := by
    step_simp hp prog_eq with [progL]
    simp only [upd_same]
    by_cases e : (s.cpu k).l "next" = (s.cpu k).l "cur"
    · rw [e]; simp [jreg]
    · simp only [upd_ne _ _ _ _ e]; exact hctx _
  refine ⟨fun b h => ?_, fun τ h => ?_, fun τ h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp [prevX, hp] at h
  · simp [linkX, hp] at h
  · simp [unlX, linkX, hp] at h
  · simp [siteWin, hp] at h
  · exact hc' (by unfold PV at h; unfold jreg; omega)
  · exact absurd (by unfold jreg; omega) hc'

end Scheduler.Whole3
