-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Sim
import model.Count

/-!
# files/vcount_model.lean

What files/vcount.lean needs of the model to run one program's
instruction as a step of another's: an instruction moved to a new
address (`shiftI`, `exec_shift`), and an instruction run on a memory
in which one word is seen through a function (`over`, `exec_over`:
the instruction does not touch that word, so the view commutes with
it). Nothing here is about files.
-/

set_option warningAsError true

namespace Files.Join
open Model

variable {n : Nat}

/-! ## An instruction at another address -/

/-- An instruction with its jump targets moved up by `d`. -/
def shiftI (d : Nat) : Instr → Instr
  | .br c t => .br c (t + d)
  | .jmp t => .jmp (t + d)
  | i => i

theorem eval_pc (c : Cpu) (p : Nat) (e : Expr) : Expr.eval { c with pc := p } e = Expr.eval c e := by
  induction e with
  | lit _ => rfl
  | var _ => rfl
  | cpu => rfl
  | sym _ _ => rfl
  | add a b iha ihb => simp only [Expr.eval, iha, ihb]
  | mul a b iha ihb => simp only [Expr.eval, iha, ihb]
  | mod a b iha ihb => simp only [Expr.eval, iha, ihb]
  | sub a b iha ihb => simp only [Expr.eval, iha, ihb]

theorem ref_pc (c : Cpu) (p : Nat) (r : Ref) : Ref.eval { c with pc := p } r = Ref.eval c r := by
  unfold Ref.eval; cases r.idx with
  | none => rfl
  | some i => exact eval_pc c p i

theorem cond_pc (c : Cpu) (p : Nat) (b : Cond) : Cond.eval { c with pc := p } b = Cond.eval c b := by
  induction b with
  | tt => rfl
  | eq a b => simp only [Cond.eval, eval_pc]
  | ne a b => simp only [Cond.eval, eval_pc]
  | lt a b => simp only [Cond.eval, eval_pc]
  | and a b iha ihb => simp only [Cond.eval, iha, ihb]
  | or a b iha ihb => simp only [Cond.eval, iha, ihb]

/-- The memory after an instruction does not depend on the pc. -/
theorem exec_g_pc (g : Store) (c : Cpu) (v p : Nat) (ins : Instr) :
    (execInstr g { c with pc := p } v ins).1 = (execInstr g c v ins).1 := by
  cases ins <;> simp only [execInstr, eval_pc, ref_pc]

/-- Nor do the locals. -/
theorem exec_l_pc (g : Store) (c : Cpu) (v p : Nat) (ins : Instr) :
    (execInstr g { c with pc := p } v ins).2.l = (execInstr g c v ins).2.l := by
  cases ins <;> simp only [execInstr, eval_pc, ref_pc]

/-- The moved instruction, run `d` higher, arrives `d` higher. -/
theorem exec_pc_shift (g : Store) (c : Cpu) (v d : Nat) (ins : Instr) :
    (execInstr g { c with pc := c.pc + d } v (shiftI d ins)).2.pc = (execInstr g c v ins).2.pc + d := by
  cases ins <;> simp only [execInstr, shiftI, Nat.add_right_comm]
  case br cd t =>
    rw [cond_pc]; by_cases h : cd.eval c = true <;> simp [h, Nat.add_right_comm]

theorem exec_g_shift (g : Store) (c : Cpu) (v d p : Nat) (ins : Instr) :
    (execInstr g { c with pc := p } v (shiftI d ins)).1 = (execInstr g c v ins).1 := by
  cases ins <;> simp only [execInstr, shiftI, eval_pc, ref_pc]

theorem exec_l_shift (g : Store) (c : Cpu) (v d p : Nat) (ins : Instr) :
    (execInstr g { c with pc := p } v (shiftI d ins)).2.l = (execInstr g c v ins).2.l := by
  cases ins <;> simp only [execInstr, shiftI, eval_pc, ref_pc]

theorem shiftI_plain (d : Nat) (ins : Instr) : (shiftI d ins).plain = ins.plain := by
  cases ins <;> rfl

/-! ## What an instruction touches -/

/-- The shared word an instruction reads or writes. -/
def wordOf : Instr → Option String
  | .load _ r | .store r _ | .fetchAdd _ r _ | .cas _ r _ _ | .xchg _ r _ => some r.name
  | _ => none

/-- The local an instruction assigns. -/
def localOf : Instr → Option String
  | .assign x _ | .load x _ | .fetchAdd x _ _ | .cas x _ _ _ | .xchg x _ _ | .choose x _ => some x
  | _ => none

theorem wordOf_shift (d : Nat) (ins : Instr) : wordOf (shiftI d ins) = wordOf ins := by
  cases ins <;> rfl

theorem localOf_shift (d : Nat) (ins : Instr) : localOf (shiftI d ins) = localOf ins := by
  cases ins <;> rfl

/-- An instruction leaves every word but its own alone. -/
theorem exec_g_other (g : Store) (c : Cpu) (v : Nat) (ins : Instr) (w : String) (hw : wordOf ins ≠ some w)
    (i : Nat) : (execInstr g c v ins).1 w i = g w i := by
  cases ins <;> simp only [execInstr, wordOf, ne_eq, Option.some.injEq] at hw ⊢
  case store r e => simp [Store.set_def, Ne.symm hw]
  case fetchAdd x r e => simp [Store.set_def, Ne.symm hw]
  case xchg x r e => simp [Store.set_def, Ne.symm hw]
  case cas x r a b =>
    by_cases h : g r.name (r.eval c) = a.eval c <;> simp [h, Store.set_def, Ne.symm hw]

/-- An instruction leaves every local but its own alone. -/
theorem exec_l_other (g : Store) (c : Cpu) (v : Nat) (ins : Instr) (x : String) (hx : localOf ins ≠ some x) :
    (execInstr g c v ins).2.l x = c.l x := by
  cases ins <;> simp only [execInstr, localOf, ne_eq, Option.some.injEq] at hx ⊢ <;>
    simp [Ne.symm hx]

/-! ## One word seen through a function -/

/-- Memory with the word `W` seen through `h`: `h i a` for the value
`a` at index `i`. -/
def over (h : Nat → Nat → Nat) (W : String) (g : Store) : Store :=
  fun w i => if w = W then h i (g W i) else g w i

theorem over_same (h : Nat → Nat → Nat) (W : String) (g : Store) (i : Nat) : over h W g W i = h i (g W i) := by
  simp [over]

theorem over_ne (h : Nat → Nat → Nat) (W : String) (g : Store) {w : String} (hw : w ≠ W) (i : Nat) :
    over h W g w i = g w i := by
  simp [over, hw]

theorem over_set (h : Nat → Nat → Nat) (W : String) (g : Store) {w : String} (hw : w ≠ W) (i v : Nat) :
    over h W (g.set w i v) = (over h W g).set w i v := by
  funext w' i'
  by_cases e : w' = W
  · subst e; simp [over, Store.set_def, Ne.symm hw]
  · by_cases e2 : w' = w ∧ i' = i
    · obtain ⟨rfl, rfl⟩ := e2; simp [over, Store.set_def, e]
    · simp [over, Store.set_def, e, e2]

/-- An instruction that does not touch `W` runs the same under the
view, and the view of its result is its result under the view. -/
theorem exec_over (h : Nat → Nat → Nat) (W : String) (g : Store) (c : Cpu) (v : Nat) (ins : Instr)
    (hw : wordOf ins ≠ some W) :
    execInstr (over h W g) c v ins = (over h W (execInstr g c v ins).1, (execInstr g c v ins).2) := by
  cases ins <;> simp only [execInstr, wordOf, ne_eq, Option.some.injEq] at hw ⊢
  case load x r => rw [over_ne h W g hw]
  case store r e => rw [over_set h W g hw]
  case fetchAdd x r e => rw [over_ne h W g hw, over_set h W g hw]
  case xchg x r e => rw [over_ne h W g hw, over_set h W g hw]
  case cas x r a b =>
    rw [over_ne h W g hw]
    by_cases e : g r.name (r.eval c) = a.eval c
    · simp only [e, ite_true]; rw [over_set h W g hw]
    · simp only [e, ite_false]

/-- A count of an array's words is the same under a view of another
word. -/
theorem countBelow_over (h : Nat → Nat → Nat) (W : String) (g : Store) {w : String} (hw : w ≠ W) (x m : Nat) :
    countBelow (over h W g) w x m = countBelow g w x m :=
  countBelow_congr m (fun j _ => over_ne h W g hw j)

/-! ## A step, where the instruction is known -/

/-- The stepping CPU after a plain instruction. -/
theorem step_cpu_self {prog : List Instr} {s : Sys n} {k : Fin n} {v : Nat} {ins : Instr}
    (h : prog[(s.cpu k).pc]? = some ins) (hp : ins.plain = true) :
    (step prog s k v).cpu k = (execInstr s.g (s.cpu k) v ins).2 := by
  rw [step_plain h hp]; simp

theorem step_g {prog : List Instr} {s : Sys n} {k : Fin n} {v : Nat} {ins : Instr}
    (h : prog[(s.cpu k).pc]? = some ins) (hp : ins.plain = true) :
    (step prog s k v).g = (execInstr s.g (s.cpu k) v ins).1 := by
  rw [step_plain h hp]

theorem step_cpu_ne {prog : List Instr} {s : Sys n} {k c : Fin n} {v : Nat} (hc : c ≠ k) :
    (step prog s k v).cpu c = s.cpu c := Model.step_cpu_other prog s k c v hc

end Files.Join
