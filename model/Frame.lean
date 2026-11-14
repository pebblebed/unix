-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Wait
import model.Refine

/-!
# model/Frame.lean

What one step leaves alone, read off the instruction's text: the
generic half of a step theorem by table (HACKING.md, "A step theorem
by table").

Most instructions of a large program keep an invariant for a reason
that is in the program's text: the instruction writes no word and no
local the clause reads, and where it goes the clause's range is the
one it came from. Such a reason is a Bool of one instruction and its
pc; a lemma says that an instruction which passes it keeps the
clause, and `decide +kernel` runs it over the program. Only the
instructions that fail it get a case each.

Here are the facts every such lemma starts from, so that a module
writes its check and nothing about `step`:

* `step_keepsW`: a step whose instruction writes no word of the
  array `w` (`Instr.keepsW`: a Bool of the instruction) leaves the
  array as it was, whatever the instruction is, a switch included
  (`exec_keepsW` is the same of `execInstr`);
* `step_cpu`: after a plain instruction (no switch, no context
  made) the CPU is `execInstr`'s, of which model/Wait.lean says
  where its pc is (`Wait.exec_pc_mem`, in `Instr.nextPcs`), that
  its id is kept (`Wait.exec_id`) and every local the instruction
  does not assign (`Wait.exec_keeps`, by `Instr.def?`);
* `allPcs` and `allPcs_get`: a check run over the first `N` pcs of
  a listing but an excepted set, and what it gives at one pc.

scheduler/whole2_dw.lean is the worked example: 239 instructions,
two facts of each, formerly a `simp` an instruction.
concurrency/lend_walk2_count.lean is the second: an invariant's
own step theorem, the instructions that pass taken out of its
windows.
-/

namespace Model

variable {n : Nat}

/-- The instruction writes no word of the array `w`. -/
def Instr.keepsW (w : String) (ins : Instr) : Bool :=
  match ins.wref? with
  | some r => r.name != w
  | none => true

/-- A step whose instruction writes no word of `w` leaves `w`. -/
theorem step_keepsW {prog : List Instr} {s : Sys n} {k : Fin n} {v : Nat} {w : String}
    (h : ∀ ins, prog[(s.cpu k).pc]? = some ins → ins.keepsW w = true) (x : Nat) :
    (step prog s k v).g w x = s.g w x := by
  cases hi : prog[(s.cpu k).pc]? with
  | none => rw [step_none hi]
  | some ins =>
    have hk := h ins hi
    by_cases hp : ins.plain = true
    · rw [step_plain hi hp]
      refine Wait.exec_g_frame ins s.g (s.cpu k) v ?_
      intro r hr ⟨e, _⟩
      simp [Instr.keepsW, hr, e] at hk
    · unfold step; rw [hi]
      cases ins <;> first | rfl | (exact absurd rfl hp)

/-- An instruction that writes no word of `w` leaves `w`. -/
theorem exec_keepsW {ins : Instr} {w : String} (h : ins.keepsW w = true) (g : Store) (c : Cpu)
    (v : Nat) : (execInstr g c v ins).1 w = g w := by
  funext x
  refine Wait.exec_g_frame ins g c v ?_
  intro r hr ⟨e, _⟩
  simp [Instr.keepsW, hr, e] at h

/-- The CPU after a plain instruction. -/
theorem step_cpu {prog : List Instr} {s : Sys n} {k : Fin n} {v : Nat} {ins : Instr}
    (hi : prog[(s.cpu k).pc]? = some ins) (hp : ins.plain = true) :
    (step prog s k v).cpu k = (execInstr s.g (s.cpu k) v ins).2 := by
  rw [step_plain hi hp]; exact upd_same _ _ _

/-- `f` holds of every instruction of `P` below `N` whose pc is not
excepted. -/
def allPcs (P : List Instr) (N : Nat) (ex : Nat → Bool) (f : Nat → Instr → Bool) : Bool :=
  (List.range N).all fun p => ex p || match P[p]? with
    | some i => f p i
    | none => false

theorem allPcs_get {P : List Instr} {N : Nat} {ex : Nat → Bool} {f : Nat → Instr → Bool}
    (h : allPcs P N ex f = true) {p : Nat} (hp : p < N) (he : ex p = false) :
    ∃ ins, P[p]? = some ins ∧ f p ins = true := by
  have := List.all_eq_true.1 h p (List.mem_range.2 hp)
  rw [he, Bool.false_or] at this
  revert this
  cases P[p]? with
  | none => simp
  | some i => exact fun hf => ⟨i, rfl, hf⟩

end Model
