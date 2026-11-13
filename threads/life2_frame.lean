-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.life2_at
import threads.thread_life_inv

/-!
# threads/life2_frame.lean

The frame of an invariant that reads a CPU through a key, for
threads/life2.lean's program: threads/thread_life_inv.lean's
`neutral_step` with the key a parameter.

An invariant here is stated of memory masked to the words it reads
(`gM rw`) and of a key per CPU (`keyG cls rl`: a class of the pc, the
CPU's index, the locals it reads). An instruction that writes no such
word and no such local and whose successors have the pc's class
changes neither (`neutralG_frame`), which is a check of the program's
text. The token (threads/life2_tok.lean) and the cache's lock
(threads/life2_cache.lean) are stated so; threads/life2_inv.lean's
`key2` is the same shape with a role beside the class.
-/

set_option warningAsError true

namespace Threads.Life2
open Model
open Threads.Life (wword? wlocal?)

variable {n : Nat} {α : Type}

/-- What an invariant reads of a CPU: a class of its pc, its index,
some locals. -/
structure KeyG (α : Type) where
  k : α
  id : Nat
  l : String → Nat

def keyG (cls : Nat → α) (rl : String → Bool) (c : Cpu) : KeyG α :=
  { k := cls c.pc, id := c.id, l := fun x => if rl x then c.l x else 0 }

/-- Memory, of the words an invariant reads. -/
def gM (rw : String → Bool) (g : Store) : Store := fun w i => if rw w then g w i else 0

def neutralG [DecidableEq α] (cls : Nat → α) (rw rl : String → Bool) (p : Nat) (ins : Instr) :
    Bool :=
  ins.plain &&
  (match wword? ins with | some w => !rw w | none => true) &&
  (match wlocal? ins with | some x => !rl x | none => true) &&
  (ins.succs p).all (fun q => decide (cls q = cls p))

theorem gM_set_ne {rw : String → Bool} {g : Store} {w : String} (hw : rw w = false) (i v : Nat) :
    gM rw (g.set w i v) = gM rw g := by
  funext w' i'
  by_cases e : w' = w ∧ i' = i
  · obtain ⟨rfl, rfl⟩ := e; simp [gM, hw]
  · simp [gM, Store.set_def, e]

theorem gM_set {rw : String → Bool} {g : Store} {w : String} (hw : rw w = true) (i v : Nat) :
    gM rw (g.set w i v) = (gM rw g).set w i v := by
  funext w' i'
  by_cases e : w' = w ∧ i' = i
  · obtain ⟨rfl, rfl⟩ := e; simp [gM, hw]
  · simp [gM, Store.set_def, e]

theorem gM_at {rw : String → Bool} {g : Store} {w : String} (hw : rw w = true) (i : Nat) :
    gM rw g w i = g w i := by simp [gM, hw]

theorem exec_gM {rw : String → Bool} {g : Store} {c : Cpu} {v : Nat} {ins : Instr}
    (h : ∀ w, wword? ins = some w → rw w = false) : gM rw (execInstr g c v ins).1 = gM rw g := by
  cases ins <;> simp only [execInstr, wword?, Option.some.injEq, forall_eq'] at h ⊢ <;>
    first
    | rfl
    | exact gM_set_ne h _ _
    | (split
       · exact gM_set_ne h _ _
       · rfl)

theorem upd_keyG {rl : String → Bool} {l : String → Nat} {x : String} (hx : rl x = false)
    (v : Nat) :
    (fun y => if rl y = true then upd l x v y else 0) = (fun y => if rl y = true then l y else 0) := by
  funext y
  by_cases e : y = x
  · subst e; simp [hx]
  · simp [e]

theorem exec_keyG {cls : Nat → α} {rl : String → Bool} {g : Store} {c : Cpu} {v : Nat}
    {ins : Instr} (hp : ins.plain = true) (h : ∀ x, wlocal? ins = some x → rl x = false)
    (hs : ∀ q ∈ ins.succs c.pc, cls q = cls c.pc) :
    keyG cls rl (execInstr g c v ins).2 = keyG cls rl c := by
  have hpc := hs _ (exec_pc_succs g c v hp)
  have hl : (fun y => if rl y = true then (execInstr g c v ins).2.l y else 0) =
      (fun y => if rl y = true then c.l y else 0) := by
    cases ins <;> simp only [execInstr, wlocal?, Option.some.injEq, forall_eq'] at h ⊢ <;>
      first
      | rfl
      | exact upd_keyG h _
  simp only [keyG, hpc, exec_id, hl]

/-- A neutral instruction changes nothing the invariant reads. -/
theorem neutralG_frame [DecidableEq α] {cls : Nat → α} {rw rl : String → Bool} {s : Sys n}
    {k : Fin n} {v : Nat} {ins : Instr} (hins : prog[(s.cpu k).pc]? = some ins)
    (hn : neutralG cls rw rl (s.cpu k).pc ins = true) :
    gM rw (step prog s k v).g = gM rw s.g ∧
      ∀ c, keyG cls rl ((step prog s k v).cpu c) = keyG cls rl (s.cpu c) := by
  simp only [neutralG, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hn
  obtain ⟨⟨⟨hpl, hw⟩, hl⟩, hs⟩ := hn
  rw [step_plain hins hpl]
  refine ⟨?_, ?_⟩
  · refine exec_gM ?_
    intro w e; rw [e] at hw; simpa using hw
  · intro c
    by_cases hck : c = k
    · subst hck
      simp only [upd_same]
      refine exec_keyG hpl ?_ hs
      intro x e; rw [e] at hl; simpa using hl
    · simp only [upd_ne _ _ _ _ hck]

theorem keyG_upd (cls : Nat → α) (rl : String → Bool) (cpu : Fin n → Cpu) (k : Fin n)
    (c' : Cpu) :
    (fun c => keyG cls rl (upd cpu k c' c)) = upd (fun c => keyG cls rl (cpu c)) k (keyG cls rl c') := by
  funext c; by_cases h : c = k <;> simp [h]

theorem updK_cases {β : Type} (κ : Fin n → β) (k : Fin n) (κ' : β) (c : Fin n) :
    (c = k ∧ upd κ k κ' c = κ') ∨ (c ≠ k ∧ upd κ k κ' c = κ c) := by
  by_cases h : c = k
  · exact Or.inl ⟨h, by simp [h]⟩
  · exact Or.inr ⟨h, by simp [h]⟩

/-- The pcs of a list at which a check of the instruction holds. -/
def allAtG (f : Nat → Instr → Bool) (ps : List Nat) : Bool :=
  ps.all fun p => match progL[p]? with
    | some i => f p i
    | none => false

theorem allAtG_mem {f : Nat → Instr → Bool} {ps : List Nat} (h : allAtG f ps = true) {p : Nat}
    (hp : p ∈ ps) : ∃ ins, prog[p]? = some ins ∧ f p ins = true := by
  have := List.all_eq_true.1 h p hp
  rw [prog_eq]
  revert this
  cases progL[p]? with
  | none => simp
  | some i => exact fun hf => ⟨i, rfl, hf⟩

/-- The pcs whose instruction fails a check, by evaluation. -/
def leftG (f : Nat → Instr → Bool) : List Nat :=
  (List.range 400).filter fun p => match progL[p]? with
    | some i => !f p i
    | none => true

end Threads.Life2
