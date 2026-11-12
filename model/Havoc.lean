-- Copyright 2026 Pebblebed Management Company, LLC.
import model.DRF

/-!
# model/Havoc.lean

A load whose reader relies on nothing about the value: an unlocked
peek that only decides what to do next under a lock (the requeue's
first read of `qof[t]`, scheduler/runqueue2.lean; the tick stub's
peek at a callout list's head, time/callout.lean). Such a load is a
plain read of a word other CPUs write, made with the reader's own
stores possibly pending, so neither model/DRF.lean's discipline nor
model/Lag.lean's stable words cover it, and they should not: the
word is not stable. What is true of it is that the program is right
whatever it returns.

The language already has a read of any value, `choose`, and that is
what this module uses: `havoc H prog` is `prog` with the load at each
pc `H` names replaced by a `choose` below the bound `H` gives there.
No instruction and no semantics is added. A `choose` is bounded and
a load is not, so the replacement needs the bound to be true of the
word, and that is the hypothesis `havoc_reachT` carries: in every
x86-TSO state `prog` reaches, a named load reads a value below its
bound. Then every x86-TSO run of `prog` is, step for step and state
for state, an x86-TSO run of `havoc H prog` (the value loaded is the
value chosen), and the theorems about TSO runs apply to the second
program, which has no such load.

The bound is an invariant of `prog` under TSO, of the kind "every
value of this array, in memory or pending, is at most N". It cannot
come from the SC proof through model/Lag.lean, which is what the
unlocked load is in the way of; `reachT_range` proves it directly on
the TSO steps, from a check of each instruction: what it writes to
the array is in range, given that what it reads from the array is.

How a client uses the two (scheduler/runqueue2_tso.lean): prove its
SC invariant of `havoc H prog`, whose steps are `prog`'s except at
the named pcs (`step_havoc`); apply model/Lag.lean to `havoc H prog`;
and reach `havoc H prog`'s TSO states from `prog`'s by
`havoc_reachT`. The theorems then speak of `prog`'s own TSO runs.
The C is emitted from `prog`, the program with the load.
-/

set_option warningAsError true

namespace Model

variable {n : Nat}

/-- An instruction with its load, if `ob` gives a bound, replaced by a
read of any value below the bound. -/
def Instr.havoc (ob : Option Nat) (ins : Instr) : Instr :=
  match ins, ob with
  | .load x _, some B => .choose x (.lit B)
  | ins, _ => ins

/-- `prog` with the load at each pc `H` names replaced by a read of
any value below `H`'s bound there. -/
def havoc (H : Nat → Option Nat) (prog : List Instr) : List Instr :=
  prog.mapIdx fun pc ins => ins.havoc (H pc)

@[simp] theorem Instr.havoc_none (ins : Instr) : ins.havoc none = ins := by
  cases ins <;> rfl

theorem havoc_getElem? (H : Nat → Option Nat) (prog : List Instr) (pc : Nat) :
    (havoc H prog)[pc]? = (prog[pc]?).map (Instr.havoc (H pc)) := by
  simp [havoc, List.getElem?_mapIdx]

/-- A pc `H` does not name keeps its instruction. -/
theorem havoc_getElem?_none {H : Nat → Option Nat} (prog : List Instr) {pc : Nat}
    (h : H pc = none) : (havoc H prog)[pc]? = prog[pc]? := by
  rw [havoc_getElem?, h]
  cases prog[pc]? <;> simp

/-- Under SC, a step at a pc `H` does not name is `prog`'s step. -/
theorem step_havoc {H : Nat → Option Nat} (prog : List Instr) (s : Sys n) (k : Fin n) (v : Nat)
    (h : H (s.cpu k).pc = none) : step (havoc H prog) s k v = step prog s k v := by
  unfold step
  rw [havoc_getElem?_none prog h]

/-- Under TSO, a step of `prog` is a step of `havoc H prog`: at a
named load whose value is below the bound, the step that chooses the
value loaded. -/
theorem stepT_havoc {H : Nat → Option Nat} (prog : List Instr) (s : SysT n) (i : Fin n) (v : Nat)
    (hb : ∀ x r B, prog[(s.cpu i).pc]? = some (.load x r) → H (s.cpu i).pc = some B →
      bufRead (s.buf i) s.g r.name (r.eval (s.cpu i)) < B) :
    ∃ v', stepT prog s i v = stepT (havoc H prog) s i v' := by
  cases hH : H (s.cpu i).pc with
  | none => exact ⟨v, by unfold stepT; rw [havoc_getElem?_none prog hH]⟩
  | some B =>
    cases hins : prog[(s.cpu i).pc]? with
    | none => exact ⟨v, by unfold stepT; rw [havoc_getElem?, hins]; rfl⟩
    | some ins =>
      have hget : (havoc H prog)[(s.cpu i).pc]? = some (ins.havoc (some B)) := by
        rw [havoc_getElem?, hins, hH]; rfl
      cases ins with
      | load x r =>
        refine ⟨bufRead (s.buf i) s.g r.name (r.eval (s.cpu i)), ?_⟩
        have hlt := hb x r B hins hH
        unfold stepT
        rw [hins, hget]
        simp [Instr.havoc, execT, Expr.eval, hlt]
      | _ => exact ⟨v, by unfold stepT; rw [hins, hget]; rfl⟩

/-- Every x86-TSO state `prog` reaches, `havoc H prog` reaches, if in
every such state a named load reads a value below its bound. -/
theorem havoc_reachT {H : Nat → Option Nat} {prog : List Instr}
    (hb : ∀ (T : SysT n) (i : Fin n) x r B, ReachT prog (initT n) T →
      prog[(T.cpu i).pc]? = some (.load x r) → H (T.cpu i).pc = some B →
      bufRead (T.buf i) T.g r.name (r.eval (T.cpu i)) < B)
    {T : SysT n} (h : ReachT prog (initT n) T) : ReachT (havoc H prog) (initT n) T := by
  induction h with
  | refl => exact .refl
  | exec i v hr ih =>
    obtain ⟨v', e⟩ := stepT_havoc (H := H) prog _ i v (fun x r B => hb _ i x r B hr)
    rw [e]; exact .exec i v' ih
  | flush i _ ih => exact .flush i ih

/-! ## A bound on an array's values under TSO -/

theorem bufDrain_le {A : String} {N : Nat} {g : Store} {b : Buf} (hg : ∀ τ, g A τ ≤ N)
    (hb : ∀ e, e ∈ b → e.1 = A → e.2.2 ≤ N) : ∀ τ, bufDrain g b A τ ≤ N := by
  induction b generalizing g with
  | nil => exact hg
  | cons e t ih =>
    rw [bufDrain_cons]
    refine ih (fun τ => ?_) (fun e' he' => hb e' (List.mem_cons_of_mem _ he'))
    simp only [Store.set_def]
    split
    · next hc => exact hb e List.mem_cons_self hc.1.symm
    · exact hg τ

theorem bufRead_le {A : String} {N : Nat} {g : Store} {b : Buf} (hg : ∀ τ, g A τ ≤ N)
    (hb : ∀ e, e ∈ b → e.1 = A → e.2.2 ≤ N) (i : Nat) : bufRead b g A i ≤ N := by
  rw [bufRead_eq_bufDrain]; exact bufDrain_le hg hb i

/-- Every value of array `A`, in memory or pending in a buffer, is at
most `N` in every x86-TSO state `prog` reaches, and every CPU's
locals satisfy `L`: if each instruction, run on a state of which
that is true, leaves it true. The program has no context
operation. -/
theorem reachT_range {prog : List Instr} (A : String) (N : Nat) (L : Cpu → Prop)
    (hinit : ∀ id, L { pc := 0, id := id, l := fun _ => 0 })
    (hsw : ∀ (pc : Nat) a b, prog[pc]? ≠ some (Instr.switch a b))
    (hci : ∀ (pc : Nat) t p, prog[pc]? ≠ some (Instr.ctxinit t p))
    (hstep : ∀ (g : Store) (b : Buf) (c : Cpu) (v : Nat) (ins : Instr),
      prog[c.pc]? = some ins → L c → (∀ τ, g A τ ≤ N) → (∀ e, e ∈ b → e.1 = A → e.2.2 ≤ N) →
      L (execT g b c v ins).2.2 ∧ (∀ τ, (execT g b c v ins).1 A τ ≤ N) ∧
      (∀ e, e ∈ (execT g b c v ins).2.1 → e.1 = A → e.2.2 ≤ N))
    {T : SysT n} (h : ReachT prog (initT n) T) :
    (∀ τ, T.g A τ ≤ N) ∧ (∀ i e, e ∈ T.buf i → e.1 = A → e.2.2 ≤ N) ∧ ∀ i, L (T.cpu i) := by
  induction h with
  | refl => exact ⟨fun _ => Nat.zero_le _, fun _ e he => by simp [initT] at he, fun i => hinit _⟩
  | @exec s i v _ ih =>
    obtain ⟨hg, hb, hl⟩ := ih
    cases hins : prog[(s.cpu i).pc]? with
    | none => simp only [stepT, hins]; exact ⟨hg, hb, hl⟩
    | some ins =>
      obtain ⟨h1, h2, h3⟩ := hstep s.g (s.buf i) (s.cpu i) v ins hins (hl i) hg (hb i)
      have e : stepT prog s i v =
          { s with g := (execT s.g (s.buf i) (s.cpu i) v ins).1,
                   buf := upd s.buf i (execT s.g (s.buf i) (s.cpu i) v ins).2.1,
                   cpu := upd s.cpu i (execT s.g (s.buf i) (s.cpu i) v ins).2.2 } := by
        unfold stepT
        rw [hins]
        cases ins with
        | switch a b => exact absurd hins (hsw _ a b)
        | ctxinit t p => exact absurd hins (hci _ t p)
        | _ => rfl
      rw [e]
      refine ⟨h2, fun j e' he' => ?_, fun j => ?_⟩
      · by_cases hji : j = i
        · subst hji; simp only [upd_same] at he'; exact h3 e' he'
        · simp only [upd_ne _ _ _ _ hji] at he'; exact hb j e' he'
      · by_cases hji : j = i
        · subst hji; simp only [upd_same]; exact h1
        · simp only [upd_ne _ _ _ _ hji]; exact hl j
  | @flush s i _ ih =>
    obtain ⟨hg, hb, hl⟩ := ih
    unfold flushT
    cases hbi : s.buf i with
    | nil => exact ⟨hg, hb, hl⟩
    | cons e rest =>
      have hbi' : ∀ e', e' ∈ e :: rest → e'.1 = A → e'.2.2 ≤ N := fun e' he' => hb i e' (hbi ▸ he')
      refine ⟨fun τ => ?_, fun j e' he' => ?_, hl⟩
      · simp only [Store.set_def]
        split
        · next hc => exact hbi' e List.mem_cons_self hc.1.symm
        · exact hg τ
      · by_cases hji : j = i
        · subst hji; simp only [upd_same] at he'
          exact hbi' e' (List.mem_cons_of_mem _ he')
        · simp only [upd_ne _ _ _ _ hji] at he'; exact hb j e' he'

end Model
