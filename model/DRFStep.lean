-- Copyright 2026 Pebblebed Management Company, LLC.
import model.DRF

/-!
# model/DRFStep.lean

`model/DRF.lean`'s footprint theorem for runs under a discipline.

`drf_tso_foot` there asks its footprint discipline of every state the
program reaches under SC, by any steps. A program proved under an
assumption on its callers (memory_management/slab_alloc/slab2_step.lean:
a step does not enter `slab_free`'s body with a pointer that is not
the caller's own and is in another CPU's hand) has an invariant only
of the states reached by allowed steps, and its footprint is a fact
of those states alone. The theorem's proof never looks at how a state
was reached: it is an induction over TSO steps that hands the SC
state of each to the footprint's hypotheses. This module is that
proof with two parameters: `A s k`, CPU `k`'s step from the SC state
`s` is allowed, and `R`, a set of SC states that holds the start and
is closed under allowed steps (the states reached by them, or any
invariant of them). `Model.Step.Footprint R A prog prot Pend` asks
DRF.lean's footprint discipline of the states of `R` and of allowed
steps, and `Model.Step.drf_tso_foot` concludes, for a TSO run each of
whose instruction steps is allowed in the drained state it is taken
from (`ReachTA`; a flush is always allowed), that every state's
drained view is in `R` and every buffered store is in its CPU's
footprint.

The discipline is read on the drained view. For a discipline that
reads pcs and locals only (the slab's), that is the TSO state's own
CPUs: the view has them unchanged.

The text below is DRF.lean's section `footprint` with
`Reach prog (init n)` replaced by `R` and the step hypotheses given
`A`; the lemmas that do not mention the footprint (`Disj`,
`drainAll_split`, `drainAll_flush`, `BufIn` and the rest) are
DRF.lean's own. DRF.lean is not edited, so no module that imports it
is rebuilt; its theorem is the case `R = Reach prog (init n)`,
`A = fun _ _ => True` of this one.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Model.Step
open Model

/-- Reachable under TSO by instruction steps allowed in the drained
state they are taken from, and by flushes. -/
inductive ReachTA {n : Nat} (A : Sys n → Fin n → Prop) (prog : List Instr) (init : SysT n) :
    SysT n → Prop
  | refl : ReachTA A prog init init
  | exec {s : SysT n} (i : Fin n) (v : Nat) : ReachTA A prog init s → A s.view i →
      ReachTA A prog init (stepT prog s i v)
  | flush {s : SysT n} (i : Fin n) : ReachTA A prog init s → ReachTA A prog init (flushT s i)

/-- A disciplined TSO run is a TSO run. -/
theorem ReachTA.reachT {n : Nat} {A : Sys n → Fin n → Prop} {prog : List Instr} {i0 T : SysT n}
    (h : ReachTA A prog i0 T) : ReachT prog i0 T := by
  induction h with
  | refl => exact ReachT.refl
  | exec i v _ _ ih => exact ReachT.exec i v ih
  | flush i _ ih => exact ReachT.flush i ih

section footprint
variable {prog : List Instr} {prot : String → Prop} {n : Nat} {R : Sys n → Prop}
  {A : Sys n → Fin n → Prop} {Pend : Sys n → Fin n → String → Nat → Prop}

/-- The footprint discipline. `Pend s j w k`: in the SC state `s`, CPU
`j` may have a buffered store to word `w` at index `k`; it is a
predicate on the whole state because what a CPU's lock guards can be
a fact about memory (the members of a queue). Every hypothesis is about
states of `R`, and those about a step are about allowed steps.

* `plain`: every plain store is to a protected name, and `pendProt`:
  a footprint speaks of protected names only; an access to a
  protected name is what the client must keep apart from footprints.
* `stored`: after a plain store its word is in the footprint, and
  `keepOwn`: across any instruction of its CPU that does not drain,
  the footprint only grows; `keepOther`: across any step of another
  CPU it does not shrink; a `switch` has an empty one (`noSwitch`).
* `apartPend`: two different CPUs' footprints share no word;
  `apartAcc`: neither does one CPU's access to a protected word with
  another's footprint. -/
structure Footprint {n : Nat} (R : Sys n → Prop) (A : Sys n → Fin n → Prop) (prog : List Instr)
    (prot : String → Prop) (Pend : Sys n → Fin n → String → Nat → Prop) : Prop where
  plain : ∀ (pc : Nat) r e, prog[pc]? = some (Instr.store r e) → prot r.name
  pendProt : ∀ s j w k, Pend s j w k → prot w
  noSwitch : ∀ s : Sys n, R s → ∀ (k : Fin n) a b,
    prog[(s.cpu k).pc]? = some (Instr.switch a b) → ∀ w x, ¬ Pend s k w x
  keepOwn : ∀ s : Sys n, R s → ∀ (k : Fin n) (v : Nat) ins, A s k →
    prog[(s.cpu k).pc]? = some ins → ins.drains = false →
    ∀ w x, Pend s k w x → Pend (step prog s k v) k w x
  keepOther : ∀ s : Sys n, R s → ∀ (k j : Fin n) (v : Nat), A s k → j ≠ k →
    ∀ w x, Pend s j w x → Pend (step prog s k v) j w x
  stored : ∀ s : Sys n, R s → ∀ (k : Fin n) (v : Nat) r e, A s k →
    prog[(s.cpu k).pc]? = some (Instr.store r e) →
    Pend (step prog s k v) k r.name (r.eval (s.cpu k))
  apartPend : ∀ s : Sys n, R s → ∀ i j : Fin n, i ≠ j →
    ∀ w x, Pend s i w x → ¬ Pend s j w x
  apartAcc : ∀ s : Sys n, R s → ∀ i j : Fin n, i ≠ j → ∀ ins r,
    prog[(s.cpu i).pc]? = some ins → ins.ref? = some r → prot r.name →
    ¬ Pend s j r.name (r.eval (s.cpu i))

section stepfoot
variable (hf : Footprint R A prog prot Pend) {T : SysT n}
  (hr : R T.view) (hb : BufIn Pend T)
include hf hr hb

theorem foot_disj : Disj T.buf := by
  intro j j' hjj e he e' he' ⟨h1, h2⟩
  apply hf.apartPend T.view hr j j' hjj e.1 e.2.1 (hb j e he)
  have := hb j' e' he'
  rw [h1, h2]; exact this

/-- No other CPU has a store buffered at the word `i`'s instruction
accesses. -/
theorem foot_free {i : Fin n} {ins : Instr} {r : Ref}
    (hins : prog[(T.cpu i).pc]? = some ins) (hrf : ins.ref? = some r) :
    ∀ j, j ≠ i → ∀ e ∈ T.buf j, ¬ (e.1 = r.name ∧ e.2.1 = r.eval (T.cpu i)) := by
  intro j hj e he ⟨h1, h2⟩
  by_cases hp : prot r.name
  · apply hf.apartAcc T.view hr i j (Ne.symm hj) ins r (by simpa using hins) hrf hp
    have := hb j e he
    show Pend T.view j r.name (r.eval (T.cpu i))
    rw [← h1, ← h2]; exact this
  · exact hp (h1 ▸ hf.pendProt _ _ _ _ (hb j e he))

/-- What CPU `i` reads of a word its instruction accesses is what the
drained view holds there. -/
theorem foot_read {i : Fin n} {ins : Instr} {r : Ref}
    (hins : prog[(T.cpu i).pc]? = some ins) (hrf : ins.ref? = some r) :
    bufDrain T.g (T.buf i) r.name (r.eval (T.cpu i)) = drainAll T.g T.buf r.name (r.eval (T.cpu i)) := by
  rw [drainAll_split (foot_disj hf hr hb) T.g i]
  exact (drainAll_at _ _ _ _ (foot_free_upd (foot_free hf hr hb hins hrf))).symm

/-- A draining write: the drained buffer with the word updated is the
view with the word updated. -/
theorem foot_write {i : Fin n} {ins : Instr} {r : Ref}
    (hins : prog[(T.cpu i).pc]? = some ins) (hrf : ins.ref? = some r) (val : Nat) :
    drainAll ((bufDrain T.g (T.buf i)).set r.name (r.eval (T.cpu i)) val) (upd T.buf i [])
      = (drainAll T.g T.buf).set r.name (r.eval (T.cpu i)) val := by
  rw [drainAll_set _ _ _ _ _ (foot_free_upd (foot_free hf hr hb hins hrf)),
    ← drainAll_split (foot_disj hf hr hb) T.g i]

/-- A drain with no write: the view is unchanged. -/
theorem foot_drain (i : Fin n) :
    drainAll (bufDrain T.g (T.buf i)) (upd T.buf i []) = drainAll T.g T.buf :=
  (drainAll_split (foot_disj hf hr hb) T.g i).symm

/-- A plain store joins its CPU's buffer; the view takes the store. -/
theorem foot_store {i : Fin n} {r : Ref} {e : Expr}
    (hins : prog[(T.cpu i).pc]? = some (Instr.store r e)) :
    drainAll T.g (upd T.buf i (T.buf i ++ [(r.name, r.eval (T.cpu i), e.eval (T.cpu i))]))
      = (drainAll T.g T.buf).set r.name (r.eval (T.cpu i)) (e.eval (T.cpu i)) := by
  have hfree := foot_free_upd (foot_free hf hr hb hins (r := r) rfl)
  have hD' : Disj (upd T.buf i (T.buf i ++ [(r.name, r.eval (T.cpu i), e.eval (T.cpu i))])) := by
    have hD := foot_disj hf hr hb
    have hfr := foot_free hf hr hb hins (r := r) rfl
    intro j j' hjj a ha a' ha'
    by_cases hj : j = i <;> by_cases hj' : j' = i
    · exact absurd (hj.trans hj'.symm) hjj
    · subst hj
      simp only [upd_same, List.mem_append, List.mem_singleton] at ha
      simp only [upd_ne _ _ _ _ hj'] at ha'
      rcases ha with ha | rfl
      · exact hD j j' hjj a ha a' ha'
      · intro hh; exact hfr j' hj' a' ha' ⟨hh.1.symm, hh.2.symm⟩
    · subst hj'
      simp only [upd_same, List.mem_append, List.mem_singleton] at ha'
      simp only [upd_ne _ _ _ _ hj] at ha
      rcases ha' with ha' | rfl
      · exact hD j j' hjj a ha a' ha'
      · intro hh; exact hfr j hj a ha hh
    · simp only [upd_ne _ _ _ _ hj] at ha
      simp only [upd_ne _ _ _ _ hj'] at ha'
      exact hD j j' hjj a ha a' ha'
  rw [drainAll_split hD' T.g i]
  simp only [upd_same, bufDrain_snoc]
  have : upd (upd T.buf i (T.buf i ++ [(r.name, r.eval (T.cpu i), e.eval (T.cpu i))])) i []
      = upd T.buf i [] := by
    funext j; by_cases hj : j = i <;> simp [upd_apply, hj]
  rw [this, drainAll_set _ _ _ _ _ hfree, ← drainAll_split (foot_disj hf hr hb) T.g i]

end stepfoot

section stepfoot2
variable (hf : Footprint R A prog prot Pend) {T : SysT n}
  (hr : R T.view) (hb : BufIn Pend T)
include hf hr hb

/-- A TSO step is the SC step of the view. -/
theorem stepT_view_eq (i : Fin n) (v : Nat) :
    (stepT prog T i v).view = step prog T.view i v := by
  rcases hins : prog[(T.cpu i).pc]? with _ | ins
  · simp [stepT, step, hins, SysT.view]
  · cases ins with
    | switch a b => simp [stepT, step, hins, SysT.view]
    | ctxinit t p => simp [stepT, step, hins, SysT.view]
    | load x r =>
      have rd := foot_read hf hr hb hins (r := r) rfl
      simp [stepT, step, hins, execT, execInstr, SysT.view, upd_self, bufRead_eq_bufDrain, rd]
    | store r e =>
      have key := foot_store hf hr hb hins
      simp [stepT, step, hins, execT, execInstr, SysT.view, key]
    | fetchAdd x r e =>
      have rd := foot_read hf hr hb hins (r := r) rfl
      have wr := foot_write hf hr hb hins (r := r) rfl
      simp [stepT, step, hins, execT, execInstr, SysT.view, rd, wr]
    | xchg x r e =>
      have rd := foot_read hf hr hb hins (r := r) rfl
      have wr := foot_write hf hr hb hins (r := r) rfl
      simp [stepT, step, hins, execT, execInstr, SysT.view, rd, wr]
    | cas x r a b =>
      have rd := foot_read hf hr hb hins (r := r) rfl
      have wr := foot_write hf hr hb hins (r := r) rfl
      have dr := foot_drain hf hr hb i
      by_cases hc : drainAll T.g T.buf r.name (r.eval (T.cpu i)) = a.eval (T.cpu i)
      · simp [stepT, step, hins, execT, execInstr, SysT.view, rd, wr, hc]
      · simp [stepT, step, hins, execT, execInstr, SysT.view, rd, dr, hc]
    | fence =>
      have dr := foot_drain hf hr hb i
      simp [stepT, step, hins, execT, execInstr, SysT.view, dr]
    | _ => simp [stepT, step, hins, execT, execInstr, SysT.view, upd_self] <;> rfl

theorem stepT_bufIn (i : Fin n) (v : Nat) (ha : A T.view i) : BufIn Pend (stepT prog T i v) := by
  have hv := stepT_view_eq hf hr hb i v
  intro j e he
  show Pend (stepT prog T i v).view j e.1 e.2.1
  rw [hv]
  by_cases hji : j = i
  · subst hji
    rcases hins : prog[(T.cpu j).pc]? with _ | ins
    · simp only [stepT, hins] at he
      have hs : step prog T.view j v = T.view := by simp [step, hins]
      rw [hs]; exact hb j e he
    · have hins' : prog[(T.view.cpu j).pc]? = some ins := by simpa using hins
      by_cases hsw : ∃ a b, ins = Instr.switch a b
      · obtain ⟨a, b, rfl⟩ := hsw
        simp only [stepT, hins] at he
        exact absurd (hb j e he) (hf.noSwitch T.view hr j a b hins' e.1 e.2.1)
      by_cases hcx : ∃ t p, ins = Instr.ctxinit t p
      · obtain ⟨t, p, rfl⟩ := hcx
        simp only [stepT, hins] at he
        exact hf.keepOwn T.view hr j v _ ha hins' rfl e.1 e.2.1 (hb j e he)
      have hs : ∀ a b, ins ≠ Instr.switch a b := fun a b h => hsw ⟨a, b, h⟩
      have hc : ∀ t p, ins ≠ Instr.ctxinit t p := fun t p h => hcx ⟨t, p, h⟩
      rw [stepT_gen_buf prog T j v hins hs hc] at he
      by_cases hdr : ins.drains = true
      · rw [execT_buf_drains hdr] at he; cases he
      · have hd0 : ins.drains = false := by simpa using hdr
        by_cases hst : ins.isStore = true
        · obtain ⟨r, e0, rfl⟩ := Instr.isStore_eq hst
          simp only [execT, List.mem_append, List.mem_singleton] at he
          rcases he with he | rfl
          · exact hf.keepOwn T.view hr j v _ ha hins' hd0 e.1 e.2.1 (hb j e he)
          · exact hf.stored T.view hr j v r e0 ha hins'
        · have hs0 : ins.isStore = false := by simpa using hst
          rw [execT_buf_keep hd0 hs0] at he
          exact hf.keepOwn T.view hr j v _ ha hins' hd0 e.1 e.2.1 (hb j e he)
  · obtain ⟨h1, _⟩ := stepT_buf_ne prog T i j v hji
    rw [h1] at he; exact hf.keepOther T.view hr i j v ha hji e.1 e.2.1 (hb j e he)

/-- A flush is invisible to the view. -/
theorem flushT_view_eq (i : Fin n) : (flushT T i).view = T.view ∧ BufIn Pend (flushT T i) := by
  cases hbi : T.buf i with
  | nil => rw [flushT_nil T i hbi]; exact ⟨rfl, hb⟩
  | cons e rest =>
    have hD := foot_disj hf hr hb
    refine ⟨?_, ?_⟩
    · simp only [flushT, hbi, SysT.view]
      congr 1
      exact drainAll_flush hD T.g i e rest hbi
    · intro j e' he'
      have hv : (flushT T i).view = T.view := by
        simp only [flushT, hbi, SysT.view]
        congr 1
        exact drainAll_flush hD T.g i e rest hbi
      show Pend (flushT T i).view j e'.1 e'.2.1
      rw [hv]
      simp only [flushT, hbi] at he'
      by_cases hji : j = i
      · subst hji
        simp only [upd_same] at he'
        exact hb j e' (by rw [hbi]; exact List.mem_cons_of_mem _ he')
      · simp only [upd_ne _ _ _ _ hji] at he'; exact hb j e' he'

end stepfoot2

/-- **Data-race freedom for TSO, several locks, under a discipline.**
Given the footprint discipline of the states of `R`, which holds the
start and is closed under allowed steps, in every state `T` reached
under TSO by allowed steps the drained state `T.view` is in `R`, and
every buffered store is in its CPU's footprint. -/
theorem drf_tso_foot (hf : Footprint R A prog prot Pend) (h0 : R (init n))
    (hstep : ∀ s k v, R s → A s k → R (step prog s k v)) {T : SysT n}
    (h : ReachTA A prog (initT n) T) : R T.view ∧ BufIn Pend T := by
  induction h with
  | refl =>
    refine ⟨?_, fun _ _ he => by cases he⟩
    have : (initT n).view = init n := by
      simp only [SysT.view, initT, init]
      rw [drainAll_nil _ _ (fun _ => rfl)]
    rw [this]; exact h0
  | @exec T' i v _ ha ih =>
    obtain ⟨hr, hb⟩ := ih
    refine ⟨?_, stepT_bufIn hf hr hb i v ha⟩
    rw [stepT_view_eq hf hr hb i v]; exact hstep _ i v hr ha
  | @flush T' i _ ih =>
    obtain ⟨hr, hb⟩ := ih
    obtain ⟨he, hb'⟩ := flushT_view_eq hf hr hb i
    exact ⟨by rw [he]; exact hr, hb'⟩

end footprint

/-- info: 'Model.Step.drf_tso_foot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms drf_tso_foot

end Model.Step
