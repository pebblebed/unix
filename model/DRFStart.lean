-- Copyright 2026 Pebblebed Management Company, LLC.
import model.DRF

/-!
# model/DRFStart.lean

`model/DRF.lean`'s footprint theorem from any start.

`drf_tso_foot` there is stated of `init n`, the state with every word
zero and every CPU at pc 0, which is where a program that makes its
own threads begins. A program whose test starts with threads already
made (arch/x86_64/hal/fpu_entry.lean: workers parked, each with a
context) has another start, and the theorem's proof never looks at
the start: it is an induction over TSO steps whose base case is that
the start has nothing buffered. This module is that proof with the
start a parameter `s0`: `Model.Start.Footprint s0 prog prot Pend`
asks DRF.lean's footprint discipline of the states reachable from
`s0`, and `Model.Start.drf_tso_foot` concludes, for a TSO run from any
`T0` with empty buffers and `T0.view = s0`, that every state's drained
view is SC-reachable from `s0` and every buffered store is in its
CPU's footprint.

The text below is DRF.lean's section `footprint` with `init n`
replaced by `s0`; the lemmas that do not mention a start (`Disj`,
`drainAll_split`, `drainAll_flush` and the rest) are DRF.lean's own.
DRF.lean is not edited, so no module that imports it is rebuilt; its
theorem is the case `s0 = init n` of this one, and could be defined
so.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Model.Start
open Model

section footprint
variable {prog : List Instr} {prot : String → Prop} {n : Nat} {s0 : Sys n}
  {Pend : Sys n → Fin n → String → Nat → Prop}

/-- The footprint discipline. `Pend s j w k`: in the SC state `s`, CPU
`j` may have a buffered store to word `w` at index `k`; it is a
predicate on the whole state because what a CPU's lock guards can be
a fact about memory (the members of a queue). Every hypothesis is about
SC-reachable states.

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
structure Footprint {n : Nat} (s0 : Sys n) (prog : List Instr) (prot : String → Prop)
    (Pend : Sys n → Fin n → String → Nat → Prop) : Prop where
  plain : ∀ (pc : Nat) r e, prog[pc]? = some (Instr.store r e) → prot r.name
  pendProt : ∀ s j w k, Pend s j w k → prot w
  noSwitch : ∀ s : Sys n, Reach prog s0 s → ∀ (k : Fin n) a b,
    prog[(s.cpu k).pc]? = some (Instr.switch a b) → ∀ w x, ¬ Pend s k w x
  keepOwn : ∀ s : Sys n, Reach prog s0 s → ∀ (k : Fin n) (v : Nat) ins,
    prog[(s.cpu k).pc]? = some ins → ins.drains = false →
    ∀ w x, Pend s k w x → Pend (step prog s k v) k w x
  keepOther : ∀ s : Sys n, Reach prog s0 s → ∀ (k j : Fin n) (v : Nat), j ≠ k →
    ∀ w x, Pend s j w x → Pend (step prog s k v) j w x
  stored : ∀ s : Sys n, Reach prog s0 s → ∀ (k : Fin n) (v : Nat) r e,
    prog[(s.cpu k).pc]? = some (Instr.store r e) →
    Pend (step prog s k v) k r.name (r.eval (s.cpu k))
  apartPend : ∀ s : Sys n, Reach prog s0 s → ∀ i j : Fin n, i ≠ j →
    ∀ w x, Pend s i w x → ¬ Pend s j w x
  apartAcc : ∀ s : Sys n, Reach prog s0 s → ∀ i j : Fin n, i ≠ j → ∀ ins r,
    prog[(s.cpu i).pc]? = some ins → ins.ref? = some r → prot r.name →
    ¬ Pend s j r.name (r.eval (s.cpu i))

/-- Every buffered store is in its CPU's footprint. -/
def BufIn (Pend : Sys n → Fin n → String → Nat → Prop) (s : SysT n) : Prop :=
  ∀ j e, e ∈ s.buf j → Pend s.view j e.1 e.2.1

section stepfoot
variable (hf : Footprint s0 prog prot Pend) {T : SysT n}
  (hr : Reach prog s0 T.view) (hb : BufIn Pend T)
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

omit hf hr hb in
theorem foot_free_upd {i : Fin n} {w : String} {k : Nat}
    (h : ∀ j, j ≠ i → ∀ e ∈ T.buf j, ¬ (e.1 = w ∧ e.2.1 = k)) :
    ∀ j, ∀ e ∈ upd T.buf i [] j, ¬ (e.1 = w ∧ e.2.1 = k) := by
  intro j e he hh
  by_cases hj : j = i
  · subst hj; simp at he
  · simp only [upd_ne _ _ _ _ hj] at he; exact h j hj e he hh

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
variable (hf : Footprint s0 prog prot Pend) {T : SysT n}
  (hr : Reach prog s0 T.view) (hb : BufIn Pend T)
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

omit hf hr hb in
theorem stepT_buf_ne (prog : List Instr) (T : SysT n) (i j : Fin n) (v : Nat) (hji : j ≠ i) :
    (stepT prog T i v).buf j = T.buf j ∧ (stepT prog T i v).cpu j = T.cpu j := by
  unfold stepT
  split
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, by simp [upd_ne _ _ _ _ hji]⟩
  · exact ⟨rfl, by simp [upd_ne _ _ _ _ hji]⟩
  · exact ⟨by simp [upd_ne _ _ _ _ hji], by simp [upd_ne _ _ _ _ hji]⟩

omit hf hr hb in
theorem stepT_gen_buf (prog : List Instr) (T : SysT n) (i : Fin n) (v : Nat) {ins : Instr}
    (hins : prog[(T.cpu i).pc]? = some ins) (hs : ∀ a b, ins ≠ Instr.switch a b)
    (hc : ∀ t p, ins ≠ Instr.ctxinit t p) :
    (stepT prog T i v).buf i = (execT T.g (T.buf i) (T.cpu i) v ins).2.1 := by
  unfold stepT
  rw [hins]
  cases ins with
  | switch a b => exact absurd rfl (hs a b)
  | ctxinit t p => exact absurd rfl (hc t p)
  | _ => simp

theorem stepT_bufIn (i : Fin n) (v : Nat) : BufIn Pend (stepT prog T i v) := by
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
        exact hf.keepOwn T.view hr j v _ hins' rfl e.1 e.2.1 (hb j e he)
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
          · exact hf.keepOwn T.view hr j v _ hins' hd0 e.1 e.2.1 (hb j e he)
          · exact hf.stored T.view hr j v r e0 hins'
        · have hs0 : ins.isStore = false := by simpa using hst
          rw [execT_buf_keep hd0 hs0] at he
          exact hf.keepOwn T.view hr j v _ hins' hd0 e.1 e.2.1 (hb j e he)
  · obtain ⟨h1, _⟩ := stepT_buf_ne prog T i j v hji
    rw [h1] at he; exact hf.keepOther T.view hr i j v hji e.1 e.2.1 (hb j e he)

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

/-- **Data-race freedom for TSO, several locks.** Given the footprint
discipline, in every TSO-reachable state `T` the drained state
`T.view` is SC-reachable, and every buffered store is in its CPU's
footprint. -/
theorem drf_tso_foot (hf : Footprint s0 prog prot Pend) {T0 T : SysT n}
    (h0 : T0.view = s0) (hb0 : ∀ j, T0.buf j = [])
    (h : ReachT prog T0 T) : Reach prog s0 T.view ∧ BufIn Pend T := by
  induction h with
  | refl =>
    refine ⟨by rw [h0]; exact Reach.refl, fun j e he => ?_⟩
    rw [hb0 j] at he; cases he
  | @exec T' i v _ ih =>
    obtain ⟨hr, hb⟩ := ih
    refine ⟨?_, stepT_bufIn hf hr hb i v⟩
    rw [stepT_view_eq hf hr hb i v]; exact Reach.next i v hr
  | @flush T' i _ ih =>
    obtain ⟨hr, hb⟩ := ih
    obtain ⟨he, hb'⟩ := flushT_view_eq hf hr hb i
    exact ⟨by rw [he]; exact hr, hb'⟩

/-- A theorem proved of every SC-reachable state holds of the view of
every TSO-reachable one. -/
theorem drf_tso_foot_transfer (hf : Footprint s0 prog prot Pend)
    {Q : Sys n → Prop} (hq : ∀ s, Reach prog s0 s → Q s)
    {T0 T : SysT n} (h0 : T0.view = s0) (hb0 : ∀ j, T0.buf j = [])
    (h : ReachT prog T0 T) : Q T.view :=
  hq _ (drf_tso_foot hf h0 hb0 h).1

/-- The view agrees with the TSO state on every CPU's pc and locals, on
the contexts, and on every word of an unprotected name. -/
theorem drf_tso_foot_agree (hf : Footprint s0 prog prot Pend) {T0 T : SysT n}
    (h0 : T0.view = s0) (hb0 : ∀ j, T0.buf j = []) (h : ReachT prog T0 T) :
    ∃ S : Sys n, Reach prog s0 S ∧ S.cpu = T.cpu ∧ S.ctx = T.ctx ∧
      ∀ x k, ¬ prot x → S.g x k = T.g x k := by
  obtain ⟨hr, hb⟩ := drf_tso_foot hf h0 hb0 h
  refine ⟨T.view, hr, rfl, rfl, fun x k hx => ?_⟩
  simp only [SysT.view_g]
  apply drainAll_at
  intro j e he ⟨h1, _⟩
  exact hx (h1 ▸ hf.pendProt _ _ _ _ (hb j e he))

/-- With no store pending the view is the TSO state itself. -/
theorem drf_tso_foot_toSC (hf : Footprint s0 prog prot Pend) {T0 T : SysT n}
    (h0 : T0.view = s0) (hb0 : ∀ j, T0.buf j = []) (h : ReachT prog T0 T) (hn : ∀ j, T.buf j = []) :
    Reach prog s0 T.toSC := by
  rw [← view_eq_toSC hn]; exact (drf_tso_foot hf h0 hb0 h).1

end footprint

/-- info: 'Model.Start.drf_tso_foot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms drf_tso_foot

end Model.Start
