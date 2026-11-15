-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole3_d
import scheduler.whole3_jf

/-!
# scheduler/whole3_df.lean

The third family's twin of scheduler/whole2_df.lean (PLAN.md, X12b):
that module's statements and proofs over scheduler/whole3.lean's
program, the scheduler loop with the wake list's drain in batches, at
that program's pcs (scheduler/whole3_renum.py is the map), in
`Scheduler.Whole3`. What follows is that module's account with the
names and the pcs this family's: where it says "the second family" it
is this one that is meant, and where it says what the drain does
(that it takes its CPU's whole list and empties it), scheduler/
whole3_live.lean's header is the account that holds: a pass takes the
remainder or the list and makes at most a batch runnable.

scheduler/whole3_d.lean's list facts and their step theorem beside a
second source, as scheduler/whole3_jf.lean is whole3_j.lean's
invariant beside one: `qprev` the mirror of each list, `qof` and `qlv`
naming the list a thread is on, while something that is not one of
this program's CPUs is in the middle of a removal or an insertion
under a queue's lock (a requeue, PLAN.md, "Lending", (d)).

`JD` reads its three excuses off this program's CPUs (`prevX`,
`linkX`, `unlX`) and so is false while a requeue has a thread
unlinked with its `qof` still set, or linked with its `qof` not yet
written, or the thread after a removed one with its `qprev` behind.
`JDF s Q X` takes each excuse from a source too (`X`, a
scheduler/dlist.lean `Ex`: its `prev`, `link` and `unl`; the tail's
excuse is `JQF`'s, `Src.stale`). The clauses about an enqueue's and a
pick's own stores are unchanged.

    JDF_step   every step of the program keeps `JDF` at the same
               source, beside `JQF`, given `Fresh` before the step
               and after it
    JDF.toDL   with `JQF` it is dlist.lean's `DL` of the store, the
               excuses this program's roles or the source's (`XRF`)
    JDF_none   with no source it is `JD`

What a step of the source keeps is the source's module to prove.

The proofs are whole3_d.lean's with the source's excuse carried
through; that module is not changed, and its definitions (`Twin`, the
pcs of an enqueue's own clauses, `twin_link`) and whole3_dw.lean's
facts of each instruction are used as they stand.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 2000

namespace Scheduler.Whole3
open Model Scheduler.Fifo
open Scheduler.RunQueue2 (DL Ex NPRIO setQ setQ_ne setQ_same)

variable {n : Nat} {s : Sys n} {Q : Nat → List Nat} {F : Src} {X : Ex}

/-! ## The invariant beside a source -/

/-- No excuse from a source. -/
def noEx : Ex := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩

/-- `JD` with each of its three excuses taken from a source too. -/
structure JDF (s : Sys n) (Q : Nat → List Nat) (X : Ex) : Prop where
  mirror : ∀ i l1 b l2, Q i = l1 ++ b :: l2 → (∀ c, ¬ prevX (s.cpu c) b) → ¬ X.prev b →
             s.g "qprev" b = l1.getLast?.getD 0
  memOf  : ∀ q p τ, p < NPRIO → τ ∈ Q (q * NPRIO + p) → (∀ c, ¬ linkX (s.cpu c) τ) → ¬ X.link τ →
             s.g "qof" τ = q + 1 ∧ s.g "qlv" τ = p
  ofMem  : ∀ τ, s.g "qof" τ ≠ 0 → (∀ c, ¬ unlX (s.cpu c) τ) → ¬ X.unl τ →
             s.g "qlv" τ < NPRIO ∧ τ ∈ Q ((s.g "qof" τ - 1) * NPRIO + s.g "qlv" τ)
  pvH : ∀ c, atHead (s.cpu c) → s.g "qprev" ((s.cpu c).l "et") = 0 ∨ Twin s c
  pvT : ∀ c, atLinkT (s.cpu c) →
          s.g "qprev" ((s.cpu c).l "et") = (s.cpu c).l "el" ∨ Twin s c
  lv  : ∀ c, atSetOf (s.cpu c) → s.g "qlv" ((s.cpu c).l "et") = (s.cpu c).l "ep"
  nxh : ∀ c, atNx (s.cpu c) → crIdx (s.cpu c) ((s.cpu c).l "pi") ∧
          ((s.cpu c).l "nx" ≠ 0 → ∃ L, Q ((s.cpu c).l "pi") = (s.cpu c).l "nx" :: L)

/-- With no source it is `JD`. -/
theorem JDF_none : JDF s Q noEx ↔ JD s Q := by
  constructor
  · intro h
    exact ⟨fun i l1 b l2 e hn => h.mirror i l1 b l2 e hn id,
      fun q p τ hp hm hn => h.memOf q p τ hp hm hn id, fun τ h0 hn => h.ofMem τ h0 hn id,
      h.pvH, h.pvT, h.lv, h.nxh⟩
  · intro h
    exact ⟨fun i l1 b l2 e hn _ => h.mirror i l1 b l2 e hn,
      fun q p τ hp hm hn _ => h.memOf q p τ hp hm hn, fun τ h0 hn _ => h.ofMem τ h0 hn,
      h.pvH, h.pvT, h.lv, h.nxh⟩

/-- The excuses scheduler/dlist.lean's `DL` takes: this program's
roles, or the source's. -/
def XRF (s : Sys n) (F : Src) (X : Ex) : Ex where
  stale := St s.cpu F
  prev  := fun b => (∃ c, prevX (s.cpu c) b) ∨ X.prev b
  link  := fun τ => (∃ c, linkX (s.cpu c) τ) ∨ X.link τ
  unl   := fun τ => (∃ c, unlX (s.cpu c) τ) ∨ X.unl τ

/-- **A step that changes one CPU and keeps the witness.** Each new
word a clause reads is as it was unless the clause is excused after
the step or the word now holds what the clause asks; a `qprev` store
is to the stepping enqueue's own thread or to a listed thread; a
`qlv` store is the insert's. -/
theorem JDF.local (hj : JQF s Q F) (hd : JDF s Q X) (hf : Fresh s Q) (k : Fin n) (c' : Cpu) (g' : Store)
    (ctx' : Nat → Ctxt)
    (hprev : ∀ i l1 b l2, Q i = l1 ++ b :: l2 → ¬ prevX c' b →
      (¬ prevX (s.cpu k) b ∧ g' "qprev" b = s.g "qprev" b) ∨ g' "qprev" b = l1.getLast?.getD 0)
    (hmem : ∀ q p τ, p < NPRIO → τ ∈ Q (q * NPRIO + p) → ¬ linkX c' τ →
      (¬ linkX (s.cpu k) τ ∧ g' "qof" τ = s.g "qof" τ ∧ g' "qlv" τ = s.g "qlv" τ) ∨
      (g' "qof" τ = q + 1 ∧ g' "qlv" τ = p))
    (hof : ∀ τ, g' "qof" τ ≠ 0 → ¬ unlX c' τ →
      (¬ unlX (s.cpu k) τ ∧ g' "qof" τ = s.g "qof" τ ∧ g' "qlv" τ = s.g "qlv" τ) ∨
      (g' "qlv" τ < NPRIO ∧ τ ∈ Q ((g' "qof" τ - 1) * NPRIO + g' "qlv" τ)))
    (hpw : ∀ x, g' "qprev" x = s.g "qprev" x ∨ (siteWin c' ∧ c'.l "et" = x) ∨
      (∃ i, x ∈ Q i) ∨ x = 0)
    (hsw : siteWin (s.cpu k) → siteWin c' ∧ c'.l "et" = (s.cpu k).l "et")
    (hlw : ∀ x, g' "qlv" x = s.g "qlv" x ∨
      ((∃ i, (Q i).getLast? = some x) ∧ inCrit (s.cpu k) ∧ ∀ i, x ∈ Q i → crIdx (s.cpu k) i))
    (hkH : atHead c' → g' "qprev" (c'.l "et") = 0)
    (hkT : atLinkT c' → g' "qprev" (c'.l "et") = c'.l "el")
    (hkS : atSetOf c' → g' "qlv" (c'.l "et") = c'.l "ep")
    (hkN : atNx c' → crIdx c' (c'.l "pi") ∧
      (c'.l "nx" ≠ 0 → ∃ L, Q (c'.l "pi") = c'.l "nx" :: L)) :
    JDF { g := g', cpu := upd s.cpu k c', ctx := ctx' } Q X := by
  have htwin : ∀ c, c ≠ k → Twin s c → Twin { g := g', cpu := upd s.cpu k c', ctx := ctx' } c := by
    rintro c hck ⟨c0, hne, hw, he⟩
    refine ⟨c0, hne, ?_⟩
    show siteWin (upd s.cpu k c' c0) ∧ (upd s.cpu k c' c0).l "et" = (upd s.cpu k c' c).l "et"
    rw [upd_ne _ _ _ _ hck]
    by_cases e : c0 = k
    · subst e; rw [upd_same]; obtain ⟨a, b⟩ := hsw hw; exact ⟨a, b.trans he⟩
    · rw [upd_ne _ _ _ _ e]; exact ⟨hw, he⟩
  have hpv : ∀ c, c ≠ k → siteWin (s.cpu c) → ∀ val, (s.g "qprev" ((s.cpu c).l "et") = val ∨ Twin s c) →
      g' "qprev" ((s.cpu c).l "et") = val ∨ Twin { g := g', cpu := upd s.cpu k c', ctx := ctx' } c := by
    intro c hck hw val h
    rcases h with h | h
    · rcases hpw ((s.cpu c).l "et") with e | ⟨hw', he⟩ | ⟨i, hi⟩ | e0
      · exact Or.inl (e.trans h)
      · refine Or.inr ⟨k, fun e => hck e.symm, ?_⟩
        show siteWin (upd s.cpu k c' k) ∧ (upd s.cpu k c' k).l "et" = (upd s.cpu k c' c).l "et"
        rw [upd_same, upd_ne _ _ _ _ hck]; exact ⟨hw', he⟩
      · exact absurd hi ((hf c hw).2.1 i)
      · exact absurd e0 (hf c hw).1
    · exact Or.inr (htwin c hck h)
  exact {
    mirror := fun i l1 b l2 e hn hnX => by
      have hnk : ¬ prevX c' b := by have := hn k; simpa only [upd_same] using this
      rcases hprev i l1 b l2 e hnk with ⟨hx, e'⟩ | e'
      · show g' "qprev" b = _
        rw [e']; exact hd.mirror i l1 b l2 e (no_role (P := prevX) hn fun h => absurd h hx) hnX
      · exact e'
    memOf := fun q p τ hp hm hn hnX => by
      have hnk : ¬ linkX c' τ := by have := hn k; simpa only [upd_same] using this
      rcases hmem q p τ hp hm hnk with ⟨hx, e1, e2⟩ | e'
      · show g' "qof" τ = _ ∧ g' "qlv" τ = _
        rw [e1, e2]; exact hd.memOf q p τ hp hm (no_role (P := linkX) hn fun h => absurd h hx) hnX
      · exact e'
    ofMem := fun τ h0 hn hnX => by
      have hnk : ¬ unlX c' τ := by have := hn k; simpa only [upd_same] using this
      rcases hof τ h0 hnk with ⟨hx, e1, e2⟩ | e'
      · show g' "qlv" τ < _ ∧ τ ∈ Q ((g' "qof" τ - 1) * NPRIO + g' "qlv" τ)
        rw [e1, e2]
        exact hd.ofMem τ (by rw [← e1]; exact h0) (no_role (P := unlX) hn fun h => absurd h hx) hnX
      · exact e'
    pvH := fun c hc => by
      show g' "qprev" ((upd s.cpu k c' c).l "et") = 0 ∨ _
      by_cases hck : c = k
      · subst hck; simp only [upd_same] at hc ⊢; exact Or.inl (hkH hc)
      · simp only [upd_ne _ _ _ _ hck] at hc ⊢
        exact hpv c hck (by unfold atHead at hc; unfold siteWin; omega) 0 (hd.pvH c hc)
    pvT := fun c hc => by
      show g' "qprev" ((upd s.cpu k c' c).l "et") = (upd s.cpu k c' c).l "el" ∨ _
      by_cases hck : c = k
      · subst hck; simp only [upd_same] at hc ⊢; exact Or.inl (hkT hc)
      · simp only [upd_ne _ _ _ _ hck] at hc ⊢
        exact hpv c hck (by unfold atLinkT at hc; unfold siteWin; omega) _ (hd.pvT c hc)
    lv := fun c hc => by
      show g' "qlv" ((upd s.cpu k c' c).l "et") = (upd s.cpu k c' c).l "ep"
      by_cases hck : c = k
      · subst hck; simp only [upd_same] at hc ⊢; exact hkS hc
      · simp only [upd_ne _ _ _ _ hck] at hc ⊢
        rcases hlw ((s.cpu c).l "et") with e | ⟨-, hkc, hall⟩
        · rw [e]; exact hd.lv c hc
        · exfalso
          have hl := (hj.cpu c).last (by unfold atSetOf at hc; omega)
          have hcc := (hj.cpu c).cr_ei (by unfold atSetOf at hc; omega)
          exact hj.cr_ne hck hcc (hall _ (mem_of_getLast? hl)) rfl
    nxh := fun c hc => by
      show crIdx (upd s.cpu k c' c) ((upd s.cpu k c' c).l "pi") ∧
        ((upd s.cpu k c' c).l "nx" ≠ 0 →
          ∃ L, Q ((upd s.cpu k c' c).l "pi") = (upd s.cpu k c' c).l "nx" :: L)
      by_cases hck : c = k
      · subst hck; simp only [upd_same] at hc ⊢; exact hkN hc
      · simp only [upd_ne _ _ _ _ hck] at hc ⊢; exact hd.nxh c hc }

/-! ## The steps that keep the witness -/

/-- Every instruction but the fourteen stores of the new words and
the seven that change the witness. -/
theorem JDF.keep (hj : JQF s Q F) (hd : JDF s Q X) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    (hw : ¬ WR (s.cpu k).pc) (hwit : ¬ WIT (s.cpu k).pc) : JDF (step prog s k v) Q X := by
  have hnw := nw_step s k v hw
  have hrk : RoleKeep (s.cpu k) ((step prog s k v).cpu k) := by
    by_cases hsw : (s.cpu k).pc = 192
    · exact role_switch s k v hj.ctx hsw
    · exact role_step s k v hw hwit hsw
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrk
  rw [step_shape]
  refine JDF.local hj hd hf k _ _ _ ?_ ?_ ?_ ?_ r4 ?_ ?_ ?_ ?_ ?_
  · intro i l1 b l2 _ hn; exact Or.inl ⟨fun h => hn (r1 b h), (hnw b).1⟩
  · intro q p τ _ _ hn; exact Or.inl ⟨fun h => hn (r2 τ h), (hnw τ).2.1, (hnw τ).2.2⟩
  · intro τ _ hn; exact Or.inl ⟨fun h => hn (r3 τ h), (hnw τ).2.1, (hnw τ).2.2⟩
  · intro x; exact Or.inl (hnw x).1
  · intro x; exact Or.inl (hnw x).2.2
  · intro h; exact absurd (by unfold atHead at h; unfold PV; omega) r5
  · intro h; exact absurd (by unfold atLinkT at h; unfold PV; omega) r5
  · intro h; exact absurd (by unfold atSetOf at h; unfold PV; omega) r5
  · intro h
    obtain ⟨hp, e1, e2, e3⟩ := r6 h
    obtain ⟨⟨_, j, hj4, ej⟩, hx⟩ := hd.nxh k (Or.inl hp)
    refine ⟨⟨by unfold inCrit; unfold atNx at h; omega, j, hj4, ?_⟩, ?_⟩
    · have l1 : lq ((step prog s k v).cpu k) = ((step prog s k v).cpu k).l "q" := by
        unfold lq; unfold atNx at h; split <;> first | rfl | omega
      have l2 : lq (s.cpu k) = (s.cpu k).l "q" := by unfold lq; split <;> first | rfl | omega
      rw [l1, e2, e3, ← l2]; exact ej
    · intro h0; rw [e1, e2]; rw [e1] at h0; exact hx h0

/-- `qprev[et] = 0`, before a head store. -/
theorem JDF.s50 (hj : JQF s Q F) (hd : JDF s Q X) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 50 ∨ (s.cpu k).pc = 99 ∨ (s.cpu k).pc = 225) :
    JDF (step prog s k v) Q X := by
  have hfk := hf k (by unfold siteWin; omega)
  rcases hp with hp | hp | hp <;>
  ( step_simp hp prog_eq with [progL]
    refine JDF.local hj hd hf k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i l1 b l2 e _
      have hb : b ≠ (s.cpu k).l "et" := fun e' => hfk.2.1 i (by rw [← e', e]; simp)
      exact Or.inl ⟨by simp [prevX, hp], by simp [Store.set_def, hb]⟩
    · intro q p τ _ _ _
      exact Or.inl ⟨by simp [linkX, hp], by simp [Store.set_def], by simp [Store.set_def]⟩
    · intro τ _ _
      exact Or.inl ⟨by simp [unlX, linkX, hp], by simp [Store.set_def], by simp [Store.set_def]⟩
    · intro x
      by_cases e : x = (s.cpu k).l "et"
      · exact Or.inr (Or.inl ⟨by simp [siteWin], e.symm⟩)
      · exact Or.inl (by simp [Store.set_def, e])
    · intro _; exact ⟨by simp [siteWin], rfl⟩
    · intro x; exact Or.inl (by simp [Store.set_def])
    · intro _; simp [Store.set_def]
    · intro h; simp [atLinkT] at h
    · intro h; simp [atSetOf] at h
    · intro h; simp [atNx] at h )

/-- `qprev[et] = el`, before a link at the tail. -/
theorem JDF.s54 (hj : JQF s Q F) (hd : JDF s Q X) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 54 ∨ (s.cpu k).pc = 103 ∨ (s.cpu k).pc = 229) :
    JDF (step prog s k v) Q X := by
  have hfk := hf k (by unfold siteWin; omega)
  rcases hp with hp | hp | hp <;>
  ( step_simp hp prog_eq with [progL]
    refine JDF.local hj hd hf k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i l1 b l2 e _
      have hb : b ≠ (s.cpu k).l "et" := fun e' => hfk.2.1 i (by rw [← e', e]; simp)
      exact Or.inl ⟨by simp [prevX, hp], by simp [Store.set_def, hb]⟩
    · intro q p τ _ _ _
      exact Or.inl ⟨by simp [linkX, hp], by simp [Store.set_def], by simp [Store.set_def]⟩
    · intro τ _ _
      exact Or.inl ⟨by simp [unlX, linkX, hp], by simp [Store.set_def], by simp [Store.set_def]⟩
    · intro x
      by_cases e : x = (s.cpu k).l "et"
      · exact Or.inr (Or.inl ⟨by simp [siteWin], e.symm⟩)
      · exact Or.inl (by simp [Store.set_def, e])
    · intro _; exact ⟨by simp [siteWin], rfl⟩
    · intro x; exact Or.inl (by simp [Store.set_def])
    · intro h; simp [atHead] at h
    · intro _; simp [Store.set_def]
    · intro h; simp [atSetOf] at h
    · intro h; simp [atNx] at h )

/-- `qlv[et] = ep`, the thread linked. -/
theorem JDF.s57 (hj : JQF s Q F) (hd : JDF s Q X) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 57 ∨ (s.cpu k).pc = 106 ∨ (s.cpu k).pc = 232) :
    JDF (step prog s k v) Q X := by
  have hl := (hj.cpu k).last (by omega)
  have hcr := (hj.cpu k).cr_ei (by omega)
  rcases hp with hp | hp | hp <;>
  ( step_simp hp prog_eq with [progL]
    refine JDF.local hj hd hf k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i l1 b l2 e _
      exact Or.inl ⟨by simp [prevX, hp], by simp [Store.set_def]⟩
    · intro q p τ _ _ hn
      have hne : τ ≠ (s.cpu k).l "et" := fun e => hn (by simp [linkX, e])
      exact Or.inl ⟨by simp [linkX, hp]; exact fun e => hne e.symm, by simp [Store.set_def],
        by simp [Store.set_def, hne]⟩
    · intro τ _ hn
      have hne : τ ≠ (s.cpu k).l "et" := fun e => hn (by simp [unlX, linkX, e])
      exact Or.inl ⟨by simp [unlX, linkX, hp]; exact fun e => hne e.symm, by simp [Store.set_def],
        by simp [Store.set_def, hne]⟩
    · intro x; exact Or.inl (by simp [Store.set_def])
    · intro h; simp [siteWin, hp] at h
    · intro x
      by_cases e : x = (s.cpu k).l "et"
      · subst e
        exact Or.inr ⟨⟨_, hl⟩, hcr.1, fun i hi => by
          rw [hj.qs.disj i _ _ hi (mem_of_getLast? hl)]; exact hcr⟩
      · exact Or.inl (by simp [Store.set_def, e])
    · intro h; simp [atHead] at h
    · intro h; simp [atLinkT] at h
    · intro _; simp [Store.set_def]
    · intro h; simp [atNx] at h )

/-- `qof[et] = eq + 1`: the insert's excuse ends. -/
theorem JDF.s58 (hj : JQF s Q F) (hd : JDF s Q X) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 58 ∨ (s.cpu k).pc = 107 ∨ (s.cpu k).pc = 233) :
    JDF (step prog s k v) Q X := by
  have hl := (hj.cpu k).last (by omega)
  have hm := mem_of_getLast? hl
  have hei := (hj.cpu k).ei (by omega)
  have hep := (hj.cpu k).ep (by omega)
  have hlv := hd.lv k (by unfold atSetOf; omega)
  rw [hei] at hm
  rcases hp with hp | hp | hp <;>
  ( step_simp hp prog_eq with [progL]
    refine JDF.local hj hd hf k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i l1 b l2 e _
      exact Or.inl ⟨by simp [prevX, hp], by simp [Store.set_def]⟩
    · intro q p τ hpp hmm _
      by_cases e : τ = (s.cpu k).l "et"
      · subst e
        have hi := hj.qs.disj _ _ _ hmm hm
        have hq : q = (s.cpu k).l "eq" ∧ p = (s.cpu k).l "ep" := by
          unfold NPRIO at hi hpp; omega
        exact Or.inr ⟨by simp [Store.set_def, hq.1], by simp [Store.set_def, hlv, hq.2]⟩
      · exact Or.inl ⟨by simp [linkX, hp]; exact fun e' => e e'.symm, by simp [Store.set_def, e],
          by simp [Store.set_def]⟩
    · intro τ _ _
      by_cases e : τ = (s.cpu k).l "et"
      · subst e
        refine Or.inr ?_
        simp only [Store.set_def]
        simpa [hlv, NPRIO] using ⟨hep, hm⟩
      · exact Or.inl ⟨by simp [unlX, linkX, hp]; exact fun e' => e e'.symm,
          by simp [Store.set_def, e], by simp [Store.set_def]⟩
    · intro x; exact Or.inl (by simp [Store.set_def])
    · intro h; simp [siteWin, hp] at h
    · intro x; exact Or.inl (by simp [Store.set_def])
    · intro h; simp [atHead] at h
    · intro h; simp [atLinkT] at h
    · intro h; simp [atSetOf] at h
    · intro h; simp [atNx] at h )

/-- `qprev[nx] = 0`: the new head's mirror, after the pop. -/
theorem JDF.s151 (hj : JQF s Q F) (hd : JDF s Q X) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 151) : JDF (step prog s k v) Q X := by
  step_simp hp prog_eq with [progL]
  refine JDF.local hj hd hf k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i l1 b l2 e _
    by_cases eb : b = (s.cpu k).l "nx"
    · subst eb
      have hb0 : (s.cpu k).l "nx" ≠ 0 := (hj.qs.chain i).mem_ne_zero (by rw [e]; simp)
      obtain ⟨L, hL⟩ := (hd.nxh k (Or.inr hp)).2 hb0
      have hi : i = (s.cpu k).l "pi" :=
        hj.qs.disj _ _ ((s.cpu k).l "nx") (by rw [e]; simp) (by rw [hL]; simp)
      subst hi
      have hnd := hj.qs.nodup ((s.cpu k).l "pi")
      rw [e] at hL hnd
      cases l1 with
      | nil => exact Or.inr (by simp [Store.set_def])
      | cons a l1' =>
        exfalso
        have ea : a = (s.cpu k).l "nx" := by simpa using (List.cons.inj hL).1
        subst ea
        simp at hnd
    · exact Or.inl ⟨by simp [prevX, hp]; exact fun e' => absurd e'.symm eb, by simp [Store.set_def, eb]⟩
  · intro q p τ _ _ _
    exact Or.inl ⟨by simp [linkX, hp], by simp [Store.set_def], by simp [Store.set_def]⟩
  · intro τ _ hn
    exact Or.inl ⟨fun h => hn (by simpa [unlX, linkX, hp] using h), by simp [Store.set_def],
      by simp [Store.set_def]⟩
  · intro x
    by_cases e : x = (s.cpu k).l "nx"
    · subst e
      by_cases h0 : (s.cpu k).l "nx" = 0
      · exact Or.inr (Or.inr (Or.inr h0))
      · obtain ⟨L, hL⟩ := (hd.nxh k (Or.inr hp)).2 h0
        exact Or.inr (Or.inr (Or.inl ⟨_, by rw [hL]; simp⟩))
    · exact Or.inl (by simp [Store.set_def, e])
  · intro h; simp [siteWin, hp] at h
  · intro x; exact Or.inl (by simp [Store.set_def])
  · intro h; simp [atHead] at h
  · intro h; simp [atLinkT] at h
  · intro h; simp [atSetOf] at h
  · intro h; simp [atNx] at h

/-- `qof[next] = 0`: the pop's excuse ends. -/
theorem JDF.s153 (hj : JQF s Q F) (hd : JDF s Q X) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 153) : JDF (step prog s k v) Q X := by
  have hnz := (hj.cpu k).nz (by omega)
  have hoff := hj.off k ((s.cpu k).l "next") ⟨rfl, hnz, by omega⟩
  step_simp hp prog_eq with [progL]
  refine JDF.local hj hd hf k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i l1 b l2 e _
    exact Or.inl ⟨by simp [prevX, hp], by simp [Store.set_def]⟩
  · intro q p τ _ hm _
    have hne : τ ≠ (s.cpu k).l "next" := fun e => hoff _ (e ▸ hm)
    exact Or.inl ⟨by simp [linkX, hp], by simp [Store.set_def, hne], by simp [Store.set_def]⟩
  · intro τ h0 _
    have hne : τ ≠ (s.cpu k).l "next" := fun e => h0 (by simp [Store.set_def, e])
    exact Or.inl ⟨by simp [unlX, linkX, hp]; exact fun e => absurd e.symm hne,
      by simp [Store.set_def, hne], by simp [Store.set_def]⟩
  · intro x; exact Or.inl (by simp [Store.set_def])
  · intro h; simp [siteWin, hp] at h
  · intro x; exact Or.inl (by simp [Store.set_def])
  · intro h; simp [atHead] at h
  · intro h; simp [atLinkT] at h
  · intro h; simp [atSetOf] at h
  · intro h; simp [atNx] at h

/-! ## The steps that change the witness -/

/-- `JQF` and `JDF` together are `DL` of this program's store, the
excuses its roles' and the source's. -/
theorem JDF.toDL (hj : JQF s Q F) (hd : JDF s Q X) : DL s.g Q (XRF s F X) where
  chain := hj.qs.chain
  nodup := hj.qs.nodup
  disj := hj.qs.disj
  tail := fun i a hl hn => hj.qs.tail i a hl hn
  mirror := fun i l1 b l2 e hn =>
    hd.mirror i l1 b l2 e (fun c hc => hn (Or.inl ⟨c, hc⟩)) fun h => hn (Or.inr h)
  memOf := fun q p τ hp hm hn =>
    hd.memOf q p τ hp hm (fun c hc => hn (Or.inl ⟨c, hc⟩)) fun h => hn (Or.inr h)
  ofMem := fun τ h0 hn => hd.ofMem τ h0 (fun c hc => hn (Or.inl ⟨c, hc⟩)) fun h => hn (Or.inr h)

/-- `JD` at a new witness, from `DL` there: the three clauses are
`DL`'s, and the CPUs' own are kept by a step that wrote neither
`qprev` nor `qlv`. -/
theorem JDF.rewit (hd : JDF s Q X) (k : Fin n) (c' : Cpu) (g' : Store) (ctx' : Nat → Ctxt)
    {Q' : Nat → List Nat}
    (hdl : DL g' Q' (XRF { g := g', cpu := upd s.cpu k c', ctx := ctx' } F X))
    (hgp : ∀ x, g' "qprev" x = s.g "qprev" x) (hgl : ∀ x, g' "qlv" x = s.g "qlv" x)
    (hH : ¬ atHead c') (hT : ¬ atLinkT c') (hS : ¬ atSetOf c')
    (htw : ∀ c, c ≠ k → siteWin (s.cpu c) → Twin s c →
      Twin { g := g', cpu := upd s.cpu k c', ctx := ctx' } c)
    (hN : atNx c' → crIdx c' (c'.l "pi") ∧
      (c'.l "nx" ≠ 0 → ∃ L, Q' (c'.l "pi") = c'.l "nx" :: L))
    (hNo : ∀ c, c ≠ k → atNx (s.cpu c) → ∀ L, Q ((s.cpu c).l "pi") = (s.cpu c).l "nx" :: L →
      ∃ L', Q' ((s.cpu c).l "pi") = (s.cpu c).l "nx" :: L') :
    JDF { g := g', cpu := upd s.cpu k c', ctx := ctx' } Q' X where
  mirror := fun i l1 b l2 e hn hnX =>
    hdl.mirror i l1 b l2 e fun h => h.elim (fun ⟨c, hc⟩ => hn c hc) hnX
  memOf := fun q p τ hp hm hn hnX =>
    hdl.memOf q p τ hp hm fun h => h.elim (fun ⟨c, hc⟩ => hn c hc) hnX
  ofMem := fun τ h0 hn hnX => hdl.ofMem τ h0 fun h => h.elim (fun ⟨c, hc⟩ => hn c hc) hnX
  pvH := fun c hc => by
    show g' "qprev" ((upd s.cpu k c' c).l "et") = 0 ∨ _
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc; exact absurd hc hH
    · simp only [upd_ne _ _ _ _ hck] at hc ⊢
      rcases hd.pvH c hc with h | h
      · exact Or.inl ((hgp _).trans h)
      · exact Or.inr (htw c hck (by unfold atHead at hc; unfold siteWin; omega) h)
  pvT := fun c hc => by
    show g' "qprev" ((upd s.cpu k c' c).l "et") = (upd s.cpu k c' c).l "el" ∨ _
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc; exact absurd hc hT
    · simp only [upd_ne _ _ _ _ hck] at hc ⊢
      rcases hd.pvT c hc with h | h
      · exact Or.inl ((hgp _).trans h)
      · exact Or.inr (htw c hck (by unfold atLinkT at hc; unfold siteWin; omega) h)
  lv := fun c hc => by
    show g' "qlv" ((upd s.cpu k c' c).l "et") = (upd s.cpu k c' c).l "ep"
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc; exact absurd hc hS
    · simp only [upd_ne _ _ _ _ hck] at hc ⊢
      exact (hgl _).trans (hd.lv c hc)
  nxh := fun c hc => by
    show crIdx (upd s.cpu k c' c) ((upd s.cpu k c' c).l "pi") ∧
      ((upd s.cpu k c' c).l "nx" ≠ 0 →
        ∃ L, Q' ((upd s.cpu k c' c).l "pi") = (upd s.cpu k c' c).l "nx" :: L)
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc ⊢; exact hN hc
    · simp only [upd_ne _ _ _ _ hck] at hc ⊢
      obtain ⟨h1, h2⟩ := hd.nxh c hc
      exact ⟨h1, fun h0 => by obtain ⟨L, hL⟩ := h2 h0; exact hNo c hck hc L hL⟩

/-- `qhead[ei] = et` into an empty list: the thread is linked. -/
theorem JDF.linkH (hj : JQF s Q F) (hd : JDF s Q X) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 51 ∨ (s.cpu k).pc = 100 ∨ (s.cpu k).pc = 226) {Q' : Nat → List Nat}
    (hj' : JQF (step prog s k v) Q' F) (hon : onQ Q' ((s.cpu k).l "et"))
    (hf' : Fresh (step prog s k v) Q') : JDF (step prog s k v) Q' X := by
  have hfk := hf k (by unfold siteWin; omega)
  have hq := hj.cpu k
  have hn0 := hq.nx0 (by omega)
  have hQ0 : Q ((s.cpu k).l "ei") = [] := hj.qs.head_zero (hq.hd0 (by omega))
  have hqs := hj.qs.headStore (i := (s.cpu k).l "ei") hn0 hfk.1 hfk.2.1
  have e : step prog s k v =
      { g := s.g.set "qhead" ((s.cpu k).l "ei") ((s.cpu k).l "et"),
        cpu := upd s.cpu k { s.cpu k with pc := (s.cpu k).pc + 1 }, ctx := s.ctx } := by
    rcases hp with hp | hp | hp <;> step_simp hp prog_eq with [progL]
  rw [e] at hj' hf' ⊢
  have hpv0 : s.g "qprev" ((s.cpu k).l "et") = 0 := by
    rcases hd.pvH k (by unfold atHead; omega) with h | ⟨c0, hne, hw0, he⟩
    · exact h
    · exfalso
      have hfc := hf' c0 (by show siteWin (upd s.cpu k _ c0); rw [upd_ne _ _ _ _ hne]; exact hw0)
      obtain ⟨i, hi⟩ := hon
      exact hfc.2.1 i (by
        show (upd s.cpu k _ c0).l "et" ∈ Q' i
        rw [upd_ne _ _ _ _ hne, he]; exact hi)
  have hdl' : DL (s.g.set "qhead" ((s.cpu k).l "ei") ((s.cpu k).l "et"))
      (setQ Q ((s.cpu k).l "ei") (Q ((s.cpu k).l "ei") ++ [(s.cpu k).l "et"]))
      (XRF { g := s.g.set "qhead" ((s.cpu k).l "ei") ((s.cpu k).l "et"),
             cpu := upd s.cpu k { s.cpu k with pc := (s.cpu k).pc + 1 }, ctx := s.ctx } F X) := by
    refine (JDF.toDL hj hd).append hfk.2.1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have := hqs.chain ((s.cpu k).l "ei"); rw [upd_same] at this; rw [hQ0]; exact this
    · intro j hj0; simp [Store.set_def, hj0]
    · intro j a _ _; simp [Store.set_def]
    · intro j; simp [Store.set_def]
    · intro b; simp [Store.set_def]
    · intro τ; simp [Store.set_def]
    · intro τ; simp [Store.set_def]
    · intro _; rw [hQ0]; simpa using hpv0
    · exact Or.inl ⟨k, by dsimp only; rw [upd_same]; exact ⟨rfl, by dsimp only; omega⟩⟩
    · exact Or.inl ⟨k, by dsimp only; rw [upd_same]; exact ⟨rfl, by dsimp only; omega⟩⟩
    · intro i h; exact h.imp (ex_role (P := stale) (fun h => by unfold stale at h; omega)) id
    · intro b h; exact h.imp (ex_role (P := prevX) (fun h => by unfold prevX at h; omega)) id
    · intro τ h; exact h.imp (ex_role (P := linkX) (fun h => by unfold linkX at h; omega)) id
    · intro τ h; exact h.imp (ex_role (P := unlX) (fun h => by unfold unlX linkX at h; omega)) id
  have hQ' : Q' = setQ Q ((s.cpu k).l "ei") (Q ((s.cpu k).l "ei") ++ [(s.cpu k).l "et"]) :=
    funext fun j => Chain.unique (fun a b b' h1 h2 => h1.symm.trans h2) (hj'.qs.chain j)
      (hdl'.chain j)
  subst hQ'
  refine JDF.rewit hd k _ _ _ hdl' (fun x => by simp [Store.set_def])
    (fun x => by simp [Store.set_def]) (by unfold atHead; dsimp only; omega)
    (by unfold atLinkT; dsimp only; omega) (by unfold atSetOf; dsimp only; omega)
    (twin_link hf' hon) (fun h => by unfold atNx at h; dsimp only at h; omega) ?_
  intro c _ _ L hL
  by_cases e : (s.cpu c).l "pi" = (s.cpu k).l "ei"
  · rw [e, hQ0] at hL; simp at hL
  · exact ⟨L, by rw [setQ_ne _ _ e]; exact hL⟩

/-- `qnext[el] = et` at the tail of a list: the thread is linked. -/
theorem JDF.linkT (hj : JQF s Q F) (hd : JDF s Q X) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 55 ∨ (s.cpu k).pc = 104 ∨ (s.cpu k).pc = 230) {Q' : Nat → List Nat}
    (hj' : JQF (step prog s k v) Q' F) (hon : onQ Q' ((s.cpu k).l "et"))
    (hf' : Fresh (step prog s k v) Q') : JDF (step prog s k v) Q' X := by
  have hfk := hf k (by unfold siteWin; omega)
  have hq := hj.cpu k
  have hcr := hq.cr_ei (by omega)
  have hn0 := hq.nx0 (by omega)
  obtain ⟨L0, hL0⟩ := hj.qs.head_ne (hq.hdN (by omega))
  obtain ⟨a, ha⟩ := getLast?_of_ne_nil (L := Q ((s.cpu k).l "ei")) (by rw [hL0]; simp)
  have hns : ¬ St s.cpu F ((s.cpu k).l "ei") := by
    rintro (⟨c, hc⟩ | hF)
    · by_cases hck : c = k
      · subst hck; unfold stale at hc; omega
      · have hcc := (hj.cpu c).cr_ei (by unfold stale at hc; omega)
        rw [hc.1] at hcc
        exact hj.cr_ne hck hcc hcr rfl
    · exact hj.nofs hcr hF
  have hel : (s.cpu k).l "el" = a := by rw [hq.el (by omega)]; exact hj.qs.tail _ a ha hns
  have ham : a ∈ Q ((s.cpu k).l "ei") := mem_of_getLast? ha
  have hqs := hj.qs.tailLink ha hn0 hfk.1 hfk.2.1
  have e : step prog s k v =
      { g := s.g.set "qnext" ((s.cpu k).l "el") ((s.cpu k).l "et"),
        cpu := upd s.cpu k { s.cpu k with pc := (s.cpu k).pc + 1 }, ctx := s.ctx } := by
    rcases hp with hp | hp | hp <;> step_simp hp prog_eq with [progL]
  rw [e, hel] at hj' hf' ⊢
  have hpv0 : s.g "qprev" ((s.cpu k).l "et") = a := by
    rcases hd.pvT k (by unfold atLinkT; omega) with h | ⟨c0, hne, hw0, he⟩
    · exact h.trans hel
    · exfalso
      have hfc := hf' c0 (by show siteWin (upd s.cpu k _ c0); rw [upd_ne _ _ _ _ hne]; exact hw0)
      obtain ⟨i, hi⟩ := hon
      exact hfc.2.1 i (by
        show (upd s.cpu k _ c0).l "et" ∈ Q' i
        rw [upd_ne _ _ _ _ hne, he]; exact hi)
  have hdl' : DL (s.g.set "qnext" a ((s.cpu k).l "et"))
      (setQ Q ((s.cpu k).l "ei") (Q ((s.cpu k).l "ei") ++ [(s.cpu k).l "et"]))
      (XRF { g := s.g.set "qnext" a ((s.cpu k).l "et"),
             cpu := upd s.cpu k { s.cpu k with pc := (s.cpu k).pc + 1 }, ctx := s.ctx } F X) := by
    refine (JDF.toDL hj hd).append hfk.2.1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have := hqs.chain ((s.cpu k).l "ei"); rw [upd_same] at this; exact this
    · intro j _; simp [Store.set_def]
    · intro j x hj0 hx
      have hne : x ≠ a := fun e' => hj0 (hj.qs.disj _ _ _ hx (e' ▸ ham))
      simp [Store.set_def, hne]
    · intro j; simp [Store.set_def]
    · intro b; simp [Store.set_def]
    · intro τ; simp [Store.set_def]
    · intro τ; simp [Store.set_def]
    · intro _; rw [ha]; simpa using hpv0
    · exact Or.inl ⟨k, by dsimp only; rw [upd_same]; exact ⟨rfl, by dsimp only; omega⟩⟩
    · exact Or.inl ⟨k, by dsimp only; rw [upd_same]; exact ⟨rfl, by dsimp only; omega⟩⟩
    · intro i h; exact h.imp (ex_role (P := stale) (fun h => by unfold stale at h; omega)) id
    · intro b h; exact h.imp (ex_role (P := prevX) (fun h => by unfold prevX at h; omega)) id
    · intro τ h; exact h.imp (ex_role (P := linkX) (fun h => by unfold linkX at h; omega)) id
    · intro τ h; exact h.imp (ex_role (P := unlX) (fun h => by unfold unlX linkX at h; omega)) id
  have hQ' : Q' = setQ Q ((s.cpu k).l "ei") (Q ((s.cpu k).l "ei") ++ [(s.cpu k).l "et"]) :=
    funext fun j => Chain.unique (fun a b b' h1 h2 => h1.symm.trans h2) (hj'.qs.chain j)
      (hdl'.chain j)
  subst hQ'
  refine JDF.rewit hd k _ _ _ hdl' (fun x => by simp [Store.set_def])
    (fun x => by simp [Store.set_def]) (by unfold atHead; dsimp only; omega)
    (by unfold atLinkT; dsimp only; omega) (by unfold atSetOf; dsimp only; omega)
    (twin_link hf' hon) (fun h => by unfold atNx at h; dsimp only at h; omega) ?_
  intro c _ _ L hL
  by_cases e : (s.cpu c).l "pi" = (s.cpu k).l "ei"
  · exact ⟨L ++ [(s.cpu k).l "et"], by rw [e, setQ_same, ← e, hL]; rfl⟩
  · exact ⟨L, by rw [setQ_ne _ _ e]; exact hL⟩

/-- `qhead[pi] = nx`: the pop. -/
theorem JDF.pop (hj : JQF s Q F) (hd : JDF s Q X) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 149) {Q' : Nat → List Nat}
    (hj' : JQF (step prog s k v) Q' F) : JDF (step prog s k v) Q' X := by
  have hq := hj.cpu k
  have hfn := hq.fnd (Or.inr (Or.inr hp))
  have hcr := hfn.cr (by omega)
  have hnx := hq.nx hp
  have hhd := hfn.2.2.2.2
  obtain ⟨h', L, eL, hr, hc⟩ := (hj.qs.chain ((s.cpu k).l "pi")).uncons (by rw [hhd]; exact hfn.1)
  rw [hhd] at eL hr
  have hnx' : (s.cpu k).l "nx" = h' := hnx.trans hr
  have hqs := hj.qs.pop (i := (s.cpu k).l "pi") hhd hfn.1
  have e : step prog s k v =
      { g := s.g.set "qhead" ((s.cpu k).l "pi") ((s.cpu k).l "nx"),
        cpu := upd s.cpu k { s.cpu k with pc := 149 + 1 }, ctx := s.ctx } := by
    step_simp hp prog_eq with [progL]
  rw [e] at hj' ⊢
  have hdl' : DL (s.g.set "qhead" ((s.cpu k).l "pi") ((s.cpu k).l "nx"))
      (setQ Q ((s.cpu k).l "pi") ([] ++ L))
      (XRF { g := s.g.set "qhead" ((s.cpu k).l "pi") ((s.cpu k).l "nx"),
             cpu := upd s.cpu k { s.cpu k with pc := 149 + 1 }, ctx := s.ctx } F X) := by
    refine (JDF.toDL hj hd).erase (t := (s.cpu k).l "next") (by simpa using eL)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have := hqs.chain ((s.cpu k).l "pi")
      rw [upd_same, eL, ← hnx] at this
      exact this
    · intro j hj0; simp [Store.set_def, hj0]
    · intro j a _ _; simp [Store.set_def]
    · intro j; simp [Store.set_def]
    · intro b; simp [Store.set_def]
    · intro τ; simp [Store.set_def]
    · intro τ; simp [Store.set_def]
    · exact Or.inl ⟨k, by dsimp only; rw [upd_same]; exact Or.inl ⟨rfl, hfn.1, by dsimp only; omega, by dsimp only; omega⟩⟩
    · intro _ h; exact absurd rfl h
    · intro b y eb
      subst eb
      cases hc with
      | cons hb0 _ _ =>
        exact Or.inl ⟨k, by dsimp only; rw [upd_same]; exact ⟨hnx', hb0, Or.inl rfl⟩⟩
    · intro i h; exact h.imp (ex_role (P := stale) (fun h => by unfold stale at h; omega)) id
    · intro b h; exact h.imp (ex_role (P := prevX) (fun h => by unfold prevX at h; omega)) id
    · intro τ h; exact h.imp (ex_role (P := linkX) (fun h => by unfold linkX at h; omega)) id
    · intro τ h; exact h.imp (ex_role (P := unlX) (fun h => by unfold unlX linkX at h; omega)) id
  have hQ' : Q' = setQ Q ((s.cpu k).l "pi") ([] ++ L) :=
    funext fun j => Chain.unique (fun a b b' h1 h2 => h1.symm.trans h2) (hj'.qs.chain j)
      (hdl'.chain j)
  subst hQ'
  refine JDF.rewit hd k _ _ _ hdl' (fun x => by simp [Store.set_def])
    (fun x => by simp [Store.set_def]) (by unfold atHead; dsimp only; omega)
    (by unfold atLinkT; dsimp only; omega) (by unfold atSetOf; dsimp only; omega) ?_ ?_ ?_
  · rintro c hck _ ⟨c0, hne, hw0, he⟩
    have e0 : c0 ≠ k := fun e' => by subst e'; unfold siteWin at hw0; omega
    refine ⟨c0, hne, ?_⟩
    show siteWin (upd s.cpu k _ c0) ∧ (upd s.cpu k _ c0).l "et" = (upd s.cpu k _ c).l "et"
    rw [upd_ne _ _ _ _ e0, upd_ne _ _ _ _ hck]; exact ⟨hw0, he⟩
  · intro _
    obtain ⟨_, j, hj4, ej⟩ := hcr
    refine ⟨⟨by unfold inCrit; dsimp only; omega, j, hj4, ?_⟩, fun h0 => ?_⟩
    · have l1 : lq { s.cpu k with pc := 149 + 1 } = (s.cpu k).l "q" := by
        unfold lq; dsimp only; split <;> first | rfl | omega
      have l2 : lq (s.cpu k) = (s.cpu k).l "q" := by unfold lq; split <;> first | rfl | omega
      rw [l1, ← l2]; exact ej
    · show ∃ L', setQ Q ((s.cpu k).l "pi") ([] ++ L) ((s.cpu k).l "pi") = (s.cpu k).l "nx" :: L'
      rw [setQ_same]
      cases hc with
      | nil => exact absurd hnx' h0
      | cons _ _ _ => exact ⟨_, by rw [hnx']; rfl⟩
  · intro c hck hc L1 hL1
    have hne : (s.cpu c).l "pi" ≠ (s.cpu k).l "pi" := fun e' =>
      hj.cr_ne hck (hd.nxh c hc).1 hcr e'
    exact ⟨L1, by rw [setQ_ne _ _ hne]; exact hL1⟩


/-! ## The step theorem -/

/-- **`JDF` is kept by every step at a fixed source**, beside `JQF`:
at the witness `JQF` has after the step, given what `JQF` needs of the
callers (`Fresh`) before the step and after it. -/
theorem JDF_step (hj : JQF s Q F) (hd : JDF s Q X) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    {Q' : Nat → List Nat} (hj' : JQF (step prog s k v) Q' F) (hq : Qrel s k Q Q')
    (hf' : Fresh (step prog s k v) Q') : JDF (step prog s k v) Q' X := by
  by_cases hH : (s.cpu k).pc = 51 ∨ (s.cpu k).pc = 100 ∨ (s.cpu k).pc = 226
  · have hon : onQ Q' ((s.cpu k).l "et") := by
      unfold Qrel at hq
      split at hq
      · exact (hq _).2 (Or.inr rfl)
      · omega
    exact hd.linkH hj hf k v hH hj' hon hf'
  by_cases hT : (s.cpu k).pc = 55 ∨ (s.cpu k).pc = 104 ∨ (s.cpu k).pc = 230
  · have hon : onQ Q' ((s.cpu k).l "et") := by
      unfold Qrel at hq
      split at hq
      · exact (hq _).2 (Or.inr rfl)
      · omega
    exact hd.linkT hj hf k v hT hj' hon hf'
  by_cases hP : (s.cpu k).pc = 149
  · exact hd.pop hj k v hP hj'
  have hQ : Q' = Q := by
    unfold Qrel at hq
    split at hq
    · omega
    · first
      | exact hq
      | (split at hq
         · omega
         · exact hq)
  subst hQ
  by_cases h50 : (s.cpu k).pc = 50 ∨ (s.cpu k).pc = 99 ∨ (s.cpu k).pc = 225
  · exact hd.s50 hj hf k v h50
  by_cases h54 : (s.cpu k).pc = 54 ∨ (s.cpu k).pc = 103 ∨ (s.cpu k).pc = 229
  · exact hd.s54 hj hf k v h54
  by_cases h57 : (s.cpu k).pc = 57 ∨ (s.cpu k).pc = 106 ∨ (s.cpu k).pc = 232
  · exact hd.s57 hj hf k v h57
  by_cases h58 : (s.cpu k).pc = 58 ∨ (s.cpu k).pc = 107 ∨ (s.cpu k).pc = 233
  · exact hd.s58 hj hf k v h58
  by_cases h151 : (s.cpu k).pc = 151
  · exact hd.s151 hj hf k v h151
  by_cases h153 : (s.cpu k).pc = 153
  · exact hd.s153 hj hf k v h153
  exact hd.keep hj hf k v (by unfold WR; omega) (by unfold WIT; omega)

/-- info: 'Scheduler.Whole3.JDF_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms JDF_step

end Scheduler.Whole3
