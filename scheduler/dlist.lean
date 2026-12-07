-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.runqueue2_q

/-!
# scheduler/dlist.lean

The doubly linked level lists of scheduler/runqueue2.lean as a
structure over a store alone, with the excuses passed in as
predicates, as scheduler/fifo.lean is of the singly linked FIFOs.

scheduler/runqueue2_inv.lean's `QOK` reads its excuses off the CPUs of
runqueue2's own program: a tail word may lag where some CPU there is
`stale`, and so on. A second program that runs the same bodies (the
scheduler loop with a requeue beside it; PLAN.md, "Lending", (d)) has
other pcs and other roles, and cannot use `QOK`. `DL g Q X` is the
part of it that speaks of the list's words, of any store `g`, any
witness `Q`, and any four excuses `X`:

    X.stale i   list `i`'s tail word may lag (an insert or a removal
                is between its link and its tail store)
    X.prev b    thread `b`'s `qprev` may lag (the thread before it was
                unlinked and `b`'s `qprev` not yet written)
    X.link τ    `τ` is on a list and `qof`, `qlv` do not say so yet
    X.unl τ     `τ` is off its list and `qof` still names it

What a thread's state word says, and which CPU owns it, stay with the
client, as fifo.lean's `st` does.

    QOK.toDL      runqueue2's invariant gives `DL` with the excuses its
                  roles are, so the two say the same of the words
    DL.frame      a store that changes no word outside the new excuses
                  keeps `DL` at the same witness: every store of the
                  bodies but the three below
    DL.erase      the store that takes `t` out of the forward chain
                  (the head's or the predecessor's `qnext`): the
                  witness loses `t`, which is then `unl`, the tail
                  `stale` if `t` was last, the next thread `prev`
    DL.append     the store that links `t` at the tail: the witness
                  gains `t`, which is `link`, and the tail is `stale`
    DL.linked     the store of `qof[t]` that ends an insert

The proofs are runqueue2_q.lean's, with the CPUs taken out. Nothing
is built on this module yet; the composition with the loop is.
-/

set_option warningAsError true

namespace Scheduler.RunQueue2
open Model

/-- What may lag, as predicates. -/
structure Ex where
  stale : Nat → Prop
  prev  : Nat → Prop
  link  : Nat → Prop
  unl   : Nat → Prop

/-- The list facts of a store `g` at witness `Q`, up to the excuses
`X`. -/
structure DL (g : Store) (Q : Nat → List Nat) (X : Ex) : Prop where
  chain  : ∀ i, Chain (fun a b => g "qnext" a = b) (g "qhead" i) (Q i)
  nodup  : ∀ i, (Q i).Nodup
  disj   : ∀ i i' τ, τ ∈ Q i → τ ∈ Q i' → i = i'
  tail   : ∀ i a, (Q i).getLast? = some a → ¬ X.stale i → g "qtail" i = a
  mirror : ∀ i l1 b l2, Q i = l1 ++ b :: l2 → ¬ X.prev b →
             g "qprev" b = l1.getLast?.getD 0
  memOf  : ∀ q p τ, p < NPRIO → τ ∈ Q (q * NPRIO + p) → ¬ X.link τ →
             g "qof" τ = q + 1 ∧ g "qlv" τ = p
  ofMem  : ∀ τ, g "qof" τ ≠ 0 → ¬ X.unl τ →
             g "qlv" τ < NPRIO ∧ τ ∈ Q ((g "qof" τ - 1) * NPRIO + g "qlv" τ)

variable {n : Nat}

/-- The excuses of runqueue2's own program: some CPU plays the role. -/
def roleEx (s : Sys n) : Ex where
  stale := fun i => ∃ c, stale (s.cpu c) i
  prev  := fun b => ∃ c, prevStale (s.cpu c) b
  link  := fun τ => ∃ c, linking (s.cpu c) τ
  unl   := fun τ => ∃ c, unlinked (s.cpu c) τ

/-- runqueue2's invariant says of the list's words what `DL` says. -/
theorem QOK.toDL {s : Sys n} {Q : Nat → List Nat} (h : QOK s Q) : DL s.g Q (roleEx s) where
  chain := h.chain
  nodup := h.nodup
  disj := h.disj
  tail := fun i a hl hn => h.tail i a hl fun c hc => hn ⟨c, hc⟩
  mirror := fun i l1 b l2 e hn => h.mirror i l1 b l2 e fun c hc => hn ⟨c, hc⟩
  memOf := fun q p τ hp hm hn => h.memOf q p τ hp hm fun c hc => hn ⟨c, hc⟩
  ofMem := fun τ h0 hn => h.ofMem τ h0 fun c hc => hn ⟨c, hc⟩

variable {g g' : Store} {Q : Nat → List Nat} {X X' : Ex}

theorem DL.ne_zero (h : DL g Q X) {i τ : Nat} (hm : τ ∈ Q i) : τ ≠ 0 :=
  (h.chain i).mem_ne_zero hm

/-- **A store inside the excuses.** The witness stands; each word a
clause reads is as it was wherever the new excuses do not cover it,
and what was excused and is no longer has been written. -/
theorem DL.frame (h : DL g Q X)
    (hhead : ∀ i, g' "qhead" i = g "qhead" i)
    (hnext : ∀ i a, a ∈ Q i → g' "qnext" a = g "qnext" a)
    (htail : ∀ i a, (Q i).getLast? = some a → ¬ X'.stale i →
      (¬ X.stale i ∧ g' "qtail" i = g "qtail" i) ∨ g' "qtail" i = a)
    (hprev : ∀ i l1 b l2, Q i = l1 ++ b :: l2 → ¬ X'.prev b →
      (¬ X.prev b ∧ g' "qprev" b = g "qprev" b) ∨ g' "qprev" b = l1.getLast?.getD 0)
    (hmem : ∀ i τ, τ ∈ Q i → ¬ X'.link τ →
      ¬ X.link τ ∧ g' "qof" τ = g "qof" τ ∧ g' "qlv" τ = g "qlv" τ)
    (hof : ∀ τ, g' "qof" τ ≠ 0 → ¬ X'.unl τ →
      ¬ X.unl τ ∧ g' "qof" τ = g "qof" τ ∧ g' "qlv" τ = g "qlv" τ) :
    DL g' Q X' where
  chain := fun i => by
    rw [hhead i]
    exact (h.chain i).congr_on fun a ha b => by
      show g "qnext" a = b ↔ g' "qnext" a = b
      rw [hnext i a ha]
  nodup := h.nodup
  disj := h.disj
  tail := fun i a hl hn => by
    rcases htail i a hl hn with ⟨hx, e⟩ | e
    · rw [e]; exact h.tail i a hl hx
    · exact e
  mirror := fun i l1 b l2 e hn => by
    rcases hprev i l1 b l2 e hn with ⟨hx, e'⟩ | e'
    · rw [e']; exact h.mirror i l1 b l2 e hx
    · exact e'
  memOf := fun q p τ hp hm hn => by
    obtain ⟨hx, e1, e2⟩ := hmem _ τ hm hn
    rw [e1, e2]; exact h.memOf q p τ hp hm hx
  ofMem := fun τ h0 hn => by
    obtain ⟨hx, e1, e2⟩ := hof τ h0 hn
    rw [e1, e2]; exact h.ofMem τ (by rw [← e1]; exact h0) hx

/-- **A thread leaves the forward chain.** `t` stood in list `i0`
between `l1` and `l2`; the store wrote the head of the list or the
`qnext` of the thread before it, and the new chain is given. `t` is
excused as `unl` until its `qof` is cleared, the tail as `stale` if
`t` was last and not alone, the thread after it as `prev`. -/
theorem DL.erase (h : DL g Q X) {i0 t : Nat} {l1 l2 : List Nat} (e0 : Q i0 = l1 ++ t :: l2)
    (hchain : Chain (fun a b => g' "qnext" a = b) (g' "qhead" i0) (l1 ++ l2))
    (hhead : ∀ j, j ≠ i0 → g' "qhead" j = g "qhead" j)
    (hnext : ∀ j a, j ≠ i0 → a ∈ Q j → g' "qnext" a = g "qnext" a)
    (htail : ∀ j, g' "qtail" j = g "qtail" j)
    (hprevw : ∀ b, g' "qprev" b = g "qprev" b)
    (hof : ∀ τ, g' "qof" τ = g "qof" τ) (hlv : ∀ τ, g' "qlv" τ = g "qlv" τ)
    (hunl_t : X'.unl t)
    (hstale_new : l2 = [] → l1 ≠ [] → X'.stale i0)
    (hps_new : ∀ b y, l2 = b :: y → X'.prev b)
    (hstale : ∀ i, X.stale i → X'.stale i)
    (hprev : ∀ b, X.prev b → X'.prev b)
    (hlink : ∀ τ, X.link τ → X'.link τ)
    (hunl : ∀ τ, X.unl τ → X'.unl τ) :
    DL g' (setQ Q i0 (l1 ++ l2)) X' := by
  have hnd0 : (l1 ++ t :: l2).Nodup := e0 ▸ h.nodup i0
  have hsub : ∀ j τ, τ ∈ setQ Q i0 (l1 ++ l2) j → τ ∈ Q j := by
    intro j τ hm
    by_cases hj : j = i0
    · subst hj; rw [setQ_same] at hm; rw [e0]
      rcases List.mem_append.1 hm with hm | hm
      · exact List.mem_append_left _ hm
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hm)
    · rwa [setQ_ne Q _ hj] at hm
  have hkeep : ∀ j τ, τ ∈ Q j → τ ≠ t → τ ∈ setQ Q i0 (l1 ++ l2) j := by
    intro j τ hm hne
    by_cases hj : j = i0
    · subst hj; rw [setQ_same]; rw [e0] at hm
      rcases List.mem_append.1 hm with hm | hm
      · exact List.mem_append_left _ hm
      · rcases List.mem_cons.1 hm with e | hm
        · exact absurd e hne
        · exact List.mem_append_right _ hm
    · rwa [setQ_ne Q _ hj]
  exact {
    chain := fun j => by
      by_cases hj : j = i0
      · subst hj; rw [setQ_same]; exact hchain
      · rw [setQ_ne Q _ hj, hhead j hj]
        exact (h.chain j).congr_on fun a ha b => by
          show g "qnext" a = b ↔ g' "qnext" a = b
          rw [hnext j a hj ha]
    nodup := fun j => by
      by_cases hj : j = i0
      · subst hj; rw [setQ_same]; exact nodup_erase_mid hnd0
      · rw [setQ_ne Q _ hj]; exact h.nodup j
    disj := fun j j' τ h1 h2 => h.disj j j' τ (hsub j τ h1) (hsub j' τ h2)
    tail := fun j a hl hns => by
      rw [htail]
      by_cases hj : j = i0
      · subst hj; rw [setQ_same] at hl
        cases l2 with
        | nil =>
          by_cases h1 : l1 = []
          · subst h1; simp at hl
          · exact absurd (hstale_new rfl h1) hns
        | cons b y =>
          refine h.tail j a ?_ fun hx => hns (hstale j hx)
          rw [e0, show l1 ++ t :: b :: y = (l1 ++ [t]) ++ b :: y by simp,
              getLast?_append_cons, ← getLast?_append_cons l1 b y]
          exact hl
      · rw [setQ_ne Q _ hj] at hl
        exact h.tail j a hl fun hx => hns (hstale j hx)
    mirror := fun j x b y e hns => by
      rw [hprevw]
      have hold : ¬ X.prev b := fun hx => hns (hprev b hx)
      by_cases hj : j = i0
      · subst hj; rw [setQ_same] at e
        rcases List.append_eq_append_iff.1 e with ⟨a', ex, el⟩ | ⟨c'', el, ex⟩
        · cases a' with
          | nil => exact absurd (hps_new b y (by simpa using el)) hns
          | cons z zs =>
            have := h.mirror j (l1 ++ t :: z :: zs) b y (by rw [e0, el]; simp) hold
            rw [this, ex, getLast?_append_cons l1 t (z :: zs), getLast?_append_cons l1 z zs,
                List.getLast?_cons_cons]
        · cases c'' with
          | nil =>
            simp at el ex
            exact absurd (hps_new b y ex.symm) hns
          | cons z zs =>
            simp at ex
            obtain ⟨ez, ey⟩ := ex
            subst ez
            exact h.mirror j x b (zs ++ t :: l2) (by rw [e0, el]; simp) hold
      · rw [setQ_ne Q _ hj] at e
        exact h.mirror j x b y e hold
    memOf := fun q p τ hp hm hns => by
      rw [hof, hlv]
      exact h.memOf q p τ hp (hsub _ τ hm) fun hx => hns (hlink τ hx)
    ofMem := fun τ h0 hns => by
      rw [hof, hlv]
      have hm := h.ofMem τ (by rw [← hof]; exact h0) fun hx => hns (hunl τ hx)
      exact ⟨hm.1, hkeep _ τ hm.2 fun e => hns (e ▸ hunl_t)⟩ }

/-- **A thread is linked at the tail.** `t` was on no list; the store
wrote the head of the empty list `i0` or the `qnext` of its last
thread, and the new chain is given. `qprev[t]` was written before
the link, or is excused. `t` is excused as `link` until its `qof` is
written, and the tail of `i0` as `stale`. -/
theorem DL.append (h : DL g Q X) {i0 t : Nat} (hoff : ∀ j, t ∉ Q j)
    (hchain : Chain (fun a b => g' "qnext" a = b) (g' "qhead" i0) (Q i0 ++ [t]))
    (hhead : ∀ j, j ≠ i0 → g' "qhead" j = g "qhead" j)
    (hnext : ∀ j a, j ≠ i0 → a ∈ Q j → g' "qnext" a = g "qnext" a)
    (htail : ∀ j, g' "qtail" j = g "qtail" j)
    (hprevw : ∀ b, g' "qprev" b = g "qprev" b)
    (hof : ∀ τ, g' "qof" τ = g "qof" τ) (hlv : ∀ τ, g' "qlv" τ = g "qlv" τ)
    (hprev_t : ¬ X'.prev t → g "qprev" t = (Q i0).getLast?.getD 0)
    (hlink_t : X'.link t) (hstale_t : X'.stale i0)
    (hstale : ∀ i, X.stale i → X'.stale i)
    (hprev : ∀ b, X.prev b → X'.prev b)
    (hlink : ∀ τ, X.link τ → X'.link τ)
    (hunl : ∀ τ, X.unl τ → X'.unl τ) :
    DL g' (setQ Q i0 (Q i0 ++ [t])) X' := by
  have hsup : ∀ j τ, τ ∈ Q j → τ ∈ setQ Q i0 (Q i0 ++ [t]) j :=
    fun j τ hm => mem_setQ_snoc.2 (Or.inl hm)
  exact {
    chain := fun j => by
      by_cases hj : j = i0
      · subst hj; rw [setQ_same]; exact hchain
      · rw [setQ_ne Q _ hj, hhead j hj]
        exact (h.chain j).congr_on fun a ha b => by
          show g "qnext" a = b ↔ g' "qnext" a = b
          rw [hnext j a hj ha]
    nodup := fun j => by
      by_cases hj : j = i0
      · subst hj; rw [setQ_same]; exact nodup_snoc (h.nodup j) (hoff j)
      · rw [setQ_ne Q _ hj]; exact h.nodup j
    disj := fun j j' τ h1 h2 => by
      rcases mem_setQ_snoc.1 h1 with hq1 | ⟨e1, et⟩
      · rcases mem_setQ_snoc.1 h2 with hq2 | ⟨_, et'⟩
        · exact h.disj j j' τ hq1 hq2
        · exact absurd (et' ▸ hq1) (hoff j)
      · rcases mem_setQ_snoc.1 h2 with hq2 | ⟨e2, _⟩
        · exact absurd (et ▸ hq2) (hoff j')
        · rw [e1, e2]
    tail := fun j a hl hns => by
      rw [htail]
      by_cases hj : j = i0
      · subst hj; exact absurd hstale_t hns
      · rw [setQ_ne Q _ hj] at hl
        exact h.tail j a hl fun hx => hns (hstale j hx)
    mirror := fun j x b y e hns => by
      rw [hprevw]
      have hold : ¬ X.prev b := fun hx => hns (hprev b hx)
      by_cases hj : j = i0
      · subst hj; rw [setQ_same] at e
        have hlast : b = t → x = Q j → g "qprev" b = x.getLast?.getD 0 := by
          intro eb ex; subst eb; rw [ex]; exact hprev_t hns
        rcases List.append_eq_append_iff.1 e with ⟨a', ex, el⟩ | ⟨c'', el, ex⟩
        · cases a' with
          | nil =>
            simp at el ex; exact hlast (by omega) ex
          | cons z zs =>
            have := congrArg List.length el; simp at this
        · cases c'' with
          | nil =>
            simp at el ex; exact hlast (by omega) el.symm
          | cons z zs =>
            simp at ex
            obtain ⟨ez, ey⟩ := ex
            subst ez
            exact h.mirror j x b zs el hold
      · rw [setQ_ne Q _ hj] at e
        exact h.mirror j x b y e hold
    memOf := fun q p τ hp hm hns => by
      rw [hof, hlv]
      rcases mem_setQ_snoc.1 hm with hm | ⟨_, e⟩
      · exact h.memOf q p τ hp hm fun hx => hns (hlink τ hx)
      · subst e; exact absurd hlink_t hns
    ofMem := fun τ h0 hns => by
      rw [hof, hlv]
      have hm := h.ofMem τ (by rw [← hof]; exact h0) fun hx => hns (hunl τ hx)
      exact ⟨hm.1, hsup _ τ hm.2⟩ }

/-- **An insert ends.** `t` stands on level `p` of queue `q`, its
`qlv` written; the store is of `qof[t]`, and `t` needs no excuse
after it. -/
theorem DL.linked (h : DL g Q X) {q p t : Nat} (hp : p < NPRIO)
    (hm : t ∈ Q (q * NPRIO + p)) (hlv : g "qlv" t = p)
    (hlink : ∀ τ, τ ≠ t → X.link τ → X'.link τ)
    (hunl : ∀ τ, τ ≠ t → X.unl τ → X'.unl τ)
    (hstale : ∀ i, X.stale i → X'.stale i)
    (hprev : ∀ b, X.prev b → X'.prev b) :
    DL (g.set "qof" t (q + 1)) Q X' where
  chain := fun i => by simpa [Store.set_def] using h.chain i
  nodup := h.nodup
  disj := h.disj
  tail := fun i a hl hn => by
    simpa [Store.set_def] using h.tail i a hl fun hx => hn (hstale i hx)
  mirror := fun i l1 b l2 e hn => by
    simpa [Store.set_def] using h.mirror i l1 b l2 e fun hx => hn (hprev b hx)
  memOf := fun q' p' τ hp' hm' hn => by
    by_cases e : τ = t
    · subst e
      have hi := h.disj _ _ τ hm hm'
      have hq : q = q' ∧ p = p' := by
        unfold NPRIO at hi hp hp'; omega
      simp [Store.set_def, hq.1, ← hq.2, hlv]
    · simpa [Store.set_def, e] using h.memOf q' p' τ hp' hm' fun hx => hn (hlink τ e hx)
  ofMem := fun τ h0 hn => by
    by_cases e : τ = t
    · subst e; simpa [Store.set_def, hlv] using ⟨hp, hm⟩
    · have h0' : g "qof" τ ≠ 0 := by simpa [Store.set_def, e] using h0
      simpa [Store.set_def, e] using h.ofMem τ h0' fun hx => hn (hunl τ e hx)

/-- info: 'Scheduler.RunQueue2.DL.erase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms DL.erase
/-- info: 'Scheduler.RunQueue2.DL.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DL.append
/-- info: 'Scheduler.RunQueue2.DL.linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DL.linked
/-- info: 'Scheduler.RunQueue2.DL.frame' does not depend on any axioms -/
#guard_msgs in #print axioms DL.frame

end Scheduler.RunQueue2
