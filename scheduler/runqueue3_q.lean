-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.runqueue3_fr

/-!
# scheduler/runqueue3_q.lean

The list facts of scheduler/runqueue3_inv.lean across a store that
changes a list: a thread unlinked from where it stands (`QOK.erase`:
the pop, and the removal at the head or after a predecessor) and a
thread linked at the tail (`QOK.append`: onto an empty list, or after
the last). Each is stated over the new witness, the old with one list
replaced, and over the roles the CPU plays after the store, so the
pop and the removal share one lemma and the enqueue's insert and the
requeue's the other. The steps themselves are in
scheduler/runqueue3_qs.lean.
-/

set_option warningAsError true
set_option maxRecDepth 4000

namespace Scheduler.RunQueue3
open Model

variable {n : Nat}

/-! ## Lists -/

theorem nodup_mid_notin {l1 l2 : List Nat} {t : Nat} (h : (l1 ++ t :: l2).Nodup) :
    t ∉ l1 ++ l2 := by
  induction l1 with
  | nil => exact (List.nodup_cons.1 h).1
  | cons x xs ih =>
    have hc := List.nodup_cons.1 h
    intro hm
    rcases List.mem_cons.1 hm with e | hm'
    · subst e; exact hc.1 (by simp)
    · exact ih hc.2 hm'

theorem nodup_erase_mid {l1 l2 : List Nat} {t : Nat} (h : (l1 ++ t :: l2).Nodup) :
    (l1 ++ l2).Nodup :=
  List.Nodup.sublist ((List.sublist_cons_self t l2).append_left l1) h

theorem nodup_snoc {L : List Nat} {t : Nat} (h : L.Nodup) (ht : t ∉ L) : (L ++ [t]).Nodup := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hc := List.nodup_cons.1 h
    have hx : x ≠ t := fun e => ht (by simp [e])
    refine List.nodup_cons.2 ⟨?_, ih hc.2 (fun hm => ht (List.mem_cons_of_mem _ hm))⟩
    intro hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hc.1 hm
    · exact hx (by simpa using hm)

theorem getLast?_append_cons (l1 : List Nat) (b : Nat) (y : List Nat) :
    (l1 ++ b :: y).getLast? = (b :: y).getLast? := by
  induction l1 with
  | nil => rfl
  | cons x xs ih =>
    cases hxs : xs ++ b :: y with
    | nil => simp at hxs
    | cons z zs =>
      show (x :: (xs ++ b :: y)).getLast? = _
      rw [hxs, List.getLast?_cons_cons, ← hxs, ih]

/-- The witness with list `i0` replaced. -/
def setQ (Q : Nat → List Nat) (i0 : Nat) (L : List Nat) : Nat → List Nat :=
  fun j => if j = i0 then L else Q j

@[simp] theorem setQ_same (Q : Nat → List Nat) (i0 : Nat) (L : List Nat) :
    setQ Q i0 L i0 = L := by simp [setQ]

theorem setQ_ne (Q : Nat → List Nat) {i0 j : Nat} (L : List Nat) (h : j ≠ i0) :
    setQ Q i0 L j = Q j := by simp [setQ, h]

/-! ## Chains -/

theorem Nxt_functional {s : Sys n} {a b b' : Nat} (h1 : Nxt s a b) (h2 : Nxt s a b') : b = b' :=
  h1.symm.trans h2

theorem _root_.Model.Chain.cons_inv {R : Nat → Nat → Prop} {h a : Nat} {L : List Nat}
    (hc : Chain R h (a :: L)) : h = a ∧ a ≠ 0 ∧ ∃ h', R a h' ∧ Chain R h' L := by
  cases hc with
  | cons h0 hr hc' => exact ⟨rfl, h0, _, hr, hc'⟩

/-- A chain starts at the head of its list, 0 if empty. -/
theorem _root_.Model.Chain.head_getD {R : Nat → Nat → Prop} {h : Nat} {L : List Nat} (hc : Chain R h L) :
    h = L.head?.getD 0 := by
  cases hc with
  | nil => rfl
  | cons _ _ _ => rfl

theorem getLast?_of_ne_nil {L : List Nat} (h : L ≠ []) : ∃ a, L.getLast? = some a := by
  cases hl : L.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 hl) h
  | some a => exact ⟨a, rfl⟩

/-- A list of threads whose last is "none" is empty. -/
theorem nil_of_last_zero {L : List Nat} (hz : ∀ a, a ∈ L → a ≠ 0)
    (h : L.getLast?.getD 0 = 0) : L = [] := by
  by_cases hL : L = []
  · exact hL
  · obtain ⟨a, ha⟩ := getLast?_of_ne_nil hL
    rw [ha] at h
    exact absurd h (hz a (mem_of_getLast? ha))

theorem last_of_getD {L : List Nat} {p : Nat} (h : p = L.getLast?.getD 0) (hp : p ≠ 0) :
    L.getLast? = some p := by
  cases hl : L.getLast? with
  | none => rw [hl] at h; exact absurd h hp
  | some a => rw [hl] at h; rw [h]; rfl

/-- Unlinking a thread that is not the head: the thread before it
points past it. -/
theorem _root_.Model.Chain.erase_mid {R R' : Nat → Nat → Prop} {h t nx pv : Nat} {l1 l2 : List Nat}
    (hc : Chain R h (l1 ++ t :: l2)) (hnd : (l1 ++ t :: l2).Nodup)
    (hpv : l1.getLast? = some pv) (hnx : R t nx) (hf : ∀ b b', R t b → R t b' → b = b')
    (hR : ∀ x, x ∈ l1 ++ l2 → x ≠ pv → ∀ b, R x b ↔ R' x b) (hpv' : R' pv nx) :
    Chain R' h (l1 ++ l2) := by
  induction l1 generalizing h with
  | nil => simp at hpv
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp at hpv; subst hpv
      cases hc with
      | cons h0 hr hc' =>
        cases hc' with
        | cons ht0 hrt hc'' =>
          have e := hf _ _ hnx hrt
          subst e
          refine .cons h0 hpv' (hc''.congr_on fun a ha b => hR a (by simp [ha]) ?_ b)
          intro e; subst e
          exact (List.nodup_cons.1 hnd).1 (by simp [ha])
    | cons y ys =>
      rw [List.getLast?_cons_cons] at hpv
      have hnd' := List.nodup_cons.1 hnd
      have hxpv : x ≠ pv := fun e => hnd'.1 (by
        subst e; exact List.mem_append_left _ (mem_of_getLast? hpv))
      cases hc with
      | cons h0 hr hc' =>
        exact .cons h0 ((hR x (by simp) hxpv _).1 hr)
          (ih hc' hnd'.2 hpv (fun z hz hzp b => hR z (List.mem_cons_of_mem _ hz) hzp b))

/-- Unlinking the head. -/
theorem _root_.Model.Chain.erase_head {R R' : Nat → Nat → Prop} {t nx : Nat} {l2 : List Nat}
    (hc : Chain R t (t :: l2)) (hnx : R t nx) (hf : ∀ b b', R t b → R t b' → b = b')
    (hR : ∀ x, x ∈ l2 → ∀ b, R x b ↔ R' x b) : Chain R' nx l2 :=
  (hc.tail hnx hf).congr_on hR

/-- The successor of a thread on a chain is the head of what follows
it, 0 at the end. -/
theorem _root_.Model.Chain.next_mid {R : Nat → Nat → Prop} {h t nx : Nat} {l1 l2 : List Nat}
    (hc : Chain R h (l1 ++ t :: l2)) (hnx : R t nx) (hf : ∀ b b', R t b → R t b' → b = b') :
    nx = l2.head?.getD 0 := by
  induction l1 generalizing h with
  | nil =>
    cases hc with
    | cons h0 hr hc' =>
      have e := hf _ _ hnx hr
      subst e
      cases hc' with
      | nil => rfl
      | cons _ _ _ => rfl
  | cons x xs ih =>
    cases hc with
    | cons h0 hr hc' => exact ih hc'

/-! ## A thread unlinked -/

/-- The list facts after thread `t` is unlinked from list `i0` by CPU
`k`: the forward chain is given, every other word is as it was, and
`k` now plays the roles that excuse what lags (`qof[t]`, the `qprev`
of the thread after the gap, the tail if the last thread left). -/
theorem QOK.erase {s : Sys n} {Q : Nat → List Nat} (hQ : QOK s Q) (k : Fin n) (c' : Cpu)
    (g' : Store) {i0 t : Nat} {l1 l2 : List Nat} (e0 : Q i0 = l1 ++ t :: l2)
    (hchain : Chain (fun a b => g' "qnext" a = b) (g' "qhead" i0) (l1 ++ l2))
    (hhead : ∀ j, j ≠ i0 → g' "qhead" j = s.g "qhead" j)
    (hnext : ∀ j a, j ≠ i0 → a ∈ Q j → g' "qnext" a = s.g "qnext" a)
    (htail : ∀ j, g' "qtail" j = s.g "qtail" j)
    (hprevw : ∀ b, g' "qprev" b = s.g "qprev" b)
    (hof : ∀ τ, g' "qof" τ = s.g "qof" τ) (hlv : ∀ τ, g' "qlv" τ = s.g "qlv" τ)
    (hst : ∀ τ, g' "state" τ = s.g "state" τ)
    (hunl_t : unlinked c' t)
    (ht_new : popped c' t ∨ moving c' t)
    (hstale_new : l2 = [] → l1 ≠ [] → stale c' i0)
    (hps_new : ∀ b y, l2 = b :: y → prevStale c' b)
    (hown : ∀ τ, τ ≠ t → own c' τ → own (s.cpu k) τ)
    (hmovr : ∀ τ, τ ≠ t → moving c' τ → moving (s.cpu k) τ)
    (hpop : ∀ τ, popped (s.cpu k) τ → popped c' τ)
    (hmov : ∀ τ, moving (s.cpu k) τ → moving c' τ)
    (hins : ∀ τ, insDone (s.cpu k) τ → insDone c' τ)
    (hstale : ∀ i, stale (s.cpu k) i → stale c' i)
    (hprev : ∀ b, b ≠ 0 → prevStale (s.cpu k) b → prevStale c' b)
    (hlink : ∀ τ, linking (s.cpu k) τ → linking c' τ)
    (hunl : ∀ τ, unlinked (s.cpu k) τ → unlinked c' τ)
    (hcpus : ∀ c, CpuOK g' (setQ Q i0 (l1 ++ l2)) (upd s.cpu k c' c)) :
    QOK { s with g := g', cpu := upd s.cpu k c' } (setQ Q i0 (l1 ++ l2)) := by
  have hnd0 : (l1 ++ t :: l2).Nodup := e0 ▸ hQ.nodup i0
  have hsub : ∀ j τ, τ ∈ setQ Q i0 (l1 ++ l2) j → τ ∈ Q j := by
    intro j τ hm
    by_cases hj : j = i0
    · subst hj; rw [setQ_same] at hm; rw [e0]
      rcases List.mem_append.1 hm with hm | hm
      · exact List.mem_append_left _ hm
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hm)
    · rwa [setQ_ne Q _ hj] at hm
  have htin : t ∈ Q i0 := by rw [e0]; simp
  have htnot : ∀ j, t ∉ setQ Q i0 (l1 ++ l2) j := by
    intro j hm
    by_cases hj : j = i0
    · subst hj; rw [setQ_same] at hm; exact nodup_mid_notin hnd0 hm
    · rw [setQ_ne Q _ hj] at hm; exact hj (hQ.disj _ _ t hm htin)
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
      · rw [setQ_ne Q _ hj]
        show Chain (fun a b => g' "qnext" a = b) (g' "qhead" j) (Q j)
        rw [hhead j hj]
        exact (hQ.chain j).congr_on fun a ha b => by
          show s.g "qnext" a = b ↔ g' "qnext" a = b
          rw [hnext j a hj ha]
    nodup := fun j => by
      by_cases hj : j = i0
      · subst hj; rw [setQ_same]; exact nodup_erase_mid hnd0
      · rw [setQ_ne Q _ hj]; exact hQ.nodup j
    disj := fun j j' τ h1 h2 => hQ.disj j j' τ (hsub j τ h1) (hsub j' τ h2)
    tail := fun j a hl hns => by
      show g' "qtail" j = a
      rw [htail]
      by_cases hj : j = i0
      · subst hj; rw [setQ_same] at hl
        cases l2 with
        | nil =>
          by_cases h1 : l1 = []
          · subst h1; simp at hl
          · have := hns k; simp only [upd_same] at this
            exact absurd (hstale_new rfl h1) this
        | cons b y =>
          refine hQ.tail j a ?_ (no_upd (P := fun c => stale c j) hns (hstale j))
          rw [e0, show l1 ++ t :: b :: y = (l1 ++ [t]) ++ b :: y by simp,
              getLast?_append_cons, ← getLast?_append_cons l1 b y]
          exact hl
      · rw [setQ_ne Q _ hj] at hl
        exact hQ.tail j a hl (no_upd (P := fun c => stale c j) hns (hstale j))
    mirror := fun j x b y e hns => by
      show g' "qprev" b = x.getLast?.getD 0
      rw [hprevw]
      have hnk : ¬ prevStale c' b := by have := hns k; simpa only [upd_same] using this
      have hb0 : b ≠ 0 := hQ.ne_zero (hsub j b (by rw [e]; simp))
      have hold := no_upd (P := fun c => prevStale c b) hns (hprev b hb0)
      by_cases hj : j = i0
      · subst hj; rw [setQ_same] at e
        rcases List.append_eq_append_iff.1 e with ⟨a', ex, el⟩ | ⟨c'', el, ex⟩
        · -- `b` stands after the gap
          cases a' with
          | nil => exact absurd (hps_new b y (by simpa using el)) hnk
          | cons z zs =>
            have := hQ.mirror j (l1 ++ t :: z :: zs) b y (by rw [e0, el]; simp) hold
            rw [this, ex, getLast?_append_cons l1 t (z :: zs), getLast?_append_cons l1 z zs,
                List.getLast?_cons_cons]
        · cases c'' with
          | nil =>
            simp at el ex
            exact absurd (hps_new b y ex.symm) hnk
          | cons z zs =>
            simp at ex
            obtain ⟨ez, ey⟩ := ex
            subst ez
            exact hQ.mirror j x b (zs ++ t :: l2) (by rw [e0, el]; simp) hold
      · rw [setQ_ne Q _ hj] at e
        exact hQ.mirror j x b y e hold
    memOf := fun q p τ hp hm hns => by
      show g' "qof" τ = q + 1 ∧ g' "qlv" τ = p
      rw [hof, hlv]
      exact hQ.memOf q p τ hp (hsub _ τ hm) (no_upd (P := fun c => linking c τ) hns (hlink τ))
    ofMem := fun τ h0 hns => by
      show g' "qlv" τ < NPRIO ∧ τ ∈ setQ Q i0 (l1 ++ l2) ((g' "qof" τ - 1) * NPRIO + g' "qlv" τ)
      rw [hof, hlv]
      have hm := hQ.ofMem τ (by rw [← hof]; exact h0)
        (no_upd (P := fun c => unlinked c τ) hns (hunl τ))
      refine ⟨hm.1, hkeep _ τ hm.2 fun e => ?_⟩
      subst e
      have := hns k; simp only [upd_same] at this
      exact this hunl_t
    memS := fun i τ hm hni => by
      show g' "state" τ = RUNNABLE ∧ ∀ c, ¬ own (upd s.cpu k c' c) τ
      have hne : τ ≠ t := fun e => htnot i (e ▸ hm)
      obtain ⟨hs, hno⟩ := hQ.memS i τ (hsub i τ hm)
        (no_upd (P := fun c => insDone c τ) hni (hins τ))
      rw [hst]
      refine ⟨hs, fun c hc => ?_⟩
      by_cases hck : c = k
      · subst hck; simp only [upd_same] at hc; exact hno c (hown τ hne hc)
      · simp only [upd_ne _ _ _ _ hck] at hc; exact hno c hc
    runQ := fun τ hs => by
      show (∃ i, τ ∈ setQ Q i0 (l1 ++ l2) i) ∨ (∃ c, popped (upd s.cpu k c' c) τ) ∨
        ∃ c, moving (upd s.cpu k c' c) τ
      rcases hQ.runQ τ (by rw [← hst]; exact hs) with ⟨j, hm⟩ | hc | hc
      · by_cases hne : τ = t
        · subst hne
          rcases ht_new with hp | hm'
          · exact Or.inr (Or.inl ⟨k, by simp only [upd_same]; exact hp⟩)
          · exact Or.inr (Or.inr ⟨k, by simp only [upd_same]; exact hm'⟩)
        · exact Or.inl ⟨j, hkeep j τ hm hne⟩
      · exact Or.inr (Or.inl (ex_upd (P := fun c => popped c τ) hc (hpop τ)))
      · exact Or.inr (Or.inr (ex_upd (P := fun c => moving c τ) hc (hmov τ)))
    ownNQ := fun c τ i ho hni hm => by
      by_cases hne : τ = t
      · subst hne; exact htnot i hm
      · by_cases hck : c = k
        · subst hck; simp only [upd_same] at ho hni
          exact hQ.ownNQ c τ i (hown τ hne ho) (fun hi => hni (hins τ hi)) (hsub i τ hm)
        · simp only [upd_ne _ _ _ _ hck] at ho hni
          exact hQ.ownNQ c τ i ho hni (hsub i τ hm)
    movNQ := fun c τ i hmv hm => by
      by_cases hne : τ = t
      · subst hne; exact htnot i hm
      · by_cases hck : c = k
        · subst hck; simp only [upd_same] at hmv
          exact hQ.movNQ c τ i (hmovr τ hne hmv) (hsub i τ hm)
        · simp only [upd_ne _ _ _ _ hck] at hmv
          exact hQ.movNQ c τ i hmv (hsub i τ hm)
    cpus := hcpus }

/-! ## A thread linked -/

theorem mem_setQ_snoc {Q : Nat → List Nat} {i0 t j τ : Nat} :
    τ ∈ setQ Q i0 (Q i0 ++ [t]) j ↔ τ ∈ Q j ∨ (j = i0 ∧ τ = t) := by
  by_cases hj : j = i0
  · subst hj; simp [setQ_same]
  · simp [setQ_ne Q _ hj, hj]

/-- The list facts after thread `t`, on no list, is linked at the tail
of list `i0` by CPU `k`: the forward chain is given, `qprev[t]` was
written before the link, every other word is as it was, and `k` now
plays the roles that excuse what lags (the tail, `qlv[t]` and
`qof[t]`, and for an enqueue the state word). -/
theorem QOK.append {s : Sys n} {Q : Nat → List Nat} (hQ : QOK s Q) (k : Fin n) (c' : Cpu)
    (g' : Store) {i0 t : Nat} (hoff : ∀ j, t ∉ Q j)
    (hchain : Chain (fun a b => g' "qnext" a = b) (g' "qhead" i0) (Q i0 ++ [t]))
    (hhead : ∀ j, j ≠ i0 → g' "qhead" j = s.g "qhead" j)
    (hnext : ∀ j a, j ≠ i0 → a ∈ Q j → g' "qnext" a = s.g "qnext" a)
    (htail : ∀ j, g' "qtail" j = s.g "qtail" j)
    (hprevw : ∀ b, g' "qprev" b = s.g "qprev" b)
    (hof : ∀ τ, g' "qof" τ = s.g "qof" τ) (hlv : ∀ τ, g' "qlv" τ = s.g "qlv" τ)
    (hst : ∀ τ, g' "state" τ = s.g "state" τ)
    (hprev_t : s.g "qprev" t = (Q i0).getLast?.getD 0)
    (hlink_t : linking c' t) (hstale_t : stale c' i0)
    (hS_t : (∀ c, ¬ insDone (upd s.cpu k c' c) t) →
      s.g "state" t = RUNNABLE ∧ ∀ c, ¬ own (upd s.cpu k c' c) t)
    (hoth : ∀ c, c ≠ k → ¬ own (s.cpu c) t ∧ ¬ moving (s.cpu c) t)
    (hown_t : own c' t → insDone c' t)
    (hown : ∀ τ, τ ≠ t → own c' τ → own (s.cpu k) τ)
    (hnm : ∀ τ, ¬ moving c' τ)
    (hpop : ∀ τ, popped (s.cpu k) τ → popped c' τ)
    (hmov : ∀ τ, τ ≠ t → moving (s.cpu k) τ → moving c' τ)
    (hins : ∀ τ, insDone (s.cpu k) τ → insDone c' τ)
    (hstale : ∀ i, stale (s.cpu k) i → stale c' i)
    (hprev : ∀ b, b ≠ 0 → prevStale (s.cpu k) b → prevStale c' b)
    (hlink : ∀ τ, linking (s.cpu k) τ → linking c' τ)
    (hunl : ∀ τ, unlinked (s.cpu k) τ → unlinked c' τ)
    (hcpus : ∀ c, CpuOK g' (setQ Q i0 (Q i0 ++ [t])) (upd s.cpu k c' c)) :
    QOK { s with g := g', cpu := upd s.cpu k c' } (setQ Q i0 (Q i0 ++ [t])) := by
  have hsup : ∀ j τ, τ ∈ Q j → τ ∈ setQ Q i0 (Q i0 ++ [t]) j :=
    fun j τ hm => mem_setQ_snoc.2 (Or.inl hm)
  have hold : ∀ j τ, τ ∈ setQ Q i0 (Q i0 ++ [t]) j → τ ≠ t → τ ∈ Q j := by
    intro j τ hm hne
    rcases mem_setQ_snoc.1 hm with hm | ⟨_, e⟩
    · exact hm
    · exact absurd e hne
  exact {
    chain := fun j => by
      by_cases hj : j = i0
      · subst hj; rw [setQ_same]; exact hchain
      · rw [setQ_ne Q _ hj]
        show Chain (fun a b => g' "qnext" a = b) (g' "qhead" j) (Q j)
        rw [hhead j hj]
        exact (hQ.chain j).congr_on fun a ha b => by
          show s.g "qnext" a = b ↔ g' "qnext" a = b
          rw [hnext j a hj ha]
    nodup := fun j => by
      by_cases hj : j = i0
      · subst hj; rw [setQ_same]; exact nodup_snoc (hQ.nodup j) (hoff j)
      · rw [setQ_ne Q _ hj]; exact hQ.nodup j
    disj := fun j j' τ h1 h2 => by
      rcases mem_setQ_snoc.1 h1 with hq1 | ⟨e1, et⟩
      · rcases mem_setQ_snoc.1 h2 with hq2 | ⟨_, et'⟩
        · exact hQ.disj j j' τ hq1 hq2
        · exact absurd (et' ▸ hq1) (hoff j)
      · rcases mem_setQ_snoc.1 h2 with hq2 | ⟨e2, _⟩
        · exact absurd (et ▸ hq2) (hoff j')
        · rw [e1, e2]
    tail := fun j a hl hns => by
      show g' "qtail" j = a
      rw [htail]
      by_cases hj : j = i0
      · subst hj
        have := hns k; simp only [upd_same] at this
        exact absurd hstale_t this
      · rw [setQ_ne Q _ hj] at hl
        exact hQ.tail j a hl (no_upd (P := fun c => stale c j) hns (hstale j))
    mirror := fun j x b y e hns => by
      show g' "qprev" b = x.getLast?.getD 0
      rw [hprevw]
      by_cases hj : j = i0
      · subst hj; rw [setQ_same] at e
        have hlast : b = t → x = Q j → s.g "qprev" b = x.getLast?.getD 0 := by
          intro eb ex; rw [eb, ex]; exact hprev_t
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
            have hb : b ∈ Q j := by rw [el]; simp
            exact hQ.mirror j x b zs el (no_upd (P := fun c => prevStale c b) hns
              (hprev b (hQ.ne_zero hb)))
      · rw [setQ_ne Q _ hj] at e
        have hb : b ∈ Q j := by rw [e]; simp
        exact hQ.mirror j x b y e (no_upd (P := fun c => prevStale c b) hns
          (hprev b (hQ.ne_zero hb)))
    memOf := fun q p τ hp hm hns => by
      show g' "qof" τ = q + 1 ∧ g' "qlv" τ = p
      rw [hof, hlv]
      rcases mem_setQ_snoc.1 hm with hm | ⟨_, e⟩
      · exact hQ.memOf q p τ hp hm (no_upd (P := fun c => linking c τ) hns (hlink τ))
      · subst e
        have := hns k; simp only [upd_same] at this
        exact absurd hlink_t this
    ofMem := fun τ h0 hns => by
      show g' "qlv" τ < NPRIO ∧
        τ ∈ setQ Q i0 (Q i0 ++ [t]) ((g' "qof" τ - 1) * NPRIO + g' "qlv" τ)
      rw [hof, hlv]
      have hm := hQ.ofMem τ (by rw [← hof]; exact h0)
        (no_upd (P := fun c => unlinked c τ) hns (hunl τ))
      exact ⟨hm.1, hsup _ τ hm.2⟩
    memS := fun i τ hm hni => by
      show g' "state" τ = RUNNABLE ∧ ∀ c, ¬ own (upd s.cpu k c' c) τ
      rw [hst]
      by_cases hne : τ = t
      · subst hne; exact hS_t hni
      · obtain ⟨hs, hno⟩ := hQ.memS i τ (hold i τ hm hne)
          (no_upd (P := fun c => insDone c τ) hni (hins τ))
        refine ⟨hs, fun c hc => ?_⟩
        by_cases hck : c = k
        · subst hck; simp only [upd_same] at hc; exact hno c (hown τ hne hc)
        · simp only [upd_ne _ _ _ _ hck] at hc; exact hno c hc
    runQ := fun τ hs => by
      show (∃ i, τ ∈ setQ Q i0 (Q i0 ++ [t]) i) ∨ (∃ c, popped (upd s.cpu k c' c) τ) ∨
        ∃ c, moving (upd s.cpu k c' c) τ
      by_cases hne : τ = t
      · subst hne; exact Or.inl ⟨i0, mem_setQ_snoc.2 (Or.inr ⟨rfl, rfl⟩)⟩
      · rcases hQ.runQ τ (by rw [← hst]; exact hs) with ⟨j, hm⟩ | hc | hc
        · exact Or.inl ⟨j, hsup j τ hm⟩
        · exact Or.inr (Or.inl (ex_upd (P := fun c => popped c τ) hc (hpop τ)))
        · exact Or.inr (Or.inr (ex_upd (P := fun c => moving c τ) hc (hmov τ hne)))
    ownNQ := fun c τ i ho hni hm => by
      by_cases hck : c = k
      · subst hck; simp only [upd_same] at ho hni
        by_cases hne : τ = t
        · subst hne; exact hni (hown_t ho)
        · exact hQ.ownNQ c τ i (hown τ hne ho) (fun hi => hni (hins τ hi)) (hold i τ hm hne)
      · simp only [upd_ne _ _ _ _ hck] at ho hni
        have hne : τ ≠ t := fun e => (hoth c hck).1 (e ▸ ho)
        exact hQ.ownNQ c τ i ho hni (hold i τ hm hne)
    movNQ := fun c τ i hmv hm => by
      by_cases hck : c = k
      · subst hck; simp only [upd_same] at hmv; exact hnm τ hmv
      · simp only [upd_ne _ _ _ _ hck] at hmv
        have hne : τ ≠ t := fun e => (hoth c hck).2 (e ▸ hmv)
        exact hQ.movNQ c τ i hmv (hold i τ hm hne)
    cpus := hcpus }

end Scheduler.RunQueue3
