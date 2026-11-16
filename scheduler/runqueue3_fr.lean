-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.runqueue3_lem

/-!
# scheduler/runqueue3_fr.lean

Frame lemmas for the steps of scheduler/runqueue3.lean's program that
write a list word or a state word. Where a thread is (`Loc`: on a
list of a queue whose lock the CPU holds, or off every list and moved
or owned by the CPU) and why two CPUs cannot have the same thread
there (`loc_unique`); and `CpuOK.congr`, which carries a CPU's
clauses across a change of globals and of the witness that leaves
alone its queue's heads, tails and lists and the words of the thread
it has.
-/

set_option warningAsError true

namespace Scheduler.RunQueue3
open Model

variable {n : Nat}

/-! ## Lists -/

/-- A thread stands at one place in a duplicate-free list. -/
theorem split_unique {L a a' c c' : List Nat} {b : Nat} (hnd : L.Nodup)
    (h1 : L = a ++ b :: c) (h2 : L = a' ++ b :: c') : a = a' ∧ c = c' := by
  subst h1
  induction a generalizing a' with
  | nil =>
    cases a' with
    | nil => simp at h2; exact ⟨rfl, h2⟩
    | cons x xs =>
      simp at h2; obtain ⟨e, h2⟩ := h2; subst e
      have : b ∈ c := by rw [h2]; simp
      exact absurd this (by simpa using (List.nodup_cons.1 hnd).1)
  | cons y ys ih =>
    cases a' with
    | nil =>
      simp at h2; obtain ⟨e, h2⟩ := h2; subst e
      have hn := (List.nodup_cons.1 hnd).1
      exact absurd (by simp) hn
    | cons x xs =>
      simp at h2; obtain ⟨e, h2⟩ := h2; subst e
      obtain ⟨e1, e2⟩ := ih (List.nodup_cons.1 hnd).2 h2
      exact ⟨by rw [e1], e2⟩

/-! ## Where a thread is -/

/-- CPU `c` has thread `τ`: inside a lock section, with `τ` on a list
of the queue locked, or off every list and moved or owned by `c`. -/
def Loc (s : Sys n) (Q : Nat → List Nat) (c : Fin n) (τ : Nat) : Prop :=
  inCrit (s.cpu c) ∧
  ((∃ p, p < NPRIO ∧ τ ∈ Q ((s.cpu c).l "q" * NPRIO + p)) ∨ moving (s.cpu c) τ ∨
   (own (s.cpu c) τ ∧ ¬ insDone (s.cpu c) τ))

/-- A thread is had by one CPU. -/
theorem loc_unique {s : Sys n} (h : Inv s) {Q : Nat → List Nat} (hQ : QOK s Q)
    {c c' : Fin n} {τ : Nat} (h1 : Loc s Q c τ) (h2 : Loc s Q c' τ) : c = c' := by
  obtain ⟨hc, h1⟩ := h1
  obtain ⟨hc', h2⟩ := h2
  rcases h1 with ⟨p, hp, hm⟩ | hm | ⟨ho, hni⟩ <;> rcases h2 with ⟨p', hp', hm'⟩ | hm' | ⟨ho', hni'⟩
  · exact h.lock.mutex c c' hc hc' (idx_inj hp hp' (hQ.disj _ _ τ hm hm')).1
  · exact absurd hm (hQ.movNQ c' τ _ hm')
  · exact absurd hm (hQ.ownNQ c' τ _ ho' hni')
  · exact absurd hm' (hQ.movNQ c τ _ hm)
  · exact h.movU c c' τ hm hm'
  · exact absurd ho' (h.movO c c' τ hm)
  · exact absurd hm' (hQ.ownNQ c τ _ ho hni)
  · exact absurd ho (h.movO c' c τ hm')
  · exact h.ownU c c' τ ho ho'

/-- CPU `c` is at a pc where `CpuOK` reads a word of its thread. -/
def claims (c : Cpu) : Prop :=
  (94 ≤ c.pc ∧ c.pc ≤ 108) ∨ (113 ≤ c.pc ∧ c.pc ≤ 137) ∨ (39 ≤ c.pc ∧ c.pc ≤ 43) ∨
  (152 ≤ c.pc ∧ c.pc ≤ 176)

theorem claims_inCrit {c : Cpu} (h : claims c) : inCrit c := by
  unfold claims at h; unfold inCrit; omega

/-- A CPU that reads a word of its thread has the thread. -/
theorem claims_loc {s : Sys n} (h : Inv s) {Q : Nat → List Nat} (hQ : QOK s Q) (c : Fin n)
    (hc : claims (s.cpu c)) : Loc s Q c ((s.cpu c).l "t") := by
  have hk := hQ.cpus c
  refine ⟨claims_inCrit hc, ?_⟩
  unfold claims at hc
  by_cases h1 : (94 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 108) ∨ (s.cpu c).pc = 113 ∨ (s.cpu c).pc = 114
  · -- before the removal: `qof` names the queue, so the thread is on it
    have hof := hk.ofRq (by omega)
    have hm := hQ.ofMem ((s.cpu c).l "t") (by omega)
      (h.not_unlinked hQ (by unfold inCrit; omega) hof (by unfold unlinked; omega))
    rw [hof] at hm
    exact Or.inl ⟨_, hm.1, hm.2⟩
  by_cases h2 : (115 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 118) ∨ (s.cpu c).pc = 120
  · have hi := hk.iRm (by omega)
    have hm := hk.inRm h2
    rw [hi.1] at hm
    exact Or.inl ⟨_, hi.2, hm⟩
  by_cases h3 : (s.cpu c).pc = 119 ∨ (121 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 130) ∨
      (132 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 134)
  · exact Or.inr (Or.inl ⟨rfl, h3⟩)
  by_cases h4 : (s.cpu c).pc = 131 ∨ (135 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 137)
  · have hm := mem_of_getLast? (hk.last (by omega))
    rw [hk.iIns (by omega)] at hm
    exact Or.inl ⟨_, hk.pRq (by omega), hm⟩
  by_cases h5 : (s.cpu c).pc = 170 ∨ (174 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 176)
  · have hm := mem_of_getLast? (hk.last (by omega))
    rw [hk.iIns (by omega)] at hm
    exact Or.inl ⟨_, hk.pIns (by omega), hm⟩
  by_cases h6 : (s.cpu c).pc = 39
  · obtain ⟨⟨ht, _, hl, hi, hh, _⟩, _⟩ := hk.s32 h6
    have hm := (hQ.chain ((s.cpu c).l "i")).head_mem (by rw [hh]; exact ht)
    rw [hh, hi] at hm
    exact Or.inl ⟨_, hl, hm⟩
  by_cases h7 : 40 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 43
  · refine Or.inr (Or.inr ⟨Or.inr (Or.inl ⟨rfl, hk.tPop (by omega), by omega⟩), ?_⟩)
    unfold insDone; omega
  · refine Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩))), ?_⟩)
    unfold insDone; omega

/-- Another CPU that reads a word of its thread reads another
thread's. -/
theorem claims_ne {s : Sys n} (h : Inv s) {Q : Nat → List Nat} (hQ : QOK s Q) {k c : Fin n}
    {τ : Nat} (hk : Loc s Q k τ) (hck : c ≠ k) (hc : claims (s.cpu c)) :
    (s.cpu c).l "t" ≠ τ :=
  fun e => hck (loc_unique h hQ (e ▸ claims_loc h hQ c hc) hk)

/-- A thread stands on one list, at one place. -/
theorem QOK.split_eq {s : Sys n} {Q : Nat → List Nat} (h : QOK s Q) {i j x : Nat}
    {l1 l2 a c : List Nat} (h1 : Q i = l1 ++ x :: l2) (h2 : Q j = a ++ x :: c) :
    i = j ∧ l1 = a ∧ l2 = c := by
  have e : i = j := h.disj i j x (by rw [h1]; simp) (by rw [h2]; simp)
  subst e
  exact ⟨rfl, split_unique (h.nodup i) h1 h2⟩

/-! ## One CPU's clauses across a change of globals -/

theorem emptyBelow_congr {g g' : Store} {q m : Nat} (hm : m ≤ NPRIO)
    (hh : ∀ p', p' < NPRIO → g' "qhead" (q * NPRIO + p') = g "qhead" (q * NPRIO + p')) :
    emptyBelow g' q m ↔ emptyBelow g q m := by
  unfold emptyBelow
  constructor <;> intro h p' hp' <;> have := h p' hp'
  · rwa [hh p' (by omega)] at this
  · rwa [hh p' (by omega)]

/-- `CpuOK` survives a change of globals and of the witness that
leaves alone, if the CPU is inside a lock section, its queue's heads,
tails and lists, and, where a clause reads them, the words of its
thread. -/
theorem CpuOK.congr {g g' : Store} {Q Q' : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c)
    (hhead : inCrit c → ∀ p', p' < NPRIO →
       g' "qhead" (c.l "q" * NPRIO + p') = g "qhead" (c.l "q" * NPRIO + p'))
    (htail : inCrit c → ∀ p', p' < NPRIO →
       g' "qtail" (c.l "q" * NPRIO + p') = g "qtail" (c.l "q" * NPRIO + p'))
    (hQ : inCrit c → ∀ p', p' < NPRIO → Q' (c.l "q" * NPRIO + p') = Q (c.l "q" * NPRIO + p'))
    (hw : claims c → g' "qof" (c.l "t") = g "qof" (c.l "t") ∧
       g' "qlv" (c.l "t") = g "qlv" (c.l "t") ∧ g' "qprev" (c.l "t") = g "qprev" (c.l "t") ∧
       g' "qnext" (c.l "t") = g "qnext" (c.l "t"))
    (h20 : c.pc = 88 → c.l "on" = c.l "q" + 1 → g' "qof" (c.l "t") = g "qof" (c.l "t")) :
    CpuOK g' Q' c := by
  have hf : inCrit c → (found g' c ↔ found g c) := by
    intro hr; unfold found
    have hh := hhead hr
    constructor <;> rintro ⟨a1, a2, a3, a4, a5, a6⟩ <;> refine ⟨a1, a2, a3, a4, ?_, ?_⟩
    · rw [a4] at a5 ⊢; rw [← hh _ a3]; exact a5
    · exact (emptyBelow_congr (by omega) hh).1 a6
    · rw [a4] at a5 ⊢; rw [hh _ a3]; exact a5
    · exact (emptyBelow_congr (by omega) hh).2 a6
  have hnf : inCrit c → (notFound g' c ↔ notFound g c) := by
    intro hr; unfold notFound
    have hh := hhead hr
    constructor <;> rintro ⟨a1, a2, a3⟩ <;> refine ⟨a1, a2, ?_⟩
    · exact (emptyBelow_congr a2 hh).1 a3
    · exact (emptyBelow_congr a2 hh).2 a3
  -- the index, at the pcs that read a head, a tail or a list through it
  have hi : inCrit c → ∀ lev, lev < NPRIO → c.l "i" = c.l "q" * NPRIO + lev →
      g' "qhead" (c.l "i") = g "qhead" (c.l "i") ∧ g' "qtail" (c.l "i") = g "qtail" (c.l "i") ∧
      Q' (c.l "i") = Q (c.l "i") := by
    intro hr lev hl e; rw [e]; exact ⟨hhead hr _ hl, htail hr _ hl, hQ hr _ hl⟩
  have hiRm : (115 ≤ c.pc ∧ c.pc ≤ 124) → _ := fun hp =>
    hi (by unfold inCrit; omega) _ (h.iRm hp).2 (h.iRm hp).1
  have hiRq : (126 ≤ c.pc ∧ c.pc ≤ 137) → _ := fun hp =>
    hi (by unfold inCrit; omega) _ (h.pRq (by omega)) (h.iIns (by omega))
  have hiEn : (165 ≤ c.pc ∧ c.pc ≤ 176) → _ := fun hp =>
    hi (by unfold inCrit; omega) _ (h.pIns (by omega)) (h.iIns (by omega))
  have hiPop : (c.pc = 40 ∨ c.pc = 41) → _ := fun hp =>
    hi (by unfold inCrit; omega) _ (h.iPop hp).2 (h.iPop hp).1
  have hW : (94 ≤ c.pc ∧ c.pc ≤ 108) ∨ (113 ≤ c.pc ∧ c.pc ≤ 137) ∨ (39 ≤ c.pc ∧ c.pc ≤ 43) ∨
      (152 ≤ c.pc ∧ c.pc ≤ 176) → _ := fun hp => hw hp
  exact {
    dead := h.dead, t4 := h.t4, t5 := h.t5, pRq := h.pRq, t142 := h.t142, tEnq := h.tEnq,
    tRun := h.tRun, mode141 := h.mode141, iRm := h.iRm, pv118 := h.pv118, pv120 := h.pv120,
    nx122 := h.nx122, nx124 := h.nx124, p27 := h.p27, s25 := h.s25, nx41 := h.nx41,
    iPop := h.iPop, tPop := h.tPop, old47 := h.old47, pIns := h.pIns, iIns := h.iIns
    t63 := h.t63, mode3 := h.mode3, m17 := h.m17, m6 := h.m6, m55 := h.m55, m59 := h.m59,
    m64 := h.m64, selfM := h.selfM, self1 := h.self1, self0 := h.self0, selfB := h.selfB,
    bp13 := h.bp13, plB := h.plB, bsB := h.bsB, sqB := h.sqB
    ofEnq := fun hp => by rw [(hW (by omega)).1]; exact h.ofEnq hp
    on88 := fun hp => by rw [h20 hp.1 hp.2]; exact h.on88 hp
    ofRq := fun hp => by rw [(hW (by omega)).1]; exact h.ofRq hp
    lv107 := fun hp => by rw [(hW (by omega)).2.1]; exact h.lv107 hp
    same := fun hp => by rw [(hW (by omega)).2.1]; exact h.same hp
    inRm := fun hp => by rw [(hiRm (by omega)).2.2]; exact h.inRm hp
    pvRm := fun hp => by rw [(hW (by omega)).2.2.1]; exact h.pvRm hp
    nxRm := fun hp => by rw [(hW (by omega)).2.2.2]; exact h.nxRm hp
    gap := fun hp => by rw [(hiRm (by omega)).2.2]; exact h.gap hp
    s21 := fun hp => by
      have hr : inCrit c := by unfold inCrit; omega
      rcases h.s21 hp with a | a
      · exact Or.inl ((hnf hr).2 a)
      · exact Or.inr ((hf hr).2 a)
    s22 := fun hp => ⟨(hnf (by unfold inCrit; omega)).2 (h.s22 hp).1, (h.s22 hp).2⟩
    s23 := fun hp => ⟨(hnf (by unfold inCrit; omega)).2 (h.s23 hp).1, (h.s23 hp).2⟩
    s24 := fun hp => by
      have hr : inCrit c := by unfold inCrit; omega
      obtain ⟨a1, a2, a3, a4⟩ := h.s24 hp
      refine ⟨a1, a2, ?_, (emptyBelow_congr (by omega) (hhead hr)).2 a4⟩
      rw [(hi hr _ a1 a2).1]; exact a3
    s26 := fun hp => by
      have hr : inCrit c := by unfold inCrit; omega
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.s26 hp
      refine ⟨a1, a2, a3, a4, ?_, (emptyBelow_congr (by omega) (hhead hr)).2 a6⟩
      rw [(hi hr _ (by omega) a4).1]; exact a5
    s27 := fun hp => (hf (by unfold inCrit; omega)).2 (h.s27 hp)
    s28 := fun hp => by
      have hr : inCrit c := by unfold inCrit; omega
      obtain ⟨a1, a2, a3⟩ := h.s28 hp
      exact ⟨a1, a2, (emptyBelow_congr (by omega) (hhead hr)).2 a3⟩
    s30 := fun hp => by
      rcases h.s30 hp with a | a
      · exact Or.inl a
      · exact Or.inr ((hf (by unfold inCrit; omega)).2 a)
    s31 := fun hp => (hf (by unfold inCrit; omega)).2 (h.s31 hp)
    s32 := fun hp => ⟨(hf (by unfold inCrit; omega)).2 (h.s32 hp).1, by
      rw [(hW (by omega)).2.2.2]; exact (h.s32 hp).2⟩
    nx40 := fun hp => by rw [(hiPop hp).1]; exact h.nx40 hp
    ofPop := fun hp => by rw [(hW (by omega)).1]; exact h.ofPop hp
    next0 := fun hp => by rw [(hW (by omega)).2.2.2]; exact h.next0 hp
    hh := fun hp => by
      rcases hp with hp | hp
      · rw [(hiEn (by omega)).1]; exact h.hh (Or.inl hp)
      · rw [(hiRq (by omega)).1]; exact h.hh (Or.inr hp)
    head0 := fun hp => by
      rcases (by omega : (165 ≤ c.pc ∧ c.pc ≤ 176) ∨ (126 ≤ c.pc ∧ c.pc ≤ 137)) with a | a
      · rw [(hiEn a).1]; exact h.head0 hp
      · rw [(hiRq a).1]; exact h.head0 hp
    prev0 := fun hp => by rw [(hW (by omega)).2.2.1]; exact h.prev0 hp
    headNe := fun hp => by
      rcases (by omega : (165 ≤ c.pc ∧ c.pc ≤ 176) ∨ (126 ≤ c.pc ∧ c.pc ≤ 137)) with a | a
      · rw [(hiEn a).1]; exact h.headNe hp
      · rw [(hiRq a).1]; exact h.headNe hp
    tl := fun hp => by
      rcases (by omega : (165 ≤ c.pc ∧ c.pc ≤ 176) ∨ (126 ≤ c.pc ∧ c.pc ≤ 137)) with a | a
      · rw [(hiEn a).2.1]; exact h.tl hp
      · rw [(hiRq a).2.1]; exact h.tl hp
    prevTl := fun hp => by rw [(hW (by omega)).2.2.1]; exact h.prevTl hp
    last := fun hp => by
      rcases (by omega : (165 ≤ c.pc ∧ c.pc ≤ 176) ∨ (126 ≤ c.pc ∧ c.pc ≤ 137)) with a | a
      · rw [(hiEn a).2.2]; exact h.last hp
      · rw [(hiRq a).2.2]; exact h.last hp
    lvIns := fun hp => by rw [(hW (by omega)).2.1]; exact h.lvIns hp }

/-- Another CPU's clauses survive a step of the holder of a queue's
lock that writes that queue's heads, tails and lists, words of
threads the holder has, and `qof` of a thread that named the
holder's queue or none. -/
theorem CpuOK.other {s : Sys n} (h : Inv s) {Q Q' : Nat → List Nat} (hQ : QOK s Q)
    {g' : Store} {k c : Fin n} (hck : c ≠ k) (hkc : inCrit (s.cpu k))
    (hhead : ∀ i, (∀ p', p' < NPRIO → i ≠ (s.cpu k).l "q" * NPRIO + p') →
       g' "qhead" i = s.g "qhead" i)
    (htail : ∀ i, (∀ p', p' < NPRIO → i ≠ (s.cpu k).l "q" * NPRIO + p') →
       g' "qtail" i = s.g "qtail" i)
    (hQ' : ∀ i, (∀ p', p' < NPRIO → i ≠ (s.cpu k).l "q" * NPRIO + p') → Q' i = Q i)
    (hw : ∀ τ, (g' "qof" τ = s.g "qof" τ ∧ g' "qlv" τ = s.g "qlv" τ ∧
       g' "qprev" τ = s.g "qprev" τ ∧ g' "qnext" τ = s.g "qnext" τ) ∨ Loc s Q k τ)
    (hof : ∀ τ, g' "qof" τ = s.g "qof" τ ∨ s.g "qof" τ = (s.cpu k).l "q" + 1 ∨
       s.g "qof" τ = 0) :
    CpuOK g' Q' (s.cpu c) := by
  have hoq : inCrit (s.cpu c) → ∀ p', p' < NPRIO → ∀ p'', p'' < NPRIO →
      (s.cpu c).l "q" * NPRIO + p' ≠ (s.cpu k).l "q" * NPRIO + p'' :=
    fun hc p' hp' p'' hp'' e => hck (h.lock.mutex c k hc hkc (idx_inj hp' hp'' e).1)
  refine (hQ.cpus c).congr (fun hc p' hp' => hhead _ (hoq hc p' hp'))
    (fun hc p' hp' => htail _ (hoq hc p' hp')) (fun hc p' hp' => hQ' _ (hoq hc p' hp'))
    (fun hc => ?_) (fun hp hon => ?_)
  · rcases hw ((s.cpu c).l "t") with e | hloc
    · exact e
    · exact absurd rfl (claims_ne h hQ hloc hck hc)
  · have h20 := (hQ.cpus c).on88 ⟨hp, hon⟩
    rcases hof ((s.cpu c).l "t") with e | e | e
    · exact e
    · exact absurd (h.lock.mutex c k (by unfold inCrit; omega) hkc (by omega)) hck
    · omega

/-! ## Assembling the invariant -/

theorem RoleOK.st_congr {g g' : Store} {c : Cpu} (h : RoleOK g c)
    (hs : ∀ τ, g' "state" τ = g "state" τ) : RoleOK g' c := by
  simp only [RoleOK, hs] at h ⊢; exact h

/-- The invariant after a step of CPU `k` that leaves the lock words,
the state words and `k`'s ownership as they were. -/
theorem Inv.store {s : Sys n} (k : Fin n) (c' : Cpu) (g' : Store) (h : Inv s)
    (hg : ∀ q, g' "lk_owner" q = s.g "lk_owner" q ∧ g' "lk_next" q = s.g "lk_next" q)
    (hst : ∀ τ, g' "state" τ = s.g "state" τ)
    (hpr : ∀ τ, g' "prio" τ = s.g "prio" τ)
    (hid : c'.id = (s.cpu k).id)
    (hown : ∀ τ, own c' τ ↔ own (s.cpu k) τ)
    (hmov : ∀ τ, moving c' τ ↔ moving (s.cpu k) τ)
    (hlk : LockCpu (s.g "lk_owner" (c'.l "q")) (s.g "lk_next" (c'.l "q")) c')
    (hhold : holding c' →
      holding (s.cpu k) ∧ c'.l "tk" = (s.cpu k).l "tk" ∧ c'.l "q" = (s.cpu k).l "q")
    (hrole : RoleOK s.g c')
    (hQ : ∃ Q', QOK { s with g := g', cpu := upd s.cpu k c' } Q') :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  refine ⟨ids_upd k c' h.ids hid, LockInv.local k c' g' h.lock hg hlk hhold,
          all_upd (s := { s with g := g' }) (P := fun c => RoleOK g' c)
            (fun c => (h.roles c).st_congr hst) (hrole.st_congr hst),
          fun τ hs => ?_, fun c c'' τ h1 h2 => ?_, fun c c'' τ h1 h2 => ?_,
          movU_upd k c' h.movU hmov, fun τ => by show g' "prio" τ < NPRIO; rw [hpr]; exact h.prio τ, hQ⟩
  · exact ex_upd (P := fun c => own c τ) (h.actO τ (by rw [← hst]; exact hs)) (hown τ).2
  · by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact hck.trans hck'.symm
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at h1 h2
      exact h.ownU _ _ τ ((hown τ).1 h1) h2
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at h1 h2
      exact h.ownU _ _ τ h1 ((hown τ).1 h2)
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at h1 h2; exact h.ownU _ _ τ h1 h2
  · by_cases hck : c = k <;> by_cases hck' : c'' = k
    · subst hck; subst hck'; simp only [upd_same] at h1 h2; exact moving_not_own h1 h2
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at h1 h2
      exact h.movO _ _ τ ((hmov τ).1 h1) h2
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at h1 h2
      exact h.movO _ _ τ h1 ((hown τ).1 h2)
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at h1 h2; exact h.movO _ _ τ h1 h2

/-! ## The list facts, clause by clause

Each lemma carries one clause of `QOK` across a step of CPU `k` that
leaves the witness and the words the clause reads as they were. A
step that writes a word proves the clauses that read it and takes
the others from here. -/

section clauses
variable {s : Sys n} {Q : Nat → List Nat} (h : QOK s Q) (k : Fin n) (c' : Cpu) (g' : Store)
include h

theorem QOK.chain_fr (hh : ∀ i, g' "qhead" i = s.g "qhead" i)
    (hn : ∀ i a, a ∈ Q i → g' "qnext" a = s.g "qnext" a) (i : Nat) :
    Chain (Nxt { s with g := g', cpu := upd s.cpu k c' }) (g' "qhead" i) (Q i) := by
  rw [hh]
  exact (h.chain i).congr_on fun a ha b => by
    show s.g "qnext" a = b ↔ g' "qnext" a = b
    rw [hn i a ha]

theorem QOK.tail_fr (ht : ∀ i, g' "qtail" i = s.g "qtail" i)
    (hstale : ∀ i, stale (s.cpu k) i → stale c' i) (i a : Nat)
    (hl : (Q i).getLast? = some a) (hns : ∀ c, ¬ stale (upd s.cpu k c' c) i) :
    g' "qtail" i = a := by
  rw [ht]; exact h.tail i a hl (no_upd (P := fun c => stale c i) hns (hstale i))

theorem QOK.mirror_fr (hp : ∀ i b, b ∈ Q i → g' "qprev" b = s.g "qprev" b)
    (hprev : ∀ b, b ≠ 0 → prevStale (s.cpu k) b → prevStale c' b) (i : Nat) (l1 : List Nat)
    (b : Nat) (l2 : List Nat) (e : Q i = l1 ++ b :: l2)
    (hns : ∀ c, ¬ prevStale (upd s.cpu k c' c) b) : g' "qprev" b = l1.getLast?.getD 0 := by
  have hb : b ∈ Q i := by rw [e]; simp
  rw [hp i b hb]
  exact h.mirror i l1 b l2 e (no_upd (P := fun c => prevStale c b) hns (hprev b (h.ne_zero hb)))

/-- The mirror after a store of `v` to `qprev[x]`: `v` is what stands
before `x`, and no other thread's excuse is lost. -/
theorem QOK.mirror_set (x v : Nat)
    (hprev : ∀ b, b ≠ x → b ≠ 0 → prevStale (s.cpu k) b → prevStale c' b)
    (hnew : ∀ i l1 l2, Q i = l1 ++ x :: l2 → v = l1.getLast?.getD 0) (i : Nat) (l1 : List Nat)
    (b : Nat) (l2 : List Nat) (e : Q i = l1 ++ b :: l2)
    (hns : ∀ c, ¬ prevStale (upd s.cpu k c' c) b) :
    (s.g.set "qprev" x v) "qprev" b = l1.getLast?.getD 0 := by
  by_cases hb : b = x
  · subst hb; simp [Store.set_def]; exact hnew i l1 l2 e
  · simp [Store.set_def, hb]
    exact h.mirror i l1 b l2 e (no_upd (P := fun c => prevStale c b) hns
      (hprev b hb (h.ne_zero (i := i) (by rw [e]; simp))))

/-- The tails after a store of `v` to `qtail[i0]`. -/
theorem QOK.tail_set (i0 v : Nat) (hstale : ∀ i, i ≠ i0 → stale (s.cpu k) i → stale c' i)
    (hnew : ∀ a, (Q i0).getLast? = some a → v = a) (i a : Nat)
    (hl : (Q i).getLast? = some a) (hns : ∀ c, ¬ stale (upd s.cpu k c' c) i) :
    (s.g.set "qtail" i0 v) "qtail" i = a := by
  by_cases hi : i = i0
  · subst hi; simp [Store.set_def]; exact hnew a hl
  · simp [Store.set_def, hi]
    exact h.tail i a hl (no_upd (P := fun c => stale c i) hns (hstale i hi))

theorem QOK.memOf_fr
    (hov : ∀ i τ, τ ∈ Q i → ¬ linking c' τ →
      (g' "qof" τ = s.g "qof" τ ∧ g' "qlv" τ = s.g "qlv" τ) ∧ ¬ linking (s.cpu k) τ)
    (q p τ : Nat) (hp : p < NPRIO)
    (hm : τ ∈ Q (q * NPRIO + p)) (hns : ∀ c, ¬ linking (upd s.cpu k c' c) τ) :
    g' "qof" τ = q + 1 ∧ g' "qlv" τ = p := by
  have hnk : ¬ linking c' τ := by have := hns k; simpa only [upd_same] using this
  obtain ⟨⟨e1, e2⟩, hno⟩ := hov _ τ hm hnk
  rw [e1, e2]
  exact h.memOf q p τ hp hm (no_upd (P := fun c => linking c τ) hns (fun hl => absurd hl hno))

theorem QOK.ofMem_fr
    (hov : ∀ τ, g' "qof" τ ≠ 0 →
      (g' "qof" τ = s.g "qof" τ ∧ g' "qlv" τ = s.g "qlv" τ) ∧
      (unlinked (s.cpu k) τ → unlinked c' τ))
    (τ : Nat) (h0 : g' "qof" τ ≠ 0)
    (hns : ∀ c, ¬ unlinked (upd s.cpu k c' c) τ) :
    g' "qlv" τ < NPRIO ∧ τ ∈ Q ((g' "qof" τ - 1) * NPRIO + g' "qlv" τ) := by
  obtain ⟨⟨e1, e2⟩, hu⟩ := hov τ h0
  rw [e1, e2]
  exact h.ofMem τ (by rw [← e1]; exact h0) (no_upd (P := fun c => unlinked c τ) hns hu)

theorem QOK.memS_fr (hst : ∀ τ, g' "state" τ = s.g "state" τ)
    (hown : ∀ τ, own c' τ → own (s.cpu k) τ)
    (hins : ∀ τ, insDone (s.cpu k) τ → insDone c' τ) (i τ : Nat) (hm : τ ∈ Q i)
    (hni : ∀ c, ¬ insDone (upd s.cpu k c' c) τ) :
    g' "state" τ = RUNNABLE ∧ ∀ c, ¬ own (upd s.cpu k c' c) τ := by
  obtain ⟨hs, hno⟩ := h.memS i τ hm (no_upd (P := fun c => insDone c τ) hni (hins τ))
  rw [hst]
  exact ⟨hs, fun c hc => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc; exact hno c (hown τ hc)
    · simp only [upd_ne _ _ _ _ hck] at hc; exact hno c hc⟩

theorem QOK.runQ_fr (hst : ∀ τ, g' "state" τ = s.g "state" τ)
    (hpop : ∀ τ, popped (s.cpu k) τ → popped c' τ)
    (hmov : ∀ τ, moving (s.cpu k) τ → moving c' τ) (τ : Nat) (hs : g' "state" τ = RUNNABLE) :
    (∃ i, τ ∈ Q i) ∨ (∃ c, popped (upd s.cpu k c' c) τ) ∨ ∃ c, moving (upd s.cpu k c' c) τ := by
  rcases h.runQ τ (by rw [← hst]; exact hs) with hm | hc | hc
  · exact Or.inl hm
  · exact Or.inr (Or.inl (ex_upd (P := fun c => popped c τ) hc (hpop τ)))
  · exact Or.inr (Or.inr (ex_upd (P := fun c => moving c τ) hc (hmov τ)))

theorem QOK.ownNQ_fr (hown : ∀ τ, own c' τ → own (s.cpu k) τ)
    (hins : ∀ τ, insDone (s.cpu k) τ → insDone c' τ) (c : Fin n) (τ i : Nat)
    (ho : own (upd s.cpu k c' c) τ) (hni : ¬ insDone (upd s.cpu k c' c) τ) : τ ∉ Q i := by
  by_cases hck : c = k
  · subst hck; simp only [upd_same] at ho hni
    exact h.ownNQ c τ i (hown τ ho) (fun hi => hni (hins τ hi))
  · simp only [upd_ne _ _ _ _ hck] at ho hni; exact h.ownNQ c τ i ho hni

theorem QOK.movNQ_fr (hmov : ∀ τ, moving c' τ → moving (s.cpu k) τ) (c : Fin n) (τ i : Nat)
    (hm : moving (upd s.cpu k c' c) τ) : τ ∉ Q i := by
  by_cases hck : c = k
  · subst hck; simp only [upd_same] at hm; exact h.movNQ c τ i (hmov τ hm)
  · simp only [upd_ne _ _ _ _ hck] at hm; exact h.movNQ c τ i hm

end clauses

/-! ## Tactics for a store step -/

/-- An obligation about CPU `k`'s roles before and after a step, by
evaluation at the pc. -/
macro "roles" hp:ident : tactic =>
  `(tactic| (
      intro x
      (simp [own, arr, popped, run, pre, enq, moving, insDone, stale, prevStale, linking,
             unlinked, BLOCKED, $hp:ident, upd_apply]) <;>
        first | omega | (simp_all; done)))

/-- The lock obligations of a step that keeps `k`'s ticket. -/
macro "lock_keep" k:ident h:ident hp:ident : tactic =>
  `(tactic| (
      have hl := ($h).lock.2.1 $k
      (simp [LockCpu, holding, freshSv, inCrit, $hp:ident, upd_apply] at hl ⊢) <;> omega))

/-- `RoleOK` at the new pc from the old. -/
macro "role_keep" k:ident h:ident hp:ident : tactic =>
  `(tactic| (
      have hr := ($h).roles $k
      (simp [RoleOK, arr, popped, run, pre, enq, moving, BLOCKED, $hp:ident,
             upd_apply] at hr ⊢) <;>
        first | exact hr | (simp_all; done)))

/-- `k`'s clauses at the new pc, evaluated, against the old pc's. -/
macro "cpu_eval" hp:ident hk:ident : tactic =>
  `(tactic| (
      simp [cpuOK_iff, found, notFound, NPRIO, NTHREADS, $hp:ident, upd_apply,
            Store.set_def] at $hk:ident ⊢))

end Scheduler.RunQueue3
