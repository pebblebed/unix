-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.turnstile2_w5

/-!
# concurrency/turnstile2_w5u.lean

The step theorem of concurrency/turnstile2_inv.lean's invariant,
continued (PLAN.md, B2's T.5): the wake's unlink at a head, pc 63
(`head[iQ] := n`), and its tail store, pc 67 (`tail[iQ] := pv`, the
level left empty).

The witness changes at 63: `wpop W i` is `W` with the first thread of
list `i` taken off. The thread taken, `t`, was the head of level `q`
of the lock's turnstile (`found`), so the new list is the old one's
tail and its chain starts at `t`'s link `n` (`nNext`). `t` leaves the
lock's sleepers and enters the waker's hand (`popping`, `transit`,
`unlinked`), so it stays the one carrier if it was; the count is now
one above the lists (`cntHigh`), the new head's back link and, for a
level left empty, the tail are behind (`prevStale`, `tailStale`) until
69 and 67. A CPU in another chain section reads another turnstile's
lists, and one handing a turnstile back (74 to 77) has all its levels
empty, which this one is not (`CpuOK.afterPop`).

* `step_63` is proved.
* `step_67` is proved: the branch at 66 comes to 67 only with `n` 0
  (`n67` of `CpuOK`, PLAN.md, B2's T.5b), so the level is empty and
  the store of 0 keeps `tail`.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace Concurrency.Turnstile2
open Model

variable {n : Nat} {s : Sys n}

/-! ## The witness after an unlink at a head -/

/-- `W` with the first thread of list `i` taken off. -/
def wpop (W : Nat → List Nat) (i : Nat) : Nat → List Nat :=
  fun j => if j = i then (W i).tail else W j

theorem wpop_self (W : Nat → List Nat) (i : Nat) : wpop W i i = (W i).tail := by
  simp [wpop]

theorem wpop_ne {W : Nat → List Nat} {i j : Nat} (h : j ≠ i) : wpop W i j = W j := by
  simp [wpop, h]

theorem mem_wpop {W : Nat → List Nat} {i t : Nat} {R : List Nat} (hW : W i = t :: R)
    (hnd : t ∉ R) {j τ : Nat} : τ ∈ wpop W i j ↔ τ ∈ W j ∧ ¬ (j = i ∧ τ = t) := by
  unfold wpop
  by_cases e : j = i
  · subst e; rw [hW]
    simp only [↓reduceIte, List.tail_cons, List.mem_cons, true_and]
    constructor
    · intro hm; exact ⟨Or.inr hm, fun e' => hnd (e' ▸ hm)⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact h1
  · simp [e]

theorem wpop_sub {W : Nat → List Nat} {i j τ : Nat} (h : τ ∈ wpop W i j) : τ ∈ W j := by
  unfold wpop at h
  by_cases e : j = i
  · subst e; simp only [↓reduceIte] at h; exact List.mem_of_mem_tail h
  · simp only [e, ↓reduceIte] at h; exact h

theorem total_wpop (W : Nat → List Nat) {u p : Nat} (v : Nat) (hp : p < NPRIO) {t : Nat}
    {R : List Nat} (hW : W (u * NPRIO + p) = t :: R) :
    total (wpop W (u * NPRIO + p)) v + (if v = u then 1 else 0) = total W v := by
  have key : ∀ j, j < NPRIO → (wpop W (u * NPRIO + p) (v * NPRIO + j)).length +
      (if v = u ∧ j = p then 1 else 0) = (W (v * NPRIO + j)).length := by
    intro j hj
    unfold wpop
    by_cases e : v = u ∧ j = p
    · obtain ⟨rfl, rfl⟩ := e; simp [hW]
    · have : v * NPRIO + j ≠ u * NPRIO + p := fun e' => e (idx_eq hj hp e')
      simp [this, e]
  have h0 := key 0 (by decide); have h1 := key 1 (by decide)
  have h2 := key 2 (by decide); have h3 := key 3 (by decide)
  simp only [Nat.add_zero] at h0
  rw [total_four, total_four, ← h0, ← h1, ← h2, ← h3]
  by_cases e : v = u
  · subst e
    have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by simp only [NPRIO] at hp; omega
    rcases this with rfl | rfl | rfl | rfl <;> simp <;> omega
  · simp [e]

theorem total_wpopQ (W : Nat → List Nat) {c : Cpu} (hq : c.l "q" < NPRIO) {t : Nat}
    {R : List Nat} (hW : W (iQ c) = t :: R) :
    total (wpop W (iQ c)) (c.l "ts") + 1 = total W (c.l "ts") := by
  have := total_wpop W (c.l "ts") (u := c.l "ts") hq hW
  simp only [↓reduceIte] at this
  exact this

theorem total_wpopN (W : Nat → List Nat) {c : Cpu} (hq : c.l "q" < NPRIO) {t : Nat}
    {R : List Nat} (hW : W (iQ c) = t :: R) {v : Nat} (hv : v ≠ c.l "ts") :
    total (wpop W (iQ c)) v = total W v := by
  have := total_wpop W v (u := c.l "ts") hq hW
  simp only [hv, ↓reduceIte, Nat.add_zero] at this
  exact this

/-! ## The lists after the unlink at a head -/

section pop

variable {W : Nat → List Nat}

set_option hygiene false in
/-- A role the waker plays neither at 63 nor at 64 is the same of every
CPU. -/
macro "p_role " fs:Lean.Parser.Tactic.simpLemma,* : tactic =>
  `(tactic| (intro c x
             by_cases hck : c = k
             · rw [hck]; simp only [$fs,*, hk2, hk1, hp]
               constructor <;> intro hh <;> omega
             · rw [hcpu c hck]))

set_option maxHeartbeats 4000000 in
/-- `ListsOK` after the unlink at a head, with the thread taken off its
level. -/
theorem ListsOK.popHead (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c))
    (k : Fin n) (hp : (s.cpu k).pc = 63) (s' : Sys n)
    (hg : ∀ w i, w ≠ "head" → s'.g w i = s.g w i)
    (hhd : ∀ i, i ≠ iQ (s.cpu k) → s'.g "head" i = s.g "head" i)
    (hhI : s'.g "head" (iQ (s.cpu k)) = (s.cpu k).l "n")
    (hcpu : ∀ c, c ≠ k → s'.cpu c = s.cpu c)
    (hk1 : (s'.cpu k).pc = 64) (hk2 : (s'.cpu k).l = (s.cpu k).l) :
    ListsOK s' (wpop W (iQ (s.cpu k))) := by
  have en : ∀ i, s'.g "tnext" i = s.g "tnext" i := fun i => hg _ i (by decide)
  have et : ∀ i, s'.g "tail" i = s.g "tail" i := fun i => hg _ i (by decide)
  have ep : ∀ i, s'.g "tprev" i = s.g "tprev" i := fun i => hg _ i (by decide)
  have eq : ∀ i, s'.g "tpri" i = s.g "tpri" i := fun i => hg _ i (by decide)
  have eo : ∀ i, s'.g "on" i = s.g "on" i := fun i => hg _ i (by decide)
  have el : ∀ i, s'.g "lts" i = s.g "lts" i := fun i => hg _ i (by decide)
  have ec : ∀ i, s'.g "cnt" i = s.g "cnt" i := fun i => hg _ i (by decide)
  have eso : ∀ i, s'.g "sobj" i = s.g "sobj" i := fun i => hg _ i (by decide)
  have es : ∀ i, s'.g "ts" i = s.g "ts" i := fun i => hg _ i (by decide)
  have est : ∀ i, s'.g "state" i = s.g "state" i := fun i => hg _ i (by decide)
  have hk : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hts, hts0⟩ := (hC k).tsActive (by omega)
  obtain ⟨ht0, hq, hhdq⟩ := (hC k).found (by omega)
  have hnx := (hC k).nNext (by omega)
  have hI : iQ (s.cpu k) = (s.cpu k).l "ts" * NPRIO + (s.cpu k).l "q" := rfl
  -- the level is `t` then the chain from its link
  obtain ⟨R, hW, hchR⟩ : ∃ R, W (iQ (s.cpu k)) = (s.cpu k).l "t" :: R ∧
      Chain (Nxt s.g) ((s.cpu k).l "n") R := by
    have := hL.chain (iQ (s.cpu k)); rw [hhdq] at this
    obtain ⟨h', L', e, hr, hc'⟩ := this.uncons ht0
    unfold Nxt at hr; rw [hnx] at hr; subst hr
    exact ⟨L', e, hc'⟩
  have hnd := hL.nodup (iQ (s.cpu k))
  rw [hW, List.nodup_cons] at hnd
  obtain ⟨htR, hndR⟩ := hnd
  have htm : (s.cpu k).l "t" ∈ W (iQ (s.cpu k)) := by rw [hW]; exact List.mem_cons_self
  have hmem' := fun {j τ : Nat} => mem_wpop (j := j) (τ := τ) hW htR
  have htW : ∀ i, (s.cpu k).l "t" ∈ W i → i = iQ (s.cpu k) := fun i hi => hL.disj _ _ _ hi htm
  have hown : ∀ l, s.g "lts" l = (s.cpu k).l "ts" → l = (s.cpu k).l "l" := fun l e =>
    (hL.ltsInj _ _ (by rw [hts]; exact hts0) (hts.trans e.symm)).symm
  have hsame : ∀ c, inCrit (s.cpu c) → (s.cpu c).l "l" = (s.cpu k).l "l" → c = k :=
    fun c hc e => h.sameLock hC c k hc hk e
  -- an index of another turnstile is not the level's
  have hidx : ∀ u j, u ≠ (s.cpu k).l "ts" → j < NPRIO → u * NPRIO + j ≠ iQ (s.cpu k) :=
    fun u j hu hj e => hu (idx_eq hj hq (e.trans hI)).1
  have htmem : member s W ((s.cpu k).l "l") ((s.cpu k).l "t") := ⟨_, hq, by rw [hts]; exact htm⟩
  -- membership: the thread taken leaves the lock's sleepers
  have hmem : ∀ l τ, member s' (wpop W (iQ (s.cpu k))) l τ ↔
      member s W l τ ∧ τ ≠ (s.cpu k).l "t" := by
    intro l τ
    unfold member
    rw [el]
    constructor
    · rintro ⟨p, hp', hm⟩
      obtain ⟨hm1, hm2⟩ := hmem'.1 hm
      refine ⟨⟨p, hp', hm1⟩, fun e => hm2 ⟨?_, e⟩⟩
      rw [e] at hm1; exact htW _ hm1
    · rintro ⟨⟨p, hp', hm⟩, hne⟩
      exact ⟨p, hp', hmem'.2 ⟨hm, fun ⟨_, e⟩ => hne e⟩⟩
  -- the roles
  have rTail : ∀ c i, tailStale (s.cpu c) i → tailStale (s'.cpu c) i := by
    intro c i hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold tailStale at hc; omega
    · rw [hcpu c hck]; exact hc
  have rTailK : ∀ i, tailStale (s'.cpu k) i ↔ i = iQ (s.cpu k) ∧ (s.cpu k).l "n" = 0 := by
    intro i; unfold tailStale iP iQ; rw [hk1, hk2]
    constructor
    · rintro (⟨-, h'⟩ | ⟨e, e', -⟩)
      · omega
      · exact ⟨e.symm, e'⟩
    · rintro ⟨e, e'⟩; exact Or.inr ⟨e.symm, e', Or.inl rfl⟩
  have rPrev : ∀ c b, prevStale (s.cpu c) b → prevStale (s'.cpu c) b := by
    intro c b hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold prevStale at hc; omega
    · rw [hcpu c hck]; exact hc
  have rPrevK : ∀ b, prevStale (s'.cpu k) b ↔ b ≠ 0 ∧ (s.cpu k).l "n" = b := by
    intro b; unfold prevStale; rw [hk1, hk2]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2, Or.inl rfl⟩
  have rPri : ∀ c τ, priStale (s'.cpu c) τ ↔ priStale (s.cpu c) τ := by p_role priStale
  have rEnr : ∀ c τ, enrolling (s'.cpu c) τ ↔ enrolling (s.cpu c) τ := by p_role enrolling
  have rUnl : ∀ c τ, unlinked (s.cpu c) τ → unlinked (s'.cpu c) τ := by
    intro c τ hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold unlinked moving at hc; omega
    · rw [hcpu c hck]; exact hc
  have rUnlK : unlinked (s'.cpu k) ((s.cpu k).l "t") := by
    unfold unlinked; rw [hk1, hk2]; exact ⟨rfl, Or.inl rfl⟩
  have rLow : ∀ c l, cntLow (s'.cpu c) l ↔ cntLow (s.cpu c) l := by p_role cntLow
  have rHigh : ∀ c l, cntHigh (s.cpu c) l → cntHigh (s'.cpu c) l := by
    intro c l hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold cntHigh moving at hc; omega
    · rw [hcpu c hck]; exact hc
  have rHighK : ∀ l, cntHigh (s'.cpu k) l ↔ l = (s.cpu k).l "l" := by
    intro l; unfold cntHigh; rw [hk1, hk2]
    constructor
    · rintro ⟨e, -⟩; exact e.symm
    · rintro rfl; exact ⟨rfl, Or.inl rfl⟩
  have rEmpty : ∀ c l, emptyWin (s.cpu c) l → emptyWin (s'.cpu c) l := by
    intro c l hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold emptyWin moving at hc; omega
    · rw [hcpu c hck]; exact hc
  have rEmptyK : emptyWin (s'.cpu k) ((s.cpu k).l "l") := by
    unfold emptyWin; rw [hk1, hk2]; exact ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  have rSwap : ∀ c l, swapWin (s'.cpu c) l ↔ swapWin (s.cpu c) l := by p_role swapWin
  have rSobj : ∀ c u, sobjWin (s'.cpu c) u ↔ sobjWin (s.cpu c) u := by p_role sobjWin
  have hpopK : popping (s'.cpu k) := by unfold popping; rw [hk1]; omega
  have hptK : poppedT (s'.cpu k) = (s.cpu k).l "t" := by simp [poppedT, hk1, hk2]
  have hnpk : ¬ popping (s.cpu k) := by unfold popping; omega
  have hnmk : ¬ moving (s.cpu k) := by unfold moving; omega
  have hnmk' : ¬ moving (s'.cpu k) := by unfold moving; rw [hk1]; omega
  have rPop : ∀ c, c ≠ k → s'.cpu c = s.cpu c := hcpu
  have hkNot : ∀ c, popping (s.cpu c) ∨ moving (s.cpu c) ∨ sleeping (s.cpu c) ∨
      appended (s.cpu c) ∨ (s.cpu c).pc = 88 → c ≠ k := by
    intro c hc e; rw [e] at hc; unfold popping moving sleeping appended at hc; omega
  have hkNot' : ∀ c, moving (s'.cpu c) ∨ sleeping (s'.cpu c) ∨ (s'.cpu c).pc = 88 → c ≠ k := by
    intro c hc e; rw [e] at hc; unfold moving sleeping at hc; rw [hk1] at hc; omega
  have rLive : ∀ τ, live s' τ ↔ live s τ := by
    intro τ
    constructor
    · rintro ⟨c, e, hc⟩
      refine ⟨c, e, ?_⟩
      by_cases hck : c = k
      · rw [hck]; omega
      · rw [hcpu c hck] at hc; exact hc
    · rintro ⟨c, e, hc⟩
      refine ⟨c, e, ?_⟩
      by_cases hck : c = k
      · rw [hck]; rw [hck] at hc; omega
      · rw [hcpu c hck]; exact hc
  -- the thread taken is a sleeping CPU's, BLOCKED
  obtain ⟨c0, e0, hl0, ha0, hb0⟩ := hL.mem _ _ (by rw [hts]; exact hts0) htmem
  have hsl0 : sleeping (s.cpu c0) := by
    rcases ha0 with ha0 | ha0
    · exact absurd (hsame c0 (inCrit_of_appended ha0) hl0) (by
        intro e; rw [e] at ha0; unfold appended at ha0; omega)
    · exact ha0
  have hc0k : c0 ≠ k := by intro e; rw [e] at hsl0; unfold sleeping at hsl0; omega
  -- the carriers: the thread taken trades membership for transit
  have hcar : ∀ l τ, carrier s' (wpop W (iQ (s.cpu k))) l τ ↔ carrier s W l τ := by
    intro l τ
    unfold carrier
    rw [hmem, es, el]
    constructor
    · rintro ⟨h1, e⟩
      refine ⟨?_, e⟩
      rcases h1 with ⟨hm, -⟩ | ⟨c, hc⟩
      · exact Or.inl hm
      · by_cases hck : c = k
        · rw [hck] at hc
          obtain ⟨hcl, hc⟩ := hc
          rw [hk2] at hcl
          rcases hc with ⟨hpc, -⟩ | ⟨-, e'⟩ | ⟨h', -⟩
          · rw [hk1] at hpc; omega
          · rw [hptK] at e'; subst e'; subst hcl; exact Or.inl htmem
          · exact absurd h' hnmk'
        · rw [hcpu c hck] at hc; exact Or.inr ⟨c, hc⟩
    · rintro ⟨h1, e⟩
      refine ⟨?_, e⟩
      by_cases hτ : τ = (s.cpu k).l "t"
      · subst hτ
        -- a carrier taken off: it is in the waker's hand for its lock
        rcases h1 with ⟨p, hp', hm⟩ | ⟨c, hc⟩
        · have hi := htW _ hm
          rw [hI] at hi
          have hl := hown l (idx_eq hp' hq hi).1
          subst hl
          refine Or.inr ⟨k, ?_⟩
          unfold transit; rw [hk2, hk1]
          exact ⟨rfl, Or.inr (Or.inl ⟨Or.inl rfl, hptK⟩)⟩
        · exfalso
          by_cases hck : c = k
          · rw [hck] at hc; unfold transit moving at hc; omega
          · rcases hc with ⟨-, ⟨hpc, hself⟩ | ⟨hpc, hpopc⟩ | ⟨hmv, ht⟩⟩
            · have hs := (hC c).self (by omega)
              rw [h.ids c] at hs
              have : c = c0 := Fin.ext (by omega)
              subst this; unfold sleeping at hsl0; omega
            · exact hL.popNot c (by unfold popping; omega) _ (hpopc ▸ htm)
            · exact hL.movNot c hmv _ (ht ▸ htm)
      · rcases h1 with hm | ⟨c, hc⟩
        · exact Or.inl ⟨hm, hτ⟩
        · by_cases hck : c = k
          · rw [hck] at hc; unfold transit moving at hc; omega
          · exact Or.inr ⟨c, by rw [hcpu c hck]; exact hc⟩
  exact {
    chain := fun i => by
      by_cases e : i = iQ (s.cpu k)
      · rw [e, wpop_self, hW, hhI]
        exact hchR.congr_on (fun a _ b => by simp only [Nxt, en])
      · rw [wpop_ne e, hhd i e]
        exact (hL.chain i).congr_on (fun a _ b => by simp only [Nxt, en])
    nodup := fun i => by
      by_cases e : i = iQ (s.cpu k)
      · rw [e, wpop_self, hW]; exact hndR
      · rw [wpop_ne e]; exact hL.nodup i
    disj := fun i i' τ h1 h2 => hL.disj i i' τ (wpop_sub h1) (wpop_sub h2)
    tail := fun i hst => by
      rw [et]
      have hst' : ∀ c, ¬ tailStale (s.cpu c) i := fun c hc => hst c (rTail c i hc)
      by_cases e : i = iQ (s.cpu k)
      · subst e
        have hn0 : (s.cpu k).l "n" ≠ 0 := fun e' => hst k ((rTailK _).2 ⟨rfl, e'⟩)
        obtain ⟨_, R', eR, -, -⟩ := hchR.uncons hn0
        rw [hL.tail _ hst', wpop_self, hW, eR, List.tail_cons, List.getLast?_cons_cons]
      · rw [wpop_ne e]; exact hL.tail i hst'
    mirror := fun i l1 b l2 e hst => by
      rw [ep]
      have hst' : ∀ c, ¬ prevStale (s.cpu c) b := fun c hc => hst c (rPrev c b hc)
      by_cases ei : i = iQ (s.cpu k)
      · subst ei
        rw [wpop_self, hW, List.tail_cons] at e
        have hb0 : b ≠ 0 := hchR.mem_ne_zero (by rw [e]; simp)
        have hbn : b ≠ (s.cpu k).l "n" := fun e' => hst k ((rPrevK b).2 ⟨hb0, e'.symm⟩)
        have := hL.mirror _ ((s.cpu k).l "t" :: l1) b l2 (by rw [hW, e]; rfl) hst'
        rw [this]
        rcases l1 with _ | ⟨a, l1'⟩
        · exfalso
          have hn0 : (s.cpu k).l "n" ≠ 0 := by
            intro e'; rw [e'] at hchR; rw [hchR.zero] at e; simp at e
          obtain ⟨_, R', eR, -, -⟩ := hchR.uncons hn0
          rw [eR] at e; simp at e; exact hbn e.1.symm
        · rw [List.getLast?_cons_cons]
      · rw [wpop_ne ei] at e
        exact hL.mirror i l1 b l2 e hst'
    memPri := fun l p τ hp' hl hm hst => by
      rw [el] at hl hm; rw [eq]
      exact hL.memPri l p τ hp' hl (wpop_sub hm) (fun c hc => hst c ((rPri c τ).2 hc))
    memOn := fun l τ hl hm => by
      rw [el] at hl; rw [eo]
      exact hL.memOn l τ hl ((hmem l τ).1 hm).1
    onMem := fun τ hon hu he => by
      rw [eo] at hon ⊢
      have hτ : τ ≠ (s.cpu k).l "t" := fun e => hu k (e ▸ rUnlK)
      obtain ⟨h1, h2, h3⟩ := hL.onMem τ hon (fun c hc => hu c (rUnl c τ hc))
        (fun c hc => he c ((rEnr c τ).2 hc))
      rw [el, eq]
      refine ⟨h1, (hmem _ _).2 ⟨h2, hτ⟩, fun hh => ?_⟩
      obtain ⟨h4, h5⟩ := h3 (fun c hc => hh c ((rPri c τ).2 hc))
      exact ⟨h4, hmem'.2 ⟨h5, fun ⟨_, e⟩ => hτ e⟩⟩
    mem := fun l τ hl hm => by
      rw [el] at hl
      obtain ⟨c, ec', hll, ha, hb⟩ := hL.mem l τ hl ((hmem l τ).1 hm).1
      have hck : c ≠ k := hkNot c (by rcases ha with ha | ha <;> simp [ha])
      refine ⟨c, ec', by rw [hcpu c hck]; exact hll, by rw [hcpu c hck]; exact ha, ?_⟩
      rw [hcpu c hck, est]; exact hb
    spinMem := fun c hs hb => by
      have hck := hkNot' c (Or.inr (Or.inl hs))
      rw [hcpu c hck] at hs; rw [est] at hb
      rcases hL.spinMem c hs hb with ⟨i, hi⟩ | ⟨c', hp', e⟩ | ⟨c', hm, e⟩
      · by_cases e : c.val + 1 = (s.cpu k).l "t"
        · exact Or.inr (Or.inl ⟨k, hpopK, by rw [hptK, e]⟩)
        · exact Or.inl ⟨i, hmem'.2 ⟨hi, fun ⟨_, e'⟩ => e e'⟩⟩
      · have hck' := hkNot c' (Or.inl hp')
        exact Or.inr (Or.inl ⟨c', by rw [hcpu c' hck']; exact hp', by rw [hcpu c' hck']; exact e⟩)
      · have hck' := hkNot c' (Or.inr (Or.inl hm))
        exact Or.inr (Or.inr ⟨c', by rw [hcpu c' hck']; exact hm, by rw [hcpu c' hck']; exact e⟩)
    popSpin := fun c hpp => by
      by_cases hck : c = k
      · subst hck
        rw [hptK]
        exact ⟨c0, e0, by rw [hcpu c0 hc0k]; exact hsl0⟩
      · rw [hcpu c hck] at hpp ⊢
        obtain ⟨c', e, hs⟩ := hL.popSpin c hpp
        have hck' := hkNot c' (Or.inr (Or.inr (Or.inl hs)))
        exact ⟨c', e, by rw [hcpu c' hck']; exact hs⟩
    popNot := fun c hpp i => by
      by_cases hck : c = k
      · subst hck
        rw [hptK]
        intro hm
        exact (hmem'.1 hm).2 ⟨htW _ (wpop_sub hm), rfl⟩
      · rw [hcpu c hck] at hpp ⊢
        exact fun hm => hL.popNot c hpp i (wpop_sub hm)
    popU := fun c c' h1 h2 e => by
      by_cases hck : c = k <;> by_cases hck' : c' = k
      · rw [hck, hck']
      · rw [hck, hptK, hcpu c' hck'] at e
        rw [hcpu c' hck'] at h2
        exact absurd (e ▸ htm) (hL.popNot c' h2 _)
      · rw [hck', hptK, hcpu c hck] at e
        rw [hcpu c hck] at h1
        exact absurd (e.symm ▸ htm) (hL.popNot c h1 _)
      · rw [hcpu c hck] at h1 e; rw [hcpu c' hck'] at h2 e
        exact hL.popU c c' h1 h2 e
    movNot := fun c hm i => by
      have hck := hkNot' c (Or.inl hm)
      rw [hcpu c hck] at hm ⊢
      exact fun hm' => hL.movNot c hm i (wpop_sub hm')
    movSpin := fun c hm => by
      have hck := hkNot' c (Or.inl hm)
      rw [hcpu c hck] at hm ⊢
      obtain ⟨hb, c', e, hs, hl⟩ := hL.movSpin c hm
      have hck' := hkNot c' (Or.inr (Or.inr (Or.inl hs)))
      rw [est]
      exact ⟨hb, c', e, by rw [hcpu c' hck']; exact ⟨hs, hl⟩⟩
    cntOK := fun l hl hlo hhi => by
      rw [el] at hl ⊢; rw [ec]
      have hlk : l ≠ (s.cpu k).l "l" := fun e => hhi k ((rHighK l).2 e)
      have hne : s.g "lts" l ≠ (s.cpu k).l "ts" := fun e => hlk (hown l e)
      rw [total_wpopN W hq hW hne]
      exact hL.cntOK l hl (fun c hc => hlo c ((rLow c l).2 hc)) (fun c hc => hhi c (rHigh c l hc))
    cntLowOK := fun c l hc => by
      rw [el, ec]
      have hc' := (rLow c l).1 hc
      have hck : c ≠ k := fun e => by rw [e] at hc'; unfold cntLow at hc'; omega
      have hne : s.g "lts" l ≠ (s.cpu k).l "ts" := fun e =>
        hck (hsame c (inCrit_of_cntLow hc') (hc'.1.trans (hown l e)))
      rw [total_wpopN W hq hW hne]
      exact hL.cntLowOK c l hc'
    cntHighOK := fun c l hc => by
      rw [el, ec]
      by_cases hck : c = k
      · rw [hck] at hc
        have e := (rHighK l).1 hc
        subst e
        rw [hts]
        have h1 := total_wpopQ W hq hW
        have h2 := hL.cntOK _ (by rw [hts]; exact hts0)
          (fun c hc => by
            by_cases hck : c = k
            · rw [hck] at hc; unfold cntLow at hc; omega
            · exact hck (hsame c (inCrit_of_cntLow hc) hc.1))
          (fun c hc => by
            by_cases hck : c = k
            · rw [hck] at hc; unfold cntHigh moving at hc; omega
            · exact hck (hsame c (inCrit_of_cntHigh hc) hc.1))
        rw [hts] at h2
        omega
      · rw [hcpu c hck] at hc
        have hne : s.g "lts" l ≠ (s.cpu k).l "ts" := fun e =>
          hck (hsame c (inCrit_of_cntHigh hc) (hc.1.trans (hown l e)))
        rw [total_wpopN W hq hW hne]
        exact hL.cntHighOK c l hc
    actNE := fun l hl hw => by
      rw [el] at hl ⊢
      have hlk : l ≠ (s.cpu k).l "l" := fun e => hw k (e ▸ rEmptyK)
      have hne : s.g "lts" l ≠ (s.cpu k).l "ts" := fun e => hlk (hown l e)
      rw [total_wpopN W hq hW hne]
      exact hL.actNE l hl (fun c hc => hw c (rEmpty c l hc))
    carry := fun l hl hsw => by
      rw [el] at hl
      obtain ⟨τ, h1, h2⟩ := hL.carry l hl (fun c hc => hsw c ((rSwap c l).2 hc))
      exact ⟨τ, (hcar l τ).2 h1, fun τ' h' => h2 τ' ((hcar l τ').1 h')⟩
    carry0 := fun c l hl hc τ hcar' => by
      rw [el] at hl
      exact hL.carry0 c l hl ((rSwap c l).1 hc) τ ((hcar l τ).1 hcar')
    sobjOK := fun l hl hw => by
      rw [el] at hl hw ⊢; rw [eso]
      exact hL.sobjOK l hl (fun c hc => hw c ((rSobj c _).2 hc))
    inactive := fun u hu hw => by
      have hu' : ∀ l, s.g "lts" l ≠ u := fun l => by rw [← el]; exact hu l
      have hne : u ≠ (s.cpu k).l "ts" := fun e => hu' _ (hts.trans e.symm)
      have hi := hL.inactive u hu' (fun c hc => hw c ((rSobj c u).2 hc))
      refine ⟨fun p hp' => ?_, by rw [ec]; exact hi.2.1, by rw [eso]; exact hi.2.2⟩
      rw [wpop_ne (hidx u p hne hp'), et]; exact hi.1 p hp'
    ownInj := fun τ τ' h1 h2 hne hsw => by
      rw [es, es]
      exact hL.ownInj τ τ' ((rLive τ).1 h1) ((rLive τ').1 h2) hne (fun c hc => hsw c (by
        rw [hcpu c (hkNot c (Or.inr (Or.inr (Or.inr (Or.inr hc.1)))))]; exact hc))
    ownLiveT := fun τ hl => by
      rw [es]; exact (rLive _).2 (hL.ownLiveT τ ((rLive τ).1 hl))
    ltsLive := fun l hl => by
      rw [el] at hl ⊢; exact (rLive _).2 (hL.ltsLive l hl)
    ltsInj := fun l1 l2 hl e12 => by
      rw [el, el] at e12; rw [el] at hl; exact hL.ltsInj l1 l2 hl e12
    dead := by rw [en, es, eo]; exact hL.dead
    ownDead := fun τ hl => by
      rw [es, eo]; exact hL.ownDead τ (fun hh => hl ((rLive τ).2 hh))
    ltsDead := fun l hl => by rw [el]; exact hL.ltsDead l hl
    zero := fun p hp' => by
      have : p ≠ iQ (s.cpu k) := by
        rw [hI]; simp only [NPRIO] at hp' ⊢; omega
      rw [wpop_ne this]; exact hL.zero p hp' }

end pop

/-! ## The other CPUs' clauses after the unlink -/

/-- `CpuOK` across a step that changes `head` where the CPU's clauses
do not read it and the witness where they do not read it. -/
theorem CpuOK.samePop {g g' : Store} {W W' : Nat → List Nat} {c : Cpu} (h : CpuOK g W c)
    (hg : ∀ w i, w ≠ "head" → g' w i = g w i)
    (hH : (55 ≤ c.pc ∧ c.pc ≤ 86) → ∀ j, j ≤ c.l "q" →
      g' "head" (c.l "ts" * NPRIO + j) = g "head" (c.l "ts" * NPRIO + j))
    (hP : ((30 ≤ c.pc ∧ c.pc ≤ 40) ∨ (117 ≤ c.pc ∧ c.pc ≤ 121)) → W' (iP c) = W (iP c))
    (hQ : (103 ≤ c.pc ∧ c.pc ≤ 112) → W' (iQ c) = W (iQ c))
    (h7 : ((74 ≤ c.pc ∧ c.pc ≤ 77) ∨ (86 ≤ c.pc ∧ c.pc ≤ 88)) → ∀ j, j < NPRIO →
      W' (c.l "ts" * NPRIO + j) = W (c.l "ts" * NPRIO + j)) :
    CpuOK g' W' c := by
  have en : ∀ i, g' "tnext" i = g "tnext" i := fun i => hg _ i (by decide)
  have et : ∀ i, g' "tail" i = g "tail" i := fun i => hg _ i (by decide)
  have ep : ∀ i, g' "tprev" i = g "tprev" i := fun i => hg _ i (by decide)
  have eq : ∀ i, g' "tpri" i = g "tpri" i := fun i => hg _ i (by decide)
  have eo : ∀ i, g' "on" i = g "on" i := fun i => hg _ i (by decide)
  have el : ∀ i, g' "lts" i = g "lts" i := fun i => hg _ i (by decide)
  have ec : ∀ i, g' "cnt" i = g "cnt" i := fun i => hg _ i (by decide)
  have es : ∀ i, g' "ts" i = g "ts" i := fun i => hg _ i (by decide)
  have est : ∀ i, g' "state" i = g "state" i := fun i => hg _ i (by decide)
  have ecu : ∀ i, g' "current" i = g "current" i := fun i => hg _ i (by decide)
  have a2 : c.pc = 30 → c.l "tl" = 0 ∧ W' (iP c) = [] := fun hh => by
    rw [hP (Or.inl (by omega))]; exact h.tl0 hh
  have a3 : c.pc = 32 → c.l "tl" ≠ 0 ∧ (W' (iP c)).getLast? = some (c.l "tl") := fun hh => by
    rw [hP (Or.inl (by omega))]; exact h.tlLast hh
  have a4 : (c.pc = 31 ∨ (33 ≤ c.pc ∧ c.pc ≤ 40)) → (W' (iP c)).getLast? = some (c.id + 1) :=
    fun hh => by rw [hP (Or.inl (by omega))]; exact h.last hh
  have a5 : (55 ≤ c.pc ∧ c.pc ≤ 86) → emptyBelow g' (c.l "ts") (c.l "q") := fun hh j hj => by
    rw [hH hh j (Nat.le_of_lt hj)]; exact h.below hh j hj
  have a6 : (c.pc = 56 ∨ c.pc = 59 ∨ c.pc = 82 ∨ c.pc = 85) →
      g' "head" (iQ c) = c.l "t" ∧ c.l "q" < NPRIO := fun hh => by
    rw [show iQ c = c.l "ts" * NPRIO + c.l "q" from rfl, hH (by omega) _ (Nat.le_refl _)]
    exact h.tHead hh
  have a7 : (c.pc = 57 ∨ c.pc = 83) → c.l "t" = 0 ∧ g' "head" (iQ c) = 0 ∧ c.l "q" < NPRIO :=
    fun hh => by
      rw [show iQ c = c.l "ts" * NPRIO + c.l "q" from rfl, hH (by omega) _ (Nat.le_refl _)]
      exact h.tNone hh
  have a8 : (60 ≤ c.pc ∧ c.pc ≤ 63) → c.l "t" ≠ 0 ∧ c.l "q" < NPRIO ∧ g' "head" (iQ c) = c.l "t" :=
    fun hh => by
      rw [show iQ c = c.l "ts" * NPRIO + c.l "q" from rfl, hH (by omega) _ (Nat.le_refl _)]
      exact h.found hh
  have a10 : (c.pc = 64 ∨ (66 ≤ c.pc ∧ c.pc ≤ 69)) →
      g' "head" (iQ c) = c.l "n" ∧ c.l "pv" = 0 ∧ c.l "q" < NPRIO := fun hh => by
    rw [show iQ c = c.l "ts" * NPRIO + c.l "q" from rfl, hH (by omega) _ (Nat.le_refl _)]
    exact h.gapW hh
  have a11 : (74 ≤ c.pc ∧ c.pc ≤ 77) → g' "cnt" (c.l "ts") = 0 ∧
      ∀ j, j < NPRIO → W' (c.l "ts" * NPRIO + j) = [] := fun hh => by
    rw [ec]
    exact ⟨(h.lastOne hh).1, fun j hj => by rw [h7 (Or.inl hh) j hj]; exact (h.lastOne hh).2 j hj⟩
  have a12 : (86 ≤ c.pc ∧ c.pc ≤ 88) → c.l "t" ≠ 0 ∧
      ∃ j, j < NPRIO ∧ c.l "t" ∈ W' (c.l "ts" * NPRIO + j) := fun hh => by
    obtain ⟨h1, j, hj, hm⟩ := h.partner hh
    exact ⟨h1, j, hj, by rw [h7 (Or.inr hh) j hj]; exact hm⟩
  have a13 : ((103 ≤ c.pc ∧ c.pc ≤ 106) ∨ c.pc = 108) → c.l "t" ∈ W' (iQ c) := fun hh => by
    rw [hQ (by omega)]; exact h.inLevel hh
  have a15 : (c.pc = 107 ∨ c.pc = 109 ∨ c.pc = 110 ∨ c.pc = 112) →
      Gap (W' (iQ c)) (c.l "pv") (c.l "n") := fun hh => by
    rw [hQ (by omega)]; exact h.gap hh
  have a17 : c.pc = 117 → c.l "tl" = 0 ∧ W' (iP c) = [] := fun hh => by
    rw [hP (Or.inr (by omega))]; exact h.tl0b hh
  have a18 : c.pc = 119 → c.l "tl" ≠ 0 ∧ (W' (iP c)).getLast? = some (c.l "tl") := fun hh => by
    rw [hP (Or.inr (by omega))]; exact h.tlLastb hh
  have a19 : (c.pc = 118 ∨ c.pc = 120 ∨ c.pc = 121) → (W' (iP c)).getLast? = some (c.l "t") :=
    fun hh => by rw [hP (Or.inr (by omega))]; exact h.last2 hh
  have hbT : popping c → g' "state" (poppedT c) = BLOCKED := fun hh => by
    rw [est]; exact h.blockedT hh
  cases h
  constructor <;>
    first
      | assumption
      | (simp only [en, et, ep, eq, eo, el, ec, es, est, ecu]; assumption)

section afterPop

variable {W : Nat → List Nat}

set_option maxHeartbeats 4000000 in
/-- Every other CPU's clauses after the unlink at 63. -/
theorem CpuOK.afterPop (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c))
    (k : Fin n) (hp : (s.cpu k).pc = 63) (c : Fin n) (hck : c ≠ k) (g' : Store)
    (hg : ∀ w i, w ≠ "head" → g' w i = s.g w i)
    (hhd : ∀ i, i ≠ iQ (s.cpu k) → g' "head" i = s.g "head" i) :
    CpuOK g' (wpop W (iQ (s.cpu k))) (s.cpu c) := by
  have hkin : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hts, hT0⟩ := (hC k).tsActive (by omega)
  obtain ⟨ht0, hq, hhdq⟩ := (hC k).found (by omega)
  have hI : iQ (s.cpu k) = (s.cpu k).l "ts" * NPRIO + (s.cpu k).l "q" := rfl
  have hot := fun hpc => other_ts h hL hC hkin hts hT0 hck hpc
  have htm : (s.cpu k).l "t" ∈ W (iQ (s.cpu k)) := by
    have := hL.chain (iQ (s.cpu k)); rw [hhdq] at this; exact this.head_mem ht0
  -- a CPU handing back a turnstile has all its levels empty, and this one is not
  have h73 : (74 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 77) → (s.cpu c).l "ts" ≠ (s.cpu k).l "ts" :=
    fun hh e => by
      have h0 := ((hC c).lastOne hh).2 _ hq
      rw [e, ← hI] at h0
      rw [h0] at htm; simp at htm
  have hidx : ∀ u j, u ≠ (s.cpu k).l "ts" → j < NPRIO → u * NPRIO + j ≠ iQ (s.cpu k) :=
    fun u j hu hj e => hu (idx_eq hj hq (e.trans hI)).1
  refine (hC c).samePop hg ?_ ?_ ?_ ?_
  · -- the scans read their own turnstile's heads, at levels below NPRIO
    intro hh j hj
    have hqc : (s.cpu c).l "q" < NPRIO := by
      by_cases h84 : (s.cpu c).pc ≤ 85
      · have := (hC c).dead
        by_cases e1 : (s.cpu c).pc = 55 ∨ (s.cpu c).pc = 58 ∨ (s.cpu c).pc = 81 ∨ (s.cpu c).pc = 84
        · exact (hC c).scanLt e1
        by_cases e2 : (s.cpu c).pc = 56 ∨ (s.cpu c).pc = 59 ∨ (s.cpu c).pc = 82 ∨ (s.cpu c).pc = 85
        · exact ((hC c).tHead e2).2
        by_cases e3 : (s.cpu c).pc = 57 ∨ (s.cpu c).pc = 83
        · exact ((hC c).tNone e3).2.2
        · exact (hC c).qLtW (by omega)
      · obtain ⟨-, j0, hj0, hm⟩ := (hC c).partner (by omega)
        refine Classical.byContradiction fun hn => ?_
        have h0 := (hC c).below hh j0 (by omega)
        have := hL.chain ((s.cpu c).l "ts" * NPRIO + j0)
        rw [h0] at this
        rw [this.zero] at hm; simp at hm
    have hu : (s.cpu c).l "ts" ≠ (s.cpu k).l "ts" := by
      by_cases e : 74 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 77
      · exact h73 e
      · exact hot (by omega)
    exact hhd _ (hidx _ _ hu (by omega))
  · intro hh
    exact wpop_ne (hidx _ _ (hot (by omega)) ((hC c).pRange (by omega)))
  · intro hh
    exact wpop_ne (hidx _ _ (hot (by omega)) ((hC c).qLt (by omega)))
  · intro hh j hj
    have hu : (s.cpu c).l "ts" ≠ (s.cpu k).l "ts" := by
      rcases hh with hh | hh
      · exact h73 hh
      · exact hot (by omega)
    exact wpop_ne (hidx _ _ hu hj)

end afterPop

/-! ## The unlink at a head (pc 63) -/

set_option hygiene false in
/-- The waker's own clauses after its step. -/
macro "w_own " hp:ident : tactic =>
  `(tactic| (have hq := hC k
             cases hq
             constructor <;> (try intro hh) <;>
               simp only [$hp:ident, upd_apply, Store.set_def, sleeping, popping, poppedT, iP, iQ,
                 chain, NLOCKS, NCHAIN, NPRIO, BLOCKED, WAKING, RUNNING, emptyBelow,
                 wpop_self] at * <;>
               simp_all <;> omega))

set_option maxHeartbeats 4000000 in
/-- The store of the level's head: the thread taken is off its list and
in the waker's hand. -/
theorem step_63 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 63) :
    Inv (step prog s k v) := by
  have hk : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hts, hts0⟩ := (hC k).tsActive (by omega)
  obtain ⟨ht0, hq, hhdq⟩ := (hC k).found (by omega)
  have htm : (s.cpu k).l "t" ∈ W (iQ (s.cpu k)) := by
    have := hL.chain (iQ (s.cpu k)); rw [hhdq] at this; exact this.head_mem ht0
  have htmem : member s W ((s.cpu k).l "l") ((s.cpu k).l "t") := ⟨_, hq, by rw [hts]; exact htm⟩
  have honT := hL.memOn _ _ (by rw [hts]; exact hts0) htmem
  -- the thread taken is BLOCKED: its CPU sleeps
  have hblk : s.g "state" ((s.cpu k).l "t") = BLOCKED := by
    obtain ⟨c0, e0, hl0, ha0, hb0⟩ := hL.mem _ _ (by rw [hts]; exact hts0) htmem
    refine hb0 (Or.inr ?_)
    rcases ha0 with ha0 | ha0
    · exact absurd (h.sameLock hC c0 k (inCrit_of_appended ha0) hk hl0) (by
        intro e; rw [e] at ha0; unfold appended at ha0; omega)
    · exact ha0
  have hg : ∀ w i, w ≠ "head" →
      s.g.set "head" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "q") ((s.cpu k).l "n") w i = s.g w i :=
    fun w i hw => by simp [Store.set_def, hw]
  have hhd : ∀ i, i ≠ iQ (s.cpu k) →
      s.g.set "head" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "q") ((s.cpu k).l "n") "head" i =
        s.g "head" i := fun i hi => by
    have : ¬ (i = (s.cpu k).l "ts" * 4 + (s.cpu k).l "q") := hi
    simp [Store.set_def, this]
  have hhI : s.g.set "head" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "q") ((s.cpu k).l "n") "head"
      (iQ (s.cpu k)) = (s.cpu k).l "n" := by simp [Store.set_def, iQ, NPRIO]
  step_simp hp prog_eq
  refine Inv.frameL (W := wpop W (iQ (s.cpu k))) h k _ _ _ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · b_lock hp
  · simp [holding, hp, upd_apply]
  · exact ListsOK.popHead h hL hC k hp _ hg hhd hhI (fun c hck => by simp only [upd_ne _ _ _ _ hck])
      (by simp [hp]) (by simp)
  · clear hhd htmem
    w_own hp
  · intro c hck
    exact CpuOK.afterPop h hL hC k hp c hck _ hg hhd

/-! ## The tail of a level left empty (pc 67) -/

section tailQ

variable {W : Nat → List Nat}

set_option hygiene false in
/-- A role the waker plays the same at 67 and 68 is the same of every
CPU. -/
macro "q_role " fs:Lean.Parser.Tactic.simpLemma,* : tactic =>
  `(tactic| (intro c x
             by_cases hck : c = k
             · rw [hck]; simp only [$fs,*, hk2, hk1, hp]
               constructor <;> intro hh <;> omega
             · rw [hcpu c hck]))

set_option maxHeartbeats 4000000 in
/-- `ListsOK` after the tail store of a level left empty: its tail is 0
again, and `tailStale` closes. -/
theorem ListsOK.tailQ (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c))
    (k : Fin n) (hp : (s.cpu k).pc = 67) (hn : (s.cpu k).l "n" = 0) (s' : Sys n)
    (hg : ∀ w i, w ≠ "tail" → s'.g w i = s.g w i)
    (htl : ∀ i, i ≠ iQ (s.cpu k) → s'.g "tail" i = s.g "tail" i)
    (htlI : s'.g "tail" (iQ (s.cpu k)) = 0)
    (hcpu : ∀ c, c ≠ k → s'.cpu c = s.cpu c)
    (hk1 : (s'.cpu k).pc = 68) (hk2 : (s'.cpu k).l = (s.cpu k).l) : ListsOK s' W := by
  have eh : ∀ i, s'.g "head" i = s.g "head" i := fun i => hg _ i (by decide)
  have en : ∀ i, s'.g "tnext" i = s.g "tnext" i := fun i => hg _ i (by decide)
  have ep : ∀ i, s'.g "tprev" i = s.g "tprev" i := fun i => hg _ i (by decide)
  have eq : ∀ i, s'.g "tpri" i = s.g "tpri" i := fun i => hg _ i (by decide)
  have eo : ∀ i, s'.g "on" i = s.g "on" i := fun i => hg _ i (by decide)
  have el : ∀ i, s'.g "lts" i = s.g "lts" i := fun i => hg _ i (by decide)
  have ec : ∀ i, s'.g "cnt" i = s.g "cnt" i := fun i => hg _ i (by decide)
  have eso : ∀ i, s'.g "sobj" i = s.g "sobj" i := fun i => hg _ i (by decide)
  have es : ∀ i, s'.g "ts" i = s.g "ts" i := fun i => hg _ i (by decide)
  have est : ∀ i, s'.g "state" i = s.g "state" i := fun i => hg _ i (by decide)
  obtain ⟨hts, hts0⟩ := (hC k).tsActive (by omega)
  obtain ⟨hhd, -, hq⟩ := (hC k).gapW (by omega)
  have hI : iQ (s.cpu k) = (s.cpu k).l "ts" * NPRIO + (s.cpu k).l "q" := rfl
  -- the level is empty: its head is `n`, 0
  have hW0 : W (iQ (s.cpu k)) = [] := by
    have := hL.chain (iQ (s.cpu k)); rw [hhd, hn] at this; exact this.zero
  -- the roles: all but `tailStale` the same
  have rTail : ∀ c i, i ≠ iQ (s.cpu k) → tailStale (s.cpu c) i → tailStale (s'.cpu c) i := by
    intro c i hi hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold tailStale at hc
      rcases hc with ⟨-, hc⟩ | ⟨e, -, -⟩
      · omega
      · exact absurd e.symm hi
    · rw [hcpu c hck]; exact hc
  have rPrev : ∀ c b, prevStale (s'.cpu c) b ↔ prevStale (s.cpu c) b := by q_role prevStale
  have rPri : ∀ c τ, priStale (s'.cpu c) τ ↔ priStale (s.cpu c) τ := by q_role priStale
  have rEnr : ∀ c τ, enrolling (s'.cpu c) τ ↔ enrolling (s.cpu c) τ := by q_role enrolling
  have rUnl : ∀ c τ, unlinked (s'.cpu c) τ ↔ unlinked (s.cpu c) τ := by q_role unlinked, moving
  have rLow : ∀ c l, cntLow (s'.cpu c) l ↔ cntLow (s.cpu c) l := by q_role cntLow
  have rHigh : ∀ c l, cntHigh (s'.cpu c) l ↔ cntHigh (s.cpu c) l := by q_role cntHigh, moving
  have rEmpty : ∀ c l, emptyWin (s'.cpu c) l ↔ emptyWin (s.cpu c) l := by q_role emptyWin, moving
  have rSwap : ∀ c l, swapWin (s'.cpu c) l ↔ swapWin (s.cpu c) l := by q_role swapWin
  have rSobj : ∀ c u, sobjWin (s'.cpu c) u ↔ sobjWin (s.cpu c) u := by q_role sobjWin
  have rTransit : ∀ c l τ, transit (s'.cpu c) l τ ↔ transit (s.cpu c) l τ := by
    intro c l τ
    by_cases hck : c = k
    · rw [hck]; simp only [transit, moving, poppedT, hk2, hk1, hp]
      constructor <;> intro hh <;> simp_all
    · rw [hcpu c hck]
  have rPopI : ∀ c, popping (s'.cpu c) ↔ popping (s.cpu c) := by
    intro c
    by_cases hck : c = k
    · rw [hck]; simp only [popping, hk1, hp]; omega
    · rw [hcpu c hck]
  have rPopT : ∀ c, popping (s.cpu c) → poppedT (s'.cpu c) = poppedT (s.cpu c) := by
    intro c _
    by_cases hck : c = k
    · rw [hck]; simp [poppedT, hk1, hk2, hp]
    · rw [hcpu c hck]
  have rMovI : ∀ c, moving (s'.cpu c) ↔ moving (s.cpu c) := by
    intro c
    by_cases hck : c = k
    · rw [hck]; simp only [moving, hk1, hp]; omega
    · rw [hcpu c hck]
  have rMovT : ∀ c, moving (s.cpu c) → (s'.cpu c).l "t" = (s.cpu c).l "t" := by
    intro c hm
    by_cases hck : c = k
    · rw [hck] at hm; unfold moving at hm; omega
    · rw [hcpu c hck]
  have rMovL : ∀ c, moving (s.cpu c) → (s'.cpu c).l "l" = (s.cpu c).l "l" := by
    intro c hm
    by_cases hck : c = k
    · rw [hck] at hm; unfold moving at hm; omega
    · rw [hcpu c hck]
  have rSl : ∀ c, sleeping (s'.cpu c) ↔ sleeping (s.cpu c) := by
    intro c
    by_cases hck : c = k
    · rw [hck]; simp only [sleeping, hk1, hp]; omega
    · rw [hcpu c hck]
  have rAS : ∀ c, appended (s.cpu c) ∨ sleeping (s.cpu c) → s'.cpu c = s.cpu c := by
    intro c hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold appended sleeping at hc; omega
    · exact hcpu c hck
  have r88' : ∀ c, (s.cpu c).pc = 88 → s'.cpu c = s.cpu c := by
    intro c hc
    by_cases hck : c = k
    · rw [hck, hp] at hc; omega
    · exact hcpu c hck
  have rLive : ∀ τ, live s' τ ↔ live s τ := by
    intro τ
    constructor
    · rintro ⟨c, e, hc⟩
      refine ⟨c, e, ?_⟩
      by_cases hck : c = k
      · rw [hck]; omega
      · rw [hcpu c hck] at hc; exact hc
    · rintro ⟨c, e, hc⟩
      refine ⟨c, e, ?_⟩
      by_cases hck : c = k
      · rw [hck]; rw [hck] at hc; omega
      · rw [hcpu c hck]; exact hc
  have hmem : ∀ l τ, member s' W l τ ↔ member s W l τ := fun l τ => by unfold member; rw [el]
  have hcar : ∀ l τ, carrier s' W l τ ↔ carrier s W l τ := by
    intro l τ
    unfold carrier
    rw [hmem, es, el]
    constructor
    · rintro ⟨h1, e⟩
      exact ⟨h1.imp id (fun ⟨c, hc⟩ => ⟨c, (rTransit c l τ).1 hc⟩), e⟩
    · rintro ⟨h1, e⟩
      exact ⟨h1.imp id (fun ⟨c, hc⟩ => ⟨c, (rTransit c l τ).2 hc⟩), e⟩
  exact {
    chain := fun i => by
      rw [eh]; exact (hL.chain i).congr_on (fun a _ b => by simp only [Nxt, en])
    nodup := hL.nodup
    disj := hL.disj
    tail := fun i hst => by
      by_cases e : i = iQ (s.cpu k)
      · rw [e, htlI, hW0]; rfl
      · rw [htl i e]; exact hL.tail i (fun c hc => hst c (rTail c i e hc))
    mirror := fun i l1 b l2 e hst => by
      rw [ep]; exact hL.mirror i l1 b l2 e (fun c hc => hst c ((rPrev c b).2 hc))
    memPri := fun l p τ hp' hl hm hst => by
      rw [el] at hl hm; rw [eq]
      exact hL.memPri l p τ hp' hl hm (fun c hc => hst c ((rPri c τ).2 hc))
    memOn := fun l τ hl hm => by
      rw [el] at hl; rw [eo]; exact hL.memOn l τ hl ((hmem l τ).1 hm)
    onMem := fun τ hon hu he => by
      rw [eo] at hon ⊢
      obtain ⟨h1, h2, h3⟩ := hL.onMem τ hon (fun c hc => hu c ((rUnl c τ).2 hc))
        (fun c hc => he c ((rEnr c τ).2 hc))
      rw [el, eq, hmem]
      exact ⟨h1, h2, fun hh => h3 (fun c hc => hh c ((rPri c τ).2 hc))⟩
    mem := fun l τ hl hm => by
      rw [el] at hl
      obtain ⟨c, ec', hll, ha, hb⟩ := hL.mem l τ hl ((hmem l τ).1 hm)
      have q := rAS c ha
      refine ⟨c, ec', by rw [q]; exact hll, by rw [q]; exact ha, ?_⟩
      rw [q, est]; exact hb
    spinMem := fun c hs hb => by
      rw [est] at hb
      rcases hL.spinMem c ((rSl c).1 hs) hb with h1 | ⟨c', hp', e⟩ | ⟨c', hm, e⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨c', (rPopI c').2 hp', by rw [rPopT c' hp']; exact e⟩)
      · exact Or.inr (Or.inr ⟨c', (rMovI c').2 hm, by rw [rMovT c' hm]; exact e⟩)
    popSpin := fun c hpp => by
      have hpp' := (rPopI c).1 hpp
      obtain ⟨c', e, hs⟩ := hL.popSpin c hpp'
      exact ⟨c', by rw [rPopT c hpp']; exact e, (rSl c').2 hs⟩
    popNot := fun c hpp i => by
      have hpp' := (rPopI c).1 hpp
      rw [rPopT c hpp']; exact hL.popNot c hpp' i
    popU := fun c c' h1 h2 e => by
      have h1' := (rPopI c).1 h1
      have h2' := (rPopI c').1 h2
      rw [rPopT c h1', rPopT c' h2'] at e
      exact hL.popU c c' h1' h2' e
    movNot := fun c hm i => by
      have hm' := (rMovI c).1 hm
      rw [rMovT c hm']; exact hL.movNot c hm' i
    movSpin := fun c hm => by
      have hm' := (rMovI c).1 hm
      obtain ⟨hb, c', e, hs, hl⟩ := hL.movSpin c hm'
      rw [rMovT c hm', est]
      exact ⟨hb, c', e, (rSl c').2 hs,
        (congrArg (fun x => x.l "l") (rAS c' (Or.inr hs))).trans (hl.trans (rMovL c hm').symm)⟩
    cntOK := fun l hl hlo hhi => by
      rw [el] at hl ⊢; rw [ec]
      exact hL.cntOK l hl (fun c hc => hlo c ((rLow c l).2 hc)) (fun c hc => hhi c ((rHigh c l).2 hc))
    cntLowOK := fun c l hc => by
      rw [el, ec]; exact hL.cntLowOK c l ((rLow c l).1 hc)
    cntHighOK := fun c l hc => by
      rw [el, ec]; exact hL.cntHighOK c l ((rHigh c l).1 hc)
    actNE := fun l hl hw => by
      rw [el] at hl ⊢
      exact hL.actNE l hl (fun c hc => hw c ((rEmpty c l).2 hc))
    carry := fun l hl hsw => by
      rw [el] at hl
      obtain ⟨τ, h1, h2⟩ := hL.carry l hl (fun c hc => hsw c ((rSwap c l).2 hc))
      exact ⟨τ, (hcar l τ).2 h1, fun τ' h' => h2 τ' ((hcar l τ').1 h')⟩
    carry0 := fun c l hl hc τ hcar' => by
      rw [el] at hl
      exact hL.carry0 c l hl ((rSwap c l).1 hc) τ ((hcar l τ).1 hcar')
    sobjOK := fun l hl hw => by
      rw [el] at hl hw ⊢; rw [eso]
      exact hL.sobjOK l hl (fun c hc => hw c ((rSobj c _).2 hc))
    inactive := fun u hu hw => by
      have hu' : ∀ l, s.g "lts" l ≠ u := fun l => by rw [← el]; exact hu l
      have hne : u ≠ (s.cpu k).l "ts" := fun e => hu' _ (hts.trans e.symm)
      have hi := hL.inactive u hu' (fun c hc => hw c ((rSobj c u).2 hc))
      refine ⟨fun p hp' => ?_, by rw [ec]; exact hi.2.1, by rw [eso]; exact hi.2.2⟩
      have hne' : u * NPRIO + p ≠ iQ (s.cpu k) := fun e => hne (idx_eq hp' hq (e.trans hI)).1
      rw [htl _ hne']; exact hi.1 p hp'
    ownInj := fun τ τ' h1 h2 hne hsw => by
      rw [es, es]
      exact hL.ownInj τ τ' ((rLive τ).1 h1) ((rLive τ').1 h2) hne (fun c hc => hsw c (by
        rw [r88' c hc.1]; exact hc))
    ownLiveT := fun τ hl => by
      rw [es]; exact (rLive _).2 (hL.ownLiveT τ ((rLive τ).1 hl))
    ltsLive := fun l hl => by
      rw [el] at hl ⊢; exact (rLive _).2 (hL.ltsLive l hl)
    ltsInj := fun l1 l2 hl e12 => by
      rw [el, el] at e12; rw [el] at hl; exact hL.ltsInj l1 l2 hl e12
    dead := by rw [en, es, eo]; exact hL.dead
    ownDead := fun τ hl => by
      rw [es, eo]; exact hL.ownDead τ (fun hh => hl ((rLive τ).2 hh))
    ltsDead := fun l hl => by rw [el]; exact hL.ltsDead l hl
    zero := hL.zero }

end tailQ

set_option maxHeartbeats 4000000 in
/-- The tail store of a level left empty: the branch at 66 found `n`
0 (`n67`). No other CPU reads the index: one that reads a tail is in a
chain section for another lock, at another turnstile. -/
theorem step_67 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 67) :
    Inv (step prog s k v) := by
  have hn := (hC k).n67 hp
  have hk : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hts, hT0⟩ := (hC k).tsActive (by omega)
  obtain ⟨-, hpv, hq⟩ := (hC k).gapW (by omega)
  have hI : iQ (s.cpu k) = (s.cpu k).l "ts" * NPRIO + (s.cpu k).l "q" := rfl
  have hg : ∀ w i, w ≠ "tail" →
      s.g.set "tail" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "q") ((s.cpu k).l "pv") w i = s.g w i :=
    fun w i hw => by simp [Store.set_def, hw]
  have htl : ∀ i, i ≠ iQ (s.cpu k) →
      s.g.set "tail" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "q") ((s.cpu k).l "pv") "tail" i =
        s.g "tail" i := fun i hi => by
    have : ¬ (i = (s.cpu k).l "ts" * 4 + (s.cpu k).l "q") := hi
    simp [Store.set_def, this]
  have htlI : s.g.set "tail" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "q") ((s.cpu k).l "pv") "tail"
      (iQ (s.cpu k)) = 0 := by simp [Store.set_def, iQ, NPRIO, hpv]
  step_simp hp prog_eq
  refine Inv.frameL h k _ _ _ ?_ ?_ rfl ?_ ?_
    (ListsOK.tailQ h hL hC k hp hn _ hg htl htlI
      (fun c hck => by simp only [upd_ne _ _ _ _ hck]) (by simp) (by simp)) ?_ ?_
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · b_lock hp
  · simp [holding, hp, upd_apply]
  · clear hg htl htlI
    b_own hp
  · intro c hck
    refine (hC c).sameTail hg (fun hh => htl _ (fun e => ?_))
    have hu := other_ts h hL hC hk hts hT0 hck (by omega)
    have hpc := (hC c).pRange (by omega)
    exact hu (idx_eq hpc hq (e.trans hI)).1

/-- info: 'Concurrency.Turnstile2.ListsOK.popHead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ListsOK.popHead

/-- info: 'Concurrency.Turnstile2.step_63' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_63

/-- info: 'Concurrency.Turnstile2.step_67' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_67

end Concurrency.Turnstile2
