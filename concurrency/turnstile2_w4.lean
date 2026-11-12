-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.turnstile2_w3d

/-!
# concurrency/turnstile2_w4.lean

The step theorem of concurrency/turnstile2_inv.lean's invariant,
continued (PLAN.md, B2's T.4): the block's link. Pc 30 (the head of
an empty level) or pc 32 (the old tail's link) puts the blocker's
thread at the end of level `p` of the lock's turnstile, and pc 33
writes the tail word.

The witness changes at the link: `wlink W i x` is `W` with `x`
appended to list `i`. Both link stores are one lemma
(`ListsOK.link`), given the new chain of the level, which each store
makes in its own way: at 30 the level was empty (`tl0`) and the chain
is the one node, whose link is 0 (`tnextSelf`); at 32 it is
model/Chain.lean's `append_last` from the old tail (`tlLast`). The
blocker was on no list (`blk_not_listed`), so the new list is
duplicate-free and disjoint from the others, and its back link is the
old tail (`tprevSelf`), which is the mirror. It leaves `enrolling`,
`emptyWin` and `transit` and enters `appended`, `cntLow`, `priStale`
and `tailStale`: the count, the level and the tail are behind by the
link until 36, 34 and 33. The one carrier it was in transit it now is
as a sleeper (`carrier`'s two sides trade).

The other CPUs' clauses (`CpuOK.sameK`, `CpuOK.afterLink`): one in a
chain section for another lock reads another turnstile's words
(`tsActive` and `ltsInj`), and a thread it holds that is on a list is
on another turnstile's list, so not the old tail whose link 32 writes.
One clause escapes that: `lastOne`, at pcs 74 to 77, where a waker has
handed back the last sleeper's turnstile and `tsActive` no longer
speaks. That its turnstile is not the blocker's is `lastKeeps` at 30
(`no_last_ts`) and the level's old tail at 32.

* `step_32` and `step_33` are proved. At 32 the level is not empty, so
  a waker at 74 to 77, all of whose levels are empty, has another
  turnstile.
* `step_30` is proved by `no_last_ts`: no CPU at pcs 74 to 77 has the
  blocker's turnstile. That is `CpuOK`'s `lastKeeps` (added by T.4b,
  PLAN.md): the last sleeper keeps the turnstile it is given back. A
  blocker at 30 whose lock named the waker's turnstile would have its
  own thread as that lock's one carrier (the levels are empty, and no
  other CPU is in the lock's section), naming the same turnstile as
  the woken thread, which `ownInj` forbids.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace Concurrency.Turnstile2
open Model

variable {n : Nat} {s : Sys n}

/-! ## The witness after a link -/

/-- `W` with `x` appended to list `i`. -/
def wlink (W : Nat → List Nat) (i x : Nat) : Nat → List Nat :=
  fun j => if j = i then W i ++ [x] else W j

theorem wlink_self (W : Nat → List Nat) (i x : Nat) : wlink W i x i = W i ++ [x] := by
  simp [wlink]

theorem wlink_ne {W : Nat → List Nat} {i x j : Nat} (h : j ≠ i) : wlink W i x j = W j := by
  simp [wlink, h]

theorem mem_wlink {W : Nat → List Nat} {i x j τ : Nat} :
    τ ∈ wlink W i x j ↔ τ ∈ W j ∨ (j = i ∧ τ = x) := by
  unfold wlink
  by_cases e : j = i
  · subst e; simp
  · simp [e]

theorem idx_eq {a b p q : Nat} (hp : p < NPRIO) (hq : q < NPRIO)
    (e : a * NPRIO + p = b * NPRIO + q) : a = b ∧ p = q := by
  simp only [NPRIO] at *; omega

theorem total_four (W : Nat → List Nat) (u : Nat) : total W u =
    (W (u * NPRIO)).length + (W (u * NPRIO + 1)).length + (W (u * NPRIO + 2)).length +
      (W (u * NPRIO + 3)).length := by
  simp [total, NPRIO, List.range, List.range.loop] <;> omega

theorem total_wlink (W : Nat → List Nat) {u p : Nat} (x v : Nat) (hp : p < NPRIO) :
    total (wlink W (u * NPRIO + p) x) v = total W v + if v = u then 1 else 0 := by
  have key : ∀ j, j < NPRIO → (wlink W (u * NPRIO + p) x (v * NPRIO + j)).length =
      (W (v * NPRIO + j)).length + if v = u ∧ j = p then 1 else 0 := by
    intro j hj
    unfold wlink
    by_cases e : v = u ∧ j = p
    · obtain ⟨rfl, rfl⟩ := e; simp
    · have : v * NPRIO + j ≠ u * NPRIO + p := fun e' => e (idx_eq hj hp e')
      simp [this, e]
  have h0 := key 0 (by decide); have h1 := key 1 (by decide)
  have h2 := key 2 (by decide); have h3 := key 3 (by decide)
  simp only [Nat.add_zero] at h0
  rw [total_four, total_four, h0, h1, h2, h3]
  by_cases e : v = u
  · subst e
    have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by simp only [NPRIO] at hp; omega
    rcases this with rfl | rfl | rfl | rfl <;> simp <;> omega
  · simp [e]

theorem total_wlinkP (W : Nat → List Nat) {c : Cpu} (x : Nat) (hp : c.l "p" < NPRIO) :
    total (wlink W (iP c) x) (c.l "ts") = total W (c.l "ts") + 1 := by
  have := total_wlink W x (c.l "ts") (u := c.l "ts") hp
  simp only [↓reduceIte] at this
  exact this

theorem total_wlinkN (W : Nat → List Nat) {c : Cpu} (x : Nat) {v : Nat} (hp : c.l "p" < NPRIO)
    (hv : v ≠ c.l "ts") : total (wlink W (iP c) x) v = total W v := by
  have := total_wlink W x v (u := c.l "ts") hp
  simp only [hv, ↓reduceIte, Nat.add_zero] at this
  exact this

theorem split_last {l1 l2 L : List Nat} {b x : Nat} (e : l1 ++ b :: l2 = L ++ [x]) :
    (l1 = L ∧ b = x ∧ l2 = []) ∨ ∃ l2', l2 = l2' ++ [x] ∧ L = l1 ++ b :: l2' := by
  rcases List.eq_nil_or_concat l2 with rfl | ⟨L', y, rfl⟩
  · obtain ⟨h1, h2⟩ := List.append_inj' e rfl
    simp at h2
    exact Or.inl ⟨h1, h2, rfl⟩
  · have e' : (l1 ++ b :: L') ++ [y] = L ++ [x] := by simpa using e
    obtain ⟨h1, h2⟩ := List.append_inj' e' rfl
    simp at h2; subst h2
    exact Or.inr ⟨L', by simp, h1.symm⟩

theorem nodup_snoc {L : List Nat} {x : Nat} (hx : x ∉ L) (hL : L.Nodup) : (L ++ [x]).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    simp only [List.cons_append]
    rw [List.nodup_cons]
    refine ⟨?_, ih (fun h => hx (List.mem_cons.2 (Or.inr h))) hL.2⟩
    intro h
    rcases List.mem_append.1 h with h | h
    · exact hL.1 h
    · simp at h; exact hx (List.mem_cons.2 (Or.inl h.symm))

/-! ## The lists after the link -/

section link

variable {W : Nat → List Nat}

set_option hygiene false in
/-- A role the blocker plays neither before nor after its link is the
same of every CPU. -/
macro "k_role " fs:Lean.Parser.Tactic.simpLemma,* : tactic =>
  `(tactic| (intro c x
             by_cases hck : c = k
             · rw [hck]; simp only [$fs,*, hk2]
               constructor <;> intro hh <;> omega
             · rw [hcpu c hck]))

set_option maxHeartbeats 4000000 in
/-- `ListsOK` after the link at 30 or 32, with the blocker's thread
appended to its level. The step gives the new chain of the level
(`hch`) and says it changes `head` only there and `tnext` only off
the other lists. -/
theorem ListsOK.link (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c))
    (k : Fin n) (hp : (s.cpu k).pc = 30 ∨ (s.cpu k).pc = 32) (s' : Sys n)
    (hg : ∀ w i, w ≠ "head" → w ≠ "tnext" → s'.g w i = s.g w i)
    (hhd : ∀ i, i ≠ iP (s.cpu k) → s'.g "head" i = s.g "head" i)
    (htn : ∀ a, a ∉ W (iP (s.cpu k)) → s'.g "tnext" a = s.g "tnext" a)
    (hn0 : s'.g "tnext" 0 = 0)
    (hch : Chain (Nxt s'.g) (s'.g "head" (iP (s.cpu k))) (W (iP (s.cpu k)) ++ [k.val + 1]))
    (hcpu : ∀ c, c ≠ k → s'.cpu c = s.cpu c)
    (hk1 : (s'.cpu k).pc = (s.cpu k).pc + 1) (hk2 : (s'.cpu k).l = (s.cpu k).l) :
    ListsOK s' (wlink W (iP (s.cpu k)) (k.val + 1)) := by
  -- the words
  have et : ∀ i, s'.g "tail" i = s.g "tail" i := fun i => hg _ i (by decide) (by decide)
  have ep : ∀ i, s'.g "tprev" i = s.g "tprev" i := fun i => hg _ i (by decide) (by decide)
  have eq : ∀ i, s'.g "tpri" i = s.g "tpri" i := fun i => hg _ i (by decide) (by decide)
  have eo : ∀ i, s'.g "on" i = s.g "on" i := fun i => hg _ i (by decide) (by decide)
  have el : ∀ i, s'.g "lts" i = s.g "lts" i := fun i => hg _ i (by decide) (by decide)
  have ec : ∀ i, s'.g "cnt" i = s.g "cnt" i := fun i => hg _ i (by decide) (by decide)
  have eso : ∀ i, s'.g "sobj" i = s.g "sobj" i := fun i => hg _ i (by decide) (by decide)
  have es : ∀ i, s'.g "ts" i = s.g "ts" i := fun i => hg _ i (by decide) (by decide)
  have est : ∀ i, s'.g "state" i = s.g "state" i := fun i => hg _ i (by decide) (by decide)
  -- the state at the link
  have hid := h.ids k
  have hpc : 30 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 32 := by omega
  have hself : (s.cpu k).l "self" = k.val + 1 := by rw [(hC k).self (by omega), hid]
  obtain ⟨hts, hT0⟩ := (hC k).tsActive (by omega)
  have hpr := (hC k).pRange (by omega)
  have honk : s.g "on" (k.val + 1) = (s.cpu k).l "l" := by
    have := (hC k).onSelf (by omega); rw [hid] at this; exact this
  have hna : ¬ appended (s.cpu k) := by unfold appended; omega
  have hns : ¬ sleeping (s.cpu k) := by unfold sleeping; omega
  have hnl := blk_not_listed hL hC hna hns
  have hkin : inCrit (s.cpu k) := by unfold inCrit; omega
  have hsame : ∀ c, inCrit (s.cpu c) → (s.cpu c).l "l" = (s.cpu k).l "l" → c = k :=
    fun c hc e => h.sameLock hC c k hc hkin e
  have hown : ∀ l, s.g "lts" l = (s.cpu k).l "ts" → l = (s.cpu k).l "l" := fun l e =>
    (hL.ltsInj _ _ (by rw [hts]; exact hT0) (hts.trans e.symm)).symm
  have hI : iP (s.cpu k) = (s.cpu k).l "ts" * NPRIO + (s.cpu k).l "p" := rfl
  -- membership: the blocker's thread joins its lock's sleepers
  have hmem : ∀ l τ, member s' (wlink W (iP (s.cpu k)) (k.val + 1)) l τ ↔
      member s W l τ ∨ (l = (s.cpu k).l "l" ∧ τ = k.val + 1) := by
    intro l τ
    unfold member
    rw [el]
    constructor
    · rintro ⟨p, hp', hm⟩
      rcases mem_wlink.1 hm with hm | ⟨e, e'⟩
      · exact Or.inl ⟨p, hp', hm⟩
      · rw [hI] at e
        exact Or.inr ⟨hown l (idx_eq hp' hpr e).1, e'⟩
    · rintro (⟨p, hp', hm⟩ | ⟨rfl, rfl⟩)
      · exact ⟨p, hp', mem_wlink.2 (Or.inl hm)⟩
      · exact ⟨_, hpr, mem_wlink.2 (Or.inr ⟨by rw [hts, hI], rfl⟩)⟩
  -- the roles
  have rTail : ∀ c i, tailStale (s.cpu c) i → tailStale (s'.cpu c) i := by
    intro c i hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold tailStale at hc; omega
    · rw [hcpu c hck]; exact hc
  have rTailK : tailStale (s'.cpu k) (iP (s.cpu k)) := by
    unfold tailStale iP; rw [hk2]; left; exact ⟨rfl, by omega⟩
  have rPrev : ∀ c b, prevStale (s'.cpu c) b ↔ prevStale (s.cpu c) b := by k_role prevStale
  have rPri : ∀ c τ, priStale (s.cpu c) τ → priStale (s'.cpu c) τ := by
    intro c τ hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold priStale at hc; omega
    · rw [hcpu c hck]; exact hc
  have rPriK : priStale (s'.cpu k) (k.val + 1) := by
    unfold priStale; rw [hk2]; left; exact ⟨hself, by omega⟩
  have rEnr : ∀ c τ, enrolling (s.cpu c) τ → τ ≠ k.val + 1 → enrolling (s'.cpu c) τ := by
    intro c τ hc hτ
    by_cases hck : c = k
    · rw [hck] at hc; exact absurd (hc.1.symm.trans hself) hτ
    · rw [hcpu c hck]; exact hc
  have rUnl : ∀ c τ, unlinked (s'.cpu c) τ ↔ unlinked (s.cpu c) τ := by k_role unlinked, moving
  have rLow : ∀ c l, cntLow (s.cpu c) l → cntLow (s'.cpu c) l := by
    intro c l hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold cntLow at hc; omega
    · rw [hcpu c hck]; exact hc
  have rLowK : ∀ l, cntLow (s'.cpu k) l ↔ l = (s.cpu k).l "l" := by
    intro l; unfold cntLow; rw [hk2]
    constructor
    · rintro ⟨e, -⟩; exact e.symm
    · rintro rfl; exact ⟨rfl, by omega⟩
  have rHigh : ∀ c l, cntHigh (s'.cpu c) l ↔ cntHigh (s.cpu c) l := by k_role cntHigh, moving
  have rEmpty : ∀ c l, emptyWin (s.cpu c) l → l ≠ (s.cpu k).l "l" → emptyWin (s'.cpu c) l := by
    intro c l hc hl
    by_cases hck : c = k
    · rw [hck] at hc; exact absurd hc.1.symm hl
    · rw [hcpu c hck]; exact hc
  have rSwap : ∀ c l, swapWin (s'.cpu c) l ↔ swapWin (s.cpu c) l := by k_role swapWin
  have rSobj : ∀ c u, sobjWin (s'.cpu c) u ↔ sobjWin (s.cpu c) u := by k_role sobjWin
  have htrK : transit (s.cpu k) ((s.cpu k).l "l") (k.val + 1) := by
    unfold transit; exact ⟨rfl, Or.inl ⟨by omega, hself⟩⟩
  have trK : ∀ l τ, transit (s.cpu k) l τ → l = (s.cpu k).l "l" ∧ τ = k.val + 1 := by
    intro l τ htr
    unfold transit moving at htr
    obtain ⟨e, htr⟩ := htr
    rcases htr with ⟨-, e'⟩ | ⟨h', -⟩ | ⟨h', -⟩
    · exact ⟨e.symm, e'.symm.trans hself⟩
    · omega
    · omega
  have ntrK : ∀ l τ, ¬ transit (s'.cpu k) l τ := by
    intro l τ htr
    unfold transit moving at htr
    obtain ⟨-, htr⟩ := htr
    rcases htr with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ <;> omega
  have rPop : ∀ c, popping (s'.cpu c) ∨ moving (s'.cpu c) ∨ sleeping (s'.cpu c) ∨
      (s'.cpu c).pc = 88 → s'.cpu c = s.cpu c := by
    intro c hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold popping moving sleeping at hc; omega
    · exact hcpu c hck
  have rPop' : ∀ c, popping (s.cpu c) ∨ moving (s.cpu c) ∨ sleeping (s.cpu c) ∨
      (s.cpu c).pc = 88 → s'.cpu c = s.cpu c := by
    intro c hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold popping moving sleeping at hc; omega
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
  have hcar : ∀ l τ, carrier s' (wlink W (iP (s.cpu k)) (k.val + 1)) l τ ↔ carrier s W l τ := by
    intro l τ
    unfold carrier
    rw [hmem, es, el]
    constructor
    · rintro ⟨h1, e⟩
      refine ⟨?_, e⟩
      rcases h1 with (hm | ⟨rfl, rfl⟩) | ⟨c, hc⟩
      · exact Or.inl hm
      · exact Or.inr ⟨k, htrK⟩
      · by_cases hck : c = k
        · rw [hck] at hc; exact absurd hc (ntrK _ _)
        · rw [hcpu c hck] at hc; exact Or.inr ⟨c, hc⟩
    · rintro ⟨h1, e⟩
      refine ⟨?_, e⟩
      rcases h1 with hm | ⟨c, hc⟩
      · exact Or.inl (Or.inl hm)
      · by_cases hck : c = k
        · rw [hck] at hc; obtain ⟨rfl, rfl⟩ := trK _ _ hc; exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr ⟨c, by rw [hcpu c hck]; exact hc⟩
  have hlowL : ∀ c, ¬ cntLow (s.cpu c) ((s.cpu k).l "l") := by
    intro c hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold cntLow at hc; omega
    · exact hck (hsame c (inCrit_of_cntLow hc) hc.1)
  have hhighL : ∀ c, ¬ cntHigh (s.cpu c) ((s.cpu k).l "l") := by
    intro c hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold cntHigh moving at hc; omega
    · exact hck (hsame c (inCrit_of_cntHigh hc) hc.1)
  exact {
    chain := fun i => by
      by_cases e : i = iP (s.cpu k)
      · rw [e, wlink_self]; exact hch
      · rw [wlink_ne e, hhd i e]
        exact (hL.chain i).congr_on (fun a ha b => by
          have : a ∉ W (iP (s.cpu k)) := fun ha' => e (hL.disj _ _ _ ha ha')
          simp only [Nxt, htn a this])
    nodup := fun i => by
      by_cases e : i = iP (s.cpu k)
      · rw [e, wlink_self]; exact nodup_snoc (hnl _) (hL.nodup _)
      · rw [wlink_ne e]; exact hL.nodup i
    disj := fun i i' τ h1 h2 => by
      rcases mem_wlink.1 h1 with h1 | ⟨e1, e1'⟩ <;> rcases mem_wlink.1 h2 with h2 | ⟨e2, e2'⟩
      · exact hL.disj i i' τ h1 h2
      · exact absurd (e2' ▸ h1) (hnl i)
      · exact absurd (e1' ▸ h2) (hnl i')
      · exact e1.trans e2.symm
    tail := fun i hst => by
      rw [et]
      by_cases e : i = iP (s.cpu k)
      · exact (hst k (by rw [e]; exact rTailK)).elim
      · rw [wlink_ne e]; exact hL.tail i (fun c hc => hst c (rTail c i hc))
    mirror := fun i l1 b l2 e hst => by
      rw [ep]
      by_cases ei : i = iP (s.cpu k)
      · rw [ei, wlink_self] at e
        rcases split_last e.symm with ⟨rfl, rfl, -⟩ | ⟨l2', -, e'⟩
        · have htp := (hC k).tprevSelf (by omega); rw [hid] at htp; rw [htp]
          rcases hp with hp | hp
          · obtain ⟨h0, hw⟩ := (hC k).tl0 hp; rw [h0, hw]; rfl
          · obtain ⟨-, hw⟩ := (hC k).tlLast hp; rw [hw]; rfl
        · exact hL.mirror _ l1 b l2' e' (fun c hc => hst c ((rPrev c b).2 hc))
      · rw [wlink_ne ei] at e
        exact hL.mirror i l1 b l2 e (fun c hc => hst c ((rPrev c b).2 hc))
    memPri := fun l p τ hp' hl hm hst => by
      rw [el] at hl hm; rw [eq]
      rcases mem_wlink.1 hm with hm | ⟨-, rfl⟩
      · exact hL.memPri l p τ hp' hl hm (fun c hc => hst c (rPri c τ hc))
      · exact (hst k rPriK).elim
    memOn := fun l τ hl hm => by
      rw [el] at hl; rw [eo]
      rcases (hmem l τ).1 hm with hm | ⟨rfl, rfl⟩
      · exact hL.memOn l τ hl hm
      · exact honk
    onMem := fun τ hon hu he => by
      rw [eo] at hon ⊢
      by_cases ex : τ = k.val + 1
      · subst ex
        rw [honk, el, hts]
        exact ⟨hT0, (hmem _ _).2 (Or.inr ⟨rfl, rfl⟩), fun hh => (hh k rPriK).elim⟩
      · have hu' : ∀ c, ¬ unlinked (s.cpu c) τ := fun c hc => hu c ((rUnl c τ).2 hc)
        have he' : ∀ c, ¬ enrolling (s.cpu c) τ := fun c hc => he c (rEnr c τ hc ex)
        obtain ⟨h1, h2, h3⟩ := hL.onMem τ hon hu' he'
        rw [el, eq]
        refine ⟨h1, (hmem _ _).2 (Or.inl h2), fun hh => ?_⟩
        obtain ⟨h4, h5⟩ := h3 (fun c hc => hh c (rPri c τ hc))
        exact ⟨h4, mem_wlink.2 (Or.inl h5)⟩
    mem := fun l τ hl hm => by
      rw [el] at hl
      rcases (hmem l τ).1 hm with hm | ⟨rfl, rfl⟩
      · obtain ⟨c, ec', hll, ha, hb⟩ := hL.mem l τ hl hm
        have hck : s'.cpu c = s.cpu c := by
          by_cases hck : c = k
          · rw [hck] at ha; exact (ha.elim hna hns).elim
          · exact hcpu c hck
        refine ⟨c, ec', by rw [hck]; exact hll, by rw [hck]; exact ha, ?_⟩
        rw [hck, est]; exact hb
      · refine ⟨k, rfl, by rw [hk2], Or.inl (by unfold appended; omega), fun hh => ?_⟩
        exfalso; unfold sleeping at hh; omega
    spinMem := fun c hs hb => by
      have q := rPop c (Or.inr (Or.inr (Or.inl hs)))
      rw [q] at hs; rw [est] at hb
      rcases hL.spinMem c hs hb with ⟨i, hi⟩ | ⟨c', hp', e⟩ | ⟨c', hm, e⟩
      · exact Or.inl ⟨i, mem_wlink.2 (Or.inl hi)⟩
      · have q := rPop' c' (Or.inl hp')
        exact Or.inr (Or.inl ⟨c', by rw [q]; exact hp', by rw [q]; exact e⟩)
      · have q := rPop' c' (Or.inr (Or.inl hm))
        exact Or.inr (Or.inr ⟨c', by rw [q]; exact hm, by rw [q]; exact e⟩)
    popSpin := fun c hpp => by
      have q := rPop c (Or.inl hpp)
      rw [q] at hpp ⊢
      obtain ⟨c', e, hs⟩ := hL.popSpin c hpp
      exact ⟨c', e, by rw [rPop' c' (Or.inr (Or.inr (Or.inl hs)))]; exact hs⟩
    popNot := fun c hpp i => by
      have q := rPop c (Or.inl hpp)
      rw [q] at hpp ⊢
      intro hm
      rcases mem_wlink.1 hm with hm | ⟨-, e⟩
      · exact hL.popNot c hpp i hm
      · exact blk_not_popped hL hns c hpp e
    popU := fun c c' h1 h2 e => by
      have q1 := rPop c (Or.inl h1)
      have q2 := rPop c' (Or.inl h2)
      rw [q1] at h1 e; rw [q2] at h2 e
      exact hL.popU c c' h1 h2 e
    movNot := fun c hm i => by
      have q := rPop c (Or.inr (Or.inl hm))
      rw [q] at hm ⊢
      intro hm'
      rcases mem_wlink.1 hm' with hm' | ⟨-, e⟩
      · exact hL.movNot c hm i hm'
      · exact blk_not_moved hL hns c hm e
    movSpin := fun c hm => by
      have q := rPop c (Or.inr (Or.inl hm))
      rw [q] at hm ⊢
      obtain ⟨hb, c', e, hs, hl⟩ := hL.movSpin c hm
      rw [est]
      exact ⟨hb, c', e, by rw [rPop' c' (Or.inr (Or.inr (Or.inl hs)))]; exact ⟨hs, hl⟩⟩
    cntOK := fun l hl hlo hhi => by
      rw [el] at hl ⊢; rw [ec]
      by_cases e : l = (s.cpu k).l "l"
      · exact (hlo k ((rLowK l).2 e)).elim
      · have hne : s.g "lts" l ≠ (s.cpu k).l "ts" := fun e' => e (hown l e')
        rw [total_wlinkN W _ hpr hne]
        exact hL.cntOK l hl (fun c hc => hlo c (rLow c l hc)) (fun c hc => hhi c ((rHigh c l).2 hc))
    cntLowOK := fun c l hc => by
      rw [el, ec]
      by_cases hck : c = k
      · rw [hck] at hc
        have e := (rLowK l).1 hc
        rw [e, hts, total_wlinkP W _ hpr]
        have := hL.cntOK _ (by rw [hts]; exact hT0) hlowL hhighL
        rw [hts] at this; rw [this]
      · rw [hcpu c hck] at hc
        have hne : s.g "lts" l ≠ (s.cpu k).l "ts" := fun e =>
          hck (hsame c (inCrit_of_cntLow hc) (hc.1.trans (hown l e)))
        rw [total_wlinkN W _ hpr hne]
        exact hL.cntLowOK c l hc
    cntHighOK := fun c l hc => by
      rw [el, ec]
      have hck : c ≠ k := by
        intro e; rw [e] at hc; unfold cntHigh moving at hc; omega
      rw [hcpu c hck] at hc
      have hne : s.g "lts" l ≠ (s.cpu k).l "ts" := fun e =>
        hck (hsame c (inCrit_of_cntHigh hc) (hc.1.trans (hown l e)))
      rw [total_wlinkN W _ hpr hne]
      exact hL.cntHighOK c l hc
    actNE := fun l hl hw => by
      rw [el] at hl ⊢
      by_cases e : s.g "lts" l = (s.cpu k).l "ts"
      · rw [e, total_wlinkP W _ hpr]; omega
      · rw [total_wlinkN W _ hpr e]
        have hl' : l ≠ (s.cpu k).l "l" := fun e' => e (by rw [e']; exact hts)
        exact hL.actNE l hl (fun c hc => hw c (rEmpty c l hc hl'))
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
      have hne' : u * NPRIO + p ≠ iP (s.cpu k) := fun e => hne (idx_eq hp' hpr (e.trans hI)).1
      rw [wlink_ne hne', et]; exact hi.1 p hp'
    ownInj := fun τ τ' h1 h2 hne hsw => by
      rw [es, es]
      exact hL.ownInj τ τ' ((rLive τ).1 h1) ((rLive τ').1 h2) hne (fun c hc => hsw c (by
        rw [rPop' c (Or.inr (Or.inr (Or.inr hc.1)))]; exact hc))
    ownLiveT := fun τ hl => by
      rw [es]; exact (rLive _).2 (hL.ownLiveT τ ((rLive τ).1 hl))
    ltsLive := fun l hl => by
      rw [el] at hl ⊢; exact (rLive _).2 (hL.ltsLive l hl)
    ltsInj := fun l1 l2 hl e12 => by
      rw [el, el] at e12; rw [el] at hl; exact hL.ltsInj l1 l2 hl e12
    dead := by rw [hn0, es, eo]; exact ⟨rfl, hL.dead.2⟩
    ownDead := fun τ hl => by
      rw [es, eo]; exact hL.ownDead τ (fun hh => hl ((rLive τ).2 hh))
    ltsDead := fun l hl => by rw [el]; exact hL.ltsDead l hl
    zero := fun p hp' => by
      have : p ≠ iP (s.cpu k) := by
        rw [hI]; simp only [NPRIO] at hp' ⊢; omega
      rw [wlink_ne this]; exact hL.zero p hp' }

end link

/-! ## The other CPUs' clauses after the link -/

/-- `CpuOK` across a step that changes `head` and `tnext` where the
CPU's clauses do not read them and grows the witness where they read
it only for membership. -/
theorem CpuOK.sameK {g g' : Store} {W W' : Nat → List Nat} {c : Cpu} (h : CpuOK g W c)
    (hg : ∀ w i, w ≠ "head" → w ≠ "tnext" → g' w i = g w i)
    (hW : ∀ i τ, τ ∈ W i → τ ∈ W' i)
    (hn : (27 ≤ c.pc ∧ c.pc ≤ 40) → g' "tnext" (c.id + 1) = g "tnext" (c.id + 1))
    (hT : ((61 ≤ c.pc ∧ c.pc ≤ 63) ∨ (104 ≤ c.pc ∧ c.pc ≤ 108) ∨ (114 ≤ c.pc ∧ c.pc ≤ 119)) →
      g' "tnext" (c.l "t") = g "tnext" (c.l "t"))
    (hH : (55 ≤ c.pc ∧ c.pc ≤ 86) → ∀ j, j ≤ c.l "q" →
      g' "head" (c.l "ts" * NPRIO + j) = g "head" (c.l "ts" * NPRIO + j))
    (hP : ((30 ≤ c.pc ∧ c.pc ≤ 40) ∨ (117 ≤ c.pc ∧ c.pc ≤ 121)) → W' (iP c) = W (iP c))
    (hQ : (107 ≤ c.pc ∧ c.pc ≤ 112) → W' (iQ c) = W (iQ c))
    (h7 : (74 ≤ c.pc ∧ c.pc ≤ 77) → ∀ j, j < NPRIO →
      W' (c.l "ts" * NPRIO + j) = W (c.l "ts" * NPRIO + j)) :
    CpuOK g' W' c := by
  have et : ∀ i, g' "tail" i = g "tail" i := fun i => hg _ i (by decide) (by decide)
  have ep : ∀ i, g' "tprev" i = g "tprev" i := fun i => hg _ i (by decide) (by decide)
  have eq : ∀ i, g' "tpri" i = g "tpri" i := fun i => hg _ i (by decide) (by decide)
  have eo : ∀ i, g' "on" i = g "on" i := fun i => hg _ i (by decide) (by decide)
  have el : ∀ i, g' "lts" i = g "lts" i := fun i => hg _ i (by decide) (by decide)
  have ec : ∀ i, g' "cnt" i = g "cnt" i := fun i => hg _ i (by decide) (by decide)
  have es : ∀ i, g' "ts" i = g "ts" i := fun i => hg _ i (by decide) (by decide)
  have est : ∀ i, g' "state" i = g "state" i := fun i => hg _ i (by decide) (by decide)
  have ecu : ∀ i, g' "current" i = g "current" i := fun i => hg _ i (by decide) (by decide)
  have a1 : (27 ≤ c.pc ∧ c.pc ≤ 40) → g' "tnext" (c.id + 1) = 0 := fun hh => by
    rw [hn hh]; exact h.tnextSelf hh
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
  have a9 : (61 ≤ c.pc ∧ c.pc ≤ 63) → g' "tnext" (c.l "t") = c.l "n" := fun hh => by
    rw [hT (Or.inl hh)]; exact h.nNext hh
  have a10 : (c.pc = 64 ∨ (66 ≤ c.pc ∧ c.pc ≤ 69)) →
      g' "head" (iQ c) = c.l "n" ∧ c.l "pv" = 0 ∧ c.l "q" < NPRIO := fun hh => by
    rw [show iQ c = c.l "ts" * NPRIO + c.l "q" from rfl, hH (by omega) _ (Nat.le_refl _)]
    exact h.gapW hh
  have a11 : (74 ≤ c.pc ∧ c.pc ≤ 77) → g' "cnt" (c.l "ts") = 0 ∧
      ∀ j, j < NPRIO → W' (c.l "ts" * NPRIO + j) = [] := fun hh => by
    rw [ec]
    exact ⟨(h.lastOne hh).1, fun j hj => by rw [h7 hh j hj]; exact (h.lastOne hh).2 j hj⟩
  have a12 : (86 ≤ c.pc ∧ c.pc ≤ 88) → c.l "t" ≠ 0 ∧
      ∃ j, j < NPRIO ∧ c.l "t" ∈ W' (c.l "ts" * NPRIO + j) := fun hh => by
    obtain ⟨h1, j, hj, hm⟩ := h.partner hh
    exact ⟨h1, j, hj, hW _ _ hm⟩
  have a13 : ((103 ≤ c.pc ∧ c.pc ≤ 106) ∨ c.pc = 108) → c.l "t" ∈ W' (iQ c) := fun hh =>
    hW _ _ (h.inLevel hh)
  have a14 : ((104 ≤ c.pc ∧ c.pc ≤ 106) ∨ c.pc = 108) → g' "tnext" (c.l "t") = c.l "n" :=
    fun hh => by rw [hT (Or.inr (Or.inl (by omega)))]; exact h.nNext2 hh
  have a15 : (c.pc = 107 ∨ c.pc = 109 ∨ c.pc = 110 ∨ c.pc = 112) →
      Gap (W' (iQ c)) (c.l "pv") (c.l "n") := fun hh => by
    rw [hQ (by omega)]; exact h.gap hh
  have a16 : (114 ≤ c.pc ∧ c.pc ≤ 119) → g' "tnext" (c.l "t") = 0 := fun hh => by
    rw [hT (Or.inr (Or.inr hh))]; exact h.tnextT hh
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
      | (simp only [et, ep, eq, eo, el, ec, es, est, ecu]; assumption)

section after

variable {W : Nat → List Nat}

/-- A CPU in a chain section for another lock whose pc reads its
turnstile's words has another turnstile than the blocker's. -/
theorem other_ts (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c)) {k c : Fin n}
    (hk : inCrit (s.cpu k)) (hkt : s.g "lts" ((s.cpu k).l "l") = (s.cpu k).l "ts")
    (hk0 : (s.cpu k).l "ts" ≠ 0) (hck : c ≠ k)
    (hpc : (24 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 40) ∨ (54 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 74) ∨
      (78 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 91) ∨ (99 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 122)) :
    (s.cpu c).l "ts" ≠ (s.cpu k).l "ts" := by
  intro e
  obtain ⟨htc, -⟩ := (hC c).tsActive hpc
  have hl := hL.ltsInj _ _ (by rw [hkt]; exact hk0) (hkt.trans (e.symm.trans htc.symm))
  exact hck (h.sameLock hC c k (by unfold inCrit; omega) hk hl.symm)

set_option maxHeartbeats 4000000 in
/-- Every other CPU's clauses after the link at 30 or 32, given that
no CPU handing back a turnstile (pcs 74 to 77) has the blocker's. -/
theorem CpuOK.afterLink (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c))
    (k : Fin n) (hp : (s.cpu k).pc = 30 ∨ (s.cpu k).pc = 32)
    (h73 : ∀ c : Fin n, (74 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 77) → (s.cpu c).l "ts" ≠ (s.cpu k).l "ts")
    (c : Fin n) (hck : c ≠ k) (g' : Store)
    (hg : ∀ w i, w ≠ "head" → w ≠ "tnext" → g' w i = s.g w i)
    (hhd : ∀ i, i ≠ iP (s.cpu k) → g' "head" i = s.g "head" i)
    (htn : ∀ a, a ∉ W (iP (s.cpu k)) → g' "tnext" a = s.g "tnext" a) :
    CpuOK g' (wlink W (iP (s.cpu k)) (k.val + 1)) (s.cpu c) := by
  have hid := h.ids k
  have hidc := h.ids c
  have hkin : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hts, hT0⟩ := (hC k).tsActive (by omega)
  have hpr := (hC k).pRange (by omega)
  have hI : iP (s.cpu k) = (s.cpu k).l "ts" * NPRIO + (s.cpu k).l "p" := rfl
  have hot := fun hpc => other_ts h hL hC hkin hts hT0 hck hpc
  -- an index of another turnstile, at a level below NPRIO, is not the blocker's
  have hidx : ∀ u j, u ≠ (s.cpu k).l "ts" → j < NPRIO → u * NPRIO + j ≠ iP (s.cpu k) :=
    fun u j hu hj e => hu (idx_eq hj hpr (e.trans hI)).1
  -- a thread on another turnstile's list is not on the blocker's level
  have hoff : ∀ u j τ, u ≠ (s.cpu k).l "ts" → j < NPRIO → τ ∈ W (u * NPRIO + j) →
      τ ∉ W (iP (s.cpu k)) := fun u j τ hu hj hm hm' =>
    hidx u j hu hj (hL.disj _ _ _ hm hm')
  refine (hC c).sameK hg (fun i τ hm => mem_wlink.2 (Or.inl hm)) ?_ ?_ ?_ ?_ ?_ ?_
  · -- the CPU's own thread is on no list of the blocker's lock
    intro hh
    rw [hidc]
    refine htn _ (fun hm => ?_)
    have hmem : member s W ((s.cpu k).l "l") (c.val + 1) := ⟨_, hpr, by rw [hts]; exact hm⟩
    obtain ⟨c0, e0, hl0, -, -⟩ := hL.mem _ _ (by rw [hts]; exact hT0) hmem
    have : c0 = c := Fin.ext (by omega)
    subst this
    exact hck (h.sameLock hC c0 k (by unfold inCrit; omega) hkin hl0)
  · intro hh
    refine htn _ ?_
    by_cases h62 : 61 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 63
    · obtain ⟨ht0, hq, hhd'⟩ := (hC c).found (by omega)
      have hm : (s.cpu c).l "t" ∈ W (iQ (s.cpu c)) := by
        have := hL.chain (iQ (s.cpu c)); rw [hhd'] at this; exact this.head_mem ht0
      exact hoff _ _ _ (hot (by omega)) hq hm
    by_cases hmv : moving (s.cpu c)
    · intro hm; exact hL.movNot c hmv _ hm
    by_cases h117 : (s.cpu c).pc = 118
    · have hm := mem_of_getLast? ((hC c).last2 (Or.inl h117))
      exact hoff _ _ _ (hot (by omega)) ((hC c).pRange (by omega)) hm
    · have hm := (hC c).inLevel (by unfold moving at hmv; omega)
      exact hoff _ _ _ (hot (by omega)) ((hC c).qLt (by unfold moving at hmv; omega)) hm
  · -- the scans read their own turnstile's heads, at levels below NPRIO
    intro hh j hj
    have hq : (s.cpu c).l "q" < NPRIO := by
      by_cases h84 : (s.cpu c).pc ≤ 85
      · have := (hC c).dead
        by_cases e1 : (s.cpu c).pc = 55 ∨ (s.cpu c).pc = 58 ∨ (s.cpu c).pc = 81 ∨ (s.cpu c).pc = 84
        · exact (hC c).scanLt e1
        by_cases e2 : (s.cpu c).pc = 56 ∨ (s.cpu c).pc = 59 ∨ (s.cpu c).pc = 82 ∨ (s.cpu c).pc = 85
        · exact ((hC c).tHead e2).2
        by_cases e3 : (s.cpu c).pc = 57 ∨ (s.cpu c).pc = 83
        · exact ((hC c).tNone e3).2.2
        · exact (hC c).qLtW (by omega)
      · -- at 86 the partner is on a level at or past the scan's
        obtain ⟨-, j0, hj0, hm⟩ := (hC c).partner (by omega)
        refine Classical.byContradiction fun hn => ?_
        have h0 := (hC c).below hh j0 (by omega)
        have := hL.chain ((s.cpu c).l "ts" * NPRIO + j0)
        rw [h0] at this
        rw [this.zero] at hm; simp at hm
    have hu : (s.cpu c).l "ts" ≠ (s.cpu k).l "ts" := by
      by_cases e : 74 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 77
      · exact h73 c e
      · exact hot (by omega)
    exact hhd _ (hidx _ _ hu (by omega))
  · intro hh
    have hu := hot (by omega)
    have hpc := (hC c).pRange (by omega)
    exact wlink_ne (hidx _ _ hu hpc)
  · intro hh
    have hu := hot (by omega)
    have hq := (hC c).qLt (by omega)
    exact wlink_ne (hidx _ _ hu hq)
  · intro hh j hj
    exact wlink_ne (hidx _ _ (h73 c hh) hj)

end after

/-! ## The link (pcs 30 and 32) -/

set_option hygiene false in
/-- The blocker's own clauses after its link. -/
macro "k_own " hp:ident : tactic =>
  `(tactic| (have hq := hC k
             cases hq
             constructor <;> (try intro hh) <;>
               simp only [$hp:ident, upd_apply, Store.set_def, sleeping, popping, poppedT, iP, iQ,
                 chain, NLOCKS, NCHAIN, NPRIO, BLOCKED, WAKING, RUNNING, emptyBelow,
                 wlink_self] at * <;>
               simp_all <;> omega))

/-- No CPU handing back a turnstile (pcs 74 to 77) has the turnstile of
a blocker at 30. If it had, the blocker's lock's levels would be empty
(`lastOne`), and no other CPU is in the lock's section, so the lock's
one carrier (`carry`) is the blocker's own thread, naming the
turnstile; the woken thread names it too (`lastKeeps`), and the two
are live, distinct and in no swap, which `ownInj` forbids. -/
theorem no_last_ts (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (hp : (s.cpu k).pc = 30) :
    ∀ c : Fin n, (74 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 77) → (s.cpu c).l "ts" ≠ (s.cpu k).l "ts" := by
  intro c hc e
  have hid := h.ids k
  have hkin : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hts, hT0⟩ := (hC k).tsActive (by omega)
  have hsw : ∀ c', ¬ swapWin (s.cpu c') ((s.cpu k).l "l") := fun c' ⟨hl, h87⟩ => by
    have := h.sameLock hC c' k (by unfold inCrit; omega) hkin hl
    subst this; omega
  obtain ⟨τ, ⟨hτm, hτts⟩, -⟩ := hL.carry _ (by rw [hts]; exact hT0) hsw
  -- the carrier is the blocker's thread
  have hτ : τ = k.val + 1 := by
    rcases hτm with ⟨p, hp', hm⟩ | ⟨c'', hl, hwin⟩
    · rw [hts, ← e, ((hC c).lastOne hc).2 p hp'] at hm; simp at hm
    · have hin : inCrit (s.cpu c'') := by unfold inCrit; unfold moving at hwin; omega
      have := h.sameLock hC c'' k hin hkin hl
      subst this
      have hself := (hC c'').self (by omega)
      rcases hwin with ⟨-, hw⟩ | ⟨hw, -⟩ | ⟨hw, -⟩
      · rw [← hw, hself, hid]
      · omega
      · unfold moving at hw; omega
  subst hτ
  -- the woken thread is another CPU's, asleep
  have hpop : popping (s.cpu c) := by unfold popping; omega
  have hpt : poppedT (s.cpu c) = (s.cpu c).l "t" := by
    have : ¬ (81 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 89) := by omega
    simp [poppedT, this]
  obtain ⟨cw, ecw, hsl⟩ := hL.popSpin c hpop
  rw [hpt] at ecw
  have hne : (s.cpu c).l "t" ≠ k.val + 1 := fun e' => by
    have : cw = k := Fin.ext (by omega)
    subst this; unfold sleeping at hsl; omega
  have hlw : live s ((s.cpu c).l "t") := ⟨cw, ecw, by unfold sleeping at hsl; omega⟩
  have hlk : live s (k.val + 1) := ⟨k, rfl, by omega⟩
  have hna : ¬ appended (s.cpu k) := by unfold appended; omega
  have hns : ¬ sleeping (s.cpu k) := by unfold sleeping; omega
  refine hL.ownInj _ _ hlw hlk hne (fun c3 ⟨h87, hsw3⟩ => ?_)
    (((hC c).lastKeeps hc).trans (e.trans (hts.symm.trans hτts.symm)))
  rcases hsw3 with ⟨-, ht3⟩ | ⟨hw3, -⟩
  · -- the swap's partner is on a list, and the blocker's thread is not
    obtain ⟨-, j, -, hm⟩ := (hC c3).partner (by omega)
    rw [ht3] at hm
    exact blk_not_listed hL hC hna hns _ hm
  · -- the swap's woken thread is asleep, and the blocker is not
    have hpop3 : popping (s.cpu c3) := by unfold popping; omega
    obtain ⟨c4, e4, hsl4⟩ := hL.popSpin c3 hpop3
    have : poppedT (s.cpu c3) = (s.cpu c3).l "w" := by simp [poppedT, h87]
    rw [this, hw3] at e4
    have : c4 = k := Fin.ext (by omega)
    subst this; unfold sleeping at hsl4; omega

set_option maxHeartbeats 4000000 in
/-- The head store of an empty level: the blocker's thread is the
level's one sleeper. -/
theorem step_30 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 30) :
    Inv (step prog s k v) := by
  have h73 := no_last_ts h hL hC k hp
  have hself : (s.cpu k).l "self" = k.val + 1 := by rw [(hC k).self (by omega), h.ids k]
  have hid := h.ids k
  have htnx : s.g "tnext" (k.val + 1) = 0 := by
    have := (hC k).tnextSelf (by omega); rw [hid] at this; exact this
  have hW0 := ((hC k).tl0 hp).2
  have hg : ∀ w i, w ≠ "head" → w ≠ "tnext" →
      s.g.set "head" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "p") (k.val + 1) w i = s.g w i :=
    fun w i hw _ => by simp [Store.set_def, hw]
  have hhd : ∀ i, i ≠ iP (s.cpu k) →
      s.g.set "head" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "p") (k.val + 1) "head" i =
        s.g "head" i := fun i hi => by
    have : ¬ (i = (s.cpu k).l "ts" * 4 + (s.cpu k).l "p") := hi
    simp [Store.set_def, this]
  have htn : ∀ a, a ∉ W (iP (s.cpu k)) →
      s.g.set "head" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "p") (k.val + 1) "tnext" a =
        s.g "tnext" a := fun a _ => by simp [Store.set_def]
  step_simp hp prog_eq
  rw [hself]
  refine Inv.frameL (W := wlink W (iP (s.cpu k)) (k.val + 1)) h k _ _ _ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · b_lock hp
  · simp [holding, hp, upd_apply]
  · refine ListsOK.link h hL hC k (Or.inl hp) _ hg hhd htn (by simp [Store.set_def]; exact hL.dead.1)
      ?_ (fun c hck => by simp only [upd_ne _ _ _ _ hck]) (by simp [hp]) (by simp)
    rw [hW0]
    have e1 : s.g.set "head" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "p") (k.val + 1) "head"
        (iP (s.cpu k)) = k.val + 1 := by simp [Store.set_def, iP, NPRIO]
    dsimp only
    rw [e1]
    exact .cons (by omega) (by simp [Nxt, Store.set_def, htnx]) .nil
  · clear hg hhd htn h73
    k_own hp
  · intro c hck
    exact CpuOK.afterLink h hL hC k (Or.inl hp) h73 c hck _ hg hhd htn

set_option maxHeartbeats 4000000 in
/-- The old tail's link: the blocker's thread follows it, the last of
its level. A CPU handing back a turnstile has all its levels empty,
and this one is not, so `step_30`'s hypothesis holds here. -/
theorem step_32 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 32) :
    Inv (step prog s k v) := by
  have hself : (s.cpu k).l "self" = k.val + 1 := by rw [(hC k).self (by omega), h.ids k]
  have hid := h.ids k
  have htnx : s.g "tnext" (k.val + 1) = 0 := by
    have := (hC k).tnextSelf (by omega); rw [hid] at this; exact this
  obtain ⟨htl0, htlast⟩ := (hC k).tlLast hp
  have htlm := mem_of_getLast? htlast
  have hna : ¬ appended (s.cpu k) := by unfold appended; omega
  have hns : ¬ sleeping (s.cpu k) := by unfold sleeping; omega
  have hxtl : k.val + 1 ≠ (s.cpu k).l "tl" := fun e =>
    blk_not_listed hL hC hna hns _ (by rw [e]; exact htlm)
  have hpr := (hC k).pRange (by omega)
  have h73 : ∀ c : Fin n, (74 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 77) →
      (s.cpu c).l "ts" ≠ (s.cpu k).l "ts" := fun c hc e => by
    have := ((hC c).lastOne hc).2 _ hpr
    rw [e] at this
    rw [show iP (s.cpu k) = (s.cpu k).l "ts" * NPRIO + (s.cpu k).l "p" from rfl, this] at htlm
    simp at htlm
  have hg : ∀ w i, w ≠ "head" → w ≠ "tnext" →
      s.g.set "tnext" ((s.cpu k).l "tl") (k.val + 1) w i = s.g w i :=
    fun w i _ hw => by simp [Store.set_def, hw]
  have hhd : ∀ i, i ≠ iP (s.cpu k) →
      s.g.set "tnext" ((s.cpu k).l "tl") (k.val + 1) "head" i = s.g "head" i :=
    fun i _ => by simp [Store.set_def]
  have htn : ∀ a, a ∉ W (iP (s.cpu k)) →
      s.g.set "tnext" ((s.cpu k).l "tl") (k.val + 1) "tnext" a = s.g "tnext" a := fun a ha => by
    have : a ≠ (s.cpu k).l "tl" := fun e => ha (by rw [e]; exact htlm)
    simp [Store.set_def, this]
  have htlx : ¬ ((s.cpu k).id + 1 = (s.cpu k).l "tl") := by rw [hid]; exact hxtl
  step_simp hp prog_eq
  rw [hself]
  refine Inv.frameL (W := wlink W (iP (s.cpu k)) (k.val + 1)) h k _ _ _ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · b_lock hp
  · simp [holding, hp, upd_apply]
  · refine ListsOK.link h hL hC k (Or.inr hp) _ hg hhd htn ?_ ?_
      (fun c hck => by simp only [upd_ne _ _ _ _ hck]) (by simp [hp]) (by simp)
    · have : ¬ ((0 : Nat) = (s.cpu k).l "tl") := fun e => htl0 e.symm
      simp [Store.set_def, this]; exact hL.dead.1
    · have := Chain.append_last (R' := Nxt (s.g.set "tnext" ((s.cpu k).l "tl") (k.val + 1)))
        (t := k.val + 1) (hL.chain (iP (s.cpu k))) (hL.nodup _) htlast
        (fun x _ hx b => by simp [Nxt, Store.set_def, hx]) (by simp [Nxt, Store.set_def])
        (by omega) (by simp [Nxt, Store.set_def, hxtl, htnx])
      have e1 : s.g.set "tnext" ((s.cpu k).l "tl") (k.val + 1) "head" (iP (s.cpu k)) =
          s.g "head" (iP (s.cpu k)) := by simp [Store.set_def]
      dsimp only; rw [e1]; exact this
  · clear hg hhd htn h73
    k_own hp
  · intro c hck
    exact CpuOK.afterLink h hL hC k (Or.inr hp) h73 c hck _ hg hhd htn

/-! ## The tail (pc 33) -/

section tailK

variable {W : Nat → List Nat}

set_option hygiene false in
/-- A role the blocker plays the same at 33 and 34 is the same of every
CPU. -/
macro "t_role " fs:Lean.Parser.Tactic.simpLemma,* : tactic =>
  `(tactic| (intro c x
             by_cases hck : c = k
             · rw [hck]; simp only [$fs,*, hk2]
               constructor <;> intro hh <;> omega
             · rw [hcpu c hck]))

set_option maxHeartbeats 4000000 in
/-- `ListsOK` after the tail store: the level's tail is its last
thread again, and `tailStale` closes. -/
theorem ListsOK.tailK (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c))
    (k : Fin n) (hp : (s.cpu k).pc = 33) (s' : Sys n)
    (hg : ∀ w i, w ≠ "tail" → s'.g w i = s.g w i)
    (htl : ∀ i, i ≠ iP (s.cpu k) → s'.g "tail" i = s.g "tail" i)
    (htlI : s'.g "tail" (iP (s.cpu k)) = k.val + 1)
    (hcpu : ∀ c, c ≠ k → s'.cpu c = s.cpu c)
    (hk1 : (s'.cpu k).pc = 34) (hk2 : (s'.cpu k).l = (s.cpu k).l) : ListsOK s' W := by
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
  have hid := h.ids k
  obtain ⟨hts, hT0⟩ := (hC k).tsActive (by omega)
  have hpr := (hC k).pRange (by omega)
  have hlast := (hC k).last (by omega)
  have hI : iP (s.cpu k) = (s.cpu k).l "ts" * NPRIO + (s.cpu k).l "p" := rfl
  -- the roles: all but `tailStale` the same
  have rTail : ∀ c i, i ≠ iP (s.cpu k) → tailStale (s.cpu c) i → tailStale (s'.cpu c) i := by
    intro c i hi hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold tailStale at hc
      rcases hc with ⟨e, -⟩ | ⟨-, -, hc⟩
      · exact absurd e.symm hi
      · omega
    · rw [hcpu c hck]; exact hc
  have rPrev : ∀ c b, prevStale (s'.cpu c) b ↔ prevStale (s.cpu c) b := by t_role prevStale
  have rPri : ∀ c τ, priStale (s'.cpu c) τ ↔ priStale (s.cpu c) τ := by t_role priStale
  have rEnr : ∀ c τ, enrolling (s'.cpu c) τ ↔ enrolling (s.cpu c) τ := by t_role enrolling
  have rUnl : ∀ c τ, unlinked (s'.cpu c) τ ↔ unlinked (s.cpu c) τ := by t_role unlinked, moving
  have rLow : ∀ c l, cntLow (s'.cpu c) l ↔ cntLow (s.cpu c) l := by t_role cntLow
  have rHigh : ∀ c l, cntHigh (s'.cpu c) l ↔ cntHigh (s.cpu c) l := by t_role cntHigh, moving
  have rEmpty : ∀ c l, emptyWin (s'.cpu c) l ↔ emptyWin (s.cpu c) l := by t_role emptyWin, moving
  have rTransit : ∀ c l τ, transit (s'.cpu c) l τ ↔ transit (s.cpu c) l τ := by
    intro c l τ
    by_cases hck : c = k
    · rw [hck]; simp only [transit, moving, hk2]
      constructor <;> intro hh <;> omega
    · rw [hcpu c hck]
  have rSwap : ∀ c l, swapWin (s'.cpu c) l ↔ swapWin (s.cpu c) l := by t_role swapWin
  have rSobj : ∀ c u, sobjWin (s'.cpu c) u ↔ sobjWin (s.cpu c) u := by t_role sobjWin
  have rPop : ∀ c, popping (s'.cpu c) ∨ moving (s'.cpu c) ∨ sleeping (s'.cpu c) ∨
      (s'.cpu c).pc = 88 → s'.cpu c = s.cpu c := by
    intro c hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold popping moving sleeping at hc; omega
    · exact hcpu c hck
  have rPop' : ∀ c, popping (s.cpu c) ∨ moving (s.cpu c) ∨ sleeping (s.cpu c) ∨
      (s.cpu c).pc = 88 → s'.cpu c = s.cpu c := by
    intro c hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold popping moving sleeping at hc; omega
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
      by_cases e : i = iP (s.cpu k)
      · rw [e, htlI, hlast, hid]; rfl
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
      by_cases hck : c = k
      · rw [hck] at hll ha hb ec'
        refine ⟨k, ec', by rw [hk2]; exact hll,
          Or.inl (by unfold appended; omega), fun hh => ?_⟩
        exfalso; unfold sleeping at hh; omega
      · refine ⟨c, ec', by rw [hcpu c hck]; exact hll, by rw [hcpu c hck]; exact ha, ?_⟩
        rw [hcpu c hck, est]; exact hb
    spinMem := fun c hs hb => by
      have q := rPop c (Or.inr (Or.inr (Or.inl hs)))
      rw [q] at hs; rw [est] at hb
      rcases hL.spinMem c hs hb with h1 | ⟨c', hp', e⟩ | ⟨c', hm, e⟩
      · exact Or.inl h1
      · have q := rPop' c' (Or.inl hp')
        exact Or.inr (Or.inl ⟨c', by rw [q]; exact hp', by rw [q]; exact e⟩)
      · have q := rPop' c' (Or.inr (Or.inl hm))
        exact Or.inr (Or.inr ⟨c', by rw [q]; exact hm, by rw [q]; exact e⟩)
    popSpin := fun c hpp => by
      have q := rPop c (Or.inl hpp)
      rw [q] at hpp ⊢
      obtain ⟨c', e, hs⟩ := hL.popSpin c hpp
      exact ⟨c', e, by rw [rPop' c' (Or.inr (Or.inr (Or.inl hs)))]; exact hs⟩
    popNot := fun c hpp i => by
      have q := rPop c (Or.inl hpp)
      rw [q] at hpp ⊢; exact hL.popNot c hpp i
    popU := fun c c' h1 h2 e => by
      have q1 := rPop c (Or.inl h1)
      have q2 := rPop c' (Or.inl h2)
      rw [q1] at h1 e; rw [q2] at h2 e
      exact hL.popU c c' h1 h2 e
    movNot := fun c hm i => by
      have q := rPop c (Or.inr (Or.inl hm))
      rw [q] at hm ⊢; exact hL.movNot c hm i
    movSpin := fun c hm => by
      have q := rPop c (Or.inr (Or.inl hm))
      rw [q] at hm ⊢
      obtain ⟨hb, c', e, hs, hl⟩ := hL.movSpin c hm
      rw [est]
      exact ⟨hb, c', e, by rw [rPop' c' (Or.inr (Or.inr (Or.inl hs)))]; exact ⟨hs, hl⟩⟩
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
      have hne' : u * NPRIO + p ≠ iP (s.cpu k) := fun e => hne (idx_eq hp' hpr (e.trans hI)).1
      rw [htl _ hne']; exact hi.1 p hp'
    ownInj := fun τ τ' h1 h2 hne hsw => by
      rw [es, es]
      exact hL.ownInj τ τ' ((rLive τ).1 h1) ((rLive τ').1 h2) hne (fun c hc => hsw c (by
        rw [rPop' c (Or.inr (Or.inr (Or.inr hc.1)))]; exact hc))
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

end tailK

/-- `CpuOK` across a store of `tail` at an index the CPU does not read. -/
theorem CpuOK.sameTail {g g' : Store} {W : Nat → List Nat} {c : Cpu} (h : CpuOK g W c)
    (hg : ∀ w i, w ≠ "tail" → g' w i = g w i)
    (ht : (c.pc = 28 ∨ c.pc = 29 ∨ c.pc = 115 ∨ c.pc = 116) → g' "tail" (iP c) = g "tail" (iP c)) :
    CpuOK g' W c := by
  have eh : ∀ i, g' "head" i = g "head" i := fun i => hg _ i (by decide)
  have en : ∀ i, g' "tnext" i = g "tnext" i := fun i => hg _ i (by decide)
  have ep : ∀ i, g' "tprev" i = g "tprev" i := fun i => hg _ i (by decide)
  have eq : ∀ i, g' "tpri" i = g "tpri" i := fun i => hg _ i (by decide)
  have eo : ∀ i, g' "on" i = g "on" i := fun i => hg _ i (by decide)
  have el : ∀ i, g' "lts" i = g "lts" i := fun i => hg _ i (by decide)
  have ec : ∀ i, g' "cnt" i = g "cnt" i := fun i => hg _ i (by decide)
  have es : ∀ i, g' "ts" i = g "ts" i := fun i => hg _ i (by decide)
  have est : ∀ i, g' "state" i = g "state" i := fun i => hg _ i (by decide)
  have ecu : ∀ i, g' "current" i = g "current" i := fun i => hg _ i (by decide)
  have e : ∀ ts m, emptyBelow g' ts m ↔ emptyBelow g ts m := fun ts m => by
    simp only [emptyBelow, eh]
  have a1 : (c.pc = 28 ∨ c.pc = 29) → g' "tail" (iP c) = c.l "tl" := fun hh => by
    rw [ht (by omega)]; exact h.tlLoaded hh
  have a2 : (c.pc = 115 ∨ c.pc = 116) → g' "tail" (iP c) = c.l "tl" := fun hh => by
    rw [ht (by omega)]; exact h.tlLoaded2 hh
  have hbT : popping c → g' "state" (poppedT c) = BLOCKED := fun hh => by
    rw [est]; exact h.blockedT hh
  cases h
  constructor <;>
    first
      | assumption
      | (simp only [eh, en, ep, eq, eo, el, ec, es, est, ecu, e]; assumption)

set_option maxHeartbeats 4000000 in
/-- The store of the tail: the level's tail word is its last thread,
the blocker's. No other CPU reads the index: one that reads a tail is
in a chain section for another lock, at another turnstile. -/
theorem step_33 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 33) :
    Inv (step prog s k v) := by
  have hself : (s.cpu k).l "self" = k.val + 1 := by rw [(hC k).self (by omega), h.ids k]
  have hid := h.ids k
  have hkin : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hts, hT0⟩ := (hC k).tsActive (by omega)
  have hpr := (hC k).pRange (by omega)
  have hI : iP (s.cpu k) = (s.cpu k).l "ts" * NPRIO + (s.cpu k).l "p" := rfl
  have hg : ∀ w i, w ≠ "tail" →
      s.g.set "tail" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "p") (k.val + 1) w i = s.g w i :=
    fun w i hw => by simp [Store.set_def, hw]
  have htl : ∀ i, i ≠ iP (s.cpu k) →
      s.g.set "tail" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "p") (k.val + 1) "tail" i =
        s.g "tail" i := fun i hi => by
    have : ¬ (i = (s.cpu k).l "ts" * 4 + (s.cpu k).l "p") := hi
    simp [Store.set_def, this]
  step_simp hp prog_eq
  rw [hself]
  refine Inv.frameL h k _ _ _ ?_ ?_ rfl ?_ ?_
    (ListsOK.tailK h hL hC k hp _ hg htl (by simp [Store.set_def, iP, NPRIO])
      (fun c hck => by simp only [upd_ne _ _ _ _ hck]) (by simp) (by simp)) ?_ ?_
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · b_lock hp
  · simp [holding, hp, upd_apply]
  · clear hg htl
    b_own hp
  · intro c hck
    refine (hC c).sameTail hg (fun hh => htl _ (fun e => ?_))
    have hu := other_ts h hL hC hkin hts hT0 hck (by omega)
    have hpc := (hC c).pRange (by omega)
    exact hu (idx_eq hpc hpr (e.trans hI)).1

/-! No `sorry` beneath the steps. -/

/-- info: 'Concurrency.Turnstile2.step_30' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_30

/-- info: 'Concurrency.Turnstile2.step_32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_32

/-- info: 'Concurrency.Turnstile2.step_33' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_33

end Concurrency.Turnstile2
