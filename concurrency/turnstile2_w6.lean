-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.turnstile2_w5u

/-!
# concurrency/turnstile2_w6.lean

The step theorem of concurrency/turnstile2_inv.lean's invariant,
continued (PLAN.md, B2's T.6): the move's unlink. Pc 106 (the head of
level `q`, when the thread moved is its first) or pc 108 (the link of
the thread before it) takes the move's thread `t` out of its level.

The witness changes at the unlink: `wset W i L` is `W` with list `i`
replaced by `L`. The level was `l1 ++ t :: l2`, with `pv` the last of
`l1` (the mirror, `pvPrev`) and `n` the first of `l2` (the chain,
`nNext2`); it is now `l1 ++ l2` (`cut_facts`). Both stores are one
lemma (`ListsOK.cut`), given the level's new chain, which each store
makes in its own way: at 106 `l1` is empty (`pv` is 0) and the chain
is `l2`'s from `n`; at 108 it is `chain_cut`, `pv`'s link redirected
past `t`. `t` leaves the lock's sleepers and enters the mover's hand
(`moving`, `transit`, `unlinked`), so it stays the one carrier if it
was; the count is one above the lists (`cntHigh`), and `n`'s back
link and, for a thread that was last, the tail are behind
(`prevStale`, `tailStale`) until 112 and 110; the gap is `gap`.

The other CPUs' clauses (`CpuOK.sameC`, `CpuOK.afterCut`): one in a
chain section for another lock reads another turnstile's words, and
a thread it holds that is on a list is on another turnstile's list,
so not `pv`, whose link 108 writes. One handing a turnstile back (74
to 77) has all its levels empty, and this one is not.

* `step_106` and `step_108` are proved.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace Concurrency.Turnstile2
open Model

variable {n : Nat} {s : Sys n}

/-! ## The witness after an unlink anywhere -/

/-- `W` with list `i` replaced by `L`. -/
def wset (W : Nat → List Nat) (i : Nat) (L : List Nat) : Nat → List Nat :=
  fun j => if j = i then L else W j

theorem wset_self (W : Nat → List Nat) (i : Nat) (L : List Nat) : wset W i L i = L := by
  simp [wset]

theorem wset_ne {W : Nat → List Nat} {i j : Nat} {L : List Nat} (h : j ≠ i) :
    wset W i L j = W j := by
  simp [wset, h]

theorem nodup_cut {l1 l2 : List Nat} {t : Nat} (h : (l1 ++ t :: l2).Nodup) :
    (l1 ++ l2).Nodup :=
  h.sublist ((List.sublist_cons_self t l2).append_left l1)

theorem not_mem_cut {l1 l2 : List Nat} {t : Nat} (h : (l1 ++ t :: l2).Nodup) :
    t ∉ l1 ++ l2 := by
  intro hm
  rw [List.nodup_append] at h
  obtain ⟨h1, h2, h3⟩ := h
  rcases List.mem_append.1 hm with hm | hm
  · exact h3 t hm t List.mem_cons_self rfl
  · exact (List.nodup_cons.1 h2).1 hm

theorem mem_wset {W : Nat → List Nat} {i t : Nat} {l1 l2 : List Nat}
    (hW : W i = l1 ++ t :: l2) (hnd : (l1 ++ t :: l2).Nodup) {j τ : Nat} :
    τ ∈ wset W i (l1 ++ l2) j ↔ τ ∈ W j ∧ ¬ (j = i ∧ τ = t) := by
  unfold wset
  by_cases e : j = i
  · subst e; rw [hW]
    simp only [↓reduceIte, true_and]
    constructor
    · intro hm
      refine ⟨?_, fun e' => not_mem_cut hnd (e' ▸ hm)⟩
      rcases List.mem_append.1 hm with hm | hm
      · exact List.mem_append.2 (Or.inl hm)
      · exact List.mem_append.2 (Or.inr (List.mem_cons.2 (Or.inr hm)))
    · rintro ⟨hm, hne⟩
      rcases List.mem_append.1 hm with hm | hm
      · exact List.mem_append.2 (Or.inl hm)
      · rcases List.mem_cons.1 hm with hm | hm
        · exact absurd hm hne
        · exact List.mem_append.2 (Or.inr hm)
  · simp [e]

theorem wset_sub {W : Nat → List Nat} {i t : Nat} {l1 l2 : List Nat}
    (hW : W i = l1 ++ t :: l2) (hnd : (l1 ++ t :: l2).Nodup) {j τ : Nat}
    (h : τ ∈ wset W i (l1 ++ l2) j) : τ ∈ W j := ((mem_wset hW hnd).1 h).1

theorem total_wset (W : Nat → List Nat) {u p : Nat} (v : Nat) (hp : p < NPRIO) {L : List Nat}
    (hlen : (W (u * NPRIO + p)).length = L.length + 1) :
    total (wset W (u * NPRIO + p) L) v + (if v = u then 1 else 0) = total W v := by
  have key : ∀ j, j < NPRIO → (wset W (u * NPRIO + p) L (v * NPRIO + j)).length +
      (if v = u ∧ j = p then 1 else 0) = (W (v * NPRIO + j)).length := by
    intro j hj
    unfold wset
    by_cases e : v = u ∧ j = p
    · obtain ⟨rfl, rfl⟩ := e; simp [hlen]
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

theorem total_wsetQ (W : Nat → List Nat) {c : Cpu} (hq : c.l "q" < NPRIO) {L : List Nat}
    (hlen : (W (iQ c)).length = L.length + 1) :
    total (wset W (iQ c) L) (c.l "ts") + 1 = total W (c.l "ts") := by
  have := total_wset W (c.l "ts") (u := c.l "ts") hq hlen
  simp only [↓reduceIte] at this
  exact this

theorem total_wsetN (W : Nat → List Nat) {c : Cpu} (hq : c.l "q" < NPRIO) {L : List Nat}
    (hlen : (W (iQ c)).length = L.length + 1) {v : Nat} (hv : v ≠ c.l "ts") :
    total (wset W (iQ c) L) v = total W v := by
  have := total_wset W v (u := c.l "ts") hq hlen
  simp only [hv, ↓reduceIte, Nat.add_zero] at this
  exact this

/-! ## Lists and chains with a node taken out -/

/-- A chain's start is the first node, 0 for none. -/
theorem chain_start {R : Nat → Nat → Prop} {h : Nat} {L : List Nat} (hc : Chain R h L) :
    h = L.head?.getD 0 := by
  cases hc with
  | nil => rfl
  | cons _ _ _ => rfl

/-- In a chain through `l1 ++ t :: l2`, `t`'s successor starts `l2`. -/
theorem chain_mid {R : Nat → Nat → Prop} {h t : Nat} {l1 l2 : List Nat}
    (hc : Chain R h (l1 ++ t :: l2)) : R t (l2.head?.getD 0) ∧ Chain R (l2.head?.getD 0) l2 := by
  induction l1 generalizing h with
  | nil =>
    cases hc with
    | cons _ hr hc' => rw [← chain_start hc']; exact ⟨hr, hc'⟩
  | cons a l1 ih =>
    cases hc with
    | cons _ _ hc' => exact ih hc'

/-- Redirecting the last node of `l1` past `t` leaves a chain through
`l1 ++ l2`. `R'` is `R` but at that node. -/
theorem chain_cut {R R' : Nat → Nat → Prop} {h t : Nat} {l1 l2 : List Nat}
    (hc : Chain R h (l1 ++ t :: l2)) (hnd : (l1 ++ t :: l2).Nodup) (hl1 : l1 ≠ [])
    (hR : ∀ x, x ∈ l1 ++ l2 → x ≠ l1.getLast?.getD 0 → ∀ b, R x b ↔ R' x b)
    (hpv : R' (l1.getLast?.getD 0) (l2.head?.getD 0)) : Chain R' h (l1 ++ l2) := by
  induction l1 generalizing h with
  | nil => exact absurd rfl hl1
  | cons a l1 ih =>
    cases hc with
    | cons h0 hr hc' =>
      cases l1 with
      | nil =>
        simp only [List.getLast?_singleton, Option.getD_some] at hR hpv
        simp only [List.nil_append, List.cons_append]
        obtain ⟨-, hc2⟩ := chain_mid (l1 := []) hc'
        have hnd' : (a :: t :: l2).Nodup := hnd
        exact .cons h0 hpv (hc2.congr_on (fun x hx b => hR x (List.mem_cons.2 (Or.inr hx))
          (fun e => by
            subst e
            exact (List.nodup_cons.1 hnd').1 (List.mem_cons.2 (Or.inr hx))) b))
      | cons b l1' =>
        have hnd2 := List.nodup_cons.1 hnd
        have hlast : (a :: b :: l1').getLast?.getD 0 = (b :: l1').getLast?.getD 0 := by
          rw [List.getLast?_cons_cons]
        have hab : a ≠ (b :: l1').getLast?.getD 0 := by
          intro e
          apply hnd2.1
          have : (b :: l1').getLast? = some ((b :: l1').getLast?.getD 0) := by
            rcases List.eq_nil_or_concat (b :: l1') with e' | ⟨L, y, e'⟩
            · simp at e'
            · rw [e']; simp
          rw [e]; exact List.mem_append.2 (Or.inl (mem_of_getLast? this))
        refine .cons h0 ((hR a List.mem_cons_self (by rw [hlast]; exact hab) _).1 hr) ?_
        refine ih hc' hnd2.2 (by simp) (fun x hx hxl b' => ?_) (by rw [← hlast]; exact hpv)
        exact hR x (List.mem_cons.2 (Or.inr hx)) (by rw [hlast]; exact hxl) b'

/-- A non-empty list's last is its tail end's, whatever comes first. -/
theorem getLast?_app_ne {X C : List Nat} (hC : C ≠ []) : (X ++ C).getLast? = C.getLast? := by
  rcases List.eq_nil_or_concat C with rfl | ⟨C', y, rfl⟩
  · exact absurd rfl hC
  · simp

/-- Where a node of `l1 ++ l2` sits: in `l1`, or in `l2`. -/
theorem cut_split {l1 l2 A B : List Nat} {b : Nat} (e : l1 ++ l2 = A ++ b :: B) :
    (∃ C, l1 = A ++ b :: C ∧ B = C ++ l2) ∨ (∃ C, l2 = C ++ b :: B ∧ A = l1 ++ C) := by
  rcases List.append_eq_append_iff.1 e with ⟨C, h1, h2⟩ | ⟨C, h1, h2⟩
  · exact Or.inr ⟨C, h2, h1⟩
  · rcases C with _ | ⟨x, C'⟩
    · simp at h1 h2; exact Or.inr ⟨[], by simp [h2], by simp [h1]⟩
    · simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact Or.inl ⟨C', h1, rfl⟩

/-! ## The level at the unlink -/

section facts

variable {W : Nat → List Nat}

/-- The level at the move's unlink: `t` is between `l1`, whose last is
`pv`, and `l2`, whose first is `n`. -/
theorem cut_facts (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n)
    (hp : (s.cpu k).pc = 106 ∨ (s.cpu k).pc = 108) :
    ∃ l1 l2, W (iQ (s.cpu k)) = l1 ++ (s.cpu k).l "t" :: l2 ∧
      (s.cpu k).l "pv" = l1.getLast?.getD 0 ∧ (s.cpu k).l "n" = l2.head?.getD 0 := by
  have hk : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hts, hT0⟩ := (hC k).tsActive (by omega)
  have hq := (hC k).qLt (by omega)
  have htm := (hC k).inLevel (by omega)
  obtain ⟨l1, l2, hW⟩ := List.append_of_mem htm
  refine ⟨l1, l2, hW, ?_, ?_⟩
  · rw [← (hC k).pvPrev (by omega)]
    exact hL.mirror _ l1 _ l2 hW
      (h.no_prevStale hL hC k hk hts hq htm (by unfold prevStale; omega))
  · rw [← (hC k).nNext2 (by omega)]
    have := hL.chain (iQ (s.cpu k)); rw [hW] at this
    exact (chain_mid this).1

end facts

/-! ## The lists after the unlink -/

section cut

variable {W : Nat → List Nat}

set_option hygiene false in
/-- A role the mover plays neither before nor after its unlink is the
same of every CPU. -/
macro "c_role " fs:Lean.Parser.Tactic.simpLemma,* : tactic =>
  `(tactic| (intro c x
             by_cases hck : c = k
             · rw [hck]; simp only [$fs,*, hk2, hk1]
               constructor <;> intro hh <;> omega
             · rw [hcpu c hck]))

set_option maxHeartbeats 4000000 in
/-- `ListsOK` after the unlink at 106 or 108, with the thread taken out
of its level. The step gives the level's new chain (`hch`) and says it
changes `head` only there and `tnext` only on the level. -/
theorem ListsOK.cut (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c))
    (k : Fin n) (hp : (s.cpu k).pc = 106 ∨ (s.cpu k).pc = 108) {l1 l2 : List Nat}
    (hW : W (iQ (s.cpu k)) = l1 ++ (s.cpu k).l "t" :: l2)
    (hpv : (s.cpu k).l "pv" = l1.getLast?.getD 0) (hn : (s.cpu k).l "n" = l2.head?.getD 0)
    (s' : Sys n)
    (hg : ∀ w i, w ≠ "head" → w ≠ "tnext" → s'.g w i = s.g w i)
    (hhd : ∀ i, i ≠ iQ (s.cpu k) → s'.g "head" i = s.g "head" i)
    (htn : ∀ a, a ∉ W (iQ (s.cpu k)) → s'.g "tnext" a = s.g "tnext" a)
    (hn0 : s'.g "tnext" 0 = 0)
    (hch : Chain (Nxt s'.g) (s'.g "head" (iQ (s.cpu k))) (l1 ++ l2))
    (hcpu : ∀ c, c ≠ k → s'.cpu c = s.cpu c)
    (hk1 : (s'.cpu k).pc = (s.cpu k).pc + 1) (hk2 : (s'.cpu k).l = (s.cpu k).l) :
    ListsOK s' (wset W (iQ (s.cpu k)) (l1 ++ l2)) := by
  have et : ∀ i, s'.g "tail" i = s.g "tail" i := fun i => hg _ i (by decide) (by decide)
  have ep : ∀ i, s'.g "tprev" i = s.g "tprev" i := fun i => hg _ i (by decide) (by decide)
  have eq : ∀ i, s'.g "tpri" i = s.g "tpri" i := fun i => hg _ i (by decide) (by decide)
  have eo : ∀ i, s'.g "on" i = s.g "on" i := fun i => hg _ i (by decide) (by decide)
  have el : ∀ i, s'.g "lts" i = s.g "lts" i := fun i => hg _ i (by decide) (by decide)
  have ec : ∀ i, s'.g "cnt" i = s.g "cnt" i := fun i => hg _ i (by decide) (by decide)
  have eso : ∀ i, s'.g "sobj" i = s.g "sobj" i := fun i => hg _ i (by decide) (by decide)
  have es : ∀ i, s'.g "ts" i = s.g "ts" i := fun i => hg _ i (by decide) (by decide)
  have est : ∀ i, s'.g "state" i = s.g "state" i := fun i => hg _ i (by decide) (by decide)
  have hk : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hts, hts0⟩ := (hC k).tsActive (by omega)
  have hq := (hC k).qLt (by omega)
  have hI : iQ (s.cpu k) = (s.cpu k).l "ts" * NPRIO + (s.cpu k).l "q" := rfl
  have hnd : (l1 ++ (s.cpu k).l "t" :: l2).Nodup := by rw [← hW]; exact hL.nodup _
  have htm : (s.cpu k).l "t" ∈ W (iQ (s.cpu k)) := by rw [hW]; simp
  have hmem' := fun {j τ : Nat} => mem_wset (j := j) (τ := τ) hW hnd
  have hsub := fun {j τ : Nat} => wset_sub (j := j) (τ := τ) hW hnd
  have hlen : (W (iQ (s.cpu k))).length = (l1 ++ l2).length + 1 := by rw [hW]; simp; omega
  have htW : ∀ i, (s.cpu k).l "t" ∈ W i → i = iQ (s.cpu k) := fun i hi => hL.disj _ _ _ hi htm
  have hown : ∀ l, s.g "lts" l = (s.cpu k).l "ts" → l = (s.cpu k).l "l" := fun l e =>
    (hL.ltsInj _ _ (by rw [hts]; exact hts0) (hts.trans e.symm)).symm
  have hsame : ∀ c, inCrit (s.cpu c) → (s.cpu c).l "l" = (s.cpu k).l "l" → c = k :=
    fun c hc e => h.sameLock hC c k hc hk e
  have hidx : ∀ u j, u ≠ (s.cpu k).l "ts" → j < NPRIO → u * NPRIO + j ≠ iQ (s.cpu k) :=
    fun u j hu hj e => hu (idx_eq hj hq (e.trans hI)).1
  have htmem : member s W ((s.cpu k).l "l") ((s.cpu k).l "t") := ⟨_, hq, by rw [hts]; exact htm⟩
  -- membership: the thread taken leaves the lock's sleepers
  have hmem : ∀ l τ, member s' (wset W (iQ (s.cpu k)) (l1 ++ l2)) l τ ↔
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
    · rintro ⟨e, e'⟩; exact Or.inr ⟨e.symm, e', by omega⟩
  have rPrev : ∀ c b, prevStale (s.cpu c) b → prevStale (s'.cpu c) b := by
    intro c b hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold prevStale at hc; omega
    · rw [hcpu c hck]; exact hc
  have rPrevK : ∀ b, prevStale (s'.cpu k) b ↔ b ≠ 0 ∧ (s.cpu k).l "n" = b := by
    intro b; unfold prevStale; rw [hk1, hk2]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2, by omega⟩
  have rPri : ∀ c τ, priStale (s'.cpu c) τ ↔ priStale (s.cpu c) τ := by c_role priStale
  have rEnr : ∀ c τ, enrolling (s'.cpu c) τ ↔ enrolling (s.cpu c) τ := by c_role enrolling
  have rUnl : ∀ c τ, unlinked (s.cpu c) τ → unlinked (s'.cpu c) τ := by
    intro c τ hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold unlinked moving at hc; omega
    · rw [hcpu c hck]; exact hc
  have rUnlK : unlinked (s'.cpu k) ((s.cpu k).l "t") := by
    unfold unlinked moving; rw [hk1, hk2]; exact ⟨rfl, by omega⟩
  have rLow : ∀ c l, cntLow (s'.cpu c) l ↔ cntLow (s.cpu c) l := by c_role cntLow
  have rHigh : ∀ c l, cntHigh (s.cpu c) l → cntHigh (s'.cpu c) l := by
    intro c l hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold cntHigh moving at hc; omega
    · rw [hcpu c hck]; exact hc
  have rHighK : ∀ l, cntHigh (s'.cpu k) l ↔ l = (s.cpu k).l "l" := by
    intro l; unfold cntHigh moving; rw [hk1, hk2]
    constructor
    · rintro ⟨e, -⟩; exact e.symm
    · rintro rfl; exact ⟨rfl, by omega⟩
  have rEmpty : ∀ c l, emptyWin (s.cpu c) l → emptyWin (s'.cpu c) l := by
    intro c l hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold emptyWin moving at hc; omega
    · rw [hcpu c hck]; exact hc
  have rEmptyK : emptyWin (s'.cpu k) ((s.cpu k).l "l") := by
    unfold emptyWin moving; rw [hk1, hk2]; exact ⟨rfl, by omega⟩
  have rSwap : ∀ c l, swapWin (s'.cpu c) l ↔ swapWin (s.cpu c) l := by c_role swapWin
  have rSobj : ∀ c u, sobjWin (s'.cpu c) u ↔ sobjWin (s.cpu c) u := by c_role sobjWin
  have hmovK : moving (s'.cpu k) := by unfold moving; rw [hk1]; omega
  have hmtK : (s'.cpu k).l "t" = (s.cpu k).l "t" := by rw [hk2]
  have hnmk : ¬ moving (s.cpu k) := by unfold moving; omega
  have hnpk : ¬ popping (s.cpu k) := by unfold popping; omega
  have hnpk' : ¬ popping (s'.cpu k) := by unfold popping; rw [hk1]; omega
  have hkNot : ∀ c, popping (s.cpu c) ∨ moving (s.cpu c) ∨ sleeping (s.cpu c) ∨
      appended (s.cpu c) ∨ (s.cpu c).pc = 88 → c ≠ k := by
    intro c hc e; rw [e] at hc; unfold popping moving sleeping appended at hc; omega
  have hkNot' : ∀ c, popping (s'.cpu c) ∨ sleeping (s'.cpu c) ∨ (s'.cpu c).pc = 88 → c ≠ k := by
    intro c hc e; rw [e] at hc; unfold popping sleeping at hc; rw [hk1] at hc; omega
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
  have hblk : s.g "state" ((s.cpu k).l "t") = BLOCKED := hb0 (Or.inr hsl0)
  have hc0k : c0 ≠ k := by intro e; rw [e] at hsl0; unfold sleeping at hsl0; omega
  -- the carriers: the thread taken trades membership for transit
  have hcar : ∀ l τ, carrier s' (wset W (iQ (s.cpu k)) (l1 ++ l2)) l τ ↔ carrier s W l τ := by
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
          rcases hc with ⟨hpc, -⟩ | ⟨hpc, -⟩ | ⟨-, e'⟩
          · rw [hk1] at hpc; omega
          · rw [hk1] at hpc; omega
          · rw [hk2] at e'; subst e'; subst hcl; exact Or.inl htmem
        · rw [hcpu c hck] at hc; exact Or.inr ⟨c, hc⟩
    · rintro ⟨h1, e⟩
      refine ⟨?_, e⟩
      by_cases hτ : τ = (s.cpu k).l "t"
      · subst hτ
        rcases h1 with ⟨p, hp', hm⟩ | ⟨c, hc⟩
        · have hi := htW _ hm
          rw [hI] at hi
          have hl := hown l (idx_eq hp' hq hi).1
          subst hl
          refine Or.inr ⟨k, ?_⟩
          unfold transit; rw [hk2]
          exact ⟨rfl, Or.inr (Or.inr ⟨hmovK, rfl⟩)⟩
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
      · rw [e, wset_self]; exact hch
      · rw [wset_ne e, hhd i e]
        exact (hL.chain i).congr_on (fun a ha b => by
          have : a ∉ W (iQ (s.cpu k)) := fun ha' => e (hL.disj _ _ _ ha ha')
          simp only [Nxt, htn a this])
    nodup := fun i => by
      by_cases e : i = iQ (s.cpu k)
      · rw [e, wset_self]; exact nodup_cut hnd
      · rw [wset_ne e]; exact hL.nodup i
    disj := fun i i' τ h1 h2 => hL.disj i i' τ (hsub h1) (hsub h2)
    tail := fun i hst => by
      rw [et]
      have hst' : ∀ c, ¬ tailStale (s.cpu c) i := fun c hc => hst c (rTail c i hc)
      by_cases e : i = iQ (s.cpu k)
      · subst e
        have hn0 : (s.cpu k).l "n" ≠ 0 := fun e' => hst k ((rTailK _).2 ⟨rfl, e'⟩)
        have hl2 : l2 ≠ [] := by rintro rfl; simp at hn; exact hn0 hn
        rw [hL.tail _ hst', wset_self, hW, getLast?_app_ne hl2,
          getLast?_app_ne (by simp : ((s.cpu k).l "t" :: l2) ≠ [])]
        rcases List.eq_nil_or_concat l2 with rfl | ⟨L, y, rfl⟩
        · exact absurd rfl hl2
        · simp [List.getLast?_cons]
      · rw [wset_ne e]; exact hL.tail i hst'
    mirror := fun i A b B e hst => by
      rw [ep]
      have hst' : ∀ c, ¬ prevStale (s.cpu c) b := fun c hc => hst c (rPrev c b hc)
      by_cases ei : i = iQ (s.cpu k)
      · subst ei
        rw [wset_self] at e
        rcases cut_split e with ⟨C, e1, e2⟩ | ⟨C, e1, e2⟩
        · refine hL.mirror (iQ (s.cpu k)) A b (C ++ (s.cpu k).l "t" :: l2) ?_ hst'
          rw [hW, e1]; simp
        · rcases C with _ | ⟨x, C'⟩
          · exfalso
            simp only [List.nil_append] at e1
            have hb0 : b ≠ 0 := hch.mem_ne_zero (by rw [e]; simp)
            rw [e1] at hn
            exact hst k ((rPrevK b).2 ⟨hb0, hn⟩)
          · have := hL.mirror (iQ (s.cpu k)) (l1 ++ (s.cpu k).l "t" :: x :: C') b B
              (by rw [hW, e1]; simp) hst'
            rw [this, e2, getLast?_app_ne (by simp : ((s.cpu k).l "t" :: x :: C') ≠ []),
              getLast?_app_ne (by simp : (x :: C') ≠ [])]
            rw [List.getLast?_cons_cons]
      · rw [wset_ne ei] at e
        exact hL.mirror i A b B e hst'
    memPri := fun l p τ hp' hl hm hst => by
      rw [el] at hl hm; rw [eq]
      exact hL.memPri l p τ hp' hl (hsub hm) (fun c hc => hst c ((rPri c τ).2 hc))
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
        · exact Or.inr (Or.inr ⟨k, hmovK, by rw [hmtK, e]⟩)
        · exact Or.inl ⟨i, hmem'.2 ⟨hi, fun ⟨_, e'⟩ => e e'⟩⟩
      · have hck' := hkNot c' (Or.inl hp')
        exact Or.inr (Or.inl ⟨c', by rw [hcpu c' hck']; exact hp', by rw [hcpu c' hck']; exact e⟩)
      · have hck' := hkNot c' (Or.inr (Or.inl hm))
        exact Or.inr (Or.inr ⟨c', by rw [hcpu c' hck']; exact hm, by rw [hcpu c' hck']; exact e⟩)
    popSpin := fun c hpp => by
      have hck := hkNot' c (Or.inl hpp)
      rw [hcpu c hck] at hpp ⊢
      obtain ⟨c', e, hs⟩ := hL.popSpin c hpp
      have hck' := hkNot c' (Or.inr (Or.inr (Or.inl hs)))
      exact ⟨c', e, by rw [hcpu c' hck']; exact hs⟩
    popNot := fun c hpp i => by
      have hck := hkNot' c (Or.inl hpp)
      rw [hcpu c hck] at hpp ⊢
      exact fun hm => hL.popNot c hpp i (hsub hm)
    popU := fun c c' h1 h2 e => by
      have hck := hkNot' c (Or.inl h1)
      have hck' := hkNot' c' (Or.inl h2)
      rw [hcpu c hck] at h1 e; rw [hcpu c' hck'] at h2 e
      exact hL.popU c c' h1 h2 e
    movNot := fun c hm i => by
      by_cases hck : c = k
      · subst hck
        rw [hmtK]
        intro hm'
        exact (hmem'.1 hm').2 ⟨htW _ (hsub hm'), rfl⟩
      · rw [hcpu c hck] at hm ⊢
        exact fun hm' => hL.movNot c hm i (hsub hm')
    movSpin := fun c hm => by
      by_cases hck : c = k
      · subst hck
        rw [hmtK, est]
        exact ⟨hblk, c0, e0, by rw [hcpu c0 hc0k, hk2]; exact ⟨hsl0, hl0⟩⟩
      · rw [hcpu c hck] at hm ⊢
        obtain ⟨hb, c', e, hs, hl⟩ := hL.movSpin c hm
        have hck' := hkNot c' (Or.inr (Or.inr (Or.inl hs)))
        rw [est]
        exact ⟨hb, c', e, by rw [hcpu c' hck']; exact ⟨hs, hl⟩⟩
    cntOK := fun l hl hlo hhi => by
      rw [el] at hl ⊢; rw [ec]
      have hlk : l ≠ (s.cpu k).l "l" := fun e => hhi k ((rHighK l).2 e)
      have hne : s.g "lts" l ≠ (s.cpu k).l "ts" := fun e => hlk (hown l e)
      rw [total_wsetN W hq hlen hne]
      exact hL.cntOK l hl (fun c hc => hlo c ((rLow c l).2 hc)) (fun c hc => hhi c (rHigh c l hc))
    cntLowOK := fun c l hc => by
      rw [el, ec]
      have hc' := (rLow c l).1 hc
      have hck : c ≠ k := fun e => by rw [e] at hc'; unfold cntLow at hc'; omega
      have hne : s.g "lts" l ≠ (s.cpu k).l "ts" := fun e =>
        hck (hsame c (inCrit_of_cntLow hc') (hc'.1.trans (hown l e)))
      rw [total_wsetN W hq hlen hne]
      exact hL.cntLowOK c l hc'
    cntHighOK := fun c l hc => by
      rw [el, ec]
      by_cases hck : c = k
      · rw [hck] at hc
        have e := (rHighK l).1 hc
        subst e
        rw [hts]
        have h1 := total_wsetQ W hq hlen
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
        rw [total_wsetN W hq hlen hne]
        exact hL.cntHighOK c l hc
    actNE := fun l hl hw => by
      rw [el] at hl ⊢
      have hlk : l ≠ (s.cpu k).l "l" := fun e => hw k (e ▸ rEmptyK)
      have hne : s.g "lts" l ≠ (s.cpu k).l "ts" := fun e => hlk (hown l e)
      rw [total_wsetN W hq hlen hne]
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
      rw [wset_ne (hidx u p hne hp'), et]; exact hi.1 p hp'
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
    dead := by rw [hn0, es, eo]; exact ⟨rfl, hL.dead.2⟩
    ownDead := fun τ hl => by
      rw [es, eo]; exact hL.ownDead τ (fun hh => hl ((rLive τ).2 hh))
    ltsDead := fun l hl => by rw [el]; exact hL.ltsDead l hl
    zero := fun p hp' => by
      have : p ≠ iQ (s.cpu k) := by
        rw [hI]; simp only [NPRIO] at hp' ⊢; omega
      rw [wset_ne this]; exact hL.zero p hp' }

end cut

/-! ## The other CPUs' clauses after the unlink -/

/-- `CpuOK` across a step that changes `head` and `tnext` where the
CPU's clauses do not read them and the witness where they do not read
it. -/
theorem CpuOK.sameC {g g' : Store} {W W' : Nat → List Nat} {c : Cpu} (h : CpuOK g W c)
    (hg : ∀ w i, w ≠ "head" → w ≠ "tnext" → g' w i = g w i)
    (hn : (27 ≤ c.pc ∧ c.pc ≤ 40) → g' "tnext" (c.id + 1) = g "tnext" (c.id + 1))
    (hT : ((61 ≤ c.pc ∧ c.pc ≤ 63) ∨ (104 ≤ c.pc ∧ c.pc ≤ 108) ∨ (114 ≤ c.pc ∧ c.pc ≤ 119)) →
      g' "tnext" (c.l "t") = g "tnext" (c.l "t"))
    (hH : (55 ≤ c.pc ∧ c.pc ≤ 86) → ∀ j, j ≤ c.l "q" →
      g' "head" (c.l "ts" * NPRIO + j) = g "head" (c.l "ts" * NPRIO + j))
    (hP : ((30 ≤ c.pc ∧ c.pc ≤ 40) ∨ (117 ≤ c.pc ∧ c.pc ≤ 121)) → W' (iP c) = W (iP c))
    (hQ : (103 ≤ c.pc ∧ c.pc ≤ 112) → W' (iQ c) = W (iQ c))
    (h7 : ((74 ≤ c.pc ∧ c.pc ≤ 77) ∨ (86 ≤ c.pc ∧ c.pc ≤ 88)) → ∀ j, j < NPRIO →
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
  have b1 : (27 ≤ c.pc ∧ c.pc ≤ 40) → g' "tnext" (c.id + 1) = 0 := fun hh => by
    rw [hn hh]; exact h.tnextSelf hh
  have b2 : (61 ≤ c.pc ∧ c.pc ≤ 63) → g' "tnext" (c.l "t") = c.l "n" := fun hh => by
    rw [hT (Or.inl hh)]; exact h.nNext hh
  have b3 : ((104 ≤ c.pc ∧ c.pc ≤ 106) ∨ c.pc = 108) → g' "tnext" (c.l "t") = c.l "n" :=
    fun hh => by rw [hT (Or.inr (Or.inl (by omega)))]; exact h.nNext2 hh
  have b4 : (114 ≤ c.pc ∧ c.pc ≤ 119) → g' "tnext" (c.l "t") = 0 := fun hh => by
    rw [hT (Or.inr (Or.inr hh))]; exact h.tnextT hh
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
      | (simp only [et, ep, eq, eo, el, ec, es, est, ecu]; assumption)

section afterCut

variable {W : Nat → List Nat}

/-- A CPU's thread, or the thread it holds where its clauses read that
thread's link, is on no level of a turnstile its section does not
name. -/
theorem other_t_off (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c))
    {k c : Fin n} (hk : inCrit (s.cpu k)) (hkt : s.g "lts" ((s.cpu k).l "l") = (s.cpu k).l "ts")
    (hk0 : (s.cpu k).l "ts" ≠ 0) (hck : c ≠ k) {j : Nat} (hj : j < NPRIO) :
    ((27 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 40) → c.val + 1 ∉ W ((s.cpu k).l "ts" * NPRIO + j)) ∧
    (((61 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 63) ∨ (104 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 108) ∨
      (114 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 119)) →
      (s.cpu c).l "t" ∉ W ((s.cpu k).l "ts" * NPRIO + j)) := by
  have hot := fun hpc => other_ts h hL hC hk hkt hk0 hck hpc
  have hoff : ∀ u j' τ, u ≠ (s.cpu k).l "ts" → j' < NPRIO → τ ∈ W (u * NPRIO + j') →
      τ ∉ W ((s.cpu k).l "ts" * NPRIO + j) := fun u j' τ hu hj' hm hm' =>
    hu (idx_eq hj' hj (hL.disj _ _ _ hm hm')).1
  refine ⟨fun hh hm => ?_, fun hh => ?_⟩
  · have hmem : member s W ((s.cpu k).l "l") (c.val + 1) := ⟨_, hj, by rw [hkt]; exact hm⟩
    obtain ⟨c0, e0, hl0, -, -⟩ := hL.mem _ _ (by rw [hkt]; exact hk0) hmem
    have : c0 = c := Fin.ext (by omega)
    subst this
    exact hck (h.sameLock hC c0 k (by unfold inCrit; omega) hk hl0)
  · by_cases h62 : 61 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 63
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

set_option maxHeartbeats 4000000 in
/-- Every other CPU's clauses after the unlink at 106 or 108. -/
theorem CpuOK.afterCut (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c))
    (k : Fin n) (hp : (s.cpu k).pc = 106 ∨ (s.cpu k).pc = 108) (L : List Nat)
    (c : Fin n) (hck : c ≠ k) (g' : Store)
    (hg : ∀ w i, w ≠ "head" → w ≠ "tnext" → g' w i = s.g w i)
    (hhd : ∀ i, i ≠ iQ (s.cpu k) → g' "head" i = s.g "head" i)
    (htn : ∀ a, a ∉ W (iQ (s.cpu k)) → g' "tnext" a = s.g "tnext" a) :
    CpuOK g' (wset W (iQ (s.cpu k)) L) (s.cpu c) := by
  have hidc := h.ids c
  have hkin : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hts, hT0⟩ := (hC k).tsActive (by omega)
  have hq := (hC k).qLt (by omega)
  have htm := (hC k).inLevel (by omega)
  have hI : iQ (s.cpu k) = (s.cpu k).l "ts" * NPRIO + (s.cpu k).l "q" := rfl
  have hot := fun hpc => other_ts h hL hC hkin hts hT0 hck hpc
  have hoff := other_t_off h hL hC hkin hts hT0 hck hq
  rw [← hI] at hoff
  -- a CPU handing back a turnstile has all its levels empty, and this one is not
  have h73 : (74 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 77) → (s.cpu c).l "ts" ≠ (s.cpu k).l "ts" :=
    fun hh e => by
      have h0 := ((hC c).lastOne hh).2 _ hq
      rw [e, ← hI] at h0
      rw [h0] at htm; simp at htm
  have hidx : ∀ u j, u ≠ (s.cpu k).l "ts" → j < NPRIO → u * NPRIO + j ≠ iQ (s.cpu k) :=
    fun u j hu hj e => hu (idx_eq hj hq (e.trans hI)).1
  refine (hC c).sameC hg (fun hh => ?_) (fun hh => htn _ (hoff.2 hh)) ?_ ?_ ?_ ?_
  · rw [hidc]; exact htn _ (hoff.1 hh)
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
    exact wset_ne (hidx _ _ (hot (by omega)) ((hC c).pRange (by omega)))
  · intro hh
    exact wset_ne (hidx _ _ (hot (by omega)) ((hC c).qLt (by omega)))
  · intro hh j hj
    have hu : (s.cpu c).l "ts" ≠ (s.cpu k).l "ts" := by
      rcases hh with hh | hh
      · exact h73 hh
      · exact hot (by omega)
    exact wset_ne (hidx _ _ hu hj)

end afterCut

/-! ## The unlink (pcs 106 and 108) -/

set_option hygiene false in
/-- The mover's own clauses after its unlink. -/
macro "m_own " hp:ident : tactic =>
  `(tactic| (have hq := hC k
             cases hq
             constructor <;> (try intro hh) <;>
               simp only [$hp:ident, upd_apply, Store.set_def, sleeping, popping, poppedT, iP, iQ,
                 chain, NLOCKS, NCHAIN, NPRIO, BLOCKED, WAKING, RUNNING, emptyBelow,
                 wset_self] at * <;>
               simp_all <;> omega))

set_option maxHeartbeats 4000000 in
/-- The store of the level's head: the thread moved was its first. -/
theorem step_106 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 106) :
    Inv (step prog s k v) := by
  obtain ⟨l1, l2, hW, hpv, hn⟩ := cut_facts h hL hC k (Or.inl hp)
  have hpv0 := (hC k).pv104 hp
  have hch0 := hL.chain (iQ (s.cpu k))
  rw [hW] at hch0
  have hl1 : l1 = [] := by
    rcases List.eq_nil_or_concat l1 with e | ⟨L, y, e⟩
    · exact e
    · exfalso
      subst e
      have hy : y ≠ 0 := hch0.mem_ne_zero (by simp)
      simp at hpv; omega
  have hgap : Gap (l1 ++ l2) ((s.cpu k).l "pv") ((s.cpu k).l "n") := ⟨l1, l2, rfl, hpv, hn⟩
  have hg : ∀ w i, w ≠ "head" → w ≠ "tnext" →
      s.g.set "head" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "q") ((s.cpu k).l "n") w i = s.g w i :=
    fun w i hw _ => by simp [Store.set_def, hw]
  have hhd : ∀ i, i ≠ iQ (s.cpu k) →
      s.g.set "head" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "q") ((s.cpu k).l "n") "head" i =
        s.g "head" i := fun i hi => by
    have : ¬ (i = (s.cpu k).l "ts" * 4 + (s.cpu k).l "q") := hi
    simp [Store.set_def, this]
  have htn : ∀ a, a ∉ W (iQ (s.cpu k)) →
      s.g.set "head" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "q") ((s.cpu k).l "n") "tnext" a =
        s.g "tnext" a := fun a _ => by simp [Store.set_def]
  have hch : Chain (Nxt (s.g.set "head" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "q") ((s.cpu k).l "n")))
      (s.g.set "head" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "q") ((s.cpu k).l "n") "head"
        (iQ (s.cpu k))) (l1 ++ l2) := by
    have e1 : s.g.set "head" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "q") ((s.cpu k).l "n") "head"
        (iQ (s.cpu k)) = l2.head?.getD 0 := by simp [Store.set_def, iQ, NPRIO, hn]
    rw [e1, hl1, List.nil_append]
    exact (chain_mid hch0).2.congr_on (fun a _ b => by simp [Nxt, Store.set_def])
  step_simp hp prog_eq
  refine Inv.frameL (W := wset W (iQ (s.cpu k)) (l1 ++ l2)) h k _ _ _ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · b_lock hp
  · simp [holding, hp, upd_apply]
  · exact ListsOK.cut h hL hC k (Or.inl hp) hW hpv hn _ hg hhd htn
      (by simp [Store.set_def]; exact hL.dead.1) hch
      (fun c hck => by simp only [upd_ne _ _ _ _ hck]) (by simp [hp]) (by simp)
  · clear hhd htn hch hch0 hg
    m_own hp
  · intro c hck
    exact CpuOK.afterCut h hL hC k (Or.inl hp) _ c hck _ hg hhd htn

set_option maxHeartbeats 4000000 in
/-- The link of the thread before the one moved: it now passes over it. -/
theorem step_108 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 108) :
    Inv (step prog s k v) := by
  obtain ⟨l1, l2, hW, hpv, hn⟩ := cut_facts h hL hC k (Or.inr hp)
  have hpv0 := (hC k).pv106 hp
  have hnd : (l1 ++ (s.cpu k).l "t" :: l2).Nodup := by rw [← hW]; exact hL.nodup _
  have hch0 := hL.chain (iQ (s.cpu k))
  rw [hW] at hch0
  have hl1 : l1 ≠ [] := by rintro rfl; simp at hpv; exact hpv0 hpv
  have hpvm : (s.cpu k).l "pv" ∈ W (iQ (s.cpu k)) := by
    rw [hW, hpv]
    rcases List.eq_nil_or_concat l1 with e | ⟨L, y, e⟩
    · exact absurd e hl1
    · subst e; simp
  have hgap : Gap (l1 ++ l2) ((s.cpu k).l "pv") ((s.cpu k).l "n") := ⟨l1, l2, rfl, hpv, hn⟩
  have hg : ∀ w i, w ≠ "head" → w ≠ "tnext" →
      s.g.set "tnext" ((s.cpu k).l "pv") ((s.cpu k).l "n") w i = s.g w i :=
    fun w i _ hw => by simp [Store.set_def, hw]
  have hhd : ∀ i, i ≠ iQ (s.cpu k) →
      s.g.set "tnext" ((s.cpu k).l "pv") ((s.cpu k).l "n") "head" i = s.g "head" i :=
    fun i _ => by simp [Store.set_def]
  have htn : ∀ a, a ∉ W (iQ (s.cpu k)) →
      s.g.set "tnext" ((s.cpu k).l "pv") ((s.cpu k).l "n") "tnext" a = s.g "tnext" a :=
    fun a ha => by
      have : a ≠ (s.cpu k).l "pv" := fun e => ha (by rw [e]; exact hpvm)
      simp [Store.set_def, this]
  have hch : Chain (Nxt (s.g.set "tnext" ((s.cpu k).l "pv") ((s.cpu k).l "n")))
      (s.g.set "tnext" ((s.cpu k).l "pv") ((s.cpu k).l "n") "head" (iQ (s.cpu k))) (l1 ++ l2) := by
    have e1 : s.g.set "tnext" ((s.cpu k).l "pv") ((s.cpu k).l "n") "head" (iQ (s.cpu k)) =
        s.g "head" (iQ (s.cpu k)) := by simp [Store.set_def]
    rw [e1]
    refine chain_cut hch0 hnd hl1 (fun x _ hx b => ?_) ?_
    · rw [← hpv] at hx; simp [Nxt, Store.set_def, hx]
    · rw [← hpv, ← hn]; simp [Nxt, Store.set_def]
  step_simp hp prog_eq
  refine Inv.frameL (W := wset W (iQ (s.cpu k)) (l1 ++ l2)) h k _ _ _ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · b_lock hp
  · simp [holding, hp, upd_apply]
  · refine ListsOK.cut h hL hC k (Or.inr hp) hW hpv hn _ hg hhd htn ?_ hch
      (fun c hck => by simp only [upd_ne _ _ _ _ hck]) (by simp [hp]) (by simp)
    have : ¬ ((0 : Nat) = (s.cpu k).l "pv") := fun e => hpv0 e.symm
    simp [Store.set_def, this]; exact hL.dead.1
  · clear hhd htn hch hch0 hg hnd
    m_own hp
  · intro c hck
    exact CpuOK.afterCut h hL hC k (Or.inr hp) _ c hck _ hg hhd htn

/-! No `sorry` beneath the steps. -/

/-- info: 'Concurrency.Turnstile2.step_106' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_106

/-- info: 'Concurrency.Turnstile2.step_108' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_108

end Concurrency.Turnstile2
