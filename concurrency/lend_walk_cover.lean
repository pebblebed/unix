-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lend_walk_step

/-!
# concurrency/lend_walk_cover.lean

What the walk leaves lent, hop by hop: the two words of a turnstile
(`inh`, the thread it lends to, and `tepri`, the level) as the walk
of lend_walk.lean leaves them. A second invariant, `Cov`, beside
lend_walk_inv.lean's `Inv` and proved with it (`cov_reach`): what a
CPU knows of the words of the hop `x` it stands at and of its own
lock `l` at each pc of lend_inherit and lend_waive (`CovOK`), and
`LendsOwner`. A lock's two words are written only under its chain
lock, so another CPU's clauses cross a write by chain exclusion
(`CovOK.frame`, from `Inv`'s `chains.one`).

  `hop_lends`    done with lend_inherit at `x`, and while it holds
                 `x`'s chain: the turnstile of `x` lends to the
                 owner `o` the walk read, at a level at least as
                 good as the walker's
  `hop_owner`    and `o` owns `x`, or has cleared the owner word and
                 waits behind the walker for `x`'s chain
  `second_inherit_accepts`
                 lend_inherit is refused at most once to a hop:
                 after lend_waive the turnstile lends to nobody
  `own_lent`     from the first hop to the caller's serve before its
                 sleep, the caller's own lock's turnstile lends, at
                 a level at least as good as the caller's
  `lends_to_owner`
                 at every instant a turnstile lends to its lock's
                 owner or to a releaser that has cleared the owner
                 word and not yet stopped the lending

and `hop_lends`, `lends_to_owner` under x86-TSO.

That the lending is counted is lend_walk_count.lean's. Not here,
and owed: the cover with no chain lock held, which depends on the
release. The release
here is the test's, lend_waive and wake all; PLAN has the release
that is to replace it (lend_return, wake one, the releaser lending
the best level left), and `LendsOwner` gains a third case with it:
a thread popped and not yet owner.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.LendWalk
open Model

variable {n : Nat} {s : Sys n}

/-- What a CPU knows of the lending words of the hop `x` it stands
at and of its own lock `l`, by pc. `inh` and `tep` are the two words
of every turnstile. -/
structure CovOK (inh tep : Nat → Nat) (c : Cpu) : Prop where
  ts : (58 ≤ c.pc ∧ c.pc ≤ 106) → c.l "ts" = c.l "x"
  tsR : (166 ≤ c.pc ∧ c.pc ≤ 174) → c.l "ts" = c.l "l"
  tO : ((59 ≤ c.pc ∧ c.pc ≤ 77) ∨ (88 ≤ c.pc ∧ c.pc ≤ 106)) → c.l "t" = c.l "o"
  oPos : (57 ≤ c.pc ∧ c.pc ≤ 138) → c.l "o" ≠ 0
  oNone : (50 ≤ c.pc ∧ c.pc ≤ 55) → c.l "o" = 0
  iRd : (c.pc = 60 ∨ c.pc = 64 ∨ c.pc = 79 ∨ c.pc = 82 ∨ c.pc = 83 ∨ c.pc = 89 ∨ c.pc = 93) →
    c.l "i" = inh (c.l "x")
  iRel : (167 ≤ c.pc ∧ c.pc ≤ 171) → c.l "i" = inh (c.l "l")
  eRel : c.pc = 171 → c.l "e" = tep (c.l "l")
  relNone : c.pc = 168 → inh (c.l "l") = 0
  iOk : c.pc = 64 → c.l "i" = 0 ∨ c.l "i" = c.l "o"
  none : ((65 ≤ c.pc ∧ c.pc ≤ 67) ∨ c.pc = 80 ∨ (84 ≤ c.pc ∧ c.pc ≤ 89) ∨
    (93 ≤ c.pc ∧ c.pc ≤ 96)) → inh (c.l "x") = 0
  tepEq : (c.pc = 67 ∨ c.pc = 73 ∨ c.pc = 96) → tep (c.l "x") = c.l "p"
  mine : (69 ≤ c.pc ∧ c.pc ≤ 73) → inh (c.l "x") = c.l "o"
  eRd : (70 ≤ c.pc ∧ c.pc ≤ 72) → c.l "e" = tep (c.l "x")
  eW : c.pc = 83 → c.l "e" = tep (c.l "x")
  good : (c.pc = 68 ∨ (74 ≤ c.pc ∧ c.pc ≤ 76) ∨ c.pc = 97 ∨ (104 ≤ c.pc ∧ c.pc ≤ 107) ∨
    (108 ≤ c.pc ∧ c.pc ≤ 110 ∧ c.l "x" ≠ c.l "l")) →
    inh (c.l "x") = c.l "o" ∧ tep (c.l "x") ≤ c.l "p"
  ok : (c.pc = 62 ∨ c.pc = 77) → c.l "ok" ≠ 0 → inh (c.l "x") = c.l "o" ∧ tep (c.l "x") ≤ c.l "p"
  never : ¬ ((90 ≤ c.pc ∧ c.pc ≤ 92) ∨ (98 ≤ c.pc ∧ c.pc ≤ 103))
  moved : c.pc = 138 → c.l "x" ≠ c.l "l"
  own : ((108 ≤ c.pc ∧ c.pc ≤ 138) ∨ (47 ≤ c.pc ∧ c.pc ≤ 107 ∧ c.l "x" ≠ c.l "l") ∨
    (139 ≤ c.pc ∧ c.pc ≤ 141 ∧ (c.l "x" ≠ c.l "l" ∨ c.l "o" ≠ 0))) →
    inh (c.l "l") ≠ 0 ∧ tep (c.l "l") ≤ c.l "p"

/-- A turnstile lends only to its lock's owner, or to a thread that
has cleared the owner word and is on its way to stop the lending. -/
def LendsOwner {n : Nat} (s : Sys n) : Prop :=
  ∀ b, s.g "inh" b ≠ 0 → s.g "owner" b = s.g "inh" b ∨
    ∃ k : Fin n, k.val + 1 = s.g "inh" b ∧ (s.cpu k).l "l" = b ∧
      157 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 171

structure Cov {n : Nat} (s : Sys n) : Prop where
  cpu : ∀ c, CovOK (s.g "inh") (s.g "tepri") (s.cpu c)
  lo : LendsOwner s

theorem holds_x {c : Cpu} (h : 57 ≤ c.pc ∧ c.pc ≤ 110) : Holds c (c.l "x") := by
  by_cases e : c.l "x" = c.l "l"
  · exact Or.inl ⟨Or.inl (Or.inr ⟨by omega, by omega⟩), e⟩
  · exact Or.inr (Or.inr ⟨⟨Or.inr (Or.inr ⟨by omega, by omega⟩), e⟩, rfl⟩)

theorem holds_l {c : Cpu} (h : 30 ≤ c.pc ∧ c.pc ≤ 141) : Holds c (c.l "l") :=
  Or.inl ⟨Or.inl (Or.inr h), rfl⟩

theorem holds_rel {c : Cpu} (h : 165 ≤ c.pc ∧ c.pc ≤ 184) : Holds c (c.l "l") :=
  Or.inl ⟨Or.inr h, rfl⟩

/-- A CPU's clauses across a write to the words of a chain it does not
hold. -/
theorem CovOK.frame {inh tep inh' tep' : Nat → Nat} {c : Cpu} (h : CovOK inh tep c)
    (hf : ∀ y, Holds c y → inh' y = inh y ∧ tep' y = tep y) : CovOK inh' tep' c := by
  have hx : (57 ≤ c.pc ∧ c.pc ≤ 110) →
      inh' (c.l "x") = inh (c.l "x") ∧ tep' (c.l "x") = tep (c.l "x") :=
    fun a => hf _ (holds_x a)
  have hl : (30 ≤ c.pc ∧ c.pc ≤ 141) →
      inh' (c.l "l") = inh (c.l "l") ∧ tep' (c.l "l") = tep (c.l "l") :=
    fun a => hf _ (holds_l a)
  have hr : (165 ≤ c.pc ∧ c.pc ≤ 184) →
      inh' (c.l "l") = inh (c.l "l") ∧ tep' (c.l "l") = tep (c.l "l") :=
    fun a => hf _ (holds_rel a)
  constructor
  · exact h.ts
  · exact h.tsR
  · exact h.tO
  · exact h.oPos
  · exact h.oNone
  · intro hp; rw [(hx (by omega)).1]; exact h.iRd hp
  · intro hp; rw [(hr (by omega)).1]; exact h.iRel hp
  · intro hp; rw [(hr (by omega)).2]; exact h.eRel hp
  · intro hp; rw [(hr (by omega)).1]; exact h.relNone hp
  · exact h.iOk
  · intro hp; rw [(hx (by omega)).1]; exact h.none hp
  · intro hp; rw [(hx (by omega)).2]; exact h.tepEq hp
  · intro hp; rw [(hx (by omega)).1]; exact h.mine hp
  · intro hp; rw [(hx (by omega)).2]; exact h.eRd hp
  · intro hp; rw [(hx (by omega)).2]; exact h.eW hp
  · intro hp
    obtain ⟨e1, e2⟩ := hx (by omega)
    rw [e1, e2]; exact h.good hp
  · intro hp
    obtain ⟨e1, e2⟩ := hx (by omega)
    rw [e1, e2]; exact h.ok hp
  · exact h.never
  · exact h.moved
  · intro hp
    obtain ⟨e1, e2⟩ := hl (by omega)
    rw [e1, e2]; exact h.own hp

/-- A step that writes no lending word and no owner word. -/
theorem Cov.keep (h : Cov s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hi : g' "inh" = s.g "inh") (ht : g' "tepri" = s.g "tepri") (ho : g' "owner" = s.g "owner")
    (hc : CovOK (s.g "inh") (s.g "tepri") c')
    (hw : (157 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 171) →
      s.g "inh" ((s.cpu k).l "l") = k.val + 1 →
      c'.l "l" = (s.cpu k).l "l" ∧ 157 ≤ c'.pc ∧ c'.pc ≤ 171) :
    Cov { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  constructor
  · intro c
    show CovOK (g' "inh") (g' "tepri") (upd s.cpu k c' c)
    rw [hi, ht]
    by_cases e : c = k
    · subst e; simpa [upd_apply] using hc
    · simpa [upd_apply, e] using h.cpu c
  · intro b hb
    change g' "inh" b ≠ 0 at hb
    change g' "owner" b = g' "inh" b ∨ ∃ k1 : Fin n, k1.val + 1 = g' "inh" b ∧
      (upd s.cpu k c' k1).l "l" = b ∧ 157 ≤ (upd s.cpu k c' k1).pc ∧ (upd s.cpu k c' k1).pc ≤ 171
    rw [hi] at hb
    rw [hi, ho]
    rcases h.lo b hb with a | ⟨k', a1, a2, a3⟩
    · exact Or.inl a
    · right
      refine ⟨k', a1, ?_⟩
      by_cases e : k' = k
      · subst e
        have := hw a3 (by rw [a2]; exact a1.symm)
        simp only [upd_same]
        exact ⟨by rw [this.1]; exact a2, this.2⟩
      · simp only [upd_apply, e, ↓reduceIte]; exact ⟨a2, a3⟩

/-- A write to the lending words of chain `b`, which the writer holds. -/
theorem Cov.write (hI : Inv s) (h : Cov s) (k : Fin n) (c' : Cpu) (g' : Store) (b : Nat)
    (ho : g' "owner" = s.g "owner")
    (hi : ∀ y, y ≠ b → g' "inh" y = s.g "inh" y)
    (ht : ∀ y, y ≠ b → g' "tepri" y = s.g "tepri" y)
    (hH : Holds (s.cpu k) b)
    (hc : CovOK (g' "inh") (g' "tepri") c')
    (hw : (157 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 171) → (s.cpu k).l "l" = b)
    (hb : g' "inh" b ≠ 0 → s.g "owner" b = g' "inh" b ∨
      ∃ k' : Fin n, k' ≠ k ∧ k'.val + 1 = g' "inh" b ∧ (s.cpu k').l "l" = b ∧
        157 ≤ (s.cpu k').pc ∧ (s.cpu k').pc ≤ 171) :
    Cov { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  constructor
  · intro c
    show CovOK (g' "inh") (g' "tepri") (upd s.cpu k c' c)
    by_cases e : c = k
    · subst e; simpa [upd_apply] using hc
    · simp only [upd_apply, e, ↓reduceIte]
      refine (h.cpu c).frame (fun y hy => ?_)
      have : y ≠ b := fun e' => e (hI.chains.one c k b (e' ▸ hy) hH)
      exact ⟨hi y this, ht y this⟩
  · intro y hy
    change g' "inh" y ≠ 0 at hy
    change g' "owner" y = g' "inh" y ∨ ∃ k1 : Fin n, k1.val + 1 = g' "inh" y ∧
      (upd s.cpu k c' k1).l "l" = y ∧ 157 ≤ (upd s.cpu k c' k1).pc ∧ (upd s.cpu k c' k1).pc ≤ 171
    rw [ho]
    by_cases e : y = b
    · subst e
      rcases hb hy with a | ⟨k', a0, a1, a2, a3⟩
      · exact Or.inl a
      · exact Or.inr ⟨k', a1, by simpa [upd_apply, a0] using And.intro a2 a3⟩
    · rw [hi y e] at hy ⊢
      rcases h.lo y hy with a | ⟨k', a1, a2, a3⟩
      · exact Or.inl a
      · have : k' ≠ k := fun e' => e (by rw [← a2, e']; exact hw (e' ▸ a3))
        exact Or.inr ⟨k', a1, by simpa [upd_apply, this] using And.intro a2 a3⟩

/-- A write to an owner word. -/
theorem Cov.owner (h : Cov s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hi : g' "inh" = s.g "inh") (ht : g' "tepri" = s.g "tepri")
    (hc : CovOK (s.g "inh") (s.g "tepri") c')
    (hlo : LendsOwner { g := g', cpu := upd s.cpu k c', ctx := s.ctx }) :
    Cov { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine ⟨fun c => ?_, hlo⟩
  show CovOK (g' "inh") (g' "tepri") (upd s.cpu k c' c)
  rw [hi, ht]
  by_cases e : c = k
  · subst e; simpa [upd_apply] using hc
  · simpa [upd_apply, e] using h.cpu c

set_option hygiene false in
macro "cv_close " hp:ident : tactic => `(tactic| (
  constructor
  all_goals (first
      | (simp [upd_apply, Store.set_def, $hp:ident]; done)
      | (simp [upd_apply, Store.set_def, $hp:ident] <;> omega)
      | (have hf := hk.ts; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.tsR; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.tO; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.oPos; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.oNone; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.relNone; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.iRd; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.iRel; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.iOk; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.none; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.tepEq; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.mine; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.eRd; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.eW; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.eRel; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.good; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.ok; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.moved; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.own; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | skip)))

set_option hygiene false in
macro "cv_fin " hp:ident : tactic => `(tactic| (
  refine h.keep k _ _ (by first | rfl | (funext y; simp [Store.set_def]))
    (by first | rfl | (funext y; simp [Store.set_def]))
    (by first | rfl | (funext y; simp [Store.set_def])) ?_
    (by simp [$hp:ident, upd_apply])
  cv_close $hp))

set_option hygiene false in
macro "cv_k " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  step_simp $hp prog_eq
  cv_fin $hp))

set_option hygiene false in
macro "cb_k " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  step_simp $hp prog_eq
  split <;> rename_i hc))

set_option hygiene false in
macro "own_w " hp:ident : tactic => `(tactic| (
  intro hq
  have hx : (s.cpu k).l "x" ≠ (s.cpu k).l "l" := by simpa [upd_apply, $hp:ident] using hq
  have a := hk.own (Or.inr (Or.inl ⟨by omega, by omega, hx⟩))
  have hne : (s.cpu k).l "l" ≠ (s.cpu k).l "x" := fun e => hx e.symm
  simpa [upd_apply, Store.set_def, hts, hne] using a))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem cov_step_0_47 (hI : Inv s) (h : Cov s) (k : Fin n) (v : Nat)
    (hlo : 0 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 47) : Cov (step prog s k v) := by
  have hik := hI.cpu k
  pc_cases (s.cpu k).pc : 0 .. 47 with hp
  · omega
  · cv_k hp   -- 0
  · cv_k hp   -- 1
  · cv_k hp   -- 2
  · cv_k hp   -- 3
  · cb_k hp   -- 4
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 5
  · cb_k hp   -- 6
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 7
  · cv_k hp   -- 8
  · cb_k hp   -- 9
    · cv_fin hp
    · cv_fin hp
  · have hk := h.cpu k   -- 10
    by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      refine h.owner k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
        ?_ (fun b hb => ?_)
      · cv_close hp
      · have hb' : s.g "inh" b ≠ 0 := by simpa [Store.set_def] using hb
        rcases h.lo b hb' with a | ⟨k', a1, a2, a3⟩
        · have e : b ≠ (s.cpu k).l "l" := fun e => hb' (by rw [← a, e]; exact h0)
          left; simpa [Store.set_def, e] using a
        · right
          have hne : k' ≠ k := fun e => by subst e; omega
          exact ⟨k', by simpa [Store.set_def] using a1, by simpa [upd_apply, hne] using And.intro a2 a3⟩
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      cv_fin hp
  · cb_k hp   -- 11
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 12
  · cv_k hp   -- 13
  · cv_k hp   -- 14
  · cv_k hp   -- 15
  · cv_k hp   -- 16
  · cv_k hp   -- 17
  · cv_k hp   -- 18
  · cb_k hp   -- 19
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 20
  · cv_k hp   -- 21
  · cv_k hp   -- 22
  · have hk := h.cpu k   -- 23
    by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      refine h.owner k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
        ?_ (fun b hb => ?_)
      · cv_close hp
      · have hb' : s.g "inh" b ≠ 0 := by simpa [Store.set_def] using hb
        rcases h.lo b hb' with a | ⟨k', a1, a2, a3⟩
        · have e : b ≠ (s.cpu k).l "l" := fun e => hb' (by rw [← a, e]; exact h0)
          left; simpa [Store.set_def, e] using a
        · right
          have hne : k' ≠ k := fun e => by subst e; omega
          exact ⟨k', by simpa [Store.set_def] using a1, by simpa [upd_apply, hne] using And.intro a2 a3⟩
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      cv_fin hp
  · cb_k hp   -- 24
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 25
  · cv_k hp   -- 26
  · cv_k hp   -- 27
  · cv_k hp   -- 28
  · cv_k hp   -- 29
  · cv_k hp   -- 30
  · cv_k hp   -- 31
  · cv_k hp   -- 32
  · cv_k hp   -- 33
  · cb_k hp   -- 34
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 35
  · cv_k hp   -- 36
  · cb_k hp   -- 37
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 38
  · cv_k hp   -- 39
  · cv_k hp   -- 40
  · cv_k hp   -- 41
  · cv_k hp   -- 42
  · cv_k hp   -- 43
  · cv_k hp   -- 44
  · cv_k hp   -- 45
  · cv_k hp   -- 46
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem cov_step_47_80 (hI : Inv s) (h : Cov s) (k : Fin n) (v : Nat)
    (hlo : 47 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 80) : Cov (step prog s k v) := by
  have hik := hI.cpu k
  pc_cases (s.cpu k).pc : 47 .. 80 with hp
  · omega
  · cb_k hp   -- 47
    · cv_fin hp
    · exact (hc (by simp)).elim
  · cv_k hp   -- 48
  · cb_k hp   -- 49
    · have h0 : (s.cpu k).l "o" = 0 := by simpa using hc
      cv_fin hp
    · have hne : (s.cpu k).l "o" ≠ 0 := by simpa using hc
      cv_fin hp
  · cb_k hp   -- 50
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 51
  · cv_k hp   -- 52
  · cv_k hp   -- 53
  · cv_k hp   -- 54
  · cv_k hp   -- 55
    · intro hq
      have ho := hk.oNone (by omega)
      have hx : (s.cpu k).l "x" ≠ (s.cpu k).l "l" := by simpa [upd_apply, hp, ho] using hq
      simpa [upd_apply] using hk.own (Or.inr (Or.inl ⟨by omega, by omega, hx⟩))
  · exact absurd hp (by have := hik.dead; omega)   -- 56
  · cv_k hp   -- 57
  · cv_k hp   -- 58
  · cv_k hp   -- 59
    · intro _; simp [upd_apply, hk.ts (by omega)]
  · cb_k hp   -- 60
    · cv_fin hp
    · cv_fin hp
      · intro _
        have e := hk.tO (by omega)
        have hc' : (s.cpu k).l "i" ≠ 0 → (s.cpu k).l "i" = (s.cpu k).l "t" := by simpa using hc
        show (s.cpu k).l "i" = 0 ∨ (s.cpu k).l "i" = (s.cpu k).l "o"
        by_cases z : (s.cpu k).l "i" = 0
        · exact Or.inl z
        · exact Or.inr (by rw [hc' z, e])
  · cv_k hp   -- 61
  · cv_k hp   -- 62
  · exact absurd hp (by have := hik.dead; omega)   -- 63
  · cb_k hp   -- 64
    · cv_fin hp
      · intro _
        have e := hk.iRd (by omega)
        have h0 : (s.cpu k).l "i" = 0 := by simpa using hc
        show s.g "inh" ((s.cpu k).l "x") = 0
        omega
    · cv_fin hp
      · intro _
        have e := hk.iRd (by omega)
        have e2 := hk.iOk hp
        have h0 : (s.cpu k).l "i" ≠ 0 := by simpa using hc
        show s.g "inh" ((s.cpu k).l "x") = (s.cpu k).l "o"
        omega
  · cv_k hp   -- 65
  · have hk := h.cpu k   -- 66
    have hts := hk.ts (by omega)
    step_simp hp prog_eq
    refine Cov.write hI h k _ _ ((s.cpu k).l "x") (by funext y; simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy])
      (holds_x (by omega)) ?_ (by omega) (fun hb => ?_)
    · cv_close hp
      · own_w hp
    · exact absurd (hk.none (by omega)) (by simpa [Store.set_def] using hb)
  · have hk := h.cpu k   -- 67
    have hts := hk.ts (by omega)
    have htO := hk.tO (by omega)
    step_simp hp prog_eq
    refine Cov.write hI h k _ _ ((s.cpu k).l "x") (by funext y; simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy])
      (holds_x (by omega)) ?_ (by omega) (fun hb => ?_)
    · cv_close hp
      · intro _
        have e := hk.tepEq (by omega)
        simp [upd_apply, Store.set_def, hts, htO]
        omega
      · own_w hp
    · rcases hI.pinned k (Or.inr ⟨by omega, by omega⟩) (hk.oPos (by omega)) with a | ⟨c', a1, a2, a3⟩
      · exact Or.inl (by simpa [Store.set_def, hts, htO] using a)
      · unfold clearing at a2
        exact Or.inr ⟨c', fun e => by subst e; omega, by simpa [Store.set_def, hts, htO] using a1, a3,
          a2.1, by omega⟩
  · cv_k hp   -- 68
  · cv_k hp   -- 69
    · intro _; simp [upd_apply, hk.ts (by omega)]
  · cb_k hp   -- 70
    · cv_fin hp
    · cv_fin hp
      · intro _
        have a := hk.mine (by omega)
        have b := hk.eRd (by omega)
        have hc' : ¬ (s.cpu k).l "p" < (s.cpu k).l "e" := fun hlt => hc (decide_eq_true hlt)
        exact ⟨a, by show s.g "tepri" ((s.cpu k).l "x") ≤ (s.cpu k).l "p"; omega⟩
  · cv_k hp   -- 71
  · have hk := h.cpu k   -- 72
    have hts := hk.ts (by omega)
    step_simp hp prog_eq
    refine Cov.write hI h k _ _ ((s.cpu k).l "x") (by funext y; simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy])
      (holds_x (by omega)) ?_ (by omega) (fun hb => ?_)
    · cv_close hp
      · own_w hp
    · rcases h.lo _ (by simpa [Store.set_def] using hb) with a | ⟨k', a1, a2, a3⟩
      · exact Or.inl (by simpa [Store.set_def] using a)
      · exact Or.inr ⟨k', fun e => by subst e; omega, by simpa [Store.set_def] using a1, a2, a3⟩
  · cv_k hp   -- 73
    · intro _
      simpa [upd_apply] using And.intro (hk.mine (by omega)) (Nat.le_of_eq (hk.tepEq (by omega)))
  · cv_k hp   -- 74
  · cv_k hp   -- 75
  · cv_k hp   -- 76
  · cb_k hp   -- 77
    · cv_fin hp
    · have hne : (s.cpu k).l "ok" ≠ 0 := by simpa using hc
      cv_fin hp
      · intro _; exact hk.ok (by omega) hne
  · cv_k hp   -- 78
    · intro _; simp [upd_apply, hk.ts (by omega)]
  · cb_k hp   -- 79
    · cv_fin hp
      · intro _
        have e := hk.iRd (by omega)
        have h0 : (s.cpu k).l "i" = 0 := by simpa using hc
        show s.g "inh" ((s.cpu k).l "x") = 0
        omega
    · cv_fin hp
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem cov_step_80_112 (hI : Inv s) (h : Cov s) (k : Fin n) (v : Nat)
    (hlo : 80 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 112) : Cov (step prog s k v) := by
  have hik := hI.cpu k
  pc_cases (s.cpu k).pc : 80 .. 112 with hp
  · omega
  · cv_k hp   -- 80
  · exact absurd hp (by have := hik.dead; omega)   -- 81
  · cv_k hp   -- 82
    · intro _; simp [upd_apply, hk.ts (by omega)]
  · have hk := h.cpu k   -- 83
    have hts := hk.ts (by omega)
    step_simp hp prog_eq
    refine Cov.write hI h k _ _ ((s.cpu k).l "x") (by funext y; simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy])
      (holds_x (by omega)) ?_ (by omega) (fun hb => ?_)
    · cv_close hp
      · own_w hp
    · exact absurd hb (by simp [Store.set_def, hts])
  · cv_k hp   -- 84
  · cv_k hp   -- 85
  · cv_k hp   -- 86
  · cv_k hp   -- 87
  · cv_k hp   -- 88
    · intro _; simp [upd_apply, hk.ts (by omega)]
  · cb_k hp   -- 89
    · exfalso
      have e := hk.iRd (by omega)
      have z := hk.none (by omega)
      have hc' : (s.cpu k).l "i" ≠ 0 ∧ (s.cpu k).l "i" ≠ (s.cpu k).l "t" := by simpa using hc
      omega
    · cv_fin hp
  · exact ((h.cpu k).never (by omega)).elim   -- 90
  · exact ((h.cpu k).never (by omega)).elim   -- 91
  · exact absurd hp (by have := hik.dead; omega)   -- 92
  · cb_k hp   -- 93
    · cv_fin hp
    · exfalso
      have e := hk.iRd (by omega)
      have z := hk.none (by omega)
      have hc' : (s.cpu k).l "i" ≠ 0 := by simpa using hc
      omega
  · cv_k hp   -- 94
  · have hk := h.cpu k   -- 95
    have hts := hk.ts (by omega)
    step_simp hp prog_eq
    refine Cov.write hI h k _ _ ((s.cpu k).l "x") (by funext y; simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy])
      (holds_x (by omega)) ?_ (by omega) (fun hb => ?_)
    · cv_close hp
      · own_w hp
    · exact absurd (hk.none (by omega)) (by simpa [Store.set_def] using hb)
  · have hk := h.cpu k   -- 96
    have hts := hk.ts (by omega)
    have htO := hk.tO (by omega)
    step_simp hp prog_eq
    refine Cov.write hI h k _ _ ((s.cpu k).l "x") (by funext y; simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy])
      (holds_x (by omega)) ?_ (by omega) (fun hb => ?_)
    · cv_close hp
      · intro _
        have e := hk.tepEq (by omega)
        simp [upd_apply, Store.set_def, hts, htO]
        omega
      · own_w hp
    · rcases hI.pinned k (Or.inr ⟨by omega, by omega⟩) (hk.oPos (by omega)) with a | ⟨c', a1, a2, a3⟩
      · exact Or.inl (by simpa [Store.set_def, hts, htO] using a)
      · unfold clearing at a2
        exact Or.inr ⟨c', fun e => by subst e; omega, by simpa [Store.set_def, hts, htO] using a1, a3,
          a2.1, by omega⟩
  · cv_k hp   -- 97
  · exact ((h.cpu k).never (by omega)).elim   -- 98
  · exact ((h.cpu k).never (by omega)).elim   -- 99
  · exact ((h.cpu k).never (by omega)).elim   -- 100
  · exact ((h.cpu k).never (by omega)).elim   -- 101
  · exact ((h.cpu k).never (by omega)).elim   -- 102
  · exact ((h.cpu k).never (by omega)).elim   -- 103
  · cv_k hp   -- 104
  · cv_k hp   -- 105
  · cv_k hp   -- 106
  · cv_k hp   -- 107
    · intro _
      simpa [upd_apply] using hk.good (by omega)
    · intro _
      by_cases e : (s.cpu k).l "x" = (s.cpu k).l "l"
      · have a := hk.good (by omega)
        have o := hk.oPos (by omega)
        rw [e] at a
        simpa [upd_apply] using
          (show s.g "inh" ((s.cpu k).l "l") ≠ 0 ∧ s.g "tepri" ((s.cpu k).l "l") ≤ (s.cpu k).l "p" from
            ⟨by rw [a.1]; exact o, a.2⟩)
      · simpa [upd_apply] using hk.own (Or.inr (Or.inl ⟨by omega, by omega, e⟩))
  · cb_k hp   -- 108
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 109
  · cv_k hp   -- 110
  · cv_k hp   -- 111
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem cov_step_112_160 (hI : Inv s) (h : Cov s) (k : Fin n) (v : Nat)
    (hlo : 112 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 160) : Cov (step prog s k v) := by
  have hik := hI.cpu k
  pc_cases (s.cpu k).pc : 112 .. 160 with hp
  · omega
  · cv_k hp   -- 112
  · cb_k hp   -- 113
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 114
    · intro _
      simpa [upd_apply] using hk.own (Or.inl ⟨by omega, by omega⟩)
  · cv_k hp   -- 115
  · cv_k hp   -- 116
  · cv_k hp   -- 117
  · cv_k hp   -- 118
  · cv_k hp   -- 119
  · cb_k hp   -- 120
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 121
  · cv_k hp   -- 122
  · cv_k hp   -- 123
  · cv_k hp   -- 124
  · cb_k hp   -- 125
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 126
  · cv_k hp   -- 127
  · cv_k hp   -- 128
    · intro _
      simpa [upd_apply] using hk.own (Or.inl ⟨by omega, by omega⟩)
  · cv_k hp   -- 129
  · cv_k hp   -- 130
  · cb_k hp   -- 131
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 132
  · cv_k hp   -- 133
  · cv_k hp   -- 134
  · cv_k hp   -- 135
    · intro _
      simpa [upd_apply] using hk.own (Or.inl ⟨by omega, by omega⟩)
  · cv_k hp   -- 136
  · cv_k hp   -- 137
    · intro _
      have a := hik.xAbove (by omega)
      have b := hik.l2Above (by omega)
      have c := hik.l2Pos (by omega)
      simp [upd_apply]
      omega
  · cv_k hp   -- 138
    · intro _
      simpa [upd_apply] using hk.own (Or.inl ⟨by omega, by omega⟩)
  · cv_k hp   -- 139
  · cv_k hp   -- 140
  · cv_k hp   -- 141
  · cv_k hp   -- 142
  · cv_k hp   -- 143
  · cb_k hp   -- 144
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 145
  · cv_k hp   -- 146
  · cv_k hp   -- 147
  · cv_k hp   -- 148
  · cv_k hp   -- 149
  · cv_k hp   -- 150
  · cv_k hp   -- 151
  · cb_k hp   -- 152
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 153
  · cv_k hp   -- 154
  · cv_k hp   -- 155
  · have hk := h.cpu k   -- 156
    have hr := hik.relL (by omega)
    have hto := hik.topOwned (by rw [← hr.1]; exact hr.2) (by omega)
    have hidk := hI.ids k
    step_simp hp prog_eq
    refine h.owner k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      ?_ (fun b hb => ?_)
    · cv_close hp
    · have hb' : s.g "inh" b ≠ 0 := by simpa [Store.set_def] using hb
      rcases h.lo b hb' with a | ⟨k', a1, a2, a3⟩
      · by_cases e : b = (s.cpu k).l "l"
        · right
          refine ⟨k, ?_, ?_⟩
          · simp [Store.set_def]; rw [← a, e, hr.1, hto, hidk]
          · simp [upd_apply, e]
        · left; simpa [Store.set_def, e] using a
      · right
        have hne : k' ≠ k := fun e => by subst e; omega
        exact ⟨k', by simpa [Store.set_def] using a1, by simpa [upd_apply, hne] using And.intro a2 a3⟩
  · cv_k hp   -- 157
  · cv_k hp   -- 158
  · cv_k hp   -- 159
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem cov_step_160_188 (hI : Inv s) (h : Cov s) (k : Fin n) (v : Nat)
    (hlo : 160 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 188) : Cov (step prog s k v) := by
  have hik := hI.cpu k
  pc_cases (s.cpu k).pc : 160 .. 188 with hp
  · omega
  · cv_k hp   -- 160
  · cb_k hp   -- 161
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 162
  · cv_k hp   -- 163
  · cv_k hp   -- 164
  · cv_k hp   -- 165
  · cv_k hp   -- 166
    · intro _; simp [upd_apply, hk.tsR (by omega)]
  · cb_k hp   -- 167
    · cv_fin hp
      · intro _
        have e := hk.iRel (by omega)
        have h0 : (s.cpu k).l "i" = 0 := by simpa using hc
        show s.g "inh" ((s.cpu k).l "l") = 0
        omega
    · cv_fin hp
  · have hk := h.cpu k   -- 168
    step_simp hp prog_eq
    refine h.keep k _ _ rfl rfl rfl ?_ (fun _ e => by have z := hk.relNone hp; omega)
    cv_close hp
  · exact absurd hp (by have := hik.dead; omega)   -- 169
  · cv_k hp   -- 170
    · intro _; simp [upd_apply, hk.tsR (by omega)]
  · have hk := h.cpu k   -- 171
    have hts := hk.tsR (by omega)
    step_simp hp prog_eq
    refine Cov.write hI h k _ _ ((s.cpu k).l "l") (by funext y; simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy])
      (holds_rel (by omega)) ?_ (fun _ => rfl) (fun hb => ?_)
    · cv_close hp
    · exact absurd hb (by simp [Store.set_def, hts])
  · cv_k hp   -- 172
  · cv_k hp   -- 173
  · cv_k hp   -- 174
  · cv_k hp   -- 175
  · cb_k hp   -- 176
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 177
  · cb_k hp   -- 178
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 179
  · have hk := h.cpu k   -- 180
    step_simp hp prog_eq
    by_cases hb : s.g "state" ((s.cpu k).l "w") = 0 <;> simp only [hb, ↓reduceIte] <;> cv_fin hp
  · cv_k hp   -- 181
  · cv_k hp   -- 182
  · cv_k hp   -- 183
  · cv_k hp   -- 184
  · cv_k hp   -- 185
  · cv_k hp   -- 186
  · cv_k hp   -- 187
  · omega

/-! ## Every reachable state -/

theorem cov_init : Cov (init n) :=
  ⟨fun c => by constructor <;> simp [init], fun b hb => absurd rfl hb⟩

theorem cov_step (hI : Inv s) (h : Cov s) (k : Fin n) (v : Nat) : Cov (step prog s k v) := by
  have hmax := (hI.cpu k).pcMax
  by_cases h1 : (s.cpu k).pc < 47
  · exact cov_step_0_47 hI h k v (by omega) h1
  by_cases h2 : (s.cpu k).pc < 80
  · exact cov_step_47_80 hI h k v (by omega) h2
  by_cases h3 : (s.cpu k).pc < 112
  · exact cov_step_80_112 hI h k v (by omega) h3
  by_cases h4 : (s.cpu k).pc < 160
  · exact cov_step_112_160 hI h k v (by omega) h4
  · exact cov_step_160_188 hI h k v (by omega) (by omega)

theorem cov_reach (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) : Cov s :=
  (Reach.inv (P := fun s => Inv s ∧ Cov s) ⟨inv_init hn, cov_init⟩
    (fun _ i v hP => ⟨inv_step hP.1 i v, cov_step hP.1 hP.2 i v⟩) h).2

/-! ## The theorems -/

/-- **What a hop leaves.** When the walk has done with lend_inherit at
the lock `x` it stands at, and for as long as it holds that lock's
chain, the lock's turnstile lends to the owner `o` the walk read, at
a level at least as good as the walker's `p` (a smaller number is a
better level). -/
theorem hop_lends (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = 107 ∨
      (108 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 110 ∧ (s.cpu c).l "x" ≠ (s.cpu c).l "l")) :
    s.g "inh" ((s.cpu c).l "x") = (s.cpu c).l "o" ∧ (s.cpu c).l "o" ≠ 0 ∧
      s.g "tepri" ((s.cpu c).l "x") ≤ (s.cpu c).l "p" := by
  have hc := (cov_reach hn h).cpu c
  have a := hc.good (by omega)
  exact ⟨a.1, hc.oPos (by omega), a.2⟩

/-- **And to whom.** The thread a hop has lent to owns the hop's
lock, or has cleared its owner word and waits for the chain lock the
walker holds, where it will stop the lending. -/
theorem hop_owner (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = 107) :
    s.g "owner" ((s.cpu c).l "x") = s.g "inh" ((s.cpu c).l "x") ∨
    ∃ c' : Fin n, c'.val + 1 = s.g "inh" ((s.cpu c).l "x") ∧ clearing (s.cpu c') ∧
      (s.cpu c').l "l" = (s.cpu c).l "x" := by
  have a := hop_lends hn h c (Or.inl hp)
  rw [a.1]
  exact (inv_reach hn h).pinned c (Or.inr ⟨by omega, by omega⟩) a.2.1

/-- **One refusal to a hop.** After lend_waive the turnstile lends to
nobody (the chain lock is held throughout), so the second
lend_inherit takes its first branch: it is never refused, and never
finds the turnstile lending already. -/
theorem second_inherit_accepts (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (c : Fin n) :
    ¬ ((90 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 92) ∨ (98 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 103)) :=
  ((cov_reach hn h).cpu c).never

/-- **The caller's lock stays lent.** From the first hop's
lend_inherit to the caller's serve of its chain lock before it
sleeps, its own lock's turnstile lends to some thread at a level at
least as good as the caller's; but for a walk that found its own
lock free at the first hop (`x = l` and `o = 0` at 139 to 141),
which lent nothing. -/
theorem own_lent (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (c : Fin n)
    (hp : (108 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 138) ∨
      (47 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 107 ∧ (s.cpu c).l "x" ≠ (s.cpu c).l "l") ∨
      (139 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 141 ∧
        ((s.cpu c).l "x" ≠ (s.cpu c).l "l" ∨ (s.cpu c).l "o" ≠ 0))) :
    s.g "inh" ((s.cpu c).l "l") ≠ 0 ∧ s.g "tepri" ((s.cpu c).l "l") ≤ (s.cpu c).l "p" :=
  ((cov_reach hn h).cpu c).own hp

/-- **A turnstile lends to its lock's owner**, or to a thread that
has cleared the owner word and has not yet stopped the lending, which
it does under the chain lock it is about to take or holds. -/
theorem lends_to_owner (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) : LendsOwner s :=
  (cov_reach hn h).lo

/-! ## Under x86-TSO -/

theorem hop_lends_tso {T : SysT n} (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) (c : Fin n)
    (hp : (T.toSC.cpu c).pc = 107 ∨
      (108 ≤ (T.toSC.cpu c).pc ∧ (T.toSC.cpu c).pc ≤ 110 ∧
        (T.toSC.cpu c).l "x" ≠ (T.toSC.cpu c).l "l")) :
    T.toSC.g "inh" ((T.toSC.cpu c).l "x") = (T.toSC.cpu c).l "o" ∧ (T.toSC.cpu c).l "o" ≠ 0 ∧
      T.toSC.g "tepri" ((T.toSC.cpu c).l "x") ≤ (T.toSC.cpu c).l "p" :=
  hop_lends hn (ReachT_storeFree prog_storeFree h).1 c hp

theorem lends_to_owner_tso {T : SysT n} (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) :
    LendsOwner T.toSC :=
  lends_to_owner hn (ReachT_storeFree prog_storeFree h).1

/-- info: 'Concurrency.LendWalk.hop_lends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hop_lends
/-- info: 'Concurrency.LendWalk.hop_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hop_owner
/-- info: 'Concurrency.LendWalk.second_inherit_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms second_inherit_accepts
/-- info: 'Concurrency.LendWalk.own_lent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms own_lent
/-- info: 'Concurrency.LendWalk.lends_to_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lends_to_owner
/-- info: 'Concurrency.LendWalk.hop_lends_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hop_lends_tso
/-- info: 'Concurrency.LendWalk.lends_to_owner_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lends_to_owner_tso

end Concurrency.LendWalk
