-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lend_walk2_cover

/-!
# concurrency/lend_walk2_count.lean

The lending is counted, in the walk's program under the release that
wakes one (CONFIRMED by the owner, 2026-11-12, PLAN.md):
lend_walk_count.lean carried to
lend_walk2.lean. lend.lean's equation over the locks' turnstiles,

  lent(t, p) = back(t, p) + the turnstiles that lend t level p
                          + the CPUs between a count and its words

(`Cnt.cnt`; `lockSum`, `J`), with the count sites this program adds:
lend_return in the block path and in the release, and the release's
lend_inherit for the popped thread. A third invariant beside `Inv`
and `Cov`, proved with them (`cnt_reach`).

  `walk_counts`    the equation, of every reachable state
  `lends_counted`  a turnstile that lends is counted, at every
                   instant
  `epri_covers`    so the effective priority computed from the
                   counts (lend.lean's `best`) is at least the
                   level of every turnstile that lends to the thread
  `hop_covers`     with lend_walk2_cover.lean's `hop_lends`: when a
                   hop is done with lend_inherit, the effective
                   priority of the thread it read (the owner, or
                   the inheritor of a free lock) is at least as
                   good as the level the walk carries
  `counted_attained`
                   nothing is counted that nobody lends

and `lends_counted`, `hop_covers` under x86-TSO.

Owed: that the scan inlined in the block path returns `best`
(lend_scan.lean's theorem, of this program), and the cover with no
chain lock held.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.LendWalk2
open Model

variable {n : Nat} {s : Sys n}

/-- Turnstile `b` lends level `p` to thread `t`. -/
def lk (g : Store) (t p b : Nat) : Nat :=
  if t = g "inh" b ∧ p = g "tepri" b then 1 else 0

/-- How many of the turnstiles 1..N lend level `p` to thread `t`. -/
def lockSum (g : Store) (t p : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => lockSum g t p b + lk g t p (b + 1)

theorem lockSum_step (g g' : Store) (t p x : Nat)
    (hfr : ∀ b, b ≠ x → lk g' t p b = lk g t p b) :
    ∀ N, (1 ≤ x ∧ x ≤ N → lockSum g' t p N + lk g t p x = lockSum g t p N + lk g' t p x) ∧
         (¬(1 ≤ x ∧ x ≤ N) → lockSum g' t p N = lockSum g t p N)
  | 0 => ⟨fun h => by omega, fun _ => rfl⟩
  | N + 1 => by
    obtain ⟨ih1, ih2⟩ := lockSum_step g g' t p x hfr N
    simp only [lockSum]
    by_cases e : x = N + 1
    · subst e
      have := ih2 (by omega)
      exact ⟨fun _ => by omega, fun h => by omega⟩
    · have := hfr (N + 1) (fun e' => e e'.symm)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := ih1 (by omega); omega
      · have := ih2 (by omega); omega

theorem lk_le_lockSum (g : Store) (t p x : Nat) :
    ∀ N, 1 ≤ x → x ≤ N → lk g t p x ≤ lockSum g t p N
  | 0 => by omega
  | N + 1 => by
    intro h1 h2
    simp only [lockSum]
    by_cases e : x = N + 1
    · subst e; omega
    · have := lk_le_lockSum g t p x N h1 (by omega); omega

/-- What a CPU holds of a count that its turnstile's words do not
show: a `lent` added before the words are set, a `back` not yet
added after they are changed. -/
def J (t p : Nat) (c : Cpu) : Nat :=
  if ((c.pc = 92 ∨ c.pc = 93 ∨ c.pc = 98 ∨ c.pc = 121 ∨ c.pc = 122 ∨ c.pc = 241 ∨ c.pc = 242 ∨
        c.pc = 247) ∧ t = c.l "t" ∧ p = c.l "p") ∨
      ((c.pc = 42 ∨ c.pc = 99 ∨ c.pc = 200 ∨ c.pc = 248) ∧ t = c.l "t" ∧ p = c.l "e") ∨
      (c.pc = 110 ∧ t = c.l "i" ∧ p = c.l "e") then 1 else 0

/-- The levels a CPU has in hand are levels. -/
structure CntOK (c : Cpu) : Prop where
  pB : (c.pc ≤ 2 ∨ (233 ≤ c.pc ∧ c.pc ≤ 252)) → c.l "p" < 4
  bB : (45 ≤ c.pc ∧ c.pc ≤ 55) → c.l "b" < 4
  qB : (47 ≤ c.pc ∧ c.pc ≤ 50) → c.l "q" < c.l "b"
  rB : (c.pc = 51 ∨ (56 ≤ c.pc ∧ c.pc ≤ 167)) → c.l "r" < 4
  eB : (c.pc = 42 ∨ c.pc = 99 ∨ c.pc = 110 ∨ c.pc = 200 ∨ c.pc = 248) → c.l "e" < 4

structure Cnt {n : Nat} (s : Sys n) : Prop where
  cpu : ∀ c, CntOK (s.cpu c)
  tepB : ∀ u, s.g "tepri" u < 4
  baseB : ∀ t, s.g "base" t < 4
  inhR : ∀ b, s.g "inh" b ≠ 0 → 1 ≤ b ∧ b ≤ NLOCKS
  /-- A thread's count at a level is the turnstiles that lend it that
  level, and the CPUs between a count and its words. -/
  cnt : ∀ t p, t ≠ 0 → p < 4 →
    s.g "lent" (t * 4 + p) =
      s.g "back" (t * 4 + p) + lockSum s.g t p NLOCKS + cpuSum s.cpu (J t p)

theorem cpu_upd {P : Cpu → Prop} (h : ∀ c : Fin n, P (s.cpu c)) (k : Fin n) (c' : Cpu)
    (hc : P c') : ∀ c, P (upd s.cpu k c' c) := by
  intro c
  by_cases e : c = k
  · subst e; rw [upd_same]; exact hc
  · rw [upd_ne _ _ _ _ e]; exact h c

/-- A step that writes no count and no lending word. -/
theorem Cnt.keep (h : Cnt s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hl : g' "lent" = s.g "lent") (hb : g' "back" = s.g "back")
    (hi : g' "inh" = s.g "inh") (ht : g' "tepri" = s.g "tepri")
    (hbs : ∀ t, g' "base" t < 4)
    (hc : CntOK c') (hJ : ∀ t p, J t p c' = J t p (s.cpu k)) :
    Cnt { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine ⟨cpu_upd h.cpu k c' hc, fun u => ?_, hbs, fun b hb' => ?_, fun t p ht' hp' => ?_⟩
  · show g' "tepri" u < 4
    rw [ht]; exact h.tepB u
  · replace hb' : g' "inh" b ≠ 0 := hb'
    rw [hi] at hb'; exact h.inhR b hb'
  · show g' "lent" (t * 4 + p) =
      g' "back" (t * 4 + p) + lockSum g' t p NLOCKS + cpuSum (upd s.cpu k c') (J t p)
    have h1 := h.cnt t p ht' hp'
    have h2 := cpuSum_upd s.cpu k c' (J t p)
    have h3 := (lockSum_step s.g g' t p 0 (fun b _ => by unfold lk; rw [hi, ht]) NLOCKS).2
      (by omega)
    rw [hl, hb, h3, hJ] at *
    omega

/-- A step that adds to a count: `lent` or `back`. -/
theorem Cnt.count (h : Cnt s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hi : g' "inh" = s.g "inh") (ht : g' "tepri" = s.g "tepri")
    (hbs : g' "base" = s.g "base")
    (hc : CntOK c')
    (hcnt : ∀ t p, t ≠ 0 → p < 4 →
      g' "lent" (t * 4 + p) + s.g "back" (t * 4 + p) + J t p (s.cpu k) =
      s.g "lent" (t * 4 + p) + g' "back" (t * 4 + p) + J t p c') :
    Cnt { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine ⟨cpu_upd h.cpu k c' hc, fun u => ?_, fun t => ?_, fun b hb' => ?_, fun t p ht' hp' => ?_⟩
  · show g' "tepri" u < 4
    rw [ht]; exact h.tepB u
  · show g' "base" t < 4
    rw [hbs]; exact h.baseB t
  · replace hb' : g' "inh" b ≠ 0 := hb'
    rw [hi] at hb'; exact h.inhR b hb'
  · show g' "lent" (t * 4 + p) =
      g' "back" (t * 4 + p) + lockSum g' t p NLOCKS + cpuSum (upd s.cpu k c') (J t p)
    have h1 := h.cnt t p ht' hp'
    have h2 := cpuSum_upd s.cpu k c' (J t p)
    have h3 := (lockSum_step s.g g' t p 0 (fun b _ => by unfold lk; rw [hi, ht]) NLOCKS).2
      (by omega)
    have h4 := hcnt t p ht' hp'
    rw [h3]
    omega

/-- A step that writes a lending word of turnstile `x`. -/
theorem Cnt.words (h : Cnt s) (k : Fin n) (c' : Cpu) (g' : Store) (x : Nat)
    (hl : g' "lent" = s.g "lent") (hb : g' "back" = s.g "back")
    (hbs : g' "base" = s.g "base")
    (hfr : ∀ b, b ≠ x → g' "inh" b = s.g "inh" b ∧ g' "tepri" b = s.g "tepri" b)
    (hx : 1 ≤ x ∧ x ≤ NLOCKS)
    (hc : CntOK c')
    (htep : g' "tepri" x < 4)
    (hcnt : ∀ t p, t ≠ 0 → p < 4 →
      lk s.g t p x + J t p (s.cpu k) = lk g' t p x + J t p c') :
    Cnt { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine ⟨cpu_upd h.cpu k c' hc, fun u => ?_, fun t => ?_, fun b hb' => ?_, fun t p ht' hp' => ?_⟩
  · show g' "tepri" u < 4
    by_cases e : u = x
    · rw [e]; exact htep
    · rw [(hfr u e).2]; exact h.tepB u
  · show g' "base" t < 4
    rw [hbs]; exact h.baseB t
  · replace hb' : g' "inh" b ≠ 0 := hb'
    by_cases e : b = x
    · rw [e]; exact hx
    · rw [(hfr b e).1] at hb'; exact h.inhR b hb'
  · show g' "lent" (t * 4 + p) =
      g' "back" (t * 4 + p) + lockSum g' t p NLOCKS + cpuSum (upd s.cpu k c') (J t p)
    have h1 := h.cnt t p ht' hp'
    have h2 := cpuSum_upd s.cpu k c' (J t p)
    have h3 := (lockSum_step s.g g' t p x (fun b e => by
      unfold lk; rw [(hfr b e).1, (hfr b e).2]) NLOCKS).1 hx
    have h4 := hcnt t p ht' hp'
    rw [hl, hb]
    omega

set_option hygiene false in
macro "ct_close " hp:ident : tactic => `(tactic| (
  constructor
  all_goals (first
      | (simp [upd_apply, $hp:ident]; done)
      | (simp [upd_apply, $hp:ident] <;> omega)
      | (have hf := hk.pB; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | (have hf := hk.bB; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | (have hf := hk.qB; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | (have hf := hk.rB; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | (have hf := hk.eB; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | skip)))

set_option hygiene false in
macro "ct_fin " hp:ident : tactic => `(tactic| (
  refine h.keep k _ _ (by first | rfl | (funext y; simp [Store.set_def]))
    (by first | rfl | (funext y; simp [Store.set_def]))
    (by first | rfl | (funext y; simp [Store.set_def]))
    (by first | rfl | (funext y; simp [Store.set_def]))
    (by first | exact h.baseB | (intro y; simpa [Store.set_def] using h.baseB y)) ?_
    (fun t p => by simp [J, $hp:ident, upd_apply])
  ct_close $hp))

set_option hygiene false in
macro "ct_k " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  step_simp $hp prog_eq
  ct_fin $hp))

set_option hygiene false in
macro "cn_b " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  step_simp $hp prog_eq
  split <;> rename_i hc))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem cnt_step_0_59 (hI : Inv s) (hC : Cov s) (h : Cnt s) (k : Fin n) (v : Nat)
    (hlo : 0 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 59) : Cnt (step prog s k v) := by
  have hik := hI.cpu k
  have hcv := hC.cpu k
  pc_cases (s.cpu k).pc : 0 .. 59 with hp
  · omega
  · ct_k hp   -- 0
  · ct_k hp   -- 1
    · intro _; simp only [upd_same]; by_cases e : v < 4 <;> simp [e]
  · have hk := h.cpu k   -- 2
    step_simp hp prog_eq
    refine h.keep k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun y => ?_) ?_ (fun t p => by simp [J, hp, upd_apply])
    · have a := hk.pB (by omega)
      have b := h.baseB y
      simp only [Store.set_def]; split <;> omega
    · ct_close hp
  · ct_k hp   -- 3
  · cn_b hp   -- 4
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 5
  · cn_b hp   -- 6
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 7
  · ct_k hp   -- 8
  · cn_b hp   -- 9
    · ct_fin hp
    · ct_fin hp
  · cn_b hp   -- 10
    · ct_fin hp
    · ct_fin hp
  · have hk := h.cpu k   -- 11
    by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0 <;> step_simp hp prog_eq <;>
      simp only [h0, ↓reduceIte] <;> ct_fin hp
  · cn_b hp   -- 12
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 13
  · ct_k hp   -- 14
  · ct_k hp   -- 15
  · exact absurd hp (by have := hik.dead; omega)   -- 16
  · ct_k hp   -- 17
  · ct_k hp   -- 18
  · ct_k hp   -- 19
  · ct_k hp   -- 20
  · cn_b hp   -- 21
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 22
  · ct_k hp   -- 23
  · ct_k hp   -- 24
  · have hk := h.cpu k   -- 25
    by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0 <;> step_simp hp prog_eq <;>
      simp only [h0, ↓reduceIte] <;> ct_fin hp
  · cn_b hp   -- 26
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 27
  · ct_k hp   -- 28
  · ct_k hp   -- 29
  · ct_k hp   -- 30
  · ct_k hp   -- 31
  · exact absurd hp (by have := hik.dead; omega)   -- 32
  · ct_k hp   -- 33
  · ct_k hp   -- 34
  · ct_k hp   -- 35
  · ct_k hp   -- 36
  · cn_b hp   -- 37
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 38
  · exact absurd hp (by have := hik.dead; omega)   -- 39
  · ct_k hp   -- 40
  · have hk := h.cpu k   -- 41
    have hts := hcv.tsL (by omega)
    have hxr : 1 ≤ (s.cpu k).l "l" ∧ (s.cpu k).l "l" ≤ NLOCKS := by
      exact hik.lRange (by omega) (by omega)
    have hi := hcv.iG (by omega)
    have hit := hcv.iMine (by omega)
    have he := hcv.eG (by omega)
    step_simp hp prog_eq
    refine h.words k _ _ ((s.cpu k).l "l") (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun b hb => by simp [Store.set_def, hts, hb]) hxr ?_ ?_ (fun t' p' ht' _ => ?_)
    · ct_close hp
      · intro _
        have a := h.tepB ((s.cpu k).l "l")
        simp only [upd_apply]
        simp
        omega
    · have a := h.tepB ((s.cpu k).l "l"); simpa [Store.set_def, hts] using a
    · simp only [lk, J, hp, upd_apply, Store.set_def, hts]
      repeat' split
      all_goals simp_all
      all_goals omega
  · have hk := h.cpu k   -- 42
    have heB := hk.eB (by omega)
    step_simp hp prog_eq
    refine h.count k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) ?_ (fun t' p' _ hp' => ?_)
    · ct_close hp
    · by_cases e : t' = (s.cpu k).l "t" ∧ p' = (s.cpu k).l "e"
      · obtain ⟨e1, e2⟩ := e
        subst e1 e2
        simp [J, hp, upd_apply, Store.set_def] <;> omega
      · have hidx : t' * 4 + p' ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "e" := by omega
        simp [J, hp, upd_apply, Store.set_def, hidx, e]
  · ct_k hp   -- 43
  · ct_k hp   -- 44
    · intro _; simpa [upd_apply] using h.baseB _
  · ct_k hp   -- 45
  · cn_b hp   -- 46
    · have hlt : (s.cpu k).l "q" < (s.cpu k).l "b" := of_decide_eq_true hc
      ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 47
  · ct_k hp   -- 48
  · cn_b hp   -- 49
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 50
    · intro _
      have a := hk.qB (by omega)
      have b := hk.bB (by omega)
      simp only [upd_same]
      omega
  · ct_k hp   -- 51
  · exact absurd hp (by have := hik.dead; omega)   -- 52
  · ct_k hp   -- 53
  · ct_k hp   -- 54
  · ct_k hp   -- 55
  · ct_k hp   -- 56
  · ct_k hp   -- 57
  · ct_k hp   -- 58
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem cnt_step_59_99 (hI : Inv s) (hC : Cov s) (h : Cnt s) (k : Fin n) (v : Nat)
    (hlo : 59 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 99) : Cnt (step prog s k v) := by
  have hik := hI.cpu k
  have hcv := hC.cpu k
  pc_cases (s.cpu k).pc : 59 .. 99 with hp
  · omega
  · cn_b hp   -- 59
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 60
  · cn_b hp   -- 61
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 62
  · ct_k hp   -- 63
  · cn_b hp   -- 64
    · ct_fin hp
    · ct_fin hp
  · cn_b hp   -- 65
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 66
  · ct_k hp   -- 67
  · ct_k hp   -- 68
  · ct_k hp   -- 69
  · ct_k hp   -- 70
  · exact absurd hp (by have := hik.dead; omega)   -- 71
  · ct_k hp   -- 72
  · cn_b hp   -- 73
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 74
  · cn_b hp   -- 75
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 76
  · cn_b hp   -- 77
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 78
  · ct_k hp   -- 79
  · ct_k hp   -- 80
  · ct_k hp   -- 81
  · ct_k hp   -- 82
  · ct_k hp   -- 83
  · ct_k hp   -- 84
  · ct_k hp   -- 85
  · cn_b hp   -- 86
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 87
  · ct_k hp   -- 88
  · exact absurd hp (by have := hik.dead; omega)   -- 89
  · cn_b hp   -- 90
    · ct_fin hp
    · ct_fin hp
  · have hk := h.cpu k   -- 91
    have hpB : (s.cpu k).l "p" < 4 := by have a := hcv.pLe (by omega); have b := hk.rB (by omega); omega
    step_simp hp prog_eq
    refine h.count k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) ?_ (fun t' p' _ hp' => ?_)
    · ct_close hp
    · by_cases e : t' = (s.cpu k).l "t" ∧ p' = (s.cpu k).l "p"
      · obtain ⟨e1, e2⟩ := e
        subst e1 e2
        simp [J, hp, upd_apply, Store.set_def] <;> omega
      · have hidx : t' * 4 + p' ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "p" := by omega
        simp [J, hp, upd_apply, Store.set_def, hidx, e]
  · have hk := h.cpu k   -- 92
    have hts := hcv.tsX (by omega)
    have hxr : 1 ≤ (s.cpu k).l "x" ∧ (s.cpu k).l "x" ≤ NLOCKS := by
      have a := hik.xAbove (by omega); have b := hik.lRange (by omega) (by omega); omega
    have z := hcv.none (by omega)
    step_simp hp prog_eq
    refine h.words k _ _ ((s.cpu k).l "x") (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun b hb => by simp [Store.set_def, hts, hb]) hxr ?_ ?_ (fun t' p' ht' _ => ?_)
    · ct_close hp
    · have a : (s.cpu k).l "p" < 4 := by
        have a := hcv.pLe (by omega); have b := hk.rB (by omega); omega
      simp [Store.set_def, hts]; omega
    · simp only [lk, J, hp, upd_apply, Store.set_def, hts]
      repeat' split
      all_goals simp_all
      all_goals omega
  · have hk := h.cpu k   -- 93
    have hts := hcv.tsX (by omega)
    have hxr : 1 ≤ (s.cpu k).l "x" ∧ (s.cpu k).l "x" ≤ NLOCKS := by
      have a := hik.xAbove (by omega); have b := hik.lRange (by omega) (by omega); omega
    have z := hcv.none (by omega)
    have tq := hcv.tepEq (by omega)
    have htO := hcv.tO (by omega)
    step_simp hp prog_eq
    refine h.words k _ _ ((s.cpu k).l "x") (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun b hb => by simp [Store.set_def, hts, hb]) hxr ?_ ?_ (fun t' p' ht' _ => ?_)
    · ct_close hp
    · have a := h.tepB ((s.cpu k).l "x"); simpa [Store.set_def, hts] using a
    · simp only [lk, J, hp, upd_apply, Store.set_def, hts]
      repeat' split
      all_goals simp_all
      all_goals omega
  · ct_k hp   -- 94
  · ct_k hp   -- 95
  · cn_b hp   -- 96
    · ct_fin hp
    · ct_fin hp
  · have hk := h.cpu k   -- 97
    have hpB : (s.cpu k).l "p" < 4 := by have a := hcv.pLe (by omega); have b := hk.rB (by omega); omega
    step_simp hp prog_eq
    refine h.count k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) ?_ (fun t' p' _ hp' => ?_)
    · ct_close hp
    · by_cases e : t' = (s.cpu k).l "t" ∧ p' = (s.cpu k).l "p"
      · obtain ⟨e1, e2⟩ := e
        subst e1 e2
        simp [J, hp, upd_apply, Store.set_def] <;> omega
      · have hidx : t' * 4 + p' ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "p" := by omega
        simp [J, hp, upd_apply, Store.set_def, hidx, e]
  · have hk := h.cpu k   -- 98
    have hts := hcv.tsX (by omega)
    have hxr : 1 ≤ (s.cpu k).l "x" ∧ (s.cpu k).l "x" ≤ NLOCKS := by
      have a := hik.xAbove (by omega); have b := hik.lRange (by omega) (by omega); omega
    have hm := hcv.mine (by omega)
    have he := hcv.eRd (by omega)
    have htO := hcv.tO (by omega)
    step_simp hp prog_eq
    refine h.words k _ _ ((s.cpu k).l "x") (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun b hb => by simp [Store.set_def, hts, hb]) hxr ?_ ?_ (fun t' p' ht' _ => ?_)
    · ct_close hp
      · intro _
        have a := h.tepB ((s.cpu k).l "x")
        simp only [upd_apply]
        simp
        omega
    · have a : (s.cpu k).l "p" < 4 := by
        have a := hcv.pLe (by omega); have b := hk.rB (by omega); omega
      simp [Store.set_def, hts]; omega
    · simp only [lk, J, hp, upd_apply, Store.set_def, hts]
      repeat' split
      all_goals simp_all
      all_goals omega
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem cnt_step_99_140 (hI : Inv s) (hC : Cov s) (h : Cnt s) (k : Fin n) (v : Nat)
    (hlo : 99 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 140) : Cnt (step prog s k v) := by
  have hik := hI.cpu k
  have hcv := hC.cpu k
  pc_cases (s.cpu k).pc : 99 .. 140 with hp
  · omega
  · have hk := h.cpu k   -- 99
    have heB := hk.eB (by omega)
    step_simp hp prog_eq
    refine h.count k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) ?_ (fun t' p' _ hp' => ?_)
    · ct_close hp
    · by_cases e : t' = (s.cpu k).l "t" ∧ p' = (s.cpu k).l "e"
      · obtain ⟨e1, e2⟩ := e
        subst e1 e2
        simp [J, hp, upd_apply, Store.set_def] <;> omega
      · have hidx : t' * 4 + p' ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "e" := by omega
        simp [J, hp, upd_apply, Store.set_def, hidx, e]
  · ct_k hp   -- 100
  · ct_k hp   -- 101
  · ct_k hp   -- 102
  · cn_b hp   -- 103
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 104
  · cn_b hp   -- 105
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 106
  · exact absurd hp (by have := hik.dead; omega)   -- 107
  · ct_k hp   -- 108
  · have hk := h.cpu k   -- 109
    have hts := hcv.tsX (by omega)
    have hxr : 1 ≤ (s.cpu k).l "x" ∧ (s.cpu k).l "x" ≤ NLOCKS := by
      have a := hik.xAbove (by omega); have b := hik.lRange (by omega) (by omega); omega
    have hi := hcv.iRd (by omega)
    have he := hcv.eW hp
    step_simp hp prog_eq
    refine h.words k _ _ ((s.cpu k).l "x") (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun b hb => by simp [Store.set_def, hts, hb]) hxr ?_ ?_ (fun t' p' ht' _ => ?_)
    · ct_close hp
      · intro _
        have a := h.tepB ((s.cpu k).l "x")
        simp only [upd_apply]
        simp
        omega
    · have a := h.tepB ((s.cpu k).l "x"); simpa [Store.set_def, hts] using a
    · simp only [lk, J, hp, upd_apply, Store.set_def, hts]
      repeat' split
      all_goals simp_all
      all_goals omega
  · have hk := h.cpu k   -- 110
    have heB := hk.eB (by omega)
    step_simp hp prog_eq
    refine h.count k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) ?_ (fun t' p' _ hp' => ?_)
    · ct_close hp
    · by_cases e : t' = (s.cpu k).l "i" ∧ p' = (s.cpu k).l "e"
      · obtain ⟨e1, e2⟩ := e
        subst e1 e2
        simp [J, hp, upd_apply, Store.set_def] <;> omega
      · have hidx : t' * 4 + p' ≠ (s.cpu k).l "i" * 4 + (s.cpu k).l "e" := by omega
        simp [J, hp, upd_apply, Store.set_def, hidx, e]
  · ct_k hp   -- 111
  · ct_k hp   -- 112
  · ct_k hp   -- 113
  · ct_k hp   -- 114
  · cn_b hp   -- 115
    · ct_fin hp
    · ct_fin hp
  · exact (hcv.never (by omega)).elim   -- 116
  · exact (hcv.never (by omega)).elim   -- 117
  · exact absurd hp (by have := hik.dead; omega)   -- 118
  · cn_b hp   -- 119
    · ct_fin hp
    · ct_fin hp
  · have hk := h.cpu k   -- 120
    have hpB : (s.cpu k).l "p" < 4 := by have a := hcv.pLe (by omega); have b := hk.rB (by omega); omega
    step_simp hp prog_eq
    refine h.count k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) ?_ (fun t' p' _ hp' => ?_)
    · ct_close hp
    · by_cases e : t' = (s.cpu k).l "t" ∧ p' = (s.cpu k).l "p"
      · obtain ⟨e1, e2⟩ := e
        subst e1 e2
        simp [J, hp, upd_apply, Store.set_def] <;> omega
      · have hidx : t' * 4 + p' ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "p" := by omega
        simp [J, hp, upd_apply, Store.set_def, hidx, e]
  · have hk := h.cpu k   -- 121
    have hts := hcv.tsX (by omega)
    have hxr : 1 ≤ (s.cpu k).l "x" ∧ (s.cpu k).l "x" ≤ NLOCKS := by
      have a := hik.xAbove (by omega); have b := hik.lRange (by omega) (by omega); omega
    have z := hcv.none (by omega)
    step_simp hp prog_eq
    refine h.words k _ _ ((s.cpu k).l "x") (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun b hb => by simp [Store.set_def, hts, hb]) hxr ?_ ?_ (fun t' p' ht' _ => ?_)
    · ct_close hp
    · have a : (s.cpu k).l "p" < 4 := by
        have a := hcv.pLe (by omega); have b := hk.rB (by omega); omega
      simp [Store.set_def, hts]; omega
    · simp only [lk, J, hp, upd_apply, Store.set_def, hts]
      repeat' split
      all_goals simp_all
      all_goals omega
  · have hk := h.cpu k   -- 122
    have hts := hcv.tsX (by omega)
    have hxr : 1 ≤ (s.cpu k).l "x" ∧ (s.cpu k).l "x" ≤ NLOCKS := by
      have a := hik.xAbove (by omega); have b := hik.lRange (by omega) (by omega); omega
    have z := hcv.none (by omega)
    have tq := hcv.tepEq (by omega)
    have htO := hcv.tO (by omega)
    step_simp hp prog_eq
    refine h.words k _ _ ((s.cpu k).l "x") (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun b hb => by simp [Store.set_def, hts, hb]) hxr ?_ ?_ (fun t' p' ht' _ => ?_)
    · ct_close hp
    · have a := h.tepB ((s.cpu k).l "x"); simpa [Store.set_def, hts] using a
    · simp only [lk, J, hp, upd_apply, Store.set_def, hts]
      repeat' split
      all_goals simp_all
      all_goals omega
  · ct_k hp   -- 123
  · exact (hcv.never (by omega)).elim   -- 124
  · exact (hcv.never (by omega)).elim   -- 125
  · exact (hcv.never (by omega)).elim   -- 126
  · exact (hcv.never (by omega)).elim   -- 127
  · exact (hcv.never (by omega)).elim   -- 128
  · exact (hcv.never (by omega)).elim   -- 129
  · ct_k hp   -- 130
  · ct_k hp   -- 131
  · ct_k hp   -- 132
  · ct_k hp   -- 133
  · cn_b hp   -- 134
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 135
  · ct_k hp   -- 136
  · ct_k hp   -- 137
  · ct_k hp   -- 138
  · cn_b hp   -- 139
    · ct_fin hp
    · ct_fin hp
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem cnt_step_140_200 (hI : Inv s) (hC : Cov s) (h : Cnt s) (k : Fin n) (v : Nat)
    (hlo : 140 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 200) : Cnt (step prog s k v) := by
  have hik := hI.cpu k
  have hcv := hC.cpu k
  pc_cases (s.cpu k).pc : 140 .. 200 with hp
  · omega
  · ct_k hp   -- 140
  · exact absurd hp (by have := hik.dead; omega)   -- 141
  · ct_k hp   -- 142
  · ct_k hp   -- 143
  · ct_k hp   -- 144
  · ct_k hp   -- 145
  · cn_b hp   -- 146
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 147
  · ct_k hp   -- 148
  · ct_k hp   -- 149
  · ct_k hp   -- 150
  · cn_b hp   -- 151
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 152
  · ct_k hp   -- 153
  · ct_k hp   -- 154
  · exact absurd hp (by have := hik.dead; omega)   -- 155
  · ct_k hp   -- 156
  · cn_b hp   -- 157
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 158
  · ct_k hp   -- 159
  · ct_k hp   -- 160
  · ct_k hp   -- 161
  · ct_k hp   -- 162
  · ct_k hp   -- 163
  · ct_k hp   -- 164
  · ct_k hp   -- 165
  · ct_k hp   -- 166
  · ct_k hp   -- 167
  · ct_k hp   -- 168
  · ct_k hp   -- 169
  · cn_b hp   -- 170
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 171
  · ct_k hp   -- 172
  · ct_k hp   -- 173
  · ct_k hp   -- 174
  · ct_k hp   -- 175
  · ct_k hp   -- 176
  · ct_k hp   -- 177
  · ct_k hp   -- 178
  · cn_b hp   -- 179
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 180
  · ct_k hp   -- 181
  · ct_k hp   -- 182
  · ct_k hp   -- 183
  · ct_k hp   -- 184
  · ct_k hp   -- 185
  · ct_k hp   -- 186
  · ct_k hp   -- 187
  · cn_b hp   -- 188
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 189
  · ct_k hp   -- 190
  · ct_k hp   -- 191
  · ct_k hp   -- 192
  · ct_k hp   -- 193
  · ct_k hp   -- 194
  · cn_b hp   -- 195
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 196
  · exact absurd hp (by have := hik.dead; omega)   -- 197
  · ct_k hp   -- 198
  · have hk := h.cpu k   -- 199
    have hts := hcv.tsL (by omega)
    have hxr : 1 ≤ (s.cpu k).l "l" ∧ (s.cpu k).l "l" ≤ NLOCKS := by
      have a := hik.relL (by omega); have b := hik.topB; omega
    have hi := hcv.iG (by omega)
    have hit := hcv.iMine (by omega)
    have he := hcv.eG (by omega)
    step_simp hp prog_eq
    refine h.words k _ _ ((s.cpu k).l "l") (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun b hb => by simp [Store.set_def, hts, hb]) hxr ?_ ?_ (fun t' p' ht' _ => ?_)
    · ct_close hp
      · intro _
        have a := h.tepB ((s.cpu k).l "l")
        simp only [upd_apply]
        simp
        omega
    · have a := h.tepB ((s.cpu k).l "l"); simpa [Store.set_def, hts] using a
    · simp only [lk, J, hp, upd_apply, Store.set_def, hts]
      repeat' split
      all_goals simp_all
      all_goals omega
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem cnt_step_200_259 (hI : Inv s) (hC : Cov s) (h : Cnt s) (k : Fin n) (v : Nat)
    (hlo : 200 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 259) : Cnt (step prog s k v) := by
  have hik := hI.cpu k
  have hcv := hC.cpu k
  pc_cases (s.cpu k).pc : 200 .. 259 with hp
  · omega
  · have hk := h.cpu k   -- 200
    have heB := hk.eB (by omega)
    step_simp hp prog_eq
    refine h.count k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) ?_ (fun t' p' _ hp' => ?_)
    · ct_close hp
    · by_cases e : t' = (s.cpu k).l "t" ∧ p' = (s.cpu k).l "e"
      · obtain ⟨e1, e2⟩ := e
        subst e1 e2
        simp [J, hp, upd_apply, Store.set_def] <;> omega
      · have hidx : t' * 4 + p' ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "e" := by omega
        simp [J, hp, upd_apply, Store.set_def, hidx, e]
  · ct_k hp   -- 201
  · ct_k hp   -- 202
  · ct_k hp   -- 203
  · ct_k hp   -- 204
  · cn_b hp   -- 205
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 206
  · cn_b hp   -- 207
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 208
  · cn_b hp   -- 209
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 210
  · ct_k hp   -- 211
  · ct_k hp   -- 212
  · ct_k hp   -- 213
  · ct_k hp   -- 214
  · ct_k hp   -- 215
  · cn_b hp   -- 216
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 217
  · ct_k hp   -- 218
  · cn_b hp   -- 219
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 220
  · ct_k hp   -- 221
  · cn_b hp   -- 222
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 223
  · cn_b hp   -- 224
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 225
  · cn_b hp   -- 226
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 227
  · ct_k hp   -- 228
  · ct_k hp   -- 229
  · ct_k hp   -- 230
  · ct_k hp   -- 231
  · cn_b hp   -- 232
    · have hlt : (s.cpu k).l "p" < 4 := of_decide_eq_true hc
      ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 233
  · ct_k hp   -- 234
  · cn_b hp   -- 235
    · ct_fin hp
    · ct_fin hp
  · ct_k hp   -- 236
  · ct_k hp   -- 237
  · exact absurd hp (by have := hik.dead; omega)   -- 238
  · cn_b hp   -- 239
    · ct_fin hp
    · ct_fin hp
  · have hk := h.cpu k   -- 240
    have hpB : (s.cpu k).l "p" < 4 := hk.pB (by omega)
    step_simp hp prog_eq
    refine h.count k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) ?_ (fun t' p' _ hp' => ?_)
    · ct_close hp
    · by_cases e : t' = (s.cpu k).l "t" ∧ p' = (s.cpu k).l "p"
      · obtain ⟨e1, e2⟩ := e
        subst e1 e2
        simp [J, hp, upd_apply, Store.set_def] <;> omega
      · have hidx : t' * 4 + p' ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "p" := by omega
        simp [J, hp, upd_apply, Store.set_def, hidx, e]
  · have hk := h.cpu k   -- 241
    have hts := hcv.tsL (by omega)
    have hxr : 1 ≤ (s.cpu k).l "l" ∧ (s.cpu k).l "l" ≤ NLOCKS := by
      have a := hik.relL (by omega); have b := hik.topB; omega
    have z := hcv.noneR (by omega)
    step_simp hp prog_eq
    refine h.words k _ _ ((s.cpu k).l "l") (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun b hb => by simp [Store.set_def, hts, hb]) hxr ?_ ?_ (fun t' p' ht' _ => ?_)
    · ct_close hp
    · have a : (s.cpu k).l "p" < 4 := hk.pB (by omega); simp [Store.set_def, hts]; omega
    · simp only [lk, J, hp, upd_apply, Store.set_def, hts]
      repeat' split
      all_goals simp_all
      all_goals omega
  · have hk := h.cpu k   -- 242
    have hts := hcv.tsL (by omega)
    have hxr : 1 ≤ (s.cpu k).l "l" ∧ (s.cpu k).l "l" ≤ NLOCKS := by
      have a := hik.relL (by omega); have b := hik.topB; omega
    have z := hcv.noneR (by omega)
    have tq := hcv.tepEqR (by omega)
    have htw := hcv.tWk (by omega)
    step_simp hp prog_eq
    refine h.words k _ _ ((s.cpu k).l "l") (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun b hb => by simp [Store.set_def, hts, hb]) hxr ?_ ?_ (fun t' p' ht' _ => ?_)
    · ct_close hp
    · have a := h.tepB ((s.cpu k).l "l"); simpa [Store.set_def, hts] using a
    · simp only [lk, J, hp, upd_apply, Store.set_def, hts]
      repeat' split
      all_goals simp_all
      all_goals omega
  · ct_k hp   -- 243
  · ct_k hp   -- 244
  · cn_b hp   -- 245
    · ct_fin hp
    · ct_fin hp
  · have hk := h.cpu k   -- 246
    have hpB : (s.cpu k).l "p" < 4 := hk.pB (by omega)
    step_simp hp prog_eq
    refine h.count k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) ?_ (fun t' p' _ hp' => ?_)
    · ct_close hp
    · by_cases e : t' = (s.cpu k).l "t" ∧ p' = (s.cpu k).l "p"
      · obtain ⟨e1, e2⟩ := e
        subst e1 e2
        simp [J, hp, upd_apply, Store.set_def] <;> omega
      · have hidx : t' * 4 + p' ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "p" := by omega
        simp [J, hp, upd_apply, Store.set_def, hidx, e]
  · have hk := h.cpu k   -- 247
    have hts := hcv.tsL (by omega)
    have hxr : 1 ≤ (s.cpu k).l "l" ∧ (s.cpu k).l "l" ≤ NLOCKS := by
      have a := hik.relL (by omega); have b := hik.topB; omega
    have hm := hcv.mineR (by omega)
    have he := hcv.eRdR (by omega)
    have htw := hcv.tWk (by omega)
    step_simp hp prog_eq
    refine h.words k _ _ ((s.cpu k).l "l") (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun b hb => by simp [Store.set_def, hts, hb]) hxr ?_ ?_ (fun t' p' ht' _ => ?_)
    · ct_close hp
      · intro _
        have a := h.tepB ((s.cpu k).l "l")
        simp only [upd_apply]
        simp
        omega
    · have a : (s.cpu k).l "p" < 4 := hk.pB (by omega); simp [Store.set_def, hts]; omega
    · simp only [lk, J, hp, upd_apply, Store.set_def, hts]
      repeat' split
      all_goals simp_all
      all_goals omega
  · have hk := h.cpu k   -- 248
    have heB := hk.eB (by omega)
    step_simp hp prog_eq
    refine h.count k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) ?_ (fun t' p' _ hp' => ?_)
    · ct_close hp
    · by_cases e : t' = (s.cpu k).l "t" ∧ p' = (s.cpu k).l "e"
      · obtain ⟨e1, e2⟩ := e
        subst e1 e2
        simp [J, hp, upd_apply, Store.set_def] <;> omega
      · have hidx : t' * 4 + p' ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "e" := by omega
        simp [J, hp, upd_apply, Store.set_def, hidx, e]
  · ct_k hp   -- 249
  · ct_k hp   -- 250
  · ct_k hp   -- 251
  · ct_k hp   -- 252
  · have hk := h.cpu k   -- 253
    step_simp hp prog_eq
    by_cases hb : s.g "state" ((s.cpu k).l "wk") = 0 <;> simp only [hb, ↓reduceIte] <;> ct_fin hp
  · ct_k hp   -- 254
  · ct_k hp   -- 255
  · ct_k hp   -- 256
  · ct_k hp   -- 257
  · ct_k hp   -- 258
  · omega

/-! ## Every reachable state -/

theorem lockSum_zero (g : Store) (t p : Nat) (h : ∀ b, g "inh" b ≠ t) :
    ∀ N, lockSum g t p N = 0
  | 0 => rfl
  | N + 1 => by simp [lockSum, lk, lockSum_zero g t p h N, Ne.symm (h (N + 1))]

theorem cnt_init : Cnt (init n) where
  cpu := fun c => by constructor <;> simp [init]
  tepB := fun u => by simp [init]
  baseB := fun t => by simp [init]
  inhR := fun b hb => by simp [init] at hb
  cnt := fun t p ht _ => by
    have h1 : cpuSum (init n).cpu (J t p) = 0 := cpuSum_eq_zero (fun c => by simp [J, init])
    have h2 := lockSum_zero (init n).g t p (fun b => by simpa [init] using Ne.symm ht) NLOCKS
    rw [h1, h2]; rfl

theorem cnt_step (hI : Inv s) (hC : Cov s) (h : Cnt s) (k : Fin n) (v : Nat) :
    Cnt (step prog s k v) := by
  have hmax := (hI.cpu k).pcMax
  by_cases h1 : (s.cpu k).pc < 59
  · exact cnt_step_0_59 hI hC h k v (by omega) h1
  by_cases h2 : (s.cpu k).pc < 99
  · exact cnt_step_59_99 hI hC h k v (by omega) h2
  by_cases h3 : (s.cpu k).pc < 140
  · exact cnt_step_99_140 hI hC h k v (by omega) h3
  by_cases h4 : (s.cpu k).pc < 200
  · exact cnt_step_140_200 hI hC h k v (by omega) h4
  · exact cnt_step_200_259 hI hC h k v (by omega) (by omega)

theorem cnt_reach (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) : Cnt s :=
  (Reach.inv (P := fun s => (Inv s ∧ Cov s) ∧ Cnt s) ⟨⟨inv_init hn, cov_init⟩, cnt_init⟩
    (fun _ i v hP => ⟨⟨inv_step hP.1.1 hP.1.2.lo i v, cov_step hP.1.1 hP.1.2 i v⟩,
      cnt_step hP.1.1 hP.1.2 hP.2 i v⟩) h).2

/-! ## The theorems -/

/-- **A count is its lenders.** What thread `t` has been lent at level
`p` and not given back is the turnstiles that lend it `p`, and the
CPUs between a count and the words (`J`). -/
theorem walk_counts (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (t p : Nat) (ht : t ≠ 0)
    (hp : p < NPRIO) :
    s.g "lent" (t * NPRIO + p) =
      s.g "back" (t * NPRIO + p) + lockSum s.g t p NLOCKS + cpuSum s.cpu (J t p) :=
  (cnt_reach hn h).cnt t p ht hp

/-- **Never less than is lent.** At every instant a turnstile that
lends is counted: the count of its thread at its level stands above
what has been given back. -/
theorem lends_counted (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (b : Nat)
    (hb : s.g "inh" b ≠ 0) :
    s.g "back" (s.g "inh" b * NPRIO + s.g "tepri" b) <
      s.g "lent" (s.g "inh" b * NPRIO + s.g "tepri" b) := by
  have hI := cnt_reach hn h
  obtain ⟨h1, h2⟩ := hI.inhR b hb
  have hc := hI.cnt _ _ hb (hI.tepB b)
  have hle := lk_le_lockSum s.g (s.g "inh" b) (s.g "tepri" b) b NLOCKS h1 h2
  have : lk s.g (s.g "inh" b) (s.g "tepri" b) b = 1 := by simp [lk]
  show s.g "back" (s.g "inh" b * 4 + s.g "tepri" b) < s.g "lent" (s.g "inh" b * 4 + s.g "tepri" b)
  omega

/-- **Effective priority.** Computed from a base `b` and the counts
(lend.lean's `best`, what lend_epri returns of a quiet thread), it
is at least the level of every turnstile that lends to the thread. -/
theorem epri_covers (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (u : Nat)
    (hu : s.g "inh" u ≠ 0) (b : Nat) :
    Concurrency.Lend.best s.g (s.g "inh" u) b ≤ s.g "tepri" u := by
  by_cases e : s.g "tepri" u < b
  · exact Concurrency.Lend.best_min _ _ _ _ e (lends_counted hn h u hu)
  · have := Concurrency.Lend.best_le s.g (s.g "inh" u) b; omega

/-- **What a hop leaves, in the counts.** When the walk has done with
lend_inherit at a lock, and while it holds that lock's chain, the
effective priority of the owner it read, computed from the counts
and any base, is at least as good as the walker's level. -/
theorem hop_covers (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = 133 ∨
      (134 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 136 ∧ (s.cpu c).l "x" ≠ (s.cpu c).l "l"))
    (b : Nat) :
    Concurrency.Lend.best s.g ((s.cpu c).l "o") b ≤ (s.cpu c).l "p" := by
  obtain ⟨a1, a2, a3⟩ := hop_lends hn h c hp
  have := epri_covers hn h ((s.cpu c).l "x") (by rw [a1]; exact a2) b
  rw [a1] at this
  omega

/-- **Nothing is counted that nobody lends.** A count that stands
above what was given back has a turnstile behind it, or a CPU in the
few instructions between a count and its words. -/
theorem counted_attained (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (t p : Nat)
    (ht : t ≠ 0) (hp : p < NPRIO)
    (hlt : s.g "back" (t * NPRIO + p) < s.g "lent" (t * NPRIO + p)) :
    0 < lockSum s.g t p NLOCKS ∨ ∃ c, 0 < J t p (s.cpu c) := by
  refine Classical.byContradiction fun hno => ?_
  have hz : cpuSum s.cpu (J t p) = 0 := cpuSum_eq_zero (fun c => by
    by_cases hz : J t p (s.cpu c) = 0
    · exact hz
    · exact absurd (Or.inr ⟨c, by omega⟩) hno)
  have h0 : lockSum s.g t p NLOCKS = 0 := by
    by_cases hz : lockSum s.g t p NLOCKS = 0
    · exact hz
    · exact absurd (Or.inl (by omega)) hno
  have := walk_counts hn h t p ht hp
  omega

/-! ## Under x86-TSO -/

theorem lends_counted_tso {T : SysT n} (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T)
    (b : Nat) (hb : T.toSC.g "inh" b ≠ 0) :
    T.toSC.g "back" (T.toSC.g "inh" b * NPRIO + T.toSC.g "tepri" b) <
      T.toSC.g "lent" (T.toSC.g "inh" b * NPRIO + T.toSC.g "tepri" b) :=
  lends_counted hn (ReachT_storeFree prog_storeFree h).1 b hb

theorem hop_covers_tso {T : SysT n} (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) (c : Fin n)
    (hp : (T.toSC.cpu c).pc = 133 ∨
      (134 ≤ (T.toSC.cpu c).pc ∧ (T.toSC.cpu c).pc ≤ 136 ∧
        (T.toSC.cpu c).l "x" ≠ (T.toSC.cpu c).l "l"))
    (b : Nat) :
    Concurrency.Lend.best T.toSC.g ((T.toSC.cpu c).l "o") b ≤ (T.toSC.cpu c).l "p" :=
  hop_covers hn (ReachT_storeFree prog_storeFree h).1 c hp b

/-- info: 'Concurrency.LendWalk2.walk_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms walk_counts
/-- info: 'Concurrency.LendWalk2.lends_counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lends_counted
/-- info: 'Concurrency.LendWalk2.epri_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms epri_covers
/-- info: 'Concurrency.LendWalk2.hop_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hop_covers
/-- info: 'Concurrency.LendWalk2.counted_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms counted_attained
/-- info: 'Concurrency.LendWalk2.lends_counted_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lends_counted_tso
/-- info: 'Concurrency.LendWalk2.hop_covers_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hop_covers_tso

end Concurrency.LendWalk2
