-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.turnstile2_named

/-!
# concurrency/turnstile2_export.lean

What the walk (row B1, concurrency/lend_walk2.lean, grains w4 and w5)
and the requeue (row B1b, grain G8) read of the levelled turnstile
(PLAN.md, B2's T.9). lend_walk2.lean models the turnstile's queue by
the `on` and `tpri` words alone: `turnstile_best(l, p)` is the least
`tpri` over the threads whose `on` names `l`, `turnstile_pop` the
thread that has it, and `turnstile_change_pri(l, o, p)` the exchange
`tpri[o] = p`. This module says that concurrency/turnstile2.lean's
lists are that, of every reachable state. Nothing is proved again:
each theorem reads `ListsOK` and `CpuOK` off `inv_reach`
(concurrency/turnstile2_thm.lean), and every statement followed from
`Inv` as it stands; no clause was added.

* `bestLevel g u`: the best waiting level of turnstile `u`, a
  function of the state: the scan `best` of the program, from level
  0 over at most NPRIO heads, NPRIO when every level is empty.
  `bestLevel_spec` and `bestLevel_eq` characterise it; `best_witness`
  is the same of the witness (the least level whose list is not
  empty), for any lists a reader walks from the heads.
* `best_is_min`: with no CPU at a pc where `on` or `tpri` of one of
  the lock's threads lags its lists (`lagging`: a block from its
  exchange on `on` to its store of `tpri`, a wake's unlink up to its
  clear of `on`, a move from its unlink to its store of `tpri`), the
  best level of the lock's turnstile is the least `tpri` over the
  threads whose `on` names the lock, and is had by the head of that
  level: lend_walk2's `turnstile_best` from NPRIO. `best_is_min_held`:
  the hypothesis holds for every lock whose chain section a CPU is in
  outside those pcs (chain exclusion).
* `wake_scan_best`: what the wake's first scan finds, from the scan's
  exit (the branch at 56 with a head in `t`) to the unlink (pcs 60 to
  63), is the best level. `second_scan_best`: what the second scan
  finds (the branch at 82 with a head), after the pop, is the best
  level remaining.
* `pop_best_rest`, after a pop: from the clear of the popped thread's
  `on` (pc 71) to the end of the second scan (pc 85), the level popped
  is no worse than the best remaining, the popped thread names no
  lock, and the best remaining is the least `tpri` of the threads
  that name the lock: lend_walk2's release, `turnstile_pop` then
  `turnstile_best` of what is left.
* `turnstile_change_pri`'s body, entered as the walk calls it (the
  thread's `on` read as the lock under the lock's chain, which
  `move_enrolled` of concurrency/turnstile2_named.lean keeps from pc
  98 to 122): `move_frame`, the body writes no word but `head`,
  `tail`, `tnext`, `tprev` and `tpri`, and `tpri` only at its store
  (pc 121) and only the thread's; `move_stays`, nothing to do (pc 100,
  the thread already at the level asked): the thread is on that level
  and says so; `move_lands`, the store at 121: after it the thread is
  the last of level `p` of the lock's turnstile, its `tpri` is `p`,
  its `on` the lock, and no other word has changed. So the body is
  the walk's `tpri[o] = p` on the words the walk reads, and the lists
  agree at the return.

What this does not say: the requeue of a RUNNABLE thread is the
scheduler's (G8), and that a level the walk lends is still the best
when it is read again is the walk's frame (w4 (b)).
-/

set_option warningAsError true
-- A simp that walks the listing to a pc needs more than the default depth.
set_option maxRecDepth 8000

namespace Concurrency.Turnstile2
open Model

variable {n : Nat} {s : Sys n}

/-! ## The best waiting level, a function of the state -/

/-- From level `q`, at most `f` levels: the first with a head, or
`q + f` when none has. The program's `best` with a bound. -/
def scanFrom (g : Store) (u : Nat) : Nat → Nat → Nat
  | q, 0 => q
  | q, f + 1 => if g "head" (u * NPRIO + q) = 0 then scanFrom g u (q + 1) f else q

/-- The best waiting level of turnstile `u`: the least level with a
head, NPRIO when there is none. -/
def bestLevel (g : Store) (u : Nat) : Nat := scanFrom g u 0 NPRIO

theorem scanFrom_spec (g : Store) (u : Nat) :
    ∀ f q, q ≤ scanFrom g u q f ∧ scanFrom g u q f ≤ q + f ∧
      (∀ j, q ≤ j → j < scanFrom g u q f → g "head" (u * NPRIO + j) = 0) ∧
      (scanFrom g u q f < q + f → g "head" (u * NPRIO + scanFrom g u q f) ≠ 0) := by
  intro f
  induction f with
  | zero => intro q; simp only [scanFrom]; refine ⟨Nat.le_refl _, Nat.le_refl _, ?_, ?_⟩ <;> intros <;> omega
  | succ f ih =>
    intro q
    by_cases hq : g "head" (u * NPRIO + q) = 0
    · simp only [scanFrom, hq, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4⟩ := ih (q + 1)
      refine ⟨by omega, by omega, fun j hj hj' => ?_, fun hl => h4 (by omega)⟩
      by_cases e : j = q
      · subst e; exact hq
      · exact h3 j (by omega) hj'
    · simp only [scanFrom, hq, ↓reduceIte]
      exact ⟨Nat.le_refl _, by omega, fun j hj hj' => by omega, fun _ => hq⟩

/-- The best level is at most NPRIO, every better level is empty, and
below NPRIO it has a head. -/
theorem bestLevel_spec (g : Store) (u : Nat) :
    bestLevel g u ≤ NPRIO ∧ emptyBelow g u (bestLevel g u) ∧
      (bestLevel g u < NPRIO → g "head" (u * NPRIO + bestLevel g u) ≠ 0) := by
  unfold bestLevel
  obtain ⟨-, h2, h3, h4⟩ := scanFrom_spec g u NPRIO 0
  rw [Nat.zero_add] at h2 h4
  exact ⟨h2, fun j hj => h3 j (Nat.zero_le _) hj, h4⟩

/-- A level with a head below which every level is empty is the best. -/
theorem bestLevel_eq {g : Store} {u q : Nat} (he : emptyBelow g u q) (hq : q < NPRIO)
    (hh : g "head" (u * NPRIO + q) ≠ 0) : bestLevel g u = q := by
  obtain ⟨h1, h2, h3⟩ := bestLevel_spec g u
  rcases Nat.lt_trichotomy (bestLevel g u) q with hl | e | hl
  · exact absurd (he _ hl) (h3 (by omega))
  · exact e
  · exact absurd (h2 q hl) hh

/-- Levels below `q` empty: the best is no better than `q`. -/
theorem le_bestLevel {g : Store} {u q : Nat} (he : emptyBelow g u q) (hq : q ≤ NPRIO) :
    q ≤ bestLevel g u := by
  obtain ⟨-, -, h3⟩ := bestLevel_spec g u
  refine Nat.not_lt.1 fun hl => ?_
  exact h3 (by omega) (he _ hl)

/-- A level with a head: the best is at least as good. -/
theorem bestLevel_le {g : Store} {u p : Nat}
    (hh : g "head" (u * NPRIO + p) ≠ 0) : bestLevel g u ≤ p := by
  obtain ⟨-, h2, -⟩ := bestLevel_spec g u
  exact Nat.not_lt.1 fun hl => hh (h2 p hl)

theorem chain_nil_iff {R : Nat → Nat → Prop} {h : Nat} {L : List Nat} (hc : Chain R h L) :
    L = [] ↔ h = 0 := by
  constructor
  · rintro rfl
    cases hc with
    | nil => rfl
  · rintro rfl; exact hc.zero

/-- The best level against any lists walked from the heads: the least
level whose list is not empty, NPRIO when all are. -/
theorem best_witness {W : Nat → List Nat} (hW : ∀ i, Chain (Nxt s.g) (s.g "head" i) (W i))
    (u : Nat) :
    bestLevel s.g u ≤ NPRIO ∧ (∀ j, j < bestLevel s.g u → W (u * NPRIO + j) = []) ∧
      (bestLevel s.g u < NPRIO → W (u * NPRIO + bestLevel s.g u) ≠ []) := by
  obtain ⟨h1, h2, h3⟩ := bestLevel_spec s.g u
  exact ⟨h1, fun j hj => (chain_nil_iff (hW _)).2 (h2 j hj),
    fun hl e => h3 hl ((chain_nil_iff (hW _)).1 e)⟩

/-! ## The best level is the least level said -/

/-- The pcs at which a CPU's `on` or `tpri` of one of its lock's
threads lags the lists: a block from its exchange on `on` to its store
of `tpri` (`enrolling`, `priStale`), a wake from its unlink to its
clear of `on` (`unlinked`), a move from its unlink to its store of
`tpri` (`unlinked`, `priStale`). All inside the chain section. -/
def lagging (c : Cpu) : Prop :=
  (18 ≤ c.pc ∧ c.pc ≤ 34) ∨ c.pc = 64 ∨ (66 ≤ c.pc ∧ c.pc ≤ 70) ∨ (107 ≤ c.pc ∧ c.pc ≤ 121)

theorem inCrit_of_lagging {c : Cpu} (h : lagging c) : inCrit c := by
  unfold lagging at h; unfold inCrit; omega

/-- A CPU whose role excuses `on` or `tpri` of a thread `τ` that
names `l` is a CPU at a lagging pc on `l`. -/
theorem excuse_on (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) {c : Fin n} {τ l : Nat}
    (hon : s.g "on" τ = l)
    (hx : unlinked (s.cpu c) τ ∨ enrolling (s.cpu c) τ ∨ priStale (s.cpu c) τ) :
    (s.cpu c).l "l" = l ∧ lagging (s.cpu c) := by
  obtain ⟨W, -, hC⟩ := (inv_reach hn h).lists
  rcases hx with ⟨ht, hp⟩ | ⟨hs, hp⟩ | ⟨hs, hp⟩ | ⟨ht, hp⟩
  · refine ⟨?_, by unfold lagging; unfold moving at hp; omega⟩
    rcases hp with hp | hp | hp
    · rw [← hon, ← ht]; exact ((hC c).onPop (Or.inl hp)).symm
    · rw [← hon, ← ht]; exact ((hC c).onPop (Or.inr hp)).symm
    · rw [← hon, ← ht]; exact ((hC c).onT (by unfold moving at hp; omega)).1.symm
  · refine ⟨?_, by unfold lagging; omega⟩
    rw [← hon, ← hs, (hC c).self (by omega)]; exact ((hC c).onSelf (by omega)).symm
  · refine ⟨?_, by unfold lagging; omega⟩
    rw [← hon, ← hs, (hC c).self (by omega)]; exact ((hC c).onSelf (by omega)).symm
  · refine ⟨?_, by unfold lagging; omega⟩
    rw [← hon, ← ht]; exact ((hC c).onT (by omega)).1.symm

/-- With no CPU lagging on lock `l`, the best level of the lock's
turnstile is the least `tpri` over the threads whose `on` names `l`,
and below NPRIO it is the head of that level's, a thread that names
`l` and says that level. lend_walk2.lean's `turnstile_best(l, NPRIO)`. -/
theorem best_is_min (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) {l : Nat} (hl0 : l ≠ 0)
    (hq : ∀ c, (s.cpu c).l "l" = l → ¬ lagging (s.cpu c)) :
    (∀ τ, s.g "on" τ = l → bestLevel s.g (s.g "lts" l) ≤ s.g "tpri" τ) ∧
    (bestLevel s.g (s.g "lts" l) < NPRIO →
      s.g "lts" l ≠ 0 ∧
      s.g "on" (s.g "head" (s.g "lts" l * NPRIO + bestLevel s.g (s.g "lts" l))) = l ∧
      s.g "tpri" (s.g "head" (s.g "lts" l * NPRIO + bestLevel s.g (s.g "lts" l))) =
        bestLevel s.g (s.g "lts" l)) := by
  obtain ⟨W, hL, hC⟩ := (inv_reach hn h).lists
  have noex : ∀ τ, s.g "on" τ = l → ∀ c,
      ¬ (unlinked (s.cpu c) τ ∨ enrolling (s.cpu c) τ ∨ priStale (s.cpu c) τ) :=
    fun τ hon c hx => by
      obtain ⟨e, hlag⟩ := excuse_on hn h hon hx
      exact hq c e hlag
  refine ⟨fun τ hon => ?_, fun hb => ?_⟩
  · have hon0 : s.g "on" τ ≠ 0 := by rw [hon]; exact hl0
    obtain ⟨-, -, h3⟩ := hL.onMem τ hon0 (fun c hc => noex τ hon c (Or.inl hc))
      (fun c hc => noex τ hon c (Or.inr (Or.inl hc)))
    obtain ⟨hlt, hm⟩ := h3 (fun c hc => noex τ hon c (Or.inr (Or.inr hc)))
    rw [hon] at hm
    exact bestLevel_le fun e => by
      rw [(chain_nil_iff (hL.chain _)).2 e] at hm; simp at hm
  · obtain ⟨-, -, h3⟩ := bestLevel_spec s.g (s.g "lts" l)
    have hh := h3 hb
    have hlts : s.g "lts" l ≠ 0 := fun e => by
      rw [e] at hh
      have := (chain_nil_iff (hL.chain (0 * NPRIO + bestLevel s.g 0))).1
        (by simpa using hL.zero _ (by rw [e] at hb; exact hb))
      exact hh this
    have hmem := (hL.chain _).head_mem hh
    have hon := hL.memOn l _ hlts ⟨_, hb, hmem⟩
    refine ⟨hlts, hon, hL.memPri l _ _ hb hlts hmem fun c hc => ?_⟩
    exact noex _ hon c (Or.inr (Or.inr hc))

/-- The hypothesis of `best_is_min` for a lock whose chain section a
CPU is in, at no lagging pc: by chain exclusion no other CPU is on the
lock. -/
theorem best_is_min_held (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (c : Fin n)
    (hc : inCrit (s.cpu c)) (hlag : ¬ lagging (s.cpu c)) :
    ∀ c', (s.cpu c').l "l" = (s.cpu c).l "l" → ¬ lagging (s.cpu c') := by
  intro c' e hlag'
  obtain ⟨W, -, hC⟩ := (inv_reach hn h).lists
  have := (inv_reach hn h).sameLock hC c' c (inCrit_of_lagging hlag') hc e
  subst this
  exact hlag hlag'

/-! ## What the wake's scans find -/

/-- The wake's first scan: at its exit (the branch at 56, a head in
`t`) and on to the unlink (pcs 60 to 63), `q` is the best level of
the lock's turnstile and `t` its head. -/
theorem wake_scan_best (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (c : Fin n)
    (hp : ((s.cpu c).pc = 56 ∧ (s.cpu c).l "t" ≠ 0) ∨ (60 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 63)) :
    (s.cpu c).l "ts" = s.g "lts" ((s.cpu c).l "l") ∧
    (s.cpu c).l "q" = bestLevel s.g (s.g "lts" ((s.cpu c).l "l")) ∧
    s.g "head" (iQ (s.cpu c)) = (s.cpu c).l "t" := by
  obtain ⟨W, -, hC⟩ := (inv_reach hn h).lists
  have hts := ((hC c).tsActive (by omega)).1
  have hb := (hC c).below (by omega)
  have ⟨hh, hq, ht0⟩ : s.g "head" (iQ (s.cpu c)) = (s.cpu c).l "t" ∧ (s.cpu c).l "q" < NPRIO ∧
      (s.cpu c).l "t" ≠ 0 := by
    rcases hp with ⟨hp, ht⟩ | hp
    · obtain ⟨e, hq⟩ := (hC c).tHead (Or.inl hp); exact ⟨e, hq, ht⟩
    · obtain ⟨ht, hq, e⟩ := (hC c).found hp; exact ⟨e, hq, ht⟩
  refine ⟨hts.symm, ?_, hh⟩
  rw [hts]
  exact (bestLevel_eq hb hq (by unfold iQ at hh; rw [hh]; exact ht0)).symm

/-- The wake's second scan, after the pop: at its exit (the branch at
82, a head in `t`), `q` is the best level remaining and `t` its head. -/
theorem second_scan_best (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = 82) (ht : (s.cpu c).l "t" ≠ 0) :
    (s.cpu c).l "ts" = s.g "lts" ((s.cpu c).l "l") ∧
    (s.cpu c).l "q" = bestLevel s.g (s.g "lts" ((s.cpu c).l "l")) ∧
    s.g "head" (iQ (s.cpu c)) = (s.cpu c).l "t" := by
  obtain ⟨W, -, hC⟩ := (inv_reach hn h).lists
  have hts := ((hC c).tsActive (by omega)).1
  obtain ⟨hh, hq⟩ := (hC c).tHead (Or.inr (Or.inr (Or.inl hp)))
  refine ⟨hts.symm, ?_, hh⟩
  rw [hts]
  exact (bestLevel_eq ((hC c).below (by omega)) hq (by unfold iQ at hh; rw [hh]; exact ht)).symm

/-- After a pop: from the clear of the popped thread's `on` (pc 71) to
the end of the second scan (pc 85), the popped level is no worse than
the best remaining, the popped thread names no lock, and the best
remaining is the least `tpri` over the threads that name the lock,
had by the head of its level. -/
theorem pop_best_rest (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (c : Fin n)
    (hp : 71 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 85) :
    (s.cpu c).l "q" ≤ bestLevel s.g ((s.cpu c).l "ts") ∧
    s.g "on" (poppedT (s.cpu c)) = 0 ∧
    (∀ τ, s.g "on" τ = (s.cpu c).l "l" →
      bestLevel s.g (s.g "lts" ((s.cpu c).l "l")) ≤ s.g "tpri" τ) ∧
    (bestLevel s.g (s.g "lts" ((s.cpu c).l "l")) < NPRIO →
      s.g "lts" ((s.cpu c).l "l") ≠ 0 ∧
      s.g "on" (s.g "head" (s.g "lts" ((s.cpu c).l "l") * NPRIO +
        bestLevel s.g (s.g "lts" ((s.cpu c).l "l")))) = (s.cpu c).l "l" ∧
      s.g "tpri" (s.g "head" (s.g "lts" ((s.cpu c).l "l") * NPRIO +
        bestLevel s.g (s.g "lts" ((s.cpu c).l "l")))) =
        bestLevel s.g (s.g "lts" ((s.cpu c).l "l"))) := by
  obtain ⟨W, -, hC⟩ := (inv_reach hn h).lists
  have hq : (s.cpu c).l "q" < NPRIO := by
    rcases (show (s.cpu c).pc ≤ 81 ∨ (s.cpu c).pc = 82 ∨ (s.cpu c).pc = 83 ∨
        (s.cpu c).pc = 84 ∨ (s.cpu c).pc = 85 by omega) with e | e | e | e | e
    · exact (hC c).qLtW (by omega)
    · exact ((hC c).tHead (by omega)).2
    · exact ((hC c).tNone (by omega)).2.2
    · exact (hC c).scanLt (by omega)
    · exact ((hC c).tHead (by omega)).2
  have hl0 : (s.cpu c).l "l" ≠ 0 := by have := (hC c).lRange (by omega); omega
  have hk : inCrit (s.cpu c) := by unfold inCrit; omega
  have hlag : ¬ lagging (s.cpu c) := by unfold lagging; omega
  exact ⟨le_bestLevel ((hC c).below (by omega)) (by omega), (hC c).onClr (by omega),
    best_is_min hn h hl0 (best_is_min_held hn h c hk hlag)⟩

/-! ## turnstile_change_pri -/

set_option maxHeartbeats 4000000 in
/-- The move's body writes no word but `head`, `tail`, `tnext`, `tprev`
and `tpri`, and `tpri` only at its store (pc 121), of its thread. -/
theorem move_frame (k : Fin n) (v : Nat) (hr : 98 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 122) :
    (∀ x i, x ≠ "head" → x ≠ "tail" → x ≠ "tnext" → x ≠ "tprev" → x ≠ "tpri" →
      (step prog s k v).g x i = s.g x i) ∧
    (∀ τ, ((s.cpu k).pc ≠ 121 ∨ τ ≠ (s.cpu k).l "t") →
      (step prog s k v).g "tpri" τ = s.g "tpri" τ) := by
  pc_cases (s.cpu k).pc : 98 .. 123 with hp
  · omega
  all_goals first
    | omega
    | (step_simp hp prog_eq
       refine ⟨fun x i h1 h2 h3 h4 h5 => ?_, fun τ hτ => ?_⟩ <;>
         (try split) <;> simp_all [Store.set_def])

/-- Nothing to do: at the test of the move (pc 100) with the thread's
level the level asked, the thread is on that level of the lock's
turnstile, enrolled on the lock. -/
theorem move_stays (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 100) (he : (s.cpu k).l "q" = (s.cpu k).l "p") :
    s.g "on" ((s.cpu k).l "t") = (s.cpu k).l "l" ∧
    s.g "tpri" ((s.cpu k).l "t") = (s.cpu k).l "p" ∧
    ∃ L, Chain (Nxt s.g) (s.g "head" (s.g "lts" ((s.cpu k).l "l") * NPRIO + (s.cpu k).l "p")) L ∧
      (s.cpu k).l "t" ∈ L := by
  obtain ⟨W, hL, hC⟩ := (inv_reach hn h).lists
  obtain ⟨hon, -⟩ := (hC k).onT (by omega)
  have hpri : s.g "tpri" ((s.cpu k).l "t") = (s.cpu k).l "p" := by rw [← he]; exact (hC k).qPri hp
  have hl0 : (s.cpu k).l "l" ≠ 0 := by have := (hC k).lRange (by omega); omega
  have hk : inCrit (s.cpu k) := by unfold inCrit; omega
  have hlag : ¬ lagging (s.cpu k) := by unfold lagging; omega
  have hq := best_is_min_held hn h k hk hlag
  have noex : ∀ c, ¬ (unlinked (s.cpu c) ((s.cpu k).l "t") ∨
      enrolling (s.cpu c) ((s.cpu k).l "t") ∨ priStale (s.cpu c) ((s.cpu k).l "t")) :=
    fun c hx => by
      obtain ⟨e, hl⟩ := excuse_on hn h hon hx
      exact hq c e hl
  obtain ⟨-, -, h3⟩ := hL.onMem _ (by rw [hon]; exact hl0) (fun c hc => noex c (Or.inl hc))
    (fun c hc => noex c (Or.inr (Or.inl hc)))
  obtain ⟨-, hm⟩ := h3 (fun c hc => noex c (Or.inr (Or.inr hc)))
  rw [hon, hpri] at hm
  exact ⟨hon, hpri, _, hL.chain _, hm⟩

set_option maxHeartbeats 4000000 in
/-- The move's store of `tpri` (pc 121): after it the thread is the
last of level `p` of the lock's turnstile, says `p`, is enrolled on
the lock, and no other word has changed. -/
theorem move_lands (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 121) :
    ((step prog s k v).cpu k).pc = 122 ∧ (s.cpu k).l "p" < NPRIO ∧
    (step prog s k v).g "tpri" ((s.cpu k).l "t") = (s.cpu k).l "p" ∧
    (step prog s k v).g "on" ((s.cpu k).l "t") = (s.cpu k).l "l" ∧
    (∃ L, Chain (Nxt (step prog s k v).g)
        ((step prog s k v).g "head" ((step prog s k v).g "lts" ((s.cpu k).l "l") * NPRIO +
          (s.cpu k).l "p")) L ∧ L.getLast? = some ((s.cpu k).l "t")) ∧
    ∀ x i, (x ≠ "tpri" ∨ i ≠ (s.cpu k).l "t") → (step prog s k v).g x i = s.g x i := by
  obtain ⟨W, hL, hC⟩ := (inv_reach hn h).lists
  obtain ⟨hts, -⟩ := (hC k).tsActive (by omega)
  have hpr := (hC k).pRange (by omega)
  obtain ⟨hon, -⟩ := (hC k).onT (by omega)
  have hlast := (hC k).last2 (by omega)
  have hch := hL.chain (iP (s.cpu k))
  unfold iP at hlast hch
  rw [← hts] at hlast hch
  step_simp hp prog_eq
  refine ⟨by simp, hpr, by simp [Store.set_def], by simp [Store.set_def, hon], ⟨_, ?_, hlast⟩, ?_⟩
  · simp only [Store.set_def, show ("head" = "tpri") = False from by decide,
      show ("lts" = "tpri") = False from by decide, false_and, ↓reduceIte]
    exact hch.congr_on fun a _ b => by simp [Nxt, Store.set_def]
  · intro x i hx
    simp only [Store.set_def]
    rw [ite_eq_right (by rintro ⟨rfl, rfl⟩; simp at hx)]

/-- info: 'Concurrency.Turnstile2.best_witness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms best_witness
/-- info: 'Concurrency.Turnstile2.best_is_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms best_is_min
/-- info: 'Concurrency.Turnstile2.wake_scan_best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_scan_best
/-- info: 'Concurrency.Turnstile2.second_scan_best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms second_scan_best
/-- info: 'Concurrency.Turnstile2.pop_best_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pop_best_rest
/-- info: 'Concurrency.Turnstile2.move_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms move_frame
/-- info: 'Concurrency.Turnstile2.move_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms move_stays
/-- info: 'Concurrency.Turnstile2.move_lands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms move_lands

end Concurrency.Turnstile2
