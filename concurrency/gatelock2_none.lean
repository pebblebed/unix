-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock2_cand
import concurrency.turnstile2_export

/-!
# concurrency/gatelock2_none.lean

When a release leaves nobody enrolled, of concurrency/gatelock2.lean's
listing, on at most `MAX_CPUS = 8` CPUs under SC (Linear PEB-1144).
This is concurrency/lendlock2_none.lean at the gate-word listing's
pcs; turnstile2's pcs are its own.

* `agent_holds`: a turnstile2 agent in its critical section is a
  CPU holding its lock's class's chain.
* `enrolled_queued`, `einv_reach`: while a release holds its lock's
  chain with no thread in hand, an enrolled thread means the lock
  names a turnstile with a level that has a head.
* `none_at`, `lts_gone`: so no turnstile there means nobody is
  enrolled, and past the pop of the last sleeper there is none.
* `scan_finds`: the release's second scan found a level, or nobody
  is enrolled.

Of this listing: the statements are of the release that pops, which
is as in concurrency/gatelock_none.lean. What differs is who else
writes a level's head: the losing release's mover (442, 453) beside
the enroller's (223, 234), under the chain of the lock it has
hopped to, with its level a level by gatelock2_scan.lean's `pW`
(the first invariant's `pB` is of the enroller's walk). Read
against the listing: the second mover's two stores are the first's
at + 219.
`enrolled_queued` and `none_at` are also of the losing release
where it has read its lock's turnstile word and at its exit (313 to
316, 460): the queue's agents of its CPU are idle there
(`phi_quietB`, decided), and the argument is the popping
release's.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Concurrency.GateLock2
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS BLOCKED RUNNING RUNNABLE)
open Concurrency.Turnstile2 (unlinked enrolling priStale lagging member inCrit)

variable {n : Nat} {s : Sys n} {s2 : Sys (n + n)}

/-! ## Agent critical sections map back to chain ownership in `gatelock2` -/

/-- `turnstile2`'s lagging pcs. -/
abbrev lagP (q : Nat) : Prop :=
  (18 ≤ q ∧ q ≤ 34) ∨ q = 64 ∨ (66 ≤ q ∧ q ≤ 70) ∨ (107 ≤ q ∧ q ≤ 121)

def lagB (q : Nat) : Bool := decide (lagP q)

theorem phi_quietB : ∀ p, p < 598 →
    (p = 463 ∨ p = 467 ∨ (485 ≤ p ∧ p ≤ 555) ∨ (313 ≤ p ∧ p ≤ 316) ∨ p = 460) →
    lagB (phiA p) = false ∧ lagB (phiM p) = false := by
  decide +kernel

theorem phi_quiet {p : Nat} (hN : p < 598)
    (hp : p = 463 ∨ p = 467 ∨ (485 ≤ p ∧ p ≤ 555) ∨ (313 ≤ p ∧ p ≤ 316) ∨ p = 460) :
    ¬ lagP (phiA p) ∧ ¬ lagP (phiM p) := by
  obtain ⟨a1, a2⟩ := phi_quietB p hN hp
  exact ⟨of_decide_eq_false a1, of_decide_eq_false a2⟩

theorem phiA_last : ∀ p, p < 598 → 489 ≤ p → p ≤ 491 → 75 ≤ phiA p ∧ phiA p ≤ 77 := by
  decide +kernel

/-- Any `turnstile2` agent in `inCrit` on lock `b` belongs to a CPU `j` holding
`cls[b] + 1` in `gatelock2`. -/
theorem agent_holds (hI : Inv s) (hK : Claim s) (hR : Rel s s2)
    {c : Fin (n + n)} (hcr : inCrit (s2.cpu c)) :
    (∀ j : Fin n, c = aI j →
      Holds (s.cpu j) (s.g "cls" ((s2.cpu c).l "l") + 1)) ∧
    (∀ j : Fin n, c = mI j →
      Holds (s.cpu j) (s.g "cls" ((s2.cpu c).l "l") + 1)) := by
  constructor
  · intro j ej; subst ej
    have hpc : (54 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 245) ∨
        (461 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 547) := by
      have h1 := hcr
      unfold inCrit at h1
      rw [(hR.cpu j).apc] at h1
      exact (phiA_inCrit_iff _).1 h1
    have hl : (s2.cpu (aI j)).l "l" = (s.cpu j).l "l" := by
      have hla : lA (s.cpu j).pc = true := by
        simp only [lA, rg, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
      exact l_of hR j hla
    rw [hl]
    rcases hpc with hp | hp
    · exact outHolds hI (by unfold outerP; omega)
    · exact relHolds hI (by unfold relP; omega)
  · intro j ej; subst ej
    have hpc : (215 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 238) ∨
        (434 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 457) := by
      have h1 := hcr
      unfold inCrit at h1
      rw [(hR.cpu j).mpc] at h1
      exact (phiM_inCrit_iff _).1 h1
    have hl : (s2.cpu (mI j)).l "l" = (s.cpu j).l "l2" := by
      have hbm : bM (s.cpu j).pc = true := by simp [bM, rg]; omega
      simpa [ρm] using (hR.cpu j).lm "l2" (by simp [tracked, trM, hbm])
    rw [hl]
    have hpass := (hK.cpu j).passK (by omega)
    rw [← hpass.2.1]
    exact Or.inr (Or.inl ⟨by unfold hopNewP; omega, rfl⟩)

/-- **A thread enrolled on a lock whose chain a release holds, with
no thread of the queue in hand, is queued**: the lock names a
turnstile, and one of its level heads is a thread. -/
theorem enrolled_queued (hn : n ≤ MAX_CPUS)
    (h : Reach prog (init n) s) {τ : Nat} (k : Fin n)
    (hon : s.g "on" τ = (s.cpu k).l "l")
    (hk : (s.cpu k).pc = 463 ∨ (s.cpu k).pc = 467 ∨
      (485 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 555) ∨
      (313 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 316) ∨ (s.cpu k).pc = 460) :
    s.g "lts" ((s.cpu k).l "l") ≠ 0 ∧
      ∃ p, p < 4 ∧ s.g "head" (s.g "lts" ((s.cpu k).l "l") * 4 + p) ≠ 0 := by
  have hI := inv_reach h
  have hK := claim_reach hn h
  obtain ⟨s2, hR, hT, hr2⟩ := view_inv hn h
  obtain ⟨W, hL, -⟩ := hT.lists
  have hl0 : (s.cpu k).l "l" ≠ 0 := ((hI.cpu k).relL (by omega)).2
  have hk' : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "l") + 1) :=
    relHolds hI (by unfold relP; omega)
  obtain ⟨q1, q2⟩ := phi_quiet (p := (s.cpu k).pc) (by omega) hk
  have hon2 : s2.g "on" τ = (s.cpu k).l "l" := by rw [hR.mem.lw "on" (by decide)]; exact hon
  have noex : ∀ c, ¬ (unlinked (s2.cpu c) τ ∨ enrolling (s2.cpu c) τ ∨ priStale (s2.cpu c) τ) := by
    intro c hx
    obtain ⟨e, hlag⟩ := Concurrency.Turnstile2.excuse_on (agents_le hn) hr2 hon2 hx
    have hcr := Concurrency.Turnstile2.inCrit_of_lagging hlag
    rcases agent_cases c with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hh := (agent_holds hI hK hR hcr).1 j rfl
      rw [e] at hh
      have ejk : j = k := hI.chains.one j k _ hh hk'
      subst ejk
      have hl : lagP (s2.cpu (aI j)).pc := hlag
      rw [(hR.cpu j).apc] at hl
      exact q1 hl
    · have hh := (agent_holds hI hK hR hcr).2 j rfl
      rw [e] at hh
      have ejk : j = k := hI.chains.one j k _ hh hk'
      subst ejk
      have hl : lagP (s2.cpu (mI j)).pc := hlag
      rw [(hR.cpu j).mpc] at hl
      exact q2 hl
  obtain ⟨h1, h2, -⟩ := hL.onMem τ (by rw [hon2]; exact hl0)
    (fun c hc => noex c (Or.inl hc)) (fun c hc => noex c (Or.inr (Or.inl hc)))
  rw [hon2] at h1 h2
  obtain ⟨p, hp, hm⟩ := h2
  have hch := hL.chain (s2.g "lts" ((s.cpu k).l "l") * Concurrency.Turnstile2.NPRIO + p)
  have hne : s2.g "head" (s2.g "lts" ((s.cpu k).l "l") * Concurrency.Turnstile2.NPRIO + p) ≠ 0 := by
    intro e0
    rw [e0] at hch
    rw [hch.zero] at hm
    exact absurd hm (by simp)
  rw [hR.mem.lw "lts" (by decide)] at h1
  rw [hR.mem.lw "head" (by decide), hR.mem.lw "lts" (by decide)] at hne
  exact ⟨h1, p, hp, hne⟩

/-- **Nobody is enrolled on a lock that names no turnstile**, its
chain held by a release with no thread of the queue in hand. -/
theorem none_at (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (k : Fin n)
    (hk : (s.cpu k).pc = 463 ∨ (s.cpu k).pc = 467 ∨
      (485 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 555) ∨
      (313 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 316) ∨ (s.cpu k).pc = 460)
    (hz : s.g "lts" ((s.cpu k).l "l") = 0) : ∀ τ, s.g "on" τ ≠ (s.cpu k).l "l" :=
  fun _ hon => (enrolled_queued hn h k hon hk).1 hz

/-- Past the pop of its last sleeper the lock names no turnstile. -/
theorem lts_gone (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (k : Fin n) (hk : 489 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 491) :
    s.g "lts" ((s.cpu k).l "l") = 0 := by
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn h
  obtain ⟨W, -, hC⟩ := hT.lists
  have hp := phiA_last _ (by omega) hk.1 hk.2
  have hgone := (hC (aI k)).ltsGone (by rw [(hR.cpu k).apc]; omega)
  have hla : lA (s.cpu k).pc = true := by
    simp only [lA, rg, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
  rw [l_of hR k hla, hR.mem.lw "lts" (by decide)] at hgone
  exact hgone

/-! ## Disjointness of turnstile `head` stores across chain holders -/

/-- Any `head` store by CPU `k` (`91`, `223`, `234`, `477`) writes to a turnstile
`tq` equal to `lts[b]` (and nonzero) for a lock `b` whose chain `k` holds. -/
theorem head_write_tq (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {k : Fin n}
    (hp : (s.cpu k).pc = 91 ∨ (s.cpu k).pc = 223 ∨ (s.cpu k).pc = 234 ∨ (s.cpu k).pc = 477 ∨
      (s.cpu k).pc = 442 ∨ (s.cpu k).pc = 453) :
    ∃ b, Holds (s.cpu k) (s.g "cls" b + 1) ∧ s.g "lts" b = (s.cpu k).l "tq" ∧
      (s.cpu k).l "tq" ≠ 0 := by
  have hI := inv_reach hr
  have hK := claim_reach hn hr
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
  obtain ⟨W, -, hC⟩ := hT.lists
  rcases hp with hp | hp | hp | hp | hp | hp
  · refine ⟨(s.cpu k).l "l", outHolds hI (by unfold outerP; omega), ?_⟩
    have hact := (hC (aI k)).tsActive (by rw [(hR.cpu k).apc, hp]; decide)
    have hla : lA (s.cpu k).pc = true := by rw [hp]; decide
    have htq : (s2.cpu (aI k)).l "ts" = (s.cpu k).l "tq" := by
      have htr : tracked trA (s.cpu k).pc "tq" = true := by rw [hp]; decide
      simpa [ρa] using (hR.cpu k).la "tq" htr
    rw [l_of hR k hla, htq, hR.mem.lw "lts" (by decide)] at hact
    exact hact
  · refine ⟨(s.cpu k).l "l2", ?_, ?_⟩
    · have hpass := (hK.cpu k).passK (by omega)
      rw [← hpass.2.1]; exact Or.inr (Or.inl ⟨by unfold hopNewP; omega, rfl⟩)
    · have hact := (hC (mI k)).tsActive (by rw [(hR.cpu k).mpc, hp]; decide)
      have hl2 : (s2.cpu (mI k)).l "l" = (s.cpu k).l "l2" := by
        have htr : tracked trM (s.cpu k).pc "l2" = true := by rw [hp]; decide
        simpa [ρm] using (hR.cpu k).lm "l2" htr
      have htq : (s2.cpu (mI k)).l "ts" = (s.cpu k).l "tq" := by
        have htr : tracked trM (s.cpu k).pc "tq" = true := by rw [hp]; decide
        simpa [ρm] using (hR.cpu k).lm "tq" htr
      rw [hl2, htq, hR.mem.lw "lts" (by decide)] at hact
      exact hact
  · refine ⟨(s.cpu k).l "l2", ?_, ?_⟩
    · have hpass := (hK.cpu k).passK (by omega)
      rw [← hpass.2.1]; exact Or.inr (Or.inl ⟨by unfold hopNewP; omega, rfl⟩)
    · have hact := (hC (mI k)).tsActive (by rw [(hR.cpu k).mpc, hp]; decide)
      have hl2 : (s2.cpu (mI k)).l "l" = (s.cpu k).l "l2" := by
        have htr : tracked trM (s.cpu k).pc "l2" = true := by rw [hp]; decide
        simpa [ρm] using (hR.cpu k).lm "l2" htr
      have htq : (s2.cpu (mI k)).l "ts" = (s.cpu k).l "tq" := by
        have htr : tracked trM (s.cpu k).pc "tq" = true := by rw [hp]; decide
        simpa [ρm] using (hR.cpu k).lm "tq" htr
      rw [hl2, htq, hR.mem.lw "lts" (by decide)] at hact
      exact hact
  · refine ⟨(s.cpu k).l "l", relHolds hI (by unfold relP; omega), ?_⟩
    have hact := (hC (aI k)).tsActive (by rw [(hR.cpu k).apc, hp]; decide)
    have hla : lA (s.cpu k).pc = true := by rw [hp]; decide
    have htq : (s2.cpu (aI k)).l "ts" = (s.cpu k).l "tq" := by
      have htr : tracked trA (s.cpu k).pc "tq" = true := by rw [hp]; decide
      simpa [ρa] using (hR.cpu k).la "tq" htr
    rw [l_of hR k hla, htq, hR.mem.lw "lts" (by decide)] at hact
    exact hact
  · refine ⟨(s.cpu k).l "l2", ?_, ?_⟩
    · have hpass := (hK.cpu k).passK (by omega)
      rw [← hpass.2.1]; exact Or.inr (Or.inl ⟨by unfold hopNewP; omega, rfl⟩)
    · have hact := (hC (mI k)).tsActive (by rw [(hR.cpu k).mpc, hp]; decide)
      have hl2 : (s2.cpu (mI k)).l "l" = (s.cpu k).l "l2" := by
        have htr : tracked trM (s.cpu k).pc "l2" = true := by rw [hp]; decide
        simpa [ρm] using (hR.cpu k).lm "l2" htr
      have htq : (s2.cpu (mI k)).l "ts" = (s.cpu k).l "tq" := by
        have htr : tracked trM (s.cpu k).pc "tq" = true := by rw [hp]; decide
        simpa [ρm] using (hR.cpu k).lm "tq" htr
      rw [hl2, htq, hR.mem.lw "lts" (by decide)] at hact
      exact hact
  · refine ⟨(s.cpu k).l "l2", ?_, ?_⟩
    · have hpass := (hK.cpu k).passK (by omega)
      rw [← hpass.2.1]; exact Or.inr (Or.inl ⟨by unfold hopNewP; omega, rfl⟩)
    · have hact := (hC (mI k)).tsActive (by rw [(hR.cpu k).mpc, hp]; decide)
      have hl2 : (s2.cpu (mI k)).l "l" = (s.cpu k).l "l2" := by
        have htr : tracked trM (s.cpu k).pc "l2" = true := by rw [hp]; decide
        simpa [ρm] using (hR.cpu k).lm "l2" htr
      have htq : (s2.cpu (mI k)).l "ts" = (s.cpu k).l "tq" := by
        have htr : tracked trM (s.cpu k).pc "tq" = true := by rw [hp]; decide
        simpa [ρm] using (hR.cpu k).lm "tq" htr
      rw [hl2, htq, hR.mem.lw "lts" (by decide)] at hact
      exact hact

/-- Any `head` store by CPU `k` writes to a turnstile distinct from `lts[l']`
for any lock `l'` whose chain another CPU `c ≠ k` holds. -/
theorem head_write_tq_ne (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {k c : Fin n}
    (hck : c ≠ k)
    (hp : (s.cpu k).pc = 91 ∨ (s.cpu k).pc = 223 ∨ (s.cpu k).pc = 234 ∨ (s.cpu k).pc = 477 ∨
      (s.cpu k).pc = 442 ∨ (s.cpu k).pc = 453)
    {l' : Nat} (hc : Holds (s.cpu c) (s.g "cls" l' + 1)) :
    s.g "lts" l' ≠ (s.cpu k).l "tq" := by
  have hI := inv_reach hr
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
  obtain ⟨W, hL, -⟩ := hT.lists
  obtain ⟨b, hk, hlts, hne0⟩ := head_write_tq hn hr hp
  intro e
  have hne : l' ≠ b := lock_ne_of_chain hI hck hc hk
  have h1 : s2.g "lts" b ≠ 0 := by rw [hR.mem.lw "lts" (by decide), hlts]; exact hne0
  have h2 : s2.g "lts" b = s2.g "lts" l' := by
    rw [hR.mem.lw "lts" (by decide), hR.mem.lw "lts" (by decide), hlts, e]
  exact hne (hL.ltsInj b l' h1 h2).symm

/-- At a `head` store (`91`, `223`, `234`, `477`), the level index written is `< 4`. -/
theorem head_write_lvl (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {k : Fin n} :
    ((s.cpu k).pc = 91 → (s.cpu k).l "p" < 4) ∧
    ((s.cpu k).pc = 223 → (s.cpu k).l "q" < 4) ∧
    ((s.cpu k).pc = 234 → (s.cpu k).l "p" < 4) ∧
    ((s.cpu k).pc = 477 → (s.cpu k).l "q" < 4) ∧
    ((s.cpu k).pc = 442 → (s.cpu k).l "q" < 4) ∧
    ((s.cpu k).pc = 453 → (s.cpu k).l "p" < 4) := by
  have hI := inv_reach hr
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
  obtain ⟨W, -, hC⟩ := hT.lists
  refine ⟨fun hp => by simpa [NPRIO, Concurrency.Lend.NPRIO] using (hI.cpu k).pB (by omega),
    fun hp => ?_,
    fun hp => by simpa [NPRIO, Concurrency.Lend.NPRIO] using (hI.cpu k).pB (by omega),
    fun hp => ?_, fun hp => ?_,
    fun hp => by
      simpa [NPRIO, Concurrency.Lend.NPRIO] using
        ((vinv_reach hn hr).scan k).pW (by omega) (Or.inr (Or.inl (by omega)))⟩
  · have hq := (hC (mI k)).qLt (by rw [(hR.cpu k).mpc, hp]; decide)
    have htr : tracked trM (s.cpu k).pc "q" = true := by rw [hp]; decide
    have eqq : (s2.cpu (mI k)).l "q" = (s.cpu k).l "q" := by
      simpa [ρm] using (hR.cpu k).lm "q" htr
    rw [eqq] at hq; exact hq
  · have hfd := (hC (aI k)).found (by rw [(hR.cpu k).apc, hp]; decide)
    have htr : tracked trA (s.cpu k).pc "q" = true := by rw [hp]; decide
    have eqq : (s2.cpu (aI k)).l "q" = (s.cpu k).l "q" := by
      simpa [ρa] using (hR.cpu k).la "q" htr
    rw [eqq] at hfd; exact hfd.2.1
  · have hq := (hC (mI k)).qLt (by rw [(hR.cpu k).mpc, hp]; decide)
    have htr : tracked trM (s.cpu k).pc "q" = true := by rw [hp]; decide
    have eqq : (s2.cpu (mI k)).l "q" = (s.cpu k).l "q" := by
      simpa [ρm] using (hR.cpu k).lm "q" htr
    rw [eqq] at hq; exact hq

/-! ## The release's second scan: the levels below `q` are empty -/

/-- The per-CPU clauses of the release's second scan. -/
structure ECpu (g : Store) (c : Cpu) : Prop where
  /-- The scan has found no level yet. -/
  e4 : ((507 ≤ c.pc ∧ c.pc ≤ 514) ∨ (517 ≤ c.pc ∧ c.pc ≤ 519)) → c.l "p" = 4
  eq : ((512 ≤ c.pc ∧ c.pc ≤ 514) ∨ (517 ≤ c.pc ∧ c.pc ≤ 519)) → c.l "q" ≤ 4
  /-- `tq` holds `lts[l]` throughout the scan (`508..519`). -/
  rq : (508 ≤ c.pc ∧ c.pc ≤ 519) → c.l "tq" = g "lts" (c.l "l")
  /-- Inside the loop body (`513..515`), `q < 4`. -/
  rqp : (513 ≤ c.pc ∧ c.pc ≤ 515) → c.l "q" < 4
  /-- The levels below `q` are empty. -/
  eb : ((512 ≤ c.pc ∧ c.pc ≤ 514) ∨ (517 ≤ c.pc ∧ c.pc ≤ 519)) → ∀ j, j < c.l "q" →
    g "head" (c.l "tq" * 4 + j) = 0
  eh : c.pc = 514 → c.l "h" = g "head" (c.l "tq" * 4 + c.l "q")
  ez : (517 ≤ c.pc ∧ c.pc ≤ 518) → c.l "q" < 4 ∧ g "head" (c.l "tq" * 4 + c.l "q") = 0
  /-- The scan is over: a level was found, or the lock names no
  turnstile, or every level of its turnstile is empty. -/
  ed : (c.pc = 509 ∨ c.pc = 516 ∨ c.pc = 520) → c.l "p" < 4 ∨ g "lts" (c.l "l") = 0 ∨ ∀ j, j < 4 →
    g "head" (g "lts" (c.l "l") * 4 + j) = 0

/-- **The scan's invariant.** -/
def EInv (s : Sys n) : Prop := ∀ c, ECpu s.g (s.cpu c)

def sne4 (p : Nat) : Bool := rg 507 514 p || rg 517 519 p
def sneq (p : Nat) : Bool := rg 512 514 p || rg 517 519 p
def snrq (p : Nat) : Bool := rg 508 519 p
def snrqp (p : Nat) : Bool := rg 513 515 p
def sneb (p : Nat) : Bool := rg 512 514 p || rg 517 519 p
def sneh (p : Nat) : Bool := p == 514
def snez (p : Nat) : Bool := rg 517 518 p
def sned (p : Nat) : Bool := p == 509 || p == 516 || p == 520

def snOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "head" && ins.keepsW "lts" &&
  (ins.nextPcs p).all fun q =>
    stayOK sne4 ["p"] p q ins.def? &&
    stayOK sneq ["q"] p q ins.def? &&
    stayOK snrq ["tq", "l"] p q ins.def? &&
    stayOK snrqp ["q"] p q ins.def? &&
    stayOK sneb ["q", "tq"] p q ins.def? &&
    stayOK sneh ["h", "tq", "q"] p q ins.def? &&
    stayOK snez ["q", "tq"] p q ins.def? &&
    stayOK sned ["p", "l"] p q ins.def?

def snPcs : List Nat := [84, 91, 223, 234, 442, 453, 477, 488, 506, 507, 508, 511, 512, 513, 514, 515, 518]

theorem tblSn : allPcs progL.1 598 (fun p => snPcs.contains p) snOK = true := by
  decide +kernel

theorem ECpu.congr {g g' : Store} {c : Cpu} (h : ECpu g c)
    (h1 : g' "head" = g "head") (h2 : g' "lts" = g "lts") : ECpu g' c :=
  ⟨h.e4, h.eq, by rw [h2]; exact h.rq, h.rqp, by rw [h1]; exact h.eb, by rw [h1]; exact h.eh,
   by rw [h1]; exact h.ez, by rw [h1, h2]; exact h.ed⟩

theorem ECpu.keep {g : Store} {c c' : Cpu} {d : Option String} (h : ECpu g c)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (hk : (stayOK sne4 ["p"] c.pc c'.pc d &&
      stayOK sneq ["q"] c.pc c'.pc d &&
      stayOK snrq ["tq", "l"] c.pc c'.pc d &&
      stayOK snrqp ["q"] c.pc c'.pc d &&
      stayOK sneb ["q", "tq"] c.pc c'.pc d &&
      stayOK sneh ["h", "tq", "q"] c.pc c'.pc d &&
      stayOK snez ["q", "tq"] c.pc c'.pc d &&
      stayOK sned ["p", "l"] c.pc c'.pc d) = true) : ECpu g c' := by
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩ := hk
  refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq j hj => ?_,
    fun hq => ?_, fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨a1, a2⟩ := stay_sound (R := sne4) k1 (by simp only [sne4, Bool.or_eq_true, rg_iff]; omega)
    simp only [sne4, Bool.or_eq_true, rg_iff] at a1
    rw [hl _ (a2 "p" (by simp))]; exact h.e4 (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := sneq) k2 (by simp only [sneq, Bool.or_eq_true, rg_iff]; omega)
    simp only [sneq, Bool.or_eq_true, rg_iff] at a1
    rw [hl _ (a2 "q" (by simp))]; exact h.eq (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := snrq) k3 (by simp only [snrq, rg_iff]; omega)
    simp only [snrq, rg_iff] at a1
    rw [hl _ (a2 "tq" (by simp)), hl _ (a2 "l" (by simp))]; exact h.rq (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := snrqp) k4 (by simp only [snrqp, rg_iff]; omega)
    simp only [snrqp, rg_iff] at a1
    rw [hl _ (a2 "q" (by simp))]; exact h.rqp (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := sneb) k5 (by simp only [sneb, Bool.or_eq_true, rg_iff]; omega)
    simp only [sneb, Bool.or_eq_true, rg_iff] at a1
    rw [hl _ (a2 "q" (by simp))] at hj
    rw [hl _ (a2 "tq" (by simp))]; exact h.eb (by omega) j hj
  · obtain ⟨a1, a2⟩ := stay_sound (R := sneh) k6 (by simp only [sneh, beq_iff_eq]; omega)
    simp only [sneh, beq_iff_eq] at a1
    rw [hl _ (a2 "h" (by simp)), hl _ (a2 "tq" (by simp)), hl _ (a2 "q" (by simp))]
    exact h.eh a1
  · obtain ⟨a1, a2⟩ := stay_sound (R := snez) k7 (by simp only [snez, rg_iff]; omega)
    simp only [snez, rg_iff] at a1
    rw [hl _ (a2 "q" (by simp)), hl _ (a2 "tq" (by simp))]; exact h.ez (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := sned) k8 (by simp only [sned, Bool.or_eq_true, beq_iff_eq]; omega)
    simp only [sned, Bool.or_eq_true, beq_iff_eq] at a1
    rw [hl _ (a2 "p" (by simp)), hl _ (a2 "l" (by simp))]; exact h.ed (by omega)

/-- Another CPU's clauses across a store to `head[tq * 4 + lv]` with `lv < 4`
where `tq ≠ g "lts" (c.l "l")` whenever `c` is in `relP`. -/
theorem ECpu.frameH {g : Store} {c : Cpu} {tq lv val : Nat} (h : ECpu g c)
    (hlv : lv < 4) (htq : relP c.pc → g "lts" (c.l "l") ≠ tq) :
    ECpu (g.set "head" (tq * 4 + lv) val) c := by
  have hl : (g.set "head" (tq * 4 + lv) val) "lts" = g "lts" := by funext y; simp [Store.set_def]
  have hne : ∀ (hr : relP c.pc) (j : Nat), j < 4 → g "lts" (c.l "l") * 4 + j ≠ tq * 4 + lv := by
    intro hr j hj e
    exact htq hr (by omega)
  refine ⟨h.e4, h.eq, by rw [hl]; exact h.rq, h.rqp, fun hq j hj => ?_, fun hq => ?_,
    fun hq => ?_, fun hq => ?_⟩
  · have hq4 := h.eq hq
    have hrq := h.rq (by omega)
    have hidx : c.l "tq" * 4 + j ≠ tq * 4 + lv := by
      rw [hrq]; exact hne (by unfold relP; omega) j (by omega)
    simp only [Store.set_def, hidx, and_false, ↓reduceIte]; exact h.eb hq j hj
  · have hrq := h.rq (by omega)
    have hq4 := h.rqp (by omega)
    have hidx : c.l "tq" * 4 + c.l "q" ≠ tq * 4 + lv := by
      rw [hrq]; exact hne (by unfold relP; omega) _ hq4
    simp only [Store.set_def, hidx, and_false, ↓reduceIte]; exact h.eh hq
  · have hz := h.ez hq
    have hrq := h.rq (by omega)
    have hidx : c.l "tq" * 4 + c.l "q" ≠ tq * 4 + lv := by
      rw [hrq]; exact hne (by unfold relP; omega) _ hz.1
    simp only [Store.set_def, hidx, and_false, ↓reduceIte]; exact hz
  · rw [hl]
    rcases h.ed hq with a | a | a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · refine Or.inr (Or.inr fun j hj => ?_)
      have hidx := hne (by unfold relP; omega) j hj
      simp only [Store.set_def, hidx, and_false, ↓reduceIte]; exact a j hj

/-- Another CPU's clauses across a store to `lts[b]` where `c` does not hold `cls[b] + 1`. -/
theorem ECpu.frameL {g : Store} {c : Cpu} {b val : Nat} (h : ECpu g c)
    (hne : relP c.pc → c.l "l" ≠ b) : ECpu (g.set "lts" b val) c := by
  have hh : (g.set "lts" b val) "head" = g "head" := by funext y; simp [Store.set_def]
  refine ⟨h.e4, h.eq, fun hq => ?_, h.rqp, by rw [hh]; exact h.eb, by rw [hh]; exact h.eh,
    by rw [hh]; exact h.ez, fun hq => ?_⟩
  · have := hne (by unfold relP; omega)
    simp only [Store.set_def, true_and, this, ↓reduceIte]; exact h.rq hq
  · have := hne (by unfold relP; omega)
    rw [hh]
    simp only [Store.set_def, true_and, this, ↓reduceIte]; exact h.ed hq

theorem EInv.loc (hE : EInv s) (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (h1 : g' "head" = s.g "head") (h2 : g' "lts" = s.g "lts") (hk : ECpu s.g c') :
    EInv { g := g', cpu := upd s.cpu k c', ctx := ctx } := by
  intro c
  show ECpu g' (upd s.cpu k c' c)
  by_cases e : c = k
  · subst e; rw [upd_same]; exact hk.congr h1 h2
  · rw [upd_ne _ _ _ _ e]; exact (hE c).congr h1 h2

theorem neutral_e {k : Fin n} {v : Nat} {ins : Instr} (hE : EInv s)
    (hi : prog[(s.cpu k).pc]? = some ins) (hx : snOK (s.cpu k).pc ins = true) :
    EInv (step prog s k v) := by
  simp only [snOK, Bool.and_eq_true, List.all_eq_true] at hx
  obtain ⟨⟨⟨hpl, k1⟩, k2⟩, hq⟩ := hx
  rw [step_plain hi hpl]
  have hq' := hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
  exact hE.loc k (exec_keepsW k1 _ _ _) (exec_keepsW k2 _ _ _)
    ((hE k).keep (exec_frame _ _ _ _) (by simpa only [Bool.and_eq_true] using hq'))

theorem p84 : prog[84]? = some (.store (Ref.at "lts" (.var "l")) (.var "tq")) := by rw [progL.2]; rfl
theorem p91 : prog[91]? = some (.store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "p")))
    (.var "self")) := by rw [progL.2]; rfl
theorem p223 : prog[223]? = some (.store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q")))
    (.var "n")) := by rw [progL.2]; rfl
theorem p234 : prog[234]? = some (.store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "p")))
    (.var "o")) := by rw [progL.2]; rfl
theorem p442 : prog[442]? = some (.store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q")))
    (.var "n")) := by rw [progL.2]; rfl
theorem p453 : prog[453]? = some (.store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "p")))
    (.var "o")) := by rw [progL.2]; rfl
theorem p477 : prog[477]? = some (.store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q")))
    (.var "n")) := by rw [progL.2]; rfl
theorem p488 : prog[488]? = some (.store (Ref.at "lts" (.var "l")) (.sym "TURNSTILE_NONE" 0)) := by
  rw [progL.2]; rfl

theorem e_head (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (hE : EInv s)
    {k : Fin n} {v : Nat} {lv e : Expr}
    (hi : prog[(s.cpu k).pc]? = some (.store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) lv)) e))
    (hp : (s.cpu k).pc = 91 ∨ (s.cpu k).pc = 223 ∨ (s.cpu k).pc = 234 ∨ (s.cpu k).pc = 477 ∨
      (s.cpu k).pc = 442 ∨ (s.cpu k).pc = 453)
    (hlv : lv.eval (s.cpu k) < 4) :
    EInv (step prog s k v) := by
  have hI := inv_reach hr
  rw [step_plain hi rfl]
  intro c
  show ECpu (s.g.set "head" ((s.cpu k).l "tq" * 4 + lv.eval (s.cpu k)) (e.eval (s.cpu k)))
    (upd s.cpu k { s.cpu k with pc := (s.cpu k).pc + 1 } c)
  by_cases ec : c = k
  · subst ec; rw [upd_same]
    refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_,
      fun hq => ?_, fun hq => ?_⟩ <;> (exfalso; dsimp only at hq; omega)
  · rw [upd_ne _ _ _ _ ec]
    exact (hE c).frameH hlv (fun hrel =>
      head_write_tq_ne hn hr ec hp (relHolds hI hrel))

theorem e_lts (hI : Inv s) (hE : EInv s) {k : Fin n} {v : Nat} {e : Expr}
    (hi : prog[(s.cpu k).pc]? = some (.store (Ref.at "lts" (.var "l")) e))
    (hk : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "l") + 1)) (ho : (s.cpu k).pc < 505) :
    EInv (step prog s k v) := by
  rw [step_plain hi rfl]
  intro c
  show ECpu (s.g.set "lts" ((s.cpu k).l "l") (e.eval (s.cpu k)))
    (upd s.cpu k { s.cpu k with pc := (s.cpu k).pc + 1 } c)
  by_cases ec : c = k
  · subst ec; rw [upd_same]
    refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_,
      fun hq => ?_, fun hq => ?_⟩ <;> (exfalso; dsimp only at hq; omega)
  · rw [upd_ne _ _ _ _ ec]
    exact (hE c).frameL (fun hrel => lock_ne_of_chain hI ec (relHolds hI hrel) hk)

/-! ### The scan's own steps -/

set_option hygiene false in
macro "ek " hp:ident : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hE k).e4 (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hE k).eq (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hE k).rq (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hE k).rqp (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hE k).eb (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hE k).eh (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hE k).ez (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hE k).ed (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left))

set_option hygiene false in
macro "eloc " hp:ident : tactic => `(tactic| (
  step_simp $hp prog_eq
  refine hE.loc k rfl rfl ?_
  ek $hp))

set_option hygiene false in
macro "earm " hp:ident : tactic => `(tactic| (
  refine hE.loc k rfl rfl ?_
  ek $hp))

theorem e_506 (hE : EInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 506) :
    EInv (step prog s k v) := by
  eloc hp
  intro _; simp [upd_apply]

theorem e_507 (hE : EInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 507) :
    EInv (step prog s k v) := by
  eloc hp
  intro _; simp [upd_apply]

/-- The lock names no turnstile: the scan is over. -/
theorem e_508 (hE : EInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 508) :
    EInv (step prog s k v) := by
  have hrq := (hE k).rq (by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · earm hp
    intro _; right; left
    show s.g "lts" ((s.cpu k).l "l") = 0
    rw [← hrq]; simpa using hc
  · earm hp

theorem e_511 (hE : EInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 511) :
    EInv (step prog s k v) := by
  eloc hp
  · intro _; simp [upd_apply]
  · intro _ j hj; simp [upd_apply] at hj

/-- The scan's test: past the last level every level was empty. -/
theorem e_512 (hE : EInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 512) :
    EInv (step prog s k v) := by
  have hrq := (hE k).rq (by omega)
  have h4 := (hE k).e4 (by omega)
  have hb := (hE k).eb (by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · earm hp
    intro _; have : (s.cpu k).l "q" < (s.cpu k).l "p" := of_decide_eq_true hc; dsimp only; omega
  · earm hp
    intro _; right; right
    intro j hj
    have hge : ¬ (s.cpu k).l "q" < (s.cpu k).l "p" := fun hlt => hc (decide_eq_true hlt)
    show s.g "head" (s.g "lts" ((s.cpu k).l "l") * 4 + j) = 0
    rw [← hrq]; exact hb j (by omega)

theorem e_513 (hE : EInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 513) :
    EInv (step prog s k v) := by
  eloc hp
  intro _; simp [upd_apply]

/-- A level read: empty, and the scan goes on; or found. -/
theorem e_514 (hE : EInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 514) :
    EInv (step prog s k v) := by
  have hq4 := (hE k).rqp (by omega)
  have hh := (hE k).eh hp
  step_simp hp prog_eq
  split <;> rename_i hc
  · earm hp
  · earm hp
    intro _
    refine ⟨hq4, ?_⟩
    show s.g "head" ((s.cpu k).l "tq" * 4 + (s.cpu k).l "q") = 0
    rw [← hh]; simpa using hc

theorem e_515 (hE : EInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 515) :
    EInv (step prog s k v) := by
  have hq4 := (hE k).rqp (by omega)
  eloc hp
  intro _; left; simp [upd_apply]; exact hq4

theorem e_518 (hE : EInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 518) :
    EInv (step prog s k v) := by
  have hz := (hE k).ez (by omega)
  have hb := (hE k).eb (by omega)
  eloc hp
  · intro _; simp [upd_apply]; omega
  · intro _ j hj
    simp only [upd_apply] at hj ⊢
    simp at hj ⊢
    by_cases e : j = (s.cpu k).l "q"
    · rw [e]; exact hz.2
    · exact hb j (by omega)

theorem einv_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    (hE : EInv s) (k : Fin n) (v : Nat) : EInv (step prog s k v) := by
  by_cases hN' : 598 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hE
  have hN : (s.cpu k).pc < 598 := by omega
  have hI := inv_reach hr
  cases hx : snPcs.contains (s.cpu k).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblSn hN hx
    rw [← progL.2] at hi
    exact neutral_e hE hi ho
  | true =>
    simp only [snPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    have hlv := head_write_lvl hn hr (k := k)
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp
    · exact e_lts hI hE (by rw [hp]; exact p84) (outHolds hI (by unfold outerP; omega)) (by omega)
    · exact e_head hn hr hE (by rw [hp]; exact p91) (Or.inl hp) (by simpa [Expr.eval] using hlv.1 hp)
    · exact e_head hn hr hE (by rw [hp]; exact p223) (Or.inr (Or.inl hp)) (by simpa [Expr.eval] using hlv.2.1 hp)
    · exact e_head hn hr hE (by rw [hp]; exact p234) (Or.inr (Or.inr (Or.inl hp))) (by simpa [Expr.eval] using hlv.2.2.1 hp)
    · exact e_head hn hr hE (by rw [hp]; exact p442) (by omega)
        (by simpa [Expr.eval] using hlv.2.2.2.2.1 hp)
    · exact e_head hn hr hE (by rw [hp]; exact p453) (by omega)
        (by simpa [Expr.eval] using hlv.2.2.2.2.2 hp)
    · exact e_head hn hr hE (by rw [hp]; exact p477) (by omega)
        (by simpa [Expr.eval] using hlv.2.2.2.1 hp)
    · exact e_lts hI hE (by rw [hp]; exact p488) (relHolds hI (by unfold relP; omega)) (by omega)
    · exact e_506 hE k v hp
    · exact e_507 hE k v hp
    · exact e_508 hE k v hp
    · exact e_511 hE k v hp
    · exact e_512 hE k v hp
    · exact e_513 hE k v hp
    · exact e_514 hE k v hp
    · exact e_515 hE k v hp
    · exact e_518 hE k v hp

theorem einv_init : EInv (init n) := fun c => by
  constructor <;> intro hq <;> simp [init] at hq

/-- **The scan's invariant, of every reachable state.** -/
theorem einv_reach (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) :
    EInv s := by
  induction h with
  | refl => exact einv_init
  | next i v hr ih => exact einv_step hn hr ih i v

/-- **The release's second scan found a level, or nobody is enrolled
on the lock.** At its test of what the scan answered (520): the level
is below NPRIO, so that the release lends; or no thread's `on` word
names the lock. -/
theorem scan_finds (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (k : Fin n) (hp : (s.cpu k).pc = 520) :
    (s.cpu k).l "p" < 4 ∨ ∀ τ, s.g "on" τ ≠ (s.cpu k).l "l" := by
  rcases (einv_reach hn h k).ed (Or.inr (Or.inr hp)) with a | a | a
  · exact Or.inl a
  · exact Or.inr (none_at hn h k (by omega) a)
  · refine Or.inr (fun τ hon => ?_)
    obtain ⟨-, p, hp4, hne⟩ := enrolled_queued hn h k hon (by omega)
    exact hne (a p hp4)

/-- info: 'Concurrency.GateLock2.enrolled_queued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms enrolled_queued

/-- info: 'Concurrency.GateLock2.einv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms einv_reach

/-- info: 'Concurrency.GateLock2.scan_finds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scan_finds

end Concurrency.GateLock2
