-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock2_cand
import concurrency.turnstile2_export

/-!
# concurrency/lendlock2_none.lean

When a release leaves nobody enrolled, of `concurrency/lendlock2.lean`'s
listing (PEB-1098, stage three):

* `agent_holds`: any `turnstile2` agent (`aI j` or `mI j`) in `Turnstile2.inCrit`
  corresponds to CPU `j` holding `cls[l] + 1` in `lendlock2`.
* `head_write_tq_ne`: any store to `head[tq * 4 + q]` (`82`, `214`, `225`, `298`)
  by CPU `k` targets a turnstile `tq` distinct from `lts[l']` for every lock `l'`
  whose chain is held by another CPU `c ≠ k`.
* `enrolled_queued`: while a release holds its lock's chain with no thread in
  hand (`287`, `288`, `306..369`), an enrolled thread implies `lts[l] ≠ 0` and
  some level head is nonzero.
* `none_at`: so `lts[l] = 0` there implies nobody is enrolled on `l`.
* `lts_gone`: past the pop of the last sleeper (`310..312`), `lts[l] = 0`.
* `scan_finds`: at pc `341`, the release's second scan found a level `p < 4`,
  or nobody is enrolled on `l`.

No sorry, no custom axioms.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Concurrency.LendLock2
open Model
open Concurrency.Turnstile2 (unlinked enrolling priStale lagging member inCrit)

variable {n : Nat} {s : Sys n} {s2 : Sys (n + n)}

/-! ## Agent critical sections map back to chain ownership in `lendlock2` -/

/-- `turnstile2`'s lagging pcs. -/
abbrev lagP (q : Nat) : Prop :=
  (18 ≤ q ∧ q ≤ 34) ∨ q = 64 ∨ (66 ≤ q ∧ q ≤ 70) ∨ (107 ≤ q ∧ q ≤ 121)

def lagB (q : Nat) : Bool := decide (lagP q)

theorem phi_quietB : ∀ p, p < 412 → (p = 287 ∨ p = 288 ∨ (306 ≤ p ∧ p ≤ 369)) →
    lagB (phiA p) = false ∧ lagB (phiM p) = false := by
  decide +kernel

theorem phi_quiet {p : Nat} (hN : p < 412) (hp : p = 287 ∨ p = 288 ∨ (306 ≤ p ∧ p ≤ 369)) :
    ¬ lagP (phiA p) ∧ ¬ lagP (phiM p) := by
  obtain ⟨a1, a2⟩ := phi_quietB p hN hp
  exact ⟨of_decide_eq_false a1, of_decide_eq_false a2⟩

theorem phiA_last : ∀ p, p < 412 → 310 ≤ p → p ≤ 312 → 75 ≤ phiA p ∧ phiA p ≤ 77 := by
  decide +kernel

/-- Any `turnstile2` agent in `inCrit` on lock `b` belongs to a CPU `j` holding
`cls[b] + 1` in `lendlock2`. -/
theorem agent_holds (hI : Inv s) (hK : Claim s) (hR : Rel s s2)
    {c : Fin (n + n)} (hcr : inCrit (s2.cpu c)) :
    (∀ j : Fin n, c = aI j →
      Holds (s.cpu j) (s.g "cls" ((s2.cpu c).l "l") + 1)) ∧
    (∀ j : Fin n, c = mI j →
      Holds (s.cpu j) (s.g "cls" ((s2.cpu c).l "l") + 1)) := by
  constructor
  · intro j ej; subst ej
    have hpc : (46 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 236) ∨
        (285 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 361) := by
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
    have hpc : 206 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 229 := by
      have h1 := hcr
      unfold inCrit at h1
      rw [(hR.cpu j).mpc] at h1
      exact (phiM_inCrit_iff _).1 h1
    have hl : (s2.cpu (mI j)).l "l" = (s.cpu j).l "l2" := by
      have htr : tracked trM (s.cpu j).pc "l2" = true := by
        simp only [tracked, trM, bM, rg, List.any_cons, List.any_nil, Bool.or_false,
          Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        left; exact ⟨trivial, hpc⟩
      simpa [ρm] using (hR.cpu j).lm "l2" htr
    rw [hl]
    have hpass := (hK.cpu j).passK (Or.inr (by omega))
    rw [← hpass.2.1]
    exact Or.inr (Or.inl ⟨by unfold hopNewP; omega, rfl⟩)

/-- **A thread enrolled on a lock whose chain a release holds, with
no thread of the queue in hand, is queued**: the lock names a
turnstile, and one of its level heads is a thread. -/
theorem enrolled_queued (hn : n ≤ MAX_CPUS)
    (h : Reach prog (init n) s) {τ : Nat} (k : Fin n)
    (hon : s.g "on" τ = (s.cpu k).l "l")
    (hk : (s.cpu k).pc = 287 ∨ (s.cpu k).pc = 288 ∨
      (306 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 369)) :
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
    (hk : (s.cpu k).pc = 287 ∨ (s.cpu k).pc = 288 ∨
      (306 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 369))
    (hz : s.g "lts" ((s.cpu k).l "l") = 0) : ∀ τ, s.g "on" τ ≠ (s.cpu k).l "l" :=
  fun _ hon => (enrolled_queued hn h k hon hk).1 hz

/-- Past the pop of its last sleeper the lock names no turnstile. -/
theorem lts_gone (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (k : Fin n) (hk : 310 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 312) :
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

/-- Any `head` store by CPU `k` (`82`, `214`, `225`, `298`) writes to a turnstile
`tq` equal to `lts[b]` (and nonzero) for a lock `b` whose chain `k` holds. -/
theorem head_write_tq (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {k : Fin n}
    (hp : (s.cpu k).pc = 82 ∨ (s.cpu k).pc = 214 ∨ (s.cpu k).pc = 225 ∨ (s.cpu k).pc = 298) :
    ∃ b, Holds (s.cpu k) (s.g "cls" b + 1) ∧ s.g "lts" b = (s.cpu k).l "tq" ∧
      (s.cpu k).l "tq" ≠ 0 := by
  have hI := inv_reach hr
  have hK := claim_reach hn hr
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
  obtain ⟨W, -, hC⟩ := hT.lists
  rcases hp with hp | hp | hp | hp
  · refine ⟨(s.cpu k).l "l", outHolds hI (by unfold outerP; omega), ?_⟩
    have hact := (hC (aI k)).tsActive (by rw [(hR.cpu k).apc, hp]; decide)
    have hla : lA (s.cpu k).pc = true := by rw [hp]; decide
    have htq : (s2.cpu (aI k)).l "ts" = (s.cpu k).l "tq" := by
      have htr : tracked trA (s.cpu k).pc "tq" = true := by rw [hp]; decide
      simpa [ρa] using (hR.cpu k).la "tq" htr
    rw [l_of hR k hla, htq, hR.mem.lw "lts" (by decide)] at hact
    exact hact
  · refine ⟨(s.cpu k).l "l2", ?_, ?_⟩
    · have hpass := (hK.cpu k).passK (Or.inr (by omega))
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
    · have hpass := (hK.cpu k).passK (Or.inr (by omega))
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

/-- Any `head` store by CPU `k` writes to a turnstile distinct from `lts[l']`
for any lock `l'` whose chain another CPU `c ≠ k` holds. -/
theorem head_write_tq_ne (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {k c : Fin n}
    (hck : c ≠ k)
    (hp : (s.cpu k).pc = 82 ∨ (s.cpu k).pc = 214 ∨ (s.cpu k).pc = 225 ∨ (s.cpu k).pc = 298)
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

/-- At a `head` store (`82`, `214`, `225`, `298`), the level index written is `< 4`. -/
theorem head_write_lvl (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {k : Fin n} :
    ((s.cpu k).pc = 82 → (s.cpu k).l "p" < 4) ∧
    ((s.cpu k).pc = 214 → (s.cpu k).l "q" < 4) ∧
    ((s.cpu k).pc = 225 → (s.cpu k).l "p" < 4) ∧
    ((s.cpu k).pc = 298 → (s.cpu k).l "q" < 4) := by
  have hI := inv_reach hr
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
  obtain ⟨W, -, hC⟩ := hT.lists
  refine ⟨fun hp => by simpa [NPRIO, Concurrency.Lend.NPRIO] using (hI.cpu k).pB (by omega),
    fun hp => ?_,
    fun hp => by simpa [NPRIO, Concurrency.Lend.NPRIO] using (hI.cpu k).pB (by omega),
    fun hp => ?_⟩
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

/-! ## The release's second scan: the levels below `q` are empty -/

/-- The per-CPU clauses of the release's second scan. -/
structure ECpu (g : Store) (c : Cpu) : Prop where
  /-- The scan has found no level yet. -/
  e4 : ((328 ≤ c.pc ∧ c.pc ≤ 335) ∨ (338 ≤ c.pc ∧ c.pc ≤ 340)) → c.l "p" = 4
  eq : ((333 ≤ c.pc ∧ c.pc ≤ 335) ∨ (338 ≤ c.pc ∧ c.pc ≤ 340)) → c.l "q" ≤ 4
  /-- `tq` holds `lts[l]` throughout the scan (`329..340`). -/
  rq : (329 ≤ c.pc ∧ c.pc ≤ 340) → c.l "tq" = g "lts" (c.l "l")
  /-- Inside the loop body (`334..336`), `q < 4`. -/
  rqp : (334 ≤ c.pc ∧ c.pc ≤ 336) → c.l "q" < 4
  /-- The levels below `q` are empty. -/
  eb : ((333 ≤ c.pc ∧ c.pc ≤ 335) ∨ (338 ≤ c.pc ∧ c.pc ≤ 340)) → ∀ j, j < c.l "q" →
    g "head" (c.l "tq" * 4 + j) = 0
  eh : c.pc = 335 → c.l "h" = g "head" (c.l "tq" * 4 + c.l "q")
  ez : (338 ≤ c.pc ∧ c.pc ≤ 339) → c.l "q" < 4 ∧ g "head" (c.l "tq" * 4 + c.l "q") = 0
  /-- The scan is over: a level was found, or the lock names no
  turnstile, or every level of its turnstile is empty. -/
  ed : (c.pc = 330 ∨ c.pc = 337 ∨ c.pc = 341) → c.l "p" < 4 ∨ g "lts" (c.l "l") = 0 ∨ ∀ j, j < 4 →
    g "head" (g "lts" (c.l "l") * 4 + j) = 0

/-- **The scan's invariant.** -/
def EInv (s : Sys n) : Prop := ∀ c, ECpu s.g (s.cpu c)

def sne4 (p : Nat) : Bool := rg 328 335 p || rg 338 340 p
def sneq (p : Nat) : Bool := rg 333 335 p || rg 338 340 p
def snrq (p : Nat) : Bool := rg 329 340 p
def snrqp (p : Nat) : Bool := rg 334 336 p
def sneb (p : Nat) : Bool := rg 333 335 p || rg 338 340 p
def sneh (p : Nat) : Bool := p == 335
def snez (p : Nat) : Bool := rg 338 339 p
def sned (p : Nat) : Bool := p == 330 || p == 337 || p == 341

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

def snPcs : List Nat := [75, 82, 214, 225, 298, 309, 327, 328, 329, 332, 333, 334, 335, 336, 339]

theorem tblSn : allPcs progL.1 412 (fun p => snPcs.contains p) snOK = true := by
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

theorem p75 : prog[75]? = some (.store (Ref.at "lts" (.var "l")) (.var "tq")) := by rw [progL.2]; rfl
theorem p82 : prog[82]? = some (.store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "p")))
    (.var "self")) := by rw [progL.2]; rfl
theorem p214 : prog[214]? = some (.store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q")))
    (.var "n")) := by rw [progL.2]; rfl
theorem p225 : prog[225]? = some (.store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "p")))
    (.var "o")) := by rw [progL.2]; rfl
theorem p298 : prog[298]? = some (.store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q")))
    (.var "n")) := by rw [progL.2]; rfl
theorem p309 : prog[309]? = some (.store (Ref.at "lts" (.var "l")) (.sym "TURNSTILE_NONE" 0)) := by
  rw [progL.2]; rfl

theorem e_head (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (hE : EInv s)
    {k : Fin n} {v : Nat} {lv e : Expr}
    (hi : prog[(s.cpu k).pc]? = some (.store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) lv)) e))
    (hp : (s.cpu k).pc = 82 ∨ (s.cpu k).pc = 214 ∨ (s.cpu k).pc = 225 ∨ (s.cpu k).pc = 298)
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
    (hk : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "l") + 1)) (ho : (s.cpu k).pc < 326) :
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

theorem e_327 (hE : EInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 327) :
    EInv (step prog s k v) := by
  eloc hp
  intro _; simp [upd_apply]

theorem e_328 (hE : EInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 328) :
    EInv (step prog s k v) := by
  eloc hp
  intro _; simp [upd_apply]

/-- The lock names no turnstile: the scan is over. -/
theorem e_329 (hE : EInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 329) :
    EInv (step prog s k v) := by
  have hrq := (hE k).rq (by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · earm hp
    intro _; right; left
    show s.g "lts" ((s.cpu k).l "l") = 0
    rw [← hrq]; simpa using hc
  · earm hp

theorem e_332 (hE : EInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 332) :
    EInv (step prog s k v) := by
  eloc hp
  · intro _; simp [upd_apply]
  · intro _ j hj; simp [upd_apply] at hj

/-- The scan's test: past the last level every level was empty. -/
theorem e_333 (hE : EInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 333) :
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

theorem e_334 (hE : EInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 334) :
    EInv (step prog s k v) := by
  eloc hp
  intro _; simp [upd_apply]

/-- A level read: empty, and the scan goes on; or found. -/
theorem e_335 (hE : EInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 335) :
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

theorem e_336 (hE : EInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 336) :
    EInv (step prog s k v) := by
  have hq4 := (hE k).rqp (by omega)
  eloc hp
  intro _; left; simp [upd_apply]; exact hq4

theorem e_339 (hE : EInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 339) :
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
  by_cases hN' : 412 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hE
  have hN : (s.cpu k).pc < 412 := by omega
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
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · exact e_lts hI hE (by rw [hp]; exact p75) (outHolds hI (by unfold outerP; omega)) (by omega)
    · exact e_head hn hr hE (by rw [hp]; exact p82) (Or.inl hp) (by simpa [Expr.eval] using hlv.1 hp)
    · exact e_head hn hr hE (by rw [hp]; exact p214) (Or.inr (Or.inl hp)) (by simpa [Expr.eval] using hlv.2.1 hp)
    · exact e_head hn hr hE (by rw [hp]; exact p225) (Or.inr (Or.inr (Or.inl hp))) (by simpa [Expr.eval] using hlv.2.2.1 hp)
    · exact e_head hn hr hE (by rw [hp]; exact p298) (Or.inr (Or.inr (Or.inr hp))) (by simpa [Expr.eval] using hlv.2.2.2 hp)
    · exact e_lts hI hE (by rw [hp]; exact p309) (relHolds hI (by unfold relP; omega)) (by omega)
    · exact e_327 hE k v hp
    · exact e_328 hE k v hp
    · exact e_329 hE k v hp
    · exact e_332 hE k v hp
    · exact e_333 hE k v hp
    · exact e_334 hE k v hp
    · exact e_335 hE k v hp
    · exact e_336 hE k v hp
    · exact e_339 hE k v hp

theorem einv_init : EInv (init n) := fun c => by
  constructor <;> intro hq <;> simp [init] at hq

/-- **The scan's invariant, of every reachable state.** -/
theorem einv_reach (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) :
    EInv s := by
  induction h with
  | refl => exact einv_init
  | next i v hr ih => exact einv_step hn hr ih i v

/-- **The release's second scan found a level, or nobody is enrolled
on the lock.** At its test of what the scan answered (341): the level
is below NPRIO, so that the release lends; or no thread's `on` word
names the lock. -/
theorem scan_finds (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (k : Fin n) (hp : (s.cpu k).pc = 341) :
    (s.cpu k).l "p" < 4 ∨ ∀ τ, s.g "on" τ ≠ (s.cpu k).l "l" := by
  rcases (einv_reach hn h k).ed (Or.inr (Or.inr hp)) with a | a | a
  · exact Or.inl a
  · exact Or.inr (none_at hn h k (by omega) a)
  · refine Or.inr (fun τ hon => ?_)
    obtain ⟨-, p, hp4, hne⟩ := enrolled_queued hn h k hon (by omega)
    exact hne (a p hp4)

/-- info: 'Concurrency.LendLock2.enrolled_queued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms enrolled_queued

/-- info: 'Concurrency.LendLock2.einv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms einv_reach

/-- info: 'Concurrency.LendLock2.scan_finds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scan_finds

end Concurrency.LendLock2
