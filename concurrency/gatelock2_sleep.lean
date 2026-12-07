-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock2_flag
import concurrency.turnstile2_export

/-!
# concurrency/gatelock2_sleep.lean

The sleeper's side of concurrency/gatelock2.lean's listing, on every
state reached on at most `MAX_CPUS = 8` CPUs under SC. This is
concurrency/gatelock_sleep.lean at this listing's pcs; the ranges
are in the definitions below. Nothing differs but the pcs: the
sleeper's side and the pop are as there, and the release that has
lost the gate's retake pops nothing. `pT` is the thread a release
has popped: `wk` on 495 to 503, where `t` is the next sleeper the
pop reads, and `t` elsewhere on 478 to 547.

* `woke`: outside its block path a thread is off `on`.
* `sleep_st`: in its sleep loop, enrolled, a thread is `BLOCKED`.
* `st_on`: a thread that read its state not `BLOCKED` is off `on`.
* `asleep_above`: a thread on `on` is in its block path, on its
  lock.
* `popl_reach`, `popped`: a thread popped by a release is in its
  sleep loop on the popper's lock, `BLOCKED`, and off `on` from the
  release's clear of it. With the gate this is the thread the
  release hands the gate to, if it has lost.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.GateLock2
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS BLOCKED RUNNING RUNNABLE)

variable {n : Nat} {s : Sys n} {s2 : Sys (n + n)}

/-! ## Where the thread's agent is -/

set_option maxRecDepth 100000 in
theorem phiA_blk : ∀ p, p < 598 → 244 ≤ p → p ≤ 251 → phiA p = p - 205 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem phiA_sleep : ∀ p, p < 598 → 41 ≤ phiA p → phiA p ≤ 46 → 246 ≤ p ∧ p ≤ 251 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem phiA_linked : ∀ p, p < 598 → 31 ≤ phiA p → phiA p ≤ 46 → 92 ≤ p ∧ p ≤ 251 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem phiA_pop1 : ∀ p, p < 598 → 478 ≤ p → p ≤ 547 → p ≠ 479 →
    phiA p = 64 ∨ (66 ≤ phiA p ∧ phiA p ≤ 92) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem phiA_pop2 : ∀ p, p < 598 → 478 ≤ p → p ≤ 547 →
    (81 ≤ phiA p ∧ phiA p ≤ 89) → 495 ≤ p ∧ p ≤ 503 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem phiA_pop3 : ∀ p, p < 598 → 495 ≤ p → p ≤ 503 → 81 ≤ phiA p ∧ phiA p ≤ 89 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem phiA_pop4 : ∀ p, p < 598 → 485 ≤ p → p ≤ 547 → 71 ≤ phiA p := by
  decide +kernel

theorem phiA_out {p : Nat} (h : ¬ p < 598) : phiA p = 3 := phiA_big (by omega)

theorem aI_val (k : Fin n) : (aI k).val = k.val := rfl

theorem aI_of {i : Fin (n + n)} {k : Fin n} (h : i.val + 1 = k.val + 1) : i = aI k :=
  Fin.ext (by simp only [aI]; omega)

/-- An agent that is linked or asleep (`31..46`) is a thread's agent (`aI j`), since `mI` is
always in `{0, 3, 99..121}`. -/
theorem real_agent (hR : Rel s s2) {i : Fin (n + n)}
    (h : 31 ≤ (s2.cpu i).pc ∧ (s2.cpu i).pc ≤ 46) : ∃ j : Fin n, i = aI j := by
  rcases agent_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨j, rfl⟩
  · have := phiM_range (s.cpu j).pc
    rw [(hR.cpu j).mpc] at h; omega

theorem l_of (hR : Rel s s2) (k : Fin n) (hp : lA (s.cpu k).pc = true) :
    (s2.cpu (aI k)).l "l" = (s.cpu k).l "l" := by
  simpa [ρa] using (hR.cpu k).la "l" (by simp [tracked, trA, hp])

/-! ## A thread named by an `on` word, in `turnstile2` -/

theorem sleep_on_blocked {m : Nat} {t : Sys m} (hi : Concurrency.Turnstile2.Inv t) (c : Fin m)
    (hc : (t.cpu c).pc = 40 ∨ Concurrency.Turnstile2.sleeping (t.cpu c))
    (hon : t.g "on" (c.val + 1) ≠ 0) :
    t.g "state" (c.val + 1) = Concurrency.Turnstile2.BLOCKED := by
  obtain ⟨W, hL, hC⟩ := hi.lists
  have same : ∀ c' : Fin m, c'.val + 1 = c.val + 1 → c' = c := fun c' e => Fin.ext (by omega)
  by_cases hu : ∃ c'', Concurrency.Turnstile2.unlinked (t.cpu c'') (c.val + 1)
  · obtain ⟨c'', ht, hp⟩ := hu
    rcases hp with hp | hp | hp
    all_goals first
      | (have hpop : Concurrency.Turnstile2.popping (t.cpu c'') := by
           unfold Concurrency.Turnstile2.popping; omega
         have hpt : Concurrency.Turnstile2.poppedT (t.cpu c'') = c.val + 1 := by
           unfold Concurrency.Turnstile2.poppedT; rw [ite_eq_right (by omega)]; exact ht
         have hb := (hC c'').blockedT hpop
         rwa [hpt] at hb)
      | (obtain ⟨hb, -⟩ := hL.movSpin c'' hp
         rwa [ht] at hb)
  · by_cases he : ∃ c'', Concurrency.Turnstile2.enrolling (t.cpu c'') (c.val + 1)
    · obtain ⟨c'', hself, hp⟩ := he
      have e : (t.cpu c'').id + 1 = c.val + 1 := by rw [← hself, (hC c'').self (by omega)]
      rw [hi.ids c''] at e
      have := same c'' e
      subst this
      unfold Concurrency.Turnstile2.sleeping at hc; omega
    · have hm := hL.onMem (c.val + 1) hon (fun c'' h => hu ⟨c'', h⟩) (fun c'' h => he ⟨c'', h⟩)
      obtain ⟨c', e, -, -, hb⟩ := hL.mem _ _ hm.1 hm.2.1
      have := same c' e
      subst this
      exact hb hc

/-! ## Read from the view and `Claim` -/

/-- `woke`: outside `57..250`, the thread sleeps on no lock. -/
def Woke (s : Sys n) : Prop :=
  ∀ k : Fin n, ((s.cpu k).pc ≤ 56 ∨ 251 ≤ (s.cpu k).pc) → s.g "on" (k.val + 1) = 0

/-- **woke** (from `asleep_of_view`). -/
theorem woke (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) : Woke s := by
  intro k hk
  have := asleep_of_view hn (inv_reach h) (view_reach hn h) k (by omega)
  simpa [(inv_reach h).ids k] using this

/-- `asleepAbove`: a thread whose `on` names a lock is in `57..250` on its own lock. -/
def AsleepAbove (s : Sys n) : Prop :=
  ∀ k : Fin n, s.g "on" (k.val + 1) ≠ 0 →
    (57 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 250) ∧ s.g "on" (k.val + 1) = (s.cpu k).l "l"

/-- **asleepAbove** (direct from `ClaimCpu.asleep`). -/
theorem asleep_above (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) : AsleepAbove s := by
  intro k hon
  have hI := inv_reach h
  have := ((claim_reach hn h).cpu k).asleep (by rw [hI.ids k]; exact hon)
  rw [hI.ids k] at this
  exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩

/-- `sleepSt`: in the sleep (`245..250`), a thread that sleeps on a lock is `BLOCKED`. -/
def SleepSt (s : Sys n) : Prop :=
  ∀ k : Fin n, (245 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 250) → s.g "on" (k.val + 1) ≠ 0 →
    s.g "state" (k.val + 1) = BLOCKED

/-- **sleepSt**. -/
theorem sleep_st (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) : SleepSt s := by
  intro k hp hon
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn h
  have hp2 : (s2.cpu (aI k)).pc = (s.cpu k).pc - 205 := by
    rw [(hR.cpu k).apc]; exact phiA_blk _ (by omega) (by omega) (by omega)
  have hb := sleep_on_blocked hT (aI k)
    (by unfold Concurrency.Turnstile2.sleeping; omega)
    (by rw [aI_val, hR.mem.lw "on" (by decide)]; exact hon)
  rw [aI_val, hR.mem.st _ (by omega)] at hb
  exact mask_eq_zero.1 hb

/-- `stOn`: a state read in the sleep's test (`247`, `250`) as not `BLOCKED` is not `BLOCKED`,
and `on` is 0. -/
def StOn (s : Sys n) : Prop :=
  ∀ k : Fin n, ((s.cpu k).pc = 247 ∨ (s.cpu k).pc = 250) → (s.cpu k).l "st2" ≠ BLOCKED →
    s.g "on" (k.val + 1) = 0 ∧ s.g "state" (k.val + 1) ≠ BLOCKED

/-- **stOn**. -/
theorem st_on (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) : StOn s := by
  intro k hp hst
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn h
  obtain ⟨W, -, hC2⟩ := hT.lists
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = (s.cpu k).pc - 205 := by
    rw [hC.apc]; exact phiA_blk _ (by omega) (by omega) (by omega)
  have hst2 : (s2.cpu (aI k)).l "st2" ≠ Concurrency.Turnstile2.BLOCKED := by
    rw [hC.st2 (by omega)]; intro e; exact hst (mask_eq_zero.1 e)
  have hw := (hC2 (aI k)).st2 (by omega) hst2
  rw [hT.ids (aI k), aI_val] at hw
  have hsn : s.g "state" (k.val + 1) ≠ BLOCKED := by
    intro e; rw [hR.mem.st _ (by omega), e] at hw; exact absurd hw (by decide)
  refine ⟨Classical.byContradiction fun hon => ?_, hsn⟩
  have hb := sleep_on_blocked hT (aI k) (Or.inr (by unfold Concurrency.Turnstile2.sleeping; omega))
    (by rw [aI_val, hR.mem.lw "on" (by decide)]; exact hon)
  rw [aI_val, hw] at hb
  exact absurd hb (by decide)

/-! ## The layer: the popper's lock is its thread's CPU's (`PopL`, `Popped`) -/

/-- The thread a release has popped: `t`, except during the turnstile swap (`495..503`),
which holds it in `wk`. -/
def pT (c : Cpu) : Nat := if 495 ≤ c.pc ∧ c.pc ≤ 503 then c.l "wk" else c.l "t"

/-- From the unlink (`478`) to the wake's CAS (`547`). -/
abbrev popP (p : Nat) : Prop := 478 ≤ p ∧ p ≤ 547

/-- **The layer.** The lock of a release that has popped a thread is that thread's CPU's lock. -/
def PopL (s : Sys n) : Prop :=
  ∀ k j : Fin n, popP (s.cpu k).pc → j.val + 1 = pT (s.cpu k) →
    (s.cpu j).l "l" = (s.cpu k).l "l"

theorem popped_at (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (k : Fin n)
    (hp : popP (s.cpu k).pc) :
    ∃ j : Fin n, j.val + 1 = pT (s.cpu k) ∧ (246 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 250) ∧
      s.g "state" (pT (s.cpu k)) = BLOCKED ∧
      (485 ≤ (s.cpu k).pc → s.g "on" (pT (s.cpu k)) = 0) := by
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hC := hR.cpu k
  have hN : (s.cpu k).pc < 598 := by omega
  have h479 : (s.cpu k).pc ≠ 479 := fun e =>
    (hC2 (aI k)).dead.2.1 (by rw [hC.apc, e]; decide)
  have q1 := phiA_pop1 _ hN hp.1 hp.2 h479
  have q2 : (81 ≤ phiA (s.cpu k).pc ∧ phiA (s.cpu k).pc ≤ 89) ↔
      (495 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 503) :=
    ⟨phiA_pop2 _ hN hp.1 hp.2, fun h => phiA_pop3 _ hN h.1 h.2⟩
  have q3 : 485 ≤ (s.cpu k).pc → 71 ≤ phiA (s.cpu k).pc := fun h => phiA_pop4 _ hN h hp.2
  rw [← hC.apc] at q1 q2 q3
  have hpop : Concurrency.Turnstile2.popping (s2.cpu (aI k)) := by
    unfold Concurrency.Turnstile2.popping; omega
  have hpt : Concurrency.Turnstile2.poppedT (s2.cpu (aI k)) = pT (s.cpu k) := by
    unfold Concurrency.Turnstile2.poppedT pT
    by_cases hw : 495 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 503
    · simp only [eq_true hw, eq_true (q2.2 hw), ↓reduceIte]
      simpa [ρa] using hC.la "wk" (by simp [tracked, trA, rg]; omega)
    · simp only [eq_false hw, eq_false (mt q2.1 hw), ↓reduceIte]
      simpa [ρa] using hC.la "t" (by simp [tracked, trA, rg]; omega)
  obtain ⟨c', e, hs⟩ := hL.popSpin (aI k) hpop
  obtain ⟨j, rfl⟩ := real_agent hR (i := c')
    (by unfold Concurrency.Turnstile2.sleeping at hs; omega)
  rw [hpt, aI_val] at e
  have hjN : (s.cpu j).pc < 598 := by
    refine Classical.byContradiction fun hN => ?_
    unfold Concurrency.Turnstile2.sleeping at hs
    rw [(hR.cpu j).apc, phiA_out hN] at hs; omega
  have hsj := phiA_sleep _ hjN (by rw [← (hR.cpu j).apc]; exact hs.1)
    (by rw [← (hR.cpu j).apc]; exact hs.2)
  have hb := (hC2 (aI k)).blockedT hpop
  rw [hpt, hR.mem.st _ (by omega)] at hb
  have hst : s.g "state" (pT (s.cpu k)) = BLOCKED := mask_eq_zero.1 hb
  refine ⟨j, e, ⟨hsj.1, ?_⟩, hst, fun h6 => ?_⟩
  · refine Classical.byContradiction fun h50 => ?_
    have hp55 : (s2.cpu (aI j)).pc = 46 := by
      rw [(hR.cpu j).apc, phiA_blk _ hjN (by omega) (by omega)]; omega
    have hw := (hC2 (aI j)).woken hp55
    rw [hT.ids, aI_val, e, hR.mem.st _ (by omega), hst] at hw
    exact absurd hw (by decide)
  · have h0 := (hC2 (aI k)).onClr (by have := q3 h6; omega)
    rw [hpt, hR.mem.lw "on" (by decide)] at h0
    exact h0

theorem PopL.mk (hP : PopL s) (m : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (h1 : (∃ k, k ≠ m ∧ popP (s.cpu k).pc ∧ m.val + 1 = pT (s.cpu k)) →
      c'.l "l" = (s.cpu m).l "l")
    (h2 : popP c'.pc → ∀ j : Fin n, j ≠ m → j.val + 1 = pT c' → (s.cpu j).l "l" = c'.l "l") :
    PopL { g := g', cpu := upd s.cpu m c', ctx := ctx } := by
  intro k j hk hj
  dsimp only at hk hj ⊢
  by_cases ek : k = m
  · subst ek
    rw [upd_same] at hk hj ⊢
    by_cases ej : j = k
    · subst ej; rw [upd_same]
    · rw [upd_ne _ _ _ _ ej]; exact h2 hk j ej hj
  · rw [upd_ne _ _ _ _ ek] at hk hj ⊢
    by_cases ej : j = m
    · subst ej; rw [upd_same, h1 ⟨k, ek, hk, hj⟩]; exact hP k j hk hj
    · rw [upd_ne _ _ _ _ ej]; exact hP k j hk hj

def inW (p : Nat) : Bool := rg 495 503 p

def popKeep (p q : Nat) (d : Option String) : Bool :=
  !rg 478 547 q || (rg 478 547 p && (inW p == inW q) && d != some "l" &&
    d != some (if inW q then "wk" else "t"))

def pOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && (!rg 246 251 p || ins.def? != some "l") &&
  (ins.nextPcs p).all fun q => popKeep p q ins.def?

def pPcs : List Nat := [476, 477, 494, 503]

set_option maxRecDepth 100000 in
theorem tblP : allPcs progL.1 598 (fun p => pPcs.contains p) pOK = true := by
  decide +kernel

theorem popKeep_sound {c c' : Cpu} {d : Option String}
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y) (hk : popKeep c.pc c'.pc d = true)
    (hq : popP c'.pc) : popP c.pc ∧ pT c' = pT c ∧ c'.l "l" = c.l "l" := by
  have hq' : rg 478 547 c'.pc = true := by simp [rg]; omega
  simp only [popKeep, hq', Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq] at hk
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hk
  refine ⟨by simpa [rg] using h1, ?_, hl _ h3⟩
  unfold pT
  by_cases hw : 495 ≤ c'.pc ∧ c'.pc ≤ 503
  · have hw' : inW c'.pc = true := by simp [inW, rg]; omega
    have hwp : 495 ≤ c.pc ∧ c.pc ≤ 503 := by
      have : inW c.pc = true := by rw [h2, hw']
      simpa [inW, rg] using this
    rw [hw'] at h4
    simp only [eq_true hw, eq_true hwp, ↓reduceIte]
    exact hl _ (by simpa using h4)
  · have hw' : inW c'.pc = false := by simp [inW, rg]; omega
    have hwp : ¬ (495 ≤ c.pc ∧ c.pc ≤ 503) := by
      have : inW c.pc = false := by rw [h2, hw']
      simpa [inW, rg] using this
    rw [hw'] at h4
    simp only [eq_false hw, eq_false hwp, ↓reduceIte]
    exact hl _ (by simpa using h4)

theorem popped_keeps (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) {m : Fin n}
    (hx : ∃ k, k ≠ m ∧ popP (s.cpu k).pc ∧ m.val + 1 = pT (s.cpu k)) :
    246 ≤ (s.cpu m).pc ∧ (s.cpu m).pc ≤ 250 := by
  obtain ⟨k, -, hk, hj⟩ := hx
  obtain ⟨j, e, hjp, -⟩ := popped_at hT hR k hk
  have : j = m := Fin.ext (by omega)
  subst this
  exact hjp

theorem neutral_p (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hP : PopL s)
    {m : Fin n} {v : Nat} {ins : Instr}
    (hi : prog[(s.cpu m).pc]? = some ins) (hx : pOK (s.cpu m).pc ins = true) :
    PopL (step prog s m v) := by
  simp only [pOK, Bool.and_eq_true, List.all_eq_true] at hx
  obtain ⟨⟨he, hd⟩, hq⟩ := hx
  rw [step_execOK hi he]
  have hl := exec_frame s.g (s.cpu m) v ins
  refine hP.mk m (fun hx => ?_) (fun hq' j hj e => ?_)
  · have hpm := popped_keeps hT hR hx
    have hr : rg 246 251 (s.cpu m).pc = true := by simp [rg]; omega
    simp only [hr, Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq] at hd
    exact hl _ hd
  · obtain ⟨a, b, c⟩ := popKeep_sound hl (hq _ (Wait.exec_pc_mem s.g (s.cpu m) v ins)) hq'
    rw [c]
    exact hP m j a (by rw [← b]; exact e)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem p_476 (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hP : PopL s) (m : Fin n)
    (v : Nat) (hp : (s.cpu m).pc = 476) : PopL (step prog s m v) := by
  obtain ⟨W, -, hC2⟩ := hT.lists
  have hC := hR.cpu m
  have hp2 : (s2.cpu (aI m)).pc = 62 := by rw [hC.apc, hp]; rfl
  have hpv : (s.cpu m).l "pv" = 0 := by
    have h0 := ((hC2 (aI m)).pv0 (Or.inl hp2)).1
    have e : (s2.cpu (aI m)).l "pv" = (s.cpu m).l "pv" := by
      simpa [ρa] using hC.la "pv" (by rw [hp]; decide)
    rwa [e] at h0
  step_simp hp prog_eq
  simp only [hpv, beq_self_eq_true, ↓reduceIte]
  exact hP.mk m (fun hx => absurd (popped_keeps hT hR hx) (by omega))
    (fun hq => absurd hq (by simp [popP]))

theorem p_477 (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hP : PopL s) (m : Fin n)
    (v : Nat) (hp : (s.cpu m).pc = 477) : PopL (step prog s m v) := by
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hC := hR.cpu m
  have hp2 : (s2.cpu (aI m)).pc = 63 := by rw [hC.apc, hp]; rfl
  obtain ⟨ht0, hq, hd⟩ := (hC2 (aI m)).found (by omega)
  obtain ⟨hts, hts0⟩ := (hC2 (aI m)).tsActive (by omega)
  have hmem : (s2.cpu (aI m)).l "t" ∈ W (Concurrency.Turnstile2.iQ (s2.cpu (aI m))) := by
    rw [← hd]; exact (hL.chain _).head_mem (by rw [hd]; exact ht0)
  have hlts : s2.g "lts" ((s2.cpu (aI m)).l "l") ≠ 0 := by rw [hts]; exact hts0
  have hmb : Concurrency.Turnstile2.member s2 W ((s2.cpu (aI m)).l "l")
      ((s2.cpu (aI m)).l "t") := ⟨_, hq, by rw [hts]; exact hmem⟩
  obtain ⟨c', e, hl, hr, -⟩ := hL.mem _ _ hlts hmb
  obtain ⟨j, rfl⟩ := real_agent hR (i := c')
    (by unfold Concurrency.Turnstile2.appended Concurrency.Turnstile2.sleeping at hr; omega)
  have hjN : (s.cpu j).pc < 598 := by
    refine Classical.byContradiction fun hN => ?_
    unfold Concurrency.Turnstile2.appended Concurrency.Turnstile2.sleeping at hr
    rw [(hR.cpu j).apc, phiA_out hN] at hr; omega
  have hjl := phiA_linked _ hjN
    (by rw [← (hR.cpu j).apc]; unfold Concurrency.Turnstile2.appended
          Concurrency.Turnstile2.sleeping at hr; omega)
    (by rw [← (hR.cpu j).apc]; unfold Concurrency.Turnstile2.appended
          Concurrency.Turnstile2.sleeping at hr; omega)
  have hlj := l_of hR j (by simp [lA, rg]; omega)
  have hlm := l_of hR m (by rw [hp]; decide)
  have htm : (s2.cpu (aI m)).l "t" = (s.cpu m).l "t" := by
    simpa [ρa] using hC.la "t" (by rw [hp]; decide)
  have key : (s.cpu j).l "l" = (s.cpu m).l "l" := by rw [← hlj, hl, hlm]
  rw [aI_val, htm] at e
  step_simp hp prog_eq
  refine hP.mk m (fun hx => absurd (popped_keeps hT hR hx) (by omega)) (fun _ j' _ e' => ?_)
  have : j' = j := Fin.ext (by simp [pT] at e'; omega)
  subst this
  simpa using key

theorem p_494 (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hP : PopL s) (m : Fin n)
    (v : Nat) (hp : (s.cpu m).pc = 494) : PopL (step prog s m v) := by
  step_simp hp prog_eq
  refine hP.mk m (fun hx => absurd (popped_keeps hT hR hx) (by omega)) (fun _ j _ e => ?_)
  simp [pT, upd_apply] at e ⊢
  exact hP m j (by rw [hp]; decide) (by simp [pT, hp]; exact e)

theorem p_503 (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hP : PopL s) (m : Fin n)
    (v : Nat) (hp : (s.cpu m).pc = 503) : PopL (step prog s m v) := by
  step_simp hp prog_eq
  refine hP.mk m (fun hx => absurd (popped_keeps hT hR hx) (by omega)) (fun _ j _ e => ?_)
  simp [pT, upd_apply] at e ⊢
  exact hP m j (by rw [hp]; decide) (by simp [pT, hp]; exact e)

theorem popl_step (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hP : PopL s)
    (m : Fin n) (v : Nat) : PopL (step prog s m v) := by
  by_cases hN' : 598 ≤ (s.cpu m).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hP
  have hN : (s.cpu m).pc < 598 := by omega
  cases hx : pPcs.contains (s.cpu m).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblP hN hx
    rw [← progL.2] at hi
    exact neutral_p hT hR hP hi ho
  | true =>
    simp only [pPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    rcases hx with hp | hp | hp | hp
    · exact p_476 hT hR hP m v hp
    · exact p_477 hT hR hP m v hp
    · exact p_494 hT hR hP m v hp
    · exact p_503 hT hR hP m v hp

theorem popl_init : PopL (init n) := fun k _ hk => absurd hk (by simp [init, popP])

/-- **PopL, of every reachable state.** -/
theorem popl_reach (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) : PopL s := by
  induction h with
  | refl => exact popl_init
  | next i v hr ih =>
    obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
    exact popl_step hT hR ih i v

/-- `Popped`: a thread a release has popped (`478..547`) is in its sleep loop (`246..250`)
on the popper's lock, `BLOCKED`, with `on = 0` from pc `485` on. -/
def Popped (s : Sys n) : Prop :=
  ∀ k : Fin n, popP (s.cpu k).pc → ∃ j : Fin n, j.val + 1 = pT (s.cpu k) ∧
    (246 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 250) ∧ (s.cpu j).l "l" = (s.cpu k).l "l" ∧
    (485 ≤ (s.cpu k).pc → s.g "on" (pT (s.cpu k)) = 0) ∧ s.g "state" (pT (s.cpu k)) = BLOCKED

/-- **Popped.** -/
theorem popped (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) : Popped s := by
  intro k hk
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn h
  obtain ⟨j, e, hj, hst, hon⟩ := popped_at hT hR k hk
  exact ⟨j, e, hj, popl_reach hn h k j hk e, hon, hst⟩

/-- info: 'Concurrency.GateLock2.woke' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms woke
/-- info: 'Concurrency.GateLock2.sleep_st' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sleep_st
/-- info: 'Concurrency.GateLock2.st_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms st_on
/-- info: 'Concurrency.GateLock2.popped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms popped
/-- info: 'Concurrency.GateLock2.asleep_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms asleep_above

end Concurrency.GateLock2
