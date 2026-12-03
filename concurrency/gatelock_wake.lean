-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock_fifo
import concurrency.gatelock_flag

/-!
# concurrency/gatelock_wake.lean

"Every blocked thread is woken", for concurrency/gatelock.lean's
listing, on every trace reached on at most `MAX_CPUS = 8` CPUs
under SC. This is concurrency/lendlock2_wake.lean at the gate-word
listing's pcs, the release redone:

* `flight_keep`: a release of lock `l` that cleared `owner[l]`
  while a thread is queued on `l` stays `inFlight` until its pop.
  It reads the flag set, so it does not take the fast path, the
  one place a release frees the gate before the wake.
* `releases_le`: while queued on `l`, releases begun plus those
  initially in flight are at most pops made plus `n`.
* `woken_within`: while on level `q` of `l` at place `p`, releases
  begun are at most `p + better s l q + 1 + a + n`.

A bound on releases, not on takings: with the gate, a woken thread
that has lost is handed the gate by the release that pops it.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.GateLock
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS BLOCKED RUNNING RUNNABLE)
open Concurrency.Turnstile2 (level waiters Placed better Verdict)

variable {n : Nat} {s : Sys n} {s2 : Sys (n + n)}

/-- CPU `k`'s next step begins a release of lock `l`: clearing `owner[l]` (pc 271). -/
def releases (l : Nat) (s : Sys n) (k : Fin n) : Prop :=
  (s.cpu k).pc = 271 ∧ (s.cpu k).l "l" = l

/-- A release of lock `l` in flight: `owner[l]` cleared, pop (pc 322) to come.
The fast path's free of the gate and second look (275..281) are not in flight. -/
def inFlight (l : Nat) (c : Cpu) : Prop :=
  c.l "l" = l ∧ (c.pc = 272 ∨ c.pc = 273 ∨ (c.pc = 274 ∧ c.l "w" ≠ 0) ∨
    (282 ≤ c.pc ∧ c.pc ≤ 306) ∨
    (c.pc = 307 ∧ c.l "tq" ≠ 0) ∨ (313 ≤ c.pc ∧ c.pc ≤ 322))

instance (l : Nat) (c : Cpu) : Decidable (inFlight l c) := by unfold inFlight; infer_instance

/-- The releases of `l` in flight. -/
def flights (l : Nat) (s : Sys n) : Nat := cpuSum s.cpu fun c => if inFlight l c then 1 else 0

theorem flights_le (l : Nat) (s : Sys n) : flights l s ≤ n := by
  have := cpuSum_le_mul (cpu := s.cpu) (h := fun c => if inFlight l c then 1 else 0) (B := 1)
    (fun c => by split <;> omega)
  simpa [flights] using this

/-! ## A release in flight reaches its pop -/

def wOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && (ins.def? != some "l") &&
  (ins.nextPcs p).all fun q => rg 282 306 q || rg 313 322 q

set_option maxRecDepth 100000 in
theorem tblFl : allPcs progL.1 443 (fun p => !(rg 282 305 p || rg 313 320 p)) wOK = true := by
  decide +kernel

theorem placed_lts (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) {l q τ p : Nat}
    (hq : Placed s l q τ p) : s.g "lts" l ≠ 0 := by
  obtain ⟨W, hL, -⟩ := hT.lists
  have hq2 := (placed_congr hR.head hR.tnext hR.lts l q τ p).2 hq
  obtain ⟨hlt, pre, post, e, -⟩ := hq2
  have hm : τ ∈ W (s2.g "lts" l * Concurrency.Turnstile2.NPRIO + q) := by
    rw [← hL.level_eq, e]; simp
  have := Concurrency.Turnstile2.lts_ne_zero hL hlt hm
  rwa [hR.lts] at this

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- **A release in flight stays in flight to its pop**, while a thread is queued on `l`. -/
theorem flight_keep (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    (k : Fin n) (v : Nat) {l q τ : Nat} (hw : OnLevel l q τ s) (hf : inFlight l (s.cpu k)) :
    popsOf l s k ∨ inFlight l ((step prog s k v).cpu k) := by
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
  obtain ⟨p, hq⟩ := hw
  have hlts : s.g "lts" l ≠ 0 := placed_lts hT hR hq
  obtain ⟨hl, hpc⟩ := hf
  by_cases h322 : (s.cpu k).pc = 322
  · exact Or.inl ⟨h322, hl⟩
  right
  by_cases htab : (282 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 305) ∨
      (313 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 320)
  · obtain ⟨ins, hi, ho⟩ := allPcs_get tblFl (p := (s.cpu k).pc) (by omega)
      (by simp [rg] <;> omega)
    rw [← progL.2] at hi
    simp only [wOK, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at ho
    obtain ⟨⟨he, hd⟩, hnx⟩ := ho
    have hc : (step prog s k v).cpu k = (execInstr s.g (s.cpu k) v ins).2 := by
      rw [step_execOK hi he]; exact upd_same _ _ _
    rw [hc]
    have hq' := hnx _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
    simp only [rg, Bool.or_eq_true, decide_eq_true_eq] at hq'
    refine ⟨by rw [exec_frame s.g (s.cpu k) v ins "l" hd]; exact hl, ?_⟩
    rcases hq' with hq' | hq'
    · exact Or.inr (Or.inr (Or.inr (Or.inl hq')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq'))))
  have hcases : (s.cpu k).pc = 272 ∨ (s.cpu k).pc = 273 ∨
      ((s.cpu k).pc = 274 ∧ (s.cpu k).l "w" ≠ 0) ∨
      (s.cpu k).pc = 306 ∨ ((s.cpu k).pc = 307 ∧ (s.cpu k).l "tq" ≠ 0) ∨ (s.cpu k).pc = 321 := by
    omega
  rcases hcases with hp | hp | ⟨hp, hw0⟩ | hp | ⟨hp, htq⟩ | hp
  · step_simp hp prog_eq
    simp [inFlight, upd_apply, hl]
  · have hfl : s.g "waiters" l = 1 := (finv_reach hn hr).wf l hlts
    step_simp hp prog_eq
    simp [inFlight, upd_apply, hl, hfl]
  · step_simp hp prog_eq
    simp [inFlight, upd_apply, hl, hw0]
  · step_simp hp prog_eq
    simp [inFlight, upd_apply, hl, hlts]
  · step_simp hp prog_eq
    simp [inFlight, upd_apply, hl, htq]
  · obtain ⟨W, -, hC2⟩ := hT.lists
    have hC := hR.cpu k
    have hp2 : (s2.cpu (aI k)).pc = 62 := by rw [hC.apc, hp]; rfl
    have hpv : (s.cpu k).l "pv" = 0 := by
      have h0 := ((hC2 (aI k)).pv0 (Or.inl hp2)).1
      have e : (s2.cpu (aI k)).l "pv" = (s.cpu k).l "pv" := by
        simpa [ρa] using hC.la "pv" (by rw [hp]; decide)
      rwa [e] at h0
    step_simp hp prog_eq
    simp [inFlight, upd_apply, hl, hpv]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem flight_start (k : Fin n) (v : Nat) {l : Nat} (hx : releases l s k) :
    inFlight l ((step prog s k v).cpu k) ∧ ¬ inFlight l (s.cpu k) ∧ ¬ popsOf l s k := by
  obtain ⟨hp, hl⟩ := hx
  refine ⟨?_, fun hf => by unfold inFlight at hf; omega, fun hf => by unfold popsOf at hf; omega⟩
  step_simp hp prog_eq
  simp [inFlight, upd_apply, hl]

theorem step_cpu_eq (k : Fin n) (v : Nat) :
    (step prog s k v).cpu = upd s.cpu k ((step prog s k v).cpu k) := by
  funext j
  by_cases e : j = k
  · subst e; rw [upd_same]
  · rw [upd_ne _ _ _ _ e, step_cpu_other prog s k j v e]

theorem flights_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    (k : Fin n) (v : Nat) {l q τ : Nat} (hw : OnLevel l q τ s) :
    (releases l s k → flights l s + 1 ≤ flights l (step prog s k v)) ∧
    (popsOf l s k → flights l s ≤ flights l (step prog s k v) + 1) ∧
    (¬ popsOf l s k → flights l s ≤ flights l (step prog s k v)) := by
  have hsum := cpuSum_upd s.cpu k ((step prog s k v).cpu k)
    (fun c => if inFlight l c then 1 else 0)
  rw [← step_cpu_eq] at hsum
  have e1 : cpuSum (step prog s k v).cpu (fun c => if inFlight l c then 1 else 0) =
      flights l (step prog s k v) := rfl
  have e2 : cpuSum s.cpu (fun c => if inFlight l c then 1 else 0) = flights l s := rfl
  rw [e1, e2] at hsum
  refine ⟨fun hx => ?_, fun _ => ?_, fun hnp => ?_⟩
  · obtain ⟨a, b, -⟩ := flight_start k v hx
    simp only [a, b, ↓reduceIte] at hsum
    omega
  · have : (if inFlight l (s.cpu k) then 1 else 0) ≤ 1 := by split <;> omega
    omega
  · by_cases hf : inFlight l (s.cpu k)
    · rcases flight_keep hn hr k v hw hf with hx | hx
      · exact absurd hx hnp
      · simp only [hf, hx, ↓reduceIte] at hsum
        omega
    · simp only [hf, ↓reduceIte] at hsum
      omega

theorem releases_le (hn : n ≤ MAX_CPUS) (l q τ : Nat) :
    ∀ (σ : Trace n) (s : Sys n) (r c : Nat), Reach prog (init n) s →
      Awaited prog (OnLevel l q τ) (releases l) s σ r →
      Awaited prog (OnLevel l q τ) (popsOf l) s σ c → r + flights l s ≤ c + n
  | [], s, _, _, _, hx, hc => by
    have := awaited_nil_inv hx; have := awaited_nil_inv hc; have := flights_le l s; omega
  | (k, v) :: σ, s, r, c, hr, hx, hc => by
    obtain ⟨hP, r', hx', hrr⟩ := awaited_cons_inv hx
    obtain ⟨-, c', hc', hcc⟩ := awaited_cons_inv hc
    have ih := releases_le hn l q τ σ _ _ _ (hr.next k v) hx' hc'
    obtain ⟨f1, f2, f3⟩ := flights_step hn hr k v hP
    rcases hrr with ⟨hrel, rfl⟩ | ⟨-, rfl⟩
    · have hnp : ¬ popsOf l s k := (flight_start k v hrel).2.2
      have := f1 hrel
      rcases hcc with ⟨hpop, -⟩ | ⟨-, rfl⟩
      · exact absurd hpop hnp
      · omega
    · rcases hcc with ⟨hpop, rfl⟩ | ⟨hnp, rfl⟩
      · have := f2 hpop; omega
      · have := f3 hnp; omega

theorem woken_within (hn : n ≤ MAX_CPUS) (l q τ : Nat)
    {s : Sys n} {σ : Trace n} {p r c a : Nat} (hr : Reach prog (init n) s)
    (hq : Placed s l q τ p)
    (hx : Awaited prog (OnLevel l q τ) (releases l) s σ r)
    (hc : Awaited prog (OnLevel l q τ) (popsOf l) s σ c)
    (ha : Awaited prog (OnLevel l q τ) (arrives l q) s σ a) :
    r ≤ p + better s l q + 1 + a + n := by
  have h1 := releases_le hn l q τ σ s r c hr hx hc
  have h2 := wake_order hn l q τ σ s p c a hr hq hc ha
  omega

/-- info: 'Concurrency.GateLock.flight_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flight_keep
/-- info: 'Concurrency.GateLock.releases_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms releases_le
/-- info: 'Concurrency.GateLock.woken_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms woken_within

end Concurrency.GateLock
