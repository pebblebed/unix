-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock2_view_step

/-!
# concurrency/gatelock2_scan.lean

THE LOSING RELEASE'S WALK LENDS AT A LEVEL, and the joint invariant
of concurrency/gatelock2.lean's queue (Linear PEB-1144): the view
onto concurrency/turnstile2.lean's program, the joining line, and
`Scan`, of every state reached on at most MAX_CPUS = 8 CPUs
(`vinv_reach`).

concurrency/gatelock2_view_step.lean has the view and the joining
line across a step, GIVEN `Scan` of the state stepped from: the
walk's move of a sleeper is a step of turnstile2's mover, which
needs the level moved to to be one, and in the losing release's
walk (318 to 459) that is not the first invariant's to say. This
file proves it, in the same induction.

Why it is true. The losing release holds its lock's chain from
before its read of the turnstile word (313) to after its walk, and
neither of its two agents in turnstile2's program is inside a
section. So no agent at all is inside a section on that lock
(`scan_free`: such an agent's CPU would hold the same chain), and
turnstile2's invariant can be read with none of its excuses:

* a turnstile word that is not none has a thread on a list, which
  is a thread enrolled on the lock (`scan_enrolled`);
* a thread enrolled on the lock is on the list of its own level,
  below NPRIO, of the lock's turnstile, so that level's head is not
  none (`scan_sleeper`);
* nobody else moves that thread's `on` or `tpri`, or the lock's
  turnstile word, meanwhile (`held_keeps_on`, `held_keeps_tpri`,
  `held_keeps_lts`).

So the walk's first scan of the levels, which starts at NPRIO with a
thread enrolled (`ScanCpu.wit`), cannot pass that thread's level
(`scanLev`): it stops at a head found, at a level; and every later
hop starts from a level.

No sorry, no axiom beyond the three standard ones.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Concurrency.GateLock2
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS BLOCKED RUNNING RUNNABLE)

variable {n : Nat} {s : Sys n} {s2 : Sys (n + n)}

/-! ## No agent is inside a section on the scanned lock -/

/-- While a CPU stands in the losing release's first scan (313 to
344), no `turnstile2` agent is inside a section on its lock: the
CPU holds the lock's chain, and its own two agents are outside. -/
theorem scan_free (hI : Inv s) (hR : Rel s s2) (hK : Claim s) {c : Fin n}
    (hc : 313 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 344) (i : Fin (n + n))
    (hcr : Concurrency.Turnstile2.inCrit (s2.cpu i)) :
    (s2.cpu i).l "l" ≠ (s.cpu c).l "l" := by
  intro e
  have hoc := (hI.cpu c).ocK (Or.inr (by omega))
  have hHc : Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "l") + 1) :=
    Or.inl ⟨Or.inr (by unfold relP; omega), hoc.symm⟩
  rcases agent_cases i with ⟨c', rfl⟩ | ⟨c', rfl⟩
  · have hC := hR.cpu c'
    have hpc := (phiA_inCrit_iff (s.cpu c').pc).1 (by rw [← hC.apc]; exact hcr)
    have hlA : lA (s.cpu c').pc = true := by unfold lA rg; simp; omega
    have hl : (s2.cpu (aI c')).l "l" = (s.cpu c').l "l" := by
      simpa [ρa] using hC.la "l" (by simp [tracked, trA, hlA])
    rw [hl] at e
    have hoc' := (hI.cpu c').ocK (by omega)
    have hHc' : Holds (s.cpu c') (s.g "cls" ((s.cpu c).l "l") + 1) := by
      rw [← e]; refine Or.inl ⟨?_, hoc'.symm⟩
      rcases hpc with hp | hp
      · left; unfold outerP; omega
      · right; unfold relP; omega
    have := hI.chains.one c' c _ hHc' hHc
    subst this; omega
  · have hC := hR.cpu c'
    have hpc := (phiM_inCrit_iff (s.cpu c').pc).1 (by rw [← hC.mpc]; exact hcr)
    have hbM : bM (s.cpu c').pc = true := by unfold bM rg; simp; omega
    have hl : (s2.cpu (mI c')).l "l" = (s.cpu c').l "l2" := by
      simpa [ρm] using hC.lm "l2" (by simp [tracked, trM, hbM])
    rw [hl] at e
    have hch : (s.cpu c').l "ch" = s.g "cls" ((s.cpu c').l "l2") + 1 := by
      rcases hpc with h | h
      · exact ((hK.cpu c').passK (Or.inr (Or.inl (by omega)))).2.1
      · exact ((hK.cpu c').passK (Or.inr (Or.inr (Or.inr (by omega))))).2.1
    have hHc' : Holds (s.cpu c') (s.g "cls" ((s.cpu c).l "l") + 1) := by
      rw [← e]; exact Or.inr (Or.inl ⟨by unfold hopNewP; omega, hch.symm⟩)
    have := hI.chains.one c' c _ hHc' hHc
    subst this; omega

/-- A lock whose turnstile word is not none has a thread enrolled on
it, seen from the losing release's scan. -/
theorem scan_enrolled (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2)
    (hK : Claim s) {c : Fin n} (hc : 313 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 344)
    (h0 : s.g "lts" ((s.cpu c).l "l") ≠ 0) :
    ∃ j : Fin n, s.g "on" (j.val + 1) = (s.cpu c).l "l" := by
  obtain ⟨W, hL, -⟩ := hT.lists
  have h0' : s2.g "lts" ((s.cpu c).l "l") ≠ 0 := by
    rw [hR.mem.lw "lts" (by decide)]; exact h0
  have hpos := hL.actNE _ h0' (fun i hw => scan_free hI hR hK hc i (by
    unfold Concurrency.Turnstile2.emptyWin Concurrency.Turnstile2.moving at hw
    unfold Concurrency.Turnstile2.inCrit; omega) hw.1)
  obtain ⟨p, hp, hne⟩ := Concurrency.Turnstile2.total_pos hpos
  obtain ⟨τ, hτ⟩ := List.exists_mem_of_ne_nil _ hne
  have hmemb : Concurrency.Turnstile2.member s2 W ((s.cpu c).l "l") τ := ⟨p, hp, hτ⟩
  have hon := hL.memOn _ τ h0' hmemb
  obtain ⟨i, hi, -, hrole, -⟩ := hL.mem _ τ h0' hmemb
  have hreal : i.val < n := agent_real hR (by
    unfold Concurrency.Turnstile2.appended Concurrency.Turnstile2.sleeping at hrole; omega)
  refine ⟨⟨i.val, hreal⟩, ?_⟩
  rw [← hR.mem.lw "on" (by decide)]
  show s2.g "on" (i.val + 1) = _
  rw [hi]; exact hon

/-- A thread enrolled on the scanned lock is on the list of its
level of the lock's turnstile, which is one; so that level's head is
not none. -/
theorem scan_sleeper (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) {c : Fin n} (hc : 313 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 344) {j : Fin n}
    (hon : s.g "on" (j.val + 1) = (s.cpu c).l "l") :
    s.g "lts" ((s.cpu c).l "l") ≠ 0 ∧ s.g "tpri" (j.val + 1) < NPRIO ∧
    s.g "head" (s.g "lts" ((s.cpu c).l "l") * NPRIO + s.g "tpri" (j.val + 1)) ≠ 0 := by
  obtain ⟨W, hL, -⟩ := hT.lists
  have hl0 : (s.cpu c).l "l" ≠ 0 := ((hI.cpu c).relL (by omega)).2
  have e1 : s2.g "on" (j.val + 1) = s.g "on" (j.val + 1) := hR.mem.lw "on" (by decide) _
  have e2 : s2.g "lts" ((s.cpu c).l "l") = s.g "lts" ((s.cpu c).l "l") :=
    hR.mem.lw "lts" (by decide) _
  have e3 : s2.g "tpri" (j.val + 1) = s.g "tpri" (j.val + 1) := hR.mem.lw "tpri" (by decide) _
  have hon2 : s2.g "on" (j.val + 1) = (s.cpu c).l "l" := by rw [e1]; exact hon
  have noex : ∀ i, ¬ (Concurrency.Turnstile2.unlinked (s2.cpu i) (j.val + 1) ∨
      Concurrency.Turnstile2.enrolling (s2.cpu i) (j.val + 1) ∨
      Concurrency.Turnstile2.priStale (s2.cpu i) (j.val + 1)) := fun i hx => by
    obtain ⟨e, hlag⟩ := Concurrency.Turnstile2.excuse_on (agents_le hn) hr hon2 hx
    exact scan_free hI hR hK hc i (Concurrency.Turnstile2.inCrit_of_lagging hlag) e
  obtain ⟨a1, -, a3⟩ := hL.onMem (j.val + 1) (by rw [hon2]; exact hl0)
    (fun i h => noex i (Or.inl h)) (fun i h => noex i (Or.inr (Or.inl h)))
  obtain ⟨b1, b2⟩ := a3 (fun i h => noex i (Or.inr (Or.inr h)))
  rw [hon2] at a1 b2
  have hne : s2.g "head" (s2.g "lts" ((s.cpu c).l "l") * Concurrency.Turnstile2.NPRIO +
      s2.g "tpri" (j.val + 1)) ≠ 0 := fun e => by
    have hch := hL.chain (s2.g "lts" ((s.cpu c).l "l") * Concurrency.Turnstile2.NPRIO +
      s2.g "tpri" (j.val + 1))
    rw [e] at hch
    rw [hch.zero] at b2
    simp at b2
  rw [e2] at a1
  rw [e3] at b1
  rw [e2, e3, hR.mem.lw "head" (by decide)] at hne
  exact ⟨a1, b1, hne⟩

theorem ltsWTbl : allPcs progL.1 598 (fun p => p == 84 || p == 488)
    (fun _ ins => ins.keepsW "lts") = true := by decide +kernel

theorem tpriWTbl : allPcs progL.1 598 (fun p => p == 95 || p == 238 || p == 457)
    (fun _ ins => ins.keepsW "tpri") = true := by decide +kernel

/-- No step of `k` writes the turnstile word of a lock whose chain
another CPU holds. -/
theorem held_keeps_lts (hI : Inv s) (k c : Fin n) (v : Nat) (hck : c ≠ k) {y : Nat}
    (hh : Holds (s.cpu c) (s.g "cls" y + 1)) :
    (step prog s k v).g "lts" y = s.g "lts" y := by
  cases hx : ((s.cpu k).pc == 84 || (s.cpu k).pc == 488) with
  | false => exact step_keeps_w ltsWTbl k v hx _
  | true =>
    have hx' : (s.cpu k).pc = 84 ∨ (s.cpu k).pc = 488 := by
      simpa [Bool.or_eq_true, beq_iff_eq] using hx
    have hne : y ≠ (s.cpu k).l "l" := fun e => by
      have hoc := (hI.cpu k).ocK (by omega)
      have hHk : Holds (s.cpu k) (s.g "cls" y + 1) := by
        rw [e]; refine Or.inl ⟨?_, hoc.symm⟩
        rcases hx' with hp | hp
        · left; unfold outerP; omega
        · right; unfold relP; omega
      exact hck (hI.chains.one c k _ hh hHk)
    rcases hx' with hp | hp
    · step_simp hp prog_eq; simp [Store.set_def, hne]
    · step_simp hp prog_eq; simp [Store.set_def, hne]

/-- No step of `k` writes the level of a thread enrolled on a lock
whose chain another CPU holds. -/
theorem held_keeps_tpri (hI : Inv s) (hK : Claim s) (k c : Fin n) (v : Nat) (hck : c ≠ k)
    {y : Nat} {j : Fin n} (hon : s.g "on" (j.val + 1) = y) (hy : y ≠ 0)
    (hh : Holds (s.cpu c) (s.g "cls" y + 1)) :
    (step prog s k v).g "tpri" (j.val + 1) = s.g "tpri" (j.val + 1) := by
  cases hx : ((s.cpu k).pc == 95 || (s.cpu k).pc == 238 || (s.cpu k).pc == 457) with
  | false => exact step_keeps_w tpriWTbl k v hx _
  | true =>
    have hx' : (s.cpu k).pc = 95 ∨ (s.cpu k).pc = 238 ∨ (s.cpu k).pc = 457 := by
      simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hx
    rcases hx' with hp | hp | hp
    · have hsid := (hI.cpu k).selfId (by omega); have hid := hI.ids k
      have hne : j.val + 1 ≠ (s.cpu k).l "self" := fun e => by
        have ej : j = k := Fin.ext (by omega)
        subst ej
        have h1 : s.g "on" ((s.cpu j).id + 1) ≠ 0 := by rw [hid, hon]; exact hy
        have h2 := ((hK.cpu j).asleep h1).2.2
        rw [hid, hon] at h2
        have hoc := (hI.cpu j).ocK (by omega)
        have hHk : Holds (s.cpu j) (s.g "cls" y + 1) := by
          rw [h2]; exact Or.inl ⟨Or.inl (by unfold outerP; omega), hoc.symm⟩
        exact hck (hI.chains.one c j _ hh hHk)
      step_simp hp prog_eq; simp [Store.set_def, hne]
    · have hpass := (hK.cpu k).passK (Or.inr (Or.inl (by omega)))
      have hne : j.val + 1 ≠ (s.cpu k).l "o" := fun e => by
        rw [← e, hon] at hpass
        have hHk : Holds (s.cpu k) (s.g "cls" y + 1) := by
          rw [hpass.1]; exact Or.inr (Or.inl ⟨by unfold hopNewP; omega, hpass.2.1.symm⟩)
        exact hck (hI.chains.one c k _ hh hHk)
      step_simp hp prog_eq; simp [Store.set_def, hne]
    · have hpass := (hK.cpu k).passK (Or.inr (Or.inr (Or.inr (by omega))))
      have hne : j.val + 1 ≠ (s.cpu k).l "o" := fun e => by
        rw [← e, hon] at hpass
        have hHk : Holds (s.cpu k) (s.g "cls" y + 1) := by
          rw [hpass.1]; exact Or.inr (Or.inl ⟨by unfold hopNewP; omega, hpass.2.1.symm⟩)
        exact hck (hI.chains.one c k _ hh hHk)
      step_simp hp prog_eq; simp [Store.set_def, hne]

/-- Another CPU's step keeps a scanning CPU's clauses. -/
theorem scan_other (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k c : Fin n) (v : Nat) (hck : c ≠ k) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu c) := by
  have hco : (step prog s k v).cpu c = s.cpu c := step_cpu_other prog s k c v hck
  have hSc := hS c
  rw [hco]
  have hold : (314 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 344) →
      Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "l") + 1) ∧ (s.cpu c).l "l" ≠ 0 := fun hq =>
    ⟨Or.inl ⟨Or.inr (by unfold relP; omega), ((hI.cpu c).ocK (Or.inr (by omega))).symm⟩,
      ((hI.cpu c).relL (by omega)).2⟩
  refine ⟨fun hq h1 h2 => ?_, hSc.pInit, hSc.pW, fun hq h1 => ?_, hSc.deadW⟩
  · obtain ⟨j, hj, hlev⟩ := hSc.wit hq h1 h2
    obtain ⟨hh, hl0⟩ := hold hq
    exact ⟨j, held_keeps_on hI hT hR hK k c v hck hj hl0 hh,
      by rw [held_keeps_tpri hI hK k c v hck hj hl0 hh]; exact hlev⟩
  · obtain ⟨hh, -⟩ := hold (by omega)
    rw [held_keeps_lts hI k c v hck hh]; exact hSc.tqW hq h1

/-- A step from outside the losing release's walk lands outside it,
but for the read of the turnstile word (313). -/
def scOutOK (p : Nat) (ins : Instr) : Bool :=
  noSwitch ins && (ins.nextPcs p).all fun q => !rg 314 459 q

theorem tblScOut : allPcs progL.1 598 (fun p => rg 313 459 p) scOutOK = true := by
  decide +kernel

/-- A step of the walk past its first scan stays past it, or leaves
the walk, and does not assign `p`. -/
def scTailOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && (ins.def? != some "p") && (ins.nextPcs p).all fun q => rg 345 459 q || q == 460

theorem tblScTail : allPcs progL.1 598 (fun p => !rg 345 458 p) scTailOK = true := by
  decide +kernel

theorem scan_self_out {k : Fin n} {v : Nat} {ins : Instr}
    (hi : prog[(s.cpu k).pc]? = some ins) (hk : scOutOK (s.cpu k).pc ins = true) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  simp only [scOutOK, Bool.and_eq_true, List.all_eq_true] at hk
  have hmem := step_pc_mem s k v hi (fun a b h => by subst h; simp [noSwitch] at hk)
  have hout := hk.2 _ hmem
  simp only [rg, Bool.not_eq_true', decide_eq_false_iff_not] at hout
  exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega⟩

theorem scan_self_tail (hS : Scan s) {k : Fin n} {v : Nat} {ins : Instr}
    (hp : 345 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 458)
    (hi : prog[(s.cpu k).pc]? = some ins) (hk : scTailOK (s.cpu k).pc ins = true) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  simp only [scTailOK, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hk
  obtain ⟨⟨hpl, hd⟩, hq⟩ := hk
  have hmem := step_pc_mem s k v hi (fun a b h => by subst h; simp [Instr.plain] at hpl)
  have hq' := hq _ hmem
  simp only [rg, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hq'
  have hpe : ((step prog s k v).cpu k).l "p" = (s.cpu k).l "p" := by
    rw [step_plain hi hpl]; simp only [upd_same]
    exact exec_frame _ _ _ _ "p" hd
  have hpw := (hS k).pW (by omega) (Or.inr (Or.inl (by omega)))
  exact ⟨fun h => by omega, fun h => by omega, fun _ _ => by rw [hpe]; exact hpw,
    fun h => by omega, fun h => by omega⟩

/-! ## The scan's own steps, by pc -/

set_option hygiene false in
/-- The scanning CPU's clauses before its step, at its pc. -/
macro "sc_h " hp:ident : tactic => `(tactic| (
  have hw := (hS k).wit
  have hpi := (hS k).pInit
  have hpw := (hS k).pW
  have htq := (hS k).tqW
  have hdd := (hS k).deadW
  simp only [$hp:ident] at hw hpi hpw htq hdd
  step_simp $hp prog_eq
  simp only [upd_same]))

set_option hygiene false in
/-- The clauses after the step: the ones whose range the new pc is
out of are gone. -/
macro "sc_r" : tactic => `(tactic| (
  refine ⟨fun hq h1 h2 => ?_, fun hq => ?_, fun hq h1 => ?_, fun hq h1 => ?_, fun hq h1 => ?_⟩
  all_goals try (dsimp only at *; omega)))

/-- Close the goal with a fact, up to the step's writes. -/
macro "sx " e:term : tactic => `(tactic| first
  | exact $e
  | (have hh := $e
     simp [upd_apply, Store.set_def] at hh ⊢
     first | done | exact hh | omega))

set_option hygiene false in
/-- `wit` carried: the same thread, the same level passed. -/
macro "wcar" : tactic => `(tactic| (
  obtain ⟨j, hj, hlev⟩ := hw (by omega)
    (fun h => by first | omega | sx (h1 (by dsimp only; omega)))
    (fun h => by first | omega | sx (h2 (by dsimp only; omega)))
  refine ⟨j, by sx hj, ?_⟩
  simp [scanLev, hp, upd_apply, Store.set_def] at hlev ⊢
  first | done | exact hlev | omega))

set_option hygiene false in
/-- `pInit` carried, or set by the step. -/
macro "pcar" : tactic => `(tactic| first
  | (simp [upd_apply, NPRIO, Concurrency.Lend.NPRIO]; done)
  | sx (hpi (by simp [upd_apply] at hq ⊢; first | done | exact hq | omega)))

set_option hygiene false in
/-- `pW` carried. -/
macro "wpcar" : tactic => `(tactic| first
  | (simp [upd_apply] at h1; done)
  | sx (hpw (by omega) (by simp [upd_apply] at h1 ⊢; first | done | exact h1 | omega)))

set_option hygiene false in
/-- `tqW` carried. -/
macro "tcar" : tactic => `(tactic|
  sx (htq (by omega) (by simp [upd_apply] at h1 ⊢; first | done | exact h1)))

set_option hygiene false in
/-- Every clause carried, of a step that changes nothing they read. -/
macro "allcar" : tactic => `(tactic| (
  sc_r
  all_goals first | wcar | pcar | wpcar | tcar))

theorem sc_313 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 313) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  sc_h hp
  sc_r
  have h0 : s.g "lts" ((s.cpu k).l "l") ≠ 0 := by
    simpa [upd_apply] using h1 (by dsimp only; omega)
  obtain ⟨j, hj⟩ := scan_enrolled hI hT hR hK (c := k) (by omega) h0
  exact ⟨j, by simpa [upd_apply] using hj, by simp [scanLev]⟩

theorem sc_314 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 314) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  sc_h hp
  allcar

theorem sc_317 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 317) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  sc_h hp
  allcar

theorem sc_318 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 318) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  sc_h hp
  allcar

theorem sc_319 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 319) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  sc_h hp
  allcar

theorem sc_321 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 321) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  sc_h hp
  allcar

theorem sc_323 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 323) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  sc_h hp
  allcar

theorem sc_324 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 324) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  sc_h hp
  allcar

theorem sc_327 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 327) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  sc_h hp
  allcar

theorem sc_328 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 328) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  sc_h hp
  allcar

theorem sc_329 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 329) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  sc_h hp
  allcar

theorem sc_330 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 330) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  sc_h hp
  allcar

theorem sc_331 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 331) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  sc_h hp
  allcar

theorem sc_335 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 335) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  sc_h hp
  allcar

theorem sc_336 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 336) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  sc_h hp
  allcar

theorem sc_341 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 341) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  sc_h hp
  allcar

theorem sc_342 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 342) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  sc_h hp
  allcar

theorem sc_343 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 343) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  sc_h hp
  allcar

theorem sc_344 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 344) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  sc_h hp
  allcar

theorem sc_315 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 315) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  sc_h hp
  split <;> rename_i hc
  · sc_r
    exact absurd (by simpa using hc) (h1 (by dsimp only; omega))
  · sc_r
    obtain ⟨j, hj, hlev⟩ := hw (by omega) (fun _ => by simpa using hc) (fun h => by omega)
    exact ⟨j, by sx hj, by simp [scanLev]⟩

theorem sc_320 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 320) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  sc_h hp
  split <;> allcar

theorem sc_322 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 322) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  sc_h hp
  split <;> allcar

theorem sc_325 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 325) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  sc_h hp
  split <;> allcar

theorem sc_326 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 326) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  sc_h hp
  split <;> allcar

theorem sc_316 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 316) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  sc_h hp
  sc_r

theorem sc_332 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 332) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  have hx := (hK.cpu k).xOwn (Or.inr (by omega))
  sc_h hp
  sc_r
  · wcar
  · pcar
  · wpcar
  · have hch : (s.cpu k).l "ch" = 0 := by simpa [upd_apply] using h1
    obtain ⟨j, hj, -⟩ := hw (by omega) (fun h => by omega) (fun _ => hch)
    have hs := (scan_sleeper hn hI hT hr hR hK (c := k) (by omega) hj).1
    simp [upd_apply, hx hch]; exact hs

theorem sc_333 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 333) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  sc_h hp
  split <;> rename_i hc
  · sc_r
    all_goals first | wcar | pcar | wpcar | tcar | skip
    · have := (htq (by omega) (by simpa [upd_apply] using h1)).2
      exact this (by simpa using hc)
  · allcar

theorem sc_334 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 334) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  sc_h hp
  sc_r
  by_cases hch : (s.cpu k).l "ch" = 0
  · exact (hdd (Or.inl trivial) hch).elim
  · exact hpw (by omega) (Or.inl hch)

theorem sc_337 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 337) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  have hqp := (hS k).pInit
  sc_h hp
  split <;> rename_i hc
  · allcar
  · sc_r
    by_cases hch : (s.cpu k).l "ch" = 0
    · obtain ⟨j, hj, hlev⟩ := hw (by omega) (fun h => by omega) (fun _ => hch)
      have hs := (scan_sleeper hn hI hT hr hR hK (c := k) (by omega) hj).2.1
      have hpn := hpi (Or.inr ⟨by omega, hch⟩)
      simp [scanLev, hp] at hlev
      have : ¬ (s.cpu k).l "q" < (s.cpu k).l "p" := fun h => hc (decide_eq_true h)
      omega
    · exact hpw (by omega) (Or.inl hch)

theorem sc_338 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 338) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  sc_h hp
  sc_r
  · have hch : (s.cpu k).l "ch" = 0 := by simpa [upd_apply] using h2 (by dsimp only; omega)
    obtain ⟨j, hj, hlev⟩ := hw (by omega) (fun h => by omega) (fun _ => hch)
    obtain ⟨-, -, hne⟩ := scan_sleeper hn hI hT hr hR hK (c := k) (by omega) hj
    have htq' := (htq (by omega) hch).1
    refine ⟨j, by simpa [upd_apply] using hj, ?_⟩
    simp [scanLev, hp] at hlev
    simp only [scanLev, upd_apply]
    by_cases h0 : s.g "head" ((s.cpu k).l "tq" * 4 + (s.cpu k).l "q") = 0
    · have : s.g "tpri" (j.val + 1) ≠ (s.cpu k).l "q" := fun e => by
        rw [← htq', e] at hne; exact hne h0
      simp [h0]; omega
    · simp [h0]; omega
  · pcar
  · wpcar
  · tcar

theorem sc_339 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 339) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  sc_h hp
  split <;> rename_i hc
  · sc_r
    · have hch : (s.cpu k).l "ch" = 0 := by simpa [upd_apply] using h2 (by dsimp only; omega)
      obtain ⟨j, hj, hlev⟩ := hw (by omega) (fun h => by omega) (fun _ => hch)
      refine ⟨j, by simpa [upd_apply] using hj, ?_⟩
      have h0 : (s.cpu k).l "h" ≠ 0 := by simpa using hc
      simp [scanLev, hp, h0] at hlev
      simp [scanLev]; exact hlev
  · sc_r
    · have hch : (s.cpu k).l "ch" = 0 := by simpa [upd_apply] using h2 (by dsimp only; omega)
      obtain ⟨j, hj, hlev⟩ := hw (by omega) (fun h => by omega) (fun _ => hch)
      refine ⟨j, by simpa [upd_apply] using hj, ?_⟩
      have h0 : (s.cpu k).l "h" = 0 := by simpa using hc
      simp [scanLev, hp, h0] at hlev
      simp [scanLev]; exact hlev

theorem sc_340 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 340) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  have hqp := (hI.cpu k).qP (Or.inr (by omega))
  sc_h hp
  sc_r
  · wcar
  · by_cases hch : (s.cpu k).l "ch" = 0
    · have := hpi (Or.inr ⟨by omega, hch⟩); simp [upd_apply]; omega
    · have := hpw (by omega) (Or.inl hch); simp [upd_apply]; omega
  · tcar

theorem sc_459 (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 459) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  have hch0 := (hI.cpu k).chPos (Or.inr (by omega))
  sc_h hp
  sc_r
  · exact absurd (h2 (by dsimp only; omega)) hch0
  · rcases hq with hq | hq
    · dsimp only at hq; omega
    · exact absurd hq.2 hch0

/-- The scan's own steps, gathered. -/
theorem scan_own (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat)
    (hp : (313 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 344) ∨ (s.cpu k).pc = 459) :
    ScanCpu (step prog s k v) ((step prog s k v).cpu k) := by
  have h : (s.cpu k).pc = 313 ∨ (s.cpu k).pc = 314 ∨ (s.cpu k).pc = 315 ∨
      (s.cpu k).pc = 316 ∨ (s.cpu k).pc = 317 ∨ (s.cpu k).pc = 318 ∨
      (s.cpu k).pc = 319 ∨ (s.cpu k).pc = 320 ∨ (s.cpu k).pc = 321 ∨
      (s.cpu k).pc = 322 ∨ (s.cpu k).pc = 323 ∨ (s.cpu k).pc = 324 ∨
      (s.cpu k).pc = 325 ∨ (s.cpu k).pc = 326 ∨ (s.cpu k).pc = 327 ∨
      (s.cpu k).pc = 328 ∨ (s.cpu k).pc = 329 ∨ (s.cpu k).pc = 330 ∨
      (s.cpu k).pc = 331 ∨ (s.cpu k).pc = 332 ∨ (s.cpu k).pc = 333 ∨
      (s.cpu k).pc = 334 ∨ (s.cpu k).pc = 335 ∨ (s.cpu k).pc = 336 ∨
      (s.cpu k).pc = 337 ∨ (s.cpu k).pc = 338 ∨ (s.cpu k).pc = 339 ∨
      (s.cpu k).pc = 340 ∨ (s.cpu k).pc = 341 ∨ (s.cpu k).pc = 342 ∨
      (s.cpu k).pc = 343 ∨ (s.cpu k).pc = 344 ∨ (s.cpu k).pc = 459 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h | h
  · exact sc_313 hn hI hT hr hR hK hS k v h
  · exact sc_314 hn hI hT hr hR hK hS k v h
  · exact sc_315 hn hI hT hr hR hK hS k v h
  · exact sc_316 hn hI hT hr hR hK hS k v h
  · exact sc_317 hn hI hT hr hR hK hS k v h
  · exact sc_318 hn hI hT hr hR hK hS k v h
  · exact sc_319 hn hI hT hr hR hK hS k v h
  · exact sc_320 hn hI hT hr hR hK hS k v h
  · exact sc_321 hn hI hT hr hR hK hS k v h
  · exact sc_322 hn hI hT hr hR hK hS k v h
  · exact sc_323 hn hI hT hr hR hK hS k v h
  · exact sc_324 hn hI hT hr hR hK hS k v h
  · exact sc_325 hn hI hT hr hR hK hS k v h
  · exact sc_326 hn hI hT hr hR hK hS k v h
  · exact sc_327 hn hI hT hr hR hK hS k v h
  · exact sc_328 hn hI hT hr hR hK hS k v h
  · exact sc_329 hn hI hT hr hR hK hS k v h
  · exact sc_330 hn hI hT hr hR hK hS k v h
  · exact sc_331 hn hI hT hr hR hK hS k v h
  · exact sc_332 hn hI hT hr hR hK hS k v h
  · exact sc_333 hn hI hT hr hR hK hS k v h
  · exact sc_334 hn hI hT hr hR hK hS k v h
  · exact sc_335 hn hI hT hr hR hK hS k v h
  · exact sc_336 hn hI hT hr hR hK hS k v h
  · exact sc_337 hn hI hT hr hR hK hS k v h
  · exact sc_338 hn hI hT hr hR hK hS k v h
  · exact sc_339 hn hI hT hr hR hK hS k v h
  · exact sc_340 hn hI hT hr hR hK hS k v h
  · exact sc_341 hn hI hT hr hR hK hS k v h
  · exact sc_342 hn hI hT hr hR hK hS k v h
  · exact sc_343 hn hI hT hr hR hK hS k v h
  · exact sc_344 hn hI hT hr hR hK hS k v h
  · exact sc_459 hn hI hT hr hR hK hS k v h

/-! ## The scan invariant's step -/

theorem scan_step (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) : Scan (step prog s k v) := by
  intro c
  by_cases hck : c = k
  · subst hck
    by_cases hlt : (s.cpu c).pc < 598
    · by_cases hin : 313 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 459
      · by_cases htl : 345 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 458
        · obtain ⟨ins, hi, hk⟩ := allPcs_get tblScTail hlt
            (by simp only [rg, Bool.not_eq_true', Bool.and_eq_false_iff,
                  decide_eq_false_iff_not]; simp [htl])
          rw [← progL.2] at hi
          exact scan_self_tail hS htl hi hk
        · exact scan_own hn hI hT hr hR hK hS c v (by omega)
      · obtain ⟨ins, hi, hk⟩ := allPcs_get tblScOut hlt
          (by simp [rg, hin])
        rw [← progL.2] at hi
        exact scan_self_out hi hk
    · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]
      exact hS c
  · exact scan_other hI hT hR hK hS k c v hck

/-! ## The joint invariant (`vinv_init`, `vinv_step`, `vinv_reach`) -/

/-- Joint invariant of `gatelock2`: the queue view (`turnstile2`),
the joining line (`K:`) and the losing release's scan. -/
structure VInv (s : Sys n) : Prop where
  view : View s
  claim : Claim s
  scan : Scan s

theorem vinv_init (n : Nat) : VInv (init n) where
  view := ⟨init (n + n), .refl,
    ⟨⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => by simp [init, mask, RUNNABLE, RUNNING],
      fun _ _ => rfl⟩,
     fun k => ⟨rfl, rfl, rfl, rfl,
       fun x hx => by simp [init, tracked, trA, lA, rg] at hx,
       fun x hx => by simp [init, tracked, trM, bM, rg] at hx,
       fun h => by simp [init, lA, rg] at h,
       fun h => by simp [init, bM, rg] at h,
       fun h => by simp [init] at h⟩,
     fun _ _ => rfl,
     fun i hi => by simp [init, Concurrency.Turnstile2.inCrit] at hi⟩⟩
  claim :=
    ⟨fun k => ⟨fun h => by simp [init] at h, fun h => by simp [init] at h,
      fun h => by simp [init] at h, fun h => by simp [init] at h,
      fun h => by simp [init] at h, fun h => by simp [init] at h,
      fun h => by simp [init, hopOldP] at h, fun h => by simp [init] at h,
      fun h => by simp [init] at h, fun h => by simp [init] at h,
      fun h => by simp [init] at h, fun h => by simp [init] at h⟩,
     fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
  scan := fun k => ⟨fun h => by simp [init] at h, fun h => by simp [init] at h,
    fun h => by simp [init] at h, fun h => by simp [init] at h,
    fun h => by simp [init] at h⟩

theorem vinv_step (hn : n ≤ MAX_CPUS) (hI : Inv s) (hV : VInv s) (k : Fin n) (v : Nat) :
    VInv (step prog s k v) := by
  obtain ⟨s2, hr, hR⟩ := hV.view
  have hT := Concurrency.Turnstile2.inv_reach (agents_le hn) hr
  have hV' := view_step hn hI hr hR hV.claim hV.scan k v
  exact ⟨hV', claim_step hn hI hT hR hV.claim k v hV',
    scan_step hn hI hT hr hR hV.claim hV.scan k v⟩

/-- **The view, the joining line and the scan**, of every state
reached on at most `MAX_CPUS` CPUs. -/
theorem vinv_reach (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) : VInv s := by
  induction h with
  | refl => exact vinv_init n
  | next k v hr ih => exact vinv_step hn (inv_reach hr) ih k v

/-- info: 'Concurrency.GateLock2.vinv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vinv_reach

end Concurrency.GateLock2
