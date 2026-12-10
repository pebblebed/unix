-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock2_lost
import concurrency.gatelock2_count

/-!
# concurrency/gatelock2_waive.lean

C1 of concurrency/gatelock2_ws.lean, PROVED, for
concurrency/gatelock2.lean's 598 instructions (Linear PEB-1144):

* `backs_once : BacksOnce n`. Along any run in which a thread takes
  no step, the other CPUs execute the walk's waive (153, 372) of
  that thread's loan at most once. The statement of
  gatelock2_ws.lean word for word, no hypothesis but that the state
  is reached; locks dying and records recycled are among the others'
  steps.

A new proof: C1 was proved of neither lock before.

## The argument

WHERE A THREAD CAN LOSE A LOAN. The candidate layer
(gatelock2_cand.lean, `lends_to_cand`) says a record names the
gate's thread, or a thread inside its own acquire or release of
that lock (`relWin`, `tranWin`). A thread stands in one acquire or
release, so a record that names it at a lock whose gate is not its
own is at ONE lock. That leaves a waive at a lock whose gate IS the
thread's: a thread may hold three gates, and C1 would be false if a
walk could take a loan back there. It cannot, and that is what is
new here:

* `WInv` (`winv_reach`). A release bound for the fast free of its
  gate (275, or 274 having read the flag clear) finds its lock's
  record empty or its own (`r1`: the flag was clear, so the record
  was, and since then walks lend to the gate's thread), and a walk
  pinned at that lock read that release (`rp`). So where a walk is
  pinned at a lock whose record names another than the thread it
  read, the gate is still that thread's (`pg`): the gate leaves a
  thread by the fast free, which `r1` rules out, or under the
  lock's chain, which the walk holds.
* `XInv` (`xinv_reach`). A walk refused finds the record naming a
  thread, not the one it read (`rf`); past its clear of the record
  the gate is still that thread's and no release of the lock is
  bound for the fast free (`wv`, `nf`); the thread waived is not the
  thread read (`io`).
* `waive_at`: so where a waive of `w` by another stands, the lock is
  the one of `w`'s own acquire or release, its record is clear, and
  the gate is another's.

THE COUNT. `Clean s w`: no record names `w` at a lock whose gate is
not its own; no waive of `w` is in flight; no pinned walk read `w`
at a lock whose gate is no longer its own; and `w` is on no queue
and in no release's hand, so no wake-side loan to it can come.
`waive_clean`: a waive of `w` by another leaves the state clean
(every other way to lend to `w` or take from it would hold the same
lock's chain as the waiving walk). `clean_step`: no step of another
CPU ends that (a gate that is `w`'s stays its, `gate_keep`; a
thread on no queue is not popped, `pop_on`). `clean_none`: from a
clean state no waive of `w` follows. So one at most.

## What is not said

Of others' waives only: the thread's own returns of its loan (66,
304) are other instructions and not counted. Of a stretch in which
the thread takes NO step; across two such stretches nothing (C2, the
count for one acquire, is gatelock2_wacq.lean's). Nothing of adds to the
`lent` counts (C3: gatelock2_lends.lean). That a release loses at
most one loan over its whole length is not said by any statement.

## What was run, and when

The seven clauses of `WInv` and `XInv` were run on a copy of
concurrency/gatelock2_sim.py BEFORE this proof (about 1,800,000
steps and the schedules `backs`, `backsacq`), and are in it now
(`c1inv`: I1:; `c1invlit=r1` and `c1invlit=wv` fail). The wide run
was made AFTER the proof compiled and before it landed:
18,000,000 steps on 8 CPUs in six modes: 271,831 states of a release
bound for the fast free, 47,545 of a walk pinned against another's
record, 25,213 in a refusal or a waive, all held.
C1 itself is judged at every step (`counts`: C1:; `c1lit` fails;
`sched=backs` is the run built to break it). The potential the
count was first read as (`c1pot`: P1:) is the same four terms as
`Clean` with the wake-side one. Read against the listing and not
run: the pcs of `fastB`, `rfW`, `wvW` and of the tables here, which
`decide` checks against the 598 instructions. No sorry, no custom
axioms.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Concurrency.GateLock2
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS BLOCKED RUNNING RUNNABLE WAKING)

variable {n : Nat} {s : Sys n}

/-! ## Who writes a record, and a gate -/

set_option maxRecDepth 100000 in
private theorem tblInh : allPcs progL.1 598
    (fun p => p == 5 || p == 65 || p == 136 || p == 152 || p == 165 || p == 303 || p == 355 ||
      p == 371 || p == 384 || p == 529 || p == 591)
    (fun _ ins => execOK ins && ins.keepsW "inh") = true := by
  decide +kernel

/-- A step leaves a lock's record, or clears it, or is a
lend_inherit's store of its thread. -/
theorem inh_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (k : Fin n) (v y : Nat) :
    (step prog s k v).g "inh" y = s.g "inh" y ∨
    (((s.cpu k).pc = 65 ∨ (s.cpu k).pc = 152 ∨ (s.cpu k).pc = 303 ∨ (s.cpu k).pc = 371) ∧
        (s.cpu k).l "ts" = y ∧ (step prog s k v).g "inh" y = 0) ∨
    (((s.cpu k).pc = 136 ∨ (s.cpu k).pc = 165 ∨ (s.cpu k).pc = 355 ∨ (s.cpu k).pc = 384 ∨
        (s.cpu k).pc = 529) ∧ (s.cpu k).l "ts" = y ∧
      (step prog s k v).g "inh" y = (s.cpu k).l "t") := by
  have hN := pc_lt_598 hr k
  by_cases h5 : (s.cpu k).pc = 5
  · left; step_simp h5 prog_eq
  by_cases h591 : (s.cpu k).pc = 591
  · left
    have hdead := (((inv_reach hr).cpu k).retB (by omega)).1
    have hz := retire_clean_inh hn hr hdead
    by_cases e : (s.cpu k).l "rl" = y
    · step_simp h591 prog_eq; simp [Store.set_def, e]; rw [← e]; exact hz.symm
    · step_simp h591 prog_eq; simp [Store.set_def, e, Ne.symm e]
  by_cases hw : (s.cpu k).pc = 65 ∨ (s.cpu k).pc = 136 ∨ (s.cpu k).pc = 152 ∨ (s.cpu k).pc = 165 ∨
      (s.cpu k).pc = 303 ∨ (s.cpu k).pc = 355 ∨ (s.cpu k).pc = 371 ∨ (s.cpu k).pc = 384 ∨
      (s.cpu k).pc = 529
  · rcases hw with hp | hp | hp | hp | hp | hp | hp | hp | hp
    all_goals
      (by_cases e : (s.cpu k).l "ts" = y
       · right; step_simp hp prog_eq; simp [Store.set_def, e, hp]
       · left; step_simp hp prog_eq; simp [Store.set_def, e, Ne.symm e])
  · left
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblInh hN (by simp [h5, h591]; omega)
    rw [← progL.2] at hi
    simp only [Bool.and_eq_true] at ho
    rw [step_execOK hi ho.1]
    exact congrFun (exec_keepsW ho.2 _ _ _) y

set_option maxRecDepth 100000 in
private theorem tblGate : allPcs progL.1 598
    (fun p => p == 5 || p == 22 || p == 48 || p == 275 || p == 307 || p == 465 || p == 543 ||
      p == 545)
    (fun _ ins => execOK ins && ins.keepsW "gate") = true := by
  decide +kernel

/-- A step leaves a lock's gate, or is a compare-and-swap of it from
none, or a release's free or hand of it. -/
theorem gate_write (hr : Reach prog (init n) s) (k : Fin n) (v y : Nat) :
    (step prog s k v).g "gate" y = s.g "gate" y ∨
    (((s.cpu k).pc = 22 ∨ (s.cpu k).pc = 48 ∨ (s.cpu k).pc = 307) ∧ (s.cpu k).l "l" = y ∧
      s.g "gate" y = 0) ∨
    (((s.cpu k).pc = 275 ∨ (s.cpu k).pc = 465 ∨ (s.cpu k).pc = 543 ∨ (s.cpu k).pc = 545) ∧
      (s.cpu k).l "l" = y) := by
  have hN := pc_lt_598 hr k
  by_cases h5 : (s.cpu k).pc = 5
  · left; step_simp h5 prog_eq
  by_cases hc : (s.cpu k).pc = 22 ∨ (s.cpu k).pc = 48 ∨ (s.cpu k).pc = 307
  · by_cases e : (s.cpu k).l "l" = y
    · by_cases h0 : s.g "gate" y = 0
      · exact Or.inr (Or.inl ⟨hc, e, h0⟩)
      · left
        rcases hc with hp | hp | hp <;> step_simp hp prog_eq <;> simp [e, h0]
    · left
      rcases hc with hp | hp | hp <;> step_simp hp prog_eq <;>
        (by_cases h0 : s.g "gate" ((s.cpu k).l "l") = 0 <;> simp [Store.set_def, h0, Ne.symm e])
  by_cases hw : (s.cpu k).pc = 275 ∨ (s.cpu k).pc = 465 ∨ (s.cpu k).pc = 543 ∨ (s.cpu k).pc = 545
  · by_cases e : (s.cpu k).l "l" = y
    · exact Or.inr (Or.inr ⟨hw, e⟩)
    · left
      rcases hw with hp | hp | hp | hp <;> step_simp hp prog_eq <;>
        simp [Store.set_def, Ne.symm e]
  · left
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblGate hN (by simp [h5]; omega)
    rw [← progL.2] at hi
    simp only [Bool.and_eq_true] at ho
    rw [step_execOK hi ho.1]
    exact congrFun (exec_keepsW ho.2 _ _ _) y

/-! ## Entering a pin, and the fast free -/

set_option maxRecDepth 100000 in
private theorem tblPinS : allPcs progL.1 598
    (fun p => p == 5 || p == 102 || p == 104 || p == 112 || p == 321 || p == 323 || p == 331)
    (fun p ins => execOK ins && (ins.nextPcs p).all fun q => pinStay p q ins.def?) = true := by
  decide +kernel

/-- A CPU pinned after its step was pinned before it with the same
lock and thread read, or the step is the read of the gate (102, 321)
or of the record where the gate was none (104, 323). -/
theorem pin_step (hr : Reach prog (init n) s) (d : Fin n) (v : Nat)
    (hq : pinP ((step prog s d v).cpu d).pc) :
    (pinP (s.cpu d).pc ∧ ((step prog s d v).cpu d).l "x" = (s.cpu d).l "x" ∧
      ((step prog s d v).cpu d).l "o" = (s.cpu d).l "o") ∨
    (((s.cpu d).pc = 102 ∨ (s.cpu d).pc = 321) ∧
      ((step prog s d v).cpu d).l "x" = (s.cpu d).l "x" ∧
      ((step prog s d v).cpu d).l "o" = s.g "gate" ((s.cpu d).l "x")) ∨
    (((s.cpu d).pc = 104 ∨ (s.cpu d).pc = 323) ∧
      ((step prog s d v).cpu d).l "x" = (s.cpu d).l "x" ∧
      ((step prog s d v).cpu d).l "o" = s.g "inh" ((s.cpu d).l "x")) := by
  have hN := pc_lt_598 hr d
  by_cases h5 : (s.cpu d).pc = 5
  · exfalso; revert hq; step_simp h5 prog_eq; simp [pinP]
  by_cases hdead : (s.cpu d).pc = 112 ∨ (s.cpu d).pc = 331
  · exact (((inv_reach hr).cpu d).dead (by omega)).elim
  by_cases hg : (s.cpu d).pc = 102 ∨ (s.cpu d).pc = 321
  · refine Or.inr (Or.inl ⟨hg, ?_, ?_⟩) <;>
      (rcases hg with hp | hp <;> step_simp hp prog_eq <;> simp)
  by_cases hi' : (s.cpu d).pc = 104 ∨ (s.cpu d).pc = 323
  · refine Or.inr (Or.inr ⟨hi', ?_, ?_⟩) <;>
      (rcases hi' with hp | hp <;> step_simp hp prog_eq <;> simp)
  · left
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblPinS hN (by simp [h5]; omega)
    rw [← progL.2] at hi
    simp only [Bool.and_eq_true, List.all_eq_true] at ho
    have hcpu : (step prog s d v).cpu d = (execInstr s.g (s.cpu d) v ins).2 := by
      rw [step_execOK hi ho.1]; simp only [upd_same]
    rw [hcpu] at hq ⊢
    exact pin_sound (exec_frame s.g (s.cpu d) v ins)
      (ho.2 _ (Wait.exec_pc_mem s.g (s.cpu d) v ins)) hq

/-- Bound for the fast free of its gate: at the free (275), or at
the test before it having read the flag clear. -/
def fastB (c : Cpu) : Prop := c.pc = 275 ∨ (c.pc = 274 ∧ c.l "w" = 0)

set_option maxRecDepth 100000 in
private theorem tblFast : allPcs progL.1 598 (fun p => p == 5 || p == 273 || p == 274)
    (fun p ins => execOK ins && (ins.nextPcs p).all fun q => q != 274 && q != 275) = true := by
  decide +kernel

/-- A release bound for the fast free after its step was so before
it, or the step is its first look and read the flag clear. -/
theorem fast_step (hr : Reach prog (init n) s) (c : Fin n) (v : Nat)
    (hq : fastB ((step prog s c v).cpu c)) :
    ((fastB (s.cpu c) ∨ ((s.cpu c).pc = 273 ∧ s.g "waiters" ((s.cpu c).l "l") = 0)) ∧
      ((step prog s c v).cpu c).l "l" = (s.cpu c).l "l") := by
  have hN := pc_lt_598 hr c
  by_cases h5 : (s.cpu c).pc = 5
  · exfalso; revert hq; step_simp h5 prog_eq; simp [fastB]
  by_cases h273 : (s.cpu c).pc = 273
  · revert hq; step_simp h273 prog_eq; simp [fastB, h273]
  by_cases h274 : (s.cpu c).pc = 274
  · revert hq; step_simp h274 prog_eq
    by_cases hw : (s.cpu c).l "w" = 0 <;> simp [fastB, h274, hw]
  · exfalso
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblFast hN (by simp [h5, h273, h274])
    rw [← progL.2] at hi
    simp only [Bool.and_eq_true, List.all_eq_true] at ho
    have hcpu : (step prog s c v).cpu c = (execInstr s.g (s.cpu c) v ins).2 := by
      rw [step_execOK hi ho.1]; simp only [upd_same]
    have hq2 := ho.2 _ (Wait.exec_pc_mem s.g (s.cpu c) v ins)
    rw [← hcpu] at hq2
    simp at hq2
    unfold fastB at hq; omega

/-! ## The invariant of the walk that waives -/

theorem fast_gate (hr : Reach prog (init n) s) (c : Fin n) (h : fastB (s.cpu c)) :
    s.g "gate" ((s.cpu c).l "l") = c.val + 1 := by
  have := (((ginv_reach hr).cpu c).gateR (by unfold fastB at h; omega)).1
  rwa [(inv_reach hr).ids c] at this

/-- A release on the pop's side, or at a free or hand of its gate
under the chain, has the gate. -/
theorem rel_gate (hr : Reach prog (init n) s) (k : Fin n)
    (h : (s.cpu k).pc = 465 ∨ (468 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 543) ∨ (s.cpu k).pc = 545) :
    s.g "gate" ((s.cpu k).l "l") = k.val + 1 := by
  have hG := (ginv_reach hr).cpu k
  have := (hG.gateS (by omega) (hG.hgK (by omega))).1
  rwa [(inv_reach hr).ids k] at this

/-- While a walk is pinned at a lock, no other CPU writes that
lock's record: every write of a record is under its lock's chain. -/
theorem inh_other (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {d k : Fin n} (hdk : k ≠ d)
    (hp : pinP (s.cpu d).pc) (v : Nat) :
    (step prog s k v).g "inh" ((s.cpu d).l "x") = s.g "inh" ((s.cpu d).l "x") := by
  have hI := inv_reach hr
  have hK := claim_reach hn hr
  have hF := finv_reach hn hr
  have hd := pin_holds hI hK hp
  rcases inh_step hn hr k v ((s.cpu d).l "x") with e | ⟨hpc, hts, -⟩ | ⟨hpc, hts, -⟩
  · exact e
  · exfalso
    have hk := ts_holds hI hK hF (c := k) (by omega)
    rw [hts] at hk
    exact hdk (chain_exclusive hr k d _ hk hd)
  · exfalso
    have hk := ts_holds hI hK hF (c := k) (by omega)
    rw [hts] at hk
    exact hdk (chain_exclusive hr k d _ hk hd)

/-- While a walk is pinned at a lock whose gate is a thread's, no
other CPU's step changes that gate, but the fast free. -/
theorem gate_pinned (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {d k : Fin n}
    (hp : pinP (s.cpu d).pc) (h0 : s.g "gate" ((s.cpu d).l "x") ≠ 0) (v : Nat)
    (hnf : ¬ ((s.cpu k).pc = 275 ∧ (s.cpu k).l "l" = (s.cpu d).l "x")) (hdk : k ≠ d) :
    (step prog s k v).g "gate" ((s.cpu d).l "x") = s.g "gate" ((s.cpu d).l "x") := by
  have hI := inv_reach hr
  have hK := claim_reach hn hr
  have hd := pin_holds hI hK hp
  rcases gate_write hr k v ((s.cpu d).l "x") with e | ⟨-, -, hz⟩ | ⟨hpc, hl⟩
  · exact e
  · exact absurd hz h0
  · exfalso
    have h275 : (s.cpu k).pc ≠ 275 := fun h => hnf ⟨h, hl⟩
    have hk := relHolds hI (c := k) (by unfold relP; omega)
    rw [hl] at hk
    exact hdk (chain_exclusive hr k d _ hk hd)

/-- **What the proof of C1 needs of a release bound for the fast
free of its gate and of a walk pinned at a lock.** -/
structure WInv (s : Sys n) : Prop where
  /-- The record of a lock whose release is bound for the fast free
  lends to nobody or to that release: it read the flag clear. -/
  r1 : ∀ c : Fin n, fastB (s.cpu c) →
    s.g "inh" ((s.cpu c).l "l") = 0 ∨ s.g "inh" ((s.cpu c).l "l") = c.val + 1
  /-- A walk pinned at that lock read that release as the gate's
  thread. -/
  rp : ∀ c d : Fin n, fastB (s.cpu c) → pinP (s.cpu d).pc →
    (s.cpu d).l "x" = (s.cpu c).l "l" → (s.cpu d).l "o" ≠ 0 → (s.cpu d).l "o" = c.val + 1
  /-- Where a walk is pinned at a lock whose record names another
  than the thread it read, the gate is still that thread's. -/
  pg : ∀ d : Fin n, pinP (s.cpu d).pc → (s.cpu d).l "o" ≠ 0 →
    s.g "inh" ((s.cpu d).l "x") ≠ 0 → s.g "inh" ((s.cpu d).l "x") ≠ (s.cpu d).l "o" →
    s.g "gate" ((s.cpu d).l "x") = (s.cpu d).l "o"

private theorem walk_writes (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (k : Fin n)
    (hpc : (s.cpu k).pc = 136 ∨ (s.cpu k).pc = 165 ∨ (s.cpu k).pc = 355 ∨ (s.cpu k).pc = 384) :
    pinP (s.cpu k).pc ∧ (s.cpu k).l "ts" = (s.cpu k).l "x" ∧ (s.cpu k).l "t" = (s.cpu k).l "o" ∧
      (s.cpu k).l "o" ≠ 0 :=
  ⟨by unfold pinP; omega, ((finv_reach hn hr).cpu k).tsX (by omega),
    ((cinv_reach hn hr).cpu k).tO (by omega), ((lcov_reach hn hr).cpu k).oPos (by omega)⟩

theorem winv_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (hW : WInv s) (k : Fin n)
    (v : Nat) : WInv (step prog s k v) := by
  have hI := inv_reach hr
  have hK := claim_reach hn hr
  have hF := finv_reach hn hr
  refine ⟨fun c hf => ?_, fun c d hf hp hx ho => ?_, fun d hp ho h0 hne => ?_⟩
  · -- r1
    by_cases hck : c = k
    · subst hck
      obtain ⟨hpre, hl⟩ := fast_step hr c v hf
      rw [hl]
      have hsame : (step prog s c v).g "inh" ((s.cpu c).l "l") = s.g "inh" ((s.cpu c).l "l") := by
        rcases inh_step hn hr c v ((s.cpu c).l "l") with e | ⟨hpc, -⟩ | ⟨hpc, -⟩
        · exact e
        · exfalso; unfold fastB at hpre; omega
        · exfalso; unfold fastB at hpre; omega
      rw [hsame]
      rcases hpre with hfb | ⟨-, hw0⟩
      · exact hW.r1 c hfb
      · left
        apply Classical.byContradiction
        intro h
        have := hF.lf _ h; omega
    · rw [step_other k c v hck] at hf ⊢
      rcases inh_step hn hr k v ((s.cpu c).l "l") with e | ⟨-, -, hz⟩ | ⟨hpc, hts, hv⟩
      · rw [e]; exact hW.r1 c hf
      · exact Or.inl hz
      · by_cases h529 : (s.cpu k).pc = 529
        · exfalso
          have h1 := rel_gate hr k (by omega)
          rw [← (hF.cpu k).tsRel (by omega), hts, fast_gate hr c hf] at h1
          exact hck (Fin.ext (by omega))
        · obtain ⟨hpin, hts', hto, ho⟩ := walk_writes hn hr k (by omega)
          right
          rw [hv, hto]
          exact hW.rp c k hf hpin (by rw [← hts', hts]) ho
  · -- rp
    have hcd : c ≠ d := fun e => by subst e; unfold fastB at hf; unfold pinP at hp; omega
    by_cases hkc : c = k
    · subst hkc
      rw [step_other c d v (fun e => hcd e.symm)] at hp hx ho ⊢
      obtain ⟨hpre, hl⟩ := fast_step hr c v hf
      rw [hl] at hx
      rcases hpre with hfb | ⟨-, hw0⟩
      · exact hW.rp c d hfb hp hx ho
      · exfalso
        have := pin_flag hI hK hF d hp
        rw [hx] at this; omega
    · rw [step_other k c v hkc] at hf hx
      by_cases hkd : d = k
      · subst hkd
        rcases pin_step hr d v hp with ⟨hp0, ex, eo⟩ | ⟨-, ex, eo⟩ | ⟨-, ex, eo⟩
        · rw [eo] at ho ⊢; rw [ex] at hx
          exact hW.rp c d hf hp0 hx ho
        · rw [eo, ← ex, hx]; exact fast_gate hr c hf
        · rw [eo, ← ex, hx] at ho ⊢
          rcases hW.r1 c hf with h | h
          · exact absurd h ho
          · exact h
      · rw [step_other k d v hkd] at hp hx ho ⊢
        exact hW.rp c d hf hp hx ho
  · -- pg
    by_cases hkd : d = k
    · subst hkd
      have hgs : ∀ y, ¬ ((s.cpu d).pc = 22 ∨ (s.cpu d).pc = 48 ∨ (s.cpu d).pc = 307 ∨
          (s.cpu d).pc = 275 ∨ (s.cpu d).pc = 465 ∨ (s.cpu d).pc = 543 ∨ (s.cpu d).pc = 545) →
          (step prog s d v).g "gate" y = s.g "gate" y := fun y hno => by
        rcases gate_write hr d v y with e | ⟨hpc, -⟩ | ⟨hpc, -⟩
        · exact e
        · exfalso; omega
        · exfalso; omega
      rcases pin_step hr d v hp with ⟨hp0, ex, eo⟩ | ⟨hpc, ex, eo⟩ | ⟨hpc, ex, eo⟩
      · rw [ex] at h0 hne ⊢
        rw [eo] at ho hne ⊢
        rw [hgs _ (by unfold pinP at hp0; omega)]
        rcases inh_step hn hr d v ((s.cpu d).l "x") with e | ⟨-, -, hz⟩ | ⟨hpc, -, hv⟩
        · rw [e] at h0 hne; exact hW.pg d hp0 ho h0 hne
        · exact absurd hz h0
        · exfalso
          have h529 : (s.cpu d).pc ≠ 529 := by unfold pinP at hp0; omega
          obtain ⟨-, -, hto, -⟩ := walk_writes hn hr d (by omega)
          exact hne (by rw [hv, hto])
      · rw [ex, eo, hgs _ (by omega)]
      · exfalso
        rw [ex, eo] at hne
        rcases inh_step hn hr d v ((s.cpu d).l "x") with e | ⟨hpc', -⟩ | ⟨hpc', -⟩
        · exact hne e
        · omega
        · omega
    · rw [step_other k d v hkd] at hp ho h0 hne ⊢
      rw [inh_other hn hr (fun e => hkd e.symm) hp v] at h0 hne
      have hg := hW.pg d hp ho h0 hne
      rw [gate_pinned hn hr hp (by rw [hg]; exact ho) v ?_ (fun e => hkd e.symm)]
      · exact hg
      · rintro ⟨h275, hl⟩
        have hfk : fastB (s.cpu k) := Or.inl h275
        have h1 := fast_gate hr k hfk
        rw [hl, hg] at h1
        rcases hW.r1 k hfk with h | h
        · rw [hl] at h; exact h0 h
        · rw [hl] at h; exact hne (by rw [h, h1])

theorem winv_reach (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) : WInv s := by
  induction hr with
  | refl =>
    refine ⟨fun c hf => ?_, fun c d hf => ?_, fun d hp => ?_⟩
    · simp [fastB, init] at hf
    · simp [fastB, init] at hf
    · simp [pinP, init] at hp
  | next k v hr ih => exact winv_step hn hr ih k v

/-! ## The walk refused, and its waive -/

/-- A walk's lend_inherit was refused at the lock it stands at and
its lend_waive has not yet cleared the record: from the refusal
(130; 349 in the losing release's walk) to the clear (152; 371). -/
def rfW (c : Cpu) : Prop :=
  c.pc = 130 ∨ ((c.pc = 131 ∨ c.pc = 146) ∧ c.l "ok" = 0) ∨ (147 ≤ c.pc ∧ c.pc ≤ 152) ∨
  c.pc = 349 ∨ ((c.pc = 350 ∨ c.pc = 365) ∧ c.l "ok" = 0) ∨ (366 ≤ c.pc ∧ c.pc ≤ 371)

/-- The record cleared and the waive not yet through its call. -/
def wvW (c : Cpu) : Prop := (153 ≤ c.pc ∧ c.pc ≤ 155) ∨ (372 ≤ c.pc ∧ c.pc ≤ 374)

theorem rfW_pin {c : Cpu} (h : rfW c) : pinP c.pc := by unfold rfW at h; unfold pinP; omega
theorem wvW_pin {c : Cpu} (h : wvW c) : pinP c.pc := by unfold wvW at h; unfold pinP; omega

def rfB (q : Nat) : Bool :=
  q == 130 || q == 131 || q == 146 || rg 147 152 q || q == 349 || q == 350 || q == 365 ||
    rg 366 371 q

set_option maxRecDepth 100000 in
private theorem tblRf : allPcs progL.1 598
    (fun p => p == 5 || p == 129 || p == 130 || p == 131 || p == 145 || p == 146 || p == 348 ||
      p == 349 || p == 350 || p == 364 || p == 365)
    (fun p ins => execOK ins && (ins.nextPcs p).all fun q =>
      !rfB q || ((rg 147 151 p || rg 366 370 p) && ins.def? != some "x" &&
        ins.def? != some "o")) = true := by
  decide +kernel

/-- A walk in the refusal's window after its step was in it before,
short of the clear, with the same lock and thread read; or the step
is the test that refused it. -/
theorem rf_own (hr : Reach prog (init n) s) (d : Fin n) (v : Nat)
    (h : rfW ((step prog s d v).cpu d)) :
    ((step prog s d v).cpu d).l "x" = (s.cpu d).l "x" ∧
    ((step prog s d v).cpu d).l "o" = (s.cpu d).l "o" ∧
    ((rfW (s.cpu d) ∧ (s.cpu d).pc ≠ 152 ∧ (s.cpu d).pc ≠ 371) ∨
      (((s.cpu d).pc = 129 ∨ (s.cpu d).pc = 348) ∧ (s.cpu d).l "i" ≠ 0 ∧
        (s.cpu d).l "i" ≠ (s.cpu d).l "t")) := by
  have hN := pc_lt_598 hr d
  by_cases h5 : (s.cpu d).pc = 5
  · exfalso; revert h; step_simp h5 prog_eq; simp [rfW]
  by_cases hsp : (s.cpu d).pc = 129 ∨ (s.cpu d).pc = 130 ∨ (s.cpu d).pc = 131 ∨
      (s.cpu d).pc = 145 ∨ (s.cpu d).pc = 146 ∨ (s.cpu d).pc = 348 ∨ (s.cpu d).pc = 349 ∨
      (s.cpu d).pc = 350 ∨ (s.cpu d).pc = 364 ∨ (s.cpu d).pc = 365
  · rcases hsp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · -- 129
      revert h; step_simp hp prog_eq
      by_cases h1 : (s.cpu d).l "i" = 0 <;> by_cases h2 : (s.cpu d).l "i" = (s.cpu d).l "t" <;>
        simp [rfW, hp, h1, h2]
    · revert h; step_simp hp prog_eq; simp [rfW, hp]
    · revert h; step_simp hp prog_eq; simp [rfW, hp]
    · revert h; step_simp hp prog_eq; simp [rfW, hp]
    · revert h; step_simp hp prog_eq
      by_cases h1 : (s.cpu d).l "ok" = 0 <;> simp [rfW, hp, h1]
    · revert h; step_simp hp prog_eq
      by_cases h1 : (s.cpu d).l "i" = 0 <;> by_cases h2 : (s.cpu d).l "i" = (s.cpu d).l "t" <;>
        simp [rfW, hp, h1, h2]
    · revert h; step_simp hp prog_eq; simp [rfW, hp]
    · revert h; step_simp hp prog_eq; simp [rfW, hp]
    · revert h; step_simp hp prog_eq; simp [rfW, hp]
    · revert h; step_simp hp prog_eq
      by_cases h1 : (s.cpu d).l "ok" = 0 <;> simp [rfW, hp, h1]
  · obtain ⟨ins, hi, ho⟩ := allPcs_get tblRf hN (by simp [h5]; omega)
    rw [← progL.2] at hi
    simp only [Bool.and_eq_true, List.all_eq_true] at ho
    have hcpu : (step prog s d v).cpu d = (execInstr s.g (s.cpu d) v ins).2 := by
      rw [step_execOK hi ho.1]; simp only [upd_same]
    have hq := ho.2 _ (Wait.exec_pc_mem s.g (s.cpu d) v ins)
    rw [← hcpu] at hq
    have hb : rfB ((step prog s d v).cpu d).pc = true := by
      unfold rfW at h; simp [rfB, rg]; omega
    simp only [hb, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq,
      Bool.or_eq_true, rg_iff] at hq
    obtain ⟨⟨hpp, hx⟩, hoo⟩ := hq
    have hl := exec_frame s.g (s.cpu d) v ins
    rw [hcpu]
    exact ⟨hl _ hx, hl _ hoo, Or.inl ⟨by unfold rfW; omega, by omega, by omega⟩⟩

set_option maxRecDepth 100000 in
private theorem tblWv : allPcs progL.1 598 (fun p => p == 5 || p == 152 || p == 371)
    (fun p ins => execOK ins && (ins.nextPcs p).all fun q =>
      q != 153 && q != 372 &&
      (!(rg 153 155 q || rg 372 374 q) || ((rg 153 155 p || rg 372 374 p) &&
        ins.def? != some "x" && ins.def? != some "o"))) = true := by
  decide +kernel

/-- A walk in the waive's window after its step was in it before,
with the same lock and thread read and not at the waive itself; or
the step is the clear of the record. -/
theorem wv_own (hr : Reach prog (init n) s) (d : Fin n) (v : Nat)
    (h : wvW ((step prog s d v).cpu d)) :
    ((step prog s d v).cpu d).l "x" = (s.cpu d).l "x" ∧
    ((step prog s d v).cpu d).l "o" = (s.cpu d).l "o" ∧
    ((wvW (s.cpu d) ∧ ((step prog s d v).cpu d).pc ≠ 153 ∧ ((step prog s d v).cpu d).pc ≠ 372) ∨
      (((s.cpu d).pc = 152 ∨ (s.cpu d).pc = 371) ∧
        ((step prog s d v).cpu d).l "i" = (s.cpu d).l "i")) := by
  have hN := pc_lt_598 hr d
  by_cases h5 : (s.cpu d).pc = 5
  · exfalso; revert h; step_simp h5 prog_eq; simp [wvW]
  by_cases hsp : (s.cpu d).pc = 152 ∨ (s.cpu d).pc = 371
  · rcases hsp with hp | hp <;> step_simp hp prog_eq <;> simp [hp]
  · obtain ⟨ins, hi, ho⟩ := allPcs_get tblWv hN (by simp [h5]; omega)
    rw [← progL.2] at hi
    simp only [Bool.and_eq_true, List.all_eq_true] at ho
    have hcpu : (step prog s d v).cpu d = (execInstr s.g (s.cpu d) v ins).2 := by
      rw [step_execOK hi ho.1]; simp only [upd_same]
    have hq := ho.2 _ (Wait.exec_pc_mem s.g (s.cpu d) v ins)
    rw [← hcpu] at hq
    have hb : (rg 153 155 ((step prog s d v).cpu d).pc ||
        rg 372 374 ((step prog s d v).cpu d).pc) = true := by
      unfold wvW at h; simp [rg]; omega
    simp only [hb, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq,
      Bool.or_eq_true, rg_iff] at hq
    obtain ⟨⟨h153, h372⟩, ⟨hpp, hx⟩, hoo⟩ := hq
    have hl := exec_frame s.g (s.cpu d) v ins
    rw [hcpu] at h153 h372 ⊢
    exact ⟨hl _ hx, hl _ hoo, Or.inl ⟨by unfold wvW; omega, h153, h372⟩⟩

/-- **Of the walk refused and waiving.** -/
structure XInv (s : Sys n) : Prop where
  /-- Refused: the record names a thread, and not the one the walk
  read. -/
  rf : ∀ d : Fin n, rfW (s.cpu d) →
    s.g "inh" ((s.cpu d).l "x") ≠ 0 ∧ s.g "inh" ((s.cpu d).l "x") ≠ (s.cpu d).l "o"
  /-- Past the clear the gate is still the thread's the walk read. -/
  wv : ∀ d : Fin n, wvW (s.cpu d) → s.g "gate" ((s.cpu d).l "x") = (s.cpu d).l "o"
  /-- And no release of that lock is bound for the fast free. -/
  nf : ∀ d c : Fin n, wvW (s.cpu d) → fastB (s.cpu c) → (s.cpu c).l "l" ≠ (s.cpu d).l "x"
  /-- The thread waived is not the thread the walk read. -/
  io : ∀ d : Fin n, ((s.cpu d).pc = 153 ∨ (s.cpu d).pc = 372) → (s.cpu d).l "i" ≠ (s.cpu d).l "o"

theorem xinv_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (hX : XInv s) (k : Fin n)
    (v : Nat) : XInv (step prog s k v) := by
  have hI := inv_reach hr
  have hK := claim_reach hn hr
  have hF := finv_reach hn hr
  have hW := winv_reach hn hr
  have hV := lcov_reach hn hr
  have hC := cinv_reach hn hr
  have hopos : ∀ d : Fin n, pinP (s.cpu d).pc →
      ((113 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 177) ∨ (332 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 396)) →
      (s.cpu d).l "o" ≠ 0 :=
    fun d _ h => (hV.cpu d).oPos (by omega)
  have hgown : ∀ (d : Fin n) (y : Nat), pinP (s.cpu d).pc →
      (step prog s d v).g "gate" y = s.g "gate" y := fun d y hp => by
    rcases gate_write hr d v y with e | ⟨hpc, -⟩ | ⟨hpc, -⟩
    · exact e
    · exfalso; unfold pinP at hp; omega
    · exfalso; unfold pinP at hp; omega
  -- at the clear (152, 371): refused, and what its record read
  have h152 : ∀ d : Fin n, ((s.cpu d).pc = 152 ∨ (s.cpu d).pc = 371) →
      rfW (s.cpu d) ∧ (s.cpu d).l "i" = s.g "inh" ((s.cpu d).l "x") := fun d hp =>
    ⟨by unfold rfW; omega, by
      rw [(hV.cpu d).iRd (by omega), (hF.cpu d).tsX (by omega)]⟩
  refine ⟨fun d h => ?_, fun d h => ?_, fun d c h hf => ?_, fun d h => ?_⟩
  · -- rf
    by_cases hkd : d = k
    · subst hkd
      obtain ⟨ex, eo, hcase⟩ := rf_own hr d v h
      rw [ex, eo]
      have hsame : (step prog s d v).g "inh" ((s.cpu d).l "x") = s.g "inh" ((s.cpu d).l "x") := by
        rcases inh_step hn hr d v ((s.cpu d).l "x") with e | ⟨hpc, -⟩ | ⟨hpc, -⟩
        · exact e
        · exfalso
          rcases hcase with ⟨hw, h1, h2⟩ | ⟨hpc', -⟩
          · unfold rfW at hw; omega
          · omega
        · exfalso
          rcases hcase with ⟨hw, h1, h2⟩ | ⟨hpc', -⟩
          · unfold rfW at hw; omega
          · omega
      rw [hsame]
      rcases hcase with ⟨hw, -, -⟩ | ⟨hpc, hi0, hit⟩
      · exact hX.rf d hw
      · have e1 : (s.cpu d).l "i" = s.g "inh" ((s.cpu d).l "x") := by
          rw [(hV.cpu d).iRd (by omega), (hF.cpu d).tsX (by omega)]
        have e2 := (hC.cpu d).tO (by omega)
        rw [← e1, ← e2]; exact ⟨hi0, hit⟩
    · rw [step_other k d v hkd] at h ⊢
      rw [inh_other hn hr (fun e => hkd e.symm) (rfW_pin h) v]
      exact hX.rf d h
  · -- wv
    by_cases hkd : d = k
    · subst hkd
      obtain ⟨ex, eo, hcase⟩ := wv_own hr d v h
      rw [ex, eo]
      rcases hcase with ⟨hw, -, -⟩ | ⟨hpc, -⟩
      · rw [hgown d _ (wvW_pin hw)]; exact hX.wv d hw
      · obtain ⟨hrf, -⟩ := h152 d hpc
        obtain ⟨a1, a2⟩ := hX.rf d hrf
        have hp := rfW_pin hrf
        rw [hgown d _ hp]
        exact hW.pg d hp (hopos d hp (by omega)) a1 a2
    · rw [step_other k d v hkd] at h ⊢
      have hp := wvW_pin h
      have hg := hX.wv d h
      have ho := hopos d hp (by unfold wvW at h; omega)
      rw [gate_pinned hn hr hp (by rw [hg]; exact ho) v
        (fun ⟨h275, hl⟩ => hX.nf d k h (Or.inl h275) hl) (fun e => hkd e.symm)]
      exact hg
  · -- nf
    have hcd : c ≠ d := fun e => by subst e; unfold fastB at hf; unfold wvW at h; omega
    by_cases hkc : c = k
    · subst hkc
      rw [step_other c d v (fun e => hcd e.symm)] at h ⊢
      obtain ⟨hpre, hl⟩ := fast_step hr c v hf
      rw [hl]
      rcases hpre with hfb | ⟨-, hw0⟩
      · exact hX.nf d c h hfb
      · intro e
        have := pin_flag hI hK hF d (wvW_pin h)
        rw [← e] at this; omega
    · rw [step_other k c v hkc] at hf ⊢
      by_cases hkd : d = k
      · subst hkd
        obtain ⟨ex, -, hcase⟩ := wv_own hr d v h
        rw [ex]
        rcases hcase with ⟨hw, -, -⟩ | ⟨hpc, -⟩
        · exact hX.nf d c hw hf
        · intro e
          obtain ⟨hrf, -⟩ := h152 d hpc
          obtain ⟨a1, a2⟩ := hX.rf d hrf
          have hp := rfW_pin hrf
          have ho := hopos d hp (by omega)
          have hoc := hW.rp c d hf hp e.symm ho
          rcases hW.r1 c hf with h1 | h1
          · rw [e] at h1; exact a1 h1
          · rw [e] at h1; exact a2 (by rw [h1, hoc])
      · rw [step_other k d v hkd] at h ⊢
        exact hX.nf d c h hf
  · -- io
    by_cases hkd : d = k
    · subst hkd
      have hw' : wvW ((step prog s d v).cpu d) := by unfold wvW; omega
      obtain ⟨-, eo, hcase⟩ := wv_own hr d v hw'
      rcases hcase with ⟨-, h1, h2⟩ | ⟨hpc, ei⟩
      · exfalso; omega
      · rw [eo, ei]
        obtain ⟨hrf, e1⟩ := h152 d hpc
        rw [e1]; exact (hX.rf d hrf).2
    · rw [step_other k d v hkd] at h ⊢
      exact hX.io d h

theorem xinv_reach (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) : XInv s := by
  induction hr with
  | refl =>
    refine ⟨fun d h => ?_, fun d h => ?_, fun d c h => ?_, fun d h => ?_⟩
    · simp [rfW, init] at h
    · simp [wvW, init] at h
    · simp [wvW, init] at h
    · simp [init] at h
  | next k v hr ih => exact xinv_step hn hr ih k v

/-! ## C1 -/

set_option maxRecDepth 100000 in
private theorem phiA_unl2 : ∀ q, q < 598 → 478 ≤ q → q ≤ 484 →
    (phiA q = 64 ∨ phiA q = 65 ∨ (66 ≤ phiA q ∧ phiA q ≤ 70)) := by decide +kernel

/-- A thread a release has unlinked still names the lock, up to the
exchange that clears its `on` word. -/
theorem pop_on (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (r : Fin n)
    (hp : 478 ≤ (s.cpu r).pc ∧ (s.cpu r).pc ≤ 484) :
    s.g "on" ((s.cpu r).l "t") = (s.cpu r).l "l" := by
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have h2 := phiA_unl2 _ (pc_lt_598 hr r) hp.1 hp.2
  rw [← (hR.cpu r).apc] at h2
  have h65 := (hC2 (aI r)).dead.2.1
  have hon := (hC2 (aI r)).onPop (by omega)
  have et : (s2.cpu (aI r)).l "t" = (s.cpu r).l "t" := by
    simpa [ρa] using (hR.cpu r).la "t" (by simp [tracked, trA, rg]; omega)
  have hc : (s.cpu r).pc = 478 ∨ (s.cpu r).pc = 479 ∨ (s.cpu r).pc = 480 ∨ (s.cpu r).pc = 481 ∨
      (s.cpu r).pc = 482 ∨ (s.cpu r).pc = 483 ∨ (s.cpu r).pc = 484 := by omega
  have el : (s2.cpu (aI r)).l "l" = (s.cpu r).l "l" :=
    l_of hR r (by rcases hc with e | e | e | e | e | e | e <;> rw [e] <;> decide)
  rwa [et, el, hR.mem.lw "on" (by decide)] at hon

theorem waive_pc {p : Nat} (h : prog[p]? = some waiveI) : p = 153 ∨ p = 372 := by
  have hlt : p < 598 := by
    have := (List.getElem?_eq_some_iff.1 h).1
    rwa [prog_length] at this
  have hm : p ∈ (List.range 598).filter (fun p => prog[p]? == some waiveI) :=
    List.mem_filter.2 ⟨List.mem_range.2 hlt, by rw [h]; exact beq_self_eq_true _⟩
  rw [waive_pcs] at hm
  simpa using hm

/-- A record names thread `w` at a lock whose gate is not its own. -/
def Exposed (s : Sys n) (w : Fin n) : Prop :=
  ∃ y, s.g "inh" y = w.val + 1 ∧ s.g "gate" y ≠ w.val + 1

/-- A waive of thread `w` is in flight. -/
def Pending (s : Sys n) (w : Fin n) : Prop :=
  ∃ d : Fin n, ((s.cpu d).pc = 153 ∨ (s.cpu d).pc = 372) ∧ (s.cpu d).l "i" = w.val + 1

/-- A walk pinned at a lock read thread `w` there, and the gate is
not `w`'s. -/
def Stale (s : Sys n) (w : Fin n) : Prop :=
  ∃ d : Fin n, pinP (s.cpu d).pc ∧ (s.cpu d).l "o" = w.val + 1 ∧
    s.g "gate" ((s.cpu d).l "x") ≠ w.val + 1

/-- No wake-side loan to thread `w` can come while it takes no step:
it is on no queue, and no release has it in hand. -/
def NoPop (s : Sys n) (w : Fin n) : Prop :=
  (s.g "on" (w.val + 1) = 0 ∨ (s.cpu w).pc ≤ 65) ∧
  ∀ r : Fin n, popP (s.cpu r).pc → pT (s.cpu r) ≠ w.val + 1

/-- No loan of thread `w` can be taken back by another while it
takes no step. -/
def Clean (s : Sys n) (w : Fin n) : Prop :=
  ¬ Exposed s w ∧ ¬ Pending s w ∧ ¬ Stale s w ∧ NoPop s w

theorem cand_w {w : Fin n} {b : Nat} (hc : Cand s (w.val + 1) b)
    (hg : s.g "gate" b ≠ w.val + 1) :
    (s.cpu w).l "l" = b ∧ (relWin (s.cpu w) ∨ tranWin s.g (s.cpu w)) := by
  rcases hc with h | ⟨k, hk, hl, hw⟩
  · exact absurd h hg
  · have : k = w := Fin.ext (by omega)
    subst this; exact ⟨hl, hw⟩

theorem win_nopop (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {w : Fin n}
    (hw : relWin (s.cpu w) ∨ tranWin s.g (s.cpu w)) :
    s.g "on" (w.val + 1) = 0 ∨ (s.cpu w).pc ≤ 65 := by
  by_cases h0 : s.g "on" (w.val + 1) = 0
  · exact Or.inl h0
  · right
    obtain ⟨⟨h57, h250⟩, -⟩ := asleep_above hn hr w h0
    rcases hw with h | h
    · unfold relWin at h; omega
    · unfold tranWin at h
      rw [(inv_reach hr).ids w] at h
      omega

/-- A gate that is a thread's stays its while it takes no step. -/
theorem gate_keep (hr : Reach prog (init n) s) {w k : Fin n} (hkw : k ≠ w) (v : Nat) {y : Nat}
    (hg : s.g "gate" y = w.val + 1) : (step prog s k v).g "gate" y = w.val + 1 := by
  rcases gate_write hr k v y with e | ⟨-, -, hz⟩ | ⟨hpc, hl⟩
  · rw [e]; exact hg
  · omega
  · exfalso
    have h1 : s.g "gate" ((s.cpu k).l "l") = k.val + 1 := by
      by_cases h275 : (s.cpu k).pc = 275
      · exact fast_gate hr k (Or.inl h275)
      · exact rel_gate hr k (by omega)
    rw [hl, hg] at h1
    exact hkw (Fin.ext (by omega))

/-- **Where a waive of `w` by another stands, `w` is exposed at the
lock of its own acquire or release, and only there.** -/
theorem waive_at (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {w k : Fin n}
    (hp : (s.cpu k).pc = 153 ∨ (s.cpu k).pc = 372) (hi : (s.cpu k).l "i" = w.val + 1) :
    (s.cpu w).l "l" = (s.cpu k).l "x" ∧ (relWin (s.cpu w) ∨ tranWin s.g (s.cpu w)) ∧
    s.g "inh" ((s.cpu k).l "x") = 0 ∧ (s.cpu k).l "o" ≠ w.val + 1 := by
  have hX := xinv_reach hn hr
  have hg := hX.wv k (by unfold wvW; omega)
  have hio := hX.io k hp
  rw [hi] at hio
  have hc := (cnt_reach hn hr).waiveC k hp
  rw [hi] at hc
  obtain ⟨h1, h2⟩ := cand_w hc (by rw [hg]; exact fun e => hio e.symm)
  have hnone := ((lcov_reach hn hr).cpu k).none (by omega)
  rw [((finv_reach hn hr).cpu k).tsX (by omega)] at hnone
  exact ⟨h1, h2, hnone, fun e => hio e.symm⟩

/-- A release with a thread in hand after its step had it before
it, or the step is the unlink (477). -/
theorem pop_own (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (k : Fin n) (v : Nat)
    (hq : popP ((step prog s k v).cpu k).pc) :
    (popP (s.cpu k).pc ∧ pT ((step prog s k v).cpu k) = pT (s.cpu k)) ∨
    ((s.cpu k).pc = 477 ∧ ((step prog s k v).cpu k).pc = 478 ∧
      ((step prog s k v).cpu k).l "t" = (s.cpu k).l "t") := by
  have hN := pc_lt_598 hr k
  by_cases h5 : (s.cpu k).pc = 5
  · exfalso; revert hq; step_simp h5 prog_eq; simp [popP]
  by_cases h476 : (s.cpu k).pc = 476
  · exfalso
    have h479 := never_479 hn (hr.next k v) k
    revert hq h479; step_simp h476 prog_eq
    by_cases hpv : (s.cpu k).l "pv" = 0 <;> simp [popP, hpv]
  by_cases h477 : (s.cpu k).pc = 477
  · right; refine ⟨h477, ?_, ?_⟩ <;> (step_simp h477 prog_eq; simp)
  by_cases h494 : (s.cpu k).pc = 494
  · left; refine ⟨by unfold popP; omega, ?_⟩
    step_simp h494 prog_eq; simp [pT, h494]
  by_cases h503 : (s.cpu k).pc = 503
  · left; refine ⟨by unfold popP; omega, ?_⟩
    step_simp h503 prog_eq; simp [pT, h503]
  · left
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblP hN (by simp [pPcs]; omega)
    rw [← progL.2] at hi
    simp only [pOK, Bool.and_eq_true, List.all_eq_true] at ho
    have hcpu : (step prog s k v).cpu k = (execInstr s.g (s.cpu k) v ins).2 := by
      rw [step_execOK hi ho.1.1]; simp only [upd_same]
    rw [hcpu] at hq ⊢
    obtain ⟨a1, a2, -⟩ := popKeep_sound (exec_frame s.g (s.cpu k) v ins)
      (ho.2 _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)) hq
    exact ⟨a1, a2⟩

/-- **A waive of `w` by another leaves no loan of `w` that can be
taken back.** -/
theorem waive_clean (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {w k : Fin n}
    (hkw : k ≠ w) (v : Nat) (hp : (s.cpu k).pc = 153 ∨ (s.cpu k).pc = 372)
    (hi : (s.cpu k).l "i" = w.val + 1) : Clean (step prog s k v) w := by
  have hI := inv_reach hr
  have hK := claim_reach hn hr
  obtain ⟨hl, hwin, hnone, hko⟩ := waive_at hn hr hp hi
  have hkpin : pinP (s.cpu k).pc := by unfold pinP; omega
  have hkh := pin_holds hI hK hkpin
  have hinh : ∀ y, (step prog s k v).g "inh" y = s.g "inh" y := fun y => by
    rcases inh_step hn hr k v y with e | ⟨hpc, -⟩ | ⟨hpc, -⟩
    · exact e
    · exfalso; omega
    · exfalso; omega
  have hgate : ∀ y, (step prog s k v).g "gate" y = s.g "gate" y := fun y => by
    rcases gate_write hr k v y with e | ⟨hpc, -⟩ | ⟨hpc, -⟩
    · exact e
    · exfalso; omega
    · exfalso; omega
  have hon : (step prog s k v).g "on" (w.val + 1) = s.g "on" (w.val + 1) :=
    on_step hr k v _ (fun h => by omega) (fun h => by omega)
  have hk' : ((step prog s k v).cpu k).pc ≠ 153 ∧ ((step prog s k v).cpu k).pc ≠ 372 ∧
      ¬ popP ((step prog s k v).cpu k).pc ∧
      ((step prog s k v).cpu k).l "o" = (s.cpu k).l "o" := by
    rcases hp with h | h <;> step_simp h prog_eq <;> simp [popP]
  have hsame : ∀ d : Fin n, pinP (s.cpu d).pc → (s.cpu w).l "l" = (s.cpu d).l "x" → d = k :=
    fun d hd e => by
      have h1 := pin_holds hI hK hd
      rw [← e, hl] at h1
      exact chain_exclusive hr d k _ h1 hkh
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨y, h1, h2⟩
    rw [hinh] at h1; rw [hgate] at h2
    have hc := lends_to_cand hn hr y (by rw [h1]; omega)
    rw [h1] at hc
    obtain ⟨e, -⟩ := cand_w hc h2
    rw [← e, hl, hnone] at h1; omega
  · rintro ⟨d, hd, hdi⟩
    by_cases hdk : d = k
    · subst hdk; omega
    · rw [step_other k d v hdk] at hd hdi
      obtain ⟨e, -, -, -⟩ := waive_at hn hr hd hdi
      exact hdk (hsame d (by unfold pinP; omega) e)
  · rintro ⟨d, hdp, hdo, hdg⟩
    by_cases hdk : d = k
    · subst hdk; rw [hk'.2.2.2] at hdo; exact hko hdo
    · rw [step_other k d v hdk] at hdp hdo hdg
      rw [hgate] at hdg
      have hc := owner_pinned hn hr d hdp (by rw [hdo]; omega)
      rw [hdo] at hc
      obtain ⟨e, -⟩ := cand_w hc hdg
      exact hdk (hsame d hdp e)
  · rw [hon, step_other k w v (fun e => hkw e.symm)]
    exact win_nopop hn hr hwin
  · intro r hrp hpt
    by_cases hrk : r = k
    · subst hrk; exact hk'.2.2.1 hrp
    · rw [step_other k r v hrk] at hrp hpt
      obtain ⟨j, ej, -, hjl, -⟩ := popped hn hr r hrp
      have hjw : j = w := Fin.ext (by omega)
      subst hjw
      have h1 := relHolds hI (c := r) (by unfold relP popP at *; omega)
      rw [← hjl, hl] at h1
      exact hrk (chain_exclusive hr r k _ h1 hkh)

/-- **No step of another makes a loan of `w` that can be taken
back, where there was none.** -/
theorem clean_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {w k : Fin n}
    (hkw : k ≠ w) (v : Nat) (hC : Clean s w) : Clean (step prog s k v) w := by
  obtain ⟨nE, nP, nS, np1, np2⟩ := hC
  have hI := inv_reach hr
  have hgk : ∀ {y : Nat}, s.g "gate" y = w.val + 1 →
      (step prog s k v).g "gate" y = w.val + 1 := fun hg => gate_keep hr hkw v hg
  have hgE : ∀ y, s.g "inh" y = w.val + 1 → s.g "gate" y = w.val + 1 := fun y h =>
    Classical.byContradiction fun hg => nE ⟨y, h, hg⟩
  have hgS : ∀ d : Fin n, pinP (s.cpu d).pc → (s.cpu d).l "o" = w.val + 1 →
      s.g "gate" ((s.cpu d).l "x") = w.val + 1 := fun d hp ho =>
    Classical.byContradiction fun hg => nS ⟨d, hp, ho, hg⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨y, h1, h2⟩
    rcases inh_step hn hr k v y with e | ⟨-, -, hz⟩ | ⟨hpc, hts, hv⟩
    · rw [e] at h1; exact h2 (hgk (hgE y h1))
    · omega
    · rw [hv] at h1
      by_cases h529 : (s.cpu k).pc = 529
      · have hpt : pT (s.cpu k) = (s.cpu k).l "t" := by simp [pT, h529]
        exact np2 k (by unfold popP; omega) (by rw [hpt]; exact h1)
      · obtain ⟨hpin, hts', hto, -⟩ := walk_writes hn hr k (by omega)
        have hg := hgS k hpin (by rw [← hto]; exact h1)
        rw [← hts', hts] at hg
        exact h2 (hgk hg)
  · rintro ⟨d, hd, hdi⟩
    by_cases hdk : d = k
    · subst hdk
      obtain ⟨-, -, hcase⟩ := wv_own hr d v (by unfold wvW; omega)
      rcases hcase with ⟨-, h1, h2⟩ | ⟨hpc, ei⟩
      · omega
      · rw [ei] at hdi
        have hF := finv_reach hn hr
        have hV := lcov_reach hn hr
        have e1 : (s.cpu d).l "i" = s.g "inh" ((s.cpu d).l "x") := by
          rw [(hV.cpu d).iRd (by omega), (hF.cpu d).tsX (by omega)]
        have hrf : rfW (s.cpu d) := by unfold rfW; omega
        obtain ⟨a1, a2⟩ := (xinv_reach hn hr).rf d hrf
        have hg := (winv_reach hn hr).pg d (rfW_pin hrf) ((hV.cpu d).oPos (by omega)) a1 a2
        rw [← e1, hdi] at a2
        exact nE ⟨_, by rw [← e1]; exact hdi, by rw [hg]; exact fun e => a2 e.symm⟩
    · rw [step_other k d v hdk] at hd hdi
      exact nP ⟨d, hd, hdi⟩
  · rintro ⟨d, hdp, hdo, hdg⟩
    by_cases hdk : d = k
    · subst hdk
      rcases pin_step hr d v hdp with ⟨hp0, ex, eo⟩ | ⟨-, ex, eo⟩ | ⟨-, ex, eo⟩
      · rw [ex] at hdg; rw [eo] at hdo
        exact hdg (hgk (hgS d hp0 hdo))
      · rw [ex] at hdg; rw [eo] at hdo
        exact hdg (hgk hdo)
      · rw [ex] at hdg; rw [eo] at hdo
        exact hdg (hgk (hgE _ hdo))
    · rw [step_other k d v hdk] at hdp hdo hdg
      exact hdg (hgk (hgS d hdp hdo))
  · rw [step_other k w v (fun e => hkw e.symm)]
    rcases np1 with h0 | h65
    · left
      have e := on_step hr k v (w.val + 1)
        (by
          rintro ⟨h56, hs⟩
          have := (hI.cpu k).selfId (by omega)
          rw [hI.ids k, hs] at this
          exact hkw (Fin.ext (by omega)))
        (by
          rintro ⟨h484, ht⟩
          have hpt : pT (s.cpu k) = (s.cpu k).l "t" := by simp [pT, h484]
          exact np2 k (by unfold popP; omega) (by rw [hpt]; exact ht))
      rw [e]; exact h0
    · exact Or.inr h65
  · intro r hrp hpt
    by_cases hrk : r = k
    · subst hrk
      rcases pop_own hn hr r v hrp with ⟨hp0, e⟩ | ⟨h477, h478, et⟩
      · rw [e] at hpt; exact np2 r hp0 hpt
      · have hr' := hr.next r v
        have hpt' : ((step prog s r v).cpu r).l "t" = w.val + 1 := by
          rw [← hpt]; simp [pT, h478]
        obtain ⟨j, ej, hjp, hjl, -⟩ := popped hn hr' r hrp
        have hjw : j = w := Fin.ext (by have := ej.trans hpt; omega)
        subst hjw
        rw [step_other r j v (fun e => hkw e.symm)] at hjp hjl
        have hon' := pop_on hn hr' r (by omega)
        rw [hpt', ← hjl] at hon'
        have h0 : s.g "on" (j.val + 1) = 0 := by
          rcases np1 with h | h
          · exact h
          · omega
        rw [on_step hr r v _ (fun ⟨h56, _⟩ => by omega) (fun ⟨h484, _⟩ => by omega), h0] at hon'
        have := ((hI.cpu j).lRange (by omega)).1
        omega
    · rw [step_other k r v hrk] at hrp hpt
      exact np2 r hrp hpt

theorem clean_none {w : Fin n} : ∀ {σ : Trace n} {s : Sys n} {c : Nat},
    n ≤ MAX_CPUS → Reach prog (init n) s → Clean s w → (∀ e ∈ σ, e.1 ≠ w) →
    Awaited prog (fun _ => True) (takesBack (w.val + 1)) s σ c → c = 0 := by
  intro σ s c hn hr hC hσ ha
  induction ha with
  | nil => rfl
  | @hit s k v σ c _ hA _ ih =>
    exfalso
    exact hC.2.1 ⟨k, waive_pc hA.1, hA.2⟩
  | @miss s k v σ c _ _ _ ih =>
    exact ih (hr.next k v) (clean_step hn hr (hσ (k, v) (by simp)) v hC)
      (fun e he => hσ e (by simp [he]))

/-- **C1. At most one loan is taken back from a thread by others
while it takes no step** (`BacksOnce` of
concurrency/gatelock2_ws.lean, word for word). -/
theorem backs_once (n : Nat) : BacksOnce n := by
  intro hn8 s hr w σ c hσ ha
  have hn : n ≤ MAX_CPUS := by unfold MAX_CPUS; unfold WS_MAX_CPUS at hn8; exact hn8
  induction ha with
  | nil => omega
  | @hit s k v σ c _ hA hrest ih =>
    have hkw : k ≠ w := hσ (k, v) (by simp)
    have hC := waive_clean hn hr hkw v (waive_pc hA.1) hA.2
    have := clean_none hn (hr.next k v) hC (fun e he => hσ e (by simp [he])) hrest
    omega
  | @miss s k v σ c _ _ _ ih =>
    exact ih (hr.next k v) (fun e he => hσ e (by simp [he]))

/-- info: 'Concurrency.GateLock2.backs_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms backs_once

end Concurrency.GateLock2
