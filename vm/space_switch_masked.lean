-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.space_switch_step
import model.Window

/-!
# vm/space_switch_masked.lean

The address-space switch's masked stretch and the eviction's handler,
each bounded alone (PLAN.md, v7c2; INVARIANTS.md, "Interrupt
latency"; concurrency/xcall2_masked.lean is the form). The unit is
the steps an agent takes at the stretch's pcs, the unmasking
instruction included (it runs masked), from the state just after the
masking one.

* The switch (vm/space_switch.lean, `switchOn`; pcs 28 to 36 after
  the `intr_off` of pc 27, and the initiator's own handler's copy,
  pcs 66 to 74 after pc 65): the read of ccb.space, the two joins,
  the record, the root load, the test, the leave and its jump, the
  `intr_on`. None waits and none goes back (model/Window.lean's
  `fwdChk`, by `decide`), so the CPU leaves the stretch within
  `SPACE_SWITCH_MAX = 9` of its own steps, on every schedule and
  whatever the other agents do (`switch_bounded`, `self_bounded`);
  a run of it alone from the first masked instruction to the unmask
  is at most eight steps (`switch_run`); under the discipline its
  stub is idle and it is allowed every step (`switch_moves`).
* XCALL_SPACE_LEAVE's handler in the stub (`leaveOn`; pcs 102 to 115
  of the interrupt level, masked by being there): the read of
  ccb.space, the compare, and the switch to the kernel space, whose
  own `intr_off` and `intr_on` are inside. Within `SPACE_LEAVE_MAX =
  14` of the stub's own steps (`leave_bounded`). This is the handler
  run's own body, which concurrency/xcall2_masked.lean counts as one
  step of a request's `H` and leaves outside.

What is read, not proved: that an x86 interrupt is the discipline
and `intr_disable` and `intr_set` bound the stretch as the `prim`s
do (arch/x86_64/INVARIANTS.md); that a model step is a bounded
number of instructions: a load, a store, a locked OR or AND, a
compare, MOV CR3. SC.
-/

set_option warningAsError true

namespace VM.Switch
open Model

/-- The switch's steps at its masked pcs: eight instructions and the
unmask. -/
def SPACE_SWITCH_MAX : Nat := 9

/-- The handler's steps in the stub. -/
def SPACE_LEAVE_MAX : Nat := 14

set_option maxRecDepth 8000 in
/-- Pcs 28 to 36 only go forward. -/
theorem switch_fwd : fwdChk prog 28 36 = true := by
  rw [prog_eq]; decide

set_option maxRecDepth 8000 in
/-- Pcs 66 to 74, the initiator's own handler's switch, likewise. -/
theorem self_fwd : fwdChk prog 66 74 = true := by
  rw [prog_eq]; decide

set_option maxRecDepth 8000 in
/-- Pcs 102 to 115, the handler in the stub, likewise. -/
theorem leave_fwd : fwdChk prog 102 115 = true := by
  rw [prog_eq]; decide

/-- **The switch's masked stretch ends within `SPACE_SWITCH_MAX` of
the CPU's own steps**: on every schedule, whatever the other agents
do, an agent in the stretch (pcs 28 to 36) takes at most nine steps
there before it leaves, the unmask (pc 36) the last. -/
theorem switch_bounded {m : Nat} {s0 s : Sys m} (k : Fin m) (hr : Reach prog s0 s)
    (hin : InWin 28 36 k s) {σ : Trace m} {c : Nat}
    (ha : Awaited prog (InWin 28 36 k) (fun _ j => j = k) s σ c) : c ≤ SPACE_SWITCH_MAX := by
  have := win_bounded switch_fwd k hr hin ha
  unfold SPACE_SWITCH_MAX; omega

/-- The same of the initiator's own handler's switch, pcs 66 to 74. -/
theorem self_bounded {m : Nat} {s0 s : Sys m} (k : Fin m) (hr : Reach prog s0 s)
    (hin : InWin 66 74 k s) {σ : Trace m} {c : Nat}
    (ha : Awaited prog (InWin 66 74 k) (fun _ j => j = k) s σ c) : c ≤ SPACE_SWITCH_MAX := by
  have := win_bounded self_fwd k hr hin ha
  unfold SPACE_SWITCH_MAX; omega

/-- **From the first masked instruction to the unmask, eight steps**:
a run of the agent alone that stays in the stretch, its end included,
is at most eight steps long. -/
theorem switch_run {m : Nat} (k : Fin m) (s : Sys m) (vs : List Nat)
    (hin : allWin prog 28 36 k s vs) (hend : InWin 28 36 k (runAlone prog k s vs)) :
    vs.length ≤ 8 :=
  win_run switch_fwd k s vs hin hend

/-- **The handler ends within `SPACE_LEAVE_MAX` of the stub's own
steps**, the switch to the kernel space included. -/
theorem leave_bounded {m : Nat} {s0 s : Sys m} (k : Fin m) (hr : Reach prog s0 s)
    (hin : InWin 102 115 k s) {σ : Trace m} {c : Nat}
    (ha : Awaited prog (InWin 102 115 k) (fun _ j => j = k) s σ c) : c ≤ SPACE_LEAVE_MAX := by
  have := win_bounded leave_fwd k hr hin ha
  unfold SPACE_LEAVE_MAX; omega

variable {n : Nat}

/-- While a CPU's interrupt level is active, its thread level is at
an unmasked pc (concurrency/xcall2_irq.lean's `IReach.unmasked`, of
this program's discipline). -/
theorem IReach.unmasked {s : Sys (n + n)} (h : IReach masked s) (c : Fin n)
    (hs : (s.cpu (stub c)).pc ≠ 0) : ¬ masked (s.cpu (thr c)).pc := by
  induction h with
  | init => exact absurd rfl hs
  | @next s a v _ hal ih =>
    rcases hal with ⟨c', ha, hidle, _⟩ | ⟨c', ha, hstart, _⟩
    · subst ha
      rw [step_other _ _ _ _ (fun e => thr_ne_stub c' c e.symm)] at hs
      by_cases hcc : c = c'
      · subst hcc; exact absurd hidle hs
      · rw [step_other _ _ _ _ (fun e => hcc (thr_inj e))]; exact ih hs
    · subst ha
      rw [step_other _ _ _ _ (fun e => thr_ne_stub c c' e)]
      by_cases hcc : c = c'
      · subst hcc
        by_cases h0 : (s.cpu (stub c)).pc = 0
        · exact hstart h0
        · exact ih h0
      · rw [step_other _ _ _ _ (fun e => hcc (stub_inj e))] at hs; exact ih hs

/-- **The stretch waits on nobody**: under the discipline, a thread
level inside a switch's masked stretch has its stub idle, is allowed
every step, and its CPU runs no other agent. -/
theorem switch_moves {s : Sys (n + n)} (h : IReach masked s) (c : Fin n)
    (hm : masked (s.cpu (thr c)).pc) :
    (s.cpu (stub c)).pc = 0 ∧ (∀ v, Allowed masked s (thr c) v) ∧
      ∀ v, ¬ Allowed masked s (stub c) v := by
  have h0 : (s.cpu (stub c)).pc = 0 :=
    Classical.byContradiction fun hs => IReach.unmasked h c hs hm
  refine ⟨h0, fun v => Or.inl ⟨c, rfl, h0, fun h1 => ?_⟩, fun v hal => ?_⟩
  · unfold masked at hm; omega
  · rcases hal with ⟨c', e, _⟩ | ⟨c', e, hst, _⟩
    · exact thr_ne_stub c' c e.symm
    · have := stub_inj e; subst this; exact hst h0 hm

/-- The masked pcs are the two windows. -/
theorem masked_is (pc : Nat) : masked pc ↔ (28 ≤ pc ∧ pc ≤ 36) ∨ (66 ≤ pc ∧ pc ≤ 74) := Iff.rfl

end VM.Switch
