-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Tactics
import model.Sim
import arch.x86_64.hal.fpu_defer_step

/-!
# arch/x86_64/hal/fpu_defer_thm.lean

The FPU save deferred to the switch: the theorems, of every state
hal/fpu_defer.lean's program reaches. They are hal/fpu.lean's
specification (`user_registers`, `val_step`) with scheduler/
whole2.lean's loop as the scheduler and with no save at the entry
from ring 3; hal/fpu_defer_inv.lean says what each is and how the
invariant beneath them (`finv`, hal/fpu_defer_step.lean) is shaped.
The thread is named by the CPU's control block (`current`), which
hal/fpu_defer.lean's `current_is_self` makes the model's `self`.
PLAN.md, item 12 and row S4, grain (8).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 2000

namespace Arch.FpuDefer
open Model

variable {n : Nat} {c : Sys n}

/-- Ring 3: from the return (58) through the computation (59, 60) to
the crossing back (62, 63). At 61 the registers hold what ring 3 just
wrote and the ghost has not followed. -/
def ring3 (pc : Nat) : Prop := (58 ≤ pc ∧ pc ≤ 60) ∨ (62 ≤ pc ∧ pc ≤ 63)

/-- A thread is in the floating-point code on one CPU at a time. -/
theorem one_cpu (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (j k : Fin n)
    (hj : inWork (c.cpu j).pc) (hk : inWork (c.cpu k).pc)
    (he : c.g "current" j.val = c.g "current" k.val) : j = k := by
  have hS := sched hn h
  rw [hS.cur j hj, hS.cur k hk] at he
  unfold inWork at hj hk
  refine hS.uniq j k (by omega) ?_
  rw [runC_self (by omega), runC_self (by omega)]; exact he

/-- **In ring 3 a thread has its own registers**: on whichever CPU the
loop resumed it, whatever ran there since it last did, whether the
return loaded them or skipped the load, and though nothing saved them
when it last entered the kernel. The thread is the one the CPU's
control block names. -/
theorem user_registers_defer (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c)
    (k : Fin n) (hp : ring3 (c.cpu k).pc) :
    c.g "reg" k.val = c.g "val" (c.g "current" k.val) := by
  obtain ⟨hS, hF⟩ := finv hn h
  unfold ring3 at hp
  rw [hS.cur k (by unfold inWork; omega), ← hS.ids k]
  exact (hF.cpu k).r3 hp

/-- **And the CPU holds no other thread's**: from the return to the
crossing back its owner word names the thread and the thread's mark
names the CPU. -/
theorem no_other_in_ring3 (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c)
    (k : Fin n) (hp : 58 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 63) :
    c.g "owner" k.val = c.g "current" k.val ∧ c.g "fcpu" (c.g "current" k.val) = k.val + 1 := by
  obtain ⟨hS, hF⟩ := finv hn h
  rw [hS.cur k (by unfold inWork; omega), ← hS.ids k]
  exact (hF.cpu k).marked (Or.inr hp)

/-- **The state function.** A thread's state is the registers of the
CPU that holds it, else its area. First: a CPU whose owner word names
`τ`, with `τ`'s mark naming the CPU, has `τ`'s state in its registers,
but where it runs `τ` inside the load or between ring 3's write and
the ghost's. Second: if no CPU holds `τ`, its area is its state, but
where the CPU that runs it is between a whole write of the area and
the ghost's. So an area is stale only while the thread runs, on the
CPU that has its registers. -/
theorem state_is_val (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (τ : Nat) :
    (∀ k : Fin n, c.g "owner" k.val = τ → c.g "fcpu" τ = k.val + 1 →
      c.g "reg" k.val = c.g "val" τ ∨ (vdirty (c.cpu k).pc ∧ c.g "current" k.val = τ)) ∧
    ((∀ k : Fin n, ¬ (c.g "owner" k.val = τ ∧ c.g "fcpu" τ = k.val + 1)) →
      c.g "area" τ = c.g "val" τ ∨ ∃ k : Fin n, bdirty (c.cpu k).pc ∧ c.g "current" k.val = τ) := by
  obtain ⟨hS, hF⟩ := finv hn h
  refine ⟨fun k h1 h2 => ?_, fun hno => ?_⟩
  · rcases hF.V k τ h1 h2 with h | ⟨hv, hr⟩
    · exact Or.inl h
    · refine Or.inr ⟨hv, ?_⟩
      unfold vdirty at hv
      rw [hS.cur k (by unfold inWork; omega), ← hr, runC_self (by omega)]
  · rcases hF.area τ with h | ⟨k, _, hr, hm | hb⟩
    · exact Or.inl h
    · exact absurd hm (hno k)
    · refine Or.inr ⟨k, hb, ?_⟩
      unfold bdirty at hb
      rw [hS.cur k (by unfold inWork; omega), ← hr, runC_self (by omega)]

/-- **A kernel read of a thread's area reads its state**: what
fpu_area_copy copies out of the calling thread's area, into a signal
frame or a start block, is the thread's registers, live in the CPU
until the forced save a moment before. -/
theorem read_is_state (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (k : Fin n)
    (hp : (c.cpu k).pc = 44) : (c.cpu k).l "cp" = c.g "val" (c.g "current" k.val) := by
  obtain ⟨hS, hF⟩ := finv hn h
  rw [hS.cur k (by unfold inWork; omega)]
  exact (hF.cpu k).cp hp

/-- **At the switch the outgoing thread is saved**: its area is its
state, whether the hook saved it or found it saved. -/
theorem switch_saved (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (k : Fin n)
    (hp : (c.cpu k).pc = 245) :
    c.g "area" ((c.cpu k).l "cur") = c.g "val" ((c.cpu k).l "cur") := by
  obtain ⟨hS, hF⟩ := finv hn h
  rw [hS.hook k (by unfold inHook; omega)]
  exact (hF.cpu k).syn (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))

/-- So the area of a thread that is not RUNNING is its state: what the
CPU that next resumes it will load. -/
theorem off_cpu_saved (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (τ : Nat)
    (hs : c.g "state" τ ≠ Threads.RUNNING) : c.g "area" τ = c.g "val" τ := by
  obtain ⟨hS, hF⟩ := finv hn h
  rcases hF.area τ with h | ⟨k, h4, hr, _⟩
  · exact h
  · exact absurd (hr ▸ hS.running k h4) hs

/-- The skipped load is sound: where the return finds the owner and
the mark naming each other and loads nothing, the registers are the
thread's state already. -/
theorem skip_sound_defer (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c)
    (k : Fin n) (hp : 51 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 53) :
    c.g "reg" k.val = c.g "val" (c.g "current" k.val) := by
  obtain ⟨hS, hF⟩ := finv hn h
  have hm := (hF.cpu k).marked (Or.inl hp)
  rw [hS.ids k, ← runC_self (c := c.cpu k) (by omega)] at hm
  rw [hS.cur k (by unfold inWork; omega), ← runC_self (c := c.cpu k) (by omega)]
  rcases hF.V_self hS k k hm.1 hm.2 with h | ⟨_, hv⟩
  · exact h
  · exact absurd hv (by unfold vdirty; omega)

/-- No instruction but the three ghost stores writes `val`. -/
def valFree (p : Nat) : Bool :=
  match progL[p]? with
  | some ins => (match ins.wref? with | some r => r.name != "val" | none => true)
  | none => true

set_option maxRecDepth 100000 in
theorem val_tbl : ∀ p, p < 302 → (valFree p || p == 21 || p == 33 || p == 61) = true := by
  decide +kernel

/-- **A thread's register file is its own.** A step changes `val[τ]`
only if it is the ghost of the kernel's whole write of the running
thread's own area (21: exec's reset, the reset at a signal's delivery;
33: rt_sigreturn's image, a new thread's start block) or of ring 3's
write of its registers (61), by the CPU whose control block names
`τ`. No step of the scheduler, of the hook, of a forced save, of
another thread or of another CPU changes it. -/
theorem val_step_defer (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c)
    (k : Fin n) (v : Nat) (τ : Nat) :
    (step prog c k v).g "val" τ = c.g "val" τ ∨
      (((c.cpu k).pc = 21 ∨ (c.cpu k).pc = 33 ∨ (c.cpu k).pc = 61) ∧ c.g "current" k.val = τ) := by
  have hS := sched hn h
  by_cases hlt : (c.cpu k).pc < 302
  · have ht := val_tbl _ hlt
    simp only [Bool.or_eq_true, beq_iff_eq] at ht
    have hand : ((c.cpu k).pc = 21 ∨ (c.cpu k).pc = 33 ∨ (c.cpu k).pc = 61) →
        (step prog c k v).g "val" τ = c.g "val" τ ∨
        (((c.cpu k).pc = 21 ∨ (c.cpu k).pc = 33 ∨ (c.cpu k).pc = 61) ∧
          c.g "current" k.val = τ) := by
      intro hp3
      by_cases e : τ = (c.cpu k).l "self"
      · exact Or.inr ⟨hp3, by rw [hS.cur k (by unfold inWork; omega)]; exact e.symm⟩
      · left
        rcases hp3 with hp | hp | hp
        · step_simp hp prog_eq with [progL]; exact set_ne _ _ e _
        · step_simp hp prog_eq with [progL]; exact set_ne _ _ e _
        · step_simp hp prog_eq with [progL]; exact set_ne _ _ e _
    rcases ht with ((hfree | hp) | hp) | hp
    · left
      unfold valFree at hfree
      cases hins : progL[(c.cpu k).pc]? with
      | none =>
        have : prog[(c.cpu k).pc]? = none := by rw [prog_eq]; exact hins
        simp only [step, this]
      | some ins =>
        rw [hins] at hfree
        have hins' : prog[(c.cpu k).pc]? = some ins := by rw [prog_eq]; exact hins
        refine step_g_frame prog c k v hins' (fun r hr => ?_)
        simp only [hr] at hfree
        rintro ⟨e, -⟩
        simp [← e] at hfree
    · exact hand (Or.inl hp)
    · exact hand (Or.inr (Or.inl hp))
    · exact hand (Or.inr (Or.inr hp))
  · left
    have hnone := prog_none (p := (c.cpu k).pc) (by omega)
    simp only [step, hnone]

/-! No `sorry` and no axiom of this tree beneath the theorems. -/

/-- info: 'Arch.FpuDefer.user_registers_defer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms user_registers_defer

/-- info: 'Arch.FpuDefer.no_other_in_ring3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_other_in_ring3

/-- info: 'Arch.FpuDefer.state_is_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms state_is_val

/-- info: 'Arch.FpuDefer.read_is_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read_is_state

/-- info: 'Arch.FpuDefer.off_cpu_saved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms off_cpu_saved

/-- info: 'Arch.FpuDefer.val_step_defer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms val_step_defer

end Arch.FpuDefer
