-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.loop

/-!
# scheduler/loop_step.lean

The step theorem over scheduler/loop.lean's invariant, `inv_step`, and
the theorems read off it (`context_running`, `owner_unique`,
`current_running`, `preempt_one_at_switch`, `idle_honest`), with the
tactics that case-split the 119 instructions. Kept apart from the
model, invariant and per-transition lemmas so that an edit to either
half re-elaborates that half alone (HACKING.md, "Build times").
scheduler/loop_gen.lean imports this module, so loop.c is never
emitted from a model whose proof fails.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.Loop
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)

variable {n : Nat} {s : Sys n}

/-! ## The step theorem -/

set_option hygiene false in
macro "k_facts" : tactic =>
  `(tactic| (have hk := h.cpu k
             cases hk
             have hsmall := h.small
             have hidk := h.ids k
             have hklt := k.isLt
             have hiq := h.inqIdle ((s.cpu k).l "pt")))

set_option hygiene false in
macro "cpuok_closer " hp:ident : tactic =>
  `(tactic| (k_facts
             constructor <;> (try intro hh) <;>
               simp only [$hp:ident, run, upd_apply, Store.set_def, isWorker, NCPU, BLOCKED, RUNNING,
                          RUNNABLE, WAKING, YIELD, BLOCK] at * <;>
               simp_all <;> omega))

set_option hygiene false in
macro "loop_local " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [stateOf, inqOf, curOf, pcntOf, prevOf, pstOf, nextOf, idleOf]
             (try (have hme0 : (s.cpu k).l "me" = (s.cpu k).id := (h.cpu k).me (by omega); simp only [hme0]))
             refine Inv.local k _ _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
             first
             | (intro _ _ _; rfl)
             | (intro _; rfl)
             | (intro name i hi; simp [Store.set_def, hi]; done)
             | (intro τ; simp [Store.set_def]; done)
             | (cpuok_closer $hp)
             | (intro τ hw; simp [owns, picked, switched, run, $hp:ident, upd_apply, Store.set_def, BLOCKED, RUNNING, RUNNABLE, WAKING, YIELD, BLOCK]; done)
             | (intro τ hw; k_facts
                simp [owns, picked, switched, run, $hp:ident, upd_apply, Store.set_def, isWorker, NCPU, BLOCKED, RUNNING, RUNNABLE, WAKING, YIELD, BLOCK] at *
                (try simp_all) <;> omega)
             | (intro τ; simp [creating, $hp:ident, upd_apply, BLOCKED, RUNNING, RUNNABLE, WAKING, YIELD, BLOCK]; done)
             | (intro τ; simp [inqWindow, $hp:ident, upd_apply, BLOCKED, RUNNING, RUNNABLE, WAKING, YIELD, BLOCK]; done)
             | (simp [run, $hp:ident, upd_apply]; done)
             | (k_facts; simp [run, $hp:ident, upd_apply] at *; (try simp_all) <;> omega)
             | (intro τ; k_facts; simp [creating, inqWindow, $hp:ident, upd_apply, isWorker, NCPU] at *; (try simp_all) <;> omega)
             | (intro h2; simp [$hp:ident, upd_apply] at h2 ⊢; omega)
             | (intro h2; refine ⟨?_, ?_, ?_⟩ <;> simp [$hp:ident, upd_apply] at h2 ⊢ <;> omega)))

set_option hygiene false in
macro "loop_branch " hp:ident hc:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [stateOf, inqOf, curOf, pcntOf, prevOf, pstOf, nextOf, idleOf]
             (try simp only [BLOCKED, RUNNING, RUNNABLE, WAKING, YIELD, BLOCK] at $hc:ident)
             simp only [$hc:ident, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
                        Nat.add_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
                        BLOCKED, RUNNING, RUNNABLE, WAKING, YIELD, BLOCK]
             refine Inv.local k _ _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
             first
             | (intro _ _ _; rfl)
             | (intro _; rfl)
             | (cpuok_closer $hp)
             | (intro τ hw; simp [owns, picked, switched, run, $hp:ident, $hc:ident, upd_apply, BLOCKED, RUNNING, RUNNABLE, WAKING, YIELD, BLOCK]; done)
             | (intro τ hw; k_facts
                simp [owns, picked, switched, run, $hp:ident, $hc:ident, upd_apply, isWorker, NCPU, BLOCKED, RUNNING, RUNNABLE, WAKING, YIELD, BLOCK] at *
                (try simp_all) <;> omega)
             | (intro τ; simp [creating, $hp:ident, $hc:ident, upd_apply, BLOCKED, RUNNING, RUNNABLE, WAKING, YIELD, BLOCK]; done)
             | (intro τ; simp [inqWindow, $hp:ident, $hc:ident, upd_apply, BLOCKED, RUNNING, RUNNABLE, WAKING, YIELD, BLOCK]; done)
             | (simp [run, $hp:ident, upd_apply]; done)
             | (k_facts; simp [run, $hp:ident, upd_apply] at *; (try simp_all) <;> omega)
             | (intro τ; k_facts; simp [creating, inqWindow, $hp:ident, upd_apply, isWorker, NCPU] at *; (try simp_all) <;> omega)
             | (intro h2; simp [$hp:ident, upd_apply] at h2 ⊢; omega)
             | (intro h2; refine ⟨?_, ?_, ?_⟩ <;> simp [$hp:ident, upd_apply] at h2 ⊢ <;> omega)))

set_option maxHeartbeats 40000000 in
theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 119 with hp
  · loop_local hp   -- pc 0
  · exact Inv.init1 k v h hp   -- pc 1
  · loop_local hp   -- pc 2
  · exact Inv.init3 k v h hp   -- pc 3
  · loop_local hp   -- pc 4
  · loop_local hp   -- pc 5
  · loop_local hp   -- pc 6
  · loop_local hp   -- pc 7
  · loop_local hp   -- pc 8
  · by_cases hc : (s.cpu k).l "op" = 1   -- pc 9
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 10
  · by_cases hc : (s.cpu k).l "self" = (s.cpu k).l "idl"   -- pc 11
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 12
  · loop_local hp   -- pc 13
  · loop_local hp   -- pc 14
  · loop_local hp   -- pc 15
  · loop_local hp   -- pc 16
  · loop_local hp   -- pc 17
  · loop_local hp   -- pc 18
  · loop_local hp   -- pc 19
  · loop_local hp   -- pc 20
  · loop_local hp   -- pc 21
  · by_cases hc : (s.cpu k).l "more" = 1   -- pc 22
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 23
  · loop_local hp   -- pc 24
  · exact Inv.wakeCas k v h hp   -- pc 25
  · by_cases hc : (s.cpu k).l "old" = BLOCKED   -- pc 26
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 27
  · exact Inv.ctxinit k v h hp   -- pc 28
  · loop_local hp   -- pc 29
  · exact Inv.createInq k v h hp   -- pc 30
  · exact Inv.createRunnable k v h hp   -- pc 31
  · loop_local hp   -- pc 32
  · loop_local hp   -- pc 33
  · loop_local hp   -- pc 34
  · loop_local hp   -- pc 35
  · loop_local hp   -- pc 36
  · by_cases hc : (s.cpu k).l "cur" = (s.cpu k).l "idl"   -- pc 37
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 38
  · loop_local hp   -- pc 39
  · loop_local hp   -- pc 40
  · loop_local hp   -- pc 41
  · loop_local hp   -- pc 42
  · loop_local hp   -- pc 43
  · by_cases hc : (s.cpu k).l "rnd" < (s.cpu k).l "lim"   -- pc 44
    · loop_branch hp hc
    · loop_branch hp hc
  · by_cases hc : (s.cpu k).l "next" = 0   -- pc 45
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 46
  · loop_local hp   -- pc 47
  · loop_local hp   -- pc 48
  · loop_local hp   -- pc 49
  · loop_local hp   -- pc 50
  · by_cases hc : (s.cpu k).l "mem" = (s.cpu k).l "pq" + 1   -- pc 51
    · loop_branch hp hc
    · loop_branch hp hc
  · exact Inv.claimCas k v h hp   -- pc 52
  · by_cases hc : (s.cpu k).l "old" = RUNNABLE   -- pc 53
    · loop_branch hp hc
    · loop_branch hp hc
  · exact Inv.claimInq k v h hp   -- pc 54
  · loop_local hp   -- pc 55
  · loop_local hp   -- pc 56
  · loop_local hp   -- pc 57
  · loop_local hp   -- pc 58
  · loop_local hp   -- pc 59
  · by_cases hc : (s.cpu k).l "rnd" = 1   -- pc 60
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 61
  · loop_local hp   -- pc 62
  · loop_local hp   -- pc 63
  · loop_local hp   -- pc 64
  · loop_local hp   -- pc 65
  · by_cases hc : (s.cpu k).l "next" = 0   -- pc 66
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 67
  · by_cases hc : (s.cpu k).l "cur" = (s.cpu k).l "idl"   -- pc 68
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 69
  · loop_local hp   -- pc 70
  · by_cases hc : (s.cpu k).l "st" = YIELD   -- pc 71
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 72
  · loop_local hp   -- pc 73
  · by_cases hc : (s.cpu k).l "keep" = 1   -- pc 74
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 75
  · loop_local hp   -- pc 76
  · loop_local hp   -- pc 77
  · loop_local hp   -- pc 78
  · loop_local hp   -- pc 79
  · loop_local hp   -- pc 80
  · loop_local hp   -- pc 81
  · loop_local hp   -- pc 82
  · loop_local hp   -- pc 83
  · by_cases hc : (s.cpu k).l "dosw" = 1   -- pc 84
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 85
  · loop_local hp   -- pc 86
  · loop_local hp   -- pc 87
  · loop_local hp   -- pc 88
  · loop_local hp   -- pc 89
  · exact Inv.switch k v h hp   -- pc 90
  · by_cases hc : (s.cpu k).l "fresh" = 1   -- pc 91
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 92
  · loop_local hp   -- pc 93
  · loop_local hp   -- pc 94
  · loop_local hp   -- pc 95
  · loop_local hp   -- pc 96
  · loop_local hp   -- pc 97
  · loop_local hp   -- pc 98
  · loop_local hp   -- pc 99
  · by_cases hc : (s.cpu k).l "p" = (s.cpu k).l "idl"   -- pc 100
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 101
  · loop_local hp   -- pc 102
  · by_cases hc : (s.cpu k).l "pst" = YIELD   -- pc 103
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 104
  · exact Inv.yieldInq k v h hp   -- pc 105
  · exact Inv.yieldRunnable k v h hp   -- pc 106
  · loop_local hp   -- pc 107
  · loop_local hp   -- pc 108
  · exact Inv.blockPublish k v h hp   -- pc 109
  · loop_local hp   -- pc 110
  · loop_local hp   -- pc 111
  · by_cases hc : (s.cpu k).l "lk" = 0   -- pc 112
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 113
  · loop_local hp   -- pc 114
  · loop_local hp   -- pc 115
  · loop_local hp   -- pc 116
  · loop_local hp   -- pc 117
  · loop_local hp   -- pc 118
  · step_halted prog prog_eq h (s.cpu k).pc

/-! ## The theorems -/

theorem inv_reach {s : Sys n} (hn : n ≤ NCPU) (h : Reach prog (init n) s) : Inv s :=
  Reach.inv (inv_init hn) (fun s k v hs => inv_step s k v hs) h

/-- A thread whose context is on a CPU (past init) is RUNNING. -/
theorem context_running {s : Sys n} (hn : n ≤ NCPU) (h : Reach prog (init n) s) (c : Fin n)
    (hpc : 4 ≤ (s.cpu c).pc) : s.g "state" (run (s.cpu c)) = RUNNING :=
  (inv_reach hn h).context_running c hpc

/-- A worker has at most one owner: the CPU running its context, the
CPU that claimed it and has not yet switched to it, or the CPU that
switched away from it and has not yet published that. -/
theorem owner_unique {s : Sys n} (hn : n ≤ NCPU) (h : Reach prog (init n) s) (c c' : Fin n)
    (τ : Nat) (hw : isWorker τ) (h1 : owns s.g (s.cpu c) τ) (h2 : owns s.g (s.cpu c') τ) : c = c' :=
  (inv_reach hn h).owner_unique c c' τ hw h1 h2

/-- A CPU whose `current` names a thread has that thread RUNNING. -/
theorem current_running {s : Sys n} (hn : n ≤ NCPU) (h : Reach prog (init n) s) (c : Fin n)
    (hne : s.g "current" c.val ≠ 0) : s.g "state" (s.g "current" c.val) = RUNNING :=
  (inv_reach hn h).current_running c hne

/-- Preemption is off (count exactly 1) at the switch. -/
theorem preempt_one_at_switch {s : Sys n} (hn : n ≤ NCPU) (h : Reach prog (init n) s) (c : Fin n)
    (hpc : (s.cpu c).pc = 90) : s.g "pcount" c.val = 1 :=
  (inv_reach hn h).preempt_one_at_switch c hpc

/-- A CPU's idle thread is RUNNING and on no queue. -/
theorem idle_honest {s : Sys n} (hn : n ≤ NCPU) (h : Reach prog (init n) s) (c : Fin n)
    (hpc : 6 ≤ (s.cpu c).pc) : s.g "state" (c.val + 1) = RUNNING ∧ s.g "inq" (c.val + 1) = 0 :=
  (inv_reach hn h).idle_honest c hpc

/-- info: 'Scheduler.Loop.context_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms context_running

/-- info: 'Scheduler.Loop.owner_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms owner_unique

/-- info: 'Scheduler.Loop.current_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms current_running

/-- info: 'Scheduler.Loop.preempt_one_at_switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms preempt_one_at_switch

/-- info: 'Scheduler.Loop.idle_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms idle_honest


end Scheduler.Loop
