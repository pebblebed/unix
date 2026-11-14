-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.loop
import model.Cut

/-!
# scheduler/loop_tac.lean

The tactics that close the cases of scheduler/loop.lean's step
theorem: `k_facts`, `cpuok_closer`, `loop_local` and `loop_branch`.
A macro used across modules is defined in a module they import, so
the windows (scheduler/loop_w1.lean and on) import this one and
scheduler/loop_step.lean joins them. The macros name the step
theorem's variables (`s`, `k`, `h`) and so are defined under
`set_option hygiene false in` (HACKING.md, "Traps already fallen
into").

`cpuok_closer` cuts the old state's clauses once, before it splits
the new state's CpuOK (model/Cut.lean, `cut_clauses`): `simp_all`
then meets a dozen plain facts a goal, not all fifty-seven clauses
with their ranges still to decide (HACKING.md, "A closer over a
per-pc structure"; the twelve windows went from about 800 s to
about 130 that way, PLAN.md, X6).
-/

set_option warningAsError true

namespace Scheduler.Loop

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
             cut_clauses [$hp:ident, run, upd_apply, Store.set_def, isWorker, NCPU, BLOCKED,
                          RUNNING, RUNNABLE, WAKING, YIELD, BLOCK] <;>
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

end Scheduler.Loop
