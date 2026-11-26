# Punix paper

Working title: **Punix: A Constructive Theory of Operating Systems, and a
Derived Implementation**.

Author: Keith Adams <kma@pebblebed.com>.

This is a LaTeX scaffold and annotated arXiv-style outline. It starts
with the constructive OS theory, treats emission as a central part of
the contribution, and separates current results from research targets.
It is not a completed paper or a claim of established historical priority.

## Build

Use a TeX distribution providing pdfLaTeX, BibTeX, latexmk, and the common
packages named in `preamble.tex` (for example, TeX Live or MacTeX).
The Makefile also finds BasicTeX/MacTeX at `/Library/TeX/texbin` on
macOS, including before a fresh terminal picks up that path. The
document uses scalable Latin Modern fonts (`lmodern`).
From the repository root:

```sh
rtk make -C paper pdf
rtk make -C paper arxiv
```

The PDF is `paper/build/main.pdf`. The source bundle is
`paper/build/punix-arxiv.tar.gz`; it includes the generated `main.bbl`.
The article uses the standard `article` class, local TeX inputs, and
BibTeX; there is no external template, shell escape, or dependency on
kernel source files at LaTeX build time. The bundle still contains the
outline and draft notes. Check authorship, content, references, and the
rendered PDF before submission. Hiding notes is not enough to finalize it.

Built and visually checked on 2026-11-11 with BasicTeX/TeX Live 2026,
pdfTeX 1.40.29, and latexmk 4.88. The current outline renders as fifteen
pages with embedded scalable fonts and no unresolved citations,
references, or overfull boxes. Inputs, labels, citations, and source
pointers were also checked statically. The arXiv target packages the
sources and generated bibliography; it does not publish anything.

## Editing map

| File | Purpose |
| --- | --- |
| `main.tex`, `preamble.tex` | Article entry point, packages, macros, visible draft notes |
| `abstract.tex`, `introduction.tex` | Working abstract, thesis, proposed contributions |
| `machine.tex` | Cores, SC/TSO, contexts, TLBs, interrupts, user access, step counting, primitive assumptions |
| `constructions.tex` | Threads, locks, cross-calls, wakeups, queues, priorities, frames, regions, spaces, reference counts, the user boundary |
| `proofs.tex` | Invariant method, safety composition, race scope, simulation, bounded progress, target rank theorem |
| `emission.tex` | Shared-term derivation, real lock example, representation obligations |
| `case-studies.tex` | Blocking, switching and thread lifetime, translation reclamation, the cross-call, current coverage |
| `evaluation.tex` | Research questions, experiments, reproducibility; no fabricated data |
| `related-work.tex`, `references.bib` | Schematic comparison of kernel verification, derivation, code generation, concurrency, and machine models; primary-source bibliography |
| `discussion.tex`, `conclusion.tex` | Trusted boundary, open work, eventual closing argument |

## Evidence snapshot and claim discipline

Inspected on **2026-11-11**, at commit `23c9e79`, with a clean working
tree outside `paper/`. This is not a reproducible release tag.
The kernel proof suite, generated-C comparisons, and boot tests were not
rerun for this documentation task. Freeze and validate a clean artifact
revision before reporting experimental or verification results.

The scope comes from [README.md](../README.md),
[PLAN.md](../PLAN.md), [INVARIANTS.md](../INVARIANTS.md), and the actual
Lean statements below. A prose Guarantee is a contract, not evidence
that its full formalization exists. Module-level theorems apply to their
modeled programs and stated hypotheses, not automatically to every
caller in the running kernel.

| Paper claim / treatment | Source evidence | Scope or remaining obligation |
| --- | --- | --- |
| Shared executable terms | [Lang](../model/Lang.lean): `Stmt`, `compile`; [Print](../model/Print.lean): `Ctx`, `Fn`, `emit` | Both consume a term; neither a general flattening nor a C-emission correctness theorem is asserted here |
| Reachability invariant method | [Sem](../model/Sem.lean): `Model.Reach.inv` | SC machine; primitive effects and environmental behavior are model-specific |
| Core-lock exclusion | [corelock](../concurrency/corelock.lean): `Concurrency.CoreLock.mutual_exclusion`, `mutual_exclusion_tso` | Natural-number tickets, preemption contract, model-to-word representation |
| Adaptive-lock safety | [adaptive_step](../concurrency/adaptive_step.lean): `Concurrency.Adaptive.mutual_exclusion`, `wake_finds_blocked`, `waiters_flagged`, `blocked_enrolled`; selected `_tso` forms | Abstract turnstile (a membership word and a count); the test program never blocks ([adaptive_bound](../concurrency/adaptive_bound.lean): `never_blocks`), so the wakeup results are of the invariant's states, not of the test's reachable ones |
| Concrete turnstiles | [turnstile_step](../concurrency/turnstile_step.lean): `Concurrency.Turnstile.fifos`, `ownership`, `wake_finds_blocked`; [turnstile_tso](../concurrency/turnstile_tso.lean): `turnstile_tso`, `fifos_tso`, `ownership_tso`; [turnstile_fifo](../concurrency/turnstile_fifo.lean): `wake_order`, `leaves_by_pop` | SC and x86-TSO, of the turnstile's own program; the simulation joining it to the adaptive lock is owed |
| Unique thread execution | [thread](../threads/thread.lean): `Threads.running_unique`, `current_running`, `waking_unique`; [thread_tso](../threads/thread_tso.lean): `running_unique_tso`, `waking_unique_tso` | Component state machine |
| Wake-list separation | [wakelist](../scheduler/wakelist.lean): `Scheduler.WakeList.chains_separate`, `waking_in_flight` | List and private-chain ownership, not unconditional eventual scheduling |
| Run-queue correctness | [runqueue2_thm](../scheduler/runqueue2_thm.lean): `Scheduler.RunQueue2.queues_separate`, `runnable_iff`, `take_is_best`, [runqueue2_bound](../scheduler/runqueue2_bound.lean): `section_bounded`; [runqueue2_tso](../scheduler/runqueue2_tso.lean) | Per-priority FIFO model, entered by effective priority; section bound is in model steps |
| Switching ownership | [loop_step](../scheduler/loop_step.lean): `Scheduler.Loop.context_running`, `owner_unique`, `current_running`, `preempt_one_at_switch`; of the loop with its real run queue and wake list, [whole_r](../scheduler/whole_r.lean): `rel_reach`, and [whole_thm](../scheduler/whole_thm.lean): the same four, `runnable_queued`, `queued_runnable`, `listed_waking` | PLAN item 7b, done by simulation; the loop's TSO form across a `switch` is owed |
| Procedure refinement and simulation | [Refine](../model/Refine.lean): `Model.Reach_refines`, `simOK`, `respects`; [adaptive_spec](../concurrency/adaptive_spec.lean); [Sim](../model/Sim.lean): `sim_reach` | Syntactic stuttering refinement, checked per client, or a forward simulation proved per step; transfers retained-state safety, not liveness |
| Frame ownership | [frame_c](../memory_management/page_alloc/frame_c.lean): `MemoryManagement.Frame.one_owner`, `freed_once` | Concrete modeled client of adaptive-lock spec, not a theorem over all allocators |
| Abstract translation reclamation | [tlb](../vm/tlb.lean): `VM.free_uncached`, `free_unreferenced`, `done_clean`, `destroy_clean` | Generalized TLB machine; relies on HAL orderings and primitive contracts |
| VM program simulation | [kva_c](../vm/kva_c.lean): `VM.Kva.unmap_clean_c`; [space_c](../vm/space_c.lean): `unmap_clean_c`, `destroy_clean_c`, `narrow_clean_c`; [kva_tso](../vm/kva_tso.lean), [space_tso](../vm/space_tso.lean): `unmap_clean_tso`, `destroy_clean_tso`, `narrow_clean_tso` | Concrete modeled program plus hardware steps; `_c` does not mean a formal C-semantics theorem; the page walker is not a TSO participant |
| Interrupt safety | [intr](../arch/x86_64/hal/intr.lean): `Hal.X86_64.Intr.wait_no_window`; [handoff](../time/handoff.lean): `Time.Handoff.blocked_clean`, `masked_before_block` | Specialized machines; pinned handoff, not universal interrupt liveness |
| SC/TSO transfer | [TSO](../model/TSO.lean): `Model.ReachT_storeFree`; [DRF](../model/DRF.lean): `Model.drf_tso`, `drf_tso_transfer`, `drf_tso_agree`, `drf_tso_foot`; [Lag](../model/Lag.lean): `lag_tso`, `lag_view`; [Wait](../model/Wait.lean): `wait_view` | All-RMW, a lock discipline (one lock, or a lock per chain with footprints), a plainly stored word read by RMW, or a reader that waits out one stale value; not full C11 race freedom or arbitrary multicore kernel DRF |
| Lock-order deadlock exclusion | [LOCKORDER](../concurrency/LOCKORDER), [PLAN](../PLAN.md) proof backlog | Intended global ordering, ranks agreeing with the nesting; static program-text rank theorem is a target |
| Priorities and lending | [lend](../concurrency/lend.lean): `lent_counts`, `lent_covers`, `lent_attained`, `epri_covers`, `epri_attained`, with `_tso` forms; [scheduler contract](../scheduler/INVARIANTS.md), [concurrency contract](../concurrency/INVARIANTS.md), [PLAN](../PLAN.md) "Lending" | The record only, emitted as `lend.c` and not yet called; the walk, the turnstile's queue by level and the requeue remain planned |
| Scheduler liveness as bounds | [Progress](../model/Progress.lean): `Ranked.bound`, `Ranked.fair_exit`; [whole_live](../scheduler/whole_live.lean): `schedule_bounded`, `drain_bounded`, `tenure_bounded`, `drained`, `schedule_fair` | Bounds in steps of the awaited CPUs; all-step bounds only under a fairness parameter F; not time |
| Adaptive-lock progress | [adaptive_live](../concurrency/adaptive_live.lean): `wake_coming`; [adaptive_bound](../concurrency/adaptive_bound.lean): `wake_bounded_from`; [adaptive_progress](../concurrency/adaptive_progress.lean): `chain_tenure_bounded`, `acquire_bounded_from`, `barging_starves` | Wake bound assumes good picks and a holder's section S; no thread is promised the lock; trace form under TSO owed |
| Thread lifetime | [thread_life_thm](../threads/thread_life_thm.lean): `recycle_published`, `recycle_unlisted`, `zombie_states` | Under the `Allowed` restriction on wakes, argued per waker and not proved of the wakers joined to this program; SC only |
| Sleep queues | [sleepq](../scheduler/sleepq.lean); [sleepq_tso](../scheduler/sleepq_tso.lean): `sleepq_tso` | SC and x86-TSO; the block across a `switch` is excluded from the TSO form |
| Wake list under TSO and interrupts | [wakelist_tso](../scheduler/wakelist_tso.lean): `wakelist_view`, `spin_waits_tso`; [wakelist_irq](../scheduler/wakelist_irq.lean) | Drained view up to a drainer's spin; interrupt discipline as a restriction on schedules |
| Cross-calls | [xcall2](../concurrency/xcall2.lean) (read back from [xcall](../concurrency/xcall.lean)): `run_owed`, `push_fresh`, `wait_covers`, `no_use_after_return`; [xcall2_irq](../concurrency/xcall2_irq.lean): `spin_runnable`, `held_moves`, `lax_deadlock`, `dead_forever`; [xcall2_tso](../concurrency/xcall2_tso.lean): `return_drained`; [xcall2_tso_irq](../concurrency/xcall2_tso_irq.lean): `return_drained_irq`; [xcall2_call](../concurrency/xcall2_call.lean): `call_bounded` | The bound is in awaited steps under the arrival's discipline (IPI); "holds no core lock" is a contract |
| Region allocator | [kva_region_step](../vm/kva_region_step.lean): `runs_disjoint`, `extents_merged`, `free_merges`, `section_bounded`; [kva_region_tso](../vm/kva_region_tso.lean) | Conservation of the area and the count are owed; clients are trusted C |
| Reference counts and path walk | [vnode_inv](../files/vnode_inv.lean): `vnode_count`, `walk_result`; [fscontext_inv](../files/fscontext_inv.lean); [fdg_thm](../files/fdg_thm.lean) | The contexts' and the files' shares of the vnode count are separate theorems; where the walk arrives is owed |
| User-access sites | [uaccess](../arch/x86_64/hal/uaccess.lean): `copy_safe`, `copy_returns`, `copy_bounded`; [uaccess_table](../arch/x86_64/hal/uaccess_table.lean): `image_complete`; [dispatch_copy](../syscall/dispatch_copy.lean): `copies_stay`, `copies_stay_tso` | The primitives' bodies above the raw copies and the trap's path to the fix-up are trusted |
| Derived C example | [corelock_gen](../concurrency/corelock_gen.lean), [corelock.c](../concurrency/corelock.c), [directory build](../concurrency/Makefile) | Proof import, emission, and textual comparison; emitter/context/toolchain remain trusted. The tree has 22 `*_gen.lean` entry points, one of which prints assembly ([uaccess_gen](../arch/x86_64/hal/uaccess_gen.lean)) |

“Constructive” is used in the algorithm-bearing sense. Some existing
axiom audits report `propext`, `Classical.choice`, and `Quot.sound`.
Do not imply an entirely intuitionistic development, automatic synthesis
from arbitrary propositions, or Lean's ordinary extraction of all kernel
code. Explain exactly what the custom emitter derives.

## Next writing passes

1. Expand the scheduler ownership example into the opening narrative,
   then carry one lock all the way from terms and theorem to emitted C.
2. Turn each case study into a precise theorem-and-assumptions account;
   replace outline instructions with exposition and diagrams.
3. Turn the related-work bullets into a focused comparison table and
   narrative. Determine what is novel about this particular
   construction/derivation method; expand the literature search as needed.
4. Freeze an artifact, audit theorem dependencies and emission coverage,
   and run the evaluation plan before adding results or measurements.
5. Confirm author metadata, build and visually review the PDF, then prepare
   the arXiv bundle. Choose subject categories only when scope is final.
