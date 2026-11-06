# Leanix paper

Working title: **Leanix: A Constructive Theory of Operating Systems, and a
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
`paper/build/leanix-arxiv.tar.gz`; it includes the generated `main.bbl`.
The article uses the standard `article` class, local TeX inputs, and
BibTeX; there is no external template, shell escape, or dependency on
kernel source files at LaTeX build time. The bundle still contains the
outline and draft notes. Check authorship, content, references, and the
rendered PDF before submission. Hiding notes is not enough to finalize it.

Built and visually checked on 2026-11-06 with BasicTeX/TeX Live 2026,
pdfTeX 1.40.29, and latexmk 4.88. The current outline renders as thirteen
pages with embedded scalable fonts and no unresolved citations,
references, or overfull boxes. Inputs, labels, citations, and source
pointers were also checked statically. The arXiv target packages the
sources and generated bibliography; it does not publish anything.

## Editing map

| File | Purpose |
| --- | --- |
| `main.tex`, `preamble.tex` | Article entry point, packages, macros, visible draft notes |
| `abstract.tex`, `introduction.tex` | Working abstract, thesis, proposed contributions |
| `machine.tex` | Cores, SC/TSO, contexts, TLBs, interrupts, primitive assumptions |
| `constructions.tex` | Threads, locks, wakeups, queues, priorities, frames, spaces |
| `proofs.tex` | Invariant method, safety composition, race scope, target rank theorem |
| `emission.tex` | Shared-term derivation, real lock example, representation obligations |
| `case-studies.tex` | Blocking, switching, translation reclamation, current coverage |
| `evaluation.tex` | Research questions, experiments, reproducibility; no fabricated data |
| `related-work.tex`, `references.bib` | Schematic comparison of kernel verification, derivation, code generation, concurrency, and machine models; primary-source bibliography |
| `discussion.tex`, `conclusion.tex` | Trusted boundary, open work, eventual closing argument |

## Evidence snapshot and claim discipline

Inspected on **2026-11-06**, at base commit `5873b7e`, **including the
existing dirty working tree**. This is not a reproducible release tag.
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
| Adaptive-lock safety | [adaptive_step](../concurrency/adaptive_step.lean): `Concurrency.Adaptive.mutual_exclusion`, `wake_finds_blocked`, `waiters_flagged`, `blocked_enrolled`; selected `_tso` forms | Abstract turnstile/block path and population hypotheses; no blanket progress claim |
| Concrete turnstiles | [turnstile_step](../concurrency/turnstile_step.lean): `Concurrency.Turnstile.fifos`, `ownership`, `wake_finds_blocked` | SC, with chain/scheduler assumptions; broader TSO/composition work remains |
| Unique thread execution | [thread](../threads/thread.lean): `Threads.running_unique`, `current_running`, `waking_unique` | Component state machine; lifecycle/reuse theorem remains open |
| Wake-list separation | [wakelist](../scheduler/wakelist.lean): `Scheduler.WakeList.chains_separate`, `waking_in_flight` | List and private-chain ownership, not unconditional eventual scheduling |
| Run-queue correctness | [runqueue](../scheduler/runqueue.lean): `Scheduler.RunQueue.queues_separate`, `runnable_iff`, `take_is_best`, `section_bounded` | Per-priority FIFO model; section bound is in model steps |
| Switching ownership | [loop_step](../scheduler/loop_step.lean): `Scheduler.Loop.context_running`, `owner_unique`, `current_running`, `preempt_one_at_switch` | Queue/wake-list bodies abstracted; full inlining remains PLAN item 7b |
| Procedure refinement | [Refine](../model/Refine.lean): `Model.Reach_refines`, `simOK`, `respects`; [adaptive_spec](../concurrency/adaptive_spec.lean) | Syntactic stuttering refinement, checked per client; transfers retained-state safety, not liveness |
| Frame ownership | [frame](../memory_management/page_alloc/frame.lean): `MemoryManagement.Frame.one_owner`, `freed_once` | Concrete modeled client of adaptive-lock spec, not a theorem over all allocators |
| Abstract translation reclamation | [tlb](../vm/tlb.lean): `VM.free_uncached`, `free_unreferenced`, `done_clean`, `destroy_clean` | Generalized TLB machine; relies on HAL orderings and primitive contracts |
| VM program simulation | [kva](../vm/kva.lean): `VM.Kva.unmap_clean_c`; [space](../vm/space.lean): `VM.Space.unmap_clean_c`, `destroy_clean_c` | Concrete modeled program plus hardware steps; `_c` does not mean a formal C-semantics theorem |
| Interrupt safety | [intr](../arch/x86_64/hal/intr.lean): `Hal.X86_64.Intr.wait_no_window`; [handoff](../time/handoff.lean): `Time.Handoff.blocked_clean`, `masked_before_block` | Specialized machines; pinned handoff, not universal interrupt liveness |
| SC/TSO transfer | [TSO](../model/TSO.lean): `Model.ReachT_storeFree`; [DRF](../model/DRF.lean): `Model.drf_tso`, `drf_tso_transfer`, `drf_tso_agree` | All-RMW or the exact single-lock discipline; not full C11 race freedom or arbitrary multicore kernel DRF |
| Lock-order deadlock exclusion | [LOCKORDER](../concurrency/LOCKORDER), [PLAN](../PLAN.md) proof backlog | Intended global ordering; static program-text rank theorem is a target |
| Priorities and lending | [scheduler contract](../scheduler/INVARIANTS.md), [concurrency contract](../concurrency/INVARIANTS.md), [PLAN](../PLAN.md) | Best-first selection exists; transitive lending invariant remains planned |
| Derived C example | [corelock_gen](../concurrency/corelock_gen.lean), [corelock.c](../concurrency/corelock.c), [directory build](../concurrency/Makefile) | Proof import, emission, and textual comparison; emitter/context/toolchain remain trusted |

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
