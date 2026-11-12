Where the Lean build's time goes
================================

Measured 2026-11-11 on main at d634106 (scheduler/loop_step in
twelve windows), a four-core, 15 GB cloud container: `rm -rf
.lake/build`, then one `lake build` of all ten libraries with
LEAN_NUM_THREADS=2, so Lake runs two modules at a time and each lean
uses two threads. Times are Lake's per-module wall times (each
measured beside one other module); peak memory is each lean
process's VmHWM, sampled every half second. Report only: nothing
here was split.


The whole build
---------------

    wall time, clean                       42:47 (2567 s)
    modules                                140
    module times summed                    5073 s
    CPU used                               8282 s (322% of four cores)
    largest lean process                   5.0 GB (vm/space)
    critical path (one chain of imports)   1040 s

The build is limited by throughput, not by the chain. With two jobs
the sum of module times over two (2537 s) is the wall time; a
list-scheduling replay of the measured times on the import graph
gives 2536 s at two jobs. The four cores are already 80% busy, so
more jobs on this machine buy at most down to about 2070 s (CPU over
four cores). With unlimited cores and memory the wall time would be
the critical path, 1040 s, and that chain is one module:

    model.Lang 1, model.Sem 1, model.TSO 2, concurrency.corelock 1,
    concurrency.adaptive 27, concurrency.adaptive_spec 5,
    vm.space 943, vm.space_sim 51, vm.space_tso 9

So on this machine splitting cuts the cost of an edit and the peak
memory, not the clean build's wall time. On a machine with more
cores, vm/space is the chain: were its windows modules of their own
(below), the critical path would drop to the loop's chain, 302 s:
model, threads.thread, scheduler.loop, loop_tac, loop_w7 (the
slowest window), loop_step, then threads.thread_life, _inv, _step,
_thm and _gen.


The twenty slowest modules
--------------------------

Seconds, peak MB, lines; "pcs" is the instructions the module's
step theorem covers where it has one.

    module                          s     MB  lines  pcs
    vm/space                      943   4986   1582  135 (abstract)
    syscall/dispatch              281   3388   2315  794
    vm/kva                        170   2141   2242   73
    scheduler/sleepq_w1           142   4053    166  120 of 326
    memory_management/.../frame   136   1868   1862   57
    scheduler/sleepq_w2           136   3635    167  120 of 326
    concurrency/turnstile_step    115   1915    327   68
    scheduler/loop_w7             108    940     39   10 of 119
    threads/thread_life_step      105   1319    899  271
    scheduler/loop_w8             103    903     37   10 of 119
    files/fd_w2                   102   3460    167  120 of 343
    files/fd_w3                   101   3100    152  103 of 343
    scheduler/sleepq_w3           100   3138    127   86 of 326
    scheduler/loop_w5              96    909     37   10 of 119
    scheduler/loop_w9              95    879     35   10 of 119
    concurrency/turnstile          91   1526   4568   (lemmas)
    files/fd_w1                    91   3487    166  120 of 343
    scheduler/loop_w12             88    831     34    9 of 119
    concurrency/adaptive_bound     87   2239   1872   82 (nine passes)
    files/vnode_w3                 84   2415    129   90 of 403

One sentence each:

- vm/space: one module holding the step theorem in six pc windows
  (a: 0-20, b: 21-41, c: 42-61, d: 62-82, e: 83-97, f: 98-134) and
  its fifty per-transition lemmas; profiled by declaration
  (thread-seconds) the windows are 465 (f), 278 (a), 215 (b), 202
  (d), 189 (c), 163 (e) and the lemmas about 450 (Inv.cas 93, a
  frame lemma 123, release 49, loadSelf 49, switch 44, the rest
  under 25). Split by pc windows as loop_step was: the lemmas in one
  module, each window a module, f cut in three. It is the critical
  path and the 5 GB process. vm/space.lean is on the no-edit list
  (row V1 alone may edit it), so the split is that row's or the
  owner's to schedule.
- syscall/dispatch: one module with 25 windows of 32 pcs over 794
  instructions and the site lemmas. Several theorems that could be
  separate modules: windows in modules of three or four, as fd's
  are, would bring an edit from 281 s to about 40 and the peak
  under 2 GB.
- vm/kva: four step windows over 73 pcs, a simulation check by
  `decide` (`sim_ok`, `respects_ok`) and the TLB-protocol lemmas.
  Several theorems that could be separate modules: the windows in
  one, the `decide`s in another; an edit to either half would stop
  re-checking the other.
- scheduler/sleepq_w1, w2, w3: already split, four windows of 30 pcs
  per module (three in w3). Could be one window a module: the time
  per edit would fall to about 35 s and the peak from 4 GB to about
  1 GB (loop_w's measured ratio).
- memory_management/page_alloc/frame: one step theorem over 57 pcs
  (`pc_cases ... : 57`) and the simulation's `decide` over the
  allocator. One theorem that could be split by pc windows, and the
  `decide` moved to a module of its own.
- concurrency/turnstile_step: four windows over 68 pcs in one
  module. Several theorems that could be separate modules (four
  windows, about 30 s each).
- scheduler/loop_w1 .. w12: the split this report follows; 58-108 s
  each, under 1 GB. None of these.
- threads/thread_life_step: 76 per-pc theorems (s10, s11, ...) and a
  `decide +kernel` over 271 instructions (`neutral_step`). Several
  theorems that could be separate modules: the per-pc theorems in
  two or three modules by pc range, the decide beside them.
- files/fd_w1, w2, w3: already split, four windows of 30 pcs a
  module, 3.1-3.5 GB. Could be one window a module, as for the sleep
  queue.
- concurrency/turnstile: the model and 80 invariant lemmas, no step
  theorem. Several theorems that could be separate modules, but the
  lemmas are each small; the gain is an edit to one lemma group, not
  the clean build. Low priority.
- concurrency/adaptive_bound: nine passes over the 82 pcs, each a
  theorem, in one module. Several theorems that could be separate
  modules. It belongs to row B1b, which re-proved it today (60 min
  on 2026-11-01's table; 87 s now); leave it to that row.
- files/vnode_w3: already split, three windows of 30 pcs. None of
  these needed at 84 s; one window a module would cut the 2.4 GB
  peak.

No module in the twenty is a `decide` over a large table worth
chunking: the `decide`s (kva, frame, thread_life_step, the TSO
modules) are each a few seconds of their module.


What to do next, by what it saves
---------------------------------

1. vm/space.lean in window modules, with `inv_step_f` cut in three
   and the lemmas in a module of their own: an edit to one case
   from 943 s to under 150 s, the build's largest process from 5.0
   GB to about 2 GB, and on a machine with more cores a critical
   path from 1040 s to 302 s. Needs row V1 or the owner, since the
   file is on the no-edit list.
2. syscall/dispatch.lean's 25 windows out into modules of three or
   four windows: an edit from 281 s to about 40 s, the peak from 3.4
   GB to under 2 GB.
3. One window a module for the sleep queue and the descriptor table
   (sleepq_w1..3, fd_w1..3): an edit from 100-142 s to about 35 s,
   and the peaks from 3.1-4.1 GB to about 1 GB. With every module
   under about 2.5 GB, a 15 GB machine could run three or four jobs,
   which on four cores buys the last 20% of CPU (about 34 minutes
   instead of 43 from clean).

Beside these, not a split: lakefile.toml's scheduler roots are one
long line that every session edits, so nearly every rebase conflicts
there; one module a line would let concurrent additions merge.
