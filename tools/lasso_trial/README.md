# tools/lasso_trial

Grain X3 of PLAN.md: a trial of Lasso (github.com/verse-lab/Lasso,
pinned at 342cf40, with the Lentil and batteries it pins), the LTL
model checker under Veil's `#temporal_check`, run over
model/Sem.lean's own `step` on this tree's programs. A measurement
and a verdict, not a proof: nothing in the tree cites it, and the
root lakefile, the root Makefile and the gate do not know this
package. It requires the tree's package `punix` by path (`../..`)
and Lasso by git.

Build (fetches Lasso, Lentil, batteries and aesop the first time;
about five minutes on two threads, 1.9 GB peak):

    cd tools/lasso_trial
    LEAN_NUM_THREADS=2 ~/.elan/bin/lake build lasso_trial

Run, each under a watchdog that gives up at thirty minutes or 4 GB
resident and prints wall time and peak memory:

    ./run.sh example              # Lasso's README example (token ring)
    ./run.sh corelock 2           # must pass: no violation
    ./run.sh corelock 2 mutant    # must fail: a stem and a loop
    ./run.sh corelock 2 unfair    # control: no fairness, must fail
    ./run.sh corelock 3 ...       # the same at three CPUs
    ./run.sh tty chooses          # the terminal's choose pcs, and pc 515
    ./run.sh tty 2 [mutant] [nocount]   # tty_rw.lean's progR, its settings' mutant
    ./run.sh tty 2 probe          # what the first 3M states hold

What is where: `LassoTrial/Encode.lean` (the `Sys` encoding, the
successor function over Sem.lean's `step`, the edge atoms and the
fairness), `LassoTrial/CoreLock.lean` (concurrency/corelock.lean's
`prog`, its mutant, the property), `LassoTrial/Tty.lean`
(devices/tty/tty_rw.lean's `progR`, the instance's bounds, the
settings' mutant, the property), `LassoTrial/Run.lean` (reachable
states, then the check), `LassoTrial/Example.lean` (Lasso's example).
The results and the verdict are in PLAN.md, grain X3.
