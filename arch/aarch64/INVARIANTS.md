aarch64 bindings for arch/INVARIANTS.md.

Constants: all symbolic, not yet bound. When a value is measured or
chosen it is recorded here, with how it was obtained.

  INTR_OFF_MAX   unbound
  CORE_MAX       unbound
  S              unbound
  IPI_MAX        unbound
  T              unbound
  TIMER_SLOP     unbound
  COUNTER_SKEW   unbound

Architecture-specific facts relied on by code in this directory: none
yet.

Memory model. aarch64 is weaker than x86 total store order: loads and
stores to different locations may be reordered in either direction
unless ordered by acquire/release or a barrier. No Lean model of this
exists yet (model/Sem.lean is SC; model/TSO.lean is x86). The protocol
proofs are therefore not evidence for this architecture under the
acquire/release orders the modules normally emit. Until a
release/acquire model exists and the proofs are ported to it, this
architecture builds every proved module with `Ctx.seqCst` (every
atomic at `__ATOMIC_SEQ_CST`), under which C11 guarantees the SC
interleaving the proofs assume, and claims no latency bound. PLAN.md,
"Memory model".
