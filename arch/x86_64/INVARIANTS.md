x86_64 bindings for arch/INVARIANTS.md.

Constants: all symbolic, not yet bound. When a value is measured or
chosen it is recorded here, with how it was obtained.

  INTR_OFF_MAX   unbound
  CORE_MAX       unbound
  S              unbound
  IPI_MAX        unbound
  T              unbound
  TIMER_SLOP     unbound
  COUNTER_SKEW   unbound

Architecture-specific facts relied on by code in this directory. Each
is an axiom of some model under arch/x86_64/; the model that uses it is
named. (Intel SDM references are to volume 2 for instructions, volume
3 for the interrupt mechanism.)

  CLI clears RFLAGS.IF.                           hal/intr.lean: cli
  STI sets RFLAGS.IF, effective after the next
    instruction.                                  hal/intr.lean: sti
  PUSHFQ pushes RFLAGS; bit 9 is IF.              hal/intr.lean: readIF
  An interrupt is taken only when IF is set. The
    handler returns by IRET, which restores the
    RFLAGS image saved at entry, so IF after the
    interrupt equals IF before it.                hal/intr.lean: tick
  Interrupt entry and exit preserve the
    interrupted code's registers and stack. This
    is a Rely on hal/entry, not a hardware fact.  hal/intr.lean: tick
