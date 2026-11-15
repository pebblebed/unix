# Lockstep build for the interrupt-flag module.
#
#   intr.lean  --lake build-->  proofs checked, intr_gen built
#   intr_gen   --run------->  intr.c
#   intr.c     --clang----->  intr.o
#
# A failed theorem stops the first step, so no C is produced from an
# unproved model. `make check` additionally fails if the committed
# intr.c is not byte-for-byte what the Lean emits.
#
# The user floating-point state goes the same way:
#
#   fpu.lean, fpu_entry.lean, fpu_tso.lean, fpu_lazy.lean, fpu_lazy_tso.lean,
#   fpu_defer.lean with fpu_defer_inv, _step, _thm and _tso (the save
#   deferred to the switch, in scheduler/whole2.lean's loop: what fpu.c is)
#                             --lake build-->  proofs checked, fpu_gen built
#   fpu_loop.lean, fpu_loop_tso.lean (proof-only: the save at every
#   entry, in that loop), named in the same lake build line
#   fpu_gen                   --run------->  fpu.c
#   fpu.c                     --clang----->  fpu.o (the root Makefile)
#
# The user-access sites go the same way, as assembly:
#
#   uaccess.lean, uaccess_table.lean  --lake build-->  proofs checked,
#                                                      uaccess_gen built
#   uaccess_gen     --run------->  uaccess_site.S
#   uaccess_site.S  --clang----->  uaccess_site.o (the root Makefile)
#
# And the signal frame's placement, as C:
#
#   sigframe.lean  --lake build-->  proofs checked, sigframe_gen built
#   sigframe_gen   --run------->  sigframe.c
#   sigframe.c     --clang----->  sigframe.o
#
# And the fix-up table's walk (uaccess_fixup.lean -> uaccess_fixup.c)
# and the two copy wrappers (uaccess_wrap.lean -> uaccess_wrap.c), the
# same way.
#
# And what rt_sigreturn makes of a context the user wrote, likewise:
#
#   sigreturn.lean  --lake build-->  proofs checked, sigreturn_gen built
#   sigreturn_gen   --run------->  sigreturn.c
#   sigreturn.c     --clang----->  sigreturn.o
#
# And the exception and interrupt dispatch (trap.lean -> trap.c, the
# function intr_dispatch; trap_glue.c is the trusted remainder):
#
#   trap.lean  --lake build-->  proofs checked, trap_gen built
#   trap_gen   --run------->  trap.c
#   trap.c     --clang----->  trap.o (the root Makefile)
#
# And the proof-only bounds of the stubs (no C): stub_line.lean,
# stub_post.lean, the five *_stub.lean and stub_max.lean, which
# imports them all, named in the `stubs` lake build line; and, in
# the same line, intr_off_max.lean (INTR_OFF_MAX and the chain's
# theorem, PLAN.md X11d), which imports masked_ends.lean and the
# masked stretches' modules of the other directories.

ROOT   := ../../..
include $(ROOT)/mk/flags.mk

# One recipe at a time, under -j too: two lake processes must not run
# at once in one workspace (lake has no lock), and check reads the
# files the rules above write.
.NOTPARALLEL:

GEN    := $(ROOT)/.lake/build/bin/intr_gen
UGEN   := $(ROOT)/.lake/build/bin/uaccess_gen
FGEN   := $(ROOT)/.lake/build/bin/fpu_gen
SGEN   := $(ROOT)/.lake/build/bin/sigframe_gen
XGEN   := $(ROOT)/.lake/build/bin/uaccess_fixup_gen
WGEN   := $(ROOT)/.lake/build/bin/uaccess_wrap_gen
EGEN   := $(ROOT)/.lake/build/bin/entry_gen
RGEN   := $(ROOT)/.lake/build/bin/sigreturn_gen
TGEN   := $(ROOT)/.lake/build/bin/trap_gen
MODEL  := $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean \
          $(ROOT)/model/Tactics.lean $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain

all: intr.o fpu.c uaccess_site.S entry.S sigframe.o uaccess_fixup.o uaccess_wrap.o sigreturn.o trap.c stubs

STUBS  := stub_line.lean stub_post.lean timer_stub.lean resched_stub.lean serial_stub.lean \
          keyboard_stub.lean spurious_stub.lean stub_max.lean \
          masked_ends.lean intr_off_max.lean intr_off_max_batch.lean

# The stubs' bounds: proofs only, no file written.
stubs: $(STUBS)
	cd $(ROOT) && $(LAKE) build arch.x86_64.hal.stub_max arch.x86_64.hal.intr_off_max \
	  arch.x86_64.hal.intr_off_max_batch

$(GEN): intr.lean $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && $(LAKE) build intr_gen

# The generator imports fpu_defer_tso.lean (fpu_defer.lean,
# fpu_defer_inv.lean, fpu_defer_step.lean and fpu_defer_thm.lean beneath
# it) and fpu_lazy_tso.lean, which imports fpu_lazy.lean, fpu_tso.lean,
# fpu_entry.lean and fpu.lean: no C from a failed proof.
# fpu_loop_tso.lean (which imports fpu_loop.lean) is proof-only, over
# the scheduler's second family, and is built here by name, as is
# fpu_masked.lean (fpu_sync's masked stretch, model/Window.lean).
$(FGEN): fpu.lean fpu_entry.lean fpu_tso.lean fpu_lazy.lean fpu_lazy_tso.lean fpu_gen.lean \
         fpu_loop.lean fpu_loop_tso.lean \
         fpu_defer.lean fpu_defer_inv.lean fpu_defer_step.lean fpu_defer_thm.lean \
         fpu_defer_tso.lean fpu_masked.lean $(ROOT)/model/Window.lean \
         $(ROOT)/scheduler/loop.lean $(ROOT)/scheduler/whole2.lean \
         $(ROOT)/scheduler/whole2_r.lean $(ROOT)/scheduler/whole2_thm.lean \
         $(ROOT)/scheduler/loop_tso2.lean $(ROOT)/model/Switch.lean $(ROOT)/model/DRFStart.lean \
         $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && $(LAKE) build fpu_gen arch.x86_64.hal.fpu_loop_tso arch.x86_64.hal.fpu_defer_tso arch.x86_64.hal.fpu_masked

fpu.c: $(FGEN)
	$(FGEN) > $@.tmp && mv $@.tmp $@

# The generator imports uaccess_table.lean, which imports uaccess.lean:
# no assembly from a failed proof.
$(UGEN): uaccess.lean uaccess_table.lean uaccess_gen.lean $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && $(LAKE) build uaccess_gen

uaccess_site.S: $(UGEN)
	$(UGEN) > $@.tmp && mv $@.tmp $@

$(SGEN): sigframe.lean sigframe_gen.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build sigframe_gen

sigframe.c: $(SGEN)
	$(SGEN) > $@.tmp && mv $@.tmp $@

sigframe.o: sigframe.c sigframe_prims.h user.h fpu.h $(ROOT)/arch/x86_64/boot/layout.h
	$(CC) $(CFLAGS) -c $< -o $@

$(XGEN): uaccess_fixup.lean uaccess_fixup_gen.lean uaccess.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build uaccess_fixup_gen

uaccess_fixup.c: $(XGEN)
	$(XGEN) > $@.tmp && mv $@.tmp $@

uaccess_fixup.o: uaccess_fixup.c uaccess_fixup_prims.h user.h trap.h cpu_prims.h \
                 $(ROOT)/arch/x86_64/boot/layout.h
	$(CC) $(CFLAGS) -c $< -o $@

# uaccess_retry.lean, proof-only, joins the copy out's retry to
# uaccess.lean's machine and vm/cow_thm.lean's entries; built with the
# wrappers' generator so a failed join stops the build.
$(WGEN): uaccess_wrap.lean uaccess_wrap_gen.lean uaccess_retry.lean uaccess.lean \
         $(ROOT)/vm/cow_thm.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build uaccess_wrap_gen arch.x86_64.hal.uaccess_retry

# The interrupt entry (entry.lean -> entry.S), assembled by the root
# Makefile like uaccess_site.S.
$(EGEN): entry.lean entry_gen.lean $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && $(LAKE) build entry_gen

entry.S: $(EGEN)
	$(EGEN) > $@.tmp && mv $@.tmp $@

uaccess_wrap.c: $(WGEN)
	$(WGEN) > $@.tmp && mv $@.tmp $@

uaccess_wrap.o: uaccess_wrap.c uaccess_wrap_prims.h user.h
	$(CC) $(CFLAGS) -c $< -o $@

$(RGEN): sigreturn.lean sigreturn_gen.lean $(MODEL) $(ROOT)/model/TSO.lean
	cd $(ROOT) && $(LAKE) build sigreturn_gen

sigreturn.c: $(RGEN)
	$(RGEN) > $@.tmp && mv $@.tmp $@

sigreturn.o: sigreturn.c sigreturn_prims.h user.h $(ROOT)/arch/x86_64/boot/layout.h
	$(CC) $(CFLAGS) -c $< -o $@

$(TGEN): trap.lean trap_gen.lean $(MODEL) $(ROOT)/model/TSO.lean
	cd $(ROOT) && $(LAKE) build trap_gen

trap.c: $(TGEN)
	$(TGEN) > $@.tmp && mv $@.tmp $@

intr.c: $(GEN)
	$(GEN) > $@.tmp && mv $@.tmp $@

intr.o: intr.c intr.h intr_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(GEN) $(FGEN) $(UGEN) $(SGEN) $(XGEN) $(WGEN) $(EGEN) $(RGEN) $(TGEN)
	$(GEN) | diff -u intr.c -
	@echo "intr.c matches intr.lean"
	$(FGEN) | diff -u fpu.c -
	@echo "fpu.c matches fpu_defer.lean"
	$(UGEN) | diff -u uaccess_site.S -
	@echo "uaccess_site.S matches uaccess.lean"
	$(SGEN) | diff -u sigframe.c -
	@echo "sigframe.c matches sigframe.lean"
	$(XGEN) | diff -u uaccess_fixup.c -
	@echo "uaccess_fixup.c matches uaccess_fixup.lean"
	$(WGEN) | diff -u uaccess_wrap.c -
	@echo "uaccess_wrap.c matches uaccess_wrap.lean"
	$(EGEN) | diff -u entry.S -
	@echo "entry.S matches entry.lean"
	$(RGEN) | diff -u sigreturn.c -
	@echo "sigreturn.c matches sigreturn.lean"
	$(TGEN) | diff -u trap.c -
	@echo "trap.c matches trap.lean"

clean:
	rm -f intr.o intr.c.tmp fpu.c.tmp uaccess_site.S.tmp entry.S.tmp sigframe.o sigframe.c.tmp uaccess_fixup.o uaccess_fixup.c.tmp uaccess_wrap.o uaccess_wrap.c.tmp sigreturn.o sigreturn.c.tmp trap.c.tmp

.PHONY: all check clean stubs
