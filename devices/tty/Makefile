# Lockstep build for the terminal's line discipline: ldisc.lean with
# ldisc_ring.lean, ldisc_input.lean and ldisc_take.lean is proved, then
# ldisc.c is emitted from it and checked; ldisc_lock.lean, the same
# under the terminal's lock on n CPUs, ldisc_real.lean, with the
# lock's real bodies, and ldisc_tso.lean, under x86-TSO, are proof
# only: the last imports the others and is named in the lake build
# line, with ldisc_wait.lean, no lost wakeup around the discipline
# (it imports ldisc_ready.lean, when a read becomes possible, on the
# specification; ldisc_wait_sim.lean is its simulator, run by hand),
# and with ldisc_sig.lean, the keyboard's signals on the specification.
# tty.c, the lock, the sleep
# and the ioctls around it, is trusted C built by the root Makefile's
# pattern rule. ldisc_sim.lean is the simulator, run by hand.
ROOT := ../..
include $(ROOT)/mk/flags.mk

GEN   := $(ROOT)/.lake/build/bin/ldisc_gen
MODEL := $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean \
         $(ROOT)/model/Seq.lean $(ROOT)/model/SeqRegion.lean $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain

all: ldisc.o

$(GEN): ldisc.lean ldisc_ring.lean ldisc_input.lean ldisc_take.lean ldisc_lock.lean ldisc_real.lean \
        ldisc_tso.lean ldisc_ready.lean ldisc_wait.lean ldisc_sig.lean ldisc_gen.lean \
        $(MODEL) $(ROOT)/model/Refine.lean $(ROOT)/model/DRF.lean \
        $(ROOT)/concurrency/adaptive.lean $(ROOT)/concurrency/adaptive_spec.lean
	cd $(ROOT) && $(LAKE) build ldisc_gen devices.tty.ldisc_tso devices.tty.ldisc_wait devices.tty.ldisc_sig

ldisc.c: $(GEN)
	$(GEN) > $@.tmp && mv $@.tmp $@

ldisc.o: ldisc.c ldisc.h ldisc_prims.h tty.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(GEN)
	$(GEN) | diff -u ldisc.c -
	@echo "ldisc.c matches ldisc.lean"

clean:
	rm -f ldisc.o ldisc.c.tmp

.PHONY: all check clean
