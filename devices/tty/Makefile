# Lockstep build for the terminal's line discipline: ldisc.lean with
# ldisc_ring.lean, ldisc_input.lean and ldisc_take.lean is proved, then
# ldisc.c is emitted from it and checked; ldisc_lock.lean, the same
# under the terminal's lock on n CPUs, is proof only and named in the
# lake build line. tty.c, the lock, the sleep
# and the ioctls around it, is trusted C built by the root Makefile's
# pattern rule. ldisc_sim.lean is the simulator, run by hand.
ROOT := ../..
include $(ROOT)/mk/flags.mk

GEN   := $(ROOT)/.lake/build/bin/ldisc_gen
MODEL := $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean \
         $(ROOT)/model/Seq.lean $(ROOT)/model/SeqRegion.lean $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain

all: ldisc.o

$(GEN): ldisc.lean ldisc_ring.lean ldisc_input.lean ldisc_take.lean ldisc_lock.lean ldisc_gen.lean \
        $(MODEL) $(ROOT)/concurrency/adaptive.lean $(ROOT)/concurrency/adaptive_spec.lean
	cd $(ROOT) && $(LAKE) build ldisc_gen devices.tty.ldisc_lock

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
