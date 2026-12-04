# Lockstep build for the terminal's line discipline: ldisc.lean with
# ldisc_ring.lean, ldisc_input.lean and ldisc_take.lean is proved, then
# ldisc.c is emitted from it and checked; ldisc_lock.lean, the same
# under the terminal's lock on n CPUs, ldisc_real.lean, with the
# lock's real bodies, and ldisc_tso.lean, under x86-TSO, are proof
# only: the last imports the others and is named in the lake build
# line, with ldisc_wait.lean, no lost wakeup around the discipline
# (it imports ldisc_ready.lean, when a read becomes possible, on the
# specification; ldisc_wait_sim.lean is its simulator, run by hand),
# and with ldisc_sig.lean, the keyboard's signals on the specification;
# and with ldisc_lend.lean, ldisc_real.lean's theorems of the program
# with the LENDING lock's bodies inlined (PEB-1099, S4b).
# tty_io.lean (over tty_lockA.lean, the lock alone) is tty_input, a
# byte's entry; tty_rw.lean (over tty_lockF.lean, the lock as a flat
# program) is tty_input, tty_read, tty_poll, tty_ioctl and tty_write
# in one program; the five are emitted as tty_io.c by tty_io_gen.lean.
# tty.c, the output and the primitives the emitted entries call, is
# trusted C built by the root Makefile's pattern rule.
# tty_rw_wait.lean, proof only and named in the lake build line, is no
# lost wakeup of that program; tty_rw_sim.lean is its simulator (the
# events counted), the tty_rw_sim executable, run by hand and by
# tools/sim_mutate.py, never by make; tty_rw_reach.lean, proof only and named
# likewise, is a schedule on which a reader of it comes to wait;
# ldisc_set.lean, proof only and named likewise, is that new settings
# are the settings asked for; tty_rw_res.lean, proof only and named
# likewise, is what the calls return and leave (tty_ioctl's dispatch,
# the flushes, poll, write, read, the signal after a byte).
# ldisc_sim.lean is the simulator, run by hand.
ROOT := ../..
include $(ROOT)/mk/flags.mk

# One recipe at a time, under -j too: two lake processes must not run
# at once in one workspace (lake has no lock), and check reads the
# files the rules above write.
.NOTPARALLEL:

GEN   := $(ROOT)/.lake/build/bin/ldisc_gen
GENIO := $(ROOT)/.lake/build/bin/tty_io_gen
MODEL := $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean \
         $(ROOT)/model/Seq.lean $(ROOT)/model/SeqRegion.lean $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain

all: ldisc.o tty_io.o

$(GEN): ldisc.lean ldisc_ring.lean ldisc_input.lean ldisc_take.lean ldisc_latch.lean ldisc_lock.lean \
        ldisc_real.lean ldisc_lend.lean $(ROOT)/concurrency/adaptive_lending.lean $(ROOT)/model/CallAt.lean \
        ldisc_tso.lean ldisc_ready.lean ldisc_wait.lean ldisc_sig.lean ldisc_gen.lean \
        $(MODEL) $(ROOT)/model/Refine.lean $(ROOT)/model/DRF.lean \
        $(ROOT)/concurrency/adaptive.lean $(ROOT)/concurrency/adaptive_spec.lean
	cd $(ROOT) && $(LAKE) build ldisc_gen devices.tty.ldisc_tso devices.tty.ldisc_wait devices.tty.ldisc_sig devices.tty.ldisc_lend

$(GENIO): tty_io.lean tty_lockA.lean tty_lockF.lean tty_rw.lean tty_rw_wait.lean tty_rw_reach.lean ldisc_set.lean \
          tty_rw_res.lean \
          tty_io_gen.lean $(GEN) $(ROOT)/model/Wait.lean
	cd $(ROOT) && $(LAKE) build tty_io_gen devices.tty.tty_rw_wait devices.tty.tty_rw_reach devices.tty.ldisc_set \
	  devices.tty.tty_rw_res

ldisc.c: $(GEN)
	$(GEN) > $@.tmp && mv $@.tmp $@

tty_io.c: $(GENIO)
	$(GENIO) > $@.tmp && mv $@.tmp $@

tty_io.o: tty_io.c tty_io_prims.h ldisc.h tty.h $(ROOT)/concurrency/adaptive.h $(ROOT)/files/vfs.h \
          $(ROOT)/scheduler/sleepq.h $(ROOT)/syscall/syscall.h
	$(CC) $(CFLAGS) -c $< -o $@

ldisc.o: ldisc.c ldisc.h ldisc_prims.h tty.h $(ROOT)/syscall/syscall.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(GEN) $(GENIO)
	$(GEN) | diff -u ldisc.c -
	@echo "ldisc.c matches ldisc.lean"
	$(GENIO) | diff -u tty_io.c -
	@echo "tty_io.c matches tty_io.lean"

clean:
	rm -f ldisc.o ldisc.c.tmp tty_io.o tty_io.c.tmp

.PHONY: all check clean
