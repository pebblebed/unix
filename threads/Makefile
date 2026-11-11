# Lockstep build for the thread state machine and the thread lifetime
# (thread_exit, thread_reap): prove, emit, compile. thread_tso.lean is
# proof only (the TSO form, model/Lag.lean) and is named in the lake
# build line; thread_life_gen imports thread_life_thm, the lifetime
# theorems, over thread_life, _inv and _step and scheduler/loop_step.
# thread_wakers, _step and _thm are proof only (the wakers' discipline
# and the join) and are named in the lake build line.
ROOT   := ..
include $(ROOT)/mk/flags.mk

GEN := $(ROOT)/.lake/build/bin/thread_gen
LGEN := $(ROOT)/.lake/build/bin/thread_life_gen

all: thread.o thread_life.o

$(GEN): thread.lean thread_tso.lean thread_gen.lean $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean \
        $(ROOT)/model/Sem.lean $(ROOT)/model/TSO.lean $(ROOT)/model/DRF.lean $(ROOT)/model/Lag.lean \
        $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && $(LAKE) build thread_gen threads.thread_tso

$(LGEN): thread_life.lean thread_life_inv.lean thread_life_step.lean thread_life_thm.lean \
         thread_life_gen.lean thread_wakers.lean thread_wakers_step.lean thread_wakers_thm.lean \
         $(ROOT)/scheduler/loop.lean $(ROOT)/scheduler/loop_step.lean \
         $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean \
         $(ROOT)/model/Refine.lean $(ROOT)/model/Sim.lean $(ROOT)/model/Chain.lean \
         $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && $(LAKE) build thread_life_gen threads.thread_wakers_thm

thread.c: $(GEN)
	$(GEN) > $@.tmp && mv $@.tmp $@

thread_life.c: $(LGEN)
	$(LGEN) > $@.tmp && mv $@.tmp $@

thread.o: thread.c thread.h thread_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

thread_life.o: thread_life.c thread.h thread_prims.h thread_life_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(GEN) $(LGEN)
	$(GEN) | diff -u thread.c -
	@echo "thread.c matches thread.lean"
	$(LGEN) | diff -u thread_life.c -
	@echo "thread_life.c matches thread_life.lean"

clean:
	rm -f thread.o thread.c.tmp thread_life.o thread_life.c.tmp

.PHONY: all check clean
