# Lockstep build for the scheduler's proved modules: prove, emit,
# compile. Three modules emit C: the wake list, the run queue and the
# loop (loop.lean -> loop.c: schedule and sched_finish). sched.c is the
# trusted glue around them and is built by the root Makefile.
ROOT   := ..
include $(ROOT)/mk/flags.mk

WAKE_GEN := $(ROOT)/.lake/build/bin/wakelist_gen
RQ_GEN   := $(ROOT)/.lake/build/bin/runqueue_gen
LOOP_GEN := $(ROOT)/.lake/build/bin/loop_gen
MODEL    := $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean $(ROOT)/model/Chain.lean \
            $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain

all: wakelist.o runqueue.o loop.o

$(WAKE_GEN): wakelist.lean wakelist_gen.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build wakelist_gen

$(RQ_GEN): runqueue.lean runqueue_gen.lean $(ROOT)/concurrency/corelock.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build runqueue_gen

$(LOOP_GEN): loop.lean loop_step.lean loop_gen.lean $(ROOT)/threads/thread.lean $(ROOT)/model/Tactics.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build loop_gen

wakelist.c: $(WAKE_GEN)
	$(WAKE_GEN) > $@.tmp && mv $@.tmp $@

runqueue.c: $(RQ_GEN)
	$(RQ_GEN) > $@.tmp && mv $@.tmp $@

loop.c: $(LOOP_GEN)
	$(LOOP_GEN) > $@.tmp && mv $@.tmp $@

wakelist.o: wakelist.c wakelist.h wakelist_prims.h $(ROOT)/threads/thread.h
	$(CC) $(CFLAGS) -c $< -o $@

runqueue.o: runqueue.c runqueue.h runqueue_prims.h $(ROOT)/threads/thread.h \
            $(ROOT)/concurrency/corelock.h
	$(CC) $(CFLAGS) -c $< -o $@

loop.o: loop.c loop_prims.h sched.h ccb.h sleepq.h runqueue.h wakelist.h \
        $(ROOT)/threads/thread.h $(ROOT)/concurrency/corelock.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(WAKE_GEN) $(RQ_GEN) $(LOOP_GEN)
	$(WAKE_GEN) | diff -u wakelist.c -
	@echo "wakelist.c matches wakelist.lean"
	$(RQ_GEN) | diff -u runqueue.c -
	@echo "runqueue.c matches runqueue.lean"
	$(LOOP_GEN) | diff -u loop.c -
	@echo "loop.c matches loop.lean"

clean:
	rm -f wakelist.o wakelist.c.tmp runqueue.o runqueue.c.tmp loop.o loop.c.tmp

.PHONY: all check clean
