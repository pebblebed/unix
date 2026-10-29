# Lockstep build for the scheduler's proved modules: prove, emit,
# compile. Two modules emit C: the wake list and the run queue. The
# loop (loop.lean, proof 3c phase 1) is proved but not yet emitted;
# sched.c stays hand-written until phase 2.
ROOT   := ..
include $(ROOT)/mk/flags.mk

WAKE_GEN := $(ROOT)/.lake/build/bin/wakelist_gen
RQ_GEN   := $(ROOT)/.lake/build/bin/runqueue_gen
MODEL    := $(ROOT)/model/Lang.lean $(ROOT)/model/Sem.lean $(ROOT)/model/Chain.lean \
            $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain

all: wakelist.o runqueue.o .loop.proved

$(WAKE_GEN): wakelist.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build wakelist_gen

$(RQ_GEN): runqueue.lean $(ROOT)/concurrency/corelock.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build runqueue_gen


.loop.proved: loop.lean $(ROOT)/threads/thread.lean $(ROOT)/model/Tactics.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build scheduler.loop
	touch $@

wakelist.c: $(WAKE_GEN)
	$(WAKE_GEN) > $@.tmp && mv $@.tmp $@

runqueue.c: $(RQ_GEN)
	$(RQ_GEN) > $@.tmp && mv $@.tmp $@

wakelist.o: wakelist.c wakelist.h wakelist_prims.h $(ROOT)/threads/thread.h
	$(CC) $(CFLAGS) -c $< -o $@

runqueue.o: runqueue.c runqueue.h runqueue_prims.h $(ROOT)/threads/thread.h \
            $(ROOT)/concurrency/corelock.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(WAKE_GEN) $(RQ_GEN)
	$(WAKE_GEN) | diff -u wakelist.c -
	@echo "wakelist.c matches wakelist.lean"
	$(RQ_GEN) | diff -u runqueue.c -
	@echo "runqueue.c matches runqueue.lean"

clean:
	rm -f wakelist.o wakelist.c.tmp runqueue.o runqueue.c.tmp .loop.proved

.PHONY: all check clean
