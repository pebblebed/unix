# Lockstep build for the thread state machine and the thread lifetime
# (thread_exit, thread_reap): prove, emit, compile. thread_tso.lean is
# proof only (the TSO form, model/Lag.lean) and is named in the lake
# build line; thread_life_gen imports thread_life_thm, the lifetime
# theorems, over thread_life, _inv and _step and scheduler/loop_step.
# thread_wakers, _step and _thm are proof only (the wakers' discipline
# and the join) and are named in the lake build line, as is
# thread_exit_bound (thread_exit to its call of schedule a straight
# line, in thread_life.lean's program and in life2.lean's). The thread
# cache (thread_alloc.lean -> thread_alloc.c: the cache's list under
# the core lock, thread_alloc and thread_free) likewise, with the
# proof-only thread_alloc_tso named in its lake build line;
# thread_alloc_unit.c is its trusted half.
ROOT   := ..
include $(ROOT)/mk/flags.mk

# One recipe at a time, under -j too: two lake processes must not run
# at once in one workspace (lake has no lock), and check reads the
# files the rules above write.
.NOTPARALLEL:

GEN := $(ROOT)/.lake/build/bin/thread_gen
LGEN := $(ROOT)/.lake/build/bin/thread_life_gen
AGEN := $(ROOT)/.lake/build/bin/thread_alloc_gen

all: thread.o thread_life.o thread_alloc.o thread_alloc_unit.o

$(GEN): thread.lean thread_tso.lean thread_gen.lean $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean \
        $(ROOT)/model/Sem.lean $(ROOT)/model/TSO.lean $(ROOT)/model/DRF.lean $(ROOT)/model/Lag.lean \
        $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && $(LAKE) build thread_gen threads.thread_tso

# life2.lean is proof-only (a thread's making and its end in
# scheduler/whole3.lean's program, over thread_life.lean's and
# thread_alloc.lean's statements and arch/x86_64/hal/fpu_loop.lean)
# and is built here by name, as is life2_queue.lean (the run queues'
# clause of the lifetime theorem), which imports life2_thm.lean (the
# lifetime theorems of that program with no discipline assumed) and
# through it the rest: life2_inv.lean (the key of the lifetime invariant, over
# thread_life_inv.lean), life2_sched.lean (the scheduler's facts at
# this program's pcs), life2_at.lean and life2_frame.lean, life2_cache
# .lean (the thread cache's lock), life2_tok*.lean (the token and its
# step theorem) and life2_step*.lean (the lifetime invariant's). So is
# arch/x86_64/hal/fpu_life.lean, the floating-point invariant of that
# program, which imports life2_thm.lean. And life2_tso.lean, those
# theorems under x86-TSO, which imports life2_tso_stab.lean (the
# bridge of a comparison program), life2_tso_thm.lean (its theorems)
# and life2_tso_prog.lean (the program and its invariants); and
# arch/x86_64/hal/fpu_life_tso.lean, fpu_life.lean's under x86-TSO,
# which imports life2_tso.lean.
$(LGEN): thread_life.lean thread_life_inv.lean thread_life_step.lean thread_life_thm.lean \
         life2.lean life2_inv.lean life2_sched.lean life2_at.lean life2_frame.lean \
         life2_cache.lean life2_tok.lean life2_tok_tac.lean life2_tok_w1.lean \
         life2_tok_w2.lean life2_tok_step.lean life2_step_tac.lean life2_step_w1.lean \
         life2_step_w2.lean life2_step.lean life2_thm.lean life2_queue.lean \
         life2_tso_prog.lean life2_tso_thm.lean life2_tso_stab.lean life2_tso.lean \
         $(ROOT)/model/Switch.lean \
         thread_alloc.lean $(ROOT)/scheduler/whole3.lean \
         $(ROOT)/scheduler/loop_tso3.lean $(ROOT)/arch/x86_64/hal/fpu_loop.lean \
         $(ROOT)/arch/x86_64/hal/fpu_life.lean \
         $(ROOT)/arch/x86_64/hal/fpu_life_tso.lean \
         thread_life_gen.lean thread_wakers.lean thread_wakers_step.lean thread_wakers_thm.lean \
         thread_exit_bound.lean \
         $(ROOT)/scheduler/loop.lean $(ROOT)/scheduler/loop_step.lean \
         $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean \
         $(ROOT)/model/Refine.lean $(ROOT)/model/Sim.lean $(ROOT)/model/Chain.lean \
         $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && $(LAKE) build thread_life_gen threads.thread_wakers_thm threads.life2 \
	  threads.thread_exit_bound \
	  threads.life2_queue threads.life2_tso arch.x86_64.hal.fpu_life \
	  arch.x86_64.hal.fpu_life_tso

$(AGEN): thread_alloc.lean thread_alloc_list.lean thread_alloc_inv.lean thread_alloc_step.lean \
         thread_alloc_tso.lean thread_alloc_cap.lean threads_max.lean thread_alloc_gen.lean \
         $(ROOT)/concurrency/corelock.lean $(ROOT)/model/Count.lean $(ROOT)/model/Progress.lean \
         $(ROOT)/model/DRF.lean \
         $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean \
         $(ROOT)/model/Chain.lean $(ROOT)/model/Tactics.lean \
         $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && $(LAKE) build thread_alloc_gen threads.thread_alloc_tso

thread_alloc.c: $(AGEN)
	$(AGEN) > $@.tmp && mv $@.tmp $@

thread.c: $(GEN)
	$(GEN) > $@.tmp && mv $@.tmp $@

thread_life.c: $(LGEN)
	$(LGEN) > $@.tmp && mv $@.tmp $@

thread.o: thread.c thread.h thread_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

thread_life.o: thread_life.c thread.h thread_prims.h thread_life_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

thread_alloc.o: thread_alloc.c thread.h thread_alloc_prims.h $(ROOT)/concurrency/corelock.h
	$(CC) $(CFLAGS) -c $< -o $@

thread_alloc_unit.o: thread_alloc_unit.c thread.h thread_prims.h thread_life_prims.h \
                     thread_alloc_prims.h $(ROOT)/concurrency/corelock.h \
                     $(ROOT)/scheduler/ccb.h $(ROOT)/scheduler/sched.h $(ROOT)/concurrency/turnstile.h \
                     $(ROOT)/memory_management/slab_alloc/slab.h \
                     $(ROOT)/memory_management/page_alloc/frame.h $(ROOT)/vm/kstack.h \
                     $(ROOT)/time/callout.h $(ROOT)/arch/x86_64/hal/intr.h $(ROOT)/lib/string.h \
                     $(ROOT)/lib/panic.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(GEN) $(LGEN) $(AGEN)
	$(GEN) | diff -u thread.c -
	@echo "thread.c matches thread.lean"
	$(LGEN) | diff -u thread_life.c -
	@echo "thread_life.c matches thread_life.lean"
	$(AGEN) | diff -u thread_alloc.c -
	@echo "thread_alloc.c matches thread_alloc.lean"

clean:
	rm -f thread.o thread.c.tmp thread_life.o thread_life.c.tmp thread_alloc.o thread_alloc.c.tmp \
	      thread_alloc_unit.o

.PHONY: all check clean
