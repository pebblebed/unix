# Lockstep build for the scheduler's proved modules: prove, emit,
# compile. Four modules emit C: the wake list, the run queue, the loop
# (loop.lean -> loop.c: schedule and sched_finish) and the sleep queues
# (sleepq.lean -> sleepq.c). sched.c is the trusted glue around them and
# is built by the root Makefile. The run queue's proofs are modules
# beside its program (runqueue2.lean: the invariant, a theorem a pc,
# the theorems, the section bound, the x86-TSO form) and are named in
# the run queue's lake build line through runqueue_gen's imports;
# wakelist_tso.lean likewise (the wake list
# under x86-TSO, model/Wait.lean), wakelist_irq.lean (the wake list
# under interrupts) and wakelist_tso_irq.lean (both at once, a stub on
# its CPU's store buffer, model/TSOIrq.lean; it imports the other two),
# in the wake list's.
# The 7b and 7e modules are proof only too (the loop proved of the
# real run queue and wake list: loop_bound, fifo, whole_defs, whole2,
# whole2_j, whole2_w, whole2_r, whole2_thm; its bounds: whole2_live;
# that program under x86-TSO: loop_tso2, on model/Switch.lean; what
# brings a CPU to schedule: loop_irq2, over model/Pace.lean; the root
# liveness guarantee: root_live2; starvation freedom among peers:
# root_fair2; the reschedule interrupt: loop_ipi2; the requeue beside
# the loop, row B1b: whole2_jf, whole2_rf, whole2_df, whole2_qa,
# whole2_qp, whole2_qs, whole2_q; the liveness guarantees of that
# joined system, over model/Actors.lean: whole2_ql, whole2_qt,
# whole2_qv, whole2_qf) and are named in
# the loop's lake build line.
# The third family (PLAN.md, X12b) is the kernel's since 2026-11-16:
# the batched wake list (wakebatch.lean with its cap, interrupt and
# x86-TSO modules; wakebatch_gen prints wakelist.c) on the wake list's
# lake build line, and the loop over it (whole3.lean and the modules
# of the second family's names over it, loop_irq3, loop_ipi3,
# loop_tso3, root_live3, root_fair3, whole3_pass) on the loop's. The
# second family (whole2*.lean and the modules named above, the
# whole-list drain's) is still built and is of no program the kernel
# runs; its deletion is left (PLAN.md, X12b, "What is left").
ROOT   := ..
include $(ROOT)/mk/flags.mk

# One recipe at a time, under -j too: two lake processes must not run
# at once in one workspace (lake has no lock), and check reads the
# files the rules above write.
.NOTPARALLEL:

WAKE_GEN := $(ROOT)/.lake/build/bin/wakebatch_gen
RQ_GEN   := $(ROOT)/.lake/build/bin/runqueue_gen
LOOP_GEN := $(ROOT)/.lake/build/bin/loop_gen
SQ_GEN   := $(ROOT)/.lake/build/bin/sleepq_gen
SQ_LEAN  := sleepq.lean sleepq_frame.lean sleepq_list.lean sleepq_data.lean sleepq_step.lean sleepq_w1.lean sleepq_w2.lean \
            sleepq_w3.lean sleepq_inv.lean sleepq_tso.lean sleepq_wakers.lean sleepq_gen.lean \
            sleepq_cap.lean sleepq_kick.lean $(ROOT)/threads/threads_max.lean
MODEL    := $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean $(ROOT)/model/Chain.lean $(ROOT)/model/Cut.lean $(ROOT)/model/Frame.lean \
            $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain

all: wakelist.o runqueue.o loop.o sleepq.o

$(WAKE_GEN): wakelist.lean wakelist_tso.lean wakelist_irq.lean wakelist_tso_irq.lean wakelist_gen.lean \
             wakelist_cap.lean $(ROOT)/threads/threads_max.lean \
             wakebatch.lean wakebatch_cap.lean wakebatch_irq.lean wakebatch_gen.lean \
             wakebatch_tso.lean wakebatch_tso_irq.lean \
             $(ROOT)/model/TSO.lean $(ROOT)/model/DRF.lean $(ROOT)/model/Lag.lean \
             $(ROOT)/model/Wait.lean $(ROOT)/model/TSOIrq.lean $(ROOT)/model/Tactics.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build wakelist_gen scheduler.wakelist_tso_irq scheduler.wakelist_cap \
	  wakebatch_gen scheduler.wakebatch_cap scheduler.wakebatch_tso_irq

$(RQ_GEN): runqueue_gen.lean runqueue2.lean runqueue2_inv.lean runqueue2_lem.lean runqueue2_loc.lean \
           runqueue2_lock.lean runqueue2_fr.lean runqueue2_w.lean runqueue2_st.lean runqueue2_q.lean \
           runqueue2_qs.lean runqueue2_thm.lean runqueue2_bound.lean runqueue2_h.lean runqueue2_tso.lean \
           runqueue2_zero.lean dlist.lean $(ROOT)/model/Progress.lean $(ROOT)/model/Sim.lean \
           $(ROOT)/concurrency/corelock.lean $(ROOT)/model/Havoc.lean \
           $(ROOT)/model/TSO.lean $(ROOT)/model/DRF.lean $(ROOT)/model/Lag.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build runqueue_gen scheduler.runqueue2_bound scheduler.runqueue2_tso scheduler.runqueue2_zero scheduler.dlist

LOOP_LEAN := loop.lean loop_tac.lean loop_w1.lean loop_w2.lean loop_w3.lean loop_w4.lean loop_w5.lean \
             loop_w6.lean loop_w7.lean loop_w8.lean loop_w9.lean loop_w10.lean loop_w11.lean loop_w12.lean \
             loop_step.lean
SIM_LEAN := loop_bound.lean fifo.lean whole_defs.lean \
            whole2.lean whole2_w.lean whole2_j.lean whole2_r.lean whole2_thm.lean \
            whole2_cap.lean $(ROOT)/threads/threads_max.lean \
            whole2_live.lean loop_irq2.lean root_live2.lean root_fair2.lean loop_ipi2.lean loop_tso2.lean whole2_live_tso.lean \
            whole2_dw.lean whole2_d.lean dlist.lean whole2_jf.lean whole2_rf.lean \
            whole2_df.lean whole2_qa.lean whole2_qp.lean whole2_qs.lean whole2_q.lean \
            whole2_ql.lean whole2_qt.lean whole2_qv.lean whole2_qf.lean \
            whole3.lean whole3_w.lean whole3_j.lean whole3_r.lean whole3_thm.lean whole3_cap.lean \
            whole3_live.lean whole3_live_tso.lean whole3_dw.lean whole3_d.lean whole3_df.lean \
            whole3_jf.lean whole3_rf.lean whole3_qa.lean whole3_qp.lean whole3_qs.lean whole3_q.lean \
            whole3_ql.lean whole3_qt.lean whole3_qv.lean whole3_qf.lean whole3_pass.lean \
            loop_irq3.lean loop_ipi3.lean loop_tso3.lean root_live3.lean root_fair3.lean

$(LOOP_GEN): $(LOOP_LEAN) loop_gen.lean $(SIM_LEAN) runqueue2.lean wakelist.lean \
             $(ROOT)/threads/thread.lean $(ROOT)/model/Tactics.lean $(ROOT)/model/Refine.lean \
             $(ROOT)/model/Sim.lean $(ROOT)/model/Lag.lean $(ROOT)/model/Progress.lean \
             $(ROOT)/model/Count.lean $(ROOT)/model/TSO.lean $(ROOT)/model/DRF.lean \
             $(ROOT)/model/Switch.lean $(ROOT)/model/SwitchRun.lean $(ROOT)/model/Pace.lean \
             $(ROOT)/model/Actors.lean $(MODEL) \
             $(wildcard $(ROOT)/arch/x86_64/hal/fpu_defer*.lean) $(ROOT)/arch/x86_64/hal/fpu_lazy.lean
	cd $(ROOT) && $(LAKE) build loop_gen scheduler.whole2_thm scheduler.whole2_live \
	  scheduler.root_fair2 scheduler.loop_ipi2 scheduler.loop_tso2 scheduler.whole2_live_tso scheduler.whole2_d \
	  scheduler.whole2_jf scheduler.whole2_rf scheduler.whole2_q scheduler.whole2_qf \
	  scheduler.whole2_cap \
	  scheduler.whole3_live_tso scheduler.loop_tso3 scheduler.root_fair3 scheduler.whole3_q \
	  scheduler.whole3_d scheduler.whole3_pass scheduler.whole3_cap scheduler.whole3_qf

$(SQ_GEN): $(SQ_LEAN) $(ROOT)/concurrency/corelock.lean $(ROOT)/model/Tactics.lean $(ROOT)/model/Count.lean \
           $(ROOT)/model/TSO.lean $(ROOT)/model/DRF.lean $(ROOT)/model/Lag.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build sleepq_gen scheduler.sleepq_tso scheduler.sleepq_wakers scheduler.sleepq_cap scheduler.sleepq_kick

wakelist.c: $(WAKE_GEN)
	$(WAKE_GEN) > $@.tmp && mv $@.tmp $@

runqueue.c: $(RQ_GEN)
	$(RQ_GEN) > $@.tmp && mv $@.tmp $@

loop.c: $(LOOP_GEN)
	$(LOOP_GEN) > $@.tmp && mv $@.tmp $@

sleepq.c: $(SQ_GEN)
	$(SQ_GEN) > $@.tmp && mv $@.tmp $@

wakelist.o: wakelist.c wakelist.h wakelist_prims.h $(ROOT)/threads/thread.h
	$(CC) $(CFLAGS) -c $< -o $@

runqueue.o: runqueue.c runqueue.h runqueue_prims.h $(ROOT)/threads/thread.h \
            $(ROOT)/concurrency/corelock.h
	$(CC) $(CFLAGS) -c $< -o $@

loop.o: loop.c loop_prims.h sched.h ccb.h sleepq.h runqueue.h wakelist.h \
        $(ROOT)/threads/thread.h $(ROOT)/concurrency/corelock.h $(ROOT)/arch/x86_64/hal/fpu.h
	$(CC) $(CFLAGS) -c $< -o $@

sleepq.o: sleepq.c sleepq.h sleepq_prims.h sched.h ccb.h $(ROOT)/threads/thread.h $(ROOT)/concurrency/corelock.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(WAKE_GEN) $(RQ_GEN) $(LOOP_GEN) $(SQ_GEN)
	$(WAKE_GEN) | diff -u wakelist.c -
	@echo "wakelist.c matches wakebatch.lean"
	$(RQ_GEN) | diff -u runqueue.c -
	@echo "runqueue.c matches runqueue2.lean"
	$(LOOP_GEN) | diff -u loop.c -
	@echo "loop.c matches loop.lean"
	$(SQ_GEN) | diff -u sleepq.c -
	@echo "sleepq.c matches sleepq.lean"

clean:
	rm -f wakelist.o wakelist.c.tmp runqueue.o runqueue.c.tmp loop.o loop.c.tmp sleepq.o sleepq.c.tmp

.PHONY: all check clean
