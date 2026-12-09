# Lockstep build for the scheduler's proved modules: prove, emit,
# compile. Four modules emit C: the wake list, the run queue, the loop
# (loop.lean -> loop.c: schedule and sched_finish) and the sleep queues
# (sleepq.lean -> sleepq.c). sched.c is the trusted glue around them and
# is built by the root Makefile. The run queue's proofs are modules
# beside its program (runqueue2.lean: the invariant, a theorem a pc,
# the theorems, the section bound, the x86-TSO form) and are named in
# the run queue's lake build line through runqueue_gen's imports.
# The wake list is wakebatch.lean's, the drain in batches (PLAN.md,
# X12b; wakebatch_gen prints wakelist.c), and its proof modules are
# on the wake list's lake build line: wakebatch_tso.lean (under
# x86-TSO, model/Wait.lean), wakebatch_irq.lean (under interrupts),
# wakebatch_tso_irq.lean (both at once, a stub on its CPU's store
# buffer, model/TSOIrq.lean; it imports the other two) and
# wakebatch_cap.lean. wakelist.lean, the whole-list drain's program,
# stays for whole_defs.lean, which builds the loop's calls from its
# push.
# The 7b and 7e modules are proof only too (the loop proved of the
# real run queue and wake list: loop_bound, fifo, whole_defs, whole3,
# whole3_j, whole3_w, whole3_r, whole3_thm; its bounds: whole3_live;
# the passes a listed thread waits: whole3_pass; that program under
# x86-TSO: loop_tso3 and whole3_live_tso, on model/Switch.lean; what
# brings a CPU to schedule: loop_irq3, over model/Pace.lean; the root
# liveness guarantee: root_live3; starvation freedom among peers:
# root_fair3; the reschedule interrupt: loop_ipi3; the requeue beside
# the loop, row B1b: whole3_jf, whole3_rf, whole3_df, whole3_qa,
# whole3_qp, whole3_qs, whole3_q; the liveness guarantees of that
# joined system, over model/Actors.lean: whole3_ql, whole3_qt,
# whole3_qv, whole3_qf; the cap: whole3_cap) and are named in the
# loop's lake build line. The second family, whole2*.lean and its
# loop_irq2 to root_fair2, the whole-list drain's, was deleted in
# X12g.
ROOT   := ..
include $(ROOT)/mk/flags.mk

# One recipe at a time, under -j too: two lake processes must not run
# at once in one workspace (lake has no lock), and check reads the
# files the rules above write.
.NOTPARALLEL:

WAKE_GEN := $(ROOT)/.lake/build/bin/wakebatch_gen
RQ_GEN   := $(ROOT)/.lake/build/bin/runqueue_gen
RQ3_GEN  := $(ROOT)/.lake/build/bin/runqueue3_gen
LOOP_GEN := $(ROOT)/.lake/build/bin/loop_gen
SQ_GEN   := $(ROOT)/.lake/build/bin/sleepq_gen
SQ_LEAN  := sleepq.lean sleepq_frame.lean sleepq_list.lean sleepq_data.lean sleepq_step.lean sleepq_w1.lean sleepq_w2.lean \
            sleepq_w3.lean sleepq_inv.lean sleepq_tso.lean sleepq_wakers.lean sleepq_gen.lean \
            sleepq_cap.lean sleepq_same.lean sleepq_count.lean sleepq_kick.lean $(ROOT)/threads/threads_max.lean
MODEL    := $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean $(ROOT)/model/Chain.lean $(ROOT)/model/Cut.lean $(ROOT)/model/Frame.lean \
            $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain

all: wakelist.o runqueue.o runqueue3.o loop.o sleepq.o

$(WAKE_GEN): $(ROOT)/threads/threads_max.lean \
             wakebatch.lean wakebatch_cap.lean wakebatch_irq.lean wakebatch_gen.lean \
             wakebatch_tso.lean wakebatch_tso_irq.lean \
             $(ROOT)/model/TSO.lean $(ROOT)/model/DRF.lean $(ROOT)/model/Lag.lean \
             $(ROOT)/model/Wait.lean $(ROOT)/model/TSOIrq.lean $(ROOT)/model/Tactics.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build wakebatch_gen scheduler.wakebatch_cap scheduler.wakebatch_tso_irq

$(RQ_GEN): runqueue_gen.lean runqueue2.lean runqueue2_inv.lean runqueue2_lem.lean runqueue2_loc.lean \
           runqueue2_lock.lean runqueue2_fr.lean runqueue2_w.lean runqueue2_st.lean runqueue2_q.lean \
           runqueue2_qs.lean runqueue2_thm.lean runqueue2_bound.lean runqueue2_h.lean runqueue2_tso.lean \
           runqueue2_zero.lean dlist.lean $(ROOT)/model/Progress.lean $(ROOT)/model/Sim.lean \
           $(ROOT)/concurrency/corelock.lean $(ROOT)/model/Havoc.lean \
           $(ROOT)/model/TSO.lean $(ROOT)/model/DRF.lean $(ROOT)/model/Lag.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build runqueue_gen scheduler.runqueue2_bound scheduler.runqueue2_tso scheduler.runqueue2_zero scheduler.dlist

# The run queue's third family (PLAN.md, G8o): the enqueue and the
# requeue that read a thread's level under the queue's lock, beside
# the second until whole3.lean is ported onto them. loop_mark3 is the
# marked CPU's bound, of the scheduler's loop; it is named here
# because it is this family's releaser it speaks of.
$(RQ3_GEN): runqueue3_gen.lean runqueue3.lean runqueue3_inv.lean runqueue3_lem.lean runqueue3_loc.lean \
            runqueue3_lock.lean runqueue3_fr.lean runqueue3_w.lean runqueue3_st.lean runqueue3_q.lean \
            runqueue3_qs.lean runqueue3_qstep.lean runqueue3_thm.lean runqueue3_lent.lean runqueue3_lent_step.lean \
            runqueue3_bound.lean runqueue3_tso.lean runqueue3_zero.lean runqueue3_mark.lean \
            loop_mark3.lean runqueue2.lean $(ROOT)/model/Progress.lean $(ROOT)/model/Sim.lean \
            $(ROOT)/concurrency/corelock.lean $(ROOT)/model/Tactics.lean $(ROOT)/model/TSORun.lean \
            $(ROOT)/model/TSO.lean $(ROOT)/model/DRF.lean $(ROOT)/model/Lag.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build runqueue3_gen scheduler.runqueue3_bound scheduler.runqueue3_tso \
	  scheduler.runqueue3_zero scheduler.runqueue3_mark scheduler.loop_mark3

LOOP_LEAN := loop.lean loop_tac.lean loop_w1.lean loop_w2.lean loop_w3.lean loop_w4.lean loop_w5.lean \
             loop_w6.lean loop_w7.lean loop_w8.lean loop_w9.lean loop_w10.lean loop_w11.lean loop_w12.lean \
             loop_step.lean
SIM_LEAN := loop_bound.lean fifo.lean whole_defs.lean \
            $(ROOT)/threads/threads_max.lean dlist.lean \
            whole4.lean whole4_bound.lean whole4_tickets.lean whole4_la.lean whole4_lt.lean whole4_lq.lean whole4_ln.lean whole4_ls.lean whole4_li.lean whole4_lw.lean whole4_lr.lean whole4_lo.lean whole4_lp.lean whole4_ly.lean whole4_lz.lean whole4_lv.lean whole4_lf.lean whole4_ll.lean whole4_lc.lean whole4_lx.lean whole4_le.lean whole4_lb.lean whole4_lk.lean whole4_w.lean whole4_lg.lean whole4_lj.lean whole4_lh.lean whole4_lu.lean whole4_lm.lean whole4_jf.lean whole4_jq.lean whole4_jg.lean whole4_jl.lean whole4_jw.lean whole4_jy.lean whole4_jr.lean whole4_js.lean whole4_jt.lean whole4_ju.lean whole4_jv.lean whole4_jx.lean whole4_jz.lean whole4_jn.lean whole4_jo.lean whole4_jc.lean whole4_jd.lean whole4_je.lean whole4_jp.lean whole4_jk.lean whole4_wait.lean whole4_checked.lean \
            whole4_r.lean whole4_thm.lean whole4_live.lean whole4_pass.lean \
            whole4_fair.lean whole4_live_tso.lean loop_irq4.lean loop_mark4.lean \
            loop_ipi4.lean loop_tso4.lean root_live4.lean whole4_prio.lean whole4_prio_from.lean \
            whole3.lean whole3_w.lean whole3_j.lean whole3_r.lean whole3_thm.lean whole3_cap.lean \
            whole3_live.lean whole3_live_tso.lean whole3_dw.lean whole3_d.lean whole3_df.lean \
            whole3_jf.lean whole3_rf.lean whole3_qa.lean whole3_qp.lean whole3_qs.lean whole3_q.lean \
            whole3_ql.lean whole3_qt.lean whole3_qv.lean whole3_qf.lean whole3_pass.lean \
            loop_irq3.lean loop_ipi3.lean loop_tso3.lean root_live3.lean root_fair3.lean

$(LOOP_GEN): $(LOOP_LEAN) loop_gen.lean $(SIM_LEAN) runqueue2.lean wakelist.lean wakebatch.lean \
             $(ROOT)/threads/thread.lean $(ROOT)/model/Tactics.lean $(ROOT)/model/Refine.lean \
             $(ROOT)/model/Sim.lean $(ROOT)/model/Lag.lean $(ROOT)/model/Progress.lean \
             $(ROOT)/model/Count.lean $(ROOT)/model/TSO.lean $(ROOT)/model/DRF.lean \
             $(ROOT)/model/Switch.lean $(ROOT)/model/SwitchRun.lean $(ROOT)/model/Pace.lean \
             $(ROOT)/model/Actors.lean $(MODEL) \
             $(ROOT)/concurrency/lockorder_bound.lean $(ROOT)/concurrency/lockorder_held.lean \
             $(ROOT)/concurrency/lockorder_cost.lean \
             $(wildcard $(ROOT)/arch/x86_64/hal/fpu_defer*.lean) $(ROOT)/arch/x86_64/hal/fpu_lazy.lean
	cd $(ROOT) && $(LAKE) build loop_gen \
	  scheduler.whole3_live_tso scheduler.loop_tso3 scheduler.root_fair3 scheduler.whole3_q \
	  scheduler.whole3_d scheduler.whole3_pass scheduler.whole3_cap scheduler.whole3_qf \
	  scheduler.whole4_checked scheduler.whole4_thm scheduler.whole4_pass \
	  scheduler.whole4_live_tso scheduler.loop_ipi4 scheduler.loop_mark4 scheduler.whole4_prio scheduler.whole4_prio_from \
	  scheduler.whole4_la scheduler.whole4_lt scheduler.whole4_lq scheduler.whole4_ln scheduler.whole4_ls scheduler.whole4_li scheduler.whole4_lw scheduler.whole4_lr scheduler.whole4_lo scheduler.whole4_lp scheduler.whole4_ly scheduler.whole4_lz scheduler.whole4_lv scheduler.whole4_lf scheduler.whole4_ll scheduler.whole4_lc scheduler.whole4_lx scheduler.whole4_le scheduler.whole4_lb scheduler.whole4_lk scheduler.whole4_w scheduler.whole4_lg scheduler.whole4_lj scheduler.whole4_lh scheduler.whole4_lu scheduler.whole4_lm scheduler.whole4_jf scheduler.whole4_jq scheduler.whole4_jg scheduler.whole4_jl scheduler.whole4_jw scheduler.whole4_jy scheduler.whole4_jr scheduler.whole4_js scheduler.whole4_jt scheduler.whole4_ju scheduler.whole4_jv scheduler.whole4_jx scheduler.whole4_jz scheduler.whole4_jn scheduler.whole4_jo scheduler.whole4_jc scheduler.whole4_jd scheduler.whole4_je scheduler.whole4_jp scheduler.whole4_jk

$(SQ_GEN): $(SQ_LEAN) $(ROOT)/concurrency/corelock.lean $(ROOT)/model/Tactics.lean $(ROOT)/model/Count.lean \
           $(ROOT)/model/TSO.lean $(ROOT)/model/DRF.lean $(ROOT)/model/Lag.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build sleepq_gen scheduler.sleepq_tso scheduler.sleepq_wakers scheduler.sleepq_cap scheduler.sleepq_kick scheduler.sleepq_count

wakelist.c: $(WAKE_GEN)
	$(WAKE_GEN) > $@.tmp && mv $@.tmp $@

runqueue.c: $(RQ_GEN)
	$(RQ_GEN) > $@.tmp && mv $@.tmp $@

runqueue3.c: $(RQ3_GEN)
	$(RQ3_GEN) > $@.tmp && mv $@.tmp $@

loop.c: $(LOOP_GEN)
	$(LOOP_GEN) > $@.tmp && mv $@.tmp $@

sleepq.c: $(SQ_GEN)
	$(SQ_GEN) > $@.tmp && mv $@.tmp $@

wakelist.o: wakelist.c wakelist.h wakelist_prims.h $(ROOT)/threads/thread.h
	$(CC) $(CFLAGS) -c $< -o $@

runqueue.o: runqueue.c runqueue.h runqueue_prims.h $(ROOT)/threads/thread.h \
            $(ROOT)/concurrency/corelock.h
	$(CC) $(CFLAGS) -c $< -o $@

runqueue3.o: runqueue3.c runqueue.h runqueue_prims.h ccb.h $(ROOT)/threads/thread.h \
             $(ROOT)/concurrency/corelock.h $(ROOT)/concurrency/lend.h
	$(CC) $(CFLAGS) -c $< -o $@

loop.o: loop.c loop_prims.h sched.h ccb.h sleepq.h runqueue.h wakelist.h \
        $(ROOT)/threads/thread.h $(ROOT)/concurrency/corelock.h $(ROOT)/arch/x86_64/hal/fpu.h
	$(CC) $(CFLAGS) -c $< -o $@

sleepq.o: sleepq.c sleepq.h sleepq_prims.h sched.h ccb.h $(ROOT)/threads/thread.h $(ROOT)/concurrency/corelock.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(WAKE_GEN) $(RQ_GEN) $(RQ3_GEN) $(LOOP_GEN) $(SQ_GEN)
	$(WAKE_GEN) | diff -u wakelist.c -
	@echo "wakelist.c matches wakebatch.lean"
	$(RQ_GEN) | diff -u runqueue.c -
	@echo "runqueue.c matches runqueue2.lean"
	$(RQ3_GEN) | diff -u runqueue3.c -
	@echo "runqueue3.c matches runqueue3.lean"
	$(LOOP_GEN) | diff -u loop.c -
	@echo "loop.c matches loop.lean"
	cd $(ROOT) && $(LAKE) env lean --run test/lockorder/queue_trace.lean
	$(SQ_GEN) | diff -u sleepq.c -
	@echo "sleepq.c matches sleepq.lean"

clean:
	rm -f wakelist.o wakelist.c.tmp runqueue.o runqueue.c.tmp runqueue3.o runqueue3.c.tmp loop.o loop.c.tmp sleepq.o sleepq.c.tmp

.PHONY: all check clean
