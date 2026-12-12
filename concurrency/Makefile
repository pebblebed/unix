# Lockstep build for the concurrency directory's proved modules: the
# core lock (corelock.lean -> corelock.c); the adaptive lock, its gate
# word, its turnstile by level and the walk that lends
# (gatelock2.lean -> gatelock2.c, by gatelock2_gen.lean: the hand-off
# lock, the kernel's since the hand-off switch, Linear PEB-1144).
# gatelock2.lean takes its shared pieces (the chain, the turnstile's
# lists, the scan) from lendlock2.lean, the lending lock's model, and
# its view from turnstile2.lean's queue; its family is
# gatelock2_*.lean, every file imported by gatelock2_all.lean (so two
# files declaring one name fail), and adaptive_gate2.lean, its bodies
# behind the adaptive lock's contract. gatelock2_inv.lean's clauses
# are written as data into gatelock2_data.lean by gatelock2_regen.py.
# adaptive.lean and turnstile.lean, the lock and the first-in-first-
# out turnstile the kernel linked before the lending switch
# (PEB-1099), emit nothing: they stay as models, with the clients'
# x86-TSO theorems of the program with their bodies. The lending
# lock's and the first gate lock's own proof families are gone with
# the switch (git history: before the hand-off switch's commit).
# The hand-off lock's lake build line names the whole family, the
# previous lock's and turnstiles' proofs, which no generator
# imports, and
# the
# lending record
# (lend.lean -> lend.c; its lake build
# line also names the walk's last proof-only modules,
# lend_walk2_exact.lean, which imports the rest of that family, and
# lend_walk2_scan_ep.lean, neither imported by anything emitted) and
# the cross-call (xcall2.lean -> xcall.c, by xcall_gen.lean, since grain
# C2.6). xcall2.lean is the cross-call's program (the wait's poll
# masked) and its safety; it reads its theorems back by refinement
# from xcall.lean, the first family's program, which is proof only
# now, as are xcall_irq.lean (its interrupt discipline), xcall_tso.lean
# (x86-TSO, model/Wait.lean) and xcall_tso_irq.lean (a stub's shared
# store buffer, model/TSOIrq.lean), from which the second family's
# forms are read back. All are named in the cross-call's lake build
# line: xcall2_irq.lean (the discipline), xcall2_tso_irq.lean with
# xcall2_tso.lean, which it imports (the x86-TSO forms), and
# xcall2_bound.lean (the arrival; model/Pace.lean) and
# xcall2_lists.lean (the lists as a function of the state) and
# xcall2_bound_t.lean (a target's part of the bound) and
# xcall2_owe.lean (an owe word read 1 is on a list) and
# xcall2_call.lean (the bound on the whole call, call_bounded) and
# xcall2_masked.lean (each masked stretch alone, XCALL_MASKED_MAX). The
# generator imports xcall2_call.lean and xcall2_tso_irq.lean.
ROOT   := ..
include $(ROOT)/mk/flags.mk

# One recipe at a time, under -j too: two lake processes must not run
# at once in one workspace (lake has no lock), and check reads the
# files the rules above write.
.NOTPARALLEL:

GEN  := $(ROOT)/.lake/build/bin/corelock_gen
XGEN := $(ROOT)/.lake/build/bin/xcall_gen
LGEN := $(ROOT)/.lake/build/bin/lend_gen
G2GEN := $(ROOT)/.lake/build/bin/gatelock2_gen
MODEL := $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean $(ROOT)/model/TSO.lean $(ROOT)/model/Tactics.lean \
         $(ROOT)/model/Refine.lean $(ROOT)/model/Cut.lean $(ROOT)/model/Frame.lean $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain

all: corelock.o lend.o gatelock2.o xcall.o xcall_handlers.o

$(GEN): corelock.lean corelock_gen.lean lockorder_bound.lean lockorder_held.lean lockorder_cost.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build corelock_gen concurrency.lockorder_cost

# The lock the kernel linked before the lending switch: a model.
ADAPTIVE_SRCS := adaptive.lean adaptive_words.lean adaptive_step.lean adaptive_spec.lean adaptive_call.lean adaptive_present.lean adaptive_contract.lean adaptive_nest.lean adaptive_outlive.lean adaptive_live.lean adaptive_bound.lean adaptive_progress.lean adaptive_tso.lean corelock.lean $(MODEL) \
         $(ROOT)/model/Progress.lean $(ROOT)/model/Count.lean $(ROOT)/model/Sim.lean $(ROOT)/model/Call.lean $(ROOT)/model/CallAt.lean $(ROOT)/model/Flag.lean $(ROOT)/model/Wait.lean \
         $(ROOT)/proc/mm_calls.lean

corelock.c: $(GEN)
	$(GEN) > $@.tmp && mv $@.tmp $@

# The hand-off lock's family and the turnstiles' proofs.
LEND_SRCS := lendlock2.lean lendlock2_apart.lean lendlock_place.lean $(ROOT)/model/Sim.lean \
         gatelock2.lean adaptive_gate2.lean gatelock2_ws.lean \
         gatelock2_inv.lean gatelock2_data.lean gatelock2_step.lean gatelock2_gate.lean \
         gatelock2_view.lean gatelock2_view_step.lean gatelock2_scan.lean \
         gatelock2_lists.lean gatelock2_flag.lean gatelock2_sleep.lean \
         gatelock2_fifo.lean gatelock2_wake.lean gatelock2_hold.lean gatelock2_handed.lean \
         gatelock2_cand.lean gatelock2_order.lean gatelock2_cover.lean \
         gatelock2_none.lean gatelock2_count.lean gatelock2_busy.lean \
         gatelock2_level.lean gatelock2_whole.lean gatelock2_rank.lean \
         gatelock2_bound.lean gatelock2_progress.lean \
         gatelock2_passed.lean gatelock2_bounded.lean \
         gatelock2_lost.lean gatelock2_waive.lean \
         gatelock2_wacq.lean gatelock2_lends.lean \
         gatelock2_all.lean \
         gatelock2_regen.py \
         adaptive.lean adaptive_words.lean adaptive_spec.lean adaptive_outlive.lean adaptive_contract.lean \
         $(ROOT)/model/Call.lean $(ROOT)/model/Flag.lean $(ROOT)/model/Wait.lean \
         $(ROOT)/model/Clause.lean \
         lend.lean turnstile.lean turnstile_step.lean turnstile_fifo.lean turnstile_wakers.lean \
         turnstile2.lean turnstile2_inv.lean turnstile2_lem.lean turnstile2_fr.lean \
         turnstile2_step.lean turnstile2_step2.lean turnstile2_lock.lean turnstile2_w1.lean turnstile2_w3.lean \
         turnstile2_w3d.lean turnstile2_w4.lean turnstile2_w5.lean turnstile2_w5s.lean \
         turnstile2_w5h.lean turnstile2_w5u.lean turnstile2_w6.lean turnstile2_w6t.lean turnstile2_w6l.lean turnstile2_thm.lean \
         turnstile2_named.lean turnstile2_wakers.lean turnstile2_tso.lean turnstile2_fifo.lean turnstile2_export.lean \
         turnstile_tso.lean $(ROOT)/model/DRF.lean \
         corelock.lean $(MODEL) \
         $(ROOT)/model/Chain.lean $(ROOT)/model/Progress.lean

$(LGEN): lend.lean lend_scan.lean lend_gen.lean $(MODEL) $(ROOT)/model/Count.lean $(ROOT)/model/TSORun.lean \
         $(ROOT)/model/Progress.lean $(ROOT)/model/Sim.lean \
         lend_walk2.lean lend_walk2_inv.lean lend_walk2_step.lean lend_walk2_cover.lean \
         lend_walk2_count.lean lend_walk2_scan.lean lend_walk2_level.lean lend_walk2_hop.lean \
         lend_walk2_view.lean lend_walk2_epoch.lean lend_walk2_hopn.lean lend_walk2_warr.lean \
         lend_walk2_warr_step.lean lend_walk2_exact.lean lend_walk2_scan_ep.lean \
         lend_walk2_lends.lean \
         $(ROOT)/model/Refine.lean $(ROOT)/model/Frame.lean
	cd $(ROOT) && $(LAKE) build lend_gen concurrency.lend_scan concurrency.lend_walk2_exact \
	  concurrency.lend_walk2_scan_ep concurrency.lend_walk2_lends

lend.c: $(LGEN)
	$(LGEN) > $@.tmp && mv $@.tmp $@

# The hand-off lock's C (gatelock2.lean -> gatelock2.c, by
# gatelock2_gen.lean; Linear PEB-1144): the kernel's adaptive lock.
# The generator imports gatelock2_all.lean, the family's leaf. Its
# lake line builds the proofs of the whole family, and of the
# previous lock and turnstiles, which no generator imports.
# model/Join.lean, two programs on two stores, has had no importer
# since the lending lock's join was deleted; it is built here, kept
# for the hand-off lock's join (Linear PEB-1142).
$(G2GEN): gatelock2_gen.lean $(ADAPTIVE_SRCS) $(LEND_SRCS)
	cd $(ROOT) && $(LAKE) build gatelock2_gen concurrency.adaptive_live concurrency.adaptive_bound concurrency.adaptive_progress concurrency.adaptive_tso \
	    concurrency.adaptive_contract concurrency.adaptive_present concurrency.adaptive_nest \
	  concurrency.turnstile_fifo concurrency.turnstile_wakers \
	  concurrency.turnstile2_lock concurrency.turnstile2_w1 concurrency.turnstile2_w3d \
	  concurrency.turnstile2_w4 concurrency.turnstile2_w5s concurrency.turnstile2_w5h \
	  concurrency.turnstile2_w5u concurrency.turnstile2_w6l concurrency.turnstile2_thm \
	  concurrency.turnstile2_named concurrency.turnstile2_wakers concurrency.turnstile2_tso concurrency.turnstile2_fifo \
	  concurrency.turnstile2_export concurrency.turnstile_tso \
	  concurrency.gatelock2_all
	cd $(ROOT) && $(LAKE) build model.Join

gatelock2.c: $(G2GEN)
	$(G2GEN) > $@.tmp && mv $@.tmp $@

$(XGEN): xcall.lean xcall2.lean xcall2_irq.lean xcall2_tso.lean xcall2_tso_irq.lean xcall2_bound.lean xcall2_lists.lean xcall2_bound_t.lean xcall2_owe.lean xcall2_call.lean xcall2_masked.lean xcall_irq.lean xcall_tso.lean xcall_tso_irq.lean xcall_gen.lean unmasked_rest.lean unmasked_lend.lean $(ROOT)/model/FlagStmt.lean $(ROOT)/model/Chain.lean $(ROOT)/model/Count.lean \
         $(ROOT)/model/DRF.lean $(ROOT)/model/Lag.lean $(ROOT)/model/Wait.lean $(ROOT)/model/TSOIrq.lean $(ROOT)/model/Pace.lean $(ROOT)/model/Window.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build xcall_gen concurrency.xcall_tso_irq concurrency.xcall2 concurrency.xcall2_irq concurrency.xcall2_tso_irq concurrency.xcall2_bound concurrency.xcall2_lists concurrency.xcall2_bound_t concurrency.xcall2_owe concurrency.xcall2_call concurrency.xcall2_masked concurrency.unmasked_rest concurrency.unmasked_lend model.FlagStmt

xcall.c: $(XGEN)
	$(XGEN) > $@.tmp && mv $@.tmp $@

xcall.o: xcall.c xcall.h xcall_prims.h corelock_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

xcall_handlers.o: xcall_handlers.c xcall.h xcall_prims.h $(ROOT)/arch/x86_64/hal/mmu.h \
                  $(ROOT)/vm/space.h
	$(CC) $(CFLAGS) -c $< -o $@

gatelock2.o: gatelock2.c gatelock2.h turnstile.h turnstile_prims.h lend.h adaptive.h \
             $(ROOT)/threads/thread.h $(ROOT)/scheduler/ccb.h $(ROOT)/scheduler/sleepq.h
	$(CC) $(CFLAGS) -c $< -o $@

lend.o: lend.c lend.h lend_prims.h adaptive.h $(ROOT)/threads/thread.h $(ROOT)/scheduler/ccb.h
	$(CC) $(CFLAGS) -c $< -o $@

corelock.o: corelock.c corelock.h corelock_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(GEN) $(G2GEN) $(LGEN) $(XGEN)
	$(GEN) | diff -u corelock.c -
	@echo "corelock.c matches corelock.lean"
	cd $(ROOT) && python3 -I test/lockorder/run.py
	cd $(ROOT) && python3 -I test/lockorder/queue.py
	cd $(ROOT) && python3 -I test/lockorder/held.py
	cd $(ROOT) && python3 -I test/lockorder/mask.py
	cd $(ROOT) && python3 concurrency/gatelock2_regen.py check
	$(LGEN) | diff -u lend.c -
	@echo "lend.c matches lend.lean"
	$(G2GEN) | diff -u gatelock2.c -
	@echo "gatelock2.c matches gatelock2.lean"
	$(XGEN) | diff -u xcall.c -
	@echo "xcall.c matches xcall2.lean"

clean:
	rm -f corelock.o corelock.c.tmp lend.o lend.c.tmp gatelock2.o gatelock2.c.tmp xcall.o xcall.c.tmp xcall_handlers.o

.PHONY: all check clean
