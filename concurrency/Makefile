# Lockstep build for the concurrency directory's proved modules: the
# core lock (corelock.lean -> corelock.c) and the adaptive lock with
# its turnstile and the walk that lends (lendlock2.lean ->
# lendlock2.c, by lendlock2_gen.lean: the kernel's lock since the
# lending switch, Linear PEB-1099). adaptive.lean and turnstile.lean,
# the lock and the first-in-first-out turnstile the kernel linked
# before it, emit nothing since: they stay as models, with the
# clients' x86-TSO theorems of the program with their bodies. The
# lending lock's lake build line names both and their families (and
# lendlock_step.lean,
# G8a's proofs of lendlock.lean, the lock with lending and the walk,
# a model that emits nothing: PLAN.md, G8, G8r; and lendlock_lists.lean,
# G8b's, with lendlock_flag.lean, which imports it, lendlock_view.lean
# and lendlock_view_step.lean; and G8c's lendlock_sleep.lean and
# lendlock_quiet.lean; and G8i's lendlock_wake.lean, lendlock_move.lean
# and lendlock_trace.lean, which import lendlock_fifo.lean and
# lendlock_place.lean; and G8d's lendlock_order.lean, which imports
# lendlock_cand.lean; and G8j's lendlock_tso.lean, the listing under
# x86-TSO, which imports lendlock_tso_scan.lean; and G8e's
# lendlock_level.lean, the levels, which imports it; and G8f's
# lendlock_whole.lean, the cover with no chain lock held, which imports
# lendlock_level.lean, lendlock_busy.lean and lendlock_count.lean and,
# through them, lendlock_none.lean and lendlock_cover.lean; and G8g's
# lendlock_lends.lean, the walk's hop, which imports lendlock_whole.lean;
# and G8h's lendlock_exact.lean, E1 of unwaived threads, which imports
# lendlock_warr_step.lean, lendlock_warr.lean, lendlock_hopn.lean and
# lendlock_epoch.lean; and G8m's lendlock_bound.lean, the liveness
# bound, which imports lendlock_rank.lean, and lendlock_all.lean,
# every layer of the listing in one module; and G8n's
# lendlock_abs_step.lean, the listing simulated by its test over
# adaptive.lean's abstract turnstile, which imports lendlock_abs.lean;
# and G8t's lendlock2_step.lean, the first invariant of lendlock2.lean,
# the listing's twin among locks that die and records recycled,
# what lendlock2.c is printed from; it imports lendlock2_data.lean, which
# lendlock2_regen.py writes from lendlock2_inv.lean; and PEB-1098's stage
# one: lendlock2_apart.lean, lendlock2's acquire and release with
# their names the lock's own, adaptive_lending.lean, those bodies
# behind the adaptive lock's contract, and lendlock_text.lean, the
# lending models' lock printing as the previous lock did; and PEB-1144's piece
# one: gatelock.lean, lendlock2's lock with a gate word that is
# handed to a waiter that has lost, a model that emits nothing, and
# adaptive_gate.lean, its bodies behind the adaptive lock's contract;
# and its piece two: gatelock_step.lean, lendlock2's first invariant
# at gatelock.lean's pcs, which imports gatelock_data.lean, which
# gatelock_regen.py writes from gatelock_inv.lean, and
# gatelock_gate.lean, the gate word and the owner word its shadow;
# and its piece three: gatelock_view.lean to gatelock_wake.lean,
# lendlock2's view onto turnstile2's program, joining line, lists,
# flag, sleeper and wake order at gatelock.lean's pcs; and its piece
# four: gatelock_hold.lean, whom a gate names, and gatelock_cand.lean
# to gatelock_whole.lean, lendlock2's lending and queue layers with
# the candidate of a loan and the clearing release read off the gate;
# and its piece five: gatelock_rank.lean and gatelock_bound.lean,
# lendlock2's ranks and bounds with tables computed for its pcs;
# and its piece six: gatelock_progress.lean, that a wanted lock is
# taken, with the gate named as a phase of its own; and its piece
# seven: gatelock_waiter.lean, the handed waiter's bound; and the
# twin whose every pop is made with the gate in hand: gatelock2.lean,
# a model that emits nothing, adaptive_gate2.lean, its bodies behind
# the contract, gatelock2_renum.py, the map of pcs between the two
# listings, gatelock2_ws.lean, what is to be proved of a waiter
# that has lost and of the loans taken back, statements only, and
# gatelock2_step.lean and gatelock2_gate.lean, the first invariant
# and the gate layer at its pcs, gatelock2_data.lean written by
# gatelock2_regen.py from gatelock2_inv.lean, and
# gatelock2_view.lean, gatelock2_view_step.lean and
# gatelock2_scan.lean, the view onto turnstile2's program and the
# joining line at its pcs, with the losing release's scan, and
# gatelock2_lists.lean to gatelock2_wake.lean, the lists, flag,
# sleeper and wake order at its pcs, gatelock2_hold.lean, whom a
# gate names, gatelock2_handed.lean, the first three of
# gatelock2_ws.lean's statements, gatelock2_cand.lean, whom a
# record may lend to, gatelock2_order.lean, the lock order and the
# walk's ascent, gatelock2_cover.lean, what a walk and a release
# leave lent, gatelock2_none.lean, when a release leaves nobody
# enrolled, gatelock2_count.lean, the counts of what is lent,
# gatelock2_busy.lean, a lock with a thread enrolled lends or is
# being worked on, gatelock2_level.lean, the level a record lends
# at, gatelock2_whole.lean, the cover with no chain lock held, and
# gatelock2_rank.lean, a CPU's rank and what each step does to it,
# gatelock2_bound.lean, the chain locks' bounds, and
# gatelock2_progress.lean, that a wanted lock is taken, with what a
# release's retake of the gate costs, gatelock2_passed.lean, W4 of
# gatelock2_ws.lean (how often a waiter that has lost is passed),
# gatelock2_bounded.lean, W5 (its wait in awaited steps),
# gatelock2_lost.lean, W5' (the same from its loss),
# gatelock2_waive.lean, C1 (one loan taken back at most),
# gatelock2_wacq.lean, C2 (the same in one acquire),
# gatelock2_lends.lean, C3 (the adds to a thread's lent counts),
# and gatelock2_all.lean, which imports the
# whole family so that two files declaring one name fail),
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
LL2GEN := $(ROOT)/.lake/build/bin/lendlock2_gen
MODEL := $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean $(ROOT)/model/TSO.lean $(ROOT)/model/Tactics.lean \
         $(ROOT)/model/Refine.lean $(ROOT)/model/Cut.lean $(ROOT)/model/Frame.lean $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain

all: corelock.o lend.o lendlock2.o xcall.o xcall_handlers.o

$(GEN): corelock.lean corelock_gen.lean lockorder_bound.lean lockorder_held.lean lockorder_cost.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build corelock_gen concurrency.lockorder_cost

# The lock the kernel linked before the lending switch: a model.
ADAPTIVE_SRCS := adaptive.lean adaptive_words.lean adaptive_step.lean adaptive_spec.lean adaptive_call.lean adaptive_present.lean adaptive_contract.lean adaptive_nest.lean adaptive_outlive.lean adaptive_live.lean adaptive_bound.lean adaptive_progress.lean adaptive_tso.lean corelock.lean $(MODEL) \
         $(ROOT)/model/Progress.lean $(ROOT)/model/Count.lean $(ROOT)/model/Sim.lean $(ROOT)/model/Call.lean $(ROOT)/model/CallAt.lean $(ROOT)/model/Flag.lean $(ROOT)/model/Wait.lean \
         $(ROOT)/proc/mm_calls.lean

corelock.c: $(GEN)
	$(GEN) > $@.tmp && mv $@.tmp $@

# The lending family, the gate-word models and the turnstiles' proofs.
LEND_SRCS := lendlock.lean lendlock_inv.lean lendlock_data.lean lendlock_step.lean lendlock_regen.py \
         lendlock_view.lean lendlock_view_step.lean lendlock_lists.lean lendlock_flag.lean \
         lendlock_sleep.lean lendlock_quiet.lean lendlock_place.lean lendlock_fifo.lean \
         lendlock_move.lean lendlock_wake.lean lendlock_trace.lean \
         lendlock_cand.lean lendlock_order.lean \
         lendlock_tso_scan.lean lendlock_tso.lean \
         lendlock_level.lean \
         lendlock_cover.lean lendlock_count.lean lendlock_none.lean lendlock_busy.lean \
         lendlock_whole.lean lendlock_lends.lean lend_walk2_count.lean \
         lendlock_epoch.lean lendlock_hopn.lean lendlock_warr.lean lendlock_warr_step.lean \
         lendlock_exact.lean lendlock_rank.lean lendlock_bound.lean lendlock_all.lean \
         lendlock_abs.lean lendlock_abs_step.lean $(ROOT)/model/Sim.lean \
         lendlock2.lean lendlock2_inv.lean lendlock2_data.lean lendlock2_step.lean \
         lendlock2_view.lean lendlock2_view_step.lean lendlock2_lists.lean \
         lendlock2_flag.lean lendlock2_sleep.lean lendlock2_fifo.lean \
         lendlock2_wake.lean lendlock2_cand.lean lendlock2_cover.lean lendlock2_count.lean \
         lendlock2_none.lean lendlock2_busy.lean lendlock2_level.lean lendlock2_whole.lean \
         lendlock2_lent.lean \
         lendlock2_order.lean \
         lendlock2_rank.lean lendlock2_bound.lean lendlock2_progress.lean \
         lendlock2_chain.lean \
         lendlock2_apart.lean lendlock2_equiv.lean adaptive_lending.lean lendlock_text.lean \
         adaptive_lending_join.lean $(ROOT)/model/Join.lean $(ROOT)/model/Pace.lean \
         gatelock.lean adaptive_gate.lean \
         gatelock_inv.lean gatelock_data.lean gatelock_step.lean gatelock_gate.lean \
         gatelock_view.lean gatelock_view_step.lean gatelock_lists.lean gatelock_flag.lean \
         gatelock_sleep.lean gatelock_fifo.lean gatelock_wake.lean \
         gatelock_hold.lean gatelock_cand.lean gatelock_cover.lean gatelock_order.lean \
         gatelock_none.lean gatelock_count.lean gatelock_busy.lean gatelock_level.lean \
         gatelock_whole.lean gatelock_rank.lean gatelock_bound.lean \
         gatelock_progress.lean gatelock_waiter.lean \
         gatelock_regen.py \
         gatelock2.lean adaptive_gate2.lean gatelock2_renum.py gatelock2_ws.lean \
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
         $(ROOT)/scheduler/whole4_prio.lean \
         adaptive.lean adaptive_words.lean adaptive_spec.lean adaptive_outlive.lean adaptive_contract.lean \
         $(ROOT)/model/Call.lean $(ROOT)/model/Flag.lean $(ROOT)/model/Wait.lean \
         lendlock2_regen.py \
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

# The lending lock's C (lendlock2.lean -> lendlock2.c, by
# lendlock2_gen.lean; Linear PEB-1099): the kernel's adaptive lock.
# The generator imports adaptive_lending.lean, the lending family's
# leaf. Its lake line builds the proofs of the whole family, and of
# the previous lock and turnstile, which no generator imports.
$(LL2GEN): lendlock2_gen.lean $(ADAPTIVE_SRCS) $(LEND_SRCS)
	cd $(ROOT) && $(LAKE) build lendlock2_gen concurrency.adaptive_live concurrency.adaptive_bound concurrency.adaptive_progress concurrency.adaptive_tso \
	    concurrency.adaptive_contract concurrency.adaptive_present concurrency.adaptive_nest \
	  concurrency.turnstile_fifo concurrency.turnstile_wakers \
	  concurrency.turnstile2_lock concurrency.turnstile2_w1 concurrency.turnstile2_w3d \
	  concurrency.turnstile2_w4 concurrency.turnstile2_w5s concurrency.turnstile2_w5h \
	  concurrency.turnstile2_w5u concurrency.turnstile2_w6l concurrency.turnstile2_thm \
	  concurrency.turnstile2_named concurrency.turnstile2_wakers concurrency.turnstile2_tso concurrency.turnstile2_fifo \
	  concurrency.turnstile2_export concurrency.turnstile_tso concurrency.lendlock_step \
	  concurrency.lendlock_flag concurrency.lendlock_sleep concurrency.lendlock_quiet \
	  concurrency.lendlock_wake concurrency.lendlock_move concurrency.lendlock_trace \
	  concurrency.lendlock_order concurrency.lendlock_tso \
	  concurrency.lendlock_level concurrency.lendlock_whole \
	  concurrency.lendlock_lends concurrency.lendlock_exact \
	  concurrency.lendlock_bound concurrency.lendlock_all \
	  concurrency.lendlock_abs_step \
	  concurrency.lendlock2_step concurrency.lendlock2_equiv \
	  concurrency.lendlock2_lists concurrency.lendlock2_flag concurrency.lendlock2_sleep \
	  concurrency.lendlock2_fifo concurrency.lendlock2_wake concurrency.lendlock2_cand \
	  concurrency.lendlock2_cover concurrency.lendlock2_count concurrency.lendlock2_none \
	  concurrency.lendlock2_busy concurrency.lendlock2_level concurrency.lendlock2_whole \
	  concurrency.lendlock2_lent \
	  concurrency.lendlock2_order concurrency.lendlock2_rank concurrency.lendlock2_bound \
	  concurrency.lendlock2_progress concurrency.lendlock2_chain \
	  concurrency.adaptive_lending concurrency.lendlock_text \
	  concurrency.adaptive_lending_join \
	  concurrency.adaptive_gate concurrency.gatelock_gate concurrency.gatelock_wake \
	  concurrency.gatelock_whole concurrency.gatelock_waiter \
	  concurrency.adaptive_gate2 concurrency.gatelock2_ws concurrency.gatelock2_gate \
	  concurrency.gatelock2_wake concurrency.gatelock2_handed concurrency.gatelock2_order \
	  concurrency.gatelock2_cover concurrency.gatelock2_none concurrency.gatelock2_count \
	  concurrency.gatelock2_busy concurrency.gatelock2_level \
	  concurrency.gatelock2_whole concurrency.gatelock2_rank \
	  concurrency.gatelock2_bound concurrency.gatelock2_progress \
	  concurrency.gatelock2_passed concurrency.gatelock2_bounded \
	  concurrency.gatelock2_lost concurrency.gatelock2_waive \
	  concurrency.gatelock2_wacq concurrency.gatelock2_lends \
	  concurrency.gatelock2_all

lendlock2.c: $(LL2GEN)
	$(LL2GEN) > $@.tmp && mv $@.tmp $@

$(XGEN): xcall.lean xcall2.lean xcall2_irq.lean xcall2_tso.lean xcall2_tso_irq.lean xcall2_bound.lean xcall2_lists.lean xcall2_bound_t.lean xcall2_owe.lean xcall2_call.lean xcall2_masked.lean xcall_irq.lean xcall_tso.lean xcall_tso_irq.lean xcall_gen.lean $(ROOT)/model/Chain.lean $(ROOT)/model/Count.lean \
         $(ROOT)/model/DRF.lean $(ROOT)/model/Lag.lean $(ROOT)/model/Wait.lean $(ROOT)/model/TSOIrq.lean $(ROOT)/model/Pace.lean $(ROOT)/model/Window.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build xcall_gen concurrency.xcall_tso_irq concurrency.xcall2 concurrency.xcall2_irq concurrency.xcall2_tso_irq concurrency.xcall2_bound concurrency.xcall2_lists concurrency.xcall2_bound_t concurrency.xcall2_owe concurrency.xcall2_call concurrency.xcall2_masked

xcall.c: $(XGEN)
	$(XGEN) > $@.tmp && mv $@.tmp $@

xcall.o: xcall.c xcall.h xcall_prims.h corelock_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

xcall_handlers.o: xcall_handlers.c xcall.h xcall_prims.h $(ROOT)/arch/x86_64/hal/mmu.h \
                  $(ROOT)/vm/space.h
	$(CC) $(CFLAGS) -c $< -o $@

lendlock2.o: lendlock2.c lendlock2.h turnstile.h turnstile_prims.h lend.h adaptive.h \
             $(ROOT)/threads/thread.h $(ROOT)/scheduler/ccb.h $(ROOT)/scheduler/sleepq.h
	$(CC) $(CFLAGS) -c $< -o $@

lend.o: lend.c lend.h lend_prims.h adaptive.h $(ROOT)/threads/thread.h $(ROOT)/scheduler/ccb.h
	$(CC) $(CFLAGS) -c $< -o $@

corelock.o: corelock.c corelock.h corelock_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(GEN) $(LL2GEN) $(LGEN) $(XGEN)
	$(GEN) | diff -u corelock.c -
	@echo "corelock.c matches corelock.lean"
	cd $(ROOT) && python3 -I test/lockorder/run.py
	cd $(ROOT) && python3 -I test/lockorder/queue.py
	cd $(ROOT) && python3 -I test/lockorder/held.py
	cd $(ROOT) && python3 -I test/lockorder/mask.py
	cd $(ROOT) && python3 concurrency/lendlock_regen.py check
	cd $(ROOT) && python3 concurrency/lendlock2_regen.py check
	cd $(ROOT) && python3 concurrency/gatelock_regen.py check
	cd $(ROOT) && python3 concurrency/gatelock_renum.py check
	cd $(ROOT) && python3 concurrency/gatelock2_regen.py check
	cd $(ROOT) && python3 concurrency/gatelock2_renum.py check
	$(LGEN) | diff -u lend.c -
	@echo "lend.c matches lend.lean"
	$(LL2GEN) | diff -u lendlock2.c -
	@echo "lendlock2.c matches lendlock2.lean"
	$(XGEN) | diff -u xcall.c -
	@echo "xcall.c matches xcall2.lean"

clean:
	rm -f corelock.o corelock.c.tmp lend.o lend.c.tmp lendlock2.o lendlock2.c.tmp xcall.o xcall.c.tmp xcall_handlers.o

.PHONY: all check clean
