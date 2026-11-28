# Lockstep build for the time directory's proved modules: the handoff
# (handoff.lean -> handoff.c), the callouts (callout.lean ->
# callout.c), the tick stub's bookkeeping (tick.lean -> tick.c) and
# the epoch's arithmetic (epoch.lean -> epoch.c).
# callout_glue.c is trusted C, built by the root Makefile's pattern
# rule.
ROOT   := ..
include $(ROOT)/mk/flags.mk

# One recipe at a time, under -j too: two lake processes must not run
# at once in one workspace (lake has no lock), and check reads the
# files the rules above write.
.NOTPARALLEL:

GEN  := $(ROOT)/.lake/build/bin/handoff_gen
CGEN := $(ROOT)/.lake/build/bin/callout_gen
TGEN := $(ROOT)/.lake/build/bin/tick_gen
EGEN := $(ROOT)/.lake/build/bin/epoch_gen

all: handoff.o callout.o tick.o epoch.o

CALLOUT_LEAN := callout_cap.lean callout_bound.lean callout_wait.lean callout_wait_c.lean $(ROOT)/threads/threads_max.lean $(ROOT)/model/Frame.lean \
        callout.lean callout_inv.lean callout_list.lean callout_step.lean callout_loc.lean \
        callout_mem.lean callout_st.lean callout_ls.lean callout_rmw.lean callout_thm.lean \
        callout_tso.lean callout_gen.lean callout_pass.lean callout_pass_rank.lean \
        callout_pass_own.lean callout_pass_thm.lean callout_round.lean
MODEL_LEAN := $(ROOT)/model/Lang.lean $(ROOT)/model/Sem.lean $(ROOT)/model/Chain.lean \
        $(ROOT)/model/Tactics.lean $(ROOT)/model/Lag.lean $(ROOT)/model/Print.lean \
        $(ROOT)/concurrency/corelock.lean $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain

$(GEN): handoff.lean $(MODEL_LEAN)
	cd $(ROOT) && $(LAKE) build handoff_gen

# The generator imports the theorems (callout_tso, and callout_thm
# beneath it), so no C is emitted from a failed proof.
$(CGEN): $(CALLOUT_LEAN) $(MODEL_LEAN)
	cd $(ROOT) && $(LAKE) build callout_gen time.callout_cap time.callout_bound time.callout_wait \
	  time.callout_wait_c time.callout_pass_thm time.callout_round

handoff.c: $(GEN)
	$(GEN) > $@.tmp && mv $@.tmp $@

callout.c: $(CGEN)
	$(CGEN) > $@.tmp && mv $@.tmp $@

$(TGEN): tick.lean tick_gen.lean $(MODEL_LEAN)
	cd $(ROOT) && $(LAKE) build tick_gen

tick.c: $(TGEN)
	$(TGEN) > $@.tmp && mv $@.tmp $@

$(EGEN): epoch.lean epoch_gen.lean $(ROOT)/model/Seq.lean $(MODEL_LEAN)
	cd $(ROOT) && $(LAKE) build epoch_gen

epoch.c: $(EGEN)
	$(EGEN) > $@.tmp && mv $@.tmp $@

handoff.o: handoff.c handoff.h handoff_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

callout.o: callout.c callout.h callout_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

tick.o: tick.c tick.h tick_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

epoch.o: epoch.c epoch.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(GEN) $(CGEN) $(TGEN) $(EGEN)
	$(GEN) | diff -u handoff.c -
	@echo "handoff.c matches handoff.lean"
	$(CGEN) | diff -u callout.c -
	@echo "callout.c matches callout.lean"
	$(TGEN) | diff -u tick.c -
	@echo "tick.c matches tick.lean"
	$(EGEN) | diff -u epoch.c -
	@echo "epoch.c matches epoch.lean"

clean:
	rm -f handoff.o handoff.c.tmp callout.o callout.c.tmp tick.o tick.c.tmp epoch.o epoch.c.tmp

.PHONY: all check clean
