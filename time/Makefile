# Lockstep build for the time directory's proved modules: the handoff
# (handoff.lean -> handoff.c), the callouts (callout.lean ->
# callout.c) and the tick stub's bookkeeping (tick.lean -> tick.c).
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

all: handoff.o callout.o tick.o

CALLOUT_LEAN := callout_cap.lean callout_bound.lean $(ROOT)/threads/threads_max.lean $(ROOT)/model/Frame.lean \
        callout.lean callout_inv.lean callout_list.lean callout_step.lean callout_loc.lean \
        callout_mem.lean callout_st.lean callout_ls.lean callout_rmw.lean callout_thm.lean \
        callout_tso.lean callout_gen.lean
MODEL_LEAN := $(ROOT)/model/Lang.lean $(ROOT)/model/Sem.lean $(ROOT)/model/Chain.lean \
        $(ROOT)/model/Tactics.lean $(ROOT)/model/Lag.lean $(ROOT)/model/Print.lean \
        $(ROOT)/concurrency/corelock.lean $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain

$(GEN): handoff.lean $(MODEL_LEAN)
	cd $(ROOT) && $(LAKE) build handoff_gen

# The generator imports the theorems (callout_tso, and callout_thm
# beneath it), so no C is emitted from a failed proof.
$(CGEN): $(CALLOUT_LEAN) $(MODEL_LEAN)
	cd $(ROOT) && $(LAKE) build callout_gen time.callout_cap time.callout_bound

handoff.c: $(GEN)
	$(GEN) > $@.tmp && mv $@.tmp $@

callout.c: $(CGEN)
	$(CGEN) > $@.tmp && mv $@.tmp $@

$(TGEN): tick.lean tick_gen.lean $(MODEL_LEAN)
	cd $(ROOT) && $(LAKE) build tick_gen

tick.c: $(TGEN)
	$(TGEN) > $@.tmp && mv $@.tmp $@

handoff.o: handoff.c handoff.h handoff_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

callout.o: callout.c callout.h callout_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

tick.o: tick.c tick.h tick_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(GEN) $(CGEN) $(TGEN)
	$(GEN) | diff -u handoff.c -
	@echo "handoff.c matches handoff.lean"
	$(CGEN) | diff -u callout.c -
	@echo "callout.c matches callout.lean"
	$(TGEN) | diff -u tick.c -
	@echo "tick.c matches tick.lean"

clean:
	rm -f handoff.o handoff.c.tmp callout.o callout.c.tmp tick.o tick.c.tmp

.PHONY: all check clean
