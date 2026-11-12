# Lockstep build for the time directory's proved module: the handoff
# (handoff.lean -> handoff.c). tick.c and callout.c are trusted C and
# are built by the root Makefile's pattern rule.
ROOT   := ..
include $(ROOT)/mk/flags.mk

GEN := $(ROOT)/.lake/build/bin/handoff_gen

all: handoff.o

# callout.lean and callout_inv, _list, _step, _loc, _mem, _st, _ls.lean are proof only so
# far (the callouts' program, its invariant and the steps proved of it;
# callout.c is still the trusted C) and are named in the lake build line.
$(GEN): handoff.lean callout.lean callout_inv.lean callout_list.lean callout_step.lean callout_loc.lean callout_mem.lean callout_st.lean callout_ls.lean $(ROOT)/concurrency/corelock.lean \
        $(ROOT)/model/Lang.lean $(ROOT)/model/Sem.lean $(ROOT)/model/Chain.lean $(ROOT)/model/Tactics.lean \
        $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && $(LAKE) build handoff_gen time.callout_inv time.callout_list time.callout_step time.callout_loc time.callout_st time.callout_ls

handoff.c: $(GEN)
	$(GEN) > $@.tmp && mv $@.tmp $@

handoff.o: handoff.c handoff.h handoff_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(GEN)
	$(GEN) | diff -u handoff.c -
	@echo "handoff.c matches handoff.lean"

clean:
	rm -f handoff.o handoff.c.tmp

.PHONY: all check clean
