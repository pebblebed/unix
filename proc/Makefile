# Lockstep build for the proc directory's proved modules: the table of
# thread groups (proc_table.lean with proc_table_inv.lean and
# proc_table_step.lean -> proc_table.c) is proved, emitted and
# checked; proc_table_tso.lean, its x86-TSO form, is proof only, and
# so is proc_tree.lean, the parentage tree over the table, a program
# with no theorem yet, and proc_table_run.lean, the table's four
# bodies as statements over model/Run.lean, for the tree's proof: all
# three are named in the lake build line
# (PLAN.md, proof backlog, "the process invariants"). proc.c, exec.c,
# sys.c and signal.c are trusted C built by the root Makefile's
# pattern rule. The simulators beside the models (proc_table_sim.py,
# proc_tree_sim.py) are run by hand.
ROOT := ..
include $(ROOT)/mk/flags.mk

GEN := $(ROOT)/.lake/build/bin/proc_table_gen

all: proc_table.o

$(GEN): proc_table.lean proc_table_inv.lean proc_table_step.lean proc_table_tso.lean proc_table_run.lean \
        proc_table_gen.lean proc_tree.lean $(ROOT)/model/DRF.lean $(ROOT)/model/Run.lean \
        $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean \
        $(ROOT)/model/Tactics.lean $(ROOT)/model/Chain.lean $(ROOT)/model/Refine.lean \
        $(ROOT)/vm/kva_region_list.lean \
        $(ROOT)/concurrency/adaptive.lean $(ROOT)/concurrency/adaptive_spec.lean \
        $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && $(LAKE) build proc_table_gen proc.proc_table_tso proc.proc_tree proc.proc_table_run

proc_table.c: $(GEN)
	$(GEN) > $@.tmp && mv $@.tmp $@

proc_table.o: proc_table.c proc_table.h proc_table_prims.h proc.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(GEN)
	$(GEN) | diff -u proc_table.c -
	@echo "proc_table.c matches proc_table.lean"

clean:
	rm -f proc_table.o proc_table.c.tmp

.PHONY: all check clean
