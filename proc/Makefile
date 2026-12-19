# Lockstep build for the proc directory's proved modules: the table of
# thread groups (proc_table.lean with proc_table_inv.lean and
# proc_table_step.lean -> proc_table.c) is proved, emitted and
# checked; proc_table_tso.lean, its x86-TSO form, is proof only, and
# so is proc_tree.lean, the parentage tree over the table, with its
# proof: proc_table_run.lean and proc_tree_run.lean (the bodies as
# statements over model/Run.lean), proc_tree_inv.lean (the invariant),
# proc_tree_ops.lean (what each body does to it), proc_tree_frame.lean
# (the sections' frame), proc_tree_at.lean (the program an instruction
# at a time), proc_tree_step.lean (the invariant on the program),
# proc_tree_sec.lean and proc_tree_exit.lean (the sections' runs) and
# proc_tree_thm.lean (the step theorem and the theorems), and
# proc_tree_tso.lean, its x86-TSO form, which the lake build line
# names and which imports the others
# (PLAN.md, proof backlog, "the process invariants"); its functions
# are emitted by proc_tree_gen.lean -> proc_tree.c and checked. The ELF
# loader's walk of an image (exec_load.lean -> exec_load.c) and the
# initial stack's layout (exec_stack.lean -> exec_stack.c) are proved,
# emitted and checked likewise, and so are the writes of a thread's
# signal mask (sigmask.lean -> sigmask.c) and the taking of a pending
# signal (sigtake.lean with sigtake_step.lean -> sigtake.c) and the
# group's fatal signal (sigfatal.lean -> sigfatal.c) and the exit's
# released mark (exitmark.lean -> exitmark.c), and the mm's
# reference count (mm.lean with mm_inv.lean, the invariant,
# mm_step.lean, the step lemma, mm_w1.lean to mm_w4.lean, its
# windows, and mm_thm.lean, the theorems -> mm.c; mm_c.lean, the
# lifetime theorem of the program with the lock's real bodies, is
# proof only and named on the lake build line; PLAN.md, p7).
# mm_calls.lean,
# the memory calls' discipline under a space's one mm lock (PLAN.md,
# m6), with mm_calls_c.lean (the lock's real bodies) and
# mm_calls_two.lean (a lock a group, refuted), is proof only and
# emits nothing: the lake build line names the two that import it.
# mm_lend.lean and mm_calls_lend.lean are mm_c.lean's and
# mm_calls_c.lean's theorems of the programs with the LENDING lock's
# bodies inlined (PEB-1099, S4b): proof only, named on the lake
# build lines beside them.
# proc.c, mm_alloc.c, exec.c, sys.c and
# signal.c are trusted C built by the root Makefile's pattern rule. The simulators
# beside the models (proc_table_sim.py, proc_tree_sim.py,
# exec_load_sim.py, exec_stack_sim.py, sigmask_sim.py, sigtake_sim.py,
# sigfatal_sim.py, exitmark_sim.py, and mm_ref_sim.py, which reads
# mm.lean's listing
# and mm_inv.lean's clauses)
# are run by hand.
ROOT := ..
include $(ROOT)/mk/flags.mk

# One recipe at a time, under -j too: two lake processes must not run
# at once in one workspace (lake has no lock), and check reads the
# files the rules above write.
.NOTPARALLEL:

GEN := $(ROOT)/.lake/build/bin/proc_table_gen
PGEN := $(ROOT)/.lake/build/bin/proc_tree_gen
XGEN := $(ROOT)/.lake/build/bin/exec_load_gen
SGEN := $(ROOT)/.lake/build/bin/exec_stack_gen
MGEN := $(ROOT)/.lake/build/bin/sigmask_gen
TGEN := $(ROOT)/.lake/build/bin/sigtake_gen
FGEN := $(ROOT)/.lake/build/bin/sigfatal_gen
EGEN := $(ROOT)/.lake/build/bin/exitmark_gen
NGEN := $(ROOT)/.lake/build/bin/mm_gen
RGEN := $(ROOT)/.lake/build/bin/proc_mremap_gen

all: check-sigkill proc_table.o proc_tree.o exec_load.o exec_stack.o sigmask.o sigtake.o sigfatal.o exitmark.o mm.o mremap.o

$(GEN): proc_table.lean proc_table_inv.lean proc_table_step.lean proc_table_tso.lean proc_table_run.lean \
        proc_table_gen.lean proc_tree.lean proc_tree_run.lean proc_tree_inv.lean proc_tree_ops.lean proc_tree_frame.lean proc_tree_at.lean proc_tree_step.lean proc_tree_sec.lean proc_tree_exit.lean proc_tree_thm.lean proc_tree_tso.lean pager_model.lean rmap_model.lean mm_calls.lean mm_calls_c.lean mm_calls_two.lean mm_calls_lend.lean $(ROOT)/model/DRF.lean $(ROOT)/model/Run.lean \
        $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean \
        $(ROOT)/model/Tactics.lean $(ROOT)/model/Chain.lean $(ROOT)/model/Refine.lean \
        $(ROOT)/vm/kva_region_list.lean \
        $(ROOT)/concurrency/adaptive.lean $(ROOT)/concurrency/adaptive_spec.lean \
        $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && $(LAKE) build proc_table_gen proc.proc_table_tso proc.proc_tree_tso proc.pager_model proc.rmap_model proc.mm_calls_c proc.mm_calls_two proc.mm_calls_lend

$(PGEN): $(GEN) proc_tree_gen.lean
	cd $(ROOT) && $(LAKE) build proc_tree_gen

$(XGEN): exec_load.lean exec_load_gen.lean $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean \
         $(ROOT)/model/Sem.lean $(ROOT)/model/TSO.lean $(ROOT)/model/Tactics.lean \
         $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && $(LAKE) build exec_load_gen

$(SGEN): exec_stack.lean exec_stack_gen.lean $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean \
         $(ROOT)/model/Sem.lean $(ROOT)/model/TSO.lean $(ROOT)/model/Tactics.lean \
         $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && $(LAKE) build exec_stack_gen

$(MGEN): sigmask.lean sigmask_gen.lean $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean \
         $(ROOT)/model/Sem.lean $(ROOT)/model/TSO.lean $(ROOT)/model/Tactics.lean \
         $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && $(LAKE) build sigmask_gen

sigmask.c: $(MGEN)
	$(MGEN) > $@.tmp && mv $@.tmp $@

sigmask.o: sigmask.c sigmask_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

$(TGEN): sigtake.lean sigtake_step.lean sigtake_gen.lean $(ROOT)/model/Lang.lean \
         $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean $(ROOT)/model/Tactics.lean \
         $(ROOT)/concurrency/adaptive.lean $(ROOT)/concurrency/adaptive_spec.lean \
         $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && $(LAKE) build sigtake_gen

sigtake.c: $(TGEN)
	$(TGEN) > $@.tmp && mv $@.tmp $@

sigtake.o: sigtake.c sigtake_prims.h proc.h
	$(CC) $(CFLAGS) -c $< -o $@

$(FGEN): sigfatal.lean sigfatal_gen.lean $(ROOT)/model/Lang.lean \
         $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean $(ROOT)/model/Tactics.lean \
         $(ROOT)/concurrency/adaptive.lean $(ROOT)/concurrency/adaptive_spec.lean \
         $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && $(LAKE) build sigfatal_gen

sigfatal.c: $(FGEN)
	$(FGEN) > $@.tmp && mv $@.tmp $@

sigfatal.o: sigfatal.c sigfatal_prims.h proc.h
	$(CC) $(CFLAGS) -c $< -o $@

$(EGEN): exitmark.lean exitmark_gen.lean $(ROOT)/model/Lang.lean \
         $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean $(ROOT)/model/Tactics.lean \
         $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && $(LAKE) build exitmark_gen

exitmark.c: $(EGEN)
	$(EGEN) > $@.tmp && mv $@.tmp $@

exitmark.o: exitmark.c exitmark_prims.h proc.h
	$(CC) $(CFLAGS) -c $< -o $@

$(NGEN): vma.lean pager.lean mm.lean mm_inv.lean mm_step.lean mm_w1.lean mm_w2.lean mm_w3.lean mm_w4.lean mm_thm.lean \
         mm_c.lean mm_lend.lean rmap.lean futex.lean mm_gen.lean $(ROOT)/concurrency/adaptive_gate2.lean $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean \
         $(ROOT)/model/Tactics.lean $(ROOT)/model/Cut.lean $(ROOT)/model/Count.lean \
         $(ROOT)/model/Refine.lean $(ROOT)/model/TSO.lean \
         $(ROOT)/concurrency/adaptive.lean $(ROOT)/concurrency/adaptive_spec.lean \
         $(ROOT)/concurrency/adaptive_outlive.lean $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && $(LAKE) build mm_gen proc.futex proc.rmap proc.vma proc.pager proc.mm_c proc.mm_lend

mm.c: $(NGEN)
	$(NGEN) > $@.tmp && mv $@.tmp $@

mm.o: mm.c mm.h mm_prims.h $(ROOT)/files/wcount.h $(ROOT)/files/vfs.h
	$(CC) $(CFLAGS) -c $< -o $@

$(RGEN): mremap.lean mremap_gen.lean $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean \
         $(ROOT)/model/Sem.lean $(ROOT)/model/Tactics.lean \
         $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && $(LAKE) build proc_mremap_gen

mremap.c: $(RGEN)
	$(RGEN) > $@.tmp && mv $@.tmp $@

mremap.o: mremap.c mremap.h
	$(CC) $(CFLAGS) -c $< -o $@

exec_stack.c: $(SGEN)
	$(SGEN) > $@.tmp && mv $@.tmp $@

exec_stack.o: exec_stack.c exec_stack_prims.h exec_load_prims.h elf.h proc.h
	$(CC) $(CFLAGS) -c $< -o $@

exec_load.c: $(XGEN)
	$(XGEN) > $@.tmp && mv $@.tmp $@

exec_load.o: exec_load.c exec_load_prims.h elf.h proc.h
	$(CC) $(CFLAGS) -c $< -o $@

proc_table.c: $(GEN)
	$(GEN) > $@.tmp && mv $@.tmp $@

proc_table.o: proc_table.c proc_table.h proc_table_prims.h proc.h
	$(CC) $(CFLAGS) -c $< -o $@

proc_tree.c: $(PGEN)
	$(PGEN) > $@.tmp && mv $@.tmp $@

proc_tree.o: proc_tree.c proc_tree.h proc_tree_prims.h proc_table.h proc.h
	$(CC) $(CFLAGS) -c $< -o $@

check-sigkill:
	cd $(ROOT) && python3 -I tools/sigkillconst.py
	cd $(ROOT) && $(LAKE) build proc.sigkill_thm

check: check-sigkill $(GEN) $(PGEN) $(XGEN) $(SGEN) $(MGEN) $(TGEN) $(FGEN) $(NGEN) $(RGEN)
	$(GEN) | diff -u proc_table.c -
	@echo "proc_table.c matches proc_table.lean"
	$(PGEN) | diff -u proc_tree.c -
	@echo "proc_tree.c matches proc_tree.lean"
	$(XGEN) | diff -u exec_load.c -
	@echo "exec_load.c matches exec_load.lean"
	$(SGEN) | diff -u exec_stack.c -
	@echo "exec_stack.c matches exec_stack.lean"
	$(MGEN) | diff -u sigmask.c -
	@echo "sigmask.c matches sigmask.lean"
	$(TGEN) | diff -u sigtake.c -
	@echo "sigtake.c matches sigtake.lean"
	$(FGEN) | diff -u sigfatal.c -
	@echo "sigfatal.c matches sigfatal.lean"
	$(EGEN) | diff -u exitmark.c -
	@echo "exitmark.c matches exitmark.lean"
	$(NGEN) | diff -u mm.c -
	@echo "mm.c matches mm.lean"
	$(RGEN) | diff -u mremap.c -
	@echo "mremap.c matches mremap.lean"

clean:
	rm -f proc_table.o proc_table.c.tmp proc_tree.o proc_tree.c.tmp exec_load.o exec_load.c.tmp exec_stack.o exec_stack.c.tmp sigmask.o sigmask.c.tmp sigtake.o sigtake.c.tmp sigfatal.o sigfatal.c.tmp exitmark.o exitmark.c.tmp mm.o mm.c.tmp mremap.o mremap.c.tmp

.PHONY: check-sigkill all check clean
