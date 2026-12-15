# Lockstep build for the vm directory: the kernel virtual area's map
# and unmap (kva.lean -> kva.c) are proved, emitted and checked; the
# TLB machine (tlb.lean) is proof-only and kva.lean imports it, so a
# build here checks both; the area's region allocator likewise
# (kva_region.lean -> kva_region.c; its generator imports the list,
# invariant and step modules); kva_table.c and kva_region_table.c
# (storage) are trusted. The slot arena (slot_arena.lean ->
# slot_arena.c; its generator imports the invariant, step and TSO
# modules) likewise; slot_arena_table.c (an instance's setup and fill)
# is trusted. The TSO modules (kva_tso.lean,
# space_tso.lean, kva_region_tso.lean), the count
# (kva_region_count.lean) and the pool (kva_region_pool.lean) are
# proof-only and nothing emitted imports
# them, so they are named in the lake build lines; the eviction's
# protocol (space_evict.lean, a model) likewise; and kva_lend.lean,
# space_lend.lean, cow_lend.lean and cow_tlb_lend.lean, which are
# kva_c.lean's, space_c.lean's, cow_ref.lean's and cow_ref_tlb.lean's
# theorems of the programs with
# the LENDING lock's bodies inlined (PEB-1099, S4b). The switch, the
# handler, the eviction and the put (space_switch.lean ->
# space_switch.c; its generator imports the invariant, the stores,
# the step theorem, space_switch_thm and space_switch_masked;
# space_switch_prims.h is trusted; PLAN.md, v7c and v7c2)
# (HACKING.md, "Build times"). The check also runs
# test/space_kind/run.py: space_prims.h's space_entry, which sorts an
# entry's word by its kind for the emitted space_unmap_run and
# space_protect, compiled for the host and run against the table of
# kinds over every combination of the flag bits (no Lean).
ROOT := ..
include $(ROOT)/mk/flags.mk

# One recipe at a time, under -j too: two lake processes must not run
# at once in one workspace (lake has no lock), and check reads the
# files the rules above write.
.NOTPARALLEL:

KGEN  := $(ROOT)/.lake/build/bin/kva_gen
SGEN  := $(ROOT)/.lake/build/bin/space_gen
WGEN  := $(ROOT)/.lake/build/bin/space_switch_gen
RGEN  := $(ROOT)/.lake/build/bin/kva_region_gen
AGEN  := $(ROOT)/.lake/build/bin/slot_arena_gen
MGEN  := $(ROOT)/.lake/build/bin/vm_mremap_gen
MODEL := $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean \
         $(ROOT)/model/Tactics.lean $(ROOT)/model/Refine.lean $(ROOT)/model/Cut.lean \
         $(ROOT)/concurrency/adaptive.lean $(ROOT)/concurrency/adaptive_spec.lean \
         $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain

all: kva.o kva_table.o kva_region.o kva_region_table.o slot_arena.o slot_arena_table.o kstack.o \
     space.o space_vm.o space_switch.o mremap.o

$(KGEN): kva.lean kva_c.lean kva_lend.lean $(ROOT)/concurrency/adaptive_gate2.lean kva_tso.lean kva_walk_tso.lean kva_gen.lean tlb.lean tlb_untouched.lean $(ROOT)/model/DRF.lean \
         $(ROOT)/model/Lag.lean $(ROOT)/model/Switch.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build kva_gen vm.kva_tso vm.kva_walk_tso vm.tlb_untouched vm.kva_lend

kva.c: $(KGEN)
	$(KGEN) > $@.tmp && mv $@.tmp $@

$(SGEN): space.lean space_thr.lean $(wildcard space_step*.lean) space_sim.lean space_c.lean space_lend.lean cow_lend.lean cow_tlb_lend.lean $(ROOT)/concurrency/adaptive_gate2.lean space_tso.lean space_walk_tso.lean space_evict.lean space_prot.lean space_gen.lean tlb.lean cow.lean cow_inv.lean \
         cow_lem.lean cow_step.lean cow_thm.lean cow_tso.lean cow_ref.lean cow_ref_tlb.lean cow_ref_tso.lean cow_tlb.lean \
         $(ROOT)/memory_management/page_alloc/share.lean $(ROOT)/model/DRF.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build space_gen vm.space_tso vm.space_walk_tso vm.space_evict vm.cow_tso vm.cow_ref vm.cow_ref_tlb vm.cow_ref_tso vm.cow_tlb vm.cow_lend vm.cow_tlb_lend vm.space_lend

space_vm.c: $(SGEN)
	$(SGEN) > $@.tmp && mv $@.tmp $@

$(WGEN): $(wildcard space_switch*.lean) $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean \
         $(ROOT)/model/Sem.lean $(ROOT)/model/Tactics.lean $(ROOT)/model/Window.lean \
         $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && $(LAKE) build space_switch_gen

space_switch.c: $(WGEN)
	$(WGEN) > $@.tmp && mv $@.tmp $@

$(RGEN): kva_region.lean kva_region_list.lean kva_region_inv.lean kva_region_step.lean \
         kva_region_tso.lean kva_region_count.lean kva_region_count_tso.lean kva_region_pool.lean kva_region_gen.lean $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean \
         $(ROOT)/model/Sem.lean $(ROOT)/model/Tactics.lean $(ROOT)/model/Chain.lean \
         $(ROOT)/model/DRF.lean $(ROOT)/concurrency/corelock.lean \
         $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && $(LAKE) build kva_region_gen vm.kva_region_tso vm.kva_region_count vm.kva_region_count_tso vm.kva_region_pool

kva_region.c: $(RGEN)
	$(RGEN) > $@.tmp && mv $@.tmp $@

$(AGEN): slot_arena.lean slot_arena_inv.lean slot_arena_step.lean slot_arena_tso.lean \
         slot_arena_gen.lean $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean \
         $(ROOT)/model/Sem.lean $(ROOT)/model/Tactics.lean $(ROOT)/model/Chain.lean \
         $(ROOT)/model/DRF.lean $(ROOT)/concurrency/corelock.lean \
         $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && $(LAKE) build slot_arena_gen

slot_arena.c: $(AGEN)
	$(AGEN) > $@.tmp && mv $@.tmp $@

$(MGEN): mremap.lean mremap_sim.lean mremap_lend.lean vm_mremap_gen.lean space_prot.lean tlb.lean \
         $(ROOT)/concurrency/adaptive_gate2.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build vm_mremap_gen vm.mremap_lend

mremap.c: $(MGEN)
	$(MGEN) > $@.tmp && mv $@.tmp $@

mremap.o: mremap.c mremap.h mremap_prims.h space.h $(ROOT)/concurrency/adaptive.h $(ROOT)/concurrency/xcall.h \
          $(ROOT)/arch/x86_64/hal/mmu.h
	$(CC) $(CFLAGS) -c $< -o $@

space_vm.o: space_vm.c space.h space_prims.h $(ROOT)/concurrency/adaptive.h $(ROOT)/concurrency/xcall.h \
            $(ROOT)/arch/x86_64/hal/mmu.h
	$(CC) $(CFLAGS) -c $< -o $@

space_switch.o: space_switch.c space_switch_prims.h space.h $(ROOT)/arch/x86_64/hal/mmu.h \
                $(ROOT)/arch/x86_64/hal/mmu_prims.h $(ROOT)/arch/x86_64/hal/intr.h \
                $(ROOT)/concurrency/xcall.h $(ROOT)/scheduler/ccb.h
	$(CC) $(CFLAGS) -c $< -o $@

kva.o: kva.c kva.h kva_prims.h space.h $(ROOT)/concurrency/adaptive.h $(ROOT)/concurrency/xcall.h \
       $(ROOT)/arch/x86_64/hal/mmu.h
	$(CC) $(CFLAGS) -c $< -o $@

kva_table.o: kva_table.c kva.h $(ROOT)/concurrency/adaptive.h
	$(CC) $(CFLAGS) -c $< -o $@

kstack.o: kstack.c kstack.h kva.h kva_region.h slot_arena.h $(ROOT)/memory_management/page_alloc/frame.h \
          $(ROOT)/concurrency/corelock.h $(ROOT)/threads/thread.h $(ROOT)/arch/x86_64/boot/layout.h \
          $(ROOT)/lib/string.h $(ROOT)/lib/panic.h
	$(CC) $(CFLAGS) -c $< -o $@

kva_region.o: kva_region.c kva_region.h kva_region_prims.h $(ROOT)/arch/x86_64/boot/layout.h \
              $(ROOT)/arch/x86_64/hal/page.h $(ROOT)/concurrency/corelock.h
	$(CC) $(CFLAGS) -c $< -o $@

kva_region_table.o: kva_region_table.c kva_region.h kva_region_prims.h \
                    $(ROOT)/arch/x86_64/boot/layout.h $(ROOT)/arch/x86_64/hal/page.h \
                    $(ROOT)/concurrency/corelock.h
	$(CC) $(CFLAGS) -c $< -o $@

slot_arena.o: slot_arena.c slot_arena.h slot_arena_prims.h $(ROOT)/concurrency/corelock.h \
              $(ROOT)/lib/panic.h
	$(CC) $(CFLAGS) -c $< -o $@

slot_arena_table.o: slot_arena_table.c slot_arena.h $(ROOT)/concurrency/corelock.h \
                    $(ROOT)/arch/x86_64/boot/layout.h $(ROOT)/lib/panic.h
	$(CC) $(CFLAGS) -c $< -o $@

space.o: space.c space.h space_prims.h $(ROOT)/arch/x86_64/hal/mmu.h $(ROOT)/memory_management/page_alloc/frame.h \
         $(ROOT)/memory_management/slab_alloc/slab.h $(ROOT)/arch/x86_64/boot/layout.h \
         $(ROOT)/concurrency/xcall.h $(ROOT)/lib/string.h $(ROOT)/lib/panic.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(KGEN) $(SGEN) $(WGEN) $(RGEN) $(AGEN) $(MGEN)
	$(KGEN) | diff -u kva.c -
	@echo "kva.c matches kva.lean"
	$(SGEN) | diff -u space_vm.c -
	@echo "space_vm.c matches space.lean"
	python3 -I $(ROOT)/test/space_kind/run.py
	$(WGEN) | diff -u space_switch.c -
	@echo "space_switch.c matches space_switch.lean"
	$(RGEN) | diff -u kva_region.c -
	@echo "kva_region.c matches kva_region.lean"
	$(AGEN) | diff -u slot_arena.c -
	@echo "slot_arena.c matches slot_arena.lean"
	$(MGEN) | diff -u mremap.c -
	@echo "mremap.c matches mremap.lean"

clean:
	rm -f kva.o kva.c.tmp kva_table.o kva_region.o kva_region.c.tmp kva_region_table.o kstack.o \
	      space.o space_vm.o space_vm.c.tmp space_switch.o space_switch.c.tmp slot_arena.o slot_arena.c.tmp slot_arena_table.o \
	      mremap.o mremap.c.tmp

.PHONY: all check clean
