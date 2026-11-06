# Lockstep build for the vm directory: the kernel virtual area's map
# and unmap (kva.lean -> kva.c) are proved, emitted and checked; the
# TLB machine (tlb.lean) is proof-only and kva.lean imports it, so a
# build here checks both; kva_table.c (storage) and kva_region.c (the
# region allocator) are trusted. The TSO modules (kva_tso.lean,
# space_tso.lean) are proof-only and nothing emitted imports them, so
# they are named in the lake build lines (HACKING.md, "Build times").
ROOT := ..
include $(ROOT)/mk/flags.mk

KGEN  := $(ROOT)/.lake/build/bin/kva_gen
SGEN  := $(ROOT)/.lake/build/bin/space_gen
MODEL := $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean \
         $(ROOT)/model/Tactics.lean $(ROOT)/model/Refine.lean \
         $(ROOT)/concurrency/adaptive.lean $(ROOT)/concurrency/adaptive_spec.lean \
         $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain

all: kva.o kva_table.o kva_region.o kstack.o space.o space_vm.o

$(KGEN): kva.lean kva_tso.lean kva_gen.lean tlb.lean $(ROOT)/model/DRF.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build kva_gen vm.kva_tso

kva.c: $(KGEN)
	$(KGEN) > $@.tmp && mv $@.tmp $@

$(SGEN): space.lean space_sim.lean space_tso.lean space_prot.lean space_gen.lean tlb.lean \
         $(ROOT)/model/DRF.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build space_gen vm.space_tso

space_vm.c: $(SGEN)
	$(SGEN) > $@.tmp && mv $@.tmp $@

space_vm.o: space_vm.c space.h space_prims.h $(ROOT)/concurrency/adaptive.h $(ROOT)/concurrency/xcall.h \
            $(ROOT)/arch/x86_64/hal/mmu.h
	$(CC) $(CFLAGS) -c $< -o $@

kva.o: kva.c kva.h kva_prims.h space.h $(ROOT)/concurrency/adaptive.h $(ROOT)/concurrency/xcall.h \
       $(ROOT)/arch/x86_64/hal/mmu.h
	$(CC) $(CFLAGS) -c $< -o $@

kva_table.o: kva_table.c kva.h $(ROOT)/concurrency/adaptive.h
	$(CC) $(CFLAGS) -c $< -o $@

kstack.o: kstack.c kstack.h kva.h kva_region.h $(ROOT)/memory_management/page_alloc/frame.h \
          $(ROOT)/concurrency/corelock.h $(ROOT)/threads/thread.h
	$(CC) $(CFLAGS) -c $< -o $@

kva_region.o: kva_region.c kva_region.h $(ROOT)/arch/x86_64/boot/layout.h $(ROOT)/arch/x86_64/hal/page.h \
              $(ROOT)/concurrency/corelock.h
	$(CC) $(CFLAGS) -c $< -o $@

space.o: space.c space.h $(ROOT)/arch/x86_64/hal/mmu.h $(ROOT)/memory_management/page_alloc/frame.h \
         $(ROOT)/memory_management/slab_alloc/slab.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(KGEN) $(SGEN)
	$(KGEN) | diff -u kva.c -
	@echo "kva.c matches kva.lean"
	$(SGEN) | diff -u space_vm.c -
	@echo "space_vm.c matches space.lean"

clean:
	rm -f kva.o kva.c.tmp kva_table.o kva_region.o kstack.o space.o space_vm.o space_vm.c.tmp

.PHONY: all check clean
