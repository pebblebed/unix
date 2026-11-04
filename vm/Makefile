# Lockstep build for the vm directory: the kernel virtual area's map
# and unmap (kva.lean -> kva.c) are proved, emitted and checked; the
# TLB machine (tlb.lean) is proof-only and kva.lean imports it, so a
# build here checks both; kva_table.c (storage) and kva_region.c (the
# region allocator) are trusted.
ROOT := ..
include $(ROOT)/mk/flags.mk

KGEN  := $(ROOT)/.lake/build/bin/kva_gen
MODEL := $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean \
         $(ROOT)/model/Tactics.lean $(ROOT)/model/Refine.lean \
         $(ROOT)/concurrency/adaptive.lean $(ROOT)/concurrency/adaptive_spec.lean \
         $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain

all: kva.o kva_table.o kva_region.o kstack.o space.o

$(KGEN): kva.lean kva_gen.lean tlb.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build kva_gen

kva.c: $(KGEN)
	$(KGEN) > $@.tmp && mv $@.tmp $@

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

check: $(KGEN)
	$(KGEN) | diff -u kva.c -
	@echo "kva.c matches kva.lean"

clean:
	rm -f kva.o kva.c.tmp kva_table.o kva_region.o kstack.o space.o

.PHONY: all check clean
