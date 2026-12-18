# Lockstep build for the memory directory: the frame allocator
# (page_alloc/frame.lean -> page_alloc/frame.c), a frame's share
# count (page_alloc/share.lean -> page_alloc/share.c) and the slab
# (slab_alloc/slab.lean -> slab_alloc/slab.c) are proved, emitted and
# checked, and so is the boot allocator (boot_alloc.lean ->
# boot_alloc.c); reading the boot loader's map (boot_map.c) and the
# allocators' storage (frame_table.c, slab_table.c) are trusted C.
ROOT   := ..
include $(ROOT)/mk/flags.mk

# One recipe at a time, under -j too: two lake processes must not run
# at once in one workspace (lake has no lock), and check reads the
# files the rules above write.
.NOTPARALLEL:

FGEN  := $(ROOT)/.lake/build/bin/frame_gen
SGEN  := $(ROOT)/.lake/build/bin/share_gen
KGEN  := $(ROOT)/.lake/build/bin/slab_gen
BGEN  := $(ROOT)/.lake/build/bin/boot_alloc_gen
MODEL := $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean $(ROOT)/model/Chain.lean \
         $(ROOT)/model/Tactics.lean $(ROOT)/model/Refine.lean $(ROOT)/model/Cut.lean \
         $(ROOT)/concurrency/adaptive.lean $(ROOT)/concurrency/adaptive_spec.lean \
         $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain

all: page_alloc/frame.o page_alloc/share.o page_alloc/frame_table.o boot_alloc.o boot_map.o \
     slab_alloc/slab.o \
     slab_alloc/slab_table.o

$(FGEN): page_alloc/frame.lean page_alloc/frame_c.lean page_alloc/frame_lend.lean $(ROOT)/concurrency/adaptive_gate2.lean page_alloc/frame_call.lean page_alloc/frame_tso.lean page_alloc/frame_gen.lean \
         $(ROOT)/model/DRF.lean $(ROOT)/model/Call.lean $(ROOT)/model/CallAt.lean $(ROOT)/concurrency/adaptive_call.lean \
         $(ROOT)/concurrency/adaptive_contract.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build frame_gen memory_management.page_alloc.frame_tso memory_management.page_alloc.frame_call memory_management.page_alloc.frame_lend

page_alloc/frame.c: $(FGEN)
	$(FGEN) > $@.tmp && mv $@.tmp $@

page_alloc/frame.o: page_alloc/frame.c page_alloc/frame.h page_alloc/frame_prims.h poison.h \
                    $(ROOT)/concurrency/adaptive.h
	$(CC) $(CFLAGS) -c $< -o $@

$(SGEN): page_alloc/share.lean page_alloc/share_gen.lean $(ROOT)/model/Count.lean $(ROOT)/model/TSO.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build share_gen

page_alloc/share.c: $(SGEN)
	$(SGEN) > $@.tmp && mv $@.tmp $@

page_alloc/share.o: page_alloc/share.c page_alloc/frame.h
	$(CC) $(CFLAGS) -c $< -o $@

page_alloc/frame_table.o: page_alloc/frame_table.c page_alloc/frame.h $(ROOT)/concurrency/adaptive.h
	$(CC) $(CFLAGS) -c $< -o $@

$(BGEN): boot_alloc.lean boot_alloc_inv.lean boot_alloc_gen.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build boot_alloc_gen

boot_alloc.c: $(BGEN)
	$(BGEN) > $@.tmp && mv $@.tmp $@

boot_alloc.o: boot_alloc.c boot_alloc.h boot_alloc_prims.h page_alloc/frame.h
	$(CC) $(CFLAGS) -c $< -o $@

boot_map.o: boot_map.c boot_alloc.h boot_alloc_prims.h page_alloc/frame.h \
            $(ROOT)/arch/x86_64/boot/layout.h $(ROOT)/arch/x86_64/boot/multiboot.h \
            $(ROOT)/devices/console/console.h $(ROOT)/lib/panic.h $(ROOT)/lib/string.h
	$(CC) $(CFLAGS) -c $< -o $@

$(KGEN): slab_alloc/slab.lean slab_alloc/slab_list.lean slab_alloc/slab_inv.lean \
         slab_alloc/slab_step.lean slab_alloc/slab_thm.lean slab_alloc/slab_lend.lean slab_alloc/slab_tso.lean \
         slab_alloc/slab_gen.lean $(ROOT)/model/DRF.lean $(ROOT)/model/DRFStep.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build slab_gen memory_management.slab_alloc.slab_tso memory_management.slab_alloc.slab_lend

slab_alloc/slab.c: $(KGEN)
	$(KGEN) > $@.tmp && mv $@.tmp $@

slab_alloc/slab.o: slab_alloc/slab.c slab_alloc/slab.h slab_alloc/slab_prims.h page_alloc/frame.h poison.h \
                   $(ROOT)/concurrency/adaptive.h
	$(CC) $(CFLAGS) -c $< -o $@

slab_alloc/slab_table.o: slab_alloc/slab_table.c slab_alloc/slab.h slab_alloc/slab_prims.h boot_alloc.h poison.h \
                         page_alloc/frame.h \
                         $(ROOT)/concurrency/adaptive.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(FGEN) $(SGEN) $(KGEN) $(BGEN)
	$(FGEN) | diff -u page_alloc/frame.c -
	@echo "frame.c matches frame.lean"
	$(SGEN) | diff -u page_alloc/share.c -
	@echo "share.c matches share.lean"
	$(KGEN) | diff -u slab_alloc/slab.c -
	@echo "slab.c matches slab.lean"
	$(BGEN) | diff -u boot_alloc.c -
	@echo "boot_alloc.c matches boot_alloc.lean"

clean:
	rm -f page_alloc/frame.o page_alloc/frame.c.tmp page_alloc/share.o page_alloc/share.c.tmp page_alloc/frame_table.o boot_alloc.o boot_alloc.c.tmp boot_map.o slab_alloc/slab.o \
	      slab_alloc/slab.c.tmp slab_alloc/slab_table.o

.PHONY: all check clean
