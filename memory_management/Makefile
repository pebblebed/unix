# Lockstep build for the memory directory: the frame allocator
# (page_alloc/frame.lean -> page_alloc/frame.c) and a frame's share
# count (page_alloc/share.lean -> page_alloc/share.c) are proved,
# emitted and checked; the boot allocator, the frame table's storage
# and the slab are trusted C.
ROOT   := ..
include $(ROOT)/mk/flags.mk

FGEN  := $(ROOT)/.lake/build/bin/frame_gen
SGEN  := $(ROOT)/.lake/build/bin/share_gen
MODEL := $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean $(ROOT)/model/Chain.lean \
         $(ROOT)/model/Tactics.lean $(ROOT)/model/Refine.lean \
         $(ROOT)/concurrency/adaptive.lean $(ROOT)/concurrency/adaptive_spec.lean \
         $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain

all: page_alloc/frame.o page_alloc/share.o page_alloc/frame_table.o boot_alloc.o slab_alloc/slab.o

$(FGEN): page_alloc/frame.lean page_alloc/frame_tso.lean page_alloc/frame_gen.lean \
         $(ROOT)/model/DRF.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build frame_gen memory_management.page_alloc.frame_tso

page_alloc/frame.c: $(FGEN)
	$(FGEN) > $@.tmp && mv $@.tmp $@

page_alloc/frame.o: page_alloc/frame.c page_alloc/frame.h page_alloc/frame_prims.h \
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

boot_alloc.o: boot_alloc.c boot_alloc.h page_alloc/frame.h
	$(CC) $(CFLAGS) -c $< -o $@

slab_alloc/slab.o: slab_alloc/slab.c slab_alloc/slab.h page_alloc/frame.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(FGEN) $(SGEN)
	$(FGEN) | diff -u page_alloc/frame.c -
	@echo "frame.c matches frame.lean"
	$(SGEN) | diff -u page_alloc/share.c -
	@echo "share.c matches share.lean"

clean:
	rm -f page_alloc/frame.o page_alloc/frame.c.tmp page_alloc/share.o page_alloc/share.c.tmp page_alloc/frame_table.o boot_alloc.o slab_alloc/slab.o

.PHONY: all check clean
