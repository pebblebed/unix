# Lockstep build for the console's write: printk.lean is proved, then
# console_io.c (console_write) is emitted from it by printk_gen.lean
# and checked. printk.c, the format's walk, console_emit and the
# console lock, is trusted C built by the root Makefile's pattern rule.
ROOT := ../..
include $(ROOT)/mk/flags.mk

# One recipe at a time, under -j too: two lake processes must not run
# at once in one workspace (lake has no lock), and check reads the
# files the rules above write.
.NOTPARALLEL:

GEN   := $(ROOT)/.lake/build/bin/printk_gen
MODEL := $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean \
         $(ROOT)/model/Refine.lean $(ROOT)/model/Tactics.lean $(ROOT)/model/TSO.lean \
         $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain

all: console_io.o

$(GEN): printk.lean printk_gen.lean $(ROOT)/concurrency/corelock.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build printk_gen

console_io.c: $(GEN)
	$(GEN) > $@.tmp && mv $@.tmp $@

console_io.o: console_io.c console_io_prims.h console.h $(ROOT)/concurrency/corelock.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(GEN)
	$(GEN) | diff -u console_io.c -
	@echo "console_io.c matches printk.lean"

clean:
	rm -f console_io.o console_io.c.tmp

.PHONY: all check clean
