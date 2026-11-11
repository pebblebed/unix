# Lockstep build for the interrupt-flag module.
#
#   intr.lean  --lake build-->  proofs checked, intr_gen built
#   intr_gen   --run------->  intr.c
#   intr.c     --clang----->  intr.o
#
# A failed theorem stops the first step, so no C is produced from an
# unproved model. `make check` additionally fails if the committed
# intr.c is not byte-for-byte what the Lean emits.

ROOT   := ../../..
include $(ROOT)/mk/flags.mk

GEN    := $(ROOT)/.lake/build/bin/intr_gen

all: intr.o

# fpu.lean, fpu_entry.lean, uaccess.lean and uaccess_table.lean are
# proof-only and nothing emitted in this directory imports them, so
# they are checked here by name.
$(GEN): intr.lean fpu.lean fpu_entry.lean uaccess.lean uaccess_table.lean \
        $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && $(LAKE) build intr_gen arch.x86_64.hal.fpu arch.x86_64.hal.fpu_entry \
	    arch.x86_64.hal.uaccess arch.x86_64.hal.uaccess_table

intr.c: $(GEN)
	$(GEN) > $@.tmp && mv $@.tmp $@

intr.o: intr.c intr_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(GEN)
	$(GEN) | diff -u intr.c -
	@echo "intr.c matches intr.lean"

clean:
	rm -f intr.o intr.c.tmp

.PHONY: all check clean
