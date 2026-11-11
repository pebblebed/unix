# Lockstep build for the interrupt-flag module.
#
#   intr.lean  --lake build-->  proofs checked, intr_gen built
#   intr_gen   --run------->  intr.c
#   intr.c     --clang----->  intr.o
#
# A failed theorem stops the first step, so no C is produced from an
# unproved model. `make check` additionally fails if the committed
# intr.c is not byte-for-byte what the Lean emits.
#
# The user-access sites go the same way, as assembly:
#
#   uaccess.lean, uaccess_table.lean  --lake build-->  proofs checked,
#                                                      uaccess_gen built
#   uaccess_gen     --run------->  uaccess_site.S
#   uaccess_site.S  --clang----->  uaccess_site.o (the root Makefile)

ROOT   := ../../..
include $(ROOT)/mk/flags.mk

GEN    := $(ROOT)/.lake/build/bin/intr_gen
UGEN   := $(ROOT)/.lake/build/bin/uaccess_gen

all: intr.o uaccess_site.S

# fpu.lean and fpu_entry.lean are proof-only and nothing emitted
# imports them, so they are checked here by name.
$(GEN): intr.lean fpu.lean fpu_entry.lean $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && $(LAKE) build intr_gen arch.x86_64.hal.fpu arch.x86_64.hal.fpu_entry

# The generator imports uaccess_table.lean, which imports uaccess.lean:
# no assembly from a failed proof.
$(UGEN): uaccess.lean uaccess_table.lean uaccess_gen.lean $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && $(LAKE) build uaccess_gen

uaccess_site.S: $(UGEN)
	$(UGEN) > $@.tmp && mv $@.tmp $@

intr.c: $(GEN)
	$(GEN) > $@.tmp && mv $@.tmp $@

intr.o: intr.c intr_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(GEN) $(UGEN)
	$(GEN) | diff -u intr.c -
	@echo "intr.c matches intr.lean"
	$(UGEN) | diff -u uaccess_site.S -
	@echo "uaccess_site.S matches uaccess.lean"

clean:
	rm -f intr.o intr.c.tmp uaccess_site.S.tmp

.PHONY: all check clean
