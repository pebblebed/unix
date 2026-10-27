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
export PATH := $(HOME)/.elan/bin:$(PATH)

CC     := clang
CFLAGS := --target=x86_64-unknown-none-elf -std=c11 -ffreestanding \
          -fno-builtin -nostdlib -mno-red-zone -mgeneral-regs-only \
          -O2 -Wall -Wextra -Werror
GEN    := $(ROOT)/.lake/build/bin/intr_gen

all: intr.o

$(GEN): intr.lean $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && lake build intr_gen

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
