# Lockstep build for the random generator (random/INVARIANTS.md):
#
#   wlang.lean, chacha.lean, drbg.lean, random_gen.lean
#                   --lake build-->  proofs checked, random_gen built
#   random_gen      --run------->  random.c
#   random.c        --clang----->  random.o (the root Makefile)
#
# random_glue.c is trusted C, built by the root Makefile's pattern
# rule; so is arch/x86_64/hal/rdseed.c, the seed's hardware.
ROOT   := ..
include $(ROOT)/mk/flags.mk

# One recipe at a time, under -j too: two lake processes must not run
# at once in one workspace (lake has no lock), and check reads the
# files the rules above write.
.NOTPARALLEL:

RGEN := $(ROOT)/.lake/build/bin/random_gen

RANDOM_LEAN := wlang.lean chacha.lean drbg.lean random_gen.lean $(ROOT)/lakefile.toml \
        $(ROOT)/lean-toolchain

# The generator imports drbg.lean and through it chacha.lean, so no C
# is emitted from a failed proof.
$(RGEN): $(RANDOM_LEAN)
	cd $(ROOT) && $(LAKE) build random_gen

random.c: $(RGEN)
	$(RGEN) > $@.tmp && mv $@.tmp $@

check: $(RGEN)
	$(RGEN) | diff -u random.c -
	@echo "random.c matches drbg.lean"

clean:
	rm -f random.c.tmp

.PHONY: check clean
