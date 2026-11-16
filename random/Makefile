# Lockstep build for the random generator (random/INVARIANTS.md):
#
#   wlang.lean, chacha.lean, drbg.lean, random_gen.lean
#                   --lake build-->  proofs checked, random_gen built
#   random_gen      --run------->  random.c
#   random.c        --clang----->  random.o (the root Makefile)
#
# random_glue.c is trusted C, built by the root Makefile's pattern
# rule; so is arch/x86_64/hal/rdseed.c, the seed's hardware.
#
#   random.c + random_smp.c  --host cc, -pthread-->  random_smp, run:
#                   many threads drawing at once (`make smp`; with
#                   ThreadSanitizer, `make smp-tsan`)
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

# The host's compiler and threads; the kernel's flags are not used.
HOSTCC ?= cc
SMP_SRC := random.c random_smp.c smp/concurrency/corelock.h random.h
SMP_CFLAGS := -O2 -g -pthread -Wall -Wextra -Werror -iquote smp -iquote $(ROOT)

smp: $(SMP_SRC)
	mkdir -p $(ROOT)/build
	$(HOSTCC) $(SMP_CFLAGS) -o $(ROOT)/build/random_smp random_smp.c random.c
	$(ROOT)/build/random_smp

smp-tsan: $(SMP_SRC)
	mkdir -p $(ROOT)/build
	$(HOSTCC) $(SMP_CFLAGS) -fsanitize=thread -DRANDOM_SMP_REQUESTS=2000 \
	    -o $(ROOT)/build/random_smp_tsan random_smp.c random.c
	TSAN_OPTIONS=halt_on_error=1 $(ROOT)/build/random_smp_tsan

clean:
	rm -f random.c.tmp

.PHONY: check clean smp smp-tsan
