# Lockstep build for lib's proved routines: memcpy, memset, memcmp,
# strlen and strncmp (string.lean, with the proofs in string_run.lean,
# which string_gen.lean imports) -> string.c, emitted and checked.
# strstr.c and panic.c are trusted C. All three objects are built by
# the root Makefile's pattern rule with the kernel's CFLAGS, whose
# -ffreestanding -fno-builtin keep the compiler from turning a byte
# loop in string.c into a call of the routine it is in.
ROOT := ..
include $(ROOT)/mk/flags.mk

# One recipe at a time, under -j too: two lake processes must not run
# at once in one workspace (lake has no lock), and check reads the
# files the rules above write.
.NOTPARALLEL:

SGEN  := $(ROOT)/.lake/build/bin/string_gen
MODEL := $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean \
         $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain

$(SGEN): string.lean string_run.lean string_gen.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build string_gen

string.c: $(SGEN)
	$(SGEN) > $@.tmp && mv $@.tmp $@

check: $(SGEN)
	$(SGEN) | diff -u string.c -
	@echo "string.c matches string.lean"

clean:
	rm -f string.c.tmp

.PHONY: check clean
