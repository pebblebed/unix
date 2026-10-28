# Lockstep build for the core lock: prove, emit, compile.
ROOT   := ..
include $(ROOT)/mk/flags.mk

GEN := $(ROOT)/.lake/build/bin/corelock_gen

all: corelock.o

$(GEN): corelock.lean corelock_gen.lean $(ROOT)/model/Lang.lean $(ROOT)/model/Sem.lean \
        $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && $(LAKE) build corelock_gen

corelock.c: $(GEN)
	$(GEN) > $@.tmp && mv $@.tmp $@

corelock.o: corelock.c corelock.h corelock_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(GEN)
	$(GEN) | diff -u corelock.c -
	@echo "corelock.c matches corelock.lean"

clean:
	rm -f corelock.o corelock.c.tmp

.PHONY: all check clean
