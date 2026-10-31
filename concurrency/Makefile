# Lockstep build for the concurrency directory's proved modules: the
# core lock (corelock.lean -> corelock.c) and the adaptive lock
# (adaptive.lean -> adaptive.c). turnstile.c is trusted C, built by the
# root Makefile's pattern rule.
ROOT   := ..
include $(ROOT)/mk/flags.mk

GEN  := $(ROOT)/.lake/build/bin/corelock_gen
AGEN := $(ROOT)/.lake/build/bin/adaptive_gen
MODEL := $(ROOT)/model/Lang.lean $(ROOT)/model/Sem.lean $(ROOT)/model/TSO.lean $(ROOT)/model/Tactics.lean \
         $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain

all: corelock.o adaptive.o

$(GEN): corelock.lean corelock_gen.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build corelock_gen

$(AGEN): adaptive.lean adaptive_gen.lean corelock.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build adaptive_gen

corelock.c: $(GEN)
	$(GEN) > $@.tmp && mv $@.tmp $@

adaptive.c: $(AGEN)
	$(AGEN) > $@.tmp && mv $@.tmp $@

corelock.o: corelock.c corelock.h corelock_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

adaptive.o: adaptive.c adaptive.h adaptive_prims.h turnstile.h $(ROOT)/scheduler/sleepq.h \
            $(ROOT)/threads/thread.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(GEN) $(AGEN)
	$(GEN) | diff -u corelock.c -
	@echo "corelock.c matches corelock.lean"
	$(AGEN) | diff -u adaptive.c -
	@echo "adaptive.c matches adaptive.lean"

clean:
	rm -f corelock.o corelock.c.tmp adaptive.o adaptive.c.tmp

.PHONY: all check clean
