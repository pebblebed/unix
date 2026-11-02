# Lockstep build for the concurrency directory's proved modules: the
# core lock (corelock.lean -> corelock.c), the adaptive lock
# (adaptive.lean -> adaptive.c) and the turnstile (turnstile.lean ->
# turnstile.c).
ROOT   := ..
include $(ROOT)/mk/flags.mk

GEN  := $(ROOT)/.lake/build/bin/corelock_gen
AGEN := $(ROOT)/.lake/build/bin/adaptive_gen
TGEN := $(ROOT)/.lake/build/bin/turnstile_gen
MODEL := $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean $(ROOT)/model/TSO.lean $(ROOT)/model/Tactics.lean \
         $(ROOT)/model/Refine.lean $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain

all: corelock.o adaptive.o turnstile.o

$(GEN): corelock.lean corelock_gen.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build corelock_gen

$(AGEN): adaptive.lean adaptive_step.lean adaptive_spec.lean adaptive_gen.lean corelock.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build adaptive_gen

corelock.c: $(GEN)
	$(GEN) > $@.tmp && mv $@.tmp $@

adaptive.c: $(AGEN)
	$(AGEN) > $@.tmp && mv $@.tmp $@

$(TGEN): turnstile.lean turnstile_gen.lean corelock.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build turnstile_gen

turnstile.c: $(TGEN)
	$(TGEN) > $@.tmp && mv $@.tmp $@

turnstile.o: turnstile.c turnstile.h turnstile_prims.h adaptive.h $(ROOT)/threads/thread.h
	$(CC) $(CFLAGS) -c $< -o $@

corelock.o: corelock.c corelock.h corelock_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

adaptive.o: adaptive.c adaptive.h adaptive_prims.h turnstile.h $(ROOT)/scheduler/sleepq.h \
            $(ROOT)/threads/thread.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(GEN) $(AGEN) $(TGEN)
	$(GEN) | diff -u corelock.c -
	@echo "corelock.c matches corelock.lean"
	$(AGEN) | diff -u adaptive.c -
	@echo "adaptive.c matches adaptive.lean"
	$(TGEN) | diff -u turnstile.c -
	@echo "turnstile.c matches turnstile.lean"

clean:
	rm -f corelock.o corelock.c.tmp adaptive.o adaptive.c.tmp turnstile.o turnstile.c.tmp

.PHONY: all check clean
