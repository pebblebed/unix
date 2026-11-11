# Lockstep build for the concurrency directory's proved modules: the
# core lock (corelock.lean -> corelock.c), the adaptive lock
# (adaptive.lean -> adaptive.c) and the turnstile (turnstile.lean ->
# turnstile.c) and the cross-call (xcall.lean -> xcall.c).
# xcall_tso.lean is proof only (the cross-call under x86-TSO,
# model/Wait.lean) and is named in the cross-call's lake build line.
ROOT   := ..
include $(ROOT)/mk/flags.mk

GEN  := $(ROOT)/.lake/build/bin/corelock_gen
AGEN := $(ROOT)/.lake/build/bin/adaptive_gen
TGEN := $(ROOT)/.lake/build/bin/turnstile_gen
XGEN := $(ROOT)/.lake/build/bin/xcall_gen
MODEL := $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean $(ROOT)/model/TSO.lean $(ROOT)/model/Tactics.lean \
         $(ROOT)/model/Refine.lean $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain

all: corelock.o adaptive.o turnstile.o xcall.o xcall_handlers.o

$(GEN): corelock.lean corelock_gen.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build corelock_gen

$(AGEN): adaptive.lean adaptive_step.lean adaptive_spec.lean adaptive_live.lean adaptive_bound.lean adaptive_progress.lean adaptive_gen.lean corelock.lean $(MODEL) \
         $(ROOT)/model/Progress.lean $(ROOT)/model/Count.lean $(ROOT)/model/Sim.lean
	cd $(ROOT) && $(LAKE) build adaptive_gen concurrency.adaptive_live concurrency.adaptive_bound concurrency.adaptive_progress

corelock.c: $(GEN)
	$(GEN) > $@.tmp && mv $@.tmp $@

adaptive.c: $(AGEN)
	$(AGEN) > $@.tmp && mv $@.tmp $@

$(TGEN): turnstile.lean turnstile_step.lean turnstile_fifo.lean turnstile_gen.lean corelock.lean $(MODEL) \
         $(ROOT)/model/Chain.lean $(ROOT)/model/Progress.lean
	cd $(ROOT) && $(LAKE) build turnstile_gen concurrency.turnstile_fifo

turnstile.c: $(TGEN)
	$(TGEN) > $@.tmp && mv $@.tmp $@

$(XGEN): xcall.lean xcall_irq.lean xcall_tso.lean xcall_gen.lean $(ROOT)/model/Chain.lean $(ROOT)/model/Count.lean \
         $(ROOT)/model/DRF.lean $(ROOT)/model/Lag.lean $(ROOT)/model/Wait.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build xcall_gen concurrency.xcall_tso

xcall.c: $(XGEN)
	$(XGEN) > $@.tmp && mv $@.tmp $@

xcall.o: xcall.c xcall.h xcall_prims.h corelock_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

xcall_handlers.o: xcall_handlers.c xcall.h xcall_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

turnstile.o: turnstile.c turnstile.h turnstile_prims.h adaptive.h $(ROOT)/threads/thread.h
	$(CC) $(CFLAGS) -c $< -o $@

corelock.o: corelock.c corelock.h corelock_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

adaptive.o: adaptive.c adaptive.h adaptive_prims.h turnstile.h $(ROOT)/scheduler/sleepq.h \
            $(ROOT)/threads/thread.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(GEN) $(AGEN) $(TGEN) $(XGEN)
	$(GEN) | diff -u corelock.c -
	@echo "corelock.c matches corelock.lean"
	$(AGEN) | diff -u adaptive.c -
	@echo "adaptive.c matches adaptive.lean"
	$(TGEN) | diff -u turnstile.c -
	@echo "turnstile.c matches turnstile.lean"
	$(XGEN) | diff -u xcall.c -
	@echo "xcall.c matches xcall.lean"

clean:
	rm -f corelock.o corelock.c.tmp adaptive.o adaptive.c.tmp turnstile.o turnstile.c.tmp xcall.o xcall.c.tmp xcall_handlers.o

.PHONY: all check clean
