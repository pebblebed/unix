# Lockstep build for the thread state machine: prove, emit, compile.
# thread_tso.lean is proof only (the TSO form, model/Lag.lean) and is
# named in the lake build line.
ROOT   := ..
include $(ROOT)/mk/flags.mk

GEN := $(ROOT)/.lake/build/bin/thread_gen

all: thread.o

$(GEN): thread.lean thread_tso.lean thread_gen.lean $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean \
        $(ROOT)/model/Sem.lean $(ROOT)/model/TSO.lean $(ROOT)/model/DRF.lean $(ROOT)/model/Lag.lean \
        $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && $(LAKE) build thread_gen threads.thread_tso

thread.c: $(GEN)
	$(GEN) > $@.tmp && mv $@.tmp $@

thread.o: thread.c thread.h thread_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(GEN)
	$(GEN) | diff -u thread.c -
	@echo "thread.c matches thread.lean"

clean:
	rm -f thread.o thread.c.tmp

.PHONY: all check clean
