# Lockstep build for the wake list: prove, emit, compile.
ROOT   := ..
include $(ROOT)/mk/flags.mk

GEN := $(ROOT)/.lake/build/bin/wakelist_gen

all: wakelist.o

$(GEN): wakelist.lean $(ROOT)/model/Lang.lean $(ROOT)/model/Sem.lean \
        $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && $(LAKE) build wakelist_gen

wakelist.c: $(GEN)
	$(GEN) > $@.tmp && mv $@.tmp $@

wakelist.o: wakelist.c wakelist.h wakelist_prims.h $(ROOT)/threads/thread.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(GEN)
	$(GEN) | diff -u wakelist.c -
	@echo "wakelist.c matches wakelist.lean"

clean:
	rm -f wakelist.o wakelist.c.tmp

.PHONY: all check clean
