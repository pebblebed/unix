# Lockstep build for the syscall directory: the dispatcher
# (dispatch.lean -> dispatch.c) is proved, emitted and checked.
ROOT := ..
include $(ROOT)/mk/flags.mk

DGEN  := $(ROOT)/.lake/build/bin/dispatch_gen
MODEL := $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean \
         $(ROOT)/model/Tactics.lean $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain

all: dispatch.o

$(DGEN): dispatch.lean dispatch_gen.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build dispatch_gen

dispatch.c: $(DGEN)
	$(DGEN) > $@.tmp && mv $@.tmp $@

dispatch.o: dispatch.c syscall.h dispatch_prims.h $(ROOT)/arch/x86_64/boot/layout.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(DGEN)
	$(DGEN) | diff -u dispatch.c -
	@echo "dispatch.c matches dispatch.lean"

clean:
	rm -f dispatch.o dispatch.c.tmp

.PHONY: all check clean
