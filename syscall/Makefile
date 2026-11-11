# Lockstep build for the syscall directory: the dispatcher
# (dispatch.lean -> dispatch.c) is proved, emitted and checked.
# dispatch_copy.lean is proof-only and the generator does not import
# it, so it is checked here by name; it sits on the user-access
# site's machine (arch/x86_64/hal/uaccess.lean, uaccess_table.lean)
# and the file layer's chunk loops (files/rw.lean).
ROOT := ..
include $(ROOT)/mk/flags.mk

DGEN  := $(ROOT)/.lake/build/bin/dispatch_gen
MODEL := $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean \
         $(ROOT)/model/Tactics.lean $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain

all: dispatch.o

COPY  := dispatch_copy.lean $(ROOT)/arch/x86_64/hal/uaccess.lean \
         $(ROOT)/arch/x86_64/hal/uaccess_table.lean $(ROOT)/files/rw.lean

$(DGEN): dispatch.lean dispatch_gen.lean $(COPY) $(MODEL)
	cd $(ROOT) && $(LAKE) build dispatch_gen syscall.dispatch_copy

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
