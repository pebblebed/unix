# Lockstep build for the syscall directory: the dispatcher
# (dispatch.lean -> dispatch.c) is proved, emitted and checked; the
# second half of its step theorem and the theorems of its runs are
# dispatch_step.lean's (one module passed lean's memory cap), which
# the generator imports.
# dispatch_copy.lean is proof-only and the generator does not import
# it, so it is checked here by name; it sits on the user-access
# site's machine (arch/x86_64/hal/uaccess.lean, uaccess_table.lean)
# and the file layer's chunk loops (files/rw.lean). The bodies between
# a primitive's call and the HAL's copy (ucopy.lean -> ucopy.c) are
# proved, emitted and checked the same way; ucopy_sites.lean, which
# joins them to the dispatcher's sites, is proof-only and named in
# the lake build line.
ROOT := ..
include $(ROOT)/mk/flags.mk

# One recipe at a time, under -j too: two lake processes must not run
# at once in one workspace (lake has no lock), and check reads the
# files the rules above write.
.NOTPARALLEL:

DGEN  := $(ROOT)/.lake/build/bin/dispatch_gen
MODEL := $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean \
         $(ROOT)/model/Tactics.lean $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain

UGEN  := $(ROOT)/.lake/build/bin/ucopy_gen
CLEN  := $(ROOT)/.lake/build/bin/copy_len

all: dispatch.o ucopy.o

COPY  := dispatch_copy.lean $(ROOT)/arch/x86_64/hal/uaccess.lean \
         $(ROOT)/arch/x86_64/hal/uaccess_table.lean $(ROOT)/files/rw.lean

$(DGEN): dispatch.lean dispatch_step.lean dispatch_gen.lean $(COPY) $(MODEL)
	cd $(ROOT) && $(LAKE) build dispatch_gen syscall.dispatch_copy

$(UGEN): ucopy.lean ucopy_gen.lean ucopy_sites.lean dispatch.lean dispatch_step.lean \
         $(ROOT)/arch/x86_64/hal/sigframe.lean \
         $(ROOT)/arch/x86_64/hal/uaccess_wrap.lean $(COPY) $(MODEL)
	cd $(ROOT) && $(LAKE) build ucopy_gen syscall.ucopy_sites

# The copies' lengths, the C's text against the checked range
# (test/copy_len/run.py, PLAN.md g6d): dispatch.lean's program by its
# own semantics, at every site of dispatch_copy.lean's table.
$(CLEN): dispatch.lean dispatch_step.lean dispatch_copy.lean $(ROOT)/test/copy_len/Model.lean $(COPY) $(MODEL)
	cd $(ROOT) && $(LAKE) build copy_len

dispatch.c: $(DGEN)
	$(DGEN) > $@.tmp && mv $@.tmp $@

ucopy.c: $(UGEN)
	$(UGEN) > $@.tmp && mv $@.tmp $@

dispatch.o: dispatch.c syscall.h dispatch_prims.h $(ROOT)/arch/x86_64/boot/layout.h
	$(CC) $(CFLAGS) -c $< -o $@

ucopy.o: ucopy.c syscall.h ucopy_prims.h $(ROOT)/arch/x86_64/hal/user.h $(ROOT)/lib/panic.h \
         $(ROOT)/memory_management/page_alloc/frame.h $(ROOT)/files/pipe_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(DGEN) $(UGEN) $(CLEN)
	$(DGEN) | diff -u dispatch.c -
	@echo "dispatch.c matches dispatch.lean"
	$(UGEN) | diff -u ucopy.c -
	@echo "ucopy.c matches ucopy.lean"
	python3 -I $(ROOT)/test/copy_len/run.py --model $(CLEN)

clean:
	rm -f dispatch.o dispatch.c.tmp ucopy.o ucopy.c.tmp

.PHONY: all check clean
