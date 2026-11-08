# Lockstep build for the files directory's proved modules: the user
# copies (rw.lean -> rw.c) and the memory devices (mem.lean -> mem.c)
# are proved, emitted and checked. vfs.c, fd.c, initramfs.c, memdev.c
# and consdev.c are trusted C built by the root Makefile's pattern rule.
ROOT := ..
include $(ROOT)/mk/flags.mk

RWGEN  := $(ROOT)/.lake/build/bin/rw_gen
MEMGEN := $(ROOT)/.lake/build/bin/mem_gen
MODEL  := $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean \
          $(ROOT)/model/Tactics.lean $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain

all: rw.o mem.o

$(RWGEN): rw.lean rw_gen.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build rw_gen

$(MEMGEN): mem.lean mem_gen.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build mem_gen

rw.c: $(RWGEN)
	$(RWGEN) > $@.tmp && mv $@.tmp $@

mem.c: $(MEMGEN)
	$(MEMGEN) > $@.tmp && mv $@.tmp $@

rw.o: rw.c vfs.h rw_prims.h $(ROOT)/syscall/syscall.h
	$(CC) $(CFLAGS) -c $< -o $@

mem.o: mem.c mem.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(RWGEN) $(MEMGEN)
	$(RWGEN) | diff -u rw.c -
	@echo "rw.c matches rw.lean"
	$(MEMGEN) | diff -u mem.c -
	@echo "mem.c matches mem.lean"

clean:
	rm -f rw.o mem.o rw.c.tmp mem.c.tmp

.PHONY: all check clean
