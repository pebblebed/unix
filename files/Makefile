# Lockstep build for the files directory's proved modules: the user
# copies (rw.lean -> rw.c), the memory devices (mem.lean -> mem.c) and
# the descriptor tables (fd.lean with fd_step.lean, fd_w1..3.lean and
# fd_inv.lean -> fd.c) are proved, emitted and checked; fd_tso.lean,
# their x86-TSO form, is proof only, named in the lake build line. vfs.c,
# fd_alloc.c, fscontext.c, initramfs.c, memdev.c and consdev.c are
# trusted C built by the root Makefile's pattern rule.
ROOT := ..
include $(ROOT)/mk/flags.mk

RWGEN  := $(ROOT)/.lake/build/bin/rw_gen
MEMGEN := $(ROOT)/.lake/build/bin/mem_gen
FDGEN  := $(ROOT)/.lake/build/bin/fd_gen
MODEL  := $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean \
          $(ROOT)/model/Tactics.lean $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain

FDLEAN := fd.lean fd_step.lean fd_w1.lean fd_w2.lean fd_w3.lean fd_inv.lean fd_tso.lean \
          fd_gen.lean $(ROOT)/model/DRF.lean $(ROOT)/model/Lag.lean \
          $(ROOT)/model/Count.lean $(ROOT)/model/Refine.lean $(ROOT)/model/Chain.lean \
          $(ROOT)/concurrency/adaptive.lean $(ROOT)/concurrency/adaptive_spec.lean

all: rw.o mem.o fd.o

$(RWGEN): rw.lean rw_gen.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build rw_gen

$(MEMGEN): mem.lean mem_gen.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build mem_gen

$(FDGEN): $(FDLEAN) $(MODEL)
	cd $(ROOT) && $(LAKE) build fd_gen files.fd_tso

rw.c: $(RWGEN)
	$(RWGEN) > $@.tmp && mv $@.tmp $@

mem.c: $(MEMGEN)
	$(MEMGEN) > $@.tmp && mv $@.tmp $@

fd.c: $(FDGEN)
	$(FDGEN) > $@.tmp && mv $@.tmp $@

rw.o: rw.c vfs.h rw_prims.h $(ROOT)/syscall/syscall.h
	$(CC) $(CFLAGS) -c $< -o $@

mem.o: mem.c mem.h
	$(CC) $(CFLAGS) -c $< -o $@

fd.o: fd.c fd.h vfs.h $(ROOT)/concurrency/adaptive.h $(ROOT)/syscall/syscall.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(RWGEN) $(MEMGEN) $(FDGEN)
	$(RWGEN) | diff -u rw.c -
	@echo "rw.c matches rw.lean"
	$(MEMGEN) | diff -u mem.c -
	@echo "mem.c matches mem.lean"
	$(FDGEN) | diff -u fd.c -
	@echo "fd.c matches fd.lean"

clean:
	rm -f rw.o mem.o fd.o rw.c.tmp mem.c.tmp fd.c.tmp

.PHONY: all check clean
