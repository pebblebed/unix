# Lockstep build for the virtio split virtqueue: virtq.lean's program
# is proved (virtq_inv.lean, virtq_step.lean, virtq_thm.lean), then
# virtq.c is emitted from it by virtq_gen.lean and checked; the
# driver under x86-TSO, virtq_tso.lean, and the interrupt stub's
# bound, net_stub.lean, are proof only and named in the lake build
# line, as are the TSO machine joined to the contract device,
# virtq_join.lean, and the functions' bound, virtq_bound.lean. The
# transport (virtio_pci.c), the queue's making and selftest
# (virtq_glue.c) and the network device (virtio_net.c) are trusted C
# built by the root Makefile's pattern rule.
ROOT := ../..
include $(ROOT)/mk/flags.mk

# One recipe at a time, under -j too: two lake processes must not run
# at once in one workspace (lake has no lock), and check reads the
# files the rules above write.
.NOTPARALLEL:

GEN   := $(ROOT)/.lake/build/bin/virtq_gen
MODEL := $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean \
         $(ROOT)/model/Count.lean $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain

all: virtq.o

$(GEN): virtq.lean virtq_inv.lean virtq_step.lean virtq_thm.lean virtq_gen.lean virtq_tso.lean \
        net_stub.lean virtq_join.lean virtq_bound.lean $(MODEL) $(ROOT)/model/TSO.lean $(ROOT)/model/DRF.lean
	cd $(ROOT) && $(LAKE) build virtq_gen devices.virtio.virtq_tso devices.virtio.net_stub \
	  devices.virtio.virtq_join devices.virtio.virtq_bound

virtq.c: $(GEN)
	$(GEN) > $@.tmp && mv $@.tmp $@

virtq.o: virtq.c virtq.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(GEN)
	$(GEN) | diff -u virtq.c -
	@echo "virtq.c matches virtq.lean"

clean:
	rm -f virtq.o virtq.c.tmp

.PHONY: all check clean
