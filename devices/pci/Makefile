# Lockstep build for PCI configuration access: pci.lean is proved,
# then pci_cfg.c is emitted from it by pci_gen.lean and checked (the
# address word, the data port, a BAR's kind, base and size). pci.c,
# the port traffic, its lock and the scan of bus 0, is trusted C
# built by the root Makefile's pattern rule.
ROOT := ../..
include $(ROOT)/mk/flags.mk

# One recipe at a time, under -j too: two lake processes must not run
# at once in one workspace (lake has no lock), and check reads the
# files the rules above write.
.NOTPARALLEL:

GEN   := $(ROOT)/.lake/build/bin/pci_gen
MODEL := $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean \
         $(ROOT)/model/Seq.lean $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain

all: pci_cfg.o

$(GEN): pci.lean pci_gen.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build pci_gen

pci_cfg.c: $(GEN)
	$(GEN) > $@.tmp && mv $@.tmp $@

pci_cfg.o: pci_cfg.c pci.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(GEN)
	$(GEN) | diff -u pci_cfg.c -
	@echo "pci_cfg.c matches pci.lean"

clean:
	rm -f pci_cfg.o pci_cfg.c.tmp

.PHONY: all check clean
