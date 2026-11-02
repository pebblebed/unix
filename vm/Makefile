# Proof-only directory: vm/tlb.lean emits no C yet. `make check`
# elaborates it; the root Makefile runs this on every build.
ROOT := ..
include $(ROOT)/mk/flags.mk

all: check

check:
	cd $(ROOT) && $(LAKE) build vm.tlb
	@echo "vm/tlb.lean checked"

clean:

.PHONY: all check clean
