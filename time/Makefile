# Lockstep build for the time directory's proved module: the handoff
# (handoff.lean -> handoff.c). tick.c and callout.c are trusted C and
# are built by the root Makefile's pattern rule.
ROOT   := ..
include $(ROOT)/mk/flags.mk

GEN := $(ROOT)/.lake/build/bin/handoff_gen

all: handoff.o

$(GEN): handoff.lean $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain
	cd $(ROOT) && $(LAKE) build handoff_gen

handoff.c: $(GEN)
	$(GEN) > $@.tmp && mv $@.tmp $@

handoff.o: handoff.c handoff.h handoff_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(GEN)
	$(GEN) | diff -u handoff.c -
	@echo "handoff.c matches handoff.lean"

clean:
	rm -f handoff.o handoff.c.tmp

.PHONY: all check clean
