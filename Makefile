# Kernel build. `make` builds build/kernel.bin, `make run` boots it
# under QEMU with serial on the terminal, `make run-gui` adds the
# text-mode display, `make test` runs the boot harness.
#
# Lean-emitted C is regenerated and checked against its model before
# anything is compiled: see arch/x86_64/hal/Makefile,
# concurrency/Makefile, threads/Makefile and scheduler/Makefile.

ROOT := .
include mk/flags.mk

ARCH := x86_64

OBJS := arch/$(ARCH)/boot/boot.o \
        arch/$(ARCH)/boot/start.o \
        arch/$(ARCH)/boot/trampoline.o \
        arch/$(ARCH)/hal/smp.o \
        arch/$(ARCH)/hal/entry.o \
        arch/$(ARCH)/hal/gdt.o \
        arch/$(ARCH)/hal/idt.o \
        arch/$(ARCH)/hal/trap.o \
        arch/$(ARCH)/hal/apic.o \
        arch/$(ARCH)/hal/intr.o \
        arch/$(ARCH)/hal/serial.o \
        arch/$(ARCH)/hal/vga.o \
        devices/console/printk.o \
        arch/$(ARCH)/hal/ctx.o \
        arch/$(ARCH)/hal/ctxinit.o \
        concurrency/corelock.o \
        threads/thread.o \
        threads/thread_table.o \
        scheduler/wakelist.o \
        scheduler/runqueue.o \
        scheduler/ccb.o \
        scheduler/sched.o \
        lib/panic.o \
        lib/string.o \
        time/tick.o \
        time/callout.o \
        time/handoff.o

LDSCRIPT := arch/$(ARCH)/boot/kernel.ld

all: build/kernel.bin

build/kernel.elf: $(OBJS) $(LDSCRIPT)
	@mkdir -p build
	$(LD) -T $(LDSCRIPT) -z max-page-size=0x1000 --build-id=none -o $@ $(OBJS)

build/kernel.bin: build/kernel.elf
	$(OBJCOPY) -O binary $< $@

# Generated C: prove, emit, and check before compiling.
arch/$(ARCH)/hal/intr.c: FORCE
	$(MAKE) -C arch/$(ARCH)/hal intr.c check

concurrency/corelock.c: FORCE
	$(MAKE) -C concurrency corelock.c check

threads/thread.c: FORCE
	$(MAKE) -C threads thread.c check

scheduler/wakelist.c scheduler/runqueue.c: FORCE
	$(MAKE) -C scheduler wakelist.c runqueue.c check

time/handoff.c: FORCE
	$(MAKE) -C time handoff.c check

# The scheduler loop is proved (scheduler/loop.lean) but not yet
# emitted; the hand-written sched.c is compiled only once it holds.
scheduler/.loop.proved: FORCE
	$(MAKE) -C scheduler .loop.proved
scheduler/sched.o: scheduler/.loop.proved

# Header dependencies, so a changed header rebuilds its users.
-include $(OBJS:.o=.d)

%.o: %.c
	$(CC) $(CFLAGS) -MMD -MP -c $< -o $@


%.o: %.S
	$(CC) $(ASFLAGS) $< -o $@

APPEND ?=

run: build/kernel.bin
	tools/qemu.sh $< -append "$(APPEND)" -display none

run-gui: build/kernel.bin
	tools/qemu.sh $< -append "$(APPEND)"

test: build/kernel.bin
	test/boot/run.sh $<

disasm: build/kernel.elf
	$(OBJDUMP) -d $< | less

clean:
	rm -rf build $(OBJS) $(OBJS:.o=.d) scheduler/.loop.proved

FORCE:
.PHONY: all run run-gui test disasm clean FORCE
