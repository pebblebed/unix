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
        arch/$(ARCH)/boot/user_test.o \
        arch/$(ARCH)/hal/smp.o \
        arch/$(ARCH)/hal/entry.o \
        arch/$(ARCH)/hal/gdt.o \
        arch/$(ARCH)/hal/idt.o \
        arch/$(ARCH)/hal/trap.o \
        arch/$(ARCH)/hal/apic.o \
        arch/$(ARCH)/hal/mmu.o \
        arch/$(ARCH)/hal/intr.o \
        arch/$(ARCH)/hal/serial.o \
        arch/$(ARCH)/hal/vga.o \
        devices/console/printk.o \
        arch/$(ARCH)/hal/ctx.o \
        arch/$(ARCH)/hal/ctxinit.o \
        arch/$(ARCH)/hal/user.o \
        arch/$(ARCH)/hal/fpu.o \
        arch/$(ARCH)/hal/signal.o \
        arch/$(ARCH)/hal/user_entry.o \
        concurrency/corelock.o \
        concurrency/adaptive.o \
        concurrency/turnstile.o \
        concurrency/xcall.o \
        threads/thread.o \
        threads/thread_alloc.o \
        scheduler/wakelist.o \
        scheduler/runqueue.o \
        scheduler/ccb.o \
        scheduler/sleepq.o \
        scheduler/loop.o \
        scheduler/sched.o \
        lib/panic.o \
        lib/string.o \
        time/tick.o \
        time/callout.o \
        time/handoff.o \
        memory_management/boot_alloc.o \
        memory_management/page_alloc/frame.o \
        memory_management/page_alloc/frame_table.o \
        memory_management/slab_alloc/slab.o \
        vm/kva.o \
        vm/kva_table.o \
        vm/kva_region.o \
        vm/kstack.o \
        vm/space.o \
        vm/space_vm.o \
        syscall/dispatch.o \
        proc/proc.o \
        proc/exec.o \
        proc/sys.o \
        proc/signal.o \
        user/images.o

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

concurrency/corelock.c concurrency/adaptive.c concurrency/turnstile.c: FORCE
	$(MAKE) -C concurrency corelock.c adaptive.c turnstile.c check

threads/thread.c: FORCE
	$(MAKE) -C threads thread.c check

scheduler/wakelist.c scheduler/runqueue.c scheduler/loop.c: FORCE
	$(MAKE) -C scheduler wakelist.c runqueue.c loop.c check

time/handoff.c: FORCE
	$(MAKE) -C time handoff.c check

memory_management/page_alloc/frame.c: FORCE
	$(MAKE) -C memory_management page_alloc/frame.c check

vm/kva.c vm/space_vm.c: FORCE
	$(MAKE) -C vm kva.c space_vm.c check

syscall/dispatch.c: FORCE
	$(MAKE) -C syscall dispatch.c check

# The user programs the kernel embeds (user/Makefile), rebuilt on
# every make like the generated C.
user/bin/init.elf user/bin/hello.elf user/bin/t_abi.elf user/bin/t_musl.elf user/bin/t_thread.elf: FORCE
	$(MAKE) -C user

user/images.o: user/images.S user/bin/init.elf user/bin/hello.elf user/bin/t_abi.elf user/bin/t_musl.elf user/bin/t_thread.elf
	$(CC) $(ASFLAGS) $< -o $@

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

# The differential tests against the reference Linux kernel
# (test/diff/run.sh; tools/fetch-linux.sh fetches the kernel).
test-diff: build/kernel.bin
	test/diff/run.sh $<

disasm: build/kernel.elf
	$(OBJDUMP) -d $< | less

clean:
	rm -rf build $(OBJS) $(OBJS:.o=.d)
	$(MAKE) -C user clean

FORCE:
.PHONY: all run run-gui test disasm clean FORCE
