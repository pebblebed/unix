# Kernel build. `make` builds build/kernel.bin, `make run` boots it
# under QEMU with serial on the terminal, `make run-gui` adds the
# text-mode display, `make test` runs the boot harness.
#
# Lean-emitted C is regenerated and checked against its model before
# anything is compiled: see arch/x86_64/hal/Makefile,
# concurrency/Makefile, threads/Makefile, scheduler/Makefile and the
# other directories with a Makefile (HACKING.md, "What builds what").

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
        arch/$(ARCH)/hal/trap_glue.o \
        arch/$(ARCH)/hal/apic.o \
        arch/$(ARCH)/hal/mmu.o \
        arch/$(ARCH)/hal/intr.o \
        arch/$(ARCH)/hal/serial.o \
        arch/$(ARCH)/hal/keyboard.o \
        arch/$(ARCH)/hal/ioapic.o \
        arch/$(ARCH)/hal/vga.o \
        devices/console/printk.o \
        devices/tty/tty.o \
        devices/tty/ldisc.o \
        devices/tty/tty_io.o \
        arch/$(ARCH)/hal/ctx.o \
        arch/$(ARCH)/hal/ctxinit.o \
        arch/$(ARCH)/hal/user.o \
        arch/$(ARCH)/hal/fpu.o \
        arch/$(ARCH)/hal/fpu_image.o \
        arch/$(ARCH)/hal/signal.o \
        arch/$(ARCH)/hal/sigframe.o \
        arch/$(ARCH)/hal/uaccess_fixup.o \
        arch/$(ARCH)/hal/uaccess_wrap.o \
        arch/$(ARCH)/hal/sigreturn.o \
        arch/$(ARCH)/hal/user_entry.o \
        arch/$(ARCH)/hal/uaccess_site.o \
        concurrency/corelock.o \
        concurrency/adaptive.o \
        concurrency/turnstile.o \
        concurrency/lend.o \
        concurrency/xcall.o \
        concurrency/xcall_handlers.o \
        threads/thread.o \
        threads/thread_life.o \
        threads/thread_alloc.o \
        threads/thread_alloc_unit.o \
        scheduler/wakelist.o \
        scheduler/runqueue.o \
        scheduler/ccb.o \
        scheduler/sleepq.o \
        scheduler/pollwait.o \
        scheduler/loop.o \
        scheduler/sched.o \
        lib/panic.o \
        lib/string.o \
        time/tick.o \
        time/callout.o \
        time/callout_glue.o \
        time/handoff.o \
        memory_management/boot_alloc.o \
        memory_management/boot_map.o \
        memory_management/page_alloc/frame.o \
        memory_management/page_alloc/share.o \
        memory_management/page_alloc/frame_table.o \
        memory_management/slab_alloc/slab.o \
        memory_management/slab_alloc/slab_table.o \
        vm/kva.o \
        vm/kva_table.o \
        vm/kva_region.o \
        vm/kva_region_table.o \
        vm/kstack.o \
        vm/space.o \
        vm/space_vm.o \
        syscall/dispatch.o \
        syscall/ucopy.o \
        proc/proc_table.o \
        proc/proc_tree.o \
        proc/exec_load.o \
        proc/exec_stack.o \
        proc/sigmask.o \
        proc/sigtake.o \
        proc/sigfatal.o \
        proc/proc.o \
        proc/exec.o \
        proc/sys.o \
        proc/signal.o \
        files/vfs.o \
        files/vnode.o \
        files/path.o \
        files/pack.o \
        files/mtab.o \
        files/ifs.o \
        files/fd.o \
        files/fd_alloc.o \
        files/fscontext.o \
        files/fscontext_alloc.o \
        files/initramfs.o \
        files/memdev.o \
        files/consdev.o \
        files/calls.o \
        files/pipe.o \
        files/pipe_alloc.o \
        files/rw.o \
        files/mem.o

LDSCRIPT := arch/$(ARCH)/boot/kernel.ld

all: build/kernel.bin build/initramfs.cpio

build/kernel.elf: $(OBJS) $(LDSCRIPT)
	@mkdir -p build
	$(LD) -T $(LDSCRIPT) -z max-page-size=0x1000 --build-id=none -o $@ $(OBJS)

build/kernel.bin: build/kernel.elf
	$(OBJCOPY) -O binary $< $@

# Generated C (and the user-access sites' assembly): prove, emit, and
# check before compiling.
# NOCHECK=1 skips the proofs and compiles the generated C as it is
# checked in: for the tests after a rebase (HACKING.md, "Working in
# parallel"), never for the gate itself.
ifdef NOCHECK
GEN := @true
else
GEN := $(MAKE)
endif
arch/$(ARCH)/hal/intr.c arch/$(ARCH)/hal/fpu.c arch/$(ARCH)/hal/uaccess_site.S arch/$(ARCH)/hal/entry.S arch/$(ARCH)/hal/sigframe.c arch/$(ARCH)/hal/uaccess_fixup.c arch/$(ARCH)/hal/uaccess_wrap.c arch/$(ARCH)/hal/sigreturn.c arch/$(ARCH)/hal/trap.c: FORCE
	$(GEN) -C arch/$(ARCH)/hal intr.c fpu.c uaccess_site.S entry.S sigframe.c uaccess_fixup.c uaccess_wrap.c sigreturn.c trap.c check

concurrency/corelock.c concurrency/adaptive.c concurrency/turnstile.c concurrency/lend.c concurrency/xcall.c: FORCE
	$(GEN) -C concurrency corelock.c adaptive.c turnstile.c lend.c xcall.c check

threads/thread.c threads/thread_life.c threads/thread_alloc.c: FORCE
	$(GEN) -C threads thread.c thread_life.c thread_alloc.c check

scheduler/wakelist.c scheduler/runqueue.c scheduler/loop.c scheduler/sleepq.c: FORCE
	$(GEN) -C scheduler wakelist.c runqueue.c loop.c sleepq.c check

time/handoff.c time/callout.c: FORCE
	$(GEN) -C time handoff.c callout.c check

memory_management/page_alloc/frame.c memory_management/page_alloc/share.c memory_management/slab_alloc/slab.c memory_management/boot_alloc.c: FORCE
	$(GEN) -C memory_management page_alloc/frame.c page_alloc/share.c slab_alloc/slab.c boot_alloc.c check

vm/kva.c vm/space_vm.c vm/kva_region.c: FORCE
	$(GEN) -C vm kva.c space_vm.c kva_region.c check

syscall/dispatch.c syscall/ucopy.c: FORCE
	$(GEN) -C syscall dispatch.c ucopy.c check

devices/tty/ldisc.c devices/tty/tty_io.c: FORCE
	$(GEN) -C devices/tty ldisc.c tty_io.c check

files/rw.c files/mem.c files/fd.c files/fscontext.c files/vnode.c files/path.c files/pack.c files/mtab.c files/ifs.c files/pipe.c: FORCE
	$(GEN) -C files rw.c mem.c fd.c fscontext.c vnode.c path.c pack.c mtab.c ifs.c pipe.c check

proc/proc_table.c proc/proc_tree.c proc/exec_load.c proc/exec_stack.c proc/sigmask.c proc/sigtake.c proc/sigfatal.c: FORCE
	$(GEN) -C proc proc_table.c proc_tree.c exec_load.c exec_stack.c sigmask.c sigtake.c sigfatal.c check

# The user programs (user/Makefile), rebuilt on every make like the
# generated C, and the initramfs that carries them (user/
# initramfs.manifest, tools/mkinitrd.py): the multiboot module the
# kernel mounts as its root, and the reference kernel's initrd.
USER_PROGS := user/bin/init.elf user/bin/hello.elf user/bin/t_abi.elf user/bin/t_musl.elf \
              user/bin/t_thread.elf user/bin/t_file.elf user/bin/t_tty.elf user/bin/t_job.elf user/bin/t_poll.elf user/bin/t_fault.elf user/bin/t_cow.elf user/bin/t_exec.elf user/bin/t_sigret.elf user/bin/x/ok
$(USER_PROGS): FORCE
	$(MAKE) -C user

build/initramfs.cpio: user/initramfs.manifest tools/mkinitrd.py $(USER_PROGS) user/bin/busybox
	@mkdir -p build
	python3 -I tools/mkinitrd.py user/initramfs.manifest $@

# Header dependencies, so a changed header rebuilds its users.
-include $(OBJS:.o=.d)

%.o: %.c
	$(CC) $(CFLAGS) -MMD -MP -c $< -o $@


%.o: %.S
	$(CC) $(ASFLAGS) $< -o $@

APPEND ?=

run: build/kernel.bin build/initramfs.cpio
	tools/qemu.sh $< -append "$(APPEND)" -display none

run-gui: build/kernel.bin build/initramfs.cpio
	tools/qemu.sh $< -append "$(APPEND)"

test: build/kernel.bin build/initramfs.cpio
	test/boot/run.sh $<

# The differential tests against the reference Linux kernel
# (test/diff/run.sh; tools/fetch-linux.sh fetches the kernel).
test-diff: build/kernel.bin build/initramfs.cpio
	test/diff/run.sh $<

disasm: build/kernel.elf
	$(OBJDUMP) -d $< | less

clean:
	rm -rf build $(OBJS) $(OBJS:.o=.d)
	$(MAKE) -C user clean

FORCE:
.PHONY: all run run-gui test disasm clean FORCE
