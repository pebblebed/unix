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
        arch/$(ARCH)/hal/rtc.o \
        arch/$(ARCH)/hal/rdseed.o \
        arch/$(ARCH)/hal/vga.o \
        devices/console/printk.o \
        devices/console/console_io.o \
        devices/tty/tty.o \
        devices/tty/ldisc.o \
        devices/tty/tty_io.o \
        devices/pci/pci.o \
        devices/pci/pci_cfg.o \
        devices/virtio/virtio_pci.o \
        devices/virtio/virtq.o \
        devices/virtio/virtq_glue.o \
        devices/virtio/virtio_net.o \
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
        scheduler/runqueue3.o \
        scheduler/ccb.o \
        scheduler/sleepq.o \
        scheduler/pollwait.o \
        scheduler/loop.o \
        scheduler/sched.o \
        lib/panic.o \
        lib/string.o \
        lib/strstr.o \
        time/tick.o \
        time/epoch.o \
        random/random.o \
        random/random_glue.o \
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
        vm/slot_arena.o \
        vm/slot_arena_table.o \
        vm/kstack.o \
        vm/space.o \
        vm/space_vm.o \
        vm/space_switch.o \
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
        files/mtabd.o \
        files/tmpfs.o \
        files/tmpfs_dir.o \
        files/tmpfs_pages.o \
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
        files/eventfd.o \
        files/eventfd_alloc.o \
        files/sock.o \
        files/sock_glue.o \
        files/flight.o \
        files/unix_glue.o \
        files/sockcall.o \
        files/epoll.o \
        files/epoll_alloc.o \
        files/netdev.o \
        files/netdev_glue.o \
        files/fuse.o \
        files/fuse_glue.o \
        files/fuse_opts.o \
        files/fuse_mount.o \
        files/fuse_reply.o \
        files/fuse_node.o \
        files/fuse_vnops.o \
        files/mountcall.o \
        files/rw.o \
        files/fdcall.o \
        files/vncall.o \
        files/fdtab.o \
        files/cwdcall.o \
        files/fcntl.o \
        files/opencall.o \
        files/pipe2call.o \
        files/resolve.o \
        files/pollscan.o \
        files/mem.o

LDSCRIPT := arch/$(ARCH)/boot/kernel.ld

# The lock order checked at run time (mk/flags.mk, LOCKORDER_CHECK;
# concurrency/lockorder.h). The link binds every caller of these nine
# to concurrency/lockorder.c's __wrap_ functions; the emitted objects
# are built as with the option off. One core lock is file-local
# where it is defined (kstack_lock), so the link takes a copy of its
# object with that one symbol made global (LOCKORDER_GLOBAL: the
# copy's sections are the object's, byte for byte). The stamp's name
# carries the value, so a change of it rebuilds every object.
LOCKORDER_STAMP := build/lockorder-$(LOCKORDER_CHECK).stamp
LOCKORDER_GLOBAL :=
ifeq ($(LOCKORDER_CHECK),1)
OBJS += concurrency/lockorder.o
LOCKORDER_LDFLAGS := --wrap=adaptive_acquire --wrap=adaptive_release \
                     --wrap=thread_exit --wrap=user_return_prepare --wrap=intr_dispatch \
                     --wrap=corelock_acquire --wrap=corelock_release \
                     --wrap=corelock_serve --wrap=xcall_issue
LOCKORDER_GLOBAL := vm/kstack.o
endif
LINK_OBJS := $(foreach o,$(OBJS),$(if $(filter $(o),$(LOCKORDER_GLOBAL)),build/lockorder/$(o),$(o)))

all: lean build/kernel.bin build/widen/kernel.bin build/pipeclose/kernel.bin build/initramfs.cpio guarantees census

$(LOCKORDER_STAMP):
	@mkdir -p build
	@rm -f build/lockorder-*.stamp
	@touch $@

$(OBJS): $(LOCKORDER_STAMP)

build/lockorder/vm/kstack.o: vm/kstack.o
	@mkdir -p $(dir $@)
	$(OBJCOPY) --globalize-symbol=kstack_lock $< $@

build/kernel.elf: $(LINK_OBJS) $(LDSCRIPT)
	@mkdir -p build
	$(LD) -T $(LDSCRIPT) -z max-page-size=0x1000 --build-id=none $(LOCKORDER_LDFLAGS) -o $@ $(LINK_OBJS)

build/kernel.bin: build/kernel.elf
	$(OBJCOPY) -O binary $< $@

# The check's boot exercises, each in a kernel built for it
# (build/lockorder-selftest/N/, the wrappers with LOCKORDER_SELFTEST=N;
# concurrency/lockorder.h): 1, a tty-class lock under the demo lock;
# 2, the core class rq under console; 3, a cross-call under console;
# 4, a tty-class lock under console; 5, console under the demo lock.
# Each boot must panic naming both; each passes on its panic line and
# fails without it. 6, rq under the demo lock, must not panic: it
# passes on the line the exercise prints after the demo lock's release.
LOCKORDER_SELFTESTS := 1 2 3 4 5 6
LOCKORDER_SELFTEST_BASE := $(filter-out concurrency/lockorder.o,$(LINK_OBJS))
LOCKORDER_SELFTEST_LINE_1 := panic: lock order: tty taken holding demo
LOCKORDER_SELFTEST_LINE_2 := panic: lock order: rq taken holding console
LOCKORDER_SELFTEST_LINE_3 := panic: lock order: cross-call issued holding console
LOCKORDER_SELFTEST_LINE_4 := panic: lock order: tty taken holding core console
LOCKORDER_SELFTEST_LINE_5 := panic: lock order: core console taken holding demo
LOCKORDER_SELFTEST_LINE_6 := lock order: the boot exercise 6 passed: rq taken holding demo

# Static pattern rules, so make's own %: %.o does not reach them.
LOCKORDER_SELFTEST_OBJ := $(foreach n,$(LOCKORDER_SELFTESTS),concurrency/lockorder_selftest$(n).o)
LOCKORDER_SELFTEST_ELF := $(foreach n,$(LOCKORDER_SELFTESTS),build/lockorder-selftest/$(n)/kernel.elf)
LOCKORDER_SELFTEST_BIN := $(LOCKORDER_SELFTEST_ELF:.elf=.bin)

$(LOCKORDER_SELFTEST_OBJ): concurrency/lockorder_selftest%.o: concurrency/lockorder.c $(LOCKORDER_STAMP)
	$(CC) $(CFLAGS) -DLOCKORDER_SELFTEST=$* -MMD -MP -c $< -o $@

$(LOCKORDER_SELFTEST_ELF): build/lockorder-selftest/%/kernel.elf: $(LOCKORDER_SELFTEST_BASE) \
                          concurrency/lockorder_selftest%.o $(LDSCRIPT)
	@mkdir -p $(dir $@)
	$(LD) -T $(LDSCRIPT) -z max-page-size=0x1000 --build-id=none $(LOCKORDER_LDFLAGS) -o $@ \
	  $(LOCKORDER_SELFTEST_BASE) concurrency/lockorder_selftest$*.o

$(LOCKORDER_SELFTEST_BIN): %.bin: %.elf
	$(OBJCOPY) -O binary $< $@

# One exercise's boot; $(1) is its N.
define lockorder_boot
	@dir=build/lockorder-selftest/$(1); log=$$dir/serial.log; : > $$log; \
	$(QEMU) -cpu max -smp 4 -m 128M -kernel $$dir/kernel.bin -initrd build/initramfs.cpio \
	  -serial file:$$log -monitor none -display none -no-reboot > /dev/null 2>&1 & qemu=$$!; \
	n=0; while [ $$n -lt 60 ] && ! grep -q "$(LOCKORDER_SELFTEST_LINE_$(1))" $$log; do \
	  sleep 0.5; n=$$((n + 1)); done; \
	kill $$qemu 2>/dev/null; wait $$qemu 2>/dev/null; \
	if grep "$(LOCKORDER_SELFTEST_LINE_$(1))" $$log; then echo "lockorder-selftest $(1): PASS"; \
	else tail -5 $$log; echo "lockorder-selftest $(1): FAIL"; exit 1; fi
endef

lockorder-selftest: $(LOCKORDER_SELFTEST_BIN) build/initramfs.cpio
ifneq ($(LOCKORDER_CHECK),1)
	$(error lockorder-selftest wants LOCKORDER_CHECK=1)
endif
	$(call lockorder_boot,1)
	$(call lockorder_boot,2)
	$(call lockorder_boot,3)
	$(call lockorder_boot,4)
	$(call lockorder_boot,5)
	$(call lockorder_boot,6)

# The switch's window widened (PLAN.md, v7d and v7c2;
# vm/space_switch_prims.h, SPACE_SWITCH_WIDEN): a test-only kernel,
# the shipped one's objects but the emitted vm/space_switch.c
# compiled again with the flag, booted by the boot test's t_evict
# case. With SPACE_SWITCH_UNMASKED too, the emitted switch with its
# mask off, as before v7b's mend: `make widen-bites` runs that case
# on it WIDEN_RUNS times and counts the failures and each panic's
# kind (test/README.md); not in the gate. Neither kernel is shipped.
WIDEN_KERNELS := widen widen-unmasked
WIDEN_FLAGS_widen := -DSPACE_SWITCH_WIDEN
WIDEN_FLAGS_widen-unmasked := -DSPACE_SWITCH_WIDEN -DSPACE_SWITCH_UNMASKED
WIDEN_BASE := $(filter-out vm/space_switch.o,$(LINK_OBJS))

$(foreach k,$(WIDEN_KERNELS),build/$(k)/space_switch.o): build/%/space_switch.o: vm/space_switch.c vm/space_switch_prims.h $(LOCKORDER_STAMP)
	@mkdir -p $(dir $@)
	$(CC) $(CFLAGS) $(WIDEN_FLAGS_$*) -MMD -MP -c $< -o $@

$(foreach k,$(WIDEN_KERNELS),build/$(k)/kernel.elf): build/%/kernel.elf: $(WIDEN_BASE) build/%/space_switch.o $(LDSCRIPT)
	$(LD) -T $(LDSCRIPT) -z max-page-size=0x1000 --build-id=none $(LOCKORDER_LDFLAGS) -o $@ \
	  $(patsubst vm/space_switch.o,build/$*/space_switch.o,$(LINK_OBJS))

$(foreach k,$(WIDEN_KERNELS),build/$(k)/kernel.bin): %.bin: %.elf
	$(OBJCOPY) -O binary $< $@

WIDEN_RUNS ?= 10
widen-bites: build/kernel.bin build/widen-unmasked/kernel.bin build/initramfs.cpio
	@log=build/widen-unmasked/runs.log; : > $$log; n=0; f=0; d=0; l=0; \
	while [ $$n -lt $(WIDEN_RUNS) ]; do n=$$((n + 1)); \
	  EVICT_ONLY=1 WIDEN_KERNEL=build/widen-unmasked/kernel.bin \
	    test/boot/run.sh build/kernel.bin > $$log.run 2>&1 || f=$$((f + 1)); \
	  grep -q 'panic: space_destroy: a cpu has root' $$log.run && d=$$((d + 1)); \
	  grep -q 'panic: space_switch: cpu' $$log.run && l=$$((l + 1)); \
	  cat $$log.run >> $$log; done; \
	echo "widen-bites: the case failed in $$f of $(WIDEN_RUNS) runs; the destroy's" \
	  "check panicked in $$d, the leave of a left space in $$l (logs: $$log)"; \
	[ $$((10 * f)) -ge $$((9 * $(WIDEN_RUNS))) ]

# A pipe's close widened (PLAN.md, p4; files/pipe_alloc.c,
# PIPE_CLOSE_WIDEN): a test-only kernel, the shipped one's objects
# but two compiled again: concurrency/adaptive.c, the emitted text,
# with concurrency/release_widen.h included first (a wait between
# the release's exchange and its next touch of the lock), and
# files/pipe_alloc.c with the flag (the freed record poisoned, the
# wait and its check). Booted by the boot test's t_pipeclose case.
# Not shipped.
PIPECLOSE_OBJS := concurrency/adaptive.o files/pipe_alloc.o

build/pipeclose/adaptive.o: concurrency/adaptive.c concurrency/release_widen.h $(LOCKORDER_STAMP)
	@mkdir -p $(dir $@)
	$(CC) $(CFLAGS) -include concurrency/release_widen.h -MMD -MP -c $< -o $@

build/pipeclose/pipe_alloc.o: files/pipe_alloc.c $(LOCKORDER_STAMP)
	@mkdir -p $(dir $@)
	$(CC) $(CFLAGS) -DPIPE_CLOSE_WIDEN -MMD -MP -c $< -o $@

build/pipeclose/kernel.elf: $(filter-out $(PIPECLOSE_OBJS),$(LINK_OBJS)) build/pipeclose/adaptive.o build/pipeclose/pipe_alloc.o $(LDSCRIPT)
	$(LD) -T $(LDSCRIPT) -z max-page-size=0x1000 --build-id=none $(LOCKORDER_LDFLAGS) -o $@ \
	  $(patsubst concurrency/adaptive.o,build/pipeclose/adaptive.o,$(patsubst files/pipe_alloc.o,build/pipeclose/pipe_alloc.o,$(LINK_OBJS)))

build/pipeclose/kernel.bin: build/pipeclose/kernel.elf
	$(OBJCOPY) -O binary $< $@

# Generated C (and the user-access sites' assembly): prove, emit, and
# check before compiling.
# NOCHECK=1 skips the proofs and compiles the generated C as it is
# checked in: for the tests after a rebase (HACKING.md, "Working in
# parallel"), never for the gate itself.
ifdef NOCHECK
GEN := @true
GEN_INDEX := @true
else
GEN := $(MAKE)
GEN_INDEX := $(LAKE)
endif

# The first step: one lake build of every root of lakefile.toml (each
# lean_lib, Guarantees aside, which is built after the kernel; each
# lean_exe), so that lake schedules the whole graph with LEAN_THREADS
# and every later lake line finds nothing to do. tools/lean-roots.py
# check fails, naming it, on a root no Makefile names.
LEAN_TARGETS = $(shell python3 -I tools/lean-roots.py targets -x Guarantees)

lean: FORCE
	python3 -I tools/lean-roots.py check
	$(GEN_INDEX) build $(LEAN_TARGETS)

# One generation target a directory, its outputs depending on it, so
# that a directory's sub-make runs once under -j (a rule with several
# targets runs its recipe once a target, side by side). The sub-makes
# run lake lines and are .NOTPARALLEL, and each waits for the one
# before it (order-only, in the order a serial make reaches them), so
# no two lake processes ever run at once in the workspace: lake has no
# lock of its own. -j is for the C, the user programs and the rest.
# The + marks each line as a sub-make, which $(GEN) hides from make:
# without it a sub-make under -j warns that the jobserver is gone.
gen-hal: lean
	+$(GEN) -C arch/$(ARCH)/hal intr.c fpu.c uaccess_site.S entry.S sigframe.c uaccess_fixup.c uaccess_wrap.c sigreturn.c trap.c check
arch/$(ARCH)/hal/intr.c arch/$(ARCH)/hal/fpu.c arch/$(ARCH)/hal/uaccess_site.S arch/$(ARCH)/hal/entry.S arch/$(ARCH)/hal/sigframe.c arch/$(ARCH)/hal/uaccess_fixup.c arch/$(ARCH)/hal/uaccess_wrap.c arch/$(ARCH)/hal/sigreturn.c arch/$(ARCH)/hal/trap.c: gen-hal ;

gen-console: lean | gen-hal
	+$(GEN) -C devices/console console_io.c check
devices/console/console_io.c: gen-console ;

gen-tty: lean | gen-console
	+$(GEN) -C devices/tty ldisc.c tty_io.c check
devices/tty/ldisc.c devices/tty/tty_io.c: gen-tty ;

gen-concurrency: lean | gen-tty
	+$(GEN) -C concurrency corelock.c adaptive.c turnstile.c lend.c xcall.c check
concurrency/corelock.c concurrency/adaptive.c concurrency/turnstile.c concurrency/lend.c concurrency/xcall.c: gen-concurrency ;

gen-threads: lean | gen-concurrency
	+$(GEN) -C threads thread.c thread_life.c thread_alloc.c check
threads/thread.c threads/thread_life.c threads/thread_alloc.c: gen-threads ;

gen-scheduler: lean | gen-threads
	+$(GEN) -C scheduler wakelist.c runqueue.c runqueue3.c loop.c sleepq.c check
scheduler/wakelist.c scheduler/runqueue.c scheduler/runqueue3.c scheduler/loop.c scheduler/sleepq.c: gen-scheduler ;

gen-lib: lean | gen-scheduler
	+$(GEN) -C lib string.c check
lib/string.c: gen-lib ;

gen-time: lean | gen-lib
	+$(GEN) -C time handoff.c callout.c tick.c epoch.c check
time/handoff.c time/callout.c time/tick.c time/epoch.c: gen-time ;

gen-random: lean | gen-time
	+$(GEN) -C random random.c check
random/random.c: gen-random ;

gen-memory_management: lean | gen-random
	+$(GEN) -C memory_management page_alloc/frame.c page_alloc/share.c slab_alloc/slab.c boot_alloc.c check
memory_management/page_alloc/frame.c memory_management/page_alloc/share.c memory_management/slab_alloc/slab.c memory_management/boot_alloc.c: gen-memory_management ;

gen-vm: lean | gen-memory_management
	+$(GEN) -C vm kva.c space_vm.c space_switch.c kva_region.c slot_arena.c check
vm/kva.c vm/space_vm.c vm/space_switch.c vm/kva_region.c vm/slot_arena.c: gen-vm ;

gen-syscall: lean | gen-vm
	+$(GEN) -C syscall dispatch.c ucopy.c check
syscall/dispatch.c syscall/ucopy.c: gen-syscall ;

gen-proc: lean | gen-syscall
	+$(GEN) -C proc proc_table.c proc_tree.c exec_load.c exec_stack.c sigmask.c sigtake.c sigfatal.c check
proc/proc_table.c proc/proc_tree.c proc/exec_load.c proc/exec_stack.c proc/sigmask.c proc/sigtake.c proc/sigfatal.c: gen-proc ;

gen-files: lean | gen-proc
	+$(GEN) -C files rw.c mem.c fd.c fscontext.c vnode.c path.c pack.c mtab.c mtabd.c tmpfs_dir.c tmpfs_pages.c ifs.c pipe.c fdcall.c vncall.c fdtab.c cwdcall.c fcntl.c \
	  opencall.c pipe2call.c resolve.c pollscan.c eventfd.c sock.c epoll.c netdev.c fuse.c fuse_opts.c fuse_reply.c fuse_node.c flight.c check
files/rw.c files/mem.c files/fd.c files/fscontext.c files/vnode.c files/path.c files/pack.c files/mtab.c files/mtabd.c files/tmpfs_dir.c files/tmpfs_pages.c files/ifs.c files/pipe.c files/fdcall.c files/vncall.c files/fdtab.c files/cwdcall.c files/fcntl.c \
  files/opencall.c files/pipe2call.c files/resolve.c files/pollscan.c files/eventfd.c files/sock.c files/epoll.c files/netdev.c files/fuse.c files/fuse_opts.c files/fuse_reply.c files/fuse_node.c files/flight.c: gen-files ;

gen-pci: lean | gen-files
	+$(GEN) -C devices/pci pci_cfg.c check
devices/pci/pci_cfg.c: gen-pci ;

gen-virtio: lean | gen-pci
	+$(GEN) -C devices/virtio virtq.c check
devices/virtio/virtq.c: gen-virtio ;

GEN_DIRS := gen-hal gen-console gen-tty gen-concurrency gen-threads gen-scheduler gen-lib gen-time gen-random \
            gen-memory_management gen-vm gen-syscall gen-proc gen-files gen-pci gen-virtio

# The index of the root INVARIANTS.md's Guarantees (Guarantees.lean):
# built after the kernel, so a cited theorem that changed breaks the
# build, and its build prints the count of each status.
# After every generation target too, so its lake line runs alone.
guarantees: build/kernel.bin | $(GEN_DIRS)
	$(GEN_INDEX) build Guarantees

# The census (tools/census.py, PLAN.md g6d): every emitted listing's
# instructions sorted by how their C is tied to the term; fails on one
# in a class that lets the two differ unseen and is not in
# tools/census.allow (HACKING.md, "Rules that follow"). Lean processes
# on the built .olean files, after every lake line; NOCHECK=1 skips it
# with the proofs.
census: guarantees
	$(if $(NOCHECK),@true,python3 -I tools/census/test_prototypes.py)
	$(if $(NOCHECK),@true,python3 -I tools/census.py --check)

# The user programs (user/Makefile), rebuilt on every make like the
# generated C, and the initramfs that carries them (user/
# initramfs.manifest, tools/mkinitrd.py): the multiboot module the
# kernel mounts as its root, and the reference kernel's initrd.
USER_PROGS := user/bin/init.elf user/bin/hello.elf user/bin/t_abi.elf user/bin/t_musl.elf \
              user/bin/t_thread.elf user/bin/t_file.elf user/bin/t_tty.elf user/bin/t_job.elf user/bin/t_poll.elf user/bin/t_fault.elf user/bin/t_cow.elf user/bin/t_exec.elf user/bin/t_sigret.elf user/bin/t_region.elf user/bin/t_evict.elf user/bin/t_cap.elf user/bin/t_random.elf user/bin/x/ok user/bin/t_eventfd.elf user/bin/t_epoll.elf user/bin/t_net.elf user/bin/t_frames.elf \
              user/bin/t_gohello.elf user/bin/t_gotimers.elf user/bin/t_wait.elf user/bin/t_fusedev.elf user/bin/t_netsock.elf user/bin/t_fusehello.elf user/bin/t_fusebad.elf user/bin/gohello.elf user/bin/t_oom.elf user/bin/t_range.elf user/bin/t_unix.elf user/bin/t_storm.elf user/bin/t_hold.elf user/bin/t_anon.elf user/bin/t_anonmem.elf user/bin/t_dontneed.elf user/bin/t_touch.elf user/bin/t_fixed.elf user/bin/t_initsig.elf \
              user/bin/t_tmpfs.elf user/bin/t_tmpstress.elf user/bin/t_rdfault.elf user/bin/t_pipeclose.elf user/bin/t_trim.elf user/bin/t_procwake.elf
# One sub-make for all of them (a target a program would start one
# each under -j, side by side in one directory).
user-progs: FORCE
	$(MAKE) -C user
$(USER_PROGS): user-progs ;

build/initramfs.cpio: user/initramfs.manifest user/sh.session tools/mkinitrd.py $(USER_PROGS) user/bin/busybox
	@mkdir -p build
	python3 -I tools/mkinitrd.py user/initramfs.manifest $@

# Header dependencies, so a changed header rebuilds its users.
-include $(OBJS:.o=.d) $(foreach n,$(LOCKORDER_SELFTESTS),concurrency/lockorder_selftest$(n).d) \
  $(foreach k,$(WIDEN_KERNELS),build/$(k)/space_switch.d) build/pipeclose/adaptive.d build/pipeclose/pipe_alloc.d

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
	rm -rf build $(OBJS) $(OBJS:.o=.d) concurrency/lockorder.o concurrency/lockorder.d \
	  concurrency/lockorder_selftest*.o concurrency/lockorder_selftest*.d
	$(MAKE) -C user clean

FORCE:
.PHONY: all run run-gui test disasm clean lockorder-selftest widen-bites guarantees census lean user-progs $(GEN_DIRS) FORCE
