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
        devices/tty/tty.o devices/tty/pty.o files/devpts.o \
        devices/tty/ldisc.o \
        devices/tty/tty_io.o \
        devices/pci/pci.o \
        devices/pci/pci_cfg.o \
        devices/virtio/virtio_pci.o \
        devices/virtio/virtq.o \
        devices/virtio/virtq_glue.o \
        devices/virtio/virtio_blk.o \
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
        concurrency/gatelock2.o \
        concurrency/lend.o \
        concurrency/xcall.o \
        concurrency/xcall_handlers.o \
        threads/thread.o \
        threads/thread_life.o \
        threads/thread_alloc.o \
        threads/thread_alloc_unit.o \
        scheduler/wakelist.o \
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
        vm/mremap.o \
        syscall/dispatch.o \
        syscall/ucopy.o \
        proc/proc_table.o \
        proc/proc_tree.o \
        proc/exec_load.o \
        proc/exec_stack.o \
        proc/sigmask.o \
        proc/sigtake.o \
        proc/sigfatal.o \
        proc/exitmark.o \
        proc/proc.o \
        proc/mm.o \
        proc/mm_alloc.o \
        proc/mremap.o \
        proc/exec.o \
        proc/sys.o \
        proc/signal.o \
        files/vfs.o \
        files/vnode.o \
        files/path.o \
        files/pack.o \
        files/mtab.o \
        files/mtabd.o \
        files/procfs.o \
        files/tmpfs.o \
        files/tmpfs_dir.o \
        files/tmpfs_held.o \
        files/tmpfs_pages.o \
        files/ifs.o files/reclaim.o \
        files/fd.o \
        files/fd_alloc.o \
        files/fscontext.o \
        files/fscontext_alloc.o \
        files/initramfs.o \
        files/blkdev.o \
        files/memdev.o \
        files/consdev.o \
        files/flock.o \
        files/calls.o \
        files/pipe.o \
        files/fifo.o files/pipe_alloc.o \
        files/eventfd.o \
        files/eventfd_alloc.o \
        files/sock.o \
        files/sock_glue.o \
        files/flight.o \
        files/unixname.o \
        files/unix_glue.o \
        files/sockcall.o \
        files/epoll.o \
        files/epoll_alloc.o \
        files/netdev.o \
        files/netdev_glue.o \
        files/fuse.o \
        files/fuse_glue.o \
        files/fuse_opts.o \
        files/tmpfs_opts.o \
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

# The lock order checked at run time (concurrency/lockorder.h), a
# permanent part of the kernel (owner decision, 2026-11-28). The link
# binds every caller of these nine to concurrency/lockorder.c's __wrap_
# functions; the emitted objects stand outside them unchanged. One core
# lock is file-local where it is defined (kstack_lock), so the link
# takes a copy of its object with that one symbol made global
# (LOCKORDER_GLOBAL: the copy's sections are the object's, byte for
# byte).
OBJS += concurrency/lockorder.o
LOCKORDER_LDFLAGS := --wrap=adaptive_acquire --wrap=adaptive_release \
                     --wrap=thread_exit --wrap=user_return_prepare --wrap=intr_dispatch \
                     --wrap=corelock_acquire --wrap=corelock_release \
                     --wrap=corelock_serve --wrap=xcall_issue
LOCKORDER_GLOBAL := vm/kstack.o
LINK_OBJS := $(foreach o,$(OBJS),$(if $(filter $(o),$(LOCKORDER_GLOBAL)),build/lockorder/$(o),$(o)))

all: lean build/kernel.bin build/initramfs.cpio guarantees census stubcheck intrcheck bringupcheck corelocksites adaptiveinit lendersites sealcheck contractpin bodycheck diffcheck stressconst

build/lockorder/vm/kstack.o: vm/kstack.o
	@mkdir -p $(dir $@)
	$(OBJCOPY) --globalize-symbol=kstack_lock $< $@

build/kernel.elf: $(LINK_OBJS) $(LDSCRIPT)
	@mkdir -p build
	$(LD) -T $(LDSCRIPT) -z max-page-size=0x1000 --build-id=none $(LOCKORDER_LDFLAGS) -Map=build/kernel.map -o $@ $(LINK_OBJS)

build/kernel.bin: build/kernel.elf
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
	+$(GEN) -C concurrency corelock.c lend.c gatelock2.c xcall.c check
concurrency/corelock.c concurrency/lend.c concurrency/gatelock2.c concurrency/xcall.c: gen-concurrency ;

gen-threads: lean | gen-concurrency
	+$(GEN) -C threads thread.c thread_life.c thread_alloc.c check
threads/thread.c threads/thread_life.c threads/thread_alloc.c: gen-threads ;

gen-scheduler: lean | gen-threads
	+$(GEN) -C scheduler wakelist.c runqueue3.c loop.c sleepq.c check
scheduler/wakelist.c scheduler/runqueue3.c scheduler/loop.c scheduler/sleepq.c: gen-scheduler ;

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
	+$(GEN) -C vm kva.c space_vm.c space_switch.c kva_region.c slot_arena.c mremap.c check
vm/kva.c vm/space_vm.c vm/space_switch.c vm/kva_region.c vm/slot_arena.c vm/mremap.c: gen-vm ;

gen-syscall: lean | gen-vm
	+$(GEN) -C syscall dispatch.c ucopy.c check
syscall/dispatch.c syscall/ucopy.c: gen-syscall ;

gen-proc: lean | gen-syscall
	+$(GEN) -C proc proc_table.c proc_tree.c exec_load.c exec_stack.c sigmask.c sigtake.c sigfatal.c exitmark.c mm.c mremap.c check
proc/proc_table.c proc/proc_tree.c proc/exec_load.c proc/exec_stack.c proc/sigmask.c proc/sigtake.c proc/sigfatal.c proc/exitmark.c proc/mm.c proc/mremap.c: gen-proc ;

gen-files: lean | gen-proc
	+$(GEN) -C files rw.c mem.c fd.c fscontext.c vnode.c path.c pack.c mtab.c mtabd.c tmpfs_dir.c tmpfs_held.c tmpfs_pages.c ifs.c reclaim.c pipe.c fdcall.c vncall.c fdtab.c cwdcall.c fcntl.c \
	  opencall.c pipe2call.c resolve.c pollscan.c eventfd.c sock.c epoll.c netdev.c fuse.c fuse_opts.c tmpfs_opts.c fuse_reply.c fuse_node.c flight.c unixname.c check
files/rw.c files/mem.c files/fd.c files/fscontext.c files/vnode.c files/path.c files/pack.c files/mtab.c files/mtabd.c files/tmpfs_dir.c files/tmpfs_held.c files/tmpfs_pages.c files/ifs.c files/reclaim.c files/pipe.c files/fdcall.c files/vncall.c files/fdtab.c files/cwdcall.c files/fcntl.c \
  files/opencall.c files/pipe2call.c files/resolve.c files/pollscan.c files/eventfd.c files/sock.c files/epoll.c files/netdev.c files/fuse.c files/fuse_opts.c files/tmpfs_opts.c files/fuse_reply.c files/fuse_node.c files/flight.c files/unixname.c: gen-files ;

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

# What runs masked takes no lock above the core and resolves no file
# (tools/stubcheck.py; PLAN.md, x-tmpfs-busy): from every function
# handed to intr_register, and from the scheduler's pass, the linked
# kernel's call graph reaches no adaptive_acquire, no function of an
# object under files/ and no block. It reads the object code and the
# linker's map (build/kernel.map), so it runs under NOCHECK=1 too;
# after the census, so that its line is the build's last.
stubcheck: build/kernel.elf | census
	python3 -I tools/stubcheck.py --objdump $(OBJDUMP)

# Follow the linked masked paths through callees and compare with
# intr_off_max.lean and lockorder_cost.lean (PEB-1128).
intrcheck: build/kernel.elf | stubcheck
	python3 -I tools/intrcheck.py --self-test
	python3 -I tools/intrcheck.py --objdump $(OBJDUMP)

# Every adaptive-lock site reachable before boot_cpu_unmasked = true
# (tools/bringupcheck.py; Linear PEB-1122): pins the allow-listed
# bring-up sites (with acquire counts and classes) and path functions
# in build/kernel.elf, verifies console callbacks and the single
# boot_cpu_unmasked writer, and runs its own doctored-input self-test.
# Runs under NOCHECK=1 too.
bringupcheck: build/kernel.elf | intrcheck
	python3 -I tools/bringupcheck.py --objdump $(OBJDUMP)

# Every masked caller of a core lock has a term of INTR_OFF_MAX
# (tools/corelocksites.py; PLAN.md, G8p, Part 2): the default build
# binds each caller of corelock_acquire, corelock_release and
# corelock_serve to the lock-order checker's wrappers, whose work
# runs where the caller runs. A call the tool finds masked, by the
# function's own mask or by reach from a stub or the scheduler's
# pass, in a function tools/corelocksites.allow does not name with
# the link whose bound counts it, fails the build. It reads the
# object code, so it runs under NOCHECK=1 too; after the stub check,
# one line.
corelocksites: build/kernel.elf | bringupcheck
	python3 -I tools/corelocksites.py --objdump $(OBJDUMP)

# Every adaptive lock is born by ADAPTIVE_INIT (tools/adaptiveinit.py;
# Linear PEB-1099): the lending record is two words of the lock, and
# its theorems begin from a lock that lends to nobody; the gate word
# is born free (PEB-1144). The check
# reads the kernel's C: each object and each struct's member of type
# struct adaptive has one construction by the macro, and no other
# text makes a lock or names its record. It does not show that the
# construction runs before the first acquire (the tool's header says
# what else it does not). It reads source, so NOCHECK=1 keeps it;
# after the core locks' sites, one line.
adaptiveinit: | corelocksites
	python3 -I tools/adaptiveinit.py

# The seal of the adaptive lock (PLAN.md, "x-seal-lock"), two checks,
# each one line, after the stub check. tools/sealcheck.py reads the
# import lines of every .lean file: the contract's modules import
# neither pair of real bodies, the kernel's (the hand-off lock,
# concurrency/gatelock2.lean, since the switch of PEB-1144) nor the
# previous ones (concurrency/adaptive.lean, a model since); every
# module that imports the kernel's is of the lock's own family or
# is named in tools/sealcheck.allow's [kernel] part, and every
# module that imports the previous ones is named in its [previous]
# part, each with its kind and reason. So a client's proof cannot
# name an instruction of a lock, and a change of a body builds its
# list again and no more. It runs no Lean process, so NOCHECK=1
# keeps it.
# tools/contractpin.py prints the contract's statements as they
# elaborated, from the build's .olean files (`lean` with LEAN_PATH,
# as the census), and compares them with
# concurrency/adaptive_contract.pin: a statement changed without the
# recorded file changed with it fails the build.
# Nothing goes round the lender's bracket (tools/lendersites.py;
# Linear PEB-1099, S6): a lender's requeue takes a run-queue lock
# masked and marked, by three lines of trusted C that are in no
# listing (scheduler/lender_prims.h). The check reads the kernel's C:
# the emitted requeue has one caller, the bracket; the bracket has
# two, the emitted relevel and the boot's exercise; nothing else
# writes the CPU's lender word. Source text, so NOCHECK=1 keeps it.
lendersites: | adaptiveinit
	python3 -I tools/lendersites.py

sealcheck: | lendersites
	python3 -I tools/sealcheck.py

contractpin: guarantees | sealcheck
	$(if $(NOCHECK),@true,python3 -I tools/contractpin.py --check)

# Is every body a generator prints a body a program calls (PEB-1145)?
# tools/bodycheck.py runs a copy of each generator that prints
# through model/Print.lean, from the build's .olean files (`lean`
# with LEAN_PATH, as the census), and looks for each printed
# function's body, instruction for instruction, in the programs of
# the generator's module; it prints where each was found. A body in
# no program fails the build unless tools/bodycheck.allow names the
# function with its reason. It does not say which theorems are of
# the program found (the script's head). NOCHECK=1 skips it.
bodycheck: guarantees | contractpin
	$(if $(NOCHECK),@true,python3 -I tools/bodycheck.py --check)

# The differential harness's serial log filter (test/diff/filter.py;
# PEB-1151): exercises the exact filter test/diff/run.sh runs on both
# the reference Linux log and this kernel's log, including reference
# kernel messages injected mid-line. Pure Python, so NOCHECK=1 keeps it.
diffcheck: | bodycheck
	python3 -I test/diff/test_filter.py

# Kernel constants copied into user/t_tmpstress.c and
# test/boot/tmpstress_rate.sh (PEB-1119): verified against the kernel
# headers/sources and threads/thread_alloc_unit.c's _Static_asserts.
# Pure Python, so NOCHECK=1 keeps it.
stressconst: | diffcheck
	python3 -I tools/stressconst.py

# The user programs (user/Makefile), rebuilt on every make like the
# generated C, and the initramfs that carries them (user/
# initramfs.manifest, tools/mkinitrd.py): the multiboot module the
# kernel mounts as its root, and the reference kernel's initrd.
USER_PROGS := user/bin/t_dynexec.elf user/bin/libc.so user/bin/libanswer.so \
              user/bin/dynpie user/bin/dynfixed user/bin/staticpie \
              user/bin/init.elf user/bin/hello.elf user/bin/t_abi.elf user/bin/t_musl.elf \
              user/bin/t_thread.elf user/bin/t_file.elf user/bin/t_statx.elf user/bin/t_copyrange.elf user/bin/t_flock.elf user/bin/t_tty.elf user/bin/t_pty.elf user/bin/t_job.elf user/bin/t_poll.elf user/bin/t_fault.elf user/bin/t_cow.elf user/bin/t_exec.elf user/bin/t_sigret.elf user/bin/t_itimer.elf user/bin/t_region.elf user/bin/t_mmapfile.elf user/bin/t_mapshared.elf user/bin/t_mappressure.elf user/bin/t_mremap.elf user/bin/t_cap.elf user/bin/t_random.elf user/bin/x/ok user/bin/t_eventfd.elf user/bin/t_epoll.elf user/bin/t_net.elf user/bin/t_frames.elf \
              user/bin/t_gohello.elf user/bin/t_gotimers.elf user/bin/t_wait.elf user/bin/t_fusedev.elf user/bin/t_netsock.elf user/bin/t_fusehello.elf user/bin/t_fusebad.elf user/bin/t_fusewrite.elf user/bin/t_fusesetattr.elf user/bin/t_fusedir.elf user/bin/t_fusehold.elf user/bin/gohello.elf user/bin/t_oom.elf user/bin/t_range.elf user/bin/t_unix.elf user/bin/t_unixname.elf user/bin/t_storm.elf user/bin/t_hold.elf user/bin/t_anon.elf user/bin/t_anonmem.elf user/bin/t_dontneed.elf user/bin/t_touch.elf user/bin/t_fixed.elf user/bin/t_sigkill.elf user/bin/t_initsig.elf \
              user/bin/t_prctl.elf user/bin/t_cred.elf user/bin/t_procfs.elf user/bin/t_tmpfs.elf user/bin/t_tmpstress.elf user/bin/t_rdfault.elf user/bin/t_trim.elf user/bin/t_tmplink.elf user/bin/t_tmprename.elf user/bin/t_tmpmount.elf user/bin/t_chroot.elf user/bin/t_exitwait.elf user/bin/t_orphanwait.elf user/bin/t_clonetid.elf user/bin/t_getcwd.elf user/bin/t_vmshare.elf user/bin/t_execrace.elf user/bin/t_execimg.elf user/bin/t_demandexec.elf user/bin/t_stackgrow.elf user/bin/t_udp.elf user/bin/t_requeue.elf user/bin/t_spread_c.elf user/bin/t_slice_c.elf
# One sub-make for all of them (a target a program would start one
# each under -j, side by side in one directory).
user-progs: FORCE
	$(MAKE) -C user
$(USER_PROGS): user-progs ;

build/initramfs.cpio: user/initramfs.manifest user/sh.session tools/mkinitrd.py $(USER_PROGS) user/bin/busybox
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
test-diff: build/kernel.bin build/initramfs.cpio diffcheck
	test/diff/run.sh $<

disasm: build/kernel.elf
	$(OBJDUMP) -d $< | less

clean:
	rm -rf build $(OBJS) $(OBJS:.o=.d) concurrency/lockorder.o concurrency/lockorder.d
	$(MAKE) -C user clean

FORCE:
.PHONY: all run run-gui test disasm clean guarantees census stubcheck intrcheck bringupcheck corelocksites adaptiveinit lendersites sealcheck contractpin bodycheck diffcheck stressconst lean user-progs $(GEN_DIRS) FORCE
