# The boot exercise's user programs: Linux x86-64 ELF
# executables, freestanding, built with the kernel's clang and ld.lld
# and carried by the initramfs (initramfs.manifest, tools/mkinitrd.py). The baseline x86-64
# instruction set (SSE2, no AVX): the kernel keeps the x87, SSE and
# MXCSR state across every crossing (arch/x86_64/hal/fpu.h) and does
# not enable XSAVE.
ROOT := ..
include $(ROOT)/mk/flags.mk

UCFLAGS := --target=x86_64-unknown-linux-elf -std=c11 -ffreestanding -fno-builtin -nostdlib \
           -fno-pic -fno-pie -fno-stack-protector \
           -fno-asynchronous-unwind-tables -O2 -g -Wall -Wextra -Werror -I.
UASFLAGS := --target=x86_64-unknown-linux-elf -c -g

GO_PROGS := bin/t_gohello.elf bin/t_gotimers.elf
PROGS := bin/init.elf bin/hello.elf bin/t_abi.elf bin/t_musl.elf bin/t_thread.elf bin/t_file.elf bin/t_statx.elf bin/t_copyrange.elf bin/t_flock.elf bin/t_tty.elf bin/t_pty.elf bin/t_cred.elf bin/t_job.elf bin/t_poll.elf bin/t_fault.elf bin/t_cow.elf bin/t_exec.elf bin/t_sigret.elf bin/t_itimer.elf bin/t_region.elf bin/t_link.elf bin/t_mmap.elf bin/t_mmapfile.elf bin/t_mapshared.elf bin/t_mappressure.elf bin/t_mremap.elf bin/t_bss.elf bin/t_bssexec.elf bin/t_cap.elf bin/t_eventfd.elf bin/t_epoll.elf bin/t_random.elf bin/t_grow.elf bin/t_blkdev.elf bin/t_blkdev_diff.elf bin/t_net.elf bin/t_bigro.elf bin/t_bigroexec.elf bin/t_bigmem.elf bin/t_frames.elf bin/t_wait.elf bin/t_fusedev.elf bin/t_fusemount.elf bin/t_fusehello.elf bin/t_fusebad.elf bin/t_fusewrite.elf bin/t_fusesetattr.elf bin/t_fusedir.elf bin/t_fusehold.elf bin/t_oom.elf bin/t_range.elf bin/t_unix.elf bin/t_unixname.elf bin/t_storm.elf bin/t_hold.elf bin/t_anon.elf bin/t_anonmem.elf bin/t_dontneed.elf bin/t_touch.elf bin/t_fixed.elf bin/t_sigkill.elf bin/t_initsig.elf bin/t_netsock.elf $(GO_PROGS) bin/t_prctl.elf bin/t_procfs.elf bin/t_tmpfs.elf bin/t_tmpstress.elf bin/t_rdfault.elf bin/t_trim.elf bin/t_tmpmount.elf bin/t_chroot.elf bin/t_exitwait.elf bin/t_orphanwait.elf bin/t_clonetid.elf bin/t_tmplink.elf bin/t_tmprename.elf bin/t_getcwd.elf bin/t_vmshare.elf bin/t_execrace.elf bin/t_execimg.elf bin/t_demandexec.elf bin/t_stackgrow.elf bin/t_dynexec.elf bin/t_udp.elf bin/t_resolv.elf bin/t_requeue.elf bin/t_spread_c.elf bin/t_slice_c.elf

DYN_PROGS := bin/libc.so bin/libanswer.so bin/dynpie bin/dynfixed bin/staticpie

all: $(DYN_PROGS) $(PROGS) bin/gohello.elf bin/x/ok

# The hostile images of the exec test (t_exec.c): tools/mkhostile.py's
# table applied to hello.elf, and its check that the manifest lists
# them.
bin/x/ok: bin/hello.elf $(ROOT)/tools/mkhostile.py initramfs.manifest
	python3 -I $(ROOT)/tools/mkhostile.py bin/hello.elf bin/x initramfs.manifest

# t_musl, t_thread, t_prctl, t_file, t_statx, t_copyrange, t_flock, t_tty, t_job, t_poll, t_fault, t_cow, t_exec, t_sigret, t_itimer, t_region, t_link, t_mmap, t_bss, t_bssexec, t_cap, t_random, t_eventfd, t_epoll, t_grow, t_net, t_bigro, t_bigroexec, t_bigmem, t_wait, t_fusedev, t_fusemount, t_fusehello, t_fusebad, t_fusewrite, t_fusesetattr, t_fusedir, t_fusehold, t_oom, t_range, t_unix, t_unixname, t_storm, t_hold, t_anon, t_anonmem, t_dontneed, t_touch, t_fixed, t_sigkill, t_initsig, t_netsock, t_tmpfs, t_tmpstress, t_rdfault, t_trim, t_tmpmount, t_chroot, t_tmplink, t_tmprename, t_getcwd, t_vmshare, t_execrace, t_execimg, t_demandexec, t_stackgrow, t_dynexec, t_udp, t_resolv (the netd judge's, test/netd), t_requeue (the requeue stress, not in the gate), t_spread_c (placement at creation, sp2) and t_slice_c (a slice's end, the boot harness's) are hosted C against musl (tools/musl-build.sh;
# syscall/ABI.md). The binaries are not checked in: where the musl
# prefix is absent it is built first (about ten seconds, from the
# release file of musl 1.2.5 in third_party/).
MUSL ?= $(HOME)/src/musl-src/prefix
MCFLAGS := --target=x86_64-linux-musl -std=c11 -D_GNU_SOURCE -nostdinc -isystem $(MUSL)/include \
           -fno-pic -fno-pie -fno-stack-protector \
           -fno-asynchronous-unwind-tables -O2 -g -Wall -Wextra -Werror

$(MUSL)/lib/libc.a:
	$(ROOT)/tools/musl-build.sh $(dir $(patsubst %/,%,$(MUSL)))musl $(MUSL)

t_storm.o t_tmpstress.o t_fusesetattr.o: warm_image.h
t_pty.o t_blkdev.o t_mapshared.o t_dynexec.o t_stackgrow.o t_procfs.o t_chroot.o t_flock.o t_netsock.o t_udp.o t_itimer.o t_fusesetattr.o t_fusewrite.o: frame_words.h
t_sigkill.o: frame_words.h ../files/netsock.h

t_musl.o t_thread.o t_file.o t_statx.o t_copyrange.o t_flock.o t_tty.o t_pty.o t_cred.o t_job.o t_poll.o t_fault.o t_cow.o t_exec.o t_sigret.o t_itimer.o t_region.o t_link.o t_mmap.o t_mmapfile.o t_mapshared.o t_mappressure.o t_mremap.o t_bss.o t_bssexec.o t_cap.o t_eventfd.o t_epoll.o t_random.o t_grow.o t_blkdev.o t_blkdev_diff.o t_net.o t_bigro.o t_bigroexec.o t_bigmem.o t_frames.o t_wait.o t_fusedev.o t_fusemount.o t_fusehello.o t_fusebad.o t_fusewrite.o t_fusesetattr.o t_fusedir.o t_fusehold.o t_oom.o t_range.o t_unix.o t_unixname.o t_storm.o t_hold.o t_anon.o t_anonmem.o t_dontneed.o t_touch.o t_fixed.o t_sigkill.o t_initsig.o t_netsock.o t_prctl.o t_procfs.o t_tmpfs.o t_tmpstress.o t_rdfault.o t_trim.o t_tmpmount.o t_chroot.o t_exitwait.o t_orphanwait.o t_clonetid.o t_tmplink.o t_tmprename.o t_getcwd.o t_vmshare.o t_execrace.o t_execimg.o t_demandexec.o t_stackgrow.o t_dynexec.o t_udp.o t_resolv.o t_requeue.o t_spread_c.o t_slice_c.o: %.o: %.c $(MUSL)/lib/libc.a
	$(CC) $(MCFLAGS) -c $< -o $@

bin/t_musl.elf bin/t_thread.elf bin/t_file.elf bin/t_statx.elf bin/t_copyrange.elf bin/t_flock.elf bin/t_tty.elf bin/t_pty.elf bin/t_cred.elf bin/t_job.elf bin/t_poll.elf bin/t_fault.elf bin/t_cow.elf bin/t_exec.elf bin/t_sigret.elf bin/t_itimer.elf bin/t_region.elf bin/t_link.elf bin/t_mmap.elf bin/t_mmapfile.elf bin/t_mapshared.elf bin/t_mappressure.elf bin/t_mremap.elf bin/t_bss.elf bin/t_bssexec.elf bin/t_cap.elf bin/t_eventfd.elf bin/t_epoll.elf bin/t_random.elf bin/t_grow.elf bin/t_blkdev.elf bin/t_blkdev_diff.elf bin/t_net.elf bin/t_bigro.elf bin/t_bigroexec.elf bin/t_bigmem.elf bin/t_frames.elf bin/t_wait.elf bin/t_fusedev.elf bin/t_fusemount.elf bin/t_fusehello.elf bin/t_fusebad.elf bin/t_fusewrite.elf bin/t_fusesetattr.elf bin/t_fusedir.elf bin/t_fusehold.elf bin/t_oom.elf bin/t_range.elf bin/t_unix.elf bin/t_unixname.elf bin/t_storm.elf bin/t_hold.elf bin/t_anon.elf bin/t_anonmem.elf bin/t_dontneed.elf bin/t_touch.elf bin/t_fixed.elf bin/t_sigkill.elf bin/t_initsig.elf bin/t_netsock.elf bin/t_prctl.elf bin/t_procfs.elf bin/t_tmpfs.elf bin/t_tmpstress.elf bin/t_rdfault.elf bin/t_trim.elf bin/t_tmpmount.elf bin/t_chroot.elf bin/t_exitwait.elf bin/t_orphanwait.elf bin/t_clonetid.elf bin/t_tmplink.elf bin/t_tmprename.elf bin/t_getcwd.elf bin/t_vmshare.elf bin/t_execrace.elf bin/t_execimg.elf bin/t_demandexec.elf bin/t_stackgrow.elf bin/t_dynexec.elf bin/t_udp.elf bin/t_resolv.elf bin/t_requeue.elf bin/t_spread_c.elf bin/t_slice_c.elf: bin/%.elf: %.o
	@mkdir -p bin
	$(LD) -static -z separate-code -o $@ $(MUSL)/lib/crt1.o $(MUSL)/lib/crti.o $< \
	    $(MUSL)/lib/libc.a $(MUSL)/lib/crtn.o

bin/%.elf: %.o crt0.o
	@mkdir -p bin
	$(LD) -static -z separate-code -o $@ crt0.o $<

%.o: %.c sys.h sigtest.h
	$(CC) $(UCFLAGS) -c $< -o $@

crt0.o: crt0.S
	$(CC) $(UASFLAGS) $< -o $@

# t_gohello and t_gotimers are Go, the standard library only
# (go/t_gohello, go/t_gotimers): static, cgo off, by the toolchain
# GO_VERSION, which any installed go of 1.21 or later fetches from the
# module proxy and keeps in the user's module cache (HACKING.md, "Go
# programs"). The build cache is the user's too; nothing is written
# in the tree but the binaries, which are not checked in. A missing
# go, or a toolchain that cannot be fetched, stops the build with one
# line saying so.
GO ?= $(or $(shell PATH="$(TOOLPATH):/usr/local/go/bin" command -v go),go)
GO_VERSION := go1.27.4
GO_ENV := GOTOOLCHAIN=$(GO_VERSION) CGO_ENABLED=0 GOOS=linux GOARCH=amd64 GOFLAGS= GOWORK=off

.SECONDEXPANSION:
$(GO_PROGS): bin/%.elf: $$(wildcard go/$$*/*.go) go/$$*/go.mod Makefile
	@command -v $(GO) > /dev/null 2>&1 || { echo "user/Makefile: no go found for $@: install go 1.21 or later (apt install golang-go, brew install go); it fetches $(GO_VERSION) itself (HACKING.md)"; exit 1; }
	@[ "$$($(GO_ENV) $(GO) env GOVERSION 2>/dev/null)" = $(GO_VERSION) ] || { echo "user/Makefile: $(GO) could not run $(GO_VERSION) for $@: it needs go 1.21 or later and the module proxy ($$($(GO) env GOPROXY)) reachable (HACKING.md)"; exit 1; }
	@mkdir -p bin
	cd go/$* && $(GO_ENV) $(GO) build -trimpath -buildvcs=false -o ../../$@ .

# gohello is the survey's go-fuse hello server (fuse/go/gohello;
# doc/fuse-survey.md), the daemon of t_fusehello's judge (PLAN.md,
# u1e): the same toolchain, and the modules its go.mod and go.sum
# pin (github.com/hanwen/go-fuse/v2, golang.org/x/sys), which the
# module proxy serves and the user's module cache keeps. It is in
# t_fusehello.manifest's image only.
bin/gohello.elf: fuse/go/gohello/main.go fuse/go/go.mod fuse/go/go.sum Makefile
	@command -v $(GO) > /dev/null 2>&1 || { echo "user/Makefile: no go found for $@ (HACKING.md)"; exit 1; }
	@mkdir -p bin
	cd fuse/go && $(GO_ENV) $(GO) build -trimpath -buildvcs=false -o ../../$@ ./gohello

clean:
	rm -f *.o $(DYN_PROGS) $(PROGS) bin/gohello.elf
	rm -rf bin/x bin/musl-1.2.5

.PHONY: all clean

# The interpreter is musl's shared libc. Build the pinned release
# privately so the static prefix and host /lib remain untouched.
bin/libc.so: ../third_party/musl-1.2.5.tar.gz Makefile
	@mkdir -p bin
	python3 -c 'import hashlib; assert hashlib.sha256(open("$<","rb").read()).hexdigest() == "a9a118bbe84d8764da0ea0d28b3ab3fae8477fc7e4085d90102b8596fc7c75e4"'
	cd bin && tar xzf ../$<
	cd bin/musl-1.2.5 && CC="$(CC) --target=x86_64-linux-musl" \
	    CFLAGS=-O2 LDFLAGS="-fuse-ld=$(LD)" ./configure --target=x86_64-linux-musl
	$(MAKE) -C bin/musl-1.2.5 lib/libc.so
	cp bin/musl-1.2.5/lib/libc.so $@
	rm -rf bin/musl-1.2.5

answer.o dynprobe.o staticprobe.o: t_dynexec.c $(MUSL)/lib/libc.a
	$(CC) $(MCFLAGS) -fPIC -D$(basename $@) -c $< -o $@

bin/libanswer.so: answer.o
	@mkdir -p bin
	$(LD) -shared -soname libanswer.so -o $@ $<

bin/dynpie bin/dynfixed: dynprobe.o bin/libanswer.so bin/libc.so
	$(LD) $(if $(filter bin/dynpie,$@),-pie) -o $@ \
	    --dynamic-linker /lib/ld-musl-x86_64.so.1 \
	    $(MUSL)/lib/Scrt1.o $(MUSL)/lib/crti.o $< -Lbin -lanswer -lc $(MUSL)/lib/crtn.o

bin/staticpie: staticprobe.o
	@mkdir -p bin
	$(LD) -static -pie --no-dynamic-linker -o $@ $(MUSL)/lib/rcrt1.o \
	    $(MUSL)/lib/crti.o $< $(MUSL)/lib/libc.a $(MUSL)/lib/crtn.o
