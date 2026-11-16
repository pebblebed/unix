# The boot exercise's user programs: static Linux x86-64 ELF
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

PROGS := bin/init.elf bin/hello.elf bin/t_abi.elf bin/t_musl.elf bin/t_thread.elf bin/t_file.elf bin/t_tty.elf bin/t_job.elf bin/t_poll.elf bin/t_fault.elf bin/t_cow.elf bin/t_exec.elf bin/t_sigret.elf bin/t_region.elf bin/t_link.elf bin/t_mmap.elf bin/t_bss.elf bin/t_bssexec.elf bin/t_evict.elf bin/t_eventfd.elf bin/t_epoll.elf bin/t_random.elf bin/t_grow.elf bin/t_net.elf

all: $(PROGS) bin/x/ok

# The hostile images of the exec test (t_exec.c): tools/mkhostile.py's
# table applied to hello.elf, and its check that the manifest lists
# them.
bin/x/ok: bin/hello.elf $(ROOT)/tools/mkhostile.py initramfs.manifest
	python3 -I $(ROOT)/tools/mkhostile.py bin/hello.elf bin/x initramfs.manifest

# t_musl, t_thread, t_file, t_tty, t_job, t_poll, t_fault, t_cow, t_exec, t_sigret, t_region, t_link, t_mmap, t_bss, t_bssexec, t_evict, t_random, t_eventfd, t_epoll, t_grow and t_net are hosted C against musl (tools/musl-build.sh;
# syscall/ABI.md). The binaries are not checked in: where the musl
# prefix is absent it is built first (about ten seconds, and a shallow
# clone of musl 1.2.5 the first time).
MUSL ?= $(HOME)/src/musl-src/prefix
MCFLAGS := --target=x86_64-linux-musl -std=c11 -D_GNU_SOURCE -nostdinc -isystem $(MUSL)/include \
           -fno-pic -fno-pie -fno-stack-protector \
           -fno-asynchronous-unwind-tables -O2 -g -Wall -Wextra -Werror

$(MUSL)/lib/libc.a:
	$(ROOT)/tools/musl-build.sh $(dir $(patsubst %/,%,$(MUSL)))musl $(MUSL)

t_musl.o t_thread.o t_file.o t_tty.o t_job.o t_poll.o t_fault.o t_cow.o t_exec.o t_sigret.o t_region.o t_link.o t_mmap.o t_bss.o t_bssexec.o t_evict.o t_eventfd.o t_epoll.o t_random.o t_grow.o t_net.o: %.o: %.c $(MUSL)/lib/libc.a
	$(CC) $(MCFLAGS) -c $< -o $@

bin/t_musl.elf bin/t_thread.elf bin/t_file.elf bin/t_tty.elf bin/t_job.elf bin/t_poll.elf bin/t_fault.elf bin/t_cow.elf bin/t_exec.elf bin/t_sigret.elf bin/t_region.elf bin/t_link.elf bin/t_mmap.elf bin/t_bss.elf bin/t_bssexec.elf bin/t_evict.elf bin/t_eventfd.elf bin/t_epoll.elf bin/t_random.elf bin/t_grow.elf bin/t_net.elf: bin/%.elf: %.o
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

clean:
	rm -f *.o $(PROGS)
	rm -rf bin/x

.PHONY: all clean
