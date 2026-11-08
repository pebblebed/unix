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

PROGS := bin/init.elf bin/hello.elf bin/t_abi.elf bin/t_musl.elf bin/t_thread.elf bin/t_file.elf bin/t_tty.elf

all: $(PROGS)

# t_musl, t_thread, t_file and t_tty are hosted C against musl (tools/musl-build.sh;
# syscall/ABI.md). Where the musl prefix is absent the checked-in
# binaries stand.
MUSL ?= $(HOME)/src/musl-src/prefix
MCFLAGS := --target=x86_64-linux-musl -std=c11 -D_GNU_SOURCE -nostdinc -isystem $(MUSL)/include \
           -fno-pic -fno-pie -fno-stack-protector \
           -fno-asynchronous-unwind-tables -O2 -g -Wall -Wextra -Werror
ifneq ($(wildcard $(MUSL)/lib/libc.a),)
t_musl.o t_thread.o t_file.o t_tty.o: %.o: %.c
	$(CC) $(MCFLAGS) -c $< -o $@

bin/t_musl.elf bin/t_thread.elf bin/t_file.elf bin/t_tty.elf: bin/%.elf: %.o
	@mkdir -p bin
	$(LD) -static -z separate-code -o $@ $(MUSL)/lib/crt1.o $(MUSL)/lib/crti.o $< \
	    $(MUSL)/lib/libc.a $(MUSL)/lib/crtn.o
else
bin/t_musl.elf bin/t_thread.elf bin/t_file.elf bin/t_tty.elf:
	@test -f $@ || { echo "no $@ and no musl in $(MUSL): run tools/musl-build.sh"; exit 1; }
endif

bin/%.elf: %.o crt0.o
	@mkdir -p bin
	$(LD) -static -z separate-code -o $@ crt0.o $<

%.o: %.c sys.h sigtest.h
	$(CC) $(UCFLAGS) -c $< -o $@

crt0.o: crt0.S
	$(CC) $(UASFLAGS) $< -o $@

clean:
	rm -f *.o $(PROGS)

.PHONY: all clean
