# The boot exercise's user programs: static Linux x86-64 ELF
# executables, freestanding, built with the kernel's clang and ld.lld
# and assembled into the kernel by images.S. General registers only:
# the kernel does not yet save the FPU and SSE state across a switch
# (PLAN.md, item 12).
ROOT := ..
include $(ROOT)/mk/flags.mk

UCFLAGS := --target=x86_64-unknown-linux-elf -std=c11 -ffreestanding -fno-builtin -nostdlib \
           -fno-pic -fno-pie -mgeneral-regs-only -fno-stack-protector \
           -fno-asynchronous-unwind-tables -O2 -g -Wall -Wextra -Werror -I.
UASFLAGS := --target=x86_64-unknown-linux-elf -c -g

PROGS := bin/init.elf bin/hello.elf

all: $(PROGS)

bin/%.elf: %.o crt0.o
	@mkdir -p bin
	$(LD) -static -z separate-code -o $@ crt0.o $<

%.o: %.c sys.h
	$(CC) $(UCFLAGS) -c $< -o $@

crt0.o: crt0.S
	$(CC) $(UASFLAGS) $< -o $@

clean:
	rm -f *.o $(PROGS)

.PHONY: all clean
