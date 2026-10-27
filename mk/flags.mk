# Shared toolchain flags. Included by every Makefile in the tree.
# ROOT must be set by the includer to the path of the repository root.

# Where the tools live when Homebrew keeps them out of the default PATH
# (llvm is keg-only). Tools are resolved to full paths here because
# GNU make 3.81, as shipped on macOS, execs simple recipe lines with the
# PATH it inherited, not the one a Makefile exports.
TOOLPATH := $(HOME)/.elan/bin:/opt/homebrew/opt/lld/bin:/opt/homebrew/opt/llvm/bin:$(PATH)
export PATH := $(TOOLPATH)
find_tool = $(or $(shell PATH="$(TOOLPATH)" command -v $(1)),$(1))

CC      := $(call find_tool,clang)
LD      := $(call find_tool,ld.lld)
OBJCOPY := $(call find_tool,llvm-objcopy)
OBJDUMP := $(call find_tool,llvm-objdump)
QEMU    := $(call find_tool,qemu-system-x86_64)
LAKE    := $(call find_tool,lake)

TARGET  := --target=x86_64-unknown-none-elf

# Freestanding kernel C: no PIC, kernel code model (top 2GB), no red
# zone (interrupts use the current stack), integer registers only, no
# stack protector or unwind tables (nothing to call them).
CFLAGS  := $(TARGET) -std=c11 -ffreestanding -fno-builtin -nostdlib \
           -fno-pic -fno-pie -mcmodel=kernel -mno-red-zone \
           -mgeneral-regs-only -fno-stack-protector \
           -fno-asynchronous-unwind-tables \
           -O2 -g -Wall -Wextra -Werror -I$(ROOT)
ASFLAGS := $(TARGET) -c -g -I$(ROOT)
