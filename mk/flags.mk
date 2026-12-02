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

# Lean's appetite (HACKING.md, "Memory"). lake runs as many lean
# processes as there are cores and each lean elaborates a module's
# theorems in parallel; on the large modules that is tens of
# gigabytes at once. LEAN_THREADS caps both pools (lake's and each
# lean's read LEAN_NUM_THREADS). The default is derived from the
# machine, once, when this file is read: the least of 8, half the
# cores, and the physical memory in GB over 7, and at least 1 (8 on
# 32 cores / 122 GB, 2 on 4 cores / 15 GB; 2 if neither can be read).
# Set LEAN_THREADS in the environment or on the make command line to
# override. lakefile.toml caps each lean process's own memory, and
# tools/lean-guard.sh is the watchdog behind both.
ifndef LEAN_THREADS
LEAN_THREADS := $(shell \
  c=$$(nproc 2>/dev/null || getconf _NPROCESSORS_ONLN 2>/dev/null \
       || sysctl -n hw.ncpu 2>/dev/null); \
  g=$$(awk '/^MemTotal:/ { print int($$2 / 1048576) }' /proc/meminfo \
       2>/dev/null); \
  [ -n "$$g" ] || { b=$$(sysctl -n hw.memsize 2>/dev/null) \
       && g=$$((b / 1073741824)); }; \
  [ "$$c" -ge 1 ] 2>/dev/null && [ "$$g" -ge 1 ] 2>/dev/null \
    || { echo 2; exit; }; \
  n=8; [ $$((c / 2)) -lt $$n ] && n=$$((c / 2)); \
  [ $$((g / 7)) -lt $$n ] && n=$$((g / 7)); \
  [ $$n -ge 1 ] || n=1; echo $$n)
endif
export LEAN_NUM_THREADS := $(LEAN_THREADS)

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

# The lock order checked at run time (concurrency/lockorder.h), a
# debug option: on unless the build says LOCKORDER_CHECK=0, and left
# on in all testing. The root Makefile adds the wrappers and the link
# flags that bind callers to them, and rebuilds every object when the
# value changes (the thread record has a word under it).
LOCKORDER_CHECK ?= 1
ifeq ($(filter 0 1,$(LOCKORDER_CHECK)),)
$(error LOCKORDER_CHECK is 0 or 1, not $(LOCKORDER_CHECK))
endif
CFLAGS  += -DLOCKORDER_CHECK=$(LOCKORDER_CHECK)
