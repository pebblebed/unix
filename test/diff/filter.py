#!/usr/bin/env python3
# Copyright 2026 Pebblebed Management Company, LLC.
"""Serial log filter for test/diff/run.sh.

Reads a raw serial log (CR LF or LF) and emits its whole lines with
kernel messages stripped wherever they appear, so a kernel message
interleaved mid-line never corrupts a test program's output.

Two modes match the two kernels the harness boots:
  own -- this kernel's log (Punix): strips the kernel's known runtime
         printk formats (PLAN.md, x-gate-chance-failures).
  ref -- the reference Linux kernel's log: strips timestamped printk
         lines (pinned by printk.time=1 on the reference command line,
         PEB-1151), including multi-line panic dumps.

A trailing line with no newline (cut when QEMU stopped) is dropped in
both modes so no program line is compared cut. The raw serial logs are
left untouched on disk for kfault checks and failure diagnostics.
"""
import re
import sys

# Formats Punix prints while a program runs under init=: the region
# pool's high-water report (arch/x86_64/boot/start.c, region_watch, at
# any time) and the messages a program's own threads cause (proc/sys.c,
# proc/proc.c, arch/x86_64/hal/user.c), which another thread can print
# beside. A new message printed under init= that can land mid-line goes
# here.
OWN_RE = re.compile(
    r"vm: region pool high-water \d+ of \d+ records; most slots out: "
    r"stacks \d+ of \d+, tables \d+ of \d+\n"
    r"|syscall: \d+ is not implemented \(ENOSYS\), from pid \d+\n"
    r"|proc: pid \d+ exited with status [0-9a-f]+ and no parent\n"
    r"|user: thread \d+ (killed by a page fault at [0-9a-f]+"
    r"|killed: no frame for its write at [0-9a-f]+"
    r"|killed by exception \d+ \([^)\n]*\)), rip [0-9a-f]+\n"
)

# Linux printk lines with timestamps enabled (printk.time=1 on the
# reference command line; kernel/printk/printk.c prints "[%5lu.%06lu] "
# before each line of a record, or "[%5lu.%06lu]" before an empty line).
# Matched only by its whole form, from "[ seconds.micro]" to its
# newline, so program bytes before or after it are never eaten; a panic
# prints many such lines and each is taken out in turn. A program's own
# text of that shape ("[12.345678]" and then a space or the newline)
# would go with it, to its newline: no differential program prints any,
# and since `own` leaves it in this kernel's log the two would disagree,
# a failure seen and not an agreement made.
REF_RE = re.compile(r"\[ *\d+\.\d{6}\](?: [^\n]*)?\n")


def whole_lines(text):
    """Return text through its last newline, dropping any cut trailing line."""
    return text[: text.rfind("\n") + 1]


def filter_own(raw):
    """Strip Punix's own kernel messages and any cut trailing line."""
    text = raw.replace("\r", "")
    text = OWN_RE.sub("", text)
    return whole_lines(text)


def filter_ref(raw):
    """Strip the reference Linux kernel's timestamped messages and cut tail."""
    text = raw.replace("\r", "")
    text = REF_RE.sub("", text)
    return whole_lines(text)


def filter_log(kind, raw):
    if kind == "own":
        return filter_own(raw)
    if kind == "ref":
        return filter_ref(raw)
    raise ValueError(f"unknown log kind: {kind!r}")


def main(argv=None):
    args = sys.argv[1:] if argv is None else argv
    if len(args) != 1 or args[0] not in ("own", "ref"):
        sys.stderr.write("usage: filter.py <own|ref>\n")
        return 2
    raw = sys.stdin.buffer.read().decode("latin-1")
    out = filter_log(args[0], raw)
    sys.stdout.buffer.write(out.encode("latin-1"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
