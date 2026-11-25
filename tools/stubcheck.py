# Copyright 2026 Pebblebed Management Company, LLC.
"""tools/stubcheck.py: what the code that runs masked can reach.

A check of the linked kernel (build/kernel.elf and the linker's map,
build/kernel.map), run by every `make` after the link. It reads the
object code, not the C's text: the emitted C, the trusted C and the
assembly alike, as the compiler and the linker left them, inlined
bodies and tail calls included.

What it checks, from two sets of roots.

  stubs    every function a C file hands to intr_register (the
           interrupt table's only writer, arch/x86_64/hal/
           trap_glue.c: the tool fails if another file names
           intr_handlers, or if a registration's argument is not a
           function's name). These are the stubs of the root
           INVARIANTS.md's definition; the cross-call's handlers
           (concurrency/xcall.h's enumeration) are reached from the
           cross-call's stub through xcall_run's switch.
  pass     the scheduler's pass and the interrupt's exit to it
           (schedule, sched_irq_exit), which run masked on whatever
           thread was interrupted or yields.

From each root the call graph is walked: every direct call and jump
to another function (a tail call is a jump). No function reached may
be

  - an acquire or a release of an adaptive lock (adaptive_acquire,
    adaptive_release, or the lock order's wrappers of them);
  - a function of the file layer: one whose code the map places in
    an object under files/;
  - a function that blocks (BLOCKERS below).

An indirect call or jump in a function reached is a failure unless it
is a switch's jump table, every entry of which the tool reads from
the image and finds inside the same function, or the function is in
tools/stubcheck.allow with its reason. A function named there with
`cut` is not walked through (panic: it never returns). An entry that
no longer matches anything fails the check, as the census's do.

What it does not check, and is read: that the hardware enters only
through the interrupt table (hal/idt.c, entry.S) and that
intr_dispatch calls the table's entry for the vector (emitted,
hal/trap.lean); that a function's code is only what its symbol
covers; that no masked stretch other than these two sets of roots
takes an adaptive lock, which is the run-time assertion's
(concurrency/lockorder.c) and, of the emitted programs, the
theorems' (files/unmasked.lean).

--self-test: the walk itself is tried from vfs_lookup, which takes
locks and is of the file layer, and must find both kinds; a walk
that could not see them would pass everything.

Usage: python3 -I tools/stubcheck.py [--objdump llvm-objdump]
           [--elf build/kernel.elf] [--map build/kernel.map] [-v]
"""

import argparse
import collections
import os
import re
import struct
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ALLOW = os.path.join(ROOT, "tools", "stubcheck.allow")

LOCKS = ["adaptive_acquire", "adaptive_release"]
# Present only in some builds (the lock order's wrappers, LOCKORDER_CHECK).
LOCK_VARIANTS = ["__wrap_adaptive_acquire", "__wrap_adaptive_release",
                 "__real_adaptive_acquire", "__real_adaptive_release"]
# What blocks: the turnstile's and the sleep queue's block, and the
# scheduler's entry for a blocking thread.
BLOCKERS = ["turnstile_block", "sleepq_block", "sched_block"]
PASS_ROOTS = ["schedule", "sched_irq_exit"]
SELF_TEST_ROOT = "vfs_lookup"
FILE_LAYER = "files/"
TABLE_MAX = 4096          # entries read of one jump table, at most


def fail(msg):
    print("stubcheck: FAIL: " + msg)
    sys.exit(1)


def read_allow():
    """name -> (kind, reason); kind is 'indirect' or 'cut'."""
    out = {}
    if not os.path.exists(ALLOW):
        return out
    for n, line in enumerate(open(ALLOW), 1):
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        parts = line.split(None, 2)
        if len(parts) < 3 or parts[0] not in ("indirect", "cut"):
            fail(f"{ALLOW}:{n}: want `indirect|cut FUNCTION reason`")
        out[parts[1]] = (parts[0], parts[2])
    return out


class Elf:
    """The loadable bytes of a 64-bit little-endian ELF, by address."""

    def __init__(self, path):
        self.data = open(path, "rb").read()
        d = self.data
        if d[:4] != b"\x7fELF" or d[4] != 2 or d[5] != 1:
            fail(f"{path}: not a 64-bit little-endian ELF")
        shoff, = struct.unpack_from("<Q", d, 0x28)
        shentsize, shnum = struct.unpack_from("<HH", d, 0x3A)
        self.sections = []
        for i in range(shnum):
            o = shoff + i * shentsize
            _, typ, _, addr, off, size = struct.unpack_from("<IIQQQQ", d, o)
            if typ == 1 and addr != 0:          # SHT_PROGBITS, loaded
                self.sections.append((addr, off, size))

    def word(self, addr):
        for a, off, size in self.sections:
            if a <= addr and addr + 8 <= a + size:
                return struct.unpack_from("<Q", self.data, off + addr - a)[0]
        return None


def read_map(path):
    """[(start, end, object)] for every input section of code."""
    spans = []
    pat = re.compile(r"^\s*([0-9a-f]+)\s+([0-9a-f]+)\s+([0-9a-f]+)\s+\d+\s+(\S+\.o):\((\.text[^)]*)\)")
    for line in open(path):
        m = pat.match(line)
        if m:
            vma, size = int(m.group(1), 16), int(m.group(3), 16)
            if size:
                spans.append((vma, vma + size, m.group(4)))
    if not spans:
        fail(f"{path}: no input section of code found (is it ld.lld's -Map?)")
    return sorted(spans)


def object_of(spans, addr):
    for a, b, obj in spans:
        if a <= addr < b:
            return obj
    return None


class Graph:
    def __init__(self, objdump, elf_path):
        out = subprocess.run([objdump, "-d", "--no-show-raw-insn", elf_path],
                             capture_output=True, text=True)
        if out.returncode != 0:
            fail(f"{objdump} -d {elf_path}: {out.stderr.strip()}")
        self.addr = {}                                  # function -> first address
        self.end = {}                                   # function -> past its last instruction's address
        self.edges = collections.defaultdict(set)
        self.indirect = collections.defaultdict(list)   # function -> [(addr, text)]
        cur = None
        head = re.compile(r"^([0-9a-f]+) <(.+)>:$")
        insn = re.compile(r"^\s*([0-9a-f]+):\s+(\S+)\s*(.*)$")
        target = re.compile(r"<([^+>]+)(\+0x[0-9a-f]+)?>")
        for line in out.stdout.splitlines():
            m = head.match(line)
            if m:
                cur = m.group(2)
                self.addr.setdefault(cur, int(m.group(1), 16))
                continue
            m = insn.match(line)
            if not m or cur is None:
                continue
            a, op, args = int(m.group(1), 16), m.group(2), m.group(3)
            self.end[cur] = max(self.end.get(cur, 0), a + 1)
            if not (op.startswith("call") or op.startswith("j")):
                continue
            t = target.search(args)
            if t:
                if t.group(1) != cur:
                    self.edges[cur].add(t.group(1))
            elif "*" in args:
                self.indirect[cur].append((a, f"{op} {args}".strip()))

    def walk(self, roots, cuts):
        """function -> the function it was first reached from."""
        seen = {r: None for r in roots}
        queue = list(roots)
        while queue:
            f = queue.pop(0)
            if f in cuts:
                continue
            for g in sorted(self.edges[f]):
                if g not in seen:
                    seen[g] = f
                    queue.append(g)
        return seen


def path_to(seen, f):
    p = []
    while f is not None:
        p.append(f)
        f = seen[f]
    return " <- ".join(p)


def switch_table(elf, graph, fn, text):
    """Whether an indirect jump is a switch of fn: `jmp *D(,%reg,8)`
    whose table, read from the image at D, begins with entries inside
    fn. The table's length is not known, so entries are read while
    they are inside fn; one at least must be."""
    m = re.match(r"^jmpq?\s+\*(-?0x[0-9a-f]+)\(,%\w+,8\)$", text)
    if not m:
        return False
    table = int(m.group(1), 16) & 0xFFFFFFFFFFFFFFFF
    lo, hi = graph.addr[fn], graph.end[fn]
    n = 0
    while n < TABLE_MAX:
        w = elf.word(table + 8 * n)
        if w is None or not (lo <= w < hi):
            break
        n += 1
    return n > 0


def registered_stubs(graph):
    """The functions handed to intr_register, from the C's text."""
    stubs = []
    call = re.compile(r"\bintr_register\s*\(\s*[^,()]+,\s*([^)]*)\)")
    for dirpath, dirs, files in os.walk(ROOT):
        dirs[:] = [d for d in dirs if d not in (".lake", "build", ".git", "test", "user", "paper", "doc", "tools")]
        for name in files:
            if not name.endswith((".c", ".h", ".S")):
                continue
            rel = os.path.relpath(os.path.join(dirpath, name), ROOT)
            text = open(os.path.join(dirpath, name), errors="replace").read()
            text = re.sub(r"/\*.*?\*/", " ", text, flags=re.S)
            if "intr_handlers" in text and rel not in (
                    "arch/x86_64/hal/trap_glue.c", "arch/x86_64/hal/trap_prims.h", "arch/x86_64/hal/trap.c"):
                fail(f"{rel} names intr_handlers: the table has one writer, intr_register")
            for m in call.finditer(text):
                arg = m.group(1).strip()
                if re.fullmatch(r"intr_handler_fn\s+\w+", arg):
                    continue                            # the definition and its prototypes
                if not re.fullmatch(r"[A-Za-z_]\w*", arg):
                    fail(f"{rel}: intr_register's handler `{arg}` is not a function's name")
                if arg not in graph.addr:
                    fail(f"{rel}: intr_register's handler {arg} is no function of the kernel")
                stubs.append(arg)
    if not stubs:
        fail("no intr_register call found")
    return sorted(set(stubs))


def judge(graph, elf, spans, seen, allow, used):
    """The failures of one walk, as lines."""
    bad = []
    forbidden = {n: "an adaptive lock's" for n in LOCKS + LOCK_VARIANTS}
    forbidden.update({n: "a blocking call" for n in BLOCKERS})
    for f in sorted(seen):
        if f in forbidden:
            bad.append(f"reaches {f} ({forbidden[f]}): {path_to(seen, f)}")
        if f not in graph.addr:
            bad.append(f"reaches {f}, which has no code in the kernel: {path_to(seen, f)}")
            continue
        obj = object_of(spans, graph.addr[f])
        if obj is None:
            bad.append(f"reaches {f}, which the map places in no object: {path_to(seen, f)}")
        elif obj.startswith(FILE_LAYER):
            bad.append(f"reaches {f} of the file layer ({obj}): {path_to(seen, f)}")
        kind = allow.get(f, (None, None))[0]
        if kind == "cut":
            used.add(f)
            continue
        for a, text in graph.indirect[f]:
            if switch_table(elf, graph, f, text):
                continue
            if kind == "indirect":
                used.add(f)
                continue
            bad.append(f"{f} at {a:x} has `{text}`, an indirect transfer that is no switch of its own: "
                       f"{path_to(seen, f)}")
    return bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--objdump", default="llvm-objdump")
    ap.add_argument("--elf", default=os.path.join(ROOT, "build", "kernel.elf"))
    ap.add_argument("--map", default=os.path.join(ROOT, "build", "kernel.map"))
    ap.add_argument("-v", action="store_true")
    args = ap.parse_args()

    allow = read_allow()
    graph = Graph(args.objdump, args.elf)
    elf = Elf(args.elf)
    spans = read_map(args.map)
    for n in LOCKS + PASS_ROOTS + [SELF_TEST_ROOT]:
        if n not in graph.addr:
            fail(f"{n} is no function of the kernel: the check's names are stale")
    cuts = {f for f, (k, _) in allow.items() if k == "cut"}
    used = set()

    stubs = registered_stubs(graph)
    seen_stubs = graph.walk(stubs, cuts)
    seen_pass = graph.walk(PASS_ROOTS, cuts)
    bad = [f"a stub {b}" for b in judge(graph, elf, spans, seen_stubs, allow, used)]
    bad += [f"the scheduler's pass {b}" for b in judge(graph, elf, spans, seen_pass, allow, used)]

    # The walk tried where it must find something.
    probe = judge(graph, elf, spans, graph.walk([SELF_TEST_ROOT], cuts), {}, set())
    if not any("an adaptive lock's" in b for b in probe) or not any("of the file layer" in b for b in probe):
        bad.append(f"self-test: the walk from {SELF_TEST_ROOT} found no lock or no function of the file layer")

    for f in sorted(set(allow) - used):
        bad.append(f"tools/stubcheck.allow names {f}, which no walk needed (stale)")

    if args.v or bad:
        print("stubs:", " ".join(stubs))
        print("reached from the stubs:", " ".join(sorted(seen_stubs)))
        print("reached from the scheduler's pass:", " ".join(sorted(seen_pass)))
    if bad:
        for b in bad:
            print("stubcheck: " + b)
        fail(f"{len(bad)} finding(s)")
    print(f"stubcheck: {len(stubs)} stubs reach {len(seen_stubs)} functions and the scheduler's pass "
          f"{len(seen_pass)}: no adaptive lock, no function of the file layer, no block "
          f"({len(used)} allowed by tools/stubcheck.allow)")


if __name__ == "__main__":
    main()
