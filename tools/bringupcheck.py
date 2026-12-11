# Copyright 2026 Pebblebed Management Company, LLC.
"""tools/bringupcheck.py: pin every adaptive-lock site reachable at bring-up.

A check of the linked kernel (build/kernel.elf) and C sources, run by every
`make` after stubcheck (Linear PEB-1122). Before the boot CPU's first unmask
(arch/x86_64/boot/start.c: `boot_cpu_unmasked = true; intr_set(true);`),
concurrency/lockorder.c's `masked_wrongly` exempts masked acquires/releases
of the frame, slab, and kva classes. Without a static check, any new masked
acquire added during bring-up (even of frame, slab, or kva from a new init
function) would pass silently through that window.

What it checks (fail-closed):

  1. Source check: `boot_cpu_unmasked` is assigned at most once in the tree,
     in arch/x86_64/boot/start.c, immediately before `intr_set(true)`.
  2. Console callback check: every function handed to `console_register` is
     a named function in the ELF and reaches no adaptive lock (bounding the
     indirect calls in `vprintk` and `emit_unsigned`).
  3. Object-code walk of `start_kernel` up to the single store to
     `<boot_cpu_unmasked>` (followed immediately by `call <intr_set>`):
     - Every direct call/jump before that store seeds a call-graph walk
       (cutting `panic` and stopping at the adaptive-lock wrappers).
     - Any missing symbol, unresolved indirect call/jump (not an in-function
       switch jump table and not listed as `indirect` in bringupcheck.allow),
       or missing/duplicate `boot_cpu_unmasked` store fails closed.
     - Computes the exact subgraph of functions on any path from
       `start_kernel` (pre-unmask) to an adaptive lock (`adaptive_acquire`,
       `adaptive_release`, or their `__wrap_`/`__real_` variants):
         (a) Every leaf function calling an adaptive lock must appear as
             `site FUNCTION ACQ_COUNT CLASS reason` in tools/bringupcheck.allow,
             with exact acquire-site count and CLASS in {frame, slab, kva}.
         (b) Every intermediate function on a path to a leaf must appear as
             `path FUNCTION reason` in tools/bringupcheck.allow.
     - Every entry in tools/bringupcheck.allow must be used (stale entries
       fail). Call-instruction counts inside `start_kernel` are NOT pinned.

Compiler behaviour this check depends on:

  - `static void mem_selftest(void)` in arch/x86_64/boot/start.c is inlined
    into `start_kernel` under clang -O2, so its calls to frame_alloc,
    frame_free, slab_alloc, and slab_free appear as direct pre-unmask edges
    from `start_kernel`. If a compiler stops inlining `mem_selftest`, it
    appears as a new intermediate function and fails closed until listed.
  - Tail calls are emitted as `jmp` instructions, so both `call*` and `j*`
    instructions to other symbols are followed as call-graph edges (as in
    tools/stubcheck.py).
  - Pre-unmask calls in `start_kernel` are identified by disassembly address
    order up to the `boot_cpu_unmasked` store, assuming the compiler neither
    hoists a post-unmask call above the store nor sinks a pre-unmask call
    into a cold block placed after the store in `.text`.

Usage: python3 -I tools/bringupcheck.py [--objdump llvm-objdump]
           [--elf build/kernel.elf] [--self-test] [-v]
"""

import argparse
import collections
import os
import re
import struct
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ALLOW = os.path.join(ROOT, "tools", "bringupcheck.allow")

ACQUIRES = {"adaptive_acquire", "__wrap_adaptive_acquire", "__real_adaptive_acquire"}
RELEASES = {"adaptive_release", "__wrap_adaptive_release", "__real_adaptive_release"}
LOCKS = ACQUIRES | RELEASES
EXEMPT_CLASSES = {"frame", "slab", "kva"}
REQUIRED_SYMS = ["start_kernel", "adaptive_acquire", "adaptive_release",
                 "__wrap_adaptive_acquire", "__wrap_adaptive_release", "intr_set"]
TABLE_MAX = 4096


def fail(msg):
    print("bringupcheck: FAIL: " + msg)
    sys.exit(1)


def read_allow(path=ALLOW):
    """Return dict:
      sites:    fn -> (acq_count, cls, reason)
      paths:    fn -> reason
      cuts:     fn -> reason
      indirect: fn -> reason
    """
    sites, paths, cuts, indirect = {}, {}, {}, {}
    if not os.path.exists(path):
        fail(f"missing allow-list {path}")
    for n, raw in enumerate(open(path), 1):
        line = raw.split("#", 1)[0].strip()
        if not line:
            continue
        parts = line.split(None, 3)
        kind = parts[0]
        if kind == "site":
            if len(parts) < 4:
                fail(f"{path}:{n}: want `site FUNCTION ACQ_COUNT CLASS reason`")
            fn, cnt_s, cls, reason = parts[1], parts[2], parts[3].split(None, 1)[0], parts[3]
            if not cnt_s.isdigit():
                fail(f"{path}:{n}: ACQ_COUNT `{cnt_s}` is not an integer")
            if cls not in EXEMPT_CLASSES:
                fail(f"{path}:{n}: CLASS `{cls}` not in {sorted(EXEMPT_CLASSES)}")
            if fn in sites:
                fail(f"{path}:{n}: duplicate site {fn}")
            sites[fn] = (int(cnt_s), cls, reason)
        elif kind in ("path", "cut", "indirect"):
            p3 = line.split(None, 2)
            if len(p3) < 3:
                fail(f"{path}:{n}: want `{kind} FUNCTION reason`")
            target = {"path": paths, "cut": cuts, "indirect": indirect}[kind]
            if p3[1] in target:
                fail(f"{path}:{n}: duplicate {kind} {p3[1]}")
            target[p3[1]] = p3[2]
        else:
            fail(f"{path}:{n}: unknown kind `{kind}`")
    return {"sites": sites, "paths": paths, "cuts": cuts, "indirect": indirect}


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
            if typ == 1 and addr != 0:
                self.sections.append((addr, off, size))

    def word(self, addr):
        for a, off, size in self.sections:
            if a <= addr and addr + 8 <= a + size:
                return struct.unpack_from("<Q", self.data, off + addr - a)[0]
        return None


class Graph:
    """Disassembly call graph parsed from objdump / llvm-objdump output."""

    def __init__(self, text):
        self.addr = {}
        self.end = {}
        self.edges = collections.defaultdict(set)
        self.edge_counts = collections.defaultdict(collections.Counter)
        self.indirect = collections.defaultdict(list)   # fn -> [(addr, text)]
        self.start_kernel_insns = []                    # [(addr, op, args, raw_line)]
        cur = None
        head = re.compile(r"^([0-9a-f]+) <(.+)>:$")
        insn = re.compile(r"^\s*([0-9a-f]+):\s+(\S+)\s*(.*)$")
        target = re.compile(r"<([^+>]+)(\+0x[0-9a-f]+)?>")
        for line in text.splitlines():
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
            if cur == "start_kernel":
                self.start_kernel_insns.append((a, op, args, line))
            if not (op.startswith("call") or op.startswith("j")):
                continue
            t = target.search(args)
            if t:
                callee = t.group(1)
                if callee != cur:
                    self.edges[cur].add(callee)
                    self.edge_counts[cur][callee] += 1
            elif "*" in args:
                self.indirect[cur].append((a, f"{op} {args}".strip()))


def switch_table(elf, graph, fn, text):
    """Whether an indirect jump is a switch jump table inside fn."""
    if elf is None:
        return False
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


def check_sources(root=ROOT):
    """Verify boot_cpu_unmasked has one writer (start.c, right before
    intr_set(true)) and collect all callbacks handed to console_register."""
    writers = []
    console_cbs = set()
    reg_re = re.compile(r"\bconsole_register\s*\(\s*([^,()]+)\s*,\s*([^)]+)\)")
    write_re = re.compile(r"\bboot_cpu_unmasked\s*=(?!=)")
    for dirpath, dirs, files in os.walk(root):
        dirs[:] = [d for d in dirs if d not in (".lake", "build", ".git", "test", "user", "paper", "doc", "tools")]
        for name in files:
            if not name.endswith((".c", ".h", ".S")):
                continue
            rel = os.path.relpath(os.path.join(dirpath, name), root)
            raw = open(os.path.join(dirpath, name), errors="replace").read()
            text = re.sub(r"/\*.*?\*/", " ", raw, flags=re.S)
            text = re.sub(r"//[^\n]*", " ", text)
            for m in write_re.finditer(text):
                after = text[m.end():m.end() + 120].strip()
                writers.append((rel, after))
            for m in reg_re.finditer(text):
                for arg in (m.group(1).strip(), m.group(2).strip()):
                    if arg in ("NULL", "0") or re.fullmatch(r"console_(?:putc|flush)_fn\s+\w+", arg):
                        continue
                    if not re.fullmatch(r"[A-Za-z_]\w*", arg):
                        return [f"{rel}: console_register callback `{arg}` is not a function name"], set()
                    console_cbs.add(arg)
    bad = []
    if len(writers) != 1:
        bad.append(f"expected 1 assignment to boot_cpu_unmasked in source, found {len(writers)}: {[w[0] for w in writers]}")
    else:
        rel, after = writers[0]
        if rel != "arch/x86_64/boot/start.c":
            bad.append(f"boot_cpu_unmasked written in {rel}, expected arch/x86_64/boot/start.c")
        if not re.match(r"^true\s*;\s*intr_set\s*\(\s*true\s*\)\s*;", after):
            bad.append(f"{rel}: assignment to boot_cpu_unmasked is not immediately followed by intr_set(true)")
    return bad, console_cbs


def analyze(graph, elf, allow, console_cbs=None):
    """Run all object-code checks on `graph`. Returns (bad_lines, summary_dict)."""
    bad = []
    for sym in REQUIRED_SYMS:
        if sym not in graph.addr:
            bad.append(f"missing required symbol `{sym}` in ELF")
    if bad:
        return bad, {}

    # 1. Locate the single store to <boot_cpu_unmasked> in start_kernel.
    target_re = re.compile(r"<([^+>]+)(\+0x[0-9a-f]+)?>")
    store_idxs = []
    for idx, (a, op, args, _raw) in enumerate(graph.start_kernel_insns):
        if "<boot_cpu_unmasked>" in args and op.startswith("mov"):
            store_idxs.append(idx)
    if len(store_idxs) != 1:
        bad.append(f"expected 1 mov store to <boot_cpu_unmasked> in start_kernel, found {len(store_idxs)}")
        return bad, {}
    store_idx = store_idxs[0]

    # Check the very next call after the store is intr_set.
    next_call = None
    for _a, op, args, _raw in graph.start_kernel_insns[store_idx + 1:]:
        if op.startswith("call"):
            t = target_re.search(args)
            next_call = t.group(1) if t else args
            break
    if next_call != "intr_set":
        bad.append(f"first call after boot_cpu_unmasked store in start_kernel is `{next_call}`, expected `intr_set`")

    # 2. Collect all pre-unmask direct calls/jumps in start_kernel.
    pre_roots = set()
    for a, op, args, _raw in graph.start_kernel_insns[:store_idx]:
        if not (op.startswith("call") or op.startswith("j")):
            continue
        t = target_re.search(args)
        if t:
            callee = t.group(1)
            if callee != "start_kernel":
                pre_roots.add(callee)
        elif "*" in args:
            txt = f"{op} {args}".strip()
            if not switch_table(elf, graph, "start_kernel", txt):
                bad.append(f"start_kernel at {a:x} before boot_cpu_unmasked has unresolved indirect `{txt}`")

    # 3. Walk forward from pre_roots (cutting `cuts` and stopping at LOCKS).
    cuts = set(allow["cuts"])
    used_cuts = set()
    used_indirect = set()
    seen = {}
    q = []
    for r in sorted(pre_roots):
        seen[r] = "start_kernel"
        q.append(r)
    while q:
        f = q.pop(0)
        if f in LOCKS:
            continue
        if f in cuts:
            used_cuts.add(f)
            continue
        if f not in graph.addr:
            bad.append(f"pre-unmask bring-up reaches `{f}` (from {seen[f]}), which has no code in the ELF")
            continue
        for a, txt in graph.indirect[f]:
            if switch_table(elf, graph, f, txt):
                continue
            if f in allow["indirect"]:
                used_indirect.add(f)
                continue
            bad.append(f"pre-unmask function `{f}` at {a:x} has unresolved indirect `{txt}`")
        for g in sorted(graph.edges[f]):
            if g not in seen:
                seen[g] = f
                q.append(g)

    # Also verify registered console callbacks reach no adaptive lock.
    if console_cbs:
        cb_seen = {}
        cb_q = []
        for cb in sorted(console_cbs):
            if cb not in graph.addr:
                bad.append(f"console_register callback `{cb}` has no code in the ELF")
                continue
            cb_seen[cb] = None
            cb_q.append(cb)
        while cb_q:
            f = cb_q.pop(0)
            if f in LOCKS:
                bad.append(f"console callback reaches adaptive lock `{f}` (via {cb_seen[f]})")
                continue
            if f in cuts:
                continue
            if f not in graph.addr:
                bad.append(f"console callback reaches `{f}` with no code in the ELF")
                continue
            for a, txt in graph.indirect[f]:
                if not switch_table(elf, graph, f, txt):
                    bad.append(f"console callback `{f}` at {a:x} has unresolved indirect `{txt}`")
            for g in sorted(graph.edges[f]):
                if g not in cb_seen:
                    cb_seen[g] = f
                    cb_q.append(g)

    # 4. Backward reach from LOCKS inside `seen` to find every site and path function.
    rev = collections.defaultdict(set)
    for f in seen:
        if f in LOCKS or f in cuts:
            continue
        for g in graph.edges[f]:
            if g in seen:
                rev[g].add(f)
    bwd = set(seen) & LOCKS
    bq = list(bwd)
    while bq:
        g = bq.pop(0)
        for f in rev[g]:
            if f not in bwd:
                bwd.add(f)
                bq.append(f)

    on_path = sorted((set(seen) & bwd) - LOCKS)
    actual_sites = {}
    actual_paths = set()
    for f in on_path:
        if graph.edges[f] & LOCKS:
            acq_cnt = sum(graph.edge_counts[f][k] for k in ACQUIRES)
            rel_cnt = sum(graph.edge_counts[f][k] for k in RELEASES)
            actual_sites[f] = (acq_cnt, rel_cnt)
        else:
            actual_paths.add(f)

    # 5. Compare actual_sites and actual_paths against allow-list.
    used_sites = set()
    for f, (acq_cnt, rel_cnt) in sorted(actual_sites.items()):
        if f not in allow["sites"]:
            bad.append(f"unlisted bring-up adaptive-lock site `{f}` (acquires={acq_cnt}, releases={rel_cnt}; reached via {seen[f]})")
            continue
        used_sites.add(f)
        exp_acq, cls, _ = allow["sites"][f]
        if acq_cnt != exp_acq:
            bad.append(f"bring-up site `{f}` ({cls}) has {acq_cnt} acquire call(s), allow-list expects {exp_acq}")

    used_paths = set()
    for f in sorted(actual_paths):
        if f not in allow["paths"]:
            bad.append(f"unlisted bring-up path function `{f}` reaching an adaptive lock (reached via {seen[f]})")
            continue
        used_paths.add(f)

    # 6. Stale entries fail closed.
    for f in sorted(set(allow["sites"]) - used_sites):
        bad.append(f"stale allow-list entry: `site {f}` is not reached before boot_cpu_unmasked")
    for f in sorted(set(allow["paths"]) - used_paths):
        bad.append(f"stale allow-list entry: `path {f}` is not on a bring-up path to an adaptive lock")
    for f in sorted(set(allow["cuts"]) - used_cuts):
        bad.append(f"stale allow-list entry: `cut {f}` was not reached")
    for f in sorted(set(allow["indirect"]) - used_indirect):
        bad.append(f"stale allow-list entry: `indirect {f}` was not needed")

    return bad, {
        "pre_roots": sorted(pre_roots),
        "reached": len(seen),
        "sites": actual_sites,
        "paths": sorted(actual_paths),
        "used_cuts": sorted(used_cuts),
        "used_indirect": sorted(used_indirect),
    }


def run_self_test():
    """Doctored-input tests proving every failure class fails closed."""
    base_asm = """\
ffffffff80100000 <start_kernel>:
ffffffff80100000: callq 0xffffffff80100100 <boot_init>
ffffffff80100005: callq 0xffffffff80100200 <random_init>
ffffffff8010000a: movb $0x1, 0x100(%rip) # 0xffffffff80200000 <boot_cpu_unmasked>
ffffffff80100011: callq 0xffffffff80100500 <intr_set>
ffffffff80100016: callq 0xffffffff80100600 <post_unmask_lock>
ffffffff8010001b: retq

ffffffff80100100 <boot_init>:
ffffffff80100100: callq 0xffffffff80100150 <frame_alloc>
ffffffff80100105: retq

ffffffff80100150 <frame_alloc>:
ffffffff80100150: callq 0xffffffff80100300 <__wrap_adaptive_acquire>
ffffffff80100155: callq 0xffffffff80100310 <__wrap_adaptive_release>
ffffffff8010015a: retq

ffffffff80100200 <random_init>:
ffffffff80100200: retq

ffffffff80100300 <__wrap_adaptive_acquire>:
ffffffff80100300: callq 0xffffffff80100320 <adaptive_acquire>
ffffffff80100305: retq

ffffffff80100310 <__wrap_adaptive_release>:
ffffffff80100310: callq 0xffffffff80100330 <adaptive_release>
ffffffff80100315: retq

ffffffff80100320 <adaptive_acquire>:
ffffffff80100320: retq

ffffffff80100330 <adaptive_release>:
ffffffff80100330: retq

ffffffff80100500 <intr_set>:
ffffffff80100500: retq

ffffffff80100600 <post_unmask_lock>:
ffffffff80100600: callq 0xffffffff80100300 <__wrap_adaptive_acquire>
ffffffff80100605: retq
"""
    base_allow = {
        "sites": {"frame_alloc": (1, "frame", "test")},
        "paths": {"boot_init": "test"},
        "cuts": {},
        "indirect": {},
    }

    # 0. Clean baseline passes (post_unmask_lock after boot_cpu_unmasked is ignored).
    bad, _ = analyze(Graph(base_asm), None, base_allow)
    assert not bad, f"baseline should pass, got: {bad}"

    # 1. Mutant: new adaptive_acquire directly inside a bring-up function (random_init).
    m1 = base_asm.replace(
        "ffffffff80100200 <random_init>:\nffffffff80100200: retq",
        "ffffffff80100200 <random_init>:\nffffffff80100200: callq 0xffffffff80100300 <__wrap_adaptive_acquire>\nffffffff80100205: retq",
    )
    bad, _ = analyze(Graph(m1), None, base_allow)
    assert any("unlisted bring-up adaptive-lock site `random_init`" in b for b in bad), f"m1 missed: {bad}"

    # 2. Mutant: new bring-up helper calling an already-exempt allocator (random_init -> frame_alloc).
    m2 = base_asm.replace(
        "ffffffff80100200 <random_init>:\nffffffff80100200: retq",
        "ffffffff80100200 <random_init>:\nffffffff80100200: callq 0xffffffff80100150 <frame_alloc>\nffffffff80100205: retq",
    )
    bad, _ = analyze(Graph(m2), None, base_allow)
    assert any("unlisted bring-up path function `random_init`" in b for b in bad), f"m2 missed: {bad}"

    # 3. Mutant: tail call (jmp) from random_init to frame_alloc.
    m3 = base_asm.replace(
        "ffffffff80100200 <random_init>:\nffffffff80100200: retq",
        "ffffffff80100200 <random_init>:\nffffffff80100200: jmp 0xffffffff80100150 <frame_alloc>",
    )
    bad, _ = analyze(Graph(m3), None, base_allow)
    assert any("unlisted bring-up path function `random_init`" in b for b in bad), f"m3 missed: {bad}"

    # 4. Mutant: extra acquire site inside an already-exempt leaf (frame_alloc x2).
    m4 = base_asm.replace(
        "ffffffff80100150: callq 0xffffffff80100300 <__wrap_adaptive_acquire>",
        "ffffffff80100150: callq 0xffffffff80100300 <__wrap_adaptive_acquire>\nffffffff80100152: callq 0xffffffff80100300 <__wrap_adaptive_acquire>",
    )
    bad, _ = analyze(Graph(m4), None, base_allow)
    assert any("has 2 acquire call(s), allow-list expects 1" in b for b in bad), f"m4 missed: {bad}"

    # 5. Mutant: unresolved indirect call in a pre-unmask function.
    m5 = base_asm.replace(
        "ffffffff80100200 <random_init>:\nffffffff80100200: retq",
        "ffffffff80100200 <random_init>:\nffffffff80100200: callq *%rax\nffffffff80100202: retq",
    )
    bad, _ = analyze(Graph(m5), None, base_allow)
    assert any("unresolved indirect" in b for b in bad), f"m5 missed: {bad}"

    # 6. Mutant: missing boot_cpu_unmasked store in start_kernel.
    m6 = base_asm.replace("movb $0x1, 0x100(%rip) # 0xffffffff80200000 <boot_cpu_unmasked>", "nop")
    bad, _ = analyze(Graph(m6), None, base_allow)
    assert any("boot_cpu_unmasked" in b for b in bad), f"m6 missed: {bad}"

    # 7. Mutant: missing symbol (call to undefined function).
    m7 = base_asm.replace(
        "ffffffff80100200 <random_init>:\nffffffff80100200: retq",
        "ffffffff80100200 <random_init>:\nffffffff80100200: callq 0xffffffff80100999 <ghost_fn>\nffffffff80100205: retq",
    )
    bad, _ = analyze(Graph(m7), None, base_allow)
    assert any("ghost_fn" in b and "no code in the ELF" in b for b in bad), f"m7 missed: {bad}"

    # 8. Mutant: stale allow-list entry.
    stale_allow = {
        "sites": {"frame_alloc": (1, "frame", "test"), "unused_site": (1, "kva", "stale")},
        "paths": {"boot_init": "test"},
        "cuts": {},
        "indirect": {},
    }
    bad, _ = analyze(Graph(base_asm), None, stale_allow)
    assert any("stale allow-list entry: `site unused_site`" in b for b in bad), f"m8 missed: {bad}"

    return 8


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--objdump", default="llvm-objdump")
    ap.add_argument("--elf", default=os.path.join(ROOT, "build", "kernel.elf"))
    ap.add_argument("--allow", default=ALLOW)
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("-v", action="store_true")
    args = ap.parse_args()

    n_tests = run_self_test()
    if args.self_test:
        print(f"bringupcheck: self-test passed ({n_tests} doctored-input cases caught)")
        return

    src_bad, console_cbs = check_sources(ROOT)
    allow = read_allow(args.allow)
    out = subprocess.run([args.objdump, "-d", "--no-show-raw-insn", args.elf],
                         capture_output=True, text=True)
    if out.returncode != 0:
        fail(f"{args.objdump} -d {args.elf}: {out.stderr.strip()}")
    graph = Graph(out.stdout)
    elf = Elf(args.elf)
    obj_bad, info = analyze(graph, elf, allow, console_cbs=console_cbs)
    bad = src_bad + obj_bad

    if args.v or bad:
        if info:
            print("pre-unmask start_kernel callees:", " ".join(info["pre_roots"]))
            print("bring-up adaptive-lock sites:",
                  ", ".join(f"{f}({a} acq, {allow['sites'].get(f, (0,'?',''))[1]})"
                            for f, (a, _r) in sorted(info["sites"].items())))
            print("bring-up path functions:", " ".join(info["paths"]))
            print("console callbacks checked:", " ".join(sorted(console_cbs)))
    if bad:
        for b in bad:
            print("bringupcheck: " + b)
        fail(f"{len(bad)} finding(s)")

    n_sites = len(info["sites"])
    n_paths = len(info["paths"])
    classes = "/".join(sorted({allow["sites"][f][1] for f in info["sites"]}))
    print(f"bringupcheck: {n_sites} adaptive-lock sites ({classes}) via {n_paths} path functions "
          f"before boot_cpu_unmasked; {len(console_cbs)} console callbacks clean; "
          f"{n_tests} self-tests passed")


if __name__ == "__main__":
    main()
