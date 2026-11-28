#!/usr/bin/env python3
# Copyright 2026 Pebblebed Management Company, LLC.
"""test/space_kind/run.py

The kind of a user leaf entry, as the trusted space_entry answers it
(vm/space_prims.h), against the table of vm/INVARIANTS.md, "The kinds
of an entry", on the host (PLAN.md, x-space-entry-kinds, piece (a)).

The emitted space_unmap_run and space_protect read their entry
through space_entry and panic on a word it says names no frame; every
theorem about them is of a model in which that answer is right. So
the function is copied out of the header unchanged, with hal/mmu.h's
PTE_ macros, space_word, space_prot and space_frame beside it and
vm/space.c's lazy_word, is_lazy and lazy_prot, compiled for the host
and run over:

  every combination of the flag bits 0 to 14 and 63 (the hardware's,
  the three software bits, an untouched word's permission field, NX)
  with each of four frame addresses: its answer must be the table's
  (0 for zero; the word itself where P or KEPT is set and LAZY clear;
  SPACE_UNTOUCHED for every other word), written here from the
  table and not from the C;

  every word the kernel writes: space_word(f, prot) for the five
  codes, with the accessed and dirty bits the hardware may add to a
  present one, must be answered as itself, and space_frame and
  space_prot of the answer must be f and prot (so no mapped page,
  kept ones included, is ever taken for untouched, which would be a
  panic a program could reach by mprotect or munmap); lazy_word(p)
  for every permission field must be answered SPACE_UNTOUCHED and
  is_lazy must hold of it; and the two families share no word.

    python3 -I test/space_kind/run.py

Prints one line, or the first words that differ, and exits 1.
"""
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CC = os.environ.get("HOSTCC", "cc")

P, RW, US, A, D, KEPT, COW, LAZY, NX = 1, 2, 4, 1 << 5, 1 << 6, 1 << 9, 1 << 10, 1 << 11, 1 << 63
MAPPED = P | KEPT
ADDR = 0x000ffffffffff000
PROT_R, PROT_W, PROT_X, PROT_NONE, PROT_COW = 0, 1, 2, 4, 8


def read(path):
    with open(os.path.join(ROOT, path)) as f:
        return f.read()


def function(text, head):
    """A function's text, copied out unchanged: from the line that
    starts with `head` to the first line that is a closing brace."""
    i = text.index("\n" + head) + 1
    j = text.index("\n}\n", i) + 3
    return text[i:j]


def macros(text, names):
    """The #define of each name, its trailing comment dropped."""
    out = []
    for n in names:
        m = re.search(r"^#define %s\b[^\n]*" % n, text, re.M)
        if m is None:
            sys.exit("space_kind: no #define %s" % n)
        out.append(m.group(0).split("/*")[0].rstrip())
    return "\n".join(out) + "\n"


def table(w):
    """The table's answer for a word."""
    if w == 0:
        return 0
    if (w & MAPPED) != 0 and (w & LAZY) == 0:
        return w
    return LAZY                                     # SPACE_UNTOUCHED


def main():
    mmu, prims, space, sp = (read("arch/x86_64/hal/mmu.h"), read("vm/space_prims.h"), read("vm/space.c"),
                             read("vm/space.h"))
    src = "\n".join([
        "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <stdbool.h>",
        "typedef uint64_t pte_t;",
        "#define FRAME_SHIFT 12",
        # a frame is its physical address here; panic ends the run
        "struct frame;",
        "static uint64_t frame_phys(struct frame *f) { return (uint64_t)(uintptr_t)f; }",
        "static struct frame *frame_at(uint64_t n) { return (struct frame *)(uintptr_t)(n << FRAME_SHIFT); }",
        "#define panic(...) (printf(\"panic\\n\"), exit(2))",
        macros(mmu, ["PTE_P", "PTE_RW", "PTE_US", "PTE_KEPT", "PTE_COW", "PTE_MAPPED", "PTE_LAZY", "PTE_LAZY_SHIFT",
                     "PTE_HELD", "PTE_NX", "PTE_ADDR"]),
        macros(sp, ["SPACE_PROT_R", "SPACE_PROT_W", "SPACE_PROT_X", "SPACE_PROT_NONE", "SPACE_PROT_COW"]),
        macros(prims, ["SPACE_UNTOUCHED"]),
        function(prims, "static inline pte_t space_word("),
        function(prims, "static inline uint64_t space_prot("),
        function(prims, "static inline struct frame *space_frame("),
        function(prims, "static inline pte_t space_entry("),
        function(space, "static pte_t lazy_word("),
        function(space, "static bool is_lazy("),
        function(space, "static uint64_t lazy_prot("),
        r'''
int main(void)
{
    char op[8];
    unsigned long long a, b;
    printf("%llx\n", (unsigned long long)SPACE_UNTOUCHED);
    while (scanf("%7s %llx %llx", op, &a, &b) == 3) {
        if (op[0] == 'e') {                          /* e word 0: space_entry of an entry holding it */
            pte_t w = a;
            printf("%llx\n", (unsigned long long)space_entry(&w));
        } else if (op[0] == 'w') {                   /* w frame prot: space_word, then its three readers */
            pte_t w = space_word((struct frame *)(uintptr_t)a, b);
            printf("%llx %llx %llx %d\n", (unsigned long long)w, (unsigned long long)frame_phys(space_frame(w)),
                   (unsigned long long)space_prot(w), (int)is_lazy(w));
        } else {                                     /* l prot 0: lazy_word, is_lazy, lazy_prot */
            pte_t w = lazy_word(a);
            printf("%llx %d %llx\n", (unsigned long long)w, (int)is_lazy(w), (unsigned long long)lazy_prot(w));
        }
    }
    return 0;
}
'''])
    with tempfile.TemporaryDirectory() as d:
        c, exe = os.path.join(d, "kind.c"), os.path.join(d, "kind")
        with open(c, "w") as f:
            f.write(src)
        r = subprocess.run([CC, "-std=gnu11", "-O1", "-Wall", "-Wextra", "-Werror", "-Wno-unused-function", "-o", exe, c],
                           capture_output=True, text=True)
        if r.returncode != 0:
            sys.exit("space_kind: the host compile failed:\n" + r.stderr)

        def ask(lines):
            r = subprocess.run([exe], input="".join(lines), capture_output=True, text=True)
            if r.returncode != 0:
                sys.exit("space_kind: the host program stopped (%d): %s" % (r.returncode, r.stdout[-200:]))
            out = r.stdout.split("\n")
            return int(out[0], 16), out[1:-1]

        # the words the kernel writes
        frames = [0x1000, 0x2000, 0x7fd8000, ADDR]
        prots = [PROT_R, PROT_W, PROT_X, PROT_NONE, PROT_COW]
        unt, got = ask(["w %x %x\n" % (f, p) for f in frames for p in prots])
        if unt != LAZY:
            sys.exit("space_kind: SPACE_UNTOUCHED is %x, the table's untouched word is PTE_LAZY, %x" % (unt, LAZY))
        mapped = []
        for (f, p), line in zip([(f, p) for f in frames for p in prots], got):
            w, fr, pr, lz = (int(x, 16) for x in line.split())
            if fr != f or pr != p or lz:
                sys.exit("space_kind: space_word(%x, %d) = %x reads back as frame %x, prot %d, is_lazy %d"
                         % (f, p, w, fr, pr, lz))
            if (w & P) == 0 and (w & KEPT) == 0:
                sys.exit("space_kind: space_word(%x, %d) = %x has neither P nor KEPT" % (f, p, w))
            mapped.append(w)
            if w & P:                               # what the walker may add to a present entry
                mapped += [w | A, w | D, w | A | D]
        fields = range(8)                           # every value of the permission field
        _, got = ask(["l %x 0\n" % p for p in fields])
        lazy = []
        for p, line in zip(fields, got):
            w, lz, pr = (int(x, 16) for x in line.split())
            if not lz or pr != p:
                sys.exit("space_kind: lazy_word(%d) = %x: is_lazy %d, lazy_prot %d" % (p, w, lz, pr))
            lazy.append(w)
        if set(mapped) & set(lazy) or 0 in mapped or 0 in lazy:
            sys.exit("space_kind: a word is of two kinds")
        _, got = ask(["e %x 0\n" % w for w in mapped + lazy + [0]])
        for w, line in zip(mapped + lazy + [0], got):
            a = int(line, 16)
            want = w if w in mapped else (LAZY if w in lazy else 0)
            if a != want or a != table(w):
                sys.exit("space_kind: space_entry of the kernel's word %x is %x, its kind says %x" % (w, a, want))

        # every combination of the flag bits, at each address
        bits = list(range(15)) + [63]
        words = []
        for addr in [0, 0x1000, 0x7fd8000, ADDR]:
            for m in range(1 << len(bits)):
                w = addr
                for i, b in enumerate(bits):
                    if m >> i & 1:
                        w |= 1 << b
                words.append(w)
        _, got = ask(["e %x 0\n" % w for w in words])
        if len(got) != len(words):
            sys.exit("space_kind: %d answers for %d words" % (len(got), len(words)))
        kinds = {"none": 0, "mapped": 0, "untouched": 0, "no kind": 0}
        for w, line in zip(words, got):
            a = int(line, 16)
            if a != table(w):
                sys.exit("space_kind: space_entry(%x) is %x, the table says %x" % (w, a, table(w)))
            k = ("none" if w == 0 else "untouched" if (w & (MAPPED | LAZY)) == LAZY else
                 "mapped" if a == w else "no kind")
            kinds[k] += 1
    print("space_entry answers as the table of kinds: %d words the kernel writes (%d mapped, %d untouched, zero), "
          "and %d bit patterns (%d mapped, %d untouched, %d of no kind, %d zero)"
          % (len(mapped) + len(lazy) + 1, len(mapped), len(lazy), len(words), kinds["mapped"], kinds["untouched"],
             kinds["no kind"], kinds["none"]))


if __name__ == "__main__":
    main()
