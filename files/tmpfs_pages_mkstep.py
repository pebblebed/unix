#!/usr/bin/env python3
# Copyright 2026 Pebblebed Management Company, LLC.
"""Writes files/tmpfs_pages_step.lean: the step theorem of files/tmpfs_pages.lean's
program in windows, a case an instruction, each by the macro of the
instruction's kind (files/tmpfs_pages_inv.lean) unless CUSTOM has the pc.

    python3 files/tmpfs_pages_mkstep.py            # rewrites files/tmpfs_pages_step.lean
    python3 files/tmpfs_pages_mkstep.py --one N... # prints those pcs' cases only
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
WIN = 20

HEAD = '''-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_pages_inv

/-!
# files/tmpfs_pages_step.lean

The step theorem of files/tmpfs_pages.lean's program: `Inv` (files/
tmpfs_pages_inv.lean) is kept by every instruction of every CPU, and so
holds of every state reached. Written by files/tmpfs_pages_mkstep.py: a
case an instruction, by the macro of the instruction's kind, and by
hand (the script's CUSTOM) where a word of an index, of a frame or of the
charge is written or a fact of the index is first had.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.TmpfsPages
open Model

variable {n : Nat}
'''

CUSTOM = {}


def custom(*pcs):
    def reg(text):
        for p in pcs:
            CUSTOM[p] = text
    return reg


def read_prog():
    text = open(os.path.join(HERE, "tmpfs_pages.lean")).read()
    body = text[text.index("theorem prog_eq"):]
    prog = []
    for line in body.splitlines():
        m = re.match(r"\s*(\..*?),?\s*-- (\d+)\s*$", line)
        if m:
            prog.append(m.group(1))
    return prog


def kind(ins):
    if ins.startswith(".br"):
        return "mbr"
    if ins.startswith(".cas \"old\" (Ref.at \"owner\""):
        return "macq"
    if ins.startswith(".xchg \"_\" (Ref.at \"owner\""):
        return "mrel"
    if ins.startswith(".cas"):
        return "mcas"
    return "mloc"


exec(open(os.path.join(HERE, "tmpfs_pages_custom.py")).read())


def cas_term(ins):
    m = re.match(r'\.cas "\w+" \(Ref\.at "(\w+)" \(\.var "(\w+)"\)\) \((.*?)\) \(', ins)
    w, i, e = m.groups()
    ev = "0" if e == ".lit 0" else '(s.cpu k).l "%s"' % re.match(r'\.var "(\w+)"', e).group(1)
    return '(s.g "%s" ((s.cpu k).l "%s") = %s)' % (w, i, ev)


def case(p, ins):
    if p not in CUSTOM and kind(ins) == "mcas":
        return f"  · mcas hp {cas_term(ins)}      -- {p}"
    if p in CUSTOM:
        body = CUSTOM[p].strip("\n").replace("@P", str(p))
        lines = body.split("\n")
        return "  · " + lines[0] + "".join("\n    " + l for l in lines[1:]) + f"      -- {p}"
    return f"  · {kind(ins)} hp      -- {p}"


def main():
    prog = read_prog()
    n = len(prog)
    if "--one" in sys.argv:
        for p in map(int, sys.argv[sys.argv.index("--one") + 1:]):
            print(case(p, prog[p]))
        return
    out = [HEAD]
    wins = []
    for lo in range(0, n, WIN):
        hi = min(lo + WIN, n)
        wins.append((lo, hi))
        out.append(f'''
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_{lo} (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : {lo} ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < {hi}) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : {lo} .. {hi} with hp
  · omega''')
        for p in range(lo, hi):
            out.append(case(p, prog[p]))
        out.append("  · omega")
    out.append(f'''
set_option maxRecDepth 100000 in
/-- Every instruction keeps the invariant. -/
theorem Inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  by_cases hend : {n} ≤ (s.cpu k).pc
  · step_halted prog prog_eq h (s.cpu k).pc''')
    for lo, hi in wins:
        out.append(f"  by_cases h{hi} : (s.cpu k).pc < {hi}\n"
                   f"  · exact step_{lo} s k v h (by omega) h{hi}")
    out.append("  omega\n\nend Files.TmpfsPages\n")
    open(os.path.join(HERE, "tmpfs_pages_step.lean"), "w").write("\n".join(out))


if __name__ == "__main__":
    main()
