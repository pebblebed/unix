#!/usr/bin/env python3
# Copyright 2026 Pebblebed Management Company, LLC.
"""Writes files/unixname_step.lean: the step theorem of
files/unixname.lean's program in windows, a case an instruction, each
by the macro of the instruction's kind (files/unixname_inv.lean)
unless CUSTOM, below, has the pc.

    python3 files/unixname_mkstep.py            # rewrites files/unixname_step.lean
    python3 files/unixname_mkstep.py --win LO   # prints the window at LO alone, as a module
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
WIN = 20

HEAD = '''-- Copyright 2026 Pebblebed Management Company, LLC.
import files.unixname_inv

/-!
# files/unixname_step.lean

The step theorem of files/unixname.lean's program: `Inv` (files/
unixname_inv.lean) is kept by every instruction of every CPU, and so
holds of every state reached. Written by files/unixname_mkstep.py: a
case an instruction, by the macro of the instruction's kind, and by
hand (the script's CUSTOM) where a record's word or a cell is
written or a fact of the table is first had.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Unixname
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
    text = open(os.path.join(HERE, "unixname.lean")).read()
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
    if ins.startswith('.cas "old" (Ref.at "owner"'):
        return "macq"
    if ins.startswith('.xchg "_" (Ref.at "owner"'):
        return "mrel"
    if re.match(r'\.cas "\w+" \(Ref\.at "(refs|ext)"', ins):
        return "mcas"
    if re.match(r'\.fetchAdd "\w+" \(Ref\.at "(refs|ext)"', ins):
        return "madd"
    return "mloc"


def cas_terms(ins):
    m = re.match(r'\.cas "\w+" \(Ref\.at "(\w+)" \(\.var "(\w+)"\)\) \((.*?)\) \(', ins)
    w, i, e = m.groups()
    ev = "0" if e == ".lit 0" else '(s.cpu k).l "%s"' % re.match(r'\.var "(\w+)"', e).group(1)
    return '(s.g "%s" ((s.cpu k).l "%s") = %s) ((s.cpu k).l "%s")' % (w, i, ev, i)


def add_term(ins):
    m = re.match(r'\.fetchAdd "\w+" \(Ref\.at "\w+" \(\.var "(\w+)"\)\)', ins)
    return '((s.cpu k).l "%s")' % m.group(1)


exec(open(os.path.join(HERE, "unixname_custom.py")).read())


def case(p, ins):
    if p in CUSTOM:
        body = CUSTOM[p].strip("\n").replace("@P", str(p))
        lines = body.split("\n")
        return "  · " + lines[0] + "".join("\n    " + l for l in lines[1:]) + f"      -- {p}"
    k = kind(ins)
    if k == "mcas":
        return f"  · mcas hp {cas_terms(ins)}      -- {p}"
    if k == "madd":
        return f"  · madd hp {add_term(ins)}      -- {p}"
    return f"  · {k} hp      -- {p}"


def window(prog, lo, hi):
    out = [f'''
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_{lo} (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : {lo} ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < {hi}) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : {lo} .. {hi} with hp
  · omega''']
    for p in range(lo, hi):
        out.append(case(p, prog[p]))
    out.append("  · omega")
    return "\n".join(out)


def main():
    prog = read_prog()
    n = len(prog)
    if "--win" in sys.argv:
        lo = int(sys.argv[sys.argv.index("--win") + 1])
        hi = int(sys.argv[sys.argv.index("--win") + 2]) if len(sys.argv) > sys.argv.index("--win") + 2 else min(lo + WIN, n)
        print(HEAD + window(prog, lo, hi) + "\n\nend Files.Unixname")
        return
    out = [HEAD]
    wins = []
    for lo in range(0, n, WIN):
        hi = min(lo + WIN, n)
        wins.append((lo, hi))
        out.append(window(prog, lo, hi))
    out.append(f'''
set_option maxRecDepth 100000 in
/-- Every instruction keeps the invariant. -/
theorem Inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  by_cases hend : {n} ≤ (s.cpu k).pc
  · step_halted prog prog_eq h (s.cpu k).pc''')
    for lo, hi in wins:
        out.append(f"  by_cases h{hi} : (s.cpu k).pc < {hi}\n"
                   f"  · exact step_{lo} s k v h (by omega) h{hi}")
    out.append("  omega\n\nend Files.Unixname\n")
    open(os.path.join(HERE, "unixname_step.lean"), "w").write("\n".join(out))


if __name__ == "__main__":
    main()
