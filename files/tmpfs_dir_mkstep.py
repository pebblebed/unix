#!/usr/bin/env python3
# Copyright 2026 Pebblebed Management Company, LLC.
"""Writes files/tmpfs_dir_w1.lean to _w4.lean and files/tmpfs_dir_step.lean:
the step theorem of files/tmpfs_dir.lean's program in windows of twenty
instructions, five windows a module (one module of them all passes the
memory limit: HACKING.md, "Memory"), a case an instruction, each by the
macro of the instruction's kind (files/tmpfs_dir_inv.lean) unless CUSTOM
has the pc; and their join.

    python3 files/tmpfs_dir_mkstep.py            # rewrites the five files
    python3 files/tmpfs_dir_mkstep.py --one N... # prints those pcs' cases only
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
WIN = 20
PER = 5

HEAD = '''-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_dir_inv

/-!
# files/tmpfs_dir_w@W.lean

The step theorem of files/tmpfs_dir.lean's program, instructions @LO
to @HI: `Inv` (files/tmpfs_dir_inv.lean) is kept by each of them, of
any CPU. Written by files/tmpfs_dir_mkstep.py: a case an instruction,
by the macro of the instruction's kind, and by hand (the script's
CUSTOM, files/tmpfs_dir_custom.py) where a word of a directory, of a
record, of a link count, of a state or of a parent word is written or
a fact of a list is first had. files/tmpfs_dir_step.lean joins the
windows.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.TmpfsDir
open Model

variable {n : Nat}
'''

JOIN = '''-- Copyright 2026 Pebblebed Management Company, LLC.
@IMPORTS

/-!
# files/tmpfs_dir_step.lean

The step theorem of files/tmpfs_dir.lean's program: `Inv` (files/
tmpfs_dir_inv.lean) is kept by every instruction of every CPU, and so
holds of every state reached. The windows are files/tmpfs_dir_w1.lean
to _w@N.lean, modules Lean builds side by side; this is their join.
Written by files/tmpfs_dir_mkstep.py.
-/

set_option warningAsError true

namespace Files.TmpfsDir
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
    text = open(os.path.join(HERE, "tmpfs_dir.lean")).read()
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


exec(open(os.path.join(HERE, "tmpfs_dir_custom.py")).read())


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
    if "--test" in sys.argv:
        pcs = list(map(int, sys.argv[sys.argv.index("--test") + 1:]))
        out = [HEAD.replace("@W", "0").replace("@LO", "?").replace("@HI", "?")]
        for p in pcs:
            out.append(f"""
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_t{p} (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : {p} ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < {p + 1}) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : {p} .. {p + 1} with hp
  · omega""")
            out.append(case(p, prog[p]))
            out.append("  · omega")
        out.append("\nend Files.TmpfsDir\n")
        open(os.path.join(HERE, "step_test.lean"), "w").write("\n".join(out))
        return
    if "--one" in sys.argv:
        for p in map(int, sys.argv[sys.argv.index("--one") + 1:]):
            print(case(p, prog[p]))
        return
    wins = [(lo, min(lo + WIN, n)) for lo in range(0, n, WIN)]
    mods = [wins[i:i + PER] for i in range(0, len(wins), PER)]
    for w, ws in enumerate(mods, 1):
        out = [HEAD.replace("@W", str(w)).replace("@LO", str(ws[0][0])).replace("@HI", str(ws[-1][1] - 1))]
        for lo, hi in ws:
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
        out.append("\nend Files.TmpfsDir\n")
        open(os.path.join(HERE, f"tmpfs_dir_w{w}.lean"), "w").write("\n".join(out))
    out = [JOIN.replace("@IMPORTS", "\n".join(f"import files.tmpfs_dir_w{w}" for w in range(1, len(mods) + 1)))
           .replace("@N", str(len(mods)))]
    out.append(f'''
set_option maxRecDepth 100000 in
/-- Every instruction keeps the invariant. -/
theorem Inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  by_cases hend : {n} ≤ (s.cpu k).pc
  · step_halted prog prog_eq h (s.cpu k).pc''')
    for lo, hi in wins:
        out.append(f"  by_cases h{hi} : (s.cpu k).pc < {hi}\n"
                   f"  · exact step_{lo} s k v h (by omega) h{hi}")
    out.append("  omega\n\nend Files.TmpfsDir\n")
    open(os.path.join(HERE, "tmpfs_dir_step.lean"), "w").write("\n".join(out))


if __name__ == "__main__":
    main()
