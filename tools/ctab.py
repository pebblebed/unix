# Copyright 2026 Pebblebed Management Company, LLC.
"""tools/ctab.py: write again the tables of kind `table`.

The descriptor table's x86-TSO check and the joined calls' are run
by the kernel over the program with the adaptive lock's real bodies
WRITTEN OUT: the listing as a literal and the pc map as a trie
(files/fdg_ctab.lean, files/calls_fdg_ctab.lean), and in chunks of
a hundred instructions cut by the listing's length
(files/fdg_tso_key.lean, and the chunks and `key` of
files/calls_fdg_tso.lean). Those four are of the present bodies by
what they hold (tools/sealcheck.allow, kind `table`). After a
change of the lock's real bodies this script writes them again from
the built tree, and nothing else above the lock is touched (PLAN.md,
"x-seal-lock-2, piece 1").

It reads the listings and the maps from the .olean files of
files/fdg_cinv.lean and files/calls_fdg_inv_tab.lean
(tools/ctab/Print.lean, run with LEAN_PATH, as the census and the
contract's pin are), so those two must be built first:

    lake build files.fdg_cinv files.calls_fdg_inv_tab
    python3 -I tools/ctab.py            # writes the four files
    python3 -I tools/ctab.py --check    # exit 1 if it would change one

Only the tables' text is replaced: the trie, the listing, the
lengths, the chunks' theorems and the case split of `key`. Every
definition's name and every other line stays.
"""

import os
import re
import subprocess
import sys
import textwrap

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PRINT = os.path.join(ROOT, "tools", "ctab", "Print.lean")
OLEAN = os.path.join(ROOT, ".lake", "build", "lib", "lean")


def fail(msg):
    print("ctab: FAIL: " + msg)
    sys.exit(1)


def printed():
    env = dict(os.environ)
    env["LEAN_PATH"] = OLEAN
    env["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + env.get("PATH", "")
    r = subprocess.run(["lean", "--run", PRINT], capture_output=True, text=True, env=env, cwd=ROOT)
    if r.returncode != 0:
        fail("tools/ctab/Print.lean did not run (are fdg_cinv and calls_fdg_inv_tab built?):\n"
             + r.stdout[-2000:] + r.stderr[-2000:])
    out = {}
    cur = None
    for line in r.stdout.split("\n"):
        m = re.match(r"@@ (\w+) (\w+)(?: (\d+))?$", line)
        if m:
            name, what, n = m.groups()
            d = out.setdefault(name, {"trie": [], "listing": []})
            if what == "length":
                d["length"] = int(n)
                cur = None
            elif what == "end":
                cur = None
            else:
                cur = d[what]
        elif cur is not None:
            cur.append(line)
    return out


def between(src, start, end, new, path):
    a = src.find(start)
    b = src.find(end, a + len(start)) if a >= 0 else -1
    if a < 0 or b < 0:
        fail(f"{path}: cannot find the text between {start!r} and {end!r}")
    return src[:a + len(start)] + new + src[b:]


def trie_text(lines):
    return "\n".join(textwrap.wrap(" ".join(lines), 98, initial_indent="  ", subsequent_indent="  ",
                                   break_long_words=False, break_on_hyphens=False))


def chunks_of(n):
    return [(lo, min(100, n - lo)) for lo in range(0, n, 100)]


def chunk_theorems(name, tac, n):
    o = []
    for i, (lo, k) in enumerate(chunks_of(n)):
        o.append("set_option maxRecDepth 100000 in")
        o.append(f"theorem {name}{i} : (List.range' {lo} {k}).all chkAt = true := by {tac}")
    return "\n".join(o) + "\n"


def key_cases(name, n, last="    · "):
    ch = chunks_of(n)
    o = []
    for i, (lo, k) in enumerate(ch[:-1]):
        o.append(f"    by_cases h{i} : pc < {lo + k}")
        o.append(f"    · exact List.all_eq_true.1 {name}{i} pc (hmem {lo} {k} (by omega) (by omega))")
    lo, k = ch[-1]
    o.append(f"{last}exact List.all_eq_true.1 {name}{len(ch) - 1} pc (hmem {lo} {k} (by omega) (by omega))")
    return "\n".join(o) + "\n"


def relen(src, old_pat, n):
    return re.sub(old_pat, lambda m: m.group(0).replace(m.group(1), str(n)), src)


def table_file(path, d, trie_def, trie_end, list_def, list_end, indent, len_pats):
    src = open(path, encoding="utf-8").read()
    src = between(src, trie_def, trie_end, trie_text(d["trie"]), path)
    src = between(src, list_def, list_end, "\n".join(indent + l for l in d["listing"]), path)
    for p in len_pats:
        src = relen(src, p, d["length"])
    return src


def main():
    check = "--check" in sys.argv
    p = printed()
    f, c = p["fdg"], p["calls"]
    new = {}
    path = os.path.join(ROOT, "files", "fdg_ctab.lean")
    new[path] = table_file(
        path, f, "def phiT : Tr Nat :=\n", "\n\nset_option maxRecDepth 100000 in\ntheorem phiT_ok",
        "def progCL : List Instr :=\n  [\n", "\n  ]\n", "    ",
        [r"phiTable\.length = (\d+)", r"phiT\.idx (\d+) p", r"the length (\d+), and it is written again"])
    path = os.path.join(ROOT, "files", "calls_fdg_ctab.lean")
    new[path] = table_file(
        path, c, "def rcT : Tr Nat :=\n", "\n\nset_option maxRecDepth 100000 in\ntheorem rcT_ok",
        "def progRL : List Instr :=\n    [\n", "\n    ]\n", "      ",
        [r"phiTable\.length = (\d+)", r"progRL\.length = (\d+)", r"rcT\.idx (\d+) p",
         r"the length (\d+), and it is written again"])
    path = os.path.join(ROOT, "files", "fdg_tso_key.lean")
    src = open(path, encoding="utf-8").read()
    src = between(src, "             decide +kernel))\n\n", "\nset_option maxRecDepth 100000 in\ntheorem key ",
                  chunk_theorems("tchk", "chk_chunk", f["length"]), path)
    src = between(src, "  have hc : chkAt pc = true := by\n", "  simpa [chkAt, hins] using hc",
                  key_cases("tchk", f["length"]), path)
    for pat in [r"have hp : pc < (\d+) := by", r"progCL\.length = (\d+)", r"\n(\d+) instructions of `progC`"]:
        src = relen(src, pat, f["length"])
    new[path] = src
    path = os.path.join(ROOT, "files", "calls_fdg_tso.lean")
    src = open(path, encoding="utf-8").read()
    src = between(src, "             decide +kernel))\n\n", "\nset_option maxRecDepth 100000 in\ntheorem key ",
                  chunk_theorems("jchk", "jchk", c["length"]), path)
    src = between(src, "  have hc : chkAt pc = true := by\n", "  simpa only [chkAt, hins] using hc",
                  key_cases("jchk", c["length"], "    "), path)
    for pat in [r"have hp : pc < (\d+) := by", r"\n(\d+) through the composed map"]:
        src = relen(src, pat, c["length"])
    new[path] = src
    changed = [os.path.relpath(q, ROOT) for q, t in new.items() if open(q, encoding="utf-8").read() != t]
    if check:
        if changed:
            fail("not what the built tree gives: " + ", ".join(changed) + " (python3 -I tools/ctab.py)")
        print(f"ctab: the written tables are the built programs': {f['length']} and {c['length']} instructions")
        return
    for q, t in new.items():
        with open(q, "w", encoding="utf-8") as fh:
            fh.write(t)
    print(f"ctab: {f['length']} and {c['length']} instructions; wrote "
          + (", ".join(changed) if changed else "nothing (all four are as built)"))


if __name__ == "__main__":
    main()
