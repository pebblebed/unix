# Copyright 2026 Pebblebed Management Company, LLC.
# The Lean roots of lakefile.toml, for the root Makefile's first step
# (HACKING.md, "What builds what").
#
#   lean-roots.py check            fail, naming each, on a root that
#                                  no Makefile names, and on a module
#                                  of this tree that a root imports
#                                  and no lean_lib lists
#   lean-roots.py targets [-x LIB]...
#                                  print the lake targets that build
#                                  every root: each lean_lib but the
#                                  ones given with -x, each lean_exe
#
# A root is a module in a lean_lib's roots, or a lean_exe. An exe
# whose name ends in _sim is a simulator run by hand (lakefile.toml
# says which), never by make, and is neither built nor checked; its
# module, when a lean_lib lists it, is a root like any other.
#
# A Makefile names a module when it holds the module's name
# (concurrency.adaptive_live), its file relative to the Makefile's
# directory (adaptive_live.lean, page_alloc/frame.lean), or its file
# under $(ROOT)/; or names its lean_lib on a lake build line. It names
# an exe when it holds the exe's name on a lake build line or its
# binary (.lake/build/bin/NAME). $(wildcard ...) is expanded.
#
# Python 3.6 or later; lakefile.toml is read by hand (tomllib is 3.11),
# in the shape it has: [[lean_lib]] and [[lean_exe]] tables with
# name = "...", root = "..." and roots = [ "...", ... ].
import glob
import os
import re
import sys

TOP = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def strings(text):
    return re.findall(r'"([^"]*)"', text)


def lakefile():
    """The [[lean_lib]] and [[lean_exe]] tables, as (kind, dict)."""
    tables = []
    cur = None
    key = None
    for line in open(os.path.join(TOP, "lakefile.toml")):
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        if key is not None:
            cur[key] += strings(line)
            if "]" in line:
                key = None
            continue
        m = re.match(r"\[\[(\w+)\]\]$", line)
        if m:
            cur = {"kind": m.group(1)}
            tables.append(cur)
            continue
        if line.startswith("["):
            cur = None
            continue
        m = re.match(r"(\w+)\s*=\s*(.*)$", line)
        if not m or cur is None:
            continue
        k, v = m.group(1), m.group(2)
        if v.startswith("["):
            cur[k] = strings(v)
            if "]" not in v:
                key = k
        else:
            s = strings(v)
            cur[k] = s[0] if s else v
    return tables


def libs(tables):
    return [t for t in tables if t["kind"] == "lean_lib"]


def exes(tables):
    return [t for t in tables
            if t["kind"] == "lean_exe" and not t["name"].endswith("_sim")]


def makefiles():
    """Each Makefile's directory (relative to the top), its words and
    the words of its lake build lines."""
    out = []
    for path in sorted(glob.glob(os.path.join(TOP, "**", "Makefile"),
                                 recursive=True)):
        rel = os.path.relpath(path, TOP)
        if rel.startswith(".lake" + os.sep):
            continue
        d = os.path.dirname(rel)
        text = open(path).read().replace("\\\n", " ")

        def wild(m):
            found = []
            for pat in m.group(1).split():
                pat = pat.replace("$(ROOT)/", "")
                base = TOP if m.group(1).startswith("$(ROOT)/") else \
                    os.path.join(TOP, d)
                found += [os.path.relpath(p, base)
                          for p in glob.glob(os.path.join(base, pat))]
            prefix = "$(ROOT)/" if m.group(1).startswith("$(ROOT)/") else ""
            return " ".join(prefix + f for f in sorted(found))

        text = re.sub(r"\$\(wildcard ([^)]*)\)", wild, text)
        words = set(w.rstrip(":;") for w in text.split())
        lake = set()
        for m in re.finditer(r"\) build ([^\n;&|]*)", text):
            lake.update(m.group(1).split())
        out.append((d, words, lake))
    return out


def named_module(mod, lib, mfs):
    path = mod.replace(".", "/") + ".lean"
    for d, words, lake in mfs:
        if mod in words or lib in lake or "$(ROOT)/" + path in words:
            return True
        if (d == "" and path in words) or \
           (d and path.startswith(d + "/") and path[len(d) + 1:] in words):
            return True
    return False


def named_exe(name, mfs):
    for _, words, lake in mfs:
        if name in lake or any(w.endswith(".lake/build/bin/" + name)
                               for w in words):
            return True
    return False


def check():
    tables = lakefile()
    mfs = makefiles()
    bad = []
    for lib in libs(tables):
        for mod in lib.get("roots", [lib["name"]]):
            if not named_module(mod, lib["name"], mfs):
                bad.append("%s (lean_lib %s)" % (mod, lib["name"]))
    for exe in exes(tables):
        if not named_exe(exe["name"], mfs):
            bad.append("%s (lean_exe)" % exe["name"])
    for b in bad:
        print("lean-roots: lakefile.toml root %s is named by no Makefile"
              % b, file=sys.stderr)
    if bad:
        print("lean-roots: name each in its directory's Makefile, on a "
              "lake build line or among a generator's prerequisites",
              file=sys.stderr)
    # A module of this tree that a root imports is a root too: lake
    # builds only the roots it is told of, and a tree that built the
    # import by hand hides the gap (2026-11-14, files.calls_fd_inv_tab).
    roots = set()
    for lib in libs(tables):
        roots.update(lib.get("roots", [lib["name"]]))
    gap = []
    for mod in sorted(roots):
        path = os.path.join(TOP, mod.replace(".", "/") + ".lean")
        if not os.path.exists(path):
            continue
        for line in open(path):
            m = re.match(r"import\s+(\S+)", line)
            if m and m.group(1) not in roots and os.path.exists(
                    os.path.join(TOP, m.group(1).replace(".", "/") + ".lean")):
                gap.append("%s (imported by %s)" % (m.group(1), mod))
    for g in gap:
        print("lean-roots: %s is in no lean_lib's roots in lakefile.toml"
              % g, file=sys.stderr)
    return 1 if bad or gap else 0


def targets(skip):
    tables = lakefile()
    names = [t["name"] for t in libs(tables) if t["name"] not in skip]
    names += [t["name"] for t in exes(tables)]
    print(" ".join(names))
    return 0


def main(argv):
    if argv[1:2] == ["check"] and len(argv) == 2:
        return check()
    if argv[1:2] == ["targets"]:
        rest = argv[2:]
        if len(rest) % 2 == 0 and all(f == "-x" for f in rest[::2]):
            return targets(set(rest[1::2]))
    print("usage: lean-roots.py check | targets [-x LIB]...",
          file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
