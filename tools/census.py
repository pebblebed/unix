# Copyright 2026 Pebblebed Management Company, LLC.
"""tools/census.py: how each emitted function's instructions reach C.

For every generator that prints through model/Print.lean (a
`*_gen.lean` whose `main` calls `Model.emit`), and for the listings
named in EXTRA (proof statements that are not printed but are said to
print as an emitted one), it dumps the functions as the generator
holds them (tools/census/Dump.lean, run on a copy of the generator
with `Model.emit` replaced) and sorts every instruction by the way
its C text is tied to the model's term:

  term    printed from the term the proofs compile (assign, load,
          store, the read-modify-writes, a branch's or loop's
          condition, fence, return, switch): they cannot differ,
          up to the printer and the context's spelling of names
  call    a `.call text body`: the proofs inline `body`; the C is
          `text`, a string. Each argument of the text is sorted:
            name   the callee's parameter by the same name (the
                   model's call shares its caller's locals)
            bound  not that name, but the body writes the parameter
                   before it reads it (a binding the module wrote;
                   whether it is the text's expression is read)
            unused the body never reads the parameter
            RISK   the body reads the parameter, and the text passes
                   something else: walk_last's kind (PLAN.md, g6)
          and the text's result (`x = f(...)`) is RISK when the body
          does not write x. A text with no call in it (`*out = w`)
          is `text`: the statement is the string alone.
  prim    a `.prim name`: the C is the context's spelling of the
          name, and the model's step changes nothing; its contract is
          a header's, trusted
  ghost   proof-only, never printed
  choose  test-only nondeterminism, prints as #error
and, beside the instructions: each `.sym name value` (the C reads the
macro, the proofs the value), and each function's return expression
(`retVal`, `returns`), printed after the body and seen by no proof
that inlines the body.

Usage: python3 -I tools/census.py [--json out.json] [--only gen ...]
It needs the build's .olean files (`make lean`) and runs `lean` with
LEAN_PATH set, not lake, so it may run beside a build. Each generator
is one lean process of a few seconds.
"""

import json
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DUMP = os.path.join(ROOT, "tools", "census", "Dump.lean")
OLEAN = os.path.join(ROOT, ".lake", "build", "lib", "lean")

# Proof listings that are not printed but are tied to an emitted text
# by a theorem (the name, the module, the Lean that makes the Fn list,
# the context it prints in, and the emitted file it stands for).
EXTRA = [
    ("walk.lean", "files.walk_same",
     "[{ name := \"vfs_walk\", params := \"\", body := Files.Walk.walkW },"
     " { name := \"vfs_walk_run\", params := \"\", body := Files.Walk.relink Files.Vn.walkRunS },"
     " { name := \"vfs_step\", params := \"\", body := Files.Walk.relink Files.Vn.stepS }]",
     "Files.Vn.ctx", "files/vnode.c (vfs_walk, vfs_walk_run, vfs_step; same_text)"),
]

# Bindings read and written down where the census cannot see them:
# (listing, callee, parameter) -> where the reading is.
READ = {
    ("walk.lean", "path_component", "want_last"):
        "files/walk_last.lean wlS (g6): the body's two conditions read "
        "want_last == 0 && wfd == 0, walk_last(wf, want_last) unfolded",
}


def lean_env():
    env = dict(os.environ)
    env["LEAN_PATH"] = OLEAN
    env["PATH"] = os.path.expanduser("~/.elan/bin") + ":" + env.get("PATH", "")
    return env


def generators():
    """(module, path, emitted file) for each generator that prints
    through model/Print.lean, from the Makefiles' check rules."""
    out = {}
    for dirpath, _, files in os.walk(ROOT):
        if "/.lake" in dirpath or "/build" in dirpath:
            continue
        if "Makefile" not in files:
            continue
        mk = open(os.path.join(dirpath, "Makefile")).read()
        var = dict(re.findall(r"^(\w+)\s*:?=.*?/bin/(\w+)\s*$", mk, re.M))
        for v, f in re.findall(r"\$\((\w+)\)\s*\|\s*diff -u (\S+) -", mk):
            if v in var:
                out[var[v]] = os.path.relpath(os.path.join(dirpath, f), ROOT)
    gens = []
    for dirpath, _, files in os.walk(ROOT):
        if "/.lake" in dirpath:
            continue
        for f in files:
            if not f.endswith("_gen.lean"):
                continue
            p = os.path.join(dirpath, f)
            exe = f[:-5]
            gens.append((exe, os.path.relpath(p, ROOT), out.get(exe, "?")))
    return sorted(gens, key=lambda g: g[1])


def run_lean(text):
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as t:
        t.write(text)
        name = t.name
    try:
        r = subprocess.run(["lean", name], capture_output=True, text=True,
                           env=lean_env(), cwd=ROOT, timeout=900)
    finally:
        os.unlink(name)
    for line in r.stdout.splitlines():
        if line.startswith("CENSUS-FNS "):
            return json.loads(line[len("CENSUS-FNS "):]), None
    return None, (r.stdout + r.stderr)[-2000:]


def split_imports(src):
    lines = src.splitlines()
    last = 0
    for i, l in enumerate(lines):
        if l.startswith("import "):
            last = i
    return "\n".join(lines[: last + 1]), "\n".join(lines[last + 1:])


def dump_generator(path):
    src = open(os.path.join(ROOT, path)).read()
    if "import model.Print" not in src:
        return None, "own printer"
    imports, rest = split_imports(src)
    dump = open(DUMP).read()
    if "Model.emit" in rest[rest.find("def main"):]:
        rest = rest.replace("Model.emit", "Census.emitDump")
    elif "fnText" in rest:
        # files/fuse_reply_gen.lean prints each function in a context
        # of its own (ctxFor out); the first one's spells the names.
        rest = re.sub(r"IO\.print header\n(.|\n)*\Z",
                      "IO.print (Census.emitDump (ctxFor (fns.head!.1)) \"\" (fns.map (·.2)))\n",
                      rest)
    else:
        return None, "main not understood"
    text = imports + "\n" + dump + "\n" + rest + "\n#eval main\n"
    return run_lean(text)


def dump_extra(module, fns, ctx):
    text = f"import {module}\n" + open(DUMP).read() + \
        f"\nopen Model in\n#eval IO.print (Census.emitDump {ctx} \"\" {fns})\n"
    return run_lean(text)


# ---------------------------------------------------------------- analysis

def expr_vars(e, acc):
    k = e[0]
    if k == "var":
        acc.add(e[1])
    elif k in ("add", "mul", "mod", "sub"):
        expr_vars(e[1], acc)
        expr_vars(e[2], acc)
    return acc


def cond_vars(c, acc):
    k = c[0]
    if k in ("eq", "ne", "lt"):
        expr_vars(c[1], acc)
        expr_vars(c[2], acc)
    elif k in ("and", "or"):
        cond_vars(c[1], acc)
        cond_vars(c[2], acc)
    return acc


def ref_vars(r, acc):
    if len(r) > 1:
        expr_vars(r[1], acc)
    return acc


def first_access(s, x):
    """'read' if some path reads x before writing it, 'write' if
    every path writes it before any read, 'partial' if some paths
    write it and none reads it unwritten yet, None if no path touches
    it. A loop's body may run no time."""
    k = s[0]
    if k == "skip" or k in ("label", "prim", "fence", "ret"):
        return None
    if k == "seq":
        a = first_access(s[1], x)
        if a in ("read", "write"):
            return a
        b = first_access(s[2], x)
        if a == "partial":
            return "read" if b == "read" else "partial"
        return b
    if k in ("ghost", "block"):
        return first_access(s[1], x)
    if k == "call":
        return first_access(s[2], x)
    if k in ("ite", "while"):
        if x in cond_vars(s[1], set()):
            return "read"
        a = first_access(s[2], x)
        b = first_access(s[3], x) if k == "ite" else None
        if "read" in (a, b):
            return "read"
        if k == "ite" and a == "write" and b == "write":
            return "write"
        if a is None and b is None:
            return None
        return "partial"
    reads = set()
    if k == "assign":
        expr_vars(s[2], reads)
        w = s[1]
    elif k == "load":
        ref_vars(s[2], reads)
        w = s[1]
    elif k == "store":
        ref_vars(s[1], reads)
        expr_vars(s[2], reads)
        w = None
    elif k in ("fetchAdd", "xchg"):
        ref_vars(s[2], reads)
        expr_vars(s[3], reads)
        w = s[1]
    elif k == "cas":
        ref_vars(s[2], reads)
        expr_vars(s[3], reads)
        expr_vars(s[4], reads)
        w = s[1]
    elif k == "choose":
        expr_vars(s[2], reads)
        w = s[1]
    elif k == "switch":
        expr_vars(s[1], reads)
        expr_vars(s[2], reads)
        w = None
    elif k == "ctxinit":
        expr_vars(s[1], reads)
        w = None
    else:
        return None
    if x in reads:
        return "read"
    if w == x:
        return "write"
    return None


def writes(s, x):
    k = s[0]
    if k in ("seq",):
        return writes(s[1], x) or writes(s[2], x)
    if k == "ite":
        return writes(s[2], x) or writes(s[3], x)
    if k == "while":
        return writes(s[2], x)
    if k in ("ghost", "block"):
        return writes(s[1], x)
    if k == "call":
        return writes(s[2], x)
    if k in ("assign", "load", "fetchAdd", "cas", "xchg", "choose"):
        return s[1] == x
    return False


def binder_line(s, x):
    """The C line of the first statement that writes x, if it is an
    assign or a load at the body's head."""
    k = s[0]
    if k == "seq":
        return binder_line(s[1], x) or binder_line(s[2], x)
    if k in ("block",):
        return binder_line(s[1], x)
    if k in ("assign", "load") and s[1] == x:
        return s[-1]
    return None


def syms(e, acc):
    if not isinstance(e, list):
        return acc
    if e and e[0] == "sym":
        acc.add((e[1], e[2]))
        return acc
    for x in e[1:]:
        if isinstance(x, list):
            syms(x, acc)
    return acc


CALL = re.compile(r"^\s*(?:([\w.>*-]+)\s*=\s*)?(\w+)\s*\((.*)\)\s*$", re.S)


def split_args(a):
    out, depth, cur = [], 0, ""
    for ch in a:
        if ch == "," and depth == 0:
            out.append(cur.strip())
            cur = ""
            continue
        if ch in "([":
            depth += 1
        elif ch in ")]":
            depth -= 1
        cur += ch
    if cur.strip():
        out.append(cur.strip())
    return out


PROTO = None


def c_params(name):
    """A hand-written function's parameter names, from a prototype in
    the tree's headers and C."""
    global PROTO
    if PROTO is None:
        PROTO = {}
        rx = re.compile(r"^[\w \t*]*?\b(\w+)\s*\(([^;{)]*(?:\([^)]*\)[^;{)]*)*)\)\s*[;{]", re.M)
        for dirpath, _, files in os.walk(ROOT):
            if "/.lake" in dirpath or "/build" in dirpath or "/user" in dirpath:
                continue
            for f in files:
                if f.endswith((".h", ".c")):
                    try:
                        src = open(os.path.join(dirpath, f), errors="replace").read()
                    except OSError:
                        continue
                    for m in rx.finditer(src):
                        fn, ps = m.group(1), m.group(2)
                        if fn in ("if", "while", "for", "switch", "return", "sizeof"):
                            continue
                        names = []
                        for p in split_args(ps):
                            p = re.sub(r"\[.*\]", "", p).strip()
                            mm = re.search(r"(\w+)\s*$", p)
                            if not mm or p in ("void",):
                                names = [] if p == "void" else names
                                continue
                            names.append(mm.group(1))
                        PROTO.setdefault(fn, names)
    return PROTO.get(name)


def norm(t):
    t = t.strip().rstrip(";")
    t = re.sub(r"__atomic_load_n\(&(.*), __ATOMIC_\w+\)", r"\1", t)
    return t.replace("->", ".").replace("(", "").replace(")", "").replace(" ", "").lstrip("&")


def classify(listing, fns, callees):
    """Counts and the named risks of one listing's functions."""
    c = dict(term=0, call=0, prim=0, ghost=0, choose=0, text=0)
    args = dict(name=0, bound=0, unused=0, read=0, risk=0)
    risks, prims, readings, rets, syml = [], [], [], [], set()

    def walk(s, fname):
        k = s[0]
        if k in ("seq",):
            walk(s[1], fname)
            walk(s[2], fname)
        elif k == "block":
            walk(s[1], fname)
        elif k == "ite":
            c["term"] += 1
            syms(s[1], syml)
            walk(s[2], fname)
            walk(s[3], fname)
        elif k == "while":
            c["term"] += 1
            syms(s[1], syml)
            walk(s[2], fname)
        elif k == "skip":
            pass
        elif k == "ghost":
            c["ghost"] += 1
        elif k == "choose":
            c["choose"] += 1
        elif k == "prim":
            c["prim"] += 1
            prims.append(s[1])
        elif k == "call":
            call(s, fname)
        else:
            c["term"] += 1
            syms(s, syml)

    def call(s, fname):
        text, body = s[1], s[2]
        m = CALL.match(text)
        if not m:
            c["text"] += 1
            risks.append(f"{fname}: `{text}` is a text with no call; the model's body for it is not printed")
            return
        c["call"] += 1
        res, callee, a = m.group(1), m.group(2), split_args(m.group(3))
        params = callees.get(callee)
        src = "emitted"
        if params is None:
            params = c_params(callee)
            src = "C prototype"
        if res and not res.startswith("*") and "." not in res and "->" not in res:
            if not writes(body, res):
                args["risk"] += 1
                risks.append(f"{fname}: `{text}`: the body does not write the result {res}")
        if params is None:
            risks.append(f"{fname}: `{text}`: no prototype found for {callee}; arguments unread")
            return
        if len(params) != len(a):
            risks.append(f"{fname}: `{text}`: {len(a)} arguments, {callee} has {len(params)}")
            return
        for p, x in zip(params, a):
            if x == p or x == "&" + p:
                args["name"] += 1
                continue
            fa = first_access(body, p)
            if (listing, callee, p) in READ:
                args["read"] += 1
                readings.append(f"{fname}: `{text}`: {p} <- {x}: {READ[(listing, callee, p)]}")
            elif fa is None:
                args["unused"] += 1
            elif fa == "write":
                args["bound"] += 1
                bl = binder_line(body, p)
                same = bl is not None and norm(bl.split("=", 1)[1]) == norm(x)
                if not same:
                    readings.append(f"{fname}: `{text}`: {p} <- {x}: bound by `{bl}`"
                                    if bl else f"{fname}: `{text}`: {p} <- {x}: written in the body before use")
            else:
                args["risk"] += 1
                risks.append(f"{fname}: `{text}`: {callee}'s parameter {p} ({src}) is read by the body "
                             f"as the caller's local {p}; the text passes `{x}`")

    for f in fns:
        walk(f["body"], f["name"])
        if f["ret"] is not None:
            r = f["ret"]
            if not (r[0] == "expr" and r[1][0] == "var"):
                rets.append(f"{f['name']}: returns {json.dumps(r[1])}")
            syms(r[1], syml)
    return dict(counts=c, args=args, risks=risks, prims=sorted(set(prims)),
                readings=readings, rets=rets, syms=sorted(syml))


def main():
    argv = sys.argv[1:]
    out_json = None
    only = None
    if "--json" in argv:
        i = argv.index("--json")
        out_json = argv[i + 1]
        del argv[i:i + 2]
    if "--only" in argv:
        i = argv.index("--only")
        only = set(argv[i + 1:])
    rows = []
    dumps = {}
    for exe, path, emitted in generators():
        if only and exe not in only:
            continue
        d, err = dump_generator(path)
        if d is None:
            rows.append(dict(listing=exe, path=path, emitted=emitted, error=err))
            print(f"{exe}: {err.splitlines()[0] if err else err}", file=sys.stderr)
            continue
        dumps[exe] = (path, emitted, d)
        print(f"{exe}: {len(d['fns'])} functions", file=sys.stderr)
    for name, module, fns, ctx, emitted in EXTRA:
        if only and name not in only:
            continue
        d, err = dump_extra(module, fns, ctx)
        if d is None:
            rows.append(dict(listing=name, path=module, emitted=emitted, error=err))
            print(f"{name}: {err}", file=sys.stderr)
            continue
        dumps[name] = (module, emitted, d)
    callees = {}
    for _, (_, _, d) in dumps.items():
        for f in d["fns"]:
            callees.setdefault(f["name"], f["paramNames"] or
                               [re.search(r"(\w+)\s*$", p).group(1)
                                for p in split_args(f["params"]) if p and p != "void"])
    for name, (path, emitted, d) in dumps.items():
        r = classify(name, d["fns"], callees)
        r.update(listing=name, path=path, emitted=emitted,
                 fns=[f["name"] for f in d["fns"]], spell=d["spell"])
        rows.append(r)
    if out_json:
        json.dump(rows, open(out_json, "w"), indent=1)
    report(rows)


def report(rows):
    tot = dict(term=0, call=0, prim=0, ghost=0, text=0, risk=0, read=0, syms=0)
    print(f"{'listing':22} {'emitted':34} {'instr':>5} {'term':>5} {'call':>4} "
          f"{'prim':>4} {'text':>4} {'ghost':>5} {'sym':>4} {'args n/b/u/r':>13} {'RISK':>4}")
    for r in sorted(rows, key=lambda r: r.get("emitted", "")):
        if "error" in r:
            print(f"{r['listing']:22} {r['emitted']:34} ({r['error'].splitlines()[0][:60] if r['error'] else ''})")
            continue
        c, a = r["counts"], r["args"]
        n = c["term"] + c["call"] + c["prim"] + c["text"] + c["ghost"] + c["choose"]
        print(f"{r['listing']:22} {r['emitted']:34} {n:5} {c['term']:5} {c['call']:4} {c['prim']:4} "
              f"{c['text']:4} {c['ghost']:5} {len(r['syms']):4} "
              f"{a['name']:3}/{a['bound']}/{a['unused']}/{a['read']:<3} {a['risk']:4}")
        for k in ("term", "call", "prim", "ghost", "text"):
            tot[k] += c[k]
        tot["risk"] += a["risk"]
        tot["read"] += a["read"]
        tot["syms"] += len(r["syms"])
    print("totals:", tot)
    for r in rows:
        if "error" in r:
            continue
        if r["risks"] or r["readings"]:
            print(f"\n{r['listing']} ({r['emitted']}):")
            for x in r["risks"]:
                print("  RISK  " + x)
            for x in r["readings"]:
                print("  read  " + x)


if __name__ == "__main__":
    main()
