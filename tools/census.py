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
            lock   the abstract lock's id `l` (LOCKID): each client
                   sets l, the text names the lock's address; read
            gbind  a ghost beside the call binds it (sleepq.lean's
                   helpers), or binds the result just after
            bound  not that name, but the body writes the parameter
                   before it reads it (a binding the module wrote;
                   whether it is the text's expression is read)
            unused the body never reads it (a body that takes any
                   answer)
            read   a binding read and written down in READ, with
                   where the reading is
            RISK   the body reads the parameter, and the text passes
                   something else: walk_last's kind (PLAN.md, g6);
                   or the result is written by neither the body nor
                   a ghost after it, and the model reads it
            unread the tool found no prototype that fits (a call
                   through a pointer, varargs it cannot split)
          A text with no call in it (`*out = w`) is `text`: the
          statement is the string alone.
  prim    a `.prim name`: the C is the context's spelling of the
          name, and the model's step changes nothing; its contract is
          a header's, trusted
  ghost   proof-only, never printed
  choose  test-only nondeterminism, prints as #error
and, beside the instructions: each `.sym name value` (the C reads the
macro, the proofs the value), and each function's return expression
(`retVal`, `returns`), printed after the body and seen by no proof
that inlines the body.

Usage: python3 -I tools/census.py [--check] [--json out.json] [--syms] [--only gen ...]
(--syms: each `.sym` checked against its macro by a host compile)
It needs the build's .olean files (`make lean`) and runs `lean` with
LEAN_PATH set, not lake, so it may run beside a build. Each generator
is one lean process of a few seconds, LEAN_THREADS of them at once;
a generator's dump is kept in build/census/ and made again only when
its module's .olean, its source or tools/census/Dump.lean is newer.

--check (the build's, PLAN.md g6d): the census with --syms, failing
when an instruction is in a class that lets a model and its C differ
unseen and is not in tools/census.allow, the allow-list, each entry
with its reason: a call argument or result bound by reading (`read`;
an argument the body reads under another name than the text passes
is RISK unless it is listed here), a text-only statement (`text`), a
symbol whose macro is not the model's value (`sym`), a call whose
callee the tool cannot match (`unknown`); or when an entry no longer
matches anything (stale), or a generator cannot be read.
"""

from functools import lru_cache
from pathlib import Path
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

# The allow-list (--check): every instruction of an at-risk class,
# each with its reason. A `read` entry is also what makes a binding
# by reading "read" rather than RISK.
ALLOW = os.path.join(ROOT, "tools", "census.allow")
ENTRY = re.compile(r"^(read|text|sym|unknown) (\S+) (.*)$")


def load_allow(path=ALLOW):
    """The entries: (kind, key) -> reason, and the parse errors. Keys:
    read (listing, fn, param, text); text and unknown (listing, fn,
    text); sym (listing, name, value)."""
    out, errs, cur = {}, [], None
    if not os.path.exists(path):
        return out, [f"{path}: missing"]
    for i, l in enumerate(Path(path).read_text().splitlines(), 1):
        if not l.strip() or l.startswith("#"):
            continue
        if l.startswith("  "):
            if cur is None:
                errs.append(f"census.allow:{i}: a reason with no entry")
            else:
                out[cur] = (out[cur] + " " + l.strip()).strip()
            continue
        m = ENTRY.match(l)
        if not m:
            errs.append(f"census.allow:{i}: not an entry: {l}")
            cur = None
            continue
        kind, listing, rest = m.groups()
        if kind == "sym":
            name, _, val = rest.rpartition(" ")
            key = (kind, (listing, name, int(val)))
        else:
            mm = re.match(r"^(\S+): (?:(\S+) )?`(.*)`$", rest)
            if not mm or (kind == "read") != (mm.group(2) is not None):
                errs.append(f"census.allow:{i}: not an entry: {l}")
                cur = None
                continue
            fn, param, text = mm.groups()
            key = (kind, (listing, fn, param, text)) if kind == "read" else (kind, (listing, fn, text))
        if key in out:
            errs.append(f"census.allow:{i}: listed twice: {l}")
        cur = key
        out[key] = ""
    for k, r in out.items():
        if not r:
            errs.append(f"census.allow: no reason under {k}")
    return out, errs


ALLOWED, ALLOW_ERRS = load_allow()
READ = {k[1]: r for k, r in ALLOWED.items() if k[0] == "read"}

# The abstract lock (concurrency/adaptive_spec.lean) is one lock a
# program, or a lock named by the local `l`: each client sets `l`
# (a ghost, an assignment, or the caller's value) and the call's text
# names the lock's address. Read, the same way in every client.
LOCKID = {("adaptive_acquire", "l"), ("adaptive_release", "l")}


def lean_env():
    env = dict(os.environ)
    env["LEAN_PATH"] = OLEAN
    env["LEAN_NUM_THREADS"] = "1"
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
        r = subprocess.run(["lean", "--memory=8192", "-DautoImplicit=false", "-j", "1", name], capture_output=True, text=True,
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
        if re.match(r"import [\w.]+\s*$", l):
            last = i
        elif l.strip() and not l.startswith("--"):
            break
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
                      "IO.print (Census.emitDump (ctxFor \"fuse_rattr\") \"\" (fns.map (·.2)))\n",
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


def reads(s, x):
    """Whether any instruction of s, ghost and call bodies included,
    reads the local x."""
    k = s[0]
    if k in ("seq",):
        return reads(s[1], x) or reads(s[2], x)
    if k == "ite":
        return x in cond_vars(s[1], set()) or reads(s[2], x) or reads(s[3], x)
    if k == "while":
        return x in cond_vars(s[1], set()) or reads(s[2], x)
    if k in ("ghost", "block"):
        return reads(s[1], x)
    if k == "call":
        return reads(s[2], x)
    return first_access(s, x) == "read"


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


CALL = re.compile(r"^\s*(?:([\w.>*-]+)\s*=\s*)?(?:\(void\)\s*)?(\w+)\s*\((.*)\)\s*$", re.S)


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


C_NONCODE = re.compile(r"""//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'""", re.S)
C_ATTRIBUTE = re.compile(r"\b__attribute__\s*\(\s*\((?:[^()]|\([^()]*\))*\)\s*\)")
# The tree's ordinary typed function declarators, including pointer returns.
C_FUNCTION = re.compile(r"(?!typedef\b)(?:[A-Za-z_]\w*(?:\s+|\s*\*+\s*))+"
                        r"([A-Za-z_]\w*)\s*\(((?:[^()]|\((?:[^()]|\([^()]*\))*\))*)\)")


def c_param_names(params):
    """An unnamed parameter supplies no name to compare to a call."""
    if params.strip() == "void":
        return []
    if not params.strip():
        return None  # f() supplies no prototype
    names = []
    for decl in split_args(params):
        decl = re.sub(r"\b(const|volatile|restrict|register)\b", " ", decl).strip()
        decl = re.sub(r"\[[^\]]*\]", "", decl).strip()
        # Only a named outer function pointer supplies the callback's name.
        if "(" in decl and not re.match(r"^[^(]*\(\s*\*\s*\w+\s*\)\s*\(", decl):
            return None
        name = pname(decl)
        if name != "...":
            if not name.isidentifier() or name == decl:
                return None
            if name in ("int", "long", "short", "char", "signed", "unsigned",
                        "float", "double", "void", "_Bool"):
                return None
            if re.fullmatch(r"(struct|union|enum)\s+" + name, decl):
                return None
        names.append(name)
    return names


def c_declarations(src):
    """Read typed declarations at file scope. Skip bodies, initializers and
    aggregates; their identifiers cannot declare the callee of a .call."""
    src = C_NONCODE.sub(" ", src.replace("\\\n", ""))
    src = re.sub(r"^[ \t]*#[^\n]*", "", src, flags=re.M)
    src = C_ATTRIBUTE.sub(" ", src)
    start = depth = 0
    for delim in re.finditer(r"[{};]", src):
        ch = delim[0]
        if depth == 0 and ch in "{;":
            match = C_FUNCTION.fullmatch(src[start:delim.start()].strip())
            if match:
                fn, params = match.groups()
                yield fn, c_param_names(params)
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
        if depth == 0:
            start = delim.end()


@lru_cache(maxsize=1)
def c_prototypes(root):
    """Headers supply the contract, then source-only functions. Conflicting
    parameter names at the same priority cannot justify a binding by name."""
    root = os.fspath(root)
    files = []
    for directory, dirs, names in os.walk(root):
        if directory == root:
            dirs[:] = [d for d in dirs if d not in (".lake", "build", "user", "test", ".git")]
        files.extend(Path(directory, n) for n in names if n.endswith((".h", ".c")))

    table = {}
    for suffix in (".h", ".c"):
        tier = {}
        for path in sorted(p for p in files if p.suffix == suffix):
            for fn, params in c_declarations(path.read_text()):
                if tier.setdefault(fn, params) != params:
                    tier[fn] = None
        for fn, params in tier.items():
            table.setdefault(fn, params)
    return table


def c_params(name):
    """A hand-written function's parameter names, from a prototype in
    the tree's headers and C."""
    return c_prototypes(ROOT).get(name)


def pname(p):
    """A parameter's name from its declaration (`...` for varargs)."""
    if p.strip() == "...":
        return "..."
    p = re.sub(r"\[.*\]", "", p)
    m = re.search(r"\(\s*\*\s*(\w+)\s*\)", p)   # a function pointer
    if m:
        return m.group(1)
    m = re.search(r"(\w+)\s*$", p)
    return m.group(1) if m else p


def norm(t):
    t = t.strip().rstrip(";")
    t = re.sub(r"__atomic_load_n\(&(.*), __ATOMIC_\w+\)", r"\1", t)
    return t.replace("->", ".").replace("(", "").replace(")", "").replace(" ", "").lstrip("&")


def classify(listing, fns, callees):
    """Counts and the named risks of one listing's functions."""
    c = dict(term=0, call=0, prim=0, ghost=0, choose=0, text=0)
    args = dict(name=0, lock=0, gbind=0, bound=0, unused=0, read=0, risk=0, unread=0)
    risks, prims, readings, rets, syml = [], [], [], [], set()
    texts, unknown = [], []
    found = []
    pending = {}
    owed = []
    cur = [None]

    def settle(g=None):
        """A result the call's body does not write: a ghost right after
        the call that writes it binds it; anything else leaves it owed."""
        for res, fname, text in owed:
            if g is not None and writes(g, res):
                args["gbind"] += 1
            elif g is None and not reads(cur[0], res):
                args["unused"] += 1
            else:
                args["risk"] += 1
                risks.append(f"{fname}: `{text}`: neither the body nor a ghost after the call "
                             f"writes the result {res}")
        owed.clear()

    def ghost_binds(g):
        k = g[0]
        if k == "seq":
            ghost_binds(g[1])
            ghost_binds(g[2])
        elif k == "assign":
            pending[g[1]] = g[2]

    def walk(s, fname):
        k = s[0]
        if owed and k not in ("seq", "block", "ghost", "skip"):
            settle()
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
            settle(s[1])
            ghost_binds(s[1])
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
        binds = dict(pending)
        pending.clear()
        if not m:
            c["text"] += 1
            texts.append(f"{fname}: `{text}`")
            found.append(("text", (listing, fname, text)))
            return
        c["call"] += 1
        res, callee, a = m.group(1), m.group(2), split_args(m.group(3))
        params = callees.get(callee)
        src = "emitted"
        if params is None:
            params = c_params(callee)
            src = "C prototype"
        if res and not res.startswith("*") and "." not in res and "->" not in res:
            if (listing, fname, res, text) in READ:
                args["read"] += 1
                readings.append(f"{fname}: `{text}`: the result {res}: {READ[(listing, fname, res, text)]}")
                found.append(("read", (listing, fname, res, text)))
            elif not writes(body, res):
                owed.append((res, fname, text))
        if params is None:
            unknown.append(f"{fname}: `{text}`")
            found.append(("unknown", (listing, fname, text)))
            args["unread"] += 1
            return
        if params and params[-1] == "...":
            params = params[:-1]
            a = a[:len(params)]
        if len(params) != len(a):
            unknown.append(f"{fname}: `{text}`: {len(a)} arguments, {callee}'s prototype {len(params)}")
            found.append(("unknown", (listing, fname, text)))
            args["unread"] += 1
            return
        for p, x in zip(params, a):
            if x == p or x == "&" + p:
                args["name"] += 1
                continue
            fa = first_access(body, p)
            if (callee, p) in LOCKID:
                args["lock"] += 1
            elif p in binds:
                g = binds[p]
                if g[0] == "var" and g[1] == x:
                    args["gbind"] += 1
                elif g[0] == "var" and g[1] != x:
                    args["risk"] += 1
                    risks.append(f"{fname}: `{text}`: a ghost binds {p} to the local {g[1]}, "
                                 f"the text passes `{x}`")
                else:
                    args["gbind"] += 1
                    readings.append(f"{fname}: `{text}`: {p} <- {x}: a ghost binds it to {json.dumps(g)}")
            elif (listing, fname, p, text) in READ:
                args["read"] += 1
                readings.append(f"{fname}: `{text}`: {p} <- {x}: {READ[(listing, fname, p, text)]}")
                found.append(("read", (listing, fname, p, text)))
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
        cur[0] = f["body"]
        walk(f["body"], f["name"])
        settle()
        if f["ret"] is not None:
            r = f["ret"]
            if not (r[0] == "expr" and r[1][0] == "var"):
                rets.append(f"{f['name']}: returns {json.dumps(r[1])}")
            syms(r[1], syml)
    return dict(counts=c, args=args, risks=risks, prims=sorted(set(prims)),
                readings=readings, rets=rets, syms=sorted(syml), texts=texts, unknown=unknown,
                found=found)


def check_syms(row):
    """Compile, for the host, each `.sym` of a listing as a static
    assertion under its emitted file's includes: the macro's value is
    the model's. Answers (agree, differ, not constant) lists."""
    em = row["emitted"].split(" ")[0]
    path = os.path.join(ROOT, em)
    if not os.path.exists(path) or not em.endswith(".c"):
        return None
    inc = [l for l in open(path).read().splitlines() if l.startswith("#include")]
    syms = [(n, v) for n, v in row["syms"]]
    body = "\n".join(inc) + "\n" + "\n".join(
        f'_Static_assert((unsigned long long)({n}) == {v}ULL, "census {i}");'
        for i, (n, v) in enumerate(syms)) + "\n"
    with tempfile.NamedTemporaryFile("w", suffix=".c", delete=False) as t:
        t.write(body)
        name = t.name
    r = subprocess.run([os.environ.get("HOSTCC", "cc"), "-std=gnu11", "-fsyntax-only", "-w",
                        "-I", ROOT, name], capture_output=True, text=True)
    os.unlink(name)
    differ, odd = set(), set()
    for l in r.stderr.splitlines():
        m = re.match(r".*?:(\d+):\d+: error: (.*)", l)
        if not m:
            continue
        k = int(m.group(1)) - len(inc) - 1
        if not 0 <= k < len(syms):
            continue
        (differ if "static assertion failed" in m.group(2) else odd).add(k)
    agree = [syms[i] for i in range(len(syms)) if i not in differ and i not in odd]
    return agree, [syms[i] for i in sorted(differ)], [syms[i] for i in sorted(odd - differ)]


CACHE = os.path.join(ROOT, "build", "census")


def olean_of(path_or_module):
    """The .olean of a generator's path or a module's name."""
    m = path_or_module
    if m.endswith(".lean"):
        m = m[:-5]
    return os.path.join(OLEAN, m.replace(".", "/") + ".olean")


def cached(name, deps, make):
    """make()'s (dump, err), kept in build/census/NAME.json while it
    is newer than every one of deps (a missing dep: never kept)."""
    f = os.path.join(CACHE, name + ".json")
    try:
        t = os.path.getmtime(f)
        if all(os.path.getmtime(d) < t for d in deps):
            return json.load(open(f)), None
    except (OSError, ValueError):
        pass
    d, err = make()
    if d is not None and all(os.path.exists(x) for x in deps):
        os.makedirs(CACHE, exist_ok=True)
        json.dump(d, open(f + ".tmp", "w"))
        os.replace(f + ".tmp", f)
    return d, err


def main():
    argv = sys.argv[1:]
    out_json = None
    only = None
    check = "--check" in argv
    if "--json" in argv:
        i = argv.index("--json")
        out_json = argv[i + 1]
        del argv[i:i + 2]
    if "--only" in argv:
        i = argv.index("--only")
        only = set(argv[i + 1:])
    rows = []
    dumps = {}
    jobs = []
    for exe, path, emitted in generators():
        if only and exe not in only:
            continue
        if "import model.Print" not in open(os.path.join(ROOT, path)).read():
            rows.append(dict(listing=exe, path=path, emitted=emitted, error="own printer"))
            continue
        deps = [os.path.join(ROOT, path), olean_of(path), DUMP]
        jobs.append((exe, path, emitted, deps, lambda path=path: dump_generator(path)))
    for name, module, fns, ctx, emitted in EXTRA:
        if only and name not in only:
            continue
        deps = [olean_of(module), DUMP]
        jobs.append((name, module, emitted, deps,
                     lambda module=module, fns=fns, ctx=ctx: dump_extra(module, fns, ctx)))
    from concurrent.futures import ThreadPoolExecutor
    workers = max(1, int(os.environ.get("LEAN_THREADS")
                         or os.environ.get("LEAN_NUM_THREADS") or "2"))
    with ThreadPoolExecutor(workers) as pool:
        got = list(pool.map(lambda j: cached(j[0], j[3], j[4]), jobs))
    for (name, path, emitted, _, _), (d, err) in zip(jobs, got):
        if d is None:
            rows.append(dict(listing=name, path=path, emitted=emitted, error=err))
            print(f"{name}: {err.splitlines()[0] if err else err}", file=sys.stderr)
            continue
        dumps[name] = (path, emitted, d)
    callees = {}
    for _, (_, _, d) in dumps.items():
        for f in d["fns"]:
            callees.setdefault(f["name"], [pname(p) for p in split_args(f["params"])
                                           if p and p != "void"])
    for name, (path, emitted, d) in dumps.items():
        r = classify(name, d["fns"], callees)
        r.update(listing=name, path=path, emitted=emitted,
                 fns=[f["name"] for f in d["fns"]], spell=d["spell"])
        rows.append(r)
    if "--syms" in argv or check:
        for r in rows:
            if "error" not in r:
                r["symcheck"] = check_syms(r)
    if out_json:
        json.dump(rows, open(out_json, "w"), indent=1)
    if check:
        sys.exit(check_allow(rows, only))
    report(rows)


def check_allow(rows, only):
    """--check: every at-risk instruction is allowed, every entry is
    found, no RISK, every generator read. 0 or 1, and what to do."""
    found = {}
    bad = list(ALLOW_ERRS)
    for r in rows:
        if "error" in r:
            if r["error"] != "own printer":
                bad.append(f"{r['listing']}: the census cannot read it: "
                           f"{(r['error'] or '').strip().splitlines()[-1:]}")
            continue
        for x in r["risks"]:
            bad.append(f"RISK {r['listing']} {x}")
        for k in r["found"]:
            found[k] = found.get(k, 0) + 1
        sc = r.get("symcheck")
        if sc:
            for n, v in sc[1]:
                found[("sym", (r["listing"], n, v))] = 1
    listed = {r["listing"] for r in rows}
    for k in sorted(found, key=str):
        if k not in ALLOWED:
            bad.append("not allowed: " + entry_line(k))
    for k in sorted(ALLOWED, key=str):
        if k not in found and (not only or k[1][0] in listed):
            bad.append("stale (matches nothing): " + entry_line(k))
    n = sum(sum(r["counts"].values()) for r in rows if "error" not in r)
    kinds = {}
    for k, c in found.items():
        kinds[k[0]] = kinds.get(k[0], 0) + c
    if bad:
        print("census: an instruction that can let a model and its C differ unseen is not in "
              "tools/census.allow, or an entry there is stale (HACKING.md, \"Rules that follow\"):")
        for b in bad:
            print("  " + b)
        return 1
    print(f"census: {len([r for r in rows if 'error' not in r])} listings, {n} instructions; "
          "the at-risk ones are those tools/census.allow names: "
          + ", ".join(f"{kinds.get(k, 0)} {k}" for k in ("read", "text", "sym", "unknown")))
    return 0


def entry_line(k):
    kind, key = k
    if kind == "read":
        return f"read {key[0]} {key[1]}: {key[2]} `{key[3]}`"
    if kind == "sym":
        return f"sym {key[0]} {key[1]} {key[2]}"
    return f"{kind} {key[0]} {key[1]}: `{key[2]}`"


def report(rows):
    keys = ("term", "call", "prim", "ghost", "text", "choose")
    akeys = ("name", "lock", "gbind", "bound", "unused", "read", "risk", "unread")
    tot = {k: 0 for k in keys + akeys}
    tot["syms"] = tot["listings"] = 0
    print(f"{'listing':18} {'emitted':30} {'instr':>5} {'term':>5} {'call':>4} {'prim':>4} "
          f"{'text':>4} {'ghost':>5} {'sym':>4}  args: name/lock/gbind/bound/unused/read/RISK/unread")
    for r in sorted(rows, key=lambda r: r.get("emitted", "")):
        em = r["emitted"].split(" ")[0]
        if "error" in r:
            first = r["error"].splitlines()[0][:50] if r["error"] else ""
            print(f"{r['listing']:18} {em:30} ({first})")
            continue
        c, a = r["counts"], r["args"]
        n = sum(c[k] for k in keys)
        print(f"{r['listing']:18} {em:30} {n:5} {c['term']:5} {c['call']:4} {c['prim']:4} "
              f"{c['text']:4} {c['ghost']:5} {len(r['syms']):4}  "
              + "/".join(str(a[k]) for k in akeys))
        for k in keys:
            tot[k] += c[k]
        for k in akeys:
            tot[k] += a[k]
        tot["syms"] += len(r["syms"])
        tot["listings"] += 1
    print("totals:", " ".join(f"{k}={v}" for k, v in tot.items()))
    if any(r.get("symcheck") for r in rows):
        ag = df = od = 0
        print("\nsymbols (a macro the C reads, a value the proofs read):")
        for r in rows:
            sc = r.get("symcheck")
            if not sc:
                continue
            ag += len(sc[0])
            df += len(sc[1])
            od += len(sc[2])
            if sc[1] or sc[2]:
                print(f"  {r['listing']}: differ " + ", ".join(f"{n}={v}" for n, v in sc[1])
                      + ("; not constant here: " + ", ".join(n for n, _ in sc[2]) if sc[2] else ""))
        print(f"  symbols agree {ag}, differ {df}, not checked {od}")
    for r in rows:
        if "error" in r:
            continue
        lines = [("RISK ", x) for x in r["risks"]] + [("read ", x) for x in r["readings"]] + \
                [("text ", x) for x in r["texts"]] + [("callee unknown ", x) for x in r["unknown"]]
        if lines:
            print(f"\n{r['listing']} ({r['emitted']}):")
            for tag, x in lines:
                print(f"  {tag} {x}")


if __name__ == "__main__":
    main()
