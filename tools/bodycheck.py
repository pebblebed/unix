# Copyright 2026 Pebblebed Management Company, LLC.
"""tools/bodycheck.py: is every body a generator prints a body a
program calls?

A `*_gen.lean` prints C from `Fn` records, each with a `body`, a
term of model/Lang.lean. The proofs are of programs: a module's
`prog`, the compiled form of a test that calls bodies. Nothing in
Lean says the two are the same term, and since PEB-1127 the sleep
queues' requeue was printed from one and proved of another
(PEB-1145). This asks it of every generator that prints through
model/Print.lean:

  for each function the generator's `main` hands to `Model.emit`,
  the body's code, compiled as a called body is and moved to some
  pc, is a contiguous stretch of a program of the generator's
  module.

A program is a closed constant of type `List Instr` outside model/
(a module's `prog`, a literal, a statement compiled alone), or a
program with one parameter (`prog cap`) at a constant of its
namespace. The module is what the generator imports and the files
beside it that carry its name (`x_gen.lean`: `x.lean` and
`x_*.lean`), where the build made them.

It runs a copy of the generator, as tools/census.py does, with
those imports added, the text of tools/bodycheck/Check.lean pasted
after them and `Model.emit` replaced; the copy's `main` says, for
each function, the first program and pc that hold its body, or
none. Every function is printed with its answer, each run.

What it does not say. Which theorems are of the program found: a
body in some program of its module passes, whatever is proved of
that program, or nothing. That a body listed in the allow file is
proved: its line there gives the reason it is in no program, read
by a person, not checked. That the printed C says what the term
does: that is the printer's, and the census's for the call texts.
A body of no instructions (`skip`) stands everywhere and is
reported as `empty`, not as called; a body of one or two can stand
in a program by chance, and the pc printed is there to be read. The three generators with a
printer of their own are not read.

Usage: python3 -I tools/bodycheck.py [--check] [-q] [--only gen ...]
It needs the build's .olean files and runs `lean` with LEAN_PATH
set, not lake. A generator's answer is kept in build/bodycheck/ and
made again when its .olean, its source or Check.lean is newer.

--check (the build's): fails when a function's body is in no
program and the function is not in tools/bodycheck.allow with its
reason, when an entry there matches nothing or matches a function
whose body is found (stale), or when a generator cannot be read.
An entry is `GENERATOR FUNCTION reason`, the reason one line;
FUNCTION `*` is every function of the generator in no program.
-q prints the failures and the count only.
"""

import json
import os
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tools"))
import census as C  # noqa: E402  (its list of generators, its lean environment)

CHECK = os.path.join(ROOT, "tools", "bodycheck", "Check.lean")
ALLOW = os.path.join(ROOT, "tools", "bodycheck.allow")
CACHE = os.path.join(ROOT, "build", "bodycheck")
CALL = "BodyCheck.emitCheck bodycheck_progs%"


def load_allow():
    """(generator, function) -> reason, and the parse errors."""
    out, errs = {}, []
    if not os.path.exists(ALLOW):
        return out, []
    for i, l in enumerate(open(ALLOW).read().splitlines(), 1):
        if not l.strip() or l.startswith("#"):
            continue
        m = re.match(r"^(\S+) (\S+) (\S.*)$", l)
        if not m:
            errs.append(f"bodycheck.allow:{i}: not an entry: {l}")
        elif (m.group(1), m.group(2)) in out:
            errs.append(f"bodycheck.allow:{i}: listed twice: {l}")
        else:
            out[(m.group(1), m.group(2))] = m.group(3)
    return out, errs


def beside(path, imports=""):
    """The built modules beside the generator that carry its name
    and that it does not import."""
    d, stem = os.path.dirname(path), os.path.basename(path)[:-len("_gen.lean")]
    out = []
    for f in sorted(os.listdir(os.path.join(ROOT, d))):
        if not f.endswith(".lean") or f.endswith("_gen.lean"):
            continue
        if f[:-5] != stem and not f.startswith(stem + "_"):
            continue
        mod = os.path.join(d, f[:-5]).replace(os.sep, ".")
        if os.path.exists(os.path.join(C.OLEAN, d, f[:-5] + ".olean")) and \
                not re.search(rf"^import {re.escape(mod)}$", imports, flags=re.M):
            out.append(mod)
    return out


def run_generator(path, more=True):
    """(the copy's answer, None) or (None, why not). With the modules
    beside it; if the copy does not elaborate with them (a name of
    theirs it did not expect), without."""
    src = open(os.path.join(ROOT, path)).read()
    if "import model.Print" not in src:
        return None, "own printer"
    imports, rest = C.split_imports(src)
    extra = beside(path, imports) if more else []
    imports = imports.rstrip("\n") + "".join(f"\nimport {m}" for m in extra)
    if "Model.emit" in rest[rest.find("def main"):]:
        rest = rest.replace("Model.emit", CALL)
    elif "fnText" in rest:
        # files/fuse_reply_gen.lean prints each function in a context
        # of its own; the functions are `fns`' second components.
        rest = re.sub(r"IO\.print header\n(.|\n)*\Z",
                      f"IO.print ({CALL} (ctxFor \"fuse_rattr\") \"\" (fns.map (·.2)))\n", rest)
    else:
        return None, "main not understood"
    text = "import Lean\n" + imports + "\n" + open(CHECK).read() + "\n" + rest + "\n#eval main\n"
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as t:
        t.write(text)
        name = t.name
    try:
        r = subprocess.run(["lean", "--memory=8192", "-DautoImplicit=false", "-j", "1", name], capture_output=True, text=True,
                           env=C.lean_env(), cwd=ROOT, timeout=1800)
    finally:
        os.unlink(name)
    for line in r.stdout.splitlines():
        if line.startswith("BODYCHECK "):
            got = json.loads(line[len("BODYCHECK "):])
            got["beside"] = extra
            return got, None
    if extra:
        return run_generator(path, more=False)
    return None, (r.stdout + r.stderr)[-2000:]


def cached(exe, path):
    os.makedirs(CACHE, exist_ok=True)
    f = os.path.join(CACHE, exe + ".json")
    olean = os.path.join(C.OLEAN, path[:-5] + ".olean")
    deps = [os.path.join(ROOT, path), CHECK, os.path.abspath(__file__)] + ([olean] if os.path.exists(olean) else [])
    deps += [os.path.join(C.OLEAN, m.replace(".", os.sep) + ".olean") for m in beside(path)]
    if os.path.exists(f) and all(os.path.getmtime(d) < os.path.getmtime(f) for d in deps):
        return json.load(open(f))
    got, err = run_generator(path)
    out = {"got": got, "err": err}
    if got is not None or err == "own printer":
        json.dump(out, open(f, "w"))
    return out


def main():
    args = sys.argv[1:]
    check, verbose = "--check" in args, "-q" not in args
    only = args[args.index("--only") + 1:] if "--only" in args else None
    gens = [g for g in C.generators() if only is None or g[0] in only]
    from concurrent.futures import ThreadPoolExecutor
    workers = max(1, int(os.environ.get("LEAN_NUM_THREADS", os.environ.get("LEAN_THREADS", "2"))))
    with ThreadPoolExecutor(workers) as pool:
        res = list(pool.map(lambda g: cached(g[0], g[1]), gens))
    allow, errs = load_allow()
    used, nfn, ncalled, nempty, nallowed, ngen, own = set(), 0, 0, 0, 0, 0, []
    for (exe, path, emitted), r in zip(gens, res):
        if r["got"] is None:
            if r["err"] == "own printer":
                own.append(exe)
            else:
                errs.append(f"{path}: cannot be read: {r['err']}")
            continue
        ngen += 1
        for f in r["got"]["fns"]:
            nfn += 1
            key = (exe, f["name"]) if (exe, f["name"]) in allow else (exe, "*")
            if f["at"] is not None and f["size"] > 0:
                ncalled += 1
                if (exe, f["name"]) in allow:
                    errs.append(f"bodycheck.allow: stale, {exe} {f['name']} is called: "
                                f"{f['at'][0]} at pc {f['at'][1]}")
                if verbose:
                    print(f"  {exe} {f['name']}: {f['size']} instructions, {f['at'][0]} at pc {f['at'][1]}")
            elif f["size"] == 0:
                nempty += 1
                if verbose:
                    print(f"  {exe} {f['name']}: empty")
            elif key in allow:
                nallowed += 1
                used.add(key)
                if verbose:
                    print(f"  {exe} {f['name']}: in no program; allowed: {allow[key]}")
            else:
                errs.append(f"{path}: {f['name']} ({emitted}): its body, {f['size']} instructions, "
                            f"is in none of the {r['got']['progs']} programs of its module")
    for key in allow:
        if key not in used and (only is None or key[0] in only):
            if not any(e.startswith("bodycheck.allow: stale") and f"{key[0]} {key[1]} " in e for e in errs):
                errs.append(f"bodycheck.allow: stale, matches no function in no program: {key[0]} {key[1]}")
    for e in errs:
        print(e)
    print(f"bodycheck: {ngen} generators through model/Print.lean, {nfn} functions printed: "
          f"{ncalled} bodies called by a program of their module, {nempty} empty, "
          f"{nallowed} in no program and listed with a reason, "
          f"{len([e for e in errs if ' is in none of ' in e])} in no program and not listed; "
          f"{len(own)} generators with a printer of their own, not read{' (' + ', '.join(own) + ')' if own else ''}")
    if check and errs:
        sys.exit(1)


if __name__ == "__main__":
    main()
