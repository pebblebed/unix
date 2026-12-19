# Copyright 2026 Pebblebed Management Company, LLC.
"""test/copy_len/run.py: the dispatcher's copy lengths, model and C.

syscall/dispatch.lean checks a user range before each call that
copies (`sites_checked`); syscall/dispatch_copy.lean's `sites` gives
that range at each site as functions of the CPU's locals, and
`range_checked` proves it inside the user half. The C the kernel
runs at the site is the call's text, a string (`left =
copy_in_scratch(p, SIGACTION_LEN)`): the base and the length the
callee is given are the text's arguments, which no proof reads
(PLAN.md, g6b; syscall/ucopy_sites.lean, `Bound`, read). This check
joins the two on executions:

  the model  .lake/build/bin/copy_len (test/copy_len/Model.lean):
             dispatch.lean's own program run by model/Sem.lean's
             execInstr under seeded choices; at each arrival at a
             site, the site's base and length from `sites`, and the
             locals the call's text names
  the C      the text's arguments, evaluated as C's uint64_t
             arithmetic with those locals and the macros' values
             from the kernel's headers (a host compile)

and fails on a site where the text's base is not the site's base or
the length the callee copies is not the site's length (more would
leave the checked range; less is a copy of another size than the
one checked, as wrong a length, if a safe one). Which
argument is the base and what length the callee copies from its
arguments is CALLEES below, one row a callee with its reason; for an
emitted body of syscall/ucopy.c the row is checked against the
body's own `u = ...; len = ...;` lines.

Sites added later are covered without a line here: the sites, their
ranges and the texts come from the terms, and a new site whose
callee has a row is checked as it lands. The check fails, naming it,
on: a site's call whose callee has no row; a call of a callee with a
row at a pc that is no site (a copy `sites` does not cover); a site
no run reached.

Usage: python3 -I test/copy_len/run.py [--model EXE] [--calls N] [--cap M] [--seed S] [-v]
       (at least N system calls, then on until every site is reached
       or M calls were made)
       [--mutate OLD NEW]   (OLD replaced by NEW in every call text:
                             to see the check fail on a drift)
Exit 0 and one line when every arrival agrees.
"""

import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
HERE = os.path.join(ROOT, "test", "copy_len")
CC = os.environ.get("HOSTCC", "cc")
M64 = (1 << 64) - 1

# callee -> (the argument that is the user base, the length the
# callee copies as a C expression of its arguments $0, $1, ..., and
# why). A length is the most the callee may copy from that base.
CALLEES = {
    "copy_in_scratch": (0, "$1", "syscall/ucopy.c, emitted: u = p; len = n"),
    "copy_out_scratch": (0, "$1", "syscall/ucopy.c, emitted: u = p; len = n"),
    "vfs_copy_in_chunk": (0, "$1", "syscall/ucopy.c, emitted: u = p; len = n"),
    "vfs_copy_out_chunk": (0, "$1", "syscall/ucopy.c, emitted: u = p; len = n"),
    "copy_out_random": (0, "$1", "syscall/ucopy.c, emitted: u = p; len = n"),
    "copy_in_word": (0, "8", "syscall/ucopy.c, emitted: u = p; len = 8"),
    "copy_out_word": (0, "4", "syscall/ucopy.c, emitted: u = p; len = 4"),
    "exec_path": (0, "EXEC_STR_MAX", "syscall/ucopy.c, emitted: a byte at a time from p, "
                  "EXEC_STR_MAX bytes at most (ucopy_sites.lean, sitePath's span)"),
    "vfs_path_in": (0, "EXEC_STR_MAX", "files/calls.c, trusted: exec_path(p)"),
    "exec_arg": (1, "EXEC_ARG_STR_MAX", "proc/exec.c, trusted: pack_str(i, w), "
                 "copy_in_str(.., w, EXEC_ARG_STR_MAX)"),
    "exec_env": (1, "EXEC_ARG_STR_MAX", "proc/exec.c, trusted: pack_str(EXEC_ARGV_MAX + j, w), "
                 "copy_in_str(.., w, EXEC_ARG_STR_MAX)"),
    "mount_type_in": (0, "EXEC_STR_MAX", "files/mountcall.c, trusted: "
                      "copy_in_str(ucopy_chunk(), p, EXEC_STR_MAX)"),
    "vfs_path2_in": (0, "EXEC_STR_MAX", "files/calls.c, trusted: "
                     "copy_in_str(ucopy_chunk(), p, EXEC_STR_MAX)"),
    "prctl_name_in": (0, "15", "proc/sys.c, trusted: copy_in_str(scratch(), p, 15)"),
    "mount_data_in": (0, "SCRATCH_LEN", "files/mountcall.c, trusted: "
                      "copy_in_str(ucopy_scratch(), p, SCRATCH_LEN)"),
    "clone_settid": (0, "4", "proc/proc.c, trusted: copy_out_word(p, tid)"),
    "copy_in_fpu": (0, "FPSTATE_LEN", "hal/fpu_image.c, trusted: fpu_image_in(img, w), "
                    "emitted, u = p; len = FPSTATE_LEN"),
    "sys_write": (1, "$2", "files/calls.c, trusted: the file layer's chunks of [p, p + n) "
                  "(files/rw.lean, copy_in_within)"),
    "sys_read": (1, "$2", "files/calls.c, trusted: the file layer's chunks of [p, p + n) "
                 "(files/rw.lean, copy_out_within)"),
    "sys_pwrite64": (1, "$2", "files/calls.c, trusted: as sys_write, at offset a3, the "
                     "position untouched (files/rw.lean, copy_in_within)"),
    "sys_pread64": (1, "$2", "files/calls.c, trusted: as sys_read, at offset a3, the "
                    "position untouched (files/rw.lean, copy_out_within)"),
    "sys_getdents64": (1, "$2", "files/calls.c, trusted: the chunks of [p, p + n)"),
    "sys_poll": (0, "POLLFD_LEN * $1", "files/calls.c, trusted: the scan's pollfds, nfds of "
                 "them (files/pollscan.lean, copy_in_within)"),
    "sys_ppoll": (0, "POLLFD_LEN * $1", "files/calls.c, trusted: as sys_poll"),
    "sock_ctl_in": (0, "$1", "files/sockcall.c, trusted: vfs_copy_in_chunk(p, k), then the "
                    "chunk into the call's control buffer"),
    "sock_ctl_out": (0, "$1", "files/sockcall.c, trusted: the control buffer into the chunk, "
                     "then vfs_copy_out_chunk(p, k)"),
    "sys_futex": (0, "4", "proc/sys.c, trusted: the word, to scheduler/sleepq.c's WAIT and CMP_REQUEUE sample"),
    "sys_set_tid_address": (0, "($0 != 0) * 4", "proc/sys.c, trusted: kept, and its word "
                            "written at exit by copy_out_word when not NULL"),
    "sys_clone": (3, "($3 != 0) * 4", "proc/proc.c, trusted: ctid kept, its word cleared "
                  "at the child's exit by copy_out_word when not NULL"),
}

# Calls at a site's pc that name no user address: they fill the
# scratch area the copy after them reads (ucopy_sites.lean, site_calls).
NOADDR = {"sys_select_get", "sys_time_left"}

CALL = re.compile(r"^\s*(?:[\w.>*-]+\s*=\s*)?(\w+)\s*\((.*)\)\s*$", re.S)
EXPR = re.compile(r"^[\w\s+*<>!=()$-]+$")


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


def parse_call(text):
    m = CALL.match(text)
    if not m:
        return None, []
    return m.group(1), split_args(m.group(2))


def ucopy_rows():
    """For each function of the emitted syscall/ucopy.c whose body sets
    `u` and `len` once: (parameters, u's expression, len's)."""
    src = open(os.path.join(ROOT, "syscall", "ucopy.c")).read()
    out = {}
    for m in re.finditer(r"^uint64_t (\w+)\(([^)]*)\)\n\{\n(.*?)^\}", src, re.M | re.S):
        fn, ps, body = m.group(1), m.group(2), m.group(3)
        us = re.findall(r"^\s*u = (.*);$", body, re.M)
        ls = re.findall(r"^\s*len = (.*);$", body, re.M)
        if len(us) == 1 and len(ls) == 1 and re.fullmatch(r"\w+", us[0]):
            names = [re.search(r"(\w+)\s*$", p).group(1) for p in ps.split(",")]
            out[fn] = (names, us[0], ls[0])
    return out


def check_rows():
    """A row of CALLEES for an emitted body agrees with the body."""
    bad = []
    for fn, (names, u, ln) in ucopy_rows().items():
        if fn not in CALLEES:
            continue
        b, l, _ = CALLEES[fn]
        sub = lambda e: re.sub(r"\b(\w+)\b",
                               lambda m: f"${names.index(m.group(1))}" if m.group(1) in names
                               else m.group(1), e)
        if sub(u) != f"${b}" or sub(ln).replace(" ", "") != l.replace(" ", ""):
            bad.append(f"CALLEES[{fn!r}] = (base ${b}, len {l}) but syscall/ucopy.c's body has "
                       f"u = {u}; len = {ln}")
    return bad


def macro_values(names):
    """Each name's value under dispatch.c's includes (and the copies'
    headers), by a host compile and run."""
    if not names:
        return {}
    inc = [l for l in open(os.path.join(ROOT, "syscall", "dispatch.c")).read().splitlines()
           if l.startswith("#include")]
    inc += ['#include "files/pollscan_prims.h"', "#include <stdio.h>"]
    body = "\n".join(inc) + "\nint main(void) {\n" + "".join(
        f'    printf("{n} %llu\\n", (unsigned long long)({n}));\n' for n in sorted(names)) + \
        "    return 0;\n}\n"
    with tempfile.TemporaryDirectory() as d:
        c = os.path.join(d, "m.c")
        exe = os.path.join(d, "m")
        open(c, "w").write(body)
        r = subprocess.run([CC, "-std=gnu11", "-w", "-I", ROOT, c, "-o", exe],
                           capture_output=True, text=True)
        if r.returncode != 0:
            sys.exit("copy_len: the macros' host compile failed:\n" + r.stderr[-2000:])
        r = subprocess.run([exe], capture_output=True, text=True)
    return {a: int(b) for a, b in (l.split() for l in r.stdout.splitlines())}


def c_eval(expr, env):
    """A C expression of uint64_t locals and constants: + - * << ==
    != and parentheses, wrapped to 64 bits as C wraps them."""
    if not EXPR.match(expr):
        raise ValueError(f"not an expression this check evaluates: {expr!r}")
    py = re.sub(r"\b([A-Za-z_]\w*)\b", lambda m: f"_v[{m.group(1)!r}]", expr)
    py = re.sub(r"\b(0x[0-9a-fA-F]+|\d+)[uUlL]*\b", r"\1", py)
    return int(eval(py, {"__builtins__": {}}, {"_v": env})) & M64


def main():
    argv = sys.argv[1:]
    model = None
    ncalls = 100000
    cap = 6000000                       # w2f's four calls: sendmsg's gather (1478) first at 3.5M
    seed = 1
    verbose = "-v" in argv
    if "--model" in argv:
        model = os.path.abspath(argv[argv.index("--model") + 1])
    if "--calls" in argv:
        ncalls = int(argv[argv.index("--calls") + 1])
    if "--cap" in argv:
        cap = int(argv[argv.index("--cap") + 1])
    if "--seed" in argv:
        seed = int(argv[argv.index("--seed") + 1])
    mutate = None
    if "--mutate" in argv:
        i = argv.index("--mutate")
        mutate = (argv[i + 1], argv[i + 2])
    bad = check_rows()
    env = dict(os.environ)
    env["LEAN_PATH"] = os.path.join(ROOT, ".lake", "build", "lib", "lean")
    env["PATH"] = os.path.expanduser("~/.elan/bin") + ":" + env.get("PATH", "")
    cmd = [model] if model else ["lean", "--run", os.path.join(HERE, "Model.lean")]
    mo = subprocess.run(cmd, input=f"seed {seed}\ncalls {ncalls}\ncap {cap}\n", capture_output=True,
                        text=True, env=env, cwd=ROOT)
    if mo.returncode != 0:
        sys.exit("copy_len: the model's run failed:\n" + (mo.stderr + mo.stdout)[-2000:])
    sites, calls, hits = {}, {}, []
    steps = syscalls = 0
    for l in mo.stdout.splitlines():
        w = l.split(" ")
        if w[0] == "site":
            sites[int(w[1])] = w[2]
        elif w[0] == "call":
            t = l.split(" ", 2)[2]
            if mutate:
                t = t.replace(*mutate)
            calls.setdefault(int(w[1]), []).append(t)
        elif w[0] == "hit":
            hits.append((int(w[1]), int(w[2]), int(w[3]),
                         {a: int(b) for a, b in (x.split("=") for x in w[4:])}))
        elif w[0] == "steps":
            steps = int(w[1])
        elif w[0] == "syscalls":
            syscalls = int(w[1])
    # The call at each site, and copies outside the sites.
    at = {}
    for pc in sorted(sites):
        texts = calls.get(pc, [])
        copy = [t for t in texts if parse_call(t)[0] in CALLEES]
        other = [t for t in texts if parse_call(t)[0] not in CALLEES and
                 parse_call(t)[0] not in NOADDR]
        if len(copy) != 1 or other:
            bad.append(f"site {pc}: calls {texts}: not one call of a callee in CALLEES "
                       f"(add the callee's row, with its reason)")
            continue
        at[pc] = copy[0]
    for pc, texts in sorted(calls.items()):
        for t in texts:
            if parse_call(t)[0] in CALLEES and pc not in sites:
                bad.append(f"pc {pc}: `{t}` copies and is no site of dispatch_copy.lean's sites")
    macros = set()
    for pc, t in at.items():
        fn, args = parse_call(t)
        b, ln, _ = CALLEES[fn]
        lsub = re.sub(r"\$(\d+)", lambda m: "(" + args[int(m.group(1))] + ")", ln)
        for e in (args[b], lsub):
            macros |= {x for x in re.findall(r"\b[A-Z_][A-Z0-9_]*\b", e)}
    mv = macro_values(macros)
    reached, equal, less, lessAt = {}, 0, 0, {}
    for pc, base, ln, loc in hits:
        if pc not in at:
            continue
        t = at[pc]
        fn, args = parse_call(t)
        bi, lexp, _ = CALLEES[fn]
        envv = dict(loc)
        envv.update(mv)                  # a macro is never a local
        try:
            cb = c_eval(args[bi], envv)
            lsub = re.sub(r"\$(\d+)", lambda m: "(" + args[int(m.group(1))] + ")", lexp)
            cl = c_eval(lsub, envv)
        except (ValueError, KeyError, SyntaxError) as e:
            bad.append(f"site {pc}: `{t}`: {e}")
            at.pop(pc)
            continue
        reached[pc] = reached.get(pc, 0) + 1
        # Group list lengths are checked before the copy. The model
        # permits arbitrary answers from the trusted preparation call.
        if loc["nr"] in (115, 116):
            expected = "copy_out_scratch" if loc["nr"] == 115 else "copy_in_scratch"
            if fn != expected or not 0 < cl <= 256:
                bad.append(f"site {pc}: invalid group copy {fn} of {cl} bytes")
        if loc["nr"] in (118, 120) and (fn != "copy_out_word" or cl != 4):
            bad.append(f"site {pc}: invalid ID copy {fn} of {cl} bytes")
        if cb != base & M64 or base > M64:
            bad.append(f"site {pc}: `{t}`: the text's base {args[bi]} = {cb:#x}, the site's "
                       f"base {base:#x} (locals {loc})")
        elif cl > ln:
            bad.append(f"site {pc}: `{t}`: the callee copies up to {lsub} = {cl}, the site's "
                       f"checked length is {ln} (locals {loc})")
        elif cl == ln:
            equal += 1
        else:
            less += 1
            lessAt[pc] = lessAt.get(pc, 0) + 1
            bad.append(f"site {pc}: `{t}`: the callee copies {lsub} = {cl}, less than the site's "
                       f"checked length {ln}: inside the range, but not the size checked "
                       f"(locals {loc})")
    for pc in sorted(sites):
        if pc in at and pc not in reached:
            bad.append(f"site {pc}: `{at[pc]}`: no run reached it (raise --calls, or a "
                       f"choice Model.lean does not make)")
    if verbose or bad:
        for pc in sorted(sites):
            print(f"  site {pc:5} {sites[pc]:3} {reached.get(pc, 0):6} {lessAt.get(pc, 0):6}  "
                  f"{at.get(pc, '?')}")
    if bad:
        print(f"copy_len: {len(bad)} differences; the first:")
        for x in bad[:20]:
            print("  " + x)
        sys.exit(1)
    print(f"dispatch.c's copy texts match dispatch.lean's checked ranges: {len(at)} sites, "
          f"{equal} arrivals, {syscalls} system calls, "
          f"{steps} model steps")


if __name__ == "__main__":
    main()
