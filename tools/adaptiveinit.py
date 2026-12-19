# Copyright 2026 Pebblebed Management Company, LLC.
"""tools/adaptiveinit.py: every adaptive lock is born by ADAPTIVE_INIT.

The lending record is two words of the lock (concurrency/adaptive.h:
inheritor, epri), and its theorems begin from a lock that lends to
nobody (concurrency/lend.lean's initial state). A lock whose
inheritor word held anything else at its first release would give
back a level nobody lent, into the counts of whatever that word
names; and since the hand-off switch (Linear PEB-1144) a lock whose
gate word named a thread at birth would be held by nobody who ever
frees it. ADAPTIVE_INIT is the one text that writes the right record;
this check, a step of every `make` since the lending switch (Linear
PEB-1099), reads the kernel's C for it. No run-time test stands in
its place: a lock's words are all valid values, so a test in the
lock could not tell a record never written from a real one.

What it reads: every .c and .h file of the tree outside user/,
test/, tools/ and build/, with comments and string literals blanked.

What it checks.

  - An object of type `struct adaptive` (a definition at file
    scope, static or not) has the initialiser ADAPTIVE_INIT(CLASS),
    and every `extern struct adaptive NAME;` has one such
    definition.
  - A member `struct adaptive M;` of a `struct T` has exactly one
    construction in the tree: a statement
        V->M = (struct adaptive)ADAPTIVE_INIT(CLASS);
    in a function where V is declared `struct T *V` (the nearest
    declaration of V above the statement, in that file).
  - Every adaptive lock class is used by one declaration, unless
    shared in `SHARED_CLASSES` with the exact declarations that share
    it and the argument on record that they never nest (PEB-1118); a
    stale entry there fails too.
  - Nothing else makes or writes a lock: no other use of
    ADAPTIVE_INIT, no other `(struct adaptive)` compound literal, no
    `struct adaptive` local, parameter, array or return by value,
    and no text outside concurrency/lend.c and
    concurrency/gatelock2.c that names a member `inheritor`.

What a passing run does NOT show.

  - That the construction runs before the lock's first acquire, or
    at every birth of the record that holds it: one statement
    exists in a function that has a pointer of the right type; that
    the allocator's every path reaches it is each allocator's text,
    read (they are the trusted *_alloc.c files of
    arch/x86_64/INVARIANTS.md).
  - That a record holding a lock is not written whole afterwards (a
    memset or a struct assignment of the record), nor that a lock is
    free and lends to nobody when its record is freed: a C type
    checker would be needed for the first, and the second is the
    kernel's "a lock dies by reading" (concurrency/INVARIANTS.md,
    "Priority is lent").
  - That CLASS is the lock's row of concurrency/LOCKORDER (only that
    classes shared across declarations are allow-listed).
  - The type of V is read from the text, not from a compiler: a
    shadowing declaration or a macro that hides one would mislead
    it.

Its one line when it passes:

  adaptiveinit: N adaptive locks (K objects, M members of J
  structs), each constructed once by ADAPTIVE_INIT; no other text
  makes a lock or names its lending record

Usage: python3 -I tools/adaptiveinit.py
"""

import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SKIP = {"user", "test", "tools", "build", ".lake", ".git"}
RECORD_OWNERS = {"concurrency/lend.c", "concurrency/gatelock2.c"}
HEADER = "concurrency/adaptive.h"

# Classes intentionally shared by more than one adaptive lock
# declaration: class -> (exact set of declaration labels, argument on
# record that they never nest; concurrency/LOCKORDER, PEB-1118). Any
# other shared class, any change to the sharer set, or a stale entry
# here fails the check.
SHARED_CLASSES = {
    "ADAPTIVE_FUSE": (
        {"wb_lock", "struct fuse_nodes::lock"},
        "concurrency/LOCKORDER (files 6): FIFO operations take no table lock. "
        "Only the writing owner enqueues, outside table and page locks.",
    ),
    "ADAPTIVE_TMPNODE": (
        {"struct inode::page_lock", "struct tmpfs_node::lock", "struct fuse_node::page_lock"},
        "concurrency/LOCKORDER (files 7): each cache operation takes one object lock. "
        "Fork reservations release it before visiting the next object. Sweeps drop it before mm.",
    ),
    "ADAPTIVE_FILE": (
        {"struct file::pos_lock", "struct pipe::call", "fifo_lock", "struct tmpfs::mutation"},
        "concurrency/LOCKORDER (files 2): a pipe's file carries FILE_STREAM, so pos_lock "
        "(files/calls.c:101) skips it; local sockets' tx_get/tx_shut (files/unix_glue.c:293,305) "
        "acquire s->self->pos_lock only around pointer load/clear and file_get, never calling pipe::call. "
        "fifo_lock protects attachment in open and release, outside all file I/O. "
        "tmpfs::mutation covers namespace operations and metadata changes only, "
        "outside file position, pipe and FIFO sections.",
    ),
    "ADAPTIVE_DEMO": (
        {"demo_lock", "inv_lock"},
        "concurrency/LOCKORDER (arch 0): boot exercises (arch/x86_64/boot/start.c:73,588); "
        "each is held only around a spin/store with no nested lock acquire.",
    ),
}


def blank(text):
    """Comments and string literals replaced by spaces, newlines kept."""
    out = []
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if text.startswith("/*", i):
            j = text.find("*/", i + 2)
            j = n if j < 0 else j + 2
            out.append(re.sub(r"[^\n]", " ", text[i:j]))
            i = j
        elif text.startswith("//", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif c == '"' or c == "'":
            j = i + 1
            while j < n and text[j] != c:
                j += 2 if text[j] == "\\" else 1
            out.append(c + " " * (j - i - 1) + c)
            i = j + 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def sources():
    files = {}
    for d, ds, fs in os.walk(ROOT):
        ds[:] = sorted(x for x in ds if not (d == ROOT and x in SKIP) and x not in (".lake", ".git"))
        for f in sorted(fs):
            if f.endswith((".c", ".h")):
                rel = os.path.relpath(os.path.join(d, f), ROOT)
                files[rel] = blank(open(os.path.join(d, f), encoding="utf-8").read())
    return files


def line_of(text, pos):
    return text.count("\n", 0, pos) + 1


def main():
    files = sources()
    bad = []
    if HEADER not in files or "struct adaptive" not in files[HEADER]:
        print(f"adaptiveinit: FAIL: {HEADER} does not define struct adaptive: nothing was read")
        sys.exit(1)
    objects = {}      # name -> (file, line, class)
    externs = {}      # name -> (file, line)
    members = {}      # (struct, member) -> (file, line)
    builds = {}       # (struct, member) -> [(file, line, class)]
    accounted = set() # (file, pos) of each `struct adaptive` and ADAPTIVE_INIT the rules explain

    for f, t in files.items():
        # The lock's own type and constructor.
        if f == HEADER:
            for m in re.finditer(r"struct adaptive\s*\{|(?<=#define )ADAPTIVE_INIT\b", t):
                accounted.add((f, m.start()))
        # Pointers, forward declarations.
        for m in re.finditer(r"struct adaptive\s*(\*|;)", t):
            accounted.add((f, m.start()))
        # Objects at file scope.
        for m in re.finditer(r"^(static\s+)?struct adaptive\s+(\w+)\s*=\s*ADAPTIVE_INIT\((\w+)\)\s*;", t, re.M):
            if m.group(2) in objects:
                bad.append(f"{f}:{line_of(t, m.start())}: {m.group(2)} is defined twice")
            objects[m.group(2)] = (f, line_of(t, m.start()), m.group(3))
            accounted.add((f, m.start() + (len(m.group(1)) if m.group(1) else 0)))
            accounted.add((f, m.start() + m.group(0).index("ADAPTIVE_INIT")))
        for m in re.finditer(r"^extern\s+struct adaptive\s+(\w+)\s*;", t, re.M):
            externs.setdefault(m.group(1), (f, line_of(t, m.start())))
            accounted.add((f, m.start() + m.group(0).index("struct adaptive")))
        # Members: `struct adaptive M;` at depth one of a `struct T {`.
        for sm in re.finditer(r"^struct (\w+)\s*\{", t, re.M):
            depth, i = 1, sm.end()
            while i < len(t) and depth:
                depth += {"{": 1, "}": -1}.get(t[i], 0)
                i += 1
            for m in re.finditer(r"struct adaptive\s+(\w+)\s*;", t[sm.end():i]):
                key = (sm.group(1), m.group(1))
                if key in members:
                    bad.append(f"{f}:{line_of(t, sm.end() + m.start())}: struct {key[0]} member {key[1]} is declared twice")
                members[key] = (f, line_of(t, sm.end() + m.start()))
                accounted.add((f, sm.end() + m.start()))
        # Constructions of a member.
        for m in re.finditer(r"\b(\w+)->(\w+)\s*=\s*\(struct adaptive\)\s*ADAPTIVE_INIT\((\w+)\)\s*;", t):
            v = m.group(1)
            decl = None
            for d in re.finditer(r"struct (\w+)\s*\*\s*(?:const\s+)?" + re.escape(v) + r"\b", t[:m.start()]):
                decl = d.group(1)
            where = f"{f}:{line_of(t, m.start())}"
            if decl is None:
                bad.append(f"{where}: {v}->{m.group(2)} is constructed and no `struct T *{v}` is declared above it")
            else:
                builds.setdefault((decl, m.group(2)), []).append((f, line_of(t, m.start()), m.group(3)))
            accounted.add((f, m.start() + m.group(0).index("struct adaptive")))
            accounted.add((f, m.start() + m.group(0).index("ADAPTIVE_INIT")))

    for name, (f, ln) in sorted(externs.items()):
        if name not in objects:
            bad.append(f"{f}:{ln}: extern struct adaptive {name} has no definition with ADAPTIVE_INIT")
    for key, (f, ln) in sorted(members.items()):
        got = builds.get(key, [])
        if len(got) != 1:
            sites = ", ".join(f"{a}:{b}" for a, b, _ in got) or "none"
            bad.append(f"{f}:{ln}: struct {key[0]} member {key[1]} wants exactly one construction "
                       f"`V->{key[1]} = (struct adaptive)ADAPTIVE_INIT(CLASS);` with V a `struct {key[0]} *`; found {sites}")
    for key, got in sorted(builds.items()):
        if key not in members:
            for a, b, _ in got:
                bad.append(f"{a}:{b}: constructs member {key[1]} of struct {key[0]}, which declares no such lock")

    # Nothing else.
    for f, t in files.items():
        for m in re.finditer(r"struct adaptive\b|\bADAPTIVE_INIT\b", t):
            if (f, m.start()) not in accounted:
                ln = line_of(t, m.start())
                text = t.split("\n")[ln - 1].strip()
                bad.append(f"{f}:{ln}: `{m.group(0)}` here is none of: a pointer, a file-scope object with "
                           f"ADAPTIVE_INIT, a struct's member, a member's construction: {text}")
        if f not in RECORD_OWNERS:
            for m in re.finditer(r"(->|\.)\s*inheritor\b", t):
                bad.append(f"{f}:{line_of(t, m.start())}: names a member `inheritor`; the lending record is written "
                           f"by concurrency/lend.c alone and read there and in gatelock2.c")

    # Shared classes: any class used by more than one declaration must
    # match SHARED_CLASSES with a non-empty argument, and every entry
    # in SHARED_CLASSES must still be shared by that exact set.
    by_class = {}
    for name, (f, ln, cls) in sorted(objects.items()):
        by_class.setdefault(cls, []).append((name, f, ln))
    for (st, mem), got in sorted(builds.items()):
        if len(got) == 1:
            f, ln, cls = got[0]
            by_class.setdefault(cls, []).append((f"struct {st}::{mem}", f, ln))
    for cls, (allow_decls, reason) in sorted(SHARED_CLASSES.items()):
        if not reason or not reason.strip():
            bad.append(f"SHARED_CLASSES[{cls}] has no argument")
        got = by_class.get(cls, [])
        got_decls = {d for d, _, _ in got}
        if len(got) < 2:
            bad.append(f"SHARED_CLASSES[{cls}] is stale: used by {len(got)} declaration(s)")
        elif got_decls != allow_decls:
            bad.append(f"SHARED_CLASSES[{cls}] names {sorted(allow_decls)}, found {sorted(got_decls)}")
    for cls, got in sorted(by_class.items()):
        if len(got) > 1 and cls not in SHARED_CLASSES:
            where = ", ".join(f"{d} ({f}:{ln})" for d, f, ln in got)
            bad.append(f"class {cls} is shared by {len(got)} declarations without an entry in "
                       f"SHARED_CLASSES: {where}")

    if bad:
        for b in bad:
            print("adaptiveinit: FAIL: " + b)
        sys.exit(1)
    structs = len({k[0] for k in members})
    shared = len(SHARED_CLASSES)
    print(f"adaptiveinit: {len(objects) + len(members)} adaptive locks ({len(objects)} objects, {len(members)} "
          f"members of {structs} structs; {len(by_class)} classes, {shared} allow-listed shared), "
          f"each constructed once by ADAPTIVE_INIT; no other text makes a lock or names its lending record")


if __name__ == "__main__":
    main()
