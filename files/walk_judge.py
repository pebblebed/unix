# Copyright 2026 Pebblebed Management Company, LLC.
# files/naming.lean's `Names`, evaluated: the rules of `Resolve` (the
# count of links, the follow flag, the slash that asks for a
# directory) run over the image the judge boots, and the answers set
# against the reference kernel's lines of user/t_link.c (PLAN.md,
# F4e). The world is user/initramfs.manifest's tree (the image both
# kernels boot): one mount, the root, so `Top` and
# `Mountpoint` are trivial and `One` is "." , ".." (the parent; the
# root its own) and a name looked up. The rules here are written from
# naming.lean's text, one branch a constructor; nothing of the
# kernel's walk is read.
#
# Usage: walk_judge.py MANIFEST LINUX.txt
# LINUX.txt: the reference kernel's "t: " lines (DIFF_KEEP=dir
# test/diff/run.sh build/kernel.bin t_link leaves them in
# dir/t_link/linux.txt). Checked: every
# "names" line (stat, which follows the last link, and lstat, which
# does not: the errno, and the object or the kind arrived at), the
# two "limit" lines, faccessat's and chdir's errnos, and the stats
# after a chdir. Exit 0 when every one agrees.
import re, sys

SYMLINK_MAX = 40
NAME_MAX = 255
ENOENT, ENOTDIR, ENAMETOOLONG, ELOOP = 2, 20, 36, 40


class Node:
    def __init__(self, kind, parent, link=None):
        self.kind, self.parent, self.link, self.kids = kind, parent, link, {}


def image(manifest):
    root = Node("d", None)
    root.parent = root

    def put(path, node_of):
        parts = path.split("/")
        d = root
        for p in parts[:-1]:
            d = d.kids[p]
        d.kids[parts[-1]] = node_of(d)

    for line in open(manifest).read().splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        kind, rest = line.split(None, 1)
        if kind == "symlink":
            path, _, target = rest.partition(" ")
            put(path, lambda d: Node("l", d, target.strip(" ")))
        elif kind == "link":
            path, target = rest.split()
            t = root
            for p in target.split("/"):
                t = t.kids[p]
            put(path, lambda d: t)
        else:
            put(rest.split()[0], lambda d: Node({"dir": "d", "chr": "c"}.get(kind, "f"), d))
    return root


def comps(s):
    return [c for c in s.split("/") if c]


def one(root, cur, name):
    """`One`: a component from a vnode. An error's number, or a node."""
    if cur.kind != "d":
        return ENOTDIR
    if name == ".":
        return cur
    if name == "..":
        return cur if cur is root else cur.parent
    return cur.kids.get(name, ENOENT)


def resolve(root, cur, ws, n, f, d):
    """`Resolve`: the components in order."""
    if not ws:                                           # nil
        return ENOTDIR if d and cur.kind != "d" else cur
    w, rest = ws[0], ws[1:]
    if len(w) > NAME_MAX:                                # long_dir, long_notdir
        return ENAMETOOLONG if cur.kind == "d" else ENOTDIR
    v = one(root, cur, w)
    if isinstance(v, int):                               # fail
        return v
    if v.link is not None and (rest or f):
        if n >= SYMLINK_MAX:                             # loop
            return ELOOP
        t = v.link                                       # link
        return resolve(root, root if t.startswith("/") else cur, comps(t) + rest, n + 1, f,
                       d or (not rest and bool(comps(t)) and t.endswith("/")))
    return resolve(root, v, rest, n, f, d)               # step


def names(root, start, follow, s):
    """`Names`."""
    slash = bool(comps(s)) and s.endswith("/")
    return resolve(root, root if s.startswith("/") else start, comps(s), 0, follow or slash, slash)


def at(root, path):
    return names(root, root, True, path)


def main():
    root = image(sys.argv[1])
    linux = [l.rstrip("\n") for l in open(sys.argv[2]) if l.startswith("t: ")]
    marks = [at(root, p) for p in ["/", "/etc", "/etc/motd", "/etc/empty", "/dev", "/dev/null", "/bin", "/lnk",
                                   "/bin/hello"]]

    def landmark(v):
        return marks.index(v) + 1 if v in marks else 0

    checked = bad = 0

    def check(line, want, got):
        nonlocal checked, bad
        checked += 1
        if want != got:
            bad += 1
            print("differs: %s\n  the rules say %s" % (line, got))

    cwd = root
    for line in linux:
        m = re.match(r"t: names (\d+) (\S+): stat (-?\d+) errno (\d+) object (-?\d+); "
                     r"lstat (-?\d+) errno (\d+) kind (.)$", line)
        if m:
            i, path = int(m.group(1)), m.group(2)
            cwd = root if i < 40 else at(root, "/lnk")
            a, b = names(root, cwd, True, path), names(root, cwd, False, path)
            got = ("-1", str(a), "-1") if isinstance(a, int) else ("0", "0", str(landmark(a)))
            got += ("-1", str(b), "-") if isinstance(b, int) else ("0", "0", b.kind)
            check(line, m.groups()[2:], got)
            continue
        m = re.match(r"t: limit: open (\d+) links (\d) errno (\d+)$", line)
        if m:
            a = at(root, "/lnk/c00" if m.group(1) == "41" else "/lnk/c01")
            check(line, m.groups()[1:], ("0", str(a)) if isinstance(a, int) else ("1", "0"))
            continue
        m = re.match(r"t: faccessat (\S+) 0: (-?\d+) errno (\d+)$", line)
        if m:
            a = at(root, m.group(1))
            check(line, m.groups()[1:], ("-1", str(a)) if isinstance(a, int) else ("0", "0"))
            continue
        m = re.match(r"t: chdir (/\S+) (-?\d+) errno (\d+) cwd", line)
        if m:
            a = at(root, m.group(1))
            got = ("-1", str(a)) if isinstance(a, int) else ("0", "0") if a.kind == "d" else ("-1", str(ENOTDIR))
            check(line, m.groups()[1:], got)
            continue
        m = re.match(r"t: then stat (\S+) (-?\d+) object (-?\d+)$", line)
        if m:
            a = names(root, at(root, "/lnk/etc"), True, m.group(1))
            check(line, m.groups()[1:], ("-1", "-1") if isinstance(a, int) else ("0", str(landmark(a))))
            continue
        m = re.match(r"t: newfstatat dirfd follow (-?\d+) errno (\d+) object (-?\d+)$", line)
        if m:
            a = names(root, at(root, "/lnk"), True, "rel")
            check(line, m.groups(), ("-1", str(a), "-1") if isinstance(a, int) else ("0", "0", str(landmark(a))))
    print("%d lines checked, %d differ" % (checked, bad))
    sys.exit(1 if bad or not checked else 0)


if __name__ == "__main__":
    main()
