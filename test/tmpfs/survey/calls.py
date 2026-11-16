# Copyright 2026 Pebblebed Management Company, LLC.
# Reads the tmpfs survey's traces (OUTDIR/<case>.st, strace -f) and
# prints, per case, every call that creates, writes, truncates,
# renames, links, removes or changes attributes, and the calls a
# program relies on beside them (lseek, getdents64, mmap of a file,
# fsync, statfs, umask), each shape once with its count: the name,
# its flags (O_, AT_, RENAME_, MAP_, SEEK_) and its answer's errno
# when it failed. Usage: python3 -I calls.py OUTDIR
import os, re, sys

WRITES = {"creat", "write", "writev", "pwrite64", "pwritev", "truncate",
          "ftruncate", "fallocate", "rename", "renameat", "renameat2",
          "link", "linkat", "symlink", "symlinkat", "unlink", "unlinkat",
          "mkdir", "mkdirat", "rmdir", "mknod", "mknodat", "chmod", "fchmod",
          "fchmodat", "fchmodat2", "chown", "fchown", "lchown", "fchownat",
          "utimensat", "utimes", "utime", "futimesat", "fsync", "fdatasync",
          "sync", "syncfs", "sendfile", "copy_file_range", "splice", "statfs",
          "fstatfs", "umask", "getdents64", "lseek", "mount", "umount2",
          "ftruncate64", "flock", "fcntl", "readlink", "readlinkat", "epoll_ctl"}
CALL = re.compile(r"^(?:\[pid\s+\d+\] |\d+\s+)?(\w+)\((.*)\)\s+=\s+(-?\w+)(?:\s+(E\w+))?")
FLAG = re.compile(r"\b(O_\w+|AT_\w+|RENAME_\w+|MAP_\w+|SEEK_\w+|F_\w+|LOCK_\w+|FD_\w+|EPOLL_CTL_\w+)\b")
PID = re.compile(r"^(\d+)\s+")


def joined(path):
    """The trace's lines with each call split by another thread's
    (<unfinished ...> and <... resumed>) put back together."""
    pending = {}
    for line in open(path, errors="replace"):
        line = line.rstrip("\n")
        m = PID.match(line)
        pid = m.group(1) if m else ""
        body = line[m.end():] if m else line
        if body.endswith("<unfinished ...>"):
            pending[pid] = body[: -len("<unfinished ...>")].rstrip()
            continue
        r = re.match(r"<\.\.\. \w+ resumed>\s?(.*)", body)
        if r and pid in pending:
            sep = "" if pending[pid].endswith(("(", " ")) else " "
            body = pending.pop(pid) + sep + r.group(1)
        yield body


def shape(name, args, ret, err):
    if name in ("open", "openat"):
        fl = [f for f in FLAG.findall(args) if f.startswith(("O_", "AT_"))]
        writing = any(f in fl for f in ("O_WRONLY", "O_RDWR", "O_CREAT", "O_TRUNC",
                                         "O_APPEND", "O_TMPFILE", "O_EXCL"))
        if not writing and "/tmp" not in args:
            return None
        return name + " " + "|".join(f for f in fl if f != "AT_FDCWD")
    if name == "mmap":
        if re.search(r",\s*-1,", args):
            return None
        return "mmap(file) " + "|".join(f for f in FLAG.findall(args) if f.startswith("MAP_"))
    if name == "fcntl":
        fl = FLAG.findall(args)
        return "fcntl " + " ".join(fl[:1]) if fl else None
    if name not in WRITES:
        return None
    if name in ("write", "writev", "pwrite64", "getdents64", "fstatfs", "readlink",
                "readlinkat", "fsync", "fdatasync", "ftruncate", "fchmod", "fchown",
                "sendfile"):
        if name == "write" and re.match(r"[12],", args):
            return None
        return name
    fl = [f for f in FLAG.findall(args) if f != "AT_FDCWD"]
    return (name + " " + "|".join(fl)).strip()


def main():
    d = sys.argv[1]
    for f in sorted(os.listdir(d)):
        if not f.endswith(".st"):
            continue
        seen, order = {}, []
        for line in joined(os.path.join(d, f)):
            m = CALL.match(line.strip())
            if not m:
                continue
            name, args, ret, err = m.groups()
            s = shape(name, args, ret, err)
            if s is None:
                continue
            if err:
                s += " -> " + err
            if s not in seen:
                seen[s] = 0
                order.append(s)
            seen[s] += 1
        print(f[:-3] + ":")
        for s in order:
            print("    %s%s" % (s, " x%d" % seen[s] if seen[s] > 1 else ""))


main()
