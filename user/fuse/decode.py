# Copyright 2026 Pebblebed Management Company, LLC.
# Reads a FUSE daemon's trace (strace -f -tt -xx, user/fuse/finit.c)
# and prints, in order, every request read from /dev/fuse and every
# reply written to it: the opcode, node, a lookup's name, INIT's
# version and flags both ways, the reply's error and length; a line
# "-- CASE" where t_fuse's marker lookup (".u1a-CASE") arrives; and at
# the end every system call made on the /dev/fuse descriptors, with
# the read buffer sizes. PLAN.md, u1a. Usage: decode.py TRACE
import re, struct, sys
from collections import Counter

OPS = {1: "LOOKUP", 2: "FORGET", 3: "GETATTR", 4: "SETATTR", 5: "READLINK",
       6: "SYMLINK", 8: "MKNOD", 9: "MKDIR", 10: "UNLINK", 11: "RMDIR",
       12: "RENAME", 13: "LINK", 14: "OPEN", 15: "READ", 16: "WRITE",
       17: "STATFS", 18: "RELEASE", 20: "FSYNC", 21: "SETXATTR",
       22: "GETXATTR", 23: "LISTXATTR", 24: "REMOVEXATTR", 25: "FLUSH",
       26: "INIT", 27: "OPENDIR", 28: "READDIR", 29: "RELEASEDIR",
       30: "FSYNCDIR", 31: "GETLK", 32: "SETLK", 33: "SETLKW", 34: "ACCESS",
       35: "CREATE", 36: "INTERRUPT", 37: "BMAP", 38: "DESTROY", 39: "IOCTL",
       40: "POLL", 41: "NOTIFY_REPLY", 42: "BATCH_FORGET", 43: "FALLOCATE",
       44: "READDIRPLUS", 45: "RENAME2", 46: "LSEEK", 47: "COPY_FILE_RANGE",
       50: "SYNCFS", 51: "TMPFILE", 52: "STATX"}
FLAGS = ["ASYNC_READ", "POSIX_LOCKS", "FILE_OPS", "ATOMIC_O_TRUNC",
         "EXPORT_SUPPORT", "BIG_WRITES", "DONT_MASK", "SPLICE_WRITE",
         "SPLICE_MOVE", "SPLICE_READ", "FLOCK_LOCKS", "HAS_IOCTL_DIR",
         "AUTO_INVAL_DATA", "DO_READDIRPLUS", "READDIRPLUS_AUTO", "ASYNC_DIO",
         "WRITEBACK_CACHE", "NO_OPEN_SUPPORT", "PARALLEL_DIROPS",
         "HANDLE_KILLPRIV", "POSIX_ACL", "ABORT_ERROR", "MAX_PAGES",
         "CACHE_SYMLINKS", "NO_OPENDIR_SUPPORT", "EXPLICIT_INVAL_DATA",
         "MAP_ALIGNMENT", "SUBMOUNTS", "HANDLE_KILLPRIV_V2", "SETXATTR_EXT",
         "INIT_EXT", "INIT_RESERVED", "SECURITY_CTX", "HAS_INODE_DAX",
         "CREATE_SUPP_GROUP", "HAS_EXPIRE_ONLY", "DIRECT_IO_ALLOW_MMAP",
         "PASSTHROUGH", "NO_EXPORT_SUPPORT", "HAS_RESEND", "ALLOW_IDMAP"]
LINE = re.compile(r"^(\d+)\s+\S+\s+(.*)$")
CALL = re.compile(r"^(\w+)\((\d+),?\s*(.*)$")
STR = re.compile(r'"((?:\\x[0-9a-f]{2})*)"')


def flags(v):
    return " ".join(FLAGS[i] for i in range(len(FLAGS)) if v >> i & 1) or "none"


def blob(text, every=False):
    ms = STR.findall(text) if every else STR.findall(text)[:1]
    return b"".join(bytes.fromhex(m.replace("\\x", "")) for m in ms)


def main():
    pending, fds, calls, sizes, ops = {}, set(), Counter(), Counter(), {}
    for raw in open(sys.argv[1], errors="replace"):
        m = LINE.match(raw.rstrip("\n"))
        if not m:
            continue
        pid, text = m.groups()
        if text.endswith("<unfinished ...>"):
            pending[pid] = text[:-len("<unfinished ...>")]
            continue
        r = re.match(r"<\.\.\. \w+ resumed>(.*)$", text)
        if r:
            text = pending.pop(pid, "") + r.group(1)
        if re.match(r"open(at)?\(", text) and b"/dev/fuse" in blob(text):
            fd = re.search(r"= (\d+)$", text)
            if fd:
                fds.add(fd.group(1))
                print("open /dev/fuse ->", fd.group(1))
            continue
        if text.startswith("mount("):
            parts = [blob(p).decode(errors="replace") for p in re.findall(r'"(?:\\x[0-9a-f]{2})*"', text)]
            fl = re.search(r'", (MS_[A-Z_|]+|0x[0-9a-f]+|0),', text)
            print("mount", parts, fl.group(1) if fl else "?", "=", text.rsplit("=", 1)[-1].strip())
            continue
        c = CALL.match(text)
        if not c or c.group(2) not in fds:
            continue
        name, rest = c.group(1), c.group(3)
        res = text.rsplit("= ", 1)[-1]
        calls[name] += 1
        if name == "read":
            sizes[rest.rsplit(",", 1)[-1].split(")")[0].strip()] += 1
            b = blob(rest)
            if len(b) < 40:
                print("read ->", res)
                continue
            ln, op, uniq, node = struct.unpack_from("<IIQQ", b)
            ops[uniq] = OPS.get(op, str(op))
            extra = ""
            if op in (1, 9, 10, 11, 35, 8):
                arg = b[40 + {1: 0, 9: 8, 10: 0, 11: 0, 35: 16, 8: 16}[op]:]
                nm = arg.split(b"\0")[0].decode(errors="replace")
                if op == 1 and nm.startswith(".u1a-"):
                    print("-- " + nm[5:])
                    ops[uniq] = "marker"
                    continue
                extra = " " + repr(nm)
            if op in (12, 45):
                arg = b[40 + (8 if op == 12 else 16):].split(b"\0")
                extra = " %r -> %r" % (arg[0].decode(errors="replace"), arg[1].decode(errors="replace") if len(arg) > 1 else "?")
            if op == 26 and len(b) >= 56:
                mj, mn, ra, fl = struct.unpack_from("<IIII", b, 40)
                fl2 = struct.unpack_from("<I", b, 56)[0] if len(b) >= 60 else 0
                extra = " %d.%d max_readahead %d flags: %s" % (mj, mn, ra, flags(fl | fl2 << 32))
            if op in (14, 27, 35) and len(b) >= 48:
                extra += " flags %#o" % struct.unpack_from("<I", b, 40)[0]
            if op in (15, 16, 28, 44) and len(b) >= 64:
                fh, off, sz = struct.unpack_from("<QQI", b, 40)
                extra += " off %d size %d" % (off, sz)
            if op == 4 and len(b) >= 48:
                extra += " valid %#x" % struct.unpack_from("<I", b, 40)[0]
            print("  %-11s node %-3d unique %d len %d%s" % (OPS.get(op, op), node, uniq, ln, extra))
        elif name in ("write", "writev"):
            b = blob(rest, name == "writev")
            if len(b) < 16:
                print(name, "->", res)
                continue
            ln, err, uniq = struct.unpack_from("<IiQ", b)
            what = ops.get(uniq, "notify" if uniq == 0 else "?")
            if what == "marker":
                continue
            extra = ""
            if what == "INIT" and len(b) >= 40:
                mj, mn, ra, fl, mb, ct, mw = struct.unpack_from("<IIIIHHI", b, 16)
                fl2 = struct.unpack_from("<I", b, 16 + 36)[0] if len(b) >= 56 else 0
                extra = " %d.%d max_write %d max_background %d flags: %s" % (mj, mn, mw, mb, flags(fl | fl2 << 32))
            print("    reply %-11s unique %d error %d len %d%s" % (what, uniq, err, ln, extra))
        else:
            print("  [%s on /dev/fuse: %s]" % (name, text[:120]))
    print("calls on /dev/fuse:", dict(calls))
    print("read buffer sizes:", dict(sizes))


if __name__ == "__main__":
    main()
