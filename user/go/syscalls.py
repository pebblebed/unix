# Copyright 2026 Pebblebed Management Company, LLC.
# Summarize `strace -f` output (PLAN.md, n1a; doc/net-survey.md): for
# each system call, how many times it was made and the distinct
# values of the arguments that matter (flags, ops, commands), with
# the answers other than success. Usage:
#   python3 -I syscalls.py TRACE [TRACE...]
# prints one line per call: name, count, the distinct details.
import re
import sys
from collections import defaultdict

CALL = re.compile(r"^(?:\d+\s+)?(?:<\.\.\. )?([a-z_0-9]+)(?: resumed>|\()(.*)$")


def args_of(rest):
    """The top-level comma-separated arguments of a call's text."""
    out, depth, cur = [], 0, ""
    for ch in rest:
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            if depth == 0:
                break
            depth -= 1
        if ch == "," and depth == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += ch
    out.append(cur.strip())
    return out


def detail(name, a, line):
    """What of a call's arguments the survey keeps."""
    g = lambda i: a[i] if i < len(a) else "?"
    flagged = lambda s: re.sub(r"0x[0-9a-f]+", "N", s)
    if name == "mmap":
        hint = "hint" if g(0) not in ("NULL",) else "NULL"
        return f"{hint} {g(2)} {g(3)}"
    if name in ("mprotect",):
        return g(2)
    if name == "madvise":
        return g(2)
    if name == "futex":
        return g(1)
    if name == "clone":
        m = re.search(r"flags=([A-Z_|]+)", line)
        return m.group(1) if m else "?"
    if name == "clone3":
        m = re.search(r"flags=([A-Z_|]+)", line)
        return m.group(1) if m else "?"
    if name == "rt_sigaction":
        m = re.search(r"sa_flags=([A-Z_|]+)", line)
        return ("set " + m.group(1)) if m and g(1) != "NULL" else "get"
    if name == "rt_sigprocmask":
        return g(0)
    if name == "sigaltstack":
        return "set" if g(0) != "NULL" else "get"
    if name in ("epoll_ctl",):
        return g(1)
    if name in ("epoll_create1", "eventfd2", "pipe2", "timerfd_create", "signalfd4", "inotify_init1"):
        return g(1) if name == "eventfd2" else g(0)
    if name == "socket":
        return f"{g(0)} {g(1)} {g(2)}"
    if name in ("setsockopt", "getsockopt"):
        return f"{g(1)} {g(2)}"
    if name == "fcntl":
        return g(1)
    if name == "ioctl":
        return g(1).split("(")[0] if not g(1).startswith("_IOC") else g(1)
    if name in ("openat", "open"):
        p = g(1) if name == "openat" else g(0)
        return f"{p} {g(2) if name == 'openat' else g(1)}"
    if name in ("prlimit64",):
        return g(1)
    if name in ("arch_prctl", "prctl"):
        return g(0)
    if name in ("clock_gettime", "clock_nanosleep", "timer_create"):
        return g(0)
    if name in ("sendmsg", "recvmsg", "sendto", "recvfrom", "sendmmsg", "recvmmsg"):
        m = re.search(r"nlmsg_type=([A-Z_]+)", line)
        return m.group(1) if m else ""
    if name == "bind":
        m = re.search(r"sa_family=([A-Z_]+)", line)
        return m.group(1) if m else ""
    if name in ("getrandom",):
        return g(2)
    if name in ("socketpair",):
        return f"{g(0)} {g(1)}"
    return ""


def answer(line):
    m = re.search(r"= (-1 [A-Z]+|\?)", line)
    return m.group(1).replace("-1 ", "") if m else None


def main():
    calls = defaultdict(lambda: [0, defaultdict(int), defaultdict(int)])
    pending = {}
    for path in sys.argv[1:]:
        for raw in open(path, errors="replace"):
            line = raw.rstrip("\n")
            m = re.match(r"^(\d+)\s+(.*)$", line)
            pid, body = (m.group(1), m.group(2)) if m else ("0", line)
            if body.startswith("+++") or body.startswith("---"):
                continue
            if body.endswith("<unfinished ...>"):
                pending[pid] = body[: -len("<unfinished ...>")]
                continue
            r = re.match(r"^<\.\.\. ([a-z_0-9]+) resumed>(.*)$", body)
            if r:
                body = pending.pop(pid, r.group(1) + "(") + r.group(2)
            c = re.match(r"^([a-z_0-9]+)\((.*)$", body)
            if not c:
                continue
            name = c.group(1)
            a = args_of(c.group(2))
            e = calls[name]
            e[0] += 1
            d = detail(name, a, body)
            if d:
                e[1][d] += 1
            err = answer(body)
            if err and err != "?":
                e[2][err] += 1
    for name in sorted(calls):
        n, ds, errs = calls[name]
        dtext = "; ".join(f"{k} x{v}" for k, v in sorted(ds.items()))
        etext = " ".join(f"{k} x{v}" for k, v in sorted(errs.items()))
        print(f"{name:20} {n:6}  {dtext}" + (f"  [errors: {etext}]" if etext else ""))


main()
