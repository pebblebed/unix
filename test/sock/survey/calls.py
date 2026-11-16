# Copyright 2026 Pebblebed Management Company, LLC.
# Reads a socket survey trace (strace -f, test/sock/survey/survey.rc)
# and prints the calls doc/sock-survey.md tabulates: every call of the
# socket family, and the fcntl, ioctl, poll, epoll, read and write
# family, dup, close, shutdown and clone calls on descriptors, each
# reduced (pids, addresses, buffers and lengths of data dropped) and
# counted, in the order first made. Usage: python3 -I calls.py TRACE
import re, sys

SOCK = {"socket", "socketpair", "bind", "connect", "listen", "accept", "accept4",
        "getsockname", "getpeername", "setsockopt", "getsockopt", "sendto", "recvfrom",
        "sendmsg", "recvmsg", "sendmmsg", "recvmmsg", "shutdown"}
IO = {"fcntl", "ioctl", "poll", "ppoll", "select", "pselect6", "epoll_create1",
      "epoll_ctl", "epoll_pwait", "epoll_wait", "read", "write", "readv", "writev",
      "close", "dup", "dup2", "dup3", "eventfd2", "pipe2", "clone", "clone3", "fork",
      "vfork", "sendfile", "splice", "open", "openat", "uname", "getrandom"}
CALL = re.compile(r"^(\d+\s+)?(<\.\.\. )?(\w+)(\(| resumed>)(.*)$")


def reduce(name, rest):
    s = rest
    if name not in ("open", "openat"):
        s = re.sub(r'"(?:[^"\\]|\\.)*"(\.\.\.)?', '"..."', s)    # data, not a path
    s = re.sub(r"0x[0-9a-f]{6,}", "ADDR", s)                       # pointers
    s = re.sub(r"\[\{iov_base=.*?\}\]", "[iov]", s)
    s = re.sub(r"= \d+( .*)?$", "= N", s)
    if name in ("read", "write", "readv", "writev", "sendto", "recvfrom", "sendmsg", "recvmsg"):
        s = re.sub(r", \d+\) = N", ", LEN) = N", s)
    s = re.sub(r"resumed>", "", s)
    return name + "(" + s if not rest.startswith(")") else name + s


def lines(path):
    """The trace's calls whole: a call another thread interrupted
    ("<unfinished ...>") joined to its "<... NAME resumed>" line."""
    pending = {}
    for line in open(path, errors="replace"):
        line = line.rstrip("\n")
        pid = line.split(None, 1)[0] if line[:1].isdigit() else ""
        if line.endswith("<unfinished ...>"):
            pending[pid] = line[: -len("<unfinished ...>")].rstrip()
            continue
        m = re.match(r"^(\d+\s+)<\.\.\. \w+ resumed>(.*)$", line)
        if m and pid in pending:
            line = pending.pop(pid) + m.group(2)
        yield line


def main():
    seen, order = {}, []
    for line in lines(sys.argv[1]):
        m = CALL.match(line)
        if not m or m.group(2):
            continue
        name, rest = m.group(3), m.group(5)
        if name not in SOCK and name not in IO:
            continue
        k = reduce(name, rest)
        if k not in seen:
            seen[k] = 0
            order.append(k)
        seen[k] += 1
    for k in order:
        print("%4d  %s" % (seen[k], k))


if __name__ == "__main__":
    main()
