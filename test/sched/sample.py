# Copyright 2026 Pebblebed Management Company, LLC.
# The placement sampler of test/sched/run.sh (PLAN.md, sp1): while a
# probe runs under QEMU, asks the monitor (HMP on a unix socket) for
# every vCPU's registers each PERIOD seconds and reads the serial log
# for the probe's lines "t: phase NAME" and "t: sp NAME I 0xADDR".
# A vCPU whose RSP is within SPAN bytes below a spinner's noted stack
# address, at CPL 3, is running that spinner. Prints per phase: the
# samples, and for each spinner the vCPUs it was seen on; and per
# vCPU what it ran (a spinner, user code that is no spinner, the
# kernel, halted). Usage: python3 -I sample.py SOCK SERIAL OUT
import re, socket, sys, time

PERIOD = 0.2
SPAN = 4096


def hmp(sock, cmd):
    """The reply to one command, up to the next prompt; OSError when
    QEMU has gone."""
    sock.sendall((cmd + "\n").encode())
    buf = b""
    while not buf.rstrip().endswith(b"(qemu)"):
        try:
            chunk = sock.recv(65536)
        except socket.timeout:
            continue
        if not chunk:
            raise OSError("monitor closed")
        buf += chunk
    return buf.decode(errors="replace")


def cpus(text):
    out = []
    for block in re.split(r"CPU#\d+", text)[1:]:
        rsp = re.search(r"RSP=([0-9a-f]{16})", block)
        cpl = re.search(r"CPL=(\d)", block)
        hlt = re.search(r"HLT=(\d)", block)
        rip = re.search(r"RIP=([0-9a-f]{16})", block)
        out.append((int(rsp.group(1), 16) if rsp else 0, int(cpl.group(1)) if cpl else 0,
                    int(hlt.group(1)) if hlt else 0, int(rip.group(1), 16) if rip else 0))
    return out


def main():
    path, serial, outp = sys.argv[1:4]
    for _ in range(100):
        try:
            s = socket.socket(socket.AF_UNIX)
            s.connect(path)
            break
        except OSError:
            time.sleep(0.1)
    else:
        return
    s.settimeout(2)
    try:
        hmp(s, "")
    except OSError:
        return
    phase, marks, seen = "boot", {}, {}
    pos = 0
    while True:
        try:
            log = open(serial, errors="replace").read()
        except OSError:
            log = ""
        for line in log[pos:].splitlines():
            line = line.strip("\r")
            m = re.match(r"t: phase (\S+)", line)
            if m:
                phase, marks = m.group(1), {}
            m = re.match(r"t: sp (\S+) (\d+) 0x([0-9a-f]+)", line)
            if m:
                marks[(m.group(1), int(m.group(2)))] = int(m.group(3), 16)
        pos = len(log)
        try:
            regs = cpus(hmp(s, "info registers -a"))
        except OSError:
            break
        if not regs:
            time.sleep(PERIOD)
            continue
        ph = seen.setdefault(phase, {"n": 0, "on": {}, "cpu": {}})
        ph["n"] += 1
        for c, (rsp, cpl, hlt, rip) in enumerate(regs):
            what = "halt" if hlt else ("kernel" if cpl == 0 else "user")
            if what == "kernel":
                ph.setdefault("rip", {}).setdefault(c, {}).setdefault(rip, 0)
                ph["rip"][c][rip] += 1
            if cpl == 3:
                near = [(a - rsp, k) for k, a in marks.items() if a - SPAN <= rsp <= a + 256]
                if near:
                    what = "%s%d" % min(near)[1]
                    ph["on"].setdefault(what, set()).add(c)
            ph["cpu"].setdefault(c, {}).setdefault(what, 0)
            ph["cpu"][c][what] += 1
        if phase == "done":
            break
        time.sleep(PERIOD)
    with open(outp, "w") as f:
        for name, ph in seen.items():
            spread = sorted(len(v) for v in ph["on"].values())
            used = set().union(*ph["on"].values()) if ph["on"] else set()
            f.write("phase %s samples %d spinners_seen %d vcpus_with_spinner %d per_spinner_vcpus %s\n"
                    % (name, ph["n"], len(ph["on"]), len(used), spread))
            for c in sorted(ph["cpu"]):
                f.write("  cpu%d %s\n" % (c, " ".join("%s:%d" % kv for kv in
                                                     sorted(ph["cpu"][c].items(), key=lambda kv: -kv[1]))))
                rips = sorted(ph.get("rip", {}).get(c, {}).items(), key=lambda kv: -kv[1])[:4]
                if rips:
                    f.write("    kernel rip %s\n" % " ".join("%x:%d" % kv for kv in rips))


main()
