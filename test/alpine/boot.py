# Copyright 2026 Pebblebed Management Company, LLC.
"""Watch the serial console until Punix reports the exit of PID 1."""
import os
import re
import select
import subprocess
import sys
import time


def boot(vm, log):
    deadline = time.monotonic() + 300
    data = bytearray()
    while True:
        remaining = deadline - time.monotonic()
        if remaining <= 0 or not select.select([vm.stdout], [], [], remaining)[0]:
            sys.exit("FAIL: QEMU timeout")
        chunk = os.read(vm.stdout.fileno(), 65536)
        if not chunk:
            sys.exit("FAIL: QEMU exited early")
        log.write(chunk)
        sys.stdout.buffer.write(chunk)
        sys.stdout.flush()
        data.extend(chunk.replace(b"\r", b""))
        if re.search(rb"panic:|unhandled|halt", data):
            sys.exit("FAIL: kernel fault")
        # Punix deliberately faults one thread in its ring 3 selftest.
        if re.search(rb"user: thread \d+ killed by .*\n", data.partition(b"user: selftest ok,")[2]):
            sys.exit("FAIL: user fault")
        status = re.search(rb"proc: pid 1 exited with status (\w+) and no parent\n", data)
        if status:
            if status[1] != b"0" or b"\nALPINE OK\n" not in data:
                sys.exit("FAIL: smoke script or init exit")
            calls = re.findall(rb"syscall: (\d+) is not implemented", data)
            missing = sorted(set(map(int, calls)))
            if {25, 99, 259}.intersection(missing):
                sys.exit(f"FAIL: mremap, sysinfo or mknodat missing, ENOSYS: {missing}")
            return missing


with open(sys.argv[1], "wb") as log, subprocess.Popen(
        sys.argv[2:], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE) as vm:
    try:
        calls = boot(vm, log)
    finally:
        vm.terminate()
        try:
            vm.wait(timeout=3)
        except subprocess.TimeoutExpired:
            vm.kill()
print("PASS Alpine, ENOSYS:", calls)
