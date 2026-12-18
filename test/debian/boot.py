# Copyright 2026 Pebblebed Management Company, LLC.
"""Wait for PID 1 after unmount before letting the host touch the disk."""
import os
import re
import select
import subprocess
import sys
import time


def watch(vm, log, shell):
    start = time.monotonic()
    data = bytearray()
    selftest_done = False
    while True:
        remaining = None if shell else max(0, start + 600 - time.monotonic())
        if not select.select([vm.stdout], [], [], remaining)[0]:
            sys.exit("FAIL: QEMU timeout")
        chunk = os.read(vm.stdout.fileno(), 65536)
        if not chunk:
            sys.exit("FAIL: QEMU exited early")
        log.write(chunk)
        sys.stdout.buffer.write(chunk)
        sys.stdout.flush()
        data.extend(chunk.replace(b"\r", b""))
        if re.search(rb"^panic:|^unhandled", data, re.M):
            sys.exit("FAIL: kernel fault")
        # The kernel deliberately faults one thread in its ring 3 test.
        if not selftest_done and b"user: selftest ok," in data:
            selftest_done = True
            del data[:data.index(b"user: selftest ok,")]
        if selftest_done and not shell and re.search(rb"user: thread \d+ killed by ", data):
            sys.exit("FAIL: user fault")
        status = re.search(rb"^proc: pid 1 exited with status (\w+) and no parent\n", data, re.M)
        if status:
            if status[1] != b"0" or b"\nDEBIAN OK\n" not in data:
                sys.exit("FAIL: guest or shutdown")
            print(f"Guest finished in {time.monotonic() - start:.2f}s")
            return
        del data[:-4096]


shell = sys.argv[2] in ("shell", "net")
with open(sys.argv[1], "wb", buffering=0) as log, subprocess.Popen(
        sys.argv[3:], stdin=None if shell else subprocess.DEVNULL,
        stdout=subprocess.PIPE) as vm:
    try:
        watch(vm, log, shell)
    finally:
        vm.terminate()
        try:
            vm.wait(timeout=3)
        except subprocess.TimeoutExpired:
            vm.kill()
