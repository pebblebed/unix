# Copyright 2026 Pebblebed Management Company, LLC.
# Write a newc cpio archive holding one static program as /init and
# the console device node, for the reference Linux kernel to boot
# with rdinit=/init (test/diff/run.sh). No compression: the kernel
# reads a plain newc image. Usage: mkinitrd.py PROGRAM OUT.cpio
import os
import sys

def entry(name, mode, body=b"", rdev=(0, 0), ino=1, nlink=1):
    hdr = ("070701" + "%08x" % ino + "%08x" % mode + "%08x" % 0 + "%08x" % 0 +
           "%08x" % nlink + "%08x" % 0 + "%08x" % len(body) +
           "%08x" % 0 + "%08x" % 0 + "%08x" % rdev[0] + "%08x" % rdev[1] +
           "%08x" % (len(name) + 1) + "%08x" % 0)
    out = hdr.encode() + name.encode() + b"\0"
    out += b"\0" * (-len(out) % 4)
    out += body
    out += b"\0" * (-len(out) % 4)
    return out

def main():
    prog, out = sys.argv[1], sys.argv[2]
    with open(prog, "rb") as f:
        body = f.read()
    data = b""
    data += entry("dev", 0o040755, ino=2, nlink=2)
    data += entry("dev/console", 0o020600, rdev=(5, 1), ino=3)
    data += entry("init", 0o100755, body, ino=4)
    data += entry("TRAILER!!!", 0, ino=0, nlink=1)
    with open(out, "wb") as f:
        f.write(data)

if __name__ == "__main__":
    main()
