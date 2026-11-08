# Copyright 2026 Pebblebed Management Company, LLC.
# Write the initramfs: a newc cpio archive, uncompressed, that both
# kernels boot (ours as the multiboot module files/initramfs.c mounts
# as the root; the reference Linux kernel as its initrd, with
# rdinit=/bin/NAME). The contents are a manifest of lines:
#   dir  PATH MODE
#   file PATH MODE SOURCE          (SOURCE a file on the build host)
#   text PATH MODE TEXT...         (the rest of the line, plus a newline)
#   chr  PATH MODE MAJOR MINOR
# in the order they go into the archive, parents before children.
# Usage: mkinitrd.py MANIFEST OUT.cpio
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
    manifest, out = sys.argv[1], sys.argv[2]
    data = b""
    ino = 2
    with open(manifest) as f:
        for raw in f:
            line = raw.rstrip("\n")
            if not line.strip() or line.lstrip().startswith("#"):
                continue
            kind, rest = line.split(None, 1)
            if kind == "dir":
                path, mode = rest.split()
                data += entry(path, 0o040000 | int(mode, 8), ino=ino, nlink=2)
            elif kind == "file":
                path, mode, src = rest.split()
                with open(src, "rb") as g:
                    body = g.read()
                data += entry(path, 0o100000 | int(mode, 8), body, ino=ino)
            elif kind == "text":
                path, mode, text = rest.split(None, 2)
                data += entry(path, 0o100000 | int(mode, 8), (text + "\n").encode(), ino=ino)
            elif kind == "chr":
                path, mode, major, minor = rest.split()
                data += entry(path, 0o020000 | int(mode, 8), rdev=(int(major), int(minor)), ino=ino)
            else:
                sys.exit("mkinitrd: unknown entry kind %r" % kind)
            ino += 1
    data += entry("TRAILER!!!", 0, ino=0, nlink=1)
    with open(out, "wb") as f:
        f.write(data)

if __name__ == "__main__":
    main()
