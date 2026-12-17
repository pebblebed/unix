# Copyright 2026 Pebblebed Management Company, LLC.
# Write the initramfs: a newc cpio archive, uncompressed, that both
# kernels boot (ours as the multiboot module files/initramfs.c mounts
# as the root; the reference Linux kernel as its initrd, with
# rdinit=/bin/NAME). The contents are a manifest of lines:
#   dir  PATH MODE
#   file PATH MODE SOURCE          (SOURCE a file on the build host)
#   text PATH MODE TEXT...         (the rest of the line, plus a newline)
#   chr  PATH MODE MAJOR MINOR
#   blk  PATH MODE MAJOR MINOR
#   link PATH TARGET              (a hard link to an earlier file
#                                  entry: the same inode, one copy
#                                  of the data, on the last of them,
#                                  as cpio and the reference kernel
#                                  have it)
#   symlink PATH TARGET           (a symbolic link: mode 0120777, the
#                                  data the target's bytes with no
#                                  NUL, as cpio writes one; TARGET
#                                  the rest of the line, not empty
#                                  and at most PATH_MAX_KERNEL - 1
#                                  bytes, files/vfs.h)
# in the order they go into the archive, parents before children.
# Usage: mkinitrd.py MANIFEST OUT.cpio
import sys

LINK_TARGET_MAX = 255           # PATH_MAX_KERNEL - 1 (files/vfs.h)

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
    with open(manifest) as f:
        lines = [l.rstrip("\n") for l in f if l.strip() and not l.lstrip().startswith("#")]
    # hard links: how many names each file entry has, and its inode
    links = {}
    for line in lines:
        kind, rest = line.split(None, 1)
        if kind == "link":
            path, target = rest.split()
            links[target] = links.get(target, 1) + 1
    data = b""
    ino = 2
    file_ino, file_mode, file_body, file_seen = {}, {}, {}, {}
    for line in lines:
            kind, rest = line.split(None, 1)
            if kind == "dir":
                path, mode = rest.split()
                data += entry(path, 0o040000 | int(mode, 8), ino=ino, nlink=2)
            elif kind == "file":
                path, mode, src = rest.split()
                with open(src, "rb") as g:
                    body = g.read()
                n = links.get(path, 1)
                if n == 1:
                    data += entry(path, 0o100000 | int(mode, 8), body, ino=ino)
                else:
                    # the names share the inode; the data rides on the last
                    file_ino[path], file_mode[path], file_body[path], file_seen[path] = ino, int(mode, 8), body, 1
                    data += entry(path, 0o100000 | int(mode, 8), b"", ino=ino, nlink=n)
            elif kind == "link":
                path, target = rest.split()
                if target not in file_ino:
                    sys.exit("mkinitrd: link %s to %s, which is not an earlier file" % (path, target))
                file_seen[target] += 1
                last = file_seen[target] == links[target]
                data += entry(path, 0o100000 | file_mode[target], file_body[target] if last else b"",
                              ino=file_ino[target], nlink=links[target])
                continue
            elif kind == "text":
                path, mode, text = rest.split(None, 2)
                data += entry(path, 0o100000 | int(mode, 8), (text + "\n").encode(), ino=ino)
            elif kind == "symlink":
                path, _, target = rest.partition(" ")
                body = target.strip(" ").encode()
                if not body or len(body) > LINK_TARGET_MAX:
                    sys.exit("mkinitrd: symlink %s: a target of %d bytes (1 to %d)" %
                             (path, len(body), LINK_TARGET_MAX))
                data += entry(path, 0o120777, body, ino=ino)
            elif kind in ("chr", "blk"):
                path, mode, major, minor = rest.split()
                devtype = 0o020000 if kind == "chr" else 0o060000
                data += entry(path, devtype | int(mode, 8), rdev=(int(major), int(minor)), ino=ino)
            else:
                sys.exit("mkinitrd: unknown entry kind %r" % kind)
            ino += 1
    for target, seen in file_seen.items():
        if seen != links[target]:
            sys.exit("mkinitrd: %s has %d names, %d listed" % (target, links[target], seen))
    data += entry("TRAILER!!!", 0, ino=0, nlink=1)
    with open(out, "wb") as f:
        f.write(data)

if __name__ == "__main__":
    main()
