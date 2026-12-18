# Copyright 2026 Pebblebed Management Company, LLC.
# fuse.ko for the FUSE survey's guest (PLAN.md, u1a): the reference
# kernel (Alpine's linux-virt) builds FUSE as a module, carried in
# Alpine's netboot initramfs as test/netd/refmods.py fetches it. Takes
# lib/modules/<version>/kernel/fs/fuse/fuse.ko out, checks the
# version against the bzImage's, writes it to OUT.
# Also used for virtio_blk.ko by the block differential test.
# Usage: python3 -I refmod.py VMLINUZ OUT [KERNEL_RELATIVE_PATH]
import gzip, os, struct, sys, urllib.request

URL = "https://dl-cdn.alpinelinux.org/alpine/v3.21/releases/x86_64/netboot/initramfs-virt"


def main():
    vmlinuz, out = sys.argv[1], sys.argv[2]
    module = sys.argv[3] if len(sys.argv) > 3 else "fs/fuse/fuse.ko"
    with open(vmlinuz, "rb") as f:
        b = f.read(0x10000)
    off = struct.unpack_from("<H", b, 0x20E)[0] + 0x200
    want = b[off:b.index(b"\0", off)].decode().split()[0]
    cache = os.path.join(os.path.dirname(os.path.abspath(vmlinuz)), "initramfs-virt")
    if not os.path.exists(cache):
        urllib.request.urlretrieve(URL, cache + ".part")
        os.rename(cache + ".part", cache)
    d = gzip.open(cache).read()
    i = 0
    while i + 110 <= len(d):
        h = d[i:i + 110]
        f = [int(h[6 + 8 * k:14 + 8 * k], 16) for k in range(13)]
        size, nsize = f[6], f[11]
        p = i + 110
        name = d[p:p + nsize - 1].decode()
        p = (p + nsize + 3) & ~3
        i = (p + size + 3) & ~3
        if name == "TRAILER!!!":
            break
        if name == "lib/modules/%s/kernel/%s" % (want, module):
            with open(out, "wb") as g:
                g.write(d[p:p + size])
            return
    sys.exit("refmod.py: no %s for %s in %s" % (module, want, cache))


if __name__ == "__main__":
    main()
