# Copyright 2026 Pebblebed Management Company, LLC.
# The reference kernel's modules for the netd judge (test/netd/run.sh
# -linux): Alpine's linux-virt builds its virtio-net driver and
# AF_PACKET (the socket that stands in for /dev/net0) as modules,
# which its netboot initramfs carries. Fetches that initramfs (once,
# beside the kernel, from where tools/fetch-linux.sh fetched the
# kernel), takes failover.ko, net_failover.ko, virtio_net.ko and
# af_packet.ko out into OUTDIR, checks they are for the kernel's
# version (the bzImage header's string) and prints their paths in
# load order.
# Usage: python3 -I refmods.py OUTDIR VMLINUZ
import gzip, os, struct, sys, urllib.request

URL = "https://dl-cdn.alpinelinux.org/alpine/v3.21/releases/x86_64/netboot/initramfs-virt"
ORDER = ["failover.ko", "net_failover.ko", "virtio_net.ko", "af_packet.ko"]


def kernel_version(path):
    with open(path, "rb") as f:
        b = f.read(0x10000)
    off = struct.unpack_from("<H", b, 0x20E)[0] + 0x200
    return b[off:b.index(b"\0", off)].decode().split()[0]


def main():
    out, vmlinuz = sys.argv[1], sys.argv[2]
    os.makedirs(out, exist_ok=True)
    cache = os.path.join(os.path.dirname(os.path.abspath(vmlinuz)), "initramfs-virt")
    if not os.path.exists(cache):
        urllib.request.urlretrieve(URL, cache + ".part")
        os.rename(cache + ".part", cache)
    want = kernel_version(vmlinuz)
    d = gzip.open(cache).read()
    found = {}
    i = 0
    while i + 110 <= len(d):
        h = d[i:i + 110]
        if h[:6] not in (b"070701", b"070702"):
            sys.exit("refmods.py: %s: not a newc archive at %d" % (cache, i))
        f = [int(h[6 + 8 * k:14 + 8 * k], 16) for k in range(13)]
        size, nsize = f[6], f[11]
        p = i + 110
        name = d[p:p + nsize - 1].decode()
        p = (p + nsize + 3) & ~3
        i = (p + size + 3) & ~3
        if name == "TRAILER!!!":
            break
        base = os.path.basename(name)
        if base in ORDER and name.startswith("lib/modules/"):
            found[base] = (name.split("/")[2], d[p:p + size])
    paths = []
    for m in ORDER:
        if m not in found:
            sys.exit("refmods.py: %s not in %s" % (m, cache))
        ver, data = found[m]
        if ver != want:
            sys.exit("refmods.py: %s is for %s, the kernel is %s" % (m, ver, want))
        path = os.path.join(out, m)
        with open(path, "wb") as g:
            g.write(data)
        paths.append(path)
    print(" ".join(paths))


if __name__ == "__main__":
    main()
