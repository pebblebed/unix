# Copyright 2026 Pebblebed Management Company, LLC.
# The image of the symbolic-link judge (user/t_link.c; PLAN.md, f4a):
# the gate's initramfs (user/initramfs.manifest, by tools/mkinitrd.py
# unchanged) with bin/t_link and the directories /lnk and /lnk/d
# added, then the links below, each a newc entry of mode 0120777
# whose data is the target with no NUL, as cpio writes one and the
# reference kernel's initramfs reads one (init/initramfs.c,
# do_symlink). The gate's image is not this one: test/diff boots
# build/initramfs.cpio. When the image builder learns links (a grain
# of f4a), these move to a manifest kind of their own.
# Usage: mkimage.py MANIFEST T_LINK_ELF OUT.cpio
import os, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.dirname(os.path.dirname(here))
sys.dont_write_bytecode = True                   # no __pycache__ in tools/
sys.path.insert(0, os.path.join(root, "tools"))
from mkinitrd import entry  # noqa: E402

LINKS = [
    ("lnk/motd", "/etc/motd"),
    ("lnk/rel", "../etc/motd"),
    ("lnk/etc", "/etc"),
    ("lnk/etcrel", "../etc"),
    ("lnk/null", "/dev/null"),
    ("lnk/dangling", "/nowhere"),
    ("lnk/loop1", "loop2"),
    ("lnk/loop2", "loop1"),
    ("lnk/self", "self"),
    ("lnk/chain", "motd"),
    ("lnk/dot", "."),
    ("lnk/up", ".."),
    ("lnk/root", "/"),
    ("lnk/slash", "///"),
    ("lnk/hello", "/bin/hello"),
    ("lnk/me", "/bin/t_link"),
    ("lnk/merel", "../bin/t_link"),
    ("lnk/d/back", "../motd"),
] + [("lnk/c%02d" % i, "c%02d" % (i + 1)) for i in range(40)] + [("lnk/c40", "/etc/motd")]


def main():
    manifest, elf, out = sys.argv[1], sys.argv[2], sys.argv[3]
    with tempfile.TemporaryDirectory() as tmp:
        m = os.path.join(tmp, "manifest")
        with open(manifest) as f, open(m, "w") as g:
            g.write(f.read())
            g.write("\nfile bin/t_link 755 %s\ndir  lnk 755\ndir  lnk/d 755\n" % elf)
        base = os.path.join(tmp, "base.cpio")
        subprocess.run([sys.executable, "-I", os.path.join(root, "tools", "mkinitrd.py"), m, base],
                       check=True, cwd=root)
        with open(base, "rb") as f:
            data = f.read()
    trailer = entry("TRAILER!!!", 0, ino=0, nlink=1)
    if not data.endswith(trailer):
        sys.exit("mkimage: the base archive does not end in its trailer")
    data = data[: -len(trailer)]
    for i, (path, target) in enumerate(LINKS):
        data += entry(path, 0o120777, target.encode(), ino=60000 + i)
    data += trailer
    with open(out, "wb") as f:
        f.write(data)


if __name__ == "__main__":
    main()
