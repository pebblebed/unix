# Copyright 2026 Pebblebed Management Company, LLC.
# The image of the symbolic-link judge (user/t_link.c; PLAN.md, f4a):
# the gate's initramfs (user/initramfs.manifest, whose /lnk holds the
# links the judge reads, as `symlink` entries) with bin/t_link added,
# by tools/mkinitrd.py. The gate's image is not this one: test/diff
# boots build/initramfs.cpio, where /lnk/me and /lnk/merel dangle.
# Usage: mkimage.py MANIFEST T_LINK_ELF OUT.cpio
import os, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.dirname(os.path.dirname(here))


def main():
    manifest, elf, out = sys.argv[1], sys.argv[2], sys.argv[3]
    with tempfile.TemporaryDirectory() as tmp:
        m = os.path.join(tmp, "manifest")
        with open(manifest) as f, open(m, "w") as g:
            g.write(f.read())
            g.write("\nfile bin/t_link 755 %s\n" % elf)
        subprocess.run([sys.executable, "-I", os.path.join(root, "tools", "mkinitrd.py"), m, out],
                       check=True, cwd=root)


if __name__ == "__main__":
    main()
