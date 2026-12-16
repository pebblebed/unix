# Copyright 2026 Pebblebed Management Company, LLC.
"""Select Alpine executables and libraries without unpacking onto the host."""
import argparse
import gzip
import hashlib
import os
from pathlib import Path
import stat
import struct
import sys
import tarfile

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1] / "tools"))
from mkinitrd import entry

loader = "lib/ld-musl-x86_64.so.1"
programs = {"bin/busybox", "sbin/apk", "bin/kmod", "sbin/nlplug-findfs",
            "usr/bin/ssl_client", "usr/bin/iconv", "usr/bin/getent",
            "usr/bin/getconf", "usr/bin/scanelf"}


def selected(name):
    return (name.startswith("etc/apk/keys/") or name in programs or name == loader or
            (name.rpartition("/")[0] in ("lib", "usr/lib") and ".so" in name))


def newc(data):
    pos = 0
    while True:
        if data[pos:pos+6] != b"070701":
            sys.exit("expected a newc initramfs or minirootfs tarball")
        fields = [int(data[i:i+8], 16) for i in range(pos+6, pos+110, 8)]
        pos += 110
        name = data[pos:pos+fields[11]-1].decode().removeprefix("./")
        if name == "TRAILER!!!":
            return
        pos = (pos + fields[11] + 3) & ~3
        end = pos + fields[6]
        if selected(name):
            yield name, (fields[1], data[pos:end])
        pos = (end + 3) & ~3


def read_source(path, overlay=False):
    print(path, hashlib.sha256(path.read_bytes()).hexdigest())
    if not overlay and not tarfile.is_tarfile(path):
        return dict(newc(gzip.decompress(path.read_bytes())))
    files = {}
    with tarfile.open(path) as archive:
        for item in archive:
            name = item.name.removeprefix("./")
            if overlay:
                if not name.startswith(("usr/", "lib/")) or ".." in name.split("/"):
                    continue
            elif not selected(name):
                continue
            if item.issym():
                files[name] = (0o120777, item.linkname.encode())
            elif item.isfile() or item.islnk():
                files[name] = (stat.S_IFREG | item.mode, archive.extractfile(item).read())
    return files


def check_program(name, data):
    # ELF64 little-endian x86-64. Check the actual PT_INTERP segment.
    if data.startswith(b"\x7fELF\x02\x01") and int.from_bytes(data[18:20], "little") == 62:
        offset, = struct.unpack_from("<Q", data, 32)
        size, count = struct.unpack_from("<HH", data, 54)
        for i in range(count):
            kind, start, length = struct.unpack_from("<I4xQ16xQ", data, offset + i * size)
            if kind == 3 and data[start:start+length] == f"/{loader}\0".encode():
                return
    sys.exit(f"expected Alpine dynamic x86-64 ELF: {name}")


def main(source, output, shell=False):
    files = read_source(source)
    if overlay := os.environ.get("ALPINE_TOOLCHAIN_TAR"):
        for name, value in read_source(Path(overlay), overlay=True).items():
            files.setdefault(name, value)
            for parent in Path(name).parents:
                if parent != Path("."):
                    files.setdefault(str(parent), (0o40755, b""))
    for name in [loader, "bin/busybox"]:
        if name not in files:
            sys.exit(f"missing {name}")
    tools = {"usr/bin/gcc", "usr/bin/make", "usr/bin/python3"}
    for name in sorted(((programs | tools) & files.keys()) | {loader}):
        mode, data = files[name]
        if stat.S_ISLNK(mode):
            # Alpine packages use relative links such as python3 -> python3.12.
            target = Path(name).parent / data.decode()
            data = files[str(target).lstrip("/")][1]
        if name != loader:
            check_program(name, data)
        print(name, hashlib.sha256(data).hexdigest())
    dirs = "bin dev etc etc/apk etc/apk/keys lib mnt proc sbin tmp usr usr/bin usr/lib"
    for name in dirs.split():
        files[name] = (0o40755, b"")
    for name, major, minor in (("console", 5, 1), ("tty", 5, 0),
                               ("null", 1, 3), ("zero", 1, 5)):
        files["dev/" + name] = (0o20666, b"", (major, minor))
    for name in ("sh", "ash"):
        files["bin/" + name] = (0o120777, b"busybox")
    # Punix uses init= verbatim as argv[0]. A leading dash makes ash
    # source /etc/profile before it tries to read an interactive line.
    files["-ash"] = (0o120777, b"bin/busybox")
    if shell:
        files["etc/profile"] = (0o100644, b"export PATH=/bin:/sbin:/usr/bin\n")
    else:
        files["etc/profile"] = (0o100644, b"exec /bin/ash /smoke.sh\n")
        files["smoke.sh"] = (0o100644, here.joinpath("smoke.sh").read_bytes())
        if netd := os.environ.get("ALPINE_NETD"):
            files["bin/netd"] = (0o100755, Path(netd).read_bytes())
            files["dev/netsock"] = (0o20600, b"", (10, 230))
    if package := os.environ.get("ALPINE_KEYS_APK"):
        if "sbin/apk" not in files:
            sys.exit("ALPINE_KEYS_APK requires sbin/apk")
        data = Path(package).read_bytes()
        print(package, hashlib.sha256(data).hexdigest())
        files["alpine-keys.apk"] = (0o100644, data)
    with output.open("wb") as out:
        for ino, name in enumerate(sorted(files), 2):
            out.write(entry(name, *files[name], ino=ino))
        out.write(entry("TRAILER!!!", 0, ino=0))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--shell", action="store_true")
    args = parser.parse_args()
    main(args.source, args.output, args.shell)
