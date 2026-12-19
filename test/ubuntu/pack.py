# Copyright 2026 Pebblebed Management Company, LLC.
"""Reuse Alpine's archive reader for the bootstrap shell and loader."""
import os
from pathlib import Path
import sys

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "alpine"))
from pack import entry, loader, read_source

source, output, mode = sys.argv[1:]
alpine = read_source(Path(source))
files = {name: (0o40755, b"") for name in "bin dev dev/pts etc lib mnt proc tmp".split()}
for name in ("bin/busybox", loader):
    files[name] = alpine[name]
# As in test/alpine, login ash hands control to the script as PID 1.
files["bin/ash"] = (0o120777, b"busybox")
files["-ash"] = (0o120777, b"bin/busybox")
files["etc/profile"] = (0o100644, f"exec /bin/busybox ash /init {mode}\n".encode())
files["init"] = (0o100755, (here / "init").read_bytes())
files["smoke.sh"] = (0o100644, (here / "smoke.sh").read_bytes())
files["fuse2fs"] = (0o100755, Path(os.environ["FUSE2FS_BIN"]).read_bytes())
files["dev/vda"] = (0o60600, b"", (254, 0))
devices = dict(console=(5, 1), tty=(5, 0), ptmx=(5, 2), null=(1, 3), zero=(1, 5),
               random=(1, 8), urandom=(1, 9), fuse=(10, 229))
if mode in ("net", "probe"):
    if mode == "probe" and os.getenv("UBUNTU_APT_CONFIG"):
        files["apt.conf"] = (0o100644, Path(os.environ["UBUNTU_APT_CONFIG"]).read_bytes())
    if os.getenv("UBUNTU_HOSTS"):
        files["hosts"] = (0o100644, Path(os.environ["UBUNTU_HOSTS"]).read_bytes())
    files["probe.sh"] = (0o100644, (here / "probe.sh").read_bytes())
    files["netd"] = (0o100755, Path(os.environ["ALPINE_NETD"]).read_bytes())
    devices.update(netsock=(10, 230), net0=(10, 0))
for name, device in devices.items():
    files["dev/" + name] = (0o20666, b"", device)

with open(output, "wb") as out:
    for ino, name in enumerate(sorted(files), 2):
        out.write(entry(name, *files[name], ino=ino))
    out.write(entry("TRAILER!!!", 0, ino=0))
