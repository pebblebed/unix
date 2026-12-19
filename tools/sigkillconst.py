# Copyright 2026 Pebblebed Management Company, LLC.
"""Check the SIGKILL proof's tick budgets against their C sources."""
import re
from pathlib import Path


def value(path, pattern):
    matches = re.findall(pattern, Path(path).read_text(), re.M)
    if len(matches) != 1:
        raise SystemExit(f"{path}: expected one match for {pattern}")
    return int(matches[0])


for name, path in [
    ("REQUEST_TICKS", "devices/virtio/virtio_blk.c"),
    ("FUSE_SIG_TICKS", "files/fuse_prims.h"),
    ("FF_SIG_TICKS", "files/fuse_mount.c"),
    ("FF_SIG_TICKS", "files/fuse_vnops.c"),
    ("FUSE_EXIT_WRITEBACK_TICKS", "files/fuse_vnops.c"),
    ("FUSE_PAUSE_TICKS", "files/fuse_glue.c"),
]:
    lean = value("proc/sigkill_thm.lean", rf"^def {name} : Nat := ([0-9]+)$")
    pattern = rf"^#define\s+{name}\s+([0-9]+)[ \t]*(?:/\*|$)"
    if name == "FUSE_PAUSE_TICKS":
        pattern = r"^void fuse_pause\(void\)\s*\{\s*sleep_ticks\(([0-9]+)\);\s*\}"
    actual = value(path, pattern)
    if lean != actual:
        raise SystemExit(f"{name}: Lean has {lean}, {path} has {actual}")
