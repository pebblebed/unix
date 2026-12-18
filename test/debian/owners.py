# Copyright 2026 Pebblebed Management Company, LLC.
"""Restore Bookworm ownership after unprivileged tar and mke2fs -d."""
from pathlib import Path
import sys
import tarfile

tree = Path(sys.argv[1])
with tarfile.open(sys.argv[2]) as archive:
    owners = {item.name: (item.uid, item.gid) for item in archive}
# The extra xz-utils files and sources.list belong to root.
for path in tree.rglob("*"):
    name = str(path.relative_to(tree))
    uid, gid = owners.get(name, (0, 0))
    print(f'sif "/{name}" uid {uid}')
    print(f'sif "/{name}" gid {gid}')
