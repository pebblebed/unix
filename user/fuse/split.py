# Copyright 2026 Pebblebed Management Company, LLC.
# Splits the FUSE survey guest's console (user/fuse/finit.c) into the
# files it printed between "=== FILE /tmp/NAME" and "=== END", each
# written to OUTDIR/NAME. Usage: python3 -I split.py CONSOLE OUTDIR
import os, sys

cur = None
for line in open(sys.argv[1], errors="replace"):
    line = line.replace("\r", "")
    if line.startswith("=== FILE "):
        cur = open(os.path.join(sys.argv[2], os.path.basename(line.split()[2])), "w")
    elif line.startswith("=== END") and cur:
        cur.close()
        cur = None
    elif cur:
        cur.write(line)
