#!/bin/sh
# Boot harness for milestone 1. Boots the kernel headless, captures
# serial output, snapshots the VGA text buffer through the QEMU
# monitor, and checks both for the banner. Exit 0 on pass.
set -u
kernel=$1
banner="Hello from Pebblebed UNIX"
settle=3          # seconds to let the kernel boot before snapshotting
deadline=20       # seconds before the harness gives up

kernel=$(cd "$(dirname "$kernel")" && pwd)/$(basename "$kernel")
out=$(mktemp -d)
serial=$out/serial.log
vga=$out/vga.bin

# Monitor commands on stdin, serial to a file, no display. The VGA text
# buffer is at physical 0xB8000: 80x25 cells of (char, attribute).
# QEMU runs with cwd=$out so the monitor gets a bare filename: its
# expression parser reads "4000 /var/..." as a division.
(
    sleep $settle
    echo "pmemsave 0xb8000 4000 vga.bin"
    sleep 1
    echo "quit"
) | (cd "$out" && qemu-system-x86_64 \
        -cpu max -smp 1 -m 128M \
        -kernel "$kernel" \
        -serial "file:$serial" \
        -monitor stdio \
        -display none \
        -no-reboot \
        > "$out/monitor.log" 2>&1) &
qemu=$!

waited=0
while kill -0 $qemu 2>/dev/null; do
    if [ $waited -ge $deadline ]; then
        echo "FAIL: qemu did not exit within ${deadline}s"
        kill $qemu 2>/dev/null
        exit 1
    fi
    sleep 1
    waited=$((waited + 1))
done

status=0
if grep -q "$banner" "$serial" 2>/dev/null; then
    echo "serial: ok"
else
    echo "serial: FAIL (banner not found)"
    status=1
fi

if [ -s "$vga" ] && python3 -I - "$vga" "$banner" <<'PY'
import sys
data = open(sys.argv[1], "rb").read()
text = bytes(data[0::2]).decode("cp437", "replace")
rows = [text[i:i + 80].rstrip() for i in range(0, len(text), 80)]
sys.exit(0 if any(sys.argv[2] in r for r in rows) else 1)
PY
then
    echo "vga: ok"
else
    echo "vga: FAIL (banner not in text buffer)"
    status=1
fi

if [ $status -ne 0 ]; then
    echo "--- serial ---"; cat "$serial" 2>/dev/null
    echo "--- monitor ---"; grep -v '^(qemu)' "$out/monitor.log" | tr -d '\033' | head -20
fi
rm -rf "$out"
[ $status -eq 0 ] && echo "PASS"
exit $status
