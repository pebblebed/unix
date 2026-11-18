# Copyright 2026 Pebblebed Management Company, LLC.
"""Check the core_drop loop counts and resulting arrays against lockorder_bound.lean."""
import os
from pathlib import Path
import re
import shlex
import subprocess
import tempfile


root = Path(__file__).resolve().parents[2]
source = (root / "concurrency/lockorder.c").read_text()
capacity = re.search(r"(?m)^#define CORE_DEPTH (\d+)$", source)
model = (root / "concurrency/lockorder_bound.lean").read_text()
model_capacity = re.search(r"(?m)^def CORE_DEPTH : Nat := (\d+)$", model)
assert capacity and model_capacity and capacity[1] == model_capacity[1]

# Compile the kernel's two loops. Count each comparison at the read and each
# copied entry at its class store. Keep their original guards and indices.
start = source.index("static void core_drop(")
body = source[start:source.index("\n}", start) + 2]
for old, new in [
    ("h->lock[i - 1] != l", "(probes++, h->lock[i - 1] != l)"),
    ("h->cls[i - 1] = h->cls[i];", "h->cls[i - 1] = h->cls[i]; moves++;"),
]:
    assert body.count(old) == 1, f"review core_drop counter at {old}"
    body = body.replace(old, new)

setup = r"""
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

struct corelock { int unused; };
struct core_held {
    uint64_t n;
    struct corelock *lock[CORE_DEPTH];
    uint8_t cls[CORE_DEPTH];
};
static struct core_held record;
static struct corelock locks[CORE_DEPTH];
static unsigned probes, moves;
static bool enabled;

static bool intr_disable(void) {
    bool previous = enabled;
    enabled = false;
    return previous;
}
static struct core_held *core_mine(void) { assert(!enabled); return &record; }
static void intr_set(bool was) { enabled = was; }
#define panic(...) abort()
"""
exercise = r"""
int main(void) {
    unsigned cases = 0;
    for (unsigned n = 1; n <= CORE_DEPTH; n++) {
        for (unsigned slot = 0; slot < n; slot++) {
            for (unsigned was = 0; was <= 1; was++) {
                for (unsigned i = 0; i < n; i++) {
                    record.lock[i] = &locks[i];
                    record.cls[i] = i;
                }
                record.n = n;
                enabled = was;
                probes = moves = 0;
                core_drop(&locks[slot], NULL);
                assert(probes == n - slot && moves + 1 == probes);
                assert(record.n == n - 1 && enabled == (bool)was);
                for (unsigned i = 0; i < record.n; i++) {
                    unsigned old = i + (i >= slot);
                    assert(record.lock[i] == &locks[old] && record.cls[i] == old);
                }
                cases++;
            }
        }
    }
    printf("core_drop: %u cases, every held slot and both interrupt states\n", cases);
}
"""
with tempfile.TemporaryDirectory() as tmp:
    test = Path(tmp) / "drop.c"
    exe = Path(tmp) / "drop"
    test.write_text(capacity[0] + "\n" + setup + body + "\n" + exercise)
    # This judge runs on the build host (including macOS), like test/tmpfs_unlink.
    cc = shlex.split(os.environ.get("CC_FOR_BUILD", "cc"))
    subprocess.run([*cc, "-std=c11", "-Wall", "-Werror", "-o", exe, test], check=True)
    subprocess.run([exe], check=True)
