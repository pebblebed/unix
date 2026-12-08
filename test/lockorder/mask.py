# Copyright 2026 Pebblebed Management Company, LLC.
"""Check concurrency/lockorder.c's class orders, keys, masks and mixed_check
against concurrency/LOCKORDER (PEB-1147)."""
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import tempfile


root = Path(__file__).resolve().parents[2]
registry = (root / "concurrency/LOCKORDER").read_text()
adaptive_h = (root / "concurrency/adaptive.h").read_text()
checker = (root / "concurrency/lockorder.c").read_text()


def parse_lockorder(text):
    """Parse LOCKORDER's layer list and class table."""
    m = re.search(
        r"Layers, outermost first\.[^\n]*\n(?:[^\n]+\n)*?\n((?:  [a-z_]+\n)+)",
        text,
    )
    assert m, "could not find Layers list in concurrency/LOCKORDER"
    layers = [line.strip() for line in m.group(1).splitlines()]
    assert len(layers) == len(set(layers)), f"duplicate layers in LOCKORDER: {layers}"

    sec_start = text.index("Classes, one per line:")
    sep = text.index("  ---------", sec_start)
    sec_end = text.index("\nRanks say which of two locks", sep)
    sec = text[sep:sec_end]

    rows = []
    seen_names = set()
    for line in sec.splitlines()[1:]:
        if not re.match(r"^  \S", line):
            continue
        parts = line.split(None, 5)
        assert len(parts) >= 5, f"malformed class row in LOCKORDER: {line!r}"
        layer, rank_s, kind, bound, name = parts[:5]
        assert layer in layers, f"unknown layer {layer!r} in LOCKORDER row: {line!r}"
        assert rank_s.isdigit(), f"non-numeric rank {rank_s!r} in LOCKORDER row: {line!r}"
        rank = int(rank_s)
        assert rank < 256, f"rank {rank} >= 256 overflows KEY(): {line!r}"
        assert kind in ("core", "adaptive"), f"unknown kind {kind!r} in LOCKORDER row: {line!r}"
        assert name not in seen_names, f"duplicate class name {name!r} in LOCKORDER"
        seen_names.add(name)
        rows.append({"layer": layer, "rank": rank, "kind": kind, "bound": bound, "name": name})
    assert rows, "no class rows parsed from concurrency/LOCKORDER"
    return layers, rows


def extract_block(source, start_marker, end_marker, include_end=True):
    s = source.index(start_marker)
    e = source.index(end_marker, s)
    if include_end:
        e += len(end_marker)
    return source[s:e]


def extract_function(source, signature):
    s = source.index(signature + "\n{")
    return source[s:source.index("\n}", s) + 2]


def parse_enum_names(source, enum_name):
    m = re.search(rf"enum {enum_name} \{{([^}}]*)\}};", source, flags=re.S)
    assert m, f"could not find enum {enum_name}"
    body = re.sub(r"/\*.*?\*/", "", m.group(1), flags=re.S)
    items = [x.strip() for x in body.split(",") if x.strip()]
    assert all("=" not in x for x in items), f"explicit values in enum {enum_name}: {items}"
    return items


# Layer names in LOCKORDER map to L_<UPPER>, with memory_management -> L_MM.
LAYER_C_ABBREV = {"memory_management": "L_MM"}


def expected_layer_enum(layer):
    return LAYER_C_ABBREV.get(layer, "L_" + layer.upper())


layers, rows = parse_lockorder(registry)
layer_idx = {name: i for i, name in enumerate(layers)}

# 1. Check enum layer order against LOCKORDER's layer list.
c_layer_enum = parse_enum_names(checker, "layer")
exp_layer_enum = [expected_layer_enum(l) for l in layers]
assert c_layer_enum == exp_layer_enum, (
    f"enum layer {c_layer_enum} does not match LOCKORDER layers {exp_layer_enum}"
)

# 2. Sort LOCKORDER's adaptive and core classes by (layer, rank).
#    Python's sort is stable, preserving LOCKORDER's tie order for equal-rank
#    adaptive pairs (kva, space). Core classes must have strictly distinct keys.
adaptive_rows = sorted(
    [r for r in rows if r["kind"] == "adaptive"],
    key=lambda r: (layer_idx[r["layer"]], r["rank"]),
)
core_rows = sorted(
    [r for r in rows if r["kind"] == "core"],
    key=lambda r: (layer_idx[r["layer"]], r["rank"]),
)

for r in adaptive_rows + core_rows:
    r["key"] = (layer_idx[r["layer"]] << 8) | r["rank"]

core_keys_list = [r["key"] for r in core_rows]
assert len(core_keys_list) == len(set(core_keys_list)), (
    f"duplicate (layer, rank) among core classes in LOCKORDER: {core_rows}"
)

# Check enum adaptive_class and enum core_class enumerator names & order.
c_adaptive_enum = parse_enum_names(adaptive_h, "adaptive_class")
exp_adaptive_enum = ["ADAPTIVE_" + r["name"].upper() for r in adaptive_rows] + ["ADAPTIVE_NCLASS"]
assert c_adaptive_enum == exp_adaptive_enum, (
    f"enum adaptive_class {c_adaptive_enum} != LOCKORDER order {exp_adaptive_enum}"
)
c_core_enum = parse_enum_names(checker, "core_class")
exp_core_enum = ["CORE_" + r["name"].upper() for r in core_rows] + ["CORE_NCLASS"]
assert c_core_enum == exp_core_enum, (
    f"enum core_class {c_core_enum} != LOCKORDER order {exp_core_enum}"
)

# 3. Extract the real C definitions from adaptive.h and lockorder.c and compile
#    a host binary that dumps all tables and exercises CORE_FORBID, forbidding,
#    core_leaf, and mixed_check.
enum_adaptive = re.search(r"enum adaptive_class \{.*?\};", adaptive_h, flags=re.S)
assert enum_adaptive, "could not find enum adaptive_class in concurrency/adaptive.h"

part_adaptive = extract_block(
    checker,
    "_Static_assert(ADAPTIVE_NCLASS <= 64",
    "\n    return f;\n}",
)
part_keys_forbid = extract_block(
    checker,
    "enum layer {",
    '"CORE_FORBID must list every enum adaptive_class");',
)
part_core = extract_block(
    checker,
    "enum core_class {",
    "return core_key[c] >> 8 == L_SCHEDULER;\n}",
)
part_mixed = extract_function(checker, "static void mixed_check(uint64_t c, void *caller)")

# Probe CORE_FORBID(k) at every adaptive class's exact key and key + 1, at 0,
# and at every core class's key: evaluating at k and k + 1 uniquely pins every
# adaptive key in CORE_FORBID without relying on regexes.
probe_keys = sorted(
    {0}
    | {r["key"] for r in adaptive_rows}
    | {r["key"] + 1 for r in adaptive_rows}
    | {r["key"] for r in core_rows}
)
probe_c_array = ", ".join(f"UINT64_C({k})" for k in probe_keys)

# Expected mixed_check decisions for every (core_class, adaptive_class) pair
# are checked inside Python from the compiled harness's JSON output AND by
# calling the real mixed_check() in C.
harness_setup = r"""
#include <inttypes.h>
#include <setjmp.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct thread {
    uint64_t lock_classes;
    uint64_t lock_entries;
    uint64_t tid;
};
#define THREAD_NONE ((struct thread *)0)
static struct thread *cur_thread;
static bool cur_intr;
static jmp_buf *panic_jmp;
static const char *panic_core;
static const char *panic_adapt;

static struct thread *thread_self(void) { return cur_thread; }
static uint64_t thread_tid(const struct thread *t) { return t->tid; }
static bool intr_enabled(void) { return cur_intr; }

static _Noreturn void do_panic(const char *fmt, ...)
{
    va_list ap;
    va_start(ap, fmt);
    panic_core = va_arg(ap, const char *);
    panic_adapt = va_arg(ap, const char *);
    va_end(ap);
    if (panic_jmp)
        longjmp(*panic_jmp, 1);
    fprintf(stderr, "unexpected panic: %s (%s, %s)\n", fmt, panic_core, panic_adapt);
    abort();
}
#define panic(...) do_panic(__VA_ARGS__)
"""

harness_main = f"""
static bool run_mixed(uint64_t c, struct thread *t, bool intr)
{{
    cur_thread = t;
    cur_intr = intr;
    panic_core = NULL;
    panic_adapt = NULL;
    jmp_buf env;
    panic_jmp = &env;
    if (setjmp(env) != 0) {{
        panic_jmp = NULL;
        return true;
    }}
    mixed_check(c, NULL);
    panic_jmp = NULL;
    return false;
}}

static const uint64_t probe_keys[] = {{ {probe_c_array} }};

int main(void)
{{
    printf("{{\\n");

    printf("  \\"layer_values\\": [");
    const uint64_t lv[] = {{ {", ".join(c_layer_enum)} }};
    for (size_t i = 0; i < sizeof(lv) / sizeof(lv[0]); i++)
        printf("%s%" PRIu64, i ? ", " : "", lv[i]);
    printf("],\\n");

    printf("  \\"adaptive_names\\": [");
    for (uint64_t a = 0; a < ADAPTIVE_NCLASS; a++)
        printf("%s\\"%s\\"", a ? ", " : "", class_name[a] ? class_name[a] : "<NULL>");
    printf("],\\n");

    printf("  \\"adaptive_forbidding\\": [");
    for (uint64_t a = 0; a < ADAPTIVE_NCLASS; a++)
        printf("%s%" PRIu64, a ? ", " : "", forbidding(a));
    printf("],\\n");

    printf("  \\"core_names\\": [");
    for (uint64_t c = 0; c < CORE_NCLASS; c++)
        printf("%s\\"%s\\"", c ? ", " : "", core_name[c] ? core_name[c] : "<NULL>");
    printf("],\\n");

    printf("  \\"core_keys\\": [");
    for (uint64_t c = 0; c < CORE_NCLASS; c++)
        printf("%s%" PRIu64, c ? ", " : "", core_key[c]);
    printf("],\\n");

    printf("  \\"core_forbidding\\": [");
    for (uint64_t c = 0; c < CORE_NCLASS; c++)
        printf("%s%" PRIu64, c ? ", " : "", core_forbidding[c]);
    printf("],\\n");

    printf("  \\"core_leaf\\": [");
    for (uint64_t c = 0; c < CORE_NCLASS; c++)
        printf("%s%s", c ? ", " : "", core_leaf(c) ? "true" : "false");
    printf("],\\n");

    printf("  \\"probes\\": {{");
    for (size_t i = 0; i < sizeof(probe_keys) / sizeof(probe_keys[0]); i++) {{
        uint64_t k = probe_keys[i];
        printf("%s\\"%" PRIu64 "\\": %" PRIu64, i ? ", " : "", k, CORE_FORBID(k));
    }}
    printf("}},\\n");

    /* Exercise mixed_check across every (core, adaptive) pair in the
     * thread's own context (no entry), with interrupts on and with
     * them off: a thread that masks and then takes a core lock
     * (time/callout.c, callout_set) is checked like any other. */
    struct thread th = {{ 0, 0, 7 }};
    int names_ok = 1;
    for (int intr = 1; intr >= 0; intr--) {{
        printf("  \\"%s\\": [", intr ? "mixed_panic_mask" : "mixed_panic_mask_masked");
        for (uint64_t c = 0; c < CORE_NCLASS; c++) {{
            uint64_t mask = 0;
            for (uint64_t a = 0; a < ADAPTIVE_NCLASS; a++) {{
                th.lock_classes = UINT64_C(1) << a;
                th.lock_entries = 0;
                if (run_mixed(c, &th, intr != 0)) {{
                    mask |= UINT64_C(1) << a;
                    if (!panic_core || !core_name[c] || strcmp(panic_core, core_name[c]) != 0 ||
                        !panic_adapt || !class_name[a] || strcmp(panic_adapt, class_name[a]) != 0)
                        names_ok = 0;
                }}
            }}
            printf("%s%" PRIu64, c ? ", " : "", mask);
        }}
        printf("],\\n");
    }}

    /* Also verify mixed_check contexts: THREAD_NONE, masked stub, unmasked fault, empty set. */
    uint64_t all_a = (ADAPTIVE_NCLASS == 64) ? ~UINT64_C(0) : ((UINT64_C(1) << ADAPTIVE_NCLASS) - 1);
    int ctx_ok = names_ok;
    for (uint64_t c = 0; c < CORE_NCLASS; c++) {{
        th.lock_classes = 0;
        th.lock_entries = 0;
        if (run_mixed(c, &th, true)) ctx_ok = 0;
        if (run_mixed(c, THREAD_NONE, true)) ctx_ok = 0;
        if (run_mixed(c, THREAD_NONE, false)) ctx_ok = 0;
        th.lock_classes = all_a;
        th.lock_entries = 1;
        if (run_mixed(c, &th, false)) ctx_ok = 0; /* masked stub skips mixed_check */
        bool fault_panics = run_mixed(c, &th, true); /* unmasked fault still checks */
        bool expect_fault_panic = !core_leaf(c) && (core_forbidding[c] != 0);
        if (fault_panics != expect_fault_panic) ctx_ok = 0;
    }}
    printf("  \\"ctx_ok\\": %s\\n", ctx_ok ? "true" : "false");
    printf("}}\\n");
    return 0;
}}
"""

c_source = "\n".join([
    harness_setup,
    enum_adaptive.group(0),
    part_adaptive,
    part_keys_forbid,
    part_core,
    part_mixed,
    harness_main,
])

with tempfile.TemporaryDirectory() as tmp:
    src = Path(tmp) / "mask_check.c"
    exe = Path(tmp) / "mask_check"
    src.write_text(c_source)
    cc = shlex.split(os.environ.get("CC_FOR_BUILD", "cc"))
    subprocess.run([*cc, "-std=c11", "-Wall", "-Werror", "-o", exe, src], check=True)
    out = subprocess.run([exe], check=True, capture_output=True, text=True).stdout

data = json.loads(out)

# Verify compiled enum layer values are 0..len(layers)-1.
assert data["layer_values"] == list(range(len(layers))), (
    f"enum layer values {data['layer_values']} != {list(range(len(layers)))}"
)

# Verify adaptive class order & names against LOCKORDER.
exp_adaptive_names = [r["name"] for r in adaptive_rows]
assert data["adaptive_names"] == exp_adaptive_names, (
    f"enum adaptive_class / class_name {data['adaptive_names']} "
    f"!= LOCKORDER order {exp_adaptive_names}"
)

# Verify forbidding(a) matches LOCKORDER's (layer, rank) partial order
# on bits 0..len(adaptive_rows)-1 (forbidding every adaptive class d with
# key(d) >= key(a), including equal-rank ties).
all_a_mask = (1 << len(adaptive_rows)) - 1
for i, ra in enumerate(adaptive_rows):
    exp_f = sum(1 << j for j, rd in enumerate(adaptive_rows) if rd["key"] >= ra["key"])
    got_f = data["adaptive_forbidding"][i] & all_a_mask
    assert got_f == exp_f, (
        f"forbidding({ra['name']}): got {got_f:#x}, expected {exp_f:#x}"
    )

# Verify CORE_FORBID(k) at every probe key k (pins every adaptive key in CORE_FORBID).
for k in probe_keys:
    exp_mask = sum(1 << i for i, ra in enumerate(adaptive_rows) if k <= ra["key"])
    got_mask = data["probes"][str(k)]
    if got_mask != exp_mask:
        diff = got_mask ^ exp_mask
        bad_names = [adaptive_rows[i]["name"] for i in range(len(adaptive_rows)) if diff & (1 << i)]
        raise AssertionError(
            f"CORE_FORBID({k:#x}) mismatch on {bad_names}: "
            f"got {got_mask:#x}, expected {exp_mask:#x}"
        )

# Verify core class order & names against LOCKORDER.
exp_core_names = [r["name"] for r in core_rows]
assert data["core_names"] == exp_core_names, (
    f"enum core_class / core_name {data['core_names']} "
    f"!= LOCKORDER order {exp_core_names}"
)

# Verify core_key[c], core_leaf(c), core_forbidding[c], and mixed_check(c)
# for every core class in LOCKORDER.
for i, rc in enumerate(core_rows):
    name = rc["name"]
    exp_key = rc["key"]
    got_key = data["core_keys"][i]
    assert got_key == exp_key, (
        f"core_key[{name}]: got {got_key:#x}, expected {exp_key:#x} "
        f"(layer={rc['layer']} rank={rc['rank']})"
    )

    exp_leaf = rc["layer"] == "scheduler"
    got_leaf = data["core_leaf"][i]
    assert got_leaf == exp_leaf, (
        f"core_leaf({name}): got {got_leaf}, expected {exp_leaf}"
    )

    exp_mask = 0 if exp_leaf else sum(
        1 << j for j, ra in enumerate(adaptive_rows) if exp_key <= ra["key"]
    )
    got_mask = data["core_forbidding"][i]
    assert got_mask == exp_mask, (
        f"core_forbidding[{name}]: got {got_mask:#x}, expected {exp_mask:#x}"
    )

    got_mixed = data["mixed_panic_mask"][i]
    assert got_mixed == exp_mask, (
        f"mixed_check({name}) panic mask: got {got_mixed:#x}, expected {exp_mask:#x}"
    )

    # Interrupts off in the thread's own context (no entry) is no
    # stub: the check is the same one.
    got_masked = data["mixed_panic_mask_masked"][i]
    assert got_masked == exp_mask, (
        f"mixed_check({name}) panic mask with interrupts off, no entry: "
        f"got {got_masked:#x}, expected {exp_mask:#x}"
    )

assert data["ctx_ok"], "mixed_check context checks (empty / THREAD_NONE / stub / fault) failed"

leaves_count = sum(1 for r in core_rows if r["layer"] == "scheduler")
print(
    f"lockorder_mask: {len(layers)} layers, {len(adaptive_rows)} adaptive classes, "
    f"{len(core_rows)} core classes ({leaves_count} scheduler leaves), "
    f"{len(probe_keys)} CORE_FORBID probes, "
    f"{len(core_rows) * len(adaptive_rows)} mixed_check pairs "
    f"(interrupts on and off)"
)
