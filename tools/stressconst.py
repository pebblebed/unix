# Copyright 2026 Pebblebed Management Company, LLC.
"""tools/stressconst.py: user/t_tmpstress.c's copied kernel constants match.

User programs cannot include kernel headers, so user/t_tmpstress.c
copies the few kernel constants that fix its quiet frame-accounting
bound (PEB-1119), and test/boot/tmpstress_rate.sh repeats the derived
constants for offline summaries. This build-time check compares every
copied constant against the kernel headers/sources and against the
compile-time _Static_asserts in threads/thread_alloc_unit.c (which pin
sizeof(struct thread) and sizeof(struct turnstile) to their slab
classes) and arch/x86_64/boot/start.c (which pins RQX_BUSY to the
kthread_busy count). Any drift fails `make`.

Pure Python, so NOCHECK=1 keeps it.

Usage: python3 -I tools/stressconst.py
"""

import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def read_text(rel):
    with open(os.path.join(ROOT, rel), "r", encoding="utf-8") as f:
        return f.read()


def blank_comments(text):
    out = []
    i, n = 0, len(text)
    while i < n:
        if text.startswith("/*", i):
            j = text.find("*/", i + 2)
            j = n if j < 0 else j + 2
            out.append(re.sub(r"[^\n]", " ", text[i:j]))
            i = j
        elif text.startswith("//", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def find_define_expr(rel, name):
    text = blank_comments(read_text(rel))
    m = re.search(rf"^\s*#define\s+{re.escape(name)}\s+(.+?)\s*$", text, re.M)
    if not m:
        raise RuntimeError(f"{rel}: #define {name} not found")
    return m.group(1).strip()


def eval_int_expr(expr, env, rel, name):
    # Strip C integer cast prefixes like ((uint64_t)6) and integer suffixes.
    s = re.sub(r"\(\s*(?:uint64_t|uint32_t|int64_t|unsigned\s+long|long|unsigned)\s*\)", "", expr)
    s = re.sub(r"\b(0x[0-9a-fA-F]+|\d+)[uUlL]+\b", r"\1", s)
    s = s.replace("/", "//")
    if not re.fullmatch(r"[0-9a-fA-FxX_A-Za-z0-9\s+\-*()/<>]+", s):
        raise RuntimeError(f"{rel}: cannot parse #define {name} = {expr!r}")
    try:
        val = eval(s, {"__builtins__": {}}, env)
    except Exception as exc:
        raise RuntimeError(f"{rel}: failed to evaluate #define {name} = {expr!r}: {exc}") from exc
    if not isinstance(val, int):
        raise RuntimeError(f"{rel}: #define {name} did not evaluate to int: {val!r}")
    return val


def find_define_int(rel, name, env=None):
    return eval_int_expr(find_define_expr(rel, name), env or {}, rel, name)


def find_static_assert_class(rel, struct_name):
    text = blank_comments(read_text(rel))
    pat = (
        rf"_Static_assert\s*\(\s*sizeof\s*\(\s*struct\s+{re.escape(struct_name)}\s*\)\s*<=\s*(\d+)\s*&&\s*"
        rf"sizeof\s*\(\s*struct\s+{re.escape(struct_name)}\s*\)\s*>\s*(\d+)\s*,"
    )
    m = re.search(pat, text, re.S)
    if not m:
        raise RuntimeError(
            f"{rel}: missing _Static_assert bounding sizeof(struct {struct_name}) to one slab class"
        )
    hi, lo = int(m.group(1)), int(m.group(2))
    if hi != 2 * lo:
        raise RuntimeError(
            f"{rel}: struct {struct_name} _Static_assert bounds ({lo}, {hi}] are not one power-of-two class"
        )
    return hi


def find_frame_round_kmalloc(rel):
    text = blank_comments(read_text(rel))
    m = re.search(r"static\s+void\s+frame_round\b[^{]*\{(.*?)^\}", text, re.S | re.M)
    if not m:
        raise RuntimeError(f"{rel}: frame_round() not found")
    body = m.group(1)
    calls = re.findall(r"\bkmalloc\s*\(\s*(\d+)\s*\)", body)
    if len(calls) != 1:
        raise RuntimeError(f"{rel}: expected exactly one kmalloc(const) in frame_round(), found {calls}")
    return int(calls[0])


def slab_class_for(nbytes, slab_min, slab_nclasses):
    size = slab_min
    for _ in range(slab_nclasses):
        if nbytes <= size:
            return size
        size *= 2
    raise RuntimeError(f"{nbytes} exceeds largest slab class ({slab_min << (slab_nclasses - 1)})")


def find_py_const(rel, name):
    text = read_text(rel)
    m = re.search(rf"^\s*{re.escape(name)}\s*=\s*(.+?)\s*$", text, re.M)
    if not m:
        raise RuntimeError(f"{rel}: constant {name} not found")
    return m.group(1).strip()


def main():
    errors = []

    def check(label, got, expected):
        if got != expected:
            errors.append(f"  {label}: got {got!r}, kernel has {expected!r}")

    # Kernel ground truth.
    page_shift = find_define_int("arch/x86_64/hal/page.h", "PAGE_SHIFT")
    k_pg = 1 << page_shift
    k_kstack_size = find_define_int("vm/kstack.h", "KSTACK_SIZE")
    if k_kstack_size % k_pg != 0:
        errors.append(f"  vm/kstack.h: KSTACK_SIZE ({k_kstack_size}) not a multiple of PAGE_SIZE ({k_pg})")
    k_kstack_pages = k_kstack_size // k_pg
    k_unit_frames = find_define_int("threads/thread.h", "THREAD_UNIT_FRAMES")
    k_slab_classes = find_define_int("memory_management/slab_alloc/slab_prims.h", "SLAB_NCLASSES")
    k_slab_min = find_define_int("memory_management/slab_alloc/slab_prims.h", "SLAB_MIN")
    k_mem_getframes = find_define_int("files/mem.h", "MEM_GETFRAMES")
    k_mem_words = find_define_int("files/mem.h", "MEM_FRAMES_WORDS")

    k_thread_class = find_static_assert_class("threads/thread_alloc_unit.c", "thread")
    k_turnstile_class = find_static_assert_class("threads/thread_alloc_unit.c", "turnstile")
    valid_classes = {k_slab_min << i for i in range(k_slab_classes)}
    if k_thread_class not in valid_classes:
        errors.append(f"  threads/thread_alloc_unit.c: thread class {k_thread_class} not in {sorted(valid_classes)}")
    if k_turnstile_class not in valid_classes:
        errors.append(
            f"  threads/thread_alloc_unit.c: turnstile class {k_turnstile_class} not in {sorted(valid_classes)}"
        )

    k_busy_threads = find_define_int("arch/x86_64/boot/start.c", "RQX_BUSY")
    start_text = blank_comments(read_text("arch/x86_64/boot/start.c"))
    if not re.search(r"_Static_assert\s*\(\s*sizeof\s+names\s*/\s*sizeof\s+names\[0\]\s*==\s*RQX_BUSY\b", start_text):
        errors.append("  arch/x86_64/boot/start.c: missing _Static_assert tying names[] count to RQX_BUSY")
    k_busy_req = find_frame_round_kmalloc("arch/x86_64/boot/start.c")
    k_busy_class = slab_class_for(k_busy_req, k_slab_min, k_slab_classes)

    # user/t_tmpstress.c copied constants.
    u_file = "user/t_tmpstress.c"
    u_env = {}
    u_pg = find_define_int(u_file, "PG", u_env)
    u_env["PG"] = u_pg
    u_kstack_pages = find_define_int(u_file, "KSTACK_PAGES", u_env)
    u_env["KSTACK_PAGES"] = u_kstack_pages
    u_unit_frames = find_define_int(u_file, "THREAD_UNIT_FRAMES", u_env)
    u_env["THREAD_UNIT_FRAMES"] = u_unit_frames
    u_slab_classes = find_define_int(u_file, "SLAB_CLASSES", u_env)
    u_env["SLAB_CLASSES"] = u_slab_classes
    u_thread_bytes = find_define_int(u_file, "THREAD_SLAB_BYTES", u_env)
    u_env["THREAD_SLAB_BYTES"] = u_thread_bytes
    u_turnstile_bytes = find_define_int(u_file, "TURNSTILE_SLAB_BYTES", u_env)
    u_env["TURNSTILE_SLAB_BYTES"] = u_turnstile_bytes
    check("sender slab bytes", find_define_int(u_file, "SENDER_SLAB_BYTES", u_env), 512)
    u_busy_threads = find_define_int(u_file, "BUSY_THREADS", u_env)
    u_env["BUSY_THREADS"] = u_busy_threads
    u_busy_bytes = find_define_int(u_file, "BUSY_SLAB_BYTES", u_env)
    u_env["BUSY_SLAB_BYTES"] = u_busy_bytes
    u_mem_getframes = find_define_int(u_file, "MEM_GETFRAMES", u_env)
    u_mem_words = find_define_int(u_file, "MEM_FRAMES_WORDS", u_env)

    check("user/t_tmpstress.c PG", u_pg, k_pg)
    check("user/t_tmpstress.c KSTACK_PAGES", u_kstack_pages, k_kstack_pages)
    check("user/t_tmpstress.c THREAD_UNIT_FRAMES", u_unit_frames, k_unit_frames)
    check("user/t_tmpstress.c SLAB_CLASSES", u_slab_classes, k_slab_classes)
    check("user/t_tmpstress.c THREAD_SLAB_BYTES", u_thread_bytes, k_thread_class)
    check("user/t_tmpstress.c TURNSTILE_SLAB_BYTES", u_turnstile_bytes, k_turnstile_class)
    check("user/t_tmpstress.c BUSY_THREADS", u_busy_threads, k_busy_threads)
    check("user/t_tmpstress.c BUSY_SLAB_BYTES", u_busy_bytes, k_busy_class)
    check("user/t_tmpstress.c MEM_GETFRAMES", u_mem_getframes, k_mem_getframes)
    check("user/t_tmpstress.c MEM_FRAMES_WORDS", u_mem_words, k_mem_words)

    # Derived values checked against test/boot/tmpstress_rate.sh.
    s_file = "test/boot/tmpstress_rate.sh"
    s_env = {}
    for cname in (
        "KSTACK_PAGES",
        "THREAD_UNIT_FRAMES",
        "SLAB_CLASSES",
        "BUSY_SLAB_FRAMES",
        "SLAB_SLACK",
        "THREADS_PER_FRAME",
        "TURNSTILES_PER_FRAME",
        "SENDERS_PER_FRAME",
    ):
        expr = find_py_const(s_file, cname)
        s_env[cname] = eval_int_expr(expr, s_env, s_file, cname)

    exp_busy_per_frame = k_pg // k_busy_class
    exp_busy_frames = (k_busy_threads + exp_busy_per_frame - 1) // exp_busy_per_frame
    check("tmpstress_rate.sh KSTACK_PAGES", s_env["KSTACK_PAGES"], k_kstack_pages)
    check("tmpstress_rate.sh THREAD_UNIT_FRAMES", s_env["THREAD_UNIT_FRAMES"], k_unit_frames)
    check("tmpstress_rate.sh SLAB_CLASSES", s_env["SLAB_CLASSES"], k_slab_classes)
    check("tmpstress_rate.sh BUSY_SLAB_FRAMES", s_env["BUSY_SLAB_FRAMES"], exp_busy_frames)
    check("tmpstress_rate.sh SLAB_SLACK", s_env["SLAB_SLACK"], k_slab_classes + exp_busy_frames)
    check("tmpstress_rate.sh SENDERS_PER_FRAME", s_env["SENDERS_PER_FRAME"], k_pg // 512)
    check("tmpstress_rate.sh THREADS_PER_FRAME", s_env["THREADS_PER_FRAME"], k_pg // k_thread_class)
    check("tmpstress_rate.sh TURNSTILES_PER_FRAME", s_env["TURNSTILES_PER_FRAME"], k_pg // k_turnstile_class)

    if errors:
        print("stressconst: FAILED", file=sys.stderr)
        for line in errors:
            print(line, file=sys.stderr)
        sys.exit(1)

    print(
        f"stressconst: user/t_tmpstress.c and test/boot/tmpstress_rate.sh match kernel constants "
        f"(PG={k_pg}, KSTACK_PAGES={k_kstack_pages}, THREAD_UNIT_FRAMES={k_unit_frames}, "
        f"SLAB_CLASSES={k_slab_classes}, thread={k_thread_class}, turnstile={k_turnstile_class}, "
        f"busy={k_busy_threads}x{k_busy_class}, SLAB_SLACK={k_slab_classes + exp_busy_frames})"
    )


if __name__ == "__main__":
    main()
