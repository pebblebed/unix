# Copyright 2026 Pebblebed Management Company, LLC.
# The remainders that stand for bitwise operators in proc/sigmask.lean
# and arch/x86_64/hal/sigreturn.lean, checked against the operators
# (HACKING.md, traps: check on executions before proving). The Lean
# proves what the remainders compute, bit by bit; this reads the two
# emitted bodies' arithmetic as Python and compares it with the C the
# trusted code had:
#
#   sigmask_clean(set)        set & ~(SIGBIT(SIGKILL) | SIGBIT(SIGSTOP))
#   signal_frame_restore's    (raw & FIX_EFLAGS) | (cur & (ID | NT)) | RFLAGS_USER
#   flags                     (FIX_EFLAGS 0x50dd5, Linux's)
#   and its selector's index  sel & ~3
#   sigmask_block's operand   amask | (flags & SA_NODEFER ? 0 : SIGBIT(sig))
#
# on the corners (each bit alone, each bit missing, 0, all ones) and
# on random words. Keep it in step with the Lean when a clause
# changes. From the root:
#   python3 proc/sigmask_sim.py [runs]
import random, sys

M64 = (1 << 64) - 1
KILL, STOP = 1 << 8, 1 << 18
FLAGS = (0x1, 0x4, 0x10, 0x40, 0x80, 0x100, 0x400, 0x800, 0x10000, 0x40000)
ID = 0x200000
NT = 0x4000
RFLAGS_USER = 0x202
NODEFER = 0x40000000

def clean(s):
    kb = s % (2 * KILL) - s % KILL
    assert 0 <= kb <= s
    m = s - kb
    sb = m % (2 * STOP) - m % STOP
    assert 0 <= sb <= m
    return m - sb

def flags(raw, cur):
    fl = RFLAGS_USER
    for f in FLAGS:
        d = raw % (2 * f) - raw % f
        assert d >= 0
        fl += d
        assert fl <= M64
    fl += cur % (2 * ID) - cur % ID
    fl += cur % (2 * NT) - cur % NT
    return fl

def operand(amask, flags, sig):
    nd = flags % (2 * NODEFER) - flags % NODEFER
    assert nd >= 0
    return amask | (1 << (sig - 1)) if nd == 0 else amask

def index(sel):
    return sel - sel % 4

def words(runs, rng):
    yield 0
    yield M64
    for b in range(64):
        yield 1 << b
        yield M64 ^ (1 << b)
    for _ in range(runs):
        yield rng.getrandbits(64)
        yield rng.getrandbits(64) & rng.getrandbits(64)
        yield rng.getrandbits(64) | rng.getrandbits(64)

def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
    rng = random.Random(1)
    n = 0
    for w in words(runs, rng):
        if clean(w) != w & ~(KILL | STOP) & M64:
            print('FAIL clean(%#x) = %#x' % (w, clean(w))); sys.exit(1)
        cur = rng.getrandbits(64) if n % 3 else M64 ^ w
        if flags(w, cur) != (w & 0x50dd5) | (cur & (ID | NT)) | RFLAGS_USER:
            print('FAIL flags(%#x, %#x) = %#x' % (w, cur, flags(w, cur))); sys.exit(1)
        if index(w & 0xffff) != (w & 0xffff) & ~3:
            print('FAIL index(%#x)' % (w & 0xffff)); sys.exit(1)
        sig = 1 + n % 64
        if operand(cur, w, sig) != cur | (0 if w & NODEFER else 1 << (sig - 1)):
            print('FAIL operand(%#x, %#x, %d)' % (cur, w, sig)); sys.exit(1)
        n += 1
    assert sum(FLAGS) == 0x50dd5
    print('%d words: sigmask_clean is & ~UNBLOCKABLE, the restored flags are '
          '(raw & 0x50dd5) | (cur & (ID | NT)) | 0x202, a selector\'s index is & ~3, '
          'a handler\'s operand defers by SA_NODEFER\'s bit' % n)
    print('ok')

main()
