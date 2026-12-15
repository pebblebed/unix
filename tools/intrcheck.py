# Copyright 2026 Pebblebed Management Company, LLC.
"""Bound the returning paths of INTR_OFF_MAX's unmodeled links.

Count LLVM disassembly rows (even a separately printed LOCK prefix).
Follow both arms, direct calls and tail jumps. A link pays for the
transfer to another link, whose body is charged separately. Loop limits
and cut points below are the trusted mapping to the Lean models. Reject
unrecognized cycles, indirect transfers and missing endpoints.
"""
import argparse
from collections import defaultdict
import functools
import re
import subprocess
import sys
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--objdump', default='llvm-objdump')
parser.add_argument('--self-test', action='store_true')
parser.add_argument('--elf', default='build/kernel.elf')
args = parser.parse_args()


def dump(*flags):
    return subprocess.check_output([args.objdump, *flags, args.elf], text=True)


def require(ok, msg):
    if not ok:
        sys.exit('intrcheck: ' + msg)


def one(items):
    items = list(items)
    require(len(items) == 1, f'expected a unique site or definition, found {len(items)}')
    return items[0]


sym, ins, owner, line, after = {}, {}, {}, {}, {}
by_fn = defaultdict(list)


def parse(rows):
    prev = None
    source = ''
    for row in rows:
        row = row.strip()
        if row.startswith('; '):
            source = row
        elif m := re.fullmatch(r'([0-9a-fA-F]+)\s+<(.+)>:', row):
            name = m[2]
            sym[name] = int(m[1], 16)
        elif m := re.match(r'([0-9a-fA-F]+):\s+(.+)', row):
            pc = int(m[1], 16)
            # Keep only opcodes and control-flow destinations. Objdump
            # may print a 0x prefix and a trailing symbolic annotation.
            code, *operands = m[2].split('#', 1)[0].split()
            dest = None
            if code.startswith(('call', 'j')) and operands and not operands[0].startswith('*'):
                require(re.fullmatch(r'(?:0x)?[0-9a-fA-F]+', operands[0]),
                        f'bad transfer at {pc:x}')
                dest = int(operands[0], 16)
            ins[pc] = code, dest
            owner[pc], line[pc] = name, source
            by_fn[name].append(pc)
            after[prev] = pc
            prev = pc
        elif re.match(r'^[0-9a-fA-F]+:', row):
            sys.exit('intrcheck: undecoded instruction ' + row)


def literal(text, key):
    return int(one(re.findall(rf'^def {key} : Nat := ([0-9]+)$', text, re.M)))


def c_limit(path, key):
    return int(one(re.findall(rf'^#define {key} (\d+)\b', Path(path).read_text(), re.M)))


def op(p):
    return ins[p][0]


def target(p):
    return ins[p][1]


def calls(fn, callee):
    return [p for p in by_fn[fn] if target(p) == sym[callee]]


def boundary(fn, instruction):
    return one(p for p in by_fn[fn] if op(p) == instruction)


def local_cfg(start, stops=()):
    """Intraprocedural DFS. A call falls through, a tail jump leaves.
    Group all latches of a loop under the same header, irrespective of
    address order, branch polarity or the number of exits.
    """
    seen, active = set(), set()
    edges = defaultdict(set)
    exits = set()

    def visit(p, src):
        if p in active:
            edges[p].add(src)
        if p in seen or owner.get(p) != owner[start]:
            return
        seen.add(p)
        active.add(p)
        code, dest = ins[p]
        if dest in stops:
            exits.add(p)
            if code.startswith('j') and not code.startswith('jmp'):
                visit(after.get(p), p)
        elif not code.startswith(('ret', 'iret', 'sysret', 'ud2', 'hlt')):
            if code.startswith('j') and dest is not None:
                visit(dest, p)
            if not code.startswith('jmp'):
                visit(after.get(p), p)
        active.remove(p)

    visit(start, None)
    return edges, exits


def first_calls(start, *names):
    _, exits = local_cfg(start, {sym[f] for f in (*names, 'panic')})
    return {p for p in exits if target(p) != sym['panic']}


def loops(fn, trips, *, start=None, stops=(), maximum=1):
    # Allow a final header test even for rotated loops. Fully unrolled
    # loops cost their straight-line code. Review additional cycles.
    if start is None:
        start = sym[fn]
    edges, _ = local_cfg(start, {sym[f] for f in ('panic', *stops)})
    require(len(edges) <= maximum, f'review {len(edges)} loops in {fn}')
    return {p: (sources, trips) for p, sources in edges.items()}


def longest(start, *, links=(), stops=(), cuts=(), limits=None, omit=(), stack=()):
    # Budget back edges separately for each invocation.
    # A negative result discards a panic or an infeasible path.
    limits = limits or {}
    index = {p: i for i, p in enumerate(limits)}
    active = set()
    reached = set()
    end = set(cuts) | {sym[f] for f in stops}
    skip = {sym[f] for f in links}
    reject = {sym[f] for f in ('panic', *omit)}

    @functools.lru_cache(None)
    def walk(p, ret, left, src=None):
        if p in reject:
            return -1
        if p in end:
            reached.add(p)
            return 0
        require(p in ins, f'missing instruction at {p}')
        if p in limits:
            i = index[p]
            sources, cap = limits[p]
            # A fresh entry resets the inner loop on each outer trip.
            n = left[i] - 1 if src in sources else cap
            if n < 0:
                return -1
            left = left[:i] + (n,) + left[i + 1:]
        key = (p, ret, left)
        require(key not in active and len(ret) < 24, f'unbounded path at {owner[p]} {p:x}')
        active.add(key)
        code, dest = ins[p]
        nxt = after.get(p)

        def step(q, stack=ret):
            return walk(q, stack, left, p if q in limits else None)

        if code.startswith(('iret', 'sysret', 'ret')) or (
                code.startswith('jmp') and dest in skip):
            cost = step(ret[-1], ret[:-1]) if ret else 0
        elif code in ('ud2', 'hlt'):
            cost = -1
        elif code.startswith(('call', 'j')):
            require(dest is not None, f'indirect transfer at {owner[p]} {p:x}')
            if code.startswith('call'):
                cost = step(nxt) if dest in skip else step(dest, ret + (nxt,))
            elif code.startswith('jmp'):
                cost = step(dest)
            else:
                cost = max(step(dest), step(nxt))
        else:
            require(code not in ('int3', '<unknown>') and not code.startswith('loop'),
                    f'unexpected {code} at {owner[p]} {p:x}')
            cost = step(nxt)
        active.remove(key)
        return cost + 1 if cost >= 0 else -1

    result = walk(start, stack, (0,) * len(limits))
    require(not end or reached, f'missing cut in {owner[start]}')
    require(result >= 0, f'no returning path from {owner[start]}')
    return result


# The longest walk includes all the unrolled burst iterations.
sys.setrecursionlimit(10000)
if args.self_test:
    # Two nested loops, then a separate loop. The outer latch is
    # earlier in memory than the header. The inner budget must reset.
    parse("""  10 <example>:
    10: jmp 0x13 <example+3>
    11: jcc 13
    12: jmp 17
    13: work
    14: work
    15: jcc 0x14
    16: jmp 11
    17: work
    18: jcc 17
    19: ret
    20 <panic>:
    20: ud2""".splitlines())
    limits = loops('example', 1, maximum=3)
    require(set(limits) == {0x13, 0x14, 0x17}, 'wrong loop headers')
    require(longest(sym['example'], limits=limits) == 1 + 2 * 7 + 1 + 4 + 1,
            'wrong nested loop cost')
    try:
        longest(sym['example'])
    except SystemExit as error:
        require('unbounded path' in str(error), str(error))
    else:
        sys.exit('intrcheck: accepted a cycle without a budget')
    print('intrcheck: CFG self-test passed')
    sys.exit(0)

parse(dump('-d', '-l', '--no-show-raw-insn').splitlines())
counts = {}
irq, prepare = 'sched_irq_exit', '__wrap_user_return_prepare'
gate = ('__wrap_intr_dispatch', irq, prepare)
counts['ENTRY_ASM_MAX'] = max(longest(sym[f'stub_{i}'], links=gate) for i in range(256))
# The alternate iret exit belongs to ENTRY_ASM_MAX.
syscall = 'syscall_entry'
counts['SYSCALL_EDGE_MAX'] = max(
    longest(p, links=(irq, prepare), cuts=[sym['intr_return_user']])
    for p in (boundary(syscall, 'cli'), sym['user_enter'], sym['user_return_to']))
counts['SYSCALL_EDGE_MAX'] = max(counts['SYSCALL_EDGE_MAX'],
                                 longest(sym[syscall], cuts=[after[boundary(syscall, 'sti')]]))

# Only the handler's tail jump is indirect. Fault dispatch has two
# returning destinations, and the unexpected-vector paths stop forever.
dispatch = 'intr_dispatch'
handler = one(p for p in by_fn[dispatch] if op(p).startswith('jmp') and target(p) is None)
counts['DISPATCH_MAX'] = longest(sym[dispatch], cuts=[handler],
                                 omit=('smp_stop_others', 'user_fault', 'uaccess_fixup')) + 1
counts['DISPATCH_FAULT_MAX'] = longest(sym[dispatch], links=('user_fault', 'uaccess_fixup'),
                                      omit=('smp_stop_others',), cuts=[handler])
table = {s: int(a, 16) for a, s in re.findall(
    r'^[ \t]*([0-9a-fA-F]+).*\s(uaccess_fixup_(?:start|end))[ \t]*$', dump('-t'), re.M)}
size = table['uaccess_fixup_end'] - table['uaccess_fixup_start']
require(size > 0 and size % 16 == 0, 'bad fixup table')
fix = 'uaccess_fixup'
counts['UACCESS_FIX_MAX'] = longest(sym[fix], limits=loops(fix, size // 16))

disable, restore = 'intr_disable', 'intr_set'
cli = boundary(disable, 'cli')
# Charge both helpers through ret, even after sti.
unmask = longest(sym[restore])
counts['RESTORE_MAX'] = unmask
masked = longest(cli)


def window(call, **kwargs):
    return masked + longest(after[call], stops=(restore,), **kwargs) + unmask


fault = 'user_fault'
remask = one(calls(fault, disable))
suffix = longest(after[remask]) if op(remask).startswith('call') else 0
counts['USER_FAULT_MAX'] = max(longest(sym[fault], stops=(restore,)) + unmask, masked + suffix)
# The first disable/restore pair in control-flow order belongs to
# thread_self. Later restores and the bad-rip exit unmask before blocking.
proc, user = 'proc_return_to_user', 'user_return_prepare'
initial = one(first_calls(sym[proc], disable))
nested = one(first_calls(after[initial], restore))
unmasks = set(calls(proc, restore)) - {nested}
remasks = set(calls(proc, disable)) - {initial}
require(unmasks and remasks and calls(user, restore), 'signal loop changed')
# The argument of intr_set is a trusted C fact. Include its entire
# body, and check every continuation of the signal loop's remask.
cuts = [after[p] for p in (*unmasks, *calls(user, restore))]
resume = after[one(calls(user, proc))]
counts['USER_RETURN_MAX'] = max(longest(sym[user], cuts=cuts),
                                *(longest(cli, stack=(resume, after[p]), cuts=cuts)
                                  for p in remasks))

# All inlined preempt_disable instances, identified by the call's
# debug location. Pin the census so disappearing debug info fails.
header = Path('concurrency/corelock_prims.h').read_text().splitlines()
ln = 1 + header.index('    bool was = intr_disable();')
preempt = [p for p in ins if target(p) == sym[disable] and
           re.search(rf'(?:/| )concurrency/corelock_prims\.h:{ln}(?::\d+)?$', line[p])]
require(len(preempt) == 18, f'review {len(preempt)} preempt_disable sites')
counts['SHORT_MAX'] = max(window(p) for p in preempt + [
    one(calls(f, disable)) for f in ('thread_may_block', 'kthread_sleeper')])
counts['LEND_BRACKET_MAX'] = window(one(calls('sched_relevel', disable)), links=('sched_requeue_lent',))
# wakelist_drain is batch-limited. Both schedule (inlined finish)
# and sched_finish can enqueue one outgoing thread after the pick.
require(c_limit('scheduler/wakelist.h', 'DRAIN_BATCH') ==
        literal(Path('scheduler/wakebatch.lean').read_text(), 'DRAIN_BATCH'), 'drain limit')
for callee, expected in [('sched_enqueue_home', ['schedule', 'sched_finish', 'wakelist_drain']),
                         ('sched_enqueue_lent', ['make_runnable_here', 'sched_enqueue_home'])]:
    require(sorted(owner[p] for p in ins if target(p) == sym[callee]) == sorted(expected),
            f'review callers of {callee}')
enqueue = ('sched_enqueue_lent',)
counts['ENQUEUE_HOME_MAX'] = max(longest(sym['sched_enqueue_home'], links=enqueue),
                                 window(one(calls('make_runnable_here', disable)), links=enqueue))

wrap = '__wrap_intr_dispatch'
counts['DISPATCH_IN'] = longest(sym[wrap], stops=(dispatch,))
invoke = one(p for p in calls(wrap, dispatch) if op(p).startswith('call'))
counts['DISPATCH_BACK'] = longest(after[invoke])
counts['RETURN_WRAP'] = longest(sym[prepare], links=(user,))

acq, rel = '__wrap_corelock_acquire', '__wrap_corelock_release'
real = 'corelock_acquire'
# Charge all of real acquire through a successful poll and return.
# Additional waiting belongs to the model. Count the successful poll
# again in record, which also prices the work seen by waiters.
spin = loops(real, 0)
plain = longest(sym[real], limits=spin)
entries = []
for fn in ('callout_set', 'callout_cancel', 'callout_run_due'):
    acquire = one(calls(fn, acq))
    starts = [p for p in calls(fn, disable)
              if acquire in first_calls(after[p], acq, restore, disable)]
    require(starts, f'missing masked acquire in {fn}')
    entries.extend(masked + longest(after[p], stops=(acq,)) for p in starts)
counts['CALLOUT_ENTER_MAX'] = max(entries) + plain

burst = 'kthread_burst'
start = one(calls(burst, disable))
require(calls(burst, 'callout_set'), 'missing burst arm')
counts['BURST_COUNT'] = c_limit('arch/x86_64/boot/start.c', 'BURST')
arms = loops(burst, counts['BURST_COUNT'], start=after[start], stops=(restore,))
counts['BURST_BRACKET_MAX'] = window(start, links=('callout_set',), limits=arms)
counts['SET_BODY_MAX'] = longest(sym['callout_set'], links=(acq, rel))

arenas = c_limit('vm/slot_arena_table.c', 'SLOT_ARENA_INSTANCES')
slot = loops('slot_arena_owns_lock', arenas)
held = Path('concurrency/lockorder_held.lean').read_text()
lock = 'concurrency/lockorder.c'
for key, cap in [('RQ_ADM', 'RQ_UNDER'), ('LENT_ADM', 'RQ_UNDER_LENT'),
                 ('CALLOUT_ADM', 'CALLOUT_UNDER')]:
    depth = literal(held, cap)
    if cap != 'CALLOUT_UNDER':
        require(depth == c_limit(lock, cap), f'{cap} differs from model')
    # Both the lender gate (sometimes unrolled) and order scan
    # examine at most the held depth.
    order = loops(acq, depth, stops=(real,), maximum=2)
    counts[key] = longest(sym[acq], limits={**order, **slot}, stops=(real,)) + plain

# Two preemption references rule out schedule (record_keeps_preempt_off).
record = after[one(calls(acq, real))]
counts['RECORD_MAX'] = longest(one(spin), limits=spin, stack=(record,), omit=('schedule',))
counts['SERVE_MAX'] = longest(sym['__wrap_corelock_serve'])


# The newest entry needs no back edge in either search or copy.
# Include real release and preempt_enable, with a pass charged separately.
def drop_limits(n):
    return {**slot, **loops(rel, n, maximum=2)}


counts['NEWEST_DROP'] = longest(sym[rel], limits=drop_limits(0), links=('schedule',))
depth = literal(Path('concurrency/lockorder_bound.lean').read_text(), 'CORE_DEPTH')
require(depth == c_limit(lock, 'CORE_DEPTH'), 'record depth differs from model')
counts['DROP_MASK'] = window(one(calls(rel, disable)), limits=drop_limits(depth))
counts['RECORD_MASK'] = window(one(first_calls(record, disable)))
# Include every standalone window in CHECK_MASK, even if another
# wrapper grows longer than the order check.
order = loops(acq, depth, stops=(real,), maximum=2)
counts['CHECK_MASK'] = max(
    window(p, limits=order if fn == acq else {}, omit=('schedule',))
    for fn in ('__wrap_xcall_issue', '__wrap_adaptive_acquire', '__wrap_adaptive_release',
               '__wrap_corelock_serve', '__wrap_thread_exit', 'lockorder_pager', wrap, prepare, acq)
    for p in calls(fn, disable))

hal = Path('arch/x86_64/hal/intr_off_max.lean').read_text()
cost = Path('concurrency/lockorder_cost.lean').read_text()
over = []
print('intrcheck: term           actual  bound  slack')
for key, count in counts.items():
    bound = literal(hal + '\n' + cost, key)
    print(f'  {key:24} {count:5}  {bound:5}  {bound - count:5}')
    if count > bound:
        over.append(f'{key}: actual {count} > Lean {bound}')
require(not over, ', '.join(over))
print(f'intrcheck: {len(counts)} bounds satisfied')
