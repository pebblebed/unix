# Copyright 2026 Pebblebed Management Company, LLC.
"""tools/corelocksites.py: every caller of a core lock in the linked
kernel, and which of them can run masked (PLAN.md, G8p, Part 2).

The default build binds each caller of corelock_acquire,
corelock_release and corelock_serve to concurrency/lockorder.c's
wrappers, whose work (the order check before the ticket, the record
after the acquire, the drop before the release) runs wherever the
caller runs. Where the caller is masked that work is in a masked
stretch, and arch/x86_64/INVARIANTS.md's table for INTR_OFF_MAX must
have a term for it. This lists the sites from the object code
(build/kernel.elf), as tools/stubcheck.py reads the stubs' reach:

  function    the function the call instruction is in (an inlined
              caller is its host)
  call        acquire, release or serve
  masked      `own`: the last of cli, sti, popf and iretq and of the
              calls of intr_disable, intr_set and intr_enable before
              the call, in the function's text, is a cli or
              intr_disable (the function masks before the call; a
              mask on another path is not seen); `reach`: the
              function is reached from a stub, from schedule, from
              sched_irq_exit or from sched_finish (it runs masked
              whatever it does itself); `called`: it is
              reached from a call another function makes under its
              own mask; `-`: none of these, so it is masked
              only if a caller outside those roots is, which is read

What `called` over-approximates, plainly: the function's text is read
in address order, not by its paths, so a call that follows an
intr_disable in the listing counts as made under it although a
branch between them unmasks (user_fault's printk, after its
intr_set(true) on another arm, is one); and whatever such a callee
reaches is marked too. A `called` row is therefore a row to READ,
not a finding, and a `-` row is not a proof either: a caller masked
by a mask the listing order hides would not be seen. Only `own` and
`reach` are checked. With -v a `called` row prints the chain of
callers that marked it, back to the call made after a mask in some
function's listing: that is the path to read.

It checks the `own` and `reach` ones against tools/corelocksites.allow: one
line a function, `function link`, the link of the interrupt chain
whose bound counts the wrapper's work there. A masked site in a
function not named fails; so does a line that matches nothing.

A step of `make` since G8p's L3 (the root Makefile, after the stub
check). What a passing run proves: every call of a core lock that is
masked by its own function's text or reached from a stub or the
scheduler's pass is in a function the allow-list names with a link.
What it does not: that the link named counts the work (that is the
line's reading, and the theorem it cites); that a `called` or `-`
row is unmasked (above); and a function that newly masks before a
call it already made shows as `own` and fails, which is the point.
Its one line when it passes:

  corelocksites: N calls of a core lock in M functions; K can run
  masked, each in a link named in tools/corelocksites.allow

Usage: python3 -I tools/corelocksites.py [--objdump llvm-objdump]
           [--elf build/kernel.elf] [-v]
"""

import argparse
import collections
import os
import re
import subprocess
import sys

CALLS = {'__wrap_corelock_acquire': 'acquire', '__wrap_corelock_release': 'release',
         '__wrap_corelock_serve': 'serve', 'corelock_acquire': 'acquire',
         'corelock_release': 'release', 'corelock_serve': 'serve'}
ROOTS = ['schedule', 'sched_irq_exit', 'sched_finish']
MASKS = {'intr_disable': 'cli', 'intr_set': 'sti', 'intr_enable': 'sti'}
FLAG = re.compile(r'\b(cli|sti|popfq?|iretq)\b')


def disassemble(objdump, elf):
    out = subprocess.run([objdump, '-d', '--no-show-raw-insn', elf], check=True,
                         capture_output=True, text=True).stdout
    funcs = collections.OrderedDict()
    cur = None
    for line in out.splitlines():
        m = re.match(r'^[0-9a-f]+ <([^>]+)>:$', line)
        if m:
            cur = m.group(1)
            funcs[cur] = []
            continue
        m = re.match(r'^\s*[0-9a-f]+:\s+(.*)$', line)
        if m and cur is not None:
            funcs[cur].append(m.group(1).strip())
    return funcs


def target(ins):
    m = re.match(r'^(call|jmp|j[a-z]+)\w*\s+.*<([^>+]+)(\+0x[0-9a-f]+)?>$', ins)
    return (m.group(1), m.group(2), m.group(3)) if m else None


def stubs(root):
    names = set()
    for d, _, files in os.walk(root):
        if '.lake' in d or '/user' in d or '/test' in d:
            continue
        for f in files:
            if f.endswith('.c'):
                text = open(os.path.join(d, f), errors='replace').read()
                names |= set(re.findall(r'intr_register\s*\([^,]+,\s*([A-Za-z_]\w*)\s*\)', text))
    return names


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--objdump', default='llvm-objdump')
    ap.add_argument('--elf', default='build/kernel.elf')
    ap.add_argument('--allow', default='tools/corelocksites.allow')
    ap.add_argument('-v', action='store_true')
    a = ap.parse_args()
    funcs = disassemble(a.objdump, a.elf)
    graph = {f: {t[1] for t in map(target, body) if t and t[1] != f and t[1] in funcs}
             for f, body in funcs.items()}
    reach = set()
    todo = [f for f in ROOTS + sorted(stubs('.')) if f in funcs]
    while todo:
        f = todo.pop()
        if f in reach or f == 'panic':
            continue
        reach.add(f)
        todo += graph[f]
    # functions called from under a mask a function takes itself
    under = set()
    why = {}                      # a function -> who called it on the way from a mask
    for f, body in funcs.items():
        state = None
        for ins in body:
            m = FLAG.search(ins.split()[0]) if ins else None
            if m:
                state = m.group(1)
            t = target(ins)
            if t and t[1] in MASKS and t[2] is None:
                state = MASKS[t[1]]
            elif t and state == 'cli' and t[1] in funcs and t[1] != f and t[1] not in CALLS:
                under.add(t[1])
                why.setdefault(t[1], f + ' (after its mask, in the listing)')
    todo = collections.deque(sorted(under))
    called = set()
    while todo:
        f = todo.popleft()
        if f in called or f == 'panic' or f in MASKS:
            continue
        called.add(f)
        for g in sorted(graph[f]):
            why.setdefault(g, f)
            todo.append(g)
    sites = []
    for f, body in funcs.items():
        if f.startswith('__wrap_') or f.startswith('__real_'):
            continue
        state = None
        for ins in body:
            m = FLAG.search(ins.split()[0]) if ins else None
            if m:
                state = m.group(1)
            t = target(ins)
            if t and t[1] in MASKS and t[2] is None:
                state = MASKS[t[1]]
            if t and t[1] in CALLS and t[2] is None:
                masked = 'own' if state == 'cli' else ('reach' if f in reach else
                                                       ('called' if f in called else '-'))
                sites.append((f, CALLS[t[1]], masked))
    allow = {}
    if os.path.exists(a.allow):
        for line in open(a.allow):
            line = line.split('#')[0].split()
            if line:
                allow[line[0]] = ' '.join(line[1:])
    bad = []
    used = set()
    rows = collections.Counter(sites)
    for (f, call, masked), k in sorted(rows.items()):
        link = allow.get(f, '')
        if masked in ('own', 'reach'):
            used.add(f)
            if not link:
                bad.append(f'{f}: a masked {call} of a core lock with no link named')
        if a.v:
            if masked == 'called' and not link:
                # the witness to read: who calls it, back to the masked call
                chain, g = [], f
                while g in why and len(chain) < 12:
                    g = why[g]
                    chain.append(g)
                    g = g.split(' ')[0]
                    if chain[-1].endswith(')'):
                        break
                link = 'read: via ' + ' <- '.join(chain)
            print(f'{f:34} {call:8} {k:2}  {masked:6} {link}')
    for f in sorted(set(allow) - used):
        bad.append(f'tools/corelocksites.allow names {f}, which has no masked site')
    for b in bad:
        print('corelocksites: ' + b)
    n = sum(rows.values())
    m = sum(k for (f, c, mk), k in rows.items() if mk in ('own', 'reach'))
    if bad:
        sys.exit(1)
    print(f'corelocksites: {n} calls of a core lock in {len({f for f, _, _ in rows})} functions; '
          f'{m} can run masked, each in a link named in tools/corelocksites.allow')


if __name__ == '__main__':
    main()
