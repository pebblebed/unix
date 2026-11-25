#!/usr/bin/env python3
# Copyright 2026 Pebblebed Management Company, LLC.
"""files/tmpfs_held_sim.py

A tmpfs's count of its nodes held from outside, on executions
(PLAN.md, x-tmpfs-busy; files/INVARIANTS.md, "A tmpfs's busy answer
is a count"). files/tmpfs.c's hand-out, public release and busy are
trusted C and their count is argued by reading; this is the argument
run, an instruction a step, any thread next.

The objects (files/tmpfs.h). A node has two vnodes:
  pub   the public one, the only one the core is ever handed. Its
        count is the emitted vnode_get's and vnode_put's, and every
        reference on it is from outside the filesystem: an open
        file, a filesystem context's root or cwd, a walk, a mount's
        record (its root; a vnode a mount covers);
  own   the filesystem's own: a name's reference (tmpfs_dir.c's,
        inside the name lock), a directory's parent word's, and a
        unit for each hold (below).
The mount has `held`.

Who moves what (files/tmpfs.c):
  hand-out  turns one reference on own, taken inside the filesystem
            (a lookup's, a parent's, a maker's), into one on pub.
            Where pub's count is not zero: a compare-and-swap that
            adds one to a count that is not zero, with no lock, and
            the own reference is put. Where it is zero: under the
            name lock, the count read again, `held` one more, then
            the count stored 1; the own reference stays, the hold's
            unit;
  put       the emitted vnode_put of pub. The put that takes the
            count to zero calls the public release: the unit put
            (vnode_put of own, which may free the node and put its
            parent's own), then `held` one fewer, the release's last
            touch of the mount;
  busy      under the mount lock and the name lock: held == 1 and
            the root's public count == 2 (the mount's and the
            unmounter's) is "not busy";
  teardown  after a not-busy answer: the mount unpublished under the
            mount lock, the two references to the root put (the
            second ends the root's hold: held 0), every node freed.

The invariant, checked after every step:
  count   held is the nodes whose public count is not zero, plus the
          public releases begun and not ended, plus the hand-outs
          between their add to held and their store of the count;
  unit    a node's own count is its records, its parent words and
          its holds' units, plus the references in a thread's hand;
  alive   nothing reads or writes a freed node or a freed mount; a
          node is freed once, with no record, no parent word and no
          public reference;
  quiet   from a not-busy answer to the end of the teardown no thread
          but the unmounter holds a public reference of the mount or
          is inside one of its operations, and the teardown finds
          every public count zero and every own count the node's
          records and parent words.
At the end of a run every reference is put and every name removed:
then held is 1 and the unmount must succeed (a count that only ever
says busy is caught here).

The program: threads at random cross into the mount (the root, under
the mount lock), duplicate and put public references, look a name
up, ask a directory's parent, create a file or a directory, link a
file under a second name, remove a name, and unmount.

    python3 -B files/tmpfs_held_sim.py [runs] [steps] [seed]

`mutant` turns one piece off and expects a failure from each:
  nocount   a hand-out from zero does not add to held
  twice     a public release takes two from held
  nolock    a hand-out from zero is made outside the name lock
  early     a public release takes from held before it puts its unit
  noroot    busy does not read the root's public count
  plain     a hand-out adds one to a public count that is zero, with
            no hold and no unit
  nounit    a hand-out that found a hold open keeps its own reference
  nobusy    busy answers "not busy" always (the judge's judge)

    python3 -B files/tmpfs_held_sim.py mutant

`directed` makes by hand the schedule the random runs find rarely: a
hand-out from zero inside busy's two reads (caught under nolock).
"""
import random
import sys

NTHREADS = 4
NAMES = 3


class Fail(Exception):
    pass


class Node:
    def __init__(self, nid, is_dir):
        self.id = nid
        self.is_dir = is_dir
        self.pub = 0                    # the public vnode's count
        self.own = 1                    # the filesystem's own: the maker's
        self.live = False               # a directory that takes names
        self.parent = None              # a directory's parent word
        self.ents = {}                  # a directory's records: name -> node
        self.nlink = 0                  # records naming it
        self.freed = False
        # ghosts
        self.pending = 0                # public releases begun and not ended


class Sim:
    def __init__(self, rng, mutant=None):
        self.rng = rng
        self.mutant = mutant
        self.nodes = []
        self.root = self.new_node(True)
        self.root.live = True
        self.root.parent = self.root
        self.root.own = 2               # the parent word's, and the mount's hold's unit
        self.root.pub = 1               # the mount's reference
        self.held = 1
        self.name_lock = None
        self.mount_lock = None
        self.mounted = True
        self.tf_freed = False
        self.midway = 0                 # ghost: hand-outs between held's add and the count's store
        self.quiet_for = None           # ghost: the unmounter, from its not-busy answer
        self.unmounted = False
        self.threads = [Thread(self, i) for i in range(NTHREADS)]

    def new_node(self, is_dir):
        n = Node(len(self.nodes), is_dir)
        self.nodes.append(n)
        return n

    # --- every access goes through these, so a freed object is seen ---

    def tf(self):
        if self.tf_freed:
            raise Fail('the mount is touched after its teardown')

    def nd(self, n):
        if n.freed:
            raise Fail('node %d is touched after it was freed' % n.id)
        return n

    def check(self):
        if self.tf_freed:
            return
        want = self.midway
        for n in self.nodes:
            want += n.pending               # a release that freed its node still owes its one
            if not n.freed and n.pub > 0:
                want += 1
        if self.held != want:
            raise Fail('count: held %d, the holds %d' % (self.held, want))
        hands = {}
        for t in self.threads:
            for n in t.own_hand:
                hands[n.id] = hands.get(n.id, 0) + 1
        for n in self.nodes:
            if n.freed:
                continue
            recs = sum(1 for d in self.nodes if not d.freed for x in d.ents.values() if x is n)
            words = sum(1 for d in self.nodes if not d.freed and d.parent is n)
            # A hold's unit: the node's while its public count is not zero; a
            # release pending has its hold's unit in its thread's hand.
            units = 1 if n.pub > 0 else 0
            if n.nlink != recs:
                raise Fail('unit: node %d nlink %d, records %d' % (n.id, n.nlink, recs))
            if self.mutant in ('plain', 'nounit'):
                continue                # the count's check catches these two by their consequences
            if n.own != recs + words + units + hands.get(n.id, 0):
                raise Fail('unit: node %d own %d, records %d words %d units %d hands %d'
                           % (n.id, n.own, recs, words, units, hands.get(n.id, 0)))
        if self.quiet_for is not None:
            for t in self.threads:
                if t is self.quiet_for:
                    continue
                if t.hand or t.inside:
                    raise Fail('quiet: thread %d holds or is inside the mount after a not-busy answer' % t.id)


class Thread:
    """One thread. `hand` is its public references (nodes, with
    repeats); `own_hand` the own references it holds inside an
    operation; `inside` whether it is inside an operation of the
    mount. An operation is a generator that yields before each
    instruction that reads or writes shared memory."""

    def __init__(self, sim, tid):
        self.sim = sim
        self.id = tid
        self.hand = []
        self.own_hand = []
        self.inside = False
        self.op = None
        self.blocked_on = None

    # --- locks ---

    def acquire(self, which):
        s = self.sim
        while getattr(s, which) is not None:
            self.blocked_on = which
            yield
        self.blocked_on = None
        setattr(s, which, self)
        yield

    def release(self, which):
        s = self.sim
        assert getattr(s, which) is self
        setattr(s, which, None)

    # --- the emitted vnode_put of the own vnode, and what its zero frees ---

    def own_put(self, n):
        s = self.sim
        while True:
            yield
            s.nd(n)
            if n.own == 0:
                raise Fail('node %d: own count put from zero' % n.id)
            n.own -= 1
            self.own_hand.remove(n)
            if n.own != 0:
                return
            # tmpfs_release: the orphan's parent word taken under the name lock, the node freed.
            yield from self.acquire('name_lock')
            s.tf()
            s.nd(n)
            parent = None
            if n.is_dir and not n.live and n.parent is not None:
                parent = n.parent
                n.parent = None
                self.own_hand.append(parent)    # the word's reference, now this thread's to put
            self.release('name_lock')
            yield
            # A release pending on n has put its unit by now (or own would not be
            # zero) and owes only its one from held, which is the mount's word.
            if n.ents or n.nlink or n.pub or n.parent is not None:
                raise Fail('node %d freed with a record, a word or a public reference' % n.id)
            s.tf()
            n.freed = True
            if parent is None:
                return
            n = parent

    # --- the emitted vnode_get and vnode_put of the public vnode ---

    def pub_get(self, n):
        yield
        s = self.sim
        s.nd(n)
        if n.pub == 0:
            raise Fail('node %d: public count taken from zero by a plain get' % n.id)
        n.pub += 1
        self.hand.append(n)

    def pub_put(self, n):
        s = self.sim
        yield
        s.nd(n)
        if n.pub == 0:
            raise Fail('node %d: public count put from zero' % n.id)
        n.pub -= 1
        self.hand.remove(n)
        if n.pub != 0:
            return
        # The public release.
        n.pending += 1
        self.own_hand.append(n)             # the hold's unit, this release's to put
        if s.mutant == 'early':
            yield
            s.tf()
            s.held -= 1
            n.pending -= 1
            yield from self.own_put(n)
            return
        yield from self.own_put(n)
        yield
        s.tf()
        s.held -= 2 if s.mutant == 'twice' else 1
        n.pending -= 1                      # a ghost of a node that may be freed: only counted

    # --- the hand-out: an own reference in the hand becomes a public one ---

    def hand_out(self, n):
        s = self.sim
        if s.mutant == 'plain':
            yield
            s.nd(n)
            n.pub += 1
            self.hand.append(n)
            yield from self.own_put(n)
            return
        while True:
            yield
            c = s.nd(n).pub                 # the load
            if c == 0:
                break
            yield
            if s.nd(n).pub == c:            # the compare-and-swap, of a count that is not zero
                n.pub = c + 1
                self.hand.append(n)
                if s.mutant == 'nounit':
                    self.own_hand.remove(n)
                    return
                yield from self.own_put(n)
                return
        locked = s.mutant != 'nolock'
        if locked:
            yield from self.acquire('name_lock')
        while True:
            yield
            c = s.nd(n).pub
            if c != 0:
                yield
                if s.nd(n).pub == c:
                    n.pub = c + 1
                    self.hand.append(n)
                    if locked:
                        self.release('name_lock')
                    yield from self.own_put(n)
                    return
                continue
            yield
            s.tf()
            if s.mutant != 'nocount':
                s.held += 1
                s.midway += 1
            yield
            if s.nd(n).pub != 0:
                if locked:
                    raise Fail('node %d: public count left zero under the name lock' % n.id)
                # nolock: two hand-outs from zero may meet; the second's store is the bug's.
            n.pub += 1
            if s.mutant != 'nocount':
                s.midway -= 1
            self.own_hand.remove(n)         # the unit: the hold's from here
            self.hand.append(n)
            if locked:
                self.release('name_lock')
            return

    # --- the operations ---

    def op_cross(self):
        s = self.sim
        yield from self.acquire('mount_lock')
        if s.mounted:
            self.inside = True
            yield from self.pub_get(s.root)
        self.release('mount_lock')
        self.inside = False

    def op_dup(self, n):
        self.inside = True
        yield from self.pub_get(n)
        self.inside = False

    def op_put(self, n):
        self.inside = True
        yield from self.pub_put(n)
        self.inside = False

    def op_lookup(self, d, name):
        s = self.sim
        self.inside = True
        yield from self.acquire('name_lock')
        s.tf()
        x = s.nd(d).ents.get(name)
        if x is not None:
            yield
            s.nd(x).own += 1                # the lookup's get, inside the section
            self.own_hand.append(x)
        self.release('name_lock')
        if x is not None:
            yield from self.hand_out(x)
        self.inside = False

    def op_parent(self, d):
        s = self.sim
        self.inside = True
        yield from self.acquire('name_lock')
        s.tf()
        p = s.nd(d).parent
        if p is not None:
            yield
            s.nd(p).own += 1
            self.own_hand.append(p)
        self.release('name_lock')
        if p is not None:
            yield from self.hand_out(p)
        self.inside = False

    def insert(self, d, name, x, make_dir):
        """tmpfs_dir_insert: the record, the name's reference, a new
        directory's parent word, in one section. The node the name
        has already, with a reference, or None."""
        s = self.sim
        yield from self.acquire('name_lock')
        s.tf()
        was = s.nd(d).ents.get(name)
        made = False
        if was is not None:
            yield
            s.nd(was).own += 1
            self.own_hand.append(was)
        elif d.live:
            yield
            s.nd(x).own += 1                # the name's
            x.nlink += 1
            d.ents[name] = x
            if make_dir:
                yield
                x.live = True
                s.nd(d).own += 1            # the parent word's
                x.parent = d
            made = True
        self.release('name_lock')
        return was, made

    def op_create(self, d, name, is_dir):
        s = self.sim
        self.inside = True
        yield
        s.tf()
        n = s.new_node(is_dir)              # one own reference, the maker's
        self.own_hand.append(n)
        was, made = yield from self.insert(d, name, n, is_dir)
        if made:
            yield from self.hand_out(n)     # the maker's reference is the caller's public one
        else:
            yield from self.own_put(n)      # nothing was made: the node is released
            if was is not None:
                yield from self.hand_out(was)
        self.inside = False

    def op_link(self, x, d, name):
        self.inside = True
        was, made = yield from self.insert(d, name, x, False)
        if was is not None:
            yield from self.own_put(was)
        self.inside = False

    def op_remove(self, d, name):
        s = self.sim
        self.inside = True
        yield from self.acquire('name_lock')
        s.tf()
        x = s.nd(d).ents.get(name)
        took = False
        if x is not None and not (x.is_dir and x.ents):
            yield
            del d.ents[name]
            s.nd(x).nlink -= 1
            if x.is_dir:
                x.live = False              # a dead directory: its parent word stays to its release
            self.own_hand.append(x)         # the name's reference, this thread's to put
            took = True
        self.release('name_lock')
        if took:
            yield from self.own_put(x)      # tmpfs_unlinked, after the release
        self.inside = False

    def op_umount(self):
        """sys_umount2 of a thread that holds the root (its walk's)."""
        s = self.sim
        root = s.root
        yield from self.acquire('mount_lock')
        if not s.mounted:
            self.release('mount_lock')
            return
        yield from self.acquire('name_lock')
        if s.mutant == 'nobusy':
            h, r = 1, 2
        else:
            yield
            s.tf()
            h = s.held
            yield
            r = 2 if s.mutant == 'noroot' else s.nd(root).pub
        self.release('name_lock')
        if h != 1 or r != 2:
            self.release('mount_lock')
            return                          # EBUSY
        s.quiet_for = self
        s.check()
        yield
        s.mounted = False                   # unpublished, under the mount lock
        self.release('mount_lock')
        # The mount's reference and the caller's: the second ends the root's hold.
        self.hand.append(root)
        yield from self.pub_put(root)
        yield from self.pub_put(root)
        yield
        # The teardown: every node freed; what must be so is checked.
        if s.held != 0:
            raise Fail('teardown: held %d' % s.held)
        for n in s.nodes:
            if n.freed:
                continue
            if n.pub != 0 or n.pending != 0:
                raise Fail('teardown: node %d has a public reference or a release pending' % n.id)
            recs = n.nlink
            words = sum(1 for d in s.nodes if not d.freed and d.parent is n)
            if n.own != recs + words:
                raise Fail('teardown: node %d own %d, records %d and words %d' % (n.id, n.own, recs, words))
        for n in s.nodes:
            n.freed = True
        s.tf_freed = True
        s.unmounted = True
        s.quiet_for = None


def pick_op(t, rng, draining):
    """The next operation of an idle thread, or None."""
    s = t.sim
    if s.unmounted:
        return None
    hand = t.hand
    if draining:
        if hand:
            return t.op_put(hand[0])
        return None
    k = rng.randrange(100)
    if not hand:
        return t.op_cross() if k < 80 else None
    n = rng.choice(hand)
    name = rng.randrange(NAMES)
    if k < 8:
        return t.op_cross()
    if k < 14:
        return t.op_dup(n)
    if k < 38:
        return t.op_put(n)
    if k < 52 and n.is_dir:
        return t.op_lookup(n, name)
    if k < 58 and n.is_dir:
        return t.op_parent(n)
    if k < 72 and n.is_dir:
        return t.op_create(n, name, rng.randrange(3) == 0)
    if k < 78 and n.is_dir:
        files = [x for x in hand if not x.is_dir]
        if files:
            return t.op_link(rng.choice(files), n, name)
    if k < 90 and n.is_dir:
        return t.op_remove(n, name)
    if k < 100 and n is s.root and hand.count(s.root) == 1:
        return t.op_umount()
    return t.op_put(n)


def step(s, t):
    """One instruction of thread t. False when it could not move."""
    if t.op is None:
        return False
    if t.blocked_on is not None and getattr(s, t.blocked_on) is not None:
        return False
    try:
        next(t.op)
    except StopIteration:
        t.op = None
    s.check()
    return True


def drain(s, rng):
    """Every operation finished, every reference put, every name
    removed by a thread that crosses in for it; then the unmount
    must succeed."""
    for _ in range(100000):
        busy = [t for t in s.threads if t.op is not None]
        if busy:
            step(s, rng.choice(busy))
            continue
        todo = [t for t in s.threads if t.hand]
        if todo:
            t = todo[0]
            t.op = t.op_put(t.hand[0])
            continue
        break
    else:
        raise Fail('the run does not drain')
    if s.unmounted:
        return
    t = s.threads[0]

    def run(op):
        t.op = op
        while t.op is not None:
            if not step(s, t):
                raise Fail('the cleaner cannot move')

    # Remove every name, deepest first, each through public references the cleaner walks to.
    def clean(d):
        for name in list(d.ents):
            x = d.ents[name]
            if x.is_dir:
                before = len(t.hand)
                run(t.op_lookup(d, name))
                if len(t.hand) != before + 1:
                    raise Fail('the cleaner looked a name up and holds nothing')
                clean(x)
                run(t.op_put(x))
            run(t.op_remove(d, name))
    run(t.op_cross())
    clean(s.root)
    if s.held != 1 or s.root.pub != 2:
        raise Fail('at rest: held %d and the root\'s public count %d, not 1 and 2' % (s.held, s.root.pub))
    live = [n.id for n in s.nodes if not n.freed and n is not s.root]
    if live:
        raise Fail('at rest: nodes %s were never freed' % live)
    run(t.op_umount())
    if not s.unmounted:
        raise Fail('at rest: the unmount answers busy')


def one(rng, steps, mutant=None):
    s = Sim(rng, mutant)
    for _ in range(steps):
        t = rng.choice(s.threads)
        if t.op is None:
            t.op = pick_op(t, rng, False)
        step(s, t)
        if s.unmounted and all(x.op is None for x in s.threads):
            break
    drain(s, rng)


def run(runs, steps, seed, mutant=None):
    for i in range(runs):
        rng = random.Random(seed * 1000003 + i)
        try:
            one(rng, steps, mutant)
        except Fail as e:
            return 'run %d: %s' % (i, e)
    return None


def directed(mutant=None):
    """A holds the root and looks up a name whose node is not held:
    its hand-out from zero is run inside B's busy, between B's read
    of held and its read of the root's count, and A then puts the
    root. With the hand-out under the name lock it cannot be so run:
    A waits for B's section."""
    rng = random.Random(1)
    s = Sim(rng, mutant)
    a, b = s.threads[0], s.threads[1]

    def run(t, op):
        t.op = op
        while t.op is not None:
            if not step(s, t):
                raise Fail('directed: thread %d cannot move' % t.id)

    try:
        run(a, a.op_cross())
        run(a, a.op_create(s.root, 0, False))
        f = [n for n in a.hand if n is not s.root][0]
        run(a, a.op_put(f))                 # the file is named and not held
        run(b, b.op_cross())
        # A's lookup, to just before its hand-out's first load.
        a.op = a.op_lookup(s.root, 0)
        while not a.own_hand:
            step(s, a)
        while s.name_lock is a:
            step(s, a)
        # B's unmount: A still holds the root, so B must answer busy; and A's
        # hand-out runs wherever it can beside B's section.
        b.op = b.op_umount()
        for _ in range(4):                  # the two locks taken, held read
            step(s, b)
        for _ in range(12):
            if a.op is not None:
                step(s, a)                  # under the lock: A waits here
        if a.op is not None and a.blocked_on is None and s.root in a.hand:
            pass
        # A puts the root as soon as its hand-out is done.
        while b.op is not None or a.op is not None:
            if a.op is None and s.root in a.hand and not s.unmounted:
                a.op = a.op_put(s.root)
            moved = False
            if a.op is not None:
                moved = step(s, a) or moved
            if not moved and b.op is not None:
                moved = step(s, b) or moved
            if not moved:
                raise Fail('directed: nobody can move')
        for t in (a, b):
            while t.hand and not s.unmounted:
                run(t, t.op_put(t.hand[0]))
    except Fail as e:
        return str(e)
    return None


MUTANTS = ['nocount', 'twice', 'nolock', 'early', 'noroot', 'plain', 'nounit', 'nobusy']


def main():
    if len(sys.argv) > 1 and sys.argv[1] == 'mutant':
        bad = 0
        for m in MUTANTS:
            got = run(4000, 400, 1, m)
            print('mutant %-8s %s' % (m, got if got else 'NOT CAUGHT'))
            bad += got is None
        sys.exit(1 if bad else 0)
    if len(sys.argv) > 1 and sys.argv[1] == 'directed':
        got = directed()
        print('directed, as written: %s' % (got if got else 'holds'))
        bad = got is not None
        got = directed('nolock')
        print('directed, nolock:     %s' % (got if got else 'NOT CAUGHT'))
        sys.exit(1 if bad or got is None else 0)
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    steps = int(sys.argv[2]) if len(sys.argv) > 2 else 400
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    got = run(runs, steps, seed)
    if got:
        print('FAIL', got)
        sys.exit(1)
    print('PASS %d runs of %d steps' % (runs, steps))


if __name__ == '__main__':
    main()
