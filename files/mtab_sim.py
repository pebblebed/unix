#!/usr/bin/env python3
# Copyright 2026 Pebblebed Management Company, LLC.
"""The mount table after boot, on executions (PLAN.md, u1b).

The design files/mtabd.lean proves, written out by hand a shared-word
instruction a step, with walks on several CPUs crossing mounts both
ways and holding vnodes over stalls, mounters and unmounters:

  * the records are a pool linked once (the list never changes); a
    record is dead (both words NULL), claimed (mount_alloc), or
    published (root set, then covered);
  * mount_rooted_at(dir) and mount_covering(w) read with no lock;
  * mount_up(m, dir) and mount_down(m, w) take the mount lock, look
    again (m->root == dir; m->covered == w), read the other word and
    take the reference inside the lock;
  * mount_add(m, at, root) under the lock refuses a mount on a
    mount's root, on a covered vnode (the vnode's flag), or of a root
    that is covered or not the record's; then flag, reference, root,
    covered, in that order;
  * mount_remove(m, r) under the lock refuses a record whose root is
    not r, the root mount, and a busy filesystem (the filesystem's
    answer, one step here); then covered, flag, root are cleared, the
    lock released, the covered vnode put.

Checked after every step: the lock's exclusion; the count's equation
(a vnode's count is the references kept elsewhere, the mount words
naming it, and what the CPUs hold); no reference taken to a vnode
whose count is zero or whose filesystem is torn down; at most one
record covers a vnode and its flag is set; no mount on a mount's
root; a root's mnt is its record; the table at every instant one of
files/naming.lean's Boot; a claimed record is some CPU's. Checked of
every crossing: its answer is the table's at some instant between
its call and its return. Checked of every walk: it arrives where the
path names in the world its own crossings saw; and counted, with the
first one printed: the walks whose answer no table that held during
the walk gives (the mixture).

    python3 files/mtab_sim.py                 # about a minute
    python3 files/mtab_sim.py --mutants       # each must fail

Last line "mtab_sim: R runs of S steps, every check held; ...".
"""
import random
import sys

NM = 4            # records: 1 the root mount, 2..NM the pool
PER = 5           # vnodes a filesystem: root, a, b, a/c, f
NAMES = ["a", "b", "c", "f"]


class Bad(Exception):
    pass


def vn(m, i):
    return (m - 1) * PER + i + 1


class World:
    def __init__(self, ncpu, rng, mut):
        self.rng = rng
        self.mut = mut
        self.ncpu = ncpu
        self.nv = NM * PER
        self.vmnt = [0] + [(v - 1) // PER + 1 for v in range(1, self.nv + 1)]
        self.mroot = [0] * (NM + 1)
        self.mcov = [0] * (NM + 1)
        self.mstate = [0] * (NM + 1)
        self.vcovd = [0] * (self.nv + 1)
        self.vcnt = [0] * (self.nv + 1)
        self.ext = [0] * (self.nv + 1)
        self.alive = [False] * (NM + 1)
        self.gen = [0] * (NM + 1)          # which instance of its filesystem a record's vnodes are
        self.lock = None
        self.t = 0
        self.hold = [dict() for _ in range(ncpu)]
        self.stake = [0] * ncpu
        self.hist = []
        self.ev = dict.fromkeys(
            ["down", "up", "down_stale", "up_stale", "add", "add_refused", "full", "remove", "ebusy",
             "einval", "walk", "raced", "mixture", "enoent"], 0)
        self.mix_example = None
        # the boot: the root mount, published, covering nothing
        self.fs_make(1)
        self.mstate[1] = 1
        self.mroot[1] = vn(1, 0)
        self.vcnt[vn(1, 0)] += 1
        self.snap()

    # --- a filesystem's own -------------------------------------------
    def fs_make(self, m):
        for i in range(PER):
            v = vn(m, i)
            if self.vcnt[v] != 0:
                raise Bad(f"fs_make: vnode {v} has count {self.vcnt[v]}")
            self.vcnt[v] = 1
            self.ext[v] = 1
        self.alive[m] = True
        self.gen[m] += 1

    def fs_unmake(self, m):
        for i in range(PER):
            v = vn(m, i)
            if self.vcnt[v] != 1:
                raise Bad(f"teardown of mount {m}: vnode {v} still has count {self.vcnt[v]}")
            self.vcnt[v] = 0
            self.ext[v] = 0
        self.alive[m] = False

    def fs_lookup(self, d, name):
        m = self.vmnt[d]
        i = (d - 1) % PER
        if name == "..":
            j = {0: 0, 1: 0, 2: 0, 3: 1, 4: None}[i]
        elif i == 0:
            j = {"a": 1, "b": 2, "f": 4}.get(name)
        elif i == 1:
            j = {"c": 3}.get(name)
        else:
            j = None
        return None if j is None else vn(m, j)

    def is_dir(self, v):
        return (v - 1) % PER != 4

    # --- the table as a value -------------------------------------------
    def snap(self):
        self.hist.append((self.t, tuple(self.mroot), tuple(self.mcov), tuple(self.gen)))

    def tag(self, v):
        """A vnode with its filesystem's instance: the sim reuses a
        record's vnodes, a kernel would not."""
        return (v, self.gen[self.vmnt[v]]) if v else 0

    def get(self, k, v, why):
        if self.vcnt[v] == 0 or not self.alive[self.vmnt[v]]:
            raise Bad(f"cpu {k}: reference taken to vnode {v}, count {self.vcnt[v]}, at {why}")
        self.vcnt[v] += 1
        self.hold[k][v] = self.hold[k].get(v, 0) + 1

    def put(self, k, v):
        if self.vcnt[v] == 0 or self.hold[k].get(v, 0) == 0:
            raise Bad(f"cpu {k}: put of vnode {v} not held")
        self.vcnt[v] -= 1
        self.hold[k][v] -= 1


def ra_of(vmnt, mroot, d):
    m = vmnt[d]
    return m if m and mroot[m] == d else 0


def cv_of(mcov, w):
    for m in range(1, NM + 1):
        if mcov[m] == w:
            return m
    return 0


def tagged(W, tab, v):
    return (v, tab[3][W.vmnt[v]]) if v else 0


def down_of(tab, w):
    _, mroot, mcov, _ = tab
    m = cv_of(mcov, w) if w else 0
    return mroot[m] if m else 0


def up_of(W, tab, d):
    _, mroot, mcov, _ = tab
    m = ra_of(W.vmnt, mroot, d)
    return mcov[m] if m else 0


def walk_fixed(W, up, down, start, path):
    """The walk over one table: where the path arrives, or an error."""
    cur = start
    for name in path:
        if not W.is_dir(cur):
            return "ENOTDIR"
        if name == "..":
            c = up(cur)
            while c:
                cur = c
                c = up(cur)
        w = W.fs_lookup(cur, name)
        if w is None:
            return "ENOENT"
        c = down(w)
        cur = c if c else w
    return cur


# --- the emitted functions, a shared-word instruction a yield ----------

def acquire(W, k):
    while True:
        yield
        if W.lock is None:
            W.lock = k
            return


def release(W, k):
    yield
    if W.lock != k:
        raise Bad(f"cpu {k} releases a lock it does not hold")
    W.lock = None


def rooted_at(W, k, d, out):
    m = W.vmnt[d]
    yield
    out.append(m if m and W.mroot[m] == d else 0)


def covering(W, k, w, out):
    for m in range(1, NM + 1):
        yield
        if W.mcov[m] == w:
            out.append(m)
            return
    out.append(0)


def mount_down(W, k, m, w, out):
    locked = W.mut != "nolock"
    if locked:
        yield from acquire(W, k)
    yield
    c0 = W.mcov[m]
    x = 0
    if c0 == w or W.mut == "nolook":
        yield
        x = W.mroot[m]
        if x:
            yield
            W.get(k, x, "mount_down")
    if locked:
        yield from release(W, k)
    out.append(x)


def mount_up(W, k, m, d, out):
    locked = W.mut != "nolock"
    if locked:
        yield from acquire(W, k)
    yield
    r0 = W.mroot[m]
    x = 0
    if r0 == d or W.mut == "nolook":
        yield
        x = W.mcov[m]
        if x:
            yield
            W.get(k, x, "mount_up")
    if locked:
        yield from release(W, k)
    out.append(x)


def mount_add(W, k, m, at, root, out):
    yield from acquire(W, k)
    r = 0
    mm = W.vmnt[at]
    yield
    if mm and W.mroot[mm] == at and W.mut != "stack":
        r = "EBUSY"
    if not r and W.vmnt[root] != m:
        r = "EINVAL"
    if not r:
        yield
        if W.vcovd[root] and W.mut != "rootcov":
            r = "EBUSY"
    if not r:
        yield
        old, W.vcovd[at] = W.vcovd[at], 1
        if old and W.mut != "noflag":
            r = "EBUSY"
    if not r:
        yield
        W.get(k, at, "mount_add")
        if W.mut == "covfirst":
            yield
            W.mcov[m] = at
            W.hold[k][at] -= 1
            W.snap()
            yield
            W.mroot[m] = root
            W.hold[k][root] -= 1
            W.stake[k] = 0
            W.snap()
        else:
            yield
            W.mroot[m] = root
            W.hold[k][root] -= 1           # the filesystem's gift, the record's now
            W.stake[k] = 0
            W.snap()
            yield
            W.mcov[m] = at
            W.hold[k][at] -= 1             # the reference taken above, the record's now
            W.snap()
    yield from release(W, k)
    out.append(r)


def mount_remove(W, k, m, r, out):
    yield from acquire(W, k)
    res = 0
    yield
    if W.mroot[m] != r:
        res = "EINVAL"
    c = 0
    if not res:
        yield
        c = W.mcov[m]
        if c == 0:
            res = "EINVAL"
    if not res and W.mut != "nobusy":
        yield                              # the filesystem's answer, one step
        for i in range(PER):
            v = vn(m, i)
            base = 1 + (2 if i == 0 else 0)   # its own; the record's and the caller's on the root
            if W.vcnt[v] != base:
                res = "EBUSY"
    if not res:
        yield
        W.mcov[m] = 0
        W.hold[k][c] = W.hold[k].get(c, 0) + 1
        W.snap()
        yield
        W.vcovd[c] = 0
        yield
        W.mroot[m] = 0
        W.hold[k][r] = W.hold[k].get(r, 0) + 1
        W.stake[k] = m
        W.snap()
    yield from release(W, k)
    if not res:
        yield
        W.put(k, c)
    out.append(res)


# --- the callers ---------------------------------------------------------

def stall(W, long=False):
    x = W.rng.random()
    if x < 0.05:
        for _ in range(W.rng.randrange(1500, 5000) if long and x < 0.01 else W.rng.randrange(50, 400)):
            yield


def vfs_step(W, k, d, name, log):
    """One component from d (held); returns the vnode arrived at, held,
    or an error with nothing held."""
    if not W.is_dir(d):
        W.put(k, d)
        return "ENOTDIR"
    if name == "..":
        while True:
            t0 = W.t
            out = []
            yield from rooted_at(W, k, d, out)
            m = out[0]
            c = 0
            if m:
                yield from stall(W)
                out = []
                yield from mount_up(W, k, m, d, out)
                c = out[0]
                W.ev["up" if c else "up_stale"] += 1
            log.append(("up", d, c, t0, W.t, W.tag(c)))
            if not c:
                break
            yield
            W.put(k, d)
            d = c
    yield
    w = W.fs_lookup(d, name)
    if w is not None:
        W.get(k, w, "lookup")
    yield
    W.put(k, d)
    if w is None:
        return "ENOENT"
    yield from stall(W)
    t0 = W.t
    out = []
    yield from covering(W, k, w, out)
    m = out[0]
    c = 0
    if m:
        yield from stall(W, True)          # long enough for the record to be removed and used again
        out = []
        yield from mount_down(W, k, m, w, out)
        c = out[0]
        W.ev["down" if c else "down_stale"] += 1
    log.append(("down", w, c, t0, W.t, W.tag(c)))
    if c:
        yield
        W.put(k, w)
        w = c
    return w


def walk(W, k, path, log):
    yield
    cur = vn(1, 0)
    W.get(k, cur, "the root")
    for name in path:
        cur = yield from vfs_step(W, k, cur, name, log)
        if isinstance(cur, str):
            return cur
        yield from stall(W)
    return cur


def check_walk(W, k, path, log, t0, res):
    W.ev["walk"] += 1
    if res == "ENOENT":
        W.ev["enoent"] += 1
    # each crossing: the table's answer at some instant of the crossing
    tabs = [h for i, h in enumerate(W.hist)
            if h[0] <= W.t and (i + 1 == len(W.hist) or W.hist[i + 1][0] > t0)]
    for kind, x, c, a, b, ct in log:
        ok = False
        for i, h in enumerate(W.hist):
            if h[0] > b or (i + 1 < len(W.hist) and W.hist[i + 1][0] <= a):
                continue
            if tagged(W, h, down_of(h, x) if kind == "down" else up_of(W, h, x)) == ct:
                ok = True
                break
        if not ok:
            raise Bad(f"cpu {k}: crossing {kind} at {x} answered {c}, which no table of its time gives")
    # the world the walk saw
    seen = {}
    consistent = True
    for kind, x, c, _, _, _ in log:
        if seen.setdefault((kind, x), c) != c:
            consistent = False
    if consistent:
        want = walk_fixed(W, lambda d: seen.get(("up", d), 0), lambda w: seen.get(("down", w), 0), vn(1, 0), path)
        if want != res:
            raise Bad(f"cpu {k}: path {path} arrived at {res}, the world it saw names {want}")
    answers = [walk_fixed(W, lambda d, h=h: up_of(W, h, d), lambda w, h=h: down_of(h, w), vn(1, 0), path)
               for h in tabs]
    if len(tabs) > 1:
        W.ev["raced"] += 1
    if res not in answers:
        W.ev["mixture"] += 1
        if W.mix_example is None:
            W.mix_example = (path, res, answers, [(h[1], h[2]) for h in tabs], log)
        if W.mut == "nomix":
            raise Bad("a mixture")


def cpu_main(W, k):
    rng = W.rng
    while True:
        op = rng.randrange(10)
        path = [rng.choice(NAMES + ["..", "a", "a"]) for _ in range(rng.randrange(1, 6))]
        log = []
        t0 = W.t
        if op < 6:
            res = yield from walk(W, k, path, log)
            check_walk(W, k, path, log, t0, res)
            if not isinstance(res, str):
                yield from stall(W)
                yield
                W.put(k, res)
        elif op < 8:
            # a mounter: a record, the filesystem's mount, a place, the add
            m = rng.randrange(2, NM + 1)
            yield
            if W.mstate[m] != 0:
                W.ev["full"] += 1
                continue
            W.mstate[m] = 1
            W.stake[k] = m
            yield
            W.fs_make(m)
            root = vn(m, 0)
            W.vcnt[root] += 1
            W.hold[k][root] = W.hold[k].get(root, 0) + 1
            at = yield from walk(W, k, path, log)
            r = "ENOENT" if isinstance(at, str) else 0
            if not r:
                yield from stall(W)
                out = []
                yield from mount_add(W, k, m, at, root, out)
                r = out[0]
                yield
                W.put(k, at)
            if r:
                W.ev["add_refused"] += 1
                yield
                W.put(k, root)
                yield
                W.fs_unmake(m)
                if W.mut != "leak":
                    yield
                    W.mstate[m] = 0
                    W.stake[k] = 0
            else:
                W.ev["add"] += 1
        else:
            # an unmounter: walk to a mount's root, ask, remove
            r = yield from walk(W, k, path, log)
            if isinstance(r, str):
                continue
            out = []
            yield from rooted_at(W, k, r, out)
            m = out[0]
            res = "EINVAL"
            if m:
                out = []
                yield from mount_remove(W, k, m, r, out)
                res = out[0]
            if res == 0:
                W.ev["remove"] += 1
                yield
                W.put(k, r)                # the caller's own
                yield
                W.put(k, r)                # the record's, handed back by the remove
                yield
                W.fs_unmake(m)
                yield
                W.mstate[m] = 0
                W.stake[k] = 0
            else:
                W.ev["ebusy" if res == "EBUSY" else "einval"] += 1
                yield
                W.put(k, r)


def check(W):
    for v in range(1, W.nv + 1):
        held = sum(h.get(v, 0) for h in W.hold)
        words = sum(1 for m in range(1, NM + 1) if W.mroot[m] == v) + \
            sum(1 for m in range(1, NM + 1) if W.mcov[m] == v)
        if W.vcnt[v] != W.ext[v] + words + held:
            raise Bad(f"vnode {v}: count {W.vcnt[v]}, kept elsewhere {W.ext[v]}, words {words}, held {held}")
    for m in range(1, NM + 1):
        c, r = W.mcov[m], W.mroot[m]
        if c:
            if not W.vcovd[c]:
                raise Bad(f"record {m} covers {c}, whose flag is clear")
            if any(W.mcov[j] == c for j in range(1, NM + 1) if j != m):
                raise Bad(f"two records cover {c}")
            if ra_of(W.vmnt, W.mroot, c):
                raise Bad(f"record {m} is mounted on {c}, a mount's root")
            if not r:
                raise Bad(f"record {m} covers {c} and has no root")
        if r and W.vmnt[r] != m:
            raise Bad(f"record {m}'s root {r} is another's")
        if (r or c) and W.mstate[m] == 0:
            raise Bad(f"record {m} is free and names a vnode")
        if W.mstate[m] == 1 and not r and not any(s == m for s in W.stake):
            raise Bad(f"record {m} is claimed, unpublished and nobody's")
    # Boot, of the table as it is: rooted, covered (flat is above)
    h = W.hist[-1]
    for w in range(1, W.nv + 1):
        x = down_of(h, w)
        if x and up_of(W, h, x) != w:
            raise Bad(f"down {w} is {x}, whose way up is not {w}")
        c = up_of(W, h, w)
        if c and down_of(h, c) != w:
            raise Bad(f"up {w} is {c}, which {w} does not cover")


def run(seed, ncpu, steps, mut):
    rng = random.Random(seed)
    W = World(ncpu, rng, mut)
    cpus = [cpu_main(W, k) for k in range(ncpu)]
    for _ in range(steps):
        k = rng.randrange(ncpu)
        W.t += 1
        next(cpus[k])
        check(W)
    return W


# "rootcov" (mount_add's test that the new root is not covered) is not
# among them: no run here covers a root before its record is published,
# since nobody holds it; the test is for files/mtabd.lean's model, where
# a filesystem may hand out any vnode.
MUTANTS = ["nolock", "nolook", "stack", "noflag", "covfirst", "nobusy", "leak"]


def main():
    args = sys.argv[1:]
    runs, steps = 24, 60000
    if "--mutants" in args:
        failed = 0
        for mut in MUTANTS:
            why = None
            for seed in range(1, 41):
                try:
                    run(seed, 4, steps, mut)
                except Bad as e:
                    why = str(e)
                    break
            print(f"mutant {mut}: {'fails: ' + why if why else 'SURVIVES'}")
            failed += why is not None
        print(f"mtab_sim --mutants: {failed} of {len(MUTANTS)} failed")
        sys.exit(0 if failed == len(MUTANTS) else 1)
    tot = {}
    example = None
    for seed in range(1, runs + 1):
        try:
            W = run(seed, 2 + seed % 4, steps, None)
        except Bad as e:
            print(f"mtab_sim: seed {seed}: {e}")
            sys.exit(1)
        for key, n in W.ev.items():
            tot[key] = tot.get(key, 0) + n
        example = example or W.mix_example
    need = ["down", "up", "add", "add_refused", "remove", "ebusy", "raced", "mixture", "walk"]
    missing = [key for key in need if tot.get(key, 0) == 0]
    if example:
        path, res, answers, tabs, log = example
        print("a mixture: the path", "/" + "/".join(path), "arrived at", res)
        for (mroot, mcov), a in zip(tabs, answers):
            print("   the table (root, covered):", [(mroot[m], mcov[m]) for m in range(1, NM + 1)], "names", a)
        print("   its crossings (kind, at, answer):", [(kind, x, c) for kind, x, c, _, _, _ in log])
    if missing:
        print("mtab_sim: never happened:", missing, tot)
        sys.exit(1)
    print(f"mtab_sim: {runs} runs of {steps} steps, every check held; " +
          ", ".join(f"{key} {n}" for key, n in tot.items()))


if __name__ == "__main__":
    main()
