# Copyright 2026 Pebblebed Management Company, LLC.
"""files/pipe_linux_sim.py: p3's pipe against the reference kernel's, on executions.

The reference: Linux 6.12's fs/pipe.c, pipe_read and pipe_write, for an
anonymous pipe (no packet mode), modelled by its buffers: each a page with
an offset and a length, merged into while offset + length + chars fits the
page; a read takes a piece, the rest of the oldest buffer or of the request,
and leaves whole a piece whose copy faults; a write that faults on a new page
leaves that page installed and empty. The pipe's mutex is held across a
call, so calls are atomic here and the comparison is of sequences of calls.

The design (PLAN.md, p3): a ring of bytes and beside it the records of
Linux's buffers (length, fill), at most 16. The generic read loop (rw.lean)
holds the pipe's call mutex, peeks a piece through the thread's chunk of
CHUNK bytes, copies each chunk out, and commits a piece only when its last
chunk is copied; it waits only before its first byte. The generic write
loop asks the pipe for Linux's split (the merge piece, then pages), stages
each piece, and on a faulted page has the pipe record an empty buffer.

On every run of random calls (writes and reads of random sizes whose user
buffers fault from a random byte, polls, the writer's close) in which no
pipe fills, each call's answer, the bytes it wrote to the program's memory
and poll's readiness after it are the reference kernel's. Each mutant must
differ somewhere:
  bytes      commit each chunk as copied (the byte count p3 first proposed)
  nomerge    a small write never merges
  fill       the merge test reads the length, not offset plus length
  noempty    a faulted page leaves no empty buffer
  poll       readable when bytes are held, not when a buffer is
"""
import random
import sys

PAGE = 4096
SLOTS = 16
EFAULT, EAGAIN = "EFAULT", "EAGAIN"


class Linux:
    """fs/pipe.c as of 6.12: pipe->bufs, each [page, offset, len]."""

    def __init__(self):
        self.bufs = []
        self.writers = 1

    def live(self):
        return sum(b[2] for b in self.bufs)

    def write(self, src, valid):
        n = len(src)
        if n == 0:
            return 0
        ret, pos = 0, 0
        chars = n & (PAGE - 1)
        if chars and self.bufs:
            b = self.bufs[-1]
            offset = b[1] + b[2]
            if offset + chars <= PAGE:
                copied = min(chars, max(0, valid - pos))
                b[0][offset:offset + copied] = src[pos:pos + copied]
                if copied < chars:
                    return EFAULT
                b[2] += chars
                pos += chars
                ret = chars
                if pos == n:
                    return ret
        while True:
            if len(self.bufs) < SLOTS:
                page = [0] * PAGE
                b = [page, 0, 0]
                self.bufs.append(b)          # the slot is taken before the copy
                want = min(PAGE, n - pos)
                copied = min(want, max(0, valid - pos))
                page[0:copied] = src[pos:pos + copied]
                if copied < want:            # copied < PAGE_SIZE with bytes left
                    if not ret:
                        ret = EFAULT
                    break
                ret += copied
                b[2] = copied
                pos += copied
                if pos == n:
                    break
            if len(self.bufs) < SLOTS:
                continue
            if not ret:
                ret = EAGAIN                 # O_NONBLOCK
            break
        return ret

    def read(self, n, valid, out):
        if n == 0:
            return 0
        ret, total, at = 0, n, 0
        while True:
            if self.bufs:
                b = self.bufs[0]
                chars = min(b[2], total)
                written = min(chars, max(0, valid - at))
                for j in range(written):
                    out[at + j] = b[0][b[1] + j]
                if written < chars:
                    if not ret:
                        ret = EFAULT
                    break
                ret += chars
                b[1] += chars
                b[2] -= chars
                at += chars
                if b[2] == 0:
                    self.bufs.pop(0)
                total -= chars
                if total == 0:
                    break
                if self.bufs:
                    continue
            if not self.writers:
                break
            if ret:
                break
            ret = EAGAIN                     # O_NONBLOCK
            break
        return ret

    def readable(self):
        return bool(self.bufs)


class Ours:
    """p3's pipe: the ring, the records (len, fill), the generic loops."""

    def __init__(self, mutant, chunk):
        self.ring = []                       # the bytes held, oldest first
        self.recs = []                       # [len, fill]
        self.writers = 1
        self.mutant = mutant
        self.chunk = chunk

    def live(self):
        return len(self.ring)

    # -- the pipe's operations, each under its lock --------------------
    def peek(self, off, k, want):
        """Bytes [off, off + k) of the current piece, and whether they end
        it. None: no record (the loop decides: wait, EAGAIN, EOF, or done)."""
        if not self.recs:
            return None
        piece = min(self.recs[0][0], want)
        take = min(k, piece - off)
        return self.ring[off:off + take], off + take == piece

    def commit(self, c):
        r = self.recs[0]
        del self.ring[:c]
        r[0] -= c
        if r[0] == 0:
            self.recs.pop(0)

    def merge_piece(self, n):
        """write's split: the bytes Linux would merge first, or 0."""
        chars = n % PAGE
        if not chars or not self.recs or self.mutant == "nomerge":
            return 0
        r = self.recs[-1]
        fill = r[0] if self.mutant == "fill" else r[1]
        return chars if fill + chars <= PAGE else 0

    def put(self, bs, merge):
        self.ring.extend(bs)
        if merge:
            self.recs[-1][0] += len(bs)
            self.recs[-1][1] += len(bs)
        else:
            self.recs.append([len(bs), len(bs)])

    def put_empty(self):
        if self.mutant != "noempty":
            self.recs.append([0, 0])

    def room(self, k):
        return len(self.recs) < SLOTS and len(self.ring) + k <= PAGE

    def readable(self):
        return bool(self.ring) if self.mutant == "poll" else bool(self.recs)

    # -- the generic loops (rw.lean), the call mutex held ----------------
    def read(self, n, valid, out):
        if n == 0:
            return 0
        i, pend, err = 0, 0, None
        while i < n:
            want = n - i
            got = self.peek(pend, min(self.chunk, want - pend), want)
            if got is None:
                if i == 0 and self.writers:
                    err = EAGAIN             # O_NONBLOCK; a blocking read waits here only
                break
            bs, end = got
            can = min(len(bs), max(0, valid - (i + pend)))
            for j in range(can):
                out[i + pend + j] = bs[j]
            if can < len(bs):
                err = EFAULT
                break
            pend += len(bs)
            if end or self.mutant == "bytes":
                self.commit(pend)
                i += pend
                pend = 0
        if i:
            return i
        return err if err else 0

    def write(self, src, valid):
        n = len(src)
        if n == 0:
            return 0
        ret, pos = 0, 0
        chars = self.merge_piece(n)
        if chars:
            if valid - pos < chars:
                return EFAULT                # the stage's copy in faulted
            self.put(src[pos:pos + chars], True)
            pos += chars
            ret = chars
        while pos < n:
            piece = min(PAGE, n - pos)
            if not self.room(piece):
                if not ret:
                    ret = EAGAIN
                break
            if valid - pos < piece:
                self.put_empty()
                if not ret:
                    ret = EFAULT
                break
            self.put(src[pos:pos + piece], False)
            pos += piece
            ret += piece
        return ret


def run(rng, mutant, stats):
    chunk = rng.choice([1, 3, 7, 64, 256])
    linux, ours = Linux(), Ours(mutant, chunk)
    for _ in range(rng.randint(1, 40)):
        op = rng.random()
        if op < 0.45 and linux.writers:
            room = PAGE - linux.live()
            n = rng.choice([room, rng.randint(0, room), rng.randint(0, min(room, 40))])
            src = [rng.randrange(256) for _ in range(n)]
            valid = n if rng.random() < 0.6 else rng.randint(0, n)
            a, b = linux.write(src, valid), ours.write(src, valid)
            what = f"write {n} faulting at {valid}"
            stats["writes"] += 1
        elif op < 0.95:
            n = rng.choice([rng.randint(0, 64), rng.randint(0, 2 * PAGE)])
            valid = n if rng.random() < 0.5 else rng.randint(0, n)
            la, oa = {}, {}
            a, b = linux.read(n, valid, la), ours.read(n, valid, oa)
            what = f"read {n} faulting at {valid}"
            stats["reads"] += 1
            if a == EFAULT or (isinstance(a, int) and valid < n and a < n):
                stats["faulted"] += 1
            if la != oa:
                return f"{what}: the program's memory differs"
        else:
            linux.writers = ours.writers = 0
            a = b = None
            what = "the writer's close"
        if a != b:
            return f"{what}: the reference answers {a}, the design {b}"
        if linux.readable() != ours.readable():
            return f"after {what}: poll differs ({linux.readable()} against {ours.readable()})"
        if linux.live() > PAGE or len(linux.bufs) > SLOTS:
            raise AssertionError("the generator filled a pipe")
    return None


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    runs = 20000
    for mutant in [None, "bytes", "nomerge", "fill", "noempty", "poll"]:
        rng = random.Random(seed)
        stats = {"writes": 0, "reads": 0, "faulted": 0}
        failure = None
        for _ in range(runs):
            failure = run(rng, mutant, stats)
            if failure:
                break
        if mutant is None:
            if failure:
                sys.exit(f"pipe_linux_sim: the design differs from the reference: {failure}")
            print(f"pipe_linux_sim: {runs} runs, {stats['writes']} writes, {stats['reads']} reads"
                  f" ({stats['faulted']} faulted); every answer, the program's memory and poll"
                  " as the reference kernel's")
        elif not failure:
            sys.exit(f"pipe_linux_sim: mutant {mutant} not caught")
        else:
            print(f"pipe_linux_sim: mutant {mutant} caught: {failure}")


if __name__ == "__main__":
    main()
