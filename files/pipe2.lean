-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import model.Tactics
import concurrency.adaptive_spec

/-!
# files/pipe2.lean

The pipe's program (PLAN.md, p3, step 2), with the reference
kernel's buffers, read by peek and commit: its operations written in
model/Lang.lean with their flat form (`prog_eq`), which
files/pipe2_sim.py runs on random interleavings and, one call at a
time, against files/pipe_linux_sim.py's model of the reference
kernel. files/pipe.c is emitted from it (files/pipe2_gen.lean), after
the proofs of pipe2_lock.lean to pipe2_tso.lean. The first program,
files/pipe.lean, and its proof family were deleted when this one
replaced it (step 2c); a module of this family that names the first
program's pipe_X.lean means the deleted one.

What is the first program's and stays: the ring of PIPE_SIZE bytes
under the pipe's adaptive lock, the counts of ends, the two channels
and their sequence words, the close and the free outside the lock
(p4), a write of at most PIPE_BUF whole or not at all, and the
proof's words `wtot`, `rtot` and `hist`.

## What is new

* The records of the reference kernel's pipe buffers (fs/pipe.c,
  Linux 6.12), beside the ring's bytes: `rlen` and `rfill` at
  `p * PIPE_RECS + s` for slot `s`, the oldest slot `rhead` and the
  count `rcnt`, at most PIPE_RECS (16, the reference kernel's
  slots). A record is a buffer: `rlen` the bytes it holds, `rfill`
  its offset and length, all that was ever written to its page. The
  ring's bytes are the records' in order (their lengths sum to `len`).
* A write of fewer than PIPE_BUF bytes merges into the newest record
  when there is one and its fill and the bytes fit a page (`mg`);
  otherwise it takes a record of its own, waiting for a slot as for
  room. `pipe_write_fault(p, n, nb, cm)`: a write whose copy in
  faulted before it reached the pipe (the generic layer stages a
  write's bytes first) is answered as the reference kernel's: EPIPE
  with no reader, EFAULT where it would have merged, else, once a slot
  is free (EAGAIN, or a wait), an empty record in it and EFAULT.
* A read end's file is read by the generic layer's peek and commit
  (files/rw.lean, files/vfs.c). `pipe_peek(p, buf, off, k, want,
  first, nb, &end)` copies at most `k` bytes of the current piece,
  `off` bytes into it, into the caller's chunk buffer, a piece being
  the rest of the oldest record or of the `want` bytes the call still
  wants, and says whether they end it; it takes nothing. With no
  record it answers 0 at the end of the file or past the call's first
  byte (`first` 0), EAGAIN on a non-blocking end, and otherwise waits.
  `pipe_commit(p, m)` takes the piece just copied out: the ring's
  bytes, the record's, and the record itself once it is empty; it
  wakes the writers.
* The call mutex, a second adaptive lock of the pipe (`p->call`, the
  model's lock `p + NP`): a read end's call and a write end's file's
  call hold it from start to end (the generic layer's bracket), and
  a call releases it while it waits, as the reference kernel's pipe
  mutex. So no other reader commits and no writer merges between a
  peek and its commit.
* `pipe_read(p, buf, n, nb)`, for the AF_UNIX streams of
  files/unix_glue.c, which read a ring into a kernel buffer that
  cannot fault and hold no call mutex: whole pieces, oldest first,
  taking each and its record, until `n` bytes or none left; then as
  before. `pipe_write`'s `cm` says whether its caller holds the call
  mutex, to release while it waits.
* The polls by records: a read end is readable with a record held
  (an empty one too, as the reference kernel's), a write end
  writable with room and a free slot.

## The test

The first program's, with the pipe's kind by its id: pipe 1 is a pipe's
files, read by the generic loop over peek and commit (a chunk of up
to four bytes, a user buffer that faults from a chosen byte) and
written under the call mutex, a write's copy sometimes faulting;
pipe 2 is a socket's ring, read by `pipe_read` and written without
the call mutex.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Pipe2
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-! ## Constants and words -/

/-- Pipes are 1..NP in the test; the call mutexes are locks NP+1..2NP. -/
def NP : Nat := 2
def PSIZE : Nat := 4096
def PBUF : Nat := 4096
/-- `PIPE_RECS`: the most records a pipe holds, the reference kernel's
slots. -/
def PRECS : Nat := 16
def CHUNK : Nat := 8192

def pSize : Expr := .sym "PIPE_SIZE" PSIZE
def pBuf : Expr := .sym "PIPE_BUF" PBUF
def pRecs : Expr := .sym "PIPE_RECS" PRECS
def errEAGAIN : Expr := .sym "ERR(EAGAIN)" (2 ^ 64 - 11)
def errEPIPE : Expr := .sym "ERR(EPIPE)" (2 ^ 64 - 32)
def errEFAULT : Expr := .sym "ERR(EFAULT)" (2 ^ 64 - 14)
def errRESTART : Expr := .sym "ERR(ERESTARTSYS)" (2 ^ 64 - 512)
/-- An answer below this is a count, at or above it an error. -/
def errMin : Expr := .lit (2 ^ 64 - 4095)
def sqWOKEN : Expr := .sym "SLEEPQ_WOKEN" 1
def sqINTR : Expr := .sym "SLEEPQ_INTR" 3
def pollIN : Expr := .sym "POLLIN" 1
def pollOUT : Expr := .sym "POLLOUT" 4
def pollERR : Expr := .sym "POLLERR" 8
def pollHUP : Expr := .sym "POLLHUP" 16

def v (x : String) : Expr := .var x

def ringOf (p i : Expr) : Ref := Ref.at "ring" (.add (.mul p pSize) i)
def headOf (p : Expr) : Ref := Ref.at "head" p
def lenOf (p : Expr) : Ref := Ref.at "len" p
def readersOf (p : Expr) : Ref := Ref.at "readers" p
def writersOf (p : Expr) : Ref := Ref.at "writers" p
def closedOf (p : Expr) : Ref := Ref.at "closed" p
def rseqOf (p : Expr) : Ref := Ref.at "rseq" p
def wseqOf (p : Expr) : Ref := Ref.at "wseq" p
def pliveOf (p : Expr) : Ref := Ref.at "plive" p
/-- The records: slot `s`'s bytes held and fill, the oldest slot, the
count. -/
def rlenOf (p s : Expr) : Ref := Ref.at "rlen" (.add (.mul p pRecs) s)
def rfillOf (p s : Expr) : Ref := Ref.at "rfill" (.add (.mul p pRecs) s)
def rheadOf (p : Expr) : Ref := Ref.at "rhead" p
def rcntOf (p : Expr) : Ref := Ref.at "rcnt" p
/-- A caller's buffers, its own: the chunk a peek or a read fills, the
user's buffer the generic layer copies it out to, the bytes a write
takes. -/
def rbufOf (i : Expr) : Ref := Ref.at "rbuf" (.add (.mul .cpu (.lit CHUNK)) i)
def ubufOf (i : Expr) : Ref := Ref.at "ubuf" (.add (.mul .cpu (.lit CHUNK)) i)
def wbufOf (i : Expr) : Ref := Ref.at "wbuf" (.add (.mul .cpu (.lit CHUNK)) i)
def rtotOf (p : Expr) : Ref := Ref.at "rtot" p
def wtotOf (p : Expr) : Ref := Ref.at "wtot" p
def histOf (p k : Expr) : Ref := Ref.at "hist" (.add (.mul k (.lit (NP + 1))) p)
def boxR : Ref := Ref.scalar "boxr"
def boxW : Ref := Ref.scalar "boxw"

def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

/-! ## The program -/

/-- The pipe's lock, the model's lock `p`, and the call mutex, lock
`p + NP`; the ghost `l` names the lock each call works on. -/
def lockP (acq : Stmt) : Stmt :=
  .seq (.ghost (.assign "l" (v "p"))) (.call "adaptive_acquire(&p->lock)" acq)
def unlockP (rel : Stmt) : Stmt :=
  .seq (.ghost (.assign "l" (v "p"))) (.call "adaptive_release(&p->lock)" rel)
def lockC (acq : Stmt) : Stmt :=
  .seq (.ghost (.assign "l" (.add (v "p") (.lit NP)))) (.call "adaptive_acquire(&p->call)" acq)
def unlockC (rel : Stmt) : Stmt :=
  .seq (.ghost (.assign "l" (.add (v "p") (.lit NP)))) (.call "adaptive_release(&p->call)" rel)

def waitBody (seq : Ref) : Stmt := seqs [
  .assign "ws" sqWOKEN,
  .load "cs" seq,
  .«while» (.and (.eq (v "cs") (v "sq")) (.ne (v "ws") sqINTR)) (seqs [
    .choose "sg" (.lit 2),
    .ite (.ne (v "sg") (.lit 0)) (.assign "ws" sqINTR) .skip,
    .load "cs" seq])]

def waitR : Stmt := .call "ws = sleepq_wait(pipe_rchan(p), &p->rseq, sq, 0, 0)" (waitBody (rseqOf (v "p")))
def waitW : Stmt := .call "ws = sleepq_wait(pipe_wchan(p), &p->wseq, sq, 0, 0)" (waitBody (wseqOf (v "p")))
def wakeR : Stmt := .call "pipe_wake(pipe_rchan(p), &p->rseq)" (.fetchAdd "_" (rseqOf (v "p")) (.lit 1))
def wakeW : Stmt := .call "pipe_wake(pipe_wchan(p), &p->wseq)" (.fetchAdd "_" (wseqOf (v "p")) (.lit 1))

/-- `mg`: whether a write of `n` bytes merges into the newest record,
read under the pipe's lock with `rc` loaded: fewer than PIPE_BUF bytes,
a record held, and its fill and the bytes within a page. `lt` is the
newest slot and `lf` its fill when it does. -/
def mergeTest : Stmt := seqs [
  .assign "mg" (.lit 0),
  .ite (.and (.lt (v "n") pBuf) (.ne (v "rc") (.lit 0)))
    (seqs [
      .load "rh" (rheadOf (v "p")),
      .assign "lt" (.mod (.add (v "rh") (.sub (v "rc") (.lit 1))) pRecs),
      .load "lf" (rfillOf (v "p") (v "lt")),
      .ite (.lt (.add (v "lf") (v "n")) (.add pBuf (.lit 1))) (.assign "mg" (.lit 1)) .skip])
    .skip]

/-- A new record at the slot after the newest: `bytes` held and filled. -/
def newRecord (bytes : Expr) : Stmt := seqs [
  .load "rh" (rheadOf (v "p")),
  .assign "ns" (.mod (.add (v "rh") (v "rc")) pRecs),
  .store (rlenOf (v "p") (v "ns")) bytes,
  .store (rfillOf (v "p") (v "ns")) bytes,
  .store (rcntOf (v "p")) (.add (v "rc") (.lit 1))]

/-- `r = pipe_peek(p, buf, off, k, want, first, nb, &end)`: at most `k`
bytes of the current piece, `off` bytes into it, into the chunk; `end`
when they end it. Takes nothing. With no record: 0 at the end of the
file or past the call's first byte, EAGAIN non-blocking, else a wait
with both the pipe's lock and the call mutex released. -/
def peek (acq rel : Stmt) : Stmt := .block (
  .«while» .tt (seqs [
    lockP acq,
    .load "rc" (rcntOf (v "p")),
    .ite (.ne (v "rc") (.lit 0))
      (seqs [
        .load "rh" (rheadOf (v "p")),
        .load "pz" (rlenOf (v "p") (v "rh")),
        .ite (.lt (v "want") (v "pz")) (.assign "pz" (v "want")) .skip,
        .assign "got" (.sub (v "pz") (v "off")),
        .ite (.lt (v "k") (v "got")) (.assign "got" (v "k")) .skip,
        .load "hd" (headOf (v "p")),
        .assign "i" (.lit 0),
        .«while» (.lt (v "i") (v "got")) (seqs [
          .load "c" (ringOf (v "p") (.mod (.add (.add (v "hd") (v "off")) (v "i")) pSize)),
          .store (rbufOf (v "i")) (v "c"),
          .assign "i" (.add (v "i") (.lit 1))]),
        .assign "end" (.lit 0),
        .ite (.eq (.add (v "off") (v "got")) (v "pz")) (.assign "end" (.lit 1)) .skip,
        unlockP rel,
        .assign "r" (v "got"),
        .ret])
      .skip,
    .assign "end" (.lit 0),
    .load "wr" (writersOf (v "p")),
    .ite (.or (.eq (v "wr") (.lit 0)) (.eq (v "first") (.lit 0)))
      (seqs [unlockP rel, .assign "r" (.lit 0), .ret]) .skip,
    .ite (.ne (v "nb") (.lit 0)) (seqs [unlockP rel, .assign "r" errEAGAIN, .ret]) .skip,
    .load "sq" (rseqOf (v "p")),
    unlockP rel,
    unlockC rel,
    waitR,
    lockC acq,
    .ite (.eq (v "ws") sqINTR) (seqs [.assign "r" errRESTART, .ret]) .skip]))

/-- `pipe_commit(p, m)`: the piece just copied out, `m` bytes of the
oldest record, taken; the record too once it is empty; the writers
woken. -/
def commit (acq rel : Stmt) : Stmt := seqs [
  lockP acq,
  .load "rh" (rheadOf (v "p")),
  .load "rl" (rlenOf (v "p") (v "rh")),
  .load "hd" (headOf (v "p")),
  .load "ln" (lenOf (v "p")),
  .ghost (.load "gt" (rtotOf (v "p"))),
  .store (headOf (v "p")) (.mod (.add (v "hd") (v "m")) pSize),
  .store (lenOf (v "p")) (.sub (v "ln") (v "m")),
  .store (rlenOf (v "p") (v "rh")) (.sub (v "rl") (v "m")),
  .ghost (.store (rtotOf (v "p")) (.add (v "gt") (v "m"))),
  .ite (.eq (v "rl") (v "m"))
    (seqs [
      .load "rc" (rcntOf (v "p")),
      .store (rheadOf (v "p")) (.mod (.add (v "rh") (.lit 1)) pRecs),
      .store (rcntOf (v "p")) (.sub (v "rc") (.lit 1))])
    .skip,
  unlockP rel,
  wakeW]

/-- `r = pipe_read(p, buf, n, nb)`, an AF_UNIX stream's: whole pieces,
oldest first, each taken with its record when it empties, until `n`
bytes or no record; bytes, or only empty records, taken wake the
writers. With no record, as the first program's read. -/
def read (acq rel : Stmt) : Stmt := .block (seqs [
  .ite (.eq (v "n") (.lit 0)) (seqs [.assign "r" (.lit 0), .ret]) .skip,
  .«while» .tt (seqs [
    lockP acq,
    .assign "got" (.lit 0),
    .load "rc" (rcntOf (v "p")),
    .assign "rc0" (v "rc"),
    .«while» (.and (.lt (v "got") (v "n")) (.ne (v "rc") (.lit 0))) (seqs [
      .load "rh" (rheadOf (v "p")),
      .load "rl" (rlenOf (v "p") (v "rh")),
      .assign "t" (v "rl"),
      .ite (.lt (.sub (v "n") (v "got")) (v "t")) (.assign "t" (.sub (v "n") (v "got"))) .skip,
      .load "hd" (headOf (v "p")),
      .load "ln" (lenOf (v "p")),
      .ghost (.load "gt" (rtotOf (v "p"))),
      .assign "i" (.lit 0),
      .«while» (.lt (v "i") (v "t")) (seqs [
        .load "c" (ringOf (v "p") (.mod (.add (v "hd") (v "i")) pSize)),
        .store (rbufOf (.add (v "got") (v "i"))) (v "c"),
        .assign "i" (.add (v "i") (.lit 1))]),
      .store (headOf (v "p")) (.mod (.add (v "hd") (v "t")) pSize),
      .store (lenOf (v "p")) (.sub (v "ln") (v "t")),
      .store (rlenOf (v "p") (v "rh")) (.sub (v "rl") (v "t")),
      .ghost (.store (rtotOf (v "p")) (.add (v "gt") (v "t"))),
      .ite (.eq (v "rl") (v "t"))
        (seqs [
          .store (rheadOf (v "p")) (.mod (.add (v "rh") (.lit 1)) pRecs),
          .store (rcntOf (v "p")) (.sub (v "rc") (.lit 1)),
          .assign "rc" (.sub (v "rc") (.lit 1))])
        .skip,
      .assign "got" (.add (v "got") (v "t"))]),
    .ite (.ne (v "rc0") (.lit 0))
      (seqs [
        unlockP rel,
        wakeW,
        .ite (.ne (v "got") (.lit 0)) (seqs [.assign "r" (v "got"), .ret]) .skip])
      (seqs [
        .load "wr" (writersOf (v "p")),
        .ite (.eq (v "wr") (.lit 0)) (seqs [unlockP rel, .assign "r" (.lit 0), .ret]) .skip,
        .ite (.ne (v "nb") (.lit 0)) (seqs [unlockP rel, .assign "r" errEAGAIN, .ret]) .skip,
        .load "sq" (rseqOf (v "p")),
        unlockP rel,
        waitR,
        .ite (.eq (v "ws") sqINTR) (seqs [.assign "r" errRESTART, .ret]) .skip])])])

/-- `r = pipe_write(p, buf, n, nb, cm)`: all `n` bytes, sleeping for
room and a slot as it goes, releasing the call mutex while it sleeps
when its caller holds it (`cm`); a write of at most PIPE_BUF goes in
whole; one of fewer merges into the newest record when it fits. With
no read end open, SIGPIPE to the caller's group and EPIPE, or the
count so far. -/
def write (acq rel : Stmt) : Stmt := .block (seqs [
  .assign "done" (.lit 0),
  .«while» (.lt (v "done") (v "n")) (seqs [
    lockP acq,
    .load "rd" (readersOf (v "p")),
    .ite (.eq (v "rd") (.lit 0))
      (seqs [
        unlockP rel,
        .ite (.ne (v "done") (.lit 0)) (seqs [.assign "r" (v "done"), .ret]) .skip,
        .prim "pipe_sigpipe",
        .assign "r" errEPIPE,
        .ret])
      .skip,
    .load "ln" (lenOf (v "p")),
    .assign "room" (.sub pSize (v "ln")),
    .assign "need" (.lit 1),
    .ite (.lt (v "n") (.add pBuf (.lit 1))) (.assign "need" (v "n")) .skip,
    .load "rc" (rcntOf (v "p")),
    mergeTest,
    .ite (.or (.lt (v "room") (v "need")) (.and (.eq (v "mg") (.lit 0)) (.eq (v "rc") pRecs)))
      (seqs [
        .ite (.ne (v "nb") (.lit 0))
          (seqs [
            unlockP rel,
            .ite (.ne (v "done") (.lit 0)) (.assign "r" (v "done")) (.assign "r" errEAGAIN),
            .ret])
          .skip,
        .load "sq" (wseqOf (v "p")),
        unlockP rel,
        .ite (.ne (v "cm") (.lit 0)) (unlockC rel) .skip,
        waitW,
        .ite (.ne (v "cm") (.lit 0)) (lockC acq) .skip,
        .ite (.eq (v "ws") sqINTR)
          (seqs [
            .ite (.ne (v "done") (.lit 0)) (.assign "r" (v "done")) (.assign "r" errRESTART),
            .ret])
          .skip])
      (seqs [
        .assign "k" (.sub (v "n") (v "done")),
        .ite (.lt (v "room") (v "k")) (.assign "k" (v "room")) .skip,
        .load "hd" (headOf (v "p")),
        .ghost (.load "gt" (wtotOf (v "p"))),
        .assign "i" (.lit 0),
        .«while» (.lt (v "i") (v "k")) (seqs [
          .load "c" (wbufOf (.add (v "done") (v "i"))),
          .store (ringOf (v "p") (.mod (.add (.add (v "hd") (v "ln")) (v "i")) pSize)) (v "c"),
          .ghost (.store (histOf (v "p") (.add (v "gt") (v "i"))) (v "c")),
          .assign "i" (.add (v "i") (.lit 1))]),
        .store (lenOf (v "p")) (.add (v "ln") (v "k")),
        .ghost (.store (wtotOf (v "p")) (.add (v "gt") (v "k"))),
        .ite (.ne (v "mg") (.lit 0))
          (seqs [
            .load "rl" (rlenOf (v "p") (v "lt")),
            .store (rlenOf (v "p") (v "lt")) (.add (v "rl") (v "k")),
            .store (rfillOf (v "p") (v "lt")) (.add (v "lf") (v "k"))])
          (newRecord (v "k")),
        .assign "done" (.add (v "done") (v "k")),
        unlockP rel,
        wakeR])]),
  .assign "r" (v "done")])

/-- `r = pipe_write_fault(p, n, nb, cm)`: a write of `n` bytes whose
copy in faulted, answered as the reference kernel's pipe_write answers
a write whose copy faults: EPIPE and SIGPIPE with no reader; EFAULT
where the bytes would have merged (its merge copies before it takes a
slot); else, once a slot is free (EAGAIN non-blocking, a wait that
releases the call mutex when the caller holds it), an empty record in
it, the readers woken, and EFAULT. -/
def writeFault (acq rel : Stmt) : Stmt := .block (
  .«while» .tt (seqs [
    lockP acq,
    .load "rd" (readersOf (v "p")),
    .ite (.eq (v "rd") (.lit 0))
      (seqs [unlockP rel, .prim "pipe_sigpipe", .assign "r" errEPIPE, .ret]) .skip,
    .load "rc" (rcntOf (v "p")),
    mergeTest,
    .ite (.ne (v "mg") (.lit 0)) (seqs [unlockP rel, .assign "r" errEFAULT, .ret]) .skip,
    .ite (.lt (v "rc") pRecs)
      (seqs [newRecord (.lit 0), unlockP rel, wakeR, .assign "r" errEFAULT, .ret]) .skip,
    .ite (.ne (v "nb") (.lit 0)) (seqs [unlockP rel, .assign "r" errEAGAIN, .ret]) .skip,
    .load "sq" (wseqOf (v "p")),
    unlockP rel,
    .ite (.ne (v "cm") (.lit 0)) (unlockC rel) .skip,
    waitW,
    .ite (.ne (v "cm") (.lit 0)) (lockC acq) .skip,
    .ite (.eq (v "ws") sqINTR) (seqs [.assign "r" errRESTART, .ret]) .skip]))

/-- `pipe_end_release(p, rdr)`, the first program's. -/
def release (acq rel : Stmt) : Stmt := seqs [
  lockP acq,
  .ite (.ne (v "rdr") (.lit 0))
    (seqs [.load "e" (readersOf (v "p")), .store (readersOf (v "p")) (.sub (v "e") (.lit 1))])
    (seqs [.load "e" (writersOf (v "p")), .store (writersOf (v "p")) (.sub (v "e") (.lit 1))]),
  unlockP rel,
  .ite (.ne (v "rdr") (.lit 0)) wakeW wakeR,
  .fetchAdd "o" (closedOf (v "p")) (.lit 1),
  .ite (.eq (v "o") (.lit 1)) (.call "pipe_free(p)" (.xchg "_" (pliveOf (v "p")) (.lit 0))) .skip]

/-- `ev = pipe_read_poll(p)`: readable with a record held, hung up with
no writer. -/
def readPoll (acq rel : Stmt) : Stmt := seqs [
  lockP acq,
  .load "rc" (rcntOf (v "p")),
  .load "wr" (writersOf (v "p")),
  unlockP rel,
  .assign "ev" (.lit 0),
  .ite (.ne (v "rc") (.lit 0)) (.assign "ev" (.add (v "ev") pollIN)) .skip,
  .ite (.eq (v "wr") (.lit 0)) (.assign "ev" (.add (v "ev") pollHUP)) .skip]

/-- `ev = pipe_write_poll(p)`: writable with room and a free slot, in
error with no reader. -/
def writePoll (acq rel : Stmt) : Stmt := seqs [
  lockP acq,
  .load "ln" (lenOf (v "p")),
  .load "rc" (rcntOf (v "p")),
  .load "rd" (readersOf (v "p")),
  unlockP rel,
  .assign "ev" (.lit 0),
  .ite (.and (.lt (v "ln") pSize) (.lt (v "rc") pRecs)) (.assign "ev" (.add (v "ev") pollOUT)) .skip,
  .ite (.eq (v "rd") (.lit 0)) (.assign "ev" (.add (v "ev") pollERR)) .skip]

/-- `np = pipe_alloc()`, the first program's, with no record. -/
def allocBody : Stmt := seqs [
  .choose "np" (.lit (NP + 1)),
  .ite (.ne (v "np") (.lit 0))
    (seqs [
      .cas "ok" (pliveOf (v "np")) (.lit 0) (.lit 1),
      .ite (.eq (v "ok") (.lit 0))
        (seqs [
          .store (headOf (v "np")) (.lit 0),
          .store (lenOf (v "np")) (.lit 0),
          .store (rheadOf (v "np")) (.lit 0),
          .store (rcntOf (v "np")) (.lit 0),
          .ghost (seqs [.load "gt" (wtotOf (v "np")), .store (rtotOf (v "np")) (v "gt")]),
          .store (readersOf (v "np")) (.lit 1),
          .store (writersOf (v "np")) (.lit 1),
          .xchg "_" (closedOf (v "np")) (.lit 0)])
        (.assign "np" (.lit 0))])
    .skip]

/-- The generic layer's read of pipe 1 (files/rw.lean's loop, with the
chunk at most `kx` bytes and the user's buffer good below `fl`): under
the call mutex, peek, copy out, commit a piece when it ends; a copy
that faults ends the call with nothing of its open piece committed.
`done` is the call's count. -/
def fileRead (acq rel : Stmt) : Stmt := seqs [
  .assign "p" (v "re"),
  .choose "n" (.lit (PSIZE + 1)),
  .assign "n" (.add (v "n") (.lit 1)),
  .choose "nb" (.lit 2),
  .choose "kx" (.lit 4),
  .assign "kx" (.add (v "kx") (.lit 1)),
  .choose "fl" (.lit (PSIZE + 3)),
  lockC acq,
  .assign "pos" (.lit 0),
  .assign "done" (.lit 0),
  .assign "more" (.lit 1),
  .«while» (.and (.lt (v "pos") (v "n")) (.eq (v "more") (.lit 1))) (seqs [
    .assign "k" (.sub (v "n") (v "pos")),
    .ite (.lt (v "kx") (v "k")) (.assign "k" (v "kx")) .skip,
    .assign "off" (.sub (v "pos") (v "done")),
    .assign "want" (.sub (v "n") (v "done")),
    .assign "first" (.lit 0),
    .ite (.eq (v "pos") (.lit 0)) (.assign "first" (.lit 1)) .skip,
    .call "r = pipe_peek(p, buf, off, k, want, first, nb, &end)" (peek acq rel),
    .ite (.lt (v "r") errMin)
      (seqs [
        .assign "j" (.lit 0),
        .«while» (.and (.lt (v "j") (v "r")) (.lt (.add (v "pos") (v "j")) (v "fl"))) (seqs [
          .load "c" (rbufOf (v "j")),
          .store (ubufOf (.add (v "pos") (v "j"))) (v "c"),
          .assign "j" (.add (v "j") (.lit 1))]),
        .ite (.lt (v "j") (v "r"))
          (.assign "more" (.lit 0))
          (seqs [
            .assign "pos" (.add (v "pos") (v "r")),
            .ite (.ne (v "end") (.lit 0))
              (seqs [
                .assign "m" (.sub (v "pos") (v "done")),
                .call "pipe_commit(p, m)" (commit acq rel),
                .assign "done" (v "pos")])
              .skip,
            .ite (.eq (.add (v "r") (v "end")) (.lit 0)) (.assign "more" (.lit 0)) .skip])])
      (.assign "more" (.lit 0))]),
  unlockC rel]

/-- An `if` chain on the test's operation. -/
def opChain : Nat → List Stmt → Stmt
  | _, [] => .skip
  | _, [s] => s
  | k, s :: r => .ite (.eq (v "op") (.lit k)) s (opChain (k + 1) r)

/-- What every CPU in the proof runs, forever. `re` and `we` are the
read end and the write end it holds (the pipe, or 0). -/
def test (acq rel : Stmt) : Stmt :=
  .seq initCpu
  (.«while» .tt (seqs [
    .choose "op" (.lit 12),
    opChain 0 [
      -- 0: make a pipe
      .ite (.and (.eq (v "re") (.lit 0)) (.eq (v "we") (.lit 0)))
        (seqs [.call "np = pipe_alloc()" allocBody, .assign "re" (v "np"), .assign "we" (v "np")])
        .skip,
      -- 1: offer the read end
      .ite (.ne (v "re") (.lit 0))
        (seqs [.cas "bx" boxR (.lit 0) (v "re"),
               .ite (.eq (v "bx") (.lit 0)) (.assign "re" (.lit 0)) .skip])
        .skip,
      -- 2: take one
      .ite (.eq (v "re") (.lit 0)) (.xchg "re" boxR (.lit 0)) .skip,
      -- 3: offer the write end
      .ite (.ne (v "we") (.lit 0))
        (seqs [.cas "bx" boxW (.lit 0) (v "we"),
               .ite (.eq (v "bx") (.lit 0)) (.assign "we" (.lit 0)) .skip])
        .skip,
      -- 4: take one
      .ite (.eq (v "we") (.lit 0)) (.xchg "we" boxW (.lit 0)) .skip,
      -- 5: read pipe 1's file, by the generic layer's loop
      .ite (.eq (v "re") (.lit 1)) (fileRead acq rel) .skip,
      -- 6: write, of bytes the caller chose; pipe 1's file under the
      --    call mutex, its copy sometimes faulting; pipe 2 without it
      .ite (.ne (v "we") (.lit 0))
        (seqs [.assign "p" (v "we"),
               .choose "n" (.lit (PSIZE + 2)),
               .choose "nb" (.lit 2),
               .assign "i" (.lit 0),
               .«while» (.lt (v "i") (v "n")) (seqs [
                 .choose "c" (.lit 256),
                 .store (wbufOf (v "i")) (v "c"),
                 .assign "i" (.add (v "i") (.lit 1))]),
               .assign "cm" (.lit 0),
               .ite (.eq (v "p") (.lit 1)) (.assign "cm" (.lit 1)) .skip,
               .choose "fw" (.lit 2),
               .ite (.ne (v "cm") (.lit 0)) (lockC acq) .skip,
               .ite (.and (.ne (v "fw") (.lit 0)) (.and (.ne (v "cm") (.lit 0)) (.ne (v "n") (.lit 0))))
                 (.call "r = pipe_write_fault(p, n, nb, cm)" (writeFault acq rel))
                 (.call "r = pipe_write(p, buf, n, nb, cm)" (write acq rel)),
               .ite (.ne (v "cm") (.lit 0)) (unlockC rel) .skip])
        .skip,
      -- 7: close the read end
      .ite (.ne (v "re") (.lit 0))
        (seqs [.assign "p" (v "re"), .assign "re" (.lit 0), .assign "rdr" (.lit 1),
               .call "pipe_end_release(p, rdr)" (release acq rel)])
        .skip,
      -- 8: close the write end
      .ite (.ne (v "we") (.lit 0))
        (seqs [.assign "p" (v "we"), .assign "we" (.lit 0), .assign "rdr" (.lit 0),
               .call "pipe_end_release(p, rdr)" (release acq rel)])
        .skip,
      -- 9: poll the read end
      .ite (.ne (v "re") (.lit 0))
        (seqs [.assign "p" (v "re"), .call "ev = pipe_read_poll(p)" (readPoll acq rel)])
        .skip,
      -- 10: poll the write end
      .ite (.ne (v "we") (.lit 0))
        (seqs [.assign "p" (v "we"), .call "ev = pipe_write_poll(p)" (writePoll acq rel)])
        .skip,
      -- 11: read pipe 2's ring, as a socket does
      .ite (.eq (v "re") (.lit 2))
        (seqs [.assign "p" (v "re"),
               .choose "n" (.lit (PSIZE + 2)),
               .choose "nb" (.lit 2),
               .call "r = pipe_read(p, buf, n, nb)" (read acq rel)])
        .skip]]))

def prog : List Instr := compile (test absAcquire absRelease) 0

set_option maxRecDepth 40000 in
/-- The flat form, so pcs can be named (`#eval IO.println
(progEqSource prog)` prints it), and files/pipe2_sim.py reads it. -/
theorem prog_eq : prog =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 652,   -- 2
      .choose "op" (.lit 12),   -- 3
      .br (.eq (.var "op") (.lit 0)) 26,   -- 4
      .br (.and (.eq (.var "re") (.lit 0)) (.eq (.var "we") (.lit 0))) 25,   -- 5
      .choose "np" (.lit 3),   -- 6
      .br (.ne (.var "np") (.lit 0)) 22,   -- 7
      .cas "ok" (Ref.at "plive" (.var "np")) (.lit 0) (.lit 1),   -- 8
      .br (.eq (.var "ok") (.lit 0)) 20,   -- 9
      .store (Ref.at "head" (.var "np")) (.lit 0),   -- 10
      .store (Ref.at "len" (.var "np")) (.lit 0),   -- 11
      .store (Ref.at "rhead" (.var "np")) (.lit 0),   -- 12
      .store (Ref.at "rcnt" (.var "np")) (.lit 0),   -- 13
      .load "gt" (Ref.at "wtot" (.var "np")),   -- 14
      .store (Ref.at "rtot" (.var "np")) (.var "gt"),   -- 15
      .store (Ref.at "readers" (.var "np")) (.lit 1),   -- 16
      .store (Ref.at "writers" (.var "np")) (.lit 1),   -- 17
      .xchg "_" (Ref.at "closed" (.var "np")) (.lit 0),   -- 18
      .jmp 21,   -- 19
      .assign "np" (.lit 0),   -- 20
      .jmp 22,   -- 21
      .assign "re" (.var "np"),   -- 22
      .assign "we" (.var "np"),   -- 23
      .jmp 25,   -- 24
      .jmp 651,   -- 25
      .br (.eq (.var "op") (.lit 1)) 34,   -- 26
      .br (.ne (.var "re") (.lit 0)) 33,   -- 27
      .cas "bx" (Ref.scalar "boxr") (.lit 0) (.var "re"),   -- 28
      .br (.eq (.var "bx") (.lit 0)) 32,   -- 29
      .assign "re" (.lit 0),   -- 30
      .jmp 32,   -- 31
      .jmp 33,   -- 32
      .jmp 651,   -- 33
      .br (.eq (.var "op") (.lit 2)) 39,   -- 34
      .br (.eq (.var "re") (.lit 0)) 38,   -- 35
      .xchg "re" (Ref.scalar "boxr") (.lit 0),   -- 36
      .jmp 38,   -- 37
      .jmp 651,   -- 38
      .br (.eq (.var "op") (.lit 3)) 47,   -- 39
      .br (.ne (.var "we") (.lit 0)) 46,   -- 40
      .cas "bx" (Ref.scalar "boxw") (.lit 0) (.var "we"),   -- 41
      .br (.eq (.var "bx") (.lit 0)) 45,   -- 42
      .assign "we" (.lit 0),   -- 43
      .jmp 45,   -- 44
      .jmp 46,   -- 45
      .jmp 651,   -- 46
      .br (.eq (.var "op") (.lit 4)) 52,   -- 47
      .br (.eq (.var "we") (.lit 0)) 51,   -- 48
      .xchg "we" (Ref.scalar "boxw") (.lit 0),   -- 49
      .jmp 51,   -- 50
      .jmp 651,   -- 51
      .br (.eq (.var "op") (.lit 5)) 214,   -- 52
      .br (.eq (.var "re") (.lit 1)) 213,   -- 53
      .assign "p" (.var "re"),   -- 54
      .choose "n" (.lit 4097),   -- 55
      .assign "n" (.add (.var "n") (.lit 1)),   -- 56
      .choose "nb" (.lit 2),   -- 57
      .choose "kx" (.lit 4),   -- 58
      .assign "kx" (.add (.var "kx") (.lit 1)),   -- 59
      .choose "fl" (.lit 4099),   -- 60
      .assign "l" (.add (.var "p") (.lit 2)),   -- 61
      .assign "me" .cpu,   -- 62
      .load "self" (Ref.at "current" (.var "me")),   -- 63
      .br .tt 70,   -- 64
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 65
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 69,   -- 66
      .jmp 70,   -- 67
      .jmp 69,   -- 68
      .jmp 64,   -- 69
      .assign "pos" (.lit 0),   -- 70
      .assign "done" (.lit 0),   -- 71
      .assign "more" (.lit 1),   -- 72
      .br (.and (.lt (.var "pos") (.var "n")) (.eq (.var "more") (.lit 1))) 210,   -- 73
      .assign "k" (.sub (.var "n") (.var "pos")),   -- 74
      .br (.lt (.var "kx") (.var "k")) 78,   -- 75
      .assign "k" (.var "kx"),   -- 76
      .jmp 78,   -- 77
      .assign "off" (.sub (.var "pos") (.var "done")),   -- 78
      .assign "want" (.sub (.var "n") (.var "done")),   -- 79
      .assign "first" (.lit 0),   -- 80
      .br (.eq (.var "pos") (.lit 0)) 84,   -- 81
      .assign "first" (.lit 1),   -- 82
      .jmp 84,   -- 83
      .br .tt 163,   -- 84
      .assign "l" (.var "p"),   -- 85
      .assign "me" .cpu,   -- 86
      .load "self" (Ref.at "current" (.var "me")),   -- 87
      .br .tt 94,   -- 88
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 89
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 93,   -- 90
      .jmp 94,   -- 91
      .jmp 93,   -- 92
      .jmp 88,   -- 93
      .load "rc" (Ref.at "rcnt" (.var "p")),   -- 94
      .br (.ne (.var "rc") (.lit 0)) 121,   -- 95
      .load "rh" (Ref.at "rhead" (.var "p")),   -- 96
      .load "pz" (Ref.at "rlen" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "rh"))),   -- 97
      .br (.lt (.var "want") (.var "pz")) 101,   -- 98
      .assign "pz" (.var "want"),   -- 99
      .jmp 101,   -- 100
      .assign "got" (.sub (.var "pz") (.var "off")),   -- 101
      .br (.lt (.var "k") (.var "got")) 105,   -- 102
      .assign "got" (.var "k"),   -- 103
      .jmp 105,   -- 104
      .load "hd" (Ref.at "head" (.var "p")),   -- 105
      .assign "i" (.lit 0),   -- 106
      .br (.lt (.var "i") (.var "got")) 112,   -- 107
      .load "c" (Ref.at "ring" (.add (.mul (.var "p") (.sym "PIPE_SIZE" 4096)) (.mod (.add (.add (.var "hd") (.var "off")) (.var "i")) (.sym "PIPE_SIZE" 4096)))),   -- 108
      .store (Ref.at "rbuf" (.add (.mul .cpu (.lit 8192)) (.var "i"))) (.var "c"),   -- 109
      .assign "i" (.add (.var "i") (.lit 1)),   -- 110
      .jmp 107,   -- 111
      .assign "end" (.lit 0),   -- 112
      .br (.eq (.add (.var "off") (.var "got")) (.var "pz")) 116,   -- 113
      .assign "end" (.lit 1),   -- 114
      .jmp 116,   -- 115
      .assign "l" (.var "p"),   -- 116
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 117
      .assign "r" (.var "got"),   -- 118
      .jmp 163,   -- 119
      .jmp 121,   -- 120
      .assign "end" (.lit 0),   -- 121
      .load "wr" (Ref.at "writers" (.var "p")),   -- 122
      .br (.or (.eq (.var "wr") (.lit 0)) (.eq (.var "first") (.lit 0))) 129,   -- 123
      .assign "l" (.var "p"),   -- 124
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 125
      .assign "r" (.lit 0),   -- 126
      .jmp 163,   -- 127
      .jmp 129,   -- 128
      .br (.ne (.var "nb") (.lit 0)) 135,   -- 129
      .assign "l" (.var "p"),   -- 130
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 131
      .assign "r" (.sym "ERR(EAGAIN)" 18446744073709551605),   -- 132
      .jmp 163,   -- 133
      .jmp 135,   -- 134
      .load "sq" (Ref.at "rseq" (.var "p")),   -- 135
      .assign "l" (.var "p"),   -- 136
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 137
      .assign "l" (.add (.var "p") (.lit 2)),   -- 138
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 139
      .assign "ws" (.sym "SLEEPQ_WOKEN" 1),   -- 140
      .load "cs" (Ref.at "rseq" (.var "p")),   -- 141
      .br (.and (.eq (.var "cs") (.var "sq")) (.ne (.var "ws") (.sym "SLEEPQ_INTR" 3))) 149,   -- 142
      .choose "sg" (.lit 2),   -- 143
      .br (.ne (.var "sg") (.lit 0)) 147,   -- 144
      .assign "ws" (.sym "SLEEPQ_INTR" 3),   -- 145
      .jmp 147,   -- 146
      .load "cs" (Ref.at "rseq" (.var "p")),   -- 147
      .jmp 142,   -- 148
      .assign "l" (.add (.var "p") (.lit 2)),   -- 149
      .assign "me" .cpu,   -- 150
      .load "self" (Ref.at "current" (.var "me")),   -- 151
      .br .tt 158,   -- 152
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 153
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 157,   -- 154
      .jmp 158,   -- 155
      .jmp 157,   -- 156
      .jmp 152,   -- 157
      .br (.eq (.var "ws") (.sym "SLEEPQ_INTR" 3)) 162,   -- 158
      .assign "r" (.sym "ERR(ERESTARTSYS)" 18446744073709551104),   -- 159
      .jmp 163,   -- 160
      .jmp 162,   -- 161
      .jmp 84,   -- 162
      .br (.lt (.var "r") (.lit 18446744073709547521)) 208,   -- 163
      .assign "j" (.lit 0),   -- 164
      .br (.and (.lt (.var "j") (.var "r")) (.lt (.add (.var "pos") (.var "j")) (.var "fl"))) 170,   -- 165
      .load "c" (Ref.at "rbuf" (.add (.mul .cpu (.lit 8192)) (.var "j"))),   -- 166
      .store (Ref.at "ubuf" (.add (.mul .cpu (.lit 8192)) (.add (.var "pos") (.var "j")))) (.var "c"),   -- 167
      .assign "j" (.add (.var "j") (.lit 1)),   -- 168
      .jmp 165,   -- 169
      .br (.lt (.var "j") (.var "r")) 173,   -- 170
      .assign "more" (.lit 0),   -- 171
      .jmp 207,   -- 172
      .assign "pos" (.add (.var "pos") (.var "r")),   -- 173
      .br (.ne (.var "end") (.lit 0)) 204,   -- 174
      .assign "m" (.sub (.var "pos") (.var "done")),   -- 175
      .assign "l" (.var "p"),   -- 176
      .assign "me" .cpu,   -- 177
      .load "self" (Ref.at "current" (.var "me")),   -- 178
      .br .tt 185,   -- 179
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 180
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 184,   -- 181
      .jmp 185,   -- 182
      .jmp 184,   -- 183
      .jmp 179,   -- 184
      .load "rh" (Ref.at "rhead" (.var "p")),   -- 185
      .load "rl" (Ref.at "rlen" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "rh"))),   -- 186
      .load "hd" (Ref.at "head" (.var "p")),   -- 187
      .load "ln" (Ref.at "len" (.var "p")),   -- 188
      .load "gt" (Ref.at "rtot" (.var "p")),   -- 189
      .store (Ref.at "head" (.var "p")) (.mod (.add (.var "hd") (.var "m")) (.sym "PIPE_SIZE" 4096)),   -- 190
      .store (Ref.at "len" (.var "p")) (.sub (.var "ln") (.var "m")),   -- 191
      .store (Ref.at "rlen" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "rh"))) (.sub (.var "rl") (.var "m")),   -- 192
      .store (Ref.at "rtot" (.var "p")) (.add (.var "gt") (.var "m")),   -- 193
      .br (.eq (.var "rl") (.var "m")) 199,   -- 194
      .load "rc" (Ref.at "rcnt" (.var "p")),   -- 195
      .store (Ref.at "rhead" (.var "p")) (.mod (.add (.var "rh") (.lit 1)) (.sym "PIPE_RECS" 16)),   -- 196
      .store (Ref.at "rcnt" (.var "p")) (.sub (.var "rc") (.lit 1)),   -- 197
      .jmp 199,   -- 198
      .assign "l" (.var "p"),   -- 199
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 200
      .fetchAdd "_" (Ref.at "wseq" (.var "p")) (.lit 1),   -- 201
      .assign "done" (.var "pos"),   -- 202
      .jmp 204,   -- 203
      .br (.eq (.add (.var "r") (.var "end")) (.lit 0)) 207,   -- 204
      .assign "more" (.lit 0),   -- 205
      .jmp 207,   -- 206
      .jmp 209,   -- 207
      .assign "more" (.lit 0),   -- 208
      .jmp 73,   -- 209
      .assign "l" (.add (.var "p") (.lit 2)),   -- 210
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 211
      .jmp 213,   -- 212
      .jmp 651,   -- 213
      .br (.eq (.var "op") (.lit 6)) 448,   -- 214
      .br (.ne (.var "we") (.lit 0)) 447,   -- 215
      .assign "p" (.var "we"),   -- 216
      .choose "n" (.lit 4098),   -- 217
      .choose "nb" (.lit 2),   -- 218
      .assign "i" (.lit 0),   -- 219
      .br (.lt (.var "i") (.var "n")) 225,   -- 220
      .choose "c" (.lit 256),   -- 221
      .store (Ref.at "wbuf" (.add (.mul .cpu (.lit 8192)) (.var "i"))) (.var "c"),   -- 222
      .assign "i" (.add (.var "i") (.lit 1)),   -- 223
      .jmp 220,   -- 224
      .assign "cm" (.lit 0),   -- 225
      .br (.eq (.var "p") (.lit 1)) 229,   -- 226
      .assign "cm" (.lit 1),   -- 227
      .jmp 229,   -- 228
      .choose "fw" (.lit 2),   -- 229
      .br (.ne (.var "cm") (.lit 0)) 241,   -- 230
      .assign "l" (.add (.var "p") (.lit 2)),   -- 231
      .assign "me" .cpu,   -- 232
      .load "self" (Ref.at "current" (.var "me")),   -- 233
      .br .tt 240,   -- 234
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 235
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 239,   -- 236
      .jmp 240,   -- 237
      .jmp 239,   -- 238
      .jmp 234,   -- 239
      .jmp 241,   -- 240
      .br (.and (.ne (.var "fw") (.lit 0)) (.and (.ne (.var "cm") (.lit 0)) (.ne (.var "n") (.lit 0)))) 327,   -- 241
      .br .tt 326,   -- 242
      .assign "l" (.var "p"),   -- 243
      .assign "me" .cpu,   -- 244
      .load "self" (Ref.at "current" (.var "me")),   -- 245
      .br .tt 252,   -- 246
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 247
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 251,   -- 248
      .jmp 252,   -- 249
      .jmp 251,   -- 250
      .jmp 246,   -- 251
      .load "rd" (Ref.at "readers" (.var "p")),   -- 252
      .br (.eq (.var "rd") (.lit 0)) 260,   -- 253
      .assign "l" (.var "p"),   -- 254
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 255
      .prim "pipe_sigpipe",   -- 256
      .assign "r" (.sym "ERR(EPIPE)" 18446744073709551584),   -- 257
      .jmp 326,   -- 258
      .jmp 260,   -- 259
      .load "rc" (Ref.at "rcnt" (.var "p")),   -- 260
      .assign "mg" (.lit 0),   -- 261
      .br (.and (.lt (.var "n") (.sym "PIPE_BUF" 4096)) (.ne (.var "rc") (.lit 0))) 270,   -- 262
      .load "rh" (Ref.at "rhead" (.var "p")),   -- 263
      .assign "lt" (.mod (.add (.var "rh") (.sub (.var "rc") (.lit 1))) (.sym "PIPE_RECS" 16)),   -- 264
      .load "lf" (Ref.at "rfill" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "lt"))),   -- 265
      .br (.lt (.add (.var "lf") (.var "n")) (.add (.sym "PIPE_BUF" 4096) (.lit 1))) 269,   -- 266
      .assign "mg" (.lit 1),   -- 267
      .jmp 269,   -- 268
      .jmp 270,   -- 269
      .br (.ne (.var "mg") (.lit 0)) 276,   -- 270
      .assign "l" (.var "p"),   -- 271
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 272
      .assign "r" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 273
      .jmp 326,   -- 274
      .jmp 276,   -- 275
      .br (.lt (.var "rc") (.sym "PIPE_RECS" 16)) 288,   -- 276
      .load "rh" (Ref.at "rhead" (.var "p")),   -- 277
      .assign "ns" (.mod (.add (.var "rh") (.var "rc")) (.sym "PIPE_RECS" 16)),   -- 278
      .store (Ref.at "rlen" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "ns"))) (.lit 0),   -- 279
      .store (Ref.at "rfill" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "ns"))) (.lit 0),   -- 280
      .store (Ref.at "rcnt" (.var "p")) (.add (.var "rc") (.lit 1)),   -- 281
      .assign "l" (.var "p"),   -- 282
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 283
      .fetchAdd "_" (Ref.at "rseq" (.var "p")) (.lit 1),   -- 284
      .assign "r" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 285
      .jmp 326,   -- 286
      .jmp 288,   -- 287
      .br (.ne (.var "nb") (.lit 0)) 294,   -- 288
      .assign "l" (.var "p"),   -- 289
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 290
      .assign "r" (.sym "ERR(EAGAIN)" 18446744073709551605),   -- 291
      .jmp 326,   -- 292
      .jmp 294,   -- 293
      .load "sq" (Ref.at "wseq" (.var "p")),   -- 294
      .assign "l" (.var "p"),   -- 295
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 296
      .br (.ne (.var "cm") (.lit 0)) 301,   -- 297
      .assign "l" (.add (.var "p") (.lit 2)),   -- 298
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 299
      .jmp 301,   -- 300
      .assign "ws" (.sym "SLEEPQ_WOKEN" 1),   -- 301
      .load "cs" (Ref.at "wseq" (.var "p")),   -- 302
      .br (.and (.eq (.var "cs") (.var "sq")) (.ne (.var "ws") (.sym "SLEEPQ_INTR" 3))) 310,   -- 303
      .choose "sg" (.lit 2),   -- 304
      .br (.ne (.var "sg") (.lit 0)) 308,   -- 305
      .assign "ws" (.sym "SLEEPQ_INTR" 3),   -- 306
      .jmp 308,   -- 307
      .load "cs" (Ref.at "wseq" (.var "p")),   -- 308
      .jmp 303,   -- 309
      .br (.ne (.var "cm") (.lit 0)) 321,   -- 310
      .assign "l" (.add (.var "p") (.lit 2)),   -- 311
      .assign "me" .cpu,   -- 312
      .load "self" (Ref.at "current" (.var "me")),   -- 313
      .br .tt 320,   -- 314
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 315
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 319,   -- 316
      .jmp 320,   -- 317
      .jmp 319,   -- 318
      .jmp 314,   -- 319
      .jmp 321,   -- 320
      .br (.eq (.var "ws") (.sym "SLEEPQ_INTR" 3)) 325,   -- 321
      .assign "r" (.sym "ERR(ERESTARTSYS)" 18446744073709551104),   -- 322
      .jmp 326,   -- 323
      .jmp 325,   -- 324
      .jmp 242,   -- 325
      .jmp 442,   -- 326
      .assign "done" (.lit 0),   -- 327
      .br (.lt (.var "done") (.var "n")) 441,   -- 328
      .assign "l" (.var "p"),   -- 329
      .assign "me" .cpu,   -- 330
      .load "self" (Ref.at "current" (.var "me")),   -- 331
      .br .tt 338,   -- 332
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 333
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 337,   -- 334
      .jmp 338,   -- 335
      .jmp 337,   -- 336
      .jmp 332,   -- 337
      .load "rd" (Ref.at "readers" (.var "p")),   -- 338
      .br (.eq (.var "rd") (.lit 0)) 350,   -- 339
      .assign "l" (.var "p"),   -- 340
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 341
      .br (.ne (.var "done") (.lit 0)) 346,   -- 342
      .assign "r" (.var "done"),   -- 343
      .jmp 442,   -- 344
      .jmp 346,   -- 345
      .prim "pipe_sigpipe",   -- 346
      .assign "r" (.sym "ERR(EPIPE)" 18446744073709551584),   -- 347
      .jmp 442,   -- 348
      .jmp 350,   -- 349
      .load "ln" (Ref.at "len" (.var "p")),   -- 350
      .assign "room" (.sub (.sym "PIPE_SIZE" 4096) (.var "ln")),   -- 351
      .assign "need" (.lit 1),   -- 352
      .br (.lt (.var "n") (.add (.sym "PIPE_BUF" 4096) (.lit 1))) 356,   -- 353
      .assign "need" (.var "n"),   -- 354
      .jmp 356,   -- 355
      .load "rc" (Ref.at "rcnt" (.var "p")),   -- 356
      .assign "mg" (.lit 0),   -- 357
      .br (.and (.lt (.var "n") (.sym "PIPE_BUF" 4096)) (.ne (.var "rc") (.lit 0))) 366,   -- 358
      .load "rh" (Ref.at "rhead" (.var "p")),   -- 359
      .assign "lt" (.mod (.add (.var "rh") (.sub (.var "rc") (.lit 1))) (.sym "PIPE_RECS" 16)),   -- 360
      .load "lf" (Ref.at "rfill" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "lt"))),   -- 361
      .br (.lt (.add (.var "lf") (.var "n")) (.add (.sym "PIPE_BUF" 4096) (.lit 1))) 365,   -- 362
      .assign "mg" (.lit 1),   -- 363
      .jmp 365,   -- 364
      .jmp 366,   -- 365
      .br (.or (.lt (.var "room") (.var "need")) (.and (.eq (.var "mg") (.lit 0)) (.eq (.var "rc") (.sym "PIPE_RECS" 16)))) 411,   -- 366
      .br (.ne (.var "nb") (.lit 0)) 376,   -- 367
      .assign "l" (.var "p"),   -- 368
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 369
      .br (.ne (.var "done") (.lit 0)) 373,   -- 370
      .assign "r" (.var "done"),   -- 371
      .jmp 374,   -- 372
      .assign "r" (.sym "ERR(EAGAIN)" 18446744073709551605),   -- 373
      .jmp 442,   -- 374
      .jmp 376,   -- 375
      .load "sq" (Ref.at "wseq" (.var "p")),   -- 376
      .assign "l" (.var "p"),   -- 377
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 378
      .br (.ne (.var "cm") (.lit 0)) 383,   -- 379
      .assign "l" (.add (.var "p") (.lit 2)),   -- 380
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 381
      .jmp 383,   -- 382
      .assign "ws" (.sym "SLEEPQ_WOKEN" 1),   -- 383
      .load "cs" (Ref.at "wseq" (.var "p")),   -- 384
      .br (.and (.eq (.var "cs") (.var "sq")) (.ne (.var "ws") (.sym "SLEEPQ_INTR" 3))) 392,   -- 385
      .choose "sg" (.lit 2),   -- 386
      .br (.ne (.var "sg") (.lit 0)) 390,   -- 387
      .assign "ws" (.sym "SLEEPQ_INTR" 3),   -- 388
      .jmp 390,   -- 389
      .load "cs" (Ref.at "wseq" (.var "p")),   -- 390
      .jmp 385,   -- 391
      .br (.ne (.var "cm") (.lit 0)) 403,   -- 392
      .assign "l" (.add (.var "p") (.lit 2)),   -- 393
      .assign "me" .cpu,   -- 394
      .load "self" (Ref.at "current" (.var "me")),   -- 395
      .br .tt 402,   -- 396
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 397
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 401,   -- 398
      .jmp 402,   -- 399
      .jmp 401,   -- 400
      .jmp 396,   -- 401
      .jmp 403,   -- 402
      .br (.eq (.var "ws") (.sym "SLEEPQ_INTR" 3)) 410,   -- 403
      .br (.ne (.var "done") (.lit 0)) 407,   -- 404
      .assign "r" (.var "done"),   -- 405
      .jmp 408,   -- 406
      .assign "r" (.sym "ERR(ERESTARTSYS)" 18446744073709551104),   -- 407
      .jmp 442,   -- 408
      .jmp 410,   -- 409
      .jmp 440,   -- 410
      .assign "k" (.sub (.var "n") (.var "done")),   -- 411
      .br (.lt (.var "room") (.var "k")) 415,   -- 412
      .assign "k" (.var "room"),   -- 413
      .jmp 415,   -- 414
      .load "hd" (Ref.at "head" (.var "p")),   -- 415
      .load "gt" (Ref.at "wtot" (.var "p")),   -- 416
      .assign "i" (.lit 0),   -- 417
      .br (.lt (.var "i") (.var "k")) 424,   -- 418
      .load "c" (Ref.at "wbuf" (.add (.mul .cpu (.lit 8192)) (.add (.var "done") (.var "i")))),   -- 419
      .store (Ref.at "ring" (.add (.mul (.var "p") (.sym "PIPE_SIZE" 4096)) (.mod (.add (.add (.var "hd") (.var "ln")) (.var "i")) (.sym "PIPE_SIZE" 4096)))) (.var "c"),   -- 420
      .store (Ref.at "hist" (.add (.mul (.add (.var "gt") (.var "i")) (.lit 3)) (.var "p"))) (.var "c"),   -- 421
      .assign "i" (.add (.var "i") (.lit 1)),   -- 422
      .jmp 418,   -- 423
      .store (Ref.at "len" (.var "p")) (.add (.var "ln") (.var "k")),   -- 424
      .store (Ref.at "wtot" (.var "p")) (.add (.var "gt") (.var "k")),   -- 425
      .br (.ne (.var "mg") (.lit 0)) 431,   -- 426
      .load "rl" (Ref.at "rlen" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "lt"))),   -- 427
      .store (Ref.at "rlen" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "lt"))) (.add (.var "rl") (.var "k")),   -- 428
      .store (Ref.at "rfill" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "lt"))) (.add (.var "lf") (.var "k")),   -- 429
      .jmp 436,   -- 430
      .load "rh" (Ref.at "rhead" (.var "p")),   -- 431
      .assign "ns" (.mod (.add (.var "rh") (.var "rc")) (.sym "PIPE_RECS" 16)),   -- 432
      .store (Ref.at "rlen" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "ns"))) (.var "k"),   -- 433
      .store (Ref.at "rfill" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "ns"))) (.var "k"),   -- 434
      .store (Ref.at "rcnt" (.var "p")) (.add (.var "rc") (.lit 1)),   -- 435
      .assign "done" (.add (.var "done") (.var "k")),   -- 436
      .assign "l" (.var "p"),   -- 437
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 438
      .fetchAdd "_" (Ref.at "rseq" (.var "p")) (.lit 1),   -- 439
      .jmp 328,   -- 440
      .assign "r" (.var "done"),   -- 441
      .br (.ne (.var "cm") (.lit 0)) 446,   -- 442
      .assign "l" (.add (.var "p") (.lit 2)),   -- 443
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 444
      .jmp 446,   -- 445
      .jmp 447,   -- 446
      .jmp 651,   -- 447
      .br (.eq (.var "op") (.lit 7)) 480,   -- 448
      .br (.ne (.var "re") (.lit 0)) 479,   -- 449
      .assign "p" (.var "re"),   -- 450
      .assign "re" (.lit 0),   -- 451
      .assign "rdr" (.lit 1),   -- 452
      .assign "l" (.var "p"),   -- 453
      .assign "me" .cpu,   -- 454
      .load "self" (Ref.at "current" (.var "me")),   -- 455
      .br .tt 462,   -- 456
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 457
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 461,   -- 458
      .jmp 462,   -- 459
      .jmp 461,   -- 460
      .jmp 456,   -- 461
      .br (.ne (.var "rdr") (.lit 0)) 466,   -- 462
      .load "e" (Ref.at "readers" (.var "p")),   -- 463
      .store (Ref.at "readers" (.var "p")) (.sub (.var "e") (.lit 1)),   -- 464
      .jmp 468,   -- 465
      .load "e" (Ref.at "writers" (.var "p")),   -- 466
      .store (Ref.at "writers" (.var "p")) (.sub (.var "e") (.lit 1)),   -- 467
      .assign "l" (.var "p"),   -- 468
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 469
      .br (.ne (.var "rdr") (.lit 0)) 473,   -- 470
      .fetchAdd "_" (Ref.at "wseq" (.var "p")) (.lit 1),   -- 471
      .jmp 474,   -- 472
      .fetchAdd "_" (Ref.at "rseq" (.var "p")) (.lit 1),   -- 473
      .fetchAdd "o" (Ref.at "closed" (.var "p")) (.lit 1),   -- 474
      .br (.eq (.var "o") (.lit 1)) 478,   -- 475
      .xchg "_" (Ref.at "plive" (.var "p")) (.lit 0),   -- 476
      .jmp 478,   -- 477
      .jmp 479,   -- 478
      .jmp 651,   -- 479
      .br (.eq (.var "op") (.lit 8)) 512,   -- 480
      .br (.ne (.var "we") (.lit 0)) 511,   -- 481
      .assign "p" (.var "we"),   -- 482
      .assign "we" (.lit 0),   -- 483
      .assign "rdr" (.lit 0),   -- 484
      .assign "l" (.var "p"),   -- 485
      .assign "me" .cpu,   -- 486
      .load "self" (Ref.at "current" (.var "me")),   -- 487
      .br .tt 494,   -- 488
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 489
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 493,   -- 490
      .jmp 494,   -- 491
      .jmp 493,   -- 492
      .jmp 488,   -- 493
      .br (.ne (.var "rdr") (.lit 0)) 498,   -- 494
      .load "e" (Ref.at "readers" (.var "p")),   -- 495
      .store (Ref.at "readers" (.var "p")) (.sub (.var "e") (.lit 1)),   -- 496
      .jmp 500,   -- 497
      .load "e" (Ref.at "writers" (.var "p")),   -- 498
      .store (Ref.at "writers" (.var "p")) (.sub (.var "e") (.lit 1)),   -- 499
      .assign "l" (.var "p"),   -- 500
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 501
      .br (.ne (.var "rdr") (.lit 0)) 505,   -- 502
      .fetchAdd "_" (Ref.at "wseq" (.var "p")) (.lit 1),   -- 503
      .jmp 506,   -- 504
      .fetchAdd "_" (Ref.at "rseq" (.var "p")) (.lit 1),   -- 505
      .fetchAdd "o" (Ref.at "closed" (.var "p")) (.lit 1),   -- 506
      .br (.eq (.var "o") (.lit 1)) 510,   -- 507
      .xchg "_" (Ref.at "plive" (.var "p")) (.lit 0),   -- 508
      .jmp 510,   -- 509
      .jmp 511,   -- 510
      .jmp 651,   -- 511
      .br (.eq (.var "op") (.lit 9)) 537,   -- 512
      .br (.ne (.var "re") (.lit 0)) 536,   -- 513
      .assign "p" (.var "re"),   -- 514
      .assign "l" (.var "p"),   -- 515
      .assign "me" .cpu,   -- 516
      .load "self" (Ref.at "current" (.var "me")),   -- 517
      .br .tt 524,   -- 518
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 519
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 523,   -- 520
      .jmp 524,   -- 521
      .jmp 523,   -- 522
      .jmp 518,   -- 523
      .load "rc" (Ref.at "rcnt" (.var "p")),   -- 524
      .load "wr" (Ref.at "writers" (.var "p")),   -- 525
      .assign "l" (.var "p"),   -- 526
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 527
      .assign "ev" (.lit 0),   -- 528
      .br (.ne (.var "rc") (.lit 0)) 532,   -- 529
      .assign "ev" (.add (.var "ev") (.sym "POLLIN" 1)),   -- 530
      .jmp 532,   -- 531
      .br (.eq (.var "wr") (.lit 0)) 535,   -- 532
      .assign "ev" (.add (.var "ev") (.sym "POLLHUP" 16)),   -- 533
      .jmp 535,   -- 534
      .jmp 536,   -- 535
      .jmp 651,   -- 536
      .br (.eq (.var "op") (.lit 10)) 563,   -- 537
      .br (.ne (.var "we") (.lit 0)) 562,   -- 538
      .assign "p" (.var "we"),   -- 539
      .assign "l" (.var "p"),   -- 540
      .assign "me" .cpu,   -- 541
      .load "self" (Ref.at "current" (.var "me")),   -- 542
      .br .tt 549,   -- 543
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 544
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 548,   -- 545
      .jmp 549,   -- 546
      .jmp 548,   -- 547
      .jmp 543,   -- 548
      .load "ln" (Ref.at "len" (.var "p")),   -- 549
      .load "rc" (Ref.at "rcnt" (.var "p")),   -- 550
      .load "rd" (Ref.at "readers" (.var "p")),   -- 551
      .assign "l" (.var "p"),   -- 552
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 553
      .assign "ev" (.lit 0),   -- 554
      .br (.and (.lt (.var "ln") (.sym "PIPE_SIZE" 4096)) (.lt (.var "rc") (.sym "PIPE_RECS" 16))) 558,   -- 555
      .assign "ev" (.add (.var "ev") (.sym "POLLOUT" 4)),   -- 556
      .jmp 558,   -- 557
      .br (.eq (.var "rd") (.lit 0)) 561,   -- 558
      .assign "ev" (.add (.var "ev") (.sym "POLLERR" 8)),   -- 559
      .jmp 561,   -- 560
      .jmp 562,   -- 561
      .jmp 651,   -- 562
      .br (.eq (.var "re") (.lit 2)) 651,   -- 563
      .assign "p" (.var "re"),   -- 564
      .choose "n" (.lit 4098),   -- 565
      .choose "nb" (.lit 2),   -- 566
      .br (.eq (.var "n") (.lit 0)) 571,   -- 567
      .assign "r" (.lit 0),   -- 568
      .jmp 650,   -- 569
      .jmp 571,   -- 570
      .br .tt 650,   -- 571
      .assign "l" (.var "p"),   -- 572
      .assign "me" .cpu,   -- 573
      .load "self" (Ref.at "current" (.var "me")),   -- 574
      .br .tt 581,   -- 575
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 576
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 580,   -- 577
      .jmp 581,   -- 578
      .jmp 580,   -- 579
      .jmp 575,   -- 580
      .assign "got" (.lit 0),   -- 581
      .load "rc" (Ref.at "rcnt" (.var "p")),   -- 582
      .assign "rc0" (.var "rc"),   -- 583
      .br (.and (.lt (.var "got") (.var "n")) (.ne (.var "rc") (.lit 0))) 611,   -- 584
      .load "rh" (Ref.at "rhead" (.var "p")),   -- 585
      .load "rl" (Ref.at "rlen" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "rh"))),   -- 586
      .assign "t" (.var "rl"),   -- 587
      .br (.lt (.sub (.var "n") (.var "got")) (.var "t")) 591,   -- 588
      .assign "t" (.sub (.var "n") (.var "got")),   -- 589
      .jmp 591,   -- 590
      .load "hd" (Ref.at "head" (.var "p")),   -- 591
      .load "ln" (Ref.at "len" (.var "p")),   -- 592
      .load "gt" (Ref.at "rtot" (.var "p")),   -- 593
      .assign "i" (.lit 0),   -- 594
      .br (.lt (.var "i") (.var "t")) 600,   -- 595
      .load "c" (Ref.at "ring" (.add (.mul (.var "p") (.sym "PIPE_SIZE" 4096)) (.mod (.add (.var "hd") (.var "i")) (.sym "PIPE_SIZE" 4096)))),   -- 596
      .store (Ref.at "rbuf" (.add (.mul .cpu (.lit 8192)) (.add (.var "got") (.var "i")))) (.var "c"),   -- 597
      .assign "i" (.add (.var "i") (.lit 1)),   -- 598
      .jmp 595,   -- 599
      .store (Ref.at "head" (.var "p")) (.mod (.add (.var "hd") (.var "t")) (.sym "PIPE_SIZE" 4096)),   -- 600
      .store (Ref.at "len" (.var "p")) (.sub (.var "ln") (.var "t")),   -- 601
      .store (Ref.at "rlen" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "rh"))) (.sub (.var "rl") (.var "t")),   -- 602
      .store (Ref.at "rtot" (.var "p")) (.add (.var "gt") (.var "t")),   -- 603
      .br (.eq (.var "rl") (.var "t")) 609,   -- 604
      .store (Ref.at "rhead" (.var "p")) (.mod (.add (.var "rh") (.lit 1)) (.sym "PIPE_RECS" 16)),   -- 605
      .store (Ref.at "rcnt" (.var "p")) (.sub (.var "rc") (.lit 1)),   -- 606
      .assign "rc" (.sub (.var "rc") (.lit 1)),   -- 607
      .jmp 609,   -- 608
      .assign "got" (.add (.var "got") (.var "t")),   -- 609
      .jmp 584,   -- 610
      .br (.ne (.var "rc0") (.lit 0)) 620,   -- 611
      .assign "l" (.var "p"),   -- 612
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 613
      .fetchAdd "_" (Ref.at "wseq" (.var "p")) (.lit 1),   -- 614
      .br (.ne (.var "got") (.lit 0)) 619,   -- 615
      .assign "r" (.var "got"),   -- 616
      .jmp 650,   -- 617
      .jmp 619,   -- 618
      .jmp 649,   -- 619
      .load "wr" (Ref.at "writers" (.var "p")),   -- 620
      .br (.eq (.var "wr") (.lit 0)) 627,   -- 621
      .assign "l" (.var "p"),   -- 622
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 623
      .assign "r" (.lit 0),   -- 624
      .jmp 650,   -- 625
      .jmp 627,   -- 626
      .br (.ne (.var "nb") (.lit 0)) 633,   -- 627
      .assign "l" (.var "p"),   -- 628
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 629
      .assign "r" (.sym "ERR(EAGAIN)" 18446744073709551605),   -- 630
      .jmp 650,   -- 631
      .jmp 633,   -- 632
      .load "sq" (Ref.at "rseq" (.var "p")),   -- 633
      .assign "l" (.var "p"),   -- 634
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 635
      .assign "ws" (.sym "SLEEPQ_WOKEN" 1),   -- 636
      .load "cs" (Ref.at "rseq" (.var "p")),   -- 637
      .br (.and (.eq (.var "cs") (.var "sq")) (.ne (.var "ws") (.sym "SLEEPQ_INTR" 3))) 645,   -- 638
      .choose "sg" (.lit 2),   -- 639
      .br (.ne (.var "sg") (.lit 0)) 643,   -- 640
      .assign "ws" (.sym "SLEEPQ_INTR" 3),   -- 641
      .jmp 643,   -- 642
      .load "cs" (Ref.at "rseq" (.var "p")),   -- 643
      .jmp 638,   -- 644
      .br (.eq (.var "ws") (.sym "SLEEPQ_INTR" 3)) 649,   -- 645
      .assign "r" (.sym "ERR(ERESTARTSYS)" 18446744073709551104),   -- 646
      .jmp 650,   -- 647
      .jmp 649,   -- 648
      .jmp 571,   -- 649
      .jmp 651,   -- 650
      .jmp 2   -- 651
    ] := by
  decide

end Files.Pipe2
