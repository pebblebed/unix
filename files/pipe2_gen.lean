-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.pipe2_tso

/-! The printer's entry point for files/pipe.c, from files/pipe2.lean,
kept apart from the proof modules so that an edit to model/Print.lean
rebuilds the generators alone (HACKING.md, "Build times"). It imports
files/pipe2_tso.lean, which imports every layer of the program's
invariant (pipe2_lock, pipe2_safe, pipe2_bytes, pipe2_wakeup), so no C is
emitted from a failed proof.

What is emitted is pipe2.lean's eight operations (`peek`, `commit`,
`read`, `write`, `writeFault`, `release`, `readPoll`, `writePoll`), not
its `test` (whose file read is files/rw.lean's loop, emitted as rw.c).
The ghost words (`rtot`, `wtot`, `hist`) and the locks' index `l` emit
nothing. The calls print their text: the pipe's lock and its call mutex
(adaptive_acquire, adaptive_release on `&p->lock` and `&p->call`), the
wait (sleepq_wait on the channel and its sequence word), the wake
(`pipe_wake`), the free (`pipe_free`) and the signal (`pipe_sigpipe`)
are files/pipe_prims.h's and files/pipe_alloc.c's, trusted
(arch/x86_64/INVARIANTS.md). A pipe is `p` in the model, a number, and
`struct pipe *` in the C; a word of pipe `p` is `p->word`. The ring's
cell `p * PIPE_SIZE + i` is `p->ring[i]`, a record's `p * PIPE_RECS +
s` is `p->rlen[s]` and `p->rfill[s]`, and a caller's buffer cell
`cpu * CHUNK + i` is `buf[i]` (the strides exceed every index: the
ring's index is taken mod PIPE_SIZE, a slot mod PIPE_RECS, and the
counts the program copies are at most what the caller's buffer holds).
The peek's `end` is the model's local, which its caller names (`&end`);
the C passes it back through `endp` before each return. Every word but
the two sequence words and `closed` is the pipe lock's or the caller's,
and is accessed plainly; `rseq` and `wseq` are loaded unlocked by the
wait and counted up by the wake, and `closed` is counted up by each
closer outside the lock, so they are atomic (files/INVARIANTS.md, the
pipe's x86-TSO form). -/

namespace Files.Pipe2
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-! ## Emitting C -/

/-- The words of a pipe the C reaches through the pipe's pointer. -/
def pipeField (g : String) : Bool :=
  g = "head" ∨ g = "len" ∨ g = "readers" ∨ g = "writers" ∨ g = "closed" ∨
    g = "rseq" ∨ g = "wseq" ∨ g = "rhead" ∨ g = "rcnt"

/-- The spelling of everything but the strided cells, used for the
index text of those. -/
def baseC : Ctx where
  global  := fun g => g
  indexed := fun g i => if pipeField g then s!"{i}->{g}" else s!"{g}[{i}]"
  prim    := fun q => s!"{q}()"
  localType := fun x =>
    if x = "p" then "struct pipe *" else if x = "c" then "uint8_t" else "uint64_t"
  wordType := fun g => if g = "ring" ∨ g = "rbuf" ∨ g = "wbuf" then "uint8_t" else "uint64_t"
  indexType := fun g => if pipeField g then "struct pipe *" else "uint64_t"
  plain := fun g => g ≠ "rseq" ∧ g ≠ "wseq" ∧ g ≠ "closed"

/-- The ring's cell `p * PIPE_SIZE + i` is `p->ring[i]`, a record's
`p * PIPE_RECS + s` is `p->rlen[s]` or `p->rfill[s]`; a caller's buffer
cell `cpu * CHUNK + i` is `buf[i]`. -/
def cellC (name : String) : Expr → Option String
  | .add (.mul (.var q) _) i =>
      if name = "ring" ∨ name = "rlen" ∨ name = "rfill" then some s!"{q}->{name}[{i.toC baseC}]"
      else none
  | .add (.mul .cpu _) i =>
      if name = "rbuf" then some s!"((uint8_t *)buf)[{i.toC baseC}]"
      else if name = "wbuf" then some s!"((const uint8_t *)buf)[{i.toC baseC}]"
      else none
  | _ => none

def ctx : Ctx := { baseC with indexedE := cellC }

def peekFn : Fn :=
  { name := "pipe_peek",
    params := "struct pipe *p, void *buf, uint64_t off, uint64_t k, uint64_t want, uint64_t first, uint64_t nb, uint64_t *endp",
    paramNames := ["p", "buf", "off", "k", "want", "first", "nb"],
    body := peek Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease,
    retType := "uint64_t", retVal := some (.var "r"), extraLocals := ["ws", "end"],
    retPre := "*endp = end; " }
def commitFn : Fn :=
  { name := "pipe_commit", params := "struct pipe *p, uint64_t m", paramNames := ["p", "m"],
    body := commit Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease }
def readFn : Fn :=
  { name := "pipe_read", params := "struct pipe *p, void *buf, uint64_t n, uint64_t nb",
    paramNames := ["p", "buf", "n", "nb"],
    body := read Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease,
    retType := "uint64_t", retVal := some (.var "r"), extraLocals := ["ws"] }
def writeFn : Fn :=
  { name := "pipe_write",
    params := "struct pipe *p, const void *buf, uint64_t n, uint64_t nb, uint64_t cm",
    paramNames := ["p", "buf", "n", "nb", "cm"],
    body := write Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease,
    retType := "uint64_t", retVal := some (.var "r"), extraLocals := ["ws"] }
def writeFaultFn : Fn :=
  { name := "pipe_write_fault", params := "struct pipe *p, uint64_t n, uint64_t nb, uint64_t cm",
    paramNames := ["p", "n", "nb", "cm"],
    body := writeFault Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease,
    retType := "uint64_t", retVal := some (.var "r"), extraLocals := ["ws"] }
def releaseFn : Fn :=
  { name := "pipe_end_release", params := "struct pipe *p, uint64_t rdr",
    paramNames := ["p", "rdr"], body := release Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease }
def readPollFn : Fn :=
  { name := "pipe_read_poll", params := "struct pipe *p", paramNames := ["p"],
    body := readPoll Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease,
    retType := "uint64_t", retVal := some (.var "ev") }
def writePollFn : Fn :=
  { name := "pipe_write_poll", params := "struct pipe *p", paramNames := ["p"],
    body := writePoll Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease,
    retType := "uint64_t", retVal := some (.var "ev") }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/pipe2.lean by `lake build pipe2_gen`. Do not edit.
 * The Lean files hold the pipe's operations, the proofs (pipe2_lock:
 * pipe_mutex, call_mutex; pipe2_safe: touch_live, counts_exact,
 * free_alone, lock_outlives; pipe2_bytes: ring_clean, write_bytes,
 * peek_bytes, peek_takes_nothing, commit_bytes, efault_keeps,
 * read_bytes, hist_stable, write_atomic; pipe2_wakeup:
 * no_lost_wakeup_reader, _writer and _fault, oweR_paid, oweW_paid,
 * eof_exact, epipe_exact, poll_read, poll_write; pipe2_bound:
 * section_bounded; pipe2_tso: the same under x86-TSO) and the printer
 * that produced this text. The locks are the adaptive lock through its
 * specification (concurrency/adaptive_spec.lean); the wait, the wake,
 * the signal and the free are files/pipe_prims.h's and
 * files/pipe_alloc.c's, which also makes a pipe and its two open files,
 * trusted.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include \"files/pipe_prims.h\"
#include \"syscall/syscall.h\"
"

end Files.Pipe2

def main : IO Unit :=
  IO.print (Model.emit Files.Pipe2.ctx Files.Pipe2.header
    [Files.Pipe2.peekFn, Files.Pipe2.commitFn, Files.Pipe2.readFn, Files.Pipe2.writeFn,
     Files.Pipe2.writeFaultFn, Files.Pipe2.releaseFn, Files.Pipe2.readPollFn,
     Files.Pipe2.writePollFn])
