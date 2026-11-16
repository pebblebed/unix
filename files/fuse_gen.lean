-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.fuse_step

/-! The printer's entry point for files/fuse.c, kept apart from the
proof modules so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). It imports
files/fuse_step.lean, the invariant's step theorem and what it says
of a run, so no C is emitted from a failed proof.

What is emitted is fuse.lean's six operations (`send`, `take`,
`reply`, `abort`, `poll`, `mount`), not its `test`. A connection is
a number in no model word and its address in the C: the words are
its fields (`c->state[i]`, `c->seq[i]`, `c->abort`, ...), each
exchanged, compared-and-swapped or counted and never stored plainly.
The calls print their text; they are files/fuse_prims.h's, trusted
(arch/x86_64/INVARIANTS.md). -/

namespace Files.Fuse
open Model

def ctx : Ctx where
  global  := fun g => if g = "state" ∨ g = "seq" then g else s!"c->{g}"
  indexed := fun g i => s!"c->{g}[{i}]"
  prim    := fun q => s!"{q}()"
  localType := fun _ => "uint64_t"
  wordType := fun _ => "uint64_t"
  indexType := fun _ => "uint64_t"
  plain := fun _ => False

def sendFn : Fn :=
  { name := "fuse_send", params := "struct fuse_conn *c, struct fuse_req *q, uint64_t nr",
    paramNames := ["c", "q", "nr"], body := send,
    retType := "uint64_t", retVal := some (.var "r"), extraLocals := ["fat", "r"] }
def takeFn : Fn :=
  { name := "fuse_take", params := "struct fuse_conn *c, uint64_t nb",
    paramNames := ["c", "nb"], body := take,
    retType := "uint64_t", retVal := some (.var "r"), extraLocals := ["ws"] }
def replyFn : Fn :=
  { name := "fuse_reply",
    params := "struct fuse_conn *c, uint64_t uq, const void *buf, uint64_t len",
    paramNames := ["c", "uq", "buf", "len"], body := reply,
    retType := "uint64_t", retVal := some (.var "r"), extraLocals := ["r"] }
def abortFn : Fn :=
  { name := "fuse_abort", params := "struct fuse_conn *c", paramNames := ["c"], body := abort }
def pollFn : Fn :=
  { name := "fuse_poll", params := "struct fuse_conn *c", paramNames := ["c"], body := poll,
    retType := "uint64_t", retVal := some (.var "ev") }
def mountFn : Fn :=
  { name := "fuse_mount", params := "struct fuse_conn *c", paramNames := ["c"], body := mount,
    retType := "uint64_t", retVal := some (.var "old") }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/fuse.lean by `lake build fuse_gen`. Do not
 * edit. The Lean files hold a FUSE connection's operations, the
 * proofs (fuse_inv and fuse_step: take_once, reply_once,
 * reply_exact, answered_stays, own_excl, sender_owns, no_orphan,
 * ticket_fresh, no_lost_wakeup_sender and _reader, abort_covers, and
 * fuse_tso, the same under x86-TSO: the program has no plain store)
 * and the printer that produced this text. The waits, the wakes and
 * the request's fields are files/fuse_prims.h's; files/fuse_glue.c
 * makes a connection and its open file, trusted.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include \"files/fuse_prims.h\"
#include \"syscall/syscall.h\"
"

end Files.Fuse

def main : IO Unit :=
  IO.print (Model.emit Files.Fuse.ctx Files.Fuse.header
    [Files.Fuse.sendFn, Files.Fuse.takeFn, Files.Fuse.replyFn, Files.Fuse.abortFn,
     Files.Fuse.pollFn, Files.Fuse.mountFn])
