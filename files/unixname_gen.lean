-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.unixname_thm

/-! The printer's entry point for files/unixname.c, kept apart from the
proof modules (HACKING.md, "Build times"). It imports
files/unixname_thm.lean, and so the invariant and its step theorem:
no C is emitted from a failed proof.

What is emitted is files/unixname.lean's nine operations with the
adaptive lock's calls as their text, a call's body never printed
(the proofs are of the lock's specification,
concurrency/adaptive_spec.lean, and so are the bodies passed here:
this module imports nothing of the real lock), not its `test`. A record is `r` in the model and in the C, a number 1 to
UNIX_NAMES_MAX, and its words are fields of `unix_names[r]`
(files/unixname_prims.h); a record's cell `j` is `unix_q[r *
UNIX_BACKLOG_MAX + j]` with its stamp in `unix_qs`. A connection, a
token and a key are numbers here: the addresses of a pair's server
half, of the owning socket and of the caller's name (files/
unix_glue.c casts). No word is plain: each is loaded by an atomic
load and written by an exchange, a compare-and-swap or an add. -/

namespace Files.Unixname
open Model

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "nst" then s!"unix_names[{i}].owner"
    else if g = "nbl" then s!"unix_names[{i}].backlog"
    else if g = "nstamp" then s!"unix_names[{i}].stamp"
    else if g = "q" then s!"unix_q[{i}]"
    else if g = "qs" then s!"unix_qs[{i}]"
    else s!"{g}[{i}]"
  prim    := fun p => p

def allocFn : Fn :=
  { name := "unix_name_alloc", params := "uint64_t tok", paramNames := ["tok"], body := allocS,
    retType := "uint64_t", retVal := some (.var "r") }
def bindFn : Fn :=
  { name := "unix_name_bind", params := "uint64_t r, uint64_t key", paramNames := ["r", "key"],
    body := bindS Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease,
    retType := "uint64_t", retVal := some (.var "x"), extraLocals := ["k2"] }
def listenFn : Fn :=
  { name := "unix_name_listen", params := "uint64_t r, uint64_t bl", paramNames := ["r", "bl"], body := listenS }
def lookupFn : Fn :=
  { name := "unix_name_lookup", params := "uint64_t key", paramNames := ["key"], body := lookupS,
    retType := "uint64_t", retVal := some (.var "r"), extraLocals := ["k2"] }
def connectFn : Fn :=
  { name := "unix_name_connect", params := "uint64_t key, uint64_t e", paramNames := ["key", "e"],
    body := connectS Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease,
    retType := "uint64_t", retVal := some (.var "x"), extraLocals := ["r"] }
def acceptFn : Fn :=
  { name := "unix_name_accept", params := "uint64_t r", paramNames := ["r"],
    body := acceptS Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease,
    retType := "uint64_t", retVal := some (.var "e") }
def unbindFn : Fn :=
  { name := "unix_name_unbind", params := "uint64_t r", paramNames := ["r"],
    body := unbindS Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease }
def drainFn : Fn :=
  { name := "unix_name_drain", params := "uint64_t r", paramNames := ["r"], body := drainS,
    retType := "uint64_t", retVal := some (.var "e") }
def freeFn : Fn :=
  { name := "unix_name_free", params := "uint64_t r", paramNames := ["r"], body := freeS }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/unixname.lean by `lake build unixname_gen`. Do
 * not edit. The Lean files hold the names of local sockets and their
 * listeners' queues: a record of the pool claimed, published under a
 * name no record has, its backlog set, a connection queued at the
 * record a name is published under in one section of the name lock,
 * the connection that waited longest taken, and the close (the name
 * taken back, the cells drained, the record freed); the proofs
 * (unixname_inv, unixname_step, unixname_thm: name_mutex,
 * name_unique, pair_count, queued_live, connect_lands, free_empty,
 * accept_fifo, wake_accept, wake_connect, wake_close and
 * unixname_tso, the same under
 * x86-TSO: the program has no plain store) and the printer that
 * produced this text. The lock is the adaptive lock through its
 * specification (concurrency/adaptive_spec.lean); the pool, the
 * comparison of names and the wake are files/unix_glue.c's
 * (files/unixname_prims.h), trusted.
 */
#include <stddef.h>
#include <stdint.h>
#include \"files/unix.h\"
#include \"files/unixname_prims.h\"
#include \"concurrency/adaptive.h\"
#include \"syscall/syscall.h\"
"

end Files.Unixname

def main : IO Unit :=
  IO.print (Model.emit Files.Unixname.ctx Files.Unixname.header
    [Files.Unixname.allocFn, Files.Unixname.bindFn, Files.Unixname.listenFn,
     Files.Unixname.lookupFn, Files.Unixname.connectFn,
     Files.Unixname.acceptFn, Files.Unixname.unbindFn, Files.Unixname.drainFn, Files.Unixname.freeFn])
