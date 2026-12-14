-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.fuse_reply_run

/-! The generator for files/fuse_reply.c: the printer's context and
files/fuse_reply.lean's eight functions. It imports the proofs, so the
C is never emitted from a listing whose theorems fail. -/

namespace Files.FuseReply
open Model

/-- The context with `o` a pointer to struct `out`. -/
def ctxFor (out : String) : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "r8" then s!"fuse_rd8({i})"
    else if g = "r32" then s!"fuse_rd32({i})"
    else if g = "r64" then s!"fuse_rd64({i})"
    else if g = "written" then s!"*{i}"
    else if g.startsWith "o_" then s!"{i}->{g.drop 2}"
    else s!"{g}[{i}]"
  prim    := fun p => p
  plain   := fun _ => true
  localType := fun x =>
    if x = "p" then "const uint8_t *" else if x = "o" then s!"struct {out} *" else if x = "buf" then "void *"
    else "uint64_t"
  wordType := fun _ => "uint64_t"
  indexType := fun w => if w = "r8" ∨ w = "r32" ∨ w = "r64" then "const uint8_t *" else s!"struct {out} *"

def fixedFn (name out : String) (body : Stmt) : Fn :=
  { name := name, params := s!"const uint8_t *p, uint64_t len, struct {out} *o",
    paramNames := ["p", "len", "o"], body := body, retType := "uint64_t", retVal := some (.var "err") }

def writeFn : Fn :=
  { name := "fuse_reply_write", params := "const uint8_t *p, uint64_t len, uint64_t n, uint64_t *written",
    paramNames := ["p", "len", "n", "written"], body := writeS, retType := "uint64_t", retVal := some (.var "err") }

def readFn : Fn :=
  { name := "fuse_reply_read", params := "uint64_t len, uint64_t n", paramNames := ["len", "n"],
    body := readS, retType := "uint64_t", retVal := some (.var "err") }

def dirFn : Fn :=
  { name := "fuse_reply_dirents",
    params := "const uint8_t *p, uint64_t len, void *buf, uint64_t n, uint64_t pos, struct fuse_rdir *o",
    paramNames := ["p", "len", "buf", "n", "pos", "o"], body := dirS, retType := "uint64_t",
    retVal := some (.var "err"), extraLocals := ["r"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/fuse_reply.lean by `lake build fuse_reply_gen`.
 * Do not edit. The Lean files hold the reading of a FUSE daemon's
 * replies, one function a reply shape; the proofs
 * (files/fuse_reply_run.lean: every read is inside the reply's
 * length, a reply of another length than its shape's is refused
 * whole, and the walk over a directory's records ends within a
 * bound linear in the length); and the printer that produced this
 * text.
 */
#include <stdint.h>
#include \"files/vfs.h\"
#include \"files/pack_prims.h\"
#include \"files/fuse_reply.h\"
#include \"files/fuse_reply_prims.h\"
"

def fnText (out : String) (f : Fn) : String := Fn.toC (ctxFor out) f

end Files.FuseReply

open Files.FuseReply in
def main : IO Unit := do
  let fns : List (String × Model.Fn) := [
    ("fuse_rattr", fixedFn "fuse_reply_entry" "fuse_rattr" entryS),
    ("fuse_rattr", fixedFn "fuse_reply_attr" "fuse_rattr" attrOutS),
    ("fuse_ropen", fixedFn "fuse_reply_open" "fuse_ropen" openS),
    ("fuse_rinit", fixedFn "fuse_reply_init" "fuse_rinit" initS),
    ("fuse_rstatfs", fixedFn "fuse_reply_statfs" "fuse_rstatfs" statfsS),
    ("fuse_rattr", writeFn),
    ("fuse_rattr", readFn),
    ("fuse_rdir", dirFn)]
  IO.print header
  IO.print "\n"
  for (_, f) in fns do
    IO.println s!"{f.signature};"
  for (out, f) in fns do
    IO.print "\n"
    IO.println (fnText out f)
