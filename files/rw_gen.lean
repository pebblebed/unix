-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.rw

/-! The printer's entry point for files/rw.c, kept apart from the
proof module so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). -/

namespace Files.RW
open Model

/-! ## Emitting C -/

def ctx : Ctx where
  global := fun g => g
  prim   := fun p => s!"{p}()"
  localType := fun x =>
    if x = "f" then "struct file *" else if x = "fr" then "struct frame *" else "uint64_t"

/-- The three functions: a file, the user range's base and length.
`got`, `err`, `left` and `kept`, and the read's `end` and `fin`, are
assigned by the calls' texts. -/
def readFn : Fn :=
  { name := "vfs_read_user", params := "struct file *f, uint64_t p, uint64_t n",
    paramNames := ["f", "p", "n"], body := readUser, retType := "uint64_t",
    retVal := some (.var "ret"), extraLocals := ["got", "end", "fin", "err", "left", "kept"] }
def getdentsFn : Fn :=
  { name := "vfs_getdents_user", params := "struct file *f, uint64_t p, uint64_t n",
    paramNames := ["f", "p", "n"], body := getdentsUser, retType := "uint64_t",
    retVal := some (.var "ret"), extraLocals := ["got", "end", "fin", "err", "left", "kept"] }
def writeFn : Fn :=
  { name := "vfs_write_user", params := "struct file *f, uint64_t p, uint64_t n",
    paramNames := ["f", "p", "n"], body := writeUser, retType := "uint64_t",
    retVal := some (.var "ret"), extraLocals := ["got", "err", "left"] }

def retryFn : Fn :=
  { name := "file_retry", params := "uint64_t used, uint64_t progress, uint64_t miss",
    paramNames := ["used", "progress", "miss"], body := retryGuard, retType := "uint64_t",
    retVal := some (.var "retry") }

def file_growthFn : Fn :=
  { name := "file_growth", params := "uint64_t size, uint64_t off, uint64_t len, uint64_t append",
    paramNames := ["size", "off", "len", "append"], body := growth,
    retType := "uint64_t", retVal := some (.var "r") }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/rw.lean by `lake build rw_gen`. Do not edit.
 * The Lean file holds the chunk loops, the proof that every copy
 * lies inside the range the dispatcher checked (copy_within), and
 * the printer that produced this text. A read peeks the next chunk
 * of a piece, copies it out and commits the piece when it ends
 * (file_read_peek, file_read_commit; PLAN.md, p3); a read whose copy
 * out faults asks the file what of the open piece it keeps
 * (file_read_keep) and ends there. The primitives are
 * files/rw_prims.h (files/vfs.c) and, for a pipe write's stage,
 * files/vfs.h and the frame allocator; the dispatcher calls these
 * three with a checked range (syscall/dispatch.lean).
 */
#include <stdint.h>
#include \"arch/x86_64/hal/uaccess_wrap_prims.h\"
#include \"files/vfs.h\"
#include \"files/rw_prims.h\"
#include \"syscall/syscall.h\"
#include \"memory_management/page_alloc/frame.h\"
#include \"files/pipe_prims.h\"   /* PIPE_BUF */
"

end Files.RW

def main : IO Unit :=
  IO.print (Model.emit Files.RW.ctx Files.RW.header [Files.RW.readFn, Files.RW.getdentsFn, Files.RW.writeFn, Files.RW.retryFn, Files.RW.file_growthFn])
