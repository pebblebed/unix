-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.path

/-! The generator for files/path.c: the printer's context and the
four functions of files/path.lean. -/

namespace Files.Path
open Model

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "pbyte" then s!"*(const uint8_t *)({i})"
    else if g = "isdir" then s!"S_ISDIR({i}->mode)"
    else if g = "ws_p" then s!"{i}->p"
    else if g = "ws_comp" then s!"{i}->comp"
    else if g = "ws_len" then s!"{i}->len"
    else if g = "ws_end" then s!"{i}->end"
    else if g = "nmout" ∨ g = "nlout" then s!"*{i}"
    else s!"{g}[{i}]"
  prim    := fun p => p
  plain   := fun _ => true
  localType := fun x =>
    if x = "pp" ∨ x = "pq" ∨ x = "pn" ∨ x = "path" ∨ x = "name" then "const char *"
    else if x = "dir" ∨ x = "root" ∨ x = "cur" ∨ x = "w" then "struct vnode *"
    else if x = "nmout" then "const char **"
    else if x = "nlout" then "uint64_t *"
    else "uint64_t"
  wordType := fun w => if w = "ws_p" ∨ w = "ws_comp" ∨ w = "ws_end" ∨ w = "nmout" then "const char *" else "uint64_t"
  indexType := fun w =>
    if w = "pbyte" then "const char *"
    else if w = "isdir" then "struct vnode *"
    else if w = "nmout" then "const char **"
    else if w = "nlout" then "uint64_t *"
    else "struct path_walk *"

def stepKindFn : Fn :=
  { name := "step_kind", params := "struct vnode *dir, const char *name, uint64_t len, struct vnode *root",
    paramNames := ["dir", "name", "len", "root"], body := stepKindS,
    retType := "uint64_t", retVal := some (.var "sk") }
def pathBeginFn : Fn :=
  { name := "path_begin", params := "struct path_walk *ws, const char *path", paramNames := ["ws", "path"],
    body := pathBeginS, retType := "uint64_t", retVal := some (.var "wk") }
def pathComponentFn : Fn :=
  { name := "path_component",
    params := "struct path_walk *ws, struct vnode *cur, bool want_last, const char **nmout, uint64_t *nlout",
    paramNames := ["ws", "cur", "want_last", "nmout", "nlout"], body := pathComponentS,
    retType := "uint64_t", retVal := some (.var "wk") }
def pathWantsDirFn : Fn :=
  { name := "path_wants_dir", params := "const struct path_walk *ws, struct vnode *w", paramNames := ["ws", "w"],
    body := pathWantsDirS, retType := "uint64_t", retVal := some (.var "nd") }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/path.lean by `lake build path_gen`. Do not
 * edit. The Lean files hold what the path walk reads of a path's
 * text: whether it is absolute, its next component and what the walk
 * does with it, whether its last component asked for a directory,
 * and what kind of step a name is; the proofs (files/path_run.lean);
 * and the printer that produced this text. The walk itself is
 * files/vnode.c's.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include \"files/vfs.h\"
#include \"files/vnode_prims.h\"
"

end Files.Path

def main : IO Unit :=
  IO.print (Model.emit Files.Path.ctx Files.Path.header
    [Files.Path.stepKindFn, Files.Path.pathBeginFn, Files.Path.pathComponentFn, Files.Path.pathWantsDirFn])
