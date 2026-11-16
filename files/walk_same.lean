-- Copyright 2026 Pebblebed Management Company, LLC.
import files.walk
import files.vnode_gen

/-!
# files/walk_same.lean

files/walk.lean's program prints as vnode.c does (`same_text`): the
statement the proofs are of and the statement the C is printed from
differ only in what the printer does not print. It is in a file of
its own because it needs the printer's context, which is
files/vnode_gen.lean's, a generator with a `main`; the walk's
theorems (files/walk_inv.lean and what imports it) are then free of
it and can be imported beside other generators' modules (the root's
Guarantees.lean).

What it does not say: a call prints as its text, a string, whatever
body the model gives it, so that the body is the function the text
names, with its arguments, is not this theorem's. files/walk_inv.lean's
`walk_calls` lists the calls and how each one's arguments reach its
body.
-/

set_option warningAsError true
set_option maxRecDepth 100000

namespace Files.Walk
open Model

/-- The program's statements print as vnode.c's `vfs_walk`,
`vfs_walk_run` and `vfs_step` do: the bodies given to the calls, the
loads and the count's keeping around the step, and the errors'
numbers are not text. -/
theorem same_text :
    (relink Vn.walkLS).toC Vn.ctx "" "" = Vn.walkLS.toC Vn.ctx "" "" ∧
    (relink Vn.walkLS).locals = Vn.walkLS.locals ∧
    (relink Vn.walkRunS).toC Vn.ctx "" "" = Vn.walkRunS.toC Vn.ctx "" "" ∧
    (relink Vn.walkRunS).locals = Vn.walkRunS.locals ∧
    (relink Vn.stepS).toC Vn.ctx "" "" = Vn.stepS.toC Vn.ctx "" "" ∧
    (relink Vn.stepS).locals = Vn.stepS.locals := by
  decide +kernel

end Files.Walk
