Read first, in this order: README.md (what this is, the tree, how
proofs and C relate), INVARIANTS.md (system-wide guarantees and the
form every INVARIANTS.md takes), PLAN.md (current goal, decisions,
milestone status, and the Status line that says what is next).
Resuming on a fresh machine, or adding a proved module: HACKING.md
(environment, `make test`, the module recipe, known traps).

Before changing a directory, read its INVARIANTS.md. A change that
weakens a Guarantee another file Relies on is a change to both files.

C inside the proved boundary is emitted from Lean, never edited by
hand: edit the .lean, run `make check` in that directory. Trusted asm
and C each get an axiom line in arch/<arch>/INVARIANTS.md before merge.

Bounds are symbolic constants (INTR_OFF_MAX, S, T, ...). Write them,
never cycles or nanoseconds.

Warnings that are free to fix are fixed before merge: a deprecated
name, an unused simp argument, an unused binder, a stale guard
message. Read the build's output (HACKING.md, "Rules that follow").

Lean toolchain is in ~/.elan/bin; the Makefiles add it to PATH.

Update PLAN.md's status lines when a milestone or decision changes.
