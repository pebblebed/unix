How to pick this project up from a clean checkout.

Read README.md, INVARIANTS.md and PLAN.md first (CLAUDE.md says in
which order). This file is the rest: the environment, the build, the
shape of a proved module, and the traps already fallen into.


Environment (macOS; Linux differs only in package names)
--------------------------------------------------------

On Linux without elan, the pinned toolchain can be unpacked by hand:
fetch lean-<version>-linux.tar.zst from the lean4 releases, extract it
to ~/.elan/toolchains/<any name>, and symlink its bin/lean and
bin/lake into ~/.elan/bin, which is where mk/flags.mk looks.

    brew install llvm lld qemu          # clang, llvm-objcopy, ld.lld, qemu
    curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --no-modify-path --default-toolchain none
    ~/.elan/bin/elan toolchain install $(cat lean-toolchain)

mk/flags.mk finds every tool by full path (Homebrew's llvm is keg-only
and macOS make 3.81 ignores an exported PATH for simple recipe lines),
so nothing needs to be on PATH. The first `lake build` compiles the
Lean modules from scratch; a minute or so.

Smoke test, which also proves everything and regenerates the C:

    make test

Expected: two QEMU boots, every check "ok", then PASS. `make run`
boots with serial on the terminal (Ctrl-A X quits); `make run-gui`
shows the text-mode display; `make run APPEND=selftest=div0` shows the
exception dump.


What builds what
----------------

    make                      -> build/kernel.bin (and kernel.elf)
      arch/x86_64/hal/Makefile  proves intr.lean, emits+checks intr.c
      concurrency/Makefile      proves corelock.lean, emits+checks corelock.c
      threads/Makefile          proves thread.lean, emits+checks thread.c
      scheduler/Makefile        proves wakelist.lean, emits+checks wakelist.c
      then clang, ld.lld, llvm-objcopy

A theorem that fails stops the build before any C is compiled. A
hand edit to a generated .c fails its `check` target. `lake build`
alone type-checks all Lean; the lakefile lists every module.


The shape of a proved module
----------------------------

Two kinds exist.

Single-CPU, own machine: arch/x86_64/hal/intr.lean. A small machine
(the interrupt flag, pending, the STI shadow), a bool-only language,
functions as terms, theorems by `simp`, a printer.

Shared-memory, n CPUs: model/Lang.lean + model/Sem.lean, used by
concurrency/corelock.lean, threads/thread.lean and
scheduler/wakelist.lean. The recipe:

1. Write each C function's body as a `Stmt`. Shared memory only
   through load/store/fetchAdd/cas/xchg on a `Ref`. Opaque calls are
   `prim`. Test-only nondeterminism is `choose`.
2. Write a `test` statement: `while tt` around the bodies inlined,
   with `choose` picking what a CPU does. `prog := compile test 0`.
3. State `prog_eq : prog = [ ... ]` by `decide`, numbering each
   instruction in a comment. The pcs are what the invariant names.
4. Define per-CPU predicates by pc (holding, owns, wakes...) and an
   invariant `Inv`/`J` over the system; prove the theorem you want
   as a consequence of it (`Inv.mutex`, `J.ownU`).
5. Prove preservation with one lemma per interesting instruction
   (take/serve; claim/release/wake/drain) and one `local` lemma for
   steps that change only the stepping CPU. The step theorem splits
   on the pc with `rcases (by omega : pc = 0 ∨ ... ∨ N ≤ pc)` and, in
   each case, states the post-state explicitly:
       have e : step prog s k v = { s with ... } := by simp [step, prog_eq, hp, execInstr, ...]
       rw [e]; exact TheLemma k h hp
6. `Reach.inv` lifts it to every reachable state. Pin the axioms with
   `#guard_msgs in #print axioms`; a `sorry` shows up as `sorryAx`.
7. A `Ctx` names the C spelling of each global and primitive; `Fn`
   records name, params, return; `main` prints `emit ...`. Add a
   lean_lib root and a lean_exe to lakefile.toml, a Makefile next to
   the module (copy concurrency/Makefile), and the objects plus a
   FORCE rule to the root Makefile.

State every assumption the proof does not cover in the module's
docstring (wrap, SC versus acq/rel, one thread per CPU, the C
compiler). List each new trusted primitive as an axiom line in
arch/x86_64/INVARIANTS.md.


Traps already fallen into
-------------------------

Lean
- Imports go before the module docstring.
- Inside `theorem Reach.inv`, `step` resolves to the constructor
  `Reach.step`; the constructor is `next` and the function is written
  `Model.step` where ambiguous.
- A record literal spanning lines inside a tactic block must have its
  continuation fields aligned with the first field, else "expected
  '}'". Single lines are safer; `{ s with ... }` keeps literals short.
- `omega` does not use implication hypotheses. Instantiate them first
  (`have := h hh`) and give omega plain facts.
- `simp` cannot see that `"cur" ≠ "t"`; each module declares the
  string inequalities it needs as `@[simp] theorem x_y : ("x" = "y") = False := by decide`.
- With `set_option warningAsError true`, the unused-simp-argument
  linter is fatal; modules that use broad simp sets set
  `linter.unusedSimpArgs false`.
- `simp` can leave `a = a` open when the two sides carry different
  `Decidable` instances inside an `if`; `<;> rfl` after it closes it.
- Projections of a record literal (`{ g := g', ... }.g`) block `rw`;
  use `simp only [...]`.
- `Classical.choice` appears in the axiom list whenever `by_cases` is
  used; it is one of the three standard axioms and is fine.
- `subst hck` with `hck : c = k` eliminates `k`, not `c`; name the
  survivor `c` afterwards.
- A linked structure is stated with an explicit list witness
  (`∃ L, Chain R head L`) and an inductive `Chain`; preservation
  constructs the new witness. `Chain.congr_on` carries a chain across
  a step that changes the successor relation only off its nodes, and
  `Chain.unique` (successor is a function) lets the exported theorems
  speak about any chain the reader names. See scheduler/wakelist.lean.
- `#eval (prog.zipIdx.map fun (ins, i) => s!"{i}: {repr ins}")` prints
  the numbered flat form to copy into `prog_eq`.

Build and boot
- clang rewrites `1 / x` as a compare-and-select; a deliberate #DE
  needs both operands volatile.
- QEMU's multiboot loader reads load_end - load_addr bytes; with a
  flat image from objcopy, set load_end_addr = 0 ("whole file").
- The QEMU monitor parses `pmemsave 0xb8000 4000 /var/...` as a
  division; the harness runs QEMU with cwd in its temp dir and passes
  a bare filename.
- The UART sends CR LF; the harness strips CR before grepping.
- Thirteen tick lines a second scroll the VGA banner off in three
  seconds; VGA checks that need the banner use the div0 boot.
- QEMU emulates x2APIC under TCG only from 9.0. On a Linux box with
  no /dev/kvm and a distribution QEMU 8.x (Ubuntu 24.04), the plain
  boot panics "no x2APIC" and only the div0 case of `make test`
  passes; the proofs and the build are unaffected.
