-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Call

/-!
# model/CallAt.lean

The forward map of a call by contract (PLAN.md, "x-seal-lock-2").

model/Call.lean's `Contract.phi` sends a pc of the client with the
real bodies to a pc of the client with the abstract ones. It is not
one to one: a real body's instructions that stutter have the image
of the instruction they stand at, and those of a body's tail that
stand at the abstract body's end have the image of the client's own
instruction after the call. So "a pc whose image is `a`" is the
right antecedent of a theorem (the theorem holds at each such pc)
and the wrong conclusion of one: "the run reaches a pc whose image
is the release" is met only by the release's first instruction, but
"reaches a pc whose image is the instruction after the release" is
met inside the release's tail, before the release has returned.

`Contract.psi` is the map the other way, by the same recursion on
the client's statement: an abstract pc that is the client's own
instruction goes to that instruction in the program with the real
bodies, moved by the bodies' real sizes where `phi` moves by their
abstract ones. A statement that says where a CPU IS, or GETS TO,
says `pc = K.psi sA a`: one pc, named by no number and no body's
extent, that moves by itself when a body grows.

At an abstract pc inside a callee's abstract body `psi` is the first
pc of the real body sent there, the real body's end if none is: a
real body need not have an instruction at each of its abstract
body's (the adaptive lock's acquire has none at `absAcquire`'s dead
jump), so `phi (psi a) = a` and the order of `psi` are facts of the
client's own instructions, and a client has each where it uses it
by evaluation (devices/tty/ldisc_real.lean: `phi_ent`, `phi_exit`,
and `phi_ent_only`, `phi_exit_only`, that no other pc has the
image). NOT PROVED here: `phi (psi a) = a` and `psi` strictly
increasing, for every client and every abstract pc outside a
callee's body, by the induction `phi_end` makes.
-/

set_option warningAsError true

namespace Model.Call.Contract
variable (K : Contract)

/-- The forward map, constructed: the client's own instructions go
to themselves, moved by the bodies' real sizes; an abstract pc
inside a callee's body to the first pc of the real body sent there. -/
def psi : Stmt → Nat → Nat
  | .skip, _ => 0
  | .seq a b, i =>
    if i < a.size then psi a i else (K.inline a).size + psi b (i - a.size)
  | .ite _ t e, i =>
    if i = 0 then 0
    else if i ≤ t.size + 1 then 1 + psi t (i - 1)
    else (K.inline t).size + 2 + psi e (i - t.size - 2)
  | .«while» _ b, i =>
    if i = 0 then 0
    else if i ≤ b.size + 1 then 1 + psi b (i - 1)
    else (K.inline b).size + 2
  | .call _ b, i =>
    match K.find b with
    | some sp => sp.map.idxOf i
    | none => psi b i
  | .ghost b, i => psi b i
  | .block b, i => psi b i
  | _, i => i

end Model.Call.Contract
