-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock2
import concurrency.adaptive_spec

/-!
# concurrency/lendlock2_apart.lean

concurrency/lendlock2.lean's lending acquire and release with their
names made the lock's own (Linear PEB-1098, stage one): the bodies as
they enter the adaptive lock's contract (then
adaptive_lending.lean; since the hand-off switch, PEB-1144, the
same functions rename gatelock2.lean's bodies in
concurrency/adaptive_gate2.lean). Definitions and two evaluations;
no theorem of a reachable state.

Why. A C function's locals are its own; the model has one namespace
of locals for a CPU and one of words for the machine. lendlock2's
bodies assign 28 locals and write 16 words beyond the present lock's
private ones, and some are names clients use (the locals `c`, `o`,
`h`, `n`, `x`; the word `cnt`). Inlined as they stand they would
read as writes of a client's state, and each such client would fail
the one pass the contract asks of it (`respects`). The mend is made
once, here, on the lock's side, as files/vcount_c.lean's `rnS` does
for two locals of the present release.

What is renamed.

* Every local of the bodies but the four shared with the abstract
  bodies (`l`, `me`, `self`, `old`) and the present private ones
  (concurrency/adaptive_spec.lean's `privateLocals`, already the
  lock's own in every client's pass) becomes `ll_<name>`.
* Every word of the bodies but the owner word, `current`, and the
  present private words (`privateWords`) becomes `ll_<name>`. The
  class word and the thread's base, which the bodies read and never
  write, are renamed with the rest: they are the lock's.
* THE TURNSTILE'S OWN `self`. `turnstile_block` and
  `turnstile_wakeone` begin by reading the current thread into a
  local `self`: in the C, each function's own; in lendlock2, the
  acquire's `self` written again, with `current[cpu]` where the
  acquire's first read has `current[me]`. `self` is kept by the
  contract (it is the abstract acquire's, the value its
  compare-and-swap stores), and the abstract bodies have no such
  instruction where these stand, so as they are the two bodies do
  NOT refine the abstract ones: one instruction each fails, and no
  other (`selfApart` is the mend; adaptive_gate2.lean has the
  evaluation for the kernel's bodies). Inside the block and the wake, and only there,
  `self` becomes a local of the turnstile's (`tself`, then
  `ll_tself`). lendlock2 takes the block and the wake as parameters
  of its acquire and release (`acquireWith`, `releaseWith`), so
  this is done here and lendlock2.lean is not edited.

What is NOT proved here. The renaming is of text. That the renamed
bodies run as lendlock2's do is true for a reason outside any module
yet: a renaming that is one to one on locals and on words is an
isomorphism of the machine, and the turnstile's `self` reads
`current[cpu]`, which is what the acquire's `self` already holds
(`me` is the CPU, and nothing in a call writes a CPU's `current`
word). lendlock2's family proves its theorems of lendlock2's
program, with the bodies as they stand; the tie between that program
and these bodies is owed by the stage that hands the family's
theorems to the contract (Linear PEB-1098, stage one, LEFT).
-/

set_option warningAsError true

namespace Concurrency.LendLock2.Apart
open Model

/-! ## A statement with its locals and words renamed -/

def rnE (f : String → String) : Expr → Expr
  | .var x => .var (f x)
  | .add a b => .add (rnE f a) (rnE f b)
  | .mul a b => .mul (rnE f a) (rnE f b)
  | .mod a b => .mod (rnE f a) (rnE f b)
  | .sub a b => .sub (rnE f a) (rnE f b)
  | e => e

/-- A word's name by `g`, its index's locals by `f`. -/
def rnR (f g : String → String) (r : Ref) : Ref := { name := g r.name, idx := r.idx.map (rnE f) }

def rnC (f : String → String) : Cond → Cond
  | .eq a b => .eq (rnE f a) (rnE f b)
  | .ne a b => .ne (rnE f a) (rnE f b)
  | .lt a b => .lt (rnE f a) (rnE f b)
  | .and a b => .and (rnC f a) (rnC f b)
  | .or a b => .or (rnC f a) (rnC f b)
  | .tt => .tt

/-- The statement with every local renamed by `f` and every word by
`g`. A call's text is kept: it is what the C says, and the C's
locals are each function's own. -/
def rnS (f g : String → String) : Stmt → Stmt
  | .seq a b => .seq (rnS f g a) (rnS f g b)
  | .assign x e => .assign (f x) (rnE f e)
  | .load x r => .load (f x) (rnR f g r)
  | .store r e => .store (rnR f g r) (rnE f e)
  | .fetchAdd x r e => .fetchAdd (f x) (rnR f g r) (rnE f e)
  | .cas x r a b => .cas (f x) (rnR f g r) (rnE f a) (rnE f b)
  | .xchg x r e => .xchg (f x) (rnR f g r) (rnE f e)
  | .choose x b => .choose (f x) (rnE f b)
  | .ite c t e => .ite (rnC f c) (rnS f g t) (rnS f g e)
  | .«while» c b => .«while» (rnC f c) (rnS f g b)
  | .call t b => .call t (rnS f g b)
  | .ghost b => .ghost (rnS f g b)
  | .block b => .block (rnS f g b)
  | s => s

/-! ## The lock's names -/

/-- The locals the real bodies share with the abstract ones: the
lock's argument and the three the abstract acquire assigns. -/
def sharedLocals : List String := ["l", "me", "self", "old"]

/-- The words the bodies share with a client: the owner word, which
they write at the abstract bodies' two instructions, and a CPU's
`current`, which they read. -/
def sharedWords : List String := ["owner", "current"]

/-- A local of the lending bodies, as the lock's own. -/
def ownL (x : String) : String :=
  if sharedLocals.contains x || Concurrency.Adaptive.Spec.privateLocals.contains x then x
  else "ll_" ++ x

/-- A word of the lending bodies, as the lock's own. -/
def ownW (w : String) : String :=
  if sharedWords.contains w || Concurrency.Adaptive.Spec.privateWords.contains w then w
  else "ll_" ++ w

/-- The turnstile's `self`, a local of its own. -/
def selfApart (x : String) : String := if x = "self" then "tself" else x

/-! ## The bodies -/

/-- `turnstile_block(l, b)` with its `self` its own. -/
def block : Stmt := rnS selfApart id Concurrency.LendLock2.block
/-- `more = turnstile_wakeone(l)` with its `self` its own. -/
def wakeone : Stmt := rnS selfApart id Concurrency.LendLock2.wakeone

/-- The lending `adaptive_acquire(l)`, as it enters the contract. -/
def acquire : Stmt := rnS ownL ownW (acquireWith block)
/-- The lending `adaptive_release(l)`, as it enters the contract. -/
def release : Stmt := rnS ownL ownW (releaseWith wakeone)

/-! ## What was renamed, by evaluation -/

/-- The locals a listing assigns. -/
def assigned (P : List Instr) : List String :=
  (P.filterMap fun i =>
    match i with
    | .assign x _ | .load x _ | .choose x _ | .fetchAdd x _ _ | .cas x _ _ _ | .xchg x _ _ => some x
    | _ => none).eraseDups

/-- The words a listing reads or writes. -/
def touched (P : List Instr) : List String :=
  (P.filterMap fun i =>
    match i with
    | .load _ r | .store r _ | .fetchAdd _ r _ | .cas _ r _ _ | .xchg _ r _ => some r.name
    | _ => none).eraseDups

/-- The two bodies' lengths: 229 and 115 instructions, as
lendlock2's. -/
theorem lengths :
    (compile acquire 0).length = 229 ∧ (compile release 0).length = 115 ∧
    (compile Concurrency.LendLock2.acquire 0).length = 229 ∧
    (compile Concurrency.LendLock2.release 0).length = 115 := by decide +kernel

/-- The locals lendlock2's bodies assign beyond the shared and the
present private ones: 28. -/
def addedLocals : List String :=
  ["cs", "kc", "oc", "ts", "i", "e", "q", "bk", "ln", "r", "p", "tq", "tl", "c", "x", "ch", "o",
   "h", "ok", "e0", "l2", "sc", "mc", "ml", "e1", "n", "pv", "wk"]

/-- The words lendlock2's bodies read or write beyond the shared and
the present private ones: 18, of which the class word `cls` and the
thread's `base` are read and not written. -/
def addedWords : List String :=
  ["ep", "cls", "tchain", "on", "inh", "tepri", "back", "base", "lent", "lts", "ts", "sobj",
   "tnext", "tail", "tprev", "head", "tpri", "cnt"]

/-- `addedLocals` is what lendlock2's bodies assign, no more and no
less. -/
theorem addedLocals_eq :
    (assigned (compile Concurrency.LendLock2.acquire 0 ++ compile Concurrency.LendLock2.release 0)).filter
      (fun x => !sharedLocals.contains x && !Concurrency.Adaptive.Spec.privateLocals.contains x) =
    addedLocals := by decide +kernel

/-- `addedWords` is what lendlock2's bodies read or write. -/
theorem addedWords_eq :
    (touched (compile Concurrency.LendLock2.acquire 0 ++ compile Concurrency.LendLock2.release 0)).filter
      (fun w => !sharedWords.contains w && !Concurrency.Adaptive.Spec.privateWords.contains w) =
    addedWords := by decide +kernel

/-- The renamed bodies name nothing a client may: every local they
assign is shared, a present private one, or `ll_` of an added one or
of the turnstile's `self`; every word they read or write likewise. -/
theorem apart_names :
    (assigned (compile acquire 0 ++ compile release 0)).all
      (fun x => sharedLocals.contains x || Concurrency.Adaptive.Spec.privateLocals.contains x ||
        (addedLocals.map ownL).contains x || x == "ll_tself") = true ∧
    (touched (compile acquire 0 ++ compile release 0)).all
      (fun w => sharedWords.contains w || Concurrency.Adaptive.Spec.privateWords.contains w ||
        (addedWords.map ownW).contains w) = true := by decide +kernel

end Concurrency.LendLock2.Apart
