/-!
# model/Lang.lean

The C subset that proved modules are written in, shared by every
module below arch/x86_64/hal/intr.lean's bool-only language.

A program is written as a structured `Stmt`, which the printer turns
into C. For proofs it is `compile`d to a flat list of instructions so
that each CPU's position is a number, and invariants are indexed by
that number. The printer and the compiler consume the same term, so
the C and the proofs never drift.

Shared memory is reached only through four explicit atomic
statements: `load`, `store`, `fetchAdd`, `cas`. Everything else acts
on a CPU's locals. That is the whole of the atomicity story: one
statement, one atomic action on shared memory.

Values are natural numbers printed as uint64_t. Where a proof relies
on no wrap-around, the module says so.
-/

namespace Model

inductive Expr where
  | lit (n : Nat)
  | var (x : String)
  | add (a b : Expr)
  deriving Repr, DecidableEq

inductive Cond where
  | tt
  | eq (a b : Expr)
  | ne (a b : Expr)
  | lt (a b : Expr)
  deriving Repr, DecidableEq

inductive Stmt where
  | skip
  | seq (a b : Stmt)
  /-- `x = e;` on a local. -/
  | assign (x : String) (e : Expr)
  /-- `x = atomic_load(g);` -/
  | load (x g : String)
  /-- `atomic_store(g, e);` -/
  | store (g : String) (e : Expr)
  /-- `x = atomic_fetch_add(g, e);` -- `x` may be `"_"` to discard. -/
  | fetchAdd (x g : String) (e : Expr)
  /-- `x = atomic_cas(g, expect, new);` -- x gets the old value. -/
  | cas (x g : String) (expect new : Expr)
  | ite (c : Cond) (t e : Stmt)
  | «while» (c : Cond) (body : Stmt)
  /-- A named point in the program; prints as a comment. -/
  | label (name : String)
  /-- A call to an opaque primitive with no effect on modelled state. -/
  | prim (name : String)
  deriving Repr

/-! ## Flat form -/

inductive Instr where
  | assign (x : String) (e : Expr)
  | load (x g : String)
  | store (g : String) (e : Expr)
  | fetchAdd (x g : String) (e : Expr)
  | cas (x g : String) (expect new : Expr)
  /-- Fall through when `c` holds; otherwise jump to `ifFalse`. -/
  | br (c : Cond) (ifFalse : Nat)
  | jmp (target : Nat)
  | label (name : String)
  | prim (name : String)
  deriving Repr, DecidableEq

/-- Flatten `s` to instructions starting at address `base`. -/
def compile : Stmt → Nat → List Instr
  | .skip, _ => []
  | .seq a b, base =>
      let ca := compile a base
      ca ++ compile b (base + ca.length)
  | .assign x e, _ => [.assign x e]
  | .load x g, _ => [.load x g]
  | .store g e, _ => [.store g e]
  | .fetchAdd x g e, _ => [.fetchAdd x g e]
  | .cas x g a b, _ => [.cas x g a b]
  | .ite c t e, base =>
      let ct := compile t (base + 1)
      let elseAt := base + 1 + ct.length + 1
      let ce := compile e elseAt
      [.br c elseAt] ++ ct ++ [.jmp (elseAt + ce.length)] ++ ce
  | .«while» c body, base =>
      let cb := compile body (base + 1)
      [.br c (base + 1 + cb.length + 1)] ++ cb ++ [.jmp base]
  | .label n, _ => [.label n]
  | .prim n, _ => [.prim n]

/-! ## Printing

A module supplies a `Ctx`: how each global and each primitive is
spelled in C. Locals are collected from the statement and declared at
the top of the function. -/

structure Ctx where
  /-- C lvalue for a global, e.g. `"next" ↦ "l->next"`. -/
  global : String → String
  /-- C call for a primitive, e.g. `"pause" ↦ "pause()"`. -/
  prim : String → String
  /-- Memory orders for the atomics. -/
  loadOrder     : String := "__ATOMIC_ACQUIRE"
  storeOrder    : String := "__ATOMIC_RELEASE"
  fetchAddOrder : String := "__ATOMIC_ACQ_REL"
  casOrder      : String := "__ATOMIC_ACQ_REL"

def Expr.toC : Expr → String
  | .lit n   => toString n
  | .var x   => x
  | .add a b => s!"{a.toC} + {b.toC}"

def Cond.toC : Cond → String
  | .tt     => "1"
  | .eq a b => s!"{a.toC} == {b.toC}"
  | .ne a b => s!"{a.toC} != {b.toC}"
  | .lt a b => s!"{a.toC} < {b.toC}"

def Stmt.toC (cx : Ctx) (ind : String) : Stmt → List String
  | .skip => []
  | .seq a b => a.toC cx ind ++ b.toC cx ind
  | .assign x e => [ind ++ s!"{x} = {e.toC};"]
  | .load x g =>
      [ind ++ s!"{x} = __atomic_load_n(&{cx.global g}, {cx.loadOrder});"]
  | .store g e =>
      [ind ++ s!"__atomic_store_n(&{cx.global g}, {e.toC}, {cx.storeOrder});"]
  | .fetchAdd x g e =>
      let lhs := if x = "_" then "(void)" else s!"{x} = "
      [ind ++ s!"{lhs}__atomic_fetch_add(&{cx.global g}, {e.toC}, {cx.fetchAddOrder});"]
  | .cas x g a b =>
      [ind ++ s!"{x} = {a.toC};",
       ind ++ s!"(void)__atomic_compare_exchange_n(&{cx.global g}, &{x}, {b.toC}, 0, {cx.casOrder}, {cx.loadOrder});"]
  | .ite c t .skip =>
      [ind ++ s!"if ({c.toC}) \{"] ++ t.toC cx (ind ++ "    ") ++ [ind ++ "}"]
  | .ite c t e =>
      [ind ++ s!"if ({c.toC}) \{"] ++ t.toC cx (ind ++ "    ")
        ++ [ind ++ "} else {"] ++ e.toC cx (ind ++ "    ") ++ [ind ++ "}"]
  | .«while» c body =>
      [ind ++ s!"while ({c.toC}) \{"] ++ body.toC cx (ind ++ "    ") ++ [ind ++ "}"]
  | .label n => [ind ++ s!"/* {n} */"]
  | .prim n => [ind ++ s!"{cx.prim n};"]

/-- Locals written by a statement, in first-write order, without
duplicates and without the discard name. -/
def Stmt.locals : Stmt → List String
  | .skip | .store .. | .label _ | .prim _ => []
  | .seq a b => (a.locals ++ b.locals).eraseDups
  | .assign x _ | .load x _ | .fetchAdd x _ _ | .cas x _ _ _ => if x = "_" then [] else [x]
  | .ite _ t e => (t.locals ++ e.locals).eraseDups
  | .«while» _ b => b.locals

/-- A C function over the shared state named by `Ctx`. -/
structure Fn where
  name   : String
  /-- Parameter list text, e.g. `"struct corelock *l"`. -/
  params : String
  body   : Stmt

def Fn.signature (f : Fn) : String := s!"void {f.name}({f.params})"

def Fn.toC (cx : Ctx) (f : Fn) : String :=
  let decls := f.body.locals.map (s!"    uint64_t {·};")
  "\n".intercalate ([f.signature, "{"] ++ decls ++ f.body.toC cx "    " ++ ["}"])

def emit (cx : Ctx) (header : String) (fs : List Fn) : String :=
  header ++ "\n"
    ++ "\n".intercalate (fs.map (s!"{·.signature};")) ++ "\n\n"
    ++ "\n\n".intercalate (fs.map (Fn.toC cx)) ++ "\n"

end Model
