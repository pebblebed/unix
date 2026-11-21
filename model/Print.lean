-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang

/-!
# model/Print.lean

The printer: how a `Stmt` of model/Lang.lean is spelled as C. Imported
by the `*_gen.lean` entry points only, never by a proof module, so an
edit here rebuilds the generators and nothing that is proved
(HACKING.md, "Build times"). A module supplies a `Ctx` (how each
global and each primitive is spelled) and a list of `Fn`; `emit`
prints the file. The printer and `compile` consume the same `Stmt`,
so the C and the proofs never drift.
-/

namespace Model

/-! ## Printing

A module supplies a `Ctx`: how each global and each primitive is
spelled in C. Locals are collected from the statement and declared at
the top of the function. -/

structure Ctx where
  /-- C lvalue for a global, e.g. `"next" ↦ "l->next"`; an indexed
  reference appends `[idx]`. -/
  global : String → String
  /-- C call for a primitive, e.g. `"pause" ↦ "pause()"`. -/
  prim : String → String
  /-- C expression for this CPU's index, and for its control block
  (a value is a `Nat` in the model; the printer spells it as the
  pointer wherever a block is expected). -/
  cpu : String := "cpu_id()"
  cpuPtr : String := "this_ccb()"
  /-- C lvalue for an indexed reference, given the name and the index
  text. The default is a flat array; a module maps a per-CPU field to
  `ccb[i].field` or a per-thread field to `i->field` here (a thread
  is a `struct thread *` in the C and an id in the model; the printer
  spells the id as the pointer, see `localType`). Layout is the C
  header's business (static asserts there); the proofs see only name
  and index. -/
  indexed : String → String → String := fun name i => s!"{name}[{i}]"
  /-- C lvalue for an indexed reference from the index expression
  itself, when the text of the index is not enough: a word per object
  and slot, indexed in the model by `object * STRIDE + slot`, is the
  object's field in C (`S->op.frame[i]`). `none` falls back to
  `indexed`. The module that uses it says, where it defines the
  words, that the stride exceeds every slot. -/
  indexedE : String → Expr → Option String := fun _ _ => none
  /-- The C type of a local by name. Every value is a `Nat` in the
  model; a local that holds a thread id is declared `struct thread *`
  in the C, so the compiler tells threads from counts and the thread
  table is the allocator's business alone (threads/thread.h). -/
  localType : String → String := fun _ => "uint64_t"
  /-- The C type of the value an array's words hold, by name. -/
  wordType : String → String := fun _ => "uint64_t"
  /-- The C type an array is indexed by, by name: a per-thread word by
  `struct thread *`, a per-CPU word by `struct ccb *`. -/
  indexType : String → String := fun _ => "uint64_t"
  /-- C for a context switch from thread `a` to thread `b`, and for
  preparing thread `t`'s context at program position `pc`. The
  defaults name the scheduler's primitives; a module whose contexts
  are elsewhere overrides them. -/
  switchC  : String → String → String := fun a b => s!"ctx_switch(&{a}->rsp, {b}->rsp);"
  ctxinitC : String → Nat → String := fun t pc => s!"#error \"ctxinit {t} at {pc}: the module must say how a context is prepared\""
  /-- Memory orders for the atomics. -/
  loadOrder     : String := "__ATOMIC_ACQUIRE"
  storeOrder    : String := "__ATOMIC_RELEASE"
  /-- A word every access to which is inside one lock's section: its
  loads and stores print as plain C assignments. The model does not
  distinguish (a store is a store under the SC semantics); the C says
  only what the proof uses, which is the lock. The module's
  INVARIANTS.md names the lock, and the SC-to-TSO bridge for such
  words is the data-race-freedom theorem (PLAN.md, "Memory model"). -/
  plain : String → Bool := fun _ => false
  /-- A word's own memory order, overriding `loadOrder` and
  `storeOrder`: `__ATOMIC_RELAXED` for a word whose concurrent reader
  is not a thread but hardware (a page-table entry read by the walker),
  which needs the access indivisible and nothing more. -/
  wordLoadOrder  : String → Option String := fun _ => none
  wordStoreOrder : String → Option String := fun _ => none
  fetchAddOrder : String := "__ATOMIC_ACQ_REL"
  casOrder      : String := "__ATOMIC_ACQ_REL"
  xchgOrder     : String := "__ATOMIC_ACQ_REL"

/-- The same context with every atomic at `__ATOMIC_SEQ_CST`: the
policy knob for an architecture on which a module's protocol has not
been argued sound under the weaker orders. See model/Sem.lean,
"Memory model", and the arch INVARIANTS files. -/
def Ctx.seqCst (cx : Ctx) : Ctx :=
  { cx with loadOrder := "__ATOMIC_SEQ_CST", storeOrder := "__ATOMIC_SEQ_CST",
            fetchAddOrder := "__ATOMIC_SEQ_CST", casOrder := "__ATOMIC_SEQ_CST",
            xchgOrder := "__ATOMIC_SEQ_CST" }

/-- The C text of a value of type `src` where type `dst` is expected:
an index becomes the block or thread it names, and back. -/
def Ctx.convert (_ : Ctx) (src dst : String) (s : String) : String :=
  if src = dst then s
  else if src = "struct ccb *" ∧ dst = "uint64_t" then s!"ccb_index({s})"
  else if src = "uint64_t" ∧ dst = "struct ccb *" then s!"ccb_at({s})"
  else if src = "struct thread *" ∧ dst = "uint64_t" then s!"thread_tid({s})"
  else s

/-- An expression where a value of C type `ty` is expected. Arithmetic
is over indices; a local or `cpu` of another type is converted. -/
def Expr.toCAs (cx : Ctx) (ty : String) : Expr → String
  | .lit n   => toString n
  | .var x   => cx.convert (cx.localType x) ty x
  | .add a b => cx.convert "uint64_t" ty s!"{a.toCAs cx "uint64_t"} + {b.toCAs cx "uint64_t"}"
  | .mul a b => cx.convert "uint64_t" ty s!"{a.toCAs cx "uint64_t"} * {b.toCAs cx "uint64_t"}"
  | .cpu     => if ty = "struct ccb *" then cx.cpuPtr else cx.convert "uint64_t" ty cx.cpu
  | .sym n _ => n
  | .mod a b => cx.convert "uint64_t" ty s!"({a.toCAs cx "uint64_t"}) % ({b.toCAs cx "uint64_t"})"
  | .sub a b => cx.convert "uint64_t" ty s!"{a.toCAs cx "uint64_t"} - {b.toCAs cx "uint64_t"}"

def Expr.toC (cx : Ctx) (e : Expr) : String := e.toCAs cx "uint64_t"

def Ref.toC (cx : Ctx) (r : Ref) : String :=
  match r.idx with
  | none   => cx.global r.name
  | some i =>
    match cx.indexedE r.name i with
    | some s => s
    | none => cx.indexed (cx.global r.name) (i.toCAs cx (cx.indexType r.name))

/-- The type two compared values are printed at: a pointer if either
is a local of pointer type, else an index. -/
def Ctx.cmpType (cx : Ctx) (a b : Expr) : String :=
  let ptr : Expr → Option String
    | .var x => if cx.localType x = "uint64_t" then none else some (cx.localType x)
    | _ => none
  (ptr a).getD ((ptr b).getD "uint64_t")

def Cond.toC (cx : Ctx) : Cond → String
  | .tt     => "1"
  | .eq a b => let ty := cx.cmpType a b; s!"{a.toCAs cx ty} == {b.toCAs cx ty}"
  | .ne a b => let ty := cx.cmpType a b; s!"{a.toCAs cx ty} != {b.toCAs cx ty}"
  | .lt a b => s!"{a.toC cx} < {b.toC cx}"
  | .and a b =>
      let sa := a.toC cx
      let sb := b.toC cx
      let pa := match a with | .or .. => s!"({sa})" | _ => sa
      let pb := match b with | .or .. => s!"({sb})" | _ => sb
      s!"{pa} && {pb}"
  | .or a b =>
      let sa := a.toC cx
      let sb := b.toC cx
      let pa := match a with | .and .. => s!"({sa})" | _ => sa
      let pb := match b with | .and .. => s!"({sb})" | _ => sb
      s!"{pa} || {pb}"

/-- `ret` is the text of the function's return statement. -/
def Stmt.toC (cx : Ctx) (ind : String) (ret : String) : Stmt → List String
  | .skip => []
  | .seq a b => a.toC cx ind ret ++ b.toC cx ind ret
  | .assign x e => [ind ++ s!"{x} = {e.toCAs cx (cx.localType x)};"]
  | .load x r =>
      if cx.plain r.name then
        [ind ++ s!"{x} = {cx.convert (cx.wordType r.name) (cx.localType x) (r.toC cx)};"]
      else
        [ind ++ s!"{x} = {cx.convert (cx.wordType r.name) (cx.localType x) s!"__atomic_load_n(&{r.toC cx}, {(cx.wordLoadOrder r.name).getD cx.loadOrder})"};"]
  | .store r e =>
      if cx.plain r.name then
        [ind ++ s!"{r.toC cx} = {e.toCAs cx (cx.wordType r.name)};"]
      else
        [ind ++ s!"__atomic_store_n(&{r.toC cx}, {e.toCAs cx (cx.wordType r.name)}, {(cx.wordStoreOrder r.name).getD cx.storeOrder});"]
  | .fetchAdd x r e =>
      let lhs := if x = "_" then "(void)" else s!"{x} = "
      [ind ++ s!"{lhs}__atomic_fetch_add(&{r.toC cx}, {e.toCAs cx (cx.wordType r.name)}, {cx.fetchAddOrder});"]
  | .cas x r a b =>
      [ind ++ s!"{x} = {a.toCAs cx (cx.localType x)};",
       ind ++ s!"(void)__atomic_compare_exchange_n(&{r.toC cx}, &{x}, {b.toCAs cx (cx.wordType r.name)}, 0, {cx.casOrder}, {cx.loadOrder});"]
  | .xchg x r e =>
      let lhs := if x = "_" then "(void)" else s!"{x} = "
      [ind ++ s!"{lhs}{cx.convert (cx.wordType r.name) (if x = "_" then cx.wordType r.name else cx.localType x) s!"__atomic_exchange_n(&{r.toC cx}, {e.toCAs cx (cx.wordType r.name)}, {cx.xchgOrder})"};"]
  | .choose x _ => [ind ++ s!"#error \"choose {x}: test programs only, not C\""]
  | .ite c t .skip =>
      [ind ++ s!"if ({c.toC cx}) \{"] ++ t.toC cx (ind ++ "    ") ret ++ [ind ++ "}"]
  | .ite c t e =>
      [ind ++ s!"if ({c.toC cx}) \{"] ++ t.toC cx (ind ++ "    ") ret
        ++ [ind ++ "} else {"] ++ e.toC cx (ind ++ "    ") ret ++ [ind ++ "}"]
  | .«while» c body =>
      [ind ++ s!"while ({c.toC cx}) \{"] ++ body.toC cx (ind ++ "    ") ret ++ [ind ++ "}"]
  | .label n => [ind ++ s!"/* {n} */"]
  | .prim n => [ind ++ s!"{cx.prim n};"]
  | .fence => [ind ++ "__atomic_thread_fence(__ATOMIC_SEQ_CST);"]
  | .switch a b => [ind ++ cx.switchC (a.toCAs cx "struct thread *") (b.toCAs cx "struct thread *")]
  | .ctxinit t pc => [ind ++ cx.ctxinitC (t.toCAs cx "struct thread *") pc]
  | .call text _ => [ind ++ s!"{text};"]
  | .ghost _ => []
  | .block body => body.toC cx ind ret
  | .ret => [ind ++ ret]

/-- Locals written by a statement, in first-write order, without
duplicates and without the discard name. -/
def Stmt.locals : Stmt → List String
  | .skip | .store .. | .label _ | .prim _ | .fence | .switch .. | .ctxinit .. => []
  -- the callee's locals are the callee's; a result variable is the
  -- caller's and must be assigned by the caller's text, see `Fn`.
  | .call .. => []
  -- a ghost statement's locals have no C either
  | .ghost _ | .ret => []
  | .block b => b.locals
  | .seq a b => (a.locals ++ b.locals).eraseDups
  | .assign x _ | .load x _ | .fetchAdd x _ _ | .cas x _ _ _ | .xchg x _ _ | .choose x _ =>
      if x = "_" then [] else [x]
  | .ite _ t e => (t.locals ++ e.locals).eraseDups
  | .«while» _ b => b.locals

/-- A C function over the shared state named by `Ctx`. -/
structure Fn where
  name   : String
  /-- Parameter list text, e.g. `"struct corelock *l"`. -/
  params : String
  /-- Names among the parameters, so they are not redeclared as locals. -/
  paramNames : List String := []
  body   : Stmt
  /-- Return type and expression, if the function returns one. The
  expression is printed after the body; the proofs inline bodies and
  never see it. `returns` is a bool-valued condition, `retVal` a
  value; at most one is set. -/
  retType : String := "void"
  returns : Option Cond := none
  retVal  : Option Expr := none
  /-- Locals the caller supplies in a `call` text (`t = f()` assigns
  the callee's result local `t`); declared, not collected. -/
  extraLocals : List String := []
  /-- Locals that exist for the proof's sake and are never read by the
  C; declared with the unused attribute so `-Werror` accepts them. -/
  ghost : List String := []
  /-- Text printed before each return: a result passed back through a
  pointer parameter (`*endp = end; `), which the model has as a local
  the caller's call text names. -/
  retPre : String := ""

def Fn.signature (f : Fn) : String := s!"{f.retType} {f.name}({f.params})"

/-- Whether a statement's last action is a `ret`, so the printer does
not add a second return after it. -/
def Stmt.endsWithRet : Stmt → Bool
  | .ret => true
  | .seq _ b | .block b => b.endsWithRet
  | .ite _ t e => t.endsWithRet && e.endsWithRet
  | _ => false

def Fn.toC (cx : Ctx) (f : Fn) : String :=
  let locals := (f.extraLocals ++ f.body.locals).eraseDups.filter (fun x => !f.paramNames.contains x)
  let decls := locals.map fun x =>
    let ty := cx.localType x
    let decl := if ty.endsWith "*" then s!"{ty}{x}" else s!"{ty} {x}"
    if f.ghost.contains x then s!"    {decl} __attribute__((unused));" else s!"    {decl};"
  let retStmt := match f.returns, f.retVal with
    | some c, _ => s!"{f.retPre}return {c.toC cx};"
    | none, some e => s!"{f.retPre}return {e.toCAs cx f.retType};"
    | none, none => s!"{f.retPre}return;"
  let tail := if f.body.endsWithRet || (f.returns.isNone && f.retVal.isNone) then []
              else [s!"    {retStmt}"]
  "\n".intercalate ([f.signature, "{"] ++ decls ++ f.body.toC cx "    " retStmt ++ tail ++ ["}"])

def emit (cx : Ctx) (header : String) (fs : List Fn) : String :=
  header ++ "\n"
    ++ "\n".intercalate (fs.map (s!"{·.signature};")) ++ "\n\n"
    ++ "\n\n".intercalate (fs.map (Fn.toC cx)) ++ "\n"


end Model
