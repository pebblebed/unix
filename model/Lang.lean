-- Copyright 2026 Pebblebed Management Company, LLC.
/-!
# model/Lang.lean

The C subset that proved modules are written in, shared by every
module below arch/x86_64/hal/intr.lean's bool-only language.

A program is written as a structured `Stmt`, which the printer turns
into C. For proofs it is `compile`d to a flat list of instructions so
that each CPU's position is a number, and invariants are indexed by
that number. The printer and the compiler consume the same term, so
the C and the proofs never drift.

Shared memory is reached only through five explicit atomic
statements: `load`, `store`, `fetchAdd`, `cas`, `xchg`. Everything else acts
on a CPU's locals. That is the whole of the atomicity story: one
statement, one atomic action on shared memory.

Values are natural numbers printed as uint64_t. Where a proof relies
on no wrap-around, the module says so.

Shared memory is addressed by a `Ref`: a name, and optionally an index
expression. A name without an index is a scalar; with one, an element
of an array. `choose` draws a value from the environment and exists
for test programs only; it has no C.
-/

namespace Model

inductive Expr where
  | lit (n : Nat)
  | var (x : String)
  | add (a b : Expr)
  /-- `a * b`; for array index arithmetic. Printed without parentheses,
  so write it only with atomic operands. -/
  | mul (a b : Expr)
  /-- This CPU's index. -/
  | cpu
  /-- A named constant: `n` in the C, `v` in the model, for a C reader
  who should see SCHED_YIELD or SLICE_TICKS rather than a number. The
  proofs see only `v`. -/
  | sym (n : String) (v : Nat)
  /-- `a % b`; printed with both operands parenthesised. -/
  | mod (a b : Expr)
  /-- `a - b`. Natural-number subtraction in the model, wrapping in the
  C; a module that subtracts says why `b ≤ a` where it does. -/
  | sub (a b : Expr)
  deriving Repr, DecidableEq

/-- A shared location: scalar `name`, or `name[idx]`. -/
structure Ref where
  name : String
  idx  : Option Expr := none
  deriving Repr, DecidableEq

def Ref.scalar (n : String) : Ref := { name := n }
def Ref.at (n : String) (i : Expr) : Ref := { name := n, idx := some i }
instance : Coe String Ref := ⟨Ref.scalar⟩

inductive Cond where
  | tt
  | eq (a b : Expr)
  | ne (a b : Expr)
  | lt (a b : Expr)
  /-- `a && b` and `a || b`; the C operators, with an `or` under an
  `and` parenthesised. Both operands are always evaluated in the
  model, which is harmless because conditions read only locals. -/
  | and (a b : Cond)
  | or (a b : Cond)
  deriving Repr, DecidableEq

inductive Stmt where
  | skip
  | seq (a b : Stmt)
  /-- `x = e;` on a local. -/
  | assign (x : String) (e : Expr)
  /-- `x = atomic_load(r);` -/
  | load (x : String) (r : Ref)
  /-- `atomic_store(r, e);` -/
  | store (r : Ref) (e : Expr)
  /-- `x = atomic_fetch_add(r, e);` -- `x` may be `"_"` to discard. -/
  | fetchAdd (x : String) (r : Ref) (e : Expr)
  /-- `x = atomic_cas(r, expect, new);` -- x gets the old value. -/
  | cas (x : String) (r : Ref) (expect new : Expr)
  /-- `x = atomic_exchange(r, e);` -- x gets the old value; `x` may be
  `"_"` to discard. -/
  | xchg (x : String) (r : Ref) (e : Expr)
  /-- `x` := a value below `bound`, chosen by the environment. Test
  programs only; not C. -/
  | choose (x : String) (bound : Expr)
  | ite (c : Cond) (t e : Stmt)
  | «while» (c : Cond) (body : Stmt)
  /-- A named point in the program; prints as a comment. -/
  | label (name : String)
  /-- A call to an opaque primitive with no effect on modelled state. -/
  | prim (name : String)
  /-- `__atomic_thread_fence(__ATOMIC_SEQ_CST)`: orders this CPU's
  earlier stores before its later loads. A no-op in the SC semantics;
  drains the store buffer in model/TSO.lean. Required wherever a
  protocol's argument needs store-then-load order across locations. -/
  | fence
  /-- `ctx_switch(save, load)`: store this CPU's continuation (the next
  pc and the locals) as thread `save`'s context, and continue as
  thread `load`'s. The locals are the thread's registers and stack;
  they travel with it. -/
  | switch (save load : Expr)
  /-- Prepare thread `t`'s context to begin at program position `pc`
  with a copy of this CPU's current locals (the arguments). What
  `ctx_stack_init` does for the stack. -/
  | ctxinit (t : Expr) (pc : Nat)
  /-- A call to a modelled function: `text` is the C call as written
  (`"corelock_acquire(&rq_lock[cpu_id()])"`); `body` is the callee's
  statement, which the proofs see inlined. The module that writes a
  call is responsible for `text` naming a function whose body is the
  printer's output of `body`, and for the callee's locals not clashing
  with the caller's, since the model has one namespace per CPU. -/
  | call (text : String) (body : Stmt)
  /-- A proof-only statement: compiled, so the proofs see it, and
  never printed. For the ghost locals a model keeps to name a thread
  or a context (scheduler/loop.lean's `self` and `fresh`), which have
  no C. A ghost statement must not write a local the C reads. -/
  | ghost (body : Stmt)
  /-- A function body: a `ret` inside it jumps to its end. Every `Fn`
  body that uses `ret` is a `block`, so that the test program, which
  inlines bodies, returns to the right place. -/
  | block (body : Stmt)
  /-- Early return from the innermost `block`; prints as `return`
  with the function's value (`Fn.retVal` or `Fn.returns`). -/
  | ret
  deriving Repr

/-! ## Flat form -/

/-- Lean source for a term, so a module can `#eval` the literal for
its `prog_eq` instead of writing eighty constructors by hand. -/
def Expr.toLean : Expr → String
  | .lit n   => s!"(.lit {n})"
  | .var x   => s!"(.var {repr x})"
  | .add a b => s!"(.add {a.toLean} {b.toLean})"
  | .mul a b => s!"(.mul {a.toLean} {b.toLean})"
  | .cpu     => ".cpu"
  | .sym n v => s!"(.sym {repr n} {v})"
  | .mod a b => s!"(.mod {a.toLean} {b.toLean})"
  | .sub a b => s!"(.sub {a.toLean} {b.toLean})"

def Ref.toLean (r : Ref) : String :=
  match r.idx with
  | none   => s!"(Ref.scalar {repr r.name})"
  | some i => s!"(Ref.at {repr r.name} {i.toLean})"

def Cond.toLean : Cond → String
  | .tt     => ".tt"
  | .eq a b => s!"(.eq {a.toLean} {b.toLean})"
  | .ne a b => s!"(.ne {a.toLean} {b.toLean})"
  | .lt a b => s!"(.lt {a.toLean} {b.toLean})"
  | .and a b => s!"(.and {a.toLean} {b.toLean})"
  | .or a b => s!"(.or {a.toLean} {b.toLean})"


inductive Instr where
  | assign (x : String) (e : Expr)
  | load (x : String) (r : Ref)
  | store (r : Ref) (e : Expr)
  | fetchAdd (x : String) (r : Ref) (e : Expr)
  | cas (x : String) (r : Ref) (expect new : Expr)
  | xchg (x : String) (r : Ref) (e : Expr)
  | choose (x : String) (bound : Expr)
  /-- Fall through when `c` holds; otherwise jump to `ifFalse`. -/
  | br (c : Cond) (ifFalse : Nat)
  | jmp (target : Nat)
  | label (name : String)
  | prim (name : String)
  /-- `__atomic_thread_fence(__ATOMIC_SEQ_CST)`: orders this CPU's
  earlier stores before its later loads. A no-op in the SC semantics;
  drains the store buffer in model/TSO.lean. Required wherever a
  protocol's argument needs store-then-load order across locations. -/
  | fence
  | switch (save load : Expr)
  | ctxinit (t : Expr) (pc : Nat)
  deriving Repr, DecidableEq

def Instr.toLean : Instr → String
  | .assign x e     => s!".assign {repr x} {e.toLean}"
  | .load x r       => s!".load {repr x} {r.toLean}"
  | .store r e      => s!".store {r.toLean} {e.toLean}"
  | .fetchAdd x r e => s!".fetchAdd {repr x} {r.toLean} {e.toLean}"
  | .cas x r a b    => s!".cas {repr x} {r.toLean} {a.toLean} {b.toLean}"
  | .xchg x r e     => s!".xchg {repr x} {r.toLean} {e.toLean}"
  | .choose x b     => s!".choose {repr x} {b.toLean}"
  | .br c t         => s!".br {c.toLean} {t}"
  | .jmp t          => s!".jmp {t}"
  | .label n        => s!".label {repr n}"
  | .prim n         => s!".prim {repr n}"
  | .fence          => ".fence"
  | .switch a b     => s!".switch {a.toLean} {b.toLean}"
  | .ctxinit t pc   => s!".ctxinit {t.toLean} {pc}"

/-- The text of `theorem prog_eq : prog = [ ... ] := by decide`, one
instruction per line with its pc. -/
def progEqSource (prog : List Instr) : String :=
  let n := prog.length
  let lines := (List.range n).map fun i =>
    let ins := (prog[i]?.map Instr.toLean).getD "?"
    if i + 1 < n then s!"      {ins},   -- {i}" else s!"      {ins}   -- {i}"
  "theorem prog_eq : prog =\n    [\n" ++ "\n".intercalate lines ++ "\n    ] := by\n  decide"

/-- The number of instructions a statement compiles to. -/
def Stmt.size : Stmt → Nat
  | .skip => 0
  | .seq a b => a.size + b.size
  | .ite _ t e => 1 + t.size + 1 + e.size
  | .«while» _ b => 1 + b.size + 1
  | .call _ b | .ghost b | .block b => b.size
  | _ => 1

/-- Flatten `s` to instructions starting at address `base`; `r` is
where a `ret` jumps, the end of the innermost `block`. -/
def compileAt : Stmt → Nat → Nat → List Instr
  | .skip, _, _ => []
  | .seq a b, base, r =>
      let ca := compileAt a base r
      ca ++ compileAt b (base + ca.length) r
  | .assign x e, _, _ => [.assign x e]
  | .load x g, _, _ => [.load x g]
  | .store g e, _, _ => [.store g e]
  | .fetchAdd x g e, _, _ => [.fetchAdd x g e]
  | .cas x g a b, _, _ => [.cas x g a b]
  | .xchg x g e, _, _ => [.xchg x g e]
  | .choose x b, _, _ => [.choose x b]
  | .ite c t e, base, r =>
      let ct := compileAt t (base + 1) r
      let elseAt := base + 1 + ct.length + 1
      let ce := compileAt e elseAt r
      [.br c elseAt] ++ ct ++ [.jmp (elseAt + ce.length)] ++ ce
  | .«while» c body, base, r =>
      let cb := compileAt body (base + 1) r
      [.br c (base + 1 + cb.length + 1)] ++ cb ++ [.jmp base]
  | .label n, _, _ => [.label n]
  | .prim n, _, _ => [.prim n]
  | .fence, _, _ => [.fence]
  | .switch a b, _, _ => [.switch a b]
  | .ctxinit t pc, _, _ => [.ctxinit t pc]
  | .call _ body, base, r => compileAt body base r
  | .ghost body, base, r => compileAt body base r
  | .block body, base, _ => compileAt body base (base + body.size)
  | .ret, _, r => [.jmp r]

/-- Flatten `s` to instructions starting at address `base`. A `ret`
outside any `block` jumps to `base`. -/
def compile (s : Stmt) (base : Nat) : List Instr := compileAt s base base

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
  else if src = "struct thread *" ∧ dst = "uint64_t" then s!"thread_index({s})"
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
  | some i => cx.indexed (cx.global r.name) (i.toCAs cx (cx.indexType r.name))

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
  | .or a b => s!"{a.toC cx} || {b.toC cx}"

/-- `ret` is the text of the function's return statement. -/
def Stmt.toC (cx : Ctx) (ind : String) (ret : String) : Stmt → List String
  | .skip => []
  | .seq a b => a.toC cx ind ret ++ b.toC cx ind ret
  | .assign x e => [ind ++ s!"{x} = {e.toCAs cx (cx.localType x)};"]
  | .load x r =>
      [ind ++ s!"{x} = {cx.convert (cx.wordType r.name) (cx.localType x) s!"__atomic_load_n(&{r.toC cx}, {cx.loadOrder})"};"]
  | .store r e =>
      [ind ++ s!"__atomic_store_n(&{r.toC cx}, {e.toCAs cx (cx.wordType r.name)}, {cx.storeOrder});"]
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
    | some c, _ => s!"return {c.toC cx};"
    | none, some e => s!"return {e.toCAs cx f.retType};"
    | none, none => "return;"
  let tail := if f.body.endsWithRet || (f.returns.isNone && f.retVal.isNone) then []
              else [s!"    {retStmt}"]
  "\n".intercalate ([f.signature, "{"] ++ decls ++ f.body.toC cx "    " retStmt ++ tail ++ ["}"])

def emit (cx : Ctx) (header : String) (fs : List Fn) : String :=
  header ++ "\n"
    ++ "\n".intercalate (fs.map (s!"{·.signature};")) ++ "\n\n"
    ++ "\n\n".intercalate (fs.map (Fn.toC cx)) ++ "\n"

end Model
