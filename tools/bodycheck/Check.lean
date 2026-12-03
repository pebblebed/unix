-- Copyright 2026 Pebblebed Management Company, LLC.
/-
tools/bodycheck/Check.lean: not a module of the build.
tools/bodycheck.py pastes this text after the imports of a copy of
one generator, with `Model.emit` replaced by
`BodyCheck.emitCheck bodycheck_progs%`, and runs the copy's `main`.
For every function the generator prints it says where the function's
body stands in a program the generator imports: a closed constant of
type `List Instr` (a module's `prog`, or its literal) outside
model/, or an instance of a program with one parameter (see
`bodycheck_progs%`), in which the body's instructions are a
contiguous stretch at some pc, as `compileAt` lays a called body
down.

A called body is compiled in place, so "the program calls this
body" is "the body's code, moved to some pc, is in the program".
The code is compiled once at pc 0 and moved: a branch's and a
jump's target move with it; a `ret` outside any `block` jumps
wherever the caller's block ends, one target for the whole body,
which the program fixes; a context's entry pc (`ctxinit`) is the
author's number and does not move.
-/
namespace BodyCheck
open Model

/-- No pc: the target of a `ret` outside any `block`. -/
def HOLE : Nat := 1000000007

/-- `want`, compiled at 0, is `got` at `base`; `r` the return target
found so far. -/
def same (base : Nat) (r : Option Nat) (want got : Instr) : Option (Option Nat) :=
  match want, got with
  | .jmp t, .jmp u =>
    if t = HOLE then
      match r with
      | none => some (some u)
      | some x => if x = u then some r else none
    else if t + base = u then some r else none
  | .br c t, .br d u => if c = d ∧ t + base = u then some r else none
  | a, b => if a = b then some r else none

def sameFrom (base : Nat) : Option Nat → List Instr → List Instr → Bool
  | _, [], _ => true
  | _, _ :: _, [] => false
  | r, w :: ws, g :: gs =>
    match same base r w g with
    | some r' => sameFrom base r' ws gs
    | none => false

/-- The first pc of `prog` at which `code` stands. -/
def findIn (code : List Instr) (prog : List Instr) : Option Nat :=
  let rec go (base : Nat) (rest : List Instr) (fuel : Nat) : Option Nat :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      if sameFrom base none code rest then some base
      else match rest with
        | [] => none
        | _ :: tl => go (base + 1) tl fuel
  go 0 prog (prog.length + 1)

def q (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    if c = '"' then "\\\"" else if c = '\\' then "\\\\"
    else if c = '\n' then "\\n" else c.toString) ++ "\""

/-- One function: its name, its body's size in instructions, and the
first program and pc that hold it. -/
def fn (progs : List (String × List Instr)) (f : Fn) : String :=
  let code := compileAt f.body 0 HOLE
  let hit := progs.findSome? fun (n, p) => (findIn code p).map fun b => (n, b)
  let at_ := match hit with
    | some (n, b) => s!"[{q n},{b}]"
    | none => "null"
  "{" ++ s!"\"name\":{q f.name},\"size\":{code.length},\"at\":{at_}" ++ "}"

/-- `Model.emit`'s signature after the programs: the check puts it
where the generator's `main` has `Model.emit`, so the generator's own
expression picks the functions. -/
def emitCheck (progs : List (String × List Instr)) (_cx : Ctx) (_header : String) (fs : List Fn) : String :=
  "BODYCHECK {\"progs\":" ++ toString progs.length ++ ",\"fns\":[" ++
    ",".intercalate (fs.map (fn progs)) ++ "]}\n"

open Lean Elab Term Meta in
/-- The programs: every closed constant of type `List Instr` the file
imports or defines, outside model/, with its name; and every
instance of a constant of type `T → List Instr` (a program with one
parameter: a cap, a queue's size, an arena) at a closed constant of
type `T` of the same namespace, and at 0 where `T` is `Nat`, named
`program argument`. -/
elab "bodycheck_progs%" : term => do
  let env ← getEnv
  let ty := Lean.mkApp (Lean.mkConst ``List [Level.zero]) (Lean.mkConst ``Model.Instr)
  let ours (n : Name) : Bool :=
    !n.isInternal && match env.getModuleIdxFor? n with
      | some idx => (env.header.moduleNames[idx.toNat]!).getRoot != `model
      | none => true
  let consts := env.constants.fold (init := #[]) fun acc n ci =>
    if ci.hasValue && ours n then acc.push (n, ci.type) else acc
  let consts := consts.qsort fun a b => a.1.toString < b.1.toString
  let mut items : Array Lean.Expr := #[]
  for (n, t) in consts do
    if t == ty then
      items := items.push (← mkAppM ``Prod.mk #[Lean.mkStrLit n.toString, Lean.mkConst n])
    else if let .forallE _ dom cod _ := t then
      if cod == ty && !dom.hasLooseBVars then
        let mut args : Array (String × Lean.Expr) := #[]
        if dom == Lean.mkConst ``Nat then args := args.push ("0", Lean.mkNatLit 0)
        for (m, u) in consts do
          if u == dom && m.getPrefix == n.getPrefix then
            args := args.push (m.toString, Lean.mkConst m)
        for (a, e) in args do
          items := items.push (← mkAppM ``Prod.mk #[Lean.mkStrLit s!"{n} {a}", Lean.mkApp (Lean.mkConst n) e])
  let pty ← mkAppM ``Prod #[Lean.mkConst ``String, ty]
  mkListLit pty items.toList

end BodyCheck
