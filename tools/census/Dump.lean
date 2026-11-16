-- Copyright 2026 Pebblebed Management Company, LLC.
/-
tools/census/Dump.lean: not a module of the build. tools/census.py
pastes this text after the imports of a copy of one generator, with
`Model.emit` replaced by `Census.emitDump`, and runs the copy's
`main`: it prints, as JSON, every function the generator emits (its
name, parameters, return, and its body as a tree of model/Lang.lean's
constructors) and how the context spells each primitive and global.
The census reads the tree; nothing here interprets it.
-/
namespace Census
open Model

/-- A string as a JSON string. -/
def q (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    if c = '"' then "\\\"" else if c = '\\' then "\\\\"
    else if c = '\n' then "\\n" else c.toString) ++ "\""

def expr : Expr → String
  | .lit n   => s!"[\"lit\",{n}]"
  | .var x   => s!"[\"var\",{q x}]"
  | .add a b => s!"[\"add\",{expr a},{expr b}]"
  | .mul a b => s!"[\"mul\",{expr a},{expr b}]"
  | .cpu     => "[\"cpu\"]"
  | .sym n v => s!"[\"sym\",{q n},{v}]"
  | .mod a b => s!"[\"mod\",{expr a},{expr b}]"
  | .sub a b => s!"[\"sub\",{expr a},{expr b}]"

def ref (r : Ref) : String :=
  match r.idx with
  | none   => s!"[{q r.name}]"
  | some i => s!"[{q r.name},{expr i}]"

def cond : Cond → String
  | .tt      => "[\"tt\"]"
  | .eq a b  => s!"[\"eq\",{expr a},{expr b}]"
  | .ne a b  => s!"[\"ne\",{expr a},{expr b}]"
  | .lt a b  => s!"[\"lt\",{expr a},{expr b}]"
  | .and a b => s!"[\"and\",{cond a},{cond b}]"
  | .or a b  => s!"[\"or\",{cond a},{cond b}]"

/-- The C line a statement prints as, for the leaves a call's body
binds its parameters with. -/
def line (cx : Ctx) (s : Stmt) : String := q ("\n".intercalate (s.toC cx "" ""))

partial def stmt (cx : Ctx) : Stmt → String
  | .skip => "[\"skip\"]"
  | .seq a b => s!"[\"seq\",{stmt cx a},{stmt cx b}]"
  | s@(.assign x e) => s!"[\"assign\",{q x},{expr e},{line cx s}]"
  | s@(.load x r) => s!"[\"load\",{q x},{ref r},{line cx s}]"
  | .store r e => s!"[\"store\",{ref r},{expr e}]"
  | .fetchAdd x r e => s!"[\"fetchAdd\",{q x},{ref r},{expr e}]"
  | .cas x r a b => s!"[\"cas\",{q x},{ref r},{expr a},{expr b}]"
  | .xchg x r e => s!"[\"xchg\",{q x},{ref r},{expr e}]"
  | .choose x b => s!"[\"choose\",{q x},{expr b}]"
  | .ite c t e => s!"[\"ite\",{cond c},{stmt cx t},{stmt cx e}]"
  | .«while» c b => s!"[\"while\",{cond c},{stmt cx b}]"
  | .label n => s!"[\"label\",{q n}]"
  | .prim n => s!"[\"prim\",{q n}]"
  | .fence => "[\"fence\"]"
  | .switch a b => s!"[\"switch\",{expr a},{expr b}]"
  | .ctxinit t pc => s!"[\"ctxinit\",{expr t},{pc}]"
  | .call t b => s!"[\"call\",{q t},{stmt cx b}]"
  | .ghost b => s!"[\"ghost\",{stmt cx b}]"
  | .block b => s!"[\"block\",{stmt cx b}]"
  | .ret => "[\"ret\"]"

def strs (l : List String) : String := "[" ++ ",".intercalate (l.map q) ++ "]"

def fn (cx : Ctx) (f : Fn) : String :=
  let ret := match f.returns, f.retVal with
    | some c, _ => s!"[\"cond\",{cond c}]"
    | none, some e => s!"[\"expr\",{expr e}]"
    | none, none => "null"
  let lines := (f.body.toC cx "" "").length
  "{" ++ s!"\"name\":{q f.name},\"params\":{q f.params},\"paramNames\":{strs f.paramNames}," ++
    s!"\"retType\":{q f.retType},\"ret\":{ret},\"extraLocals\":{strs f.extraLocals}," ++
    s!"\"ghost\":{strs f.ghost},\"lines\":{lines},\"body\":{stmt cx f.body}" ++ "}"

/-- The primitives and the globals a statement names. -/
partial def names : Stmt → List String × List String
  | .seq a b | .ite _ a b => let x := names a; let y := names b; (x.1 ++ y.1, x.2 ++ y.2)
  | .«while» _ b | .call _ b | .ghost b | .block b => names b
  | .prim n => ([n], [])
  | .load _ r | .store r _ | .fetchAdd _ r _ | .cas _ r _ _ | .xchg _ r _ => ([], [r.name])
  | _ => ([], [])

/-- How the context spells each primitive and global the bodies use. -/
def spell (cx : Ctx) (fs : List Fn) : String :=
  let ns := fs.map (names ·.body)
  let prims := (ns.map (·.1)).flatten.eraseDups
  let globals := (ns.map (·.2)).flatten.eraseDups
  let ps := prims.map fun p => s!"[{q p},{q (cx.prim p)}]"
  let gs := globals.map fun g => s!"[{q g},{q (cx.global g)}]"
  "{" ++ s!"\"prims\":[{",".intercalate ps}],\"globals\":[{",".intercalate gs}]" ++ "}"

/-- `Model.emit`'s signature: the census puts it where the generator's
`main` has `Model.emit`, so the generator's own expressions pick the
context and the functions. -/
def emitDump (cx : Ctx) (_header : String) (fs : List Fn) : String :=
  "CENSUS-FNS {\"fns\":[" ++ ",".intercalate (fs.map (fn cx)) ++ "],\"spell\":" ++ spell cx fs ++ "}\n"

end Census
