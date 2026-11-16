-- Copyright 2026 Pebblebed Management Company, LLC.
import files.vnode
import Std.Data.HashMap

/-!
# test/vnode_diff/Model.lean

Not a module the kernel's proofs import: the model side of
test/vnode_diff/run.py (PLAN.md, g6d). It runs the statements of
files/vnode.lean that are read against hand-written files/vfs.c, as
that module has them (the terms, not a copy):

  lookup  `Files.Vn.lkHead (.choose "lk" (.lit 2))`, the pick as
          `lookupOp` makes it: vfs_lookup and vfs_lookup_root
  pathof  `Files.Vn.pathOf`: vfs_path_of
  allocf  `Files.Vn.allocF`: file_new
  allocm  `Files.Vn.allocM`: mount_alloc
  mfree   the body of the call `mount_free(nm)` in `Files.Vn.mountS`

compiled by model/Lang.lean's `compile` and run one instruction at a
time by model/Sem.lean's `step` on one CPU. Two calls inside them are
not run but answered, the same way the C side answers them:
`vfs_walk` and `vfs_step`, files/vnode.c's (emitted, and run against
their own C by test/walk_diff): the reference handed in (the text's
first argument) is put, then the answer is taken from the case's
queue for the callee, and an answer of 0 takes the next for the
vnode written to the text's `&out` local, with one reference. Every
`choose` elsewhere takes the next value of the queue of the
innermost call it is in (`top` outside every call).

Input (stdin): cases, each `case NAME`, `prog P`, then `loc X V`,
`mem W I V`, `q CALLEE V` lines, `end`. Output, a case: `case NAME`;
`ev call CALLEE i:v ...` on entering a call that is not vnode_get or
vnode_put (the values of the arguments that are locals); `ev cnt I
+1` or `-1` for each change of a vnode's count; `ev release I`;
`ev word W I OLD NEW` for any other word written; at the end `res`
with the locals r, w, nf, nm, and `rsym` the last constant assigned to
r (`0`, a symbol's text, `stub` when an answered call set it, or
`choose` when a call's body chose it: zero or not).
-/

open Model

namespace VnodeDiff

/-- Each call's first pc, one past its last, and its text. -/
partial def sites : Stmt → Nat → List (Nat × Nat × String)
  | .seq a b, base => sites a base ++ sites b (base + a.size)
  | .ite _ t e, base => sites t (base + 1) ++ sites e (base + 1 + t.size + 1)
  | .«while» _ b, base => sites b (base + 1)
  | s@(.call txt b), base => (base, base + s.size, txt) :: sites b base
  | .ghost b, base | .block b, base => sites b base
  | _, _ => []

/-- The first call whose text starts with `pre`, and its body. -/
partial def findCall (pre : String) : Stmt → Option Stmt
  | .seq a b | .ite _ a b => (findCall pre a).orElse fun _ => findCall pre b
  | .«while» _ b | .ghost b | .block b => findCall pre b
  | .call txt b => if txt.startsWith pre then some b else findCall pre b
  | _ => none

def args (txt : String) : List String := Id.run do
  let cs := txt.toList
  let some i := cs.findIdx? (· = '(') | return []
  let inner := (cs.drop (i + 1)).reverse.dropWhile (· ≠ ')') |>.drop 1 |>.reverse
  let mut out : List String := []
  let mut cur : List Char := []
  let mut depth := 0
  for c in inner do
    if c = ',' ∧ depth = 0 then
      out := out ++ [String.ofList cur |>.trimAscii.toString]
      cur := []
    else
      if c = '(' then depth := depth + 1
      if c = ')' then depth := depth - 1
      cur := cur ++ [c]
  if !cur.isEmpty then out := out ++ [String.ofList cur |>.trimAscii.toString]
  return out

def callee (txt : String) : String :=
  let t := match txt.splitOn " = " with | [_, r] => r | _ => txt
  (t.splitOn "(").head!.trimAscii.toString

def result (txt : String) : Option String :=
  match txt.splitOn " = " with | [l, _] => some l.trimAscii.toString | _ => none

def isName (s : String) : Bool :=
  !s.isEmpty && s.all (fun c => c.isAlphanum || c = '_') && !(s.toList.head!).isDigit

def program (p : String) : Option Stmt :=
  match p with
  | "lookup" => some (Files.Vn.lkHead (.choose "lk" (.lit 2)))
  | "pathof" => some Files.Vn.pathOf
  | "allocf" => some Files.Vn.allocF
  | "allocm" => some Files.Vn.allocM
  | "mfree" => findCall "mount_free(" Files.Vn.mountS
  | _ => none

/-- The answered calls: the argument whose reference is handed in,
and the argument that is the out word. -/
def answered : List (String × Nat × Nat) := [("vfs_walk", 0, 5), ("vfs_step", 0, 4)]

structure Case where
  name : String := ""
  prog : String := ""
  locs : List (String × Nat) := []
  mem : List (String × Nat × Nat) := []
  qs : List (String × Nat) := []

abbrev Mem := Std.HashMap (String × Nat) Nat

def run (k : Case) (fuel : Nat := 100000) : IO Unit := do
  let some body := program k.prog | throw (IO.userError s!"no program {k.prog}")
  let prog := compile body 0
  let arr := prog.toArray
  let ss := sites body 0
  let mut mem : Mem := k.mem.foldl (fun m (n, i, v) => m.insert (n, i) v) {}
  let mut loc : Std.HashMap String Nat := k.locs.reverse.foldl (fun m (x, v) => m.insert x v) {}
  let mut qs : Std.HashMap String (List Nat) := {}
  for (c, v) in k.qs.reverse do
    qs := qs.insert c (qs.getD c [] ++ [v])
  let mut out := s!"case {k.name}\n"
  let mut pc := 0
  let mut n := 0
  let mut rsym := "none"
  while n < fuel do
    let some ins := arr[pc]? | break
    let l0 := loc
    let m0 := mem
    let c : Cpu := { pc := pc, id := 0, l := fun x => l0.getD x 0 }
    -- Entering a call: its event, and an answered call's answer.
    let mut jumped := false
    let pc0 := pc
    for (a, b, txt) in ss do
      -- Outer calls come first; nothing inside an answered call is entered.
      if a == pc0 && !jumped && (txt.toList.contains '(') then
        let f := callee txt
        if f != "vnode_get" && f != "vnode_put" then
          let as := (args txt).zipIdx.filter (fun (s, _) => isName s)
          out := out ++ s!"ev call {f} {" ".intercalate (as.map fun (s, i) => s!"{i}:{c.l s}")}\n"
        if let some (_, ci, oi) := answered.find? (·.1 == f) then
          if true then
            let given := c.l ((args txt).getD ci "")
            let old := mem.getD ("vcnt", given) 0
            mem := mem.insert ("vcnt", given) (old - 1)
            out := out ++ s!"ev cnt {given} -1\n"
            if old == 1 then out := out ++ s!"ev release {given}\n"
            let q := qs.getD f []
            let r := q.headD 0
            qs := qs.insert f q.tail
            if let some rl := result txt then
              loc := loc.insert rl r
              if rl == "r" then rsym := "stub"
            if r == 0 then
              let q := qs.getD f []
              let w := q.headD 0
              qs := qs.insert f q.tail
              let o := ((args txt).getD oi "").drop 1 |>.toString
              loc := loc.insert o w
              mem := mem.insert ("vcnt", w) (mem.getD ("vcnt", w) 0 + 1)
              out := out ++ s!"ev cnt {w} +1\n"
            pc := b
            jumped := true
    if jumped then
      n := n + 1
      continue
    -- A choose: the next value of the innermost call's queue.
    let mut v := 0
    if let .choose _ _ := ins then
      let inner := ss.foldl (fun acc (a, b, txt) =>
        if a ≤ pc && pc < b then some (callee txt) else acc) none
      let qn := inner.getD "top"
      let q := qs.getD qn []
      if q.isEmpty then throw (IO.userError s!"case {k.name}: queue {qn} empty at pc {pc}")
      v := q.head!
      qs := qs.insert qn q.tail
    if let .prim t := ins then
      if t.startsWith "vnode_release(" then
        let x := String.ofList ((t.toList.drop 14).dropLast)
        out := out ++ s!"ev release {c.l x}\n"
    if let .choose "r" _ := ins then rsym := "choose"
    if let .assign "r" e := ins then
      rsym := match e with | .sym s _ => s | .lit 0 => "0" | _ => "expr"
    let s : Sys 1 := { g := fun nm i => m0.getD (nm, i) 0, cpu := fun _ => c,
                       ctx := fun _ => { pc := 0, l := fun _ => 0 } }
    let s' := step prog s 0 v
    let c' := s'.cpu 0
    match ins with
    | .store r _ | .fetchAdd _ r _ | .cas _ r _ _ | .xchg _ r _ =>
        let i := r.eval c
        let old := m0.getD (r.name, i) 0
        let new := s'.g r.name i
        mem := mem.insert (r.name, i) new
        if old != new then
          if r.name == "vcnt" then
            out := out ++ s!"ev cnt {i} {if new > old then "+" else "-"}{if new > old then new - old else old - new}\n"
          else
            out := out ++ s!"ev word {r.name} {i} {old} {new}\n"
    | _ => pure ()
    match ins with
    | .assign x _ | .load x _ | .fetchAdd x _ _ | .cas x _ _ _ | .xchg x _ _ | .choose x _ =>
        loc := loc.insert x (c'.l x)
    | _ => pure ()
    pc := c'.pc
    n := n + 1
  let g x := loc.getD x 0
  out := out ++ s!"res r={g "r"} w={g "w"} nf={g "nf"} nm={g "nm"} rsym={rsym} steps={n}\n"
  IO.print out

def parse (lines : Array String) : Array Case := Id.run do
  let mut out : Array Case := #[]
  let mut k : Case := {}
  for l in lines do
    match l.splitOn " " |>.filter (· ≠ "") with
    | ["case", n] => k := { name := n }
    | ["prog", p] => k := { k with prog := p }
    | ["loc", x, v] => k := { k with locs := (x, v.toNat!) :: k.locs }
    | ["mem", x, i, v] => k := { k with mem := (x, i.toNat!, v.toNat!) :: k.mem }
    | ["q", c, v] => k := { k with qs := (c, v.toNat!) :: k.qs }
    | ["end"] => out := out.push k
    | _ => pure ()
  return out

end VnodeDiff

def main : IO Unit := do
  let stdin ← IO.getStdin
  let mut lines : Array String := #[]
  repeat
    let l ← stdin.getLine
    if l.isEmpty then break
    lines := lines.push l.trimAsciiEnd.toString
  for k in VnodeDiff.parse lines do
    VnodeDiff.run k
