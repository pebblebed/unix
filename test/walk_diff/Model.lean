-- Copyright 2026 Pebblebed Management Company, LLC.
import files.walk
import Std.Data.HashMap

/-!
# test/walk_diff/Model.lean

Not a module of the build: test/walk_diff/run.py runs it with `lean
--run` (LEAN_PATH at the build's .olean files). It executes
files/walk.lean's program, `Files.Walk.prog`, by model/Sem.lean's
`step` on one CPU, so what runs is the term the walk's theorems are
of, by the semantics they are of: no transcription of the walk is
made here.

What this file adds is the environment and the trace, nothing of the
program:

* the environment's value at a `choose`. The program's only
  `choose`s are the pops of the frames' columns (files/walk.lean,
  `popF`: choose the value, choose the rest, loop until their pairing
  is the column). The value given is the one that ends the loop at
  once: the column unpaired (`unpair` below, the inverse of
  files/walk.lean's `pair`). Any other value only loops again.
* the state's form: after each step the CPU's locals (every name the
  program has) and the word the instruction wrote, if it wrote one,
  are read out of `step`'s result into two maps, and the next step
  starts from a state built from them. model/Sem.lean's `execInstr`
  changes one word at most and the CPU's own fields, so the maps hold
  what `step` left; the form only keeps a state from being a chain of
  thousands of updates.
* the trace: when the CPU enters a call's instructions (the pc is a
  call's first and the pc before it was outside the call), the call's
  text and the value of each argument that is a plain name of a local
  of the program (the C's argument, if the model binds it by name);
  at a `.prim`, its text and the same of its arguments.

Input (stdin): cases, each `case NAME`, then `loc NAME VALUE` for the
CPU's initial locals, `mem NAME INDEX VALUE` for the initial memory
(every other word zero), `nv N` (vnodes 1..N, whose counts are
printed at the end), `end`. Output: for each case, `case NAME`, an
`ev ...` line an event, `res r W NAME NAMELEN` (the locals r and w,
and the words at nmout and nlout), `cnt ID COUNT` for each vnode,
`steps N`.
-/

open Model

namespace WalkDiff

partial def isqrt (n : Nat) : Nat :=
  if n < 2 then n else
  let rec go (x : Nat) : Nat :=
    let y := (x + n / x) / 2
    if y ≥ x then x else go y
  go n

/-- (a, b) with `Files.Walk.pair a b = z`, where there is one. -/
def unpair (z : Nat) : Nat × Nat := Id.run do
  let mut s := (isqrt (4 * z + 1) - 1) / 2
  while (s + 1) * (s + 2) ≤ z do s := s + 1
  while s * (s + 1) > z do s := s - 1
  let b := (z - s * (s + 1)) / 2
  return (s - b, b)

/-- Where each call's instructions are: its first pc, one past its
last, and its text; outer calls before the calls inside them. The
offsets are model/Lang.lean's `compileAt`'s. -/
partial def sites : Stmt → Nat → List (Nat × Nat × String)
  | .seq a b, base => sites a base ++ sites b (base + a.size)
  | .ite _ t e, base => sites t (base + 1) ++ sites e (base + 1 + t.size + 1)
  | .«while» _ b, base => sites b (base + 1)
  | s@(.call txt b), base => (base, base + s.size, txt) :: sites b base
  | .ghost b, base | .block b, base => sites b base
  | _, _ => []

/-- A call text's arguments, split at the commas outside parentheses. -/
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

def isName (s : String) : Bool :=
  !s.isEmpty && s.all (fun c => c.isAlphanum || c = '_') && !(s.toList.head!).isDigit

/-- The arguments that are names, with the CPU's values of them. -/
def argVals (c : Cpu) (txt : String) : String :=
  let as := (args txt).zipIdx.filter (fun (a, _) => isName a)
  " ".intercalate (as.map fun (a, i) => s!"{i}:{a}={c.l a}")

structure Case where
  name : String := ""
  locs : List (String × Nat) := []
  mem : List (String × Nat × Nat) := []
  nv : Nat := 0

/-- Every local the program names. -/
def localsOf (prog : List Instr) : List String :=
  let rec e : Expr → List String
    | .var x => [x]
    | .add a b | .mul a b | .mod a b | .sub a b => e a ++ e b
    | _ => []
  let rec c : Cond → List String
    | .eq a b | .ne a b | .lt a b => e a ++ e b
    | .and a b | .or a b => c a ++ c b
    | .tt => []
  let r : Ref → List String := fun r => match r.idx with | some i => e i | none => []
  (prog.flatMap fun
    | .assign x v => x :: e v
    | .load x g => x :: r g
    | .store g v => r g ++ e v
    | .fetchAdd x g v | .xchg x g v => x :: r g ++ e v
    | .cas x g a b => x :: r g ++ e a ++ e b
    | .choose x b => x :: e b
    | .br k _ => c k
    | _ => []).eraseDups

/-- The word an instruction writes, if it writes one: its name and
index as the CPU before the step evaluates them. -/
def written (c : Cpu) : Instr → Option (String × Nat)
  | .store r _ | .fetchAdd _ r _ | .cas _ r _ _ | .xchg _ r _ => some (r.name, r.eval c)
  | _ => none

abbrev Mem := Std.HashMap (String × Nat) Nat

def run (k : Case) (fuel : Nat := 200000) : IO Unit := do
  let prog := Files.Walk.prog
  let arr := prog.toArray
  let ss := sites Files.Walk.test 0
  let names := (localsOf prog ++ k.locs.map (·.1)).eraseDups
  let mut mem : Mem := k.mem.foldl (fun m (n, i, v) => m.insert (n, i) v) {}
  let mut loc : Std.HashMap String Nat := k.locs.foldl (fun m (x, v) => m.insert x v) {}
  let mut pc := 0
  let mut prev : Option Nat := none
  let mut n := 0
  IO.println s!"case {k.name}"
  while n < fuel do
    let some ins := arr[pc]? | break
    -- The state, from the maps: what the previous step left.
    let m0 := mem
    let l0 := loc
    let c : Cpu := { pc := pc, id := 0, l := fun x => l0.getD x 0 }
    let s : Sys 1 := { g := fun nm i => m0.getD (nm, i) 0, cpu := fun _ => c,
                       ctx := fun _ => { pc := 0, l := fun _ => 0 } }
    for (a, b, txt) in ss do
      let outside := match prev with | none => true | some p => decide (p < a ∨ b ≤ p)
      if a == pc && outside then IO.println s!"ev call {txt} | {argVals c txt}"
    let v := match ins with
      | .choose x (.add (.var col) (.lit 1)) =>
          let (a, b) := unpair (c.l col)
          if x = "sq" then a else b
      | _ => 0
    if let .prim t := ins then IO.println s!"ev prim {t} | {argVals c t}"
    -- One step of the semantics; the maps are read back from its result.
    let s' := step prog s 0 v
    let c' := s'.cpu 0
    if let some (nm, i) := written c ins then mem := mem.insert (nm, i) (s'.g nm i)
    loc := names.foldl (fun m x => m.insert x (c'.l x)) {}
    prev := some pc
    pc := c'.pc
    n := n + 1
  let r := loc.getD "r" 0
  let w := loc.getD "w" 0
  if n ≥ fuel then IO.println "res fuel"
  else IO.println s!"res {r} {w} {mem.getD ("nmout", loc.getD "nmout" 0) 0} {mem.getD ("nlout", loc.getD "nlout" 0) 0}"
  for i in List.range k.nv do
    IO.println s!"cnt {i + 1} {mem.getD ("vcnt", i + 1) 0}"
  IO.println s!"steps {n}"

def parse (lines : Array String) : Array Case := Id.run do
  let mut out : Array Case := #[]
  let mut k : Case := {}
  for l in lines do
    match l.splitOn " " |>.filter (· ≠ "") with
    | ["case", n] => k := { name := n }
    | ["loc", x, v] => k := { k with locs := (x, v.toNat!) :: k.locs }
    | ["mem", x, i, v] => k := { k with mem := (x, i.toNat!, v.toNat!) :: k.mem }
    | ["nv", v] => k := { k with nv := v.toNat! }
    | ["end"] => out := out.push k
    | _ => pure ()
  return out

end WalkDiff

def main : IO Unit := do
  let stdin ← IO.getStdin
  let mut lines : Array String := #[]
  repeat
    let l ← stdin.getLine
    if l.isEmpty then break
    lines := lines.push l.trimAsciiEnd.toString
  for k in WalkDiff.parse lines do
    WalkDiff.run k
