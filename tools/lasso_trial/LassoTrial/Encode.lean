import Lasso
import model.Sem

/-!
# tools/lasso_trial/LassoTrial/Encode.lean

model/Sem.lean's `Sys` handed to Lasso. Lasso wants a state with
`BEq`, `Hashable` and decidable equality; `Sys n` is three functions
(memory `String → Nat → Nat`, each CPU's locals `String → Nat`, the
context table `Nat → Ctxt`) and has none of them. What was added, here
and not in the tree:

* `St`, a canonical finite form of a `Sys n` whose context table is
  untouched: the pcs, each CPU's nonzero locals and memory's nonzero
  words, as sorted arrays. Two `Sys n` with the same `St` are equal as
  functions (a function to `Nat` that is zero off a finite set is its
  nonzero entries), so `St` loses nothing. It derives `Hashable`,
  `DecidableEq` and `Repr`; its `BEq` is the decidable equality's,
  lawful by construction.
* `St.toSys`, the `Sys n` an `St` denotes.
* `St.next`, the successor: `Model.step prog (toSys s) i v`, the
  model's own function, read back into an `St`. Reading a function back
  needs its support: the old support, the word the instruction writes
  and the local it assigns (`wrOf`, `lhsOf`, as tty_rw_sim.lean has
  them). A program with `switch` or `ctxinit` is refused: the context
  table is not encoded (neither trial program has one).
* `Inst.norm`, an instance's bound on its values (the core lock's
  tickets taken modulo a K), applied to every successor; the identity
  where the instance needs none. The table in PLAN.md says which.

The successor of a state is every `St.next prog s i v` over the CPUs
`i` and the values `v` the instruction at that CPU's pc can use: `0`
alone unless it is a `choose x bound`, which takes `v < bound` (any
other `v` is the same as `0`, Sem.lean's `execInstr`), capped per pc by
the instance (`Inst.choices`). Each step carries the edge atom
`step<i>`, which is what weak fairness of each CPU's step is stated on.
A CPU is always enabled (Sem.lean: a CPU off the end stutters), so
weak fairness of its step is `□◇ step<i>`.
-/

namespace LassoTrial
open Model

/-- A canonical finite `Sys n`, contexts aside. -/
structure St where
  pcs : Array Nat
  loc : Array (Array (String × Nat))
  mem : Array ((String × Nat) × Nat)
  deriving Hashable, DecidableEq, Repr, Inhabited

/-- `BEq` from decidable equality, so it is lawful by construction. -/
instance : BEq St := instBEqOfDecidableEq

def lhsOf : Instr → Option String
  | .assign x _ | .load x _ | .fetchAdd x _ _ | .cas x _ _ _ | .xchg x _ _ | .choose x _ => some x
  | _ => none

def wrOf (c : Cpu) : Instr → Option (String × Nat)
  | .store r _ | .fetchAdd _ r _ | .cas _ r _ _ | .xchg _ r _ => some (r.name, r.eval c)
  | _ => none

def keyLt (a b : String × Nat) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

def lookupMem (m : Array ((String × Nat) × Nat)) (x : String) (i : Nat) : Nat :=
  match m.find? (fun e => e.1.1 == x && e.1.2 == i) with
  | some e => e.2
  | none => 0

def lookupLoc (l : Array (String × Nat)) (x : String) : Nat :=
  match l.find? (fun e => e.1 == x) with
  | some e => e.2
  | none => 0

/-- Set one entry of a sorted association array, dropping it at zero. -/
def setMem (m : Array ((String × Nat) × Nat)) (k : String × Nat) (v : Nat) :
    Array ((String × Nat) × Nat) :=
  let m := m.filter (fun e => e.1 != k)
  if v == 0 then m else (m.push (k, v)).qsort (fun a b => keyLt a.1 b.1)

def setLoc (l : Array (String × Nat)) (x : String) (v : Nat) : Array (String × Nat) :=
  let l := l.filter (fun e => e.1 != x)
  if v == 0 then l else (l.push (x, v)).qsort (fun a b => a.1 < b.1)

/-- The `Sys n` an `St` denotes; its context table is the initial one. -/
def St.toSys (s : St) (n : Nat) : Sys n :=
  { g := fun x i => lookupMem s.mem x i,
    cpu := fun i => { pc := s.pcs.getD i.val 0, id := i.val, l := fun x => lookupLoc (s.loc.getD i.val #[]) x },
    ctx := fun _ => { pc := 0, l := fun _ => 0 } }

/-- `init n` as an `St`. -/
def St.init (n : Nat) : St := { pcs := .replicate n 0, loc := .replicate n #[], mem := #[] }

/-- CPU `i` with value `v`: Sem.lean's `step`, read back. -/
def St.next (prog : List Instr) (n : Nat) (s : St) (i : Fin n) (v : Nat) : St :=
  let sys := s.toSys n
  let c := sys.cpu i
  match prog[c.pc]? with
  | none => s
  | some ins =>
    let sys' := Model.step prog sys i v
    let c' := sys'.cpu i
    let mem := match wrOf c ins with
      | some (x, j) => setMem s.mem (x, j) (sys'.g x j)
      | none => s.mem
    let loc := match lhsOf ins with
      | some x => s.loc.modify i.val (setLoc · x (c'.l x))
      | none => s.loc
    { pcs := s.pcs.set! i.val c'.pc, loc := loc, mem := mem }

/-- An instance: a program, its CPUs, the values each `choose` is
tried with, a bound on values, and the state atoms. -/
structure Inst where
  name : String
  prog : List Instr
  n : Nat
  /-- The values tried at a `choose` at this pc with this bound's value. -/
  choices : Nat → Nat → List Nat := fun _ b => List.range b
  norm : St → St := id
  label : St → Std.HashSet String

def Inst.ok (I : Inst) : Bool :=
  I.prog.all fun
    | .switch _ _ | .ctxinit _ _ => false
    | _ => true

/-- The labelled steps of a state: every CPU, every value its
instruction can use, each step marked `step<i>`. -/
def Inst.steps (I : Inst) (s : St) : Array (Lasso.LStep String St) := Id.run do
  let sys := s.toSys I.n
  let mut out := #[]
  for h : i in [0:I.n] do
    let fi : Fin I.n := ⟨i, h.upper⟩
    let c := sys.cpu fi
    let vs := match I.prog[c.pc]? with
      | some (.choose _ b) => I.choices c.pc (b.eval c)
      | _ => [0]
    let vs := if vs.isEmpty then [0] else vs
    let atom : Std.HashSet String := {s!"step{i}"}
    for v in vs do
      out := out.push (atom, I.norm (s.next I.prog I.n fi v))
  return out

def Inst.stepFn (I : Inst) : Lasso.LSys.StepFn String St :=
  fun s => (I.steps s, I.label s)

def isStepAtom (a : String) : Bool := a.startsWith "step"

/-- Weak fairness of each CPU's step. Every CPU is always enabled. -/
def fairAll (n : Nat) : List (Lasso.Formula String) :=
  (List.range n).map fun i => Lasso.Formula.weakFairness .tt (.atom s!"step{i}")

def conj (fs : List (Lasso.Formula String)) : Lasso.Formula String :=
  match fs with
  | [] => .tt
  | f :: fs => fs.foldl .and f

/-- Count the reachable states by a plain search, for the table,
printing the count every million so a run given up says where it
stood. -/
partial def countReach (I : Inst) (limit : Nat) : IO (Nat × Bool) := do
  let s0 := I.norm (St.init I.n)
  let mut seen : Std.HashSet St := {}
  seen := seen.insert s0
  let mut stack := #[s0]
  while !stack.isEmpty do
    if seen.size > limit then return (seen.size, false)
    let s := stack.back!
    stack := stack.pop
    for (_, t) in I.steps s do
      if !seen.contains t then
        seen := seen.insert t
        stack := stack.push t
        if seen.size % 1000000 == 0 then
          IO.println s!"  ... {seen.size} states seen, {stack.size} to expand"
          (← IO.getStdout).flush
  return (seen.size, true)

end LassoTrial
