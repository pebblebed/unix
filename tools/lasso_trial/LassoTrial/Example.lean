import Lasso

/-! Lasso's own README example, the token ring, run as step 1's smoke test. -/

namespace LassoTrial.Example
open Lasso

inductive Spot where
  | park | hold | carry | drop
deriving BEq, Hashable, Repr, Inhabited, DecidableEq

instance : LawfulBEq Spot where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by cases a <;> decide

def succ : Spot → Array Spot
  | .park => #[.park, .hold]
  | .hold => #[.carry]
  | .carry => #[.drop]
  | .drop => #[.park]

def label : Spot → Std.HashSet String
  | .hold => {"p"}
  | .drop => {"q"}
  | _ => ∅

def init : List Spot := [.park]

/-- `□◇p → □◇q`: holds. -/
def prop : Formula String :=
  .implies (.always (.eventually (.atom "p"))) (.always (.eventually (.atom "q")))

/-- `□◇q` alone: fails, `park` may idle forever. -/
def propBad : Formula String := .always (.eventually (.atom "q"))

def run : IO Unit := do
  IO.println s!"example □◇p → □◇q: {repr (modelCheckFair prop init (LSys.unlabelled succ) label)}"
  IO.println s!"example □◇q:       {repr (modelCheckFair propBad init (LSys.unlabelled succ) label)}"

end LassoTrial.Example
