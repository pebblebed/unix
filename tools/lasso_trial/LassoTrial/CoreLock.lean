import LassoTrial.Encode
import concurrency.corelock

/-!
# tools/lasso_trial/LassoTrial/CoreLock.lean

concurrency/corelock.lean's `prog`, unchanged, at `n` CPUs, and a
mutant of it made here (not in the tree).

The property, for every CPU `i`: a CPU that has begun to acquire
(`acquire1`'s text, pcs 1 to 7 of `prog_eq`: preempt_disable, the
ticket's fetch-add, the spin) comes to hold the lock (`inCrit`, pcs 8
and 9), in every run in which each CPU's step is weakly fair:

    (⋀ᵢ WF(stepᵢ)) → ⋀ᵢ □(begunᵢ → ◇holdᵢ)

The bound: tickets are naturals and grow forever, so the instance
takes every word and every local modulo K: `n + 1` for the program,
`2 (n + 1)` for the mutant. The program adds one and compares for
equality only. In the unmutated program a live comparison `cur ≠ t`
is of two values less than `n` apart (`cur ≤ owner ≤ t`; when `t` was
taken at most `n` tickets were outstanding, so `owner ≥ t + 1 - n`
then, and `cur` was read since), so equality modulo K is equality.
The locals that are dead (a `t` or `cur` of a CPU outside the
acquire, `_`) are kept as the model keeps them, modulo K. In the mutant
(the release serves two tickets, pc 9 adds 2 to `owner`) `owner`
stays even and a starved ticket is odd, so with K even the starved
comparison never comes out equal modulo K either.
-/

namespace LassoTrial.CoreLock
open Model LassoTrial

/-- `n + 1` for the program, `2 (n + 1)` for the mutant. -/
def K (n : Nat) (mutated : Bool) : Nat := if mutated then 2 * (n + 1) else n + 1

def normMod (k : Nat) (s : St) : St :=
  { s with loc := s.loc.map (fun l => (l.map fun (x, v) => (x, v % k)).filter (·.2 != 0)),
           mem := (s.mem.map fun (x, v) => (x, v % k)).filter (·.2 != 0) }

def begun (pc : Nat) : Bool := 1 ≤ pc && pc ≤ 7
/-- `inCrit`. -/
def hold (pc : Nat) : Bool := pc == 8 || pc == 9

def label (s : St) : Std.HashSet String := Id.run do
  let mut out : Std.HashSet String := {}
  for i in [0:s.pcs.size] do
    let pc := s.pcs[i]!
    if begun pc then out := out.insert s!"begun{i}"
    if hold pc then out := out.insert s!"hold{i}"
  return out

/-- The release serves two tickets: pc 9's fetch-add of 1 made 2. -/
def mutant : List Instr :=
  Concurrency.CoreLock.prog.set 9 (.fetchAdd "_" (Ref.scalar "owner") (.lit 2))

def inst (n : Nat) (mutated : Bool) : Inst :=
  { name := s!"corelock{if mutated then "-mutant" else ""}",
    prog := if mutated then mutant else Concurrency.CoreLock.prog,
    n := n, norm := normMod (K n mutated), label := label }

def goal (n : Nat) : Lasso.Formula String :=
  conj ((List.range n).map fun i =>
    .always (.implies (.atom s!"begun{i}") (.eventually (.atom s!"hold{i}"))))

def prop (n : Nat) : Lasso.Formula String := Lasso.Formula.underFairness (fairAll n) (goal n)

/-- The control: the same goal with no fairness assumed, which the
program must fail (a CPU that is never scheduled never gets the lock). -/
def propUnfair (n : Nat) : Lasso.Formula String := goal n

end LassoTrial.CoreLock
