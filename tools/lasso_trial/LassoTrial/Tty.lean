import LassoTrial.Encode
import devices.tty.tty_rw
import devices.tty.ldisc_ready

/-!
# tools/lasso_trial/LassoTrial/Tty.lean

devices/tty/tty_rw.lean's `progR` (529 instructions, the terminal's
five entries on every CPU, forever), unchanged, and the settings'
mutant: tty_rw_sim.lean's header names it (the settings' window, the
wake after new settings, which the simulator's runs violate the
statement without), and the simulator makes a mutant as its `edit`
does, here `del 515`: the instruction at 515, the settings' wake
(`tty_wake_readers` after TCSETS, the pc the simulator counts as
"wakes after settings"), made `.prim "nop"`.

The property, for every CPU `i`, under weak fairness of each CPU's
step: a reader in its wait (pcs 359 to 365, the simulator's `waitB`)
at a state where no CPU is inside a call of the discipline (`inAny`)
and the terminal holds what its read is answered with (`Spec.ready`
of the settings read with the call's VMIN and VTIME, the state and
its count: the simulator's own check) leaves the wait:

    (⋀ᵢ WF(stepᵢ)) → ⋀ᵢ □(answerableᵢ → ◇¬waitᵢ)

The bounds of the instance, on the values a `choose` takes (Sem.lean
caps a `choose` by its bound; most of these bounds are 2^64): the
entry `f` any of the five; the count `n` 1; the byte `c` 97 ('a');
proc's checks `r` 0 (the foreground); the clock `start` 0; the
request `req` TCSETS; its `arg` 0; of the twenty-one settings words,
ICANON (`s4`) 0 or 1, VMIN (`s18`) 1, the rest 0; every other
`choose` whose bound is at most 4 (`to`, `w`, `expired`) every value
below it, and one whose bound is larger 0. Memory is not bounded: the
input ring is 4096 bytes and the sequence word counts up forever, as
the program has them.
-/

namespace LassoTrial.Tty
open Model LassoTrial

def prog : List Instr := Devices.Tty.RW.progR

/-- tty_rw_sim.lean's `edit` of `del 515`. -/
def mutant : List Instr := prog.set 515 (.prim "nop")

def choices (pc bound : Nat) : List Nat :=
  if pc == 3 then [0, 1, 2, 3, 4]
  else if pc == 4 then [1]
  else if pc == 6 then [97]
  else if pc == 403 then [0x5402]
  else if pc == 409 then [0, 1]
  else if pc == 423 then [1]
  else if 404 ≤ pc && pc ≤ 425 then [0]
  else if bound ≤ 4 then List.range bound
  else [0]

def waitB (pc : Nat) : Bool := 359 ≤ pc && pc ≤ 365

def label (n : Nat) (s : St) : Std.HashSet String := Id.run do
  let sys := s.toSys n
  let mut out : Std.HashSet String := {}
  let quiet := (List.range n).all fun i => !Devices.Tty.RW.inAny (s.pcs.getD i 0)
  for h : i in [0:n] do
    let c := sys.cpu ⟨i, h.upper⟩
    if waitB c.pc then
      out := out.insert s!"wait{i}"
      if quiet && Devices.Tty.Spec.ready ((Devices.Tty.absTio sys.g).read (c.l "vmin") (c.l "vtime"))
          (Devices.Tty.absSt sys.g) (c.l "n") then
        out := out.insert s!"ans{i}"
  return out

def inst (n : Nat) (mutated : Bool) : Inst :=
  { name := s!"tty_rw{if mutated then "-mutant" else ""}",
    prog := if mutated then mutant else prog,
    n := n, choices := choices, label := label n }

def prop (n : Nat) : Lasso.Formula String :=
  Lasso.Formula.underFairness (fairAll n)
    (conj ((List.range n).map fun i =>
      .always (.implies (.atom s!"ans{i}") (.eventually (.not (.atom s!"wait{i}"))))))

/-- The pcs the bounds above are written against, printed so a run
shows they are the `choose`s named. -/
def chooses : List (Nat × Instr) :=
  (prog.zipIdx.filter fun (ins, _) => match ins with | .choose _ _ => true | _ => false).map
    fun (ins, i) => (i, ins)

/-- Where the states come from: a search of the first `limit` states,
the largest value each memory word reached, and the distinct pc
tuples among them. -/
partial def probe (I : Inst) (limit : Nat) : IO Unit := do
  let s0 := St.init I.n
  let mut seen : Std.HashSet St := {}
  seen := seen.insert s0
  let mut queue := #[s0]
  let mut qi := 0
  let mut pcsSeen : Std.HashSet (Array Nat) := {}
  let mut maxes : Std.HashMap String Nat := {}
  while qi < queue.size && seen.size < limit do
    let s := queue[qi]!
    qi := qi + 1
    pcsSeen := pcsSeen.insert s.pcs
    for ((x, _), v) in s.mem do
      maxes := maxes.insert x (max v (maxes.getD x 0))
    for (_, t) in I.steps s do
      if !seen.contains t then
        seen := seen.insert t
        queue := queue.push t
  IO.println s!"breadth-first, {seen.size} states, {qi} expanded, {pcsSeen.size} pc tuples among them"
  let ws := maxes.toList.toArray.qsort (fun a b => a.1 < b.1)
  IO.println s!"largest value of each word: {ws.toList}"

end LassoTrial.Tty
