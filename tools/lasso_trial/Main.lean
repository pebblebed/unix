import LassoTrial

open LassoTrial

def main (args : List String) : IO UInt32 := do
  let limit := 20000000
  match args with
  | ["example"] => Example.run; return 0
  | ["corelock", n] => check (CoreLock.inst n.toNat! false) (CoreLock.prop n.toNat!) limit
  | ["corelock", n, "unfair"] => check (CoreLock.inst n.toNat! false) (CoreLock.propUnfair n.toNat!) limit
  | ["corelock", n, "mutant"] => check (CoreLock.inst n.toNat! true) (CoreLock.prop n.toNat!) limit
  | ["tty", "chooses"] =>
    for (i, ins) in Tty.chooses do IO.println s!"{i}: {repr ins}"
    IO.println s!"515: {repr (Tty.prog[515]?)}"
    return 0
  | ["tty", n, "probe"] => Tty.probe (Tty.inst n.toNat! false) 3000000; return 0
  | ["tty", n] => check (Tty.inst n.toNat! false) (Tty.prop n.toNat!) limit
  | ["tty", n, "mutant"] => check (Tty.inst n.toNat! true) (Tty.prop n.toNat!) limit
  | ["tty", n, "nocount"] => check (Tty.inst n.toNat! false) (Tty.prop n.toNat!) 0
  | ["tty", n, "mutant", "nocount"] => check (Tty.inst n.toNat! true) (Tty.prop n.toNat!) 0
  | _ =>
    IO.eprintln "usage: lasso_trial example | corelock N [mutant | unfair] | tty chooses | tty N [mutant] [nocount]"
    return 2
