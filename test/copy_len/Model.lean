-- Copyright 2026 Pebblebed Management Company, LLC.
import syscall.dispatch_copy
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# test/copy_len/Model.lean

Not a module the kernel's proofs import: the model side of
test/copy_len/run.py (PLAN.md, g6d). It runs syscall/dispatch.lean's
program, `Syscall.Dispatch.prog`, one instruction at a time by
model/Sem.lean's `execInstr` (what `step` does at every instruction
the dispatcher has: it has no `switch` and no `ctxinit`, which the
run refuses), on one CPU, under choices drawn from a seeded
generator. At every site of `Syscall.DispatchCopy.sites` it prints the
site's range as that table computes it from the CPU's locals (the
range `range_checked` proves is inside the user half), and the
locals the call's text names. run.py evaluates the text's base and
length as the C does and compares.

Nothing of the dispatcher is transcribed here: the program, the
sites, their ranges and the call texts are the proof's own terms.
The texts at each pc are computed from `Syscall.Dispatch.test` as
model/Lang.lean's `compileAt` places them (the walk of `callAt`).

Input (stdin): `seed N`, `calls N`, `cap N`: at least N system
calls, and then on until every site has been reached or `cap` calls
were made. Output: `site PC DIR` for each
site, `call PC TEXT` for every call of the program, then a `hit PC
BASE LEN x=v ...` line at each arrival at a site, `steps N` and
`syscalls N`.

The choices: a `choose` of a flag (bound 2) gives 0 four times in
five (the copy moved every byte); `nr` is one of the numbers the
dispatcher's conditions compare it with; other locals are, by turns,
a constant some condition compares them with, a small number (the
likeliest: lengths and counts that pass the checks), a
pointer in the first megabyte above 4096, a pointer within 600 bytes
of USER_TOP, an error value, or any 64-bit value.
-/

open Model

namespace CopyLen

/-- Each call's first pc and its text, as `compileAt` places them. -/
partial def calls : Stmt → Nat → List (Nat × String)
  | .seq a b, base => calls a base ++ calls b (base + a.size)
  | .ite _ t e, base => calls t (base + 1) ++ calls e (base + 1 + t.size + 1)
  | .«while» _ b, base => calls b (base + 1)
  | .call txt b, base => (base, txt) :: calls b base
  | .ghost b, base | .block b, base => calls b base
  | _, _ => []

/-- The constants a condition compares a local with. -/
partial def condConsts : Cond → List (String × Nat)
  | .eq (.var x) e | .ne (.var x) e | .eq e (.var x) | .ne e (.var x) =>
      match e with
      | .lit n | .sym _ n => [(x, n)]
      | _ => []
  | .lt (.var x) e =>
      match e with
      | .lit n | .sym _ n => [(x, n), (x, n - 1)]
      | _ => []
  | .and a b | .or a b => condConsts a ++ condConsts b
  | _ => []

partial def stmtConsts : Stmt → List (String × Nat)
  | .seq a b => stmtConsts a ++ stmtConsts b
  | .ite c t e => condConsts c ++ stmtConsts t ++ stmtConsts e
  | .«while» c b => condConsts c ++ stmtConsts b
  | .call _ b | .ghost b | .block b => stmtConsts b
  | _ => []

/-- The names a C text uses (identifiers, not numbers). -/
def names (txt : String) : List String := Id.run do
  let mut out : List String := []
  let mut cur : List Char := []
  for c in txt.toList ++ [' '] do
    if c.isAlphanum || c = '_' then cur := cur ++ [c]
    else
      if !cur.isEmpty && !(cur.head!).isDigit then
        let s := String.ofList cur
        if !out.contains s then out := out ++ [s]
      cur := []
  return out

/-- xorshift64. -/
def next (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

def userTop : Nat := 0x0000800000000000

def run (seed : UInt64) (ncalls cap : Nat) : IO Unit := do
  let prog := Syscall.Dispatch.prog
  let arr := prog.toArray
  let cs := calls Syscall.Dispatch.test 0
  let sites := Syscall.DispatchCopy.sites
  let mut byPc : Std.HashMap Nat (List Syscall.DispatchCopy.Site) := {}
  for σ in sites do
    byPc := byPc.insert σ.pc (byPc.getD σ.pc [] ++ [σ])
  -- The locals: the names some instruction writes. A name of a text
  -- that is none (a macro, a field) is not printed, so that it is
  -- never read as a local of value 0.
  let locals := prog.filterMap fun
    | .assign x _ | .load x _ | .fetchAdd x _ _ | .cas x _ _ _ | .xchg x _ _ | .choose x _ => some x
    | _ => none
  let mut namesAt : Std.HashMap Nat (List String) := {}
  for (pc, t) in cs do
    namesAt := namesAt.insert pc ((namesAt.getD pc []) ++ (names t).filter locals.contains)
  let mut consts : Std.HashMap String (Array Nat) := {}
  for (x, n) in stmtConsts Syscall.Dispatch.test do
    let a := consts.getD x #[]
    if !a.contains n then consts := consts.insert x (a.push n)
  let mut out := ""
  for σ in sites do
    out := out ++ s!"site {σ.pc} {match σ.dir with | .fromUser => "in" | .toUser => "out"}\n"
  for (pc, t) in cs do
    out := out ++ s!"call {pc} {t}\n"
  IO.print out
  out := ""
  let mut r := if seed == 0 then 88172645463325252 else seed
  let mut loc : Std.HashMap String Nat := {}
  let mut pc := 0
  let mut n := 0
  let mut k := 0
  let mut unseen : Std.HashSet Nat := sites.foldl (fun a σ => a.insert σ.pc) {}
  while k < ncalls || (!unseen.isEmpty && k < cap) do
    let some ins := arr[pc]? | throw (IO.userError s!"pc {pc} off the program")
    let l0 := loc
    let c : Cpu := { pc := pc, id := 0, l := fun x => l0.getD x 0 }
    if pc == 1 then k := k + 1
    if unseen.contains pc then unseen := unseen.erase pc
    for σ in byPc.getD pc [] do
      let vs := ("nr" :: namesAt.getD pc []).map fun x => s!"{x}={c.l x}"
      out := out ++ s!"hit {pc} {σ.base c} {σ.len c} {" ".intercalate vs}\n"
    let mut v := 0
    if let .choose x b := ins then
      let bound := b.eval c
      r := next r
      let u := r.toNat
      r := next r
      let w := r.toNat
      let cx := consts.getD x #[]
      v := if bound == 2 then (if u % 5 == 0 then 1 else 0)
        else if x == "nr" && !cx.isEmpty then cx[u % cx.size]!
        else match u % 10 with
          | 0 | 1 => if cx.isEmpty then w % 16 else cx[w % cx.size]!
          | 2 | 3 | 4 => w % 16
          | 5 | 6 => 4096 + w % (1 <<< 20)
          | 7 => userTop - 1 - w % 600
          | 8 => 2 ^ 64 - 1 - w % 4095
          | _ => w
    match ins with
    | .switch _ _ | .ctxinit _ _ => throw (IO.userError s!"pc {pc}: not an instruction of execInstr")
    | _ => pure ()
    let (_, c') := execInstr (fun _ _ => 0) c v ins
    match ins with
    | .assign x _ | .load x _ | .fetchAdd x _ _ | .cas x _ _ _ | .xchg x _ _ | .choose x _ =>
        loc := loc.insert x (c'.l x)
    | _ => pure ()
    pc := c'.pc
    n := n + 1
    if out.length > 65536 then
      IO.print out
      out := ""
  IO.print out
  IO.println s!"steps {n}"
  IO.println s!"syscalls {k}"

end CopyLen

def main : IO Unit := do
  let stdin ← IO.getStdin
  let mut seed : UInt64 := 0
  let mut ncalls := 1000
  let mut cap := 0
  repeat
    let l ← stdin.getLine
    if l.isEmpty then break
    match l.trimAscii.toString.splitOn " " with
    | ["seed", s] => seed := s.toNat!.toUInt64
    | ["calls", s] => ncalls := s.toNat!
    | ["cap", s] => cap := s.toNat!
    | _ => pure ()
  CopyLen.run seed ncalls cap
