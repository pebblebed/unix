-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fdg_tso_data
import model.DRF
import model.Lag

/-!
# files/fdg_tso_chk.lean

The per-instruction check of the growing descriptor table's footprint
under x86-TSO (files/fdg_tso.lean has the argument; this module has
only what the kernel evaluates, so that an edit to the proof does not
run the evaluation again). `insCheck φ pc ins` is a Bool of one
instruction of a program and its pc, read through a pc map `φ` onto
`progP`: for `progC`, files/fdg_cinv.lean's `rmap.φ`; a program that
has `progC`'s text inside it gives its own map (files/fdg_foot.lean's
`Setup`):

* `chkStore`: every plain store is to a storage's word, a table's
  storage or size, or a table's count;
* `chkCtx`: no context operation;
* `chkWin`: a window (a section of a table's lock, the teardown, the
  old storage in a growth's hand, the storage of a table being freed)
  is left only by a draining instruction, and the local that names
  what it is of is not assigned inside it;
* `chkWinA`: the same of the allocator's three stores to its new
  table, which it leaves by the store of the count (`refsSt`), where
  the table becomes its maker's alone;
* `chkWinN`: the same of a storage from the allocator, but for three
  kinds of instruction the proof argues by what they are: the test
  that the allocator answered (`nsBr`: the storage is not null, so the
  branch falls through), the test that a table was claimed (`ntBr`:
  to the claim, or with no table to the giving back), and the
  growth's publication (`pubSt`: the storage is from there the
  table's);
* `chkN2`: at the allocator's way out with no table the instruction is
  the test of it (`n2Br`), which then falls to the giving back;
* `chkStor`: a store of a table's storage is the allocator's, a
  growth's publication (the next pc has the old storage in hand) or
  the teardown's (the next pc has the table's storage in hand);
* `chkP`, `chkT`, `chkRefs`: an access to a storage's word, to a
  table's storage or size, to a table's count names it by one of a
  few locals, at that local's pcs.
-/

set_option warningAsError true

namespace Files.Fdg
open Model

/-- Slot, flag or mark `I` of the storage `S`, both locals. -/
def pRef (w S I : String) : Ref := Ref.at w (.add (.mul (.var S) fdMax) (.var I))
theorem pRef_eval (c : Cpu) (w S I : String) : (pRef w S I).eval c = c.l S * 1024 + c.l I := rfl

/-- The word `w` of the table in the local `X`. -/
def tRef (w X : String) : Ref := Ref.at w (.var X)
theorem tRef_eval (c : Cpu) (w X : String) : (tRef w X).eval c = c.l X := rfl

/-- A storage's word; a table's storage or size. -/
def isPb (w : String) : Bool := w == "pslot" || w == "pclx" || w == "prsv"
def isTb (w : String) : Bool := w == "stor" || w == "cap"

/-- An expression that is zero whatever the CPU. -/
def isZero (z : Expr) : Bool := z == .lit 0 || z == NONE

def isSt : Instr → Bool
  | .store .. => true
  | _ => false

def chkStore (ins : Instr) : Bool :=
  match ins with
  | .store r _ => isPb r.name || isTb r.name || r.name == "refs"
  | _ => true

def chkCtx (ins : Instr) : Bool :=
  match ins with
  | .switch .. => false
  | .ctxinit .. => false
  | _ => true

def chkWin (φ : Nat → Nat) (W : Nat → Bool) (y : String) (pc : Nat) (ins : Instr) : Bool :=
  !W (φ pc) || ins.drains ||
    ((ins.nextPcs pc).all (fun p => W (φ p)) && ins.def? != some y)

/-- The allocator's store of its new table's count. -/
def refsSt (φ : Nat → Nat) (pc : Nat) (ins : Instr) : Bool :=
  ins == .store (tRef "refs" "nt") (.lit 1) && T.rNt (φ pc) && T.newPc (φ (pc + 1))

def chkWinA (φ : Nat → Nat) (pc : Nat) (ins : Instr) : Bool :=
  !T.inA (φ pc) || ins.drains ||
    ((ins.nextPcs pc).all (fun p => T.inA (φ p)) && ins.def? != some "nt") || refsSt φ pc ins

/-- `if (ns != NULL)` with the storage's window after it. -/
def nsBr (φ : Nat → Nat) (pc : Nat) (ins : Instr) : Bool :=
  match ins with
  | .br (.ne (.var x) z) _ => x == "ns" && isZero z && T.hN (φ (pc + 1))
  | _ => false

/-- `if (nt != 0)`: the claim next, or the way out with no table. -/
def ntBr (φ : Nat → Nat) (pc : Nat) (ins : Instr) : Bool :=
  match ins with
  | .br (.ne (.var x) z) t =>
      x == "nt" && isZero z && T.hN (φ (pc + 1)) && T.hN2 (φ t)
  | _ => false

/-- The growth's publication of the new storage. -/
def pubSt (φ : Nat → Nat) (pc : Nat) (ins : Instr) : Bool :=
  ins == .store (tRef "stor" "fdt") (.var "ns") && T.isPub (φ pc) && T.inL (φ (pc + 1))

def chkWinN (φ : Nat → Nat) (pc : Nat) (ins : Instr) : Bool :=
  !T.hN (φ pc) || ins.drains ||
    ((ins.nextPcs pc).all (fun p => T.hN (φ p)) && ins.def? != some "ns") ||
    nsBr φ pc ins || ntBr φ pc ins || pubSt φ pc ins

/-- `if (nt == 0)` with the giving back after it. -/
def n2Br (φ : Nat → Nat) (pc : Nat) (ins : Instr) : Bool :=
  match ins with
  | .br (.eq (.var x) z) _ => x == "nt" && isZero z && T.hN (φ (pc + 1))
  | _ => false

def chkN2 (φ : Nat → Nat) (pc : Nat) (ins : Instr) : Bool := !T.hN2 (φ pc) || n2Br φ pc ins

def chkStor (φ : Nat → Nat) (pc : Nat) (ins : Instr) : Bool :=
  match ins with
  | .store r _ => !(r.name == "stor") ||
      ((r == tRef "stor" "nt" && T.inAs (φ pc)) ||
       (r == tRef "stor" "fdt" && T.isPub (φ pc) && T.hO (φ (pc + 1))) ||
       (r == tRef "stor" "fdt" && T.isTd (φ pc) && T.hS (φ (pc + 1))))
  | _ => true

def chkP (φ : Nat → Nat) (pc : Nat) (ins : Instr) : Bool :=
  match ins.ref? with
  | none => true
  | some r => !isPb r.name ||
      ((r == pRef r.name "sl" "i" && T.sSlI (φ pc)) ||
       (r == pRef r.name "sl" "fd" && T.sSlFd (φ pc)) ||
       (r == pRef r.name "sl" "newfd" && T.sSlNew (φ pc)) ||
       (r == pRef r.name "sl" "oldfd" && T.sSlOld (φ pc)) ||
       (r == pRef r.name "nsl" "i" && T.sNslI (φ pc)) ||
       (r == pRef r.name "ns" "j" && T.sNsJ (φ pc)) ||
       (r == pRef r.name "os" "j" && T.sOsJ (φ pc)))

def chkT (φ : Nat → Nat) (pc : Nat) (ins : Instr) : Bool :=
  match ins.ref? with
  | none => true
  | some r => !isTb r.name ||
      ((r == tRef r.name "fdt" && T.tFdt (φ pc)) ||
       (r == tRef r.name "src" && T.tSrc (φ pc)) ||
       (r == tRef r.name "nt" && T.inA (φ pc)) ||
       (r == tRef r.name "nt" && T.tNtL (φ pc)))

def chkRefs (φ : Nat → Nat) (pc : Nat) (ins : Instr) : Bool :=
  match ins.ref? with
  | none => true
  | some r => !(r.name == "refs") ||
      (refsSt φ pc ins ||
       (r == tRef "refs" "fdt" && (T.rSh (φ pc) || T.rPt (φ pc)) && !isSt ins))

def insCheck (φ : Nat → Nat) (pc : Nat) (ins : Instr) : Bool :=
  chkStore ins && chkCtx ins && chkWin φ T.inL "l" pc ins && chkWin φ T.inF "fdt" pc ins &&
  chkWinA φ pc ins && chkWinN φ pc ins && chkN2 φ pc ins && chkWin φ T.hO "os" pc ins &&
  chkWin φ T.hS "sl" pc ins && chkStor φ pc ins && chkP φ pc ins && chkT φ pc ins &&
  chkRefs φ pc ins

/-- The check at one pc of the literal program. -/
def chkAt (p : Nat) : Bool :=
  match progCL[p]? with
  | some ins => insCheck rmap.φ p ins
  | none => true

/-- A chunk's check, run down the chunk (model/Trie.lean). -/
theorem all_chkAt (lo n : Nat)
    (h : seqAll (fun p ins => insCheck rmap.φ p ins) lo ((progCL.drop lo).take n) = true) :
    (List.range' lo n).all chkAt = true :=
  all_range'_seq (L := progCL) (f := fun p ins => insCheck rmap.φ p ins)
    (fun p a hc => by simp only [chkAt, hc]) (fun p hc => by simp only [chkAt, hc]) h

/-- A chunk: down the list, the pc map read from its trie
(fdg_cinv.lean's `rmap_eq`). -/
macro "chk_chunk" : tactic =>
  `(tactic| (refine all_chkAt _ _ ?_
             simp only [insCheck, chkWin, chkWinA, refsSt, chkWinN, nsBr, ntBr, pubSt, chkN2, n2Br,
               chkStor, chkP, chkT, chkRefs, rmap_eq]
             decide +kernel))

end Files.Fdg
