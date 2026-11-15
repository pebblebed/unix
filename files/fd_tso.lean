-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fd_inv
import model.DRF
import model.Lag

/-!
# files/fd_tso.lean

The descriptor tables' program under x86-TSO (PLAN.md, "Memory model";
model/DRF.lean). files/fd_inv.lean proves its theorems under the
sequentially consistent semantics. This module applies the
data-race-freedom theorem's footprint form to the concrete program
`progC`, the one the C has (the adaptive lock's real bodies inlined),
so that what is proved under SC holds of every state the program
reaches under TSO, up to the store buffers.

The words the module stores plainly are a table's slots,
close-on-exec flags and reserved marks and, in the allocator's
contract, a new table's count. Everything else is written by read-modify-writes, which drain:
the counts' increments and decrements, the lock, the test's box, the
allocator's claim and its free.

A slot or a flag is stored in three places, and only one is under the
table's lock. So the one-lock theorem does not apply, and the
footprint of a CPU (`Pend`) is, by where it stands (`own`):

* in a section of a table's lock, after the acquire (`inL`): the
  slots, flags and marks of the table `l`;
* in the copy's scan (`inN`): those of the new table `nt` as well,
  which the copier fills with the source's lock held, not its own;
* in the last put's teardown (`inF`): those of the table `fdt`, whose
  last share is gone, with no lock.

A reserved mark falls in the first case alone: it is stored by
fd_reserve, fd_commit and fd_unreserve, each inside a section of the
table's lock, and read by fd_install, fd_reserve and fd_dup2 inside
theirs; the copy and the teardown never touch one (a new table's
marks are zero from the allocator, and a table being closed has none
set: `Inv.rcount`, since who holds a slot reserved holds a share).
So a mark is named by the three pairs of locals the sections use
(`fdt` with `i`, `fd` or `newfd`: `chkSlot`), and the argument for a
slot under a lock carries it unchanged.

Each is left only through a draining instruction (the release's
exchange, the free's), which is a fact of the program text, and the
SC invariant's `excl` (at most one CPU has a stake in a table) keeps
two footprints, and a footprint and another CPU's access, apart.

The fourth store is the allocator's, of a new table's count, and its
window is not a section: the store is still pending while the caller
goes on to whatever it does next, up to its next read-modify-write.
What keeps it apart is the count theorem itself: the footprint is the
count word of a table whose count is one and of which this CPU holds
a share (`Sole`), and every other access to a table's count is by a
CPU that holds a share of it (the get's increment, the put's load
and exchanges) or is the allocator's own store to a table whose count
is zero; two shares of a table whose count is one contradict
`Inv.tcount`.

What is proved, for every TSO-reachable state `T` of any number of
CPUs:

* `fd_tso`: `T.view`, the state with every store buffer drained, is
  reachable under SC, so every theorem of fd_inv.lean transfers to
  it; the pcs and locals are `T`'s own.
* `slot_pending_tso`, `count_pending_tso`: a store pending to a slot,
  a flag or a mark is to a table its CPU has a stake in (no other CPU
  has one); a store pending to a count is to a table whose only share is
  its CPU's, not in the box.
* `unprot_tso`: a word of any other name is in memory as the view
  has it: the files' counts, the box, the allocator's words.
* `open_file_count_tso`, `freed_unnamed_tso`, `named_live_tso`,
  `get_live_tso`: the file count in memory is the slots naming the
  file, with pending stores applied, plus the references held; a
  count of zero means no slot and no holder; a get is of a live file.
* `table_count_tso`, `teardown_alone_tso`: the table's count and the
  teardown's solitude, of the view.
* `reserved_empty_tso`, `reserved_count_tso`, `reserved_alone_tso`,
  `handout_unreserved_tso`, `reserved_unseen_tso`: the reserved slots'
  theorems, of the view (a mark and a slot are stored plainly, so
  memory has them once the storing CPU's buffer drains, which its
  release does before another CPU can take the lock).

What it rests on beyond fd_inv.lean: the allocator's free drains the
caller's buffer (files/fd.lean's header: `kfree` takes the slab's
lock first), which is why the model's free is an exchange. One thread
per CPU, no preemption inside a window, and the C compiler, as in
model/DRF.lean.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Fd
open Model

variable {n : Nat}

/-! ## The windows, by abstract pc -/

/-- A section of a table's lock, from the acquire's return to the
release's exchange: the copy's, install's (to either release),
lookup's, close's, dup2's (to any of its three releases), the flag's
read and set, each reserve's (to either release), the commit's, the
giving back's, exec's close. -/
def inL (p : Nat) : Bool :=
  decide ((40 ≤ p ∧ p ≤ 51) ∨ (102 ≤ p ∧ p ≤ 109) ∨ (112 ≤ p ∧ p ≤ 115) ∨ (139 ≤ p ∧ p ≤ 143) ∨
          (163 ≤ p ∧ p ≤ 166) ∨ (196 ≤ p ∧ p ≤ 198) ∨ (200 ≤ p ∧ p ≤ 203) ∨ (206 ≤ p ∧ p ≤ 214) ∨
          (242 ≤ p ∧ p ≤ 246) ∨ (266 ≤ p ∧ p ≤ 271) ∨ (397 ≤ p ∧ p ≤ 408) ∨ (291 ≤ p ∧ p ≤ 297) ∨
          (300 ≤ p ∧ p ≤ 303) ∨ (322 ≤ p ∧ p ≤ 328) ∨ (331 ≤ p ∧ p ≤ 334) ∨ (362 ≤ p ∧ p ≤ 365) ∨
          (376 ≤ p ∧ p ≤ 377) ∨
          (479 ≤ p ∧ p ≤ 483) ∨ (546 ≤ p ∧ p ≤ 550) ∨ (565 ≤ p ∧ p ≤ 570) ∨ (509 ≤ p ∧ p ≤ 516) ∨
          (519 ≤ p ∧ p ≤ 522) ∨ (627 ≤ p ∧ p ≤ 633) ∨ (636 ≤ p ∧ p ≤ 639) ∨ (656 ≤ p ∧ p ≤ 662) ∨
          (665 ≤ p ∧ p ≤ 668) ∨ (690 ≤ p ∧ p ≤ 691) ∨ (738 ≤ p ∧ p ≤ 739) ∨ (750 ≤ p ∧ p ≤ 751) ∨
          (783 ≤ p ∧ p ≤ 786) ∨ (799 ≤ p ∧ p ≤ 802))
/-- The copy's scan, to the release of the source. -/
def inN (p : Nat) : Bool := decide (41 ≤ p ∧ p ≤ 51)
/-- The teardown's scan, to the free. -/
def inF (p : Nat) : Bool := decide (431 ≤ p ∧ p ≤ 445)

/-- Slot or flag `I` of table `T`, both locals. -/
def slotRef (w T I : String) : Ref := Ref.at w (.add (.mul (.var T) fdMax) (.var I))

theorem slotRef_eval (c : Cpu) (w T I : String) : (slotRef w T I).eval c = c.l T * 1024 + c.l I := rfl

/-- Where a slot, a flag or a mark is accessed, by the locals that
name it. -/
def sSrc (p : Nat) : Bool := decide (42 ≤ p ∧ p ≤ 47)
def sNt (p : Nat) : Bool := decide (45 ≤ p ∧ p ≤ 48)
def sFi (p : Nat) : Bool :=
  decide ((104 ≤ p ∧ p ≤ 108) ∨ (399 ≤ p ∧ p ≤ 404) ∨ (432 ≤ p ∧ p ≤ 442) ∨ (293 ≤ p ∧ p ≤ 296) ∨
          (324 ≤ p ∧ p ≤ 327) ∨ (511 ≤ p ∧ p ≤ 515) ∨ (629 ≤ p ∧ p ≤ 632) ∨ (658 ≤ p ∧ p ≤ 661))
def sFd (p : Nat) : Bool :=
  decide (p = 139 ∨ (163 ≤ p ∧ p ≤ 165) ∨ (242 ≤ p ∧ p ≤ 244) ∨ (266 ≤ p ∧ p ≤ 268) ∨
          (362 ≤ p ∧ p ≤ 364) ∨ p = 376 ∨ p = 479 ∨ (546 ≤ p ∧ p ≤ 548) ∨ (565 ≤ p ∧ p ≤ 567) ∨
          (783 ≤ p ∧ p ≤ 785) ∨ p = 690 ∨ p = 738 ∨ (799 ≤ p ∧ p ≤ 801) ∨ p = 750)
def sOld (p : Nat) : Bool := decide (p = 196)
def sNew (p : Nat) : Bool := decide ((201 ≤ p ∧ p ≤ 203) ∨ (207 ≤ p ∧ p ≤ 213))

/-! ## The per-instruction check -/

def Instr.isStore : Instr → Bool
  | .store .. => true
  | _ => false

/-- A plain store of the literal 1. -/
def Instr.isStoreOne : Instr → Bool
  | .store _ e => e == .lit 1
  | _ => false

/-- Every plain store is to a slot, a flag, a mark or a count. -/
def chkStore (ins : Instr) : Bool :=
  match ins with
  | .store r _ => r.name == "slot" || r.name == "cloex" || r.name == "resv" || r.name == "refs"
  | _ => true

/-- No context operation. -/
def chkCtx (ins : Instr) : Bool :=
  match ins with
  | .switch .. => false
  | .ctxinit .. => false
  | _ => true

/-- A window is left only by a draining instruction, and the local
that names its table is not assigned inside it. -/
def chkWin (W : Nat → Bool) (y : String) (pc : Nat) (ins : Instr) : Bool :=
  !W (rmap.φ pc) || ins.drains ||
    ((ins.nextPcs pc).all (fun p => W (rmap.φ p)) && ins.def? != some y)

/-- An access to a slot or a flag names it by one of six pairs of
locals, at that pair's pcs. -/
def chkSlot (pc : Nat) (ins : Instr) : Bool :=
  match ins.ref? with
  | none => true
  | some r => !(r.name == "slot" || r.name == "cloex" || r.name == "resv") ||
      ((r == slotRef r.name "src" "i" && sSrc (rmap.φ pc)) ||
       (r == slotRef r.name "nt" "i" && sNt (rmap.φ pc)) ||
       (r == slotRef r.name "fdt" "i" && sFi (rmap.φ pc)) ||
       (r == slotRef r.name "fdt" "fd" && sFd (rmap.φ pc)) ||
       (r == slotRef r.name "fdt" "oldfd" && sOld (rmap.φ pc)) ||
       (r == slotRef r.name "fdt" "newfd" && sNew (rmap.φ pc)))

/-- An access to a count is the allocator's store of 1 to `nt`'s, or
is to `fdt`'s at the get or in the put's decrement, and is no store. -/
def chkRefs (pc : Nat) (ins : Instr) : Bool :=
  match ins.ref? with
  | none => true
  | some r => !(r.name == "refs") ||
      ((r == refsOf (.var "nt") && (rmap.φ pc == 10 || rmap.φ pc == 24) &&
          rmap.φ (pc + 1) == rmap.φ pc + 1 && Instr.isStoreOne ins) ||
       (r == refsOf (.var "fdt") &&
          (rmap.φ pc == 63 || rmap.φ pc == 421 || rmap.φ pc == 422 || rmap.φ pc == 425) &&
          !Instr.isStore ins))

def insCheck (pc : Nat) (ins : Instr) : Bool :=
  chkStore ins && chkCtx ins && chkWin inL "l" pc ins && chkWin inN "nt" pc ins &&
  chkWin inF "fdt" pc ins && chkSlot pc ins && chkRefs pc ins

/-- The check at one pc of the literal program. -/
def chkAt (p : Nat) : Bool :=
  match progCL[p]? with
  | some ins => insCheck p ins
  | none => true

/-- A chunk's check, run down the chunk (model/Trie.lean). -/
theorem all_chkAt (lo n : Nat)
    (h : seqAll (fun p ins => insCheck p ins) lo ((progCL.drop lo).take n) = true) :
    (List.range' lo n).all chkAt = true :=
  all_range'_seq (L := progCL) (f := fun p ins => insCheck p ins)
    (fun p a hc => by simp only [chkAt, hc]) (fun p hc => by simp only [chkAt, hc]) h

/-- A chunk: down the list, the pc map read from its trie
(fd_inv.lean's `rmap_eq`). -/
macro "chk_chunk" : tactic =>
  `(tactic| (refine all_chkAt _ _ ?_
             simp only [insCheck, chkWin, chkSlot, chkRefs, rmap_eq]
             decide +kernel))

/-! The check in chunks of a hundred pcs, each its own kernel
evaluation, as fd_inv.lean's simulation check; and as there, run
down the chunk with the pc map read from its trie, not by index
(367 s and 5.0 GB by index; PLAN.md, X7). -/

set_option maxRecDepth 100000 in
theorem chk0 : (List.range' 0 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem chk1 : (List.range' 100 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem chk2 : (List.range' 200 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem chk3 : (List.range' 300 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem chk4 : (List.range' 400 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem chk5 : (List.range' 500 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem chk6 : (List.range' 600 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem chk7 : (List.range' 700 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem chk8 : (List.range' 800 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem chk9 : (List.range' 900 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem chk10 : (List.range' 1000 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem chk11 : (List.range' 1100 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem chk12 : (List.range' 1200 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem chk13 : (List.range' 1300 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem chk14 : (List.range' 1400 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem chk15 : (List.range' 1500 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem chk16 : (List.range' 1600 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem chk17 : (List.range' 1700 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem chk18 : (List.range' 1800 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem chk19 : (List.range' 1900 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem chk20 : (List.range' 2000 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem chk21 : (List.range' 2100 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem chk22 : (List.range' 2200 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem chk23 : (List.range' 2300 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem chk24 : (List.range' 2400 57).all chkAt = true := by chk_chunk

set_option maxRecDepth 100000 in
theorem key (pc : Nat) (ins : Instr) (hins : progC[pc]? = some ins) : insCheck pc ins = true := by
  rw [progC_eq] at hins
  have hp : pc < 2457 := by
    have := (List.getElem?_eq_some_iff.1 hins).1
    have e : progCL.length = 2457 := by decide +kernel
    omega
  have hmem : ∀ lo len, lo ≤ pc → pc < lo + len → pc ∈ List.range' lo len := fun lo len h1 h2 =>
    List.mem_range'_1.2 ⟨h1, h2⟩
  have hc : chkAt pc = true := by
    by_cases h0 : pc < 100
    · exact List.all_eq_true.1 chk0 pc (hmem 0 100 (by omega) (by omega))
    by_cases h1 : pc < 200
    · exact List.all_eq_true.1 chk1 pc (hmem 100 100 (by omega) (by omega))
    by_cases h2 : pc < 300
    · exact List.all_eq_true.1 chk2 pc (hmem 200 100 (by omega) (by omega))
    by_cases h3 : pc < 400
    · exact List.all_eq_true.1 chk3 pc (hmem 300 100 (by omega) (by omega))
    by_cases h4 : pc < 500
    · exact List.all_eq_true.1 chk4 pc (hmem 400 100 (by omega) (by omega))
    by_cases h5 : pc < 600
    · exact List.all_eq_true.1 chk5 pc (hmem 500 100 (by omega) (by omega))
    by_cases h6 : pc < 700
    · exact List.all_eq_true.1 chk6 pc (hmem 600 100 (by omega) (by omega))
    by_cases h7 : pc < 800
    · exact List.all_eq_true.1 chk7 pc (hmem 700 100 (by omega) (by omega))
    by_cases h8 : pc < 900
    · exact List.all_eq_true.1 chk8 pc (hmem 800 100 (by omega) (by omega))
    by_cases h9 : pc < 1000
    · exact List.all_eq_true.1 chk9 pc (hmem 900 100 (by omega) (by omega))
    by_cases h10 : pc < 1100
    · exact List.all_eq_true.1 chk10 pc (hmem 1000 100 (by omega) (by omega))
    by_cases h11 : pc < 1200
    · exact List.all_eq_true.1 chk11 pc (hmem 1100 100 (by omega) (by omega))
    by_cases h12 : pc < 1300
    · exact List.all_eq_true.1 chk12 pc (hmem 1200 100 (by omega) (by omega))
    by_cases h13 : pc < 1400
    · exact List.all_eq_true.1 chk13 pc (hmem 1300 100 (by omega) (by omega))
    by_cases h14 : pc < 1500
    · exact List.all_eq_true.1 chk14 pc (hmem 1400 100 (by omega) (by omega))
    by_cases h15 : pc < 1600
    · exact List.all_eq_true.1 chk15 pc (hmem 1500 100 (by omega) (by omega))
    by_cases h16 : pc < 1700
    · exact List.all_eq_true.1 chk16 pc (hmem 1600 100 (by omega) (by omega))
    by_cases h17 : pc < 1800
    · exact List.all_eq_true.1 chk17 pc (hmem 1700 100 (by omega) (by omega))
    by_cases h18 : pc < 1900
    · exact List.all_eq_true.1 chk18 pc (hmem 1800 100 (by omega) (by omega))
    by_cases h19 : pc < 2000
    · exact List.all_eq_true.1 chk19 pc (hmem 1900 100 (by omega) (by omega))
    by_cases h20 : pc < 2100
    · exact List.all_eq_true.1 chk20 pc (hmem 2000 100 (by omega) (by omega))
    by_cases h21 : pc < 2200
    · exact List.all_eq_true.1 chk21 pc (hmem 2100 100 (by omega) (by omega))
    by_cases h22 : pc < 2300
    · exact List.all_eq_true.1 chk22 pc (hmem 2200 100 (by omega) (by omega))
    by_cases h23 : pc < 2400
    · exact List.all_eq_true.1 chk23 pc (hmem 2300 100 (by omega) (by omega))
    · exact List.all_eq_true.1 chk24 pc (hmem 2400 57 (by omega) (by omega))
  simpa [chkAt, hins] using hc

theorem key' {pc : Nat} {ins : Instr} (hins : progC[pc]? = some ins) :
    chkStore ins = true ∧ chkCtx ins = true ∧ chkWin inL "l" pc ins = true ∧
    chkWin inN "nt" pc ins = true ∧ chkWin inF "fdt" pc ins = true ∧ chkSlot pc ins = true ∧
    chkRefs pc ins = true := by
  have := key pc ins hins
  simp only [insCheck, Bool.and_eq_true] at this
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := this
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-! ## What the check says -/

theorem store_name {pc : Nat} {r : Ref} {e : Expr} (hins : progC[pc]? = some (Instr.store r e)) :
    r.name = "slot" ∨ r.name = "cloex" ∨ r.name = "resv" ∨ r.name = "refs" := by
  have h := (key' hins).1
  simpa [chkStore, or_assoc] using h

theorem no_ctx {pc : Nat} {ins : Instr} (hins : progC[pc]? = some ins) :
    (∀ a b, ins ≠ Instr.switch a b) ∧ (∀ t p, ins ≠ Instr.ctxinit t p) := by
  have h := (key' hins).2.1
  constructor
  · intro a b he; subst he; simp [chkCtx] at h
  · intro t p he; subst he; simp [chkCtx] at h

theorem win_keep {W : Nat → Bool} {y : String} {pc : Nat} {ins : Instr}
    (h : chkWin W y pc ins = true) (hin : W (rmap.φ pc) = true) (hd : ins.drains = false) :
    (∀ p ∈ ins.nextPcs pc, W (rmap.φ p) = true) ∧ ins.def? ≠ some y := by
  simp only [chkWin, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
  rcases h with (h | h) | h
  · rw [hin] at h; exact absurd h (by decide)
  · rw [hd] at h; exact absurd h (by decide)
  · exact ⟨fun p hp => List.all_eq_true.1 h.1 p hp, h.2⟩

/-- An access to a slot or a flag: the pair of locals and the pcs. -/
theorem slot_site {pc : Nat} {ins : Instr} {r : Ref} (hins : progC[pc]? = some ins)
    (hrf : ins.ref? = some r) (hn : r.name = "slot" ∨ r.name = "cloex" ∨ r.name = "resv") :
    (r = slotRef r.name "src" "i" ∧ sSrc (rmap.φ pc) = true) ∨
    (r = slotRef r.name "nt" "i" ∧ sNt (rmap.φ pc) = true) ∨
    (r = slotRef r.name "fdt" "i" ∧ sFi (rmap.φ pc) = true) ∨
    (r = slotRef r.name "fdt" "fd" ∧ sFd (rmap.φ pc) = true) ∨
    (r = slotRef r.name "fdt" "oldfd" ∧ sOld (rmap.φ pc) = true) ∨
    (r = slotRef r.name "fdt" "newfd" ∧ sNew (rmap.φ pc) = true) := by
  have h := (key' hins).2.2.2.2.2.1
  have hb : (r.name == "slot" || r.name == "cloex" || r.name == "resv") = true := by
    rcases hn with h' | h' | h' <;> simp [h']
  simp only [chkSlot, hrf, hb, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

theorem isStoreOne_eq {ins : Instr} (h : Instr.isStoreOne ins = true) :
    ∃ r, ins = Instr.store r (.lit 1) := by
  cases ins with
  | store r e => exact ⟨r, by simp only [Instr.isStoreOne, beq_iff_eq] at h; rw [h]⟩
  | _ => simp [Instr.isStoreOne] at h

theorem isStore_ne {ins : Instr} (h : Instr.isStore ins = false) : ∀ r e, ins ≠ Instr.store r e := by
  intro r e he; subst he; simp [Instr.isStore] at h

/-- An access to a count: the allocator's store, or the get's and the
put's on `fdt`. -/
theorem refs_site {pc : Nat} {ins : Instr} {r : Ref} (hins : progC[pc]? = some ins)
    (hrf : ins.ref? = some r) (hn : r.name = "refs") :
    (r = refsOf (.var "nt") ∧ (rmap.φ pc = 10 ∨ rmap.φ pc = 24) ∧ rmap.φ (pc + 1) = rmap.φ pc + 1 ∧
      ∃ r', ins = Instr.store r' (.lit 1)) ∨
    (r = refsOf (.var "fdt") ∧
      (rmap.φ pc = 63 ∨ rmap.φ pc = 421 ∨ rmap.φ pc = 422 ∨ rmap.φ pc = 425) ∧
      ∀ r' e, ins ≠ Instr.store r' e) := by
  have h := (key' hins).2.2.2.2.2.2
  have hb : (r.name == "refs") = true := by simp [hn]
  simp only [chkRefs, hrf, hb, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨h1, h2⟩, h3⟩
  · exact Or.inl ⟨h1, h2, h3, isStoreOne_eq h4⟩
  · refine Or.inr ⟨h1, ?_, isStore_ne h3⟩
    rcases h2 with ((h | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

/-! ## The footprint -/

/-- The tables whose slots and flags a CPU may have a store pending
to, by abstract pc and locals. -/
def ownA (c : Cpu) (t : Nat) : Prop :=
  (inL c.pc = true ∧ c.l "l" = t) ∨ (inN c.pc = true ∧ c.l "nt" = t) ∨ (inF c.pc = true ∧ c.l "fdt" = t)

/-- The same of a concrete CPU, through the pc map. -/
def own (c : Cpu) (t : Nat) : Prop :=
  (inL (rmap.φ c.pc) = true ∧ c.l "l" = t) ∨ (inN (rmap.φ c.pc) = true ∧ c.l "nt" = t) ∨
  (inF (rmap.φ c.pc) = true ∧ c.l "fdt" = t)

/-- The table `x` has one share, and CPU `j` holds one. -/
def Sole (s : Sys n) (j : Fin n) (x : Nat) : Prop :=
  1 ≤ x ∧ s.g "refs" x = 1 ∧ 1 ≤ (heldT (rmap.abs (s.cpu j))).count x

/-- The words the module stores plainly. -/
def protW (w : String) : Prop := w = "slot" ∨ w = "cloex" ∨ w = "resv" ∨ w = "refs"

/-- The words CPU `j`'s buffer may hold in state `s`: the slots and
flags of a table it owns, and the count of a table it alone shares. -/
def Pend (s : Sys n) (j : Fin n) (w : String) (x : Nat) : Prop :=
  ((w = "slot" ∨ w = "cloex" ∨ w = "resv") ∧ ∃ t, own (s.cpu j) t ∧ t * 1024 ≤ x ∧ x < t * 1024 + 1024) ∨
  (w = "refs" ∧ Sole s j x)

/-! ## Facts of the concrete program, through the refinement -/

theorem abs_pc {s a : Sys n} (hc : ∀ c, rmap.abs (s.cpu c) = rmap.proj (a.cpu c)) (c : Fin n) :
    (a.cpu c).pc = rmap.φ (s.cpu c).pc := by
  have := congrArg (fun q => q.pc) (hc c)
  simpa [RMap.abs, RMap.proj] using this.symm

theorem heldT_abs {s a : Sys n} (hc : ∀ c, rmap.abs (s.cpu c) = rmap.proj (a.cpu c)) (c : Fin n) :
    heldT (rmap.abs (s.cpu c)) = heldT (a.cpu c) := by
  rw [hc c]; exact heldT_proj _

theorem own_iff {s a : Sys n} (hc : ∀ c, rmap.abs (s.cpu c) = rmap.proj (a.cpu c)) (c : Fin n)
    (t : Nat) : own (s.cpu c) t ↔ ownA (a.cpu c) t := by
  unfold own ownA
  rw [abs_pc hc c, refines_local' hc c "l" rfl, refines_local' hc c "nt" rfl,
    refines_local' hc c "fdt" rfl]

/-- A CPU that owns a table has a stake in it. -/
theorem ownA_stake {c : Cpu} (hl : LocOK c) {t : Nat} (h : ownA c t) : stake c t := by
  rcases h with ⟨hp, e⟩ | ⟨hp, e⟩ | ⟨hp, e⟩
  · refine Or.inl ⟨?_, e⟩
    simp only [inL, decide_eq_true_eq] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact hold_hCp (by unfold hCp; omega)
    · exact hold_hIn (by unfold hIn; omega)
    · exact hold_hIn (by unfold hIn; omega)
    · exact hold_hLu (by unfold hLu; omega)
    · exact hold_hCl (by unfold hCl; omega)
    · exact hold_hDp (by unfold hDp; omega)
    · exact hold_hDp (by unfold hDp; omega)
    · exact hold_hDp (by unfold hDp; omega)
    · exact hold_hGc (by unfold hGc; omega)
    · exact hold_hSc (by unfold hSc; omega)
    · exact hold_hCe (by unfold hCe; omega)
    · exact hold_hR1 (by unfold hR1; omega)
    · exact hold_hR1 (by unfold hR1; omega)
    · exact hold_hR2 (by unfold hR2; omega)
    · exact hold_hR2 (by unfold hR2; omega)
    · exact hold_hCm (by unfold hCm; omega)
    · exact hold_hUr (by unfold hUr; omega)
    · exact hold_hLu (by unfold hLu; omega)
    · exact hold_hGc (by unfold hGc; omega)
    · exact hold_hSc (by unfold hSc; omega)
    · exact hold_hIn (by unfold hIn; omega)
    · exact hold_hIn (by unfold hIn; omega)
    · exact hold_hR1 (by unfold hR1; omega)
    · exact hold_hR1 (by unfold hR1; omega)
    · exact hold_hR1 (by unfold hR1; omega)
    · exact hold_hR1 (by unfold hR1; omega)
    · exact hold_hUr (by unfold hUr; omega)
    · exact hold_hUr (by unfold hUr; omega)
    · exact hold_hUr (by unfold hUr; omega)
    · exact hold_hCm (by unfold hCm; omega)
    · exact hold_hCm (by unfold hCm; omega)
  · simp only [inN, decide_eq_true_eq] at hp
    exact Or.inr (Or.inl ⟨⟨Or.inr (by omega), hl.ntNZ (by omega)⟩, e⟩)
  · simp only [inF, decide_eq_true_eq] at hp
    exact Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (by omega)), e⟩))

/-- No two CPUs own one table: `Inv.excl`, through the refinement. -/
theorem own_excl {s : Sys n} (hr : Reach progC (init n) s) {i j : Fin n} (hij : i ≠ j) {t : Nat}
    (hi : own (s.cpu i) t) (hj : own (s.cpu j) t) : False := by
  obtain ⟨a, hI, -, hc⟩ := refines hr
  exact hI.excl i j t hij (ownA_stake (hI.loc i) ((own_iff hc i t).1 hi))
    (ownA_stake (hI.loc j) ((own_iff hc j t).1 hj))

/-- An access to a slot or a flag is to a table its CPU owns, at an
index below FD_MAX. -/
theorem acc_slot {s : Sys n} (hr : Reach progC (init n) s) (k : Fin n) {ins : Instr} {r : Ref}
    (hins : progC[(s.cpu k).pc]? = some ins) (hrf : ins.ref? = some r)
    (hn : r.name = "slot" ∨ r.name = "cloex" ∨ r.name = "resv") :
    ∃ t i, own (s.cpu k) t ∧ i < 1024 ∧ r.eval (s.cpu k) = t * 1024 + i := by
  obtain ⟨a, hI, -, hc⟩ := refines hr
  have hl := hI.loc k
  have hpc := abs_pc hc k
  have fin : ∀ T I, r = slotRef r.name T I → rmap.keepL T = true → rmap.keepL I = true →
      ownA (a.cpu k) ((a.cpu k).l T) → (a.cpu k).l I < 1024 →
      ∃ t i, own (s.cpu k) t ∧ i < 1024 ∧ r.eval (s.cpu k) = t * 1024 + i := by
    intro T I hr' hT hI' ho hb
    refine ⟨(s.cpu k).l T, (s.cpu k).l I, ?_, ?_, ?_⟩
    · rw [own_iff hc, refines_local' hc k T hT]; exact ho
    · rw [refines_local' hc k I hI']; exact hb
    · rw [hr']; exact slotRef_eval _ _ _ _
  rcases slot_site hins hrf hn with ⟨e, hp⟩ | ⟨e, hp⟩ | ⟨e, hp⟩ | ⟨e, hp⟩ | ⟨e, hp⟩ | ⟨e, hp⟩
  · rw [← hpc] at hp; simp only [sSrc, decide_eq_true_eq] at hp
    refine fin "src" "i" e rfl rfl (Or.inl ⟨?_, hl.lSrc (by omega)⟩) (hl.iCp2 (by omega))
    simp only [inL, decide_eq_true_eq]; omega
  · rw [← hpc] at hp; simp only [sNt, decide_eq_true_eq] at hp
    refine fin "nt" "i" e rfl rfl (Or.inr (Or.inl ⟨?_, rfl⟩)) (hl.iCp2 (by omega))
    simp only [inN, decide_eq_true_eq]; omega
  · rw [← hpc] at hp; simp only [sFi, decide_eq_true_eq] at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp | hp
    · refine fin "fdt" "i" e rfl rfl (Or.inl ⟨?_, hl.lIn (by omega)⟩) (hl.iIn2 (by omega))
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "i" e rfl rfl (Or.inl ⟨?_, hl.lCe (by omega)⟩) (hl.iCe2 (by omega))
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "i" e rfl rfl (Or.inr (Or.inr ⟨?_, rfl⟩)) (hl.iTd2 (by omega))
      simp only [inF, decide_eq_true_eq]; omega
    · refine fin "fdt" "i" e rfl rfl (Or.inl ⟨?_, hl.lR1 (by omega)⟩) (hl.iR1b (by omega))
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "i" e rfl rfl (Or.inl ⟨?_, hl.lR2 (by omega)⟩) (hl.iR2b (by omega))
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "i" e rfl rfl (Or.inl ⟨?_, hl.lIn (by omega)⟩) (hl.iIn2 (by omega))
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "i" e rfl rfl (Or.inl ⟨?_, hl.lR1 (by omega)⟩) (hl.iR1b (by omega))
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "i" e rfl rfl (Or.inl ⟨?_, hl.lR1 (by omega)⟩) (hl.iR1b (by omega))
      simp only [inL, decide_eq_true_eq]; omega
  · rw [← hpc] at hp; simp only [sFd, decide_eq_true_eq] at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · refine fin "fdt" "fd" e rfl rfl (Or.inl ⟨?_, hl.lLu (by omega)⟩) (hl.fdLu (by omega))
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "fd" e rfl rfl (Or.inl ⟨?_, hl.lCl (by omega)⟩) (hl.fdCl (by omega))
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "fd" e rfl rfl (Or.inl ⟨?_, hl.lGc (by omega)⟩) (hl.fdGc (by omega))
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "fd" e rfl rfl (Or.inl ⟨?_, hl.lSc (by omega)⟩) (hl.fdSc (by omega))
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "fd" e rfl rfl (Or.inl ⟨?_, hl.lCm (by omega)⟩)
        (by have := hl.fdRa (by omega); have := hl.raB (by omega); omega)
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "fd" e rfl rfl (Or.inl ⟨?_, hl.lUr (by omega)⟩)
        (by have := hl.fdRa (by omega); have := hl.raB (by omega); omega)
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "fd" e rfl rfl (Or.inl ⟨?_, hl.lLu (by omega)⟩)
        (hl.fdLu (by omega))
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "fd" e rfl rfl (Or.inl ⟨?_, hl.lGc (by omega)⟩)
        (hl.fdGc (by omega))
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "fd" e rfl rfl (Or.inl ⟨?_, hl.lSc (by omega)⟩)
        (hl.fdSc (by omega))
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "fd" e rfl rfl (Or.inl ⟨?_, hl.lCm (by omega)⟩)
        (by have := hl.fdRa (by omega); have := hl.raB (by omega); omega)
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "fd" e rfl rfl (Or.inl ⟨?_, hl.lUr (by omega)⟩)
        (by have := hl.fdRa (by omega); have := hl.raB (by omega); omega)
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "fd" e rfl rfl (Or.inl ⟨?_, hl.lUr (by omega)⟩)
        (by have := hl.fdRa (by omega); have := hl.raB (by omega); omega)
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "fd" e rfl rfl (Or.inl ⟨?_, hl.lCm (by omega)⟩)
        (by have := hl.fdRb (by omega); have := hl.rbB (by omega); omega)
      simp only [inL, decide_eq_true_eq]; omega
    · refine fin "fdt" "fd" e rfl rfl (Or.inl ⟨?_, hl.lUr (by omega)⟩)
        (by have := hl.fdRb (by omega); have := hl.rbB (by omega); omega)
      simp only [inL, decide_eq_true_eq]; omega
  · rw [← hpc] at hp; simp only [sOld, decide_eq_true_eq] at hp
    refine fin "fdt" "oldfd" e rfl rfl (Or.inl ⟨?_, hl.lDp (by omega)⟩) (hl.fdDp (by omega)).1
    simp only [inL, decide_eq_true_eq]; omega
  · rw [← hpc] at hp; simp only [sNew, decide_eq_true_eq] at hp
    refine fin "fdt" "newfd" e rfl rfl (Or.inl ⟨?_, hl.lDp (by omega)⟩) (hl.fdDp (by omega)).2
    simp only [inL, decide_eq_true_eq]; omega

/-- A window's owner still owns its table after an instruction that
does not drain. -/
theorem own_keep {s : Sys n} (k : Fin n) (v : Nat) {ins : Instr}
    (hins : progC[(s.cpu k).pc]? = some ins) (hd : ins.drains = false) {t : Nat}
    (h : own (s.cpu k) t) : own ((step progC s k v).cpu k) t := by
  have hs := (no_ctx hins).1
  have hpc := step_pc_mem (prog := progC) s k v hins hs
  obtain ⟨-, -, hL, hN, hF, -, -⟩ := key' hins
  rcases h with ⟨hp, e⟩ | ⟨hp, e⟩ | ⟨hp, e⟩
  · obtain ⟨h1, h2⟩ := win_keep hL hp hd
    exact Or.inl ⟨h1 _ hpc, by rw [step_keeps_local progC s k v hins hs h2]; exact e⟩
  · obtain ⟨h1, h2⟩ := win_keep hN hp hd
    exact Or.inr (Or.inl ⟨h1 _ hpc, by rw [step_keeps_local progC s k v hins hs h2]; exact e⟩)
  · obtain ⟨h1, h2⟩ := win_keep hF hp hd
    exact Or.inr (Or.inr ⟨h1 _ hpc, by rw [step_keeps_local progC s k v hins hs h2]; exact e⟩)

/-- An access to a table's count is the allocator's store to a table
whose count is zero, or is by a CPU that holds a share of the table. -/
theorem refs_acc {s : Sys n} (hr : Reach progC (init n) s) (k : Fin n) {ins : Instr} {r : Ref}
    (hins : progC[(s.cpu k).pc]? = some ins) (hrf : ins.ref? = some r) (hn : r.name = "refs") :
    s.g "refs" (r.eval (s.cpu k)) = 0 ∨
    1 ≤ (heldT (rmap.abs (s.cpu k))).count (r.eval (s.cpu k)) := by
  obtain ⟨a, hI, hw, hc⟩ := refines hr
  have hl := hI.loc k
  have hpc := abs_pc hc k
  rcases refs_site hins hrf hn with ⟨e, hp, -, -⟩ | ⟨e, hp, -⟩
  · left
    have ev : r.eval (s.cpu k) = (a.cpu k).l "nt" := by
      rw [e]; exact refines_local' hc k "nt" rfl
    rw [ev, hw "refs" _ rfl]
    rw [← hpc] at hp
    exact ((hI.glob k).alT (by unfold allocWin; omega)).2.1
  · right
    have ev : r.eval (s.cpu k) = (a.cpu k).l "fdt" := by
      rw [e]; exact refines_local' hc k "fdt" rfl
    rw [ev, heldT_abs hc k]
    rw [← hpc] at hp
    rcases hp with hp | hp
    · rw [hl.fdtSh hp]; exact count_tab (by omega)
    · rw [hl.fdtPt (by omega)]
      apply count_pos_of_mem
      have hnd : ¬ ptDropped (a.cpu k) := by unfold ptDropped; omega
      simp [heldT, hnd]

/-- Two CPUs cannot each hold a share of a table whose count is one. -/
theorem two_holders {s : Sys n} (hr : Reach progC (init n) s) {i j : Fin n} (hij : i ≠ j) {x : Nat}
    (h1 : 1 ≤ x) (hrefs : s.g "refs" x = 1) (hi : 1 ≤ (heldT (rmap.abs (s.cpu i))).count x)
    (hj : 1 ≤ (heldT (rmap.abs (s.cpu j))).count x) : False := by
  obtain ⟨a, hI, hw, hc⟩ := refines hr
  rw [heldT_abs hc] at hi hj
  have := hI.refs_ge2 h1 hij
  rw [← hw "refs" x rfl, hrefs] at this
  omega

/-- A table just made is its maker's: at the two pcs after the
allocator's count store. -/
theorem held_new {c : Cpu} (h : c.pc = 11 ∨ c.pc = 25) : c.l "nt" ∈ heldT c := by
  rcases h with h | h <;> simp [heldT, h]

/-- After the allocator's count store the table is its maker's alone. -/
theorem sole_stored {s : Sys n} (hr : Reach progC (init n) s) (k : Fin n) (v : Nat) {r : Ref}
    {e : Expr} (hins : progC[(s.cpu k).pc]? = some (Instr.store r e)) (hn : r.name = "refs") :
    Sole (step progC s k v) k (r.eval (s.cpu k)) := by
  obtain ⟨a, hI, hw, hc⟩ := refines hr
  have hl := hI.loc k
  have hpc := abs_pc hc k
  rcases refs_site hins rfl hn with ⟨er, hp, hnext, r', hst⟩ | ⟨-, -, hns⟩
  · have ee : e = .lit 1 := by injection hst
    have ev : r.eval (s.cpu k) = (s.cpu k).l "nt" := by rw [er]; rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [ev, refines_local' hc k "nt" rfl]
      have := hl.ntNZ (by rw [hpc]; omega)
      omega
    · rw [step_store s k v hins, ee]
      simp [Store.set_def, hn, Expr.eval]
    · rw [step_store s k v hins, ev]
      simp only [upd_same]
      apply count_pos_of_mem
      exact held_new (c := rmap.abs { s.cpu k with pc := (s.cpu k).pc + 1 })
        (by show rmap.φ ((s.cpu k).pc + 1) = 11 ∨ rmap.φ ((s.cpu k).pc + 1) = 25; omega)
  · exact absurd rfl (hns r e)

/-- The sole holder stays the sole holder across its own instructions
that do not drain: its count is the table's whole count, which only a
read-modify-write moves. -/
theorem sole_own {s : Sys n} (hr : Reach progC (init n) s) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : progC[(s.cpu k).pc]? = some ins) (hd : ins.drains = false) {x : Nat}
    (h : Sole s k x) : Sole (step progC s k v) k x := by
  obtain ⟨h1, hrefs, hcnt⟩ := h
  have hr' : Reach progC (init n) (step progC s k v) := Reach.next k v hr
  obtain ⟨a, hI, hw, hc⟩ := refines hr
  obtain ⟨a', hI', hw', hc'⟩ := refines hr'
  have hrefs' : (step progC s k v).g "refs" x = 1 := by
    by_cases hx : ∃ r e, ins = Instr.store r e ∧ r.name = "refs" ∧ r.eval (s.cpu k) = x
    · obtain ⟨r, e, rfl, hn, ev⟩ := hx
      rcases refs_site hins rfl hn with ⟨-, -, -, r', hst⟩ | ⟨-, -, hns⟩
      · have ee : e = .lit 1 := by injection hst
        rw [step_store s k v hins, ee]
        simp [Store.set_def, hn, ev, Expr.eval]
      · exact absurd rfl (hns r e)
    · rw [step_g_frame progC s k v hins (fun r hwr hh => hx ?_), hrefs]
      obtain ⟨e, rfl⟩ := Instr.wref_plain hwr hd
      exact ⟨r, e, rfl, hh.1.symm, hh.2.symm⟩
  have hbox' : (step progC s k v).g "box" 0 = s.g "box" 0 := by
    apply step_g_frame progC s k v hins
    intro r hwr hh
    obtain ⟨e, rfl⟩ := Instr.wref_plain hwr hd
    rcases store_name hins with h | h | h | h <;> rw [h] at hh <;> exact absurd hh.1 (by decide)
  refine ⟨h1, hrefs', ?_⟩
  rw [heldT_abs hc k] at hcnt
  rw [heldT_abs hc' k]
  have e := hI.tcount x h1
  have e' := hI'.tcount x h1
  rw [← hw "refs" x rfl, hrefs] at e
  rw [← hw' "refs" x rfl, hrefs', ← hw' "box" 0 rfl, hbox', hw "box" 0 rfl] at e'
  have hge := cpuSum_ge a.cpu (fun c => (heldT c).count x) k
  have hbox : a.g "box" 0 ≠ x := by
    intro hb; simp only [hb, ite_true] at e; omega
  simp only [hbox, ite_false] at e e'
  apply Classical.byContradiction
  intro hz
  have hall : ∀ c, (heldT (a'.cpu c)).count x = 0 := by
    intro c
    by_cases hck : c = k
    · rw [hck]; omega
    · have hsame : heldT (a'.cpu c) = heldT (a.cpu c) := by
        rw [← heldT_abs hc' c, ← heldT_abs hc c, step_cpu_ne s k c v hck]
      rw [hsame]
      have := cpuSum_ge2 a.cpu (fun c => (heldT c).count x) hck
      omega
  have := cpuSum_eq_zero (cpu := a'.cpu) (h := fun c => (heldT c).count x) hall
  omega

/-- No other CPU's step moves a sole holder's count: one that wrote
it would hold a share too. -/
theorem sole_other {s : Sys n} (hr : Reach progC (init n) s) {k j : Fin n} (hjk : j ≠ k) (v : Nat)
    {x : Nat} (h : Sole s j x) : Sole (step progC s k v) j x := by
  obtain ⟨h1, hrefs, hcnt⟩ := h
  refine ⟨h1, ?_, by rw [step_cpu_ne s k j v hjk]; exact hcnt⟩
  rcases hins : progC[(s.cpu k).pc]? with _ | ins
  · rw [step_none hins]; exact hrefs
  · rw [step_g_frame progC s k v hins (fun r hwr hh => ?_), hrefs]
    rcases refs_acc hr k hins (Instr.wref_ref hwr) hh.1.symm with h0 | hc1
    · rw [← hh.2, hrefs] at h0; omega
    · rw [← hh.2] at hc1
      exact two_holders hr hjk h1 hrefs hcnt hc1

/-- The footprint discipline of model/DRF.lean holds of the program. -/
theorem footprint : Footprint (n := n) progC protW Pend where
  plain := fun _ _ _ h => store_name h
  pendProt := fun _ _ _ _ h => by
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  noSwitch := fun _ _ _ a b h => absurd rfl ((no_ctx h).1 a b)
  keepOwn := fun s hr k v ins hins hdr w x hp => by
    rcases hp with ⟨hw, t, ho, h1, h2⟩ | ⟨hw, hsole⟩
    · exact Or.inl ⟨hw, t, own_keep k v hins hdr ho, h1, h2⟩
    · exact Or.inr ⟨hw, sole_own hr k v hins hdr hsole⟩
  keepOther := fun s hr k j v hjk w x hp => by
    rcases hp with ⟨hw, t, ho, h1, h2⟩ | ⟨hw, hsole⟩
    · refine Or.inl ⟨hw, t, ?_, h1, h2⟩
      rw [step_cpu_ne s k j v hjk]; exact ho
    · exact Or.inr ⟨hw, sole_other hr hjk v hsole⟩
  stored := fun s hr k v r e hins => by
    rcases store_name hins with hn | hn | hn | hn
    · obtain ⟨t, i, ho, hi, ev⟩ := acc_slot hr k hins rfl (Or.inl hn)
      exact Or.inl ⟨Or.inl hn, t, own_keep k v hins rfl ho, by omega, by omega⟩
    · obtain ⟨t, i, ho, hi, ev⟩ := acc_slot hr k hins rfl (Or.inr (Or.inl hn))
      exact Or.inl ⟨Or.inr (Or.inl hn), t, own_keep k v hins rfl ho, by omega, by omega⟩
    · obtain ⟨t, i, ho, hi, ev⟩ := acc_slot hr k hins rfl (Or.inr (Or.inr hn))
      exact Or.inl ⟨Or.inr (Or.inr hn), t, own_keep k v hins rfl ho, by omega, by omega⟩
    · exact Or.inr ⟨hn, sole_stored hr k v hins hn⟩
  apartPend := fun s hr i j hij w x hi hj => by
    rcases hi with ⟨hwi, t, hoi, a1, a2⟩ | ⟨hwi, hsi⟩ <;>
      rcases hj with ⟨hwj, t', hoj, b1, b2⟩ | ⟨hwj, hsj⟩
    · have : t = t' := by omega
      subst this; exact own_excl hr hij hoi hoj
    · subst hwj; rcases hwi with h | h | h <;> exact absurd h (by decide)
    · subst hwi; rcases hwj with h | h | h <;> exact absurd h (by decide)
    · exact two_holders hr hij hsi.1 hsi.2.1 hsi.2.2 hsj.2.2
  apartAcc := fun s hr i j hij ins r hins hrf _ hp => by
    rcases hp with ⟨hw, t', hoj, b1, b2⟩ | ⟨hw, hsj⟩
    · obtain ⟨t, idx, hoi, hidx, ev⟩ := acc_slot hr i hins hrf hw
      rw [ev] at b1 b2
      have : t = t' := by omega
      subst this; exact own_excl hr hij hoi hoj
    · rcases refs_acc hr i hins hrf hw with h0 | h1
      · rw [hsj.2.1] at h0; omega
      · exact two_holders hr hij hsj.1 hsj.2.1 h1 hsj.2.2

/-! ## The theorems -/

/-- Every state the program reaches under TSO has, with its store
buffers drained, a state the program reaches under SC. -/
theorem fd_tso {T : SysT n} (h : ReachT progC (initT n) T) : Reach progC (init n) T.view :=
  (drf_tso_foot footprint h).1

/-- A store pending to a slot, a flag or a mark is to a table its CPU
has a stake in: its lock, its copy into it, or its teardown. No other CPU
has one (`Inv.excl`; `teardown_alone_tso`). -/
theorem slot_pending_tso {T : SysT n} (h : ReachT progC (initT n) T) (j : Fin n)
    (e : String × Nat × Nat) (he : e ∈ T.buf j) (hn : e.1 = "slot" ∨ e.1 = "cloex" ∨ e.1 = "resv") :
    ∃ t, stake (rmap.abs (T.cpu j)) t ∧ t * 1024 ≤ e.2.1 ∧ e.2.1 < t * 1024 + 1024 := by
  obtain ⟨hr, hb⟩ := drf_tso_foot footprint h
  obtain ⟨a, hI, -, hc⟩ := refines hr
  rcases hb j e he with ⟨-, t, ho, h1, h2⟩ | ⟨hw, -⟩
  · refine ⟨t, ?_, h1, h2⟩
    have hc' : rmap.abs (T.cpu j) = rmap.proj (a.cpu j) := hc j
    rw [hc', stake_proj]
    exact ownA_stake (hI.loc j) ((own_iff hc j t).1 ho)
  · rcases hn with h' | h' | h' <;> rw [hw] at h' <;> exact absurd h' (by decide)

/-- A store pending to a table's count is to a table whose only share
is its CPU's: no other CPU holds one and it is not in the box. -/
theorem count_pending_tso {T : SysT n} (h : ReachT progC (initT n) T) (j : Fin n)
    (e : String × Nat × Nat) (he : e ∈ T.buf j) (hn : e.1 = "refs") :
    T.view.g "refs" e.2.1 = 1 ∧ T.view.g "box" 0 ≠ e.2.1 ∧
    ∀ c, c ≠ j → (heldT (rmap.abs (T.cpu c))).count e.2.1 = 0 := by
  obtain ⟨hr, hb⟩ := drf_tso_foot footprint h
  rcases hb j e he with ⟨hw, -⟩ | ⟨-, h1, hrefs, hcnt⟩
  · rcases hw with h' | h' | h' <;> rw [hn] at h' <;> exact absurd h' (by decide)
  · have e' := table_count hr e.2.1 h1
    rw [hrefs] at e'
    have hge := cpuSum_ge T.view.cpu (fun c => (heldT (rmap.abs c)).count e.2.1) j
    have hj : 1 ≤ (heldT (rmap.abs (T.view.cpu j))).count e.2.1 := hcnt
    refine ⟨hrefs, fun hbx => ?_, fun c hcj => ?_⟩
    · simp only [hbx, ite_true] at e'; omega
    · have := cpuSum_ge2 T.view.cpu (fun c => (heldT (rmap.abs c)).count e.2.1) hcj
      have hbz : (if T.view.g "box" 0 = e.2.1 then 1 else 0) ≥ 0 := Nat.zero_le _
      have hc0 : (heldT (rmap.abs (T.view.cpu c))).count e.2.1 = 0 := by omega
      exact hc0

/-- A word the module does not store plainly is in memory as the view
has it. -/
theorem unprot_tso {T : SysT n} (h : ReachT progC (initT n) T) {w : String} (hw : ¬ protW w)
    (x : Nat) : T.view.g w x = T.g w x := by
  obtain ⟨-, hb⟩ := drf_tso_foot footprint h
  simp only [SysT.view_g]
  apply drainAll_at
  intro j e he ⟨h1, _⟩
  exact hw (h1 ▸ footprint.pendProt _ _ _ _ (hb j e he))

/-- The open-file count under TSO: the count in memory is the slots
naming the file, pending stores applied, plus the references held. -/
theorem open_file_count_tso {T : SysT n} (h : ReachT progC (initT n) T) (x : Nat) (hx : 1 ≤ x) :
    T.g "fcnt" x = countBelow T.view.g "slot" x SB +
      cpuSum T.cpu (fun c => (heldF (rmap.abs c)).count x) := by
  rw [← unprot_tso h (by unfold protW; decide) x]
  exact open_file_count (fd_tso h) x hx

/-- A file whose count in memory is zero is named by no slot, pending
stores applied, and held by no CPU. -/
theorem freed_unnamed_tso {T : SysT n} (h : ReachT progC (initT n) T) (x : Nat) (hx : 1 ≤ x)
    (hz : T.g "fcnt" x = 0) :
    (∀ j, j < SB → T.view.g "slot" j ≠ x) ∧ ∀ c, x ∉ heldF (rmap.abs (T.cpu c)) :=
  freed_unnamed (fd_tso h) x hx (by rw [unprot_tso h (by unfold protW; decide) x]; exact hz)

/-- While a slot names a file, pending stores applied, the file's
count in memory is not zero. -/
theorem named_live_tso {T : SysT n} (h : ReachT progC (initT n) T) (x : Nat) (hx : 1 ≤ x) (j : Nat)
    (hj : j < SB) (hs : T.view.g "slot" j = x) : 1 ≤ T.g "fcnt" x := by
  rw [← unprot_tso h (by unfold protW; decide) x]
  exact named_live (fd_tso h) x hx j hj hs

/-- Every file_get under TSO is of a file whose count in memory is
not zero. -/
theorem get_live_tso {T : SysT n} (h : ReachT progC (initT n) T) (c : Fin n)
    (hp : (rmap.abs (T.cpu c)).pc = 44 ∨ (rmap.abs (T.cpu c)).pc = 141 ∨
      (rmap.abs (T.cpu c)).pc = 209)
    (hf : (T.cpu c).l "f" ≠ 0) : 1 ≤ T.g "fcnt" ((T.cpu c).l "f") := by
  rw [← unprot_tso h (by unfold protW; decide) _]
  exact get_live (fd_tso h) c hp hf

/-- The share count under TSO, of the view: a table's count is the
shares held and the one in the box (the box is in memory as it is). -/
theorem table_count_tso {T : SysT n} (h : ReachT progC (initT n) T) (t : Nat) (ht : 1 ≤ t) :
    T.view.g "refs" t = (if T.g "box" 0 = t then 1 else 0) +
      cpuSum T.cpu (fun c => (heldT (rmap.abs c)).count t) := by
  rw [← unprot_tso h (by unfold protW; decide) 0]
  exact table_count (fd_tso h) t ht

/-- The teardown under TSO is alone: no other CPU holds a share of
the table, has a stake in it, or can take it from the box. -/
theorem teardown_alone_tso {T : SysT n} (h : ReachT progC (initT n) T) (c : Fin n) (t : Nat)
    (ht : tearing (rmap.abs (T.cpu c))) (et : (T.cpu c).l "fdt" = t) :
    T.g "box" 0 ≠ t ∧ ∀ c', c' ≠ c →
      (heldT (rmap.abs (T.cpu c'))).count t = 0 ∧ ¬ stake (rmap.abs (T.cpu c')) t := by
  rw [← unprot_tso h (by unfold protW; decide) 0]
  exact teardown_alone (fd_tso h) c t ht et

/-- A reserved slot is empty, of the view. -/
theorem reserved_empty_tso {T : SysT n} (h : ReachT progC (initT n) T) (a : Nat)
    (hr : T.view.g "resv" a ≠ 0) : T.view.g "slot" a = 0 :=
  reserved_empty (fd_tso h) a hr

/-- A slot's mark is the number of CPUs holding it reserved, at most
one, of the view. -/
theorem reserved_count_tso {T : SysT n} (h : ReachT progC (initT n) T) (a : Nat) :
    T.view.g "resv" a = cpuSum T.view.cpu (fun c => (heldR (rmap.abs c)).count a) ∧
      T.view.g "resv" a ≤ 1 :=
  reserved_count (fd_tso h) a

/-- A reserved slot is one CPU's, of the view. -/
theorem reserved_alone_tso {T : SysT n} (h : ReachT progC (initT n) T) (a : Nat) {c c' : Fin n}
    (hne : c ≠ c') (hc : a ∈ heldR (rmap.abs (T.view.cpu c))) :
    a ∉ heldR (rmap.abs (T.view.cpu c')) ∧ (heldR (rmap.abs (T.view.cpu c))).count a = 1 ∧
      T.view.g "resv" a = 1 :=
  reserved_alone (fd_tso h) a hne hc

/-- A reserved slot is not handed out again, of the view. -/
theorem handout_unreserved_tso {T : SysT n} (h : ReachT progC (initT n) T) (c : Fin n) :
    (((rmap.abs (T.view.cpu c)).pc = 107 ∨ (rmap.abs (T.view.cpu c)).pc = 296 ∨
        (rmap.abs (T.view.cpu c)).pc = 327) →
      T.view.g "resv" ((T.view.cpu c).l "fdt" * 1024 + (T.view.cpu c).l "i") = 0) ∧
    ((rmap.abs (T.view.cpu c)).pc = 210 →
      T.view.g "resv" ((T.view.cpu c).l "fdt" * 1024 + (T.view.cpu c).l "newfd") = 0) :=
  handout_unreserved (fd_tso h) c

/-- A reserved slot is not seen by a get, of the view. -/
theorem reserved_unseen_tso {T : SysT n} (h : ReachT progC (initT n) T) (c : Fin n)
    (hp : (rmap.abs (T.view.cpu c)).pc = 140 ∨ (rmap.abs (T.view.cpu c)).pc = 141)
    (hr : T.view.g "resv" ((T.view.cpu c).l "fdt" * 1024 + (T.view.cpu c).l "fd") ≠ 0) :
    (T.view.cpu c).l "f" = 0 :=
  reserved_unseen (fd_tso h) c hp hr

/-! No `sorry` beneath the theorems. -/

/-- info: 'Files.Fd.fd_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fd_tso
/-- info: 'Files.Fd.slot_pending_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slot_pending_tso
/-- info: 'Files.Fd.count_pending_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count_pending_tso
/-- info: 'Files.Fd.open_file_count_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms open_file_count_tso
/-- info: 'Files.Fd.teardown_alone_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms teardown_alone_tso

end Files.Fd
