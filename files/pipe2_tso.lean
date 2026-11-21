-- Copyright 2026 Pebblebed Management Company, LLC.
import files.pipe2_wakeup
import model.DRF

/-!
# files/pipe2_tso.lean

The pipe's second program (files/pipe2.lean) under x86-TSO (PLAN.md,
"Memory model"; model/DRF.lean), as files/pipe_tso.lean is the
first program's. files/pipe2_lock.lean to files/pipe2_wakeup.lean
prove its theorems under the sequentially consistent semantics, of
`prog`, the program over the locks' specification. This module applies
the data-race-freedom theorem's footprint form to `prog`, so that what
is proved under SC holds of every state the program reaches under TSO,
up to the store buffers. It is of `prog`, not of the program with the
locks' real bodies.

Stored plainly (`protW`): a pipe's `head`, `len`, `rtot`, `wtot`,
`readers`, `writers`, `rhead` and `rcnt` (`cellW`), its `ring` and
`hist`, its records' `rlen` and `rfill` (at `p * PIPE_RECS + slot`),
and a caller's `rbuf`, `ubuf` and `wbuf` (at `id * CHUNK + i`).
Everything else is written by read-modify-writes, which drain: the
sequence words `rseq` and `wseq`, the count of ends gone `closed` (the
maker sets it to 0 by an exchange, pc 18), the allocator's `plive`,
the boxes, the `owner` words of both of a pipe's locks (`p` and the
call mutex `p + NP`), `current` and `state`. Those words are outside
the footprint, so the waits' unlocked loads of the sequence words need
nothing, and `unprot_tso` says memory has them as the view does.

The footprint of a CPU (`Pend`) has three parts:

* in a section of a pipe's lock (`holding`, pipe2_lock.lean's: from
  the won exchange to the release), the cells, ring, history and
  records (`cell`) of the pipe its `l` names; a section is left only
  by the release's exchange and is entered only by the acquire's
  (`chkHold`, a check of the text; the ghost `l := p` before a release
  keeps `l`, which is `p` there), and two holders of one lock are one
  CPU (`mutex_l`);
* always, the CPU's own three buffers, at `id * CHUNK`. The file
  reader (op 5) holds the call mutex across its peek and its commit,
  but between them touches only its own `rbuf` (the load at 166) and
  `ubuf` (the store at 167); the write stores `wbuf` at 222 outside
  any lock; the socket read stores `rbuf` at 597 inside its section.
  None of them needs the call mutex: the buffers are the CPU's own;
* the cells of a pipe the CPU is alone with (`Sole`): out of every
  section, the pipe allocated and in no box, no other CPU with a stake
  in it, and the pipe either with an end open or being made by this
  CPU (pcs 10 to 18). This is the maker's stores (head, len, rhead,
  rcnt, rtot, readers, writers at 10 to 17), pending until its
  exchange of `closed` (pc 18) drains them; the footprint is kept past
  it, until the CPU's next read-modify-write, as a fact of the state.
  Two CPUs are not alone with one pipe (`two_sole`), and nobody else
  can come to have a stake in it (`flow`).

`flow`: after any CPU's step, a pipe it has a stake in (pipe2_life.lean's
`view`) is one it had a stake in before, or the one in a box, or one
that was not allocated. It is a check of the text (`fwdOK`) with a
case each for the fourteen pcs where a role comes from a box, a claim,
a branch's condition or `LocOK` (`flowExc`).

Every access to a stored word is to the cells of the pipe its `p`
names in a section, to the cells of `np` at the maker's stores and
load (pcs 10 to 17), or to the CPU's own buffer at its six sites
(`acc_site`, from `accOK`). A record's slot is below PIPE_RECS at each
of its fourteen accesses (`slot_lt`: the slot is a remainder by
PIPE_RECS, by pipe2_ring.lean's and pipe2_wake.lean's facts, or the
oldest slot of a pipe that is clean there, `clean_here`), and the
buffers' indices are below CHUNK by pipe2_ring.lean's `SecOK`. So an
accessor has a stake in the pipe (`acc_stake`), which keeps
footprints, and a footprint and another CPU's access, apart. The
program's text is checked once, by `tso_table` (652 instructions,
one kernel evaluation).

What is proved, for every TSO-reachable state `T` of any number of
CPUs:

* `pipe_tso`: `T.view`, the state with every store buffer drained, is
  reachable under SC, so every theorem of pipe2_safe.lean,
  pipe2_bytes.lean and pipe2_wakeup.lean transfers to it; the pcs and
  locals are `T`'s own.
* `pending_tso`: what a store buffer holds, as above.
* `unprot_tso`: a word not stored plainly is in memory as the view
  has it.
* `touch_live_tso`, `free_alone_tso`, `no_lost_wakeup_reader_tso`,
  `no_lost_wakeup_writer_tso`, `no_lost_wakeup_fault_tso`: those
  theorems with the words read through read-modify-writes (`plive`,
  `closed`, the boxes, the sequence words) taken from memory, and the
  stored words from the view.

What it rests on beyond pipe2_wakeup.lean: both locks by their
specification (an acquire is a compare-and-swap, a release an
exchange, both draining); the allocator's claim and free are a
compare-and-swap and an exchange on `plive`, so the free drains the
freer's buffer; one thread per CPU, no preemption inside a section,
and the C compiler, as in model/DRF.lean.
-/

set_option warningAsError true

namespace Files.Pipe2
open Model Model.Wait Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat} {s : Sys n}

/-! ## The words stored plainly -/

/-- A pipe's cells that are stored plainly, by the pipe's name: its
indices, counts, the proof's two totals, its oldest record and count
of records. -/
def cellW (w : String) : Bool :=
  ["head", "len", "rtot", "wtot", "readers", "writers", "rhead", "rcnt"].contains w

/-- A pipe's records, at `p * PIPE_RECS + slot`. -/
def recW (w : String) : Bool := w == "rlen" || w == "rfill"

/-- A caller's own buffers, at `id * CHUNK + i`. -/
def bufB (w : String) : Bool := w == "rbuf" || w == "ubuf" || w == "wbuf"

/-- Every word the program stores plainly. -/
def protB (w : String) : Bool := cellW w || w == "ring" || w == "hist" || recW w || bufB w

def protW (w : String) : Prop := protB w = true

def bufP (w : String) : Prop := w = "rbuf" ∨ w = "ubuf" ∨ w = "wbuf"

/-- A cell of pipe `P`. -/
def cell (P : Nat) (w : String) (x : Nat) : Prop :=
  (cellW w = true ∧ x = P) ∨ (w = "ring" ∧ x / 4096 = P) ∨ (w = "hist" ∧ x % 3 = P) ∨
  ((w = "rlen" ∨ w = "rfill") ∧ x / 16 = P)

/-! ## What a CPU has of a pipe, as a list -/

/-- The five roles of `view`, by pc. -/
def roles (pc : Nat) : List Src := [rEd pc, wEd pc, cLd pc, fRd pc, mKd pc]

/-- The local a role's value is read from (it is that local's value
or 0). -/
def Src.main : Src → Option String
  | .zero => none
  | .v x => some x
  | .vIf _ _ x => some x
  | .vUnless _ _ x => some x

/-- After instruction `ins` at `pc`, role `b` holds 0 or a value some
role held before: the local it reads is kept and was a role, or it
is the role it was with its locals kept, or it is assigned from a
local that was a role, or assigned 0. -/
def fwdOK (ins : Instr) (pc : Nat) (b : Src) : Bool :=
  match b.main with
  | none => true
  | some x =>
    (ins.def? != some x && (roles pc).contains (.v x)) ||
    (b.reads.all (fun y => ins.def? != some y) && (roles pc).contains b) ||
    (match ins with
     | .assign y (.var z) => y == x && (roles pc).contains (.v z)
     | .assign y (.lit 0) => y == x
     | _ => false)

/-- The pcs whose step makes a role by more than `fwdOK` sees: the
allocator's claim and its tests, the boxes' takes and the tests of
their offers, the hand-overs from an end to a closer, the closers'
tests of `rdr` and of their count, and their stores, past which the
end they closed is 0 by `LocOK`. Each has a case below. -/
def flowExc (pc : Nat) : Bool :=
  [7, 8, 9, 29, 36, 42, 49, 451, 462, 464, 475, 483, 499, 507].contains pc

/-! ## The table -/

/-- Every plain store is to a word of `protB`, and there is no context
operation. -/
def chkStore (ins : Instr) : Bool :=
  match ins with
  | .store r _ => protB r.name
  | .switch .. => false
  | .ctxinit .. => false
  | _ => true

/-- A section is left only by a draining instruction and its lock's
local is kept in it (the ghost `l := p` before a release, where `l` is
`p`, keeps it); the exchange's test of a won lock falls into the
section and of a lost one out of it; outside a section, a step that
does not drain does not enter one. Dead pcs aside. -/
def chkHold (pc : Nat) (ins : Instr) : Bool :=
  deadPc pc || ((!heldPc pc || ins.drains || ((succs pc ins).all heldPc &&
      (ins.def? != some "l" || decide (ins = .assign "l" (.var "p"))))) &&
  (!testPc pc || (decide (ins = testIns pc) && heldPc (pc + 1) && !heldPc (pc + 3) &&
    !testPc (pc + 3))) &&
  (heldPc pc || testPc pc || ins.drains || (succs pc ins).all (fun q => !heldPc q && !testPc q)))

/-- The local naming a record's slot at the pc of its access. -/
def slotOf (pc : Nat) : String :=
  if pc = 265 ∨ pc = 361 ∨ (427 ≤ pc ∧ pc ≤ 429) then "lt"
  else if pc = 279 ∨ pc = 280 ∨ pc = 433 ∨ pc = 434 then "ns"
  else "rh"

/-- The pcs that access a record. -/
def slotPc (pc : Nat) : Bool :=
  [97, 186, 192, 265, 279, 280, 361, 427, 428, 429, 433, 434, 586, 602].contains pc

/-- A reference to a cell, the ring, the history or a record of the
pipe `p` names. -/
def pAcc (pc : Nat) (r : Ref) : Bool :=
  (cellW r.name && r.idx == some (.var "p")) ||
  (r.name == "ring" && (match r.idx with
    | some (.add (.mul (.var "p") (.sym _ 4096)) (.mod _ (.sym _ 4096))) => true
    | _ => false)) ||
  (r.name == "hist" && (match r.idx with
    | some (.add (.mul _ (.lit 3)) (.var "p")) => true
    | _ => false)) ||
  (recW r.name && slotPc pc &&
    r.idx == some (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var (slotOf pc))))

/-- Every access to a word stored plainly: a cell, the ring, the
history or a record of `p` in a section, a cell of `np` at the maker's
stores and load, or a caller's own buffer at its six sites. -/
def accOK (pc : Nat) (ins : Instr) : Bool :=
  match ins.ref? with
  | none => true
  | some r => !protB r.name ||
      (pAcc pc r && heldPc pc) ||
      (cellW r.name && r.idx == some (.var "np") && decide (10 ≤ pc ∧ pc ≤ 17)) ||
      (r == rbufOf (v "i") && pc == 109) || (r == rbufOf (v "j") && pc == 166) ||
      (r == ubufOf (.add (v "pos") (v "j")) && pc == 167) ||
      (r == wbufOf (v "i") && pc == 222) ||
      (r == wbufOf (.add (v "done") (v "i")) && pc == 419) ||
      (r == rbufOf (.add (v "got") (v "i")) && pc == 597)

/-- The words of the lifetime that are not a pipe's (the allocator's
and the boxes') are written at seven pcs. -/
def chkLife (pc : Nat) (ins : Instr) : Bool :=
  match ins.wref? with
  | none => true
  | some r => !(r.name == "plive" || r.name == "boxr" || r.name == "boxw") ||
      [8, 28, 36, 41, 49, 476, 508].contains pc

/-- A step makes no role but from a role, outside `flowExc`. -/
def chkFlow (pc : Nat) (ins : Instr) : Bool :=
  flowExc pc || deadPc pc || dead2Pc pc ||
    (succs pc ins).all (fun q => (roles q).all (fwdOK ins pc))

/-- The maker's stores and load go to the next pc and keep `np`. -/
def chkMk (pc : Nat) (ins : Instr) : Bool :=
  !inR [(10, 17)] pc || (ins.def? != some "np" && succs pc ins == [pc + 1])

def tsoOK (pc : Nat) (ins : Instr) : Bool :=
  chkStore ins && chkHold pc ins && accOK pc ins && chkLife pc ins && chkFlow pc ins &&
    chkMk pc ins

set_option maxRecDepth 100000 in
theorem tso_table : allPcs prog tsoOK = true := by decide +kernel

/-! ## What the table says -/

theorem tso_at {pc : Nat} {ins : Instr} (h : prog[pc]? = some ins) :
    chkStore ins = true ∧ chkHold pc ins = true ∧ accOK pc ins = true ∧ chkLife pc ins = true ∧
      chkFlow pc ins = true ∧ chkMk pc ins = true := by
  have := allPcs_at tso_table h
  simp only [tsoOK, Bool.and_eq_true] at this
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := this
  exact ⟨a, b, c, d, e, f⟩

theorem no_ctx {pc : Nat} {ins : Instr} (h : prog[pc]? = some ins) :
    (∀ a b, ins ≠ Instr.switch a b) ∧ (∀ t p, ins ≠ Instr.ctxinit t p) := by
  have := (tso_at h).1
  constructor
  · rintro a b rfl; simp [chkStore] at this
  · rintro t p rfl; simp [chkStore] at this

theorem store_prot {pc : Nat} {r : Ref} {e : Expr} (h : prog[pc]? = some (Instr.store r e)) :
    protW r.name := by
  have := (tso_at h).1
  simpa [chkStore, protW] using this

/-! ## No role is made from nothing -/

theorem stake_iff (c : Cpu) (x : Nat) :
    (view c).stake x ↔ x ≠ 0 ∧ ∃ a ∈ roles c.pc, a.eval c = x := by
  simp [View.stake, view, roles]

theorem Src.eval_main {a : Src} {x : String} (h : a.main = some x) (c : Cpu) :
    a.eval c = 0 ∨ a.eval c = c.l x := by
  cases a with
  | zero => simp [Src.main] at h
  | v y => simp only [Src.main, Option.some.injEq] at h; subst h; exact Or.inr rfl
  | vIf g gv y =>
    simp only [Src.main, Option.some.injEq] at h; subst h
    simp only [Src.eval]; split
    · exact Or.inr rfl
    · exact Or.inl rfl
  | vUnless g gv y =>
    simp only [Src.main, Option.some.injEq] at h; subst h
    simp only [Src.eval]; split
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem fwd_one {g : Store} {c : Cpu} {v : Nat} {ins : Instr} {b : Src}
    (h : fwdOK ins c.pc b = true) :
    b.eval (execInstr g c v ins).2 = 0 ∨
      ∃ a ∈ roles c.pc, a.eval c = b.eval (execInstr g c v ins).2 := by
  unfold fwdOK at h
  rcases hm : b.main with _ | x
  · left; cases b <;> simp_all [Src.main, Src.eval]
  · rw [hm] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem,
      List.all_eq_true] at h
    rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | h3
    · rcases Src.eval_main hm (execInstr g c v ins).2 with e | e
      · exact Or.inl e
      · right; refine ⟨.v x, h2, ?_⟩; rw [e, exec_keeps g c v h1]; rfl
    · right
      exact ⟨b, h2, (Src.eval_keep b (fun y hy => exec_keeps g c v (h1 y hy))).symm⟩
    · cases ins with
      | assign y e =>
        cases e with
        | var z =>
          simp only [beq_iff_eq, Bool.and_eq_true, List.contains_iff_mem] at h3
          obtain ⟨rfl, hz⟩ := h3
          rcases Src.eval_main hm (execInstr g c v (.assign y (.var z))).2 with e | e
          · exact Or.inl e
          · right; refine ⟨.v z, hz, ?_⟩; rw [e]; simp [execInstr, Src.eval, Expr.eval]
        | lit k =>
          cases k with
          | zero =>
            simp only [beq_iff_eq] at h3
            subst h3
            rcases Src.eval_main hm (execInstr g c v (.assign y (.lit 0))).2 with e | e
            · exact Or.inl e
            · left; rw [e]; simp [execInstr, Expr.eval]
          | succ _ => simp at h3
        | _ => simp at h3
      | _ => simp at h3

set_option hygiene false in
/-- A step at a pc of `flowExc`, by its instruction and `k`'s facts. -/
macro "flow_hand " hp:ident pn:ident : tactic =>
  `(tactic| (
    have hinsN := $pn
    rw [← $hp] at hinsN
    rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)] at hx
    open_k $hp
    simp only [upd_same] at hx
    simp [View.stake, view, rEd, wEd, cLd, fRd, mKd, inR, Src.eval, execInstr, $hp:ident,
      upd_apply, Expr.eval, Cond.eval, *] at hx ⊢
    first | omega | (split at hx <;> omega) | skip))

set_option hygiene false in
/-- The same at a branch, split on its condition. -/
macro "flow_handb " hp:ident pn:ident cnd:term : tactic =>
  `(tactic| (
    have hinsN := $pn
    rw [← $hp] at hinsN
    rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)] at hx
    open_k $hp
    simp only [upd_same] at hx
    by_cases hcnd : $cnd
    all_goals
      simp [View.stake, view, rEd, wEd, cLd, fRd, mKd, inR, Src.eval, execInstr, $hp:ident,
        upd_apply, Expr.eval, Cond.eval, *] at hx ⊢
    all_goals first | omega | (split at hx <;> omega) | skip))

/-- **A role is made only from a role, a box or a claim.** After any
step, a pipe a CPU has a stake in is one it had a stake in before, or
the one in a box, or one that was not allocated. -/
theorem flow (h : J s) (hI : Inv s) (k : Fin n) (v : Nat) {x : Nat}
    (hx : (view ((step prog s k v).cpu k)).stake x) :
    (view (s.cpu k)).stake x ∨ s.g "boxr" 0 = x ∨ s.g "boxw" 0 = x ∨ s.g "plive" x = 0 := by
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · rw [step_none hins] at hx; exact Or.inl hx
  obtain ⟨hs, hc⟩ := no_ctx hins
  obtain ⟨-, -, -, -, hf, -⟩ := tso_at hins
  by_cases he : flowExc (s.cpu k).pc = true
  · have : (s.cpu k).pc = 7 ∨ (s.cpu k).pc = 8 ∨ (s.cpu k).pc = 9 ∨ (s.cpu k).pc = 29 ∨
        (s.cpu k).pc = 36 ∨ (s.cpu k).pc = 42 ∨ (s.cpu k).pc = 49 ∨ (s.cpu k).pc = 451 ∨
        (s.cpu k).pc = 462 ∨ (s.cpu k).pc = 464 ∨ (s.cpu k).pc = 475 ∨ (s.cpu k).pc = 483 ∨
        (s.cpu k).pc = 499 ∨ (s.cpu k).pc = 507 := by
      simpa [flowExc] using he
    rcases this with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · flow_handb hp p7 ((s.cpu k).l "np" ≠ 0)
    · flow_hand hp p8
      obtain ⟨h0, h1 | h1⟩ := hx
      · omega
      · split at h1
        · subst h1; right; right; right; assumption
        · omega
    · flow_handb hp p9 ((s.cpu k).l "ok" = 0)
    · flow_handb hp p29 ((s.cpu k).l "bx" = 0)
    · flow_hand hp p36
    · flow_handb hp p42 ((s.cpu k).l "bx" = 0)
    · flow_hand hp p49
    · flow_hand hp p451
    · flow_handb hp p462 ((s.cpu k).l "rdr" ≠ 0)
    · flow_hand hp p464
    · flow_handb hp p475 ((s.cpu k).l "o" = 1)
    · flow_hand hp p483
    · flow_hand hp p499
    · flow_handb hp p507 ((s.cpu k).l "o" = 1)
  · rw [Model.step_exec prog s k v hins hs hc] at hx
    simp only [upd_same] at hx
    left
    have hal : deadPc (s.cpu k).pc = false := (hI.cpu k).alive
    have hal2 : dead2Pc (s.cpu k).pc = false := (h.loc k).alive2
    simp only [Bool.not_eq_true] at he
    simp only [chkFlow, he, hal, hal2, Bool.false_or] at hf
    have hq := List.all_eq_true.1 hf _ (exec_pc_succs s.g (s.cpu k) v ins)
    rw [stake_iff] at hx ⊢
    obtain ⟨hx0, b, hb, ev⟩ := hx
    rcases fwd_one (List.all_eq_true.1 hq b hb) with e | ⟨a, ha, e⟩
    · exact absurd (e.symm.trans ev).symm hx0
    · exact ⟨hx0, a, ha, e.trans ev⟩

/-! ## The windows -/

set_option maxRecDepth 100000 in
theorem hold_tab : ∀ pc, pc < 660 → (heldPc pc || testPc pc) = true → stkP pc = true := by
  decide +kernel

theorem hold_lt {pc : Nat} (h : (heldPc pc || testPc pc) = true) : pc < 660 := by
  simp only [heldPc, testPc, inR, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- A CPU in a section has a stake in the pipe its `l` names. -/
theorem hold_stake (hI : Inv s) (hJ : J s) {c : Fin n} (h : holding (s.cpu c)) :
    (view (s.cpu c)).stake ((s.cpu c).l "l") := by
  have hb : (heldPc (s.cpu c).pc || testPc (s.cpu c).pc) = true := by
    rcases h with h | ⟨h, -⟩ <;> simp [h]
  have hlp : lpPc (s.cpu c).pc = true := by
    rcases h with h | ⟨h, -⟩
    · exact held_lp h
    · exact test_lp h
  rw [(hI.cpu c).lp hlp]
  exact stkP_stake (hJ.loc c) (hold_tab _ (hold_lt hb) hb)

theorem hold_parts {pc : Nat} {ins : Instr} (h : chkHold pc ins = true) (hal : deadPc pc = false) :
    (heldPc pc = true → ins.drains = false →
      (∀ q ∈ succs pc ins, heldPc q = true) ∧
        (ins.def? ≠ some "l" ∨ ins = .assign "l" (.var "p"))) ∧
    (testPc pc = true → ins = testIns pc ∧ heldPc (pc + 1) = true ∧ heldPc (pc + 3) = false ∧
      testPc (pc + 3) = false) ∧
    (heldPc pc = false → testPc pc = false → ins.drains = false →
      ∀ q ∈ succs pc ins, heldPc q = false ∧ testPc q = false) := by
  simp only [chkHold, hal, Bool.false_or] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun hp hd => ?_, fun hp => ?_, fun hp ht hd => ?_⟩
  · simp only [hp, hd, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
      bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq] at h1
    exact h1
  · simp only [hp, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h2
    exact ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩
  · simp only [hp, ht, hd, Bool.false_or, List.all_eq_true, Bool.and_eq_true,
      Bool.not_eq_true'] at h3
    exact h3

/-- A section is kept by a step that does not drain, and so is its
lock's local. -/
theorem hold_keep (hI : Inv s) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : prog[(s.cpu k).pc]? = some ins) (hd : ins.drains = false) (h : holding (s.cpu k)) :
    holding ((step prog s k v).cpu k) ∧ ((step prog s k v).cpu k).l "l" = (s.cpu k).l "l" := by
  obtain ⟨hs, hc⟩ := no_ctx hins
  obtain ⟨hp1, hp2, -⟩ := hold_parts (tso_at hins).2.1 (hI.cpu k).alive
  rw [Model.step_exec prog s k v hins hs hc]
  simp only [upd_same]
  rcases h with hh | ⟨ht, ho⟩
  · obtain ⟨hq, hl⟩ := hp1 hh hd
    refine ⟨Or.inl (hq _ (exec_pc_succs _ _ v ins)), ?_⟩
    rcases hl with hl | rfl
    · exact exec_keeps _ _ v hl
    · rw [(hI.cpu k).lp (held_lp hh)]
      simp [execInstr, Expr.eval]
  · obtain ⟨rfl, h1, -, -⟩ := hp2 ht
    refine ⟨Or.inl ?_, rfl⟩
    simpa [execInstr, testIns, Cond.eval, Expr.eval, ho] using h1

/-- And no section is entered by one. -/
theorem nohold_keep (hI : Inv s) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : prog[(s.cpu k).pc]? = some ins) (hd : ins.drains = false) (h : ¬ holding (s.cpu k)) :
    ¬ holding ((step prog s k v).cpu k) := by
  obtain ⟨hs, hc⟩ := no_ctx hins
  obtain ⟨-, hp2, hp3⟩ := hold_parts (tso_at hins).2.1 (hI.cpu k).alive
  rw [Model.step_exec prog s k v hins hs hc]
  simp only [upd_same]
  have hh : heldPc (s.cpu k).pc = false := by
    cases e : heldPc (s.cpu k).pc
    · rfl
    · exact absurd (Or.inl e) h
  cases et : testPc (s.cpu k).pc
  · obtain ⟨q1, q2⟩ := hp3 hh et hd _ (exec_pc_succs _ _ v ins)
    rintro (e | ⟨e, -⟩)
    · rw [q1] at e; cases e
    · rw [q2] at e; cases e
  · obtain ⟨rfl, -, h3, h4⟩ := hp2 et
    have ho : (s.cpu k).l "old" ≠ 0 := fun e => h (Or.inr ⟨et, e⟩)
    have hpc : (execInstr s.g (s.cpu k) v (testIns (s.cpu k).pc)).2.pc = (s.cpu k).pc + 3 := by
      simp [execInstr, testIns, Cond.eval, Expr.eval, ho]
    rintro (e | ⟨e, -⟩)
    · rw [hpc, h3] at e; cases e
    · rw [hpc, h4] at e; cases e

/-! ## Where the plainly stored words are accessed -/

/-- A record's slot is below PIPE_RECS at each access: a remainder by
it, or the oldest slot of a pipe that is clean there. -/
theorem slot_lt (hr : Reach prog (init n) s) (k : Fin n) (hsl : slotPc (s.cpu k).pc = true) :
    (s.cpu k).l (slotOf (s.cpu k).pc) < 16 := by
  obtain ⟨hI, hJ, hD, hR, hW⟩ := all4_reach hr
  have sk := hR.sec k
  have wk := hW.cpu k
  have : (s.cpu k).pc = 97 ∨ (s.cpu k).pc = 186 ∨ (s.cpu k).pc = 192 ∨ (s.cpu k).pc = 265 ∨
      (s.cpu k).pc = 279 ∨ (s.cpu k).pc = 280 ∨ (s.cpu k).pc = 361 ∨ (s.cpu k).pc = 427 ∨
      (s.cpu k).pc = 428 ∨ (s.cpu k).pc = 429 ∨ (s.cpu k).pc = 433 ∨ (s.cpu k).pc = 434 ∨
      (s.cpu k).pc = 586 ∨ (s.cpu k).pc = 602 := by
    simpa [slotPc] using hsl
  rcases this with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp <;>
    rw [hp]
  · have hcl := clean_here hI hJ hR hD k (by rw [hp]; decide) (by simp [dirtyOn, inR, hp])
    show (s.cpu k).l "rh" < 16
    rw [sk.k3 (by rw [hp]; decide)]; exact hcl.2.2.2.2.1
  · have hcl := clean_here hI hJ hR hD k (by rw [hp]; decide) (by simp [dirtyOn, inR, hp])
    show (s.cpu k).l "rh" < 16
    rw [sk.c1 (by rw [hp]; decide)]; exact hcl.2.2.2.2.1
  · exact sk.c15 (by rw [hp]; decide)
  · show (s.cpu k).l "lt" < 16
    rw [wk.wf12 (by rw [hp]; decide)]; exact Nat.mod_lt _ (by decide)
  · show (s.cpu k).l "ns" < 16
    rw [sk.v4 (by rw [hp]; decide)]; exact Nat.mod_lt _ (by decide)
  · show (s.cpu k).l "ns" < 16
    rw [sk.v4 (by rw [hp]; decide)]; exact Nat.mod_lt _ (by decide)
  · show (s.cpu k).l "lt" < 16
    rw [sk.w17 (by rw [hp]; decide)]; exact Nat.mod_lt _ (by decide)
  · show (s.cpu k).l "lt" < 16
    rw [(sk.w20 (by rw [hp]; decide) (sk.w40 (by rw [hp]; decide)).1).1.2]
    exact Nat.mod_lt _ (by decide)
  · show (s.cpu k).l "lt" < 16
    rw [(sk.w20 (by rw [hp]; decide) (sk.w41 (by rw [hp]; decide)).1.1).1.2]
    exact Nat.mod_lt _ (by decide)
  · show (s.cpu k).l "lt" < 16
    rw [(sk.w20 (by rw [hp]; decide) (sk.w42 (by rw [hp]; decide)).1).1.2]
    exact Nat.mod_lt _ (by decide)
  · show (s.cpu k).l "ns" < 16
    rw [sk.w46 (by rw [hp]; decide)]; exact Nat.mod_lt _ (by decide)
  · show (s.cpu k).l "ns" < 16
    rw [sk.w46 (by rw [hp]; decide)]; exact Nat.mod_lt _ (by decide)
  · have hcl := clean_here hI hJ hR hD k (by rw [hp]; decide) (by simp [dirtyOn, inR, hp])
    show (s.cpu k).l "rh" < 16
    rw [sk.s9 (by rw [hp]; decide)]; exact hcl.2.2.2.2.1
  · exact sk.s31 (by rw [hp]; decide)

theorem pAcc_cell {pc : Nat} {r : Ref} (h : pAcc pc r = true) (c : Cpu) (hp : c.l "p" ≤ 2)
    (hsl : slotPc pc = true → c.l (slotOf pc) < 16) :
    cell (c.l "p") r.name (r.eval c) := by
  simp only [pAcc, recW, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨⟨h1, h3⟩, h2⟩
  · exact Or.inl ⟨h1, by simp [Ref.eval, h2, Expr.eval]⟩
  · refine Or.inr (Or.inl ⟨h1, ?_⟩)
    split at h2
    · rename_i heq
      simp only [Ref.eval, heq, Expr.eval]; omega
    · cases h2
  · refine Or.inr (Or.inr (Or.inl ⟨h1, ?_⟩))
    split at h2
    · rename_i heq
      simp only [Ref.eval, heq, Expr.eval]; omega
    · cases h2
  · refine Or.inr (Or.inr (Or.inr ⟨h1, ?_⟩))
    have := hsl h3
    simp only [Ref.eval, h2, Expr.eval]; omega

/-- Every access to a word stored plainly: to its pipe's cells in a
section, to the pipe being made at the maker's stores, or to the CPU's
own buffer. -/
theorem acc_site (hr : Reach prog (init n) s) (k : Fin n) {ins : Instr} {r : Ref}
    (hins : prog[(s.cpu k).pc]? = some ins) (hrf : ins.ref? = some r) (hp : protW r.name) :
    (holding (s.cpu k) ∧ cell ((s.cpu k).l "l") r.name (r.eval (s.cpu k))) ∨
    (inR [(10, 17)] (s.cpu k).pc = true ∧ cell ((s.cpu k).l "np") r.name (r.eval (s.cpu k))) ∨
    (bufP r.name ∧ r.eval (s.cpu k) / 8192 = (s.cpu k).id) := by
  obtain ⟨hI, -, hD, hR, -⟩ := all4_reach hr
  have ha := (tso_at hins).2.2.1
  have hpb : protB r.name = true := hp
  simp only [accOK, hrf, hpb, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at ha
  have sk := hR.sec k
  have hpl : (s.cpu k).l "p" ≤ 2 := hD.loc k "p" (by simp [idLocals])
  rcases ha with (((((((⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) |
    ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
  · left
    refine ⟨Or.inl h2, ?_⟩
    rw [(hI.cpu k).lp (held_lp h2)]
    exact pAcc_cell h1 _ hpl (slot_lt hr k)
  · right; left
    refine ⟨by simp [inR]; omega, Or.inl ⟨h1, by simp [Ref.eval, h2, Expr.eval]⟩⟩
  · right; right
    subst h1
    have a := sk.k12 (by simp [h2, inR])
    have b := sk.k9 (by simp [h2, inR])
    have c := sk.f10 (by simp [h2, inR])
    have d := sk.f4 (by simp [h2, inR])
    refine ⟨Or.inl rfl, ?_⟩
    simp only [rbufOf, v, CHUNK, Ref.eval_at, Expr.eval]
    omega
  · right; right
    subst h1
    have a := sk.o2 (by simp [h2, inR])
    have a5 := sk.a5 (by simp [h2, inR])
    have b := sk.a1 (by simp [h2, inR]) a5
    have c := sk.f10 (by simp [h2, inR])
    have d := sk.f4 (by simp [h2, inR])
    refine ⟨Or.inl rfl, ?_⟩
    simp only [rbufOf, v, CHUNK, Ref.eval_at, Expr.eval]
    omega
  · right; right
    subst h1
    have a := sk.o2 (by simp [h2, inR])
    have a5 := sk.a5 (by simp [h2, inR])
    have b := sk.a1 (by simp [h2, inR]) a5
    have c := sk.f10 (by simp [h2, inR])
    have d := sk.f2 (by simp [h2, inR])
    refine ⟨Or.inr (Or.inl rfl), ?_⟩
    simp only [ubufOf, v, CHUNK, Ref.eval_at, Expr.eval]
    omega
  · right; right
    subst h1
    have a := sk.w1 (by simp [h2, inR])
    have c := sk.w0 (by simp [h2, inR])
    refine ⟨Or.inr (Or.inr rfl), ?_⟩
    simp only [wbufOf, v, CHUNK, Ref.eval_at, Expr.eval]
    omega
  · right; right
    subst h1
    have a := sk.w30 (by simp [h2, inR])
    have b := sk.w26 (by simp [h2, inR])
    have b6 := sk.w6 (by simp [h2, inR])
    have c := sk.w0 (by simp [h2, inR])
    refine ⟨Or.inr (Or.inr rfl), ?_⟩
    simp only [wbufOf, v, CHUNK, Ref.eval_at, Expr.eval]
    omega
  · right; right
    subst h1
    have a := sk.s18 (by simp [h2, inR])
    have b := sk.s13 (by simp [h2, inR])
    have b3 := sk.s3 (by simp [h2, inR])
    have c := sk.s1 (by simp [h2, inR])
    refine ⟨Or.inl rfl, ?_⟩
    simp only [rbufOf, v, CHUNK, Ref.eval_at, Expr.eval]
    omega

/-! ## The footprint -/

theorem cell_inj {P Q : Nat} {w : String} {x : Nat} (h1 : cell P w x) (h2 : cell Q w x) :
    P = Q := by
  rcases h1 with ⟨a1, e1⟩ | ⟨a1, e1⟩ | ⟨a1, e1⟩ | ⟨a1 | a1, e1⟩ <;>
    rcases h2 with ⟨a2, e2⟩ | ⟨a2, e2⟩ | ⟨a2, e2⟩ | ⟨a2 | a2, e2⟩ <;>
    first
      | omega
      | (subst a1; simp [cellW] at a2)
      | (subst a2; simp [cellW] at a1)

theorem cell_not_buf {P : Nat} {w : String} {x : Nat} (h : cell P w x) : ¬ bufP w := by
  rintro (e | e | e) <;> subst e <;>
    rcases h with ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a | a, -⟩ <;> simp [cellW] at a

theorem cell_prot {P : Nat} {w : String} {x : Nat} (h : cell P w x) : protW w := by
  rcases h with ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a | a, -⟩
  · simp [protW, protB, a]
  · subst a; show protB "ring" = true; decide
  · subst a; show protB "hist" = true; decide
  · subst a; show protB "rlen" = true; decide
  · subst a; show protB "rfill" = true; decide

theorem buf_prot {w : String} (h : bufP w) : protW w := by
  rcases h with rfl | rfl | rfl
  · show protB "rbuf" = true; decide
  · show protB "ubuf" = true; decide
  · show protB "wbuf" = true; decide

/-- The pipe CPU `j` is alone with while the maker's stores may be in
its buffer: it is out of every section, the pipe is allocated, no box
holds an end of it and no other CPU has a stake in it, and it has an
end or is being made by `j`. -/
structure Sole (s : Sys n) (j : Fin n) (P : Nat) : Prop where
  nz : P ≠ 0
  free : ¬ holding (s.cpu j)
  live : s.g "plive" P = 1
  br : s.g "boxr" 0 ≠ P
  bw : s.g "boxw" 0 ≠ P
  alone : ∀ c, c ≠ j → ¬ (view (s.cpu c)).stake P
  made : 1 ≤ s.g "readers" P + s.g "writers" P ∨
    (inR [(10, 18)] (s.cpu j).pc = true ∧ (s.cpu j).l "np" = P)

/-- The words CPU `j`'s buffer may hold in state `s`: in a section, its
pipe's cells; always, its own three buffers; and the cells of a pipe
it is alone with. -/
def Pend (s : Sys n) (j : Fin n) (w : String) (x : Nat) : Prop :=
  (holding (s.cpu j) ∧ cell ((s.cpu j).l "l") w x) ∨
  (bufP w ∧ x / 8192 = (s.cpu j).id) ∨
  (∃ P, Sole s j P ∧ cell P w x)

theorem mk_in {pc : Nat} (h : inR [(10, 17)] pc = true) : inR [(10, 18)] pc = true := by
  simp only [inR, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true,
    decide_eq_true_eq] at h ⊢
  omega

theorem mk_mkr {c : Cpu} (h : inR [(10, 18)] c.pc = true) : (view c).mkr = c.l "np" := by
  have : 10 ≤ c.pc ∧ c.pc ≤ 18 := by simpa [inR] using h
  have h9 : inR [(9, 9)] c.pc = false := by simp [inR]; omega
  simp [view, mKd, h9, h, Src.eval]

theorem mk_stake (hJ : J s) {c : Fin n} (h : inR [(10, 18)] (s.cpu c).pc = true) :
    (view (s.cpu c)).stake ((s.cpu c).l "np") := by
  have : 10 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 18 := by simpa [inR] using h
  refine ⟨(hJ.loc c).npnz (by simp [npnzPc, inR]; omega), ?_⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (mk_mkr h))))

theorem mk_free {c : Cpu} (h : inR [(10, 18)] c.pc = true) : ¬ holding c := by
  have : 10 ≤ c.pc ∧ c.pc ≤ 18 := by simpa [inR] using h
  rintro (e | ⟨e, -⟩) <;> simp [heldPc, testPc, inR] at e <;> omega

/-- Whoever accesses a cell of a pipe has a stake in it. -/
theorem acc_stake (hr : Reach prog (init n) s) (k : Fin n) {ins : Instr} {r : Ref}
    (hins : prog[(s.cpu k).pc]? = some ins) (hrf : ins.ref? = some r) {P : Nat}
    (hc : cell P r.name (r.eval (s.cpu k))) : (view (s.cpu k)).stake P := by
  obtain ⟨hI, hJ, -, -, -⟩ := all4_reach hr
  rcases acc_site hr k hins hrf (cell_prot hc) with ⟨hh, hc'⟩ | ⟨hm, hc'⟩ | ⟨hb, -⟩
  · rw [cell_inj hc hc']; exact hold_stake hI hJ hh
  · rw [cell_inj hc hc']; exact mk_stake hJ (mk_in hm)
  · exact absurd hb (cell_not_buf hc)

/-- Two CPUs are not both alone with one pipe: nobody would have a
stake in it, and then it has no end and is not being made. -/
theorem two_sole (hJ : J s) {i j : Fin n} (hij : i ≠ j) {P : Nat} (hi : Sole s i P)
    (hj : Sole s j P) : False := by
  have hno : ∀ c, ¬ (view (s.cpu c)).stake P := fun c => by
    by_cases hc : c = i
    · rw [hc]; exact hj.alone i hij
    · exact hi.alone c hc
  rcases hi.made with hm | ⟨hm, e⟩
  · have hmk : ∀ c, (view (s.cpu c)).mkr ≠ P := fun c e =>
      hno c ⟨hi.nz, Or.inr (Or.inr (Or.inr (Or.inr e)))⟩
    have h1 := hJ.cntR P hi.nz hi.live hmk
    have h2 := hJ.cntW P hi.nz hi.live hmk
    have z1 : cpuSum s.cpu (fun c => if (view c).r = P then 1 else 0) = 0 :=
      cpuSum_eq_zero (fun c => by
        have : (view (s.cpu c)).r ≠ P := fun e => hno c ⟨hi.nz, Or.inl e⟩
        simp [this])
    have z2 : cpuSum s.cpu (fun c => if (view c).w = P then 1 else 0) = 0 :=
      cpuSum_eq_zero (fun c => by
        have : (view (s.cpu c)).w ≠ P := fun e => hno c ⟨hi.nz, Or.inr (Or.inl e)⟩
        simp [this])
    simp only [z1, z2, hi.br, hi.bw, ite_false] at h1 h2
    omega
  · exact hno i (e ▸ mk_stake hJ hm)

/-! ## The footprint's steps -/

theorem nprot {w : String} (hw : w = "plive" ∨ w = "boxr" ∨ w = "boxw") : ¬ protW w := by
  rcases hw with rfl | rfl | rfl <;> simp [protW, protB, cellW, recW, bufB]

/-- A step that does not drain writes only words stored plainly. -/
theorem plain_frame (k : Fin n) (v : Nat) {ins : Instr} (hins : prog[(s.cpu k).pc]? = some ins)
    (hd : ins.drains = false) {w : String} (hw : ¬ protW w) (x : Nat) :
    (step prog s k v).g w x = s.g w x := by
  apply step_g_frame prog s k v hins
  intro r hr hh
  obtain ⟨e, rfl⟩ := Instr.wref_plain hr hd
  exact hw (by rw [hh.1]; exact store_prot hins)

/-- A step of a CPU with no stake in a pipe leaves the pipe's cells. -/
theorem cell_frame (hr : Reach prog (init n) s) (k : Fin n) (v : Nat) {P : Nat}
    (hno : ¬ (view (s.cpu k)).stake P) {w : String} {x : Nat} (hc : cell P w x) :
    (step prog s k v).g w x = s.g w x := by
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · rw [step_none hins]
  apply step_g_frame prog s k v hins
  intro r hr' hh
  apply hno
  exact acc_stake hr k hins (Instr.wref_ref hr') (by rw [← hh.1, ← hh.2]; exact hc)

theorem cellR (P : Nat) : cell P "readers" P := Or.inl ⟨by decide, rfl⟩
theorem cellW' (P : Nat) : cell P "writers" P := Or.inl ⟨by decide, rfl⟩

/-- Another CPU's step leaves a pipe someone is alone with allocated
and out of the boxes: a claim of it fails, its free is its freer's,
and an offer is of an end of the offerer's. -/
theorem life_other {j k : Fin n} (hjk : j ≠ k) (v : Nat) {P : Nat}
    (h : Sole s j P) :
    (step prog s k v).g "plive" P = 1 ∧ (step prog s k v).g "boxr" 0 ≠ P ∧
      (step prog s k v).g "boxw" 0 ≠ P := by
  have hnk : ¬ (view (s.cpu k)).stake P := h.alone k (Ne.symm hjk)
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · rw [step_none hins]; exact ⟨h.live, h.br, h.bw⟩
  have hlife := (tso_at hins).2.2.2.1
  by_cases hpc : [8, 28, 36, 41, 49, 476, 508].contains (s.cpu k).pc = true
  · have : (s.cpu k).pc = 8 ∨ (s.cpu k).pc = 28 ∨ (s.cpu k).pc = 36 ∨ (s.cpu k).pc = 41 ∨
        (s.cpu k).pc = 49 ∨ (s.cpu k).pc = 476 ∨ (s.cpu k).pc = 508 := by simpa using hpc
    rcases this with hp | hp | hp | hp | hp | hp | hp
    · have hinsN := p8; rw [← hp] at hinsN
      rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
      by_cases h0 : s.g "plive" ((s.cpu k).l "np") = 0
      · have hne : (s.cpu k).l "np" ≠ P := fun e => by rw [e, h.live] at h0; cases h0
        simp [execInstr, Expr.eval, h0, Ne.symm hne, h.live, h.br, h.bw]
      · simp [execInstr, Expr.eval, h0, h.live, h.br, h.bw]
    · have hinsN := p28; rw [← hp] at hinsN
      have hre : (s.cpu k).l "re" ≠ P := fun e =>
        hnk ⟨h.nz, Or.inl (by simp [view, rEd, inR, hp, Src.eval, e])⟩
      rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
      by_cases h0 : s.g "boxr" 0 = 0
      · simp [execInstr, Expr.eval, h0, hre, h.live, h.bw]
      · simp [execInstr, Expr.eval, h0, h.live, h.br, h.bw]
    · have hinsN := p36; rw [← hp] at hinsN
      rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
      simp [execInstr, Expr.eval, h.live, h.bw, Ne.symm h.nz]
    · have hinsN := p41; rw [← hp] at hinsN
      have hwe : (s.cpu k).l "we" ≠ P := fun e =>
        hnk ⟨h.nz, Or.inr (Or.inl (by simp [view, wEd, inR, hp, Src.eval, e]))⟩
      rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
      by_cases h0 : s.g "boxw" 0 = 0
      · simp [execInstr, Expr.eval, h0, hwe, h.live, h.br]
      · simp [execInstr, Expr.eval, h0, h.live, h.br, h.bw]
    · have hinsN := p49; rw [← hp] at hinsN
      rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
      simp [execInstr, Expr.eval, h.live, h.br, Ne.symm h.nz]
    · have hinsN := p476; rw [← hp] at hinsN
      have hpp : (s.cpu k).l "p" ≠ P := fun e => hnk ⟨h.nz, Or.inr (Or.inr (Or.inr (Or.inl
        (by simp [view, fRd, inR, hp, Src.eval, e]))))⟩
      rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
      simp [execInstr, Expr.eval, Ne.symm hpp, h.live, h.br, h.bw]
    · have hinsN := p508; rw [← hp] at hinsN
      have hpp : (s.cpu k).l "p" ≠ P := fun e => hnk ⟨h.nz, Or.inr (Or.inr (Or.inr (Or.inl
        (by simp [view, fRd, inR, hp, Src.eval, e]))))⟩
      rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
      simp [execInstr, Expr.eval, Ne.symm hpp, h.live, h.br, h.bw]
  · have hfr : ∀ w x, (w = "plive" ∨ w = "boxr" ∨ w = "boxw") →
        (step prog s k v).g w x = s.g w x := by
      intro w x hw
      apply step_g_frame prog s k v hins
      intro r hr' hh
      have hb : (r.name == "plive" || r.name == "boxr" || r.name == "boxw") = true := by
        rcases hw with rfl | rfl | rfl <;> simp [← hh.1]
      simp only [chkLife, hr', hb, Bool.not_true, Bool.false_or] at hlife
      exact hpc hlife
    exact ⟨by rw [hfr _ _ (Or.inl rfl)]; exact h.live,
      by rw [hfr _ _ (Or.inr (Or.inl rfl))]; exact h.br,
      by rw [hfr _ _ (Or.inr (Or.inr rfl))]; exact h.bw⟩

/-- The one alone with a pipe stays so across its own steps that do
not drain. -/
theorem sole_own (hr : Reach prog (init n) s) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : prog[(s.cpu k).pc]? = some ins) (hd : ins.drains = false) {P : Nat}
    (h : Sole s k P) : Sole (step prog s k v) k P := by
  obtain ⟨hI, -, -, -, -⟩ := all4_reach hr
  refine ⟨h.nz, nohold_keep hI k v hins hd h.free, ?_, ?_, ?_, ?_, ?_⟩
  · rw [plain_frame k v hins hd (nprot (Or.inl rfl))]; exact h.live
  · rw [plain_frame k v hins hd (nprot (Or.inr (Or.inl rfl)))]; exact h.br
  · rw [plain_frame k v hins hd (nprot (Or.inr (Or.inr rfl)))]; exact h.bw
  · intro c hc; rw [step_cpu_ne s k c v hc]; exact h.alone c hc
  · obtain ⟨hs, hcx⟩ := no_ctx hins
    have hmk := (tso_at hins).2.2.2.2.2
    by_cases hm : inR [(10, 18)] (s.cpu k).pc = true ∧ (s.cpu k).l "np" = P
    · obtain ⟨hm1, hm2⟩ := hm
      have hb : 10 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 18 := by simpa [inR] using hm1
      by_cases h18 : (s.cpu k).pc = 18
      · exfalso
        have hins18 := p18; rw [← h18, hins] at hins18
        simp only [Option.some.injEq] at hins18
        subst hins18
        simp [Instr.drains] at hd
      · right
        have h17 : inR [(10, 17)] (s.cpu k).pc = true := by simp [inR]; omega
        simp only [chkMk, h17, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq,
          beq_iff_eq] at hmk
        rw [Model.step_exec prog s k v hins hs hcx]; simp only [upd_same]
        have hq := exec_pc_succs s.g (s.cpu k) v ins
        rw [hmk.2] at hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        refine ⟨by simp [inR, hq]; omega, by rw [exec_keeps _ _ v hmk.1]; exact hm2⟩
    · left
      have hfr : ∀ w, cellW w = true → (step prog s k v).g w P = s.g w P := by
        intro w hw
        apply step_g_frame prog s k v hins
        intro r hr' hh
        have hc : cell P r.name (r.eval (s.cpu k)) := Or.inl ⟨hh.1 ▸ hw, hh.2.symm⟩
        rcases acc_site hr k hins (Instr.wref_ref hr') (cell_prot hc) with
          ⟨hh', -⟩ | ⟨hm1, hc'⟩ | ⟨hb, -⟩
        · exact h.free hh'
        · exact hm ⟨mk_in hm1, (cell_inj hc hc').symm⟩
        · exact cell_not_buf hc hb
      rw [hfr "readers" (by decide), hfr "writers" (by decide)]
      rcases h.made with hm' | hm'
      · exact hm'
      · exact absurd hm' hm

/-- And across every step of another CPU. -/
theorem sole_other (hr : Reach prog (init n) s) {j k : Fin n} (hjk : j ≠ k) (v : Nat) {P : Nat}
    (h : Sole s j P) : Sole (step prog s k v) j P := by
  obtain ⟨hI, hJ, -, -, -⟩ := all4_reach hr
  have hnk : ¬ (view (s.cpu k)).stake P := h.alone k (Ne.symm hjk)
  have hcj := step_cpu_ne (prog := prog) s k j v hjk
  obtain ⟨hl, hb1, hb2⟩ := life_other hjk v h
  refine ⟨h.nz, by rw [hcj]; exact h.free, hl, hb1, hb2, fun c hc => ?_, ?_⟩
  · by_cases hck : c = k
    · subst hck
      intro hs
      rcases flow hJ hI c v hs with e | e | e | e
      · exact hnk e
      · exact h.br e
      · exact h.bw e
      · rw [h.live] at e; cases e
    · rw [step_cpu_ne s k c v hck]; exact h.alone c hc
  · rw [hcj, cell_frame hr k v hnk (cellR P), cell_frame hr k v hnk (cellW' P)]
    exact h.made

/-- A plain store is in its CPU's footprint after it. -/
theorem stored (hr : Reach prog (init n) s) (k : Fin n) (v : Nat) {r : Ref} {e : Expr}
    (hins : prog[(s.cpu k).pc]? = some (Instr.store r e)) :
    Pend (step prog s k v) k r.name (r.eval (s.cpu k)) := by
  obtain ⟨hI, hJ, -, -, -⟩ := all4_reach hr
  rcases acc_site hr k hins rfl (store_prot hins) with ⟨hh, hc⟩ | ⟨hm, hc⟩ | ⟨hb, hx⟩
  · obtain ⟨h1, h2⟩ := hold_keep hI k v hins rfl hh
    exact Or.inl ⟨h1, by rw [h2]; exact hc⟩
  · right; right
    refine ⟨_, ?_, hc⟩
    have hm' := mk_in hm
    have hst := mk_stake hJ hm'
    obtain ⟨hno, hbr, hbw⟩ := hJ.alone k _ hst.1 (Or.inr (mk_mkr hm'))
    have hb : 10 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 17 := by simpa [inR] using hm
    refine ⟨hst.1, nohold_keep hI k v hins rfl (mk_free hm'), ?_, ?_, ?_, ?_, ?_⟩
    · rw [plain_frame k v hins rfl (nprot (Or.inl rfl))]; exact hJ.live k _ hst
    · rw [plain_frame k v hins rfl (nprot (Or.inr (Or.inl rfl)))]; exact hbr
    · rw [plain_frame k v hins rfl (nprot (Or.inr (Or.inr rfl)))]; exact hbw
    · intro c hc; rw [step_cpu_ne s k c v hc]; exact hno c hc
    · right
      rw [step_store s k v hins]; simp only [upd_same]
      simp [inR]; omega
  · right; left
    refine ⟨hb, ?_⟩
    rw [step_store s k v hins]; simp only [upd_same]; exact hx

/-! ## The discipline -/

theorem step_id (hr : Reach prog (init n) s) (k : Fin n) (v : Nat) :
    ((step prog s k v).cpu k).id = (s.cpu k).id := by
  have h1 := (inv_reach (Reach.next k v hr)).ids k
  have h2 := (inv_reach hr).ids k
  omega

/-- The footprint discipline of model/DRF.lean holds of the program. -/
theorem footprint : Footprint (n := n) prog protW Pend where
  plain := fun _ _ _ h => store_prot h
  pendProt := fun _ _ w _ h => by
    rcases h with ⟨-, hc⟩ | ⟨hb, -⟩ | ⟨P, -, hc⟩
    · exact cell_prot hc
    · exact buf_prot hb
    · exact cell_prot hc
  noSwitch := fun _ _ _ a b h => absurd rfl ((no_ctx h).1 a b)
  keepOwn := fun s hr k v ins hins hdr w x hp => by
    obtain ⟨hI, -, -, -, -⟩ := all4_reach hr
    rcases hp with ⟨hh, hc⟩ | ⟨hb, hx⟩ | ⟨P, hs, hc⟩
    · obtain ⟨h1, h2⟩ := hold_keep hI k v hins hdr hh
      exact Or.inl ⟨h1, by rw [h2]; exact hc⟩
    · exact Or.inr (Or.inl ⟨hb, by rw [step_id hr k v]; exact hx⟩)
    · exact Or.inr (Or.inr ⟨P, sole_own hr k v hins hdr hs, hc⟩)
  keepOther := fun s hr k j v hjk w x hp => by
    rcases hp with ⟨hh, hc⟩ | ⟨hb, hx⟩ | ⟨P, hs, hc⟩
    · exact Or.inl (by rw [step_cpu_ne s k j v hjk]; exact ⟨hh, hc⟩)
    · exact Or.inr (Or.inl (by rw [step_cpu_ne s k j v hjk]; exact ⟨hb, hx⟩))
    · exact Or.inr (Or.inr ⟨P, sole_other hr hjk v hs, hc⟩)
  stored := fun _ hr k v _ _ hins => stored hr k v hins
  apartPend := fun s hr i j hij w x hi hj => by
    obtain ⟨hI, hJ, -, -, -⟩ := all4_reach hr
    rcases hi with ⟨hhi, hci⟩ | ⟨hbi, hxi⟩ | ⟨P, hsi, hci⟩ <;>
      rcases hj with ⟨hhj, hcj⟩ | ⟨hbj, hxj⟩ | ⟨Q, hsj, hcj⟩
    · exact hij (mutex_l hI i j hhi hhj (cell_inj hci hcj))
    · exact cell_not_buf hci hbj
    · rw [← cell_inj hci hcj] at hsj; exact hsj.alone i hij (hold_stake hI hJ hhi)
    · exact cell_not_buf hcj hbi
    · exact hij (Fin.ext (by have := hI.ids i; have := hI.ids j; omega))
    · exact cell_not_buf hcj hbi
    · rw [cell_inj hci hcj] at hsi; exact hsi.alone j (Ne.symm hij) (hold_stake hI hJ hhj)
    · exact cell_not_buf hci hbj
    · rw [cell_inj hci hcj] at hsi; exact two_sole hJ hij hsi hsj
  apartAcc := fun s hr i j hij ins r hins hrf hp hpj => by
    obtain ⟨hI, hJ, -, -, -⟩ := all4_reach hr
    rcases acc_site hr i hins hrf hp with ⟨hhi, hci⟩ | ⟨hmi, hci⟩ | ⟨hbi, hxi⟩ <;>
      rcases hpj with ⟨hhj, hcj⟩ | ⟨hbj, hxj⟩ | ⟨Q, hsj, hcj⟩
    · exact hij (mutex_l hI i j hhi hhj (cell_inj hci hcj))
    · exact cell_not_buf hci hbj
    · rw [← cell_inj hci hcj] at hsj; exact hsj.alone i hij (hold_stake hI hJ hhi)
    · have e := cell_inj hci hcj
      exact (hJ.alone i _ (mk_stake hJ (mk_in hmi)).1 (Or.inr (mk_mkr (mk_in hmi)))).1 j
        (Ne.symm hij) (by rw [e]; exact hold_stake hI hJ hhj)
    · exact cell_not_buf hci hbj
    · rw [← cell_inj hci hcj] at hsj; exact hsj.alone i hij (mk_stake hJ (mk_in hmi))
    · exact cell_not_buf hcj hbi
    · exact hij (Fin.ext (by have := hI.ids i; have := hI.ids j; omega))
    · exact cell_not_buf hcj hbi

/-! ## The theorems -/

/-- Every state the program reaches under TSO has, with its store
buffers drained, a state the program reaches under SC. -/
theorem pipe_tso {T : SysT n} (h : ReachT prog (initT n) T) : Reach prog (init n) T.view :=
  (drf_tso_foot footprint h).1

/-- A word the program does not store plainly is in memory as the
view has it: the sequence words, `closed`, both locks' owner words,
the allocator's `plive`, the boxes. -/
theorem unprot_tso {T : SysT n} (h : ReachT prog (initT n) T) {w : String} (hw : ¬ protW w)
    (x : Nat) : T.view.g w x = T.g w x := by
  obtain ⟨-, hb⟩ := drf_tso_foot footprint h
  simp only [SysT.view_g]
  apply drainAll_at
  intro j e he ⟨h1, _⟩
  exact hw (h1 ▸ footprint.pendProt _ _ _ _ (hb j e he))

/-- **What a store buffer holds.** A store pending in CPU `j`'s buffer
is to a cell, the ring, the history or a record of the pipe whose
section `j` is in; or to `j`'s own buffers; or to a cell of a pipe `j`
is out of every section with and alone with: allocated, in no box,
and no other CPU with a stake in it (the maker's stores, pending until
`j`'s next read-modify-write). -/
theorem pending_tso {T : SysT n} (h : ReachT prog (initT n) T) (j : Fin n)
    (e : String × Nat × Nat) (he : e ∈ T.buf j) :
    (holding (T.cpu j) ∧ cell ((T.cpu j).l "l") e.1 e.2.1) ∨
    (bufP e.1 ∧ e.2.1 / 8192 = (T.cpu j).id) ∨
    (∃ P, cell P e.1 e.2.1 ∧ ¬ holding (T.cpu j) ∧ T.g "plive" P = 1 ∧ T.g "boxr" 0 ≠ P ∧
      T.g "boxw" 0 ≠ P ∧ ∀ c, c ≠ j → ¬ (view (T.cpu c)).stake P) := by
  obtain ⟨-, hb⟩ := drf_tso_foot footprint h
  rcases hb j e he with h1 | h1 | ⟨P, hs, hc⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · refine Or.inr (Or.inr ⟨P, hc, hs.free, ?_, ?_, ?_, hs.alone⟩)
    · rw [← unprot_tso h (nprot (Or.inl rfl))]; exact hs.live
    · rw [← unprot_tso h (nprot (Or.inr (Or.inl rfl)))]; exact hs.br
    · rw [← unprot_tso h (nprot (Or.inr (Or.inr rfl)))]; exact hs.bw

/-- **No word of a pipe is touched once it is freed**, under TSO: the
allocator's word in memory says the pipe (of either of its locks, by
`lockPipe`) is allocated. -/
theorem touch_live_tso {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n) {ins : Instr}
    {r : Ref} (hins : prog[(T.cpu c).pc]? = some ins) (hr : refOf ins = some r)
    (hw : pipeWord r.name = true) :
    ∃ e, pipeOf r = some e ∧ lockPipe (e.eval (T.cpu c)) ≠ 0 ∧
      T.g "plive" (lockPipe (e.eval (T.cpu c))) = 1 := by
  obtain ⟨e, h1, h2, h3⟩ := touch_live (pipe_tso h) c hins hr hw
  exact ⟨e, h1, h2, by rw [← unprot_tso h (nprot (Or.inl rfl))]; exact h3⟩

theorem closed_unprot : ¬ protW "closed" := by simp [protW, protB, cellW, recW, bufB]
theorem rseq_unprot : ¬ protW "rseq" := by simp [protW, protB, cellW, recW, bufB]
theorem wseq_unprot : ¬ protW "wseq" := by simp [protW, protB, cellW, recW, bufB]

/-- **The one who frees a pipe is alone with it**, under TSO: at the
free (pc 476 or 508), the pipe is allocated and in no box in memory,
both its ends are gone by the count in memory, its counts of open
ends are zero with pending stores applied, and no other CPU has a
stake in it. -/
theorem free_alone_tso {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n)
    (hpc : (T.cpu c).pc = 476 ∨ (T.cpu c).pc = 508) :
    (T.cpu c).l "p" ≠ 0 ∧ T.g "plive" ((T.cpu c).l "p") = 1 ∧
    T.g "closed" ((T.cpu c).l "p") = 2 ∧
    T.view.g "readers" ((T.cpu c).l "p") = 0 ∧ T.view.g "writers" ((T.cpu c).l "p") = 0 ∧
    (∀ c', c' ≠ c → ¬ (view (T.cpu c')).stake ((T.cpu c).l "p")) ∧
    T.g "boxr" 0 ≠ (T.cpu c).l "p" ∧ T.g "boxw" 0 ≠ (T.cpu c).l "p" := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := free_alone (pipe_tso h) c hpc
  refine ⟨a1, ?_, ?_, a4, a5, a6, ?_, ?_⟩
  · rw [← unprot_tso h (nprot (Or.inl rfl))]; exact a2
  · rw [← unprot_tso h closed_unprot]; exact a3
  · rw [← unprot_tso h (nprot (Or.inr (Or.inl rfl)))]; exact a7
  · rw [← unprot_tso h (nprot (Or.inr (Or.inr rfl)))]; exact a8

/-- **A sleeping reader with something to do is owed a wake**, under
TSO: its channel's sequence word in memory still what it read under
the lock, and a record in the pipe or no write end open with pending
stores applied. -/
theorem no_lost_wakeup_reader_tso {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n)
    (hpc : slpR (T.cpu c).pc = true)
    (hsq : T.g "rseq" ((T.cpu c).l "p") = (T.cpu c).l "sq")
    (hdue : T.view.g "rcnt" ((T.cpu c).l "p") ≠ 0 ∨ T.view.g "writers" ((T.cpu c).l "p") = 0) :
    ∃ x, oweR (T.cpu x) ((T.cpu c).l "p") :=
  no_lost_wakeup_reader (pipe_tso h) c hpc (by rw [unprot_tso h rseq_unprot]; exact hsq) hdue

/-- **A sleeping writer with something to do is owed a wake**, under
TSO: its word in memory, the pipe's words with pending stores
applied. -/
theorem no_lost_wakeup_writer_tso {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n)
    (hpc : slpW (T.cpu c).pc = true)
    (hsq : T.g "wseq" ((T.cpu c).l "p") = (T.cpu c).l "sq")
    (hdue : ¬ WB (Wc T.view.g (T.cpu c)) ((T.cpu c).l "need") ((T.cpu c).l "n")) :
    ∃ x, oweW (T.cpu x) ((T.cpu c).l "p") :=
  no_lost_wakeup_writer (pipe_tso h) c hpc (by rw [unprot_tso h wseq_unprot]; exact hsq) hdue

/-- **A sleeping faulted write with something to do is owed a wake**,
under TSO. -/
theorem no_lost_wakeup_fault_tso {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n)
    (hpc : slpF (T.cpu c).pc = true)
    (hsq : T.g "wseq" ((T.cpu c).l "p") = (T.cpu c).l "sq")
    (hdue : ¬ FB (Wc T.view.g (T.cpu c)) ((T.cpu c).l "n")) :
    ∃ x, oweW (T.cpu x) ((T.cpu c).l "p") :=
  no_lost_wakeup_fault (pipe_tso h) c hpc (by rw [unprot_tso h wseq_unprot]; exact hsq) hdue

/-! No `sorry` beneath the theorems. -/

/-- info: 'Files.Pipe2.pipe_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pipe_tso
/-- info: 'Files.Pipe2.pending_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pending_tso
/-- info: 'Files.Pipe2.unprot_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unprot_tso
/-- info: 'Files.Pipe2.touch_live_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms touch_live_tso
/-- info: 'Files.Pipe2.free_alone_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms free_alone_tso
/-- info: 'Files.Pipe2.no_lost_wakeup_reader_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_lost_wakeup_reader_tso
/-- info: 'Files.Pipe2.no_lost_wakeup_writer_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_lost_wakeup_writer_tso
/-- info: 'Files.Pipe2.no_lost_wakeup_fault_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_lost_wakeup_fault_tso

end Files.Pipe2
