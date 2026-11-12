-- Copyright 2026 Pebblebed Management Company, LLC.
import files.pipe_wakeup
import model.DRF

/-!
# files/pipe_tso.lean

The pipe's program under x86-TSO (PLAN.md, "Memory model", and the
pipe's row, g4b; model/DRF.lean). files/pipe_lock.lean to
files/pipe_wakeup.lean prove its theorems under the sequentially
consistent semantics, of `prog`, the program over the lock's
specification. This module applies the data-race-freedom theorem's
footprint form to `prog`, as files/fd_tso.lean does to the descriptor
tables, so that what is proved under SC holds of every state the
program reaches under TSO, up to the store buffers. It is of `prog`,
not of the program with the lock's real bodies, which is g4's.

Stored plainly (`protW`): a pipe's `head`, `len`, `rtot`, `wtot`,
`readers`, `writers` and `pins`, its `ring` and `hist`, and a caller's
`rbuf` and `wbuf`. Everything else is written by read-modify-writes,
which drain: the sequence words `rseq` and `wseq`, the allocator's
`plive`, the boxes, the lock's `owner`, `current` and `state`. Those
words are outside the footprint, so the waits' unlocked loads of the
sequence words need nothing (files/INVARIANTS.md, the pipe, g3's
reading), and `unprot_tso` says memory has them as the view does.

The footprint of a CPU (`Pend`) has three parts:

* in a section (`holding`, pipe_lock.lean's: from the won exchange to
  the release), the cells, ring and history (`cell`) of the pipe its
  `l` names; a section is left only by the release's exchange and is
  entered only by the acquire's (`chkHold`, a check of the text), and
  two holders of one lock are one CPU (`mutex_l`);
* always, the CPU's own two buffers, at `id * 8192` (the caller's
  stores to `wbuf` at 124 are outside any lock);
* the cells of a pipe the CPU is alone with (`Sole`): out of every
  section, the pipe allocated and in no box, no other CPU with a stake
  in it, and the pipe either with an end open or being made by this
  CPU (pcs 10 to 16). This is the allocator's six stores, which stay
  pending past the stores, through the hand-over of the two ends to
  `re` and `we`, until the CPU's next read-modify-write (an offer to a
  box or an acquire): a fact of the state, as fd_tso.lean's `Sole`,
  not a pc window. Two CPUs are not alone with one pipe (`two_sole`:
  nobody would have a stake, and pipe_life.lean's counts would give it
  no end), and nobody else can come to have a stake in it, which is
  `flow`.

`flow` is new here: after any CPU's step, a pipe it has a stake in
(pipe_life.lean's `view`) is one it had a stake in before, or the one
in a box, or one that was not allocated. It is a check of the text
(`fwdOK`: each role at the next pc holds 0 or a value some role held,
the instruction keeping or copying the local it is read from) with a
case each for the sixteen pcs where the role comes from a box, a
claim, a branch's condition or `LocOK` (`flowExc`).

Every access to a stored word is to the cells of the pipe its `p`
names in a section, to the cells of `np` at the allocator's stores
and load (pcs 10 to 16), or to the CPU's own buffer at its three sites
(`acc_site`, from `accOK`, with the buffers' indices bounded by
pipe_ring.lean's `SecOK`), so an accessor has a stake in the pipe
(`acc_stake`), which keeps footprints, and a footprint and another
CPU's access, apart. The program's text is checked once, by
`tso_table` (366 instructions, one kernel evaluation).

What is proved, for every TSO-reachable state `T` of any number of
CPUs:

* `pipe_tso`: `T.view`, the state with every store buffer drained, is
  reachable under SC, so every theorem of pipe_safe.lean,
  pipe_bytes.lean and pipe_wakeup.lean transfers to it; the pcs and
  locals are `T`'s own.
* `pending_tso`: what a store buffer holds, as above.
* `unprot_tso`: a word not stored plainly is in memory as the view
  has it.
* `touch_live_tso`, `free_alone_tso`, `no_lost_wakeup_reader_tso`,
  `no_lost_wakeup_writer_tso`: those theorems with the words read
  through read-modify-writes (`plive`, the boxes, the sequence words)
  taken from memory, and the stored words from the view.

What it rests on beyond pipe_wakeup.lean: the lock by its
specification (an acquire is a compare-and-swap, a release an
exchange, both draining); the allocator's claim and free are a
compare-and-swap and an exchange on `plive`, so the free drains the
freer's buffer, which the trusted C's free does (files/pipe.c's
`frame_free` and `kfree` each take a lock first; files/fd.lean's
header says so of `kfree`); one thread per CPU, no preemption inside a
section, and the C compiler, as in model/DRF.lean.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Pipe
open Model Model.Wait Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat} {s : Sys n}

/-! ## The words stored plainly -/

/-- A pipe's cells that are stored plainly: its indices, counts and
the proof's two totals, by the pipe's name. -/
def cellW (w : String) : Bool :=
  ["head", "len", "rtot", "wtot", "readers", "writers", "pins"].contains w

/-- Every word the program stores plainly: a pipe's cells, its ring
and history, and a caller's two buffers. -/
def protB (w : String) : Bool :=
  cellW w || w == "ring" || w == "hist" || w == "rbuf" || w == "wbuf"

def protW (w : String) : Prop := protB w = true

/-- A cell of pipe `P`. -/
def cell (P : Nat) (w : String) (x : Nat) : Prop :=
  (cellW w = true ∧ x = P) ∨ (w = "ring" ∧ x / 4096 = P) ∨ (w = "hist" ∧ x % 3 = P)

/-! ## What a CPU has of a pipe, as a list -/

/-- The six roles of `view`, by pc. -/
def roles (pc : Nat) : List Src := [rEd pc, wEd pc, pNd pc, cLd pc, fRd pc, mKd pc]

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
allocator's claim and its test, the boxes' takes and the tests of
their offers, the hand-overs from an end to a closer, a test of
`np`, and steps where a role's local is zero or equal to another by
`LocOK`. Each has a case below. -/
def flowExc (pc : Nat) : Bool :=
  [7, 8, 9, 27, 34, 40, 47, 208, 219, 221, 249, 254, 265, 281, 306, 311].contains pc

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
local is kept in it; the exchange's test of a won lock falls into the
section and of a lost one out of it; outside a section, a step that
does not drain does not enter one. Dead pcs aside. -/
def chkHold (pc : Nat) (ins : Instr) : Bool :=
  deadPc pc || ((!heldPc pc || ins.drains || ((succs pc ins).all heldPc && ins.def? != some "l")) &&
  (!testPc pc || (decide (ins = testIns pc) && heldPc (pc + 1) && !heldPc (pc + 3) &&
    !testPc (pc + 3))) &&
  (heldPc pc || testPc pc || ins.drains || (succs pc ins).all (fun q => !heldPc q && !testPc q)))

/-- A reference to a cell, the ring or the history of the pipe `p`
names. -/
def pAcc (r : Ref) : Bool :=
  (cellW r.name && r.idx == some (.var "p")) ||
  (r.name == "ring" && (match r.idx with
    | some (.add (.mul (.var "p") (.sym _ 4096)) (.mod _ (.sym _ 4096))) => true
    | _ => false)) ||
  (r.name == "hist" && (match r.idx with
    | some (.add (.mul _ (.lit 3)) (.var "p")) => true
    | _ => false))

/-- Every access to a word stored plainly: a cell, the ring or the
history of `p` in a section, a cell of `np` at the allocator's stores
and load, or a caller's own buffer at its three sites. -/
def accOK (pc : Nat) (ins : Instr) : Bool :=
  match ins.ref? with
  | none => true
  | some r => !protB r.name ||
      (pAcc r && heldPc pc) ||
      (cellW r.name && r.idx == some (.var "np") && decide (10 ≤ pc ∧ pc ≤ 16)) ||
      (r == rbufOf (v "i") && pc == 76) || (r == wbufOf (v "i") && pc == 124) ||
      (r == wbufOf (.add (v "done") (v "i")) && pc == 191)

/-- The words of the lifetime that are not a pipe's (the allocator's
and the boxes') are written at seven pcs. -/
def chkLife (pc : Nat) (ins : Instr) : Bool :=
  match ins.wref? with
  | none => true
  | some r => !(r.name == "plive" || r.name == "boxr" || r.name == "boxw") ||
      [8, 26, 34, 39, 47, 258, 315].contains pc

/-- A step makes no role but from a role, outside `flowExc`. -/
def chkFlow (pc : Nat) (ins : Instr) : Bool :=
  flowExc pc || deadPc pc || dead2Pc pc ||
    (succs pc ins).all (fun q => (roles q).all (fwdOK ins pc))

/-- The allocator's stores and load go to the next pc and keep `np`. -/
def chkMk (pc : Nat) (ins : Instr) : Bool :=
  !inR [(10, 15)] pc || (ins.def? != some "np" && succs pc ins == [pc + 1])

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
  simp [View.stake, view, roles, List.exists_mem_cons]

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
    simp [View.stake, view, rEd, wEd, pNd, cLd, fRd, mKd, inR, Src.eval, execInstr, $hp:ident,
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
      simp [View.stake, view, rEd, wEd, pNd, cLd, fRd, mKd, inR, Src.eval, execInstr, $hp:ident,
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
  · have : (s.cpu k).pc = 7 ∨ (s.cpu k).pc = 8 ∨ (s.cpu k).pc = 9 ∨ (s.cpu k).pc = 27 ∨
        (s.cpu k).pc = 34 ∨ (s.cpu k).pc = 40 ∨ (s.cpu k).pc = 47 ∨ (s.cpu k).pc = 208 ∨
        (s.cpu k).pc = 219 ∨ (s.cpu k).pc = 221 ∨ (s.cpu k).pc = 249 ∨ (s.cpu k).pc = 254 ∨
        (s.cpu k).pc = 265 ∨ (s.cpu k).pc = 281 ∨ (s.cpu k).pc = 306 ∨ (s.cpu k).pc = 311 := by
      simpa [flowExc] using he
    rcases this with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · flow_handb hp p7 ((s.cpu k).l "np" ≠ 0)
    · flow_hand hp p8
      obtain ⟨h0, h1 | h1⟩ := hx
      · omega
      · split at h1
        · subst h1; right; right; right; assumption
        · omega
    · flow_handb hp p9 ((s.cpu k).l "ok" = 0)
    · flow_handb hp p27 ((s.cpu k).l "bx" = 0)
    · flow_hand hp p34
    · flow_handb hp p40 ((s.cpu k).l "bx" = 0)
    · flow_hand hp p47
    · flow_hand hp p208
    · flow_handb hp p219 ((s.cpu k).l "rdr" ≠ 0)
    · flow_hand hp p221
    · flow_hand hp p249
    · flow_hand hp p254
    · flow_hand hp p265
    · flow_hand hp p281
    · flow_hand hp p306
    · flow_hand hp p311
  · rw [Model.step_exec prog s k v hins hs hc] at hx
    simp only [upd_same] at hx
    left
    have hal : deadPc (s.cpu k).pc = false := (hI.cpu k).alive
    have hal2 : dead2Pc (s.cpu k).pc = false := (h.loc k).alive2
    simp only [chkFlow, Bool.not_eq_true] at he
    simp only [chkFlow, he, hal, hal2, Bool.false_or] at hf
    have hq := List.all_eq_true.1 hf _ (exec_pc_succs s.g (s.cpu k) v ins)
    rw [stake_iff] at hx ⊢
    obtain ⟨hx0, b, hb, ev⟩ := hx
    rcases fwd_one (List.all_eq_true.1 hq b hb) with e | ⟨a, ha, e⟩
    · exact absurd (e.symm.trans ev).symm hx0
    · exact ⟨hx0, a, ha, e.trans ev⟩

/-! ## The windows -/

set_option maxRecDepth 100000 in
theorem hold_tab : ∀ pc, pc < 400 → (heldPc pc || testPc pc) = true →
    (stkP pc && (lpPc pc || heldPc pc)) = true := by decide +kernel

theorem hold_lt {pc : Nat} (h : (heldPc pc || testPc pc) = true) : pc < 400 := by
  simp only [heldPc, testPc, inR, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- A CPU in a section has a stake in the pipe its `l` names. -/
theorem hold_stake (hI : Inv s) (hJ : J s) {c : Fin n} (h : holding (s.cpu c)) :
    (view (s.cpu c)).stake ((s.cpu c).l "l") := by
  have hb : (heldPc (s.cpu c).pc || testPc (s.cpu c).pc) = true := by
    rcases h with h | ⟨h, -⟩ <;> simp [h]
  have ht := hold_tab _ (hold_lt hb) hb
  simp only [Bool.and_eq_true] at ht
  rw [(hI.cpu c).lp (by simpa using ht.2)]
  exact stkP_stake (hJ.loc c) ht.1

theorem hold_parts {pc : Nat} {ins : Instr} (h : chkHold pc ins = true) (hal : deadPc pc = false) :
    (heldPc pc = true → ins.drains = false →
      (∀ q ∈ succs pc ins, heldPc q = true) ∧ ins.def? ≠ some "l") ∧
    (testPc pc = true → ins = testIns pc ∧ heldPc (pc + 1) = true ∧ heldPc (pc + 3) = false ∧
      testPc (pc + 3) = false) ∧
    (heldPc pc = false → testPc pc = false → ins.drains = false →
      ∀ q ∈ succs pc ins, heldPc q = false ∧ testPc q = false) := by
  simp only [chkHold, hal, Bool.false_or] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun hp hd => ?_, fun hp => ?_, fun hp ht hd => ?_⟩
  · simp only [hp, hd, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
      bne_iff_ne, ne_eq] at h1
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
    exact ⟨Or.inl (hq _ (exec_pc_succs _ _ v ins)), exec_keeps _ _ v hl⟩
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

theorem pAcc_cell {r : Ref} (h : pAcc r = true) (c : Cpu) (hp : c.l "p" ≤ 2) :
    cell (c.l "p") r.name (r.eval c) := by
  simp only [pAcc, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, by simp [Ref.eval, h2, Expr.eval]⟩
  · refine Or.inr (Or.inl ⟨h1, ?_⟩)
    split at h2
    · rename_i heq
      simp only [Ref.eval, heq, Expr.eval]; omega
    · cases h2
  · refine Or.inr (Or.inr ⟨h1, ?_⟩)
    split at h2
    · rename_i heq
      simp only [Ref.eval, heq, Expr.eval]; omega
    · cases h2

/-- Every access to a word stored plainly: to its pipe's cells in a
section, to the pipe being made at the allocator's stores, or to the
CPU's own buffer. -/
theorem acc_site (hI : Inv s) (hR : RI s) (k : Fin n) {ins : Instr} {r : Ref}
    (hins : prog[(s.cpu k).pc]? = some ins) (hrf : ins.ref? = some r) (hp : protW r.name) :
    (holding (s.cpu k) ∧ cell ((s.cpu k).l "l") r.name (r.eval (s.cpu k))) ∨
    (inR [(10, 16)] (s.cpu k).pc = true ∧ cell ((s.cpu k).l "np") r.name (r.eval (s.cpu k))) ∨
    ((r.name = "rbuf" ∨ r.name = "wbuf") ∧ r.eval (s.cpu k) / 8192 = (s.cpu k).id) := by
  have ha := (tso_at hins).2.2.1
  have hpb : protB r.name = true := hp
  simp only [accOK, hrf, hpb, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at ha
  have sk := hR.sec k
  rcases ha with ((((⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
  · left
    refine ⟨Or.inl h2, ?_⟩
    rw [(hI.cpu k).lp (Or.inr h2)]
    exact pAcc_cell h1 _ sk.b_p
  · right; left
    refine ⟨by simp [inR]; omega, Or.inl ⟨h1, by simp [Ref.eval, h2, Expr.eval]⟩⟩
  · right; right
    subst h1
    have a := sk.r8 (by simp [h2, inR])
    have b := sk.r4 (by simp [h2, inR])
    have c := sk.r0 (by simp [h2, inR])
    refine ⟨Or.inl rfl, ?_⟩
    simp only [rbufOf, v, CHUNK, Ref.eval_at, Expr.eval]
    omega
  · right; right
    subst h1
    have a := sk.w1 (by simp [h2, inR])
    have c := sk.w0 (by simp [h2, inR])
    refine ⟨Or.inr rfl, ?_⟩
    simp only [wbufOf, v, CHUNK, Ref.eval_at, Expr.eval]
    omega
  · right; right
    subst h1
    have a := sk.w17 (by simp [h2, inR])
    have b := sk.w13 (by simp [h2, inR])
    have b3 := sk.w3 (by simp [h2, inR])
    have c := sk.w0 (by simp [h2, inR])
    refine ⟨Or.inr rfl, ?_⟩
    simp only [wbufOf, v, CHUNK, Ref.eval_at, Expr.eval]
    omega

/-! ## The footprint -/

theorem cell_inj {P Q : Nat} {w : String} {x : Nat} (h1 : cell P w x) (h2 : cell Q w x) :
    P = Q := by
  rcases h1 with ⟨a1, e1⟩ | ⟨a1, e1⟩ | ⟨a1, e1⟩ <;> rcases h2 with ⟨a2, e2⟩ | ⟨a2, e2⟩ | ⟨a2, e2⟩ <;>
    first
      | omega
      | (subst a1; simp [cellW] at a2)
      | (subst a2; simp [cellW] at a1)
      | (rw [a1] at a2; simp at a2)

theorem cell_not_buf {P : Nat} {w : String} {x : Nat} (h : cell P w x) :
    ¬ (w = "rbuf" ∨ w = "wbuf") := by
  rintro (e | e) <;> subst e <;> rcases h with ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ <;> simp [cellW] at a

theorem cell_prot {P : Nat} {w : String} {x : Nat} (h : cell P w x) : protW w := by
  rcases h with ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩
  · simp [protW, protB, a]
  · subst a; show protB "ring" = true; decide
  · subst a; show protB "hist" = true; decide

/-- The pipe CPU `j` is alone with while the allocator's stores may be
in its buffer: it is out of every section, the pipe is allocated, no
box holds an end of it and no other CPU has a stake in it, and it has
an end or is being made by `j`. -/
structure Sole (s : Sys n) (j : Fin n) (P : Nat) : Prop where
  nz : P ≠ 0
  free : ¬ holding (s.cpu j)
  live : s.g "plive" P = 1
  br : s.g "boxr" 0 ≠ P
  bw : s.g "boxw" 0 ≠ P
  alone : ∀ c, c ≠ j → ¬ (view (s.cpu c)).stake P
  made : 1 ≤ s.g "readers" P + s.g "writers" P ∨
    (inR [(10, 16)] (s.cpu j).pc = true ∧ (s.cpu j).l "np" = P)

/-- The words CPU `j`'s buffer may hold in state `s`: in a section, its
pipe's cells; always, its own two buffers; and the cells of a pipe it
is alone with. -/
def Pend (s : Sys n) (j : Fin n) (w : String) (x : Nat) : Prop :=
  (holding (s.cpu j) ∧ cell ((s.cpu j).l "l") w x) ∨
  ((w = "rbuf" ∨ w = "wbuf") ∧ x / 8192 = (s.cpu j).id) ∨
  (∃ P, Sole s j P ∧ cell P w x)

theorem mk_mkr {c : Cpu} (h : inR [(10, 16)] c.pc = true) : (view c).mkr = c.l "np" := by
  have : 10 ≤ c.pc ∧ c.pc ≤ 16 := by simpa [inR] using h
  have h9 : c.pc ≠ 9 := by omega
  simp [view, mKd, h9, h, Src.eval]

theorem mk_stake (hJ : J s) {c : Fin n} (h : inR [(10, 16)] (s.cpu c).pc = true) :
    (view (s.cpu c)).stake ((s.cpu c).l "np") := by
  have : 10 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 16 := by simpa [inR] using h
  refine ⟨(hJ.loc c).npnz (by simp [npnzPc, inR]; omega), ?_⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mk_mkr h)))))

theorem mk_free {c : Cpu} (h : inR [(10, 16)] c.pc = true) : ¬ holding c := by
  have : 10 ≤ c.pc ∧ c.pc ≤ 16 := by simpa [inR] using h
  rintro (e | ⟨e, -⟩) <;> simp [heldPc, testPc, inR] at e <;> omega

/-- Whoever accesses a cell of a pipe has a stake in it. -/
theorem acc_stake (hI : Inv s) (hJ : J s) (hR : RI s) (k : Fin n) {ins : Instr} {r : Ref}
    (hins : prog[(s.cpu k).pc]? = some ins) (hrf : ins.ref? = some r) {P : Nat}
    (hc : cell P r.name (r.eval (s.cpu k))) : (view (s.cpu k)).stake P := by
  rcases acc_site hI hR k hins hrf (cell_prot hc) with ⟨hh, hc'⟩ | ⟨hm, hc'⟩ | ⟨hb, -⟩
  · rw [cell_inj hc hc']; exact hold_stake hI hJ hh
  · rw [cell_inj hc hc']; exact mk_stake hJ hm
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
      hno c ⟨hi.nz, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))⟩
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
  rcases hw with rfl | rfl | rfl <;> simp [protW, protB, cellW]

/-- A step that does not drain writes only words stored plainly. -/
theorem plain_frame (k : Fin n) (v : Nat) {ins : Instr} (hins : prog[(s.cpu k).pc]? = some ins)
    (hd : ins.drains = false) {w : String} (hw : ¬ protW w) (x : Nat) :
    (step prog s k v).g w x = s.g w x := by
  apply step_g_frame prog s k v hins
  intro r hr hh
  obtain ⟨e, rfl⟩ := Instr.wref_plain hr hd
  exact hw (by rw [hh.1]; exact store_prot hins)

/-- A step of a CPU with no stake in a pipe leaves the pipe's cells. -/
theorem cell_frame (hI : Inv s) (hJ : J s) (hR : RI s) (k : Fin n) (v : Nat) {P : Nat}
    (hno : ¬ (view (s.cpu k)).stake P) {w : String} {x : Nat} (hc : cell P w x) :
    (step prog s k v).g w x = s.g w x := by
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · rw [step_none hins]
  apply step_g_frame prog s k v hins
  intro r hr hh
  apply hno
  exact acc_stake hI hJ hR k hins (Instr.wref_ref hr) (by rw [← hh.1, ← hh.2]; exact hc)

theorem cellR (P : Nat) : cell P "readers" P := Or.inl ⟨by decide, rfl⟩
theorem cellW' (P : Nat) : cell P "writers" P := Or.inl ⟨by decide, rfl⟩

/-- Another CPU's step leaves a pipe someone is alone with allocated
and out of the boxes: a claim of it fails, its free is its freer's,
and an offer is of an end of the offerer's. -/
theorem life_other (hr : Reach prog (init n) s) {j k : Fin n} (hjk : j ≠ k) (v : Nat) {P : Nat}
    (h : Sole s j P) :
    (step prog s k v).g "plive" P = 1 ∧ (step prog s k v).g "boxr" 0 ≠ P ∧
      (step prog s k v).g "boxw" 0 ≠ P := by
  obtain ⟨-, hJ, -, -⟩ := all4_reach hr
  have hnk : ¬ (view (s.cpu k)).stake P := h.alone k (Ne.symm hjk)
  have hl := hJ.loc k
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · rw [step_none hins]; exact ⟨h.live, h.br, h.bw⟩
  have hlife := (tso_at hins).2.2.2.1
  by_cases hpc : [8, 26, 34, 39, 47, 258, 315].contains (s.cpu k).pc = true
  · have : (s.cpu k).pc = 8 ∨ (s.cpu k).pc = 26 ∨ (s.cpu k).pc = 34 ∨ (s.cpu k).pc = 39 ∨
        (s.cpu k).pc = 47 ∨ (s.cpu k).pc = 258 ∨ (s.cpu k).pc = 315 := by simpa using hpc
    rcases this with hp | hp | hp | hp | hp | hp | hp
    · have hinsN := p8; rw [← hp] at hinsN
      rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
      by_cases h0 : s.g "plive" ((s.cpu k).l "np") = 0
      · have hne : (s.cpu k).l "np" ≠ P := fun e => by rw [e, h.live] at h0; cases h0
        simp [execInstr, Expr.eval, h0, Store.set_def, Ne.symm hne, h.live, h.br, h.bw]
      · simp [execInstr, Expr.eval, h0, h.live, h.br, h.bw]
    · have hinsN := p26; rw [← hp] at hinsN
      have hre : (s.cpu k).l "re" ≠ P := fun e =>
        hnk ⟨h.nz, Or.inl (by simp [view, rEd, inR, hp, Src.eval, e])⟩
      rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
      by_cases h0 : s.g "boxr" 0 = 0
      · simp [execInstr, Expr.eval, h0, Store.set_def, hre, h.live, h.br, h.bw]
      · simp [execInstr, Expr.eval, h0, h.live, h.br, h.bw]
    · have hinsN := p34; rw [← hp] at hinsN
      rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
      simp [execInstr, Expr.eval, Store.set_def, h.live, h.bw, Ne.symm h.nz]
    · have hinsN := p39; rw [← hp] at hinsN
      have hwe : (s.cpu k).l "we" ≠ P := fun e =>
        hnk ⟨h.nz, Or.inr (Or.inl (by simp [view, wEd, inR, hp, Src.eval, e]))⟩
      rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
      by_cases h0 : s.g "boxw" 0 = 0
      · simp [execInstr, Expr.eval, h0, Store.set_def, hwe, h.live, h.br, h.bw]
      · simp [execInstr, Expr.eval, h0, h.live, h.br, h.bw]
    · have hinsN := p47; rw [← hp] at hinsN
      rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
      simp [execInstr, Expr.eval, Store.set_def, h.live, h.br, Ne.symm h.nz]
    · have hinsN := p258; rw [← hp] at hinsN
      have hl1 := hl.last1 (by simp [last1Pc, inR, hp])
      have hpp : (s.cpu k).l "p" ≠ P := fun e => hnk ⟨h.nz, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (by simp [view, fRd, inR, hp, Src.eval, hl1, e])))))⟩
      rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
      simp [execInstr, Expr.eval, Store.set_def, Ne.symm hpp, h.live, h.br, h.bw]
    · have hinsN := p315; rw [← hp] at hinsN
      have hl1 := hl.last1 (by simp [last1Pc, inR, hp])
      have hpp : (s.cpu k).l "p" ≠ P := fun e => hnk ⟨h.nz, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (by simp [view, fRd, inR, hp, Src.eval, hl1, e])))))⟩
      rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
      simp [execInstr, Expr.eval, Store.set_def, Ne.symm hpp, h.live, h.br, h.bw]
  · have hfr : ∀ w x, (w = "plive" ∨ w = "boxr" ∨ w = "boxw") → (step prog s k v).g w x = s.g w x := by
      intro w x hw
      apply step_g_frame prog s k v hins
      intro r hr hh
      have hb : (r.name == "plive" || r.name == "boxr" || r.name == "boxw") = true := by
        rcases hw with rfl | rfl | rfl <;> simp [← hh.1]
      simp only [chkLife, hr, hb, Bool.not_true, Bool.false_or] at hlife
      exact hpc hlife
    exact ⟨by rw [hfr _ _ (Or.inl rfl)]; exact h.live, by rw [hfr _ _ (Or.inr (Or.inl rfl))]; exact h.br,
      by rw [hfr _ _ (Or.inr (Or.inr rfl))]; exact h.bw⟩

/-- The one alone with a pipe stays so across its own steps that do
not drain. -/
theorem sole_own (hr : Reach prog (init n) s) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : prog[(s.cpu k).pc]? = some ins) (hd : ins.drains = false) {P : Nat}
    (h : Sole s k P) : Sole (step prog s k v) k P := by
  obtain ⟨hI, hJ, hR, -⟩ := all4_reach hr
  refine ⟨h.nz, nohold_keep hI k v hins hd h.free, ?_, ?_, ?_, ?_, ?_⟩
  · rw [plain_frame k v hins hd (nprot (Or.inl rfl))]; exact h.live
  · rw [plain_frame k v hins hd (nprot (Or.inr (Or.inl rfl)))]; exact h.br
  · rw [plain_frame k v hins hd (nprot (Or.inr (Or.inr rfl)))]; exact h.bw
  · intro c hc; rw [step_cpu_ne s k c v hc]; exact h.alone c hc
  · obtain ⟨hs, hcx⟩ := no_ctx hins
    have hmk := (tso_at hins).2.2.2.2.2
    by_cases hm : inR [(10, 16)] (s.cpu k).pc = true ∧ (s.cpu k).l "np" = P
    · obtain ⟨hm1, hm2⟩ := hm
      have hb : 10 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 16 := by simpa [inR] using hm1
      by_cases h16 : (s.cpu k).pc = 16
      · left
        have hrd := (hJ.mkc k).rd (by simp [mkRPc, inR, h16])
        have hins16 := p16; rw [← h16, hins] at hins16
        simp only [Option.some.injEq] at hins16
        subst hins16
        rw [step_store s k v hins]
        rw [hm2] at hrd
        simp [Store.set_def, hrd]
      · right
        have h15 : inR [(10, 15)] (s.cpu k).pc = true := by simp [inR]; omega
        simp only [chkMk, h15, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq,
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
        intro r hr hh
        have hc : cell P r.name (r.eval (s.cpu k)) := Or.inl ⟨hh.1 ▸ hw, hh.2.symm⟩
        rcases acc_site hI hR k hins (Instr.wref_ref hr) (cell_prot hc) with
          ⟨hh', -⟩ | ⟨hm1, hc'⟩ | ⟨hb, -⟩
        · exact h.free hh'
        · exact hm ⟨hm1, (cell_inj hc hc').symm⟩
        · exact cell_not_buf hc hb
      rw [hfr "readers" (by decide), hfr "writers" (by decide)]
      rcases h.made with hm' | hm'
      · exact hm'
      · exact absurd hm' hm

/-- And across every step of another CPU. -/
theorem sole_other (hr : Reach prog (init n) s) {j k : Fin n} (hjk : j ≠ k) (v : Nat) {P : Nat}
    (h : Sole s j P) : Sole (step prog s k v) j P := by
  obtain ⟨hI, hJ, hR, -⟩ := all4_reach hr
  have hnk : ¬ (view (s.cpu k)).stake P := h.alone k (Ne.symm hjk)
  have hcj := step_cpu_ne (prog := prog) s k j v hjk
  obtain ⟨hl, hb1, hb2⟩ := life_other hr hjk v h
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
  · rw [hcj, cell_frame hI hJ hR k v hnk (cellR P), cell_frame hI hJ hR k v hnk (cellW' P)]
    exact h.made

/-- A plain store is in its CPU's footprint after it. -/
theorem stored (hr : Reach prog (init n) s) (k : Fin n) (v : Nat) {r : Ref} {e : Expr}
    (hins : prog[(s.cpu k).pc]? = some (Instr.store r e)) :
    Pend (step prog s k v) k r.name (r.eval (s.cpu k)) := by
  obtain ⟨hI, hJ, hR, -⟩ := all4_reach hr
  rcases acc_site hI hR k hins rfl (store_prot hins) with ⟨hh, hc⟩ | ⟨hm, hc⟩ | ⟨hb, hx⟩
  · obtain ⟨h1, h2⟩ := hold_keep hI k v hins rfl hh
    exact Or.inl ⟨h1, by rw [h2]; exact hc⟩
  · right; right
    refine ⟨_, ?_, hc⟩
    have hst := mk_stake hJ hm
    obtain ⟨hno, hbr, hbw⟩ := hJ.alone k _ hst.1 (Or.inr (mk_mkr hm))
    have hb : 10 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 16 := by simpa [inR] using hm
    refine ⟨hst.1, nohold_keep hI k v hins rfl (mk_free hm), ?_, ?_, ?_, ?_, ?_⟩
    · rw [plain_frame k v hins rfl (nprot (Or.inl rfl))]; exact hJ.live k _ hst
    · rw [plain_frame k v hins rfl (nprot (Or.inr (Or.inl rfl)))]; exact hbr
    · rw [plain_frame k v hins rfl (nprot (Or.inr (Or.inr rfl)))]; exact hbw
    · intro c hc; rw [step_cpu_ne s k c v hc]; exact hno c hc
    · by_cases h16 : (s.cpu k).pc = 16
      · left
        have hrd := (hJ.mkc k).rd (by simp [mkRPc, inR, h16])
        have hins16 := p16; rw [← h16, hins] at hins16
        simp only [Option.some.injEq, Instr.store.injEq] at hins16
        obtain ⟨rfl, rfl⟩ := hins16
        rw [step_store s k v hins]
        simp [Store.set_def, hrd]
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
    · rcases hb with rfl | rfl
      · show protB "rbuf" = true; decide
      · show protB "wbuf" = true; decide
    · exact cell_prot hc
  noSwitch := fun _ _ _ a b h => absurd rfl ((no_ctx h).1 a b)
  keepOwn := fun s hr k v ins hins hdr w x hp => by
    obtain ⟨hI, -, -, -⟩ := all4_reach hr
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
    obtain ⟨hI, hJ, -, -⟩ := all4_reach hr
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
    obtain ⟨hI, hJ, hR, -⟩ := all4_reach hr
    rcases acc_site hI hR i hins hrf hp with ⟨hhi, hci⟩ | ⟨hmi, hci⟩ | ⟨hbi, hxi⟩ <;>
      rcases hpj with ⟨hhj, hcj⟩ | ⟨hbj, hxj⟩ | ⟨Q, hsj, hcj⟩
    · exact hij (mutex_l hI i j hhi hhj (cell_inj hci hcj))
    · exact cell_not_buf hci hbj
    · rw [← cell_inj hci hcj] at hsj; exact hsj.alone i hij (hold_stake hI hJ hhi)
    · have e := cell_inj hci hcj
      exact (hJ.alone i _ (mk_stake hJ hmi).1 (Or.inr (mk_mkr hmi))).1 j (Ne.symm hij)
        (by rw [e]; exact hold_stake hI hJ hhj)
    · exact cell_not_buf hci hbj
    · rw [← cell_inj hci hcj] at hsj; exact hsj.alone i hij (mk_stake hJ hmi)
    · exact cell_not_buf hcj hbi
    · exact hij (Fin.ext (by have := hI.ids i; have := hI.ids j; omega))
    · exact cell_not_buf hcj hbi

/-! ## The theorems -/

/-- Every state the program reaches under TSO has, with its store
buffers drained, a state the program reaches under SC. -/
theorem pipe_tso {T : SysT n} (h : ReachT prog (initT n) T) : Reach prog (init n) T.view :=
  (drf_tso_foot footprint h).1

/-- A word the program does not store plainly is in memory as the
view has it: the sequence words, the lock's owner, the allocator's
`plive`, the boxes. -/
theorem unprot_tso {T : SysT n} (h : ReachT prog (initT n) T) {w : String} (hw : ¬ protW w)
    (x : Nat) : T.view.g w x = T.g w x := by
  obtain ⟨-, hb⟩ := drf_tso_foot footprint h
  simp only [SysT.view_g]
  apply drainAll_at
  intro j e he ⟨h1, _⟩
  exact hw (h1 ▸ footprint.pendProt _ _ _ _ (hb j e he))

/-- **What a store buffer holds.** A store pending in CPU `j`'s buffer
is to a cell, the ring or the history of the pipe whose section `j` is
in; or to `j`'s own buffers; or to a cell of a pipe `j` is out of
every section with and alone with: allocated, in no box, and no other
CPU with a stake in it (the allocator's stores, pending until `j`'s
next read-modify-write). -/
theorem pending_tso {T : SysT n} (h : ReachT prog (initT n) T) (j : Fin n)
    (e : String × Nat × Nat) (he : e ∈ T.buf j) :
    (holding (T.cpu j) ∧ cell ((T.cpu j).l "l") e.1 e.2.1) ∨
    ((e.1 = "rbuf" ∨ e.1 = "wbuf") ∧ e.2.1 / 8192 = (T.cpu j).id) ∨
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
allocator's word in memory says the pipe is allocated. -/
theorem touch_live_tso {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n) {ins : Instr}
    {r : Ref} (hins : prog[(T.cpu c).pc]? = some ins) (hr : refOf ins = some r)
    (hw : pipeWord r.name = true) :
    ∃ e, pipeOf r = some e ∧ e.eval (T.cpu c) ≠ 0 ∧ T.g "plive" (e.eval (T.cpu c)) = 1 := by
  obtain ⟨e, h1, h2, h3⟩ := touch_live (pipe_tso h) c hins hr hw
  exact ⟨e, h1, h2, by rw [← unprot_tso h (nprot (Or.inl rfl))]; exact h3⟩

/-- **The one who frees a pipe is alone with it**, under TSO: at the
free, the pipe is allocated and in no box in memory, its counts are
zero with pending stores applied, and no other CPU has a stake in it. -/
theorem free_alone_tso {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n)
    (hpc : (T.cpu c).pc = 258 ∨ (T.cpu c).pc = 315) :
    (T.cpu c).l "p" ≠ 0 ∧ T.g "plive" ((T.cpu c).l "p") = 1 ∧
    T.view.g "readers" ((T.cpu c).l "p") = 0 ∧ T.view.g "writers" ((T.cpu c).l "p") = 0 ∧
    T.view.g "pins" ((T.cpu c).l "p") = 0 ∧
    (∀ c', c' ≠ c → ¬ (view (T.cpu c')).stake ((T.cpu c).l "p")) ∧
    T.g "boxr" 0 ≠ (T.cpu c).l "p" ∧ T.g "boxw" 0 ≠ (T.cpu c).l "p" := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := free_alone (pipe_tso h) c hpc
  refine ⟨a1, ?_, a3, a4, a5, a6, ?_, ?_⟩
  · rw [← unprot_tso h (nprot (Or.inl rfl))]; exact a2
  · rw [← unprot_tso h (nprot (Or.inr (Or.inl rfl)))]; exact a7
  · rw [← unprot_tso h (nprot (Or.inr (Or.inr rfl)))]; exact a8

theorem rseq_unprot : ¬ protW "rseq" := by simp [protW, protB, cellW]
theorem wseq_unprot : ¬ protW "wseq" := by simp [protW, protB, cellW]

/-- **A sleeping reader with something to do is owed a wake**, under
TSO: its channel's sequence word in memory still what it read under
the lock, and bytes in the pipe or no write end open with pending
stores applied. -/
theorem no_lost_wakeup_reader_tso {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n)
    (hpc : inR [(99, 108)] (T.cpu c).pc = true)
    (hsq : T.g "rseq" ((T.cpu c).l "p") = (T.cpu c).l "sq")
    (hdue : T.view.g "len" ((T.cpu c).l "p") ≠ 0 ∨ T.view.g "writers" ((T.cpu c).l "p") = 0) :
    ∃ x, oweR (T.cpu x) ((T.cpu c).l "p") :=
  no_lost_wakeup_reader (pipe_tso h) c hpc (by rw [unprot_tso h rseq_unprot]; exact hsq) hdue

/-- **A sleeping writer with something to do is owed a wake**, under
TSO. -/
theorem no_lost_wakeup_writer_tso {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n)
    (hpc : inR [(165, 174)] (T.cpu c).pc = true)
    (hsq : T.g "wseq" ((T.cpu c).l "p") = (T.cpu c).l "sq")
    (hdue : (T.cpu c).l "need" ≤ 4096 - T.view.g "len" ((T.cpu c).l "p") ∨
      T.view.g "readers" ((T.cpu c).l "p") = 0) :
    ∃ x, oweW (T.cpu x) ((T.cpu c).l "p") :=
  no_lost_wakeup_writer (pipe_tso h) c hpc (by rw [unprot_tso h wseq_unprot]; exact hsq) hdue

/-! No `sorry` beneath the theorems. -/

/-- info: 'Files.Pipe.pipe_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pipe_tso
/-- info: 'Files.Pipe.pending_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pending_tso
/-- info: 'Files.Pipe.touch_live_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms touch_live_tso
/-- info: 'Files.Pipe.free_alone_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms free_alone_tso
/-- info: 'Files.Pipe.no_lost_wakeup_reader_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_lost_wakeup_reader_tso
/-- info: 'Files.Pipe.no_lost_wakeup_writer_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_lost_wakeup_writer_tso

end Files.Pipe
