-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fdg_tso_chk

/-!
# files/fdg_foot.lean

The growing descriptor table's program under x86-TSO (PLAN.md, c26b;
"Memory model"; model/DRF.lean). files/fdg_inv.lean, fdg_vinv.lean and
fdg_cinv.lean prove their theorems under the sequentially consistent
semantics. This module proves the data-race-freedom theorem's
footprint discipline of the table's text, so that what is proved under
SC holds of every state the program reaches under TSO, up to the store
buffers. What is new against a table of one fixed size is that the
words a section stores are found through an address the table holds,
and that address changes.

The argument is of any program `P` that has the table's text in it,
with its map `M` onto `progP` (`Setup`: the kernel's check of every
instruction, files/fdg_tso_chk.lean's `insCheck`, and every reachable
state beside a state of the logical program, `CI`). files/fdg_tso.lean
gives both for `progC`, the program the C had until the lending
switch (PEB-1099: the previous adaptive lock's real bodies inlined,
a slot the word of its table's storage),
and states the theorems of it; a program that joins callers to the
table's functions (the descriptor calls) gives its own and has the
same theorems by the same lines.

The words stored plainly are a storage's slots, flags and marks
(`pslot`, `pclx`, `prsv`), a table's storage and size (`stor`, `cap`)
and, in the allocator's contract, a new table's count (`refs`).
Everything else is written by read-modify-writes, which drain: the
counts' increments and decrements, the lock, the allocators' claims
and frees, the test's box.

The footprint (`Pend`) has two layers.

A table's own words, its storage and its size (`tfoot`): the table
whose lock the CPU holds, from the acquire's return to the release
(`inL`); the table the last put is freeing (`inF`); the table the
allocator has claimed, at its three stores (`inA`); and a table whose
one share is this CPU's (`Sole`: its count is one and the CPU holds a
share), which is where the allocator's stores are still pending when
the caller goes on, and is the copy's new table until the source is
released.

A storage's words (`sfoot`): the storage of a table in that first
layer, read through the SC memory's `stor`; or a storage in the CPU's
hand (`hand`): from the allocator, in `ns`, from its zeroing to the
claim of its table, its giving back, or the growth's publication; the
storage a growth replaced, in `os`, from the publication to its free;
the storage of a table being freed, in `sl`, at its free.

What each part of the argument is.

*The address changes under its own footprint.* A growth stores the new
storage's address into the table while stores to the new storage (its
zeroing, the copy) and none to the old are pending. The footprint must
only grow across an instruction that does not drain, and it does: the
new storage was in hand and is from that store the table's; the old
one was the table's and is from that store in hand, until the
allocator's free, which drains. The same at the teardown's store of no
storage (the storage goes to the hand) and at the allocator's store of
a new table's storage (the table had none). These three are every
store of a table's storage, by the kernel's check of the text
(`chkStor`).

*What the lock gives.* Every load of a table's storage or size, and
every load or store of a storage's word, is by a CPU that has the
table in its first layer (`acc_tab`) or the storage in its second
(`acc_stor`): a section of the table's lock, the teardown of a table
nobody else shares, or the maker of a table nobody else has a share
of. No two CPUs have one table (`tfoot_apart`: the lock's mutual
exclusion, `Inv.excl`; two shares of a table whose count is one
contradict the count theorem) or one storage (`sfoot_apart`: no two
tables have one storage, `Inv.sinj`; a storage in hand is no table's
and no other hand's, `Inv.spriv`, `Inv.sexcl`). So a reader that loads
the storage's address and then an entry cannot see an old address
with new contents, or a new address with old: while it is between the
two loads it holds the table's lock, no other CPU has a store pending
to the table's address, its size or any word of its storage, and the
growth that published the address drained its buffer (the old
storage's free, then the release) before the lock could be taken. Its
own stores it reads back from its own buffer, in order.

*What the publication's order gives.* Nothing to another CPU, since
none reads without the lock; it is what makes the sequentially
consistent invariant true at every instruction of the growth (the new
storage holds every slot below the old size before it is published,
`growth_copied`; the size follows the storage, so an index below the
size is always inside the storage the table names; the old storage is
freed after both). An unlocked reader would need exactly that order
and one more thing this kernel does not have, a wait before the free.
There is none: `enter` is the one way to a table's storage.

*The allocator's window is not a section.* Its stores of a new
table's size, storage and count are pending while the caller goes on,
up to its next read-modify-write. The first two stores are inside
`inA`; the third makes the table `Sole`, which the count theorem
keeps (`sole_own`, `sole_other`) and which no accessor of the table's
words shares: an accessor holds a share of the table (it holds the
lock of its own table, `share_hold`) or is at a table whose count is
zero (the allocator's, the teardown's).

*Three tests are argued by what they are.* A window by pc is left
only by a draining instruction, and the storage in `ns` cannot be one:
the allocator's code after the zeroing is reached with the storage
(its stores pending) and without (no storage was to be had), and one
way out of it is the caller's. So `hand` knows what the tests know:
`if (ns != NULL)` falls through because the storage is one, `if (nt
!= 0)` goes to the claim or to the way out with `nt = 0`, and there
`if (nt == 0)` goes to the giving back (`nsBr`, `ntBr`, `n2Br`: the
instruction's text by the kernel, its step by `step_br`).

What is proved (namespace `Foot`), for every TSO-reachable state `T`
of any number of CPUs:

* `footprint`, and `tso`: `T.view`, the state with every store buffer
  drained, is reachable under SC, so every SC theorem of the program
  transfers to it (`view_tso`: the view stands beside a state of the
  logical program); the pcs and locals are `T`'s own.
* `storage_pending_tso`: a store pending to a storage's word is to a
  storage that is out in memory, and no other CPU has it in its
  footprint; `table_pending_tso`: one pending to a table's storage or
  size is to a table no other CPU has in its footprint;
  `count_pending_tso`: one pending to a count is to a table whose only
  share is its CPU's.
* `unprot_tso`: a word of any other name is in memory as the view has
  it: the files' counts, the box, the allocators' words, the lock.
* `access_out` (SC) and `access_out_tso`: every load and every store
  of a storage's word, by any instruction of the program, is to a
  storage that is out (in memory, under TSO): the old storage is not
  read or written after its free, as a statement of the program's own
  instructions (PLAN.md, c26, (b)).
* `table_count_tso`, `open_file_count_tso`: the two counts, the
  table's of the view and the file's in memory, over the logical
  state `view_tso` gives.

What it rests on beyond the SC proofs: the allocators' frees and
claims drain the caller's buffer (files/fdg.lean's header: each takes
a lock first), which is why the model's are exchanges. One thread per
CPU, no preemption inside a window, and the C compiler, as in
model/DRF.lean.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
-- The clauses' ranges, of forty disjuncts: past the default search for a `Decidable`.
set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 0

namespace Files.Fdg
open Model

variable {n : Nat}

namespace Foot

/-! ## What the check says -/

variable {P : List Instr} {M : RMap}

structure Key (φ : Nat → Nat) (pc : Nat) (ins : Instr) : Prop where
  store : chkStore ins = true
  ctx : chkCtx ins = true
  wL : chkWin φ T.inL "l" pc ins = true
  wF : chkWin φ T.inF "fdt" pc ins = true
  wA : chkWinA φ pc ins = true
  wN : chkWinN φ pc ins = true
  n2 : chkN2 φ pc ins = true
  wO : chkWin φ T.hO "os" pc ins = true
  wS : chkWin φ T.hS "sl" pc ins = true
  stor : chkStor φ pc ins = true
  p : chkP φ pc ins = true
  tab : chkT φ pc ins = true
  refs : chkRefs φ pc ins = true

theorem Key.of {φ : Nat → Nat} {pc : Nat} {ins : Instr} (h : insCheck φ pc ins = true) :
    Key φ pc ins := by
  simp only [insCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-! ## A program beside the logical one -/

/-- The locals of the table's program the argument reads. -/
def klocs (x : String) : Bool :=
  x == "l" || x == "fdt" || x == "nt" || x == "ns" || x == "os" || x == "sl" || x == "nsl" ||
  x == "src" || x == "i" || x == "fd" || x == "newfd" || x == "oldfd" || x == "j"

/-- A state `s` of a program that has the table's text in it, seen
through its map `M` onto `progP`, beside a state `a` of the logical
program: each CPU at the mapped place with the table's locals, the
shares and the references it holds the logical CPU's, the words that
are neither a table's slots nor a storage's as they are, and the
tables' slots the storages' words through each table's storage and
size. -/
structure CI (M : RMap) (s a : Sys n) : Prop where
  ra : Reach progA (init n) a
  pc : ∀ c, (a.cpu c).pc = M.φ (s.cpu c).pc
  loc : ∀ c x, klocs x = true → (s.cpu c).l x = (a.cpu c).l x
  held : ∀ c, heldT (M.abs (s.cpu c)) = heldT (a.cpu c)
  heldf : ∀ c, heldF (M.abs (s.cpu c)) = heldF (a.cpu c)
  stor : ∀ t, s.g "stor" t = a.g "stor" t
  cap : ∀ t, s.g "cap" t = a.g "cap" t
  refs : ∀ t, s.g "refs" t = a.g "refs" t
  box : ∀ i, s.g "box" i = a.g "box" i
  slive : ∀ x, s.g "slive" x = a.g "slive" x
  fcnt : ∀ x, s.g "fcnt" x = a.g "fcnt" x
  view : ∀ lw pw, chan lw pw → ∀ t j, j < 1024 → a.g lw (t * 1024 + j) = viewAt s.g pw t j

theorem CI.inv {s a : Sys n} (ci : CI M s a) : Inv a := inv_reach ci.ra

/-- What the argument takes of a program `P` and its map `M`: the
check of every instruction, and every reachable state beside a state
of the logical program. files/fdg_tso.lean gives both for `progC`. -/
structure Setup (P : List Instr) (M : RMap) : Prop where
  key : ∀ pc ins, P[pc]? = some ins → insCheck M.φ pc ins = true
  ci : ∀ {n : Nat} (s : Sys n), Reach P (init n) s → ∃ a : Sys n, CI M s a

theorem Setup.key' (ok : Setup P M) {pc : Nat} {ins : Instr}
    (hins : P[pc]? = some ins) : Key M.φ pc ins := Key.of (ok.key pc ins hins)

/-- The words the module stores plainly. -/
def protW (w : String) : Prop := isP w ∨ w = "stor" ∨ w = "cap" ∨ w = "refs"

theorem isPb_iff {w : String} : isPb w = true ↔ isP w := by
  simp [isPb, isP, or_assoc]

theorem store_name {pc : Nat} {r : Ref} {e : Expr} (ok : Setup P M) (hins : P[pc]? = some (Instr.store r e)) :
    protW r.name := by
  have h := (ok.key' hins).store
  simp only [chkStore, isTb, Bool.or_eq_true, beq_iff_eq, isPb_iff] at h
  rcases h with (h | h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem no_ctx {pc : Nat} {ins : Instr} (ok : Setup P M) (hins : P[pc]? = some ins) :
    (∀ a b, ins ≠ Instr.switch a b) ∧ (∀ t p, ins ≠ Instr.ctxinit t p) := by
  have h := (ok.key' hins).ctx
  constructor
  · intro a b he; subst he; simp [chkCtx] at h
  · intro t p he; subst he; simp [chkCtx] at h

theorem win_keep {φ : Nat → Nat} {W : Nat → Bool} {y : String} {pc : Nat} {ins : Instr}
    (h : chkWin φ W y pc ins = true) (hin : W (φ pc) = true) (hd : ins.drains = false) :
    (∀ p ∈ ins.nextPcs pc, W (φ p) = true) ∧ ins.def? ≠ some y := by
  simp only [chkWin, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
  rcases h with (h | h) | h
  · rw [hin] at h; exact absurd h (by decide)
  · rw [hd] at h; exact absurd h (by decide)
  · exact ⟨fun p hp => List.all_eq_true.1 h.1 p hp, h.2⟩

theorem isZero_eval {z : Expr} (h : isZero z = true) (c : Cpu) : z.eval c = 0 := by
  simp only [isZero, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl <;> rfl

theorem refsSt_eq {φ : Nat → Nat} {pc : Nat} {ins : Instr} (h : refsSt φ pc ins = true) :
    ins = Instr.store (tRef "refs" "nt") (.lit 1) ∧ T.rNt (φ pc) = true ∧
      T.newPc (φ (pc + 1)) = true := by
  simp only [refsSt, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem nsBr_eq {φ : Nat → Nat} {pc : Nat} {ins : Instr} (h : nsBr φ pc ins = true) :
    ∃ z t, ins = Instr.br (.ne (.var "ns") z) t ∧ isZero z = true ∧
      T.hN (φ (pc + 1)) = true := by
  unfold nsBr at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hz⟩, hn⟩ := h
    exact ⟨_, _, rfl, hz, hn⟩
  · exact absurd h (by decide)

theorem ntBr_eq {φ : Nat → Nat} {pc : Nat} {ins : Instr} (h : ntBr φ pc ins = true) :
    ∃ z t, ins = Instr.br (.ne (.var "nt") z) t ∧ isZero z = true ∧
      T.hN (φ (pc + 1)) = true ∧ T.hN2 (φ t) = true := by
  unfold ntBr at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, hz⟩, hn⟩, hn2⟩ := h
    exact ⟨_, _, rfl, hz, hn, hn2⟩
  · exact absurd h (by decide)

theorem n2Br_eq {φ : Nat → Nat} {pc : Nat} {ins : Instr} (h : n2Br φ pc ins = true) :
    ∃ z t, ins = Instr.br (.eq (.var "nt") z) t ∧ isZero z = true ∧
      T.hN (φ (pc + 1)) = true := by
  unfold n2Br at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hz⟩, hn⟩ := h
    exact ⟨_, _, rfl, hz, hn⟩
  · exact absurd h (by decide)

theorem pubSt_eq {φ : Nat → Nat} {pc : Nat} {ins : Instr} (h : pubSt φ pc ins = true) :
    ins = Instr.store (tRef "stor" "fdt") (.var "ns") ∧ T.isPub (φ pc) = true ∧
      T.inL (φ (pc + 1)) = true := by
  simp only [pubSt, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- An access to a table's count: the allocator's store, or the get's
and the put's on `fdt`. -/
theorem refs_site {pc : Nat} {ins : Instr} {r : Ref} (ok : Setup P M) (hins : P[pc]? = some ins)
    (hrf : ins.ref? = some r) (hn : r.name = "refs") :
    (ins = Instr.store (tRef "refs" "nt") (.lit 1) ∧ T.rNt (M.φ pc) = true ∧
      T.newPc (M.φ (pc + 1)) = true) ∨
    (r = tRef "refs" "fdt" ∧ (T.rSh (M.φ pc) = true ∨ T.rPt (M.φ pc) = true) ∧
      ∀ r' e, ins ≠ Instr.store r' e) := by
  have h := (ok.key' hins).refs
  have hb : (r.name == "refs") = true := by simp [hn]
  simp only [chkRefs, hrf, hb, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true'] at h
  rcases h with h | ⟨⟨h1, h2⟩, h3⟩
  · exact Or.inl (refsSt_eq h)
  · refine Or.inr ⟨h1, h2, ?_⟩
    intro r' e he; subst he; simp [isSt] at h3

/-- A store to a count is the allocator's, of one. -/
theorem refs_store {pc : Nat} {r : Ref} {e : Expr} (ok : Setup P M) (hins : P[pc]? = some (Instr.store r e))
    (hn : r.name = "refs") :
    r = tRef "refs" "nt" ∧ e = .lit 1 ∧ T.rNt (M.φ pc) = true ∧
      T.newPc (M.φ (pc + 1)) = true := by
  rcases refs_site ok hins rfl hn with ⟨he, h1, h2⟩ | ⟨-, -, hns⟩
  · injection he with e1 e2
    exact ⟨e1, e2, h1, h2⟩
  · exact absurd rfl (hns r e)

/-! ## The footprint -/

/-- The tables whose storage and size a CPU may have a store pending
to, by where it stands: the section, the teardown, the allocator's
stores. -/
def tOwn (M : RMap) (c : Cpu) (t : Nat) : Prop :=
  (T.inL (M.φ c.pc) = true ∧ c.l "l" = t) ∨ (T.inF (M.φ c.pc) = true ∧ c.l "fdt" = t) ∨
  (T.inA (M.φ c.pc) = true ∧ c.l "nt" = t)

/-- The table `x` has one share, and CPU `j` holds one. -/
def Sole (M : RMap) (s : Sys n) (j : Fin n) (x : Nat) : Prop :=
  1 ≤ x ∧ s.g "refs" x = 1 ∧ 1 ≤ (heldT (M.abs (s.cpu j))).count x

/-- The tables in CPU `j`'s footprint. -/
def tfoot (M : RMap) (s : Sys n) (j : Fin n) (t : Nat) : Prop := tOwn M (s.cpu j) t ∨ Sole M s j t

/-- The storages in a CPU's hand, as far as its stores to them can be
pending. -/
def hand (M : RMap) (c : Cpu) (x : Nat) : Prop :=
  (T.hN (M.φ c.pc) = true ∧ c.l "ns" = x) ∨
  (T.hN2 (M.φ c.pc) = true ∧ c.l "nt" = 0 ∧ c.l "ns" = x) ∨
  (T.hO (M.φ c.pc) = true ∧ c.l "os" = x) ∨ (T.hS (M.φ c.pc) = true ∧ c.l "sl" = x)

/-- The storages in CPU `j`'s footprint: a table's of its footprint,
or one in its hand. -/
def sfoot (M : RMap) (s : Sys n) (j : Fin n) (x : Nat) : Prop :=
  x ≠ 0 ∧ ((∃ t, tfoot M s j t ∧ s.g "stor" t = x) ∨ hand M (s.cpu j) x)

/-- The words CPU `j`'s buffer may hold in state `s`. -/
def Pend (M : RMap) (s : Sys n) (j : Fin n) (w : String) (x : Nat) : Prop :=
  (isP w ∧ ∃ X, sfoot M s j X ∧ X * 1024 ≤ x ∧ x < X * 1024 + 1024) ∨
  ((w = "stor" ∨ w = "cap") ∧ tfoot M s j x) ∨ (w = "refs" ∧ Sole M s j x)

/-! ## Classes of pcs, by the kernel -/

/-- The lock is `fdt`'s, by one of the thirteen clauses that say so. -/
abbrev lfd (q : Nat) : Prop :=
  T.r_lIn q = true ∨ T.r_lLu q = true ∨ T.r_lCl q = true ∨ T.r_lDp q = true ∨ T.r_lGc q = true ∨
  T.r_lSc q = true ∨ T.r_lCe q = true ∨ T.r_lR1 q = true ∨ T.r_lR2 q = true ∨ T.r_lCm q = true ∨
  T.r_lUr q = true ∨ T.r_lGr q = true ∨ T.r_lSz q = true

theorem l_fdt {c : Cpu} (hl : LocOK c) (h : lfd c.pc) : c.l "l" = c.l "fdt" := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact hl.lIn (of_decide_eq_true h)
  · exact hl.lLu (of_decide_eq_true h)
  · exact hl.lCl (of_decide_eq_true h)
  · exact hl.lDp (of_decide_eq_true h)
  · exact hl.lGc (of_decide_eq_true h)
  · exact hl.lSc (of_decide_eq_true h)
  · exact hl.lCe (of_decide_eq_true h)
  · exact hl.lR1 (of_decide_eq_true h)
  · exact hl.lR2 (of_decide_eq_true h)
  · exact hl.lCm (of_decide_eq_true h)
  · exact hl.lUr (of_decide_eq_true h)
  · exact hl.lGr (of_decide_eq_true h)
  · exact hl.lSz (of_decide_eq_true h)

set_option maxRecDepth 100000 in
theorem bl_tFdt : ∀ q, q < 1251 → T.tFdt q = true →
    T.inF q = true ∨ (T.inL q = true ∧ lfd q) := by decide +kernel

set_option maxRecDepth 100000 in
theorem bl_tSrc : ∀ q, q < 1251 → T.tSrc q = true → T.inL q = true ∧ T.r_lSrc q = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem bl_tNtL : ∀ q, q < 1251 → T.tNtL q = true → T.r_ntNZ q = true ∧ T.cpL q = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem bl_sl : ∀ q, q < 1251 →
    (T.sSlI q = true ∨ T.sSlFd q = true ∨ T.sSlNew q = true ∨ T.sSlOld q = true) →
    T.r_slNZ q = true ∧ ((T.inF q = true ∧ T.r_slF q = true) ∨
      (T.inL q = true ∧ T.r_lSrc q = true ∧ T.r_slS q = true) ∨
      (T.inL q = true ∧ T.r_slF q = true ∧ lfd q)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem bl_i : ∀ q, q < 1251 → (T.sSlI q = true ∨ T.sNslI q = true) →
    (T.r_iLtN q = true ∧ T.r_nV q = true) ∨ T.r_iTd2 q = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem bl_fd : ∀ q, q < 1251 → T.sSlFd q = true →
    (T.r_fdLtN q = true ∧ T.r_nV q = true) ∨ (T.r_fdRa q = true ∧ T.r_raB q = true) ∨
    (T.r_fdRb q = true ∧ T.r_rbB q = true) := by decide +kernel

set_option maxRecDepth 100000 in
theorem bl_new : ∀ q, q < 1251 → T.sSlNew q = true → T.r_newLtN q = true ∧ T.r_nV q = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem bl_old : ∀ q, q < 1251 → T.sSlOld q = true → T.r_oldLtN q = true ∧ T.r_nV q = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem bl_nsl : ∀ q, q < 1251 → T.sNslI q = true →
    T.r_cpNsl q = true ∧ T.r_ntNZ q = true ∧ T.cpL q = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem bl_ns : ∀ q, q < 1251 → T.sNsJ q = true →
    T.hN q = true ∧ T.r_nsNZ q = true ∧ (T.zB q = true ∨ T.r_gJ2 q = true) := by decide +kernel

set_option maxRecDepth 100000 in
theorem bl_os : ∀ q, q < 1251 → T.sOsJ q = true →
    T.inL q = true ∧ T.r_lGr q = true ∧ T.r_gOs q = true ∧ T.r_gJ2 q = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem bl_pub : ∀ q, q < 1251 → T.isPub q = true → T.r_lGr q = true ∧ T.r_gOs q = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem bl_td : ∀ q, q < 1251 → T.isTd q = true → T.r_slF q = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem bl_rNt : ∀ q, q < 1251 → T.rNt q = true → T.inA q = true ∧ T.r_ntNZ q = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem bl_rPt : ∀ q, q < 1251 → T.rPt q = true → T.r_fdtPt q = true ∧ q < 702 ∨
    (T.r_fdtPt q = true ∧ 702 < q ∧ q < 705) := by decide +kernel

theorem pcLt {c : Cpu} (hl : LocOK c) : c.pc < 1251 := by have := hl.pcMax; omega

/-! ## Facts of the logical state -/

theorem inF_tearing {c : Cpu} (h : T.inF c.pc = true) : tearing c := by
  simp only [T.inF, decide_eq_true_eq] at h
  unfold tearing; omega

theorem inA_allocWin {c : Cpu} (h : T.inA c.pc = true) : allocWin c := by
  simp only [T.inA, decide_eq_true_eq] at h
  unfold allocWin; omega

/-- The footprint's table, of the logical CPU. -/
theorem tOwn_abs {s a : Sys n} (ci : CI M s a) (k : Fin n) {t : Nat} (h : tOwn M (s.cpu k) t) :
    (T.inL (a.cpu k).pc = true ∧ (a.cpu k).l "l" = t) ∨
    (T.inF (a.cpu k).pc = true ∧ (a.cpu k).l "fdt" = t) ∨
    (T.inA (a.cpu k).pc = true ∧ (a.cpu k).l "nt" = t) := by
  unfold tOwn at h
  rw [← ci.pc k, ci.loc k "l" rfl, ci.loc k "fdt" rfl, ci.loc k "nt" rfl] at h
  exact h

theorem tOwn_stake {s a : Sys n} (ci : CI M s a) (k : Fin n) {t : Nat} (h : tOwn M (s.cpu k) t) :
    stake (a.cpu k) t := by
  rcases tOwn_abs ci k h with ⟨hp, e⟩ | ⟨hp, e⟩ | ⟨hp, e⟩
  · exact Or.inl ⟨inL_holds hp, e⟩
  · exact Or.inr (Or.inr (Or.inr ⟨inF_tearing hp, e⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨inA_allocWin hp, e⟩))

/-- Who has a table in its footprint by where it stands holds a share
of it, or the table has no share. -/
theorem tOwn_share {s a : Sys n} (ci : CI M s a) (k : Fin n) {t : Nat} (h : tOwn M (s.cpu k) t) :
    a.g "refs" t = 0 ∨ 1 ≤ (heldT (a.cpu k)).count t := by
  have hI := ci.inv
  rcases tOwn_abs ci k h with ⟨hp, e⟩ | ⟨hp, e⟩ | ⟨hp, e⟩
  · right
    obtain ⟨e1, -, e3⟩ := share_hold (hI.loc k) (inL_holds hp)
    rw [← e, e1]; exact count_tab e3
  · left; rw [← e]; exact ((hI.glob k).tdTop (inF_tearing hp)).1
  · left; rw [← e]; exact ((hI.glob k).alT (inA_allocWin hp)).2.1

/-- No two CPUs have one table in their footprints. -/
theorem tfoot_apart {s : Sys n} (ok : Setup P M) (hr : Reach P (init n) s) {i j : Fin n} (hij : i ≠ j) {t : Nat}
    (hi : tfoot M s i t) (hj : tfoot M s j t) : False := by
  obtain ⟨a, ci⟩ := ok.ci _ hr
  have hI := ci.inv
  have two : ∀ {i j : Fin n}, i ≠ j → Sole M s i t →
      (a.g "refs" t = 0 ∨ 1 ≤ (heldT (a.cpu j)).count t) → False := by
    intro i j hij hs hh
    obtain ⟨h1, hrefs, hcnt⟩ := hs
    rw [ci.refs t] at hrefs
    rw [ci.held i] at hcnt
    rcases hh with h0 | hc1
    · omega
    · have := hI.refs_ge2 h1 hij; omega
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact hI.excl i j t hij (tOwn_stake ci i hi) (tOwn_stake ci j hj)
  · exact two (Ne.symm hij) hj (tOwn_share ci i hi)
  · exact two hij hi (tOwn_share ci j hj)
  · exact two hij hi (Or.inr (by rw [← ci.held j]; exact hj.2.2))

theorem hand_sown {s a : Sys n} (ci : CI M s a) (k : Fin n) {x : Nat} (hx : x ≠ 0)
    (h : hand M (s.cpu k) x) : sown (a.cpu k) x := by
  unfold hand at h
  rw [← ci.pc k, ci.loc k "ns" rfl, ci.loc k "nt" rfl, ci.loc k "os" rfl, ci.loc k "sl" rfl] at h
  refine ⟨hx, ?_⟩
  rcases h with ⟨hp, e⟩ | ⟨hp, e0, e⟩ | ⟨hp, e⟩ | ⟨hp, e⟩
  · exact Or.inl ⟨hN_sownN hp, e⟩
  · exact Or.inl ⟨hN2_sownN hp e0, e⟩
  · refine Or.inr (Or.inl ⟨?_, e⟩)
    simp only [T.hO, decide_eq_true_eq] at hp
    unfold sownO; omega
  · refine Or.inr (Or.inr ⟨?_, e⟩)
    simp only [T.hS, decide_eq_true_eq] at hp
    unfold sownS; omega

/-- No two CPUs have one storage in their footprints. -/
theorem sfoot_apart {s : Sys n} (ok : Setup P M) (hr : Reach P (init n) s) {i j : Fin n} (hij : i ≠ j) {x : Nat}
    (hi : sfoot M s i x) (hj : sfoot M s j x) : False := by
  obtain ⟨a, ci⟩ := ok.ci _ hr
  have hI := ci.inv
  obtain ⟨hx, hi⟩ := hi
  obtain ⟨-, hj⟩ := hj
  rcases hi with ⟨t, hti, ei⟩ | hi <;> rcases hj with ⟨t', htj, ej⟩ | hj
  · have ett : t = t' := by
      apply Classical.byContradiction
      intro hne
      have h1 := hI.sinj t t' hne (by rw [← ci.stor t, ei]; exact hx)
      rw [← ci.stor t, ← ci.stor t', ei, ej] at h1
      exact h1 rfl
    subst ett
    exact tfoot_apart ok hr hij hti htj
  · exact hI.spriv j x t (hand_sown ci j hx hj) (by rw [← ci.stor t]; exact ei)
  · exact hI.spriv i x t' (hand_sown ci i hx hi) (by rw [← ci.stor t']; exact ej)
  · exact hI.sexcl i j x hij (hand_sown ci i hx hi) (hand_sown ci j hx hj)

/-- A storage in a footprint is out. -/
theorem sfoot_out {s : Sys n} (ok : Setup P M) (hr : Reach P (init n) s) {j : Fin n} {x : Nat}
    (h : sfoot M s j x) : s.g "slive" x = 1 := by
  obtain ⟨a, ci⟩ := ok.ci _ hr
  have hI := ci.inv
  obtain ⟨hx, h⟩ := h
  rw [ci.slive x]
  rcases h with ⟨t, -, e⟩ | h
  · have e' : a.g "stor" t = x := by rw [← ci.stor t]; exact e
    rw [← e']; exact hI.storL t (by rw [e']; exact hx)
  · exact hI.sown_live j (hand_sown ci j hx h)

/-! ## The accesses -/

/-- The copy's new table is its copier's alone. -/
theorem sole_copy {s a : Sys n} (ci : CI M s a) (k : Fin n) (h1 : T.r_ntNZ (a.cpu k).pc = true)
    (h2 : T.cpL (a.cpu k).pc = true) : Sole M s k ((s.cpu k).l "nt") := by
  have hI := ci.inv
  have hnt : (a.cpu k).l "nt" ≠ 0 := (hI.loc k).ntNZ (of_decide_eq_true h1)
  have hcl : copyLive (a.cpu k) := by
    simp only [T.cpL, decide_eq_true_eq] at h2
    exact ⟨by omega, hnt⟩
  rw [ci.loc k "nt" rfl]
  refine ⟨by omega, ?_, ?_⟩
  · rw [ci.refs]; exact (hI.glob k).cpRefs hcl
  · rw [ci.held k]; exact count_copy hcl

/-- An access to a table's storage or size is by a CPU that has the
table in its footprint. -/
theorem acc_tab {s : Sys n} (ok : Setup P M) (hr : Reach P (init n) s) (k : Fin n) {ins : Instr} {r : Ref}
    (hins : P[(s.cpu k).pc]? = some ins) (hrf : ins.ref? = some r)
    (hn : r.name = "stor" ∨ r.name = "cap") : tfoot M s k (r.eval (s.cpu k)) := by
  obtain ⟨a, ci⟩ := ok.ci _ hr
  have hl := ci.inv.loc k
  have hpc := ci.pc k
  have hT := (ok.key' hins).tab
  have hb : isTb r.name = true := by rcases hn with h | h <;> simp [isTb, h]
  simp only [chkT, hrf, hb, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at hT
  rcases hT with ((⟨er, hq⟩ | ⟨er, hq⟩) | ⟨er, hq⟩) | ⟨er, hq⟩
  · have ev : r.eval (s.cpu k) = (s.cpu k).l "fdt" := by rw [er]; rfl
    rw [ev]; left
    rw [← hpc] at hq
    rcases bl_tFdt _ (pcLt hl) hq with h | ⟨h, hlf⟩
    · exact Or.inr (Or.inl ⟨by rw [← hpc]; exact h, rfl⟩)
    · exact Or.inl ⟨by rw [← hpc]; exact h,
        by rw [ci.loc k "l" rfl, ci.loc k "fdt" rfl]; exact l_fdt hl hlf⟩
  · have ev : r.eval (s.cpu k) = (s.cpu k).l "src" := by rw [er]; rfl
    rw [ev]; left
    rw [← hpc] at hq
    obtain ⟨h, h2⟩ := bl_tSrc _ (pcLt hl) hq
    exact Or.inl ⟨by rw [← hpc]; exact h,
      by rw [ci.loc k "l" rfl, ci.loc k "src" rfl]; exact hl.lSrc (of_decide_eq_true h2)⟩
  · have ev : r.eval (s.cpu k) = (s.cpu k).l "nt" := by rw [er]; rfl
    rw [ev]
    exact Or.inl (Or.inr (Or.inr ⟨hq, rfl⟩))
  · have ev : r.eval (s.cpu k) = (s.cpu k).l "nt" := by rw [er]; rfl
    rw [ev]; right
    rw [← hpc] at hq
    obtain ⟨h1, h2⟩ := bl_tNtL _ (pcLt hl) hq
    exact sole_copy ci k h1 h2

/-- The storage a section, the copy or the teardown has loaded into
`sl` is in the CPU's footprint. -/
theorem sl_foot {s a : Sys n} (ci : CI M s a) (k : Fin n)
    (h : T.sSlI (a.cpu k).pc = true ∨ T.sSlFd (a.cpu k).pc = true ∨ T.sSlNew (a.cpu k).pc = true ∨
      T.sSlOld (a.cpu k).pc = true) : sfoot M s k ((s.cpu k).l "sl") := by
  have hI := ci.inv
  have hl := hI.loc k
  have hg := hI.glob k
  have hpc := ci.pc k
  obtain ⟨hnz, hc⟩ := bl_sl _ (pcLt hl) h
  refine ⟨by rw [ci.loc k "sl" rfl]; exact hl.slNZ (of_decide_eq_true hnz), Or.inl ?_⟩
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine ⟨(s.cpu k).l "fdt", Or.inl (Or.inr (Or.inl ⟨by rw [← hpc]; exact h1, rfl⟩)), ?_⟩
    rw [ci.stor, ci.loc k "fdt" rfl, ci.loc k "sl" rfl]
    exact hg.slF (of_decide_eq_true h2)
  · refine ⟨(s.cpu k).l "l", Or.inl (Or.inl ⟨by rw [← hpc]; exact h1, rfl⟩), ?_⟩
    rw [ci.stor, ci.loc k "l" rfl, ci.loc k "sl" rfl, hl.lSrc (of_decide_eq_true h2)]
    exact hg.slS (of_decide_eq_true h3)
  · refine ⟨(s.cpu k).l "l", Or.inl (Or.inl ⟨by rw [← hpc]; exact h1, rfl⟩), ?_⟩
    rw [ci.stor, ci.loc k "l" rfl, ci.loc k "sl" rfl, l_fdt hl h3]
    exact hg.slF (of_decide_eq_true h2)

/-- An access to a storage's word is to a storage in its CPU's
footprint, at an index below FD_MAX. -/
theorem acc_stor {s : Sys n} (ok : Setup P M) (hr : Reach P (init n) s) (k : Fin n) {ins : Instr} {r : Ref}
    (hins : P[(s.cpu k).pc]? = some ins) (hrf : ins.ref? = some r) (hn : isP r.name) :
    ∃ x i, sfoot M s k x ∧ i < 1024 ∧ r.eval (s.cpu k) = x * 1024 + i := by
  obtain ⟨a, ci⟩ := ok.ci _ hr
  have hI := ci.inv
  have hl := hI.loc k
  have hg := hI.glob k
  have hpc := ci.pc k
  have hP := (ok.key' hins).p
  have hb : isPb r.name = true := isPb_iff.2 hn
  simp only [chkP, hrf, hb, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at hP
  have fin : ∀ S I, r = pRef r.name S I → sfoot M s k ((s.cpu k).l S) → (s.cpu k).l I < 1024 →
      ∃ x i, sfoot M s k x ∧ i < 1024 ∧ r.eval (s.cpu k) = x * 1024 + i :=
    fun S I er h1 h2 => ⟨_, _, h1, h2, by rw [er]; rfl⟩
  have hi : (T.sSlI (a.cpu k).pc = true ∨ T.sNslI (a.cpu k).pc = true) → (s.cpu k).l "i" < 1024 := by
    intro h
    rw [ci.loc k "i" rfl]
    rcases bl_i _ (pcLt hl) h with ⟨h1, h2⟩ | h1
    · have := hl.iLtN (of_decide_eq_true h1)
      have := hl.nV (of_decide_eq_true h2)
      omega
    · exact hl.iTd2 (of_decide_eq_true h1)
  rcases hP with (((((⟨er, hq⟩ | ⟨er, hq⟩) | ⟨er, hq⟩) | ⟨er, hq⟩) | ⟨er, hq⟩) | ⟨er, hq⟩) | ⟨er, hq⟩
  · rw [← hpc] at hq
    exact fin "sl" "i" er (sl_foot ci k (Or.inl hq)) (hi (Or.inl hq))
  · rw [← hpc] at hq
    refine fin "sl" "fd" er (sl_foot ci k (Or.inr (Or.inl hq))) ?_
    rw [ci.loc k "fd" rfl]
    rcases bl_fd _ (pcLt hl) hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hl.fdLtN (of_decide_eq_true h1)
      have := hl.nV (of_decide_eq_true h2)
      omega
    · have := hl.fdRa (of_decide_eq_true h1)
      have := hl.raB (of_decide_eq_true h2)
      omega
    · have := hl.fdRb (of_decide_eq_true h1)
      have := hl.rbB (of_decide_eq_true h2)
      omega
  · rw [← hpc] at hq
    refine fin "sl" "newfd" er (sl_foot ci k (Or.inr (Or.inr (Or.inl hq)))) ?_
    rw [ci.loc k "newfd" rfl]
    obtain ⟨h1, h2⟩ := bl_new _ (pcLt hl) hq
    have := hl.newLtN (of_decide_eq_true h1)
    have := hl.nV (of_decide_eq_true h2)
    omega
  · rw [← hpc] at hq
    refine fin "sl" "oldfd" er (sl_foot ci k (Or.inr (Or.inr (Or.inr hq)))) ?_
    rw [ci.loc k "oldfd" rfl]
    obtain ⟨h1, h2⟩ := bl_old _ (pcLt hl) hq
    have := hl.oldLtN (of_decide_eq_true h1)
    have := hl.nV (of_decide_eq_true h2)
    omega
  · rw [← hpc] at hq
    obtain ⟨h1, h2, h3⟩ := bl_nsl _ (pcLt hl) hq
    obtain ⟨e1, e2⟩ := hg.cpNsl (of_decide_eq_true h1)
    refine fin "nsl" "i" er ⟨by rw [ci.loc k "nsl" rfl]; exact e2, Or.inl ?_⟩ (hi (Or.inr hq))
    refine ⟨(s.cpu k).l "nt", Or.inr (sole_copy ci k h2 h3), ?_⟩
    rw [ci.stor, ci.loc k "nt" rfl, ci.loc k "nsl" rfl]; exact e1
  · have hq' := hq
    rw [← hpc] at hq
    obtain ⟨h1, h2, h3⟩ := bl_ns _ (pcLt hl) hq
    refine fin "ns" "j" er ⟨by rw [ci.loc k "ns" rfl]; exact hl.nsNZ (of_decide_eq_true h2),
      Or.inr (Or.inl ⟨by rw [← hpc]; exact h1, rfl⟩)⟩ ?_
    rw [ci.loc k "j" rfl]
    rcases h3 with h3 | h3
    · exact hl.zJ2 (by unfold zBody; exact of_decide_eq_true h3)
    · have := hl.gJ2 (of_decide_eq_true h3); omega
  · rw [← hpc] at hq
    obtain ⟨h1, h2, h3, h4⟩ := bl_os _ (pcLt hl) hq
    obtain ⟨e1, e2⟩ := hg.gOs (of_decide_eq_true h3)
    refine fin "os" "j" er ⟨by rw [ci.loc k "os" rfl]; exact e2, Or.inl ?_⟩ ?_
    · refine ⟨(s.cpu k).l "l", Or.inl (Or.inl ⟨by rw [← hpc]; exact h1, rfl⟩), ?_⟩
      rw [ci.stor, ci.loc k "l" rfl, ci.loc k "os" rfl, hl.lGr (of_decide_eq_true h2)]; exact e1
    · rw [ci.loc k "j" rfl]
      have := hl.gJ2 (of_decide_eq_true h4); omega

/-- An access to a table's count is the allocator's store to a table
whose count is zero, or is by a CPU that holds a share of the table. -/
theorem refs_acc {s : Sys n} (ok : Setup P M) (hr : Reach P (init n) s) (k : Fin n) {ins : Instr} {r : Ref}
    (hins : P[(s.cpu k).pc]? = some ins) (hrf : ins.ref? = some r) (hn : r.name = "refs") :
    s.g "refs" (r.eval (s.cpu k)) = 0 ∨
    1 ≤ (heldT (M.abs (s.cpu k))).count (r.eval (s.cpu k)) := by
  obtain ⟨a, ci⟩ := ok.ci _ hr
  have hI := ci.inv
  have hl := hI.loc k
  have hpc := ci.pc k
  rcases refs_site ok hins hrf hn with ⟨he, hq, -⟩ | ⟨er, hq, -⟩
  · left
    subst he
    have er : r = tRef "refs" "nt" := by simp only [Instr.ref?] at hrf; injection hrf with e; exact e.symm
    have ev : r.eval (s.cpu k) = (a.cpu k).l "nt" := by rw [er]; exact ci.loc k "nt" rfl
    rw [ev, ci.refs]
    rw [← hpc] at hq
    exact ((hI.glob k).alT (inA_allocWin (bl_rNt _ (pcLt hl) hq).1)).2.1
  · right
    have ev : r.eval (s.cpu k) = (a.cpu k).l "fdt" := by rw [er]; exact ci.loc k "fdt" rfl
    rw [ev, ci.held k]
    rw [← hpc] at hq
    rcases hq with hq | hq
    · simp only [T.rSh, decide_eq_true_eq] at hq
      rw [hl.fdtSh hq]; exact count_tab (by omega)
    · have hq2 := bl_rPt _ (pcLt hl) hq
      have hf : T.r_fdtPt (a.cpu k).pc = true := by rcases hq2 with h | h <;> exact h.1
      rw [hl.fdtPt (of_decide_eq_true hf)]
      apply count_pos_of_mem
      have hnd : ¬ ptDropped (a.cpu k) := by unfold ptDropped; omega
      simp [heldT, hnd]

/-- Two CPUs cannot each hold a share of a table whose count is one. -/
theorem two_holders {s : Sys n} (ok : Setup P M) (hr : Reach P (init n) s) {i j : Fin n} (hij : i ≠ j) {x : Nat}
    (h1 : 1 ≤ x) (hrefs : s.g "refs" x = 1) (hi : 1 ≤ (heldT (M.abs (s.cpu i))).count x)
    (hj : 1 ≤ (heldT (M.abs (s.cpu j))).count x) : False := by
  obtain ⟨a, ci⟩ := ok.ci _ hr
  rw [ci.held] at hi hj
  have := ci.inv.refs_ge2 h1 hij
  rw [← ci.refs x, hrefs] at this
  omega

/-! ## The footprint across a step -/

theorem step_br {prog : List Instr} (s : Sys n) (k : Fin n) (v : Nat) {cnd : Cond} {t : Nat}
    (hins : prog[(s.cpu k).pc]? = some (Instr.br cnd t)) :
    (step prog s k v).cpu k =
      { s.cpu k with pc := if cnd.eval (s.cpu k) then (s.cpu k).pc + 1 else t } := by
  rw [step_exec prog s k v hins (fun a b h => nomatch h) (fun t p h => nomatch h)]
  simp [execInstr]

theorem held_new {c : Cpu} (h : T.newPc c.pc = true) : c.l "nt" ∈ heldT c := by
  simp only [T.newPc, decide_eq_true_eq] at h
  rcases h with h | h | h <;> simp [heldT, h]

/-- After the allocator's count store the table is its maker's alone. -/
theorem sole_new {s : Sys n} (ok : Setup P M) (hr : Reach P (init n) s) (k : Fin n) (v : Nat)
    (hins : P[(s.cpu k).pc]? = some (Instr.store (tRef "refs" "nt") (.lit 1)))
    (hq : T.rNt (M.φ (s.cpu k).pc) = true) (hnew : T.newPc (M.φ ((s.cpu k).pc + 1)) = true) :
    Sole M (step P s k v) k ((s.cpu k).l "nt") := by
  obtain ⟨a, ci⟩ := ok.ci _ hr
  have hl := ci.inv.loc k
  rw [← ci.pc k] at hq
  refine ⟨?_, ?_, ?_⟩
  · rw [ci.loc k "nt" rfl]
    have := hl.ntNZ (of_decide_eq_true (bl_rNt _ (pcLt hl) hq).2)
    omega
  · rw [step_store s k v hins]
    simp [Store.set_def, tRef, Expr.eval]
  · have hr' : Reach P (init n) (step P s k v) := Reach.next k v hr
    obtain ⟨a', ci'⟩ := ok.ci _ hr'
    have hst := step_store (prog := P) s k v hins
    have hpc' : (a'.cpu k).pc = M.φ ((s.cpu k).pc + 1) := by
      rw [ci'.pc k, hst]; simp only [upd_same]
    have hnt' : (a'.cpu k).l "nt" = (s.cpu k).l "nt" := by
      rw [← ci'.loc k "nt" rfl, hst]; simp only [upd_same]
    rw [ci'.held k, ← hnt']
    apply count_pos_of_mem
    exact held_new (by rw [hpc']; exact hnew)

/-- The sole holder stays the sole holder across its own instructions
that do not drain: its count is the table's whole count, which only a
read-modify-write moves. -/
theorem sole_own {s : Sys n} (ok : Setup P M) (hr : Reach P (init n) s) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : P[(s.cpu k).pc]? = some ins) (hd : ins.drains = false) {x : Nat}
    (h : Sole M s k x) : Sole M (step P s k v) k x := by
  obtain ⟨h1, hrefs, hcnt⟩ := h
  have hr' : Reach P (init n) (step P s k v) := Reach.next k v hr
  obtain ⟨a, ci⟩ := ok.ci _ hr
  obtain ⟨a', ci'⟩ := ok.ci _ hr'
  have hI := ci.inv
  have hI' := ci'.inv
  have hrefs' : (step P s k v).g "refs" x = 1 := by
    by_cases hx : ∃ r e, ins = Instr.store r e ∧ r.name = "refs" ∧ r.eval (s.cpu k) = x
    · obtain ⟨r, e, rfl, hn, ev⟩ := hx
      have ee := (refs_store ok hins hn).2.1
      rw [step_store s k v hins, ee]
      simp [Store.set_def, hn, ev, Expr.eval]
    · rw [step_g_frame P s k v hins (fun r hwr hh => hx ?_), hrefs]
      obtain ⟨e, rfl⟩ := Instr.wref_plain hwr hd
      exact ⟨r, e, rfl, hh.1.symm, hh.2.symm⟩
  have hbox' : (step P s k v).g "box" 0 = s.g "box" 0 := by
    apply step_g_frame P s k v hins
    intro r hwr hh
    obtain ⟨e, rfl⟩ := Instr.wref_plain hwr hd
    have hp := store_name ok hins
    rw [← hh.1] at hp
    simp [protW, isP] at hp
  refine ⟨h1, hrefs', ?_⟩
  rw [ci.held k] at hcnt
  rw [ci'.held k]
  have e := hI.tcount x h1
  have e' := hI'.tcount x h1
  rw [← ci.refs x, hrefs] at e
  rw [← ci'.refs x, hrefs', ← ci'.box 0, hbox', ci.box 0] at e'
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
        rw [← ci'.held c, ← ci.held c, step_cpu_ne s k c v hck]
      rw [hsame]
      have := cpuSum_ge2 a.cpu (fun c => (heldT c).count x) hck
      omega
  have := cpuSum_eq_zero (cpu := a'.cpu) (h := fun c => (heldT c).count x) hall
  omega

/-- No other CPU's step moves a sole holder's count: one that wrote
it would hold a share too. -/
theorem sole_other {s : Sys n} (ok : Setup P M) (hr : Reach P (init n) s) {k j : Fin n} (hjk : j ≠ k) (v : Nat)
    {x : Nat} (h : Sole M s j x) : Sole M (step P s k v) j x := by
  obtain ⟨h1, hrefs, hcnt⟩ := h
  refine ⟨h1, ?_, by rw [step_cpu_ne s k j v hjk]; exact hcnt⟩
  rcases hins : P[(s.cpu k).pc]? with _ | ins
  · rw [step_none hins]; exact hrefs
  · rw [step_g_frame P s k v hins (fun r hwr hh => ?_), hrefs]
    rcases refs_acc ok hr k hins (Instr.wref_ref hwr) hh.1.symm with h0 | hc1
    · rw [← hh.2, hrefs] at h0; omega
    · rw [← hh.2] at hc1
      exact two_holders ok hr hjk h1 hrefs hcnt hc1

/-- A table in the footprint by where its CPU stands is in the
footprint after an instruction that does not drain: still by where
it stands, or, after the allocator's count store, as its maker's
alone. -/
theorem tOwn_keep {s : Sys n} (ok : Setup P M) (hr : Reach P (init n) s) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : P[(s.cpu k).pc]? = some ins) (hd : ins.drains = false) {t : Nat}
    (h : tOwn M (s.cpu k) t) : tfoot M (step P s k v) k t := by
  have hs := (no_ctx ok hins).1
  have hpc := step_pc_mem (prog := P) s k v hins hs
  have K := ok.key' hins
  rcases h with ⟨hp, e⟩ | ⟨hp, e⟩ | ⟨hp, e⟩
  · obtain ⟨h1, h2⟩ := win_keep K.wL hp hd
    exact Or.inl (Or.inl ⟨h1 _ hpc, by rw [step_keeps_local P s k v hins hs h2]; exact e⟩)
  · obtain ⟨h1, h2⟩ := win_keep K.wF hp hd
    exact Or.inl (Or.inr (Or.inl ⟨h1 _ hpc,
      by rw [step_keeps_local P s k v hins hs h2]; exact e⟩))
  · have hA := K.wA
    simp only [chkWinA, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne,
      ne_eq] at hA
    rcases hA with ((hA | hA) | hA) | hA
    · rw [hp] at hA; exact absurd hA (by decide)
    · rw [hd] at hA; exact absurd hA (by decide)
    · exact Or.inl (Or.inr (Or.inr ⟨List.all_eq_true.1 hA.1 _ hpc,
        by rw [step_keeps_local P s k v hins hs hA.2]; exact e⟩))
    · obtain ⟨he, hq, hnew⟩ := refsSt_eq hA
      subst he
      right; rw [← e]
      exact sole_new ok hr k v hins hq hnew

theorem tfoot_keep {s : Sys n} (ok : Setup P M) (hr : Reach P (init n) s) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : P[(s.cpu k).pc]? = some ins) (hd : ins.drains = false) {t : Nat}
    (h : tfoot M s k t) : tfoot M (step P s k v) k t := by
  rcases h with h | h
  · exact tOwn_keep ok hr k v hins hd h
  · exact Or.inr (sole_own ok hr k v hins hd h)

/-- A storage in hand is in the footprint after an instruction that
does not drain: still in hand, or, after a growth's publication, the
table's. -/
theorem hand_keep {s : Sys n} (ok : Setup P M) (hr : Reach P (init n) s) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : P[(s.cpu k).pc]? = some ins) (hd : ins.drains = false) {x : Nat} (hx : x ≠ 0)
    (h : hand M (s.cpu k) x) : sfoot M (step P s k v) k x := by
  have hs := (no_ctx ok hins).1
  have hpc := step_pc_mem (prog := P) s k v hins hs
  have K := ok.key' hins
  refine ⟨hx, ?_⟩
  rcases h with ⟨hp, e⟩ | ⟨hp, e0, e⟩ | ⟨hp, e⟩ | ⟨hp, e⟩
  · have hN := K.wN
    simp only [chkWinN, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne,
      ne_eq] at hN
    rcases hN with ((((hN | hN) | hN) | hN) | hN) | hN
    · rw [hp] at hN; exact absurd hN (by decide)
    · rw [hd] at hN; exact absurd hN (by decide)
    · exact Or.inr (Or.inl ⟨List.all_eq_true.1 hN.1 _ hpc,
        by rw [step_keeps_local P s k v hins hs hN.2]; exact e⟩)
    · obtain ⟨z, t, he, hz, hnx⟩ := nsBr_eq hN
      subst he
      have hcpu : (step P s k v).cpu k = { s.cpu k with pc := (s.cpu k).pc + 1 } := by
        rw [step_br s k v hins]
        have hcnd : (Cond.ne (.var "ns") z).eval (s.cpu k) = true := by
          simp [Cond.eval, Expr.eval, isZero_eval hz, e, hx]
        rw [hcnd]; rfl
      exact Or.inr (Or.inl ⟨by rw [hcpu]; exact hnx, by rw [hcpu]; exact e⟩)
    · obtain ⟨z, t, he, hz, hnx, hn2⟩ := ntBr_eq hN
      subst he
      by_cases hnt : (s.cpu k).l "nt" = 0
      · have hcpu : (step P s k v).cpu k = { s.cpu k with pc := t } := by
          rw [step_br s k v hins]
          have hcnd : (Cond.ne (.var "nt") z).eval (s.cpu k) = false := by
            simp [Cond.eval, Expr.eval, isZero_eval hz, hnt]
          rw [hcnd]; rfl
        exact Or.inr (Or.inr (Or.inl ⟨by rw [hcpu]; exact hn2, by rw [hcpu]; exact hnt,
          by rw [hcpu]; exact e⟩))
      · have hcpu : (step P s k v).cpu k = { s.cpu k with pc := (s.cpu k).pc + 1 } := by
          rw [step_br s k v hins]
          have hcnd : (Cond.ne (.var "nt") z).eval (s.cpu k) = true := by
            simp [Cond.eval, Expr.eval, isZero_eval hz, hnt]
          rw [hcnd]; rfl
        exact Or.inr (Or.inl ⟨by rw [hcpu]; exact hnx, by rw [hcpu]; exact e⟩)
    · obtain ⟨he, hq, hnx⟩ := pubSt_eq hN
      subst he
      obtain ⟨a, ci⟩ := ok.ci _ hr
      have hl := ci.inv.loc k
      have hlf : (s.cpu k).l "l" = (s.cpu k).l "fdt" := by
        rw [ci.loc k "l" rfl, ci.loc k "fdt" rfl]
        rw [← ci.pc k] at hq
        exact hl.lGr (of_decide_eq_true (bl_pub _ (pcLt hl) hq).1)
      have hst := step_store (prog := P) s k v hins
      refine Or.inl ⟨(s.cpu k).l "fdt", Or.inl (Or.inl ⟨?_, ?_⟩), ?_⟩
      · rw [hst]; simp only [upd_same]; exact hnx
      · rw [hst]; simp only [upd_same]; exact hlf
      · rw [hst]; simp [Store.set_def, tRef, Expr.eval, e]
  · have h2 := K.n2
    simp only [chkN2, Bool.or_eq_true, Bool.not_eq_true'] at h2
    rcases h2 with h2 | h2
    · rw [hp] at h2; exact absurd h2 (by decide)
    · obtain ⟨z, t, he, hz, hnx⟩ := n2Br_eq h2
      subst he
      have hcpu : (step P s k v).cpu k = { s.cpu k with pc := (s.cpu k).pc + 1 } := by
        rw [step_br s k v hins]
        have hcnd : (Cond.eq (.var "nt") z).eval (s.cpu k) = true := by
          simp [Cond.eval, Expr.eval, isZero_eval hz, e0]
        rw [hcnd]; rfl
      exact Or.inr (Or.inl ⟨by rw [hcpu]; exact hnx, by rw [hcpu]; exact e⟩)
  · obtain ⟨h1, h2⟩ := win_keep K.wO hp hd
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1 _ hpc,
      by rw [step_keeps_local P s k v hins hs h2]; exact e⟩)))
  · obtain ⟨h1, h2⟩ := win_keep K.wS hp hd
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1 _ hpc,
      by rw [step_keeps_local P s k v hins hs h2]; exact e⟩)))

/-- A table's storage is in the footprint after an instruction that
does not drain: still the table's, or, where the instruction stored
the table's storage, in hand. -/
theorem tpart_keep {s : Sys n} (ok : Setup P M) (hr : Reach P (init n) s) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : P[(s.cpu k).pc]? = some ins) (hd : ins.drains = false) {t x : Nat} (hx : x ≠ 0)
    (ht : tfoot M s k t) (e : s.g "stor" t = x) : sfoot M (step P s k v) k x := by
  have ht' : tfoot M (step P s k v) k t := tfoot_keep ok hr k v hins hd ht
  refine ⟨hx, ?_⟩
  by_cases hst : ∃ r e', ins = Instr.store r e' ∧ r.name = "stor" ∧ r.eval (s.cpu k) = t
  · obtain ⟨r, e', rfl, hn, ev⟩ := hst
    obtain ⟨a, ci⟩ := ok.ci _ hr
    have hI := ci.inv
    have hl := hI.loc k
    have hg := hI.glob k
    have hpc := ci.pc k
    have hS := (ok.key' hins).stor
    have hb : (r.name == "stor") = true := by simp [hn]
    simp only [chkStor, hb, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq] at hS
    have hcpu := step_store (prog := P) s k v hins
    rcases hS with (⟨er, hq⟩ | ⟨⟨er, hq⟩, hnx⟩) | ⟨⟨er, hq⟩, hnx⟩
    · exfalso
      have ev' : t = (s.cpu k).l "nt" := by rw [← ev, er]; rfl
      have h0 := hg.alStor0 (Or.inr (Or.inr (Or.inr (by
        rw [hpc]; simp only [T.inAs, decide_eq_true_eq] at hq; omega))))
      apply hx
      rw [← e, ev', ci.stor, ci.loc k "nt" rfl]; exact h0
    · have ev' : t = (s.cpu k).l "fdt" := by rw [← ev, er]; rfl
      rw [← hpc] at hq
      have h0 := (hg.gOs (of_decide_eq_true (bl_pub _ (pcLt hl) hq).2)).1
      have ex : (s.cpu k).l "os" = x := by
        rw [← e, ev', ci.stor, ci.loc k "fdt" rfl, ci.loc k "os" rfl]; exact h0.symm
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)))
      · rw [hcpu]; simp only [upd_same]; exact hnx
      · rw [hcpu]; simp only [upd_same]; exact ex
    · have ev' : t = (s.cpu k).l "fdt" := by rw [← ev, er]; rfl
      rw [← hpc] at hq
      have h0 := hg.slF (of_decide_eq_true (bl_td _ (pcLt hl) hq))
      have ex : (s.cpu k).l "sl" = x := by
        rw [← e, ev', ci.stor, ci.loc k "fdt" rfl, ci.loc k "sl" rfl]; exact h0.symm
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩)))
      · rw [hcpu]; simp only [upd_same]; exact hnx
      · rw [hcpu]; simp only [upd_same]; exact ex
  · refine Or.inl ⟨t, ht', ?_⟩
    rw [step_g_frame P s k v hins (fun r hwr hh => hst ?_), e]
    obtain ⟨e', rfl⟩ := Instr.wref_plain hwr hd
    exact ⟨r, e', rfl, hh.1.symm, hh.2.symm⟩

theorem sfoot_keep {s : Sys n} (ok : Setup P M) (hr : Reach P (init n) s) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : P[(s.cpu k).pc]? = some ins) (hd : ins.drains = false) {x : Nat}
    (h : sfoot M s k x) : sfoot M (step P s k v) k x := by
  obtain ⟨hx, h⟩ := h
  rcases h with ⟨t, ht, e⟩ | h
  · exact tpart_keep ok hr k v hins hd hx ht e
  · exact hand_keep ok hr k v hins hd hx h

theorem tfoot_other {s : Sys n} (ok : Setup P M) (hr : Reach P (init n) s) {k j : Fin n} (hjk : j ≠ k) (v : Nat)
    {t : Nat} (h : tfoot M s j t) : tfoot M (step P s k v) j t := by
  rcases h with h | h
  · left; rw [step_cpu_ne s k j v hjk]; exact h
  · exact Or.inr (sole_other ok hr hjk v h)

theorem sfoot_other {s : Sys n} (ok : Setup P M) (hr : Reach P (init n) s) {k j : Fin n} (hjk : j ≠ k) (v : Nat)
    {x : Nat} (h : sfoot M s j x) : sfoot M (step P s k v) j x := by
  obtain ⟨hx, h⟩ := h
  refine ⟨hx, ?_⟩
  rcases h with ⟨t, ht, e⟩ | h
  · refine Or.inl ⟨t, tfoot_other ok hr hjk v ht, ?_⟩
    rcases hins : P[(s.cpu k).pc]? with _ | ins
    · rw [step_none hins]; exact e
    · rw [step_g_frame P s k v hins (fun r hwr hh => ?_), e]
      have hk := acc_tab ok hr k hins (Instr.wref_ref hwr) (Or.inl hh.1.symm)
      rw [← hh.2] at hk
      exact tfoot_apart ok hr (Ne.symm hjk) hk ht
  · right; rw [step_cpu_ne s k j v hjk]; exact h

/-- The footprint discipline of model/DRF.lean holds of the program. -/
theorem footprint (ok : Setup P M) : Footprint (n := n) P protW (Pend M) where
  plain := fun _ _ _ h => store_name ok h
  pendProt := fun _ _ _ _ h => by
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · rcases h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  noSwitch := fun _ _ _ a b h => absurd rfl ((no_ctx ok h).1 a b)
  keepOwn := fun s hr k v ins hins hdr w x hp => by
    rcases hp with ⟨hw, X, hf, h1, h2⟩ | ⟨hw, ht⟩ | ⟨hw, hsole⟩
    · exact Or.inl ⟨hw, X, sfoot_keep ok hr k v hins hdr hf, h1, h2⟩
    · exact Or.inr (Or.inl ⟨hw, tfoot_keep ok hr k v hins hdr ht⟩)
    · exact Or.inr (Or.inr ⟨hw, sole_own ok hr k v hins hdr hsole⟩)
  keepOther := fun s hr k j v hjk w x hp => by
    rcases hp with ⟨hw, X, hf, h1, h2⟩ | ⟨hw, ht⟩ | ⟨hw, hsole⟩
    · exact Or.inl ⟨hw, X, sfoot_other ok hr hjk v hf, h1, h2⟩
    · exact Or.inr (Or.inl ⟨hw, tfoot_other ok hr hjk v ht⟩)
    · exact Or.inr (Or.inr ⟨hw, sole_other ok hr hjk v hsole⟩)
  stored := fun s hr k v r e hins => by
    rcases store_name ok hins with hn | hn | hn | hn
    · obtain ⟨X, i, hf, hi, ev⟩ := acc_stor ok hr k hins rfl hn
      exact Or.inl ⟨hn, X, sfoot_keep ok hr k v hins rfl hf, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨Or.inl hn,
        tfoot_keep ok hr k v hins rfl (acc_tab ok hr k hins rfl (Or.inl hn))⟩)
    · exact Or.inr (Or.inl ⟨Or.inr hn,
        tfoot_keep ok hr k v hins rfl (acc_tab ok hr k hins rfl (Or.inr hn))⟩)
    · obtain ⟨er, ee, hq, hnew⟩ := refs_store ok hins hn
      subst er; subst ee
      exact Or.inr (Or.inr ⟨hn, sole_new ok hr k v hins hq hnew⟩)
  apartPend := fun s hr i j hij w x hi hj => by
    rcases hi with ⟨hwi, X, hfi, a1, a2⟩ | ⟨hwi, hti⟩ | ⟨hwi, hsi⟩ <;>
      rcases hj with ⟨hwj, X', hfj, b1, b2⟩ | ⟨hwj, htj⟩ | ⟨hwj, hsj⟩
    · have : X = X' := by omega
      subst this; exact sfoot_apart ok hr hij hfi hfj
    · rcases hwj with h | h <;> (rw [h] at hwi; simp [isP] at hwi)
    · rw [hwj] at hwi; simp [isP] at hwi
    · rcases hwi with h | h <;> (rw [h] at hwj; simp [isP] at hwj)
    · exact tfoot_apart ok hr hij hti htj
    · rcases hwi with h | h <;> (rw [h] at hwj; exact absurd hwj (by decide))
    · rw [hwi] at hwj; simp [isP] at hwj
    · rcases hwj with h | h <;> (rw [h] at hwi; exact absurd hwi (by decide))
    · exact two_holders ok hr hij hsi.1 hsi.2.1 hsi.2.2 hsj.2.2
  apartAcc := fun s hr i j hij ins r hins hrf _ hp => by
    rcases hp with ⟨hw, X', hfj, b1, b2⟩ | ⟨hw, htj⟩ | ⟨hw, hsj⟩
    · obtain ⟨X, idx, hfi, hidx, ev⟩ := acc_stor ok hr i hins hrf hw
      rw [ev] at b1 b2
      have : X = X' := by omega
      subst this; exact sfoot_apart ok hr hij hfi hfj
    · exact tfoot_apart ok hr hij (acc_tab ok hr i hins hrf hw) htj
    · rcases refs_acc ok hr i hins hrf hw with h0 | h1
      · rw [hsj.2.1] at h0; omega
      · exact two_holders ok hr hij hsj.1 hsj.2.1 h1 hsj.2.2

/-! ## The theorems, of any program with the table's text in it -/

/-- Every state the program reaches under TSO has, with its store
buffers drained, a state the program reaches under SC. -/
theorem tso (ok : Setup P M) {T : SysT n} (h : ReachT P (initT n) T) : Reach P (init n) T.view :=
  (drf_tso_foot (footprint ok) h).1

/-- A word the module does not store plainly is in memory as the view
has it. -/
theorem unprot_tso (ok : Setup P M) {T : SysT n} (h : ReachT P (initT n) T) {w : String}
    (hw : ¬ protW w) (x : Nat) : T.view.g w x = T.g w x := by
  obtain ⟨-, hb⟩ := drf_tso_foot (footprint ok) h
  simp only [SysT.view_g]
  apply drainAll_at
  intro j e he ⟨h1, _⟩
  exact hw (h1 ▸ (footprint ok).pendProt _ _ _ _ (hb j e he))

/-- A store pending to a storage's word is to a storage that is out,
in memory, and that no other CPU has in its footprint: no other CPU
has a store pending to it or reads or writes a word of it. -/
theorem storage_pending_tso (ok : Setup P M) {T : SysT n} (h : ReachT P (initT n) T) (j : Fin n)
    (e : String × Nat × Nat) (he : e ∈ T.buf j) (hn : isP e.1) :
    ∃ x, x ≠ 0 ∧ x * 1024 ≤ e.2.1 ∧ e.2.1 < x * 1024 + 1024 ∧ T.g "slive" x = 1 ∧
      ∀ j', j' ≠ j → ¬ sfoot M T.view j' x := by
  obtain ⟨hr, hb⟩ := drf_tso_foot (footprint ok) h
  rcases hb j e he with ⟨-, x, hf, h1, h2⟩ | ⟨hw, -⟩ | ⟨hw, -⟩
  · refine ⟨x, hf.1, h1, h2, ?_, fun j' hj hf' => sfoot_apart ok hr hj hf' hf⟩
    rw [← unprot_tso ok h (by simp [protW, isP]) x]
    exact sfoot_out ok hr hf
  · rcases hw with hw | hw <;> (rw [hw] at hn; simp [isP] at hn)
  · rw [hw] at hn; simp [isP] at hn

/-- A store pending to a table's storage or size is to a table its
CPU has in its footprint, and no other CPU has. -/
theorem table_pending_tso (ok : Setup P M) {T : SysT n} (h : ReachT P (initT n) T) (j : Fin n)
    (e : String × Nat × Nat) (he : e ∈ T.buf j) (hn : e.1 = "stor" ∨ e.1 = "cap") :
    tfoot M T.view j e.2.1 ∧ ∀ j', j' ≠ j → ¬ tfoot M T.view j' e.2.1 := by
  obtain ⟨hr, hb⟩ := drf_tso_foot (footprint ok) h
  rcases hb j e he with ⟨hw, -⟩ | ⟨-, ht⟩ | ⟨hw, -⟩
  · rcases hn with hn | hn <;> (rw [hn] at hw; simp [isP] at hw)
  · exact ⟨ht, fun j' hj ht' => tfoot_apart ok hr hj ht' ht⟩
  · rcases hn with hn | hn <;> (rw [hn] at hw; exact absurd hw (by decide))

/-- A store pending to a table's count is to a table whose count is
one and of which its CPU holds a share; no other CPU does. -/
theorem count_pending_tso (ok : Setup P M) {T : SysT n} (h : ReachT P (initT n) T) (j : Fin n)
    (e : String × Nat × Nat) (he : e ∈ T.buf j) (hn : e.1 = "refs") :
    T.view.g "refs" e.2.1 = 1 ∧
    ∀ c, c ≠ j → (heldT (M.abs (T.cpu c))).count e.2.1 = 0 := by
  obtain ⟨hr, hb⟩ := drf_tso_foot (footprint ok) h
  rcases hb j e he with ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨-, h1, hrefs, hcnt⟩
  · rw [hn] at hw; simp [isP] at hw
  · rcases hw with hw | hw <;> (rw [hn] at hw; exact absurd hw (by decide))
  · refine ⟨hrefs, fun c hcj => ?_⟩
    apply Classical.byContradiction
    intro hne
    exact two_holders ok hr hcj h1 hrefs (Nat.pos_of_ne_zero hne) hcnt

/-- **No storage is read or written after its free** (SC). Every load
and every store of a storage's word, by any instruction of the
program, is to a storage that is out, at an index below FD_MAX. -/
theorem access_out (ok : Setup P M) {s : Sys n} (hr : Reach P (init n) s) (k : Fin n)
    {ins : Instr} {r : Ref} (hins : P[(s.cpu k).pc]? = some ins) (hrf : ins.ref? = some r)
    (hn : isP r.name) :
    ∃ x i, i < 1024 ∧ r.eval (s.cpu k) = x * 1024 + i ∧ x ≠ 0 ∧ s.g "slive" x = 1 := by
  obtain ⟨x, i, hf, hi, ev⟩ := acc_stor ok hr k hins hrf hn
  exact ⟨x, i, hi, ev, hf.1, sfoot_out ok hr hf⟩

/-- The same under TSO, of memory itself: the storage is out in
memory when the instruction is about to run. -/
theorem access_out_tso (ok : Setup P M) {T : SysT n} (h : ReachT P (initT n) T) (k : Fin n)
    {ins : Instr} {r : Ref} (hins : P[(T.cpu k).pc]? = some ins) (hrf : ins.ref? = some r)
    (hn : isP r.name) :
    ∃ x i, i < 1024 ∧ r.eval (T.cpu k) = x * 1024 + i ∧ x ≠ 0 ∧ T.g "slive" x = 1 := by
  obtain ⟨x, i, hi, ev, hx, hl⟩ := access_out ok (tso ok h) k (s := T.view) hins hrf hn
  refine ⟨x, i, hi, ev, hx, ?_⟩
  rw [← unprot_tso ok h (by simp [protW, isP]) x]; exact hl

/-- The view beside the logical program. -/
theorem view_tso (ok : Setup P M) {T : SysT n} (h : ReachT P (initT n) T) :
    ∃ a : Sys n, CI M T.view a := ok.ci _ (tso ok h)

/-- A sum over the CPUs seen through a map is the sum over the related
state's, where each CPU's term is the same. -/
theorem cpuSum_abs {f : Cpu → Nat} {cpu cpu' : Fin n → Cpu} (g : Cpu → Cpu)
    (e : ∀ c, f (g (cpu c)) = f (cpu' c)) : cpuSum cpu (fun c => f (g c)) = cpuSum cpu' f := by
  unfold cpuSum; congr 1; exact List.map_congr_left (fun c _ => e c)

/-- The share count: a table's count is the shares held and the one
in the box. -/
theorem table_count (ok : Setup P M) {s : Sys n} (h : Reach P (init n) s) (t : Nat) (ht : 1 ≤ t) :
    s.g "refs" t = (if s.g "box" 0 = t then 1 else 0) +
      cpuSum s.cpu (fun c => (heldT (M.abs c)).count t) := by
  obtain ⟨a, ci⟩ := ok.ci _ h
  rw [ci.refs, ci.box, ci.inv.tcount t ht,
    cpuSum_abs (f := fun c => (heldT c).count t) (cpu' := a.cpu) M.abs
      (fun c => by rw [ci.held c])]

/-- The share count under TSO, of the view (the box is in memory as
it is). -/
theorem table_count_tso (ok : Setup P M) {T : SysT n} (h : ReachT P (initT n) T) (t : Nat)
    (ht : 1 ≤ t) :
    T.view.g "refs" t = (if T.g "box" 0 = t then 1 else 0) +
      cpuSum T.cpu (fun c => (heldT (M.abs c)).count t) := by
  rw [← unprot_tso ok h (by simp [protW, isP]) 0]
  exact table_count ok (tso ok h) t ht

/-- The open-file count, over the logical state the program stands
beside: a file's count is the slots naming it there (each a
storage's word here, through its table) plus the references the CPUs
hold. -/
theorem open_file_count (ok : Setup P M) {s : Sys n} (h : Reach P (init n) s) :
    ∃ a : Sys n, CI M s a ∧ ∀ x, 1 ≤ x →
      s.g "fcnt" x = countBelow a.g "slot" x SB +
        cpuSum s.cpu (fun c => (heldF (M.abs c)).count x) := by
  obtain ⟨a, ci⟩ := ok.ci _ h
  refine ⟨a, ci, fun x hx => ?_⟩
  rw [ci.fcnt, ci.inv.fcount x hx,
    cpuSum_abs (f := fun c => (heldF c).count x) (cpu' := a.cpu) M.abs
      (fun c => by rw [ci.heldf c])]

/-- The open-file count under TSO: the count in memory. -/
theorem open_file_count_tso (ok : Setup P M) {T : SysT n} (h : ReachT P (initT n) T) :
    ∃ a : Sys n, CI M T.view a ∧ ∀ x, 1 ≤ x →
      T.g "fcnt" x = countBelow a.g "slot" x SB +
        cpuSum T.cpu (fun c => (heldF (M.abs c)).count x) := by
  obtain ⟨a, ci, hc⟩ := open_file_count ok (tso ok h)
  refine ⟨a, ci, fun x hx => ?_⟩
  rw [← unprot_tso ok h (by simp [protW, isP]) x]
  exact hc x hx

end Foot
end Files.Fdg
