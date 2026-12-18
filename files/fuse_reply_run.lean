-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fuse_reply

/-!
# files/fuse_reply_run.lean

The theorems of files/fuse_reply.lean's functions, each of one CPU
running it alone from its first instruction (`run`: the instructions
of model/Sem.lean one after another, every read of the reply kept as
a trace of its address and width). A function reads nothing another
CPU writes but the reply, which is in the calling thread's own
buffer (files/fuse_node_glue.c), and writes only the caller's result
structure, so alone is how it runs.

The fixed shapes (`fuse_reply_entry`, `_attr`, `_open`, `_init`,
`_statfs`, `_write`), by one argument over a table decided on each
listing (`okF`: the first
instruction is `err = 1`, the second the test of the length against
the shape's size, every read after it at `p + k` with `k` and its
width inside the size, no instruction writes `p` or `len`, every
move goes forward):

* `*_inside`: every read is of `w` bytes at `a` with `p ≤ a` and
  `a + w ≤ p + len`.
* `*_ends`: the run is over within the listing's length.
* `*_whole`: an answer of `err = 0` is of a reply whose length is
  the shape's: one of another length is refused, none of it read.

`write_ok` also proves the exact return code and the stored count
for a well-sized reply reporting at most the requested size.

`fuse_reply_read`: `read_ok`, `err = 0` exactly when `len ≤ n`.

The directory stream (`fuse_reply_dirents`), by an invariant and a
ranking measure over its listing, as files/fuse_opts_run.lean has
them:

* `dir_inside`: every read is inside the reply's `len` bytes: the
  header's four words only where 24 bytes are left, a name's byte
  only inside a record whose padded length is left.
* `dir_ends`: the walk is over within `len * dirW + dirC`
  instructions, whatever the bytes are: a record takes the walk at
  least 32 bytes on, and a name is at most NAME_MAX bytes.
* `dir_whole`: an answer of `err = 0` with no record refused by the
  packer (`full = 0`) has walked exactly `len` bytes: no record was
  cut short and no byte left over.

What `dirent_pack` answers is any number here (the word `apack`):
its own theorem is files/pack.lean's.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.FuseReply
open Model

/-! ## One CPU, alone -/

/-- Memory, the CPU, and the reads of the reply so far: address and
width. -/
abbrev St := Store × Cpu × List (Nat × Nat)

def isReply (nm : String) : Bool := nm == "r8" || nm == "r32" || nm == "r64"
def width (nm : String) : Nat := if nm = "r8" then 1 else if nm = "r32" then 4 else 8

def rd (c : Cpu) : Instr → List (Nat × Nat)
  | .load _ r => if isReply r.name then [(r.eval c, width r.name)] else []
  | _ => []

def step1 (P : List Instr) (s : St) : St :=
  match P[s.2.1.pc]? with
  | some ins => ((execInstr s.1 s.2.1 0 ins).1, (execInstr s.1 s.2.1 0 ins).2, s.2.2 ++ rd s.2.1 ins)
  | none => s

/-- `n` instructions, or as many as there are before the end. -/
def run (P : List Instr) : Nat → St → St
  | 0, s => s
  | n + 1, s => run P n (step1 P s)

theorem step1_end {P : List Instr} {s : St} (h : P[s.2.1.pc]? = none) : step1 P s = s := by
  simp [step1, h]

theorem run_end {P : List Instr} {s : St} (h : P[s.2.1.pc]? = none) : ∀ n, run P n s = s
  | 0 => rfl
  | n + 1 => by simp only [run, step1_end h]; exact run_end h n

/-- Every read is inside the `n0` bytes at `p0`. -/
def Inside (p0 n0 : Nat) (t : List (Nat × Nat)) : Prop := ∀ a, a ∈ t → p0 ≤ a.1 ∧ a.1 + a.2 ≤ p0 + n0

/-! ## The fixed shapes -/

/-- The offset `k` of a read at `p + k`. -/
def loadOff (r : Ref) : Option Nat :=
  match r.idx with
  | some (.add (.var x) (.lit k)) => if x = "p" then some k else none
  | _ => none

theorem loadOff_eval {r : Ref} {k : Nat} (c : Cpu) (h : loadOff r = some k) : r.eval c = c.l "p" + k := by
  unfold loadOff at h
  split at h
  · next x k' hidx =>
    split at h
    · next hx =>
      injection h with h
      subst h; subst hx
      simp [Ref.eval, hidx, Expr.eval]
    · cases h
  · cases h

/-- What the argument needs of the instruction at `p` of a shape of
`size` bytes named `nm`, in a listing of `N` instructions. -/
def okF (nm : String) (size N p : Nat) (ins : Instr) : Bool :=
  if p = 0 then decide (ins = .assign "err" (.lit 1))
  else if p = 1 then decide (ins = .br (.eq (.var "len") (.sym nm size)) N)
  else match ins with
    | .assign x _ => x != "p" && x != "len"
    | .load x r => x != "p" && x != "len" && isReply r.name &&
        (match loadOff r with
         | some k => decide (k + width r.name ≤ size)
         | none => false)
    | .store _ _ => true
    | .br _ t => decide (p < t) && decide (t ≤ N)
    | .jmp t => decide (p < t) && decide (t ≤ N)
    | _ => false

/-- With `p0` and `n0` the reply's address and length. -/
def FInv (p0 n0 size N : Nat) (c : Cpu) : Prop :=
  c.l "p" = p0 ∧ c.l "len" = n0 ∧ c.pc ≤ N ∧
  (2 ≤ c.pc → c.pc < N → n0 = size) ∧
  (1 ≤ c.pc → c.l "err" = 0 → n0 = size)

/-- A goal about a pc after a step. -/
macro "pcs" : tactic => `(tactic| first | (dsimp only; omega) | omega | (simp; done) | (simp; omega))

/-- One step of a fixed shape, not past the end: the invariant stays,
the pc goes up, the reads stay inside. -/
theorem fstep {P : List Instr} {nm : String} {size N : Nat} (hN : P.length = N)
    (htab : ∀ p, p < N → okF nm size N p (P[p]?.getD .fence) = true)
    (g : Store) (c : Cpu) (t : List (Nat × Nat)) (p0 n0 : Nat)
    (hI : FInv p0 n0 size N c) (hpc : c.pc < N) (ht : Inside p0 n0 t) :
    FInv p0 n0 size N (step1 P (g, c, t)).2.1 ∧ c.pc < (step1 P (g, c, t)).2.1.pc ∧
      Inside p0 n0 (step1 P (g, c, t)).2.2 := by
  have hok := htab c.pc hpc
  obtain ⟨ins, hins⟩ : ∃ ins, P[c.pc]? = some ins := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  rw [hins] at hok
  simp only [Option.getD_some] at hok
  simp only [step1, hins]
  obtain ⟨hp, hl, hle, hreg, herr⟩ := hI
  by_cases h0 : c.pc = 0
  · simp only [okF, h0, ↓reduceIte, decide_eq_true_eq] at hok
    subst hok
    simp only [execInstr, rd, List.append_nil]
    refine ⟨⟨by simpa [upd_apply] using hp, by simpa [upd_apply] using hl, by pcs, ?_, ?_⟩,
      by pcs, ht⟩
    · intro a; simp [h0] at a
    · intro _ e; simp [upd_apply, Expr.eval] at e
  by_cases h1 : c.pc = 1
  · simp only [okF, h1, show ¬ (1 : Nat) = 0 by decide, ↓reduceIte, decide_eq_true_eq] at hok
    subst hok
    simp only [execInstr, rd, List.append_nil]
    by_cases hc : c.l "len" = size
    · have hc' : Cond.eval c (.eq (.var "len") (.sym nm size)) = true := by simp [Cond.eval, Expr.eval, hc]
      simp only [hc', ite_true]
      refine ⟨⟨hp, hl, by pcs, fun _ _ => by rw [← hl, hc], fun _ _ => by rw [← hl, hc]⟩,
        by pcs, ht⟩
    · have hc' : Cond.eval c (.eq (.var "len") (.sym nm size)) = false := by simp [Cond.eval, Expr.eval, hc]
      simp only [hc']
      refine ⟨⟨hp, hl, by pcs, fun _ a => by simp at a, fun _ e => herr (by omega) e⟩, by pcs, ht⟩
  have hsz : n0 = size := hreg (by omega) hpc
  simp only [okF, h0, h1, ↓reduceIte] at hok
  cases ins with
  | assign x e =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
    simp only [execInstr, rd, List.append_nil]
    exact ⟨⟨by simp [upd_apply, Ne.symm hok.1, hp], by simp [upd_apply, Ne.symm hok.2, hl],
      by pcs, fun _ _ => hsz, fun _ _ => hsz⟩, by pcs, ht⟩
  | load x r =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
    obtain ⟨⟨⟨hx1, hx2⟩, hrep⟩, hoff⟩ := hok
    cases hk : loadOff r with
    | none => simp [hk] at hoff
    | some k =>
      simp only [hk, decide_eq_true_eq] at hoff
      simp only [execInstr, rd, hrep, ite_true]
      refine ⟨⟨by simp [upd_apply, Ne.symm hx1, hp], by simp [upd_apply, Ne.symm hx2, hl],
        by pcs, fun _ _ => hsz, fun _ _ => hsz⟩, by pcs, ?_⟩
      intro a ha
      simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | ha
      · exact ht a ha
      · subst ha
        simp only [loadOff_eval c hk, hp]
        omega
  | store r e =>
    simp only [execInstr, rd, List.append_nil]
    exact ⟨⟨hp, hl, by pcs, fun _ _ => hsz, fun _ _ => hsz⟩, by pcs, ht⟩
  | br cond tg =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [execInstr, rd, List.append_nil]
    cases Cond.eval c cond
    · exact ⟨⟨hp, hl, by pcs, fun _ _ => hsz, fun _ _ => hsz⟩, by pcs, ht⟩
    · exact ⟨⟨hp, hl, by pcs, fun _ _ => hsz, fun _ _ => hsz⟩, by pcs, ht⟩
  | jmp tg =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [execInstr, rd, List.append_nil]
    exact ⟨⟨hp, hl, by pcs, fun _ _ => hsz, fun _ _ => hsz⟩, by pcs, ht⟩
  | _ => simp at hok

/-- Any number of steps of a fixed shape: the invariant and the trace
stay, and `k` steps not past the end take the pc `k` on. -/
theorem frun {P : List Instr} {nm : String} {size N : Nat} (hN : P.length = N)
    (htab : ∀ p, p < N → okF nm size N p (P[p]?.getD .fence) = true) (p0 n0 : Nat) :
    ∀ (k : Nat) (g : Store) (c : Cpu) (t : List (Nat × Nat)), FInv p0 n0 size N c → Inside p0 n0 t →
      FInv p0 n0 size N (run P k (g, c, t)).2.1 ∧ Inside p0 n0 (run P k (g, c, t)).2.2 ∧
      ((run P k (g, c, t)).2.1.pc < N → c.pc + k ≤ (run P k (g, c, t)).2.1.pc)
  | 0, g, c, t, hI, ht => ⟨hI, ht, fun _ => by simp [run]⟩
  | k + 1, g, c, t, hI, ht => by
    simp only [run]
    by_cases hpc : c.pc < N
    · have hst := fstep hN htab g c t p0 n0 hI hpc ht
      revert hst
      generalize step1 P (g, c, t) = st
      obtain ⟨g', c', t'⟩ := st
      intro ⟨hI', hlt, ht'⟩
      dsimp only at hI' hlt ht' ⊢
      obtain ⟨a, b, d⟩ := frun hN htab p0 n0 k g' c' t' hI' ht'
      exact ⟨a, b, fun h => by have := d h; omega⟩
    · have hn : P[c.pc]? = none := List.getElem?_eq_none (by omega)
      rw [step1_end (s := (g, c, t)) hn, run_end (s := (g, c, t)) hn]
      exact ⟨hI, ht, fun h => absurd h hpc⟩

theorem finv_init {size N : Nat} (c : Cpu) (hpc : c.pc = 0) : FInv (c.l "p") (c.l "len") size N c := by
  simp [FInv, hpc]

/-- The three theorems of a fixed shape, from its table. -/
theorem fixed {P : List Instr} {nm : String} {size N : Nat} (hN : P.length = N)
    (htab : ∀ p, p < N → okF nm size N p (P[p]?.getD .fence) = true) (hN2 : 2 ≤ N)
    (g : Store) (c : Cpu) (hpc : c.pc = 0) :
    (∀ k, Inside (c.l "p") (c.l "len") (run P k (g, c, [])).2.2) ∧
    (run P N (g, c, [])).2.1.pc = N ∧
    ((run P N (g, c, [])).2.1.l "err" = 0 → c.l "len" = size) := by
  have hall := fun k => frun hN htab (c.l "p") (c.l "len") k g c [] (finv_init c hpc) (by simp [Inside])
  refine ⟨fun k => (hall k).2.1, ?_, ?_⟩
  · obtain ⟨⟨_, _, hle, _⟩, _, d⟩ := hall N
    by_cases hne : (run P N (g, c, [])).2.1.pc = N
    · exact hne
    · have := d (by omega); omega
  · obtain ⟨⟨_, _, hle, _, herr⟩, _, d⟩ := hall N
    intro he
    by_cases hlt : (run P N (g, c, [])).2.1.pc < N
    · have := d hlt; exact herr (by omega) he
    · exact herr (by omega) he

/-! ## The listings and their tables -/

def entryP : List Instr := compile entryS 0
def attrP : List Instr := compile attrOutS 0
def openP : List Instr := compile openS 0
def initP : List Instr := compile initS 0
def statfsP : List Instr := compile statfsS 0
def readP : List Instr := compile readS 0

theorem entry_table : ∀ p, p < 50 → okF "FUSE_ENTRY_OUT_SIZE" 128 50 p (entryP[p]?.getD .fence) = true := by
  decide +kernel
theorem attr_table : ∀ p, p < 41 → okF "FUSE_ATTR_OUT_SIZE" 104 41 p (attrP[p]?.getD .fence) = true := by
  decide +kernel
theorem open_table : ∀ p, p < 8 → okF "FUSE_OPEN_OUT_SIZE" 16 8 p (openP[p]?.getD .fence) = true := by
  decide +kernel
theorem init_table : ∀ p, p < 13 → okF "FUSE_INIT_OUT_SIZE" 64 13 p (initP[p]?.getD .fence) = true := by
  decide +kernel
theorem statfs_table : ∀ p, p < 20 → okF "FUSE_STATFS_OUT_SIZE" 80 20 p (statfsP[p]?.getD .fence) = true := by
  decide +kernel

theorem entry_len : entryP.length = 50 := by decide +kernel
theorem attr_len : attrP.length = 41 := by decide +kernel
theorem open_len : openP.length = 8 := by decide +kernel
theorem init_len : initP.length = 13 := by decide +kernel
theorem statfs_len : statfsP.length = 20 := by decide +kernel

/-- `fuse_reply_entry` reads inside the reply. -/
theorem entry_inside (g : Store) (c : Cpu) (hpc : c.pc = 0) (k : Nat) :
    Inside (c.l "p") (c.l "len") (run entryP k (g, c, [])).2.2 := (fixed entry_len entry_table (by decide) g c hpc).1 k
theorem entry_ends (g : Store) (c : Cpu) (hpc : c.pc = 0) : (run entryP 50 (g, c, [])).2.1.pc = 50 :=
  (fixed entry_len entry_table (by decide) g c hpc).2.1
/-- An entry is taken only from a reply of 128 bytes. -/
theorem entry_whole (g : Store) (c : Cpu) (hpc : c.pc = 0) :
    (run entryP 50 (g, c, [])).2.1.l "err" = 0 → c.l "len" = 128 := (fixed entry_len entry_table (by decide) g c hpc).2.2

theorem attr_inside (g : Store) (c : Cpu) (hpc : c.pc = 0) (k : Nat) :
    Inside (c.l "p") (c.l "len") (run attrP k (g, c, [])).2.2 := (fixed attr_len attr_table (by decide) g c hpc).1 k
theorem attr_ends (g : Store) (c : Cpu) (hpc : c.pc = 0) : (run attrP 41 (g, c, [])).2.1.pc = 41 :=
  (fixed attr_len attr_table (by decide) g c hpc).2.1
theorem attr_whole (g : Store) (c : Cpu) (hpc : c.pc = 0) :
    (run attrP 41 (g, c, [])).2.1.l "err" = 0 → c.l "len" = 104 := (fixed attr_len attr_table (by decide) g c hpc).2.2

theorem open_inside (g : Store) (c : Cpu) (hpc : c.pc = 0) (k : Nat) :
    Inside (c.l "p") (c.l "len") (run openP k (g, c, [])).2.2 := (fixed open_len open_table (by decide) g c hpc).1 k
theorem open_ends (g : Store) (c : Cpu) (hpc : c.pc = 0) : (run openP 8 (g, c, [])).2.1.pc = 8 :=
  (fixed open_len open_table (by decide) g c hpc).2.1
theorem open_whole (g : Store) (c : Cpu) (hpc : c.pc = 0) :
    (run openP 8 (g, c, [])).2.1.l "err" = 0 → c.l "len" = 16 := (fixed open_len open_table (by decide) g c hpc).2.2

theorem init_inside (g : Store) (c : Cpu) (hpc : c.pc = 0) (k : Nat) :
    Inside (c.l "p") (c.l "len") (run initP k (g, c, [])).2.2 := (fixed init_len init_table (by decide) g c hpc).1 k
theorem init_ends (g : Store) (c : Cpu) (hpc : c.pc = 0) : (run initP 13 (g, c, [])).2.1.pc = 13 :=
  (fixed init_len init_table (by decide) g c hpc).2.1
theorem init_whole (g : Store) (c : Cpu) (hpc : c.pc = 0) :
    (run initP 13 (g, c, [])).2.1.l "err" = 0 → c.l "len" = 64 := (fixed init_len init_table (by decide) g c hpc).2.2

theorem statfs_inside (g : Store) (c : Cpu) (hpc : c.pc = 0) (k : Nat) :
    Inside (c.l "p") (c.l "len") (run statfsP k (g, c, [])).2.2 :=
  (fixed statfs_len statfs_table (by decide) g c hpc).1 k
theorem statfs_ends (g : Store) (c : Cpu) (hpc : c.pc = 0) : (run statfsP 20 (g, c, [])).2.1.pc = 20 :=
  (fixed statfs_len statfs_table (by decide) g c hpc).2.1
theorem statfs_whole (g : Store) (c : Cpu) (hpc : c.pc = 0) :
    (run statfsP 20 (g, c, [])).2.1.l "err" = 0 → c.l "len" = 80 :=
  (fixed statfs_len statfs_table (by decide) g c hpc).2.2

/-! ## WRITE's count -/

def writeP : List Instr := compile writeS 0

theorem write_len : writeP.length = 9 := by decide +kernel
theorem write_table : ∀ p, p < 9 → okF "FUSE_WRITE_OUT_SIZE" 8 9 p (writeP[p]?.getD .fence) = true := by
  decide +kernel
theorem write_inside (g : Store) (c : Cpu) (hpc : c.pc = 0) (k : Nat) :
    Inside (c.l "p") (c.l "len") (run writeP k (g, c, [])).2.2 :=
  (fixed write_len write_table (by decide) g c hpc).1 k
theorem write_ends (g : Store) (c : Cpu) (hpc : c.pc = 0) : (run writeP 9 (g, c, [])).2.1.pc = 9 :=
  (fixed write_len write_table (by decide) g c hpc).2.1

theorem write_whole (g : Store) (c : Cpu) (hpc : c.pc = 0) :
    (run writeP 9 (g, c, [])).2.1.l "err" = 0 → c.l "len" = 8 :=
  (fixed write_len write_table (by decide) g c hpc).2.2

theorem write_ok (g : Store) (c : Cpu) (hpc : c.pc = 0) :
    let s := run writeP 9 (g, c, [])
    let size := g "r32" (c.l "p")
    if c.l "len" = 8 ∧ size ≤ c.l "n" then
      s.2.1.l "err" = 0 ∧ s.1 "written" (c.l "written") = size
    else s.2.1.l "err" = 1 := by
  have code : writeP = [
    .assign "err" (.lit 1), .br (.eq (.var "len") (.sym "FUSE_WRITE_OUT_SIZE" 8)) 9,
    .load "size" (Ref.at "r32" (.add (.var "p") (.lit 0))),
    .br (.lt (.var "n") (.var "size")) 6, .jmp 9, .jmp 6,
    .store (Ref.at "written" (.var "written")) (.var "size"),
    .assign "err" (.lit 0), .jmp 9] := by decide
  rw [code]
  by_cases hl : c.l "len" = 8
  · by_cases hs : c.l "n" < g "r32" (c.l "p") <;>
      simp [run, step1, hpc, execInstr, Cond.eval, Expr.eval, Ref.eval, Ref.at,
        hl, hs, ← Nat.not_lt, Store.set, upd_apply]
  · simp [run, step1, hpc, execInstr, Cond.eval, Expr.eval, hl, upd_apply]

/-! ## READ's bytes -/

theorem readP_eq : readP =
    [
      .br (.lt (.var "n") (.var "len")) 3,   -- 0
      .assign "err" (.lit 1),   -- 1
      .jmp 4,   -- 2
      .assign "err" (.lit 0)   -- 3
    ] := by decide

/-- `fuse_reply_read` answers 0 exactly for a reply no longer than
was asked for, and reads nothing. -/
theorem read_ok (g : Store) (c : Cpu) (hpc : c.pc = 0) :
    (run readP 3 (g, c, [])).2.1.pc = 4 ∧ (run readP 3 (g, c, [])).2.2 = [] ∧
    ((run readP 3 (g, c, [])).2.1.l "err" = 0 ↔ c.l "len" ≤ c.l "n") := by
  rw [readP_eq]
  by_cases h : c.l "n" < c.l "len"
  · simp [run, step1, hpc, execInstr, Cond.eval, Expr.eval, h, rd, upd_apply]
  · simp [run, step1, hpc, execInstr, Cond.eval, Expr.eval, h, rd, upd_apply]
    omega

/-! ## The directory stream -/

def dirP : List Instr := compile dirS 0

def dirL : List Instr :=
    [
      .assign "done" (.lit 0),   -- 0
      .assign "full" (.lit 0),   -- 1
      .assign "i" (.lit 0),   -- 2
      .br (.lt (.var "i") (.var "len")) 55,   -- 3
      .br (.lt (.sub (.var "len") (.var "i")) (.sym "FUSE_DIRENT_HDR" 24)) 11,   -- 4
      .assign "err" (.lit 1),   -- 5
      .store (Ref.at "o_done" (.var "o")) (.var "done"),   -- 6
      .store (Ref.at "o_pos" (.var "o")) (.var "pos"),   -- 7
      .store (Ref.at "o_full" (.var "o")) (.var "full"),   -- 8
      .jmp 59,   -- 9
      .jmp 11,   -- 10
      .load "ino" (Ref.at "r64" (.add (.var "p") (.add (.var "i") (.lit 0)))),   -- 11
      .load "off" (Ref.at "r64" (.add (.var "p") (.add (.var "i") (.lit 8)))),   -- 12
      .load "nl" (Ref.at "r32" (.add (.var "p") (.add (.var "i") (.lit 16)))),   -- 13
      .load "type" (Ref.at "r32" (.add (.var "p") (.add (.var "i") (.lit 20)))),   -- 14
      .br (.or (.eq (.var "nl") (.lit 0)) (.lt (.sym "NAME_MAX" 255) (.var "nl"))) 22,   -- 15
      .assign "err" (.lit 1),   -- 16
      .store (Ref.at "o_done" (.var "o")) (.var "done"),   -- 17
      .store (Ref.at "o_pos" (.var "o")) (.var "pos"),   -- 18
      .store (Ref.at "o_full" (.var "o")) (.var "full"),   -- 19
      .jmp 59,   -- 20
      .jmp 22,   -- 21
      .assign "pad" (.sub (.add (.var "nl") (.lit 31)) (.mod (.add (.var "nl") (.lit 31)) (.lit 8))),   -- 22
      .br (.lt (.sub (.var "len") (.var "i")) (.var "pad")) 30,   -- 23
      .assign "err" (.lit 1),   -- 24
      .store (Ref.at "o_done" (.var "o")) (.var "done"),   -- 25
      .store (Ref.at "o_pos" (.var "o")) (.var "pos"),   -- 26
      .store (Ref.at "o_full" (.var "o")) (.var "full"),   -- 27
      .jmp 59,   -- 28
      .jmp 30,   -- 29
      .assign "j" (.lit 0),   -- 30
      .br (.lt (.var "j") (.var "nl")) 42,   -- 31
      .load "b" (Ref.at "r8" (.add (.var "p") (.add (.var "i") (.add (.lit 24) (.var "j"))))),   -- 32
      .br (.or (.eq (.var "b") (.sym "'/'" 47)) (.eq (.var "b") (.lit 0))) 40,   -- 33
      .assign "err" (.lit 1),   -- 34
      .store (Ref.at "o_done" (.var "o")) (.var "done"),   -- 35
      .store (Ref.at "o_pos" (.var "o")) (.var "pos"),   -- 36
      .store (Ref.at "o_full" (.var "o")) (.var "full"),   -- 37
      .jmp 59,   -- 38
      .jmp 40,   -- 39
      .assign "j" (.add (.var "j") (.lit 1)),   -- 40
      .jmp 31,   -- 41
      .load "r" (Ref.at "apack" (.var "i")),   -- 42
      .br (.eq (.var "r") (.lit 0)) 51,   -- 43
      .assign "full" (.lit 1),   -- 44
      .assign "err" (.lit 0),   -- 45
      .store (Ref.at "o_done" (.var "o")) (.var "done"),   -- 46
      .store (Ref.at "o_pos" (.var "o")) (.var "pos"),   -- 47
      .store (Ref.at "o_full" (.var "o")) (.var "full"),   -- 48
      .jmp 59,   -- 49
      .jmp 51,   -- 50
      .assign "done" (.add (.var "done") (.var "r")),   -- 51
      .assign "pos" (.var "off"),   -- 52
      .assign "i" (.add (.var "i") (.var "pad")),   -- 53
      .jmp 3,   -- 54
      .assign "err" (.lit 0),   -- 55
      .store (Ref.at "o_done" (.var "o")) (.var "done"),   -- 56
      .store (Ref.at "o_pos" (.var "o")) (.var "pos"),   -- 57
      .store (Ref.at "o_full" (.var "o")) (.var "full")   -- 58
    ]

theorem dirP_eq : dirP = dirL := by decide

theorem dirL_len : dirL.length = 59 := by decide

theorem at0 : dirL[0]? = some (.assign "done" (.lit 0)) := by decide
theorem at1 : dirL[1]? = some (.assign "full" (.lit 0)) := by decide
theorem at2 : dirL[2]? = some (.assign "i" (.lit 0)) := by decide
theorem at3 : dirL[3]? = some (.br (.lt (.var "i") (.var "len")) 55) := by decide
theorem at4 : dirL[4]? = some (.br (.lt (.sub (.var "len") (.var "i")) (.sym "FUSE_DIRENT_HDR" 24)) 11) := by decide
theorem at5 : dirL[5]? = some (.assign "err" (.lit 1)) := by decide
theorem at6 : dirL[6]? = some (.store (Ref.at "o_done" (.var "o")) (.var "done")) := by decide
theorem at7 : dirL[7]? = some (.store (Ref.at "o_pos" (.var "o")) (.var "pos")) := by decide
theorem at8 : dirL[8]? = some (.store (Ref.at "o_full" (.var "o")) (.var "full")) := by decide
theorem at9 : dirL[9]? = some (.jmp 59) := by decide
theorem at10 : dirL[10]? = some (.jmp 11) := by decide
theorem at11 : dirL[11]? = some (.load "ino" (Ref.at "r64" (.add (.var "p") (.add (.var "i") (.lit 0))))) := by decide
theorem at12 : dirL[12]? = some (.load "off" (Ref.at "r64" (.add (.var "p") (.add (.var "i") (.lit 8))))) := by decide
theorem at13 : dirL[13]? = some (.load "nl" (Ref.at "r32" (.add (.var "p") (.add (.var "i") (.lit 16))))) := by decide
theorem at14 : dirL[14]? = some (.load "type" (Ref.at "r32" (.add (.var "p") (.add (.var "i") (.lit 20))))) := by decide
theorem at15 : dirL[15]? = some (.br (.or (.eq (.var "nl") (.lit 0)) (.lt (.sym "NAME_MAX" 255) (.var "nl"))) 22) := by decide
theorem at16 : dirL[16]? = some (.assign "err" (.lit 1)) := by decide
theorem at17 : dirL[17]? = some (.store (Ref.at "o_done" (.var "o")) (.var "done")) := by decide
theorem at18 : dirL[18]? = some (.store (Ref.at "o_pos" (.var "o")) (.var "pos")) := by decide
theorem at19 : dirL[19]? = some (.store (Ref.at "o_full" (.var "o")) (.var "full")) := by decide
theorem at20 : dirL[20]? = some (.jmp 59) := by decide
theorem at21 : dirL[21]? = some (.jmp 22) := by decide
theorem at22 : dirL[22]? = some (.assign "pad" (.sub (.add (.var "nl") (.lit 31)) (.mod (.add (.var "nl") (.lit 31)) (.lit 8)))) := by decide
theorem at23 : dirL[23]? = some (.br (.lt (.sub (.var "len") (.var "i")) (.var "pad")) 30) := by decide
theorem at24 : dirL[24]? = some (.assign "err" (.lit 1)) := by decide
theorem at25 : dirL[25]? = some (.store (Ref.at "o_done" (.var "o")) (.var "done")) := by decide
theorem at26 : dirL[26]? = some (.store (Ref.at "o_pos" (.var "o")) (.var "pos")) := by decide
theorem at27 : dirL[27]? = some (.store (Ref.at "o_full" (.var "o")) (.var "full")) := by decide
theorem at28 : dirL[28]? = some (.jmp 59) := by decide
theorem at29 : dirL[29]? = some (.jmp 30) := by decide
theorem at30 : dirL[30]? = some (.assign "j" (.lit 0)) := by decide
theorem at31 : dirL[31]? = some (.br (.lt (.var "j") (.var "nl")) 42) := by decide
theorem at32 : dirL[32]? = some (.load "b" (Ref.at "r8" (.add (.var "p") (.add (.var "i") (.add (.lit 24) (.var "j")))))) := by decide
theorem at33 : dirL[33]? = some (.br (.or (.eq (.var "b") (.sym "'/'" 47)) (.eq (.var "b") (.lit 0))) 40) := by decide
theorem at34 : dirL[34]? = some (.assign "err" (.lit 1)) := by decide
theorem at35 : dirL[35]? = some (.store (Ref.at "o_done" (.var "o")) (.var "done")) := by decide
theorem at36 : dirL[36]? = some (.store (Ref.at "o_pos" (.var "o")) (.var "pos")) := by decide
theorem at37 : dirL[37]? = some (.store (Ref.at "o_full" (.var "o")) (.var "full")) := by decide
theorem at38 : dirL[38]? = some (.jmp 59) := by decide
theorem at39 : dirL[39]? = some (.jmp 40) := by decide
theorem at40 : dirL[40]? = some (.assign "j" (.add (.var "j") (.lit 1))) := by decide
theorem at41 : dirL[41]? = some (.jmp 31) := by decide
theorem at42 : dirL[42]? = some (.load "r" (Ref.at "apack" (.var "i"))) := by decide
theorem at43 : dirL[43]? = some (.br (.eq (.var "r") (.lit 0)) 51) := by decide
theorem at44 : dirL[44]? = some (.assign "full" (.lit 1)) := by decide
theorem at45 : dirL[45]? = some (.assign "err" (.lit 0)) := by decide
theorem at46 : dirL[46]? = some (.store (Ref.at "o_done" (.var "o")) (.var "done")) := by decide
theorem at47 : dirL[47]? = some (.store (Ref.at "o_pos" (.var "o")) (.var "pos")) := by decide
theorem at48 : dirL[48]? = some (.store (Ref.at "o_full" (.var "o")) (.var "full")) := by decide
theorem at49 : dirL[49]? = some (.jmp 59) := by decide
theorem at50 : dirL[50]? = some (.jmp 51) := by decide
theorem at51 : dirL[51]? = some (.assign "done" (.add (.var "done") (.var "r"))) := by decide
theorem at52 : dirL[52]? = some (.assign "pos" (.var "off")) := by decide
theorem at53 : dirL[53]? = some (.assign "i" (.add (.var "i") (.var "pad"))) := by decide
theorem at54 : dirL[54]? = some (.jmp 3) := by decide
theorem at55 : dirL[55]? = some (.assign "err" (.lit 0)) := by decide
theorem at56 : dirL[56]? = some (.store (Ref.at "o_done" (.var "o")) (.var "done")) := by decide
theorem at57 : dirL[57]? = some (.store (Ref.at "o_pos" (.var "o")) (.var "pos")) := by decide
theorem at58 : dirL[58]? = some (.store (Ref.at "o_full" (.var "o")) (.var "full")) := by decide

/-- The walk's instructions a byte of the reply, and the rest. -/
def dirW : Nat := 128
def dirC : Nat := 3303

/-- With `p0` and `n0` the reply's address and length. -/
def DInv (p0 n0 : Nat) (c : Cpu) : Prop :=
  c.l "p" = p0 ∧ c.l "len" = n0 ∧ c.pc ≤ 59 ∧
  (c.pc ≠ 10 ∧ c.pc ≠ 21 ∧ c.pc ≠ 29 ∧ c.pc ≠ 39 ∧ c.pc ≠ 50) ∧
  (3 ≤ c.pc → c.pc ≤ 54 → c.l "i" ≤ n0) ∧
  (4 ≤ c.pc → c.pc ≤ 53 → c.l "i" < n0) ∧
  (11 ≤ c.pc → c.pc ≤ 53 → c.l "i" + 24 ≤ n0) ∧
  (22 ≤ c.pc → c.pc ≤ 53 → 1 ≤ c.l "nl" ∧ c.l "nl" ≤ 255) ∧
  (23 ≤ c.pc → c.pc ≤ 53 → c.l "pad" = c.l "nl" + 31 - (c.l "nl" + 31) % 8) ∧
  (30 ≤ c.pc → c.pc ≤ 53 → c.l "i" + c.l "pad" ≤ n0) ∧
  (32 ≤ c.pc → c.pc ≤ 40 → c.l "j" < c.l "nl") ∧
  (c.pc = 31 ∨ c.pc = 41 → c.l "j" ≤ c.l "nl") ∧
  ((6 ≤ c.pc ∧ c.pc ≤ 9) ∨ (17 ≤ c.pc ∧ c.pc ≤ 20) ∨ (25 ≤ c.pc ∧ c.pc ≤ 28) ∨ (35 ≤ c.pc ∧ c.pc ≤ 38) →
    c.l "err" = 1) ∧
  (45 ≤ c.pc → c.pc ≤ 49 → c.l "full" = 1) ∧
  (55 ≤ c.pc → c.pc ≤ 58 → c.l "i" = n0) ∧
  (c.pc = 59 → c.l "err" = 1 ∨ c.l "full" = 1 ∨ c.l "i" = n0)

/-- The instructions left, at most. -/
def dmu (n0 : Nat) (c : Cpu) : Nat :=
  if c.pc < 3 then n0 * 128 + 3300 + (3 - c.pc)
  else if c.pc ≤ 30 then (n0 - c.l "i") * 128 + 3200 + (54 - c.pc)
  else if c.pc ≤ 40 then (n0 - c.l "i") * 128 + 30 + (c.l "nl" - c.l "j") * 12 + (41 - c.pc)
  else if c.pc = 41 then (n0 - c.l "i") * 128 + 30 + (c.l "nl" - c.l "j") * 12 + 11
  else if c.pc ≤ 53 then (n0 - c.l "i") * 128 + (54 - c.pc)
  else if c.pc = 54 then (n0 - c.l "i") * 128 + 3300
  else 59 - c.pc

/-- A branch's test from the proposition it tests. The Boolean is
opened before `Expr.eval` is, so that no `decide` is left over an
instance simp cannot match. -/
macro "cond_eval" : tactic =>
  `(tactic| (simp only [Cond.eval, Bool.or_eq_true, Bool.or_eq_false_iff, beq_iff_eq, beq_eq_false_iff_ne,
               decide_eq_true_eq, decide_eq_false_iff_not, ne_eq]
             simp only [Expr.eval]
             omega))

set_option maxHeartbeats 4000000 in
/-- One step of the walk from a state with `DInv`, not past the end. -/
theorem dstep (g : Store) (c : Cpu) (t : List (Nat × Nat)) (p0 n0 : Nat) (hI : DInv p0 n0 c)
    (hpc : c.pc < 59) (ht : Inside p0 n0 t) :
    DInv p0 n0 (step1 dirL (g, c, t)).2.1 ∧ dmu n0 (step1 dirL (g, c, t)).2.1 < dmu n0 c ∧
      Inside p0 n0 (step1 dirL (g, c, t)).2.2 := by
  obtain ⟨hp, hl, hle, hdead, h3, h4, h11, h22, h23, h30, h32, h31, herr, hfull, h55, h59⟩ := hI
  have hcase : c.pc = 0 ∨ c.pc = 1 ∨ c.pc = 2 ∨ c.pc = 3 ∨ c.pc = 4 ∨ c.pc = 5 ∨ c.pc = 6 ∨ c.pc = 7 ∨ c.pc = 8 ∨ c.pc = 9 ∨ c.pc = 10 ∨ c.pc = 11 ∨ c.pc = 12 ∨ c.pc = 13 ∨ c.pc = 14 ∨ c.pc = 15 ∨ c.pc = 16 ∨ c.pc = 17 ∨ c.pc = 18 ∨ c.pc = 19 ∨ c.pc = 20 ∨ c.pc = 21 ∨ c.pc = 22 ∨ c.pc = 23 ∨ c.pc = 24 ∨ c.pc = 25 ∨ c.pc = 26 ∨ c.pc = 27 ∨ c.pc = 28 ∨ c.pc = 29 ∨ c.pc = 30 ∨ c.pc = 31 ∨ c.pc = 32 ∨ c.pc = 33 ∨ c.pc = 34 ∨ c.pc = 35 ∨ c.pc = 36 ∨ c.pc = 37 ∨ c.pc = 38 ∨ c.pc = 39 ∨ c.pc = 40 ∨ c.pc = 41 ∨ c.pc = 42 ∨ c.pc = 43 ∨ c.pc = 44 ∨ c.pc = 45 ∨ c.pc = 46 ∨ c.pc = 47 ∨ c.pc = 48 ∨ c.pc = 49 ∨ c.pc = 50 ∨ c.pc = 51 ∨ c.pc = 52 ∨ c.pc = 53 ∨ c.pc = 54 ∨ c.pc = 55 ∨ c.pc = 56 ∨ c.pc = 57 ∨ c.pc = 58 := by omega
  rcases hcase with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
  · simp only [step1, e, at0, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at1, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at2, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at3, execInstr, rd, List.append_nil]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    by_cases hc : c.l "i" < c.l "len"
    · have hc' : Cond.eval c (.lt (.var "i") (.var "len")) = true := by
        cond_eval
      simp only [hc']
      refine ⟨?_, ?_, ht⟩
      · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
      · simp [dmu, e, upd_apply, Expr.eval] <;> omega
    · have hc' : Cond.eval c (.lt (.var "i") (.var "len")) = false := by
        cond_eval
      simp only [hc']
      refine ⟨?_, ?_, ht⟩
      · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
      · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at4, execInstr, rd, List.append_nil]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    by_cases hc : c.l "len" - c.l "i" < 24
    · have hc' : Cond.eval c (.lt (.sub (.var "len") (.var "i")) (.sym "FUSE_DIRENT_HDR" 24)) = true := by
        cond_eval
      simp only [hc']
      refine ⟨?_, ?_, ht⟩
      · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
      · simp [dmu, e, upd_apply, Expr.eval] <;> omega
    · have hc' : Cond.eval c (.lt (.sub (.var "len") (.var "i")) (.sym "FUSE_DIRENT_HDR" 24)) = false := by
        cond_eval
      simp only [hc']
      refine ⟨?_, ?_, ht⟩
      · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
      · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at5, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at6, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at7, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at8, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at9, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp [e] at hdead
  · simp only [step1, e, at11, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, ?_⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
    · intro a ha
      simp [rd, isReply, width, Expr.eval] at ha
      rcases ha with ha | ha
      · exact ht a ha
      · subst ha; simp <;> omega
  · simp only [step1, e, at12, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, ?_⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
    · intro a ha
      simp [rd, isReply, width, Expr.eval] at ha
      rcases ha with ha | ha
      · exact ht a ha
      · subst ha; simp <;> omega
  · simp only [step1, e, at13, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, ?_⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
    · intro a ha
      simp [rd, isReply, width, Expr.eval] at ha
      rcases ha with ha | ha
      · exact ht a ha
      · subst ha; simp <;> omega
  · simp only [step1, e, at14, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, ?_⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
    · intro a ha
      simp [rd, isReply, width, Expr.eval] at ha
      rcases ha with ha | ha
      · exact ht a ha
      · subst ha; simp <;> omega
  · simp only [step1, e, at15, execInstr, rd, List.append_nil]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    by_cases hc : c.l "nl" = 0 ∨ 255 < c.l "nl"
    · have hc' : Cond.eval c (.or (.eq (.var "nl") (.lit 0)) (.lt (.sym "NAME_MAX" 255) (.var "nl"))) = true := by
        cond_eval
      simp only [hc']
      refine ⟨?_, ?_, ht⟩
      · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
      · simp [dmu, e, upd_apply, Expr.eval] <;> omega
    · have hc' : Cond.eval c (.or (.eq (.var "nl") (.lit 0)) (.lt (.sym "NAME_MAX" 255) (.var "nl"))) = false := by
        cond_eval
      simp only [hc']
      refine ⟨?_, ?_, ht⟩
      · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
      · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at16, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at17, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at18, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at19, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at20, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp [e] at hdead
  · simp only [step1, e, at22, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at23, execInstr, rd, List.append_nil]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    by_cases hc : c.l "len" - c.l "i" < c.l "pad"
    · have hc' : Cond.eval c (.lt (.sub (.var "len") (.var "i")) (.var "pad")) = true := by
        cond_eval
      simp only [hc']
      refine ⟨?_, ?_, ht⟩
      · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
      · simp [dmu, e, upd_apply, Expr.eval] <;> omega
    · have hc' : Cond.eval c (.lt (.sub (.var "len") (.var "i")) (.var "pad")) = false := by
        cond_eval
      simp only [hc']
      refine ⟨?_, ?_, ht⟩
      · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
      · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at24, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at25, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at26, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at27, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at28, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp [e] at hdead
  · simp only [step1, e, at30, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at31, execInstr, rd, List.append_nil]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    by_cases hc : c.l "j" < c.l "nl"
    · have hc' : Cond.eval c (.lt (.var "j") (.var "nl")) = true := by
        cond_eval
      simp only [hc']
      refine ⟨?_, ?_, ht⟩
      · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
      · simp [dmu, e, upd_apply, Expr.eval] <;> omega
    · have hc' : Cond.eval c (.lt (.var "j") (.var "nl")) = false := by
        cond_eval
      simp only [hc']
      refine ⟨?_, ?_, ht⟩
      · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
      · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at32, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, ?_⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
    · intro a ha
      simp [rd, isReply, width, Expr.eval] at ha
      rcases ha with ha | ha
      · exact ht a ha
      · subst ha; simp <;> omega
  · simp only [step1, e, at33, execInstr, rd, List.append_nil]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    by_cases hc : c.l "b" = 47 ∨ c.l "b" = 0
    · have hc' : Cond.eval c (.or (.eq (.var "b") (.sym "'/'" 47)) (.eq (.var "b") (.lit 0))) = true := by
        cond_eval
      simp only [hc']
      refine ⟨?_, ?_, ht⟩
      · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
      · simp [dmu, e, upd_apply, Expr.eval] <;> omega
    · have hc' : Cond.eval c (.or (.eq (.var "b") (.sym "'/'" 47)) (.eq (.var "b") (.lit 0))) = false := by
        cond_eval
      simp only [hc']
      refine ⟨?_, ?_, ht⟩
      · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
      · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at34, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at35, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at36, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at37, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at38, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp [e] at hdead
  · simp only [step1, e, at40, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at41, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at42, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at43, execInstr, rd, List.append_nil]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    by_cases hc : c.l "r" = 0
    · have hc' : Cond.eval c (.eq (.var "r") (.lit 0)) = true := by
        cond_eval
      simp only [hc']
      refine ⟨?_, ?_, ht⟩
      · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
      · simp [dmu, e, upd_apply, Expr.eval] <;> omega
    · have hc' : Cond.eval c (.eq (.var "r") (.lit 0)) = false := by
        cond_eval
      simp only [hc']
      refine ⟨?_, ?_, ht⟩
      · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
      · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at44, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at45, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at46, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at47, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at48, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at49, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp [e] at hdead
  · simp only [step1, e, at51, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at52, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at53, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at54, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at55, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at56, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at57, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega
  · simp only [step1, e, at58, execInstr]
    simp [e] at hdead h3 h4 h11 h22 h23 h30 h32 h31 herr hfull h55 h59
    refine ⟨?_, ?_, by simpa [rd, isReply] using ht⟩
    · simp [DInv, upd_apply, Expr.eval, hp, hl] <;> omega
    · simp [dmu, e, upd_apply, Expr.eval] <;> omega

theorem dstep1_past {g : Store} {c : Cpu} {t : List (Nat × Nat)} (h : 59 ≤ c.pc) :
    step1 dirL (g, c, t) = (g, c, t) := by
  have : dirL[c.pc]? = none := by rw [List.getElem?_eq_none]; rw [dirL_len]; exact h
  simp [step1, this]

/-- Any number of steps of the walk: `DInv` and the trace stay, and
every step not past the end takes one off `dmu`. -/
theorem drun (p0 n0 : Nat) :
    ∀ (k : Nat) (g : Store) (c : Cpu) (t : List (Nat × Nat)), DInv p0 n0 c → Inside p0 n0 t →
      DInv p0 n0 (run dirL k (g, c, t)).2.1 ∧ Inside p0 n0 (run dirL k (g, c, t)).2.2 ∧
      ((run dirL k (g, c, t)).2.1.pc < 59 → dmu n0 (run dirL k (g, c, t)).2.1 + k ≤ dmu n0 c)
  | 0, g, c, t, hI, ht => ⟨hI, ht, fun _ => by simp [run]⟩
  | k + 1, g, c, t, hI, ht => by
    simp only [run]
    by_cases hpc : c.pc < 59
    · have hst := dstep g c t p0 n0 hI hpc ht
      revert hst
      generalize step1 dirL (g, c, t) = st
      obtain ⟨g', c', t'⟩ := st
      intro ⟨hI', hmu, ht'⟩
      dsimp only at hI' hmu ht' ⊢
      obtain ⟨a, b, d⟩ := drun p0 n0 k g' c' t' hI' ht'
      exact ⟨a, b, fun h => by have := d h; omega⟩
    · have hn : dirL[c.pc]? = none := List.getElem?_eq_none (by rw [dirL_len]; omega)
      rw [dstep1_past (g := g) (t := t) (show 59 ≤ c.pc by omega), run_end (s := (g, c, t)) hn]
      exact ⟨hI, ht, fun h => absurd h hpc⟩

theorem dmu_pos (n0 : Nat) (c : Cpu) (h : c.pc < 59) : 0 < dmu n0 c := by
  simp only [dmu]
  repeat' split
  all_goals omega

theorem dinv_init (c : Cpu) (hpc : c.pc = 0) : DInv (c.l "p") (c.l "len") c := by
  simp [DInv, hpc]

/-- Every read of the walk is inside the reply's `len` bytes. -/
theorem dir_inside (g : Store) (c : Cpu) (hpc : c.pc = 0) (k : Nat) :
    Inside (c.l "p") (c.l "len") (run dirP k (g, c, [])).2.2 := by
  rw [dirP_eq]
  exact (drun (c.l "p") (c.l "len") k g c [] (dinv_init c hpc) (by simp [Inside])).2.1

/-- The walk is over within `len * dirW + dirC` instructions,
whatever the reply's bytes are. -/
theorem dir_ends (g : Store) (c : Cpu) (hpc : c.pc = 0) :
    (run dirP (c.l "len" * dirW + dirC) (g, c, [])).2.1.pc = 59 := by
  rw [dirP_eq]
  obtain ⟨⟨_, _, hle, _⟩, _, d⟩ :=
    drun (c.l "p") (c.l "len") (c.l "len" * dirW + dirC) g c [] (dinv_init c hpc) (by simp [Inside])
  by_cases hne : (run dirL (c.l "len" * dirW + dirC) (g, c, [])).2.1.pc = 59
  · exact hne
  exfalso
  have hlt : (run dirL (c.l "len" * dirW + dirC) (g, c, [])).2.1.pc < 59 := by omega
  have h1 := d hlt
  have h0 : dmu (c.l "len") c = c.l "len" * 128 + 3303 := by simp [dmu, hpc]
  have h2 := dmu_pos (c.l "len") _ hlt
  have hk : c.l "len" * dirW + dirC = c.l "len" * 128 + 3303 := rfl
  omega

/-- An answer of `err = 0` with no record refused by the packer has
walked exactly the reply's `len` bytes: no record cut short, no byte
left over. -/
theorem dir_whole (g : Store) (c : Cpu) (hpc : c.pc = 0) :
    (run dirP (c.l "len" * dirW + dirC) (g, c, [])).2.1.l "err" = 0 →
    (run dirP (c.l "len" * dirW + dirC) (g, c, [])).2.1.l "full" = 0 →
    (run dirP (c.l "len" * dirW + dirC) (g, c, [])).2.1.l "i" = c.l "len" := by
  have he := dir_ends g c hpc
  rw [dirP_eq] at he ⊢
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw⟩ :=
    (drun (c.l "p") (c.l "len") (c.l "len" * dirW + dirC) g c [] (dinv_init c hpc) (by simp [Inside])).1
  intro e f
  rcases hw he with h | h | h
  · omega
  · omega
  · exact h

/-! No `sorry` beneath the theorems. -/
/-- info: 'Files.FuseReply.dir_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dir_inside
/-- info: 'Files.FuseReply.dir_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dir_ends
/-- info: 'Files.FuseReply.dir_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dir_whole
/-- info: 'Files.FuseReply.entry_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms entry_whole
/-- info: 'Files.FuseReply.statfs_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms statfs_whole
/-- info: 'Files.FuseReply.write_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms write_ok
/-- info: 'Files.FuseReply.write_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms write_inside

end Files.FuseReply
