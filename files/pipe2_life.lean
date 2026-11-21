-- Copyright 2026 Pebblebed Management Company, LLC.
import files.pipe2_lock
import model.Count

/-!
# files/pipe2_life.lean

The pipe's second program (files/pipe2.lean; PLAN.md, p3, step 2b): who
may touch a pipe, and the counts of its ends. The second layer of its
invariant, over files/pipe2_lock.lean's, as files/pipe_life.lean is the
first program's: the same invariant `J`, word for word, and the same
proofs, of pipe2's text. The lifetime's code (the allocator, the boxes,
the closes and the free) is pipe.lean's at other pcs, and so are the
roles and the closer's loads; a CPU's own facts are of pipe2's text,
the new calls' included (the read of a pipe's file, op 5, and of a
socket's ring, op 11; the write, op 6), where `p` is the end the call
was made on. files/pipe2_life_tables.py computes every table and checks
this file's `edge2` of every instruction that is not special; the 54
special ones (pipe_life.lean's 52, and op 11's test and its `p := re`)
are files/pipe2_life_step.lean's.

`J` says, in a CPU's `view` (what it has of a pipe at its pc: a read
end, a write end, a closer's reference, the place of the one who
frees it, of the one who makes it): a stake is in a live pipe, and so
is an end in a box (`live`); a live pipe's counts of read ends and
write ends are the CPUs that have one plus the box (`cntR`, `cntW`);
its count of ends gone and the references to it make two (`cntC`);
the one who frees it, or makes it, is alone with it, and the one who
frees it has found both ends gone (`alone`, `frz`); what a closer read
under the lock is still the word (`GlobOK`).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Pipe2
open Model Model.Wait Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat} {s : Sys n}

/-! ## What a CPU has of a pipe, by pc -/

/-- Where a role's pipe is read from at a pc: nowhere, a local, a
local if another local has a value, or unless it has. -/
inductive Src where
  | zero
  | v (x : String)
  | vIf (g : String) (gv : Nat) (x : String)
  | vUnless (g : String) (gv : Nat) (x : String)
  deriving DecidableEq, Repr

def Src.eval (c : Cpu) : Src → Nat
  | .zero => 0
  | .v x => c.l x
  | .vIf g gv x => if c.l g = gv then c.l x else 0
  | .vUnless g gv x => if c.l g = gv then 0 else c.l x

/-- The locals a source reads. -/
def Src.reads : Src → List String
  | .zero => []
  | .v x => [x]
  | .vIf g _ x => [g, x]
  | .vUnless g _ x => [g, x]

/-- The read end a CPU has: in `re`; on its way there from the
allocator; being closed, until the count's store; not once it is in
the box. -/
def rEd (pc : Nat) : Src :=
  if inR [(19, 19), (21, 22)] pc then .v "np"
  else if inR [(452, 464)] pc then .v "p"
  else if inR [(30, 30)] pc then .zero
  else if inR [(29, 29)] pc then .vUnless "bx" 0 "re"
  else .v "re"

def wEd (pc : Nat) : Src :=
  if inR [(19, 19), (21, 23)] pc then .v "np"
  else if inR [(484, 499)] pc then .v "p"
  else if inR [(43, 43)] pc then .zero
  else if inR [(42, 42)] pc then .vUnless "bx" 0 "we"
  else .v "we"

/-- A closer's reference: from its count's store under the lock,
through its release and its wake, to its count of `closed`. -/
def cLd (pc : Nat) : Src :=
  if inR [(465, 474), (500, 506)] pc then .v "p"
  else .zero

/-- The one who frees the pipe: from its count of `closed`, if it
read 1, to the free. -/
def fRd (pc : Nat) : Src :=
  if inR [(475, 475), (507, 507)] pc then .vIf "o" 1 "p"
  else if inR [(476, 476), (508, 508)] pc then .v "p"
  else .zero

/-- The one who makes it: from the allocator's claim to its last
store of a count. -/
def mKd (pc : Nat) : Src :=
  if inR [(9, 9)] pc then .vIf "ok" 0 "np"
  else if inR [(10, 18)] pc then .v "np"
  else .zero

structure View where
  r : Nat
  w : Nat
  cl : Nat
  fr : Nat
  mkr : Nat
  deriving DecidableEq

def view (c : Cpu) : View :=
  { r := (rEd c.pc).eval c, w := (wEd c.pc).eval c,
    cl := (cLd c.pc).eval c, fr := (fRd c.pc).eval c, mkr := (mKd c.pc).eval c }

/-- A stake in pipe `p`: any of the five. -/
def View.stake (V : View) (p : Nat) : Prop :=
  p ≠ 0 ∧ (V.r = p ∨ V.w = p ∨ V.cl = p ∨ V.fr = p ∨ V.mkr = p)

/-- The references to pipe `p` a view has: its ends and a closer's. -/
def View.refs (V : View) (p : Nat) : Nat :=
  (if V.r = p then 1 else 0) + (if V.w = p then 1 else 0) + (if V.cl = p then 1 else 0)

/-! ## A CPU's own facts -/

def re0Pc (pc : Nat) : Bool := inR [(6, 22), (31, 31), (36, 36), (452, 459), (461, 479)] pc
def we0Pc (pc : Nat) : Bool := inR [(6, 23), (44, 44), (49, 49), (484, 491), (493, 511)] pc
def rdPc (pc : Nat) : Bool := inR [(55, 67), (69, 91), (93, 119), (121, 127), (129, 133), (135, 155), (157, 160), (162, 182), (184, 212), (451, 451), (515, 521), (523, 535), (565, 569), (571, 578), (580, 617), (619, 625), (627, 631), (633, 647), (649, 650)] pc
def wrPc (pc : Nat) : Bool := inR [(217, 237), (239, 249), (251, 258), (260, 274), (276, 286), (288, 292), (294, 317), (319, 323), (325, 335), (337, 344), (346, 348), (350, 374), (376, 399), (401, 408), (410, 446), (483, 483), (540, 546), (548, 561)] pc
def pnzPc (pc : Nat) : Bool := inR [(55, 67), (69, 91), (93, 119), (121, 127), (129, 133), (135, 155), (157, 160), (162, 182), (184, 212), (217, 237), (239, 249), (251, 258), (260, 274), (276, 286), (288, 292), (294, 317), (319, 323), (325, 335), (337, 344), (346, 348), (350, 374), (376, 399), (401, 408), (410, 446), (451, 459), (461, 478), (483, 491), (493, 510), (515, 521), (523, 535), (540, 546), (548, 561), (565, 569), (571, 578), (580, 617), (619, 625), (627, 631), (633, 647), (649, 650)] pc
def rdr1Pc (pc : Nat) : Bool := inR [(453, 459), (461, 478)] pc
def rdr0Pc (pc : Nat) : Bool := inR [(466, 467), (473, 473), (485, 491), (493, 510)] pc
def renzPc (pc : Nat) : Bool := inR [(28, 30), (54, 67), (69, 91), (93, 119), (121, 127), (129, 133), (135, 155), (157, 160), (162, 182), (184, 212), (450, 451), (514, 521), (523, 535), (564, 569), (571, 578), (580, 617), (619, 625), (627, 631), (633, 647), (649, 650)] pc
def wenzPc (pc : Nat) : Bool := inR [(41, 43), (216, 237), (239, 249), (251, 258), (260, 274), (276, 286), (288, 292), (294, 317), (319, 323), (325, 335), (337, 344), (346, 348), (350, 374), (376, 399), (401, 408), (410, 446), (482, 483), (539, 546), (548, 561)] pc
def npnzPc (pc : Nat) : Bool := inR [(8, 20)] pc
/-- Pcs the closer's copy cannot reach: the other end's branch. -/
def dead2Pc (pc : Nat) : Bool := inR [(466, 467), (473, 473), (495, 497), (503, 504)] pc

structure LocOK (c : Cpu) : Prop where
  re0 : re0Pc c.pc = true → c.l "re" = 0
  we0 : we0Pc c.pc = true → c.l "we" = 0
  rd : rdPc c.pc = true → c.l "p" = c.l "re" ∧ c.l "re" ≠ 0
  wr : wrPc c.pc = true → c.l "p" = c.l "we" ∧ c.l "we" ≠ 0
  renz : renzPc c.pc = true → c.l "re" ≠ 0
  wenz : wenzPc c.pc = true → c.l "we" ≠ 0
  npnz : npnzPc c.pc = true → c.l "np" ≠ 0
  pnz : pnzPc c.pc = true → c.l "p" ≠ 0
  rdr1 : rdr1Pc c.pc = true → c.l "rdr" = 1
  rdr0 : rdr0Pc c.pc = true → c.l "rdr" = 0
  alive2 : dead2Pc c.pc = false

/-- What a closer has read under the lock: at the pcs of `rng`, its
local `x` is the word `w` of its pipe, plus `add`. -/
structure GFact where
  rng : List (Nat × Nat)
  x : String
  w : String
  add : Nat

def gfacts : List GFact :=
  [ ⟨[(464, 464)], "e", "readers", 0⟩, ⟨[(499, 499)], "e", "writers", 0⟩ ]

def GlobOK (g : Store) (c : Cpu) : Prop :=
  ∀ t ∈ gfacts, inR t.rng c.pc = true → c.l t.x = g t.w (c.l "p") + t.add

/-- What the allocator has stored: one end of each kind. -/
def mkRPc (pc : Nat) : Bool := inR [(17, 18)] pc
def mkWPc (pc : Nat) : Bool := inR [(18, 18)] pc
structure MkOK (g : Store) (c : Cpu) : Prop where
  rd : mkRPc c.pc = true → g "readers" (c.l "np") = 1
  wr : mkWPc c.pc = true → g "writers" (c.l "np") = 1

/-- The words the counts and the lifetime are in. -/
def lifeWord (w : String) : Bool :=
  w == "plive" || w == "readers" || w == "writers" || w == "closed" || w == "boxr" || w == "boxw"

/-! ## The quiet instructions, by a table -/

def srcKeep (ins : Instr) (a b : Src) : Bool :=
  decide (a = b) && a.reads.all fun x => ins.def? != some x

def keepL (ins : Instr) (R : Nat → Bool) (xs : List String) (pc q : Nat) : Bool :=
  !R q || (R pc && xs.all fun x => ins.def? != some x)

def edge2 (pc : Nat) (ins : Instr) : Bool :=
  (match ins with
    | .switch _ _ => false
    | .ctxinit _ _ => false
    | _ => true) &&
  (match ins.wref? with
    | some r => !lifeWord r.name
    | none => true) &&
  (succs pc ins).all fun q =>
    srcKeep ins (rEd pc) (rEd q) && srcKeep ins (wEd pc) (wEd q) &&
    srcKeep ins (cLd pc) (cLd q) && srcKeep ins (fRd pc) (fRd q) && srcKeep ins (mKd pc) (mKd q) &&
    keepL ins re0Pc ["re"] pc q && keepL ins we0Pc ["we"] pc q &&
    keepL ins rdPc ["p", "re"] pc q && keepL ins wrPc ["p", "we"] pc q &&
    keepL ins renzPc ["re"] pc q && keepL ins wenzPc ["we"] pc q &&
    keepL ins npnzPc ["np"] pc q && keepL ins mkRPc ["np"] pc q && keepL ins mkWPc ["np"] pc q &&
    keepL ins pnzPc ["p"] pc q && keepL ins rdr1Pc ["rdr"] pc q && keepL ins rdr0Pc ["rdr"] pc q &&
    !dead2Pc q &&
    gfacts.all fun t => keepL ins (inR t.rng) [t.x, "p"] pc q

/-- The pcs with a case of their own. -/
def special2 (pc : Nat) : Bool :=
  inR [(5, 5), (7, 9), (16, 18), (20, 20), (22, 23), (27, 30), (35, 36), (40, 43), (48, 49), (53, 54), (215, 216), (449, 452), (462, 464), (470, 470), (474, 476), (481, 484), (494, 494), (498, 499), (502, 502), (506, 508), (513, 514), (538, 539), (563, 564)] pc

set_option maxRecDepth 100000 in
theorem quiet2_table :
    allPcs prog (fun pc ins => special2 pc || deadPc pc || dead2Pc pc || edge2 pc ins) = true := by
  decide +kernel

/-! ## The invariant -/

structure J (s : Sys n) : Prop where
  loc : ∀ c, LocOK (s.cpu c)
  glob : ∀ c, GlobOK s.g (s.cpu c)
  mkc : ∀ c, MkOK s.g (s.cpu c)
  /-- A stake is in a live pipe, and so is an end in a box. -/
  live : ∀ c p, (view (s.cpu c)).stake p → s.g "plive" p = 1
  boxr : s.g "boxr" 0 ≠ 0 → s.g "plive" (s.g "boxr" 0) = 1
  boxw : s.g "boxw" 0 ≠ 0 → s.g "plive" (s.g "boxw" 0) = 1
  /-- The counts of a live pipe that is not being made. -/
  cntR : ∀ p, p ≠ 0 → s.g "plive" p = 1 → (∀ c, (view (s.cpu c)).mkr ≠ p) →
    s.g "readers" p = cpuSum s.cpu (fun c => if (view c).r = p then 1 else 0) +
      (if s.g "boxr" 0 = p then 1 else 0)
  cntW : ∀ p, p ≠ 0 → s.g "plive" p = 1 → (∀ c, (view (s.cpu c)).mkr ≠ p) →
    s.g "writers" p = cpuSum s.cpu (fun c => if (view c).w = p then 1 else 0) +
      (if s.g "boxw" 0 = p then 1 else 0)
  /-- Its ends gone and the references to it make two. -/
  cntC : ∀ p, p ≠ 0 → s.g "plive" p = 1 → (∀ c, (view (s.cpu c)).mkr ≠ p) →
    s.g "closed" p + cpuSum s.cpu (fun c => (view c).refs p) +
      ((if s.g "boxr" 0 = p then 1 else 0) + (if s.g "boxw" 0 = p then 1 else 0)) = 2
  /-- The one who frees a pipe, or makes it, is alone with it. -/
  alone : ∀ c p, p ≠ 0 → (view (s.cpu c)).fr = p ∨ (view (s.cpu c)).mkr = p →
    (∀ c', c' ≠ c → ¬ (view (s.cpu c')).stake p) ∧ s.g "boxr" 0 ≠ p ∧ s.g "boxw" 0 ≠ p
  /-- And the one who frees it has found both ends gone. -/
  frz : ∀ c p, p ≠ 0 → (view (s.cpu c)).fr = p → s.g "closed" p = 2

theorem view_init (c : Cpu) (hp : c.pc = 0) (hl : ∀ x, c.l x = 0) :
    view c = ⟨0, 0, 0, 0, 0⟩ := by
  simp [view, rEd, wEd, cLd, fRd, mKd, inR, hp, Src.eval, hl]

theorem J_init : J (init n) where
  loc := fun c => by
    constructor <;>
      simp [init, re0Pc, we0Pc, rdPc, wrPc, renzPc, wenzPc, npnzPc, pnzPc, rdr1Pc, rdr0Pc,
        dead2Pc, inR]
  glob := fun c t ht hr => by
    simp only [gfacts, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;>
      simp [init, inR] at hr
  mkc := fun c => by constructor <;> simp [init, mkRPc, mkWPc, inR]
  live := fun c p hs => by
    have := view_init ((init n).cpu c) rfl (fun _ => rfl)
    rcases hs with ⟨hp, h⟩
    rw [this] at h
    simp at h; omega
  boxr := fun h => absurd rfl h
  boxw := fun h => absurd rfl h
  cntR := fun p _ h _ => by simp [init] at h
  cntW := fun p _ h _ => by simp [init] at h
  cntC := fun p _ h _ => by simp [init] at h
  alone := fun c p hp h => by
    have := view_init ((init n).cpu c) rfl (fun _ => rfl)
    rw [this] at h
    simp at h; omega
  frz := fun c p hp h => by
    have := view_init ((init n).cpu c) rfl (fun _ => rfl)
    rw [this] at h
    simp at h; omega

/-! ## A step that changes no role and no count -/

theorem gfacts_life : ∀ t ∈ gfacts, lifeWord t.w = true := by decide

/-- A step of `k` to `c'` and `g'` that writes none of the lifetime's
words and leaves its view as it was keeps the invariant, given `k`'s
own facts after it. -/
theorem J.same (h : J s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hv : view c' = view (s.cpu k))
    (hw : ∀ w i, lifeWord w = true → g' w i = s.g w i)
    (hl : LocOK c') (hg : GlobOK g' c') (hm : MkOK g' c') :
    J { s with g := g', cpu := upd s.cpu k c' } := by
  have hvw : ∀ c, view (upd s.cpu k c' c) = view (s.cpu c) := fun c => by
    by_cases hck : c = k
    · rw [hck]; simpa using hv
    · simp [upd_ne _ _ _ _ hck]
  have hpl : ∀ i, g' "plive" i = s.g "plive" i := fun i => hw _ i rfl
  have hrd : ∀ i, g' "readers" i = s.g "readers" i := fun i => hw _ i rfl
  have hwr : ∀ i, g' "writers" i = s.g "writers" i := fun i => hw _ i rfl
  have hcd : ∀ i, g' "closed" i = s.g "closed" i := fun i => hw _ i rfl
  have hbr : ∀ i, g' "boxr" i = s.g "boxr" i := fun i => hw _ i rfl
  have hbw : ∀ i, g' "boxw" i = s.g "boxw" i := fun i => hw _ i rfl
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c p hs => ?_, ?_, ?_, fun p hp hlv hmm => ?_,
    fun p hp hlv hmm => ?_, fun p hp hlv hmm => ?_, fun c p hp hf => ?_, fun c p hp hf => ?_⟩
  · by_cases hck : c = k
    · rw [hck]; simpa using hl
    · simpa [upd_ne _ _ _ _ hck] using h.loc c
  · by_cases hck : c = k
    · rw [hck]; simpa using hg
    · simp only [upd_ne _ _ _ _ hck]
      intro t ht hrr
      rw [hw _ _ (gfacts_life t ht)]
      exact h.glob c t ht hrr
  · by_cases hck : c = k
    · rw [hck]; simpa using hm
    · simp only [upd_ne _ _ _ _ hck]
      exact ⟨fun hh => by rw [hrd]; exact (h.mkc c).rd hh, fun hh => by rw [hwr]; exact (h.mkc c).wr hh⟩
  · simp only [hpl]; simp only [hvw] at hs; exact h.live c p hs
  · simp only [hbr, hpl]; exact h.boxr
  · simp only [hbw, hpl]; exact h.boxw
  · simp only [hvw] at hmm
    simp only [hrd, hbr, hpl] at hlv ⊢
    rw [h.cntR p hp hlv hmm]
    congr 1
    exact (cpuSum_congr (fun c => by simp only [hvw])).symm
  · simp only [hvw] at hmm
    simp only [hwr, hbw, hpl] at hlv ⊢
    rw [h.cntW p hp hlv hmm]
    congr 1
    exact (cpuSum_congr (fun c => by simp only [hvw])).symm
  · simp only [hvw] at hmm
    simp only [hcd, hbr, hbw, hpl] at hlv ⊢
    rw [← h.cntC p hp hlv hmm]
    congr 2
    exact cpuSum_congr (fun c => by simp only [hvw])
  · simp only [hvw] at hf ⊢
    simp only [hbr, hbw]
    exact h.alone c p hp hf
  · simp only [hvw] at hf
    simp only [hcd]
    exact h.frz c p hp hf

/-! ## The quiet instructions keep it -/

theorem Src.eval_keep (a : Src) {c c' : Cpu} (h : ∀ x ∈ a.reads, c'.l x = c.l x) :
    a.eval c' = a.eval c := by
  cases a <;> simp_all [Src.eval, Src.reads]

theorem srcKeep_eval {ins : Instr} {a b : Src} (g : Store) (c : Cpu) (v : Nat)
    (h : srcKeep ins a b = true) : b.eval (execInstr g c v ins).2 = a.eval c := by
  simp only [srcKeep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨rfl, hk⟩ := h
  exact Src.eval_keep a (fun x hx => exec_keeps g c v (hk x hx))

theorem keepL_use {ins : Instr} {R : Nat → Bool} {xs : List String} {pc q : Nat}
    (h : keepL ins R xs pc q = true) (hq : R q = true) (g : Store) (c : Cpu) (v : Nat) :
    R pc = true ∧ ∀ x ∈ xs, (execInstr g c v ins).2.l x = c.l x := by
  simp only [keepL, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, List.all_eq_true,
    bne_iff_ne, ne_eq] at h
  rcases h with h | ⟨h1, h2⟩
  · rw [h] at hq; cases hq
  · exact ⟨h1, fun x hx => exec_keeps g c v (h2 x hx)⟩

/-- A checked instruction keeps the invariant. -/
theorem J.quiet (h : J s) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : prog[(s.cpu k).pc]? = some ins) (he : edge2 (s.cpu k).pc ins = true) :
    J (step prog s k v) := by
  have hnc : (∀ a b, ins ≠ Instr.switch a b) ∧ (∀ t p, ins ≠ Instr.ctxinit t p) := by
    constructor
    · rintro a b rfl; simp [edge2] at he
    · rintro t p rfl; simp [edge2] at he
  rw [Model.step_exec prog s k v hins hnc.1 hnc.2]
  simp only [edge2, Bool.and_eq_true] at he
  obtain ⟨⟨-, hwr⟩, hall⟩ := he
  have hq := List.all_eq_true.1 hall _ (exec_pc_succs s.g (s.cpu k) v ins)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v1, v2⟩, v4⟩, v5⟩, v6⟩, l1⟩, l2⟩, l3⟩, l4⟩, l5⟩, l6⟩, m1⟩, m2⟩, m3⟩,
    l7⟩, l8⟩, l9⟩, hd⟩, hgf⟩ := hq
  have hw : ∀ w i, lifeWord w = true → (execInstr s.g (s.cpu k) v ins).1 w i = s.g w i := by
    intro w i hlw
    refine exec_g_frame ins _ _ v (fun r hr e => ?_)
    rw [hr] at hwr
    simp only [Bool.not_eq_true'] at hwr
    rw [← e.1, hlw] at hwr; cases hwr
  have hk := h.loc k
  refine h.same k _ _ ?_ hw ?_ ?_ ?_
  · simp only [view, View.mk.injEq]
    exact ⟨srcKeep_eval _ _ v v1, srcKeep_eval _ _ v v2,
      srcKeep_eval _ _ v v4, srcKeep_eval _ _ v v5, srcKeep_eval _ _ v v6⟩
  · refine ⟨fun hr => ?_, fun hr => ?_, fun hr => ?_, fun hr => ?_, fun hr => ?_, fun hr => ?_,
      fun hr => ?_, fun hr => ?_, fun hr => ?_, fun hr => ?_, hd⟩
    · obtain ⟨hp, hx⟩ := keepL_use l1 hr s.g (s.cpu k) v
      rw [hx "re" (by simp)]; exact hk.re0 hp
    · obtain ⟨hp, hx⟩ := keepL_use l2 hr s.g (s.cpu k) v
      rw [hx "we" (by simp)]; exact hk.we0 hp
    · obtain ⟨hp, hx⟩ := keepL_use l3 hr s.g (s.cpu k) v
      rw [hx "p" (by simp), hx "re" (by simp)]; exact hk.rd hp
    · obtain ⟨hp, hx⟩ := keepL_use l4 hr s.g (s.cpu k) v
      rw [hx "p" (by simp), hx "we" (by simp)]; exact hk.wr hp
    · obtain ⟨hp, hx⟩ := keepL_use l5 hr s.g (s.cpu k) v
      rw [hx "re" (by simp)]; exact hk.renz hp
    · obtain ⟨hp, hx⟩ := keepL_use l6 hr s.g (s.cpu k) v
      rw [hx "we" (by simp)]; exact hk.wenz hp
    · obtain ⟨hp, hx⟩ := keepL_use m1 hr s.g (s.cpu k) v
      rw [hx "np" (by simp)]; exact hk.npnz hp
    · obtain ⟨hp, hx⟩ := keepL_use l7 hr s.g (s.cpu k) v
      rw [hx "p" (by simp)]; exact hk.pnz hp
    · obtain ⟨hp, hx⟩ := keepL_use l8 hr s.g (s.cpu k) v
      rw [hx "rdr" (by simp)]; exact hk.rdr1 hp
    · obtain ⟨hp, hx⟩ := keepL_use l9 hr s.g (s.cpu k) v
      rw [hx "rdr" (by simp)]; exact hk.rdr0 hp
  · intro t ht hr
    obtain ⟨hp, hx⟩ := keepL_use (List.all_eq_true.1 hgf t ht) hr s.g (s.cpu k) v
    rw [hx t.x (by simp), hx "p" (by simp), hw _ _ (gfacts_life t ht)]
    exact h.glob k t ht hp
  · refine ⟨fun hr => ?_, fun hr => ?_⟩
    · obtain ⟨hp, hx⟩ := keepL_use m2 hr s.g (s.cpu k) v
      rw [hx "np" (by simp), hw _ _ rfl]; exact (h.mkc k).rd hp
    · obtain ⟨hp, hx⟩ := keepL_use m3 hr s.g (s.cpu k) v
      rw [hx "np" (by simp), hw _ _ rfl]; exact (h.mkc k).wr hp

end Files.Pipe2
