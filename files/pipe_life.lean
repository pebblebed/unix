-- Copyright 2026 Pebblebed Management Company, LLC.
import files.pipe_lock
import model.Count

/-!
# files/pipe_life.lean

The pipe's program (files/pipe.lean): who may touch a pipe, and the
counts of its ends. The second layer of the invariant, over
files/pipe_lock.lean's; a CHECKPOINT, not yet a theorem of the
reachable states. files/pipe.c is the trusted C and PLAN.md says what
is owed.

What is here: the invariant `J`, stated; that it holds initially
(`J_init`); and that 282 of the 366 instructions keep it (`J.quiet`,
by `quiet2_table`, a `decide` over the program's text, in
pipe_lock.lean's manner). What is owed: the other 84 (`special2`: the
stores of the three counts, the allocator's claim and the free, the
boxes, the closer's two verdicts, and the assignments and tests that
move a role from one local to another), and with them `J` of every
reachable state, whence: no word of a pipe is touched after its free.

`J` says, in a CPU's `view` (what it has of a pipe at its pc: a read
end, a write end, a pin, a closer's place under the lock, the place
of the one who frees it, of the one who makes it):

* a stake is in a live pipe, and so is an end in a box (`live`);
* a live pipe's count of read ends is the CPUs that have one plus the
  box, likewise its write ends, and its pins the CPUs pinned (`cntR`,
  `cntW`, `cntP`);
* the one who frees a pipe, or makes it, is alone with it, and the
  one who frees it has found the three counts zero (`alone`, `frz`);
* what a closer read under the lock is still the word (`GlobOK`).

A role is read at each pc from a `Src` (a local, or a local under a
condition on another), so that "this instruction changes no role" is
a comparison of two sources and a look at what the instruction
assigns. files/pipe_sim.py's `check_pc` checks the same clauses on
executions.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Pipe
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
  if inR [(15, 17), (19, 20)] pc then .v "np"
  else if inR [(209, 221)] pc then .v "p"
  else if pc = 28 then .zero
  else if pc = 27 then .vUnless "bx" 0 "re"
  else .v "re"

def wEd (pc : Nat) : Src :=
  if inR [(15, 17), (19, 21)] pc then .v "np"
  else if inR [(266, 281)] pc then .v "p"
  else if pc = 41 then .zero
  else if pc = 40 then .vUnless "bx" 0 "we"
  else .v "we"

/-- A closer's pin: from its store to its unpin's. -/
def pNd (pc : Nat) : Src :=
  if inR [(233, 249), (290, 306)] pc then .vIf "last" 0 "p" else .zero

/-- A closer under the lock, counted nowhere: after its count's
store and after its unpin, until it is the one who frees or it
releases. -/
def cLd (pc : Nat) : Src :=
  if inR [(222, 229), (232, 232), (250, 252), (282, 286), (289, 289), (307, 309)] pc then .v "p"
  else if pc = 255 ∨ pc = 312 then .vIf "last" 0 "p"
  else .zero

/-- The one who frees the pipe: from its verdict to the free. -/
def fRd (pc : Nat) : Src :=
  if inR [(230, 231), (253, 253), (287, 288), (310, 310)] pc then .v "p"
  else if inR [(233, 234), (254, 258), (290, 291), (311, 315)] pc then .vIf "last" 1 "p"
  else .zero

/-- The one who makes it: from the allocator's claim to its last
store of a count. -/
def mKd (pc : Nat) : Src :=
  if pc = 9 then .vIf "ok" 0 "np" else if inR [(10, 14)] pc then .v "np" else .zero

structure View where
  r : Nat
  w : Nat
  pn : Nat
  cl : Nat
  fr : Nat
  mkr : Nat
  deriving DecidableEq

def view (c : Cpu) : View :=
  { r := (rEd c.pc).eval c, w := (wEd c.pc).eval c, pn := (pNd c.pc).eval c,
    cl := (cLd c.pc).eval c, fr := (fRd c.pc).eval c, mkr := (mKd c.pc).eval c }

/-- A stake in pipe `p`: any of the six. -/
def View.stake (V : View) (p : Nat) : Prop :=
  p ≠ 0 ∧ (V.r = p ∨ V.w = p ∨ V.pn = p ∨ V.cl = p ∨ V.fr = p ∨ V.mkr = p)

/-! ## A CPU's own facts -/

def re0Pc (pc : Nat) : Bool := inR [(6, 20), (34, 34), (209, 221)] pc
def we0Pc (pc : Nat) : Bool := inR [(6, 21), (47, 47), (266, 281)] pc
def rdPc (pc : Nat) : Bool := inR [(53, 114), (208, 208), (322, 341)] pc
def wrPc (pc : Nat) : Bool := inR [(119, 203), (265, 265), (345, 364)] pc
def pnzPc (pc : Nat) : Bool := inR [(209, 258), (266, 315)] pc
def rdr1Pc (pc : Nat) : Bool := inR [(210, 260)] pc
def rdr0Pc (pc : Nat) : Bool := inR [(267, 317)] pc
def renzPc (pc : Nat) : Bool := inR [(26, 26), (52, 52), (207, 207), (321, 321)] pc
def wenzPc (pc : Nat) : Bool := inR [(39, 39), (118, 118), (264, 264), (344, 344)] pc
def npnzPc (pc : Nat) : Bool := inR [(8, 17)] pc
def last0Pc (pc : Nat) : Bool := inR [(229, 229), (232, 232), (235, 253), (286, 286), (289, 289), (292, 310)] pc
def last1Pc (pc : Nat) : Bool := inR [(231, 231), (254, 254), (258, 258), (288, 288), (311, 311), (315, 315)] pc
def last01Pc (pc : Nat) : Bool := inR [(229, 258), (286, 315)] pc
/-- Pcs the closer's copy cannot reach: the other end's branch. -/
def dead2Pc (pc : Nat) : Bool := inR [(223, 224), (238, 238), (277, 279), (293, 294)] pc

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
  last0 : last0Pc c.pc = true → c.l "last" = 0
  last1 : last1Pc c.pc = true → c.l "last" = 1
  last01 : last01Pc c.pc = true → c.l "last" ≤ 1
  alive2 : dead2Pc c.pc = false

/-- What a closer has read under the lock: at the pcs of `rng`, its
local `x` is the word `w` of its pipe, plus `add`. -/
structure GFact where
  rng : List (Nat × Nat)
  x : String
  w : String
  add : Nat

def gfacts : List GFact :=
  [ ⟨[(221, 221)], "e", "readers", 0⟩, ⟨[(281, 281)], "e", "writers", 0⟩,
    ⟨[(226, 232), (251, 252)], "rd", "readers", 0⟩, ⟨[(283, 289), (308, 309)], "rd", "readers", 0⟩,
    ⟨[(227, 232), (252, 252)], "wr", "writers", 0⟩, ⟨[(284, 289), (309, 309)], "wr", "writers", 0⟩,
    ⟨[(228, 232), (249, 249)], "pn", "pins", 0⟩, ⟨[(285, 289), (306, 306)], "pn", "pins", 0⟩,
    ⟨[(250, 252)], "pn", "pins", 1⟩, ⟨[(307, 309)], "pn", "pins", 1⟩ ]

def GlobOK (g : Store) (c : Cpu) : Prop :=
  ∀ t ∈ gfacts, inR t.rng c.pc = true → c.l t.x = g t.w (c.l "p") + t.add

/-- What the allocator has stored: one end of each kind. -/
def mkRPc (pc : Nat) : Bool := inR [(13, 14)] pc
def mkWPc (pc : Nat) : Bool := inR [(14, 14)] pc
structure MkOK (g : Store) (c : Cpu) : Prop where
  rd : mkRPc c.pc = true → g "readers" (c.l "np") = 1
  wr : mkWPc c.pc = true → g "writers" (c.l "np") = 1

/-- The words the counts and the lifetime are in. -/
def lifeWord (w : String) : Bool :=
  w == "plive" || w == "readers" || w == "writers" || w == "pins" || w == "boxr" || w == "boxw"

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
    srcKeep ins (rEd pc) (rEd q) && srcKeep ins (wEd pc) (wEd q) && srcKeep ins (pNd pc) (pNd q) &&
    srcKeep ins (cLd pc) (cLd q) && srcKeep ins (fRd pc) (fRd q) && srcKeep ins (mKd pc) (mKd q) &&
    keepL ins re0Pc ["re"] pc q && keepL ins we0Pc ["we"] pc q &&
    keepL ins rdPc ["p", "re"] pc q && keepL ins wrPc ["p", "we"] pc q &&
    keepL ins renzPc ["re"] pc q && keepL ins wenzPc ["we"] pc q &&
    keepL ins npnzPc ["np"] pc q && keepL ins mkRPc ["np"] pc q && keepL ins mkWPc ["np"] pc q &&
    keepL ins pnzPc ["p"] pc q && keepL ins rdr1Pc ["rdr"] pc q && keepL ins rdr0Pc ["rdr"] pc q &&
    keepL ins last0Pc ["last"] pc q && keepL ins last1Pc ["last"] pc q &&
    keepL ins last01Pc ["last"] pc q && !dead2Pc q &&
    gfacts.all fun t => keepL ins (inR t.rng) [t.x, "p"] pc q

/-- The pcs with a case of their own. -/
def special2 (pc : Nat) : Bool :=
  inR [(5, 5), (7, 9), (12, 14), (18, 18), (20, 21), (25, 28), (33, 34), (38, 41), (46, 47),
       (51, 52), (117, 118), (206, 209), (219, 221), (225, 232), (234, 235), (248, 255),
       (257, 258), (263, 266), (276, 276), (280, 289), (291, 292), (305, 312),
       (314, 315), (320, 321), (343, 344)] pc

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
  cntP : ∀ p, p ≠ 0 → s.g "plive" p = 1 → (∀ c, (view (s.cpu c)).mkr ≠ p) →
    s.g "pins" p = cpuSum s.cpu (fun c => if (view c).pn = p then 1 else 0)
  /-- The one who frees a pipe, or makes it, is alone with it. -/
  alone : ∀ c p, p ≠ 0 → (view (s.cpu c)).fr = p ∨ (view (s.cpu c)).mkr = p →
    (∀ c', c' ≠ c → ¬ (view (s.cpu c')).stake p) ∧ s.g "boxr" 0 ≠ p ∧ s.g "boxw" 0 ≠ p
  /-- And the one who frees it has found no end open and no pin. -/
  frz : ∀ c p, p ≠ 0 → (view (s.cpu c)).fr = p →
    s.g "readers" p = 0 ∧ s.g "writers" p = 0 ∧ s.g "pins" p = 0

theorem view_init (c : Cpu) (hp : c.pc = 0) (hl : ∀ x, c.l x = 0) :
    view c = ⟨0, 0, 0, 0, 0, 0⟩ := by
  simp [view, rEd, wEd, pNd, cLd, fRd, mKd, inR, hp, Src.eval, hl]

theorem J_init : J (init n) where
  loc := fun c => by
    constructor <;>
      simp [init, re0Pc, we0Pc, rdPc, wrPc, renzPc, wenzPc, npnzPc, pnzPc, rdr1Pc, rdr0Pc, last0Pc, last1Pc, last01Pc,
        dead2Pc, inR]
  glob := fun c t ht hr => by
    simp only [gfacts, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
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
  cntP := fun p _ h _ => by simp [init] at h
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
words and leaves its view as it was, but that it may give up a
closer's place, keeps the invariant, given `k`'s own facts after it. -/
theorem J.same' (h : J s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hr : (view c').r = (view (s.cpu k)).r) (hwv : (view c').w = (view (s.cpu k)).w)
    (hpn : (view c').pn = (view (s.cpu k)).pn)
    (hcl : (view c').cl = (view (s.cpu k)).cl ∨ (view c').cl = 0)
    (hfr : (view c').fr = (view (s.cpu k)).fr) (hmk : (view c').mkr = (view (s.cpu k)).mkr)
    (hw : ∀ w i, lifeWord w = true → g' w i = s.g w i)
    (hl : LocOK c') (hg : GlobOK g' c') (hm : MkOK g' c') :
    J { s with g := g', cpu := upd s.cpu k c' } := by
  have hstk : ∀ p, (view c').stake p → (view (s.cpu k)).stake p := by
    rintro p ⟨hp, hs⟩
    refine ⟨hp, ?_⟩
    rw [hr, hwv, hpn, hfr, hmk] at hs
    rcases hcl with e | e
    · rw [e] at hs; exact hs
    · rw [e] at hs
      rcases hs with hs | hs | hs | hs | hs | hs
      · exact Or.inl hs
      · exact Or.inr (Or.inl hs)
      · exact Or.inr (Or.inr (Or.inl hs))
      · exact absurd hs.symm hp
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hs))))
  have hstake : ∀ c p, (view (upd s.cpu k c' c)).stake p → (view (s.cpu c)).stake p := by
    intro c p
    by_cases hck : c = k
    · rw [hck]; simpa using hstk p
    · simp [upd_ne _ _ _ _ hck]
  have hvr : ∀ c, (view (upd s.cpu k c' c)).r = (view (s.cpu c)).r := fun c => by
    by_cases hck : c = k
    · rw [hck]; simpa using hr
    · simp [upd_ne _ _ _ _ hck]
  have hvw : ∀ c, (view (upd s.cpu k c' c)).w = (view (s.cpu c)).w := fun c => by
    by_cases hck : c = k
    · rw [hck]; simpa using hwv
    · simp [upd_ne _ _ _ _ hck]
  have hvp : ∀ c, (view (upd s.cpu k c' c)).pn = (view (s.cpu c)).pn := fun c => by
    by_cases hck : c = k
    · rw [hck]; simpa using hpn
    · simp [upd_ne _ _ _ _ hck]
  have hvf : ∀ c, (view (upd s.cpu k c' c)).fr = (view (s.cpu c)).fr := fun c => by
    by_cases hck : c = k
    · rw [hck]; simpa using hfr
    · simp [upd_ne _ _ _ _ hck]
  have hvm : ∀ c, (view (upd s.cpu k c' c)).mkr = (view (s.cpu c)).mkr := fun c => by
    by_cases hck : c = k
    · rw [hck]; simpa using hmk
    · simp [upd_ne _ _ _ _ hck]
  have hpl : ∀ i, g' "plive" i = s.g "plive" i := fun i => hw _ i rfl
  have hrd : ∀ i, g' "readers" i = s.g "readers" i := fun i => hw _ i rfl
  have hwr : ∀ i, g' "writers" i = s.g "writers" i := fun i => hw _ i rfl
  have hpi : ∀ i, g' "pins" i = s.g "pins" i := fun i => hw _ i rfl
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
  · simp only [hpl]; exact h.live c p (hstake c p hs)
  · simp only [hbr, hpl]; exact h.boxr
  · simp only [hbw, hpl]; exact h.boxw
  · simp only [hvm] at hmm
    simp only [hrd, hbr, hpl] at hlv ⊢
    rw [h.cntR p hp hlv hmm]
    congr 1
    exact (cpuSum_congr (fun c => by simp only [hvr])).symm
  · simp only [hvm] at hmm
    simp only [hwr, hbw, hpl] at hlv ⊢
    rw [h.cntW p hp hlv hmm]
    congr 1
    exact (cpuSum_congr (fun c => by simp only [hvw])).symm
  · simp only [hvm] at hmm
    simp only [hpi, hpl] at hlv ⊢
    rw [h.cntP p hp hlv hmm]
    exact (cpuSum_congr (fun c => by simp only [hvp])).symm
  · simp only [hvf, hvm] at hf
    simp only [hbr, hbw]
    obtain ⟨h1, h2, h3⟩ := h.alone c p hp hf
    exact ⟨fun c' hcc hs => h1 c' hcc (hstake c' p hs), h2, h3⟩
  · simp only [hvf] at hf
    simp only [hrd, hwr, hpi]
    exact h.frz c p hp hf

theorem J.same (h : J s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hv : view c' = view (s.cpu k))
    (hw : ∀ w i, lifeWord w = true → g' w i = s.g w i)
    (hl : LocOK c') (hg : GlobOK g' c') (hm : MkOK g' c') :
    J { s with g := g', cpu := upd s.cpu k c' } :=
  h.same' k c' g' (by rw [hv]) (by rw [hv]) (by rw [hv]) (Or.inl (by rw [hv])) (by rw [hv])
    (by rw [hv]) hw hl hg hm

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
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v1, v2⟩, v3⟩, v4⟩, v5⟩, v6⟩, l1⟩, l2⟩, l3⟩, l4⟩, l5⟩, l6⟩, m1⟩, m2⟩, m3⟩,
    l7⟩, l8⟩, l9⟩, l10⟩, l11⟩, l12⟩, hd⟩, hgf⟩ := hq
  have hw : ∀ w i, lifeWord w = true → (execInstr s.g (s.cpu k) v ins).1 w i = s.g w i := by
    intro w i hlw
    refine exec_g_frame ins _ _ v (fun r hr e => ?_)
    rw [hr] at hwr
    simp only [Bool.not_eq_true'] at hwr
    rw [← e.1, hlw] at hwr; cases hwr
  have hk := h.loc k
  refine h.same k _ _ ?_ hw ?_ ?_ ?_
  · simp only [view, View.mk.injEq]
    exact ⟨srcKeep_eval _ _ v v1, srcKeep_eval _ _ v v2, srcKeep_eval _ _ v v3,
      srcKeep_eval _ _ v v4, srcKeep_eval _ _ v v5, srcKeep_eval _ _ v v6⟩
  · refine ⟨fun hr => ?_, fun hr => ?_, fun hr => ?_, fun hr => ?_, fun hr => ?_, fun hr => ?_,
      fun hr => ?_, fun hr => ?_, fun hr => ?_, fun hr => ?_, fun hr => ?_, fun hr => ?_,
      fun hr => ?_, hd⟩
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
    · obtain ⟨hp, hx⟩ := keepL_use l10 hr s.g (s.cpu k) v
      rw [hx "last" (by simp)]; exact hk.last0 hp
    · obtain ⟨hp, hx⟩ := keepL_use l11 hr s.g (s.cpu k) v
      rw [hx "last" (by simp)]; exact hk.last1 hp
    · obtain ⟨hp, hx⟩ := keepL_use l12 hr s.g (s.cpu k) v
      rw [hx "last" (by simp)]; exact hk.last01 hp
  · intro t ht hr
    obtain ⟨hp, hx⟩ := keepL_use (List.all_eq_true.1 hgf t ht) hr s.g (s.cpu k) v
    rw [hx t.x (by simp), hx "p" (by simp), hw _ _ (gfacts_life t ht)]
    exact h.glob k t ht hp
  · refine ⟨fun hr => ?_, fun hr => ?_⟩
    · obtain ⟨hp, hx⟩ := keepL_use m2 hr s.g (s.cpu k) v
      rw [hx "np" (by simp), hw _ _ rfl]; exact (h.mkc k).rd hp
    · obtain ⟨hp, hx⟩ := keepL_use m3 hr s.g (s.cpu k) v
      rw [hx "np" (by simp), hw _ _ rfl]; exact (h.mkc k).wr hp

end Files.Pipe
