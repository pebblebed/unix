-- Copyright 2026 Pebblebed Management Company, LLC.
import files.pipe2_life_step
import concurrency.adaptive_outlive

/-!
# files/pipe2_safe.lean

The pipe's second program (files/pipe2.lean; PLAN.md, p3, step 2b): the
second layer of its invariant, of every reachable state, and what it
says of a run, as files/pipe_safe.lean is the first program's.

`J_step`: one step keeps files/pipe2_life.lean's `J`, given
files/pipe2_lock.lean's `Inv` (`J.quiet`'s table, and the 54 of
`specials` by a lemma each in files/pipe2_life_step.lean). `J_reach`:
`J` of every reachable state. Whence `stake_live`, `counts_exact`,
`free_alone` (the free, pcs 476 and 508, alone with both ends gone),
`touch_live` (no word of a freed pipe is touched: its ring, indices,
counts, records, sequences, ghosts and both its locks' owner words)
and `lock_outlives`, of both of a pipe's locks: a CPU inside a call of
a pipe's lock or of its call mutex is at a lock of a pipe that is
allocated and not freed (concurrency/adaptive_outlive.lean's
`LockOutlives`). A lock is named by `l`: a pipe's lock by the pipe,
its call mutex by the pipe plus NP; `lockPipe` reads the pipe back,
which is the lock's own pipe because every pipe a CPU or a box holds
is at most NP (`ids_reach`: the allocator chooses below NP + 1, and
the ids are only copied after).
-/

set_option warningAsError true
namespace Files.Pipe2
open Model Model.Wait Concurrency.Adaptive Concurrency.Adaptive.Spec
variable {n : Nat} {s : Sys n}

/-! ## The step -/

/-- The instructions with a lemma of their own. -/
def specials : List Nat :=
  [5, 7, 8, 9, 16, 17, 18, 20, 22, 23, 27, 28, 29, 30, 35, 36, 40, 41, 42, 43, 48, 49, 53, 54, 215, 216, 449, 450, 451, 452, 462, 463, 464, 470, 474, 475, 476, 481, 482, 483, 484, 494, 498, 499, 502, 506, 507, 508, 513, 514, 538, 539, 563, 564]

set_option maxRecDepth 100000 in
theorem specials_table :
    allPcs prog (fun pc _ => !special2 pc || specials.contains pc) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
theorem J.special (hI : Inv s) (h : J s) (k : Fin n) (v : Nat) :
    ∀ p ∈ specials, (s.cpu k).pc = p → J (step prog s k v) := by
  intro p hmem hp
  simp only [specials, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact J.s5 h k v hp
  · exact J.s7 h k v hp
  · exact J.s8 h k v hp
  · exact J.s9 h k v hp
  · exact J.s16 h k v hp
  · exact J.s17 h k v hp
  · exact J.s18 h k v hp
  · exact J.s20 h k v hp
  · exact J.s22 h k v hp
  · exact J.s23 h k v hp
  · exact J.s27 h k v hp
  · exact J.s28 h k v hp
  · exact J.s29 h k v hp
  · exact J.s30 h k v hp
  · exact J.s35 h k v hp
  · exact J.s36 h k v hp
  · exact J.s40 h k v hp
  · exact J.s41 h k v hp
  · exact J.s42 h k v hp
  · exact J.s43 h k v hp
  · exact J.s48 h k v hp
  · exact J.s49 h k v hp
  · exact J.s53 h k v hp
  · exact J.s54 h k v hp
  · exact J.s215 h k v hp
  · exact J.s216 h k v hp
  · exact J.s449 h k v hp
  · exact J.s450 h k v hp
  · exact J.s451 h k v hp
  · exact J.s452 h k v hp
  · exact J.s462 h k v hp
  · exact J.s463 h k v hp
  · exact J.s464 hI h k v hp
  · exact J.s470 h k v hp
  · exact J.s474 h k v hp
  · exact J.s475 h k v hp
  · exact J.s476 h k v hp
  · exact J.s481 h k v hp
  · exact J.s482 h k v hp
  · exact J.s483 h k v hp
  · exact J.s484 h k v hp
  · exact J.s494 h k v hp
  · exact J.s498 h k v hp
  · exact J.s499 hI h k v hp
  · exact J.s502 h k v hp
  · exact J.s506 h k v hp
  · exact J.s507 h k v hp
  · exact J.s508 h k v hp
  · exact J.s513 h k v hp
  · exact J.s514 h k v hp
  · exact J.s538 h k v hp
  · exact J.s539 h k v hp
  · exact J.s563 h k v hp
  · exact J.s564 h k v hp

/-- **One step keeps the invariant.** -/
theorem J_step (hI : Inv s) (h : J s) (k : Fin n) (v : Nat) : J (step prog s k v) := by
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · simp only [step, hins]; exact h
  have hq := allPcs_at quiet2_table hins
  have hs := allPcs_at specials_table hins
  simp only [Bool.or_eq_true, (hI.cpu k).alive, (h.loc k).alive2, Bool.false_eq_true,
    or_false] at hq
  rcases hq with hq | hq
  · simp only [hq, Bool.not_true, Bool.false_or, List.contains_iff_mem] at hs
    exact h.special hI k v _ hs rfl
  · exact h.quiet k v hins hq

theorem J_reach {s : Sys n} (h : Reach prog (init n) s) : J s :=
  (Reach.inv (P := fun s => Inv s ∧ J s) ⟨inv_init, J_init⟩
    (fun s k v hs => ⟨inv_step s k v hs.1, J_step hs.1 hs.2 k v⟩) h).2

/-! ## What it says of a run -/

/-- **A stake is in a live pipe.** Whatever a CPU holds of pipe `p`
(an end, a closer's reference, the right to free it or the making of
it), `p` has not been freed. -/
theorem stake_live {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) (p : Nat)
    (hs : (view (s.cpu c)).stake p) : s.g "plive" p = 1 :=
  (J_reach h).live c p hs

/-- **The counts are the ends.** Of a live pipe nobody is still
making, `readers` is the number of CPUs that have its read end plus the
one in the box, `writers` the same of its write end, and `closed`, the
ends gone, makes two with the references to it: the ends in CPUs'
hands and the boxes, and the closers between their count's store and
their count of `closed`. -/
theorem counts_exact {s : Sys n} (h : Reach prog (init n) s) (p : Nat) (hp : p ≠ 0)
    (hl : s.g "plive" p = 1) (hm : ∀ c, (view (s.cpu c)).mkr ≠ p) :
    s.g "readers" p = cpuSum s.cpu (fun c => if (view c).r = p then 1 else 0) +
        (if s.g "boxr" 0 = p then 1 else 0) ∧
    s.g "writers" p = cpuSum s.cpu (fun c => if (view c).w = p then 1 else 0) +
        (if s.g "boxw" 0 = p then 1 else 0) ∧
    s.g "closed" p + cpuSum s.cpu (fun c => (view c).refs p) +
        ((if s.g "boxr" 0 = p then 1 else 0) + (if s.g "boxw" 0 = p then 1 else 0)) = 2 :=
  ⟨(J_reach h).cntR p hp hl hm, (J_reach h).cntW p hp hl hm, (J_reach h).cntC p hp hl hm⟩

/-- The one who frees pipe `P`, of the invariant: both ends are gone
and nobody else has anything of it. -/
theorem J.freer (hJ : J s) (c : Fin n) (P : Nat) (hpz : P ≠ 0)
    (hfr : (view (s.cpu c)).fr = P) (hmk0 : (view (s.cpu c)).mkr = 0) :
    s.g "plive" P = 1 ∧ s.g "closed" P = 2 ∧ s.g "readers" P = 0 ∧ s.g "writers" P = 0 ∧
    (∀ c', c' ≠ c → ¬ (view (s.cpu c')).stake P) ∧ s.g "boxr" 0 ≠ P ∧ s.g "boxw" 0 ≠ P := by
  have hc2 := hJ.frz c P hpz hfr
  obtain ⟨a1, a2, a3⟩ := hJ.alone c P hpz (Or.inl hfr)
  have hlive := hJ.live c P ⟨hpz, Or.inr (Or.inr (Or.inr (Or.inl hfr)))⟩
  have hmk : ∀ c', (view (s.cpu c')).mkr ≠ P := by
    intro c' e
    by_cases hcc : c' = c
    · rw [hcc, hmk0] at e; exact hpz e.symm
    · exact a1 c' hcc ⟨hpz, Or.inr (Or.inr (Or.inr (Or.inr e)))⟩
  have hC := hJ.cntC P hpz hlive hmk
  have hR := hJ.cntR P hpz hlive hmk
  have hW := hJ.cntW P hpz hlive hmk
  have hz : cpuSum s.cpu (fun c => (view c).refs P) = 0 := by omega
  have hr0 : cpuSum s.cpu (fun c => if (view c).r = P then 1 else 0) = 0 :=
    cpuSum_eq_zero (fun c' => by
      have := cpuSum_zero hz c'
      by_cases e : (view (s.cpu c')).r = P
      · simp [View.refs, e] at this
      · simp [e])
  have hw0 : cpuSum s.cpu (fun c => if (view c).w = P then 1 else 0) = 0 :=
    cpuSum_eq_zero (fun c' => by
      have := cpuSum_zero hz c'
      by_cases e : (view (s.cpu c')).w = P
      · simp [View.refs, e] at this
      · simp [e])
  refine ⟨hlive, hc2, ?_, ?_, a1, a2, a3⟩
  · rw [hR, hr0]; simp [a2]
  · rw [hW, hw0]; simp [a3]

/-- **The one who frees a pipe is alone with it.** At the store that
frees pipe `p` (pc 476 in the read end's close, 508 in the write end's)
both ends of `p` are gone, so no end of it is open, in a CPU's hands
or in the box; and no other CPU has anything of it: in particular no
closer is between its section and its own count of `closed`, where
its release of the pipe's lock and its wake of the other side are. -/
theorem free_alone {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : (s.cpu c).pc = 476 ∨ (s.cpu c).pc = 508) :
    (s.cpu c).l "p" ≠ 0 ∧ s.g "plive" ((s.cpu c).l "p") = 1 ∧
    s.g "closed" ((s.cpu c).l "p") = 2 ∧
    s.g "readers" ((s.cpu c).l "p") = 0 ∧ s.g "writers" ((s.cpu c).l "p") = 0 ∧
    (∀ c', c' ≠ c → ¬ (view (s.cpu c')).stake ((s.cpu c).l "p")) ∧
    s.g "boxr" 0 ≠ (s.cpu c).l "p" ∧ s.g "boxw" 0 ≠ (s.cpu c).l "p" := by
  have hJ := J_reach h
  have hpz : (s.cpu c).l "p" ≠ 0 :=
    (hJ.loc c).pnz (by rcases hpc with e | e <;> rw [e] <;> decide)
  have hfr : (view (s.cpu c)).fr = (s.cpu c).l "p" := by
    rcases hpc with e | e <;> simp [view, fRd, inR, e, Src.eval]
  have hmk0 : (view (s.cpu c)).mkr = 0 := by
    rcases hpc with e | e <;> simp [view, mKd, inR, e, Src.eval]
  exact ⟨hpz, hJ.freer c _ hpz hfr hmk0⟩

/-! ## Pipe ids are at most NP -/

/-- The locals that hold a pipe's id, and the two boxes. -/
def idLocals : List String := ["re", "we", "np", "p", "bx"]

structure Ids (s : Sys n) : Prop where
  loc : ∀ c, ∀ x ∈ idLocals, (s.cpu c).l x ≤ NP
  br : s.g "boxr" 0 ≤ NP
  bw : s.g "boxw" 0 ≤ NP

/-- The instructions that write an id: the allocator's choice below
NP + 1, and copies. -/
def idForms : List Instr := [
  .assign "np" (.lit 0), .assign "p" (.var "re"), .assign "p" (.var "we"),
  .assign "re" (.lit 0), .assign "re" (.var "np"), .assign "we" (.lit 0), .assign "we" (.var "np"),
  .cas "bx" (Ref.scalar "boxr") (.lit 0) (.var "re"), .cas "bx" (Ref.scalar "boxw") (.lit 0) (.var "we"),
  .choose "np" (.lit (NP + 1)), .xchg "re" (Ref.scalar "boxr") (.lit 0),
  .xchg "we" (Ref.scalar "boxw") (.lit 0)]

def writesId (ins : Instr) : Bool :=
  (match ins.def? with | some x => idLocals.contains x | none => false) ||
  (match ins.wref? with | some r => r.name == "boxr" || r.name == "boxw" | none => false)

def plainIns (ins : Instr) : Bool :=
  match ins with
  | .switch _ _ => false
  | .ctxinit _ _ => false
  | _ => true

set_option maxRecDepth 100000 in
theorem ids_table :
    allPcs prog (fun _ ins => (!writesId ins || idForms.contains ins) && plainIns ins) = true := by
  decide +kernel

theorem ids_init : Ids (init n) where
  loc := fun c x _ => by simp [init]
  br := by simp [init]
  bw := by simp [init]

theorem Ids.upd (h : Ids s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hl : ∀ x ∈ idLocals, c'.l x ≤ NP) (hbr : g' "boxr" 0 ≤ NP) (hbw : g' "boxw" 0 ≤ NP) :
    Ids { s with g := g', cpu := upd s.cpu k c' } where
  loc := fun c x hx => by
    by_cases hck : c = k
    · rw [hck]; simp only [upd_same]; exact hl x hx
    · simp only [upd_ne _ _ _ _ hck]; exact h.loc c x hx
  br := hbr
  bw := hbw

/-- A compare-and-swap's store, read at any word: the word it names
when the compare held, else as it was. -/
theorem cas_g (g : Store) (c : Cpu) (v : Nat) (x : String) (r : Ref) (a b : Expr) (w : String)
    (i : Nat) : (execInstr g c v (.cas x r a b)).1 w i =
      if g r.name (r.eval c) = a.eval c ∧ w = r.name ∧ i = r.eval c then b.eval c else g w i := by
  simp only [execInstr]
  by_cases h : g r.name (r.eval c) = a.eval c <;> simp [h, Store.set_def]

/-- A compare-and-swap's locals: the old word in its target. -/
theorem cas_l (g : Store) (c : Cpu) (v : Nat) (x : String) (r : Ref) (a b : Expr) :
    (execInstr g c v (.cas x r a b)).2.l = upd c.l x (g r.name (r.eval c)) := rfl

theorem ids_step (h : Ids s) (k : Fin n) (v : Nat) : Ids (step prog s k v) := by
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · simp only [step, hins]; exact h
  have ht := allPcs_at ids_table hins
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ht
  obtain ⟨hw, hpl⟩ := ht
  rw [Model.step_exec prog s k v hins (fun a b e => by subst e; simp [plainIns] at hpl)
    (fun a b e => by subst e; simp [plainIns] at hpl)]
  have hk := h.loc k
  have hre := hk "re" (by simp [idLocals])
  have hwe := hk "we" (by simp [idLocals])
  have hnp := hk "np" (by simp [idLocals])
  have hp := hk "p" (by simp [idLocals])
  have hbx := hk "bx" (by simp [idLocals])
  have hb1 := h.br
  have hb2 := h.bw
  rcases hw with hw | hw
  · refine h.upd k _ _ (fun x hx => ?_) ?_ ?_
    · have hd : ins.def? ≠ some x := by
        intro e
        simp only [idLocals, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [writesId, e, idLocals] at hw
      rw [exec_keeps _ _ v hd]; exact hk x hx
    · rw [exec_g_frame ins _ _ v (fun r hr e => by
        simp [writesId, hr, ← e.1] at hw)]; exact hb1
    · rw [exec_g_frame ins _ _ v (fun r hr e => by
        simp [writesId, hr, ← e.1] at hw)]; exact hb2
  · simp only [idForms, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine h.upd k _ _ (fun x hx => ?_) ?_ ?_ <;>
      (try simp only [cas_g, cas_l]) <;>
      first
        | (simp only [idLocals, List.mem_cons, List.not_mem_nil, or_false] at hx
           rcases hx with rfl | rfl | rfl | rfl | rfl <;>
             simp [execInstr, Expr.eval, NP] at * <;>
             first | omega | (by_cases hv : v < 3 <;> simp [hv] <;> omega))
        | (simp [execInstr, Expr.eval, Store.set_def, NP] at * <;> (try split) <;> omega)

theorem ids_reach {s : Sys n} (h : Reach prog (init n) s) : Ids s :=
  Reach.inv ids_init (fun _ k v hs => ids_step hs k v) h

/-! ## No word of a freed pipe is touched -/

/-- The shared word an instruction reads or writes. -/
def refOf : Instr → Option Ref
  | .load _ r => some r
  | .store r _ => some r
  | .fetchAdd _ r _ => some r
  | .cas _ r _ _ => some r
  | .xchg _ r _ => some r
  | _ => none

/-- The words of a pipe: its ring, its indices, its counts, its records,
its two wait sequences, its ghosts and its locks' owner words. (`plive`
is the allocator's word of it, not the pipe's.) -/
def pipeWord (w : String) : Bool :=
  ["ring", "head", "len", "readers", "writers", "closed", "rseq", "wseq", "rtot", "wtot", "hist",
   "owner", "rlen", "rfill", "rhead", "rcnt"].contains w

/-- The expression that names the pipe in a reference to one of its
words: `ring[p * PIPE_SIZE + i]`, `rlen[p * PIPE_RECS + s]` (and
`rfill`), `hist[k * (NP + 1) + p]`, `w[p]`; an owner word by its lock's
id, which `lockPipe` reads. -/
def pipeOf (r : Ref) : Option Expr :=
  match r.idx with
  | some (.add (.mul a b) i) =>
      if r.name = "ring" ∨ r.name = "rlen" ∨ r.name = "rfill" then some a
      else if r.name = "hist" then some i
      else some (.add (.mul a b) i)
  | some e => some e
  | none => none

/-- The pipe a lock's id names: a pipe's lock by the pipe, its call
mutex by the pipe plus NP. -/
def lockPipe (l : Nat) : Nat := if l ≤ NP then l else l - NP

/-- By the pc alone: this CPU has a stake in the pipe its `p` names. -/
def stkP (pc : Nat) : Bool :=
  (rdPc pc && rEd pc == .v "re") || (wrPc pc && wEd pc == .v "we") ||
  (pnzPc pc && (rEd pc == .v "p" || wEd pc == .v "p" || cLd pc == .v "p" || fRd pc == .v "p"))

/-- And in the pipe its `np` names: the one it is making. -/
def stkN (pc : Nat) : Bool :=
  npnzPc pc && (mKd pc == .v "np" || rEd pc == .v "np")

theorem stkP_stake {c : Cpu} (hl : LocOK c) (h : stkP c.pc = true) :
    (view c).stake (c.l "p") := by
  simp only [stkP, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc] at h
  rcases h with ⟨hr, he⟩ | ⟨hw, he⟩ | ⟨hpz, h⟩
  · obtain ⟨e1, e2⟩ := hl.rd hr
    refine ⟨by rw [e1]; exact e2, Or.inl ?_⟩
    show (rEd c.pc).eval c = _
    rw [he, e1]; rfl
  · obtain ⟨e1, e2⟩ := hl.wr hw
    refine ⟨by rw [e1]; exact e2, Or.inr (Or.inl ?_)⟩
    show (wEd c.pc).eval c = _
    rw [he, e1]; rfl
  · refine ⟨hl.pnz hpz, ?_⟩
    rcases h with he | he | he | he
    · exact Or.inl (show (rEd c.pc).eval c = _ by rw [he]; rfl)
    · exact Or.inr (Or.inl (show (wEd c.pc).eval c = _ by rw [he]; rfl))
    · exact Or.inr (Or.inr (Or.inl (show (cLd c.pc).eval c = _ by rw [he]; rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (show (fRd c.pc).eval c = _ by rw [he]; rfl))))

theorem stkN_stake {c : Cpu} (hl : LocOK c) (h : stkN c.pc = true) :
    (view c).stake (c.l "np") := by
  simp only [stkN, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hnz, he | he⟩ := h
  · exact ⟨hl.npnz hnz, Or.inr (Or.inr (Or.inr (Or.inr
      (show (mKd c.pc).eval c = _ by rw [he]; rfl))))⟩
  · exact ⟨hl.npnz hnz, Or.inl (show (rEd c.pc).eval c = _ by rw [he]; rfl)⟩

theorem lockPipe_low {p : Nat} (h : p ≤ NP) : lockPipe p = p := by simp [lockPipe, h]
theorem lockPipe_high {p : Nat} (h : p ≠ 0) : lockPipe (p + NP) = p := by
  simp [lockPipe, NP]; omega

/-- Every access to a word of a pipe names the pipe by `p`, by `np`, or
by `l`, which is `p` for the pipe's lock and `p + NP` for its call
mutex, at a pc where the CPU has a stake in that pipe. -/
def touchOK (pc : Nat) (ins : Instr) : Bool :=
  match refOf ins with
  | none => true
  | some r => !pipeWord r.name ||
      (pipeOf r == some (.var "p") && stkP pc) ||
      (pipeOf r == some (.var "l") && lpPc pc && stkP pc) ||
      (pipeOf r == some (.var "l") && lcPc pc && stkP pc) ||
      (pipeOf r == some (.var "np") && stkN pc)

set_option maxRecDepth 100000 in
theorem touch_table : allPcs prog touchOK = true := by decide +kernel

/-- **No word of a pipe is touched once the pipe is freed.** Whenever a
CPU is at an instruction that reads or writes a word of a pipe (ring,
indices, counts, records, wait sequences, ghosts, either lock's owner
word), the pipe the reference names is one that is allocated and has
not been freed. -/
theorem touch_live {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) {ins : Instr} {r : Ref}
    (hins : prog[(s.cpu c).pc]? = some ins) (hr : refOf ins = some r)
    (hw : pipeWord r.name = true) :
    ∃ e, pipeOf r = some e ∧ lockPipe (e.eval (s.cpu c)) ≠ 0 ∧
      s.g "plive" (lockPipe (e.eval (s.cpu c))) = 1 := by
  have hJ := J_reach h
  have hI := inv_reach h
  have hD := (ids_reach h).loc c
  simp only [idLocals, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hD
  have ht := allPcs_at touch_table hins
  simp only [touchOK, hr, hw, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at ht
  rcases ht with (((⟨he, hs⟩ | ⟨⟨he, hlp⟩, hs⟩) | ⟨⟨he, hlc⟩, hs⟩) | ⟨he, hs⟩)
  · have hst := stkP_stake (hJ.loc c) hs
    refine ⟨_, he, ?_⟩
    simp only [Expr.eval]
    rw [lockPipe_low hD.2.2.2.1]; exact ⟨hst.1, hJ.live c _ hst⟩
  · have hst := stkP_stake (hJ.loc c) hs
    refine ⟨_, he, ?_⟩
    simp only [Expr.eval]
    rw [(hI.cpu c).lp hlp, lockPipe_low hD.2.2.2.1]; exact ⟨hst.1, hJ.live c _ hst⟩
  · have hst := stkP_stake (hJ.loc c) hs
    refine ⟨_, he, ?_⟩
    simp only [Expr.eval]
    rw [(hI.cpu c).lc hlc, lockPipe_high hst.1]; exact ⟨hst.1, hJ.live c _ hst⟩
  · have hst := stkN_stake (hJ.loc c) hs
    refine ⟨_, he, ?_⟩
    simp only [Expr.eval]
    rw [lockPipe_low hD.2.2.1]; exact ⟨hst.1, hJ.live c _ hst⟩

/-! ## Both of a pipe's locks outlive every call of them -/

/-- Where the program calls a pipe's lock or its call mutex: the first
instruction of each inlined `absAcquire` (after the client's ghost
`l`), and each `absRelease`. -/
def pipeSites : Sites :=
  ⟨[62, 86, 150, 177, 232, 244, 312, 330, 394, 454, 486, 516, 541, 573], [117, 125, 131, 137, 139, 200, 211, 255, 272, 283, 290, 296, 299, 341, 369, 378, 381, 438, 444, 469, 501, 527, 553, 613, 623, 629, 635]⟩

set_option maxRecDepth 100000 in
theorem pipeSites_ok : pipeSites.ok prog = true := by decide +kernel

/-- At every pc inside a call of either lock that something reaches,
`l` names it by the lock layer's facts and the CPU's stake in `p` can
be read off the pc. (An acquire's dead jump, after its loop's, is
inside the call and reached by nothing.) -/
def callOK (pc : Nat) : Bool :=
  !pipeSites.inCall pc || deadPc pc || ((lpPc pc || lcPc pc) && stkP pc)

set_option maxRecDepth 100000 in
theorem call_table : (List.range 660).all callOK = true := by decide +kernel

theorem call_stake {pc : Nat} (h : pipeSites.inCall pc = true) (hd : deadPc pc = false) :
    (lpPc pc = true ∨ lcPc pc = true) ∧ stkP pc = true := by
  have hb : pc < 660 := by
    simp only [Sites.inCall, pipeSites, acqLen_eq, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    omega
  have := List.all_eq_true.1 call_table pc (List.mem_range.2 hb)
  simpa [callOK, h, hd] using this

/-- **Both of a pipe's locks outlive every call of them**
(concurrency/adaptive_outlive.lean's `LockOutlives`, of this program): a
CPU at an instruction of an acquire of a pipe's lock or of its call
mutex, at a release's exchange, or at the pc after it, where every
instruction of the real release after its exchange stands, is at a
lock of a pipe (`lockPipe` of the lock's id) that is allocated and has
not been freed. -/
theorem lock_outlives {s : Sys n} (h : Reach prog (init n) s) :
    LockOutlives pipeSites (fun g l => lockPipe l ≠ 0 ∧ g "plive" (lockPipe l) = 1) s := by
  intro c hc
  have hJ := J_reach h
  have hI := inv_reach h
  have hD := (ids_reach h).loc c
  simp only [idLocals, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hD
  obtain ⟨hpcs, hs⟩ := call_stake hc (hI.cpu c).alive
  have hst := stkP_stake (hJ.loc c) hs
  show lockPipe ((s.cpu c).l "l") ≠ 0 ∧ s.g "plive" (lockPipe ((s.cpu c).l "l")) = 1
  rcases hpcs with h1 | h1
  · rw [(hI.cpu c).lp h1, lockPipe_low hD.2.2.2.1]; exact ⟨hst.1, hJ.live c _ hst⟩
  · rw [(hI.cpu c).lc h1, lockPipe_high hst.1]; exact ⟨hst.1, hJ.live c _ hst⟩

/-- info: 'Files.Pipe2.lock_outlives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lock_outlives

/-- info: 'Files.Pipe2.touch_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms touch_live

/-- info: 'Files.Pipe2.free_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms free_alone

end Files.Pipe2
