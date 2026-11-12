-- Copyright 2026 Pebblebed Management Company, LLC.
import files.pipe_life_step

/-!
# files/pipe_safe.lean

The pipe's program (files/pipe.lean): the second layer of its
invariant, of every reachable state, and what it says of a run.

`J_step`: one step keeps files/pipe_life.lean's `J`, given
files/pipe_lock.lean's `Inv` (282 instructions by `J.quiet`'s table,
the 84 of `specials` by a lemma each in files/pipe_life_step.lean).
`J_reach`: `J` of every state reachable from `init`. Whence:

* `stake_live`: whatever a CPU has of a pipe, the pipe is not freed;
* `counts_exact`: a live pipe's `readers`, `writers` and `pins` are
  the ends in CPUs' hands plus the box's, and the closers pinned;
* `free_alone`: at the store that frees a pipe no end of it is open,
  no closer is pinned, and no other CPU has anything of it;
* `touch_live`: an instruction that reads or writes a word of a pipe
  names a pipe that is allocated and not freed. `touch_table` is the
  check, over the program's text, that every such reference names its
  pipe by `p` (the lock's owner word by `l`, which is `p` there) or by
  `np` at a pc where the CPU's stake can be read off the pc.

These are theorems of the program over the lock's specification
(`absAcquire`, `absRelease`), under sequential consistency.
files/pipe.c is still the trusted C; PLAN.md says what is owed.
-/

set_option warningAsError true
namespace Files.Pipe
open Model Model.Wait Concurrency.Adaptive Concurrency.Adaptive.Spec
variable {n : Nat} {s : Sys n}

/-! ## The step -/

/-- The instructions with a lemma of their own. -/
def specials : List Nat :=
  [5, 7, 8, 9, 14, 15, 16, 18, 20, 21, 25, 26, 27, 28, 33, 34, 38, 39, 40, 41, 46, 47, 51, 52, 117, 118, 206, 207, 208, 209, 219, 220, 221, 225, 226, 227, 228, 229, 230, 231, 232, 234, 235, 248, 249, 250, 251, 252, 253, 254, 255, 257, 258, 263, 264, 265, 266, 276, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 291, 292, 305, 306, 307, 308, 309, 310, 311, 312, 314, 315, 320, 321, 343, 344]

set_option maxRecDepth 100000 in
theorem specials_table :
    allPcs prog (fun pc _ => !special2 pc || specials.contains pc) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
theorem J.special (hI : Inv s) (h : J s) (k : Fin n) (v : Nat) :
    ∀ p ∈ specials, (s.cpu k).pc = p → J (step prog s k v) := by
  intro p hmem hp
  simp only [specials, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact J.s5 h k v hp
  · exact J.s7 h k v hp
  · exact J.s8 h k v hp
  · exact J.s9 h k v hp
  · exact J.s14 h k v hp
  · exact J.s15 h k v hp
  · exact J.s16 h k v hp
  · exact J.s18 h k v hp
  · exact J.s20 h k v hp
  · exact J.s21 h k v hp
  · exact J.s25 h k v hp
  · exact J.s26 h k v hp
  · exact J.s27 h k v hp
  · exact J.s28 h k v hp
  · exact J.s33 h k v hp
  · exact J.s34 h k v hp
  · exact J.s38 h k v hp
  · exact J.s39 h k v hp
  · exact J.s40 h k v hp
  · exact J.s41 h k v hp
  · exact J.s46 h k v hp
  · exact J.s47 h k v hp
  · exact J.s51 h k v hp
  · exact J.s52 h k v hp
  · exact J.s117 h k v hp
  · exact J.s118 h k v hp
  · exact J.s206 h k v hp
  · exact J.s207 h k v hp
  · exact J.s208 h k v hp
  · exact J.s209 h k v hp
  · exact J.s219 h k v hp
  · exact J.s220 h k v hp
  · exact J.s221 hI h k v hp
  · exact J.s225 h k v hp
  · exact J.s226 h k v hp
  · exact J.s227 h k v hp
  · exact J.s228 h k v hp
  · exact J.s229 hI h k v hp
  · exact J.s230 h k v hp
  · exact J.s231 h k v hp
  · exact J.s232 hI h k v hp
  · exact J.s234 h k v hp
  · exact J.s235 h k v hp
  · exact J.s248 h k v hp
  · exact J.s249 hI h k v hp
  · exact J.s250 h k v hp
  · exact J.s251 h k v hp
  · exact J.s252 hI h k v hp
  · exact J.s253 h k v hp
  · exact J.s254 h k v hp
  · exact J.s255 h k v hp
  · exact J.s257 h k v hp
  · exact J.s258 h k v hp
  · exact J.s263 h k v hp
  · exact J.s264 h k v hp
  · exact J.s265 h k v hp
  · exact J.s266 h k v hp
  · exact J.s276 h k v hp
  · exact J.s280 h k v hp
  · exact J.s281 hI h k v hp
  · exact J.s282 h k v hp
  · exact J.s283 h k v hp
  · exact J.s284 h k v hp
  · exact J.s285 h k v hp
  · exact J.s286 hI h k v hp
  · exact J.s287 h k v hp
  · exact J.s288 h k v hp
  · exact J.s289 hI h k v hp
  · exact J.s291 h k v hp
  · exact J.s292 h k v hp
  · exact J.s305 h k v hp
  · exact J.s306 hI h k v hp
  · exact J.s307 h k v hp
  · exact J.s308 h k v hp
  · exact J.s309 hI h k v hp
  · exact J.s310 h k v hp
  · exact J.s311 h k v hp
  · exact J.s312 h k v hp
  · exact J.s314 h k v hp
  · exact J.s315 h k v hp
  · exact J.s320 h k v hp
  · exact J.s321 h k v hp
  · exact J.s343 h k v hp
  · exact J.s344 h k v hp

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
(an end, a pin, a closer's place in its section, the right to free it
or the making of it), `p` has not been freed. -/
theorem stake_live {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) (p : Nat)
    (hs : (view (s.cpu c)).stake p) : s.g "plive" p = 1 :=
  (J_reach h).live c p hs

/-- **The counts are the ends.** Of a live pipe nobody is still
making, `readers` is the number of CPUs that have its read end plus the
one in the box, `writers` the same of its write end, and `pins` the
number of closers between their two sections. -/
theorem counts_exact {s : Sys n} (h : Reach prog (init n) s) (p : Nat) (hp : p ≠ 0)
    (hl : s.g "plive" p = 1) (hm : ∀ c, (view (s.cpu c)).mkr ≠ p) :
    s.g "readers" p = cpuSum s.cpu (fun c => if (view c).r = p then 1 else 0) +
        (if s.g "boxr" 0 = p then 1 else 0) ∧
    s.g "writers" p = cpuSum s.cpu (fun c => if (view c).w = p then 1 else 0) +
        (if s.g "boxw" 0 = p then 1 else 0) ∧
    s.g "pins" p = cpuSum s.cpu (fun c => if (view c).pn = p then 1 else 0) :=
  ⟨(J_reach h).cntR p hp hl hm, (J_reach h).cntW p hp hl hm, (J_reach h).cntP p hp hl hm⟩

/-- **The one who frees a pipe is alone with it.** At the store that
frees pipe `p` (pc 258 in the read end's close, 315 in the write end's)
no end of `p` is open, in a CPU's hands or in the box, no closer is
pinned between its sections, and no other CPU has anything of it. -/
theorem free_alone {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : (s.cpu c).pc = 258 ∨ (s.cpu c).pc = 315) :
    (s.cpu c).l "p" ≠ 0 ∧ s.g "plive" ((s.cpu c).l "p") = 1 ∧
    s.g "readers" ((s.cpu c).l "p") = 0 ∧ s.g "writers" ((s.cpu c).l "p") = 0 ∧
    s.g "pins" ((s.cpu c).l "p") = 0 ∧
    (∀ c', c' ≠ c → ¬ (view (s.cpu c')).stake ((s.cpu c).l "p")) ∧
    s.g "boxr" 0 ≠ (s.cpu c).l "p" ∧ s.g "boxw" 0 ≠ (s.cpu c).l "p" := by
  have hJ := J_reach h
  have hl := hJ.loc c
  have hpz : (s.cpu c).l "p" ≠ 0 := hl.pnz (by rcases hpc with e | e <;> rw [e] <;> decide)
  have hl1 : (s.cpu c).l "last" = 1 := hl.last1 (by rcases hpc with e | e <;> rw [e] <;> decide)
  have hfr : (view (s.cpu c)).fr = (s.cpu c).l "p" := by
    rcases hpc with e | e <;> simp [view, fRd, inR, e, Src.eval, hl1]
  obtain ⟨z1, z2, z3⟩ := hJ.frz c _ hpz hfr
  obtain ⟨a1, a2, a3⟩ := hJ.alone c _ hpz (Or.inl hfr)
  exact ⟨hpz, hJ.live c _ ⟨hpz, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfr))))⟩, z1, z2, z3,
    a1, a2, a3⟩

/-! ## No word of a freed pipe is touched -/

/-- The shared word an instruction reads or writes. -/
def refOf : Instr → Option Ref
  | .load _ r => some r
  | .store r _ => some r
  | .fetchAdd _ r _ => some r
  | .cas _ r _ _ => some r
  | .xchg _ r _ => some r
  | _ => none

/-- The words of a pipe: its ring, its indices, its counts, its two
wait sequences, its ghosts and its lock's owner word. (`plive` is the
allocator's word of it, not the pipe's.) -/
def pipeWord (w : String) : Bool :=
  ["ring", "head", "len", "readers", "writers", "pins", "rseq", "wseq", "rtot", "wtot", "hist",
   "owner"].contains w

/-- The expression that names the pipe in a reference to one of its
words: `ring[p * PIPE_SIZE + i]`, `hist[k * (NP + 1) + p]`, `w[p]`. -/
def pipeOf (r : Ref) : Option Expr :=
  match r.idx with
  | some (.add (.mul a b) i) =>
      if r.name = "ring" then some a else if r.name = "hist" then some i
      else some (.add (.mul a b) i)
  | some e => some e
  | none => none

/-- By the pc alone: this CPU has a stake in the pipe its `p` names. -/
def stkP (pc : Nat) : Bool :=
  (rdPc pc && rEd pc == .v "re") || (wrPc pc && wEd pc == .v "we") ||
  (pnzPc pc && (rEd pc == .v "p" || wEd pc == .v "p" || cLd pc == .v "p" || fRd pc == .v "p" ||
     (last0Pc pc && pNd pc == .vIf "last" 0 "p") ||
     (last1Pc pc && fRd pc == .vIf "last" 1 "p") ||
     (last01Pc pc && pNd pc == .vIf "last" 0 "p" && fRd pc == .vIf "last" 1 "p") ||
     (last01Pc pc && cLd pc == .vIf "last" 0 "p" && fRd pc == .vIf "last" 1 "p")))

/-- And in the pipe its `np` names: the one it is making. -/
def stkN (pc : Nat) : Bool :=
  npnzPc pc && (mKd pc == .v "np" || rEd pc == .v "np")

theorem last_cases {c : Cpu} (hl : LocOK c) (h : last01Pc c.pc = true) :
    c.l "last" = 0 ∨ c.l "last" = 1 := by
  have := hl.last01 h; omega

theorem stkP_stake {c : Cpu} (hl : LocOK c) (h : stkP c.pc = true) :
    (view c).stake (c.l "p") := by
  simp only [stkP, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc, and_assoc] at h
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
    rcases h with he | he | he | he | ⟨h0, he⟩ | ⟨h1, he⟩ | ⟨h01, he, he'⟩ | ⟨h01, he, he'⟩
    · exact Or.inl (show (rEd c.pc).eval c = _ by rw [he]; rfl)
    · exact Or.inr (Or.inl (show (wEd c.pc).eval c = _ by rw [he]; rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (show (cLd c.pc).eval c = _ by rw [he]; rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show (fRd c.pc).eval c = _ by rw [he]; rfl)))))
    · exact Or.inr (Or.inr (Or.inl (show (pNd c.pc).eval c = _ by
        rw [he]; simp [Src.eval, hl.last0 h0])))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show (fRd c.pc).eval c = _ by
        rw [he]; simp [Src.eval, hl.last1 h1])))))
    · rcases last_cases hl h01 with e | e
      · exact Or.inr (Or.inr (Or.inl (show (pNd c.pc).eval c = _ by
          rw [he]; simp [Src.eval, e])))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show (fRd c.pc).eval c = _ by
          rw [he']; simp [Src.eval, e])))))
    · rcases last_cases hl h01 with e | e
      · exact Or.inr (Or.inr (Or.inr (Or.inl (show (cLd c.pc).eval c = _ by
          rw [he]; simp [Src.eval, e]))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show (fRd c.pc).eval c = _ by
          rw [he']; simp [Src.eval, e])))))

theorem stkN_stake {c : Cpu} (hl : LocOK c) (h : stkN c.pc = true) :
    (view c).stake (c.l "np") := by
  simp only [stkN, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hnz, he | he⟩ := h
  · exact ⟨hl.npnz hnz, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (show (mKd c.pc).eval c = _ by rw [he]; rfl)))))⟩
  · exact ⟨hl.npnz hnz, Or.inl (show (rEd c.pc).eval c = _ by rw [he]; rfl)⟩

/-- Every access to a word of a pipe names the pipe by `p` (the lock's
by `l`, which is `p` there) or by `np`, at a pc where the CPU has a
stake in that pipe. -/
def touchOK (pc : Nat) (ins : Instr) : Bool :=
  match refOf ins with
  | none => true
  | some r => !pipeWord r.name ||
      (pipeOf r == some (.var "p") && stkP pc) ||
      (pipeOf r == some (.var "l") && (lpPc pc || heldPc pc) && stkP pc) ||
      (pipeOf r == some (.var "np") && stkN pc)

set_option maxRecDepth 100000 in
theorem touch_table : allPcs prog touchOK = true := by decide +kernel

/-- **No word of a pipe is touched once the pipe is freed.** Whenever a
CPU is at an instruction that reads or writes a word of a pipe (ring,
indices, counts, wait sequences, ghosts, the lock's owner word), the
pipe the reference names is one that is allocated and has not been
freed. -/
theorem touch_live {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) {ins : Instr} {r : Ref}
    (hins : prog[(s.cpu c).pc]? = some ins) (hr : refOf ins = some r)
    (hw : pipeWord r.name = true) :
    ∃ e, pipeOf r = some e ∧ e.eval (s.cpu c) ≠ 0 ∧ s.g "plive" (e.eval (s.cpu c)) = 1 := by
  have hJ := J_reach h
  have hI := inv_reach h
  have ht := allPcs_at touch_table hins
  simp only [touchOK, hr, hw, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at ht
  rcases ht with (⟨he, hs⟩ | ⟨⟨he, hlp⟩, hs⟩) | ⟨he, hs⟩
  · have hst := stkP_stake (hJ.loc c) hs
    exact ⟨_, he, hst.1, hJ.live c _ hst⟩
  · have hst := stkP_stake (hJ.loc c) hs
    have hl : (s.cpu c).l "l" = (s.cpu c).l "p" := (hI.cpu c).lp hlp
    refine ⟨_, he, ?_, ?_⟩
    · show (s.cpu c).l "l" ≠ 0
      rw [hl]; exact hst.1
    · show s.g "plive" ((s.cpu c).l "l") = 1
      rw [hl]; exact hJ.live c _ hst
  · have hst := stkN_stake (hJ.loc c) hs
    exact ⟨_, he, hst.1, hJ.live c _ hst⟩

/-- info: 'Files.Pipe.touch_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms touch_live
/-- info: 'Files.Pipe.free_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms free_alone

end Files.Pipe
