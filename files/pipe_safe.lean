-- Copyright 2026 Pebblebed Management Company, LLC.
import files.pipe_life_step
import concurrency.adaptive_outlive

/-!
# files/pipe_safe.lean

The pipe's program (files/pipe.lean): the second layer of its
invariant, of every reachable state, and what it says of a run.

`J_step`: one step keeps files/pipe_life.lean's `J`, given
files/pipe_lock.lean's `Inv` (262 instructions by `J.quiet`'s table,
the 52 of `specials` by a lemma each in files/pipe_life_step.lean).
`J_reach`: `J` of every state reachable from `init`. Whence:

* `stake_live`: whatever a CPU has of a pipe, the pipe is not freed;
* `counts_exact`: a live pipe's `readers` and `writers` are the ends
  in CPUs' hands plus the box's, and its `closed` with the references
  to it (an end, or a closer's place from its count's store to its
  count of `closed`) makes two;
* `free_alone`: at the store that frees a pipe both ends are gone
  (`closed` is 2), no end of it is open, and no other CPU has
  anything of it: no end, and no closer's place, so nobody is in the
  pipe's lock or about to wake its sleepers;
* `lock_outlives`: concurrency/adaptive_outlive.lean's hypothesis,
  of this program. A CPU inside a call of the pipe's lock (an
  instruction of an acquire, a release's exchange, or the pc after
  it, where the real release's other instructions stand) is at the
  lock of a pipe that is allocated and not freed;
* `touch_live`: an instruction that reads or writes a word of a pipe
  names a pipe that is allocated and not freed. `touch_table` is the
  check, over the program's text, that every such reference names its
  pipe by `p` (the lock's owner word by `l`, which is `p` there) or by
  `np` at a pc where the CPU's stake can be read off the pc.

These are theorems of the program over the lock's specification
(`absAcquire`, `absRelease`), under sequential consistency.
`lock_outlives` is what lets the specification stand for the real
bodies' memory as well as their values: before p4 it was false of
this program at the pc after the close's last release (PLAN.md, p4).
-/

set_option warningAsError true
namespace Files.Pipe
open Model Model.Wait Concurrency.Adaptive Concurrency.Adaptive.Spec
variable {n : Nat} {s : Sys n}

/-! ## The step -/

/-- The instructions with a lemma of their own. -/
def specials : List Nat :=
  [5, 7, 8, 9, 14, 15, 16, 18, 20, 21, 25, 26, 27, 28, 33, 34, 38, 39, 40, 41, 46, 47, 51, 52, 117, 118, 206, 207, 208, 209, 219, 220, 221, 226, 230, 231, 232, 237, 238, 239, 240, 250, 254, 255, 257, 261, 262, 263, 268, 269, 291, 292]

set_option maxRecDepth 100000 in
theorem specials_table :
    allPcs prog (fun pc _ => !special2 pc || specials.contains pc) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
theorem J.special (hI : Inv s) (h : J s) (k : Fin n) (v : Nat) :
    ∀ p ∈ specials, (s.cpu k).pc = p → J (step prog s k v) := by
  intro p hmem hp
  simp only [specials, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact J.s226 h k v hp
  · exact J.s230 h k v hp
  · exact J.s231 h k v hp
  · exact J.s232 h k v hp
  · exact J.s237 h k v hp
  · exact J.s238 h k v hp
  · exact J.s239 h k v hp
  · exact J.s240 h k v hp
  · exact J.s250 h k v hp
  · exact J.s254 h k v hp
  · exact J.s255 hI h k v hp
  · exact J.s257 h k v hp
  · exact J.s261 h k v hp
  · exact J.s262 h k v hp
  · exact J.s263 h k v hp
  · exact J.s268 h k v hp
  · exact J.s269 h k v hp
  · exact J.s291 h k v hp
  · exact J.s292 h k v hp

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
frees pipe `p` (pc 232 in the read end's close, 263 in the write end's)
both ends of `p` are gone, so no end of it is open, in a CPU's hands
or in the box; and no other CPU has anything of it: in particular no
closer is between its section and its own count of `closed`, where
its release of the pipe's lock and its wake of the other side are. -/
theorem free_alone {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : (s.cpu c).pc = 232 ∨ (s.cpu c).pc = 263) :
    (s.cpu c).l "p" ≠ 0 ∧ s.g "plive" ((s.cpu c).l "p") = 1 ∧
    s.g "closed" ((s.cpu c).l "p") = 2 ∧
    s.g "readers" ((s.cpu c).l "p") = 0 ∧ s.g "writers" ((s.cpu c).l "p") = 0 ∧
    (∀ c', c' ≠ c → ¬ (view (s.cpu c')).stake ((s.cpu c).l "p")) ∧
    s.g "boxr" 0 ≠ (s.cpu c).l "p" ∧ s.g "boxw" 0 ≠ (s.cpu c).l "p" := by
  have hJ := J_reach h
  have hpz : (s.cpu c).l "p" ≠ 0 :=
    (hJ.loc c).pnz (by rcases hpc with e | e <;> rw [e] <;> decide)
  have hfr : (view (s.cpu c)).fr = (s.cpu c).l "p" := by
    rcases hpc with e | e <;> simp [view, fRd, e, Src.eval]
  have hmk0 : (view (s.cpu c)).mkr = 0 := by
    rcases hpc with e | e <;> simp [view, mKd, inR, e, Src.eval]
  exact ⟨hpz, hJ.freer c _ hpz hfr hmk0⟩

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
  ["ring", "head", "len", "readers", "writers", "closed", "rseq", "wseq", "rtot", "wtot", "hist",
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

/-! ## The pipe's lock outlives every call of it -/

/-- Where the program calls the pipe's lock: the first instruction of
each inlined `absAcquire` (after the client's `l := p`), and each
`absRelease`. -/
def pipeSites : Sites :=
  ⟨[57, 130, 211, 242, 271, 294], [82, 89, 94, 99, 140, 157, 165, 199, 225, 256, 281, 304]⟩

set_option maxRecDepth 100000 in
theorem pipeSites_ok : pipeSites.ok prog = true := by decide +kernel

/-- At every pc inside a call of the lock, `l` is `p` by the lock
layer's facts and the CPU's stake in `p` can be read off the pc. -/
def callOK (pc : Nat) : Bool :=
  !pipeSites.inCall pc || ((lpPc pc || heldPc pc || tailPc pc) && stkP pc)

set_option maxRecDepth 100000 in
theorem call_table : (List.range 320).all callOK = true := by decide +kernel

theorem call_stake {pc : Nat} (h : pipeSites.inCall pc = true) :
    (lpPc pc = true ∨ heldPc pc = true ∨ tailPc pc = true) ∧ stkP pc = true := by
  have hb : pc < 320 := by
    simp only [Sites.inCall, pipeSites, acqLen_eq, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    omega
  have := List.all_eq_true.1 call_table pc (List.mem_range.2 hb)
  simpa [callOK, h, or_assoc] using this

/-- **The pipe's lock outlives every call of it**
(concurrency/adaptive_outlive.lean's `LockOutlives`, of this
program): a CPU at an instruction of an acquire of a pipe's lock, at
a release's exchange, or at the pc after that exchange, where every
instruction of the real release after its exchange stands, is at the
lock of a pipe that is allocated and has not been freed. At the pc
after a close's release what the CPU has of the pipe is its closer's
reference, which it gives up, after its wake, by its own count of
`closed`; the pipe is freed by the count that makes two. -/
theorem lock_outlives {s : Sys n} (h : Reach prog (init n) s) :
    LockOutlives pipeSites (fun g l => l ≠ 0 ∧ g "plive" l = 1) s := by
  intro c hc
  have hJ := J_reach h
  have hI := inv_reach h
  obtain ⟨hpcs, hs⟩ := call_stake hc
  have hst := stkP_stake (hJ.loc c) hs
  have hl : (s.cpu c).l "l" = (s.cpu c).l "p" := by
    rcases hpcs with h1 | h1 | h1
    · exact (hI.cpu c).lp (Or.inl h1)
    · exact (hI.cpu c).lp (Or.inr h1)
    · exact (hI.cpu c).tl h1
  show (s.cpu c).l "l" ≠ 0 ∧ s.g "plive" ((s.cpu c).l "l") = 1
  rw [hl]; exact ⟨hst.1, hJ.live c _ hst⟩

/-- info: 'Files.Pipe.lock_outlives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lock_outlives

/-- info: 'Files.Pipe.touch_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms touch_live
/-- info: 'Files.Pipe.free_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms free_alone

end Files.Pipe
