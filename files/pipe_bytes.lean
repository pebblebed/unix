-- Copyright 2026 Pebblebed Management Company, LLC.
import files.pipe_ring_step

/-!
# files/pipe_bytes.lean

The pipe's program (files/pipe.lean): the third layer of its invariant
of every reachable state, and what it says of the bytes.

`RI_step`: one step keeps files/pipe_ring.lean's `RI`, given the two
layers under it. `RI_reach`: `RI` of every state reachable from
`init`. `hist[k * 3 + p]` is the proof's record of the `k`th byte ever
written to pipe `p`, `wtot` and `rtot` its counts of bytes written and
read. Whence:

* `ring_clean`: outside the three windows a pipe's head and len are in
  range, `wtot = rtot + len`, and the ring holds, in order from head,
  the history's bytes from `rtot`;
* `write_bytes`: a writer about to leave its section has put the `k`
  bytes of its buffer from `done` into the history from where `wtot`
  stood, and `wtot` is `k` more;
* `read_bytes`: a reader about to leave its section has in its buffer
  the `got` bytes of the history from where `rtot` stood, and `rtot`
  is `got` more;
* `hist_stable`: no step changes an entry of the history below `wtot`,
  and `wtot` does not go down. So the bytes read are the bytes
  written, in order, each once;
* `write_atomic`: a write of at most PIPE_BUF bytes goes in in one
  section, whole.

These are theorems of the program over the lock's specification
(`absAcquire`, `absRelease`), under sequential consistency.
files/pipe.c is still the trusted C; PLAN.md says what is owed.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace Files.Pipe
open Model Model.Wait Concurrency.Adaptive Concurrency.Adaptive.Spec
variable {n : Nat} {s : Sys n}

/-! ## The step -/

set_option maxRecDepth 4000 in
/-- **One step keeps the ring's invariant.** -/
theorem RI_step (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) :
    RI (step prog s k v) := by
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · simp only [step, hins]; exact h
  have hq := allPcs_at quiet3_table hins
  simp only [Bool.or_eq_true, (hI.cpu k).alive, (hJ.loc k).alive2, Bool.false_eq_true,
    or_false] at hq
  rcases hq with hq | hq
  · simp only [special3, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
    · exact RI.s6 hI hJ h k v e
    · exact RI.s10 hI hJ h k v e
    · exact RI.s11 hI hJ h k v e
    · exact RI.s12 hI hJ h k v e
    · exact RI.s13 hI hJ h k v e
    · exact RI.s18 hI hJ h k v e
    · exact RI.s20 hI hJ h k v e
    · exact RI.s21 hI hJ h k v e
    · exact RI.s26 hI hJ h k v e
    · exact RI.s28 hI hJ h k v e
    · exact RI.s34 hI hJ h k v e
    · exact RI.s39 hI hJ h k v e
    · exact RI.s41 hI hJ h k v e
    · exact RI.s47 hI hJ h k v e
    · exact RI.s52 hI hJ h k v e
    · exact RI.s53 hI hJ h k v e
    · exact RI.s65 hI hJ h k v e
    · exact RI.s67 hI hJ h k v e
    · exact RI.s68 hI hJ h k v e
    · exact RI.s69 hI hJ h k v e
    · exact RI.s70 hI hJ h k v e
    · exact RI.s71 hI hJ h k v e
    · exact RI.s72 hI hJ h k v e
    · exact RI.s73 hI hJ h k v e
    · exact RI.s74 hI hJ h k v e
    · exact RI.s75 hI hJ h k v e
    · exact RI.s76 hI hJ h k v e
    · exact RI.s77 hI hJ h k v e
    · exact RI.s79 hI hJ h k v e
    · exact RI.s80 hI hJ h k v e
    · exact RI.s81 hI hJ h k v e
    · exact RI.s118 hI hJ h k v e
    · exact RI.s119 hI hJ h k v e
    · exact RI.s122 hI hJ h k v e
    · exact RI.s124 hI hJ h k v e
    · exact RI.s127 hI hJ h k v e
    · exact RI.s128 hI hJ h k v e
    · exact RI.s149 hI hJ h k v e
    · exact RI.s150 hI hJ h k v e
    · exact RI.s151 hI hJ h k v e
    · exact RI.s152 hI hJ h k v e
    · exact RI.s153 hI hJ h k v e
    · exact RI.s154 hI hJ h k v e
    · exact RI.s155 hI hJ h k v e
    · exact RI.s183 hI hJ h k v e
    · exact RI.s184 hI hJ h k v e
    · exact RI.s185 hI hJ h k v e
    · exact RI.s186 hI hJ h k v e
    · exact RI.s187 hI hJ h k v e
    · exact RI.s188 hI hJ h k v e
    · exact RI.s189 hI hJ h k v e
    · exact RI.s190 hI hJ h k v e
    · exact RI.s191 hI hJ h k v e
    · exact RI.s192 hI hJ h k v e
    · exact RI.s193 hI hJ h k v e
    · exact RI.s194 hI hJ h k v e
    · exact RI.s196 hI hJ h k v e
    · exact RI.s197 hI hJ h k v e
    · exact RI.s198 hI hJ h k v e
    · exact RI.s207 hI hJ h k v e
    · exact RI.s208 hI hJ h k v e
    · exact RI.s238 hI hJ h k v e
    · exact RI.s239 hI hJ h k v e
    · exact RI.s269 hI hJ h k v e
    · exact RI.s292 hI hJ h k v e
  · exact h.quiet k v hins hq

theorem all_reach {s : Sys n} (h : Reach prog (init n) s) : Inv s ∧ J s ∧ RI s :=
  Reach.inv (P := fun s => Inv s ∧ J s ∧ RI s) ⟨inv_init, J_init, RI_init⟩
    (fun s k v hs => ⟨inv_step s k v hs.1, J_step hs.1 hs.2.1 k v,
      RI_step hs.1 hs.2.1 hs.2.2 k v⟩) h

theorem RI_reach {s : Sys n} (h : Reach prog (init n) s) : RI s := (all_reach h).2.2

/-! ## What it says of the bytes -/

/-- **The ring is its history.** A pipe no CPU is in a window on has
head and len in range, as many bytes written as read and held, and in
its ring, in order from head, the bytes of its history from `rtot`. -/
theorem ring_clean {s : Sys n} (h : Reach prog (init n) s) (p : Nat) (hp : p ≠ 0) (hp2 : p ≤ 2)
    (hnd : ∀ c, ¬ dirtyOn (s.cpu c) p) :
    s.g "head" p < 4096 ∧ s.g "len" p ≤ 4096 ∧ s.g "wtot" p = s.g "rtot" p + s.g "len" p ∧
    ∀ j, j < s.g "len" p →
      s.g "ring" (p * 4096 + (s.g "head" p + j) % 4096) = s.g "hist" ((s.g "rtot" p + j) * 3 + p) :=
  (RI_reach h).clean p hp hp2 hnd

/-- **What a write wrote.** A writer at the end of its section (pc
198, its count of bytes written stored and its lock still held) has
put `k` bytes of its buffer, from `done`, into the history of its pipe
from `gt`, where the count stood; the count is `gt + k`. -/
theorem write_bytes {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : (s.cpu c).pc = 198) :
    s.g "wtot" ((s.cpu c).l "p") = (s.cpu c).l "gt" + (s.cpu c).l "k" ∧
    ∀ j, j < (s.cpu c).l "k" →
      s.g "hist" (((s.cpu c).l "gt" + j) * 3 + (s.cpu c).l "p") =
        s.g "wbuf" ((s.cpu c).id * 8192 + ((s.cpu c).l "done" + j)) := by
  have hs := (RI_reach h).sec c
  have hi := hs.w18 (by rw [hpc]; decide)
  refine ⟨hs.w24 (by rw [hpc]; decide), fun j hj => ?_⟩
  exact (hs.w19 (by rw [hpc]; decide) j (by omega)).2

/-- **What a read read.** A reader at the end of its section (pc 82,
its count of bytes read stored and its lock still held) has in its
buffer the `got` bytes of its pipe's history from `gt`, where the
count stood; the count is `gt + got`. -/
theorem read_bytes {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : (s.cpu c).pc = 82) :
    s.g "rtot" ((s.cpu c).l "p") = (s.cpu c).l "gt" + (s.cpu c).l "got" ∧
    (s.cpu c).l "got" ≤ (s.cpu c).l "n" ∧
    ∀ j, j < (s.cpu c).l "got" →
      s.g "rbuf" ((s.cpu c).id * 8192 + j) =
        s.g "hist" (((s.cpu c).l "gt" + j) * 3 + (s.cpu c).l "p") := by
  have hs := (RI_reach h).sec c
  have hi := hs.r9 (by rw [hpc]; decide)
  refine ⟨hs.r15 (by rw [hpc]; decide), (hs.r4 (by rw [hpc]; decide)).2, fun j hj => ?_⟩
  exact hs.r10 (by rw [hpc]; decide) j (by omega)

/-- **A write of at most PIPE_BUF bytes is one section's.** At the end
of the section that copies, nothing of the call had gone in before and
all of it went in now. -/
theorem write_atomic {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : (s.cpu c).pc = 198) (hn : (s.cpu c).l "n" ≤ 4096) :
    (s.cpu c).l "done" = 0 ∧ (s.cpu c).l "k" = (s.cpu c).l "n" := by
  have hs := (RI_reach h).sec c
  have h2 := hs.w2 (by rw [hpc]; decide) hn
  have h3 := hs.w3 (by rw [hpc]; decide)
  have h13 := (hs.w13 (by rw [hpc]; decide)).2.2 hn
  exact ⟨by omega, h13⟩

/-- The history and the count of bytes written are stored at one
instruction each, and the program has no context switch. -/
def histOK (pc : Nat) (ins : Instr) : Bool :=
  (match ins with
    | .switch _ _ => false
    | .ctxinit _ _ => false
    | _ => true) &&
  (match ins.wref? with
    | some r => (r.name != "hist" || pc == 193) && (r.name != "wtot" || pc == 197)
    | none => true)

set_option maxRecDepth 100000 in
theorem hist_table : allPcs prog histOK = true := by decide +kernel

/-- **The history is written once.** No step changes an entry of a
pipe's history below its count of bytes written, and the count does
not go down. -/
theorem hist_stable {s : Sys n} (h : Reach prog (init n) s) (k : Fin n) (v : Nat) (p x : Nat)
    (hp2 : p ≤ 2) (hx : x < s.g "wtot" p) :
    (step prog s k v).g "hist" (x * 3 + p) = s.g "hist" (x * 3 + p) ∧
    s.g "wtot" p ≤ (step prog s k v).g "wtot" p := by
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · simp [step, hins]
  have ht := allPcs_at hist_table hins
  simp only [histOK, Bool.and_eq_true] at ht
  obtain ⟨hsw, hwr⟩ := ht
  have hnc : (∀ a b, ins ≠ Instr.switch a b) ∧ (∀ t q, ins ≠ Instr.ctxinit t q) := by
    constructor
    · rintro a b rfl; simp at hsw
    · rintro t q rfl; simp at hsw
  have hs := (RI_reach h).sec k
  by_cases h193 : (s.cpu k).pc = 193
  · have hi := i193
    rw [← h193] at hi
    rw [Model.step_exec prog s k v hi (by intro a b e; cases e) (by intro a b e; cases e)]
    have hgt := hs.w15 (by rw [h193]; decide)
    have hb := hs.b_p
    constructor
    · simp only [execInstr, Store.set_def, Expr.eval, Ref.eval_at]
      split
      · rename_i heq
        exfalso
        have e1 := heq.2
        by_cases hpp : p = (s.cpu k).l "p"
        · rw [hpp] at hx e1; omega
        · omega
      · rfl
    · simp [execInstr, Store.set_def, Expr.eval]
  · by_cases h197 : (s.cpu k).pc = 197
    · have hi := i197
      rw [← h197] at hi
      rw [Model.step_exec prog s k v hi (by intro a b e; cases e) (by intro a b e; cases e)]
      have hgt := hs.w15 (by rw [h197]; decide)
      constructor
      · simp [execInstr, Store.set_def, Expr.eval]
      · simp only [execInstr, Store.set_def, Expr.eval, Ref.eval_at]
        split
        · rename_i heq; rw [heq.2]; omega
        · exact Nat.le_refl _
    · rw [Model.step_exec prog s k v hins hnc.1 hnc.2]
      have hfr : ∀ w i, (w = "hist" ∨ w = "wtot") →
          (execInstr s.g (s.cpu k) v ins).1 w i = s.g w i := by
        intro w i hw
        refine exec_g_frame ins _ _ v (fun r hr e => ?_)
        rw [hr] at hwr
        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hwr
        rcases hw with hw | hw
        · rcases hwr.1 with e1 | e1
          · exact e1 (by rw [← e.1, hw])
          · exact h193 e1
        · rcases hwr.2 with e1 | e1
          · exact e1 (by rw [← e.1, hw])
          · exact h197 e1
      exact ⟨hfr _ _ (Or.inl rfl), Nat.le_of_eq (hfr _ _ (Or.inr rfl)).symm⟩

/-- info: 'Files.Pipe.RI_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RI_reach
/-- info: 'Files.Pipe.hist_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hist_stable

end Files.Pipe
