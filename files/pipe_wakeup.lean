-- Copyright 2026 Pebblebed Management Company, LLC.
import files.pipe_wake_step

/-!
# files/pipe_wakeup.lean

The pipe's program (files/pipe.lean): the fourth layer of its
invariant of every reachable state, and what it says of a run.

`WI_step`, `WI_reach`: files/pipe_wake.lean's `WI` of every state
reachable from `init`. Whence:

* `no_lost_wakeup_reader`, `no_lost_wakeup_writer`: a CPU in
  `sleepq_wait`'s loop whose sequence word is still what it read, and
  whose condition is true (bytes to read or no write end open; room
  for what it needs or no read end open), has a wake on its way: some
  CPU has stored what made the condition true and is on the path to
  its count of the sequence word (`oweR`, `oweW`);
* `oweR_paid`, `oweW_paid`: the debt is paid: a CPU that owes a wake
  still owes it after its own next step, or that step counted the
  sequence word up. A closer is such a CPU from its count's store,
  through its release of the pipe's lock, to its wake, and it has
  its reference to the pipe all that way (files/pipe_safe.lean);
* `eof_exact`: a read returns 0 under a lock hold in which the pipe is
  empty and no write end is open, in any CPU's hands or in the box;
  `read_waits_right`: it waits, or says EAGAIN, in a hold in which the
  pipe is empty and a write end is open;
* `epipe_exact`: a write gives up (SIGPIPE and EPIPE, or the count so
  far) under a hold in which no read end is open; `write_goes_on`: it
  goes on in a hold in which one is;
* `poll_read`, `poll_write`: what a poll reports is what the words
  said under its hold: POLLIN if there are bytes, POLLHUP if no write
  end is open; POLLOUT if the ring is not full, POLLERR if no read end
  is open.

These are theorems of the program over the lock's specification
(`absAcquire`, `absRelease`) and of the wait as a loop on a sequence
word, under sequential consistency. files/pipe.c is still the trusted
C; PLAN.md says what is owed.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace Files.Pipe
open Model Model.Wait Concurrency.Adaptive Concurrency.Adaptive.Spec
variable {n : Nat} {s : Sys n}

/-! ## The step -/

set_option maxRecDepth 4000 in
/-- **One step keeps the wake's invariant.** -/
theorem WI_step (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat) :
    WI (step prog s k v) := by
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · simp only [step, hins]; exact h
  have hq := allPcs_at quiet4_table hins
  simp only [Bool.or_eq_true, (hI.cpu k).alive, (hJ.loc k).alive2, Bool.false_eq_true,
    or_false] at hq
  rcases hq with hq | hq
  · simp only [special4, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
    · exact WI.s11 hI hJ hR h k v e
    · exact WI.s14 hI hJ hR h k v e
    · exact WI.s15 hI hJ hR h k v e
    · exact WI.s66 hI hJ hR h k v e
    · exact WI.s80 hI hJ hR h k v e
    · exact WI.s83 hI hJ hR h k v e
    · exact WI.s87 hI hJ hR h k v e
    · exact WI.s88 hI hJ hR h k v e
    · exact WI.s98 hI hJ hR h k v e
    · exact WI.s138 hI hJ hR h k v e
    · exact WI.s139 hI hJ hR h k v e
    · exact WI.s155 hI hJ hR h k v e
    · exact WI.s164 hI hJ hR h k v e
    · exact WI.s196 hI hJ hR h k v e
    · exact WI.s200 hI hJ hR h k v e
    · exact WI.s221 hI hJ hR h k v e
    · exact WI.s226 hI hJ hR h k v e
    · exact WI.s227 hI hJ hR h k v e
    · exact WI.s255 hI hJ hR h k v e
    · exact WI.s257 hI hJ hR h k v e
    · exact WI.s260 hI hJ hR h k v e
    · exact WI.s279 hI hJ hR h k v e
    · exact WI.s280 hI hJ hR h k v e
    · exact WI.s282 hI hJ hR h k v e
    · exact WI.s283 hI hJ hR h k v e
    · exact WI.s284 hI hJ hR h k v e
    · exact WI.s285 hI hJ hR h k v e
    · exact WI.s286 hI hJ hR h k v e
    · exact WI.s287 hI hJ hR h k v e
    · exact WI.s288 hI hJ hR h k v e
    · exact WI.s302 hI hJ hR h k v e
    · exact WI.s303 hI hJ hR h k v e
    · exact WI.s305 hI hJ hR h k v e
    · exact WI.s306 hI hJ hR h k v e
    · exact WI.s307 hI hJ hR h k v e
    · exact WI.s308 hI hJ hR h k v e
    · exact WI.s309 hI hJ hR h k v e
    · exact WI.s310 hI hJ hR h k v e
    · exact WI.s311 hI hJ hR h k v e
  · exact h.quiet k v hins hq

theorem all4_reach {s : Sys n} (h : Reach prog (init n) s) : Inv s ∧ J s ∧ RI s ∧ WI s :=
  Reach.inv (P := fun s => Inv s ∧ J s ∧ RI s ∧ WI s) ⟨inv_init, J_init, RI_init, WI_init⟩
    (fun s k v hs => ⟨inv_step s k v hs.1, J_step hs.1 hs.2.1 k v,
      RI_step hs.1 hs.2.1 hs.2.2.1 k v, WI_step hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 k v⟩) h

theorem WI_reach {s : Sys n} (h : Reach prog (init n) s) : WI s := (all4_reach h).2.2.2

/-! ## No lost wakeup -/

/-- **A sleeping reader with something to do is owed a wake.** A CPU
in the wait's loop on its pipe's read channel, the sequence word still
what it read under the lock, with bytes in the pipe or no write end
open: some CPU owes the channel a wake. -/
theorem no_lost_wakeup_reader {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : inR [(99, 108)] (s.cpu c).pc = true)
    (hsq : s.g "rseq" ((s.cpu c).l "p") = (s.cpu c).l "sq")
    (hdue : s.g "len" ((s.cpu c).l "p") ≠ 0 ∨ s.g "writers" ((s.cpu c).l "p") = 0) :
    ∃ x, oweR (s.cpu x) ((s.cpu c).l "p") := by
  rcases (WI_reach h).slr c hpc hsq with ⟨h1, h2⟩ | hx
  · rcases hdue with hd | hd
    · exact absurd h1 hd
    · exact absurd hd h2
  · exact hx

/-- **A sleeping writer with something to do is owed a wake.** -/
theorem no_lost_wakeup_writer {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : inR [(165, 174)] (s.cpu c).pc = true)
    (hsq : s.g "wseq" ((s.cpu c).l "p") = (s.cpu c).l "sq")
    (hdue : (s.cpu c).l "need" ≤ 4096 - s.g "len" ((s.cpu c).l "p") ∨
      s.g "readers" ((s.cpu c).l "p") = 0) :
    ∃ x, oweW (s.cpu x) ((s.cpu c).l "p") := by
  rcases (WI_reach h).slw c hpc hsq with ⟨h1, h2⟩ | hx
  · rcases hdue with hd | hd
    · omega
    · exact absurd hd h2
  · exact hx

/-! ## End of file and EPIPE -/

/-- A live pipe a CPU has a stake in by its pc is nobody's to make. -/
theorem no_maker {s : Sys n} (hJ : J s) (c : Fin n) (hst : stkP (s.cpu c).pc = true)
    (hm0 : (view (s.cpu c)).mkr = 0) : ∀ c', (view (s.cpu c')).mkr ≠ (s.cpu c).l "p" := by
  intro c' e
  have hs := stkP_stake (hJ.loc c) hst
  by_cases hcc : c' = c
  · rw [hcc, hm0] at e; exact hs.1 e.symm
  · exact (hJ.alone c' _ hs.1 (Or.inr e)).1 c (Ne.symm hcc) hs

/-- **End of file, exactly.** A read about to return 0 (pc 89, its
lock still held) has found the pipe empty and its count of write ends
zero; and no write end of the pipe is open, in a CPU's hands or in
the box. -/
theorem eof_exact {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : (s.cpu c).pc = 89) :
    s.g "len" ((s.cpu c).l "p") = 0 ∧ s.g "writers" ((s.cpu c).l "p") = 0 ∧
    (∀ c', (view (s.cpu c')).w ≠ (s.cpu c).l "p") ∧ s.g "boxw" 0 ≠ (s.cpu c).l "p" := by
  obtain ⟨hI, hJ, hR, hW⟩ := all4_reach h
  have hk := hW.cpu c
  have h1 := hk.e1 (by rw [hpc]; decide)
  have h2 := hk.e2 (by rw [hpc]; decide)
  have h3 := hk.e3 (by rw [hpc]; decide)
  have hw0 : s.g "writers" ((s.cpu c).l "p") = 0 := by omega
  have hst : stkP (s.cpu c).pc = true := by rw [hpc]; decide
  have hs := stkP_stake (hJ.loc c) hst
  have hm := no_maker hJ c hst (by simp [view, mKd, inR, hpc, Src.eval])
  have hcw := hJ.cntW _ hs.1 (hJ.live c _ hs) hm
  rw [hw0] at hcw
  refine ⟨h1, hw0, fun c' e => ?_, fun e => ?_⟩
  · have := cpuSum_ge s.cpu (fun x => if (view x).w = (s.cpu c).l "p" then 1 else 0) c'
    simp only [e, ite_true] at this
    omega
  · simp only [e, ite_true] at hcw
    omega

/-- **A read waits, or says EAGAIN, only when it should.** From its
test of the count of write ends to its release (pcs 93, 94, 98, 99,
the lock held) the pipe is empty and a write end is open. -/
theorem read_waits_right {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : inR [(93, 94), (98, 99)] (s.cpu c).pc = true) :
    s.g "len" ((s.cpu c).l "p") = 0 ∧ s.g "writers" ((s.cpu c).l "p") ≠ 0 := by
  have hk := (WI_reach h).cpu c
  have hb : (s.cpu c).pc = 93 ∨ (s.cpu c).pc = 94 ∨ (s.cpu c).pc = 98 ∨ (s.cpu c).pc = 99 := by
    simp only [inR, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hpc
    omega
  have h1 := hk.e1 (by rcases hb with e | e | e | e <;> rw [e] <;> decide)
  have h2 := hk.e2 (by rcases hb with e | e | e | e <;> rw [e] <;> decide)
  have h4 := hk.e4 hpc
  exact ⟨h1, by omega⟩

/-- **EPIPE, exactly.** A write about to give up (pc 140, its lock
still held; then SIGPIPE and EPIPE, or the count so far) has found its
count of read ends zero; and no read end of the pipe is open, in a
CPU's hands or in the box. -/
theorem epipe_exact {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : (s.cpu c).pc = 140) :
    s.g "readers" ((s.cpu c).l "p") = 0 ∧
    (∀ c', (view (s.cpu c')).r ≠ (s.cpu c).l "p") ∧ s.g "boxr" 0 ≠ (s.cpu c).l "p" := by
  obtain ⟨hI, hJ, hR, hW⟩ := all4_reach h
  have hk := hW.cpu c
  have h1 := hk.f1 (by rw [hpc]; decide)
  have h2 := hk.f2 (by rw [hpc]; decide)
  have hr0 : s.g "readers" ((s.cpu c).l "p") = 0 := by omega
  have hst : stkP (s.cpu c).pc = true := by rw [hpc]; decide
  have hs := stkP_stake (hJ.loc c) hst
  have hm := no_maker hJ c hst (by simp [view, mKd, inR, hpc, Src.eval])
  have hcr := hJ.cntR _ hs.1 (hJ.live c _ hs) hm
  rw [hr0] at hcr
  refine ⟨hr0, fun c' e => ?_, fun e => ?_⟩
  · have := cpuSum_ge s.cpu (fun x => if (view x).r = (s.cpu c).l "p" then 1 else 0) c'
    simp only [e, ite_true] at this
    omega
  · simp only [e, ite_true] at hcr
    omega

/-- **A write goes on only with a read end open.** In the section
after its test of the count (the lock held) the count is not zero. -/
theorem write_goes_on {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : inR [(149, 157), (164, 165), (183, 199)] (s.cpu c).pc = true) :
    s.g "readers" ((s.cpu c).l "p") ≠ 0 := by
  have hk := (WI_reach h).cpu c
  have h1 := hk.f1 (by
    simp only [inR, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hpc ⊢
    omega)
  have h3 := hk.f3 hpc
  omega

/-! ## The polls -/

/-- **What a read end's poll reports.** At its release (pc 281, the
lock held) its `ln` and `wr` are the pipe's len and count of write
ends; and at its end (pc 289) it reports POLLIN if `ln` is not zero
and POLLHUP if `wr` is zero: what a read in that hold would have
found. -/
theorem poll_read {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    ((s.cpu c).pc = 281 → (s.cpu c).l "ln" = s.g "len" ((s.cpu c).l "p") ∧
      (s.cpu c).l "wr" = s.g "writers" ((s.cpu c).l "p")) ∧
    ((s.cpu c).pc = 289 → (s.cpu c).l "ev" =
      (if (s.cpu c).l "ln" = 0 then 0 else 1) + (if (s.cpu c).l "wr" = 0 then 16 else 0)) := by
  have hk := (WI_reach h).cpu c
  exact ⟨fun e => ⟨hk.p1 (by rw [e]; decide), hk.p2 (by rw [e]; decide)⟩,
    fun e => hk.p9 (by rw [e]; decide)⟩

/-- **What a write end's poll reports.** At its release (pc 304) its
`ln` and `rd` are the pipe's len and count of read ends; at its end
(pc 312) it reports POLLOUT if the ring is not full and POLLERR if
`rd` is zero. -/
theorem poll_write {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    ((s.cpu c).pc = 304 → (s.cpu c).l "ln" = s.g "len" ((s.cpu c).l "p") ∧
      (s.cpu c).l "rd" = s.g "readers" ((s.cpu c).l "p")) ∧
    ((s.cpu c).pc = 312 → (s.cpu c).l "ev" =
      (if (s.cpu c).l "ln" < 4096 then 4 else 0) + (if (s.cpu c).l "rd" = 0 then 8 else 0)) := by
  have hk := (WI_reach h).cpu c
  exact ⟨fun e => ⟨hk.q1 (by rw [e]; decide), hk.q2 (by rw [e]; decide)⟩,
    fun e => hk.q9 (by rw [e]; decide)⟩

/-! ## The debt of a wake is paid

A CPU that owes a pipe's readers a wake (`oweR`) still owes it after
its own next step, or that step is the wake (the pipe's `rseq` one
more). The same of `oweW` and `wseq`. With `no_lost_wakeup_reader`
and `_writer`: a sleeper whose condition is true is owed a wake by a
CPU on a path, a step at a time, to the count that wakes it. A
closer's path runs through its release of the pipe's lock, and the
pipe is not freed under it: the closer has its reference until its
own count of `closed`, after the wake (files/pipe_safe.lean,
`lock_outlives`, `free_alone`). -/

set_option maxRecDepth 100000 in
theorem ii81 : prog[81]? = some (.store (Ref.at "rtot" (.var "p")) (.add (.var "gt") (.var "got"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii82 : prog[82]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii197 : prog[197]? = some (.store (Ref.at "wtot" (.var "p")) (.add (.var "gt") (.var "k"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii198 : prog[198]? = some (.assign "done" (.add (.var "done") (.var "k"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii199 : prog[199]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii222 : prog[222]? = some (.jmp 225) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii225 : prog[225]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii256 : prog[256]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl

set_option hygiene false in
/-- The step of a CPU in debt at a pc whose instruction is `pn`. -/
macro "paid " hp:ident pn:ident : tactic =>
  `(tactic| (
    have hinsN := $pn
    rw [← $hp] at hinsN
    rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]))

set_option hygiene false in
macro "paid_close " hp:ident : tactic =>
  `(tactic| simp [execInstr, upd_same, upd_apply, oweR, oweW, inR, $hp:ident, Expr.eval,
      Store.set_def, *])

/-- **A reader's wake owed is paid.** A CPU `k` that owes the readers
of `P` a wake: after its next step it still does, or `rseq P` is one
more. -/
theorem oweR_paid {s : Sys n} (h : Reach prog (init n) s) (k : Fin n) (P v : Nat)
    (ho : oweR (s.cpu k) P) :
    oweR ((step prog s k v).cpu k) P ∨ (step prog s k v).g "rseq" P = s.g "rseq" P + 1 := by
  obtain ⟨-, hJ, -, -⟩ := all4_reach h
  have hl := hJ.loc k
  obtain ⟨rfl, hr⟩ := ho
  have hb : (s.cpu k).pc = 197 ∨ (s.cpu k).pc = 198 ∨ (s.cpu k).pc = 199 ∨
      (s.cpu k).pc = 200 ∨ (s.cpu k).pc = 256 ∨ (s.cpu k).pc = 257 ∨ (s.cpu k).pc = 260 := by
    simp only [inR, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hr
    omega
  rcases hb with hp | hp | hp | hp | hp | hp | hp
  · paid hp ii197; paid_close hp
  · paid hp ii198; paid_close hp
  · paid hp ii199; paid_close hp
  · paid hp ii200; paid_close hp
  · paid hp ii256; paid_close hp
  · have hcnd : (s.cpu k).l "rdr" = 0 := hl.rdr0 (by rw [hp]; decide)
    paid hp ii257; wbr hcnd hp; paid_close hp
  · paid hp ii260; paid_close hp

/-- **A writer's wake owed is paid.** A CPU `k` that owes the writers
of `P` a wake: after its next step it still does, or `wseq P` is one
more. -/
theorem oweW_paid {s : Sys n} (h : Reach prog (init n) s) (k : Fin n) (P v : Nat)
    (ho : oweW (s.cpu k) P) :
    oweW ((step prog s k v).cpu k) P ∨ (step prog s k v).g "wseq" P = s.g "wseq" P + 1 := by
  obtain ⟨-, hJ, -, -⟩ := all4_reach h
  have hl := hJ.loc k
  obtain ⟨rfl, hr⟩ := ho
  have hb : (s.cpu k).pc = 81 ∨ (s.cpu k).pc = 82 ∨ (s.cpu k).pc = 83 ∨
      (s.cpu k).pc = 222 ∨ (s.cpu k).pc = 225 ∨ (s.cpu k).pc = 226 ∨ (s.cpu k).pc = 227 := by
    simp only [inR, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hr
    omega
  rcases hb with hp | hp | hp | hp | hp | hp | hp
  · paid hp ii81; paid_close hp
  · paid hp ii82; paid_close hp
  · paid hp ii83; paid_close hp
  · paid hp ii222; paid_close hp
  · paid hp ii225; paid_close hp
  · have hcnd : (s.cpu k).l "rdr" = 1 := hl.rdr1 (by rw [hp]; decide)
    paid hp ii226; wbr hcnd hp; paid_close hp
  · paid hp ii227; paid_close hp

/-- info: 'Files.Pipe.no_lost_wakeup_reader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_lost_wakeup_reader
/-- info: 'Files.Pipe.eof_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eof_exact
/-- info: 'Files.Pipe.oweR_paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms oweR_paid
/-- info: 'Files.Pipe.oweW_paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms oweW_paid

end Files.Pipe
