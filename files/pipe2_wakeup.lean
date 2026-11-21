-- Copyright 2026 Pebblebed Management Company, LLC.
import files.pipe2_wake_step

/-!
# files/pipe2_wakeup.lean

The pipe's second program (files/pipe2.lean): the fourth layer of its
invariant of every reachable state, and what it says of a run, as
files/pipe_wakeup.lean is the first program's (PLAN.md, p3, step 2b).

`WI_step`, `WI_reach`: files/pipe2_wake.lean's `WI` of every state
reachable from `init`. Whence:

* `no_lost_wakeup_reader`, `_writer`, `_fault`: a CPU in a wait's loop
  whose sequence word is still what it read, and that should not be
  asleep (a record to read or no write end open; room for what it needs
  and a slot or a merge, or no read end open; a slot or a merge, or no
  read end open), has a wake on its way: some CPU has stored what made
  it so and is on its path to its count of the word (`oweR`, `oweW`);
* `oweR_paid`, `oweW_paid`: the debt is paid: a CPU that owes a wake
  still owes it after its own next step, or that step counted the word
  up;
* `eof_exact`: a peek about to answer 0 at the call's first byte, and a
  socket's read about to answer 0, found no record and no write end
  open, in a CPU's hands or in the box; `read_waits_right`: a peek or a
  socket's read waits, or says EAGAIN, in a hold in which there is no
  record and a write end is open;
* `epipe_exact`: a write or a faulted write gives up (SIGPIPE and
  EPIPE, or the count so far) under a hold in which no read end is open;
* `poll_read`, `poll_write`: what a poll reports is what the words said
  under its hold: POLLIN with a record held, POLLHUP with no write end
  open; POLLOUT with room and a free slot, POLLERR with no read end
  open.

These are theorems of the program over the lock's specification
(`absAcquire`, `absRelease`) and of the wait as a loop on a sequence
word, under sequential consistency.
-/

set_option warningAsError true
namespace Files.Pipe2
open Model Model.Wait Concurrency.Adaptive Concurrency.Adaptive.Spec
variable {n : Nat} {s : Sys n}

/-! ## The step -/

set_option maxRecDepth 4000 in
/-- **One step keeps the wake's invariant.** -/
theorem WI_step (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) : WI (step prog s k v) := by
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · simp only [step, hins]; exact h
  have hq := allPcs_at quiet4_table hins
  simp only [Bool.or_eq_true, (hI.cpu k).alive, Bool.false_eq_true, or_false] at hq
  rcases hq with hq | hq
  · simp only [special4, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
    · exact WI.s11 hI hJ hD hR h k v e
    · exact WI.s12 hI hJ hD hR h k v e
    · exact WI.s13 hI hJ hD hR h k v e
    · exact WI.s16 hI hJ hD hR h k v e
    · exact WI.s17 hI hJ hD hR h k v e
    · exact WI.s95 hI hJ hD hR h k v e
    · exact WI.s122 hI hJ hD hR h k v e
    · exact WI.s123 hI hJ hD hR h k v e
    · exact WI.s135 hI hJ hD hR h k v e
    · exact WI.s191 hI hJ hD hR h k v e
    · exact WI.s195 hI hJ hD hR h k v e
    · exact WI.s196 hI hJ hD hR h k v e
    · exact WI.s197 hI hJ hD hR h k v e
    · exact WI.s201 hI hJ hD hR h k v e
    · exact WI.s252 hI hJ hD hR h k v e
    · exact WI.s253 hI hJ hD hR h k v e
    · exact WI.s260 hI hJ hD hR h k v e
    · exact WI.s261 hI hJ hD hR h k v e
    · exact WI.s262 hI hJ hD hR h k v e
    · exact WI.s263 hI hJ hD hR h k v e
    · exact WI.s264 hI hJ hD hR h k v e
    · exact WI.s265 hI hJ hD hR h k v e
    · exact WI.s266 hI hJ hD hR h k v e
    · exact WI.s267 hI hJ hD hR h k v e
    · exact WI.s270 hI hJ hD hR h k v e
    · exact WI.s276 hI hJ hD hR h k v e
    · exact WI.s280 hI hJ hD hR h k v e
    · exact WI.s281 hI hJ hD hR h k v e
    · exact WI.s284 hI hJ hD hR h k v e
    · exact WI.s294 hI hJ hD hR h k v e
    · exact WI.s338 hI hJ hD hR h k v e
    · exact WI.s339 hI hJ hD hR h k v e
    · exact WI.s350 hI hJ hD hR h k v e
    · exact WI.s351 hI hJ hD hR h k v e
    · exact WI.s356 hI hJ hD hR h k v e
    · exact WI.s357 hI hJ hD hR h k v e
    · exact WI.s358 hI hJ hD hR h k v e
    · exact WI.s359 hI hJ hD hR h k v e
    · exact WI.s360 hI hJ hD hR h k v e
    · exact WI.s361 hI hJ hD hR h k v e
    · exact WI.s362 hI hJ hD hR h k v e
    · exact WI.s363 hI hJ hD hR h k v e
    · exact WI.s366 hI hJ hD hR h k v e
    · exact WI.s376 hI hJ hD hR h k v e
    · exact WI.s424 hI hJ hD hR h k v e
    · exact WI.s429 hI hJ hD hR h k v e
    · exact WI.s434 hI hJ hD hR h k v e
    · exact WI.s435 hI hJ hD hR h k v e
    · exact WI.s439 hI hJ hD hR h k v e
    · exact WI.s452 hI hJ hD hR h k v e
    · exact WI.s462 hI hJ hD hR h k v e
    · exact WI.s464 hI hJ hD hR h k v e
    · exact WI.s467 hI hJ hD hR h k v e
    · exact WI.s470 hI hJ hD hR h k v e
    · exact WI.s471 hI hJ hD hR h k v e
    · exact WI.s473 hI hJ hD hR h k v e
    · exact WI.s484 hI hJ hD hR h k v e
    · exact WI.s494 hI hJ hD hR h k v e
    · exact WI.s496 hI hJ hD hR h k v e
    · exact WI.s499 hI hJ hD hR h k v e
    · exact WI.s502 hI hJ hD hR h k v e
    · exact WI.s503 hI hJ hD hR h k v e
    · exact WI.s505 hI hJ hD hR h k v e
    · exact WI.s524 hI hJ hD hR h k v e
    · exact WI.s525 hI hJ hD hR h k v e
    · exact WI.s528 hI hJ hD hR h k v e
    · exact WI.s529 hI hJ hD hR h k v e
    · exact WI.s530 hI hJ hD hR h k v e
    · exact WI.s531 hI hJ hD hR h k v e
    · exact WI.s532 hI hJ hD hR h k v e
    · exact WI.s533 hI hJ hD hR h k v e
    · exact WI.s534 hI hJ hD hR h k v e
    · exact WI.s549 hI hJ hD hR h k v e
    · exact WI.s550 hI hJ hD hR h k v e
    · exact WI.s551 hI hJ hD hR h k v e
    · exact WI.s554 hI hJ hD hR h k v e
    · exact WI.s555 hI hJ hD hR h k v e
    · exact WI.s556 hI hJ hD hR h k v e
    · exact WI.s557 hI hJ hD hR h k v e
    · exact WI.s558 hI hJ hD hR h k v e
    · exact WI.s559 hI hJ hD hR h k v e
    · exact WI.s560 hI hJ hD hR h k v e
    · exact WI.s581 hI hJ hD hR h k v e
    · exact WI.s583 hI hJ hD hR h k v e
    · exact WI.s588 hI hJ hD hR h k v e
    · exact WI.s589 hI hJ hD hR h k v e
    · exact WI.s600 hI hJ hD hR h k v e
    · exact WI.s601 hI hJ hD hR h k v e
    · exact WI.s604 hI hJ hD hR h k v e
    · exact WI.s605 hI hJ hD hR h k v e
    · exact WI.s606 hI hJ hD hR h k v e
    · exact WI.s607 hI hJ hD hR h k v e
    · exact WI.s609 hI hJ hD hR h k v e
    · exact WI.s610 hI hJ hD hR h k v e
    · exact WI.s611 hI hJ hD hR h k v e
    · exact WI.s614 hI hJ hD hR h k v e
    · exact WI.s620 hI hJ hD hR h k v e
    · exact WI.s621 hI hJ hD hR h k v e
    · exact WI.s633 hI hJ hD hR h k v e
  · exact h.quiet hI k v hins hq

theorem all4_reach {s : Sys n} (h : Reach prog (init n) s) :
    Inv s ∧ J s ∧ Ids s ∧ RI s ∧ WI s :=
  Reach.inv (P := fun s => Inv s ∧ J s ∧ Ids s ∧ RI s ∧ WI s)
    ⟨inv_init, J_init, ids_init, RI_init, WI_init⟩
    (fun s k v hs => ⟨inv_step s k v hs.1, J_step hs.1 hs.2.1 k v, ids_step hs.2.2.1 k v,
      RI_step hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 k v,
      WI_step hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 k v⟩) h

theorem WI_reach {s : Sys n} (h : Reach prog (init n) s) : WI s := (all4_reach h).2.2.2.2

/-! ## No lost wakeup -/

/-- **A sleeping reader with something to do is owed a wake.** A CPU
in a wait's loop on its pipe's read channel (the peek's, the socket
read's), the sequence word still what it read under the lock, with a
record in the pipe or no write end open: some CPU owes the channel a
wake. -/
theorem no_lost_wakeup_reader {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : slpR (s.cpu c).pc = true)
    (hsq : s.g "rseq" ((s.cpu c).l "p") = (s.cpu c).l "sq")
    (hdue : s.g "rcnt" ((s.cpu c).l "p") ≠ 0 ∨ s.g "writers" ((s.cpu c).l "p") = 0) :
    ∃ x, oweR (s.cpu x) ((s.cpu c).l "p") := by
  rcases (WI_reach h).slr c hpc hsq with ⟨h1, h2⟩ | hx
  · rcases hdue with hd | hd
    · exact absurd h1 hd
    · exact absurd hd h2
  · exact hx

/-- **A sleeping writer with something to do is owed a wake.** A CPU in
the write's wait, its word still what it read, whose write would go on
(room for what it needs, and a free slot or a merge into the newest
record) or that has no read end open: some CPU owes the channel a
wake. -/
theorem no_lost_wakeup_writer {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : slpW (s.cpu c).pc = true)
    (hsq : s.g "wseq" ((s.cpu c).l "p") = (s.cpu c).l "sq")
    (hdue : ¬ WB (Wc s.g (s.cpu c)) ((s.cpu c).l "need") ((s.cpu c).l "n")) :
    ∃ x, oweW (s.cpu x) ((s.cpu c).l "p") := by
  rcases (WI_reach h).slw c hpc hsq with hb | hx
  · exact absurd hb hdue
  · exact hx

/-- **A sleeping faulted write with something to do is owed a wake.** -/
theorem no_lost_wakeup_fault {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : slpF (s.cpu c).pc = true)
    (hsq : s.g "wseq" ((s.cpu c).l "p") = (s.cpu c).l "sq")
    (hdue : ¬ FB (Wc s.g (s.cpu c)) ((s.cpu c).l "n")) :
    ∃ x, oweW (s.cpu x) ((s.cpu c).l "p") := by
  rcases (WI_reach h).slf c hpc hsq with hb | hx
  · exact absurd hb hdue
  · exact hx

/-! ## The debt of a wake is paid -/

/-- The readers' debt, by the text: in debt, an instruction stays in
debt with its `p`, or is the wake; the branch at 502 by the close's
`rdr`. -/
def paidROK (pc : Nat) (ins : Instr) : Bool :=
  !inR [(282, 284), (436, 439), (500, 502), (505, 505)] pc || pc == 502 ||
  ins == .fetchAdd "_" (Ref.at "rseq" (.var "p")) (.lit 1) ||
  ((match ins with
    | .switch _ _ => false
    | .ctxinit _ _ => false
    | _ => true) &&
   (succs pc ins).all (fun q => inR [(282, 284), (436, 439), (500, 502), (505, 505)] q) &&
   ins.def? != some "p")

/-- The writers' debt: likewise, the debt's two ranges (with its
condition on the socket read's locals, which no instruction there
assigns), the branches at 470 and 611 and the step at 609 aside. -/
def paidWOK (pc : Nat) (ins : Instr) : Bool :=
  !inR [(191, 201), (465, 465), (468, 471), (584, 614)] pc || pc == 470 || pc == 609 ||
  pc == 611 || ins == .fetchAdd "_" (Ref.at "wseq" (.var "p")) (.lit 1) ||
  ((match ins with
    | .switch _ _ => false
    | .ctxinit _ _ => false
    | _ => true) &&
   (succs pc ins).all (fun q =>
     inR [(191, 201), (465, 465), (468, 471), (601, 609)] q ||
       (inR [(584, 600), (610, 614)] q && !inR [(191, 201), (465, 465), (468, 471), (601, 609)] pc)) &&
   ins.def? != some "p" &&
   (inR [(191, 201), (465, 465), (468, 471), (601, 609)] pc || ins.def? != some "got") &&
   (inR [(191, 201), (465, 465), (468, 471), (601, 609)] pc || ins.def? != some "rc") &&
   (inR [(191, 201), (465, 465), (468, 471), (601, 609)] pc || ins.def? != some "rc0"))

set_option maxRecDepth 100000 in
theorem paid_table : allPcs prog (fun pc ins => paidROK pc ins && paidWOK pc ins) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem k502 : prog[502]? = some (.br (.ne (.var "rdr") (.lit 0)) 505) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem k470 : prog[470]? = some (.br (.ne (.var "rdr") (.lit 0)) 473) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem k609 : prog[609]? = some (.assign "got" (.add (.var "got") (.var "t"))) := by
  rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem k611 : prog[611]? = some (.br (.ne (.var "rc0") (.lit 0)) 620) := by rw [prog_eq]; rfl

/-- **A reader's wake owed is paid.** A CPU `k` that owes the readers
of `P` a wake: after its next step it still does, or `rseq P` is one
more. -/
theorem oweR_paid {s : Sys n} (h : Reach prog (init n) s) (k : Fin n) (P v : Nat)
    (ho : oweR (s.cpu k) P) :
    oweR ((step prog s k v).cpu k) P ∨ (step prog s k v).g "rseq" P = s.g "rseq" P + 1 := by
  obtain ⟨hI, hJ, -, -, hW⟩ := all4_reach h
  obtain ⟨rfl, hr⟩ := ho
  by_cases h502 : (s.cpu k).pc = 502
  · have hd := (hJ.loc k).rdr0 (by rw [h502]; decide)
    have hi := k502
    rw [← h502] at hi
    rw [Model.step_exec prog s k v hi (by intro a b e; cases e) (by intro a b e; cases e)]
    left
    simp [execInstr, upd_same, oweR, inR, Cond.eval, Expr.eval, hd]
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · left; simp only [step, hins]; exact ⟨rfl, hr⟩
  have ht := allPcs_at paid_table hins
  simp only [Bool.and_eq_true] at ht
  by_cases hf : ins = .fetchAdd "_" (Ref.at "rseq" (.var "p")) (.lit 1)
  · subst hf
    right
    rw [Model.step_exec prog s k v hins (by intro a b e; cases e) (by intro a b e; cases e)]
    simp [execInstr, Store.set_def, Expr.eval]
  have ht1 := ht.1
  simp only [paidROK, hr, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq, h502,
    hf, false_or, Bool.and_eq_true, bne_iff_ne, ne_eq] at ht1
  obtain ⟨⟨hpl, hsu⟩, hdef⟩ := ht1
  have hnc : (∀ a b, ins ≠ Instr.switch a b) ∧ (∀ t q, ins ≠ Instr.ctxinit t q) := by
    constructor
    · rintro a b rfl; simp at hpl
    · rintro t q rfl; simp at hpl
  rw [Model.step_exec prog s k v hins hnc.1 hnc.2]
  left
  simp only [upd_same]
  exact ⟨exec_keeps _ _ v hdef, List.all_eq_true.1 hsu _ (exec_pc_succs s.g (s.cpu k) v ins)⟩

/-- **A writer's wake owed is paid.** A CPU `k` that owes the writers of
`P` a wake: after its next step it still does, or `wseq P` is one
more. -/
theorem oweW_paid {s : Sys n} (h : Reach prog (init n) s) (k : Fin n) (P v : Nat)
    (ho : oweW (s.cpu k) P) :
    oweW ((step prog s k v).cpu k) P ∨ (step prog s k v).g "wseq" P = s.g "wseq" P + 1 := by
  obtain ⟨hI, hJ, -, hR, hW⟩ := all4_reach h
  obtain ⟨rfl, hr⟩ := ho
  have hwk := hW.cpu k
  have hin : inR [(191, 201), (465, 465), (468, 471), (584, 614)] (s.cpu k).pc = true := by
    rcases hr with hr | ⟨hr, -⟩ <;>
      simp only [inR, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at hr ⊢ <;> omega
  by_cases h470 : (s.cpu k).pc = 470
  · have hd := (hJ.loc k).rdr1 (by rw [h470]; decide)
    have hi := k470
    rw [← h470] at hi
    rw [Model.step_exec prog s k v hi (by intro a b e; cases e) (by intro a b e; cases e)]
    left
    simp [execInstr, upd_same, oweW, inR, Cond.eval, Expr.eval, hd, h470]
  by_cases h609 : (s.cpu k).pc = 609
  · have h9 := (hwk.sk9 (by rw [h609]; decide)).2
    have h3 := hwk.sk3 (by rw [h609]; decide)
    have hi := k609
    rw [← h609] at hi
    rw [Model.step_exec prog s k v hi (by intro a b e; cases e) (by intro a b e; cases e)]
    left
    simp only [execInstr, upd_same, oweW, inR, h609, upd_apply, Expr.eval]
    refine ⟨rfl, Or.inr ⟨by decide, ?_⟩⟩
    simp only [↓reduceIte, show ("rc" = "got") ↔ False by decide,
      show ("rc0" = "got") ↔ False by decide]
    by_cases ht : (s.cpu k).l "t" = 0
    · exact Or.inr (h9 (h3 ht))
    · exact Or.inl (by omega)
  by_cases h611 : (s.cpu k).pc = 611
  · have h1 := hwk.sk1 (by rw [h611]; decide)
    have hc : (s.cpu k).l "got" ≠ 0 ∨ (s.cpu k).l "rc" < (s.cpu k).l "rc0" := by
      rcases hr with hr | ⟨-, hc⟩
      · simp [inR, h611] at hr
      · exact hc
    have hz : (s.cpu k).l "rc0" ≠ 0 := by
      rcases hc with hc | hc
      · exact h1.2 hc
      · omega
    have hi := k611
    rw [← h611] at hi
    rw [Model.step_exec prog s k v hi (by intro a b e; cases e) (by intro a b e; cases e)]
    left
    simp [execInstr, upd_same, oweW, inR, Cond.eval, Expr.eval, hz, hc, h611]
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · left; simp only [step, hins]; exact ⟨rfl, hr⟩
  have ht := allPcs_at paid_table hins
  simp only [Bool.and_eq_true] at ht
  by_cases hf : ins = .fetchAdd "_" (Ref.at "wseq" (.var "p")) (.lit 1)
  · subst hf
    right
    rw [Model.step_exec prog s k v hins (by intro a b e; cases e) (by intro a b e; cases e)]
    simp [execInstr, Store.set_def, Expr.eval]
  have ht2 := ht.2
  simp only [paidWOK, hin, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq, h470, h609,
    h611, hf, false_or, Bool.and_eq_true, bne_iff_ne, ne_eq] at ht2
  obtain ⟨⟨⟨⟨⟨hpl, hsu⟩, hdef⟩, hl1⟩, hl2⟩, hl3⟩ := ht2
  have hnc : (∀ a b, ins ≠ Instr.switch a b) ∧ (∀ t q, ins ≠ Instr.ctxinit t q) := by
    constructor
    · rintro a b rfl; simp at hpl
    · rintro t q rfl; simp at hpl
  rw [Model.step_exec prog s k v hins hnc.1 hnc.2]
  left
  simp only [upd_same]
  have hq := List.all_eq_true.1 hsu _ (exec_pc_succs s.g (s.cpu k) v ins)
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hq
  refine ⟨exec_keeps _ _ v hdef, ?_⟩
  rcases hq with hq | ⟨hq, hnw⟩
  · exact Or.inl hq
  · refine Or.inr ⟨hq, ?_⟩
    have hnw' : inR [(191, 201), (465, 465), (468, 471), (601, 609)] (s.cpu k).pc = false := by
      simpa using hnw
    simp only [hnw'] at hl1 hl2 hl3
    rw [exec_keeps _ _ v (hl1.resolve_left (by decide)), exec_keeps _ _ v (hl2.resolve_left (by decide)),
      exec_keeps _ _ v (hl3.resolve_left (by decide))]
    rcases hr with hr | ⟨-, hc⟩
    · rw [hr] at hnw; cases hnw
    · exact hc

/-! ## End of file and EPIPE -/

/-- A live pipe a CPU has a stake in by its pc is nobody's to make. -/
theorem no_maker {s : Sys n} (hJ : J s) (c : Fin n) (hst : stkP (s.cpu c).pc = true)
    (hm0 : (view (s.cpu c)).mkr = 0) : ∀ c', (view (s.cpu c')).mkr ≠ (s.cpu c).l "p" := by
  intro c' e
  have hs := stkP_stake (hJ.loc c) hst
  by_cases hcc : c' = c
  · rw [hcc, hm0] at e; exact hs.1 e.symm
  · exact (hJ.alone c' _ hs.1 (Or.inr e)).1 c (Ne.symm hcc) hs

/-- No write end of a live pipe a CPU has a stake in, by its count. -/
theorem no_writer {s : Sys n} (hJ : J s) (c : Fin n) (hst : stkP (s.cpu c).pc = true)
    (hm0 : (view (s.cpu c)).mkr = 0) (hw0 : s.g "writers" ((s.cpu c).l "p") = 0) :
    (∀ c', (view (s.cpu c')).w ≠ (s.cpu c).l "p") ∧ s.g "boxw" 0 ≠ (s.cpu c).l "p" := by
  have hs := stkP_stake (hJ.loc c) hst
  have hm := no_maker hJ c hst hm0
  have hcw := hJ.cntW _ hs.1 (hJ.live c _ hs) hm
  rw [hw0] at hcw
  refine ⟨fun c' e => ?_, fun e => ?_⟩
  · have := cpuSum_ge s.cpu (fun x => if (view x).w = (s.cpu c).l "p" then 1 else 0) c'
    simp only [e, ite_true] at this
    omega
  · simp only [e, ite_true] at hcw
    omega

/-- No read end, likewise. -/
theorem no_reader {s : Sys n} (hJ : J s) (c : Fin n) (hst : stkP (s.cpu c).pc = true)
    (hm0 : (view (s.cpu c)).mkr = 0) (hr0 : s.g "readers" ((s.cpu c).l "p") = 0) :
    (∀ c', (view (s.cpu c')).r ≠ (s.cpu c).l "p") ∧ s.g "boxr" 0 ≠ (s.cpu c).l "p" := by
  have hs := stkP_stake (hJ.loc c) hst
  have hm := no_maker hJ c hst hm0
  have hcr := hJ.cntR _ hs.1 (hJ.live c _ hs) hm
  rw [hr0] at hcr
  refine ⟨fun c' e => ?_, fun e => ?_⟩
  · have := cpuSum_ge s.cpu (fun x => if (view x).r = (s.cpu c).l "p" then 1 else 0) c'
    simp only [e, ite_true] at this
    omega
  · simp only [e, ite_true] at hcr
    omega

/-- **End of file, exactly.** A peek about to answer 0 (pc 125, its
lock still held) found no record, and its call past its first byte or
the count of write ends zero; a socket's read about to answer 0 (pc 623)
found no record and the count zero. Where the count is zero, no write
end of the pipe is open, in a CPU's hands or in the box. -/
theorem eof_exact {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : (s.cpu c).pc = 125 ∨ (s.cpu c).pc = 623) :
    s.g "rcnt" ((s.cpu c).l "p") = 0 ∧
    ((s.cpu c).pc = 125 → (s.cpu c).l "first" = 0 ∨ s.g "writers" ((s.cpu c).l "p") = 0) ∧
    ((s.cpu c).pc = 623 → s.g "writers" ((s.cpu c).l "p") = 0) ∧
    (s.g "writers" ((s.cpu c).l "p") = 0 →
      (∀ c', (view (s.cpu c')).w ≠ (s.cpu c).l "p") ∧ s.g "boxw" 0 ≠ (s.cpu c).l "p") := by
  obtain ⟨hI, hJ, -, -, hW⟩ := all4_reach h
  have hk := hW.cpu c
  have hst : stkP (s.cpu c).pc = true := by rcases hpc with e | e <;> rw [e] <;> decide
  have hm0 : (view (s.cpu c)).mkr = 0 := by
    rcases hpc with e | e <;> simp [view, mKd, inR, e, Src.eval]
  refine ⟨?_, fun e => ?_, fun e => ?_, no_writer hJ c hst hm0⟩
  · rcases hpc with e | e
    · simpa [Wc, wv] using hk.pk1 (by rw [e]; decide)
    · simpa [Wc, wv] using hk.sk4 (by rw [e]; decide)
  · have h2 := hk.pk2 (by rw [e]; decide)
    have h3 := hk.pk3 (by rw [e]; decide)
    simp only [Wc, wv] at h2
    omega
  · have h5 := hk.sk5 (by rw [e]; decide)
    have h6 := hk.sk6 (by rw [e]; decide)
    simp only [Wc, wv] at h5
    omega

/-- **A read waits, or says EAGAIN, only when it should.** A peek from
its test of the count of write ends to its release on the wait path
(pcs 129 to 131, 135, 136) and a socket's read on its (627 to 629, 633
to 635), the lock held: no record, and a write end open. -/
theorem read_waits_right {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : inR [(129, 131), (135, 136), (627, 629), (633, 635)] (s.cpu c).pc = true) :
    s.g "rcnt" ((s.cpu c).l "p") = 0 ∧ s.g "writers" ((s.cpu c).l "p") ≠ 0 := by
  have hk := (WI_reach h).cpu c
  by_cases hpk : inR [(129, 131), (135, 136)] (s.cpu c).pc = true
  · have h1 := hk.pk1 (by simp only [inR, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpk ⊢; omega)
    have h2 := hk.pk2 (by simp only [inR, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpk ⊢; omega)
    have h4 := hk.pk4 hpk
    simp only [Wc, wv] at h1 h2
    exact ⟨h1, by omega⟩
  · have hsk : inR [(627, 629), (633, 635)] (s.cpu c).pc = true := by
      simp only [inR, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at hpc hpk ⊢; omega
    have h1 := hk.sk4 (by simp only [inR, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsk ⊢; omega)
    have h2 := hk.sk5 (by simp only [inR, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsk ⊢; omega)
    have h4 := hk.sk7 hsk
    simp only [Wc, wv] at h1 h2
    exact ⟨h1, by omega⟩

/-- **EPIPE, exactly.** A write about to give up (pc 341, its lock still
held; then SIGPIPE and EPIPE, or the count so far) and a faulted write
(pc 255) found the count of read ends zero; and no read end of the pipe
is open, in a CPU's hands or in the box. -/
theorem epipe_exact {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : (s.cpu c).pc = 341 ∨ (s.cpu c).pc = 255) :
    s.g "readers" ((s.cpu c).l "p") = 0 ∧
    (∀ c', (view (s.cpu c')).r ≠ (s.cpu c).l "p") ∧ s.g "boxr" 0 ≠ (s.cpu c).l "p" := by
  obtain ⟨hI, hJ, -, -, hW⟩ := all4_reach h
  have hk := hW.cpu c
  have hst : stkP (s.cpu c).pc = true := by rcases hpc with e | e <;> rw [e] <;> decide
  have hm0 : (view (s.cpu c)).mkr = 0 := by
    rcases hpc with e | e <;> simp [view, mKd, inR, e, Src.eval]
  have hr0 : s.g "readers" ((s.cpu c).l "p") = 0 := by
    rcases hpc with e | e
    · have h1 := hk.wr1 (by rw [e]; decide)
      have h2 := hk.wr2 (by rw [e]; decide)
      simp only [Wc, wv] at h1; omega
    · have h1 := hk.wf1 (by rw [e]; decide)
      have h2 := hk.wf2 (by rw [e]; decide)
      simp only [Wc, wv] at h1; omega
  exact ⟨hr0, no_reader hJ c hst hm0 hr0⟩

/-! ## The polls -/

/-- **What a read end's poll reports.** At its release (pc 527, the
lock held) its `rc` and `wr` are the pipe's count of records and of
write ends; and at its end (pc 535) it reports POLLIN (1) if `rc` is not
zero and POLLHUP (16) if `wr` is zero. -/
theorem poll_read {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    ((s.cpu c).pc = 527 → (s.cpu c).l "rc" = s.g "rcnt" ((s.cpu c).l "p") ∧
      (s.cpu c).l "wr" = s.g "writers" ((s.cpu c).l "p")) ∧
    ((s.cpu c).pc = 535 → (s.cpu c).l "ev" =
      (if (s.cpu c).l "rc" ≠ 0 then 1 else 0) + (if (s.cpu c).l "wr" = 0 then 16 else 0)) := by
  have hk := (WI_reach h).cpu c
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have h1 := hk.pr1 (by rw [e]; decide)
    have h2 := hk.pr2 (by rw [e]; decide)
    simp only [Wc, wv] at h1 h2
    exact ⟨h1, h2⟩
  · have h9 := hk.pr9 (by rw [e]; decide)
    by_cases a : (s.cpu c).l "rc" = 0 <;> by_cases b : (s.cpu c).l "wr" = 0 <;> simp_all

/-- **What a write end's poll reports.** At its release (pc 553, the
lock held) its `ln`, `rc` and `rd` are the pipe's len, count of records
and count of read ends; and at its end (pc 561) it reports POLLOUT (4)
if the ring is not full and a slot is free, and POLLERR (8) if `rd` is
zero. -/
theorem poll_write {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    ((s.cpu c).pc = 553 → (s.cpu c).l "ln" = s.g "len" ((s.cpu c).l "p") ∧
      (s.cpu c).l "rc" = s.g "rcnt" ((s.cpu c).l "p") ∧
      (s.cpu c).l "rd" = s.g "readers" ((s.cpu c).l "p")) ∧
    ((s.cpu c).pc = 561 → (s.cpu c).l "ev" =
      (if (s.cpu c).l "ln" < 4096 ∧ (s.cpu c).l "rc" < 16 then 4 else 0) +
        (if (s.cpu c).l "rd" = 0 then 8 else 0)) := by
  have hk := (WI_reach h).cpu c
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have h1 := hk.pw1 (by rw [e]; decide)
    have h2 := hk.pw2 (by rw [e]; decide)
    have h3 := hk.pw3 (by rw [e]; decide)
    simp only [Wc, wv] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · have h10 := hk.pw10 (by rw [e]; decide)
    by_cases a : (s.cpu c).l "ln" < 4096 ∧ (s.cpu c).l "rc" < 16 <;>
      by_cases b : (s.cpu c).l "rd" = 0 <;> simp_all

/-- info: 'Files.Pipe2.no_lost_wakeup_reader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_lost_wakeup_reader

/-- info: 'Files.Pipe2.oweW_paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms oweW_paid

/-- info: 'Files.Pipe2.eof_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eof_exact

end Files.Pipe2
