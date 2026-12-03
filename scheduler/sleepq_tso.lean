-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.sleepq_inv
import model.Lag

/-!
# scheduler/sleepq_tso.lean

The sleep queues under x86-TSO (PLAN.md, "Memory model").
scheduler/sleepq_inv.lean proves its theorems under the sequentially
consistent semantics. The program has three kinds of plain store. A
list's words (`head`, `tail`, and each thread's `nxt`, `prv`, `wca`,
`wcb`) are stored under the list's lock. A thread's mark is stored by
the waiter as its wait begins and by a dequeuer before the wake, and
compare-and-swapped by a kick under no lock: the race is by design
(a kick that reads the old mark with the waiter's clear still
buffered is the kick that came first). And a CPU's `blk` slot is its
own. model/Lag.lean's theorem covers the three at once; what it asks
is about the plain loads a CPU makes with a store still pending.

The windows `Wsq` are the pcs from a plain store to the next
read-modify-write. Every wake's and kick's unlink ends at the
exchange of the thread's lock index, and its loads come before its
first store, so nothing is loaded there with a store pending. Two
windows hold loads. The waiter's enqueue reads its lock's tail word
(72) after clearing its own thread's link. The requeue is the long
one: it stores a moved thread's new channel last (305, 306), and then
goes round its loop with those two stores pending, scanning the list
(the head at 242, each thread's channel at 245 and 246, its link at
250), reading the next thread's links (281, 282) and the new list's
tail (296), eight plain loads in all, before the next exchange.
Since X12a (ii) it reads the mark of the thread it found (255), a
word a kick's compare-and-swap writes under no lock and which is
therefore in no stable set: a fence (254) comes first, so that load
is made with nothing pending and lies outside every window (`Wsq`
leaves out 255 and 256). Where the mark is set the requeue ends the
wait by dequeue_wake, whose two loads (262, 263) are of the thread's
links, as the move's are. A requeue to the same channel counts and
moves nothing (225 to 235): its four plain loads (the head, each
thread's channel and link) follow the wake share, whose last
instruction is an exchange or a local's, so they are made with
nothing pending and lie in no window.

The stable set of a CPU in the requeue's loop is therefore the head
and the tail of its two locks and the list words of every thread
whose lock index names one of them: the threads on its two lists and
the one it is moving. A non-draining step of its own keeps that set
(no plain store writes a lock index), so `own` is a check over the
program text. `apart` and `other` are one fact, `node_owns` with
`head_owns`: whoever writes a head or a tail holds its lock, and
whoever writes a thread's list word or its index holds the lock the
index names, or the index names none (the waiter before it has
committed). With the lock's mutual exclusion (`Inv.excl`) no other
CPU writes a word of the set. The invariant said so at every writing
pc but the requeue's two channel stores, where nothing spoke of the
thread any more; `mvOn` (scheduler/sleepq.lean) is the clause added
for them: the thread is on the new lock's list.

What is proved, for every TSO-reachable state `T` of at most NTH
CPUs:

* `sleepq_tso`: `T.view`, the state with every store buffer drained,
  is reachable under SC, so the theorems of sleepq_inv.lean hold of
  it: `lists_ok_tso`, `wake_blocked_tso`, `kick_in_flight_tso` (no
  kick is lost: the waiter's exchange of its index before its load
  of the mark, against the kick's compare-and-swap of the mark before
  its load of the index, is two read-modify-writes, which drain),
  `wait_reason_tso`, `lock_excl_tso`.
* `lists_mem_tso`: memory itself, with the buffers as they are, is
  the memory of an SC-reachable state: the lists in memory are chains
  without duplicates and pairwise disjoint at every moment.
* `sleepq_buffers_tso`: a CPU outside the windows has nothing
  pending: one spinning for a lock, one that has released, a sleeper.

What it does not cover.

* The block itself: `sleepq_block` publishes BLOCKED and the lock's
  release from the scheduler's finish, after a `switch`
  (scheduler/loop.lean), which model/Lag.lean's theorem excludes.
  Here the block is the model's (an exchange, the release, a spin),
  with no switch.
* One thread per CPU, no interrupt inside a section, and the C
  compiler, as in model/DRF.lean.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.Sleepq
open Model

variable {n : Nat}

/-! ## The windows and the per-instruction check -/

/-- The windows: from a plain store to the next read-modify-write. The
waiter's mark and channel stores to its lock's fetch-and-add and its
index's exchange; each enqueue and unlink to the exchange after it;
and the requeue's loop, from one thread's channel stores round to the
next thread's exchange, or to the release. -/
def Wsq (pc : Nat) : Bool :=
  decide ((14 ≤ pc ∧ pc ≤ 19) ∨ (45 ≤ pc ∧ pc ≤ 47) ∨ (71 ≤ pc ∧ pc ≤ 80) ∨
          (130 ≤ pc ∧ pc ≤ 140) ∨ (207 ≤ pc ∧ pc ≤ 217) ∨ (238 ≤ pc ∧ pc ≤ 254) ∨
          (257 ≤ pc ∧ pc ≤ 303) ∨
          (305 ≤ pc ∧ pc ≤ 313) ∨ pc = 316 ∨ (342 ≤ pc ∧ pc ≤ 351))

set_option maxRecDepth 100000 in
theorem windows_check : windowsCheck prog Wsq = true := by decide +kernel

theorem windows : Windows prog (fun pc => Wsq pc = true) := Windows.of_check windows_check

/-- The waiter's enqueue up to its load of the tail. -/
def enW (pc : Nat) : Bool := decide (pc = 71 ∨ pc = 72)
/-- The requeue's loop, up to its releases. -/
def rqW (pc : Nat) : Bool := decide ((238 ≤ pc ∧ pc ≤ 303) ∨ (305 ≤ pc ∧ pc ≤ 312))

/-- The plain loads inside a window. -/
def LD : List (Nat × Ref) :=
  [(72, tailOf (v "eq")), (242, headOf (v "nq")), (245, wcaOf (v "nc")), (246, wcbOf (v "nc")),
   (250, nxtOf (v "nc")), (262, prvOf (v "ut")), (263, nxtOf (v "ut")), (281, prvOf (v "ut")),
   (282, nxtOf (v "ut")), (296, tailOf (v "eq"))]

/-- The writes of a head or a tail word: the pc and the local that
holds the lock's index. -/
def WH : List (Nat × String) :=
  [(75, "eq"), (78, "eq"), (130, "uq"), (134, "uq"), (207, "uq"), (211, "uq"), (265, "uq"),
   (269, "uq"), (284, "uq"),
   (288, "uq"), (299, "eq"), (302, "eq"), (342, "uq"), (346, "uq")]

/-- The writes of a thread's list words (its channel, its links, its
lock index): the pc and the local that holds the thread. -/
def WN : List (Nat × String) :=
  [(45, "t"), (46, "t"), (47, "t"), (54, "t"), (71, "et"), (73, "et"), (77, "tl"), (132, "p"),
   (136, "nx"), (137, "ut"), (138, "ut"), (140, "dt"), (209, "p"), (213, "nx"), (214, "ut"),
   (215, "ut"), (217, "dt"), (267, "p"), (271, "nx"), (272, "ut"), (273, "ut"), (275, "dt"),
   (286, "p"), (290, "nx"), (291, "ut"), (292, "ut"), (295, "et"),
   (297, "et"), (301, "tl"), (303, "nc"), (305, "nc"), (306, "nc"), (344, "p"), (348, "nx"),
   (349, "ut"), (350, "ut"), (351, "kt")]

def isHT (w : String) : Bool := w == "head" || w == "tail"
def isNode (w : String) : Bool := w == "wca" || w == "wcb" || w == "nxt" || w == "prv" || w == "sqi"

/-- The per-instruction facts: a plain load in a window is one of
`LD`; a write of a list word is one of `WH` or `WN`, indexed by that
local; a non-draining instruction of a window that can step into the
part of a window where loads lie ahead is itself in that part, keeps
the locals that say which words those are, and does not write a lock
index; and there is no `switch`. -/
def insCheck (pc : Nat) (ins : Instr) : Bool :=
  (match ins with
   | .load _ r => !Wsq pc || LD.any (fun e => e.1 == pc && e.2 == r)
   | _ => true) &&
  (match ins.wref? with
   | some r => (!isHT r.name || WH.any (fun e => e.1 == pc && r.idx == some (.var e.2))) &&
               (!isNode r.name || WN.any (fun e => e.1 == pc && r.idx == some (.var e.2)))
   | none => true) &&
  (!Wsq pc || ins.drains ||
     ((!((ins.nextPcs pc).any enW) || (enW pc && ins.def? != some "eq")) &&
      (!((ins.nextPcs pc).any rqW) ||
        (rqW pc && ins.def? != some "lo" && ins.def? != some "hi")) &&
      (match ins.wref? with
       | some r => r.name != "sqi"
       | none => true))) &&
  (match ins with | .switch .. => false | _ => true)

def progCheck : Bool :=
  (List.range prog.length).all fun pc =>
    match prog[pc]? with
    | none => true
    | some ins => insCheck pc ins

set_option maxRecDepth 100000 in
theorem prog_check : progCheck = true := by decide +kernel

theorem key (pc : Nat) (ins : Instr) (hins : prog[pc]? = some ins) : insCheck pc ins = true := by
  have hlt : pc < prog.length := (List.getElem?_eq_some_iff.1 hins).1
  have := List.all_eq_true.1 prog_check pc (List.mem_range.2 hlt)
  simpa [hins] using this

theorem no_switch {pc : Nat} {a b : Expr} (hins : prog[pc]? = some (Instr.switch a b)) : False := by
  have := key pc _ hins
  simp [insCheck] at this

/-- A plain load in a window is one of the eight. -/
theorem load_where {pc : Nat} {x : String} {r : Ref} (hins : prog[pc]? = some (Instr.load x r))
    (hW : Wsq pc = true) : (pc, r) ∈ LD := by
  have := key pc _ hins
  simp only [insCheck, hW, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
  obtain ⟨e, he, h2⟩ := List.any_eq_true.1 this.1.1.1
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  have : e = (pc, r) := Prod.ext h2.1 h2.2
  exact this ▸ he

/-- A write of a head or a tail is at a pc of `WH`, at that local. -/
theorem write_ht {pc : Nat} {ins : Instr} {r : Ref} (hins : prog[pc]? = some ins)
    (hrf : ins.wref? = some r) (hn : r.name = "head" ∨ r.name = "tail") :
    ∃ x, (pc, x) ∈ WH ∧ r.idx = some (.var x) := by
  have := key pc ins hins
  simp only [insCheck, hrf, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
  have hht : isHT r.name = true := by rcases hn with e | e <;> simp [isHT, e]
  rcases this.1.1.2.1 with h | h
  · rw [hht] at h; cases h
  · obtain ⟨e, he, h2⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    exact ⟨e.2, by rw [← h2.1]; exact he, h2.2⟩

/-- A write of a thread's list word is at a pc of `WN`, at that local. -/
theorem write_node {pc : Nat} {ins : Instr} {r : Ref} (hins : prog[pc]? = some ins)
    (hrf : ins.wref? = some r) (hn : isNode r.name = true) :
    ∃ x, (pc, x) ∈ WN ∧ r.idx = some (.var x) := by
  have := key pc ins hins
  simp only [insCheck, hrf, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
  rcases this.1.1.2.2 with h | h
  · rw [hn] at h; cases h
  · obtain ⟨e, he, h2⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    exact ⟨e.2, by rw [← h2.1]; exact he, h2.2⟩

/-- A non-draining instruction of a window: where it can step from,
and what it keeps. -/
theorem into {pc pc' : Nat} {ins : Instr} (hins : prog[pc]? = some ins) (hW : Wsq pc = true)
    (hdr : ins.drains = false) (hmem : pc' ∈ ins.nextPcs pc) :
    (enW pc' = true → enW pc = true ∧ ins.def? ≠ some "eq") ∧
    (rqW pc' = true → rqW pc = true ∧ ins.def? ≠ some "lo" ∧ ins.def? ≠ some "hi") ∧
    (∀ r, ins.wref? = some r → r.name ≠ "sqi") := by
  have := key pc ins hins
  simp only [insCheck, hW, hdr, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', bne_iff_ne, ne_eq] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this.1.2
  refine ⟨fun hp => ?_, fun hp => ?_, fun r hr => ?_⟩
  · rcases h1 with h | h
    · have hany : (ins.nextPcs pc).any enW = true := List.any_eq_true.2 ⟨pc', hmem, hp⟩
      rw [hany] at h; cases h
    · exact h
  · rcases h2 with h | h
    · have hany : (ins.nextPcs pc).any rqW = true := List.any_eq_true.2 ⟨pc', hmem, hp⟩
      rw [hany] at h; cases h
    · exact ⟨h.1.1, h.1.2, h.2⟩
  · rw [hr] at h3; simpa using h3

/-! ## The stable set -/

/-- What a CPU may load before it drains. In the waiter's enqueue, the
tail word of its lock. In the requeue's loop, the head and the tail
of its two locks, and the list words of every thread whose lock index
names one of them: the threads on its two lists, and the one it is
moving between them. -/
def Stab (s : Sys n) (j : Fin n) (w : String) (x : Nat) : Prop :=
  (enW (s.cpu j).pc = true ∧ w = "tail" ∧ x = (s.cpu j).l "eq") ∨
  (rqW (s.cpu j).pc = true ∧
    (((w = "head" ∨ w = "tail") ∧ (x = (s.cpu j).l "lo" ∨ x = (s.cpu j).l "hi")) ∨
     ((w = "wca" ∨ w = "wcb" ∨ w = "nxt" ∨ w = "prv") ∧
      (s.g "sqi" x = (s.cpu j).l "lo" ∨ s.g "sqi" x = (s.cpu j).l "hi"))))

/-! ## Who writes a list word holds its lock

`apart` is this: a head or a tail is written by its lock's holder, and
a thread's list word by the holder of the lock its index names, or
while its index names none. -/

theorem own_i {c : Cpu} (hn : ¬ (163 ≤ c.pc ∧ c.pc ≤ 318)) (hc : crit1 c) : ownsQ c (c.l "i") :=
  Or.inl ⟨Or.inl hc, by unfold lk1; simp only [hn, ite_false]⟩

theorem lag0 {c : Cpu} (h : ¬ sqiLag c) : (view c).lag = 0 := by simp [view, h]

theorem tl0 {c : Cpu} (h1 : ¬ enqPost c) (h2 : ¬ unlMid c) : (view c).tl = 0 := by
  simp [view, h1, h2]

theorem getLastD_mem {l : List Nat} (h : l.getLastD 0 ≠ 0) : l.getLastD 0 ∈ l := by
  rcases nil_or_snoc l with e | ⟨L, b, e⟩
  · subst e; simp at h
  · subst e; simp

/-- The requeue's two locks are its `i` and `j`. -/
theorem lohi {c : Cpu} (hl : LocOK c) (hp : 163 ≤ c.pc ∧ c.pc ≤ 318) :
    (c.l "i" = c.l "lo" ∨ c.l "i" = c.l "hi") ∧ (c.l "j" = c.l "lo" ∨ c.l "j" = c.l "hi") := by
  rcases hl.rLoHi (Or.inr hp) with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩
  · exact ⟨Or.inl e1.symm, Or.inr e2.symm⟩
  · exact ⟨Or.inr e2.symm, Or.inl e1.symm⟩

/-- In its loop the requeue holds both. -/
theorem win_owns {c : Cpu} (hl : LocOK c) (hp : rqW c.pc = true) :
    ownsQ c (c.l "lo") ∧ ownsQ c (c.l "hi") := by
  simp only [rqW, decide_eq_true_eq] at hp
  rcases hl.rLoHi (Or.inr ⟨by omega, by omega⟩) with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩
  · exact ⟨mover_owns hl (by omega) (Or.inl e1), mover_owns hl (by omega) (Or.inr e2)⟩
  · exact ⟨mover_owns hl (by omega) (Or.inr e1), mover_owns hl (by omega) (Or.inl e2)⟩

/-- A head or a tail is written by the holder of its lock. -/
theorem head_owns {s : Sys n} (h : Inv s) (i : Fin n) {x : String}
    (hm : ((s.cpu i).pc, x) ∈ WH) : ownsQ (s.cpu i) ((s.cpu i).l x) := by
  have hl := h.loc i
  simp only [WH, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hm
  rcases hm with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ |
    ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩
  · exact enq_owns hl (Or.inl (by unfold enqPre enqAt; omega))   -- 75
  · exact enq_owns hl (Or.inr (by unfold enqPost enqAt; omega))   -- 78
  · exact readsL_owns hl (Or.inr (Or.inl ⟨Or.inl (by unfold unlPre unlAt; omega), rfl⟩))   -- 130
  · exact readsL_owns hl (Or.inr (Or.inl ⟨Or.inr (by unfold unlMid unlAt; omega), rfl⟩))   -- 134
  · exact readsL_owns hl (Or.inr (Or.inl ⟨Or.inl (by unfold unlPre unlAt; omega), rfl⟩))   -- 207
  · exact readsL_owns hl (Or.inr (Or.inl ⟨Or.inr (by unfold unlMid unlAt; omega), rfl⟩))   -- 211
  · exact readsL_owns hl (Or.inr (Or.inl ⟨Or.inl (by unfold unlPre unlAt; omega), rfl⟩))   -- 265
  · exact readsL_owns hl (Or.inr (Or.inl ⟨Or.inr (by unfold unlMid unlAt; omega), rfl⟩))   -- 269
  · exact readsL_owns hl (Or.inr (Or.inl ⟨Or.inl (by unfold unlPre unlAt; omega), rfl⟩))   -- 284
  · exact readsL_owns hl (Or.inr (Or.inl ⟨Or.inr (by unfold unlMid unlAt; omega), rfl⟩))   -- 288
  · exact enq_owns hl (Or.inl (by unfold enqPre enqAt; omega))   -- 299
  · exact enq_owns hl (Or.inr (by unfold enqPost enqAt; omega))   -- 302
  · exact readsL_owns hl (Or.inr (Or.inl ⟨Or.inl (by unfold unlPre unlAt; omega), rfl⟩))   -- 342
  · exact readsL_owns hl (Or.inr (Or.inl ⟨Or.inr (by unfold unlMid unlAt; omega), rfl⟩))   -- 346

/-- The waiter's own thread, its index naming its lock. -/
theorem n2 {g : Store} {c : Cpu} {x : String} (hl : LocOK c) (hg : GlobOK g c) (hw : sqWin c)
    (hx : c.l x = c.l "t") (hcr : crit1 c) (hnr : ¬ (163 ≤ c.pc ∧ c.pc ≤ 318)) :
    g "sqi" (c.l x) = 0 ∨ ownsQ c (g "sqi" (c.l x)) := by
  have _ := hl
  rw [hx, hg.wSqi (Or.inl hw)]
  exact Or.inr (own_i hnr hcr)

/-- The old last node of the list an enqueue links onto. -/
theorem n3 {s : Sys n} (h : Inv s) {L : Nat → List Nat}
    (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c)) (i : Fin n)
    (h6 : enqAt (s.cpu i) 6) :
    s.g "sqi" ((s.cpu i).l "tl") = 0 ∨ ownsQ (s.cpu i) (s.g "sqi" ((s.cpu i).l "tl")) := by
  have hl := h.loc i
  have hown := enq_owns hl (Or.inl (by unfold enqPre; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))))
  have htl := (hh i).enqC (Or.inr (Or.inr (Or.inr h6)))
  have hne := hl.eT1 h6
  have hr := owns_range hl hown
  have ht := hc.ls.tail _ hr.1 hr.2 (tl_ne_of_held h hc i (by omega) hown
    (tl0 (by unfold enqPost; unfold enqAt at h6 ⊢; omega) (by unfold unlMid unlAt; unfold enqAt at h6; omega)))
  have hmem : (s.cpu i).l "tl" ∈ L ((s.cpu i).l "eq") := by
    rw [htl, ht]; exact getLastD_mem (by rw [← ht, ← htl]; exact hne)
  rw [sqi_of_held h hc i hown hmem (lag0 (by unfold sqiLag; unfold enqAt at h6; omega))]
  exact Or.inr hown

/-- The node before the one an unlink takes off. -/
theorem n4 {s : Sys n} (h : Inv s) {L : Nat → List Nat}
    (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c)) (i : Fin n)
    (h5 : unlAt (s.cpu i) 5) :
    s.g "sqi" ((s.cpu i).l "p") = 0 ∨ ownsQ (s.cpu i) (s.g "sqi" ((s.cpu i).l "p")) := by
  have hl := h.loc i
  have hown := readsL_owns hl (Or.inr (Or.inl ⟨Or.inl (by unfold unlPre; exact Or.inr (Or.inr (Or.inr (Or.inr h5)))), rfl⟩))
  obtain ⟨pre, post, hL, -, hpre, hlast⟩ := unl_shape h hc hh i (Or.inr h5)
  have hp0 := hl.uP1 h5
  have hmem : (s.cpu i).l "p" ∈ L ((s.cpu i).l "uq") := by
    rcases nil_or_snoc pre with e | ⟨P, b, e⟩
    · exact absurd (hpre.1 e) hp0
    · have hb := hlast b (by rw [e]; simp)
      rw [hL, e, ← hb]; simp
  rw [sqi_of_held h hc i hown hmem (lag0 (by unfold sqiLag; unfold unlAt at h5; omega))]
  exact Or.inr hown

/-- The node after it. -/
theorem n5 {s : Sys n} (h : Inv s) {L : Nat → List Nat}
    (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c)) (i : Fin n)
    (h9 : unlAt (s.cpu i) 9) :
    s.g "sqi" ((s.cpu i).l "nx") = 0 ∨ ownsQ (s.cpu i) (s.g "sqi" ((s.cpu i).l "nx")) := by
  have hl := h.loc i
  have hm : unlMid (s.cpu i) := by unfold unlMid; exact Or.inr (Or.inr (Or.inr h9))
  have e : (view (s.cpu i)).pv = (s.cpu i).l "nx" := by simp [view, hm]
  obtain ⟨hmem, hown⟩ := pv_on h hh i (by rw [e]; exact hl.uN1 h9)
  rw [e] at hmem
  rw [sqi_of_held h hc i hown hmem (lag0 (by unfold sqiLag; unfold unlAt at h9; omega))]
  exact Or.inr hown

/-- A thread taken off its list: its index names that lock still, or
none. -/
theorem n6 {s : Sys n} {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c)))
    (i : Fin n) {x : String} (hp : pending (s.cpu i)) (hx : (s.cpu i).l x = (s.cpu i).l "ut")
    (hut : (s.cpu i).l "ut" ≠ 0) (hown : ownsQ (s.cpu i) ((s.cpu i).l "uq"))
    (hsq : ¬ sqWin (s.cpu i)) :
    s.g "sqi" ((s.cpu i).l x) = 0 ∨ ownsQ (s.cpu i) (s.g "sqi" ((s.cpu i).l x)) := by
  have hoff : (view (s.cpu i)).off = (s.cpu i).l "ut" := view_off_of (Or.inl hp)
  have hwq : (view (s.cpu i)).wq = (s.cpu i).l "uq" := by
    have : utWin (s.cpu i) := by unfold utWin; exact Or.inr (Or.inr (Or.inl hp))
    simp [view, hsq, this]
  have := hc.th.offSqi i (by rw [hoff]; exact hut)
  rw [hoff, hwq] at this
  rw [hx]
  rcases this with e | e
  · exact Or.inl e
  · rw [e]; exact Or.inr hown

/-- The thread a requeue is moving: its index names the old lock. -/
theorem n7 {g : Store} {c : Cpu} {x : String} (hl : LocOK c) (hg : GlobOK g c)
    (hp : 287 ≤ c.pc ∧ c.pc ≤ 303) (hx : c.l x = c.l "nc") :
    g "sqi" (c.l x) = 0 ∨ ownsQ c (g "sqi" (c.l x)) := by
  rw [hx, hg.mvSqi (Or.inr hp)]
  exact Or.inr (mover_owns hl (by omega) (Or.inl rfl))

/-- The thread whose channel a requeue rewrites: on the new lock's
list (`mvOn`, the clause this module added to the invariant). -/
theorem n8 {s : Sys n} (h : Inv s) {L : Nat → List Nat}
    (hc : Cross s.g L (fun c => view (s.cpu c))) (hh : ∀ c, HoldOK s.g L (s.cpu c)) (i : Fin n)
    (hp : 304 ≤ (s.cpu i).pc ∧ (s.cpu i).pc ≤ 306) :
    s.g "sqi" ((s.cpu i).l "nc") = 0 ∨ ownsQ (s.cpu i) (s.g "sqi" ((s.cpu i).l "nc")) := by
  have hown := mover_owns (h.loc i) (by omega) (x := (s.cpu i).l "j") (Or.inr rfl)
  rw [sqi_of_held h hc i hown ((hh i).mvOn hp) (lag0 (by unfold sqiLag; omega))]
  exact Or.inr hown

/-- A thread's list word is written by the holder of the lock its
index names, or while its index names none. -/
theorem node_owns {s : Sys n} (h : Inv s) (i : Fin n) {x : String}
    (hm : ((s.cpu i).pc, x) ∈ WN) :
    s.g "sqi" ((s.cpu i).l x) = 0 ∨ ownsQ (s.cpu i) (s.g "sqi" ((s.cpu i).l x)) := by
  obtain ⟨L, hc, hh⟩ := h.lists
  have hl := h.loc i
  have hg := h.glob i
  simp only [WN, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hm
  rcases hm with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ |
    ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ |
    ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ |
    ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ |
    ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ |
    ⟨hp, rfl⟩ | ⟨hp, rfl⟩
  · exact Or.inl (by rw [hl.wT (by omega)]; exact hg.sqiRun (Or.inl (by omega)))   -- 45
  · exact Or.inl (by rw [hl.wT (by omega)]; exact hg.sqiRun (Or.inl (by omega)))   -- 46
  · exact Or.inl (by rw [hl.wT (by omega)]; exact hg.sqiRun (Or.inl (by omega)))   -- 47
  · exact n2 hl hg (by unfold sqWin; omega) rfl (by unfold crit1; omega) (by omega)   -- 54
  · exact n2 hl hg (by unfold sqWin; omega) (hl.eW2 (by omega)) (by unfold crit1; omega)
      (by omega)   -- 71
  · exact n2 hl hg (by unfold sqWin; omega) (hl.eW2 (by omega)) (by unfold crit1; omega)
      (by omega)   -- 73
  · exact n3 h hc hh i (by unfold enqAt; omega)   -- 77
  · exact n4 h hc hh i (by unfold unlAt; omega)   -- 132
  · exact n5 h hc hh i (by unfold unlAt; omega)   -- 136
  · exact n6 hc i (by unfold pending; omega) rfl
      (by rw [hl.uD1b (by omega)]; exact hl.ncNZ (by omega))
      (by rw [hl.uD1a (by omega)]; exact own_i (by omega) (by unfold crit1; omega)) (by unfold sqWin; omega)   -- 137
  · exact n6 hc i (by unfold pending; omega) rfl
      (by rw [hl.uD1b (by omega)]; exact hl.ncNZ (by omega))
      (by rw [hl.uD1a (by omega)]; exact own_i (by omega) (by unfold crit1; omega)) (by unfold sqWin; omega)   -- 138
  · exact n6 hc i (by unfold pending; omega) (by rw [hl.dD1b (by omega), hl.uD1b (by omega)])
      (by rw [hl.uD1b (by omega)]; exact hl.ncNZ (by omega))
      (by rw [hl.uD1a (by omega)]; exact own_i (by omega) (by unfold crit1; omega)) (by unfold sqWin; omega)   -- 140
  · exact n4 h hc hh i (by unfold unlAt; omega)   -- 209
  · exact n5 h hc hh i (by unfold unlAt; omega)   -- 213
  · exact n6 hc i (by unfold pending; omega) rfl
      (by rw [hl.uD2b (by omega)]; exact hl.ncNZ (by omega))
      (by rw [hl.uD2a (by omega)]; exact mover_owns hl (by omega) (Or.inl rfl)) (by unfold sqWin; omega)   -- 214
  · exact n6 hc i (by unfold pending; omega) rfl
      (by rw [hl.uD2b (by omega)]; exact hl.ncNZ (by omega))
      (by rw [hl.uD2a (by omega)]; exact mover_owns hl (by omega) (Or.inl rfl)) (by unfold sqWin; omega)   -- 215
  · exact n6 hc i (by unfold pending; omega) (by rw [hl.dD2b (by omega), hl.uD2b (by omega)])
      (by rw [hl.uD2b (by omega)]; exact hl.ncNZ (by omega))
      (by rw [hl.uD2a (by omega)]; exact mover_owns hl (by omega) (Or.inl rfl)) (by unfold sqWin; omega)   -- 217
  · exact n4 h hc hh i (by unfold unlAt; omega)   -- 267
  · exact n5 h hc hh i (by unfold unlAt; omega)   -- 271
  · exact n6 hc i (by unfold pending; omega) rfl
      (by rw [hl.uD3b (by omega)]; exact hl.ncNZ (by omega))
      (by rw [hl.uD3a (by omega)]; exact mover_owns hl (by omega) (Or.inl rfl)) (by unfold sqWin; omega)   -- 272
  · exact n6 hc i (by unfold pending; omega) rfl
      (by rw [hl.uD3b (by omega)]; exact hl.ncNZ (by omega))
      (by rw [hl.uD3a (by omega)]; exact mover_owns hl (by omega) (Or.inl rfl)) (by unfold sqWin; omega)   -- 273
  · exact n6 hc i (by unfold pending; omega) (by rw [hl.dD3b (by omega), hl.uD3b (by omega)])
      (by rw [hl.uD3b (by omega)]; exact hl.ncNZ (by omega))
      (by rw [hl.uD3a (by omega)]; exact mover_owns hl (by omega) (Or.inl rfl)) (by unfold sqWin; omega)   -- 275
  · exact n4 h hc hh i (by unfold unlAt; omega)   -- 286
  · exact n5 h hc hh i (by unfold unlAt; omega)   -- 290
  · exact n7 hl hg (by omega) (hl.uMb (by omega))   -- 291
  · exact n7 hl hg (by omega) (hl.uMb (by omega))   -- 292
  · exact n7 hl hg (by omega) (hl.eM2 (by omega))   -- 295
  · exact n7 hl hg (by omega) (hl.eM2 (by omega))   -- 297
  · exact n3 h hc hh i (by unfold enqAt; omega)   -- 301
  · exact n7 hl hg (by omega) rfl   -- 303
  · exact n8 h hc hh i (by omega)   -- 305
  · exact n8 h hc hh i (by omega)   -- 306
  · exact n4 h hc hh i (by unfold unlAt; omega)   -- 344
  · exact n5 h hc hh i (by unfold unlAt; omega)   -- 348
  · exact n6 hc i (by unfold pending; omega) rfl
      (by rw [hl.uKb (by omega)]; have := hl.kT (by omega); omega)
      (by rw [hl.uKa (by omega)]; exact own_i (by omega) (by unfold crit1; omega)) (by unfold sqWin; omega)   -- 349
  · exact n6 hc i (by unfold pending; omega) rfl
      (by rw [hl.uKb (by omega)]; have := hl.kT (by omega); omega)
      (by rw [hl.uKa (by omega)]; exact own_i (by omega) (by unfold crit1; omega)) (by unfold sqWin; omega)   -- 350
  · exact n6 hc i (by unfold pending; omega) (hl.uKb (by omega)).symm
      (by rw [hl.uKb (by omega)]; have := hl.kT (by omega); omega)
      (by rw [hl.uKa (by omega)]; exact own_i (by omega) (by unfold crit1; omega)) (by unfold sqWin; omega)   -- 351

/-! ## What is loaded in a window is stable -/

/-- A thread on the requeue's first list names that lock. -/
theorem rq_sqi {s : Sys n} (h : Inv s) {L : Nat → List Nat}
    (hc : Cross s.g L (fun c => view (s.cpu c))) (k : Fin n) {τ : Nat}
    (hp : 238 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 299) (hτ : τ ∈ L ((s.cpu k).l "i")) :
    s.g "sqi" τ = (s.cpu k).l "lo" ∨ s.g "sqi" τ = (s.cpu k).l "hi" := by
  have hl := h.loc k
  rw [sqi_of_held h hc k (mover_owns hl (by omega) (Or.inl rfl)) hτ (lag0 (by unfold sqiLag; omega))]
  exact (lohi hl (by omega)).1

theorem load_stab {s : Sys n} (h : Inv s) (k : Fin n) {r : Ref} (hm : ((s.cpu k).pc, r) ∈ LD) :
    Stab s k r.name (r.eval (s.cpu k)) := by
  obtain ⟨L, hc, hh⟩ := h.lists
  have hl := h.loc k
  simp only [LD, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hm
  rcases hm with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ |
    ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩
  · exact Or.inl ⟨by rw [hp]; decide, rfl, rfl⟩
  · refine Or.inr ⟨by rw [hp]; decide, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    show (s.cpu k).l "nq" = _ ∨ (s.cpu k).l "nq" = _
    rw [hl.nq (Or.inr (Or.inr ⟨by omega, by omega⟩))]
    exact (lohi hl (by omega)).1
  · have hmem := ((hh k).scan (by unfold scanning; omega)).resolve_left (hl.scanNZ (by omega))
    exact Or.inr ⟨by rw [hp]; decide, Or.inr ⟨Or.inl rfl, rq_sqi h hc k (by omega) hmem⟩⟩
  · have hmem := ((hh k).scan (by unfold scanning; omega)).resolve_left (hl.scanNZ (by omega))
    exact Or.inr ⟨by rw [hp]; decide, Or.inr ⟨Or.inr (Or.inl rfl), rq_sqi h hc k (by omega) hmem⟩⟩
  · have hmem := ((hh k).scan (by unfold scanning; omega)).resolve_left (hl.scanNZ (by omega))
    exact Or.inr ⟨by rw [hp]; decide, Or.inr ⟨Or.inr (Or.inr (Or.inl rfl)), rq_sqi h hc k (by omega) hmem⟩⟩
  · have hmem := (hh k).unlA (by unfold unlPre unlAt; omega)
    rw [hl.uD3a (by omega)] at hmem
    exact Or.inr ⟨by rw [hp]; decide, Or.inr ⟨Or.inr (Or.inr (Or.inr rfl)), rq_sqi h hc k (by omega) hmem⟩⟩
  · have hmem := (hh k).unlA (by unfold unlPre unlAt; omega)
    rw [hl.uD3a (by omega)] at hmem
    exact Or.inr ⟨by rw [hp]; decide, Or.inr ⟨Or.inr (Or.inr (Or.inl rfl)), rq_sqi h hc k (by omega) hmem⟩⟩
  · have hmem := (hh k).unlA (by unfold unlPre unlAt; omega)
    rw [hl.uMa (by omega)] at hmem
    exact Or.inr ⟨by rw [hp]; decide, Or.inr ⟨Or.inr (Or.inr (Or.inr rfl)), rq_sqi h hc k (by omega) hmem⟩⟩
  · have hmem := (hh k).unlA (by unfold unlPre unlAt; omega)
    rw [hl.uMa (by omega)] at hmem
    exact Or.inr ⟨by rw [hp]; decide, Or.inr ⟨Or.inr (Or.inr (Or.inl rfl)), rq_sqi h hc k (by omega) hmem⟩⟩
  · refine Or.inr ⟨by rw [hp]; decide, Or.inl ⟨Or.inr rfl, ?_⟩⟩
    show (s.cpu k).l "eq" = _ ∨ (s.cpu k).l "eq" = _
    rw [hl.eM1 (by omega)]
    exact (lohi hl (by omega)).2

/-- A thread whose index names a lock `j` holds: no other CPU writes
its list words, the index included. -/
theorem not_writer {s : Sys n} (h : Inv s) {i j : Fin n} (hij : i ≠ j) {x : String} {q : Nat}
    (hm : ((s.cpu i).pc, x) ∈ WN) (hq : s.g "sqi" ((s.cpu i).l x) = q) (hown : ownsQ (s.cpu j) q) :
    False := by
  obtain ⟨L, hc, -⟩ := h.lists
  rcases node_owns h i hm with e0 | hk
  · have := (owns_range (h.loc j) hown).1
    omega
  · rw [hq] at hk
    exact hij (h.excl hc hk hown)

theorem stable (hn : n ≤ NTH) : Stable (n := n) prog (fun pc => Wsq pc = true) Stab where
  load := by
    intro s hr k x r hins hW
    exact load_stab (inv_reach hn hr) k (load_where hins hW)
  own := by
    intro s _ k v ins hins hW hdr w x hst
    have hs : ∀ a b, ins ≠ Instr.switch a b := fun a b hh => no_switch (hh ▸ hins)
    obtain ⟨ien, irq, hnsq⟩ := into hins hW hdr (step_pc_mem s k v hins hs)
    rcases hst with ⟨hen, hw, hx⟩ | ⟨hrq, h2⟩
    · obtain ⟨hpc, hdef⟩ := ien hen
      exact Or.inl ⟨hpc, hw, by rw [hx, step_keeps_local prog s k v hins hs hdef]⟩
    · obtain ⟨hpc, hd1, hd2⟩ := irq hrq
      have hg : ∀ y, (step prog s k v).g "sqi" y = s.g "sqi" y := fun y =>
        step_g_frame prog s k v hins (fun r hrf hrx => hnsq r hrf hrx.1.symm)
      rw [step_keeps_local prog s k v hins hs hd1, step_keeps_local prog s k v hins hs hd2] at h2
      simp only [hg] at h2
      exact Or.inr ⟨hpc, h2⟩
  other := by
    intro s hr k j v hjk w x hst
    have hi := inv_reach hn hr
    unfold Stab at hst ⊢
    rw [step_cpu_ne (prog := prog) s k j v hjk]
    rcases hst with h1 | ⟨hw, h2⟩
    · exact Or.inl h1
    · refine Or.inr ⟨hw, ?_⟩
      rcases h2 with h2 | ⟨hname, hsq⟩
      · exact Or.inl h2
      · refine Or.inr ⟨hname, ?_⟩
        have hg : (step prog s k v).g "sqi" x = s.g "sqi" x := by
          rcases hins : prog[(s.cpu k).pc]? with _ | ins
          · simp only [step, hins]
          · refine step_g_frame prog s k v hins (fun r hrf hrx => ?_)
            obtain ⟨y, hy, hidx⟩ := write_node hins hrf (by rw [← hrx.1]; rfl)
            have hev : r.eval (s.cpu k) = (s.cpu k).l y := by unfold Ref.eval; rw [hidx]; rfl
            obtain ⟨o1, o2⟩ := win_owns (hi.loc j) hw
            have hx : s.g "sqi" ((s.cpu k).l y) = s.g "sqi" x := by rw [← hev, ← hrx.2]
            rcases hsq with e | e
            · exact not_writer hi (Ne.symm hjk) hy (hx.trans e) o1
            · exact not_writer hi (Ne.symm hjk) hy (hx.trans e) o2
        rw [hg]; exact hsq
  apart := by
    intro s hr i j hij ins r hins hrf hst
    have hi := inv_reach hn hr
    obtain ⟨L, hc, -⟩ := hi.lists
    rcases hst with ⟨hen, hw, hx⟩ | ⟨hrq, h2⟩
    · obtain ⟨y, hy, hidx⟩ := write_ht hins hrf (Or.inr hw)
      have hev : r.eval (s.cpu i) = (s.cpu i).l y := by unfold Ref.eval; rw [hidx]; rfl
      have h1 := head_owns hi i hy
      rw [← hev, hx] at h1
      simp only [enW, decide_eq_true_eq] at hen
      have h2 := enq_owns (hi.loc j) (Or.inl (by unfold enqPre enqAt; omega))
      exact hij (hi.excl hc h1 h2)
    · obtain ⟨o1, o2⟩ := win_owns (hi.loc j) hrq
      rcases h2 with ⟨hw, hx⟩ | ⟨hw, hsq⟩
      · obtain ⟨y, hy, hidx⟩ := write_ht hins hrf hw
        have hev : r.eval (s.cpu i) = (s.cpu i).l y := by unfold Ref.eval; rw [hidx]; rfl
        have h1 := head_owns hi i hy
        rw [← hev] at h1
        rcases hx with e | e
        · rw [e] at h1; exact hij (hi.excl hc h1 o1)
        · rw [e] at h1; exact hij (hi.excl hc h1 o2)
      · obtain ⟨y, hy, hidx⟩ := write_node hins hrf (by
          rcases hw with e | e | e | e <;> simp [isNode, e])
        have hev : r.eval (s.cpu i) = (s.cpu i).l y := by unfold Ref.eval; rw [hidx]; rfl
        rw [hev] at hsq
        rcases hsq with e | e
        · exact not_writer hi hij hy e o1
        · exact not_writer hi hij hy e o2

/-! ## The theorems under TSO -/

section tso
variable {T : SysT n}

/-- Every TSO-reachable state has an SC-reachable drained view. -/
theorem sleepq_tso (hn : n ≤ NTH) (h : ReachT prog (initT n) T) : Reach prog (init n) T.view :=
  lag_view windows (stable hn) h

/-- A CPU outside the windows has nothing pending: in particular one
spinning for a lock, one that has released, and the sleeper. -/
theorem sleepq_buffers_tso (hn : n ≤ NTH) (h : ReachT prog (initT n) T) (j : Fin n)
    (hj : Wsq (T.cpu j).pc = false) : T.buf j = [] :=
  lag_tso_empty windows (stable hn) h j (by simp [hj])

/-- The lists are well formed, and a thread on one names its lock, with
the buffers drained. -/
theorem lists_ok_tso (hn : n ≤ NTH) (h : ReachT prog (initT n) T) :
    ∃ L : Nat → List Nat,
      (∀ q, 1 ≤ q → q ≤ NQ → Chain (Nxt T.view.g) (T.view.g "head" q) (L q) ∧ (L q).Nodup) ∧
      (∀ q q' τ, τ ∈ L q → τ ∈ L q' → q = q') ∧
      (∀ q τ, τ ∈ L q → T.view.g "sqi" τ = q ∨
        ∃ c, sqiLag (T.view.cpu c) ∧ (T.view.cpu c).l "ut" = τ ∧ (T.view.cpu c).l "j" = q) :=
  lists_ok hn (sleepq_tso hn h)

/-- The lists in memory, with the buffers as they are, are chains
without duplicates and pairwise disjoint: memory is always the memory
of an SC-reachable state. -/
theorem lists_mem_tso (hn : n ≤ NTH) (h : ReachT prog (initT n) T) :
    ∃ L : Nat → List Nat,
      (∀ q, 1 ≤ q → q ≤ NQ → Chain (Nxt T.g) (T.g "head" q) (L q) ∧ (L q).Nodup) ∧
      (∀ q q' τ, τ ∈ L q → τ ∈ L q' → q = q') := by
  obtain ⟨s, hr, hg, -, -⟩ := lag_tso_mem windows (stable hn) h
  obtain ⟨L, h1, h2, -⟩ := lists_ok hn hr
  exact ⟨L, by rw [← hg]; exact h1, h2⟩

/-- Every wake's compare-and-swap finds its thread BLOCKED. -/
theorem wake_blocked_tso (hn : n ≤ NTH) (h : ReachT prog (initT n) T) (c : Fin n) :
    ((T.view.cpu c).pc = 141 ∨ (T.view.cpu c).pc = 218 ∨ (T.view.cpu c).pc = 276 →
      T.view.g "state" ((T.view.cpu c).l "dt") = BLOCKED) ∧
    ((T.view.cpu c).pc = 352 → T.view.g "state" ((T.view.cpu c).l "kt") = BLOCKED) :=
  wake_blocked hn (sleepq_tso hn h) c

/-- A thread on a lock's list with its mark set has a kick in flight
for it. -/
theorem kick_in_flight_tso (hn : n ≤ NTH) (h : ReachT prog (initT n) T) {q τ : Nat} {l : List Nat}
    (hq : 1 ≤ q ∧ q ≤ NQ) (hl : Chain (Nxt T.view.g) (T.view.g "head" q) l) (hτ : τ ∈ l)
    (hm : T.view.g "mark" τ ≠ 0) :
    ∃ c, kicking (T.view.cpu c) ∧ (T.view.cpu c).l "kt" = τ :=
  kick_in_flight hn (sleepq_tso hn h) hq hl hτ hm

/-- A wait returns a reason. -/
theorem wait_reason_tso (hn : n ≤ NTH) (h : ReachT prog (initT n) T) (c : Fin n)
    (hp : (T.view.cpu c).pc = 92) : (T.view.cpu c).l "r" ≠ 0 :=
  wait_reason hn (sleepq_tso hn h) c hp

/-- One CPU at a time holds a sleep-queue lock. -/
theorem lock_excl_tso (hn : n ≤ NTH) (h : ReachT prog (initT n) T) {c c' : Fin n} {q : Nat}
    (h1 : ownsQ (T.view.cpu c) q) (h2 : ownsQ (T.view.cpu c') q) : c = c' :=
  lock_excl hn (sleepq_tso hn h) h1 h2

end tso

/-! No `sorry` beneath the theorems. -/

/-- info: 'Scheduler.Sleepq.sleepq_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sleepq_tso

/-- info: 'Scheduler.Sleepq.lists_mem_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lists_mem_tso

end Scheduler.Sleepq
