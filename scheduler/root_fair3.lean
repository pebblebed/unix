-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.root_live3

/-!
# scheduler/root_fair3.lean

The third family's twin of scheduler/root_fair2.lean (PLAN.md, X12b):
that module's statements and proofs over scheduler/whole3.lean's
program, the scheduler loop with the wake list's drain in batches, at
that program's pcs (scheduler/whole3_renum.py is the map), in
`Scheduler.Whole3`. What follows is that module's account with the
names and the pcs this family's: where it says "the second family" it
is this one that is meant, and where it says what the drain does
(that it takes its CPU's whole list and empties it), scheduler/
whole3_live.lean's header is the account that holds: a pass takes the
remainder or the list and makes at most a batch runnable.

the first root_fair.lean over the second family's program
(scheduler/whole3.lean, the loop over the doubly linked run queue;
PLAN.md, "In flight"): its statements and proofs at this program's
pcs, in `Scheduler.Whole3`.
The pop is followed here by the stores of the new head's `qprev` and
the thread's `qof`, so the pop's flag (`popFlag`) stands from pc 150
to the claim at 156.
What follows is that module's account, the pcs this program's.

Starvation freedom among peers (scheduler/INVARIANTS.md): a queued
thread is taken to run within a round of the root guarantee for each
thread ahead of it, while nothing outranks its level on its CPU. Of
the scheduler loop with its real run queue and wake list (`prog`,
scheduler/whole3.lean), on the schedules of scheduler/root_live3.lean.

The queue's discipline first, with no schedule assumed:

* `fifo_step`: what each step does to a FIFO. The pick's pop of FIFO
  `i` takes its head; every other step leaves `i` as it was or adds a
  thread at its tail. The queue invariant (scheduler/whole3_j.lean)
  keeps a witness and says what a step does to membership (`Qrel`);
  the order is read off the next state, whose FIFOs are the chains
  from its heads and no others (`JQ.unique`), against the lists
  scheduler/fifo.lean's store lemmas build.
* `leaves_by_pop`: a thread leaves a FIFO only by the pop that takes
  it, which is a pick about to claim it.

Then the bound. `Queued d pin lvl τ`: `τ` is on FIFO `lvl` of CPU
`d`'s pinned or stealable queue, and `Peers`: the queue's better
levels are empty and, for the stealable queue, the pinned queue is
empty, the pick serving it first.

* `peers_bounded`: with `p` threads ahead of `τ` (`pos`), while it is
  so queued the CPUs `d` waits on take at most `(p + 2) * (LIVE_MAX n
  TS + 1)` steps: a round of the root guarantee for each thread ahead,
  one for `τ`, and one for a claim under way when the count begins.
* `peers_fair`: `F` times as many steps of all CPUs under a scheduler
  that moves every CPU in every `F`.

How. Among peers the pop of the queue's round is of `τ`'s own FIFO
(`peers_pop`: the scan passes over empty levels only, `ScanOK`, and
`Peers` says the better ones are empty), so each of `d`'s claims
moves `τ` up one, as does a pop by a CPU that steals. The ranking is
a product: the threads ahead, times a round, plus the root
guarantee's ranking of the claim to come (`LMeas`). A pop lowers the
position while that ranking is still falling toward the claim, so
the pop is counted at the claim instead (`popFlag`), where the
ranking starts over.

What is not here. INVARIANTS.md's "Fairness", a bound on lag. It is
not a consequence of this discipline, which bounds a slice from above
only: a clock that runs fast, or a thread that yields before its
slice is up, gets less than a share and nothing here says by how
much. It needs a lower bound in the discipline and an account of the
steps each thread is given (PLAN.md, the proof backlog). Nor a thread
that something outranks: that it may wait for ever is by design.

## Of the loop before, with no limit (Linear PEB-726)

Since the pick is limited by level this module's theorems are of
scheduler/whole3.lean's loop under ONE MORE CLAUSE of the schedule's
discipline: the limit that loop chooses at its pick (pc 137, `choose
lw`) is the last level, 3 (scheduler/root_live3.lean, `sched`;
whole3_qv.lean's for the system with requeues). That clause is what
makes whole3 the old loop, whose pick scans every level; the
statements are word for word what they were. The kernel's loop is
scheduler/whole4.lean's, which computes the limit from its running
thread; its theorems are root_live4.lean's, whole4_prio.lean's and
the whole4_j family's, and nothing here is of it.
-/

set_option warningAsError true
-- The listing is 249 instructions: a simp that walks it to a pc needs more than the default depth.
set_option maxRecDepth 2000
set_option linter.unusedSimpArgs false

namespace Scheduler.Whole3
open Model Scheduler.Fifo

variable {n : Nat} {s : Sys n}

/-! ## The FIFOs, step by step -/

/-- The FIFOs are a function of the state: the chains from the heads. -/
theorem JQ.unique {Q Q' : Nat → List Nat} (h : JQ s Q) (h' : JQ s Q') : Q = Q' :=
  funext fun i => Chain.unique (R := Nx s.g) (fun _ _ _ h1 h2 => Nx_functional h1 h2)
    (h.qs.chain i) (h'.qs.chain i)

/-- **What a step does to a FIFO.** The pick's pop of FIFO `i` takes
its head; any other step leaves `i` as it was or adds a thread at its
tail. -/
theorem fifo_step {Q Q' : Nat → List Nat} {L : Lists n} (hG : Good s Q L) (k : Fin n) (v : Nat)
    (hJ' : JQ (step prog s k v) Q') (i : Nat) :
    (((s.cpu k).pc = 149 ∧ (s.cpu k).l "pi" = i) → Q i = (s.cpu k).l "next" :: Q' i) ∧
    (¬ ((s.cpu k).pc = 149 ∧ (s.cpu k).l "pi" = i) → Q' i = Q i ∨ ∃ x, Q' i = Q i ++ [x]) := by
  have hJ := hG.jq
  have hq := hJ.cpu k
  have huniq : ∀ Q'' : Nat → List Nat,
      (∀ j, Chain (Nx (step prog s k v).g) ((step prog s k v).g "qhead" j) (Q'' j)) →
      Q' i = Q'' i :=
    fun Q'' hc => Chain.unique (R := Nx (step prog s k v).g)
      (fun _ _ _ h1 h2 => Nx_functional h1 h2) (hJ'.qs.chain i) (hc i)
  by_cases hH : (s.cpu k).pc = 51 ∨ (s.cpu k).pc = 100 ∨ (s.cpu k).pc = 226
  · -- the insert into an empty FIFO
    have hfk := hG.fq k (by unfold siteWin; omega)
    have hQe : Q ((s.cpu k).l "ei") = [] := hJ.qs.head_zero (hq.hd0 (by omega))
    have hg : (step prog s k v).g = s.g.set "qhead" ((s.cpu k).l "ei") ((s.cpu k).l "et") := by
      rcases hH with hp | hp | hp <;> step_simp hp prog_eq with [progL]
    have hqs := hJ.qs.headStore (i := (s.cpu k).l "ei") (hq.nx0 (by omega)) hfk.1 hfk.2.1
    have e := huniq _ (fun j => by rw [hg]; exact hqs.chain j)
    refine ⟨fun h => by omega, fun _ => ?_⟩
    by_cases hi : i = (s.cpu k).l "ei"
    · refine Or.inr ⟨(s.cpu k).l "et", ?_⟩
      rw [e, hi, upd_same, hQe]; rfl
    · exact Or.inl (by rw [e, upd_ne _ _ _ _ hi])
  by_cases hT : (s.cpu k).pc = 55 ∨ (s.cpu k).pc = 104 ∨ (s.cpu k).pc = 230
  · -- the insert at the tail
    have hfk := hG.fq k (by unfold siteWin; omega)
    have hcr := hq.cr_ei (by omega)
    obtain ⟨L0, hL⟩ := hJ.qs.head_ne (hq.hdN (by omega))
    obtain ⟨a, ha⟩ := getLast?_of_ne_nil (L := Q ((s.cpu k).l "ei")) (by rw [hL]; simp)
    have hns : ¬ ∃ c, stale (s.cpu c) ((s.cpu k).l "ei") := by
      rintro ⟨c, hc⟩
      by_cases hck : c = k
      · subst hck; unfold stale at hc; omega
      · have hcc := (hJ.cpu c).cr_ei (by unfold stale at hc; omega)
        rw [hc.1] at hcc
        exact hJ.cr_ne hck hcc hcr rfl
    have hel : (s.cpu k).l "el" = a := by rw [hq.el (by omega)]; exact hJ.qs.tail _ a ha hns
    have hg : (step prog s k v).g = s.g.set "qnext" a ((s.cpu k).l "et") := by
      rw [← hel]
      rcases hT with hp | hp | hp <;> step_simp hp prog_eq with [progL]
    have hqs := hJ.qs.tailLink ha (hq.nx0 (by omega)) hfk.1 hfk.2.1
    have e := huniq _ (fun j => by rw [hg]; exact hqs.chain j)
    refine ⟨fun h => by omega, fun _ => ?_⟩
    by_cases hi : i = (s.cpu k).l "ei"
    · refine Or.inr ⟨(s.cpu k).l "et", ?_⟩
      rw [e, hi, upd_same]
    · exact Or.inl (by rw [e, upd_ne _ _ _ _ hi])
  by_cases hP : (s.cpu k).pc = 149
  · -- the pop
    have hfn := hq.fnd (Or.inr (Or.inr hP))
    obtain ⟨L0, hL⟩ := hJ.qs.head_ne (i := (s.cpu k).l "pi") (by rw [hfn.2.2.2.2]; exact hfn.1)
    rw [hfn.2.2.2.2] at hL
    have hg : (step prog s k v).g =
        s.g.set "qhead" ((s.cpu k).l "pi") (s.g "qnext" ((s.cpu k).l "next")) := by
      rw [← hq.nx hP]
      step_simp hP prog_eq with [progL]
    have hqs := hJ.qs.pop (i := (s.cpu k).l "pi") hfn.2.2.2.2 hfn.1
    have e := huniq _ (fun j => by rw [hg]; exact hqs.chain j)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [e, ← h.2, upd_same, hL]; rfl
    · have hi : i ≠ (s.cpu k).l "pi" := fun e' => h ⟨hP, e'.symm⟩
      exact Or.inl (by rw [e, upd_ne _ _ _ _ hi])
  · -- every other step leaves the FIFOs as they were
    obtain ⟨Q'', hJ'', hrel⟩ := JQ_step hJ hG.fq k v
    unfold Qrel at hrel
    simp only [show ¬ ((s.cpu k).pc = 51 ∨ (s.cpu k).pc = 55 ∨ (s.cpu k).pc = 100 ∨
      (s.cpu k).pc = 104 ∨ (s.cpu k).pc = 226 ∨ (s.cpu k).pc = 230) from by omega, hP,
      ↓reduceIte] at hrel
    have := hJ'.unique hJ''
    refine ⟨fun h => absurd h.1 hP, fun _ => Or.inl ?_⟩
    rw [this, hrel]

/-- A thread leaves a FIFO only by the pop that takes it. -/
theorem leaves_by_pop {Q Q' : Nat → List Nat} {L : Lists n} (hG : Good s Q L) (k : Fin n)
    (v : Nat) (hJ' : JQ (step prog s k v) Q') (i τ : Nat) (hτ : τ ∈ Q i) (hτ' : τ ∉ Q' i) :
    (s.cpu k).pc = 149 ∧ (s.cpu k).l "pi" = i ∧ (s.cpu k).l "next" = τ := by
  have hfs := fifo_step hG k v hJ' i
  by_cases hp : (s.cpu k).pc = 149 ∧ (s.cpu k).l "pi" = i
  · have e := hfs.1 hp
    rw [e] at hτ
    rcases List.mem_cons.1 hτ with h | h
    · exact ⟨hp.1, hp.2, h.symm⟩
    · exact absurd h hτ'
  · rcases hfs.2 hp with e | ⟨x, e⟩
    · exact absurd (e ▸ hτ) hτ'
    · exact absurd (by rw [e]; exact List.mem_append.2 (Or.inl hτ)) hτ'

/-! ## Position -/

/-- The threads ahead of `τ` in a FIFO. -/
def pos (τ : Nat) : List Nat → Nat
  | [] => 0
  | x :: L => if x = τ then 0 else pos τ L + 1

theorem pos_cons {τ x : Nat} {L : List Nat} (h : x ≠ τ) : pos τ (x :: L) = pos τ L + 1 := by
  simp [pos, h]

theorem pos_append {τ : Nat} (x : Nat) : ∀ {L : List Nat}, τ ∈ L → pos τ (L ++ [x]) = pos τ L
  | [], h => by simp at h
  | y :: L, h => by
    by_cases e : y = τ
    · simp [pos, e]
    · have hm : τ ∈ L := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm e
        · exact h
      simp [pos, e, pos_append x hm]

/-! ## Peers -/

/-- Nothing outranks the threads of level `lvl` on the queue: its
better levels are empty, and, for the stealable queue, so is the
CPU's pinned queue, which the pick serves first. -/
def Peers (d : Fin n) (pin : Bool) (lvl : Nat) (s : Sys n) : Prop :=
  (∀ j, j < lvl → s.g "qhead" (qOf d pin * 4 + j) = 0) ∧
  (pin = false → ∀ j, j < 4 → s.g "qhead" ((d.val + 8) * 4 + j) = 0)

/-- The goal pending: `τ` is on its FIFO, among peers. -/
def Queued (d : Fin n) (pin : Bool) (lvl τ : Nat) (s : Sys n) : Prop :=
  (∃ Q, JQ s Q ∧ τ ∈ Q (qOf d pin * 4 + lvl)) ∧ Peers d pin lvl s

instance (pin : Bool) (c : Cpu) : Decidable (willClaim pin c) := by
  unfold willClaim; infer_instance

/-- `d` has popped in the queue's round and is on its way to the
claim: the pop is counted when the claim is made. -/
def popFlag (pin : Bool) (c : Cpu) : Nat :=
  if 150 ≤ c.pc ∧ c.pc ≤ 156 ∧ c.l "next" ≠ 0 ∧ willClaim pin c then 1 else 0

/-- Among peers, the pop of the queue's round is of `τ`'s FIFO. -/
theorem peers_pop {Q : Nat → List Nat} (hJ : JQ s Q) (d : Fin n) (pin : Bool) (lvl τ : Nat)
    (hlvl : lvl < 4) (hid : (s.cpu d).id = d.val) (hpk : PickOK (s.cpu d))
    (hsc : ScanOK s.g (s.cpu d)) (hτ : τ ∈ Q (qOf d pin * 4 + lvl)) (hP : Peers d pin lvl s)
    (hp : (s.cpu d).pc = 149) (hA : willClaim pin (s.cpu d)) :
    (s.cpu d).l "pi" = qOf d pin * 4 + lvl := by
  have hf := (hJ.cpu d).fnd (Or.inr (Or.inr hp))
  obtain ⟨hnz, -, hl4, hpi, hhd⟩ := hf
  have hq0 := hpk.q0 (by omega)
  have hq1 := hpk.q1 (Or.inl (by omega))
  have hne : s.g "qhead" (qOf d pin * 4 + lvl) ≠ 0 := fun h0 => by
    have := hJ.qs.head_zero h0
    rw [this] at hτ; simp at hτ
  have hql : (s.cpu d).l "q" = qOf d pin := by
    unfold willClaim at hA
    rcases hA with hA | ⟨-, -, -, hA⟩
    · omega
    · rcases hA with ⟨h1, h2, -⟩ | ⟨h1, h2⟩
      · subst h1; rw [hq0 (Or.inr h2), hid]; rfl
      · subst h1
        rcases h2 with h2 | ⟨h2, -⟩
        · exfalso
          have := hP.2 rfl ((s.cpu d).l "lvl") hl4
          rw [hpi, hq0 (Or.inr h2), hid] at hhd
          exact hnz (hhd ▸ this)
        · rw [hq1 h2, hid]; rfl
  have hemp := hsc.emp
  simp [low, hp] at hemp
  have h1 : ¬ lvl < (s.cpu d).l "lvl" := fun h => by
    have := hemp lvl hlvl h
    rw [hql] at this
    exact hne this
  have h2 : ¬ (s.cpu d).l "lvl" < lvl := fun h => by
    have := hP.1 _ h
    rw [hpi, hql] at hhd
    exact hnz (hhd ▸ this)
  rw [hpi, hql, show (s.cpu d).l "lvl" = lvl from by omega]

/-- Inside the pick, with the same round, the queue's round is ahead
at one pc if at another. -/
theorem will_pick {pin : Bool} {c c' : Cpu} (h1 : 129 ≤ c.pc ∧ c.pc ≤ 156)
    (h2 : 129 ≤ c'.pc ∧ c'.pc ≤ 156) (hr : c'.l "rnd" = c.l "rnd") (h : willClaim pin c') :
    willClaim pin c := by
  unfold willClaim at h ⊢
  rcases h with h | ⟨-, -, -, h⟩
  · omega
  · refine Or.inr ⟨by omega, by omega, Or.inl h1, ?_⟩
    rw [hr] at h
    rcases h with ⟨a, b, -⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a, b, h1.2⟩
    · refine Or.inr ⟨a, ?_⟩
      rcases b with b | ⟨b, -⟩
      · exact Or.inl b
      · exact Or.inr ⟨b, Or.inl h1.2⟩

/-- Outside the pop and the pcs after it no step lands on the way to the
claim. -/
def chkFlag (p : Nat) (ins : Instr) : Bool :=
  ins.plain && (ins.succs p).all (fun q => !(decide (150 ≤ q) && decide (q ≤ 156)))

def flagPcs : List Nat :=
  (List.range 249).filter (fun p => p != 28 && p != 192 && p != 147 && p != 149 &&
    !(decide (150 ≤ p) && decide (p ≤ 155)))

set_option maxRecDepth 100000 in
theorem tblFlag : allAt chkFlag flagPcs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem coverFlag : ∀ p, p < 249 →
    p ∈ flagPcs ∨ p = 28 ∨ p = 192 ∨ p = 147 ∨ p = 149 ∨ (150 ≤ p ∧ p ≤ 154) ∨ p = 155 := by
  decide +kernel

/-- A step of `d` sets the flag only at the pop of the queue's round. -/
theorem flag_own {Q : Nat → List Nat} {L : Lists n} (hG : Good s Q L) (d : Fin n) (v : Nat)
    (pin : Bool) (hlt : (s.cpu d).pc < 249)
    (h1 : popFlag pin ((step prog s d v).cpu d) = 1) :
    ((s.cpu d).pc = 149 ∧ willClaim pin (s.cpu d)) ∨ popFlag pin (s.cpu d) = 1 := by
  have hf : 150 ≤ ((step prog s d v).cpu d).pc ∧ ((step prog s d v).cpu d).pc ≤ 156 ∧
      ((step prog s d v).cpu d).l "next" ≠ 0 ∧ willClaim pin ((step prog s d v).cpu d) := by
    apply Classical.byContradiction
    intro hn
    simp [popFlag, hn] at h1
  obtain ⟨f1, f2, f3, f4⟩ := hf
  rcases coverFlag _ hlt with hm | hp | hp | hp | hp | hp | hp
  · obtain ⟨ins, hins, hchk⟩ := allAt_mem tblFlag hm
    simp only [chkFlag, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not] at hchk
    have := hchk.2 _ (step_pc_succs (v := v) hins hchk.1)
    omega
  · have : ((step prog s d v).cpu d).pc = 29 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    omega
  · have := hG.land d v hp; omega
  · -- 147: on to the claim only with nothing found
    exfalso
    by_cases hc : (s.cpu d).l "next" = 0
    · have : ((step prog s d v).cpu d).l "next" = 0 := by
        step_simp hp prog_eq with [progL]; simp [upd_apply, hc]
      exact f3 this
    · have : ((step prog s d v).cpu d).pc = 148 := by
        step_simp hp prog_eq with [progL]; simp [upd_apply, hp, hc]
      omega
  · -- 149: the pop
    have e1 : ((step prog s d v).cpu d).pc = 150 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    have e2 : ((step prog s d v).cpu d).l "rnd" = (s.cpu d).l "rnd" := by
      step_simp hp prog_eq with [progL]; simp [upd_apply]
    exact Or.inl ⟨hp, will_pick (by omega) (by omega) e2 f4⟩
  · -- 150 to 154: the new head's `qprev`, the thread's `qof`, the jump
    have e2 : ((step prog s d v).cpu d).l "rnd" = (s.cpu d).l "rnd" ∧
        ((step prog s d v).cpu d).l "next" = (s.cpu d).l "next" := by
      have hq : (s.cpu d).pc = 150 ∨ (s.cpu d).pc = 151 ∨ (s.cpu d).pc = 152 ∨
          (s.cpu d).pc = 153 ∨ (s.cpu d).pc = 154 := by omega
      rcases hq with hq | hq | hq | hq | hq
      · by_cases hc : (s.cpu d).l "nx" = 0
        · step_simp hq prog_eq with [progL]; simp [upd_apply, hc]
        · step_simp hq prog_eq with [progL]; simp [upd_apply, hc]
      · step_simp hq prog_eq with [progL]; simp [upd_apply]
      · step_simp hq prog_eq with [progL]; simp [upd_apply]
      · step_simp hq prog_eq with [progL]; simp [upd_apply]
      · step_simp hq prog_eq with [progL]; simp [upd_apply]
    refine Or.inr ?_
    have hw := will_pick (c := s.cpu d) (by omega) (by omega) e2.1 f4
    have hn : (s.cpu d).l "next" ≠ 0 := e2.2 ▸ f3
    have hp1 : 150 ≤ (s.cpu d).pc := hp.1
    have hp2 : (s.cpu d).pc ≤ 156 := by omega
    simp [popFlag, hp1, hp2, hn, hw]
  · have e2 : ((step prog s d v).cpu d).l "rnd" = (s.cpu d).l "rnd" ∧
        ((step prog s d v).cpu d).l "next" = (s.cpu d).l "next" := by
      by_cases hc : (s.cpu d).l "next" = 0
      · step_simp hp prog_eq with [progL]; simp [upd_apply, hc]
      · step_simp hp prog_eq with [progL]; simp [upd_apply, hc]
    refine Or.inr ?_
    have hw := will_pick (c := s.cpu d) (by omega) (by omega) e2.1 f4
    have hn : (s.cpu d).l "next" ≠ 0 := e2.2 ▸ f3
    simp [popFlag, hp, hn, hw]

theorem popFlag_le (pin : Bool) (c : Cpu) : popFlag pin c ≤ 1 := by
  unfold popFlag; split <;> omega

/-! ## The ranking

A slice for each thread ahead, and the claim under way. -/

/-- `R` is the ranking of "`τ` is taken off its FIFO": the threads
ahead of it, and the pop being claimed if there is one, a round of the
root guarantee each (`LIVE_MAX n TS + 1`), and the root guarantee's
own ranking for the claim to come. -/
def FMeas (TS : Nat) (d : Fin n) (pin : Bool) (lvl τ : Nat) (m : Clock n) (s : Sys n)
    (R : Nat) : Prop :=
  ∃ Q r, JQ s Q ∧ LMeas TS d pin m s r ∧ r ≤ LIVE_MAX n TS ∧
    R = (pos τ (Q (qOf d pin * 4 + lvl)) + popFlag pin (s.cpu d)) * (LIVE_MAX n TS + 1) + r

theorem fair_ranked (hn : n ≤ Scheduler.Loop.NCPU) (TS : Nat) (m0 : Clock n) (d : Fin n)
    (pin : Bool) (lvl : Nat) (hlvl : lvl < 4) (τ : Nat) :
    PRanked prog (sched TS) m0 (init n) (Queued d pin lvl τ) (Aw d) (FMeas TS d pin lvl τ) where
  pos := by
    intro m s R hr _ hm
    obtain ⟨Q, r, -, hL, -, e⟩ := hm
    have := lmeas_pos hn hr.reach hL
    omega
  step := by
    intro m m' s R k v hr hP hm hok hnx hP'
    have hR := hr.reach
    obtain ⟨Q, r, hJ, hL, hrle, e⟩ := hm
    obtain ⟨Q0, L, hG⟩ := good_reach hn hR
    have hQ0 : Q0 = Q := hG.jq.unique hJ
    subst hQ0
    obtain ⟨⟨Qa, hJa, hτ⟩, hPe⟩ := hP
    have hQa : Qa = Q0 := hJa.unique hJ
    subst hQa
    obtain ⟨⟨Q', hJ', hτ'⟩, -⟩ := hP'
    have hne : s.g "qhead" (qOf d pin * 4 + lvl) ≠ 0 := fun h0 => by
      have := hJ.qs.head_zero h0
      rw [this] at hτ; simp at hτ
    have hB : Busy (qOf d pin) s := ⟨lvl, hlvl, hne⟩
    have hfs := fifo_step hG k v hJ' (qOf d pin * 4 + lvl)
    -- the position: a pop of the FIFO lowers it, nothing raises it
    have hpop : ((s.cpu k).pc = 149 ∧ (s.cpu k).l "pi" = qOf d pin * 4 + lvl) →
        pos τ (Qa (qOf d pin * 4 + lvl)) = pos τ (Q' (qOf d pin * 4 + lvl)) + 1 := by
      intro h
      have e1 := hfs.1 h
      have hnd := hJ.qs.nodup (qOf d pin * 4 + lvl)
      rw [e1] at hnd
      have hx : (s.cpu k).l "next" ≠ τ := fun e2 => (List.nodup_cons.1 hnd).1 (e2 ▸ hτ')
      rw [e1, pos_cons hx]
    have hnp : ¬ ((s.cpu k).pc = 149 ∧ (s.cpu k).l "pi" = qOf d pin * 4 + lvl) →
        pos τ (Q' (qOf d pin * 4 + lvl)) = pos τ (Qa (qOf d pin * 4 + lvl)) := by
      intro h
      rcases hfs.2 h with e1 | ⟨x, e1⟩
      · rw [e1]
      · rw [e1, pos_append x hτ]
    have hple : pos τ (Q' (qOf d pin * 4 + lvl)) ≤ pos τ (Qa (qOf d pin * 4 + lvl)) := by
      by_cases h : (s.cpu k).pc = 149 ∧ (s.cpu k).l "pi" = qOf d pin * 4 + lvl
      · have := hpop h; omega
      · have := hnp h; omega
    rcases lmeas_step hn hr k v hok hnx hB hL with ⟨hkd, h144, hA, hc⟩ | ⟨r', hL', hle, hlt⟩
    · -- the claim: the pop is counted, and the next round begins
      subst hkd
      obtain ⟨r2, hL2, hr2, -⟩ := lmeas_reach hn k pin (hr.next k v hok hnx)
      have hnz := (hJ.cpu k).nz (by omega)
      have hf1 : popFlag pin (s.cpu k) = 1 := by simp [popFlag, h144, hnz, hA]
      have hf0 : popFlag pin ((step prog s k v).cpu k) = 0 := by simp [popFlag, hc.1]
      have hmul : (pos τ (Q' (qOf k pin * 4 + lvl)) + 0) * (LIVE_MAX n TS + 1) + (LIVE_MAX n TS + 1) ≤
          (pos τ (Qa (qOf k pin * 4 + lvl)) + 1) * (LIVE_MAX n TS + 1) := by
        have := Nat.mul_le_mul_right (LIVE_MAX n TS + 1)
          (show pos τ (Q' (qOf k pin * 4 + lvl)) + 0 + 1 ≤ pos τ (Qa (qOf k pin * 4 + lvl)) + 1
            from by omega)
        rw [Nat.succ_mul] at this
        exact this
      refine ⟨_, ⟨Q', r2, hJ', hL2, hr2, rfl⟩, ?_⟩
      rw [hf0, e, hf1]
      refine lt_both ?_
      omega
    · -- any other step: the count does not grow, and the claim's ranking falls
      have hcnt : pos τ (Q' (qOf d pin * 4 + lvl)) + popFlag pin ((step prog s k v).cpu d) ≤
          pos τ (Qa (qOf d pin * 4 + lvl)) + popFlag pin (s.cpu d) := by
        by_cases hkd : k = d
        · subst hkd
          have hfl := popFlag_le pin ((step prog s k v).cpu k)
          by_cases hf' : popFlag pin ((step prog s k v).cpu k) = 1
          · rcases flag_own hG k v pin (pc_lt hn hR k) hf' with ⟨h141, hA⟩ | hf
            · have hpi := peers_pop hJ k pin lvl τ hlvl (id_reach hR k) (pick_reach hn hr k)
                (scan_reach hn hR k) hτ hPe h141 hA
              have := hpop ⟨h141, hpi⟩
              omega
            · omega
          · omega
        · rw [step_cpu_other prog s k d v (Ne.symm hkd)]; omega
      have hmul := Nat.mul_le_mul_right (LIVE_MAX n TS + 1) hcnt
      have hrle' : r' ≤ LIVE_MAX n TS := Nat.le_trans hle hrle
      refine ⟨_, ⟨Q', r', hJ', hL', hrle', rfl⟩, ?_, fun ha => ?_⟩
      · rw [e]; omega
      · have := hlt ha; rw [e]; omega

/-! ## The theorems -/

/-- **Starvation freedom among peers.** On the schedules of the root
guarantee: a thread `τ` on a FIFO of CPU `d`, with `p` threads ahead
of it, while nothing outranks its level on that CPU (the queue's
better levels empty and, for the stealable queue, the pinned queue
empty). While it stays there the CPUs `d` waits on take at most `(p +
2) * (LIVE_MAX n TS + 1)` steps between them: a round of the root
guarantee for each thread ahead, for `τ` itself, and for a claim under
way. It leaves only by a pick's pop that takes it (`leaves_by_pop`),
whose claim makes it RUNNING (`claimed_running`). -/
theorem peers_bounded (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) (pin : Bool) (lvl : Nat)
    (hlvl : lvl < 4) (τ : Nat) {TS : Nat} {m0 m : Clock n}
    (hr : PReach prog (sched TS) m0 (init n) m s) {Q : Nat → List Nat} (hJ : JQ s Q)
    {σ : Trace n} {c : Nat} (hd : Paced prog (sched TS) m s σ)
    (ha : Awaited prog (Queued d pin lvl τ) (Aw d) s σ c) :
    c ≤ (pos τ (Q (qOf d pin * 4 + lvl)) + 2) * (LIVE_MAX n TS + 1) := by
  obtain ⟨r, hL, hrle, -⟩ := lmeas_reach hn d pin hr
  have hb := (fair_ranked hn TS m0 d pin lvl hlvl τ).bound hr ⟨Q, r, hJ, hL, hrle, rfl⟩ hd ha
  have hfl := popFlag_le pin (s.cpu d)
  have hmul := Nat.mul_le_mul_right (LIVE_MAX n TS + 1)
    (show pos τ (Q (qOf d pin * 4 + lvl)) + popFlag pin (s.cpu d) + 1 ≤
      pos τ (Q (qOf d pin * 4 + lvl)) + 2 from by omega)
  rw [Nat.succ_mul] at hmul
  omega

/-- **Under a scheduler.** If every CPU moves in every `F` consecutive
steps, then within `F` times that many steps `τ` is off its FIFO, or
something outranks it. -/
theorem peers_fair (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) (pin : Bool) (lvl : Nat)
    (hlvl : lvl < 4) (τ : Nat) {TS F : Nat} {m0 m : Clock n}
    (hr : PReach prog (sched TS) m0 (init n) m s) {Q : Nat → List Nat} (hJ : JQ s Q)
    (hP : Queued d pin lvl τ s) {σ : Trace n} (hd : Paced prog (sched TS) m s σ) (hF : Fair F σ)
    (hlen : F * ((pos τ (Q (qOf d pin * 4 + lvl)) + 2) * (LIVE_MAX n TS + 1)) ≤ σ.length) :
    ∃ τ' ρ, σ = τ' ++ ρ ∧ ¬ Queued d pin lvl τ (runTrace prog s τ') := by
  obtain ⟨r, hL, hrle, -⟩ := lmeas_reach hn d pin hr
  have hfl := popFlag_le pin (s.cpu d)
  have hmul := Nat.mul_le_mul_right (LIVE_MAX n TS + 1)
    (show pos τ (Q (qOf d pin * 4 + lvl)) + popFlag pin (s.cpu d) + 1 ≤
      pos τ (Q (qOf d pin * 4 + lvl)) + 2 from by omega)
  rw [Nat.succ_mul] at hmul
  exact (fair_ranked hn TS m0 d pin lvl hlvl τ).fair_exit (waits_of hn d _) _ m s σ hr hP
    ⟨Q, r, hJ, hL, hrle, rfl⟩ hd hF
    (Nat.le_trans (Nat.mul_le_mul_left F (by omega)) hlen)

/-! No `sorry` beneath the theorems. -/

/-- info: 'Scheduler.Whole3.fifo_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fifo_step

/-- info: 'Scheduler.Whole3.leaves_by_pop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leaves_by_pop

/-- info: 'Scheduler.Whole3.peers_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms peers_bounded

/-- info: 'Scheduler.Whole3.peers_fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms peers_fair

end Scheduler.Whole3
