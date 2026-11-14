-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.life2_thm
import threads.life2_queue

/-!
# threads/life2_tso_prog.lean

The comparison program for threads/life2.lean's program under
x86-TSO (PLAN.md, S4's grain (6)), and its invariants under
sequential consistency.

## Why a second program

model/Switch.lean carries a program's sequentially consistent
theorems to x86-TSO when every plain load made with stores pending
is of a word no other CPU writes meanwhile. Two loads of life2.lean's
program are not:

* 34, the reaper's read of a zombie's state. The reaper has just
  stored the list it took as `reaping` (30), a plain store, and that
  store may be pending; the zombie's last CPU publishes it BLOCKED by
  a plain store of its own (390) meanwhile. The store of `reaping` is
  read by nobody but the holder of `reap_busy`, so nothing is lost by
  taking it as made at once; the bridge has no such store.
* 154, thread_exit's first read of `zombies`. The exiting thread's
  CPU may have sched_finish's stores pending (the thread it switched
  from, published BLOCKED) and a reaper's exchange or another exit's
  compare-and-swap changes `zombies` before they drain. With a
  waker's read of that thread's state on the other side this is the
  store-buffering shape: both reads can be of the old values, which
  no interleaving gives. The read's value is only proposed to a
  compare-and-swap, so the program is right whatever it returns.

threads/life2_sim.py's `tso` mode counts both on executions (and no
other load).

`prog` here is life2.lean's with three instructions changed, and is
what x86-TSO runs of life2.lean's program are runs of
(threads/life2_tso.lean):

* 30 and 37, the two stores of `reaping`, are exchanges, into a local
  that already holds what the exchange returns (`hv`, zero there as
  `reaping` is; `rz`, the head of `reaping`): a store made at once;
* 154 is a read of any value below 13 (`choose`).

## What is proved

Under sequential consistency, of every state `prog` reaches, any
number of CPUs up to NCPU: it projects to a state scheduler/
whole2.lean's program reaches (`rel_reach`), so the scheduler's facts
hold (`sch2`, `sched`); and the lifetime invariant, the token and the
cache's lock hold (`inv_reach`). At 30 and 37 the step is life2.lean's
own (`step_30`, `step_37`: the exchange returns what the local
holds, by the invariants); at 154 each invariant is kept whatever
is read (`s154`, and the token's and the lock's tables); everywhere
else the instruction is the same (`step_same`).

threads/life2_tso_thm.lean has life2_thm.lean's and life2_queue.lean's
theorems of this program.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Threads.Life2.P2
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)
open Scheduler.Loop (NCPU isWorker)
open Threads.Life (Key PcK LL Priv Lists readW readL gR holdK takeK detK preK seenK nx)

variable {n : Nat} {s : Sys n} {k : Fin n} {v : Nat}

/-! ## The program -/

/-- The store of `reaping` at 30, made at once. -/
def i30 : Instr := .xchg "hv" (Ref.scalar "reaping") (.var "rz")
/-- The store of `reaping` at 37, made at once. -/
def i37 : Instr := .xchg "rz" (Ref.scalar "reaping") (.var "rn")
/-- thread_exit's first read of `zombies`, of any value. -/
def i154 : Instr := .choose "xold" (.lit 13)

/-- threads/life2.lean's program with the two stores of `reaping`
made at once and thread_exit's first read of `zombies` a read of any
value below 13. -/
def prog : List Instr := ((Life2.progL.set 30 i30).set 37 i37).set 154 i154

theorem prog_length : prog.length = 400 := by
  simp only [prog, List.length_set]; exact Life2.prog_eq ▸ Life2.prog_length

theorem prog_none {p : Nat} (h : 400 ≤ p) : prog[p]? = none := by
  apply List.getElem?_eq_none; rw [prog_length]; exact h

/-- Everywhere else the instruction is life2.lean's. -/
theorem at_same {p : Nat} (h30 : p ≠ 30) (h37 : p ≠ 37) (h154 : p ≠ 154) :
    prog[p]? = Life2.prog[p]? := by
  rw [Life2.prog_eq]; unfold prog
  rw [List.getElem?_set_ne (Ne.symm h154), List.getElem?_set_ne (Ne.symm h37),
    List.getElem?_set_ne (Ne.symm h30)]

theorem at_30 : prog[30]? = some i30 := by unfold prog; rfl
theorem at_37 : prog[37]? = some i37 := by unfold prog; rfl
theorem at_154 : prog[154]? = some i154 := by unfold prog; rfl

/-! ## Its steps against life2.lean's -/

/-- Away from the three instructions a step is life2.lean's. -/
theorem step_same (h30 : (s.cpu k).pc ≠ 30) (h37 : (s.cpu k).pc ≠ 37)
    (h154 : (s.cpu k).pc ≠ 154) : step prog s k v = step Life2.prog s k v := by
  unfold step; rw [at_same h30 h37 h154]

/-- An exchange into a local that holds the word's value is the
store. -/
theorem exec_xchg_store (g : Store) (c : Cpu) (v : Nat) (x : String) (r : Ref) (e : Expr)
    (h : g r.name (r.eval c) = c.l x) :
    execInstr g c v (.xchg x r e) = execInstr g c v (.store r e) := by
  simp only [execInstr]
  rw [h, upd_eq_self]

/-- At 30 the step is life2.lean's store, if `reaping` is what `hv`
holds. -/
theorem step_30 (hp : (s.cpu k).pc = 30) (h : s.g "reaping" 0 = (s.cpu k).l "hv") :
    step prog s k v = step Life2.prog s k v := by
  have h1 : prog[(s.cpu k).pc]? = some i30 := by rw [hp]; exact at_30
  have h2 : Life2.prog[(s.cpu k).pc]? =
      some (.store (Ref.scalar "reaping") (.var "rz")) := by rw [hp]; exact Life2.at_30
  rw [step_plain h1 rfl, step_plain h2 rfl]
  unfold i30
  rw [exec_xchg_store _ _ _ _ _ _ (by simpa using h)]

/-- At 37 the step is life2.lean's store, if `reaping` is what `rz`
holds. -/
theorem step_37 (hp : (s.cpu k).pc = 37) (h : s.g "reaping" 0 = (s.cpu k).l "rz") :
    step prog s k v = step Life2.prog s k v := by
  have h1 : prog[(s.cpu k).pc]? = some i37 := by rw [hp]; exact at_37
  have h2 : Life2.prog[(s.cpu k).pc]? =
      some (.store (Ref.scalar "reaping") (.var "rn")) := by rw [hp]; exact Life2.at_37
  rw [step_plain h1 rfl, step_plain h2 rfl]
  unfold i37
  rw [exec_xchg_store _ _ _ _ _ _ (by simpa using h)]

/-- At 154 the step reads any value. -/
theorem step_154 (hp : (s.cpu k).pc = 154) :
    step prog s k v =
      { s with cpu := upd s.cpu k
                 { s.cpu k with pc := 155,
                                l := upd (s.cpu k).l "xold" (if v < 13 then v else 0) } } := by
  have h1 : prog[(s.cpu k).pc]? = some i154 := by rw [hp]; exact at_154
  rw [step_plain h1 rfl]
  simp only [i154, execInstr, Expr.eval, hp]
  rfl

/-! ## The scheduler beneath -/

/-- The three instructions are no step of the loop's program. -/
theorem stutter3 : stutterOK rm 30 i30 = true ∧ stutterOK rm 37 i37 = true ∧
    stutterOK rm 154 i154 = true := by decide

/-- Every step is a step of the loop's program at the mapped pc, or
none (threads/life2.lean's `sim`, of this program). -/
theorem sim {c a : Sys n} (k : Fin n) (v : Nat) (he : rm.absS c = rm.projS a)
    (hcur : (c.cpu k).pc = 7 → c.g "current" (c.cpu k).id = (c.cpu k).l "self") :
    rm.absS (step prog c k v) = rm.projS a ∨
      ∃ v', rm.absS (step prog c k v) = rm.projS (step Scheduler.Whole2.prog a k v') := by
  by_cases h30 : (c.cpu k).pc = 30
  · left
    exact stutter_rel rm he (by rw [h30]; exact at_30) (by rw [h30]; exact stutter3.1)
  by_cases h37 : (c.cpu k).pc = 37
  · left
    exact stutter_rel rm he (by rw [h37]; exact at_37) (by rw [h37]; exact stutter3.2.1)
  by_cases h154 : (c.cpu k).pc = 154
  · left
    exact stutter_rel rm he (by rw [h154]; exact at_154) (by rw [h154]; exact stutter3.2.2)
  rw [step_same h30 h37 h154]
  exact Life2.sim k v he hcur

/-- **The scheduler beneath this program.** Every state it reaches
projects to a state scheduler/whole2.lean's program reaches. -/
theorem rel_reach (hn : n ≤ Scheduler.Loop.NCPU) {c : Sys n} (h : Reach prog (init n) c) :
    ∃ a, Reach Scheduler.Whole2.prog (init n) a ∧ rm.absS c = rm.projS a := by
  refine sim_reach (Rel := fun c a => rm.absS c = rm.projS a) (rel_init n) ?_ h
  intro c a k v _ ha he
  have hS := sched_of_rel hn he ha
  have hcur : (c.cpu k).pc = 7 → c.g "current" (c.cpu k).id = (c.cpu k).l "self" := fun hp => by
    rw [hS.ids k]; exact hS.cur k (by unfold inWork; omega)
  rcases sim k v he hcur with e | ⟨v', e⟩
  · exact ⟨a, ha, e⟩
  · exact ⟨_, Reach.next k v' ha, e⟩

/-- What the loop gives the work, of every state this program
reaches. -/
theorem sched (hn : n ≤ Scheduler.Loop.NCPU) {c : Sys n} (h : Reach prog (init n) c) :
    Sched c := by
  obtain ⟨a, ha, he⟩ := rel_reach hn h
  exact sched_of_rel hn he ha

/-- **The scheduler beneath, at this program's pcs.** -/
theorem sch2 (hn : n ≤ NCPU) {c : Sys n} (h : Reach prog (init n) c) : Sch2 c := by
  obtain ⟨a, ha, he⟩ := rel_reach hn h
  obtain ⟨b, hb, hE, -, Q, L, hJ, hW, hS, -, -⟩ := Scheduler.Whole2.rel_reach hn ha
  have hI := (Scheduler.Loop.bound_reach hn hb).1
  have hB : Br c b := br_of he hE hS
  have hlt : ∀ k, (c.cpu k).pc < 400 := fun k => by
    apply Classical.byContradiction
    intro hge
    have h1 := lpc_big (p := (c.cpu k).pc) (by omega)
    have h2 := (hI.cpu k).pcMax
    rw [hB.pc k] at h2
    omega
  have hrun : ∀ k, Scheduler.Loop.run (b.cpu k) = run2 (c.cpu k) := fun k => run2_br hB k (hlt k)
  have hid : ∀ k : Fin n, (c.cpu k).id = k.val := fun k => by rw [← hB.id k]; exact hI.ids k
  have hpa : ∀ k, (a.cpu k).pc = phi (c.cpu k).pc := fun k => rel_pc rm he k
  -- the thread switched from, at sched_finish's stores
  have hpLoc : ∀ k, (350 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 398) →
      (c.cpu k).l "p" = c.g "prev" (c.cpu k).id := fun k hp => by
    have := (hI.cpu k).pLoc (by rw [hB.pc k]; exact (lpc_b _ (hlt k)).1 hp)
    rwa [hB.loc k "p" (by decide) (by decide) (by decide), hB.id k,
      hB.word "prev" _ (by decide) (by decide)] at this
  have hownS : ∀ k τ, isWorker τ → own2 c.g (c.cpu k) τ → c.g "state" τ = RUNNING :=
    fun k τ hw ho => hB.st τ _ (hI.ownS k τ hw (own2_br hB k (hlt k) ho)) (by decide)
  refine
    { ids := hid, small := hn, pcLt := hlt, me := fun k hp => ?_, initSelf := fun k hp => ?_,
      runState := fun k hp => ?_, runKind := fun k hp => ?_, curRun := fun k hp => ?_,
      idleSlot := fun k hp => ?_, prevSlot := fun k hp => ?_, curLocal := fun k hp => ?_,
      idlA := fun k hp => ?_, pLoc := hpLoc, pstLoc := fun k hp => ?_, idlB := fun k hp => ?_,
      prevWorker := fun k hp => ?_, ownS := hownS, ownU := fun k k' τ hw h1 h2 => ?_,
      st220 := fun k hp => ?_, st264 := fun k hp => ?_, st385 := fun k hp => ?_,
      swEntry := fun k hp => ?_ }
  · have := (hI.cpu k).me (by rw [hB.pc k]; exact (lpc_a _ (hlt k)).2.2.2.2.1 hp)
    rwa [hB.loc k "me" (by decide) (by decide) (by decide), hB.id k] at this
  · have := (hI.cpu k).initSelf (by rw [hB.pc k]; exact (lpc_a _ (hlt k)).2.2.2.2.2.1 hp)
    rwa [hB.loc k "self" (by decide) (by decide) (by decide), hB.id k] at this
  · have := (hI.cpu k).runState (by rw [hB.pc k]; exact (lpc_a _ (hlt k)).2.1 hp)
    rw [hrun k] at this
    exact hB.st _ _ this (by decide)
  · have := (hI.cpu k).runKind (by rw [hB.pc k]; exact (lpc_a _ (hlt k)).1 hp)
    rwa [hrun k, hB.id k] at this
  · have := (hI.cpu k).curRun
      (Or.inl (by rw [hB.pc k]; exact (lpc_a _ (hlt k)).2.2.2.2.2.2.1 hp))
    rwa [hrun k, hB.id k, hB.word "current" _ (by decide) (by decide)] at this
  · have := (hI.cpu k).idleSlot (by rw [hB.pc k]; exact (lpc_a _ (hlt k)).2.2.1 hp)
    rwa [hB.id k, hB.word "idle" _ (by decide) (by decide)] at this
  · have := (hI.cpu k).prevSlot (by rw [hB.pc k]; exact (lpc_a _ (hlt k)).2.2.2.2.2.2.2.2.2 hp)
    rwa [hB.loc k "cur" (by decide) (by decide) (by decide), hB.id k,
      hB.word "prev" _ (by decide) (by decide)] at this
  · have := (hI.cpu k).curLocal (by rw [hB.pc k]; exact (lpc_a _ (hlt k)).2.2.2.2.2.2.2.1 hp)
    rwa [hB.loc k "cur" (by decide) (by decide) (by decide), hrun k] at this
  · have := (hI.cpu k).idlLoc2 (by rw [hB.pc k]; exact (lpc_a _ (hlt k)).2.2.2.2.2.2.2.2.1 hp)
    rwa [hB.loc k "idl" (by decide) (by decide) (by decide), hB.id k,
      hB.word "idle" _ (by decide) (by decide)] at this
  · have := (hI.cpu k).pstLoc (by rw [hB.pc k]; exact (lpc_b _ (hlt k)).2.1 hp)
    rwa [hB.loc k "pst" (by decide) (by decide) (by decide), hB.id k,
      hB.word "prevst" _ (by decide) (by decide)] at this
  · have := (hI.cpu k).idlLoc (by rw [hB.pc k]; exact (lpc_b _ (hlt k)).2.2.1 hp)
    rwa [hB.loc k "idl" (by decide) (by decide) (by decide), hB.id k,
      hB.word "idle" _ (by decide) (by decide)] at this
  · have := (hI.cpu k).prevWorker (by rw [hB.pc k]; exact (lpc_b _ (hlt k)).2.2.2.1 hp)
    rwa [hB.id k, hB.word "prev" _ (by decide) (by decide)] at this
  · exact hI.ownU k k' τ hw (own2_br hB k (hlt k) h1) (own2_br hB k' (hlt k') h2)
  · -- the arrival: its thread is `t`, WAKING since the compare-and-swap
    have hap : (a.cpu k).pc = 59 := by rw [hpa k, hp]; rfl
    have het : (a.cpu k).l "et" = (a.cpu k).l "t" := (hJ.cpu k).etA (by omega)
    rw [rel_local rm he k (by decide), rel_local rm he k (by decide)] at het
    have hcr : Scheduler.Loop.creating (b.cpu k) ((c.cpu k).l "t") :=
      ⟨hB.loc k "t" (by decide) (by decide) (by decide),
        Or.inr (by rw [hB.pc k, (lpc_b _ (hlt k)).2.2.2.2.2.2.1 hp]; omega)⟩
    rw [het]
    exact hB.st _ _ (hI.crS k _ hcr) (by decide)
  · -- the drain: its thread heads the drainer's chain
    have hap : (a.cpu k).pc = 103 := by rw [hpa k, hp]; rfl
    have het : (a.cpu k).l "et" = (a.cpu k).l "wc" := (hJ.cpu k).etB (by omega)
    have hnz : (a.cpu k).l "wc" ≠ 0 := (hW.cpu k).wcNZ (by omega)
    have hch := hW.chD k
    have hroot : Scheduler.Whole2.droot (a.cpu k) = (a.cpu k).l "wc" := by
      unfold Scheduler.Whole2.droot; simp [hap]
    rw [hroot] at hch
    have hm : L.mem ((a.cpu k).l "wc") := Or.inr ⟨k, hch.head_mem hnz⟩
    have hst := ((hS _).1 hm).1
    rw [← het, rel_local rm he k (by decide), rel_word rm he (by decide)] at hst
    exact hst
  · -- the yield: its thread is the one switched from
    have hap : (a.cpu k).pc = 224 := by rw [hpa k, hp]; rfl
    have het : (a.cpu k).l "et" = (a.cpu k).l "p" := (hJ.cpu k).etC (by omega)
    rw [rel_local rm he k (by decide), rel_local rm he k (by decide)] at het
    have hpl := hpLoc k (by omega)
    have hpw : isWorker (c.g "prev" (c.cpu k).id) := by
      have := (hI.cpu k).prevWorker (by rw [hB.pc k]; exact (lpc_b _ (hlt k)).2.2.2.1 (by omega))
      rwa [hB.id k, hB.word "prev" _ (by decide) (by decide)] at this
    rw [het, hpl]
    exact hownS k _ hpw (Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega⟩))
  · have hap : (a.cpu k).pc = 182 := by rw [hpa k, hp]; rfl
    have h1 := Scheduler.Whole2.resume_pc hn ha k hap
    rw [rel_local rm he k (by decide)] at h1
    have h2 : phi (c.ctx ((c.cpu k).l "next")).pc = (a.ctx ((c.cpu k).l "next")).pc :=
      congrArg Ctxt.pc (rel_ctx rm he _)
    have h3 : phi (c.ctx ((c.cpu k).l "next")).pc = 183 := h2.trans h1
    have hl90 : (b.cpu k).pc = 90 := by rw [hB.pc k]; exact (lpc_b _ (hlt k)).2.2.2.2.2.2.2 hp
    have hnz := (hI.cpu k).nextNZ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    have hne := (hI.cpu k).nextNeCur ⟨by omega, by omega⟩
    have hns : ¬ Scheduler.Whole2.inScan (phi (c.cpu k).pc) := by
      rw [hp]; unfold Scheduler.Whole2.inScan; decide
    rw [hB.nxt k hns] at hnz hne
    rw [hB.loc k "cur" (by decide) (by decide) (by decide)] at hne
    refine ⟨fun e => ?_, ?_⟩
    · rcases hne with e0 | e1
      · exact hnz e0
      · exact e1 e
    · revert h3
      unfold phi
      split
      · intro h3; omega
      · split <;> intro h3 <;> omega

/-! ## The three invariants at the three instructions -/

/-- At 30 `reaping` is empty and `hv` is zero. -/
theorem fact_30 (hL : L2 s) (hT : T s) (hp : (s.cpu k).pc = 30) :
    s.g "reaping" 0 = (s.cpu k).l "hv" := by
  have hv := (hT.cpu k).hv0 (by simp [keyG, tcls, hp])
  simp [keyG, tL] at hv
  obtain ⟨Lz, Lp, Lq, hl⟩ := hL.lists
  have htk := (hl.tk k (by simp [takeK, key2, kpc2, pcc, rp2, hp])).2
  have hcp := hl.cp
  rw [htk] at hcp
  rcases hcp.head_cases with h0 | h0
  · rw [hv]; simpa [gR, readW] using h0
  · simp at h0

/-- At 37 `rz` is the head of `reaping`. -/
theorem fact_37 (hL : L2 s) (hp : (s.cpu k).pc = 37) :
    s.g "reaping" 0 = (s.cpu k).l "rz" := by
  have h := (hL.priv k).rzHead (by simp [key2, kpc2, pcc, rp2, hp])
  simpa [key2, readL, gR, readW] using h.symm

/-- The lifetime invariant is kept at 154 whatever is read. -/
theorem s154 (h : L2 s) (hp : (s.cpu k).pc = 154) : L2 (step prog s k v) := by
  rw [step_154 hp]
  unfold L2 at h ⊢
  simp only [key2_upd]
  refine LL.local h k _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · l_priv hp
  l_roles hp

/-- **The lifetime invariant is kept by every step.** -/
theorem L2_step (hF : Sch2 s) (hT : T s) (h : L2 s) : L2 (step prog s k v) := by
  by_cases h30 : (s.cpu k).pc = 30
  · rw [step_30 h30 (fact_30 h hT h30)]; exact Life2.L2_step hF hT h
  by_cases h37 : (s.cpu k).pc = 37
  · rw [step_37 h37 (fact_37 h h37)]; exact Life2.L2_step hF hT h
  by_cases h154 : (s.cpu k).pc = 154
  · exact s154 h h154
  rw [step_same h30 h37 h154]; exact Life2.L2_step hF hT h

/-- threads/life2_frame.lean's `neutralG_frame`, of this program at
154: the read of any value changes nothing an invariant reads whose
key does not read `xold`. -/
theorem frame154 {α : Type} [DecidableEq α] {cls : Nat → α} {rw rl : String → Bool}
    (hp : (s.cpu k).pc = 154) (hn : neutralG cls rw rl 154 i154 = true) :
    gM rw (step prog s k v).g = gM rw s.g ∧
      ∀ c, keyG cls rl ((step prog s k v).cpu c) = keyG cls rl (s.cpu c) := by
  have hins : prog[(s.cpu k).pc]? = some i154 := by rw [hp]; exact at_154
  rw [← hp] at hn
  simp only [neutralG, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hn
  obtain ⟨⟨⟨hpl, hw⟩, hl⟩, hs⟩ := hn
  rw [step_plain hins hpl]
  refine ⟨?_, ?_⟩
  · refine exec_gM ?_
    intro w e; rw [e] at hw; simpa using hw
  · intro c
    by_cases hck : c = k
    · subst hck
      simp only [upd_same]
      refine exec_keyG hpl ?_ hs
      intro x e; rw [e] at hl; simpa using hl
    · simp only [upd_ne _ _ _ _ hck]

/-- The read of any value is neutral for the token and for the
cache's lock. -/
theorem neutral154 : neutralG tcls tW tL 154 i154 = true ∧ neutralG lkc lkW lkL 154 i154 = true := by
  decide

/-- **The token's invariant is kept by every step.** -/
theorem T_step (hF : Sch2 s) (hL : L2 s) (hC : CL s) (h : T s) : T (step prog s k v) := by
  by_cases h30 : (s.cpu k).pc = 30
  · rw [step_30 h30 (fact_30 hL h h30)]; exact Life2.T_step hF hL hC h
  by_cases h37 : (s.cpu k).pc = 37
  · rw [step_37 h37 (fact_37 hL h37)]; exact Life2.T_step hF hL hC h
  by_cases h154 : (s.cpu k).pc = 154
  · obtain ⟨hg, hk⟩ := frame154 (s := s) (k := k) (v := v) h154 neutral154.1
    unfold T at h ⊢
    rw [hg, funext hk]; exact h
  rw [step_same h30 h37 h154]; exact Life2.T_step hF hL hC h

/-- **The cache's lock is kept by every step.** -/
theorem CL_step (hF : Sch2 s) (hL : L2 s) (hT : T s) (h : CL s) : CL (step prog s k v) := by
  by_cases h30 : (s.cpu k).pc = 30
  · rw [step_30 h30 (fact_30 hL hT h30)]; exact Life2.CL_step hF h
  by_cases h37 : (s.cpu k).pc = 37
  · rw [step_37 h37 (fact_37 hL h37)]; exact Life2.CL_step hF h
  by_cases h154 : (s.cpu k).pc = 154
  · obtain ⟨hg, hk⟩ := frame154 (s := s) (k := k) (v := v) h154 neutral154.2
    unfold CL at h ⊢
    rw [hg, funext hk]; exact h
  rw [step_same h30 h37 h154]; exact Life2.CL_step hF h

/-- **The lifetime invariant, the token and the cache's lock hold of
every state this program reaches.** -/
theorem inv_reach (hn : n ≤ NCPU) (h : Reach prog (init n) s) : L2 s ∧ T s ∧ CL s := by
  induction h with
  | refl => exact ⟨L2_init, T_init, CL_init⟩
  | next k v hr ih =>
    obtain ⟨hL, hT, hC⟩ := ih
    have hF := sch2 hn hr
    exact ⟨L2_step hF hT hL, T_step hF hL hC hT, CL_step hF hL hT hC⟩

/-- info: 'Threads.Life2.P2.rel_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rel_reach
/-- info: 'Threads.Life2.P2.inv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inv_reach

end Threads.Life2.P2
