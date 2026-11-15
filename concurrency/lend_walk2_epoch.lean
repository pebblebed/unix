-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lend_walk2_view
import concurrency.lend_walk2_hop

/-!
# concurrency/lend_walk2_epoch.lean

The family's theorems of the walk with the enrolment count, `prog`
(lend_walk2.lean; PLAN.md, B1's w12): the five invariants, and the
theorems of lend_walk2_level.lean and lend_walk2_hop.lean, under SC
and x86-TSO.

The per-pc proofs are of `prog0`, the walk without the count
(namespace `Base`). lend_walk2_view.lean makes a state `s` of `prog`
a state `seen s` of `prog0` (each of the nine appended pcs read as
the pc it stands for, the count's state dropped) and shows that a
step of `prog` is, seen, nothing, a step of `prog0`, or `leave`: the
walk's end at the count's comparison, a walker at 151 put at 152
whatever it read. So:

  `Four`   Inv, Cov, Cnt, Lvl (and lend_walk2_scan.lean's `TS`) hold
           of `seen s` for every `s` that `prog` reaches
           (`four_reach`): each is kept by `prog0`'s steps, as
           proved, and by `leave`, a lemma each (`Base.inv_leave`
           and the others; none of their clauses at 152 reads what
           the branch at 151 read).
  `Ep`     the fifth, Hop, with it (`ep_reach`), and here the count
           does its work. Hop says of a turnstile lending to an
           enrolled thread that the thread is queued well enough
           (`Direct`) or a walker that lent to it is on its way to
           raise it (`HopWit`). `leave` ends a walker that `prog0`
           would have let go on, so a walker about to be ended must
           not be the witness. It is not: the witness is `Fresh`,
           the count of the thread it lent to still as it read it
           (`e0`), and the comparison ends a walker only when the
           count has changed. A thread that enrols afresh makes
           every witness for it stale at its 259, and at that
           instant it stands before its own scan, where `Direct`
           holds of every level; from there its scan keeps it
           (lend_walk2_hop.lean). `E1Rd` is what makes the
           comparison mean that: `e1` at 265 is the count itself
           when `m` is `l2`, because the thread is then enrolled on
           the lock whose chain the walker holds, and it counts an
           enrolment (259) only under that chain.

The theorems are lend_walk2_level.lean's and lend_walk2_hop.lean's
with the same names and the same statements, a CPU read through
`seenC` (its pc through `seenPc`): `level_covers`, `level_quiet`,
`pop_takes_best`, `quiet_covers`, `lent_queued`, `hop_travels`.
`lent_queued` is stronger than it was. Its window was any walker at
94 to 162 standing at `b`; it is now `hopWit`: a walker that lent to
that thread at `b`, at the level `b` lends, with the thread still
enrolled where the walker read it and its count as the walker read
it. `lent_queued_pc` is the old statement, which follows.

Under x86-TSO the same (`*_tso`): the count is written by a
fetch-and-add, the program has no plain store
(`prog_storeFree`), and a TSO run is the SC run of its instructions.

Not here: the scan's run theorems (lend_walk2_scan.lean's
`scan_bounds` and `scan_covers` are of `prog0`'s runs; a run of
`prog` with a `leave` in it is not one), and the other direction,
E1 (lend_walk2_exact.lean, stated).
-/

set_option warningAsError true

namespace Concurrency.LendWalk2
open Model

variable {n : Nat} {s : Sys n}

/-! ## Reading `seen` -/

@[simp] theorem seen_on (s : Sys n) : (seen s).g "on" = s.g "on" := seen_g s (by decide)
@[simp] theorem seen_tpri (s : Sys n) : (seen s).g "tpri" = s.g "tpri" := seen_g s (by decide)
@[simp] theorem seen_tepri (s : Sys n) : (seen s).g "tepri" = s.g "tepri" := seen_g s (by decide)
@[simp] theorem seen_inh (s : Sys n) : (seen s).g "inh" = s.g "inh" := seen_g s (by decide)
@[simp] theorem seen_lent (s : Sys n) : (seen s).g "lent" = s.g "lent" := seen_g s (by decide)
@[simp] theorem seen_back (s : Sys n) : (seen s).g "back" = s.g "back" := seen_g s (by decide)

@[simp] theorem seenC_o (c : Cpu) : (seenC c).l "o" = c.l "o" :=
  seenC_l c (by decide) (by decide) (by decide)
@[simp] theorem seenC_m (c : Cpu) : (seenC c).l "m" = c.l "m" :=
  seenC_l c (by decide) (by decide) (by decide)
@[simp] theorem seenC_l2 (c : Cpu) : (seenC c).l "l2" = c.l "l2" :=
  seenC_l c (by decide) (by decide) (by decide)
@[simp] theorem seenC_self (c : Cpu) : (seenC c).l "self" = c.l "self" :=
  seenC_l c (by decide) (by decide) (by decide)
@[simp] theorem seenC_wk (c : Cpu) : (seenC c).l "wk" = c.l "wk" :=
  seenC_l c (by decide) (by decide) (by decide)
@[simp] theorem seenC_lv (c : Cpu) : (seenC c).l "l" = c.l "l" :=
  seenC_l c (by decide) (by decide) (by decide)

/-! ## The four invariants and `TS`, carried -/

/-- Inv, Cov, Cnt, Lvl and `TS`, of a state of `prog0`. -/
structure Four (t : Sys n) : Prop where
  inv : Base.Inv t
  cov : Base.Cov t
  cnt : Base.Cnt t
  lvl : Base.Lvl t
  ts : Base.TS t

theorem four_init (hn : n ≤ NTHREADS) : Four (init n) :=
  ⟨Base.inv_init hn, Base.cov_init, Base.cnt_init, Base.lvl_init,
    fun c h1 _ => by simp [init] at h1⟩

theorem Four.step {t : Sys n} (h : Four t) (k : Fin n) (v : Nat) : Four (step prog0 t k v) :=
  ⟨Base.inv_step h.inv h.cov.lo k v, Base.cov_step h.inv h.cov k v,
    Base.cnt_step h.inv h.cov h.cnt k v, Base.lvl_step h.inv h.cov h.lvl k v,
    Base.ts_step h.cov h.ts k v⟩

theorem Four.leave {t : Sys n} (h : Four t) (k : Fin n) (hp : (t.cpu k).pc = 151) :
    Four (leave t k) :=
  ⟨Base.inv_leave h.inv k hp, Base.cov_leave h.inv h.cov k hp, Base.cnt_leave h.cnt k hp,
    Base.lvl_leave h.inv h.lvl k hp, Base.ts_leave h.ts k hp⟩

/-- **The four invariants of the walk with the count**: of every
state `prog` reaches, seen. -/
theorem four_reach (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) : Four (seen s) :=
  seen_reach (P := Four) (four_init hn) (fun _ k v h => h.step k v)
    (fun _ k h hp => h.leave k hp) h

/-! ## The count -/

/-- The pcs at which a walker has read the count of the thread it
lent to and may yet raise it. -/
abbrev readE0 (p : Nat) : Prop :=
  p = 263 ∨ (133 ≤ p ∧ p ≤ 151) ∨ (264 ≤ p ∧ p ≤ 266) ∨ (156 ≤ p ∧ p ≤ 158) ∨ p = 162

/-- Walker `c` has not read the count of thread `o`, or the count is
as it read it: `o` has not enrolled since. -/
def Fresh (s : Sys n) (c : Fin n) (o : Nat) : Prop :=
  readE0 (s.cpu c).pc → (s.cpu c).l "e0" = s.g "ep" o

/-- At the comparison, with `m` found to be `l2`, `e1` is the count
of the thread lent to. -/
def E1Rd (s : Sys n) : Prop :=
  ∀ c : Fin n, (s.cpu c).pc = 265 → (s.cpu c).l "m" = (s.cpu c).l "l2" →
    (s.cpu c).l "e1" = s.g "ep" ((s.cpu c).l "o")

/-- The invariant of `prog`: the four, seen; what the comparison
reads; and the hop's, its witness fresh. -/
structure Ep (s : Sys n) : Prop where
  four : Four (seen s)
  rd : E1Rd s
  hop : Base.Hop (Fresh s) (seen s)

theorem readE0_seen {p : Nat} (h : readE0 p) : 133 ≤ seenPc p := by
  unfold seenPc; (repeat' split) <;> omega

/-! ### Three checks of `prog`'s text -/

set_option maxRecDepth 100000 in
/-- Only 259 writes a count. -/
theorem ep_tbl : allPcs prog 268 (fun p => p == 259) (fun _ ins => ins.keepsW "ep") = true := by
  rw [prog_eq]; decide +kernel

set_option maxRecDepth 100000 in
/-- Only 262 assigns `e0`, and control enters `readE0` only from
262. (155 is a jump no CPU reaches.) -/
theorem e0_tbl : allPcs prog 268 (fun p => p == 262 || p == 155)
    (fun p ins => ins.plain && decide (ins.def? ≠ some "e0") &&
      (ins.nextPcs p).all fun q => decide (readE0 q → readE0 p)) = true := by
  rw [prog_eq]; decide +kernel

set_option maxRecDepth 100000 in
/-- Control reaches the comparison only from 264. -/
theorem rd_tbl : allPcs prog 268 (fun p => p == 264)
    (fun p ins => ins.plain && (ins.nextPcs p).all fun q => q != 265) = true := by
  rw [prog_eq]; decide +kernel

theorem pc_lt (h : Four (seen s)) (k : Fin n) : (s.cpu k).pc < 268 := by
  have h1 : seenPc (s.cpu k).pc ≤ 258 := (h.inv.cpu k).pcMax
  have := le_of_seenPc h1
  omega

theorem ep_keep (k : Fin n) (v : Nat) (hp : (s.cpu k).pc ≠ 259) :
    (step prog s k v).g "ep" = s.g "ep" := by
  funext x
  refine step_keepsW (fun ins hi => ?_) x
  have hlt : (s.cpu k).pc < 268 := by
    have := (List.getElem?_eq_some_iff.1 hi).1; rw [prog_length] at this; exact this
  obtain ⟨ins', hi', hk⟩ := allPcs_get ep_tbl hlt (by simpa using hp)
  rw [hi] at hi'; cases hi'; exact hk

theorem e0_keep (k : Fin n) (v : Nat) (hlt : (s.cpu k).pc < 268) (h2 : (s.cpu k).pc ≠ 262)
    (h5 : (s.cpu k).pc ≠ 155) :
    (readE0 ((step prog s k v).cpu k).pc → readE0 (s.cpu k).pc) ∧
    ((step prog s k v).cpu k).l "e0" = (s.cpu k).l "e0" := by
  obtain ⟨ins, hi, hk⟩ := allPcs_get e0_tbl hlt (by simp [h2, h5])
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨hpl, hd⟩, hn⟩ := hk
  rw [step_cpu hi hpl]
  exact ⟨hn _ (Wait.exec_pc_mem _ _ _ _), Wait.exec_keeps _ _ _ hd⟩

theorem Fresh.self {k : Fin n} {o : Nat} (hf : Fresh s k o) (v : Nat) (hlt : (s.cpu k).pc < 268)
    (h9 : (s.cpu k).pc ≠ 259) (h2 : (s.cpu k).pc ≠ 262) (h5 : (s.cpu k).pc ≠ 155) :
    Fresh (step prog s k v) k o := by
  obtain ⟨hr, he⟩ := e0_keep k v hlt h2 h5
  intro hq
  rw [he, ep_keep k v h9]; exact hf (hr hq)

theorem Fresh.other {k c : Fin n} {o : Nat} (hf : Fresh s c o) (v : Nat) (hck : c ≠ k)
    (h9 : (s.cpu k).pc ≠ 259) : Fresh (step prog s k v) c o := by
  unfold Fresh; rw [step_cpu_other prog s k c v hck, ep_keep k v h9]; exact hf

set_option maxRecDepth 100000 in
/-- What the comparison reads, across a step that is not the count's
own. -/
theorem E1Rd.step (h : E1Rd s) (k : Fin n) (v : Nat) (hlt : (s.cpu k).pc < 268)
    (h9 : (s.cpu k).pc ≠ 259) : E1Rd (step prog s k v) := by
  intro c hc hm
  by_cases e : c = k
  · subst e
    by_cases h4 : (s.cpu c).pc = 264
    · revert hc hm
      step_simp h4 prog_eq
      simp
    · exfalso
      obtain ⟨ins, hi, hk⟩ := allPcs_get rd_tbl hlt (by simpa using h4)
      simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hk
      rw [step_cpu hi hk.1] at hc
      exact hk.2 _ (Wait.exec_pc_mem _ _ _ _) hc
  · rw [step_cpu_other prog s k c v e] at hc hm ⊢
    rw [ep_keep k v h9]; exact h c hc hm

/-- The hop's invariant across a step that changes nothing `prog0`
has: each witness stays fresh, or its thread is `Direct`. -/
theorem hop_stut (h : Base.Hop (Fresh s) (seen s)) {s' : Sys n} (hs : seen s' = seen s)
    (hF : ∀ b (j c : Fin n),
      Base.HopWit ((seen s).g "on") ((seen s).g "tepri") ((seen s).cpu c) b (j.val + 1) →
      Fresh s c (j.val + 1) →
      Fresh s' c (j.val + 1) ∨
      Base.Direct ((seen s).g "tpri") ((seen s).g "lent") ((seen s).cpu j) (j.val + 1)
        ((seen s).g "tepri" b)) :
    Base.Hop (Fresh s') (seen s') := by
  rw [hs]
  intro b j hi hon
  rcases h b j hi hon with d | ⟨c, w, hf⟩
  · exact Or.inl d
  · rcases hF b j c w hf with a | a
    · exact Or.inr ⟨c, w, a⟩
    · exact Or.inl a

/-! ### The step -/

set_option maxRecDepth 100000 in
/-- The count's own step, 259. Every witness for the stepping thread
goes stale, and the thread is before its scan. A walker at the
comparison is not comparing this thread's count: it holds the chain
of the lock the thread it lent to sleeps on, and this thread holds
the chain of the lock it has just enrolled on. -/
theorem Ep.count (h : Ep s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 259) :
    Ep (step prog s k v) := by
  have hs := seen_count s k v (Or.inl hp)
  have F := h.four
  have hpk : ((seen s).cpu k).pc = 34 := by rw [seen_cpu, seenC_pc, hp]; rfl
  have hself : (s.cpu k).l "self" = k.val + 1 := by
    have := (F.inv.cpu k).self (by omega)
    rw [F.inv.ids k, seen_cpu, seenC_self] at this; exact this
  refine ⟨by rw [hs]; exact F, ?_, hop_stut h.hop hs (fun b j c w hf => ?_)⟩
  · intro c hc hm
    by_cases e : c = k
    · subst e
      revert hc
      step_simp hp prog_eq
      simp
    · rw [step_cpu_other prog s k c v e] at hc hm ⊢
      have hne : (s.cpu c).l "o" ≠ k.val + 1 := fun ho => by
        have hpc : ((seen s).cpu c).pc = 151 := by rw [seen_cpu, seenC_pc, hc]; rfl
        have hm' : ((seen s).cpu c).l "m" = ((seen s).cpu c).l "l2" := by
          rw [seen_cpu, seenC_m, seenC_l2]; exact hm
        have hoo := (F.lvl.cpu c).oOn (Or.inl ⟨hpc, hm'⟩)
        have hl2 := (F.inv.cpu c).l2Pos (by omega)
        have ho' : ((seen s).cpu c).l "o" = k.val + 1 := by rw [seen_cpu, seenC_o]; exact ho
        rw [ho'] at hoo
        have ha := (F.inv.cpu k).asleepAbove
        rw [F.inv.ids k] at ha
        have hl := (ha (by rw [hoo]; exact hl2)).2
        have hk1 : Base.Holds ((seen s).cpu k) (((seen s).cpu k).l "l") :=
          Base.holds_l ⟨by omega, by omega⟩
        have hc1 : Base.Holds ((seen s).cpu c) (((seen s).cpu c).l "l2") :=
          Base.holds_l2 (Or.inl ⟨by omega, by omega⟩)
        rw [← hoo, hl] at hc1
        exact e (F.inv.chains.one c k _ hc1 hk1)
      have hep : (step prog s k v).g "ep" ((s.cpu c).l "o") = s.g "ep" ((s.cpu c).l "o") := by
        step_simp hp prog_eq
        simp [Store.set_def, hself, hne]
      rw [hep]; exact h.rd c hc hm
  · by_cases ej : j = k
    · right
      rw [ej]
      exact Base.Direct.of_out (by omega) (fun hq => by omega)
    · left
      by_cases e : c = k
      · rw [e]
        intro hq
        exfalso
        revert hq
        step_simp hp prog_eq
        simp
      · have hne : j.val ≠ k.val := fun e' => ej (Fin.ext e')
        unfold Fresh
        rw [step_cpu_other prog s k c v e]
        have hep : (step prog s k v).g "ep" (j.val + 1) = s.g "ep" (j.val + 1) := by
          step_simp hp prog_eq
          simp [Store.set_def, hself, hne]
        rw [hep]; exact hf

set_option maxRecDepth 100000 in
/-- The read of the count, 262: the walker is fresh for the thread
it reads the count of, which is the thread it is a witness for. -/
theorem Ep.read (h : Ep s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 262) :
    Ep (step prog s k v) := by
  have hs := seen_count s k v (Or.inr hp)
  have F := h.four
  refine ⟨by rw [hs]; exact F, h.rd.step k v (by omega) (by omega),
    hop_stut h.hop hs (fun b j c w hf => Or.inl ?_)⟩
  by_cases e : c = k
  · rw [e] at w ⊢
    have ho : (s.cpu k).l "o" = j.val + 1 := by
      have := w.2.1
      rw [seen_cpu, seenC_o] at this; exact this
    intro _
    step_simp hp prog_eq
    simp [ho]
  · exact hf.other v e (by omega)

/-- **The invariant across a step of `prog`.** -/
theorem ep_step (h : Ep s) (k : Fin n) (v : Nat) : Ep (step prog s k v) := by
  have F := h.four
  have hlt := pc_lt F k
  by_cases h9 : (s.cpu k).pc = 259
  · exact h.count k v h9
  by_cases h2 : (s.cpu k).pc = 262
  · exact h.read k v h2
  have h5 : (s.cpu k).pc ≠ 155 := fun e => by
    have hd := (F.inv.cpu k).dead
    have : ((seen s).cpu k).pc = 155 := by rw [seen_cpu, seenC_pc, e]; rfl
    omega
  have hFa : ∀ c o, c ≠ k → Fresh s c o → Fresh (step prog s k v) c o :=
    fun c o hck hf => hf.other v hck h9
  have hFk : ∀ o, Fresh s k o → Fresh (step prog s k v) k o :=
    fun o hf => hf.self v hlt h9 h2 h5
  refine ⟨?_, h.rd.step k v hlt h9, ?_⟩
  · rcases seen_step s k v with e | e | ⟨hp, _, e⟩
    · rw [e]; exact F
    · rw [e]; exact F.step k v
    · rw [e]; exact F.leave k (by rw [seen_cpu, seenC_pc, hp]; rfl)
  · rcases seen_step s k v with e | e | ⟨hp, he, e⟩
    · refine hop_stut h.hop e (fun b j c w hf => Or.inl ?_)
      by_cases ec : c = k
      · rw [ec] at hf ⊢; exact hFk _ hf
      · exact hFa c _ ec hf
    · rw [e]
      refine Base.hop_step F.inv F.cov F.lvl F.cnt F.ts h.hop k v hFa hFk (fun hle o hq => ?_)
      exfalso
      have h1 := readE0_seen ((e0_keep k v hlt h2 h5).1 hq)
      have h3 : ((seen s).cpu k).pc = seenPc (s.cpu k).pc := rfl
      omega
    · rw [e]
      have hpk : ((seen s).cpu k).pc = 151 := by rw [seen_cpu, seenC_pc, hp]; rfl
      refine Base.hop_leave h.hop k hpk hFa (fun b o w hf => he ?_)
      obtain ⟨_, w2, _, w4⟩ := w
      have hm : (s.cpu k).l "m" = (s.cpu k).l "l2" := by
        rcases w4 with a | a | a
        · omega
        · omega
        · have := a.2.2
          rw [seen_cpu, seenC_m, seenC_l2] at this; exact this
      have ho : (s.cpu k).l "o" = o := by
        rw [seen_cpu, seenC_o] at w2; exact w2
      rw [h.rd k hp hm, ho]
      exact (hf (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))).symm

theorem ep_init (hn : n ≤ NTHREADS) : Ep (init n) :=
  ⟨by rw [seen_init]; exact four_init hn, fun c hc => by simp [init] at hc,
    by rw [seen_init]; exact Base.hop_init⟩

/-- **The five invariants of the walk with the count**, of every
state it reaches. -/
theorem ep_reach (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) : Ep s :=
  Reach.inv (P := Ep) (ep_init hn) (fun _ k v hP => ep_step hP k v) h

/-! ## The theorems -/

/-- **A turnstile lends at least every sleeper's level.** Of every
state the walk reaches and every lock `b`: with neither window open
on `b`, if b's turnstile lends, the level it lends is at least as
good as the level at which each thread asleep on `b` is queued.
lend_walk2_level.lean's, of `prog`. -/
theorem level_covers (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (b : Nat) (hb : b ≠ 0)
    (hw : ∀ c : Fin n, ¬ Base.lendingWin (seenC (s.cpu c)) b ∧ ¬ Base.raisedWin (seenC (s.cpu c)) b)
    (hl : s.g "inh" b ≠ 0) (k : Fin n) (hon : s.g "on" (k.val + 1) = b)
    (hlo : 58 ≤ seenPc (s.cpu k).pc) (hhi : seenPc (s.cpu k).pc ≤ 174) :
    s.g "tepri" b ≤ s.g "tpri" (k.val + 1) := by
  have hL := (four_reach hn h).lvl.lev b hb (fun c hc => hc.elim (hw c).1 (hw c).2)
    (by rw [seen_inh]; exact hl) k (by rw [seen_on]; exact hon) hlo hhi
  rw [seen_tepri, seen_tpri] at hL; exact hL

/-- **With no chain lock held on `b`**, a turnstile of `b` that lends,
lends at least every sleeper's level. -/
theorem level_quiet (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (b : Nat) (hb : b ≠ 0)
    (hq : ∀ c : Fin n, ¬ Base.Holds (seenC (s.cpu c)) b)
    (hl : s.g "inh" b ≠ 0) (k : Fin n) (hon : s.g "on" (k.val + 1) = b)
    (hlo : 58 ≤ seenPc (s.cpu k).pc) (hhi : seenPc (s.cpu k).pc ≤ 174) :
    s.g "tepri" b ≤ s.g "tpri" (k.val + 1) := by
  have F := four_reach hn h
  exact level_covers hn h b hb (fun c =>
    ⟨fun hw => hq c (Base.win_holds F.cov F.lvl c b (Or.inl hw)),
     fun hw => hq c (Base.win_holds F.cov F.lvl c b (Or.inr hw))⟩) hl k hon hlo hhi

/-- **A release pops the best sleeper.** When the pop's scan is done
(pcs 216 and 217) and has found a thread, that thread is enrolled on
the lock and queued at least as well as every thread enrolled on it. -/
theorem pop_takes_best (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (c : Fin n)
    (hp : 216 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 217) (hwk : (s.cpu c).l "wk" ≠ 0) :
    s.g "on" ((s.cpu c).l "wk") = (s.cpu c).l "l" ∧
    ∀ j : Fin n, s.g "on" (j.val + 1) = (s.cpu c).l "l" →
      s.g "tpri" ((s.cpu c).l "wk") ≤ s.g "tpri" (j.val + 1) := by
  have F := four_reach hn h
  have hk := F.lvl.cpu c
  have hpc : ((seen s).cpu c).pc = (s.cpu c).pc := by
    rw [seen_cpu, seenC_pc]; exact seenPc_lt (by omega)
  have hwk' : ((seen s).cpu c).l "wk" ≠ 0 := by rw [seen_cpu, seenC_wk]; exact hwk
  have h1 := (F.inv.cpu c).wkOn (by omega) hwk'
  rw [seen_on, seen_cpu, seenC_wk, seenC_lv] at h1
  refine ⟨h1, fun j hj => ?_⟩
  have h2 := hk.wkBq (Or.inr ⟨by omega, by omega⟩) hwk'
  have := F.inv.small
  have := j.isLt
  have h3 := hk.popped (by omega) (j.val + 1) (by omega) (by unfold NTHREADS at *; omega)
    (by rw [seen_on, seen_cpu, seenC_lv]; exact hj)
  have hwe : ((seen s).cpu c).l "wk" = (s.cpu c).l "wk" := seenC_wk _
  rw [seen_tpri, hwe] at h2
  rw [seen_tpri] at h3
  omega

/-- A turnstile that lends is counted, of the walk with the count. -/
theorem lends_counted (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (b : Nat)
    (hb : s.g "inh" b ≠ 0) :
    s.g "back" (s.g "inh" b * 4 + s.g "tepri" b) < s.g "lent" (s.g "inh" b * 4 + s.g "tepri" b) := by
  have := Base.counted (four_reach hn h).cnt b (by rw [seen_inh]; exact hb)
  rw [seen_back, seen_lent, seen_inh, seen_tepri] at this; exact this

/-- **(1) With no chain lock held on `b`**, a turnstile of `b` that
lends leaves the thread it lends to an effective priority (lend.lean's
`best`, from any base) at least as good as the level of every thread
asleep on `b`. -/
theorem quiet_covers (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (b : Nat) (hb : b ≠ 0)
    (hq : ∀ c : Fin n, ¬ Base.Holds (seenC (s.cpu c)) b)
    (hl : s.g "inh" b ≠ 0) (k : Fin n) (hon : s.g "on" (k.val + 1) = b)
    (hlo : 58 ≤ seenPc (s.cpu k).pc) (hhi : seenPc (s.cpu k).pc ≤ 174) (base : Nat) :
    Concurrency.Lend.best s.g (s.g "inh" b) base ≤ s.g "tpri" (k.val + 1) := by
  refine Nat.le_trans ?_ (level_quiet hn h b hb hq hl k hon hlo hhi)
  by_cases e : s.g "tepri" b < base
  · exact Concurrency.Lend.best_min _ _ _ _ e (lends_counted hn h b hl)
  · have := Concurrency.Lend.best_le s.g (s.g "inh" b) base; omega

/-- The window of (2), with the count: walker `c` lent to thread `o`
at `b`, at the level `b` lends, and is on its way to raise `o`: past
its lend (94 to 133), or past its read of the lock `o` sleeps on with
`o` still enrolled there (134 to 162); and, once it has read the
count of `o`, `o` has not enrolled since. -/
def hopWit (s : Sys n) (c : Fin n) (b o : Nat) : Prop :=
  Base.HopWit (s.g "on") (s.g "tepri") (seenC (s.cpu c)) b o ∧ Fresh s c o

/-- **(2) The hop.** A thread that b's turnstile lends to and that is
itself asleep on a lock is queued there at least as well as what `b`
lends it, whenever no walker that lent to it at `b` is on its way to
raise it. -/
theorem lent_queued (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (b : Nat) (j : Fin n)
    (hi : s.g "inh" b = j.val + 1) (hon : s.g "on" (j.val + 1) ≠ 0)
    (hlo : 58 ≤ seenPc (s.cpu j).pc) (hhi : seenPc (s.cpu j).pc ≤ 174)
    (hw : ∀ c : Fin n, ¬ hopWit s c b (j.val + 1)) :
    s.g "tpri" (j.val + 1) ≤ s.g "tepri" b := by
  rcases (ep_reach hn h).hop b j (by rw [seen_inh]; exact hi) (by rw [seen_on]; exact hon) with
    d | ⟨c, w, hf⟩
  · have := d.queued ⟨hlo, hhi⟩
    rw [seen_tpri, seen_tepri] at this; exact this
  · rw [seen_on, seen_tepri] at w
    exact absurd ⟨w, hf⟩ (hw c)

/-- (2) with lend_walk2_hop.lean's window, any walker at 94 to 162
standing at `b`: the statement as it was before the count. -/
theorem lent_queued_pc (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (b : Nat) (j : Fin n)
    (hi : s.g "inh" b = j.val + 1) (hon : s.g "on" (j.val + 1) ≠ 0)
    (hlo : 58 ≤ seenPc (s.cpu j).pc) (hhi : seenPc (s.cpu j).pc ≤ 174)
    (hw : ∀ c : Fin n, ¬ Base.hopWin (seenC (s.cpu c)) b) :
    s.g "tpri" (j.val + 1) ≤ s.g "tepri" b :=
  lent_queued hn h b j hi hon hlo hhi (fun c hc => hw c hc.1.win)

/-- (1) and (2) along a chain: with no chain lock held on `b` and no
walker on its way to raise `o`, a thread asleep on `b` at level `p`
and a thread `o` that `b` lends to, itself asleep, give `o` queued at
`p` or better: the level has travelled one lock up. -/
theorem hop_travels (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (b : Nat) (hb : b ≠ 0)
    (hq : ∀ c : Fin n, ¬ Base.Holds (seenC (s.cpu c)) b)
    (j : Fin n) (hw : ∀ c : Fin n, ¬ hopWit s c b (j.val + 1))
    (hi : s.g "inh" b = j.val + 1) (hon : s.g "on" (j.val + 1) ≠ 0)
    (hlo : 58 ≤ seenPc (s.cpu j).pc) (hhi : seenPc (s.cpu j).pc ≤ 174)
    (k : Fin n) (hk : s.g "on" (k.val + 1) = b)
    (klo : 58 ≤ seenPc (s.cpu k).pc) (khi : seenPc (s.cpu k).pc ≤ 174) :
    s.g "tpri" (j.val + 1) ≤ s.g "tpri" (k.val + 1) :=
  Nat.le_trans (lent_queued hn h b j hi hon hlo hhi hw)
    (level_quiet hn h b hb hq (by rw [hi]; omega) k hk klo khi)

/-! ## Under x86-TSO

The count is a fetch-and-add and `prog` has no plain store, so a
state x86-TSO reaches has empty buffers and is a state SC reaches
(`ReachT_storeFree`): the theorems are of its memory as it is. -/

theorem four_reach_tso {T : SysT n} (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) :
    Four (seen T.toSC) :=
  four_reach hn (ReachT_storeFree prog_storeFree h).1

theorem ep_reach_tso {T : SysT n} (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) :
    Ep T.toSC :=
  ep_reach hn (ReachT_storeFree prog_storeFree h).1

theorem level_covers_tso {T : SysT n} (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T)
    (b : Nat) (hb : b ≠ 0)
    (hw : ∀ c : Fin n, ¬ Base.lendingWin (seenC (T.toSC.cpu c)) b ∧
      ¬ Base.raisedWin (seenC (T.toSC.cpu c)) b)
    (hl : T.toSC.g "inh" b ≠ 0) (k : Fin n) (hon : T.toSC.g "on" (k.val + 1) = b)
    (hlo : 58 ≤ seenPc (T.toSC.cpu k).pc) (hhi : seenPc (T.toSC.cpu k).pc ≤ 174) :
    T.toSC.g "tepri" b ≤ T.toSC.g "tpri" (k.val + 1) :=
  level_covers hn (ReachT_storeFree prog_storeFree h).1 b hb hw hl k hon hlo hhi

theorem level_quiet_tso {T : SysT n} (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T)
    (b : Nat) (hb : b ≠ 0) (hq : ∀ c : Fin n, ¬ Base.Holds (seenC (T.toSC.cpu c)) b)
    (hl : T.toSC.g "inh" b ≠ 0) (k : Fin n) (hon : T.toSC.g "on" (k.val + 1) = b)
    (hlo : 58 ≤ seenPc (T.toSC.cpu k).pc) (hhi : seenPc (T.toSC.cpu k).pc ≤ 174) :
    T.toSC.g "tepri" b ≤ T.toSC.g "tpri" (k.val + 1) :=
  level_quiet hn (ReachT_storeFree prog_storeFree h).1 b hb hq hl k hon hlo hhi

theorem pop_takes_best_tso {T : SysT n} (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T)
    (c : Fin n) (hp : 216 ≤ (T.toSC.cpu c).pc ∧ (T.toSC.cpu c).pc ≤ 217)
    (hwk : (T.toSC.cpu c).l "wk" ≠ 0) :
    T.toSC.g "on" ((T.toSC.cpu c).l "wk") = (T.toSC.cpu c).l "l" ∧
    ∀ j : Fin n, T.toSC.g "on" (j.val + 1) = (T.toSC.cpu c).l "l" →
      T.toSC.g "tpri" ((T.toSC.cpu c).l "wk") ≤ T.toSC.g "tpri" (j.val + 1) :=
  pop_takes_best hn (ReachT_storeFree prog_storeFree h).1 c hp hwk

theorem quiet_covers_tso {T : SysT n} (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T)
    (b : Nat) (hb : b ≠ 0) (hq : ∀ c : Fin n, ¬ Base.Holds (seenC (T.toSC.cpu c)) b)
    (hl : T.toSC.g "inh" b ≠ 0) (k : Fin n) (hon : T.toSC.g "on" (k.val + 1) = b)
    (hlo : 58 ≤ seenPc (T.toSC.cpu k).pc) (hhi : seenPc (T.toSC.cpu k).pc ≤ 174) (base : Nat) :
    Concurrency.Lend.best T.toSC.g (T.toSC.g "inh" b) base ≤ T.toSC.g "tpri" (k.val + 1) :=
  quiet_covers hn (ReachT_storeFree prog_storeFree h).1 b hb hq hl k hon hlo hhi base

theorem lent_queued_tso {T : SysT n} (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T)
    (b : Nat) (j : Fin n) (hi : T.toSC.g "inh" b = j.val + 1)
    (hon : T.toSC.g "on" (j.val + 1) ≠ 0)
    (hlo : 58 ≤ seenPc (T.toSC.cpu j).pc) (hhi : seenPc (T.toSC.cpu j).pc ≤ 174)
    (hw : ∀ c : Fin n, ¬ hopWit T.toSC c b (j.val + 1)) :
    T.toSC.g "tpri" (j.val + 1) ≤ T.toSC.g "tepri" b :=
  lent_queued hn (ReachT_storeFree prog_storeFree h).1 b j hi hon hlo hhi hw

theorem hop_travels_tso {T : SysT n} (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T)
    (b : Nat) (hb : b ≠ 0) (hq : ∀ c : Fin n, ¬ Base.Holds (seenC (T.toSC.cpu c)) b)
    (j : Fin n) (hw : ∀ c : Fin n, ¬ hopWit T.toSC c b (j.val + 1))
    (hi : T.toSC.g "inh" b = j.val + 1) (hon : T.toSC.g "on" (j.val + 1) ≠ 0)
    (hlo : 58 ≤ seenPc (T.toSC.cpu j).pc) (hhi : seenPc (T.toSC.cpu j).pc ≤ 174)
    (k : Fin n) (hk : T.toSC.g "on" (k.val + 1) = b)
    (klo : 58 ≤ seenPc (T.toSC.cpu k).pc) (khi : seenPc (T.toSC.cpu k).pc ≤ 174) :
    T.toSC.g "tpri" (j.val + 1) ≤ T.toSC.g "tpri" (k.val + 1) :=
  hop_travels hn (ReachT_storeFree prog_storeFree h).1 b hb hq j hw hi hon hlo hhi k hk klo khi

/-- info: 'Concurrency.LendWalk2.four_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms four_reach
/-- info: 'Concurrency.LendWalk2.ep_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ep_reach
/-- info: 'Concurrency.LendWalk2.level_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms level_covers
/-- info: 'Concurrency.LendWalk2.level_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms level_quiet
/-- info: 'Concurrency.LendWalk2.pop_takes_best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pop_takes_best
/-- info: 'Concurrency.LendWalk2.quiet_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms quiet_covers
/-- info: 'Concurrency.LendWalk2.lent_queued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lent_queued
/-- info: 'Concurrency.LendWalk2.hop_travels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hop_travels
/-- info: 'Concurrency.LendWalk2.lent_queued_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lent_queued_tso
/-- info: 'Concurrency.LendWalk2.hop_travels_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hop_travels_tso

end Concurrency.LendWalk2
