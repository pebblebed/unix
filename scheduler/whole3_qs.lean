-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole3_qp

/-!
# scheduler/whole3_qs.lean

The third family's twin of scheduler/whole2_qs.lean (PLAN.md, X12b):
that module's statements and proofs over scheduler/whole3.lean's
program, the scheduler loop with the wake list's drain in batches, at
that program's pcs (scheduler/whole3_renum.py is the map), in
`Scheduler.Whole3`. What follows is that module's account with the
names and the pcs this family's: where it says "the second family" it
is this one that is meant, and where it says what the drain does
(that it takes its CPU's whole list and empties it), scheduler/
whole3_live.lean's header is the account that holds: a pass takes the
remainder or the list and makes at most a batch runnable.

A step of an agent's requeue in the joined system (scheduler/
whole3_qa.lean) keeps its invariant: `QI.astep`, and `QI.acall` for
an agent's next call. To scheduler/loop.lean's program a requeue is no
step: the abstract state stands.

The requeue's instructions, pcs 3 to 61 of scheduler/runqueue2.lean's
listing but the three no branch reaches, are of three kinds.

* Thirty-nine write no shared word (`QI.alocal`): the agent's roles stand,
  so the source and the excuses read off the agents are what they
  were, and its own clauses are evaluated at the pc, as
  runqueue2_loc.lean does.
* Four write a lock word (`QI.a13`, `QI.aserve`): the ticket taken
  is no CPU's and no agent's; the queue served has no CPU inside it.
* Thirteen store to a list word under the queue's lock. The list facts
  are scheduler/dlist.lean's (`DL.erase`, `DL.append`, `DL.linked`,
  `DL.frame`) from `JDF.toDL`, the excuses the loop's roles and the
  agents'; what the loop's CPUs and the other agents know stands
  because the store is to a word of the agent's own queue, of a
  thread on a list of it, or of the thread in mid-move (`AF`,
  `QI.amk`).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 2000

namespace Scheduler.Whole3
open Model Scheduler.Fifo
open Threads (BLOCKED RUNNING RUNNABLE WAKING)
open Scheduler.RunQueue2 (DL Ex NPRIO setQ setQ_ne setQ_same CpuOK)

variable {n m : Nat} {x : Joint n m} {a : Sys n} {Q : Nat → List Nat} {L : Lists n}

/-! ## An agent's step, as a state -/

/-- An agent's step that writes no shared word. -/
theorem astep_of {j : Fin m} {v : Nat} {c' : Cpu}
    (e : step RunQueue2.prog x.sa j v = { x.sa with cpu := upd x.sa.cpu j c' }) :
    astep x j v = { x with ag := upd x.ag j c' } := by
  unfold astep; rw [e]; rfl

/-- An agent's step that writes one. -/
theorem astep_of' {j : Fin m} {v : Nat} {c' : Cpu} {g' : Store}
    (e : step RunQueue2.prog x.sa j v = { x.sa with g := g', cpu := upd x.sa.cpu j c' }) :
    astep x j v = { p := { x.p with g := g' }, ag := upd x.ag j c' } := by
  unfold astep; rw [e]; rfl

/-! ## Roles after one agent moved -/

theorem ag_ex_iff {ag : Fin m → Cpu} {j : Fin m} {c' : Cpu} {P : Cpu → Prop}
    (hk : P c' ↔ P (ag j)) : (∃ j', P (upd ag j c' j')) ↔ ∃ j', P (ag j') := by
  constructor
  · rintro ⟨j', hj'⟩
    by_cases e : j' = j
    · subst e; rw [upd_same] at hj'; exact ⟨j', hk.1 hj'⟩
    · rw [upd_ne _ _ _ _ e] at hj'; exact ⟨j', hj'⟩
  · rintro ⟨j', hj'⟩
    by_cases e : j' = j
    · subst e; exact ⟨j', by rw [upd_same]; exact hk.2 hj'⟩
    · exact ⟨j', by rw [upd_ne _ _ _ _ e]; exact hj'⟩

theorem ag_ex_mono {ag : Fin m → Cpu} {j : Fin m} {c' : Cpu} {P : Cpu → Prop}
    (hk : P (ag j) → P c') (h : ∃ j', P (ag j')) : ∃ j', P (upd ag j c' j') := by
  obtain ⟨j', hj'⟩ := h
  by_cases e : j' = j
  · subst e; exact ⟨j', by rw [upd_same]; exact hk hj'⟩
  · exact ⟨j', by rw [upd_ne _ _ _ _ e]; exact hj'⟩

theorem ag_ex_of {ag : Fin m → Cpu} {j : Fin m} {c' : Cpu} {P : Cpu → Prop}
    (h : ∃ j', P (upd ag j c' j')) : P c' ∨ ∃ j', j' ≠ j ∧ P (ag j') := by
  obtain ⟨j', hj'⟩ := h
  by_cases e : j' = j
  · subst e; rw [upd_same] at hj'; exact Or.inl hj'
  · rw [upd_ne _ _ _ _ e] at hj'; exact Or.inr ⟨j', e, hj'⟩

theorem ag_all_upd {ag : Fin m → Cpu} {j : Fin m} {c' : Cpu} {P : Cpu → Prop}
    (h : ∀ j', P (ag j')) (hk : P c') : ∀ j', P (upd ag j c' j') := by
  intro j'
  by_cases e : j' = j
  · subst e; rw [upd_same]; exact hk
  · rw [upd_ne _ _ _ _ e]; exact h j'

/-! ## The loop's half against another source, another store -/

variable {s : Sys n} {F F' : Src} {X X' : Ex}

/-- `JQF` reads the source's `stale` and `held`. -/
theorem JQF.src_congr (h : JQF s Q F) (hs : ∀ i, F'.stale i ↔ F.stale i)
    (hh : ∀ q t, F'.held q t ↔ F.held q t) : JQF s Q F' where
  lock := h.lock
  qs := h.qs.congr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i hi => hi.imp id (hs i).2)
  cpu := h.cpu
  off := h.off
  one := h.one
  ctx := h.ctx
  fl := ⟨fun c hc hh' => h.fl.1 c hc ((hh _ _).1 hh'),
    fun q j hj hF => (hh _ _).2 (h.fl.2.1 q j hj ((hs _).1 hF)),
    fun q t ht => h.fl.2.2 q t ((hh _ _).1 ht)⟩

theorem J2F.src_congr (h : J2F s a Q L F) (hm : ∀ τ, F'.moving τ ↔ F.moving τ) :
    J2F s a Q L F' := fun τ => by rw [h τ, hm τ]

theorem MV.src_congr (h : MV s Q L F) (hm : ∀ τ, F'.moving τ → F.moving τ) : MV s Q L F' :=
  fun τ hτ => h τ (hm τ hτ)

/-- `JDF` with more excused: a thread on a list is not thread 0, so
the excuse of 0's `qprev` is no excuse. -/
theorem JDF.ex_mono (hq : ∀ i τ, τ ∈ Q i → τ ≠ 0) (h : JDF s Q X)
    (hp : ∀ b, b ≠ 0 → X.prev b → X'.prev b) (hl : ∀ τ, X.link τ → X'.link τ)
    (hu : ∀ τ, X.unl τ → X'.unl τ) : JDF s Q X' where
  mirror := fun i l1 b l2 e hn hnX =>
    h.mirror i l1 b l2 e hn fun hx => hnX (hp b (hq i b (by rw [e]; simp)) hx)
  memOf := fun q p τ hp' hm hn hnX => h.memOf q p τ hp' hm hn fun hx => hnX (hl τ hx)
  ofMem := fun τ h0 hn hnX => h.ofMem τ h0 hn fun hx => hnX (hu τ hx)
  pvH := h.pvH
  pvT := h.pvT
  lv := h.lv
  nxh := h.nxh

/-- The states agree on the loop's words after a store to another. -/
theorem E.gframe (he : E s a) (g' : Store) (hg : ∀ w, rm.keepW w = true → ∀ i, g' w i = s.g w i) :
    E ({ s with g := g' } : Sys n) a := by
  unfold E at he ⊢
  rw [← he]
  refine Sys.ext' ?_ rfl rfl
  show rm.store g' = rm.store s.g
  funext w i
  by_cases hw : rm.keepW w = true
  · simp [RMap.store, hw, hg w hw i]
  · simp [RMap.store, hw]

/-- The wake lists after a store to another word. -/
theorem JW.gframe (h : JW s L) (g' : Store) (hn : ∀ τ, g' "wnext" τ = s.g "wnext" τ)
    (hh : ∀ d, g' "whead" d = s.g "whead" d) : JW ({ s with g := g' } : Sys n) L := by
  have hw : ∀ τ b, WSucc s τ b ↔ WSucc ({ s with g := g' } : Sys n) τ b := by
    intro τ b; simp only [WSucc, hn]
  exact ⟨fun d => by
      show Chain _ (g' "whead" d) _
      rw [hh]; exact (h.chH d).congr_on fun τ _ b => hw τ b,
    fun c => (h.chD c).congr_on fun τ _ b => hw τ b, h.nodH, h.nodD, h.HH, h.DD, h.HD, h.bnd,
    fun c => (h.cpu c).congr hn (Or.inl (hh _)), h.lnk1, h.lnkM, h.ctx⟩

/-! ## A step that writes no shared word -/

/-- **An agent's step that changes its own pc and locals only, and no
role.** -/
theorem QI.alocal (h : QI x a Q L) (j : Fin m) (c' : Cpu)
    (hmov : ∀ τ, RunQueue2.moving c' τ ↔ RunQueue2.moving (x.ag j) τ)
    (hstale : ∀ i, RunQueue2.stale c' i ↔ RunQueue2.stale (x.ag j) i)
    (hprev : ∀ b, b ≠ 0 → RunQueue2.prevStale (x.ag j) b → RunQueue2.prevStale c' b)
    (hlink : ∀ τ, RunQueue2.linking (x.ag j) τ → RunQueue2.linking c' τ)
    (hunl : ∀ τ, RunQueue2.unlinked (x.ag j) τ → RunQueue2.unlinked c' τ)
    (hlk : RunQueue2.LockCpu (x.p.g "lk_owner" (c'.l "q")) (x.p.g "lk_next" (c'.l "q")) c')
    (hhold : RunQueue2.holding c' ↔ RunQueue2.holding (x.ag j))
    (hhq : RunQueue2.holding c' → c'.l "tk" = (x.ag j).l "tk" ∧ c'.l "q" = (x.ag j).l "q")
    (hcpu : CpuOK x.p.g Q c') (hrng : 3 ≤ c'.pc ∧ c'.pc ≤ 62) :
    QI ({ x with ag := upd x.ag j c' } : Joint n m) a Q L where
  ra := h.ra
  e := h.e
  o := h.o
  jq := h.jq.src_congr (fun i => ag_ex_iff (P := fun c => RunQueue2.stale c i) (hstale i))
    (fun q t => ag_ex_iff (P := fun c => RunQueue2.holding c ∧ c.l "q" = q ∧ c.l "tk" = t)
      ⟨fun ⟨h1, h2, h3⟩ => ⟨hhold.1 h1, (hhq h1).2 ▸ h2, (hhq h1).1 ▸ h3⟩,
       fun ⟨h1, h2, h3⟩ => ⟨hhold.2 h1, (hhq (hhold.2 h1)).2.trans h2,
         (hhq (hhold.2 h1)).1.trans h3⟩⟩)
  jw := h.jw
  s := h.s
  j2 := h.j2.src_congr (fun τ => ag_ex_iff (P := fun c => RunQueue2.moving c τ) (hmov τ))
  lqc := h.lqc
  mv := h.mv.src_congr (fun τ => (ag_ex_iff (P := fun c => RunQueue2.moving c τ) (hmov τ)).1)
  jd := h.jd.ex_mono (fun i τ hτ => h.jq.qs.mem_ne_zero hτ)
    (fun b hb => ag_ex_mono (P := fun c => RunQueue2.prevStale c b) (hprev b hb))
    (fun τ => ag_ex_mono (P := fun c => RunQueue2.linking c τ) (hlink τ))
    (fun τ => ag_ex_mono (P := fun c => RunQueue2.unlinked c τ) (hunl τ))
  jp := h.jp
  ag := ag_all_upd (P := fun c => CpuOK x.p.g Q c) h.ag hcpu
  rng := ag_all_upd (P := fun c => 3 ≤ c.pc ∧ c.pc ≤ 62) h.rng hrng
  alk := by
    refine ⟨ag_all_upd (P := fun c => RunQueue2.LockCpu (x.p.g "lk_owner" (c.l "q"))
      (x.p.g "lk_next" (c.l "q")) c) h.alk.1 hlk, fun j1 j2 hne h1 h2 hq => ?_⟩
    by_cases e1 : j1 = j <;> by_cases e2 : j2 = j
    · exact absurd (e1.trans e2.symm) hne
    · subst e1; simp only [upd_same, upd_ne _ _ _ _ e2] at h1 h2 hq ⊢
      rw [(hhq h1).1]; exact h.alk.2 _ _ hne (hhold.1 h1) h2 ((hhq h1).2.symm.trans hq)
    · subst e2; simp only [upd_same, upd_ne _ _ _ _ e1] at h1 h2 hq ⊢
      rw [(hhq h2).1]; exact h.alk.2 _ _ hne h1 (hhold.1 h2) (hq.trans (hhq h2).2)
    · simp only [upd_ne _ _ _ _ e1, upd_ne _ _ _ _ e2] at h1 h2 hq ⊢
      exact h.alk.2 _ _ hne h1 h2 hq
  mvU := by
    intro j1 j2 τ h1 h2
    by_cases e1 : j1 = j <;> by_cases e2 : j2 = j
    · exact e1.trans e2.symm
    · subst e1; simp only [upd_same, upd_ne _ _ _ _ e2] at h1 h2
      exact h.mvU _ _ τ ((hmov τ).1 h1) h2
    · subst e2; simp only [upd_same, upd_ne _ _ _ _ e1] at h1 h2
      exact h.mvU _ _ τ h1 ((hmov τ).1 h2)
    · simp only [upd_ne _ _ _ _ e1, upd_ne _ _ _ _ e2] at h1 h2; exact h.mvU _ _ τ h1 h2

set_option hygiene false in
/-- `QI.alocal`'s obligations by evaluation at the pc, but the agent's
own clauses. -/
macro "ag_roles " hp:ident : tactic =>
  `(tactic| (
      refine QI.alocal h j _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro τ; simp [RunQueue2.moving, $hp:ident, upd_apply]
      · intro i; (simp [RunQueue2.stale, $hp:ident, upd_apply]) <;> first | omega | (simp_all; done)
      · intro b hb; (simp [RunQueue2.prevStale, $hp:ident, upd_apply]) <;> omega
      · intro τ; simp [RunQueue2.linking, $hp:ident, upd_apply]
      · intro τ; simp [RunQueue2.unlinked, $hp:ident, upd_apply]
      · have hl := h.alk.1 j
        (simp [RunQueue2.LockCpu, RunQueue2.holding, RunQueue2.freshSv, RunQueue2.inCrit,
               $hp:ident, upd_apply] at hl ⊢) <;> omega
      · simp [RunQueue2.holding, $hp:ident, upd_apply]
      · simp [RunQueue2.holding, $hp:ident, upd_apply]
      rotate_left 1
      · simp [$hp:ident]))

set_option hygiene false in
/-- A local step, whole. -/
macro "ag_local " hp:ident : tactic =>
  `(tactic| (
      ag_roles $hp
      have hf := h.ag j
      (simp [RunQueue2.cpuOK_iff, RunQueue2.found, RunQueue2.notFound, NPRIO, RunQueue2.NTHREADS,
             $hp:ident, upd_apply] at hf ⊢) <;>
        first | exact hf | omega | (split <;> omega) | (simp_all; done)))

set_option hygiene false in
/-- The same at a branch, with the branch's condition. -/
macro "ag_local' " hp:ident hc:ident : tactic =>
  `(tactic| (
      refine QI.alocal h j _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro τ; simp [RunQueue2.moving, $hp:ident, $hc:ident, upd_apply]
      · intro i; (simp [RunQueue2.stale, $hp:ident, $hc:ident, upd_apply]) <;>
          first | omega | (simp_all; done)
      · intro b hb; (simp [RunQueue2.prevStale, $hp:ident, $hc:ident, upd_apply]) <;> omega
      · intro τ; simp [RunQueue2.linking, $hp:ident, $hc:ident, upd_apply]
      · intro τ; simp [RunQueue2.unlinked, $hp:ident, $hc:ident, upd_apply]
      · have hl := h.alk.1 j
        (simp [RunQueue2.LockCpu, RunQueue2.holding, RunQueue2.freshSv, RunQueue2.inCrit,
               $hp:ident, $hc:ident, upd_apply] at hl ⊢) <;> omega
      · simp [RunQueue2.holding, $hp:ident, upd_apply]
      · simp [RunQueue2.holding, $hp:ident, upd_apply]
      · have hf := h.ag j
        (simp [RunQueue2.cpuOK_iff, RunQueue2.found, RunQueue2.notFound, NPRIO,
               RunQueue2.NTHREADS, $hp:ident, $hc:ident, upd_apply] at hf ⊢) <;>
          first | exact hf | omega | (split <;> omega) | (simp_all; done)
      · simp [$hp:ident]))

theorem QI.a3 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 3) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 3 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 4, l := upd (x.ag j).l "t" (if v < 64 then v else 0) } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp

theorem QI.a4 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 4) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 4 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 5, l := upd (x.ag j).l "t" ((x.ag j).l "t" + 1) } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp

theorem QI.a5 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 5) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 5 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 6, l := upd (x.ag j).l "p" (if v < 4 then v else 0) } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp

theorem QI.a6 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 6) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 6 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 7, l := upd (x.ag j).l "on" (x.p.g "qof" ((x.ag j).l "t")) } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp

theorem QI.a7 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 7) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 7 := hp
  by_cases hc : (x.ag j).l "on" = 0
  · have e : step RunQueue2.prog x.sa j v =
        { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 8 } } := by
      have hc' : (x.sa.cpu j).l "on" = 0 := hc
      step_simp hp' <;> simp [hc'] <;> rfl
    rw [astep_of e]; ag_local' hp hc
  · have e : step RunQueue2.prog x.sa j v =
        { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 11 } } := by
      have hc' : ¬ (x.sa.cpu j).l "on" = 0 := hc
      step_simp hp' <;> simp [hc'] <;> rfl
    rw [astep_of e]; ag_local' hp hc

theorem QI.a8 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 8) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 8 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 9, l := upd (x.ag j).l "rq" (0) } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp

theorem QI.a9 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 9) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 9 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 62 } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp

theorem QI.a11 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 11) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 11 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 12, l := upd (x.ag j).l "q" ((x.ag j).l "on" - 1) } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp

theorem QI.a12 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 12) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 12 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 13 } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp

theorem QI.a14 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 14) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 14 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 15, l := upd (x.ag j).l "sv" (x.p.g "lk_owner" ((x.ag j).l "q")) } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp

theorem QI.a15 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 15) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 15 := hp
  by_cases hc : (x.ag j).l "sv" = (x.ag j).l "tk"
  · have e : step RunQueue2.prog x.sa j v =
        { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 19 } } := by
      have hc' : (x.sa.cpu j).l "sv" = (x.sa.cpu j).l "tk" := hc
      step_simp hp' <;> simp [hc'] <;> rfl
    rw [astep_of e]; ag_local' hp hc
  · have e : step RunQueue2.prog x.sa j v =
        { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 16 } } := by
      have hc' : ¬ (x.sa.cpu j).l "sv" = (x.sa.cpu j).l "tk" := hc
      step_simp hp' <;> simp [hc'] <;> rfl
    rw [astep_of e]; ag_local' hp hc

theorem QI.a16 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 16) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 16 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 17 } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp

theorem QI.a17 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 17) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 17 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 18, l := upd (x.ag j).l "sv" (x.p.g "lk_owner" ((x.ag j).l "q")) } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp

theorem QI.a18 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 18) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 18 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 15 } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp

theorem QI.a19 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 19) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 19 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 20, l := upd (x.ag j).l "on" (x.p.g "qof" ((x.ag j).l "t")) } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp

theorem QI.a20 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 20) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 20 := hp
  by_cases hc : (x.ag j).l "on" = (x.ag j).l "q" + 1
  · have e : step RunQueue2.prog x.sa j v =
        { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 26 } } := by
      have hc' : (x.sa.cpu j).l "on" = (x.sa.cpu j).l "q" + 1 := hc
      step_simp hp' <;> simp [hc'] <;> rfl
    rw [astep_of e]; ag_local' hp hc
  · have e : step RunQueue2.prog x.sa j v =
        { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 21 } } := by
      have hc' : ¬ (x.sa.cpu j).l "on" = (x.sa.cpu j).l "q" + 1 := hc
      step_simp hp' <;> simp [hc'] <;> rfl
    rw [astep_of e]; ag_local' hp hc

theorem QI.a22 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 22) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 22 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 23 } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp

theorem QI.a23 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 23) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 23 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 24, l := upd (x.ag j).l "rq" (0) } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp

theorem QI.a24 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 24) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 24 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 62 } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp

theorem QI.a26 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 26) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 26 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 27, l := upd (x.ag j).l "lv" (x.p.g "qlv" ((x.ag j).l "t")) } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp

theorem QI.a27 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 27) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 27 := hp
  by_cases hc : (x.ag j).l "lv" = (x.ag j).l "p"
  · have e : step RunQueue2.prog x.sa j v =
        { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 28 } } := by
      have hc' : (x.sa.cpu j).l "lv" = (x.sa.cpu j).l "p" := hc
      step_simp hp' <;> simp [hc'] <;> rfl
    rw [astep_of e]; ag_local' hp hc
  · have e : step RunQueue2.prog x.sa j v =
        { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 33 } } := by
      have hc' : ¬ (x.sa.cpu j).l "lv" = (x.sa.cpu j).l "p" := hc
      step_simp hp' <;> simp [hc'] <;> rfl
    rw [astep_of e]; ag_local' hp hc

theorem QI.a29 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 29) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 29 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 30 } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp

theorem QI.a30 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 30) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 30 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 31, l := upd (x.ag j).l "rq" (1) } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp

theorem QI.a31 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 31) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 31 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 62 } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp

theorem QI.a33 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 33) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 33 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 34, l := upd (x.ag j).l "lv" (x.p.g "qlv" ((x.ag j).l "t")) } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp

theorem QI.a35 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 35) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 35 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 36, l := upd (x.ag j).l "pv" (x.p.g "qprev" ((x.ag j).l "t")) } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp

theorem QI.a36 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 36) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 36 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 37, l := upd (x.ag j).l "nx" (x.p.g "qnext" ((x.ag j).l "t")) } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp

theorem QI.a37 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 37) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 37 := hp
  by_cases hc : (x.ag j).l "pv" = 0
  · have e : step RunQueue2.prog x.sa j v =
        { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 38 } } := by
      have hc' : (x.sa.cpu j).l "pv" = 0 := hc
      step_simp hp' <;> simp [hc'] <;> rfl
    rw [astep_of e]; ag_local' hp hc
  · have e : step RunQueue2.prog x.sa j v =
        { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 40 } } := by
      have hc' : ¬ (x.sa.cpu j).l "pv" = 0 := hc
      step_simp hp' <;> simp [hc'] <;> rfl
    rw [astep_of e]; ag_local' hp hc

theorem QI.a39 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 39) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 39 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 41 } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp

theorem QI.a41 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 41) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 41 := hp
  by_cases hc : (x.ag j).l "nx" = 0
  · have e : step RunQueue2.prog x.sa j v =
        { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 42 } } := by
      have hc' : (x.sa.cpu j).l "nx" = 0 := hc
      step_simp hp' <;> simp [hc'] <;> rfl
    rw [astep_of e]; ag_local' hp hc
  · have e : step RunQueue2.prog x.sa j v =
        { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 44 } } := by
      have hc' : ¬ (x.sa.cpu j).l "nx" = 0 := hc
      step_simp hp' <;> simp [hc'] <;> rfl
    rw [astep_of e]; ag_local' hp hc

theorem QI.a43 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 43) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 43 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 45 } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp

theorem QI.a46 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 46) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 46 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 47, l := upd (x.ag j).l "i" ((x.ag j).l "q" * 4 + (x.ag j).l "p") } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp

theorem QI.a48 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 48) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 48 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 49, l := upd (x.ag j).l "hh" (x.p.g "qhead" ((x.ag j).l "i")) } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp

theorem QI.a49 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 49) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 49 := hp
  by_cases hc : (x.ag j).l "hh" = 0
  · have e : step RunQueue2.prog x.sa j v =
        { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 50 } } := by
      have hc' : (x.sa.cpu j).l "hh" = 0 := hc
      step_simp hp' <;> simp [hc'] <;> rfl
    rw [astep_of e]; ag_local' hp hc
  · have e : step RunQueue2.prog x.sa j v =
        { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 53 } } := by
      have hc' : ¬ (x.sa.cpu j).l "hh" = 0 := hc
      step_simp hp' <;> simp [hc'] <;> rfl
    rw [astep_of e]; ag_local' hp hc

theorem QI.a52 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 52) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 52 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 56 } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp

theorem QI.a53 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 53) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 53 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 54, l := upd (x.ag j).l "tl" (x.p.g "qtail" ((x.ag j).l "i")) } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp

theorem QI.a60 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 60) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 60 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 61 } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp

theorem QI.a61 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 61) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 61 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 62, l := upd (x.ag j).l "rq" (1) } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]; ag_local hp


/-- The removal's index: where the thread stands is read from its
membership words, which say so of a thread on a list of the locked
queue. -/
theorem QI.a34 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 34) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 34 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 35, l := upd (x.ag j).l "i" ((x.ag j).l "q" * 4 + (x.ag j).l "lv") } } := by
    step_simp hp' <;> rfl
  rw [astep_of e]
  have hon := h.ag_on j (Or.inr (Or.inr hp))
  ag_roles hp
  have hf := h.ag j
  simp [RunQueue2.cpuOK_iff, RunQueue2.found, RunQueue2.notFound, NPRIO, RunQueue2.NTHREADS,
        hp, upd_apply] at hf ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hf
  rw [← h4] at hon
  exact ⟨h1, h2, h3, hon.1, hon.2⟩

/-- An agent that has returned calls again. -/
theorem QI.acall (h : QI x a Q L) (j : Fin m) (hp : (x.ag j).pc = 62) : QI (acall x j) a Q L := by
  unfold Whole3.acall
  ag_local hp

/-! ## The loop's half after a store by an agent -/

variable {s : Sys n} {F F' : Src} {X X' : Ex}

/-- The list facts read three words. -/
theorem JDF.gframe (h : JDF s Q X) (g' : Store) (hp : ∀ τ, g' "qprev" τ = s.g "qprev" τ)
    (ho : ∀ τ, g' "qof" τ = s.g "qof" τ) (hl : ∀ τ, g' "qlv" τ = s.g "qlv" τ) :
    JDF ({ s with g := g' } : Sys n) Q X where
  mirror := fun i l1 b l2 e hn hnX => by
    show g' "qprev" b = _; rw [hp]; exact h.mirror i l1 b l2 e hn hnX
  memOf := fun q p τ hp' hm hn hnX => by
    show g' "qof" τ = _ ∧ g' "qlv" τ = _; rw [ho, hl]; exact h.memOf q p τ hp' hm hn hnX
  ofMem := fun τ h0 hn hnX => by
    show g' "qlv" τ < _ ∧ τ ∈ Q ((g' "qof" τ - 1) * NPRIO + g' "qlv" τ)
    rw [ho, hl]; exact h.ofMem τ (by rw [← ho]; exact h0) hn hnX
  pvH := fun c hc => by
    show g' "qprev" _ = 0 ∨ _; rw [hp]; exact h.pvH c hc
  pvT := fun c hc => by
    show g' "qprev" _ = _ ∨ _; rw [hp]; exact h.pvT c hc
  lv := fun c hc => by
    show g' "qlv" _ = _; rw [hl]; exact h.lv c hc
  nxh := h.nxh

theorem JP.gframe (h : JP s) (g' : Store) (ho : ∀ τ, g' "qof" τ = s.g "qof" τ) :
    JP ({ s with g := g' } : Sys n) :=
  ⟨fun c τ hu => by show g' "qof" τ = _; rw [ho]; exact h.pop c τ hu,
   fun c τ hl => by show g' "qof" τ = _; rw [ho]; exact h.lnk c τ hl⟩

/-! ## The lock's two fetch-and-adds -/

/-- The store after a ticket is taken at lock `q`, and after the next
is served. -/
def gT (g : Store) (q : Nat) : Store := g.set "lk_next" q (g "lk_next" q + 1)
def gS (g : Store) (q : Nat) : Store := g.set "lk_owner" q (g "lk_owner" q + 1)

theorem gT_owner (g : Store) (q q' : Nat) : gT g q "lk_owner" q' = g "lk_owner" q' := by
  simp [gT, Store.set_def]
theorem gT_le (g : Store) (q q' : Nat) : g "lk_next" q' ≤ gT g q "lk_next" q' := set_inc_le _ _ _ _
theorem gT_same (g : Store) (q : Nat) : gT g q "lk_next" q = g "lk_next" q + 1 := by
  simp [gT, Store.set_def]
theorem gS_next (g : Store) (q q' : Nat) : gS g q "lk_next" q' = g "lk_next" q' := by
  simp [gS, Store.set_def]
theorem gS_same (g : Store) (q : Nat) : gS g q "lk_owner" q = g "lk_owner" q + 1 := by
  simp [gS, Store.set_def]
theorem gS_ne (g : Store) {q q' : Nat} (h : q' ≠ q) : gS g q "lk_owner" q' = g "lk_owner" q' := by
  simp [gS, Store.set_def, h]

/-- **An agent's step that writes a lock word and no other.** -/
theorem QI.alockw (h : QI x a Q L) (j : Fin m) (c' : Cpu) (g' : Store)
    (hsame : ∀ w, w ≠ "lk_owner" → w ≠ "lk_next" → g' w = x.p.g w)
    (hmov : ∀ τ, RunQueue2.moving c' τ ↔ RunQueue2.moving (x.ag j) τ)
    (hstale : ∀ i, RunQueue2.stale c' i ↔ RunQueue2.stale (x.ag j) i)
    (hprev : ∀ b, b ≠ 0 → RunQueue2.prevStale (x.ag j) b → RunQueue2.prevStale c' b)
    (hlink : ∀ τ, RunQueue2.linking (x.ag j) τ → RunQueue2.linking c' τ)
    (hunl : ∀ τ, RunQueue2.unlinked (x.ag j) τ → RunQueue2.unlinked c' τ)
    (hlock : LockInv ({ x.p with g := g' } : Sys n))
    (hfl : FLock ({ x.p with g := g' } : Sys n) (srcOf (upd x.ag j c')))
    (halk : AgLock g' (upd x.ag j c'))
    (hcpu : CpuOK g' Q c') (hrng : 3 ≤ c'.pc ∧ c'.pc ≤ 62) :
    QI ({ p := { x.p with g := g' }, ag := upd x.ag j c' } : Joint n m) a Q L := by
  have hw : ∀ w, (w ≠ "lk_owner" ∧ w ≠ "lk_next") → ∀ i, g' w i = x.p.g w i :=
    fun w hw i => by rw [hsame w hw.1 hw.2]
  have hQ0 : ∀ i τ, τ ∈ Q i → τ ≠ 0 := fun i τ hτ => h.jq.qs.mem_ne_zero hτ
  exact {
    ra := h.ra
    e := h.e.gframe g' (fun w hk i => hw w ⟨by rintro rfl; exact absurd hk (by decide),
      by rintro rfl; exact absurd hk (by decide)⟩ i)
    o := h.o
    jq := {
      lock := hlock
      qs := h.jq.qs.congr (fun i => hw _ ⟨by decide, by decide⟩ i)
        (fun i => hw _ ⟨by decide, by decide⟩ i) (fun i => hw _ ⟨by decide, by decide⟩ i)
        (fun i hi => hi.imp id (ag_ex_iff (P := fun c => RunQueue2.stale c i) (hstale i)).2)
      cpu := fun c => (h.jq.cpu c).lockw (fun i => hw _ ⟨by decide, by decide⟩ i)
        (fun i => hw _ ⟨by decide, by decide⟩ i) (fun i => hw _ ⟨by decide, by decide⟩ i)
      off := h.jq.off
      one := h.jq.one
      ctx := h.jq.ctx
      fl := hfl }
    jw := h.jw.gframe g' (fun τ => hw _ ⟨by decide, by decide⟩ τ)
      (fun d => hw _ ⟨by decide, by decide⟩ d)
    s := fun τ => by
      have e : g' "state" τ = x.p.g "state" τ := hw _ ⟨by decide, by decide⟩ τ
      show (_ → g' "state" τ = _ ∧ _) ∧ (_ → _ = g' "state" τ)
      rw [e]; exact h.s τ
    j2 := h.j2.src_congr (fun τ => ag_ex_iff (P := fun c => RunQueue2.moving c τ) (hmov τ))
    lqc := h.lqc
    mv := h.mv.src_congr (fun τ => (ag_ex_iff (P := fun c => RunQueue2.moving c τ) (hmov τ)).1)
    jd := (h.jd.gframe g' (fun τ => hw _ ⟨by decide, by decide⟩ τ)
        (fun τ => hw _ ⟨by decide, by decide⟩ τ) (fun τ => hw _ ⟨by decide, by decide⟩ τ)).ex_mono hQ0
      (fun b hb => ag_ex_mono (P := fun c => RunQueue2.prevStale c b) (hprev b hb))
      (fun τ => ag_ex_mono (P := fun c => RunQueue2.linking c τ) (hlink τ))
      (fun τ => ag_ex_mono (P := fun c => RunQueue2.unlinked c τ) (hunl τ))
    jp := h.jp.gframe g' (fun τ => hw _ ⟨by decide, by decide⟩ τ)
    ag := ag_all_upd (P := fun c => CpuOK g' Q c)
      (fun j' => (h.ag j').congr (fun _ p' _ => hw _ ⟨by decide, by decide⟩ _)
        (fun _ p' _ => hw _ ⟨by decide, by decide⟩ _) (fun _ _ _ => rfl)
        (fun _ => ⟨hw _ ⟨by decide, by decide⟩ _, hw _ ⟨by decide, by decide⟩ _,
          hw _ ⟨by decide, by decide⟩ _, hw _ ⟨by decide, by decide⟩ _⟩)
        (fun _ _ => hw _ ⟨by decide, by decide⟩ _)) hcpu
    rng := ag_all_upd (P := fun c => 3 ≤ c.pc ∧ c.pc ≤ 62) h.rng hrng
    alk := halk
    mvU := by
      intro j1 j2 τ h1 h2
      by_cases e1 : j1 = j <;> by_cases e2 : j2 = j
      · exact e1.trans e2.symm
      · subst e1; simp only [upd_same, upd_ne _ _ _ _ e2] at h1 h2
        exact h.mvU _ _ τ ((hmov τ).1 h1) h2
      · subst e2; simp only [upd_same, upd_ne _ _ _ _ e1] at h1 h2
        exact h.mvU _ _ τ h1 ((hmov τ).1 h2)
      · simp only [upd_ne _ _ _ _ e1, upd_ne _ _ _ _ e2] at h1 h2; exact h.mvU _ _ τ h1 h2 }

set_option hygiene false in
/-- The role obligations of `QI.alockw`, by evaluation at the pc. -/
macro "ag_lroles " hp:ident : tactic =>
  `(tactic| (
      refine QI.alockw h j _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro w h1 h2; funext i; simp [gT, gS, Store.set_def, h1, h2]
      · intro τ; simp [RunQueue2.moving, $hp:ident, upd_apply]
      · intro i; (simp [RunQueue2.stale, $hp:ident, upd_apply]) <;> first | omega | (simp_all; done)
      · intro b hb; (simp [RunQueue2.prevStale, $hp:ident, upd_apply]) <;> omega
      · intro τ; simp [RunQueue2.linking, $hp:ident, upd_apply]
      · intro τ; simp [RunQueue2.unlinked, $hp:ident, upd_apply]
      rotate_left 3
      · have hf := h.ag j
        (simp [RunQueue2.cpuOK_iff, RunQueue2.found, RunQueue2.notFound, NPRIO,
               RunQueue2.NTHREADS, $hp:ident, upd_apply, Store.set_def] at hf ⊢) <;>
          first | exact hf | omega | (simp_all; done)
      · simp [$hp:ident]))

/-- Taking a ticket: the fetch-add on `lk_next`. The ticket is the
word's old value, above every ticket issued. -/
theorem QI.a13 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 13) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 13 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with g := gT x.p.g ((x.ag j).l "q"), cpu := upd x.sa.cpu j { x.ag j with pc := 14, l := upd (x.ag j).l "tk" (x.p.g "lk_next" ((x.ag j).l "q")) } } := by
    step_simp hp' <;> first | rfl | exact ⟨rfl, rfl⟩
  rw [astep_of' e]
  have hnh : ¬ RunQueue2.holding (x.ag j) := by unfold RunQueue2.holding; omega
  obtain ⟨l1, l2, l3⟩ := h.jq.lock
  obtain ⟨f1, f2, f3⟩ := h.jq.fl
  ag_lroles hp
  · -- the loop's CPUs' tickets
    refine ⟨fun q => ?_, fun c => ?_, l3⟩
    · show gT x.p.g ((x.ag j).l "q") "lk_owner" q ≤ gT x.p.g ((x.ag j).l "q") "lk_next" q
      rw [gT_owner]; exact Nat.le_trans (l1 q) (gT_le _ _ _)
    · show LockCpu (gT x.p.g ((x.ag j).l "q") "lk_owner" _) (gT x.p.g ((x.ag j).l "q") "lk_next" _) _
      rw [gT_owner]
      obtain ⟨a1, a2, a3⟩ := l2 c
      refine ⟨fun hh => ⟨(a1 hh).1, Nat.lt_of_lt_of_le (a1 hh).2 ?_⟩, a2, a3⟩
      exact gT_le _ _ _
  · -- the source against the locks
    refine ⟨fun c hc hh => ?_, fun q jj hjj hF => ?_, fun q t ht => ?_⟩
    · rcases ag_ex_of (P := fun c' => RunQueue2.holding c' ∧ c'.l "q" = _ ∧ c'.l "tk" = _) hh
        with ⟨-, hq, htk⟩ | ⟨j', hj', hh'⟩
      · simp [upd_apply] at hq htk
        have := ((l2 c).1 hc).2
        change ltk (x.p.cpu c) < x.p.g "lk_next" (lq (x.p.cpu c)) at this
        have e1 : lq (x.p.cpu c) = (x.ag j).l "q" := hq.symm
        have e2 : ltk (x.p.cpu c) = x.p.g "lk_next" ((x.ag j).l "q") := htk.symm
        rw [e1, e2] at this; omega
      · exact f1 c hc ⟨j', hh'⟩
    · show (srcOf _).held q (gT x.p.g ((x.ag j).l "q") "lk_owner" q)
      rw [gT_owner]
      have hF' : (srcOf x.ag).stale (q * 4 + jj) := by
        rcases ag_ex_of (P := fun c' => RunQueue2.stale c' _) hF with hs | ⟨j', -, hs⟩
        · simp [RunQueue2.stale] at hs
        · exact ⟨j', hs⟩
      obtain ⟨j', hj'⟩ := f2 q jj hjj hF'
      have hne : j' ≠ j := fun e => hnh (e ▸ hj'.1)
      exact ⟨j', by rw [upd_ne _ _ _ _ hne]; exact hj'⟩
    · show t < gT x.p.g ((x.ag j).l "q") "lk_next" q
      rcases ag_ex_of (P := fun c' => RunQueue2.holding c' ∧ c'.l "q" = _ ∧ c'.l "tk" = _) ht
        with ⟨-, hq, htk⟩ | ⟨j', hj', hh'⟩
      · simp [upd_apply] at hq htk
        rw [← hq, gT_same, ← htk]; omega
      · exact Nat.lt_of_lt_of_le (f3 q t ⟨j', hh'⟩) (gT_le _ _ _)
  · -- the agents' tickets
    refine ⟨fun j' => ?_, fun j1 j2 hne h1 h2 hq => ?_⟩
    · by_cases e : j' = j
      · subst e; rw [upd_same]
        have := l1 ((x.ag j').l "q")
        simp only [RunQueue2.LockCpu, RunQueue2.holding, RunQueue2.freshSv, RunQueue2.inCrit]
        simp [upd_apply, gT_same, gT_owner]
        omega
      · rw [upd_ne _ _ _ _ e]
        show RunQueue2.LockCpu (gT x.p.g ((x.ag j).l "q") "lk_owner" _) (gT x.p.g ((x.ag j).l "q") "lk_next" _) _
        rw [gT_owner]
        obtain ⟨a1, a2, a3⟩ := h.alk.1 j'
        exact ⟨fun hh => ⟨(a1 hh).1, Nat.lt_of_lt_of_le (a1 hh).2 (gT_le _ _ _)⟩, a2, a3⟩
    · by_cases e1 : j1 = j <;> by_cases e2 : j2 = j
      · exact absurd (e1.trans e2.symm) hne
      · subst e1; simp only [upd_same, upd_ne _ _ _ _ e2] at h1 h2 hq ⊢
        simp [upd_apply] at hq ⊢
        have := ((h.alk.1 j2).1 h2).2
        rw [← hq] at this; omega
      · subst e2; simp only [upd_same, upd_ne _ _ _ _ e1] at h1 h2 hq ⊢
        simp [upd_apply] at hq ⊢
        have := ((h.alk.1 j1).1 h1).2
        rw [hq] at this; omega
      · simp only [upd_ne _ _ _ _ e1, upd_ne _ _ _ _ e2] at h1 h2 hq ⊢
        exact h.alk.2 _ _ hne h1 h2 hq

/-- Serving the next ticket: the fetch-add on `lk_owner`, at each of
the requeue's three releases. No CPU of the loop is inside the queue,
and none holds the ticket served. -/
theorem QI.aserve (h : QI x a Q L) (j : Fin m)
    (hp : (x.ag j).pc = 21 ∨ (x.ag j).pc = 28 ∨ (x.ag j).pc = 59) :
    QI ({ p := { x.p with g := gS x.p.g ((x.ag j).l "q") },
          ag := upd x.ag j { x.ag j with pc := (x.ag j).pc + 1, l := upd (x.ag j).l "_" (x.p.g "lk_owner" ((x.ag j).l "q")) } } : Joint n m) a Q L := by
  have hcr : RunQueue2.inCrit (x.ag j) := by unfold RunQueue2.inCrit; omega
  have hh : RunQueue2.holding (x.ag j) := ag_holding_of_inCrit hcr
  have htk : (x.ag j).l "tk" = x.p.g "lk_owner" ((x.ag j).l "q") := (h.alk.1 j).2.2 hcr
  have hlt := (h.alk.1 j).1 hh
  obtain ⟨l1, l2, l3⟩ := h.jq.lock
  obtain ⟨f1, f2, f3⟩ := h.jq.fl
  have hnoc : ∀ c, inCrit (x.p.cpu c) → lq (x.p.cpu c) ≠ (x.ag j).l "q" := fun c hc => h.excl hc hcr
  have hnot : ∀ c, holding (x.p.cpu c) → lq (x.p.cpu c) = (x.ag j).l "q" →
      ltk (x.p.cpu c) ≠ x.p.g "lk_owner" ((x.ag j).l "q") :=
    fun c hc e e' => f1 c hc ⟨j, hh, e.symm, by rw [htk, e']⟩
  rcases hp with hp | hp | hp <;>
  ( ag_lroles hp
    · -- the loop's CPUs' tickets
      refine ⟨fun q0 => ?_, fun c => ?_, l3⟩
      · show gS x.p.g ((x.ag j).l "q") "lk_owner" q0 ≤ gS x.p.g ((x.ag j).l "q") "lk_next" q0
        rw [gS_next]
        by_cases e : q0 = (x.ag j).l "q"
        · subst e; rw [gS_same]; omega
        · rw [gS_ne _ e]; exact l1 q0
      · show LockCpu (gS x.p.g ((x.ag j).l "q") "lk_owner" (lq (x.p.cpu c)))
          (gS x.p.g ((x.ag j).l "q") "lk_next" (lq (x.p.cpu c))) (x.p.cpu c)
        rw [gS_next]
        obtain ⟨a1, a2, a3⟩ := l2 c
        by_cases e : lq (x.p.cpu c) = (x.ag j).l "q"
        · rw [e, gS_same]; rw [e] at a1 a2 a3
          refine ⟨fun hc => ⟨?_, (a1 hc).2⟩, fun hc => ?_, fun hc => ?_⟩
          · have := (a1 hc).1; have := hnot c hc e; omega
          · have := a2 hc; omega
          · exact absurd e (hnoc c hc)
        · rw [gS_ne _ e]; exact ⟨a1, a2, a3⟩
    · -- the source against the locks
      refine ⟨fun c hc hh' => ?_, fun q0 jj hjj hF => ?_, fun q0 t ht => ?_⟩
      · rcases ag_ex_of (P := fun c' => RunQueue2.holding c' ∧ c'.l "q" = _ ∧ c'.l "tk" = _) hh'
          with ⟨hc'h, -, -⟩ | ⟨j', hj', hh''⟩
        · simp [RunQueue2.holding, hp] at hc'h
        · exact f1 c hc ⟨j', hh''⟩
      · show (srcOf _).held q0 (gS x.p.g ((x.ag j).l "q") "lk_owner" q0)
        rcases ag_ex_of (P := fun c' => RunQueue2.stale c' _) hF with hs | ⟨j', hj', hs⟩
        · simp [RunQueue2.stale, hp] at hs
        · have hr' := (h.rng j').2
          have hsp := hs.2
          have hcr' : RunQueue2.inCrit (x.ag j') := by unfold RunQueue2.inCrit; omega
          have hi' : ∃ p', p' < 4 ∧ (x.ag j').l "i" = (x.ag j').l "q" * 4 + p' := by
            by_cases h1 : (x.ag j').pc = 52 ∨ (x.ag j').pc = 56
            · exact ⟨_, (h.ag j').pRq (by omega), (h.ag j').iIns (by omega)⟩
            · obtain ⟨hi, hlv⟩ := (h.ag j').iRm (by omega); exact ⟨_, hlv, hi⟩
          obtain ⟨p', hp'', hi'⟩ := hi'
          have hq0 : (x.ag j').l "q" = q0 := (idx_inj hp'' hjj (hi'.symm.trans hs.1)).1
          have hne : q0 ≠ (x.ag j).l "q" := fun e => hj' (h.aexcl hcr' hcr (hq0.trans e))
          rw [gS_ne _ hne]
          obtain ⟨j'', hj''⟩ := f2 q0 jj hjj ⟨j', hs⟩
          have hne' : j'' ≠ j := fun e => hne (by rw [← hj''.2.1, e])
          exact ⟨j'', by rw [upd_ne _ _ _ _ hne']; exact hj''⟩
      · show t < gS x.p.g ((x.ag j).l "q") "lk_next" q0
        rw [gS_next]
        rcases ag_ex_of (P := fun c' => RunQueue2.holding c' ∧ c'.l "q" = _ ∧ c'.l "tk" = _) ht
          with ⟨hc'h, -, -⟩ | ⟨j', hj', hh''⟩
        · simp [RunQueue2.holding, hp] at hc'h
        · exact f3 q0 t ⟨j', hh''⟩
    · -- the agents' tickets
      refine ⟨fun j' => ?_, fun j1 j2 hne h1 h2 hq => ?_⟩
      · by_cases e : j' = j
        · subst e; rw [upd_same]
          simp [RunQueue2.LockCpu, RunQueue2.holding, RunQueue2.freshSv, RunQueue2.inCrit, hp]
        · rw [upd_ne _ _ _ _ e]
          show RunQueue2.LockCpu (gS x.p.g ((x.ag j).l "q") "lk_owner" ((x.ag j').l "q"))
            (gS x.p.g ((x.ag j).l "q") "lk_next" ((x.ag j').l "q")) (x.ag j')
          rw [gS_next]
          obtain ⟨a1, a2, a3⟩ := h.alk.1 j'
          by_cases eq : (x.ag j').l "q" = (x.ag j).l "q"
          · rw [eq, gS_same]; rw [eq] at a1 a2 a3
            refine ⟨fun hc => ⟨?_, (a1 hc).2⟩, fun hc => ?_, fun hc => ?_⟩
            · have := (a1 hc).1; have := h.alk.2 j' j e hc hh eq; omega
            · have := a2 hc; omega
            · exact absurd (h.aexcl hc hcr eq) e
          · rw [gS_ne _ eq]; exact ⟨a1, a2, a3⟩
      · by_cases e1 : j1 = j <;> by_cases e2 : j2 = j
        · exact absurd (e1.trans e2.symm) hne
        · subst e1; simp only [upd_same] at h1; simp [RunQueue2.holding, hp] at h1
        · subst e2; simp only [upd_same] at h2; simp [RunQueue2.holding, hp] at h2
        · simp only [upd_ne _ _ _ _ e1, upd_ne _ _ _ _ e2] at h1 h2 hq ⊢
          exact h.alk.2 _ _ hne h1 h2 hq )

theorem QI.a21 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 21) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 21 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with g := gS x.p.g ((x.ag j).l "q"), cpu := upd x.sa.cpu j { x.ag j with pc := 22, l := upd (x.ag j).l "_" (x.p.g "lk_owner" ((x.ag j).l "q")) } } := by
    step_simp hp' <;> first | rfl | exact ⟨rfl, rfl⟩
  rw [astep_of' e]
  have := h.aserve j (by omega)
  rw [hp] at this
  exact this

theorem QI.a28 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 28) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 28 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with g := gS x.p.g ((x.ag j).l "q"), cpu := upd x.sa.cpu j { x.ag j with pc := 29, l := upd (x.ag j).l "_" (x.p.g "lk_owner" ((x.ag j).l "q")) } } := by
    step_simp hp' <;> first | rfl | exact ⟨rfl, rfl⟩
  rw [astep_of' e]
  have := h.aserve j (by omega)
  rw [hp] at this
  exact this

theorem QI.a59 (h : QI x a Q L) (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 59) :
    QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 59 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with g := gS x.p.g ((x.ag j).l "q"), cpu := upd x.sa.cpu j { x.ag j with pc := 60, l := upd (x.ag j).l "_" (x.p.g "lk_owner" ((x.ag j).l "q")) } } := by
    step_simp hp' <;> first | rfl | exact ⟨rfl, rfl⟩
  rw [astep_of' e]
  have := h.aserve j (by omega)
  rw [hp] at this
  exact this

/-! ## A store to a list word, under the queue's lock -/

theorem LockInv.gframe (h : LockInv s) (g' : Store) (ho : ∀ q, g' "lk_owner" q = s.g "lk_owner" q)
    (hn : ∀ q, g' "lk_next" q = s.g "lk_next" q) : LockInv ({ s with g := g' } : Sys n) :=
  ⟨fun q => by show g' "lk_owner" q ≤ g' "lk_next" q; rw [ho, hn]; exact h.1 q,
   fun c => by
     show LockCpu (g' "lk_owner" _) (g' "lk_next" _) _
     rw [ho, hn]; exact h.2.1 c,
   h.2.2⟩

/-- What a store of agent `j` inside its queue's section writes: a
head, a tail or the list of its own index; a link or a back link of a
thread on that list or of the thread it has in mid-move; `qlv` of a
thread on that list; `qof` of its thread, cleared after the removal
or set after the insertion. -/
structure AF (x : Joint n m) (Q : Nat → List Nat) (j : Fin m) (g' : Store)
    (Q' : Nat → List Nat) : Prop where
  crit : RunQueue2.inCrit (x.ag j)
  idx  : ∃ p', p' < 4 ∧ (x.ag j).l "i" = (x.ag j).l "q" * 4 + p'
  rest : ∀ w, w ≠ "qhead" → w ≠ "qtail" → w ≠ "qnext" → w ≠ "qprev" → w ≠ "qof" → w ≠ "qlv" →
           g' w = x.p.g w
  head : ∀ i, i ≠ (x.ag j).l "i" → g' "qhead" i = x.p.g "qhead" i
  tail : ∀ i, i ≠ (x.ag j).l "i" → g' "qtail" i = x.p.g "qtail" i
  wit  : ∀ i, i ≠ (x.ag j).l "i" → Q' i = Q i
  next : ∀ τ, g' "qnext" τ = x.p.g "qnext" τ ∨ τ ∈ Q ((x.ag j).l "i") ∨ RunQueue2.moving (x.ag j) τ
  prev : ∀ τ, g' "qprev" τ = x.p.g "qprev" τ ∨ τ ∈ Q ((x.ag j).l "i") ∨ RunQueue2.moving (x.ag j) τ
  lv   : ∀ τ, g' "qlv" τ = x.p.g "qlv" τ ∨ τ ∈ Q ((x.ag j).l "i")
  of   : ∀ τ, g' "qof" τ = x.p.g "qof" τ ∨
           ((x.ag j).pc = 45 ∧ τ = (x.ag j).l "t" ∧ g' "qof" τ = 0) ∨
           ((x.ag j).pc = 58 ∧ τ = (x.ag j).l "t")

/-- No CPU is inside the section of the list an agent's store is
at. -/
theorem AF.no_cr {j : Fin m} {g' : Store} {Q' : Nat → List Nat} (haf : AF x Q j g' Q')
    (h : QI x a Q L) (c : Fin n) : ¬ crIdx (x.p.cpu c) ((x.ag j).l "i") := by
  obtain ⟨p', hp', e⟩ := haf.idx
  rw [e]; exact h.no_cr haf.crit hp'

/-- Nor is another agent inside the section of that list's queue. -/
theorem AF.other {j : Fin m} {g' : Store} {Q' : Nat → List Nat} (haf : AF x Q j g' Q')
    (h : QI x a Q L) {j' : Fin m} (hne : j' ≠ j) (hcr : RunQueue2.inCrit (x.ag j')) {p' : Nat}
    (hp' : p' < NPRIO) : (x.ag j').l "q" * NPRIO + p' ≠ (x.ag j).l "i" := by
  obtain ⟨p0, hp0, e⟩ := haf.idx
  intro e'
  exact hne (h.aexcl hcr haf.crit (idx_inj hp' hp0 (e'.trans e)).1)

/-- **The loop's half and the other agents after an agent's store.** -/
theorem QI.amk (h : QI x a Q L) (hI : Scheduler.Loop.Inv a) (j : Fin m) (pc' : Nat) (g' : Store)
    (Q' : Nat → List Nat) (haf : AF x Q j g' Q')
    (hcr' : RunQueue2.inCrit ({ x.ag j with pc := pc' } : Cpu))
    (hdl : DL g' Q' (XRF ({ x.p with g := g' } : Sys n)
      (srcOf (upd x.ag j { x.ag j with pc := pc' })) (exOf (upd x.ag j { x.ag j with pc := pc' }))))
    (hoff : ∀ c τ, popped (x.p.cpu c) τ → ∀ i, τ ∉ Q' i)
    (hj2 : J2F ({ x.p with g := g' } : Sys n) a Q' L (srcOf (upd x.ag j { x.ag j with pc := pc' })))
    (hlq : LQ ({ x.p with g := g' } : Sys n) Q' L)
    (hmv : MV ({ x.p with g := g' } : Sys n) Q' L (srcOf (upd x.ag j { x.ag j with pc := pc' })))
    (hmvn : ∀ τ, RunQueue2.moving ({ x.ag j with pc := pc' } : Cpu) τ →
      RunQueue2.moving (x.ag j) τ ∨ onQ Q τ)
    (hcpu : CpuOK g' Q' { x.ag j with pc := pc' }) (hrng : pc' ≤ 62) :
    QI ({ p := { x.p with g := g' }, ag := upd x.ag j { x.ag j with pc := pc' } } : Joint n m)
      a Q' L := by
  have hw : ∀ w, (w ≠ "qhead" ∧ w ≠ "qtail" ∧ w ≠ "qnext" ∧ w ≠ "qprev" ∧ w ≠ "qof" ∧ w ≠ "qlv") →
      ∀ i, g' w i = x.p.g w i :=
    fun w hw i => by rw [haf.rest w hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2]
  have hf : Fresh x.p Q := freshF_of h.e h.jq h.jw h.j2 h.lqc hI
  have hnm : ∀ c, siteWin (x.p.cpu c) → ¬ (srcOf x.ag).moving ((x.p.cpu c).l "et") :=
    fun c => nomoveQ h.e h.jq h.jw h.j2 h.mv hI c
  have hcr := haf.crit
  have hhd : RunQueue2.holding (x.ag j) := ag_holding_of_inCrit hcr
  have hhd' : RunQueue2.holding ({ x.ag j with pc := pc' } : Cpu) := ag_holding_of_inCrit hcr'
  have hnc := haf.no_cr h
  -- a thread of a list of the store's index, or the one in mid-move, is no enqueue's
  have hne_et : ∀ c, siteWin (x.p.cpu c) → ∀ τ, (τ ∈ Q ((x.ag j).l "i") ∨
      RunQueue2.moving (x.ag j) τ) → τ ≠ (x.p.cpu c).l "et" := by
    rintro c hw τ (hm | hm) rfl
    · exact (hf c hw).2.1 _ hm
    · exact hnm c hw ⟨j, hm⟩
  have hheld : ∀ q t, (srcOf (upd x.ag j { x.ag j with pc := pc' })).held q t ↔
      (srcOf x.ag).held q t := fun q t =>
    ag_ex_iff (P := fun c => RunQueue2.holding c ∧ c.l "q" = q ∧ c.l "tk" = t)
      ⟨fun ⟨_, h2, h3⟩ => ⟨hhd, h2, h3⟩, fun ⟨_, h2, h3⟩ => ⟨hhd', h2, h3⟩⟩
  have hQC : ∀ c, QC g' Q' (x.p.cpu c) := by
    intro c
    refine (h.jq.cpu c).congr (fun i hi => haf.head i fun e => hnc c (e ▸ hi))
      (fun i hi => haf.tail i fun e => hnc c (e ▸ hi)) (fun i hi => haf.wit i fun e => hnc c (e ▸ hi))
      (fun hp => ?_) (fun hp => ?_)
    · have hw' : siteWin (x.p.cpu c) := by unfold siteWin; omega
      rcases haf.next ((x.p.cpu c).l "et") with e | hm | hm
      · rw [e]; exact (h.jq.cpu c).nx0 hp
      · exact absurd rfl (hne_et c hw' _ (Or.inl hm))
      · exact absurd rfl (hne_et c hw' _ (Or.inr hm))
    · have hfn := (h.jq.cpu c).fnd (Or.inr (Or.inr hp))
      rcases haf.next ((x.p.cpu c).l "next") with e | hm | hm
      · exact e
      · have e := h.jq.qs.disj _ _ _ (h.jq.found_mem hfn) hm
        exact absurd (e ▸ hfn.cr (by omega)) (hnc c)
      · exact absurd ⟨_, h.jq.found_mem hfn⟩ (h.mv _ ⟨j, hm⟩).1
  have hprev_et : ∀ c, siteWin (x.p.cpu c) →
      g' "qprev" ((x.p.cpu c).l "et") = x.p.g "qprev" ((x.p.cpu c).l "et") := by
    intro c hw'
    rcases haf.prev ((x.p.cpu c).l "et") with e | hm | hm
    · exact e
    · exact absurd rfl (hne_et c hw' _ (Or.inl hm))
    · exact absurd rfl (hne_et c hw' _ (Or.inr hm))
  have hlast_j : ∀ c τ, linkX (x.p.cpu c) τ → τ ∉ Q ((x.ag j).l "i") := by
    intro c τ hl hm
    obtain ⟨hm', hcr0⟩ := h.jq.linked_mem hl
    have e := h.jq.qs.disj _ _ _ hm' hm
    exact hnc c (e ▸ hcr0)
  -- the other agents
  have hago : ∀ j', j' ≠ j → CpuOK g' Q' (x.ag j') := by
    intro j' hne
    have key : RunQueue2.claims (x.ag j') → (x.ag j').l "t" ∉ Q ((x.ag j).l "i") ∧
        ¬ RunQueue2.moving (x.ag j) ((x.ag j').l "t") := by
      intro hc
      have hcrj' := RunQueue2.claims_inCrit hc
      rcases h.ag_thread j' hc with ⟨p', hp', hm'⟩ | hmv
      · exact ⟨fun hm => haf.other h hne hcrj' hp' (h.jq.qs.disj _ _ _ hm' hm),
          fun hm => (h.mv _ ⟨j, hm⟩).1 ⟨_, hm'⟩⟩
      · exact ⟨fun hm => (h.mv _ ⟨j', hmv⟩).1 ⟨_, hm⟩, fun hm => hne (h.mvU _ _ _ hmv hm)⟩
    refine (h.ag j').congr (fun hc p' hp' => haf.head _ (haf.other h hne hc hp'))
      (fun hc p' hp' => haf.tail _ (haf.other h hne hc hp'))
      (fun hc p' hp' => haf.wit _ (haf.other h hne hc hp')) (fun hc => ?_) (fun h20 hon => ?_)
    · obtain ⟨k1, k2⟩ := key hc
      refine ⟨?_, ?_, ?_, ?_⟩
      · rcases haf.of ((x.ag j').l "t") with e | ⟨h45, et, -⟩ | ⟨h58, et⟩
        · exact e
        · exact absurd ⟨et.symm, by omega⟩ k2
        · have hl := (h.ag j).last (by omega)
          exact absurd (et ▸ mem_of_getLast? hl) k1
      · rcases haf.lv ((x.ag j').l "t") with e | hm
        · exact e
        · exact absurd hm k1
      · rcases haf.prev ((x.ag j').l "t") with e | hm | hm
        · exact e
        · exact absurd hm k1
        · exact absurd hm k2
      · rcases haf.next ((x.ag j').l "t") with e | hm | hm
        · exact e
        · exact absurd hm k1
        · exact absurd hm k2
    · have hof := (h.ag j').on20 ⟨h20, hon⟩
      rcases haf.of ((x.ag j').l "t") with e | ⟨h45, et, -⟩ | ⟨h58, et⟩
      · exact e
      · exfalso
        have hof' := (h.ag j).ofRq (by omega)
        rw [← et, hof] at hof'
        exact hne (h.aexcl (by unfold RunQueue2.inCrit; omega) hcr (by omega))
      · exfalso
        have hof' := (h.ag j).of0 (by omega)
        rw [← et, hof] at hof'; omega
  exact {
    ra := h.ra
    e := h.e.gframe g' (fun w hk i => hw w ⟨by rintro rfl; exact absurd hk (by decide),
      by rintro rfl; exact absurd hk (by decide), by rintro rfl; exact absurd hk (by decide),
      by rintro rfl; exact absurd hk (by decide), by rintro rfl; exact absurd hk (by decide),
      by rintro rfl; exact absurd hk (by decide)⟩ i)
    o := h.o
    jq := {
      lock := h.jq.lock.gframe g' (fun q => hw _ (by decide) q) (fun q => hw _ (by decide) q)
      qs := ⟨hdl.chain, hdl.nodup, hdl.disj, hdl.tail⟩
      cpu := hQC
      off := hoff
      one := h.jq.one
      ctx := h.jq.ctx
      fl := by
        obtain ⟨f1, f2, f3⟩ := h.jq.fl
        refine ⟨fun c hc hh' => f1 c hc ((hheld _ _).1 hh'), fun q0 jj hjj hF => ?_,
          fun q0 t ht => ?_⟩
        · show (srcOf _).held q0 (g' "lk_owner" q0)
          rw [hw _ (by decide) q0]
          rcases ag_ex_of (P := fun c' => RunQueue2.stale c' _) hF with hs | ⟨j', -, hs⟩
          · obtain ⟨p0, hp0, e0⟩ := haf.idx
            have e1 : (x.ag j).l "i" = q0 * 4 + jj := hs.1
            have hq : (x.ag j).l "q" = q0 := (idx_inj hp0 hjj (e0.symm.trans e1)).1
            exact (hheld _ _).2 ⟨j, hhd, hq, by rw [(h.alk.1 j).2.2 hcr, hq]⟩
          · exact (hheld _ _).2 (f2 q0 jj hjj ⟨j', hs⟩)
        · show t < g' "lk_next" q0
          rw [hw _ (by decide) q0]; exact f3 q0 t ((hheld _ _).1 ht) }
    jw := h.jw.gframe g' (fun τ => hw _ (by decide) τ) (fun d => hw _ (by decide) d)
    s := fun τ => by
      have e : g' "state" τ = x.p.g "state" τ := hw _ (by decide) τ
      show (_ → g' "state" τ = _ ∧ _) ∧ (_ → _ = g' "state" τ)
      rw [e]; exact h.s τ
    j2 := hj2
    lqc := hlq
    mv := hmv
    jd := {
      mirror := fun i l1 b l2 e hn hnX =>
        hdl.mirror i l1 b l2 e fun hx => hx.elim (fun ⟨c, hc⟩ => hn c hc) hnX
      memOf := fun q p τ hp hm hn hnX =>
        hdl.memOf q p τ hp hm fun hx => hx.elim (fun ⟨c, hc⟩ => hn c hc) hnX
      ofMem := fun τ h0 hn hnX => hdl.ofMem τ h0 fun hx => hx.elim (fun ⟨c, hc⟩ => hn c hc) hnX
      pvH := fun c hc => by
        have hc' : atHead (x.p.cpu c) := hc
        show g' "qprev" _ = 0 ∨ _
        rw [hprev_et c (by unfold atHead at hc'; unfold siteWin; omega)]; exact h.jd.pvH c hc'
      pvT := fun c hc => by
        have hc' : atLinkT (x.p.cpu c) := hc
        show g' "qprev" _ = _ ∨ _
        rw [hprev_et c (by unfold atLinkT at hc'; unfold siteWin; omega)]; exact h.jd.pvT c hc'
      lv := fun c hc => by
        have hc' : atSetOf (x.p.cpu c) := hc
        show g' "qlv" _ = _
        rcases haf.lv ((x.p.cpu c).l "et") with e | hm
        · rw [e]; exact h.jd.lv c hc'
        · exact absurd hm (hlast_j c _ ⟨rfl, by unfold atSetOf at hc'; omega⟩)
      nxh := fun c hc => by
        obtain ⟨h1, h2⟩ := h.jd.nxh c hc
        refine ⟨h1, fun h0 => ?_⟩
        rw [haf.wit _ fun e => hnc c (e ▸ h1)]; exact h2 h0 }
    jp := {
      pop := fun c τ hu0 => by
        have hu : unlPop (x.p.cpu c) τ := hu0
        show g' "qof" τ = _
        have hp : popped (x.p.cpu c) τ := ⟨hu.1, hu.2.1, by have := hu.2.2; omega⟩
        rcases haf.of τ with e | ⟨h45, et, -⟩ | ⟨h58, et⟩
        · rw [e]; exact h.jp.pop c τ hu
        · exact absurd hp ((h.mv τ ⟨j, et.symm, by omega⟩).2.1 c)
        · have hl := (h.ag j).last (by omega)
          exact absurd (et ▸ mem_of_getLast? hl) (h.jq.off c τ hp _)
      lnk := fun c τ hl0 => by
        have hl : linkX (x.p.cpu c) τ := hl0
        show g' "qof" τ = 0
        rcases haf.of τ with e | ⟨h45, et, e0⟩ | ⟨h58, et⟩
        · rw [e]; exact h.jp.lnk c τ hl
        · exact e0
        · have hl' := (h.ag j).last (by omega)
          exact absurd (et ▸ mem_of_getLast? hl') (hlast_j c τ hl) }
    ag := fun j' => by
      show CpuOK g' Q' (upd x.ag j { x.ag j with pc := pc' } j')
      by_cases e : j' = j
      · subst e; rw [upd_same]; exact hcpu
      · rw [upd_ne _ _ _ _ e]; exact hago j' e
    rng := fun j' => by
      show 3 ≤ (upd x.ag j { x.ag j with pc := pc' } j').pc ∧
        (upd x.ag j { x.ag j with pc := pc' } j').pc ≤ 62
      by_cases e : j' = j
      · subst e; rw [upd_same]; unfold RunQueue2.inCrit at hcr'; dsimp only at hcr' ⊢; omega
      · rw [upd_ne _ _ _ _ e]; exact h.rng j'
    alk := by
      refine ⟨fun j' => ?_, fun j1 j2 hne h1 h2 hq => ?_⟩
      · show RunQueue2.LockCpu (g' "lk_owner" ((upd x.ag j { x.ag j with pc := pc' } j').l "q"))
          (g' "lk_next" ((upd x.ag j { x.ag j with pc := pc' } j').l "q"))
          (upd x.ag j { x.ag j with pc := pc' } j')
        rw [hw _ (by decide), hw _ (by decide)]
        by_cases e : j' = j
        · subst e; rw [upd_same]
          obtain ⟨a1, a2, a3⟩ := h.alk.1 j'
          exact ⟨fun _ => a1 hhd, fun hfs => by
            unfold RunQueue2.freshSv at hfs; unfold RunQueue2.inCrit at hcr'
            dsimp only at hfs hcr'; omega, fun _ => a3 hcr⟩
        · rw [upd_ne _ _ _ _ e]; exact h.alk.1 j'
      · by_cases e1 : j1 = j <;> by_cases e2 : j2 = j
        · exact absurd (e1.trans e2.symm) hne
        · subst e1; simp only [upd_same, upd_ne _ _ _ _ e2] at h1 h2 hq ⊢
          exact h.alk.2 _ _ hne hhd h2 hq
        · subst e2; simp only [upd_same, upd_ne _ _ _ _ e1] at h1 h2 hq ⊢
          exact h.alk.2 _ _ hne h1 hhd hq
        · simp only [upd_ne _ _ _ _ e1, upd_ne _ _ _ _ e2] at h1 h2 hq ⊢
          exact h.alk.2 _ _ hne h1 h2 hq
    mvU := by
      intro j1 j2 τ h1 h2
      by_cases e1 : j1 = j <;> by_cases e2 : j2 = j
      · exact e1.trans e2.symm
      · subst e1; simp only [upd_same, upd_ne _ _ _ _ e2] at h1 h2
        rcases hmvn τ h1 with hm | hm
        · exact h.mvU _ _ τ hm h2
        · exact absurd hm (h.mv τ ⟨j2, h2⟩).1
      · subst e2; simp only [upd_same, upd_ne _ _ _ _ e1] at h1 h2
        rcases hmvn τ h2 with hm | hm
        · exact h.mvU _ _ τ h1 hm
        · exact absurd hm (h.mv τ ⟨j1, h1⟩).1
      · simp only [upd_ne _ _ _ _ e1, upd_ne _ _ _ _ e2] at h1 h2; exact h.mvU _ _ τ h1 h2 }

/-! ## The stores -/

/-- The excuses before an agent's store, and after it. -/
abbrev XA (x : Joint n m) : Ex := XRF x.p (srcOf x.ag) (exOf x.ag)
abbrev XB (x : Joint n m) (j : Fin m) (pc' : Nat) (g' : Store) : Ex :=
  XRF ({ x.p with g := g' } : Sys n) (srcOf (upd x.ag j { x.ag j with pc := pc' }))
    (exOf (upd x.ag j { x.ag j with pc := pc' }))

theorem xb_stale {j : Fin m} {pc' : Nat} {g' : Store} {i : Nat}
    (hk : RunQueue2.stale (x.ag j) i → RunQueue2.stale ({ x.ag j with pc := pc' } : Cpu) i) :
    (XA x).stale i → (XB x j pc' g').stale i :=
  fun h => h.imp id (ag_ex_mono (P := fun c => RunQueue2.stale c i) hk)

theorem xb_prev {j : Fin m} {pc' : Nat} {g' : Store} {b : Nat}
    (hk : RunQueue2.prevStale (x.ag j) b → RunQueue2.prevStale ({ x.ag j with pc := pc' } : Cpu) b) :
    (XA x).prev b → (XB x j pc' g').prev b :=
  fun h => h.imp id (ag_ex_mono (P := fun c => RunQueue2.prevStale c b) hk)

theorem xb_link {j : Fin m} {pc' : Nat} {g' : Store} {τ : Nat}
    (hk : RunQueue2.linking (x.ag j) τ → RunQueue2.linking ({ x.ag j with pc := pc' } : Cpu) τ) :
    (XA x).link τ → (XB x j pc' g').link τ :=
  fun h => h.imp id (ag_ex_mono (P := fun c => RunQueue2.linking c τ) hk)

theorem xb_unl {j : Fin m} {pc' : Nat} {g' : Store} {τ : Nat}
    (hk : RunQueue2.unlinked (x.ag j) τ → RunQueue2.unlinked ({ x.ag j with pc := pc' } : Cpu) τ) :
    (XA x).unl τ → (XB x j pc' g').unl τ :=
  fun h => h.imp id (ag_ex_mono (P := fun c => RunQueue2.unlinked c τ) hk)

/-- The relation's clauses after a store that keeps the witness and
the thread in mid-move. -/
theorem QI.rel_same (h : QI x a Q L) (j : Fin m) (pc' : Nat) (g' : Store)
    (hmov : ∀ τ, RunQueue2.moving ({ x.ag j with pc := pc' } : Cpu) τ ↔ RunQueue2.moving (x.ag j) τ) :
    J2F ({ x.p with g := g' } : Sys n) a Q L (srcOf (upd x.ag j { x.ag j with pc := pc' })) ∧
    LQ ({ x.p with g := g' } : Sys n) Q L ∧
    MV ({ x.p with g := g' } : Sys n) Q L (srcOf (upd x.ag j { x.ag j with pc := pc' })) ∧
    (∀ τ, RunQueue2.moving ({ x.ag j with pc := pc' } : Cpu) τ →
      RunQueue2.moving (x.ag j) τ ∨ onQ Q τ) :=
  ⟨h.j2.src_congr (fun τ => ag_ex_iff (P := fun c => RunQueue2.moving c τ) (hmov τ)), h.lqc,
   h.mv.src_congr (fun τ => (ag_ex_iff (P := fun c => RunQueue2.moving c τ) (hmov τ)).1),
   fun τ hm => Or.inl ((hmov τ).1 hm)⟩

/-- **A store that keeps the witness and the thread in mid-move.** -/
theorem QI.astore (h : QI x a Q L) (hI : Scheduler.Loop.Inv a) (j : Fin m) (pc' : Nat)
    (g' : Store) (haf : AF x Q j g' Q)
    (hcr' : RunQueue2.inCrit ({ x.ag j with pc := pc' } : Cpu)) (hrng : pc' ≤ 62)
    (hmov : ∀ τ, RunQueue2.moving ({ x.ag j with pc := pc' } : Cpu) τ ↔ RunQueue2.moving (x.ag j) τ)
    (hdl : DL g' Q (XB x j pc' g')) (hcpu : CpuOK g' Q { x.ag j with pc := pc' }) :
    QI ({ p := { x.p with g := g' }, ag := upd x.ag j { x.ag j with pc := pc' } } : Joint n m)
      a Q L := by
  obtain ⟨a1, a2, a3, a4⟩ := h.rel_same j pc' g' hmov
  exact h.amk hI j pc' g' Q haf hcr' hdl h.jq.off a1 a2 a3 a4 hcpu hrng

/-- The removal's index is a list of the agent's queue; so is the
insert's. -/
theorem QI.idx_rm (h : QI x a Q L) (j : Fin m) (hp : 35 ≤ (x.ag j).pc ∧ (x.ag j).pc ≤ 45) :
    ∃ p', p' < 4 ∧ (x.ag j).l "i" = (x.ag j).l "q" * 4 + p' :=
  ⟨_, ((h.ag j).iRm hp).2, ((h.ag j).iRm hp).1⟩

theorem QI.idx_ins (h : QI x a Q L) (j : Fin m) (hp : 47 ≤ (x.ag j).pc ∧ (x.ag j).pc ≤ 59) :
    ∃ p', p' < 4 ∧ (x.ag j).l "i" = (x.ag j).l "q" * 4 + p' :=
  ⟨_, (h.ag j).pRq (by omega), (h.ag j).iIns (Or.inr hp)⟩

/-- The tail store after the last thread of a list was removed. -/
theorem QI.a42 (h : QI x a Q L) (hI : Scheduler.Loop.Inv a) (j : Fin m) (v : Nat)
    (hp : (x.ag j).pc = 42) : QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 42 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with g := x.p.g.set "qtail" ((x.ag j).l "i") ((x.ag j).l "pv"), cpu := upd x.sa.cpu j { x.ag j with pc := 43 } } := by
    step_simp hp' <;> first | rfl | exact ⟨rfl, rfl⟩
  rw [astep_of' e]
  have hK := h.ag j
  have hcr : RunQueue2.inCrit (x.ag j) := by unfold RunQueue2.inCrit; omega
  have hdl0 := h.jd.toDL h.jq
  refine h.astore hI j 43 _ ?_ (by simp [RunQueue2.inCrit]) (by omega)
    (fun τ => by simp [RunQueue2.moving, hp]) ?_ ?_
  · exact ⟨hcr, h.idx_rm j (by omega),
      fun w _ h2 _ _ _ _ => by funext i; simp [Store.set_def, h2],
      fun i _ => by simp [Store.set_def], fun i hi => by simp [Store.set_def, hi], fun _ _ => rfl,
      fun τ => Or.inl (by simp [Store.set_def]), fun τ => Or.inl (by simp [Store.set_def]),
      fun τ => Or.inl (by simp [Store.set_def]), fun τ => Or.inl (by simp [Store.set_def])⟩
  · refine hdl0.frame (fun i => by simp [Store.set_def]) (fun i τ _ => by simp [Store.set_def])
      (fun i b hl hns => ?_) (fun i l1 b l2 _ hnp => ?_) (fun i τ _ hnl => ?_) (fun τ _ hnu => ?_)
    · by_cases ei : i = (x.ag j).l "i"
      · right
        subst ei
        obtain ⟨l1, l2, eg, hpv, hnx⟩ := hK.gap (by omega)
        have h0 := hK.nx42 hp
        cases l2 with
        | nil =>
          simp at eg; rw [eg] at hl
          simp [Store.set_def]; rw [hpv, hl]; rfl
        | cons y ys =>
          simp at hnx
          exact absurd (hnx ▸ h0) (h.jq.qs.mem_ne_zero (i := (x.ag j).l "i") (by rw [eg]; simp))
      · exact Or.inl ⟨fun hx => hns (xb_stale (fun hs => absurd hs.1.symm ei) hx),
          by simp [Store.set_def, ei]⟩
    · exact Or.inl ⟨fun hx => hnp (xb_prev (fun hs => by have := hs.2; omega) hx),
        by simp [Store.set_def]⟩
    · exact ⟨fun hx => hnl (xb_link (fun hs => by have := hs.2; omega) hx),
        by simp [Store.set_def], by simp [Store.set_def]⟩
    · exact ⟨fun hx => hnu (xb_unl (fun hs => ⟨hs.1, by simp⟩) hx),
        by simp [Store.set_def], by simp [Store.set_def]⟩
  · have hk := hK
    simp [RunQueue2.cpuOK_iff, RunQueue2.found, RunQueue2.notFound, NPRIO, RunQueue2.NTHREADS,
          hp, upd_apply, Store.set_def] at hk ⊢
    first | exact hk | omega | (simp_all; done)

/-- The back link of the thread after the removed one. -/
theorem QI.a44 (h : QI x a Q L) (hI : Scheduler.Loop.Inv a) (j : Fin m) (v : Nat)
    (hp : (x.ag j).pc = 44) : QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 44 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with g := x.p.g.set "qprev" ((x.ag j).l "nx") ((x.ag j).l "pv"), cpu := upd x.sa.cpu j { x.ag j with pc := 45 } } := by
    step_simp hp' <;> first | rfl | exact ⟨rfl, rfl⟩
  rw [astep_of' e]
  have hK := h.ag j
  have hcr : RunQueue2.inCrit (x.ag j) := by unfold RunQueue2.inCrit; omega
  have hdl0 := h.jd.toDL h.jq
  obtain ⟨l1, l2, eg, hpv, hnx⟩ := hK.gap (by omega)
  have h0 := hK.nx44 hp
  obtain ⟨ys, el2⟩ : ∃ ys, l2 = (x.ag j).l "nx" :: ys := by
    cases l2 with
    | nil => simp at hnx; exact absurd hnx h0
    | cons y ys => simp at hnx; exact ⟨ys, by rw [hnx]⟩
  subst el2
  have hnxm : (x.ag j).l "nx" ∈ Q ((x.ag j).l "i") := by rw [eg]; simp
  refine h.astore hI j 45 _ ?_ (by simp [RunQueue2.inCrit]) (by omega)
    (fun τ => by simp [RunQueue2.moving, hp]) ?_ ?_
  · exact ⟨hcr, h.idx_rm j (by omega), fun w _ _ _ h4 _ _ => by funext i; simp [Store.set_def, h4],
      fun i _ => by simp [Store.set_def], fun i _ => by simp [Store.set_def], fun _ _ => rfl, fun τ => Or.inl (by simp [Store.set_def]),
      fun τ => by
        by_cases e : τ = (x.ag j).l "nx"
        · exact Or.inr (Or.inl (e ▸ hnxm))
        · exact Or.inl (by simp [Store.set_def, e]),
      fun τ => Or.inl (by simp [Store.set_def]), fun τ => Or.inl (by simp [Store.set_def])⟩
  · refine hdl0.frame (fun i => by simp [Store.set_def]) (fun i τ _ => by simp [Store.set_def])
      (fun i b hl hns => ?_) (fun i l1' b l2' eq hnp => ?_) (fun i τ _ hnl => ?_) (fun τ _ hnu => ?_)
    · exact Or.inl ⟨fun hx => hns (xb_stale (fun hs => by have := hs.2; omega) hx), by simp [Store.set_def]⟩
    · by_cases eb : b = (x.ag j).l "nx"
      · right
        subst eb
        have ei : i = (x.ag j).l "i" := h.jq.qs.disj _ _ _ (by rw [eq]; simp) hnxm
        subst ei
        have := RunQueue2.split_unique (h.jq.qs.nodup _) eq eg
        rw [this.1]; simp [Store.set_def]; exact hpv
      · exact Or.inl ⟨fun hx => hnp (xb_prev (fun hs => absurd hs.1.symm eb) hx),
          by simp [Store.set_def, eb]⟩
    · exact ⟨fun hx => hnl (xb_link (fun hs => by have := hs.2; omega) hx), by simp [Store.set_def], by simp [Store.set_def]⟩
    · exact ⟨fun hx => hnu (xb_unl (fun hs => ⟨hs.1, by simp⟩) hx), by simp [Store.set_def], by simp [Store.set_def]⟩
  · have hk := hK
    simp [RunQueue2.cpuOK_iff, RunQueue2.found, RunQueue2.notFound, NPRIO, RunQueue2.NTHREADS,
          hp, upd_apply, Store.set_def] at hk ⊢
    first | exact hk | omega | (simp_all; done)

/-- The removed thread names no queue. -/
theorem QI.a45 (h : QI x a Q L) (hI : Scheduler.Loop.Inv a) (j : Fin m) (v : Nat)
    (hp : (x.ag j).pc = 45) : QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 45 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with g := x.p.g.set "qof" ((x.ag j).l "t") (0), cpu := upd x.sa.cpu j { x.ag j with pc := 46 } } := by
    step_simp hp' <;> first | rfl | exact ⟨rfl, rfl⟩
  rw [astep_of' e]
  have hK := h.ag j
  have hcr : RunQueue2.inCrit (x.ag j) := by unfold RunQueue2.inCrit; omega
  have hdl0 := h.jd.toDL h.jq
  have hmvt : RunQueue2.moving (x.ag j) ((x.ag j).l "t") := ⟨rfl, by omega⟩
  have hnq : ∀ i, (x.ag j).l "t" ∉ Q i := fun i hm => (h.mv _ ⟨j, hmvt⟩).1 ⟨i, hm⟩
  refine h.astore hI j 46 _ ?_ (by simp [RunQueue2.inCrit]) (by omega)
    (fun τ => by simp [RunQueue2.moving, hp]) ?_ ?_
  · exact ⟨hcr, h.idx_rm j (by omega), fun w _ _ _ _ h5 _ => by funext i; simp [Store.set_def, h5],
      fun i _ => by simp [Store.set_def], fun i _ => by simp [Store.set_def], fun _ _ => rfl, fun τ => Or.inl (by simp [Store.set_def]), fun τ => Or.inl (by simp [Store.set_def]), fun τ => Or.inl (by simp [Store.set_def]),
      fun τ => by
        by_cases e : τ = (x.ag j).l "t"
        · exact Or.inr (Or.inl ⟨hp, e, by simp [Store.set_def, e]⟩)
        · exact Or.inl (by simp [Store.set_def, e])⟩
  · refine hdl0.frame (fun i => by simp [Store.set_def]) (fun i τ _ => by simp [Store.set_def])
      (fun i b hl hns => ?_) (fun i l1' b l2' eq hnp => ?_) (fun i τ hm hnl => ?_) (fun τ h0 hnu => ?_)
    · exact Or.inl ⟨fun hx => hns (xb_stale (fun hs => by have := hs.2; omega) hx), by simp [Store.set_def]⟩
    · exact Or.inl ⟨fun hx => hnp (xb_prev (fun hs => by have := hs.2; omega) hx), by simp [Store.set_def]⟩
    · have ne : τ ≠ (x.ag j).l "t" := fun e => hnq i (e ▸ hm)
      exact ⟨fun hx => hnl (xb_link (fun hs => by have := hs.2; omega) hx),
        by simp [Store.set_def, ne], by simp [Store.set_def]⟩
    · have ne : τ ≠ (x.ag j).l "t" := fun e => h0 (by simp [Store.set_def, e])
      exact ⟨fun hx => hnu (xb_unl (fun hs => absurd hs.1.symm ne) hx),
        by simp [Store.set_def, ne], by simp [Store.set_def]⟩
  · have hk := hK
    simp [RunQueue2.cpuOK_iff, RunQueue2.found, RunQueue2.notFound, NPRIO, RunQueue2.NTHREADS,
          hp, upd_apply, Store.set_def] at hk ⊢
    first | exact hk | omega | (simp_all; done)

/-- The thread in mid-move has no successor. -/
theorem QI.a47 (h : QI x a Q L) (hI : Scheduler.Loop.Inv a) (j : Fin m) (v : Nat)
    (hp : (x.ag j).pc = 47) : QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 47 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with g := x.p.g.set "qnext" ((x.ag j).l "t") (0), cpu := upd x.sa.cpu j { x.ag j with pc := 48 } } := by
    step_simp hp' <;> first | rfl | exact ⟨rfl, rfl⟩
  rw [astep_of' e]
  have hK := h.ag j
  have hcr : RunQueue2.inCrit (x.ag j) := by unfold RunQueue2.inCrit; omega
  have hdl0 := h.jd.toDL h.jq
  have hmvt : RunQueue2.moving (x.ag j) ((x.ag j).l "t") := ⟨rfl, by omega⟩
  have hnq : ∀ i, (x.ag j).l "t" ∉ Q i := fun i hm => (h.mv _ ⟨j, hmvt⟩).1 ⟨i, hm⟩
  refine h.astore hI j 48 _ ?_ (by simp [RunQueue2.inCrit]) (by omega)
    (fun τ => by simp [RunQueue2.moving, hp]) ?_ ?_
  · exact ⟨hcr, h.idx_ins j (by omega), fun w _ _ h3 _ _ _ => by funext i; simp [Store.set_def, h3],
      fun i _ => by simp [Store.set_def], fun i _ => by simp [Store.set_def], fun _ _ => rfl,
      fun τ => by
        by_cases e : τ = (x.ag j).l "t"
        · exact Or.inr (Or.inr (e ▸ hmvt))
        · exact Or.inl (by simp [Store.set_def, e]),
      fun τ => Or.inl (by simp [Store.set_def]),
      fun τ => Or.inl (by simp [Store.set_def]), fun τ => Or.inl (by simp [Store.set_def])⟩
  · refine hdl0.frame (fun i => by simp [Store.set_def]) (fun i τ hm => by
        have ne : τ ≠ (x.ag j).l "t" := fun e => hnq i (e ▸ hm)
        simp [Store.set_def, ne])
      (fun i b hl hns => ?_) (fun i l1' b l2' eq hnp => ?_) (fun i τ hm hnl => ?_) (fun τ h0 hnu => ?_)
    · exact Or.inl ⟨fun hx => hns (xb_stale (fun hs => by have := hs.2; omega) hx), by simp [Store.set_def]⟩
    · exact Or.inl ⟨fun hx => hnp (xb_prev (fun hs => by have := hs.2; omega) hx), by simp [Store.set_def]⟩
    · exact ⟨fun hx => hnl (xb_link (fun hs => by have := hs.2; omega) hx), by simp [Store.set_def], by simp [Store.set_def]⟩
    · exact ⟨fun hx => hnu (xb_unl (fun hs => by have := hs.2; omega) hx), by simp [Store.set_def], by simp [Store.set_def]⟩
  · have hk := hK
    simp [RunQueue2.cpuOK_iff, RunQueue2.found, RunQueue2.notFound, NPRIO, RunQueue2.NTHREADS,
          hp, upd_apply, Store.set_def] at hk ⊢
    first | exact hk | omega | (simp_all; done)

/-- The thread in mid-move will be its list's head. -/
theorem QI.a50 (h : QI x a Q L) (hI : Scheduler.Loop.Inv a) (j : Fin m) (v : Nat)
    (hp : (x.ag j).pc = 50) : QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 50 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with g := x.p.g.set "qprev" ((x.ag j).l "t") (0), cpu := upd x.sa.cpu j { x.ag j with pc := 51 } } := by
    step_simp hp' <;> first | rfl | exact ⟨rfl, rfl⟩
  rw [astep_of' e]
  have hK := h.ag j
  have hcr : RunQueue2.inCrit (x.ag j) := by unfold RunQueue2.inCrit; omega
  have hdl0 := h.jd.toDL h.jq
  have hmvt : RunQueue2.moving (x.ag j) ((x.ag j).l "t") := ⟨rfl, by omega⟩
  have hnq : ∀ i, (x.ag j).l "t" ∉ Q i := fun i hm => (h.mv _ ⟨j, hmvt⟩).1 ⟨i, hm⟩
  refine h.astore hI j 51 _ ?_ (by simp [RunQueue2.inCrit]) (by omega)
    (fun τ => by simp [RunQueue2.moving, hp]) ?_ ?_
  · exact ⟨hcr, h.idx_ins j (by omega), fun w _ _ _ h4 _ _ => by funext i; simp [Store.set_def, h4],
      fun i _ => by simp [Store.set_def], fun i _ => by simp [Store.set_def], fun _ _ => rfl,
      fun τ => Or.inl (by simp [Store.set_def]),
      fun τ => by
        by_cases e : τ = (x.ag j).l "t"
        · exact Or.inr (Or.inr (e ▸ hmvt))
        · exact Or.inl (by simp [Store.set_def, e]),
      fun τ => Or.inl (by simp [Store.set_def]), fun τ => Or.inl (by simp [Store.set_def])⟩
  · refine hdl0.frame (fun i => by simp [Store.set_def]) (fun i τ _ => by simp [Store.set_def])
      (fun i b hl hns => ?_) (fun i l1' b l2' eq hnp => ?_) (fun i τ hm hnl => ?_) (fun τ h0 hnu => ?_)
    · exact Or.inl ⟨fun hx => hns (xb_stale (fun hs => by have := hs.2; omega) hx), by simp [Store.set_def]⟩
    · have ne : b ≠ (x.ag j).l "t" := fun e => hnq i (by rw [← e, eq]; simp)
      exact Or.inl ⟨fun hx => hnp (xb_prev (fun hs => by have := hs.2; omega) hx),
        by simp [Store.set_def, ne]⟩
    · exact ⟨fun hx => hnl (xb_link (fun hs => by have := hs.2; omega) hx), by simp [Store.set_def], by simp [Store.set_def]⟩
    · exact ⟨fun hx => hnu (xb_unl (fun hs => by have := hs.2; omega) hx), by simp [Store.set_def], by simp [Store.set_def]⟩
  · have hk := hK
    simp [RunQueue2.cpuOK_iff, RunQueue2.found, RunQueue2.notFound, NPRIO, RunQueue2.NTHREADS,
          hp, upd_apply, Store.set_def] at hk ⊢
    first | exact hk | omega | (simp_all; done)

/-- The thread in mid-move will follow its list's tail. -/
theorem QI.a54 (h : QI x a Q L) (hI : Scheduler.Loop.Inv a) (j : Fin m) (v : Nat)
    (hp : (x.ag j).pc = 54) : QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 54 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with g := x.p.g.set "qprev" ((x.ag j).l "t") ((x.ag j).l "tl"), cpu := upd x.sa.cpu j { x.ag j with pc := 55 } } := by
    step_simp hp' <;> first | rfl | exact ⟨rfl, rfl⟩
  rw [astep_of' e]
  have hK := h.ag j
  have hcr : RunQueue2.inCrit (x.ag j) := by unfold RunQueue2.inCrit; omega
  have hdl0 := h.jd.toDL h.jq
  have hmvt : RunQueue2.moving (x.ag j) ((x.ag j).l "t") := ⟨rfl, by omega⟩
  have hnq : ∀ i, (x.ag j).l "t" ∉ Q i := fun i hm => (h.mv _ ⟨j, hmvt⟩).1 ⟨i, hm⟩
  refine h.astore hI j 55 _ ?_ (by simp [RunQueue2.inCrit]) (by omega)
    (fun τ => by simp [RunQueue2.moving, hp]) ?_ ?_
  · exact ⟨hcr, h.idx_ins j (by omega), fun w _ _ _ h4 _ _ => by funext i; simp [Store.set_def, h4],
      fun i _ => by simp [Store.set_def], fun i _ => by simp [Store.set_def], fun _ _ => rfl,
      fun τ => Or.inl (by simp [Store.set_def]),
      fun τ => by
        by_cases e : τ = (x.ag j).l "t"
        · exact Or.inr (Or.inr (e ▸ hmvt))
        · exact Or.inl (by simp [Store.set_def, e]),
      fun τ => Or.inl (by simp [Store.set_def]), fun τ => Or.inl (by simp [Store.set_def])⟩
  · refine hdl0.frame (fun i => by simp [Store.set_def]) (fun i τ _ => by simp [Store.set_def])
      (fun i b hl hns => ?_) (fun i l1' b l2' eq hnp => ?_) (fun i τ hm hnl => ?_) (fun τ h0 hnu => ?_)
    · exact Or.inl ⟨fun hx => hns (xb_stale (fun hs => by have := hs.2; omega) hx), by simp [Store.set_def]⟩
    · have ne : b ≠ (x.ag j).l "t" := fun e => hnq i (by rw [← e, eq]; simp)
      exact Or.inl ⟨fun hx => hnp (xb_prev (fun hs => by have := hs.2; omega) hx),
        by simp [Store.set_def, ne]⟩
    · exact ⟨fun hx => hnl (xb_link (fun hs => by have := hs.2; omega) hx), by simp [Store.set_def], by simp [Store.set_def]⟩
    · exact ⟨fun hx => hnu (xb_unl (fun hs => by have := hs.2; omega) hx), by simp [Store.set_def], by simp [Store.set_def]⟩
  · have hk := hK
    simp [RunQueue2.cpuOK_iff, RunQueue2.found, RunQueue2.notFound, NPRIO, RunQueue2.NTHREADS,
          hp, upd_apply, Store.set_def] at hk ⊢
    first | exact hk | omega | (simp_all; done)

/-- The tail store after the link. -/
theorem QI.a56 (h : QI x a Q L) (hI : Scheduler.Loop.Inv a) (j : Fin m) (v : Nat)
    (hp : (x.ag j).pc = 56) : QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 56 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with g := x.p.g.set "qtail" ((x.ag j).l "i") ((x.ag j).l "t"), cpu := upd x.sa.cpu j { x.ag j with pc := 57 } } := by
    step_simp hp' <;> first | rfl | exact ⟨rfl, rfl⟩
  rw [astep_of' e]
  have hK := h.ag j
  have hcr : RunQueue2.inCrit (x.ag j) := by unfold RunQueue2.inCrit; omega
  have hdl0 := h.jd.toDL h.jq
  have hlast := hK.last (by omega)
  refine h.astore hI j 57 _ ?_ (by simp [RunQueue2.inCrit]) (by omega)
    (fun τ => by simp [RunQueue2.moving, hp]) ?_ ?_
  · exact ⟨hcr, h.idx_ins j (by omega), fun w _ h2 _ _ _ _ => by funext i; simp [Store.set_def, h2],
      fun i _ => by simp [Store.set_def], fun i hi => by simp [Store.set_def, hi], fun _ _ => rfl,
      fun τ => Or.inl (by simp [Store.set_def]), fun τ => Or.inl (by simp [Store.set_def]), fun τ => Or.inl (by simp [Store.set_def]), fun τ => Or.inl (by simp [Store.set_def])⟩
  · refine hdl0.frame (fun i => by simp [Store.set_def]) (fun i τ _ => by simp [Store.set_def])
      (fun i b hl hns => ?_) (fun i l1' b l2' eq hnp => ?_) (fun i τ hm hnl => ?_) (fun τ h0 hnu => ?_)
    · by_cases ei : i = (x.ag j).l "i"
      · right
        subst ei
        simp [Store.set_def]
        exact Option.some.inj (hlast.symm.trans hl)
      · exact Or.inl ⟨fun hx => hns (xb_stale (fun hs => absurd hs.1.symm ei) hx),
          by simp [Store.set_def, ei]⟩
    · exact Or.inl ⟨fun hx => hnp (xb_prev (fun hs => by have := hs.2; omega) hx), by simp [Store.set_def]⟩
    · exact ⟨fun hx => hnl (xb_link (fun hs => ⟨hs.1, by simp⟩) hx), by simp [Store.set_def], by simp [Store.set_def]⟩
    · exact ⟨fun hx => hnu (xb_unl (fun hs => by have := hs.2; omega) hx), by simp [Store.set_def], by simp [Store.set_def]⟩
  · have hk := hK
    simp [RunQueue2.cpuOK_iff, RunQueue2.found, RunQueue2.notFound, NPRIO, RunQueue2.NTHREADS,
          hp, upd_apply, Store.set_def] at hk ⊢
    first | exact hk | omega | (simp_all; done)

/-- The linked thread's level. -/
theorem QI.a57 (h : QI x a Q L) (hI : Scheduler.Loop.Inv a) (j : Fin m) (v : Nat)
    (hp : (x.ag j).pc = 57) : QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 57 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with g := x.p.g.set "qlv" ((x.ag j).l "t") ((x.ag j).l "p"), cpu := upd x.sa.cpu j { x.ag j with pc := 58 } } := by
    step_simp hp' <;> first | rfl | exact ⟨rfl, rfl⟩
  rw [astep_of' e]
  have hK := h.ag j
  have hcr : RunQueue2.inCrit (x.ag j) := by unfold RunQueue2.inCrit; omega
  have hdl0 := h.jd.toDL h.jq
  have hlast := hK.last (by omega)
  have htm : (x.ag j).l "t" ∈ Q ((x.ag j).l "i") := mem_of_getLast? hlast
  have hof0 := hK.of0 (by omega)
  have hlk' : (XB x j 58 (x.p.g.set "qlv" ((x.ag j).l "t") ((x.ag j).l "p"))).link ((x.ag j).l "t") :=
    Or.inr ⟨j, by
      show RunQueue2.linking (upd x.ag j _ j) _
      rw [upd_same]; exact ⟨rfl, by simp⟩⟩
  refine h.astore hI j 58 _ ?_ (by simp [RunQueue2.inCrit]) (by omega)
    (fun τ => by simp [RunQueue2.moving, hp]) ?_ ?_
  · exact ⟨hcr, h.idx_ins j (by omega), fun w _ _ _ _ _ h6 => by funext i; simp [Store.set_def, h6],
      fun i _ => by simp [Store.set_def], fun i _ => by simp [Store.set_def], fun _ _ => rfl, fun τ => Or.inl (by simp [Store.set_def]), fun τ => Or.inl (by simp [Store.set_def]),
      fun τ => by
        by_cases e : τ = (x.ag j).l "t"
        · exact Or.inr (e ▸ htm)
        · exact Or.inl (by simp [Store.set_def, e]),
      fun τ => Or.inl (by simp [Store.set_def])⟩
  · refine hdl0.frame (fun i => by simp [Store.set_def]) (fun i τ _ => by simp [Store.set_def])
      (fun i b hl hns => ?_) (fun i l1' b l2' eq hnp => ?_) (fun i τ hm hnl => ?_) (fun τ h0 hnu => ?_)
    · exact Or.inl ⟨fun hx => hns (xb_stale (fun hs => by have := hs.2; omega) hx), by simp [Store.set_def]⟩
    · exact Or.inl ⟨fun hx => hnp (xb_prev (fun hs => by have := hs.2; omega) hx), by simp [Store.set_def]⟩
    · have ne : τ ≠ (x.ag j).l "t" := fun e => hnl (e ▸ hlk')
      exact ⟨fun hx => hnl (xb_link (fun hs => ⟨hs.1, by simp⟩) hx), by simp [Store.set_def],
        by simp [Store.set_def, ne]⟩
    · have ne : τ ≠ (x.ag j).l "t" := fun e => h0 (by rw [e]; simpa [Store.set_def] using hof0)
      exact ⟨fun hx => hnu (xb_unl (fun hs => by have := hs.2; omega) hx), by simp [Store.set_def],
        by simp [Store.set_def, ne]⟩
  · have hk := hK
    simp [RunQueue2.cpuOK_iff, RunQueue2.found, RunQueue2.notFound, NPRIO, RunQueue2.NTHREADS,
          hp, upd_apply, Store.set_def] at hk ⊢
    first | exact hk | omega | (simp_all; done)

/-- The linked thread names its queue: the insertion is done. -/
theorem QI.a58 (h : QI x a Q L) (hI : Scheduler.Loop.Inv a) (j : Fin m) (v : Nat)
    (hp : (x.ag j).pc = 58) : QI (astep x j v) a Q L := by
  have hp' : (x.sa.cpu j).pc = 58 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with g := x.p.g.set "qof" ((x.ag j).l "t") ((x.ag j).l "q" + 1), cpu := upd x.sa.cpu j { x.ag j with pc := 59 } } := by
    step_simp hp' <;> first | rfl | exact ⟨rfl, rfl⟩
  rw [astep_of' e]
  have hK := h.ag j
  have hcr : RunQueue2.inCrit (x.ag j) := by unfold RunQueue2.inCrit; omega
  have hdl0 := h.jd.toDL h.jq
  have hlast := hK.last (by omega)
  have htm : (x.ag j).l "t" ∈ Q ((x.ag j).l "q" * NPRIO + (x.ag j).l "p") := by
    rw [← hK.iIns (by omega)]; exact mem_of_getLast? hlast
  refine h.astore hI j 59 _ ?_ (by simp [RunQueue2.inCrit]) (by omega)
    (fun τ => by simp [RunQueue2.moving, hp]) ?_ ?_
  · exact ⟨hcr, h.idx_ins j (by omega), fun w _ _ _ _ h5 _ => by funext i; simp [Store.set_def, h5],
      fun i _ => by simp [Store.set_def], fun i _ => by simp [Store.set_def], fun _ _ => rfl, fun τ => Or.inl (by simp [Store.set_def]), fun τ => Or.inl (by simp [Store.set_def]), fun τ => Or.inl (by simp [Store.set_def]),
      fun τ => by
        by_cases e : τ = (x.ag j).l "t"
        · exact Or.inr (Or.inr ⟨hp, e⟩)
        · exact Or.inl (by simp [Store.set_def, e])⟩
  · exact hdl0.linked (hK.pRq (by omega)) htm (hK.lvIns (by omega))
      (fun τ ne hx => xb_link (fun hs => absurd hs.1.symm ne) hx)
      (fun τ ne hx => xb_unl (fun hs => by have := hs.2; omega) hx)
      (fun i hx => xb_stale (fun hs => by have := hs.2; omega) hx)
      (fun b hx => xb_prev (fun hs => by have := hs.2; omega) hx)
  · have hk := hK
    simp [RunQueue2.cpuOK_iff, RunQueue2.found, RunQueue2.notFound, NPRIO, RunQueue2.NTHREADS,
          hp, upd_apply, Store.set_def] at hk ⊢
    first | exact hk | omega | (simp_all; done)

/-! ### The removal's unlink -/

/-- Where the thread a requeue is about to unlink stands: its `qprev`
is the mirror's (no pick and no other agent has it behind), its
`qnext` the head of what follows. -/
theorem QI.rm_facts (h : QI x a Q L) (j : Fin m) (hp : (x.ag j).pc = 38 ∨ (x.ag j).pc = 40) :
    ∃ l1 l2, Q ((x.ag j).l "i") = l1 ++ (x.ag j).l "t" :: l2 ∧
      (x.ag j).l "pv" = l1.getLast?.getD 0 ∧ (x.ag j).l "nx" = l2.head?.getD 0 := by
  have hK := h.ag j
  have hcr : RunQueue2.inCrit (x.ag j) := by unfold RunQueue2.inCrit; omega
  obtain ⟨hi, hlev⟩ := hK.iRm (by omega)
  have hm := hK.inRm (by omega)
  obtain ⟨l1, l2, e0⟩ := List.append_of_mem hm
  have ht1 := hK.t5 (by omega)
  have hnp : ¬ (XA x).prev ((x.ag j).l "t") := by
    rintro (⟨c, hc⟩ | ⟨j', hj'⟩)
    · obtain ⟨hcr0, hnx⟩ := h.jd.nxh c (by have := hc.2.2; exact this)
      obtain ⟨L0, hL0⟩ := hnx (by rw [hc.1]; exact hc.2.1)
      have hm' : (x.ag j).l "t" ∈ Q ((x.p.cpu c).l "pi") := by rw [hL0, hc.1]; simp
      have e := h.jq.qs.disj _ _ _ hm' hm
      rw [e, hi] at hcr0
      exact h.no_cr hcr hlev hcr0
    · have hr' := (h.rng j').2
      have hpc' := hj'.2
      obtain ⟨l1', l2', eg, -, hnx'⟩ := (h.ag j').gap (by omega)
      rw [hj'.1] at hnx'
      have hm' : (x.ag j).l "t" ∈ Q ((x.ag j').l "i") := by
        cases l2' with
        | nil => simp at hnx'; omega
        | cons y ys => simp at hnx'; rw [eg, hnx']; simp
      have e := h.jq.qs.disj _ _ _ hm' hm
      obtain ⟨hi', hlev'⟩ := (h.ag j').iRm (by omega)
      have hq := (idx_inj hlev' hlev (hi'.symm.trans (e.trans hi))).1
      have ej := h.aexcl (j := j') (j' := j) (by unfold RunQueue2.inCrit; omega) hcr hq
      subst ej; omega
  have hmir := (h.jd.toDL h.jq).mirror _ l1 _ l2 e0 hnp
  have hc := h.jq.qs.chain ((x.ag j).l "i")
  rw [e0] at hc
  exact ⟨l1, l2, e0, (hK.pvRm (by omega)).trans hmir,
    hc.next_mid (R := Nx x.p.g) (hK.nxRm (by omega)).symm fun _ _ h1 h2 => Nx_functional h1 h2⟩

/-- The relation's clauses after a thread is unlinked: it is in
mid-move from here. -/
theorem QI.rel_erase (h : QI x a Q L) (j : Fin m) (pc' : Nat) (g' : Store) {Q' : Nat → List Nat}
    {i0 : Nat} (hti : (x.ag j).l "t" ∈ Q i0) (hnc : ∀ c, ¬ crIdx (x.p.cpu c) i0)
    (hQ' : ∀ τ, onQ Q' τ ↔ onQ Q τ ∧ τ ≠ (x.ag j).l "t")
    (hnm : ∀ τ, ¬ RunQueue2.moving (x.ag j) τ)
    (hmov : ∀ τ, RunQueue2.moving ({ x.ag j with pc := pc' } : Cpu) τ ↔ τ = (x.ag j).l "t") :
    J2F ({ x.p with g := g' } : Sys n) a Q' L (srcOf (upd x.ag j { x.ag j with pc := pc' })) ∧
    LQ ({ x.p with g := g' } : Sys n) Q' L ∧
    MV ({ x.p with g := g' } : Sys n) Q' L (srcOf (upd x.ag j { x.ag j with pc := pc' })) ∧
    (∀ τ, RunQueue2.moving ({ x.ag j with pc := pc' } : Cpu) τ →
      RunQueue2.moving (x.ag j) τ ∨ onQ Q τ) ∧
    (∀ c τ, popped (x.p.cpu c) τ → ∀ i, τ ∉ Q' i) := by
  have hmem : onQ Q ((x.ag j).l "t") := ⟨i0, hti⟩
  refine ⟨fun τ => ?_, fun τ hm => ?_, fun τ hmv => ?_, fun τ hm => Or.inr ((hmov τ).1 hm ▸ hmem),
    fun c τ hp i hm => ?_⟩
  · show a.g "inq" τ ≠ 0 ↔ _
    rw [h.j2 τ]
    constructor
    · rintro (hon | hpop | hm | ⟨j', hj'⟩)
      · by_cases e : τ = (x.ag j).l "t"
        · exact Or.inr (Or.inr (Or.inr ⟨j, by rw [upd_same]; exact (hmov τ).2 e⟩))
        · exact Or.inl ((hQ' τ).2 ⟨hon, e⟩)
      · exact Or.inr (Or.inl hpop)
      · exact Or.inr (Or.inr (Or.inl hm))
      · have ne : j' ≠ j := fun e => hnm τ (e ▸ hj')
        exact Or.inr (Or.inr (Or.inr ⟨j', by rw [upd_ne _ _ _ _ ne]; exact hj'⟩))
    · rintro (hon | hpop | hm | hmv)
      · exact Or.inl ((hQ' τ).1 hon).1
      · exact Or.inr (Or.inl hpop)
      · exact Or.inr (Or.inr (Or.inl hm))
      · rcases ag_ex_of (P := fun c => RunQueue2.moving c τ) hmv with hc | ⟨j', -, hj'⟩
        · rw [(hmov τ).1 hc]; exact Or.inl hmem
        · exact Or.inr (Or.inr (Or.inr ⟨j', hj'⟩))
  · obtain ⟨a1, a2, a3⟩ := h.lqc τ hm
    exact ⟨a1, a2, fun hon => a3 ((hQ' τ).1 hon).1⟩
  · rcases ag_ex_of (P := fun c => RunQueue2.moving c τ) hmv with hc | ⟨j', -, hj'⟩
    · have e := (hmov τ).1 hc
      subst e
      refine ⟨fun hon => ((hQ' _).1 hon).2 rfl, fun k hp => h.jq.off k _ hp _ hti, fun hm => ?_⟩
      obtain ⟨c, hc1, hc2⟩ := (h.lqc _ hm).2.2 hmem
      have hl := (h.jq.cpu c).last (by omega)
      rw [hc1] at hl
      have e := h.jq.qs.disj _ _ _ (mem_of_getLast? hl) hti
      exact hnc c (e ▸ (h.jq.cpu c).cr_ei (by omega))
    · obtain ⟨b1, b2, b3⟩ := h.mv τ ⟨j', hj'⟩
      exact ⟨fun hon => b1 ((hQ' τ).1 hon).1, b2, b3⟩
  · exact absurd ((hQ' τ).1 ⟨i, hm⟩).1 (fun ⟨i', hi'⟩ => h.jq.off c τ hp i' hi')

/-- The witness after the unlink, by membership. -/
theorem onQ_erase {Q : Nat → List Nat} {i0 t : Nat} {l1 l2 : List Nat} (e0 : Q i0 = l1 ++ t :: l2)
    (hnd : (Q i0).Nodup) (hdj : ∀ i i' τ, τ ∈ Q i → τ ∈ Q i' → i = i') (τ : Nat) :
    onQ (setQ Q i0 (l1 ++ l2)) τ ↔ onQ Q τ ∧ τ ≠ t := by
  rw [e0] at hnd
  have hnt : t ∉ l1 ++ l2 := RunQueue2.nodup_mid_notin hnd
  have hsub : ∀ τ, τ ∈ l1 ++ l2 → τ ∈ l1 ++ t :: l2 := by
    intro τ hτ
    simp only [List.mem_append, List.mem_cons] at hτ ⊢
    rcases hτ with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hsup : ∀ τ, τ ∈ l1 ++ t :: l2 → τ ≠ t → τ ∈ l1 ++ l2 := by
    intro τ hτ ne
    simp only [List.mem_append, List.mem_cons] at hτ ⊢
    rcases hτ with h | h | h
    · exact Or.inl h
    · exact absurd h ne
    · exact Or.inr h
  constructor
  · rintro ⟨i, hi⟩
    by_cases e : i = i0
    · subst e; rw [setQ_same] at hi
      exact ⟨⟨i, by rw [e0]; exact hsub τ hi⟩, fun e' => hnt (e' ▸ hi)⟩
    · rw [setQ_ne _ _ e] at hi
      exact ⟨⟨i, hi⟩, fun e' => e (hdj _ _ _ hi (by rw [e0, e']; simp))⟩
  · rintro ⟨⟨i, hi⟩, ne⟩
    by_cases e : i = i0
    · subst e; rw [e0] at hi; exact ⟨i, by rw [setQ_same]; exact hsup τ hi ne⟩
    · exact ⟨i, by rw [setQ_ne _ _ e]; exact hi⟩

/-- **The unlink**, at the head (pc 38) or behind a thread (pc 40):
the store and the chain it leaves are given. -/
theorem QI.aunlink (h : QI x a Q L) (hI : Scheduler.Loop.Inv a) (j : Fin m) (pc' : Nat)
    (g' : Store) {l1 l2 : List Nat} (hp : (x.ag j).pc = 38 ∨ (x.ag j).pc = 40)
    (hpc' : pc' = 39 ∨ pc' = 41)
    (e0 : Q ((x.ag j).l "i") = l1 ++ (x.ag j).l "t" :: l2)
    (hpv : (x.ag j).l "pv" = l1.getLast?.getD 0) (hnx : (x.ag j).l "nx" = l2.head?.getD 0)
    (hchain : Chain (fun τ b => g' "qnext" τ = b) (g' "qhead" ((x.ag j).l "i")) (l1 ++ l2))
    (hw : ∀ w, w ≠ "qhead" → w ≠ "qnext" → g' w = x.p.g w)
    (hhead : ∀ i, i ≠ (x.ag j).l "i" → g' "qhead" i = x.p.g "qhead" i)
    (hnext : ∀ τ, g' "qnext" τ = x.p.g "qnext" τ ∨ τ ∈ Q ((x.ag j).l "i")) :
    QI ({ p := { x.p with g := g' }, ag := upd x.ag j { x.ag j with pc := pc' } } : Joint n m)
      a (setQ Q ((x.ag j).l "i") (l1 ++ l2)) L := by
  have hK := h.ag j
  have hcr : RunQueue2.inCrit (x.ag j) := by unfold RunQueue2.inCrit; omega
  have hdl0 := h.jd.toDL h.jq
  have hidx := h.idx_rm j (by omega)
  have hti : (x.ag j).l "t" ∈ Q ((x.ag j).l "i") := by rw [e0]; simp
  have hnc : ∀ c, ¬ crIdx (x.p.cpu c) ((x.ag j).l "i") := by
    intro c; obtain ⟨p', hp', e⟩ := hidx; rw [e]; exact h.no_cr hcr hp'
  have hwo : ∀ w, (w ≠ "qhead" ∧ w ≠ "qnext") → ∀ i, g' w i = x.p.g w i :=
    fun w hw' i => by rw [hw w hw'.1 hw'.2]
  have hmov : ∀ τ, RunQueue2.moving ({ x.ag j with pc := pc' } : Cpu) τ ↔ τ = (x.ag j).l "t" := by
    intro τ; unfold RunQueue2.moving; dsimp only
    constructor
    · rintro ⟨e, -⟩; exact e.symm
    · rintro rfl; exact ⟨rfl, by omega⟩
  obtain ⟨r1, r2, r3, r4, r5⟩ := h.rel_erase j pc' g' hti hnc
    (onQ_erase e0 (h.jq.qs.nodup _) h.jq.qs.disj) (fun τ hm => by have := hm.2; omega) hmov
  have hgap : RunQueue2.Gap (setQ Q ((x.ag j).l "i") (l1 ++ l2) ((x.ag j).l "i")) ((x.ag j).l "pv")
      ((x.ag j).l "nx") := by rw [setQ_same]; exact ⟨l1, l2, rfl, hpv, hnx⟩
  refine h.amk hI j pc' g' _ ?_ (by unfold RunQueue2.inCrit; dsimp only; omega) ?_ r5 r1 r2 r3 r4 ?_
    (by omega)
  · exact ⟨hcr, hidx,
      fun w h1 _ h3 _ _ _ => hw w h1 h3,
      hhead, fun i _ => hwo _ (by decide) i, fun i hi => setQ_ne _ _ hi,
      fun τ => (hnext τ).imp id Or.inl, fun τ => Or.inl (hwo _ (by decide) τ),
      fun τ => Or.inl (hwo _ (by decide) τ), fun τ => Or.inl (hwo _ (by decide) τ)⟩
  · refine hdl0.erase e0 hchain hhead (fun i' τ hi' hτ => ?_) (fun i' => hwo _ (by decide) i')
      (fun b => hwo _ (by decide) b) (fun τ => hwo _ (by decide) τ) (fun τ => hwo _ (by decide) τ)
      ?_ (fun h2 h1 => ?_) (fun b y eb => ?_)
      (fun i' hx => xb_stale (fun hs => by have := hs.2; omega) hx)
      (fun b hx => xb_prev (fun hs => by have := hs.2; omega) hx)
      (fun τ hx => xb_link (fun hs => by have := hs.2; omega) hx)
      (fun τ hx => xb_unl (fun hs => by have := hs.2; omega) hx)
    · rcases hnext τ with e | hm
      · exact e
      · exact absurd (h.jq.qs.disj _ _ _ hτ hm) hi'
    · exact Or.inr ⟨j, by
        show RunQueue2.unlinked (upd x.ag j _ j) _
        rw [upd_same]; exact ⟨rfl, by dsimp only; omega⟩⟩
    · exact Or.inr ⟨j, by
        show RunQueue2.stale (upd x.ag j _ j) _
        rw [upd_same]
        refine ⟨rfl, ?_⟩
        have : (x.ag j).l "nx" = 0 := by rw [hnx, h2]; rfl
        dsimp only; omega⟩
    · exact Or.inr ⟨j, by
        show RunQueue2.prevStale (upd x.ag j _ j) _
        rw [upd_same]
        refine ⟨?_, by dsimp only; omega⟩
        show (x.ag j).l "nx" = b
        rw [hnx, eb]; rfl⟩
  · have hk := hK
    rcases hp with hp | hp <;> rcases hpc' with hpc' | hpc' <;> subst hpc' <;>
    ( simp [RunQueue2.cpuOK_iff, RunQueue2.found, RunQueue2.notFound, NPRIO, RunQueue2.NTHREADS,
            hp, upd_apply] at hk ⊢
      rw [hwo _ (by decide)]
      first | exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hgap⟩ | (simp_all; done) )

/-- The unlink at the head of the list. -/
theorem QI.a38 (h : QI x a Q L) (hI : Scheduler.Loop.Inv a) (j : Fin m) (v : Nat)
    (hp : (x.ag j).pc = 38) : ∃ Q', QI (astep x j v) a Q' L := by
  have hp' : (x.sa.cpu j).pc = 38 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with g := x.p.g.set "qhead" ((x.ag j).l "i") ((x.ag j).l "nx"), cpu := upd x.sa.cpu j { x.ag j with pc := 39 } } := by
    step_simp hp' <;> first | rfl | exact ⟨rfl, rfl⟩
  rw [astep_of' e]
  have hK := h.ag j
  obtain ⟨l1, l2, e0, hpv, hnx⟩ := h.rm_facts j (Or.inl hp)
  have hl1 : l1 = [] := RunQueue2.nil_of_last_zero
    (fun τ hτ => h.jq.qs.mem_ne_zero (i := (x.ag j).l "i") (by rw [e0]; exact List.mem_append_left _ hτ))
    (by rw [← hpv]; exact hK.pv38 hp)
  subst hl1
  have hc := h.jq.qs.chain ((x.ag j).l "i")
  rw [e0] at hc
  obtain ⟨_, _, nx', hr, hcL⟩ := Chain.cons_inv hc
  have enx : (x.ag j).l "nx" = nx' := (hK.nxRm (by omega)).trans hr
  refine ⟨_, h.aunlink hI j 39 _ (Or.inl hp) (Or.inl rfl) e0 hpv hnx ?_
    (fun w h1 _ => by funext i; simp [Store.set_def, h1])
    (fun i hi => by simp [Store.set_def, hi]) (fun τ => Or.inl (by simp [Store.set_def]))⟩
  simp [Store.set_def]; rw [enx]; exact hcL

/-- The unlink behind a thread. -/
theorem QI.a40 (h : QI x a Q L) (hI : Scheduler.Loop.Inv a) (j : Fin m) (v : Nat)
    (hp : (x.ag j).pc = 40) : ∃ Q', QI (astep x j v) a Q' L := by
  have hp' : (x.sa.cpu j).pc = 40 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with g := x.p.g.set "qnext" ((x.ag j).l "pv") ((x.ag j).l "nx"), cpu := upd x.sa.cpu j { x.ag j with pc := 41 } } := by
    step_simp hp' <;> first | rfl | exact ⟨rfl, rfl⟩
  rw [astep_of' e]
  have hK := h.ag j
  obtain ⟨l1, l2, e0, hpv, hnx⟩ := h.rm_facts j (Or.inr hp)
  have hlast := RunQueue2.last_of_getD hpv (hK.pv40 hp)
  have hpvin : (x.ag j).l "pv" ∈ Q ((x.ag j).l "i") := by
    rw [e0]; exact List.mem_append_left _ (mem_of_getLast? hlast)
  have hc := h.jq.qs.chain ((x.ag j).l "i")
  rw [e0] at hc
  have hnd : (l1 ++ (x.ag j).l "t" :: l2).Nodup := e0 ▸ h.jq.qs.nodup ((x.ag j).l "i")
  refine ⟨_, h.aunlink hI j 41 _ (Or.inr hp) (Or.inr rfl) e0 hpv hnx ?_
    (fun w _ h3 => by funext i; simp [Store.set_def, h3])
    (fun i _ => by simp [Store.set_def]) (fun τ => ?_)⟩
  · have eh : (x.p.g.set "qnext" ((x.ag j).l "pv") ((x.ag j).l "nx")) "qhead" ((x.ag j).l "i") =
        x.p.g "qhead" ((x.ag j).l "i") := by simp [Store.set_def]
    rw [eh]
    refine hc.erase_mid (R := Nx x.p.g) hnd hlast (hK.nxRm (by omega)).symm
      (fun _ _ h1 h2 => Nx_functional h1 h2) (fun τ _ hne b => ?_) (by simp [Store.set_def])
    simp [Nx, Store.set_def, hne]
  · by_cases eτ : τ = (x.ag j).l "pv"
    · exact Or.inr (eτ ▸ hpvin)
    · exact Or.inl (by simp [Store.set_def, eτ])

/-! ### The insertion's link -/

/-- The relation's clauses after the thread in mid-move is linked. -/
theorem QI.rel_append (h : QI x a Q L) (j : Fin m) (pc' : Nat) (g' : Store) {Q' : Nat → List Nat}
    (hmvt : RunQueue2.moving (x.ag j) ((x.ag j).l "t"))
    (hQ' : ∀ τ, onQ Q' τ ↔ onQ Q τ ∨ τ = (x.ag j).l "t")
    (hnm : ∀ τ, ¬ RunQueue2.moving ({ x.ag j with pc := pc' } : Cpu) τ) :
    J2F ({ x.p with g := g' } : Sys n) a Q' L (srcOf (upd x.ag j { x.ag j with pc := pc' })) ∧
    LQ ({ x.p with g := g' } : Sys n) Q' L ∧
    MV ({ x.p with g := g' } : Sys n) Q' L (srcOf (upd x.ag j { x.ag j with pc := pc' })) ∧
    (∀ τ, RunQueue2.moving ({ x.ag j with pc := pc' } : Cpu) τ →
      RunQueue2.moving (x.ag j) τ ∨ onQ Q τ) ∧
    (∀ c τ, popped (x.p.cpu c) τ → ∀ i, τ ∉ Q' i) := by
  obtain ⟨m1, m2, m3⟩ := h.mv _ ⟨j, hmvt⟩
  refine ⟨fun τ => ?_, fun τ hm => ?_, fun τ hmv => ?_, fun τ hm => absurd hm (hnm τ),
    fun c τ hp i hm => ?_⟩
  · show a.g "inq" τ ≠ 0 ↔ _
    rw [h.j2 τ]
    constructor
    · rintro (hon | hpop | hm | ⟨j', hj'⟩)
      · exact Or.inl ((hQ' τ).2 (Or.inl hon))
      · exact Or.inr (Or.inl hpop)
      · exact Or.inr (Or.inr (Or.inl hm))
      · by_cases e : j' = j
        · subst e; exact Or.inl ((hQ' τ).2 (Or.inr hj'.1.symm))
        · exact Or.inr (Or.inr (Or.inr ⟨j', by rw [upd_ne _ _ _ _ e]; exact hj'⟩))
    · rintro (hon | hpop | hm | hmv)
      · rcases (hQ' τ).1 hon with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inr ⟨j, h1 ▸ hmvt⟩))
      · exact Or.inr (Or.inl hpop)
      · exact Or.inr (Or.inr (Or.inl hm))
      · rcases ag_ex_of (P := fun c => RunQueue2.moving c τ) hmv with hc | ⟨j', -, hj'⟩
        · exact absurd hc (hnm τ)
        · exact Or.inr (Or.inr (Or.inr ⟨j', hj'⟩))
  · obtain ⟨a1, a2, a3⟩ := h.lqc τ hm
    refine ⟨a1, a2, fun hon => ?_⟩
    rcases (hQ' τ).1 hon with h1 | h1
    · exact a3 h1
    · exact absurd (h1 ▸ hm) m3
  · rcases ag_ex_of (P := fun c => RunQueue2.moving c τ) hmv with hc | ⟨j', hne, hj'⟩
    · exact absurd hc (hnm τ)
    · obtain ⟨b1, b2, b3⟩ := h.mv τ ⟨j', hj'⟩
      refine ⟨fun hon => ?_, b2, b3⟩
      rcases (hQ' τ).1 hon with h1 | h1
      · exact b1 h1
      · exact hne (h.mvU _ _ _ hj' (h1 ▸ hmvt))
  · rcases (hQ' τ).1 ⟨i, hm⟩ with ⟨i', hi'⟩ | h1
    · exact h.jq.off c τ hp i' hi'
    · exact m2 c (h1 ▸ hp)

/-- The witness after the link, by membership. -/
theorem onQ_append {Q : Nat → List Nat} {i0 t : Nat} (τ : Nat) :
    onQ (setQ Q i0 (Q i0 ++ [t])) τ ↔ onQ Q τ ∨ τ = t := by
  constructor
  · rintro ⟨i, hi⟩
    rcases RunQueue2.mem_setQ_snoc.1 hi with h1 | ⟨-, h1⟩
    · exact Or.inl ⟨i, h1⟩
    · exact Or.inr h1
  · rintro (⟨i, hi⟩ | e)
    · exact ⟨i, RunQueue2.mem_setQ_snoc.2 (Or.inl hi)⟩
    · exact ⟨i0, RunQueue2.mem_setQ_snoc.2 (Or.inr ⟨rfl, e⟩)⟩

/-- **The link**, into an empty list (pc 51) or behind its tail (pc
55): the store and the chain it leaves are given. -/
theorem QI.alink (h : QI x a Q L) (hI : Scheduler.Loop.Inv a) (j : Fin m) (pc' : Nat)
    (g' : Store) (hp : (x.ag j).pc = 51 ∨ (x.ag j).pc = 55) (hpc' : pc' = 52 ∨ pc' = 56)
    (hchain : Chain (fun τ b => g' "qnext" τ = b) (g' "qhead" ((x.ag j).l "i"))
      (Q ((x.ag j).l "i") ++ [(x.ag j).l "t"]))
    (hprevt : x.p.g "qprev" ((x.ag j).l "t") = (Q ((x.ag j).l "i")).getLast?.getD 0)
    (hw : ∀ w, w ≠ "qhead" → w ≠ "qnext" → g' w = x.p.g w)
    (hhead : ∀ i, i ≠ (x.ag j).l "i" → g' "qhead" i = x.p.g "qhead" i)
    (hnext : ∀ τ, g' "qnext" τ = x.p.g "qnext" τ ∨ τ ∈ Q ((x.ag j).l "i"))
    (hn0 : g' "qnext" ((x.ag j).l "t") = 0) :
    QI ({ p := { x.p with g := g' }, ag := upd x.ag j { x.ag j with pc := pc' } } : Joint n m)
      a (setQ Q ((x.ag j).l "i") (Q ((x.ag j).l "i") ++ [(x.ag j).l "t"])) L := by
  have hK := h.ag j
  have hcr : RunQueue2.inCrit (x.ag j) := by unfold RunQueue2.inCrit; omega
  have hdl0 := h.jd.toDL h.jq
  have hidx := h.idx_ins j (by omega)
  have hmvt : RunQueue2.moving (x.ag j) ((x.ag j).l "t") := ⟨rfl, by omega⟩
  have hnq : ∀ i, (x.ag j).l "t" ∉ Q i := fun i hm => (h.mv _ ⟨j, hmvt⟩).1 ⟨i, hm⟩
  have hwo : ∀ w, (w ≠ "qhead" ∧ w ≠ "qnext") → ∀ i, g' w i = x.p.g w i :=
    fun w hw' i => by rw [hw w hw'.1 hw'.2]
  obtain ⟨r1, r2, r3, r4, r5⟩ := h.rel_append j pc' g' hmvt onQ_append
    (fun τ hm => by have := hm.2; dsimp only at this; omega)
  have hlastn : (setQ Q ((x.ag j).l "i") (Q ((x.ag j).l "i") ++ [(x.ag j).l "t"])
      ((x.ag j).l "i")).getLast? = some ((x.ag j).l "t") := by rw [setQ_same]; simp
  refine h.amk hI j pc' g' _ ?_ (by unfold RunQueue2.inCrit; dsimp only; omega) ?_ r5 r1 r2 r3 r4 ?_
    (by omega)
  · exact ⟨hcr, hidx,
      fun w h1 _ h3 _ _ _ => hw w h1 h3,
      hhead, fun i _ => hwo _ (by decide) i, fun i hi => setQ_ne _ _ hi,
      fun τ => (hnext τ).imp id Or.inl, fun τ => Or.inl (hwo _ (by decide) τ),
      fun τ => Or.inl (hwo _ (by decide) τ), fun τ => Or.inl (hwo _ (by decide) τ)⟩
  · refine hdl0.append hnq hchain hhead (fun i' τ hi' hτ => ?_) (fun i' => hwo _ (by decide) i')
      (fun b => hwo _ (by decide) b) (fun τ => hwo _ (by decide) τ) (fun τ => hwo _ (by decide) τ)
      (fun _ => hprevt) ?_ ?_
      (fun i' hx => xb_stale (fun hs => by have := hs.2; omega) hx)
      (fun b hx => xb_prev (fun hs => by have := hs.2; omega) hx)
      (fun τ hx => xb_link (fun hs => by have := hs.2; omega) hx)
      (fun τ hx => xb_unl (fun hs => by have := hs.2; omega) hx)
    · rcases hnext τ with e | hm
      · exact e
      · exact absurd (h.jq.qs.disj _ _ _ hτ hm) hi'
    · exact Or.inr ⟨j, by
        show RunQueue2.linking (upd x.ag j _ j) _
        rw [upd_same]; exact ⟨rfl, by dsimp only; omega⟩⟩
    · exact Or.inr ⟨j, by
        show RunQueue2.stale (upd x.ag j _ j) _
        rw [upd_same]; exact ⟨rfl, by dsimp only; omega⟩⟩
  · have hk := hK
    have hof' : g' "qof" ((x.ag j).l "t") = x.p.g "qof" ((x.ag j).l "t") := hwo _ (by decide) _
    generalize setQ Q ((x.ag j).l "i") (Q ((x.ag j).l "i") ++ [(x.ag j).l "t"]) = Q1 at hlastn ⊢
    rcases hp with hp | hp <;> rcases hpc' with hpc' | hpc' <;> subst hpc' <;>
    ( simp [RunQueue2.cpuOK_iff, RunQueue2.found, RunQueue2.notFound, NPRIO, RunQueue2.NTHREADS,
            hp, upd_apply] at hk ⊢
      rw [hof']
      first | exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hn0, hlastn⟩ | (simp_all; done) )

/-- The link into an empty list. -/
theorem QI.a51 (h : QI x a Q L) (hI : Scheduler.Loop.Inv a) (j : Fin m) (v : Nat)
    (hp : (x.ag j).pc = 51) : ∃ Q', QI (astep x j v) a Q' L := by
  have hp' : (x.sa.cpu j).pc = 51 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with g := x.p.g.set "qhead" ((x.ag j).l "i") ((x.ag j).l "t"), cpu := upd x.sa.cpu j { x.ag j with pc := 52 } } := by
    step_simp hp' <;> first | rfl | exact ⟨rfl, rfl⟩
  rw [astep_of' e]
  have hK := h.ag j
  have hn0 := hK.next0 (by omega)
  have ht0 : (x.ag j).l "t" ≠ 0 := by have := hK.t5 (by omega); omega
  have hnil : Q ((x.ag j).l "i") = [] := h.jq.qs.head_zero (hK.head0 (by omega))
  refine ⟨_, h.alink hI j 52 _ (Or.inl hp) (Or.inl rfl) ?_ (by rw [hnil]; exact hK.prev0 (Or.inr hp))
    (fun w h1 _ => by funext i; simp [Store.set_def, h1])
    (fun i hi => by simp [Store.set_def, hi]) (fun τ => Or.inl (by simp [Store.set_def]))
    (by simpa [Store.set_def] using hn0)⟩
  rw [hnil]; simp [Store.set_def]
  exact .cons ht0 hn0 .nil

/-- The link behind the tail of the list. -/
theorem QI.a55 (h : QI x a Q L) (hI : Scheduler.Loop.Inv a) (j : Fin m) (v : Nat)
    (hp : (x.ag j).pc = 55) : ∃ Q', QI (astep x j v) a Q' L := by
  have hp' : (x.sa.cpu j).pc = 55 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with g := x.p.g.set "qnext" ((x.ag j).l "tl") ((x.ag j).l "t"), cpu := upd x.sa.cpu j { x.ag j with pc := 56 } } := by
    step_simp hp' <;> first | rfl | exact ⟨rfl, rfl⟩
  rw [astep_of' e]
  have hK := h.ag j
  have hcr : RunQueue2.inCrit (x.ag j) := by unfold RunQueue2.inCrit; omega
  have hn0 := hK.next0 (by omega)
  have ht0 : (x.ag j).l "t" ≠ 0 := by have := hK.t5 (by omega); omega
  have hmvt : RunQueue2.moving (x.ag j) ((x.ag j).l "t") := ⟨rfl, by omega⟩
  have hnq : ∀ i, (x.ag j).l "t" ∉ Q i := fun i hm => (h.mv _ ⟨j, hmvt⟩).1 ⟨i, hm⟩
  obtain ⟨L0, hL0⟩ := h.jq.qs.head_ne (hK.headNe (by omega))
  obtain ⟨b, hb⟩ := RunQueue2.getLast?_of_ne_nil (L := Q ((x.ag j).l "i")) (by rw [hL0]; simp)
  have hns : ¬ St x.p.cpu (srcOf x.ag) ((x.ag j).l "i") := by
    obtain ⟨p', hp1, ei⟩ := h.idx_ins j (by omega)
    rintro (⟨c, hc⟩ | ⟨j', hj'⟩)
    · have hcc := (h.jq.cpu c).cr_ei (by unfold stale at hc; omega)
      rw [hc.1, ei] at hcc
      exact h.no_cr hcr hp1 hcc
    · have hr' := (h.rng j').2
      have hsp := hj'.2
      have hcr' : RunQueue2.inCrit (x.ag j') := by unfold RunQueue2.inCrit; omega
      have hi' : ∃ p', p' < 4 ∧ (x.ag j').l "i" = (x.ag j').l "q" * 4 + p' := by
        by_cases h1 : (x.ag j').pc = 52 ∨ (x.ag j').pc = 56
        · exact ⟨_, (h.ag j').pRq (by omega), (h.ag j').iIns (by omega)⟩
        · obtain ⟨hi, hlv⟩ := (h.ag j').iRm (by omega); exact ⟨_, hlv, hi⟩
      obtain ⟨p2, hp2, ei'⟩ := hi'
      have hq := (idx_inj hp2 hp1 (ei'.symm.trans (hj'.1.trans ei))).1
      have ej := h.aexcl hcr' hcr hq
      subst ej; omega
  have htl : (x.ag j).l "tl" = b := by rw [hK.tl (by omega)]; exact h.jq.qs.tail _ b hb hns
  have hbm : b ∈ Q ((x.ag j).l "i") := mem_of_getLast? hb
  have hbt : (x.ag j).l "t" ≠ b := fun e => hnq _ (e ▸ hbm)
  rw [htl]
  refine ⟨_, h.alink hI j 56 _ (Or.inr hp) (Or.inr rfl) ?_
    (by rw [hK.prevTl (Or.inr hp), htl, hb]; rfl)
    (fun w _ h3 => by funext i; simp [Store.set_def, h3])
    (fun i _ => by simp [Store.set_def]) (fun τ => ?_)
    (by simpa [Store.set_def, hbt] using hn0)⟩
  · have := (h.jq.qs.tailLink hb hn0 ht0 hnq).chain ((x.ag j).l "i")
    rw [upd_same] at this
    exact this
  · by_cases eτ : τ = b
    · exact Or.inr (eτ ▸ hbm)
    · exact Or.inl (by simp [Store.set_def, eτ])

/-! ## Every instruction of the requeue -/

/-- **A step of an agent's requeue keeps the joined invariant**, the
state of scheduler/loop.lean's program and the wake lists' witness
standing: to that program a requeue is no step. -/
theorem QI.astep (hn : n ≤ Scheduler.Loop.NCPU) (h : QI x a Q L) (j : Fin m) (v : Nat)
    (hne : (x.ag j).pc ≠ 62) : ∃ Q', QI (astep x j v) a Q' L := by
  obtain ⟨hI, -⟩ := Scheduler.Loop.bound_reach hn h.ra
  have hr := h.rng j
  have hd := (h.ag j).dead
  by_cases hp : (x.ag j).pc = 3
  · exact ⟨Q, h.a3 j v hp⟩
  by_cases hp : (x.ag j).pc = 4
  · exact ⟨Q, h.a4 j v hp⟩
  by_cases hp : (x.ag j).pc = 5
  · exact ⟨Q, h.a5 j v hp⟩
  by_cases hp : (x.ag j).pc = 6
  · exact ⟨Q, h.a6 j v hp⟩
  by_cases hp : (x.ag j).pc = 7
  · exact ⟨Q, h.a7 j v hp⟩
  by_cases hp : (x.ag j).pc = 8
  · exact ⟨Q, h.a8 j v hp⟩
  by_cases hp : (x.ag j).pc = 9
  · exact ⟨Q, h.a9 j v hp⟩
  by_cases hp : (x.ag j).pc = 11
  · exact ⟨Q, h.a11 j v hp⟩
  by_cases hp : (x.ag j).pc = 12
  · exact ⟨Q, h.a12 j v hp⟩
  by_cases hp : (x.ag j).pc = 13
  · exact ⟨Q, h.a13 j v hp⟩
  by_cases hp : (x.ag j).pc = 14
  · exact ⟨Q, h.a14 j v hp⟩
  by_cases hp : (x.ag j).pc = 15
  · exact ⟨Q, h.a15 j v hp⟩
  by_cases hp : (x.ag j).pc = 16
  · exact ⟨Q, h.a16 j v hp⟩
  by_cases hp : (x.ag j).pc = 17
  · exact ⟨Q, h.a17 j v hp⟩
  by_cases hp : (x.ag j).pc = 18
  · exact ⟨Q, h.a18 j v hp⟩
  by_cases hp : (x.ag j).pc = 19
  · exact ⟨Q, h.a19 j v hp⟩
  by_cases hp : (x.ag j).pc = 20
  · exact ⟨Q, h.a20 j v hp⟩
  by_cases hp : (x.ag j).pc = 21
  · exact ⟨Q, h.a21 j v hp⟩
  by_cases hp : (x.ag j).pc = 22
  · exact ⟨Q, h.a22 j v hp⟩
  by_cases hp : (x.ag j).pc = 23
  · exact ⟨Q, h.a23 j v hp⟩
  by_cases hp : (x.ag j).pc = 24
  · exact ⟨Q, h.a24 j v hp⟩
  by_cases hp : (x.ag j).pc = 26
  · exact ⟨Q, h.a26 j v hp⟩
  by_cases hp : (x.ag j).pc = 27
  · exact ⟨Q, h.a27 j v hp⟩
  by_cases hp : (x.ag j).pc = 28
  · exact ⟨Q, h.a28 j v hp⟩
  by_cases hp : (x.ag j).pc = 29
  · exact ⟨Q, h.a29 j v hp⟩
  by_cases hp : (x.ag j).pc = 30
  · exact ⟨Q, h.a30 j v hp⟩
  by_cases hp : (x.ag j).pc = 31
  · exact ⟨Q, h.a31 j v hp⟩
  by_cases hp : (x.ag j).pc = 33
  · exact ⟨Q, h.a33 j v hp⟩
  by_cases hp : (x.ag j).pc = 34
  · exact ⟨Q, h.a34 j v hp⟩
  by_cases hp : (x.ag j).pc = 35
  · exact ⟨Q, h.a35 j v hp⟩
  by_cases hp : (x.ag j).pc = 36
  · exact ⟨Q, h.a36 j v hp⟩
  by_cases hp : (x.ag j).pc = 37
  · exact ⟨Q, h.a37 j v hp⟩
  by_cases hp : (x.ag j).pc = 38
  · exact h.a38 hI j v hp
  by_cases hp : (x.ag j).pc = 39
  · exact ⟨Q, h.a39 j v hp⟩
  by_cases hp : (x.ag j).pc = 40
  · exact h.a40 hI j v hp
  by_cases hp : (x.ag j).pc = 41
  · exact ⟨Q, h.a41 j v hp⟩
  by_cases hp : (x.ag j).pc = 42
  · exact ⟨Q, h.a42 hI j v hp⟩
  by_cases hp : (x.ag j).pc = 43
  · exact ⟨Q, h.a43 j v hp⟩
  by_cases hp : (x.ag j).pc = 44
  · exact ⟨Q, h.a44 hI j v hp⟩
  by_cases hp : (x.ag j).pc = 45
  · exact ⟨Q, h.a45 hI j v hp⟩
  by_cases hp : (x.ag j).pc = 46
  · exact ⟨Q, h.a46 j v hp⟩
  by_cases hp : (x.ag j).pc = 47
  · exact ⟨Q, h.a47 hI j v hp⟩
  by_cases hp : (x.ag j).pc = 48
  · exact ⟨Q, h.a48 j v hp⟩
  by_cases hp : (x.ag j).pc = 49
  · exact ⟨Q, h.a49 j v hp⟩
  by_cases hp : (x.ag j).pc = 50
  · exact ⟨Q, h.a50 hI j v hp⟩
  by_cases hp : (x.ag j).pc = 51
  · exact h.a51 hI j v hp
  by_cases hp : (x.ag j).pc = 52
  · exact ⟨Q, h.a52 j v hp⟩
  by_cases hp : (x.ag j).pc = 53
  · exact ⟨Q, h.a53 j v hp⟩
  by_cases hp : (x.ag j).pc = 54
  · exact ⟨Q, h.a54 hI j v hp⟩
  by_cases hp : (x.ag j).pc = 55
  · exact h.a55 hI j v hp
  by_cases hp : (x.ag j).pc = 56
  · exact ⟨Q, h.a56 hI j v hp⟩
  by_cases hp : (x.ag j).pc = 57
  · exact ⟨Q, h.a57 hI j v hp⟩
  by_cases hp : (x.ag j).pc = 58
  · exact ⟨Q, h.a58 hI j v hp⟩
  by_cases hp : (x.ag j).pc = 59
  · exact ⟨Q, h.a59 j v hp⟩
  by_cases hp : (x.ag j).pc = 60
  · exact ⟨Q, h.a60 j v hp⟩
  by_cases hp : (x.ag j).pc = 61
  · exact ⟨Q, h.a61 j v hp⟩
  omega

/-- info: 'Scheduler.Whole3.QI.astep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms QI.astep

end Scheduler.Whole3
