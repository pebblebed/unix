-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_abs

/-!
# concurrency/lendlock_abs_step.lean

Every step of concurrency/lendlock.lean's listing keeps
concurrency/lendlock_abs.lean's relation to adaptive.lean's abstract
turnstile, answered by no abstract step, by one, or at five places by
several (PLAN.md, "G8n"). The theorem, `lendlock_abs`: every state
the listing reaches on at most MAX_CPUS CPUs is related to a state the
abstract program reaches.

The method is concurrency/lendlock_flag.lean's: a table over the 351
instructions (`tblX`) for the steps that are no abstract step
(`sOK`) or one quiet abstract step of the same kind (`mOK`), and the
rest by name. Where the abstract program takes several steps for
one of the listing's:

* 26 and 244, the wait for the lock's own chain seen served: the
  abstract ticket is drawn, read and found served (three steps);
* 38, the exchange of the `on` word: the abstract enrolment and its
  count (two);
* 260, no turnstile found: the abstract choice of `more`, the read
  of the count and its test (three);
* 279, the exchange that clears the popped thread's `on` word: the
  abstract choice of `more`, the count read and tested, the pick,
  its test, the count's store and the membership word's (eight);
* 335, the wake's compare-and-swap: the abstract one and the
  assignment of `more` (two).

What is read of the queue (`at260`, `at279`, `at282`) comes through
the view (concurrency/lendlock_view.lean) from turnstile2_inv.lean's
`ListsOK`: a lock that names no turnstile has nobody enrolled, the
thread a wake unlinks is enrolled on the wake's lock, and the count
the wake read is 1 exactly when nobody else is.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

namespace Concurrency.LendLock.Abs
open Model Concurrency.LendLock

variable {n : Nat} {s : Sys n} {s2 : Sys (n + n)}

/-! ## What is read of the queue -/

theorem total_pos {W : Nat → List Nat} {u p τ : Nat} (hp : p < Concurrency.Turnstile2.NPRIO)
    (h : τ ∈ W (u * Concurrency.Turnstile2.NPRIO + p)) :
    0 < Concurrency.Turnstile2.total W u := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have hl : 0 < (W (u * Concurrency.Turnstile2.NPRIO + p)).length := List.length_pos_of_mem h
  have hp' : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by
    simp only [Concurrency.Turnstile2.NPRIO, Concurrency.Lend.NPRIO] at hp; omega
  simp only [Concurrency.Turnstile2.total, Concurrency.Turnstile2.NPRIO, Concurrency.Lend.NPRIO,
    List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil] at h0 hl
  rcases hp' with rfl | rfl | rfl | rfl <;> omega

/-- While the thread's agent is in a chain section of its lock and
is itself at no window, a thread whose `on` word names that lock is
on the lock's lists. -/
theorem on_member (hT : Concurrency.Turnstile2.Inv s2) {W : Nat → List Nat}
    (hL : Concurrency.Turnstile2.ListsOK s2 W)
    (hC2 : ∀ c, Concurrency.Turnstile2.CpuOK s2.g W (s2.cpu c)) (i : Fin (n + n))
    (hw : (48 ≤ (s2.cpu i).pc ∧ (s2.cpu i).pc ≤ 63) ∨ (71 ≤ (s2.cpu i).pc ∧ (s2.cpu i).pc ≤ 106))
    (τ : Nat) (hon : s2.g "on" τ = (s2.cpu i).l "l") (hne : (s2.cpu i).l "l" ≠ 0) :
    s2.g "lts" ((s2.cpu i).l "l") ≠ 0 ∧
      Concurrency.Turnstile2.member s2 W ((s2.cpu i).l "l") τ := by
  have hci : Concurrency.Turnstile2.inCrit (s2.cpu i) := by
    unfold Concurrency.Turnstile2.inCrit; omega
  have key := hL.onMem τ (by rw [hon]; exact hne) (fun c hu => ?_) (fun c he => ?_)
  · rw [hon] at key; exact ⟨key.1, key.2.1⟩
  · obtain ⟨ht, hp⟩ := hu
    have hcc : Concurrency.Turnstile2.inCrit (s2.cpu c) := by
      unfold Concurrency.Turnstile2.inCrit
      unfold Concurrency.Turnstile2.moving at hp; omega
    have hl : s2.g "on" τ = (s2.cpu c).l "l" := by
      rw [← ht]
      rcases hp with hp | hp | hp
      · exact (hC2 c).onPop (Or.inl hp)
      · exact (hC2 c).onPop (Or.inr hp)
      · unfold Concurrency.Turnstile2.moving at hp
        exact ((hC2 c).onT (by omega)).1
    have : c = i := hT.sameLock hC2 c i hcc hci (by rw [← hl, hon])
    subst this
    unfold Concurrency.Turnstile2.moving at hp; omega
  · obtain ⟨hs, hp⟩ := he
    have hcc : Concurrency.Turnstile2.inCrit (s2.cpu c) := by
      unfold Concurrency.Turnstile2.inCrit; omega
    have hl : s2.g "on" τ = (s2.cpu c).l "l" := by
      rw [← hs, (hC2 c).self (by omega)]
      exact (hC2 c).onSelf (by omega)
    have : c = i := hT.sameLock hC2 c i hcc hci (by rw [← hl, hon])
    subst this
    omega

/-- At the wake's test of the lock's turnstile (260): what it loaded
is the lock's, and if that is none, nobody is enrolled on the lock. -/
theorem at260 (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (k : Fin n) (hp : (s.cpu k).pc = 260) :
    (s.cpu k).l "tq" = s.g "lts" ((s.cpu k).l "l") ∧
    ((s.cpu k).l "tq" = 0 → ∀ τ, s.g "on" τ ≠ (s.cpu k).l "l") := by
  obtain ⟨hI, -, s2, hr, hR⟩ := vinv_reach hn h
  have hT := Concurrency.Turnstile2.inv_reach (agents_le hn) hr
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 50 := by rw [hC.apc, hp]; rfl
  have hl : (s2.cpu (aI k)).l "l" = (s.cpu k).l "l" := l_of hR k (by rw [hp]; decide)
  have htq : (s2.cpu (aI k)).l "ts" = (s.cpu k).l "tq" := by
    simpa [ρa] using hC.la "tq" (by rw [hp]; decide)
  have hld := (hC2 (aI k)).tsLoaded (Or.inr hp2)
  rw [hl, htq, hR.mem.lw "lts" (by decide)] at hld
  refine ⟨hld.symm, fun h0 τ hon => ?_⟩
  have hl0 : (s.cpu k).l "l" ≠ 0 := ((hI.cpu k).relL (by omega)).2
  have := (on_member hT hL hC2 (aI k) (Or.inl (by omega)) τ
    (by rw [hR.mem.lw "on" (by decide), hon, hl]) (by rw [hl]; exact hl0)).1
  rw [hl, hR.mem.lw "lts" (by decide), hld] at this
  exact this h0

/-- At the exchange that clears the popped thread's `on` word (279):
the thread is a real one, enrolled on the wake's lock. -/
theorem at279 (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (k : Fin n) (hp : (s.cpu k).pc = 279) :
    s.g "on" ((s.cpu k).l "t") = (s.cpu k).l "l" ∧ 1 ≤ (s.cpu k).l "t" ∧ (s.cpu k).l "t" ≤ n := by
  obtain ⟨hI, -, s2, hr, hR⟩ := vinv_reach hn h
  have hT := Concurrency.Turnstile2.inv_reach (agents_le hn) hr
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 70 := by rw [hC.apc, hp]; rfl
  have hl : (s2.cpu (aI k)).l "l" = (s.cpu k).l "l" := l_of hR k (by rw [hp]; decide)
  have ht : (s2.cpu (aI k)).l "t" = (s.cpu k).l "t" := by
    simpa [ρa] using hC.la "t" (by rw [hp]; decide)
  have hon := (hC2 (aI k)).onPop (Or.inr ⟨by omega, by omega⟩)
  rw [hl, ht, hR.mem.lw "on" (by decide)] at hon
  have hl0 : (s.cpu k).l "l" ≠ 0 := ((hI.cpu k).relL (by omega)).2
  have hpop : Concurrency.Turnstile2.popping (s2.cpu (aI k)) := by
    unfold Concurrency.Turnstile2.popping; omega
  have hle := popped_real hR hL (aI k) hpop
  simp only [Concurrency.Turnstile2.poppedT, hp2, ht] at hle
  refine ⟨hon, ?_, by simpa using hle⟩
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have hd := hL.dead.2.2
  rw [hR.mem.lw "on" (by decide)] at hd
  rw [h0, hd] at hon
  exact hl0 hon.symm

/-- At the wake's test of the count it read (282), the popped
thread's `on` word cleared: the count was 1 exactly when nobody is
enrolled on the lock now. -/
theorem at282 (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (k : Fin n) (hp : (s.cpu k).pc = 282) :
    ((s.cpu k).l "c" = 1 → ∀ τ, s.g "on" τ ≠ (s.cpu k).l "l") ∧
    ((s.cpu k).l "c" ≠ 1 → ∃ τ, 1 ≤ τ ∧ τ ≤ n ∧ s.g "on" τ = (s.cpu k).l "l") := by
  obtain ⟨hI, -, s2, hr, hR⟩ := vinv_reach hn h
  have hT := Concurrency.Turnstile2.inv_reach (agents_le hn) hr
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 73 := by rw [hC.apc, hp]; rfl
  have hl : (s2.cpu (aI k)).l "l" = (s.cpu k).l "l" := l_of hR k (by rw [hp]; decide)
  have hc : (s2.cpu (aI k)).l "c" = (s.cpu k).l "c" := by
    simpa [ρa] using hC.la "c" (by rw [hp]; decide)
  have hl0 : (s.cpu k).l "l" ≠ 0 := ((hI.cpu k).relL (by omega)).2
  have hci : Concurrency.Turnstile2.inCrit (s2.cpu (aI k)) := by
    unfold Concurrency.Turnstile2.inCrit; omega
  obtain ⟨hts, hts0⟩ := (hC2 (aI k)).tsActive (Or.inr (Or.inl (by omega)))
  have h72 := (hC2 (aI k)).c72 hp2
  rw [← hts, hc] at h72
  have hlts : s2.g "lts" ((s2.cpu (aI k)).l "l") ≠ 0 := by rw [hts]; exact hts0
  have hcnt := hL.cntOK _ hlts
    (fun c ⟨e, hq⟩ => by
      have : c = aI k := hT.sameLock hC2 c (aI k)
        (by unfold Concurrency.Turnstile2.inCrit; omega) hci e
      subst this; omega)
    (fun c ⟨e, hq⟩ => by
      have : c = aI k := hT.sameLock hC2 c (aI k)
        (by unfold Concurrency.Turnstile2.inCrit
            unfold Concurrency.Turnstile2.moving at hq; omega) hci e
      subst this
      unfold Concurrency.Turnstile2.moving at hq; omega)
  refine ⟨fun h1 τ hon => ?_, fun h1 => ?_⟩
  · obtain ⟨-, p, hpp, hm⟩ := on_member hT hL hC2 (aI k) (Or.inr (by omega)) τ
      (by rw [hR.mem.lw "on" (by decide), hon, hl]) (by rw [hl]; exact hl0)
    have := total_pos hpp hm
    omega
  · have hpos : 0 < Concurrency.Turnstile2.total W (s2.g "lts" ((s2.cpu (aI k)).l "l")) := by
      omega
    have hex : ∃ p, p < Concurrency.Turnstile2.NPRIO ∧
        W (s2.g "lts" ((s2.cpu (aI k)).l "l") * Concurrency.Turnstile2.NPRIO + p) ≠ [] := by
      refine Classical.byContradiction fun hno => ?_
      have := total_zero (W := W) (u := s2.g "lts" ((s2.cpu (aI k)).l "l")) (fun p hp' =>
        Classical.byContradiction fun hne => hno ⟨p, hp', hne⟩)
      omega
    obtain ⟨p, hpp, hne⟩ := hex
    obtain ⟨τ, hτ⟩ := List.exists_mem_of_ne_nil _ hne
    have hmem : Concurrency.Turnstile2.member s2 W ((s2.cpu (aI k)).l "l") τ := ⟨p, hpp, hτ⟩
    have hon := hL.memOn _ τ hlts hmem
    obtain ⟨c', e', -, hr', -⟩ := hL.mem _ τ hlts hmem
    have hreal := agent_real hR (i := c') (by
      unfold Concurrency.Turnstile2.appended Concurrency.Turnstile2.sleeping at hr'; omega)
    refine ⟨τ, by omega, by omega, ?_⟩
    rw [← hR.mem.lw "on" (by decide), hon, hl]

/-- A writer of a record's `inh` word holds the chain of the lock
the record is of; so the lock is not one another CPU is releasing. -/
theorem inh_other (hI : Inv s) (hF : FInv s) {k j : Fin n} (hjk : j ≠ k)
    (hw : (s.cpu k).pc = 47 ∨ (s.cpu k).pc = 118 ∨ (s.cpu k).pc = 134 ∨ (s.cpu k).pc = 147 ∨
      (s.cpu k).pc = 256 ∨ (s.cpu k).pc = 324)
    (hr : relP (s.cpu j).pc) : (s.cpu j).l "l" ≠ (s.cpu k).l "ts" := by
  intro e
  have hj : Holds (s.cpu j) ((s.cpu j).l "l") := relHolds hr
  have hk : Holds (s.cpu k) ((s.cpu k).l "ts") := by
    by_cases h1 : (s.cpu k).pc = 47
    · rw [(hF.cpu k).tsBlk (by omega)]; exact outHolds (Or.inr (by omega))
    by_cases h2 : (s.cpu k).pc = 256 ∨ (s.cpu k).pc = 324
    · rw [(hF.cpu k).tsRel (by omega)]; exact relHolds (by unfold relP; omega)
    · have hx := (hF.cpu k).tsX (by omega)
      rw [hx]
      by_cases hxl : (s.cpu k).l "x" = (s.cpu k).l "l"
      · rw [hxl]; exact outHolds (Or.inr (by omega))
      · exact hopHolds (Or.inr (Or.inr (by omega))) hxl
  rw [← e] at hk
  exact hjk (hI.chains.one j k _ hj hk)

/-! ## Building the relation after a step -/

theorem kw_cases {w : String} (h : rm.keepW w = true) :
    w = "owner" ∨ w = "waiters" ∨ w = "state" ∨ w = "current" ∨ w = "below" := by
  simpa [rm, keptW] using h

theorem kl_cases {x : String} (h : rm.keepL x = true) :
    x = "l" ∨ x = "top" ∨ x = "nb" ∨ x = "op" ∨ x = "me" ∨ x = "self" ∨ x = "old" ∨ x = "st" ∨
      x = "st2" ∨ x = "w" := by
  simpa [rm, keptL] using h

/-- The equation of projections after CPU `k` alone has changed, on
both sides. -/
theorem eq_upd {c a : Sys n} (he : rm.absS c = rm.projS a) (k : Fin n) {gc ga : Store}
    {ck ak : Cpu} (hg : ∀ w, rm.keepW w = true → ∀ i, gc w i = ga w i)
    (hpc : phi ck.pc = ak.pc) (hid : ck.id = ak.id)
    (hl : ∀ x, rm.keepL x = true → ck.l x = ak.l x) :
    rm.absS { g := gc, cpu := upd c.cpu k ck, ctx := c.ctx } =
      rm.projS { g := ga, cpu := upd a.cpu k ak, ctx := a.ctx } := by
  refine Sys.ext' ?_ ?_ ?_
  · funext w i
    show rm.store gc w i = rm.store ga w i
    simp only [RMap.store]
    by_cases hw : rm.keepW w = true
    · simp only [hw, ↓reduceIte]; exact hg w hw i
    · have hw' : rm.keepW w = false := by simpa using hw
      simp [hw']
  · funext j
    by_cases hj : j = k
    · subst hj
      simp only [RMap.absS, RMap.projS, upd_same]
      refine Cpu.ext' hpc hid ?_
      funext x
      simp only [RMap.abs, RMap.proj, RMap.locals]
      by_cases hx : rm.keepL x = true
      · simp only [hx, ↓reduceIte]; exact hl x hx
      · have hx' : rm.keepL x = false := by simpa using hx
        simp [hx']
    · simp only [RMap.absS, RMap.projS, upd_ne _ _ _ _ hj]; exact rel_cpu rm he j
  · funext t; exact rel_ctx rm he t

/-- The relation after CPU `k` alone has changed, on both sides. -/
theorem rel_mk {c a : Sys n} (hR : Rel c a) (k : Fin n) {gc ga : Store} {ck ak : Cpu}
    (heq : rm.absS { g := gc, cpu := upd c.cpu k ck, ctx := c.ctx } =
      rm.projS { g := ga, cpu := upd a.cpu k ak, ctx := a.ctx })
    (hon : ∀ τ, ga "onts" τ = gc "on" τ)
    (hnw : ∀ l, 1 ≤ l →
      ga "nwait" l = Concurrency.Adaptive.countEnr ga l Concurrency.Adaptive.NTHREADS)
    (htkH : ∀ b, ((ownP ck.pc ∧ ck.l "l" = b) ∨
        ∃ j, j ≠ k ∧ ownP (c.cpu j).pc ∧ (c.cpu j).l "l" = b) →
      ga "lk_next" b = ga "lk_owner" b + 1)
    (htkF : ∀ b, ¬ (ownP ck.pc ∧ ck.l "l" = b) →
      (∀ j, j ≠ k → ¬ (ownP (c.cpu j).pc ∧ (c.cpu j).l "l" = b)) →
      ga "lk_next" b = ga "lk_owner" b)
    (hk : XCpu gc ga ck ak) (ho : ∀ j, j ≠ k → XCpu gc ga (c.cpu j) (a.cpu j)) :
    Rel { g := gc, cpu := upd c.cpu k ck, ctx := c.ctx }
      { g := ga, cpu := upd a.cpu k ak, ctx := a.ctx } := by
  refine ⟨heq, hon, hnw, fun b ⟨j, hj⟩ => ?_, fun b hj => ?_, fun j => ?_⟩
  · by_cases e : j = k
    · subst e; simp only [upd_same] at hj; exact htkH b (Or.inl hj)
    · simp only [upd_ne _ _ _ _ e] at hj; exact htkH b (Or.inr ⟨j, e, hj⟩)
  · refine htkF b (fun hk' => hj k (by simpa only [upd_same] using hk')) (fun j e hj' => hj j ?_)
    simpa only [upd_ne _ _ _ _ e] using hj'
  · show XCpu gc ga (upd c.cpu k ck j) (upd a.cpu k ak j)
    by_cases e : j = k
    · subst e; simpa only [upd_same] using hk
    · simpa only [upd_ne _ _ _ _ e] using ho j e

/-- The chain locks' two clauses when nobody enters or leaves its
own lock's section and the two words are as they were. -/
theorem tk_same {c a : Sys n} (hR : Rel c a) (k : Fin n) {ga : Store} {ck : Cpu}
    (h1 : ga "lk_next" = a.g "lk_next") (h2 : ga "lk_owner" = a.g "lk_owner")
    (hown : ∀ b, (ownP ck.pc ∧ ck.l "l" = b) ↔ (ownP (c.cpu k).pc ∧ (c.cpu k).l "l" = b)) :
    (∀ b, ((ownP ck.pc ∧ ck.l "l" = b) ∨
        ∃ j, j ≠ k ∧ ownP (c.cpu j).pc ∧ (c.cpu j).l "l" = b) →
      ga "lk_next" b = ga "lk_owner" b + 1) ∧
    (∀ b, ¬ (ownP ck.pc ∧ ck.l "l" = b) →
      (∀ j, j ≠ k → ¬ (ownP (c.cpu j).pc ∧ (c.cpu j).l "l" = b)) →
      ga "lk_next" b = ga "lk_owner" b) := by
  refine ⟨fun b hb => ?_, fun b hb hj => ?_⟩
  · rw [h1, h2]
    rcases hb with hb | ⟨j, -, hj⟩
    · exact hR.tkH b ⟨k, (hown b).1 hb⟩
    · exact hR.tkH b ⟨j, hj⟩
  · rw [h1, h2]
    refine hR.tkF b (fun j hj' => ?_)
    by_cases e : j = k
    · subst e; exact hb ((hown b).2 hj')
    · exact hj j e hj'

/-- The abstract program's reach, a step of CPU `k` at a time, the
state written out. -/
theorem areach0 {a : Sys n} (ha : Reach aprog (init n) a) (k : Fin n) :
    Reach aprog (init n) { g := a.g, cpu := upd a.cpu k (a.cpu k), ctx := a.ctx } := by
  rw [upd_eq_self]; exact ha

theorem areach {a : Sys n} {k : Fin n} {g1 : Store} {c1 : Cpu}
    (h : Reach aprog (init n) { g := g1, cpu := upd a.cpu k c1, ctx := a.ctx }) (v : Nat)
    {p : Nat} {ins : Instr} (hp : c1.pc = p) (hi : aprog[p]? = some ins)
    (hpl : ins.plain = true) :
    Reach aprog (init n)
      (⟨(execInstr g1 c1 v ins).1, upd a.cpu k (execInstr g1 c1 v ins).2, a.ctx⟩ : Sys n) := by
  have h1 := Reach.next k v h
  rw [step_plain (ins := ins) (by simp only [upd_same]; rw [hp]; exact hi) hpl] at h1
  simpa only [upd_same, upd_twice] using h1

theorem countEnr_none {g : Store} {l : Nat} :
    ∀ t, (∀ τ, 1 ≤ τ → τ ≤ t → g "onts" τ ≠ l) → Concurrency.Adaptive.countEnr g l t = 0
  | 0, _ => rfl
  | t + 1, h => by
    have := countEnr_none t (fun τ h1 h2 => h τ h1 (by omega))
    simp [Concurrency.Adaptive.countEnr, this, h (t + 1) (by omega) (Nat.le_refl _)]

/-! ## The table -/

/-- The instruction brings its CPU into no clause's range, assigns
no local a clause in force reads, and neither enters nor leaves its
lock's own section. -/
def stayAll (p : Nat) (ins : Instr) : Bool :=
  (ins.nextPcs p).all fun q => xStay p q ins.def? && ownStay p q ins.def?

/-- No abstract step. -/
def sOK (p : Nat) (ins : Instr) : Bool :=
  stutterOK rm p ins && ins.keepsW "on" && ins.keepsW "inh" && stayAll p ins

/-- One abstract step of the same kind, quiet. -/
def mOK (p : Nat) (ins : Instr) : Bool :=
  matchOK rm aprogL.1 p ins && ins.plain && ins.keepsW "on" && ins.keepsW "inh" &&
  (match aprogL.1[phi p]? with
   | some insA => aQuiet insA
   | none => false) && stayAll p ins

/-- The steps by name. -/
def xPcs : List Nat :=
  [4, 22, 26, 33, 37, 38, 47, 118, 134, 147, 216, 218, 240, 244, 248, 256, 260, 261, 262, 279,
   282, 285, 286, 289, 298, 315, 324, 334, 335, 336, 337, 338, 339, 340, 343]

set_option maxRecDepth 100000 in
theorem tblX : allPcs progL.1 351 (fun p => xPcs.contains p)
    (fun p ins => sOK p ins || mOK p ins) = true := by
  decide +kernel

variable {c a : Sys n} {k : Fin n} {v : Nat}

/-- The stepping CPU's clauses after a step that passes the check,
against any abstract CPU that kept the four locals. -/
theorem xk_keep {ins : Instr} (hR : Rel c a) (hI : Inv c) (hI' : Inv (step prog c k v))
    (hi : prog[(c.cpu k).pc]? = some ins) (hpl : ins.plain = true)
    (hst : stayAll (c.cpu k).pc ins = true) (a' : Cpu)
    (ha : ∀ y, y ∈ aLoc → a'.l y = (a.cpu k).l y) :
    XCpu c.g a.g ((step prog c k v).cpu k) a' := by
  have hcpu : (step prog c k v).cpu k = (execInstr c.g (c.cpu k) v ins).2 := by
    rw [step_plain hi hpl]; exact upd_same _ _ _
  have hq := List.all_eq_true.1 hst _ (Wait.exec_pc_mem c.g (c.cpu k) v ins)
  simp only [Bool.and_eq_true] at hq
  refine (hR.cpu k).keep (d := ins.def?) ?_ ?_ ha (hI.cpu k).selfId ?_ ?_ ?_
  · intro y hy; rw [hcpu]; exact exec_frame _ _ _ _ y hy
  · rw [hcpu]; exact Wait.exec_id _ _ _ _
  · rintro (h1 | h1)
    · exact (hI'.cpu k).selfId h1
    · exact (hI'.cpu k).selfOff (Or.inl h1)
  · intro h345 e
    have := (hI.cpu k).relL (by omega)
    omega
  · rw [hcpu]; exact hq.1

theorem neutral_s {ins : Instr} (hR : Rel c a) (hI : Inv c) (hI' : Inv (step prog c k v))
    (hi : prog[(c.cpu k).pc]? = some ins) (hx : sOK (c.cpu k).pc ins = true) :
    Rel (step prog c k v) a := by
  simp only [sOK, Bool.and_eq_true] at hx
  obtain ⟨⟨⟨hs, hon⟩, hinh⟩, hst⟩ := hx
  have hpl : ins.plain = true := by
    simp only [stutterOK, Bool.and_eq_true] at hs; exact effectFree_plain hs.1
  have hg : (step prog c k v).g "inh" = c.g "inh" := by
    rw [step_plain hi hpl]; exact exec_keepsW hinh _ _ _
  refine rel_stut hR hi hs hon (fun q hq => ?_) (fun j _ => (hR.cpu j).congr hg rfl)
    ((xk_keep hR hI hI' hi hpl hst _ (fun _ _ => rfl)).congr hg rfl)
  have := List.all_eq_true.1 hst q hq
  simp only [Bool.and_eq_true] at this
  exact this.2

theorem neutral_m {ins : Instr} (hR : Rel c a) (hI : Inv c) (hI' : Inv (step prog c k v))
    (hi : prog[(c.cpu k).pc]? = some ins) (hx : mOK (c.cpu k).pc ins = true) :
    Rel (step prog c k v) (step aprog a k v) := by
  simp only [mOK, Bool.and_eq_true] at hx
  obtain ⟨⟨⟨⟨⟨hm, hpl⟩, hon⟩, hinh⟩, hq⟩, hst⟩ := hx
  have e : aprogL.1 = aprog := aprogL.2.symm
  rw [e] at hm hq
  obtain ⟨insA, hA, hk⟩ := matchOK_abs hm
  have hpa : (a.cpu k).pc = phi (c.cpu k).pc := rel_pc rm hR.eq k
  have hA' : aprog[(a.cpu k).pc]? = some insA := by rw [hpa]; exact hA
  have hq' : aQuiet insA = true := by
    have hA2 : aprog[phi (c.cpu k).pc]? = some insA := hA
    rw [hA2] at hq; exact hq
  have hg : (step prog c k v).g "inh" = c.g "inh" := by
    rw [step_plain hi hpl]; exact exec_keepsW hinh _ _ _
  refine rel_one hR hi hpl hA' hq' (match_rel rm hR.eq hi hm hA' hk) hon (fun q hq => ?_)
    (fun j _ => (hR.cpu j).congr hg rfl)
    (fun a' ha' => (xk_keep hR hI hI' hi hpl hst a' ha').congr hg rfl)
  have := List.all_eq_true.1 hst q hq
  simp only [Bool.and_eq_true] at this
  exact this.2

/-! ## The cases by name -/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

set_option hygiene false in
/-- The stepping CPU's clauses at its new pc, the abstract CPU as it
was or written out: out of force, or carried from the old pc's; what
is left is what the step brings into force. -/
macro "xk" : tactic => `(tactic| (
  (try simp only [upd_same])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (first
    | (intro hq; (try simp only [bP, tP] at hq); (try dsimp only at hq); omega)
    | (intro hq
       have hf := (hR.cpu k).selfC (Or.inl (by simpa [upd_apply] using hq))
       simpa [upd_apply] using hf)
    | (intro hq
       have hf := (hR.cpu k).xb (by (try simp only [bP, tP] at hq ⊢); (try dsimp only at hq); omega)
       simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hR.cpu k).xt (by (try simp only [bP, tP] at hq ⊢); (try dsimp only at hq); omega)
       simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hR.cpu k).m261 (by (try simp only [bP, tP] at hq ⊢); (try dsimp only at hq); omega)
       simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hR.cpu k).c262 (by (try simp only [bP, tP] at hq ⊢); (try dsimp only at hq); omega)
       simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hR.cpu k).m280 (by (try simp only [bP, tP] at hq ⊢); (try dsimp only at hq); omega)
       simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hR.cpu k).m283 (by (try simp only [bP, tP] at hq ⊢); (try dsimp only at hq); omega)
       simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hR.cpu k).c286 (by (try simp only [bP, tP] at hq ⊢); (try dsimp only at hq); omega)
       simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hR.cpu k).m287 (by (try simp only [bP, tP] at hq ⊢); (try dsimp only at hq); omega)
       simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hR.cpu k).m335 (by (try simp only [bP, tP] at hq ⊢); (try dsimp only at hq); omega)
       simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hR.cpu k).m336 (by (try simp only [bP, tP] at hq ⊢); (try dsimp only at hq); omega)
       simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hR.cpu k).m337 (by (try simp only [bP, tP] at hq ⊢); (try dsimp only at hq); omega)
       simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hR.cpu k).m338 (by (try simp only [bP, tP] at hq ⊢); (try dsimp only at hq); omega)
       simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hR.cpu k).c339 (by (try simp only [bP, tP] at hq ⊢); (try dsimp only at hq); omega)
       simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hR.cpu k).m340 (by (try simp only [bP, tP] at hq ⊢); (try dsimp only at hq); omega)
       simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hR.cpu k).xw (by (try simp only [bP, tP] at hq ⊢); (try dsimp only at hq); omega)
       simpa [upd_apply, Store.set_def] using hf))))

set_option hygiene false in
/-- The same against an abstract CPU `a'` of which only the four
locals are known (`ab`, `am`, `ac`, `at'`). -/
macro "xka" : tactic => `(tactic| (
  (try simp only [upd_same])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (first
    | (intro hq; (try simp only [bP, tP] at hq); (try dsimp only at hq); omega)
    | (intro hq
       have hf := (hR.cpu k).selfC (Or.inl (by simpa [upd_apply] using hq))
       simpa [upd_apply] using hf)
    | (intro hq
       have hf := (hR.cpu k).xb (by (try simp only [bP, tP] at hq ⊢); (try dsimp only at hq); omega)
       simpa [upd_apply, Store.set_def, ab, am, ac, at'] using hf)
    | (intro hq
       have hf := (hR.cpu k).xt (by (try simp only [bP, tP] at hq ⊢); (try dsimp only at hq); omega)
       simpa [upd_apply, Store.set_def, ab, am, ac, at'] using hf)
    | (intro hq
       have hf := (hR.cpu k).m261 (by (try simp only [bP, tP] at hq ⊢); (try dsimp only at hq); omega)
       simpa [upd_apply, Store.set_def, ab, am, ac, at'] using hf)
    | (intro hq
       have hf := (hR.cpu k).c262 (by (try simp only [bP, tP] at hq ⊢); (try dsimp only at hq); omega)
       simpa [upd_apply, Store.set_def, ab, am, ac, at'] using hf)
    | (intro hq
       have hf := (hR.cpu k).m280 (by (try simp only [bP, tP] at hq ⊢); (try dsimp only at hq); omega)
       simpa [upd_apply, Store.set_def, ab, am, ac, at'] using hf)
    | (intro hq
       have hf := (hR.cpu k).m283 (by (try simp only [bP, tP] at hq ⊢); (try dsimp only at hq); omega)
       simpa [upd_apply, Store.set_def, ab, am, ac, at'] using hf)
    | (intro hq
       have hf := (hR.cpu k).c286 (by (try simp only [bP, tP] at hq ⊢); (try dsimp only at hq); omega)
       simpa [upd_apply, Store.set_def, ab, am, ac, at'] using hf)
    | (intro hq
       have hf := (hR.cpu k).m287 (by (try simp only [bP, tP] at hq ⊢); (try dsimp only at hq); omega)
       simpa [upd_apply, Store.set_def, ab, am, ac, at'] using hf)
    | (intro hq
       have hf := (hR.cpu k).m335 (by (try simp only [bP, tP] at hq ⊢); (try dsimp only at hq); omega)
       simpa [upd_apply, Store.set_def, ab, am, ac, at'] using hf)
    | (intro hq
       have hf := (hR.cpu k).m336 (by (try simp only [bP, tP] at hq ⊢); (try dsimp only at hq); omega)
       simpa [upd_apply, Store.set_def, ab, am, ac, at'] using hf)
    | (intro hq
       have hf := (hR.cpu k).m337 (by (try simp only [bP, tP] at hq ⊢); (try dsimp only at hq); omega)
       simpa [upd_apply, Store.set_def, ab, am, ac, at'] using hf)
    | (intro hq
       have hf := (hR.cpu k).m338 (by (try simp only [bP, tP] at hq ⊢); (try dsimp only at hq); omega)
       simpa [upd_apply, Store.set_def, ab, am, ac, at'] using hf)
    | (intro hq
       have hf := (hR.cpu k).c339 (by (try simp only [bP, tP] at hq ⊢); (try dsimp only at hq); omega)
       simpa [upd_apply, Store.set_def, ab, am, ac, at'] using hf)
    | (intro hq
       have hf := (hR.cpu k).m340 (by (try simp only [bP, tP] at hq ⊢); (try dsimp only at hq); omega)
       simpa [upd_apply, Store.set_def, ab, am, ac, at'] using hf)
    | (intro hq
       have hf := (hR.cpu k).xw (by (try simp only [bP, tP] at hq ⊢); (try dsimp only at hq); omega)
       simpa [upd_apply, Store.set_def, ab, am, ac, at'] using hf))))

/-- What a case proves: the step is answered. -/
abbrev Ans (c a : Sys n) (k : Fin n) (v : Nat) : Prop :=
  ∃ a', Reach aprog (init n) a' ∧ Rel (step prog c k v) a'

theorem x_261 (hR : Rel c a) (hp : (c.cpu k).pc = 261) : Rel (step prog c k v) a := by
  have hi : prog[(c.cpu k).pc]? = some (.assign "more" (.lit 0)) := by rw [hp, prog_eq]; rfl
  refine rel_stut hR hi (by rw [hp]; decide) (by decide) (by rw [hp]; decide)
    (fun j _ => (hR.cpu j).congr ?_ rfl) ?_
  · step_simp hp prog_eq
  · step_simp hp prog_eq
    xk
    all_goals (intro _; simp [upd_apply])

theorem x_285 (hR : Rel c a) (hp : (c.cpu k).pc = 285) : Rel (step prog c k v) a := by
  have hi : prog[(c.cpu k).pc]? = some (.assign "more" (.lit 0)) := by rw [hp, prog_eq]; rfl
  refine rel_stut hR hi (by rw [hp]; decide) (by decide) (by rw [hp]; decide)
    (fun j _ => (hR.cpu j).congr ?_ rfl) ?_
  · step_simp hp prog_eq
  · step_simp hp prog_eq
    xk
    all_goals (intro _; simp [upd_apply])

theorem x_286 (hR : Rel c a) (hp : (c.cpu k).pc = 286) : Rel (step prog c k v) a := by
  have hi : prog[(c.cpu k).pc]? = some (.jmp 335) := by rw [hp, prog_eq]; rfl
  have h1 := (hR.cpu k).m283 (by omega)
  have h2 := (hR.cpu k).c286 hp
  refine rel_stut hR hi (by rw [hp]; decide) (by decide) (by rw [hp]; decide)
    (fun j _ => (hR.cpu j).congr ?_ rfl) ?_
  · step_simp hp prog_eq
  · step_simp hp prog_eq
    xk
    intro _
    rw [h1.2, h2]
    simpa using h1.1

theorem x_289 (hR : Rel c a) (hp : (c.cpu k).pc = 289) : Rel (step prog c k v) a := by
  have hi : prog[(c.cpu k).pc]? = some (.assign "wk" (.var "t")) := by rw [hp, prog_eq]; rfl
  have h1 := (hR.cpu k).xt (Or.inl (by omega))
  refine rel_stut hR hi (by rw [hp]; decide) (by decide) (by rw [hp]; decide)
    (fun j _ => (hR.cpu j).congr ?_ rfl) ?_
  · step_simp hp prog_eq
  · step_simp hp prog_eq
    xk
    all_goals (intro _; simpa [upd_apply] using h1)

theorem x_298 (hR : Rel c a) (hp : (c.cpu k).pc = 298) : Rel (step prog c k v) a := by
  have hi : prog[(c.cpu k).pc]? = some (.assign "t" (.var "wk")) := by rw [hp, prog_eq]; rfl
  have h1 := (hR.cpu k).xw (by omega)
  refine rel_stut hR hi (by rw [hp]; decide) (by decide) (by rw [hp]; decide)
    (fun j _ => (hR.cpu j).congr ?_ rfl) ?_
  · step_simp hp prog_eq
  · step_simp hp prog_eq
    xk
    all_goals (intro _; simpa [upd_apply] using h1)

theorem x_334 (hR : Rel c a) (hF : FInv c) (hp : (c.cpu k).pc = 334) :
    Rel (step prog c k v) a := by
  have hi : prog[(c.cpu k).pc]? = some (.jmp 335) := by rw [hp, prog_eq]; rfl
  have h1 := (hR.cpu k).m287 (by omega)
  have h2 := (hF.cpu k).more1 (by omega)
  refine rel_stut hR hi (by rw [hp]; decide) (by decide) (by rw [hp]; decide)
    (fun j _ => (hR.cpu j).congr ?_ rfl) ?_
  · step_simp hp prog_eq
  · step_simp hp prog_eq
    xk
    intro _
    rw [h2]
    constructor
    · intro h; omega
    · intro h; exact absurd h.1 (by simp)

theorem x_315 (hR : Rel c a) (hF : FInv c) (hp : (c.cpu k).pc = 315) :
    Rel (step prog c k v) a := by
  have hi : prog[(c.cpu k).pc]? =
      some (.br (.lt (.var "p") (.sym "NPRIO" 4)) 335) := by rw [hp, prog_eq]; rfl
  have h1 := (hR.cpu k).m287 (by omega)
  have h2 := (hF.cpu k).more1 (by omega)
  refine rel_stut hR hi (by rw [hp]; decide) (by decide) (by rw [hp]; decide)
    (fun j _ => (hR.cpu j).congr ?_ rfl) ?_
  · step_simp hp prog_eq
  · step_simp hp prog_eq
    split
    · xk
    · xk
      intro _
      rw [h2]
      constructor
      · intro h; omega
      · intro h; exact absurd h.1 (by simp)

theorem x_336 (hR : Rel c a) (hF : FInv c) (hp : (c.cpu k).pc = 336) :
    Rel (step prog c k v) a := by
  have hi : prog[(c.cpu k).pc]? = some (.load "i" (Ref.at "inh" (.var "ts"))) := by
    rw [hp, prog_eq]; rfl
  have h1 := (hR.cpu k).m336 hp
  have hts := (hF.cpu k).tsRel (by omega)
  refine rel_stut hR hi (by rw [hp]; decide) (by decide) (by rw [hp]; decide)
    (fun j _ => (hR.cpu j).congr ?_ rfl) ?_
  · step_simp hp prog_eq
  · step_simp hp prog_eq
    xk
    all_goals (intro _; simpa [upd_apply, hts] using h1)

theorem x_337 (hR : Rel c a) (hp : (c.cpu k).pc = 337) : Rel (step prog c k v) a := by
  have hi : prog[(c.cpu k).pc]? =
      some (.br (.ne (.var "i") (.sym "THREAD_NONE" 0)) 340) := by rw [hp, prog_eq]; rfl
  have h1 := (hR.cpu k).m337 hp
  refine rel_stut hR hi (by rw [hp]; decide) (by decide) (by rw [hp]; decide)
    (fun j _ => (hR.cpu j).congr ?_ rfl) ?_
  · step_simp hp prog_eq
  · step_simp hp prog_eq
    split <;> rename_i hc
    · have hi0 : (c.cpu k).l "i" ≠ 0 := by simpa using hc
      xk
      all_goals (intro _ hm; exact hi0 (h1.1 hm).2)
    · have hi0 : (c.cpu k).l "i" = 0 := by simpa using hc
      xk
      intro _
      exact ⟨fun hm => (h1.1 hm).1, fun hm => h1.2 ⟨hm, hi0⟩⟩

theorem x_338 (hR : Rel c a) (hp : (c.cpu k).pc = 338) : Rel (step prog c k v) a := by
  have hi : prog[(c.cpu k).pc]? = some (.assign "more" (.lit 1)) := by rw [hp, prog_eq]; rfl
  refine rel_stut hR hi (by rw [hp]; decide) (by decide) (by rw [hp]; decide)
    (fun j _ => (hR.cpu j).congr ?_ rfl) ?_
  · step_simp hp prog_eq
  · step_simp hp prog_eq
    xk
    all_goals (intro _; simp [upd_apply])

theorem x_339 (hR : Rel c a) (hp : (c.cpu k).pc = 339) : Rel (step prog c k v) a := by
  have hi : prog[(c.cpu k).pc]? = some (.jmp 340) := by rw [hp, prog_eq]; rfl
  have h1 := (hR.cpu k).m338 (by omega)
  have h2 := (hR.cpu k).c339 hp
  refine rel_stut hR hi (by rw [hp]; decide) (by decide) (by rw [hp]; decide)
    (fun j _ => (hR.cpu j).congr ?_ rfl) ?_
  · step_simp hp prog_eq
  · step_simp hp prog_eq
    xk
    intro _
    exact ⟨fun hm => absurd hm h1, fun hm => absurd hm h2⟩

theorem x_282 (hn : n ≤ MAX_CPUS) (hc : Reach prog (init n) c)
    (hR : Rel c a) (hp : (c.cpu k).pc = 282) : Rel (step prog c k v) a := by
  have hi : prog[(c.cpu k).pc]? = some (.br (.eq (.var "c") (.lit 1)) 287) := by
    rw [hp, prog_eq]; rfl
  have h1 := (hR.cpu k).m280 (by omega)
  obtain ⟨f1, f2⟩ := at282 hn hc k hp
  have hI := (vinv_reach hn hc).inv
  have hl1 : 1 ≤ (c.cpu k).l "l" := by
    have := ((hI.cpu k).relL (by omega)).2; omega
  have hnw := hR.nw _ hl1
  have h8 : n ≤ 8 := hn
  refine rel_stut hR hi (by rw [hp]; decide) (by decide) (by rw [hp]; decide)
    (fun j _ => (hR.cpu j).congr ?_ rfl) ?_
  · step_simp hp prog_eq
  · step_simp hp prog_eq
    split <;> rename_i hc1
    · have hc1' : (c.cpu k).l "c" = 1 := by simpa using hc1
      have hz : a.g "nwait" ((c.cpu k).l "l") = 0 := by
        rw [hnw]
        exact countEnr_none _ (fun τ _ _ => by rw [hR.on τ]; exact f1 hc1' τ)
      xk
      intro _; exact ⟨h1.1, by have := h1.2; omega⟩
    · have hc1' : (c.cpu k).l "c" ≠ 1 := by simpa using hc1
      obtain ⟨τ, t1, t2, t3⟩ := f2 hc1'
      have hpos := Concurrency.Adaptive.countEnr_pos (g := a.g) (l := (c.cpu k).l "l") (τ := τ)
        (by rw [hR.on τ]; exact t3) Concurrency.Adaptive.NTHREADS t1
        (by unfold Concurrency.Adaptive.NTHREADS; omega)
      xk
      all_goals (intro _; have := h1.2; omega)

theorem x_262 (hR : Rel c a) (hp : (c.cpu k).pc = 262) :
    Rel (step prog c k v) (step aprog a k v) := by
  have hi : prog[(c.cpu k).pc]? = some (.jmp 336) := by rw [hp, prog_eq]; rfl
  have hpa : (a.cpu k).pc = 74 := by rw [rel_pc rm hR.eq k, hp]; decide
  have hA : aprog[(a.cpu k).pc]? = some (.jmp 85) := by rw [hpa, aprog_eq]; rfl
  have h1 := (hR.cpu k).m261 (by omega)
  have h2 := (hR.cpu k).c262 hp
  refine rel_one hR hi rfl hA (by decide)
    (match_rel rm hR.eq hi (by rw [hp]; decide +kernel) hA rfl) (by decide)
    (by rw [hp]; decide) (fun j _ => (hR.cpu j).congr ?_ rfl) (fun a' ha' => ?_)
  · step_simp hp prog_eq
  · have ab := ha' "b" (by simp [aLoc])
    have am := ha' "more" (by simp [aLoc])
    have ac := ha' "cnt" (by simp [aLoc])
    have at' := ha' "t" (by simp [aLoc])
    step_simp hp prog_eq
    xka
    intro _; rw [am, h2]; simpa using h1

theorem x_340 (hR : Rel c a) (hp : (c.cpu k).pc = 340) :
    Rel (step prog c k v) (step aprog a k v) := by
  have hi : prog[(c.cpu k).pc]? = some (.br (.eq (.var "more") (.lit 0)) 343) := by
    rw [hp, prog_eq]; rfl
  have hpa : (a.cpu k).pc = 85 := by rw [rel_pc rm hR.eq k, hp]; decide
  have hA : aprog[(a.cpu k).pc]? = some (.br (.eq (.var "more") (.lit 0)) 88) := by
    rw [hpa, aprog_eq]; rfl
  have h1 := (hR.cpu k).m340 hp
  have hcd : (Cond.eq (.var "more") (.lit 0)).eval (c.cpu k) =
      (Cond.eq (.var "more") (.lit 0)).eval (a.cpu k) := by
    simp only [Cond.eval, Expr.eval]
    by_cases h : (c.cpu k).l "more" = 0
    · rw [h, h1.2 h]
    · have e : (a.cpu k).l "more" ≠ 0 := fun e => h (h1.1 e)
      rw [show ((c.cpu k).l "more" == 0) = false from by simpa using h,
        show ((a.cpu k).l "more" == 0) = false from by simpa using e]
  refine rel_one hR hi rfl hA (by decide)
    (br_rel rm hR.eq hi hA hcd (by rw [hp]; decide) (by decide)) (by decide)
    (by rw [hp]; decide) (fun j _ => (hR.cpu j).congr ?_ rfl) (fun a' ha' => ?_)
  · step_simp hp prog_eq
  · have ab := ha' "b" (by simp [aLoc])
    have am := ha' "more" (by simp [aLoc])
    have ac := ha' "cnt" (by simp [aLoc])
    have at' := ha' "t" (by simp [aLoc])
    step_simp hp prog_eq
    split <;> xka

theorem x_335 (hR : Rel c a) (ha : Reach aprog (init n) a) (hp : (c.cpu k).pc = 335) :
    Ans c a k v := by
  have hpa : (a.cpu k).pc = 83 := by rw [rel_pc rm hR.eq k, hp]; decide
  have ht := (hR.cpu k).xt (Or.inr (by omega))
  have h1 := (hR.cpu k).m335 hp
  have hid := rel_id rm hR.eq k
  have hst : a.g "state" ((c.cpu k).l "t") = c.g "state" ((c.cpu k).l "t") :=
    rel_word rm hR.eq (w := "state") (by decide) _
  have r1 := areach (areach0 ha k) 0 hpa
    (ins := .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3)) (by rw [aprog_eq]; rfl) rfl
  have r2 := areach r1 0 (p := 84) (by simp [execInstr, hpa])
    (ins := .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))))
    (by rw [aprog_eq]; rfl) rfl
  have o1 : ownP 336 ↔ ownP 335 := by simp only [ownP, outerP, relP]; omega
  obtain ⟨tH, tF⟩ := tk_same hR k (ga := a.g) (ck := (c.cpu k)) rfl rfl (fun b => Iff.rfl)
  by_cases h0 : c.g "state" ((c.cpu k).l "t") = 0 <;>
  · simp only [execInstr, Expr.eval, Cond.eval, Ref.eval, Ref.at, Ref.eval_at, Ref.at_name, hpa,
      ht, hst, h0, ↓reduceIte] at r2
    refine ⟨_, r2, ?_⟩
    step_simp hp prog_eq
    simp only [h0, ↓reduceIte]
    refine rel_mk hR k ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · refine eq_upd hR.eq k (fun w hw i => ?_) rfl hid.symm (fun x hx => ?_)
      · simp only [Store.set_def, rel_word rm hR.eq hw]
      · rcases kl_cases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [upd_apply, rel_local rm hR.eq k hx]
    · intro τ; simpa [Store.set_def] using hR.on τ
    · intro l hl
      refine Eq.trans ?_ ((hR.nw l hl).trans
        (Concurrency.Adaptive.countEnr_congr (fun τ => by simp [Store.set_def]) _).symm)
      simp [Store.set_def]
    · intro b hb
      simpa [Store.set_def] using tH b (by simpa [upd_apply, hp, o1] using hb)
    · intro b hb hj
      simpa [Store.set_def] using tF b (by simpa [upd_apply, hp, o1] using hb) hj
    · xk
      all_goals (intro _; simpa [upd_apply, Store.set_def] using h1)
    · intro j hj
      exact (hR.cpu j).frame (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])

set_option hygiene false in
/-- The kept words and locals after a step that wrote none of them
on either side. -/
macro "eqk" : tactic => `(tactic| (
  refine eq_upd hR.eq k (fun w hw i => ?_) rfl hid.symm (fun x hx => ?_)
  · rcases kw_cases hw with rfl | rfl | rfl | rfl | rfl <;>
      simp [Store.set_def, rel_word rm hR.eq hw]
  · rcases kl_cases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [upd_apply, rel_local rm hR.eq k hx]))

theorem x_38 (hn : n ≤ MAX_CPUS) (hc : Reach prog (init n) c)
    (hR : Rel c a) (ha : Reach aprog (init n) a) (hp : (c.cpu k).pc = 38) : Ans c a k v := by
  have hI := (vinv_reach hn hc).inv
  have hpa : (a.cpu k).pc = 37 := by rw [rel_pc rm hR.eq k, hp]; decide
  have hid := rel_id rm hR.eq k
  have hl : (a.cpu k).l "l" = (c.cpu k).l "l" := rel_local rm hR.eq k (by decide)
  have hself : (a.cpu k).l "self" = (c.cpu k).l "self" := rel_local rm hR.eq k (by decide)
  have hsid : (c.cpu k).l "self" = k.val + 1 := by
    rw [(hI.cpu k).selfId (by omega), hI.ids k]
  have hl1 := ((hI.cpu k).lRange (by omega)).1
  have h8 : n ≤ 8 := hn
  have hon0 : c.g "on" (k.val + 1) = 0 := by
    refine Classical.byContradiction fun hne => ?_
    have := (asleep_above hn hc k hne).1; omega
  have r1 := areach (areach0 ha k) 0 hpa
    (ins := .xchg "_" (Ref.at "onts" (.var "self")) (.var "l")) (by rw [aprog_eq]; rfl) rfl
  have r2 := areach r1 0 (p := 38) (by simp [execInstr, hpa])
    (ins := .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1)) (by rw [aprog_eq]; rfl) rfl
  simp only [execInstr, Expr.eval, Cond.eval, Ref.eval, Ref.at, Ref.eval_at, Ref.at_name, hpa,
    hl, hself, hsid, upd_apply, String.reduceEq, ↓reduceIte, Store.set_def, false_and] at r2
  refine ⟨_, r2, ?_⟩
  step_simp hp prog_eq
  simp only [hsid]
  have o1 : ownP 39 ↔ ownP 38 := by simp only [ownP, outerP, relP]; omega
  obtain ⟨tH, tF⟩ := tk_same hR k (ga := a.g) (ck := (c.cpu k)) rfl rfl (fun b => Iff.rfl)
  have hont : a.g "onts" (k.val + 1) = 0 := by rw [hR.on, hon0]
  refine rel_mk hR k ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · eqk
  · intro τ; simp only [Store.set_def]
    by_cases e : τ = k.val + 1 <;> simp [e, hR.on τ]
  · intro l hl'
    by_cases e : l = (c.cpu k).l "l"
    · subst e
      have := Concurrency.Adaptive.countEnr_push (g := a.g) (l := (c.cpu k).l "l")
        (τ := k.val + 1) (by rw [hont]; omega) Concurrency.Adaptive.NTHREADS (by omega)
        (by unfold Concurrency.Adaptive.NTHREADS; have := k.isLt; omega)
      rw [Concurrency.Adaptive.countEnr_congr (g := a.g.set "onts" (k.val + 1) ((c.cpu k).l "l"))
        (fun τ => by simp [Store.set_def]), this, ← hR.nw _ hl']
      simp [Store.set_def]
    · have := Concurrency.Adaptive.countEnr_skip (g := a.g) (l := l) (τ := k.val + 1)
        (v := (c.cpu k).l "l") (fun h => e h.symm) (by rw [hont]; omega)
        Concurrency.Adaptive.NTHREADS
      rw [Concurrency.Adaptive.countEnr_congr (g := a.g.set "onts" (k.val + 1) ((c.cpu k).l "l"))
        (fun τ => by simp [Store.set_def]), this, ← hR.nw _ hl']
      simp [Store.set_def, e]
  · intro b hb
    simpa [Store.set_def] using tH b (by simpa [upd_apply, hp, o1] using hb)
  · intro b hb hj
    simpa [Store.set_def] using tF b (by simpa [upd_apply, hp, o1] using hb) hj
  · xk
  · intro j hj
    refine (hR.cpu j).frame (fun _ => by simp [Store.set_def]) (fun hq => ?_)
    have hne : (c.cpu j).l "l" ≠ (c.cpu k).l "l" := fun e =>
      hj (hI.chains.one j k _ (relHolds (by unfold relP; omega))
        (by rw [e]; exact outHolds (Or.inr (by omega))))
    simp [Store.set_def, hne]

/-- The simp set that writes the abstract steps out. -/
macro "wr" " at " h:ident : tactic =>
  `(tactic| simp only [execInstr, Expr.eval, Cond.eval, Ref.eval, Ref.at, Ref.eval_at,
      Ref.at_name, upd_apply, String.reduceEq, ↓reduceIte, Store.set_def, false_and,
      and_false, and_self, bne_iff_ne, ne_eq, beq_iff_eq] at $h:ident)

theorem x_279 (hn : n ≤ MAX_CPUS) (hc : Reach prog (init n) c)
    (hR : Rel c a) (ha : Reach aprog (init n) a) (hp : (c.cpu k).pc = 279) : Ans c a k v := by
  have hI := (vinv_reach hn hc).inv
  have hpa : (a.cpu k).pc = 71 := by rw [rel_pc rm hR.eq k, hp]; decide
  have hid := rel_id rm hR.eq k
  have hl : (a.cpu k).l "l" = (c.cpu k).l "l" := rel_local rm hR.eq k (by decide)
  obtain ⟨f1, f2, f3⟩ := at279 hn hc k hp
  have hl1 : 1 ≤ (c.cpu k).l "l" := by
    have := ((hI.cpu k).relL (by omega)).2; omega
  have h8 : n ≤ 8 := hn
  have ht4 : (c.cpu k).l "t" ≤ Concurrency.Adaptive.NTHREADS := by
    unfold Concurrency.Adaptive.NTHREADS; omega
  have hont : a.g "onts" ((c.cpu k).l "t") = (c.cpu k).l "l" := by rw [hR.on, f1]
  have hnw := hR.nw _ hl1
  have hpos := Concurrency.Adaptive.countEnr_pos hont Concurrency.Adaptive.NTHREADS f2 ht4
  have hpop := Concurrency.Adaptive.countEnr_pop (g := a.g) (l := (c.cpu k).l "l")
    (τ := (c.cpu k).l "t") (v := 0) (by omega) hont Concurrency.Adaptive.NTHREADS f2 ht4
  have hcz : a.g "nwait" ((c.cpu k).l "l") ≠ 0 := by omega
  have ht5 : (c.cpu k).l "t" < 9 := by unfold Concurrency.Adaptive.NTHREADS at ht4; omega
  -- what the record will read
  obtain ⟨v1, hv2, hv⟩ : ∃ v1, v1 < 2 ∧ (v1 = 0 ↔ c.g "inh" ((c.cpu k).l "l") = 0) := by
    by_cases h : c.g "inh" ((c.cpu k).l "l") = 0
    · exact ⟨0, by omega, by simp [h]⟩
    · exact ⟨1, by omega, by simp [h]⟩
  have r1 := areach (areach0 ha k) v1 hpa
    (ins := .choose "more" (.lit 2)) (by rw [aprog_eq]; rfl) rfl
  have r2 := areach r1 0 (p := 72) (by simp [execInstr, hpa])
    (ins := .load "cnt" (Ref.at "nwait" (.var "l"))) (by rw [aprog_eq]; rfl) rfl
  have r3 := areach r2 0 (p := 73) (by simp [execInstr, hpa])
    (ins := .br (.eq (.var "cnt") (.lit 0)) 75) (by rw [aprog_eq]; rfl) rfl
  wr at r3
  simp only [hpa, hl, hcz, ↓reduceIte, Nat.reduceAdd, hv2] at r3
  have r4 := areach r3 ((c.cpu k).l "t") (p := 75) rfl
    (ins := .choose "t" (.lit 9)) (by rw [aprog_eq]; rfl) rfl
  have r5 := areach r4 0 (p := 76) rfl
    (ins := .load "m" (Ref.at "onts" (.var "t"))) (by rw [aprog_eq]; rfl) rfl
  have r6 := areach r5 0 (p := 77) rfl
    (ins := .br (.ne (.var "m") (.var "l")) 81) (by rw [aprog_eq]; rfl) rfl
  wr at r6
  simp only [ht5, hl, hont, ↓reduceIte, Nat.reduceAdd, not_true_eq_false] at r6
  have r7 := areach r6 0 (p := 81) rfl
    (ins := .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)))
    (by rw [aprog_eq]; rfl) rfl
  have r8 := areach r7 0 (p := 82) rfl
    (ins := .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0)) (by rw [aprog_eq]; rfl) rfl
  wr at r8
  simp only [hl, Nat.reduceAdd] at r8
  refine ⟨_, r8, ?_⟩
  step_simp hp prog_eq
  have o1 : ownP 280 ↔ ownP 279 := by simp only [ownP, outerP, relP]; omega
  obtain ⟨tH, tF⟩ := tk_same hR k (ga := a.g) (ck := (c.cpu k)) rfl rfl (fun b => Iff.rfl)
  refine rel_mk hR k ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · eqk
  · intro τ; simp only [Store.set_def]
    by_cases e : τ = (c.cpu k).l "t" <;> simp [e, hR.on τ]
  · intro l hl'
    by_cases e : l = (c.cpu k).l "l"
    · subst e
      rw [Concurrency.Adaptive.countEnr_congr
        (g := a.g.set "onts" ((c.cpu k).l "t") 0) (fun τ => by simp [Store.set_def])]
      simp [Store.set_def]; omega
    · have := Concurrency.Adaptive.countEnr_skip (g := a.g) (l := l) (τ := (c.cpu k).l "t")
        (v := 0) (by omega) (by rw [hont]; exact fun h => e h.symm)
        Concurrency.Adaptive.NTHREADS
      rw [Concurrency.Adaptive.countEnr_congr
        (g := a.g.set "onts" ((c.cpu k).l "t") 0) (fun τ => by simp [Store.set_def]),
        this, ← hR.nw _ hl']
      simp [Store.set_def, e]
  · intro b hb
    simpa [Store.set_def] using tH b (by simpa [upd_apply, hp, o1] using hb)
  · intro b hb hj
    simpa [Store.set_def] using tF b (by simpa [upd_apply, hp, o1] using hb) hj
  · xk
    all_goals first
      | (intro _; simp [upd_apply, Store.set_def, hv]; omega)
      | (intro _; simp [upd_apply])
  · intro j hj
    refine (hR.cpu j).frame (fun _ => by simp [Store.set_def]) (fun hq => ?_)
    have hne : (c.cpu j).l "l" ≠ (c.cpu k).l "l" := fun e =>
      hj (hI.chains.one j k _ (relHolds (by unfold relP; omega))
        (by rw [e]; exact relHolds (by unfold relP; omega)))
    simp [Store.set_def, hne]

/-- The relation after a step of one CPU of the listing that is no
abstract step, written out. -/
theorem rel_mk0 (hR : Rel c a) (k : Fin n) {gc : Store} {ck : Cpu}
    (hg : ∀ w, rm.keepW w = true → ∀ i, gc w i = a.g w i)
    (hpc : phi ck.pc = (a.cpu k).pc) (hid : ck.id = (a.cpu k).id)
    (hl : ∀ x, rm.keepL x = true → ck.l x = (a.cpu k).l x)
    (hon : ∀ τ, a.g "onts" τ = gc "on" τ)
    (htkH : ∀ b, ((ownP ck.pc ∧ ck.l "l" = b) ∨
        ∃ j, j ≠ k ∧ ownP (c.cpu j).pc ∧ (c.cpu j).l "l" = b) →
      a.g "lk_next" b = a.g "lk_owner" b + 1)
    (htkF : ∀ b, ¬ (ownP ck.pc ∧ ck.l "l" = b) →
      (∀ j, j ≠ k → ¬ (ownP (c.cpu j).pc ∧ (c.cpu j).l "l" = b)) →
      a.g "lk_next" b = a.g "lk_owner" b)
    (hk : XCpu gc a.g ck (a.cpu k)) (ho : ∀ j, j ≠ k → XCpu gc a.g (c.cpu j) (a.cpu j)) :
    Rel { g := gc, cpu := upd c.cpu k ck, ctx := c.ctx } a := by
  have := rel_mk hR k (ga := a.g) (ak := a.cpu k) (eq_upd hR.eq k hg hpc hid hl) hon hR.nw
    htkH htkF hk ho
  rwa [upd_eq_self] at this

theorem x_260 (hn : n ≤ MAX_CPUS) (hc : Reach prog (init n) c)
    (hR : Rel c a) (ha : Reach aprog (init n) a) (hp : (c.cpu k).pc = 260) : Ans c a k v := by
  have hI := (vinv_reach hn hc).inv
  have hi : prog[(c.cpu k).pc]? =
      some (.br (.eq (.var "tq") (.sym "TURNSTILE_NONE" 0)) 263) := by rw [hp, prog_eq]; rfl
  by_cases htq : (c.cpu k).l "tq" = 0
  · have hpa : (a.cpu k).pc = 71 := by rw [rel_pc rm hR.eq k, hp]; decide
    have hid := rel_id rm hR.eq k
    have hl : (a.cpu k).l "l" = (c.cpu k).l "l" := rel_local rm hR.eq k (by decide)
    obtain ⟨-, f2⟩ := at260 hn hc k hp
    have hl1 : 1 ≤ (c.cpu k).l "l" := by
      have := ((hI.cpu k).relL (by omega)).2; omega
    have hz : a.g "nwait" ((c.cpu k).l "l") = 0 := by
      rw [hR.nw _ hl1]
      exact countEnr_none _ (fun τ _ _ => by rw [hR.on τ]; exact f2 htq τ)
    obtain ⟨v1, hv2, hv⟩ : ∃ v1, v1 < 2 ∧ (v1 = 0 ↔ c.g "inh" ((c.cpu k).l "l") = 0) := by
      by_cases h : c.g "inh" ((c.cpu k).l "l") = 0
      · exact ⟨0, by omega, by simp [h]⟩
      · exact ⟨1, by omega, by simp [h]⟩
    have r1 := areach (areach0 ha k) v1 hpa
      (ins := .choose "more" (.lit 2)) (by rw [aprog_eq]; rfl) rfl
    have r2 := areach r1 0 (p := 72) (by simp [execInstr, hpa])
      (ins := .load "cnt" (Ref.at "nwait" (.var "l"))) (by rw [aprog_eq]; rfl) rfl
    have r3 := areach r2 0 (p := 73) (by simp [execInstr, hpa])
      (ins := .br (.eq (.var "cnt") (.lit 0)) 75) (by rw [aprog_eq]; rfl) rfl
    wr at r3
    simp only [hpa, hl, hz, ↓reduceIte, Nat.reduceAdd, hv2] at r3
    refine ⟨_, r3, ?_⟩
    step_simp hp prog_eq
    simp only [htq, beq_self_eq_true, ↓reduceIte]
    have o1 : ownP 261 ↔ ownP 260 := by simp only [ownP, outerP, relP]; omega
    obtain ⟨tH, tF⟩ := tk_same hR k (ga := a.g) (ck := (c.cpu k)) rfl rfl (fun b => Iff.rfl)
    refine rel_mk hR k ?_ hR.on hR.nw ?_ ?_ ?_ (fun j _ => hR.cpu j)
    · eqk
    · intro b hb
      exact tH b (by simpa [upd_apply, hp, o1] using hb)
    · intro b hb hj
      exact tF b (by simpa [upd_apply, hp, o1] using hb) hj
    · xk
      all_goals (intro _; simpa [upd_apply] using hv)
  · refine ⟨a, ha, ?_⟩
    have hpa : (a.cpu k).pc = 71 := by rw [rel_pc rm hR.eq k, hp]; decide
    have hid := rel_id rm hR.eq k
    step_simp hp prog_eq
    have hb : ((c.cpu k).l "tq" == 0) = false := by simpa using htq
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have o1 : ownP 263 ↔ ownP 260 := by simp only [ownP, outerP, relP]; omega
    obtain ⟨tH, tF⟩ := tk_same hR k (ga := a.g) (ck := (c.cpu k)) rfl rfl (fun b => Iff.rfl)
    refine rel_mk0 hR k (fun w hw i => (rel_word rm hR.eq hw i).symm) (by rw [hpa]; rfl)
      hid.symm (fun x hx => (rel_local rm hR.eq k hx).symm) hR.on ?_ ?_ ?_ (fun j _ => hR.cpu j)
    · intro b hb
      exact tH b (by simpa [upd_apply, hp, o1] using hb)
    · intro b hb hj
      exact tF b (by simpa [upd_apply, hp, o1] using hb) hj
    · xk

/-- The wait for the lock's own chain sees its ticket served (26 in
the acquire, 244 in the release): nobody is in a section of that
chain, and the abstract CPU draws its ticket, reads it served and
enters. -/
theorem x_enter (hI : Inv c) (hR : Rel c a) (ha : Reach aprog (init n) a) (pa T : Nat)
    (hp : ((c.cpu k).pc = 26 ∧ pa = 24 ∧ T = 30) ∨ ((c.cpu k).pc = 244 ∧ pa = 65 ∧ T = 248))
    (hA1 : aprog[pa]? = some (.fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1)))
    (hA2 : aprog[pa + 1]? = some (.load "sv" (Ref.at "lk_owner" (.var "b"))))
    (hA3 : aprog[pa + 1 + 1]? = some (.br (.ne (.var "sv") (.var "tk")) (phi T)))
    (hsv : (c.cpu k).l "sv" = (c.cpu k).l "tk") :
    ∃ a', Reach aprog (init n) a' ∧
      Rel { g := c.g, cpu := upd c.cpu k { (c.cpu k) with pc := T }, ctx := c.ctx } a' := by
  have hpc : (c.cpu k).pc = 26 ∨ (c.cpu k).pc = 244 := by omega
  have hpa : (a.cpu k).pc = pa := by
    rw [rel_pc rm hR.eq k]
    rcases hp with ⟨h, e, -⟩ | ⟨h, e, -⟩ <;> rw [h, e] <;> decide
  have hid := rel_id rm hR.eq k
  have hb := (hR.cpu k).xb (by simp only [bP]; omega)
  have hchB := (hI.cpu k).chB (by omega)
  have hw : wch (c.cpu k) = (c.cpu k).l "l" := by
    unfold wch
    split
    · rename_i h; simp only [hopP] at h; omega
    · exact hchB
  have h1 := hI.chains.sv k (by simp only [freshP]; omega)
  have h2 := hI.chains.tk k (by simp only [waitP]; omega)
  rw [hw] at h1 h2
  have hfree : ∀ j, ¬ (ownP (c.cpu j).pc ∧ (c.cpu j).l "l" = (c.cpu k).l "l") := by
    intro j ⟨ho, hl⟩
    have := hI.chains.tkNot j k _ (Or.inl ⟨ho, hl.symm⟩) (by simp only [waitP]; omega) hw
    omega
  have hF := hR.tkF _ hfree
  have r1 := areach (areach0 ha k) 0 hpa hA1 rfl
  have r2 := areach r1 0 (p := pa + 1) (by simp [execInstr, hpa]) hA2 rfl
  have r3 := areach r2 0 (p := pa + 1 + 1) (by simp [execInstr, hpa]) hA3 rfl
  wr at r3
  simp only [hb, hF, hpa, not_true_eq_false, ↓reduceIte] at r3
  refine ⟨_, r3, ?_⟩
  have hT : ownP T ∧ ¬ ownP (c.cpu k).pc := by
    simp only [ownP, outerP, relP]; omega
  refine rel_mk hR k ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · eqk
  · intro τ; simpa [Store.set_def] using hR.on τ
  · intro l hl
    refine Eq.trans ?_ ((hR.nw l hl).trans
      (Concurrency.Adaptive.countEnr_congr (fun τ => by simp [Store.set_def]) _).symm)
    simp [Store.set_def]
  · intro b hb'
    by_cases e : b = (c.cpu k).l "l"
    · subst e; simp [Store.set_def, hF]
    · rcases hb' with ⟨-, e'⟩ | ⟨j, -, hj⟩
      · exact absurd e'.symm e
      · simpa [Store.set_def, e] using hR.tkH b ⟨j, hj⟩
  · intro b hb' hj
    have e : b ≠ (c.cpu k).l "l" := fun e => hb' ⟨hT.1, e.symm⟩
    have := hR.tkF b (fun j hj' => by
      by_cases ejk : j = k
      · subst ejk; exact hT.2 hj'.1
      · exact hj j ejk hj')
    simpa [Store.set_def, e] using this
  · have hk := hR.cpu k
    rcases hp with ⟨h, -, rfl⟩ | ⟨h, -, rfl⟩
    · have hp := h
      xk
    · have hp := h
      xk
  · intro j _
    exact (hR.cpu j).frame (fun _ => rfl) (fun _ => by simp [Store.set_def])


/-- A wait for the lock's own chain that does not see its ticket
served: no abstract step. -/
theorem x_wait (hR : Rel c a) {ck : Cpu} (pa : Nat)
    (hpc : (a.cpu k).pc = pa) (hphi : phi ck.pc = pa) (hid : ck.id = (c.cpu k).id)
    (hl : ck.l = (c.cpu k).l) (ho : ¬ ownP ck.pc ∧ ¬ ownP (c.cpu k).pc)
    (hk : XCpu c.g a.g ck (a.cpu k)) :
    Rel { g := c.g, cpu := upd c.cpu k ck, ctx := c.ctx } a := by
  refine rel_mk0 hR k (fun w hw i => (rel_word rm hR.eq hw i).symm) (by rw [hpc, hphi])
    (by rw [hid]; exact (rel_id rm hR.eq k).symm)
    (fun x hx => by rw [hl]; exact (rel_local rm hR.eq k hx).symm) hR.on ?_ ?_ hk
    (fun j _ => hR.cpu j)
  · intro b hb
    rcases hb with hb | ⟨j, -, hj⟩
    · exact absurd hb.1 ho.1
    · exact hR.tkH b ⟨j, hj⟩
  · intro b _ hj
    refine hR.tkF b (fun j hj' => ?_)
    by_cases e : j = k
    · subst e; exact ho.2 hj'.1
    · exact hj j e hj'

theorem x_26 (hI : Inv c) (hR : Rel c a) (ha : Reach aprog (init n) a)
    (hp : (c.cpu k).pc = 26) : Ans c a k v := by
  by_cases hsv : (c.cpu k).l "sv" = (c.cpu k).l "tk"
  · obtain ⟨a', r, hrel⟩ := x_enter hI hR ha 24 30 (Or.inl ⟨hp, rfl, rfl⟩)
      (by rw [aprog_eq]; rfl) (by rw [aprog_eq]; rfl) (by rw [aprog_eq]; rfl) hsv
    refine ⟨a', r, ?_⟩
    step_simp hp prog_eq
    simpa [hsv] using hrel
  · refine ⟨a, ha, ?_⟩
    have hpa : (a.cpu k).pc = 24 := by rw [rel_pc rm hR.eq k, hp]; decide
    step_simp hp prog_eq
    have hb : ((c.cpu k).l "sv" != (c.cpu k).l "tk") = true := by simpa using hsv
    simp only [hb, ↓reduceIte]
    refine x_wait hR 24 hpa rfl rfl rfl
      (by simp only [ownP, outerP, relP]; omega) ?_
    xk

theorem x_244 (hI : Inv c) (hR : Rel c a) (ha : Reach aprog (init n) a)
    (hp : (c.cpu k).pc = 244) : Ans c a k v := by
  by_cases hsv : (c.cpu k).l "sv" = (c.cpu k).l "tk"
  · obtain ⟨a', r, hrel⟩ := x_enter hI hR ha 65 248 (Or.inr ⟨hp, rfl, rfl⟩)
      (by rw [aprog_eq]; rfl) (by rw [aprog_eq]; rfl) (by rw [aprog_eq]; rfl) hsv
    refine ⟨a', r, ?_⟩
    step_simp hp prog_eq
    simpa [hsv] using hrel
  · refine ⟨a, ha, ?_⟩
    have hpa : (a.cpu k).pc = 65 := by rw [rel_pc rm hR.eq k, hp]; decide
    step_simp hp prog_eq
    have hb : ((c.cpu k).l "sv" != (c.cpu k).l "tk") = true := by simpa using hsv
    simp only [hb, ↓reduceIte]
    refine x_wait hR 65 hpa rfl rfl rfl
      (by simp only [ownP, outerP, relP]; omega) ?_
    xk

/-- The lock's own chain served (33, 218, 343): the abstract serve. -/
theorem x_serve (hI : Inv c) (hR : Rel c a) (ha : Reach aprog (init n) a) (pa : Nat) {ck : Cpu}
    {gc : Store}
    (hp : ((c.cpu k).pc = 33 ∧ pa = 33) ∨ ((c.cpu k).pc = 218 ∧ pa = 41) ∨
      ((c.cpu k).pc = 343 ∧ pa = 88))
    (hA : aprog[pa]? = some (.fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1)))
    (hck : ck.pc = (c.cpu k).pc + 1 ∧ ck.id = (c.cpu k).id ∧
      ∀ x, x ≠ "_" → ck.l x = (c.cpu k).l x)
    (hgc : ∀ w, w ≠ "lk_owner" → gc w = c.g w)
    (hk : ∀ ak : Cpu, (∀ y, y ∈ aLoc → ak.l y = (a.cpu k).l y) → XCpu gc a.g ck ak) :
    ∃ a', Reach aprog (init n) a' ∧
      Rel { g := gc, cpu := upd c.cpu k ck, ctx := c.ctx } a' := by
  have hpc : (c.cpu k).pc = 33 ∨ (c.cpu k).pc = 218 ∨ (c.cpu k).pc = 343 := by omega
  have hpa : (a.cpu k).pc = pa := by
    rw [rel_pc rm hR.eq k]
    rcases hp with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [h, e] <;> decide
  have hid := rel_id rm hR.eq k
  have hb := (hR.cpu k).xb (by simp only [bP]; omega)
  have hown : ownP (c.cpu k).pc := by simp only [ownP, outerP, relP]; omega
  have hown' : ¬ ownP ck.pc := by rw [hck.1]; simp only [ownP, outerP, relP]; omega
  have hH := hR.tkH _ ⟨k, hown, rfl⟩
  have hone : ∀ j, j ≠ k → ¬ (ownP (c.cpu j).pc ∧ (c.cpu j).l "l" = (c.cpu k).l "l") := by
    intro j hj ⟨ho, hl⟩
    exact hj (hI.chains.one j k _ (Or.inl ⟨ho, hl.symm⟩) (Or.inl ⟨hown, rfl⟩))
  have r1 := areach (areach0 ha k) 0 hpa hA rfl
  wr at r1
  simp only [hb, hpa] at r1
  refine ⟨_, r1, ?_⟩
  refine rel_mk hR k ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine eq_upd hR.eq k (fun w hw i => ?_) ?_ (by rw [hck.2.1]; exact hid.symm)
      (fun x hx => ?_)
    · rcases kw_cases hw with rfl | rfl | rfl | rfl | rfl <;>
        simp [Store.set_def, rel_word rm hR.eq hw, hgc]
    · show phi ck.pc = pa + 1
      rw [hck.1]
      rcases hp with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [h, e] <;> rfl
    · rcases kl_cases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [upd_apply, rel_local rm hR.eq k hx, hck.2.2]
  · intro τ; simp [Store.set_def, hR.on τ, hgc]
  · intro l hl
    refine Eq.trans ?_ ((hR.nw l hl).trans
      (Concurrency.Adaptive.countEnr_congr (fun τ => by simp [Store.set_def]) _).symm)
    simp [Store.set_def]
  · intro b hb'
    rcases hb' with ⟨h, -⟩ | ⟨j, hj, hj'⟩
    · exact absurd h hown'
    · have e : b ≠ (c.cpu k).l "l" := fun e => hone j hj ⟨hj'.1, hj'.2.trans e⟩
      simpa [Store.set_def, e] using hR.tkH b ⟨j, hj'⟩
  · intro b _ hj
    by_cases e : b = (c.cpu k).l "l"
    · subst e; simp [Store.set_def, hH]
    · have := hR.tkF b (fun j hj' => by
        by_cases ejk : j = k
        · subst ejk; exact e hj'.2.symm
        · exact hj j ejk hj')
      simpa [Store.set_def, e] using this
  · exact (hk _ (fun y hy => upd_ne _ _ _ _ (by intro e; subst e; simp [aLoc] at hy))).frame
      (fun _ => rfl) (fun _ => by simp [Store.set_def])
  · intro j _
    exact (hR.cpu j).frame (fun _ => by rw [hgc _ (by decide)]) (fun _ => by simp [Store.set_def])

theorem x_33 (hI : Inv c) (hR : Rel c a) (ha : Reach aprog (init n) a)
    (hp : (c.cpu k).pc = 33) : Ans c a k v := by
  have hchB := (hI.cpu k).chB (Or.inl (by omega))
  have hx := x_serve (k := k) hI hR ha 33
    (ck := { pc := 34, id := (c.cpu k).id,
             l := upd (c.cpu k).l "_" (c.g "lk_owner" ((c.cpu k).l "b")) })
    (gc := c.g.set "lk_owner" ((c.cpu k).l "b") (c.g "lk_owner" ((c.cpu k).l "b") + 1))
    (Or.inl ⟨hp, rfl⟩) (by rw [aprog_eq]; rfl)
    ⟨by rw [hp], rfl, fun x hx => upd_ne _ _ _ _ hx⟩
    (fun w hw => by funext i; simp [Store.set_def, hw])
    (fun ak ha' => by
      have ab := ha' "b" (by simp [aLoc])
      have am := ha' "more" (by simp [aLoc])
      have ac := ha' "cnt" (by simp [aLoc])
      have at' := ha' "t" (by simp [aLoc])
      xka)
  obtain ⟨a', r, hrel⟩ := hx
  refine ⟨a', r, ?_⟩
  step_simp hp prog_eq
  exact hrel

theorem x_218 (hI : Inv c) (hR : Rel c a) (ha : Reach aprog (init n) a)
    (hp : (c.cpu k).pc = 218) : Ans c a k v := by
  have hx := x_serve (k := k) hI hR ha 41
    (ck := { pc := 219, id := (c.cpu k).id,
             l := upd (c.cpu k).l "_" (c.g "lk_owner" ((c.cpu k).l "ch")) })
    (gc := c.g.set "lk_owner" ((c.cpu k).l "ch") (c.g "lk_owner" ((c.cpu k).l "ch") + 1))
    (Or.inr (Or.inl ⟨hp, rfl⟩)) (by rw [aprog_eq]; rfl)
    ⟨by rw [hp], rfl, fun x hx => upd_ne _ _ _ _ hx⟩
    (fun w hw => by funext i; simp [Store.set_def, hw])
    (fun ak ha' => by
      have ab := ha' "b" (by simp [aLoc])
      have am := ha' "more" (by simp [aLoc])
      have ac := ha' "cnt" (by simp [aLoc])
      have at' := ha' "t" (by simp [aLoc])
      xka)
  obtain ⟨a', r, hrel⟩ := hx
  refine ⟨a', r, ?_⟩
  step_simp hp prog_eq
  exact hrel

theorem x_343 (hI : Inv c) (hR : Rel c a) (ha : Reach aprog (init n) a)
    (hp : (c.cpu k).pc = 343) : Ans c a k v := by
  have hx := x_serve (k := k) hI hR ha 88
    (ck := { pc := 344, id := (c.cpu k).id,
             l := upd (c.cpu k).l "_" (c.g "lk_owner" ((c.cpu k).l "b")) })
    (gc := c.g.set "lk_owner" ((c.cpu k).l "b") (c.g "lk_owner" ((c.cpu k).l "b") + 1))
    (Or.inr (Or.inr ⟨hp, rfl⟩)) (by rw [aprog_eq]; rfl)
    ⟨by rw [hp], rfl, fun x hx => upd_ne _ _ _ _ hx⟩
    (fun w hw => by funext i; simp [Store.set_def, hw])
    (fun ak ha' => by
      have ab := ha' "b" (by simp [aLoc])
      have am := ha' "more" (by simp [aLoc])
      have ac := ha' "cnt" (by simp [aLoc])
      have at' := ha' "t" (by simp [aLoc])
      xka)
  obtain ⟨a', r, hrel⟩ := hx
  refine ⟨a', r, ?_⟩
  step_simp hp prog_eq
  exact hrel

/-- The chain named (22 in the acquire, 240 in the release): the
abstract assignment of `b`. -/
theorem x_b (hR : Rel c a) (ha : Reach aprog (init n) a)
    (hp : (c.cpu k).pc = 22 ∨ (c.cpu k).pc = 240) : Ans c a k v := by
  have hid := rel_id rm hR.eq k
  have hl : (a.cpu k).l "l" = (c.cpu k).l "l" := rel_local rm hR.eq k (by decide)
  obtain ⟨tH, tF⟩ := tk_same hR k (ga := a.g) (ck := (c.cpu k)) rfl rfl (fun b => Iff.rfl)
  rcases hp with hp | hp
  · have hpa : (a.cpu k).pc = 22 := by rw [rel_pc rm hR.eq k, hp]; decide
    have r1 := areach (areach0 ha k) 0 hpa (ins := .assign "b" (.var "l"))
      (by rw [aprog_eq]; rfl) rfl
    wr at r1
    simp only [hpa, hl] at r1
    refine ⟨_, r1, ?_⟩
    step_simp hp prog_eq
    have o1 : ownP 23 ↔ ownP 22 := by simp only [ownP, outerP, relP]; omega
    refine rel_mk hR k ?_ hR.on hR.nw ?_ ?_ ?_ (fun j _ => hR.cpu j)
    · eqk
    · intro b hb; exact tH b (by simpa [upd_apply, hp, o1] using hb)
    · intro b hb hj; exact tF b (by simpa [upd_apply, hp, o1] using hb) hj
    · xk
      all_goals (intro _; simp [upd_apply])
  · have hpa : (a.cpu k).pc = 63 := by rw [rel_pc rm hR.eq k, hp]; decide
    have r1 := areach (areach0 ha k) 0 hpa (ins := .assign "b" (.var "l"))
      (by rw [aprog_eq]; rfl) rfl
    wr at r1
    simp only [hpa, hl] at r1
    refine ⟨_, r1, ?_⟩
    step_simp hp prog_eq
    have o1 : ownP 241 ↔ ownP 240 := by simp only [ownP, outerP, relP]; omega
    refine rel_mk hR k ?_ hR.on hR.nw ?_ ?_ ?_ (fun j _ => hR.cpu j)
    · eqk
    · intro b hb; exact tH b (by simpa [upd_apply, hp, o1] using hb)
    · intro b hb hj; exact tF b (by simpa [upd_apply, hp, o1] using hb) hj
    · xk
      all_goals (intro _; simp [upd_apply])

/-- The thread named again (37 in the block, 248 in the wake): the
local has the value it had, and there is no abstract step. -/
theorem x_self (hI : Inv c) (hR : Rel c a) (hp : (c.cpu k).pc = 37 ∨ (c.cpu k).pc = 248) :
    Rel (step prog c k v) a := by
  have hid := rel_id rm hR.eq k
  have hcur := (hI.cpu k).cur (by omega)
  obtain ⟨tH, tF⟩ := tk_same hR k (ga := a.g) (ck := (c.cpu k)) rfl rfl (fun b => Iff.rfl)
  have hself : (c.cpu k).l "self" = (c.cpu k).id + 1 := by
    rcases hp with hp | hp
    · exact (hI.cpu k).selfId (by omega)
    · have := (hI.cpu k).relL (by omega)
      exact (hR.cpu k).selfC (Or.inl (by omega))
  rcases hp with hp | hp
  · have hpa : (a.cpu k).pc = 37 := by rw [rel_pc rm hR.eq k, hp]; decide
    step_simp hp prog_eq
    have o1 : ownP 38 ↔ ownP 37 := by simp only [ownP, outerP, relP]; omega
    refine rel_mk0 hR k (fun w hw i => (rel_word rm hR.eq hw i).symm) (by rw [hpa]; rfl)
      hid.symm (fun x hx => ?_) hR.on ?_ ?_ ?_ (fun j _ => hR.cpu j)
    · show upd (c.cpu k).l "self" (c.g "current" (c.cpu k).id) x = (a.cpu k).l x
      rw [rel_local rm hR.eq k hx]
      by_cases e : x = "self"
      · subst e; simp [upd_apply, hcur, hself]
      · simp [upd_apply, e]
    · intro b hb; exact tH b (by simpa [upd_apply, hp, o1] using hb)
    · intro b hb hj; exact tF b (by simpa [upd_apply, hp, o1] using hb) hj
    · xk
      all_goals (intro _; simp [upd_apply, hcur])
  · have hpa : (a.cpu k).pc = 71 := by rw [rel_pc rm hR.eq k, hp]; decide
    step_simp hp prog_eq
    have o1 : ownP 249 ↔ ownP 248 := by simp only [ownP, outerP, relP]; omega
    refine rel_mk0 hR k (fun w hw i => (rel_word rm hR.eq hw i).symm) (by rw [hpa]; rfl)
      hid.symm (fun x hx => ?_) hR.on ?_ ?_ ?_ (fun j _ => hR.cpu j)
    · show upd (c.cpu k).l "self" (c.g "current" (c.cpu k).id) x = (a.cpu k).l x
      rw [rel_local rm hR.eq k hx]
      by_cases e : x = "self"
      · subst e; simp [upd_apply, hcur, hself]
      · simp [upd_apply, e]
    · intro b hb; exact tH b (by simpa [upd_apply, hp, o1] using hb)
    · intro b hb hj; exact tF b (by simpa [upd_apply, hp, o1] using hb) hj
    · xk
      all_goals (intro _; simp [upd_apply, hcur])


/-- A store by both programs to a word neither shares (4, the base;
216, the chain blocked under): one quiet abstract step. -/
theorem x_invis {ins insA : Instr} (hR : Rel c a) (hI : Inv c) (hI' : Inv (step prog c k v))
    (hi : prog[(c.cpu k).pc]? = some ins) (hA : aprog[(a.cpu k).pc]? = some insA)
    (hef : ins.effectFree rm = true) (hefA : insA.effectFree rm = true)
    (hq : aQuiet insA = true) (hnb : ∀ cd t, insA ≠ .br cd t) (hnj : ∀ t, insA ≠ .jmp t)
    (hsucc : ∀ q ∈ ins.succs (c.cpu k).pc, rm.φ q = rm.φ (c.cpu k).pc + 1)
    (hon : ins.keepsW "on" = true) (hinh : ins.keepsW "inh" = true)
    (hst : stayAll (c.cpu k).pc ins = true) :
    Rel (step prog c k v) (step aprog a k 0) := by
  have hpl := effectFree_plain hef
  have hg : (step prog c k v).g "inh" = c.g "inh" := by
    rw [step_plain hi hpl]; exact exec_keepsW hinh _ _ _
  refine rel_one hR hi hpl hA hq (invis_rel rm hR.eq hi hef hA hefA hnb hnj hsucc) hon
    (fun q hq' => ?_) (fun j _ => (hR.cpu j).congr hg rfl)
    (fun a' ha' => (xk_keep hR hI hI' hi hpl hst a' ha').congr hg rfl)
  have := List.all_eq_true.1 hst q hq'
  simp only [Bool.and_eq_true] at this
  exact this.2

theorem x_4 (hR : Rel c a) (hI : Inv c) (hI' : Inv (step prog c k v))
    (hp : (c.cpu k).pc = 4) : Rel (step prog c k v) (step aprog a k 0) := by
  have hpa : (a.cpu k).pc = 4 := by rw [rel_pc rm hR.eq k, hp]; decide
  refine x_invis hR hI hI'
    (ins := .xchg "_" (Ref.at "base" (.add .cpu (.lit 1))) (.var "p"))
    (insA := .xchg "_" (Ref.at "base" (.add .cpu (.lit 1))) (.var "p"))
    (by rw [hp, prog_eq]; rfl) (by rw [hpa, aprog_eq]; rfl) (by decide) (by decide) (by decide)
    (fun _ _ h => by cases h) (fun _ h => by cases h) (by rw [hp]; decide) (by decide)
    (by decide) (by rw [hp]; decide)

theorem x_216 (hR : Rel c a) (hI : Inv c) (hI' : Inv (step prog c k v))
    (hp : (c.cpu k).pc = 216) : Rel (step prog c k v) (step aprog a k 0) := by
  have hpa : (a.cpu k).pc = 39 := by rw [rel_pc rm hR.eq k, hp]; decide
  refine x_invis hR hI hI'
    (ins := .store (Ref.at "blk" .cpu) (.var "ch"))
    (insA := .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"))
    (by rw [hp, prog_eq]; rfl) (by rw [hpa, aprog_eq]; rfl) (by decide) (by decide) (by decide)
    (fun _ _ h => by cases h) (fun _ h => by cases h) (by rw [hp]; decide) (by decide)
    (by decide) (by rw [hp]; decide)

/-- A write of a record's `inh` word (47, 118, 134, 147, 256, 324):
no abstract step; the record is of a lock whose chain the writer
holds, so of no lock another CPU is releasing. -/
theorem x_inh {e : Expr} (hR : Rel c a) (hI : Inv c) (hF : FInv c)
    (hI' : Inv (step prog c k v))
    (hw : (c.cpu k).pc = 47 ∨ (c.cpu k).pc = 118 ∨ (c.cpu k).pc = 134 ∨ (c.cpu k).pc = 147 ∨
      (c.cpu k).pc = 256 ∨ (c.cpu k).pc = 324)
    (hi : prog[(c.cpu k).pc]? = some (.xchg "_" (Ref.at "inh" (.var "ts")) e))
    (hs : stutterOK rm (c.cpu k).pc (.xchg "_" (Ref.at "inh" (.var "ts")) e) = true)
    (hst : stayAll (c.cpu k).pc (.xchg "_" (Ref.at "inh" (.var "ts")) e) = true) :
    Rel (step prog c k v) a := by
  have hg : ∀ b, b ≠ (c.cpu k).l "ts" → (step prog c k v).g "inh" b = c.g "inh" b := by
    intro b hb
    rw [step_plain hi rfl]
    simp [execInstr, Store.set_def, Expr.eval, hb]
  have hpc : ((step prog c k v).cpu k).pc = (c.cpu k).pc + 1 := by
    rw [step_plain hi rfl]; simp [execInstr]
  refine rel_stut hR hi hs rfl (fun q hq' => ?_)
    (fun j hj => (hR.cpu j).frame (fun hq => hg _ (inh_other hI hF hj hw ?_)) (fun _ => rfl))
    ((xk_keep hR hI hI' hi rfl hst _ (fun _ _ => rfl)).frame (fun hq => ?_) (fun _ => rfl))
  · have := List.all_eq_true.1 hst q hq'
    simp only [Bool.and_eq_true] at this
    exact this.2
  · simp only [inhP] at hq; unfold relP; omega
  · rw [hpc] at hq; simp only [inhP] at hq; omega

/-! ## Every step, every reachable state -/

theorem rel_step (hn : n ≤ MAX_CPUS) (hc : Reach prog (init n) c)
    (ha : Reach aprog (init n) a) (hR : Rel c a) (k : Fin n) (v : Nat) : Ans c a k v := by
  by_cases hN' : 351 ≤ (c.cpu k).pc
  · refine ⟨a, ha, ?_⟩
    rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hR
  have hN : (c.cpu k).pc < 351 := by omega
  have hI := (vinv_reach hn hc).inv
  have hF := finv_reach hn hc
  have hI' := (vinv_reach hn (Reach.next k v hc)).inv
  cases hx : xPcs.contains (c.cpu k).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblX hN hx
    rw [← progL.2] at hi
    rcases Bool.or_eq_true _ _ ▸ ho with ho | ho
    · exact ⟨a, ha, neutral_s hR hI hI' hi ho⟩
    · exact ⟨_, Reach.next k v ha, neutral_m hR hI hI' hi ho⟩
  | true =>
    simp only [xPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · exact ⟨_, Reach.next k 0 ha, x_4 hR hI hI' hp⟩
    · exact x_b hR ha (Or.inl hp)
    · exact x_26 hI hR ha hp
    · exact x_33 hI hR ha hp
    · exact ⟨a, ha, x_self hI hR (Or.inl hp)⟩
    · exact x_38 hn hc hR ha hp
    · exact ⟨a, ha, x_inh hR hI hF hI' (by omega) (by rw [hp, prog_eq]; rfl)
        (by rw [hp]; decide) (by rw [hp]; decide)⟩
    · exact ⟨a, ha, x_inh hR hI hF hI' (by omega) (by rw [hp, prog_eq]; rfl)
        (by rw [hp]; decide) (by rw [hp]; decide)⟩
    · exact ⟨a, ha, x_inh hR hI hF hI' (by omega) (by rw [hp, prog_eq]; rfl)
        (by rw [hp]; decide) (by rw [hp]; decide)⟩
    · exact ⟨a, ha, x_inh hR hI hF hI' (by omega) (by rw [hp, prog_eq]; rfl)
        (by rw [hp]; decide) (by rw [hp]; decide)⟩
    · exact ⟨_, Reach.next k 0 ha, x_216 hR hI hI' hp⟩
    · exact x_218 hI hR ha hp
    · exact x_b hR ha (Or.inr hp)
    · exact x_244 hI hR ha hp
    · exact ⟨a, ha, x_self hI hR (Or.inr hp)⟩
    · exact ⟨a, ha, x_inh hR hI hF hI' (by omega) (by rw [hp, prog_eq]; rfl)
        (by rw [hp]; decide) (by rw [hp]; decide)⟩
    · exact x_260 hn hc hR ha hp
    · exact ⟨a, ha, x_261 hR hp⟩
    · exact ⟨_, Reach.next k v ha, x_262 hR hp⟩
    · exact x_279 hn hc hR ha hp
    · exact ⟨a, ha, x_282 hn hc hR hp⟩
    · exact ⟨a, ha, x_285 hR hp⟩
    · exact ⟨a, ha, x_286 hR hp⟩
    · exact ⟨a, ha, x_289 hR hp⟩
    · exact ⟨a, ha, x_298 hR hp⟩
    · exact ⟨a, ha, x_315 hR hF hp⟩
    · exact ⟨a, ha, x_inh hR hI hF hI' (by omega) (by rw [hp, prog_eq]; rfl)
        (by rw [hp]; decide) (by rw [hp]; decide)⟩
    · exact ⟨a, ha, x_334 hR hF hp⟩
    · exact x_335 hR ha hp
    · exact ⟨a, ha, x_336 hR hF hp⟩
    · exact ⟨a, ha, x_337 hR hp⟩
    · exact ⟨a, ha, x_338 hR hp⟩
    · exact ⟨a, ha, x_339 hR hp⟩
    · exact ⟨_, Reach.next k v ha, x_340 hR hp⟩
    · exact x_343 hI hR ha hp

theorem rel_init : Rel (init n) (init n) where
  eq := rfl
  on := fun _ => rfl
  nw := fun l hl => (Concurrency.Adaptive.countEnr_init l hl _).symm
  tkH := fun b ⟨j, hj, _⟩ => by simp [init, ownP, outerP, relP] at hj
  tkF := fun _ _ => rfl
  cpu := fun k => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hq <;>
      simp [init, bP, tP] at hq

/-- **The lending lock's listing is simulated by its own test over
adaptive.lean's abstract turnstile.** Every state the listing reaches
on at most MAX_CPUS CPUs is related (`Rel`) to a state that test
reaches with `Adaptive.tsBlock` and `Adaptive.tsWake` for the bodies
of `turnstile_block` and `turnstile_wakeone`. -/
theorem lendlock_abs (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) c) :
    ∃ a, Reach aprog (init n) a ∧ Rel c a := by
  induction h with
  | refl => exact ⟨init n, Reach.refl, rel_init⟩
  | next k v hr ih =>
    obtain ⟨a, ha, hR⟩ := ih
    exact rel_step hn hr ha hR k v

/-- info: 'Concurrency.LendLock.Abs.lendlock_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lendlock_abs

end Concurrency.LendLock.Abs
