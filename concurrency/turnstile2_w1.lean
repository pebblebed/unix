-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.turnstile2_lock

/-!
# concurrency/turnstile2_w1.lean

The step theorem of concurrency/turnstile2_inv.lean's invariant,
continued (PLAN.md, B2's T.2): the prologue, pcs 0 to 2. CPU `k`
exchanges `current[k]` for its thread `k + 1` (pc 0), the thread's
`state` for RUNNING (pc 1) and its `ts` for its own turnstile `k + 1`
(pc 2); at pc 3 the thread is live.

The thread is nobody's yet: no sleeper is it (a sleeper's CPU is
asleep or linked, `mem`), no waker or mover holds it (theirs is a
sleeping CPU's thread, `popSpin`, `movSpin`), no blocker in transit is
it (a blocker's `self` is its own thread), and it is not live, so its
`ts` and `on` are 0 (`ownDead`). So the three words written at its
index are read by no clause of another CPU, and the prologue's CPU
plays no role. What changes is liveness at pc 2: the thread joins the
live threads with its own turnstile, which keeps `ownInj` (every live
thread's turnstile was a live thread's, so not this one's) and
`ownLiveT`.

`ListsOK.congrT` is `ListsOK.congrS` (concurrency/turnstile2_fr.lean)
with `ts` and liveness let go: what `carry`, `ownInj`, `ownLiveT`,
`ltsLive`, `ownDead` and `dead` ask of them is asked of the step.
`ListsOK.prologue` is its instance for a step of a CPU before pc 3
that writes only its own thread's `state` and `ts`, as
`ListsOK.congr` is `congrS`'s; `Inv.prologue` adds `current` and the
CPUs' clauses, and the three steps are each one application of it.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000

namespace Concurrency.Turnstile2
open Model

variable {n : Nat} {s : Sys n}

/-! ## The frame with `ts` and liveness let go -/

/-- The words the lists' clauses read apart from `state` and `ts`. -/
structure GSameT (g g' : Store) : Prop where
  head  : ∀ i, g' "head" i = g "head" i
  tnext : ∀ i, g' "tnext" i = g "tnext" i
  tail  : ∀ i, g' "tail" i = g "tail" i
  tprev : ∀ i, g' "tprev" i = g "tprev" i
  tpri  : ∀ i, g' "tpri" i = g "tpri" i
  on    : ∀ i, g' "on" i = g "on" i
  lts   : ∀ i, g' "lts" i = g "lts" i
  cnt   : ∀ i, g' "cnt" i = g "cnt" i
  sobj  : ∀ i, g' "sobj" i = g "sobj" i

/-- `RolesEqL` less what it says of liveness, of the thread in transit
and of the swap: the clauses that read those are asked of the step. -/
structure RolesEqT (g : Store) (W : Nat → List Nat) (c c' : Cpu) : Prop where
  rTailStale : ∀ i, tailStale c i → tailStale c' i
  rPrevStale : ∀ b, prevStale c b → prevStale c' b
  rPriStale  : ∀ τ, priStale c τ → priStale c' τ
  rEnrolling : ∀ τ, enrolling c τ → enrolling c' τ
  rUnlinked  : ∀ τ, unlinked c τ → unlinked c' τ
  rCntLow    : ∀ l, cntLow c' l ↔ cntLow c l
  rCntHigh   : ∀ l, cntHigh c' l ↔ cntHigh c l
  rEmptyWin  : ∀ l, emptyWin c l → emptyWin c' l ∨ 0 < total W (g "lts" l)
  rSwapWin   : ∀ l, swapWin c' l ↔ swapWin c l
  rSobjWin   : ∀ u, sobjWin c u → sobjWin c' u
  rPopping   : popping c' ↔ popping c
  rMoving    : moving c' ↔ moving c
  rPoppedT   : popping c → poppedT c' = poppedT c
  movT      : moving c → c'.l "t" = c.l "t"
  movL      : moving c → c'.l "l" = c.l "l"
  lockL     : (appended c ∨ sleeping c) → c'.l "l" = c.l "l"

theorem RolesEqL.toT {g : Store} {W : Nat → List Nat} {c c' : Cpu} (h : RolesEqL g W c c') :
    RolesEqT g W c c' :=
  ⟨h.rTailStale, h.rPrevStale, h.rPriStale, h.rEnrolling, h.rUnlinked, h.rCntLow, h.rCntHigh,
   h.rEmptyWin, h.rSwapWin, h.rSobjWin, h.rPopping, h.rMoving, h.rPoppedT, h.movT, h.movL, h.lockL⟩

section congrT

variable {s s' : Sys n} {W : Nat → List Nat}

theorem member_congrT (hg : GSameT s.g s'.g) (l τ : Nat) : member s' W l τ ↔ member s W l τ := by
  unfold member; rw [hg.lts]

/-- `ListsOK.congrS` with the `ts` words and liveness let go: the
clauses that read them are asked of the step. -/
theorem ListsOK.congrT (h : ListsOK s W) (hg : GSameT s.g s'.g)
    (hr : ∀ c, RolesEqT s.g W (s.cpu c) (s'.cpu c))
    (hM : ∀ l τ (c : Fin n), s.g "lts" l ≠ 0 → member s W l τ → c.val + 1 = τ →
      ((s'.cpu c).pc = 40 ∨ sleeping (s'.cpu c)) →
      (((s.cpu c).pc = 40 ∨ sleeping (s.cpu c)) → s.g "state" τ = BLOCKED) →
      s'.g "state" τ = BLOCKED)
    (hSp : ∀ c : Fin n, sleeping (s'.cpu c) → s'.g "state" (c.val + 1) = BLOCKED →
      (sleeping (s.cpu c) ∧ s.g "state" (c.val + 1) = BLOCKED) ∨ ∃ i, c.val + 1 ∈ W i)
    (hMv : ∀ c : Fin n, moving (s.cpu c) → s.g "state" ((s.cpu c).l "t") = BLOCKED →
      s'.g "state" ((s.cpu c).l "t") = BLOCKED)
    (hAS : ∀ l τ (c : Fin n), s.g "lts" l ≠ 0 → member s W l τ → c.val + 1 = τ →
      (appended (s.cpu c) ∨ sleeping (s.cpu c)) →
      (((s.cpu c).pc = 40 ∨ sleeping (s.cpu c)) → s.g "state" τ = BLOCKED) →
      appended (s'.cpu c) ∨ sleeping (s'.cpu c))
    (hSlP : ∀ c c' : Fin n, popping (s.cpu c) → c'.val + 1 = poppedT (s.cpu c) →
      sleeping (s.cpu c') → sleeping (s'.cpu c'))
    (hSlM : ∀ c c' : Fin n, moving (s.cpu c) → c'.val + 1 = (s.cpu c).l "t" →
      sleeping (s.cpu c') → sleeping (s'.cpu c'))
    (hCar : ∀ l τ, s.g "lts" l ≠ 0 → (carrier s' W l τ ↔ carrier s W l τ))
    (hInj : ∀ τ τ', live s' τ → live s' τ' → τ ≠ τ' →
      (∀ c, ¬ ((s'.cpu c).pc = 88 ∧ (((s'.cpu c).l "w" = τ ∧ (s'.cpu c).l "t" = τ') ∨
        ((s'.cpu c).l "w" = τ' ∧ (s'.cpu c).l "t" = τ)))) →
      s'.g "ts" τ ≠ s'.g "ts" τ')
    (hLT : ∀ τ, live s' τ → live s' (s'.g "ts" τ))
    (hLL : ∀ τ, live s τ → live s' τ)
    (hOD : ∀ τ, ¬ live s' τ → ¬ live s τ ∧ s'.g "ts" τ = s.g "ts" τ)
    (hD0 : s'.g "ts" 0 = s.g "ts" 0) : ListsOK s' W where
  chain i := by
    rw [hg.head]
    exact (h.chain i).congr_on (fun a _ b => by simp only [Nxt, hg.tnext])
  nodup := h.nodup
  disj := h.disj
  tail i hst := by
    rw [hg.tail]; exact h.tail i (fun c hc => hst c ((hr c).rTailStale i hc))
  mirror i l1 b l2 e hst := by
    rw [hg.tprev]; exact h.mirror i l1 b l2 e (fun c hc => hst c ((hr c).rPrevStale b hc))
  memPri l p τ hp hl hm hst := by
    rw [hg.lts] at hl hm; rw [hg.tpri]
    exact h.memPri l p τ hp hl hm (fun c hc => hst c ((hr c).rPriStale τ hc))
  memOn l τ hl hm := by
    rw [hg.lts] at hl; rw [hg.on]; exact h.memOn l τ hl ((member_congrT hg l τ).1 hm)
  onMem τ hon hu he := by
    rw [hg.on] at hon
    obtain ⟨h1, h2, h3⟩ := h.onMem τ hon (fun c hc => hu c ((hr c).rUnlinked τ hc))
      (fun c hc => he c ((hr c).rEnrolling τ hc))
    simp only [hg.on, hg.lts, hg.tpri, member_congrT hg]
    exact ⟨h1, h2, fun hp => h3 (fun c hc => hp c ((hr c).rPriStale τ hc))⟩
  mem l τ hl hm := by
    rw [hg.lts] at hl
    obtain ⟨c, e, hll, ha, hb⟩ := h.mem l τ hl ((member_congrT hg l τ).1 hm)
    refine ⟨c, e, ?_, ?_, ?_⟩
    · rw [(hr c).lockL ha]; exact hll
    · exact hAS l τ c hl ((member_congrT hg l τ).1 hm) e ha hb
    · intro hh; exact hM l τ c hl ((member_congrT hg l τ).1 hm) e hh hb
  spinMem c hs hb := by
    rcases hSp c hs hb with ⟨hs', hb⟩ | hi
    case inr => exact Or.inl hi
    rcases h.spinMem c hs' hb with h1 | ⟨c', hp, e⟩ | ⟨c', hm, e⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨c', (hr c').rPopping.2 hp, by rw [(hr c').rPoppedT hp]; exact e⟩)
    · exact Or.inr (Or.inr ⟨c', (hr c').rMoving.2 hm, by rw [(hr c').movT hm]; exact e⟩)
  popSpin c hp := by
    have hp' := (hr c).rPopping.1 hp
    obtain ⟨c', e, hs⟩ := h.popSpin c hp'
    exact ⟨c', by rw [(hr c).rPoppedT hp']; exact e, hSlP c c' hp' e hs⟩
  popNot c hp i := by
    have hp' := (hr c).rPopping.1 hp
    rw [(hr c).rPoppedT hp']; exact h.popNot c hp' i
  popU c c' hp hp' e := by
    have h1 := (hr c).rPopping.1 hp
    have h2 := (hr c').rPopping.1 hp'
    rw [(hr c).rPoppedT h1, (hr c').rPoppedT h2] at e
    exact h.popU c c' h1 h2 e
  movNot c hm i := by
    have hm' := (hr c).rMoving.1 hm
    rw [(hr c).movT hm']; exact h.movNot c hm' i
  movSpin c hm := by
    have hm' := (hr c).rMoving.1 hm
    obtain ⟨hb, c', e, hs, hl⟩ := h.movSpin c hm'
    rw [(hr c).movT hm']
    exact ⟨hMv c hm' hb, c', e, hSlM c c' hm' e hs,
      ((hr c').lockL (Or.inr hs)).trans (hl.trans ((hr c).movL hm').symm)⟩
  cntOK l hl hlo hhi := by
    rw [hg.lts] at hl ⊢; rw [hg.cnt]
    exact h.cntOK l hl (fun c hc => hlo c (((hr c).rCntLow l).2 hc))
      (fun c hc => hhi c (((hr c).rCntHigh l).2 hc))
  cntLowOK c l hc := by
    rw [hg.lts, hg.cnt]; exact h.cntLowOK c l (((hr c).rCntLow l).1 hc)
  cntHighOK c l hc := by
    rw [hg.lts, hg.cnt]; exact h.cntHighOK c l (((hr c).rCntHigh l).1 hc)
  actNE l hl hw := by
    rw [hg.lts] at hl ⊢
    apply Classical.byContradiction
    intro hn
    exact hn (h.actNE l hl (fun c hc => by
      rcases (hr c).rEmptyWin l hc with h1 | h1
      · exact hw c h1
      · exact hn h1))
  carry l hl hw := by
    rw [hg.lts] at hl
    obtain ⟨τ, h1, h2⟩ := h.carry l hl (fun c hc => hw c (((hr c).rSwapWin l).2 hc))
    exact ⟨τ, (hCar l τ hl).2 h1, fun τ' h' => h2 τ' ((hCar l τ' hl).1 h')⟩
  carry0 c l hl hc τ hcar := by
    rw [hg.lts] at hl
    exact h.carry0 c l hl (((hr c).rSwapWin l).1 hc) τ ((hCar l τ hl).1 hcar)
  sobjOK l hl hw := by
    rw [hg.lts] at hl hw ⊢; rw [hg.sobj]
    exact h.sobjOK l hl (fun c hc => hw c ((hr c).rSobjWin _ hc))
  inactive u hu hw := by
    have := h.inactive u (fun l => by rw [← hg.lts]; exact hu l)
      (fun c hc => hw c ((hr c).rSobjWin u hc))
    simp only [hg.tail, hg.cnt, hg.sobj]; exact this
  ownInj := hInj
  ownLiveT := hLT
  ltsLive l hl := by
    rw [hg.lts] at hl ⊢; exact hLL _ (h.ltsLive l hl)
  ltsInj l l' hl e := by
    rw [hg.lts] at hl e; rw [hg.lts] at e; exact h.ltsInj l l' hl e
  dead := by simp only [hg.tnext, hD0, hg.on]; exact h.dead
  ownDead τ hl := by
    obtain ⟨h1, e⟩ := hOD τ hl
    rw [e, hg.on]; exact h.ownDead τ h1
  ltsDead l hl := by rw [hg.lts]; exact h.ltsDead l hl
  zero := h.zero

end congrT

/-! ## The prologue's CPU plays no role -/

/-- Before pc 4 a CPU plays none of the roles the clauses read. -/
theorem early_roles {c : Cpu} (hc : c.pc ≤ 3) :
    (∀ i, ¬ tailStale c i) ∧ (∀ b, ¬ prevStale c b) ∧ (∀ τ, ¬ priStale c τ) ∧
    (∀ τ, ¬ enrolling c τ) ∧ (∀ τ, ¬ unlinked c τ) ∧ (∀ l, ¬ cntLow c l) ∧
    (∀ l, ¬ cntHigh c l) ∧ (∀ l, ¬ emptyWin c l) ∧ (∀ l τ, ¬ transit c l τ) ∧
    (∀ l, ¬ swapWin c l) ∧ (∀ u, ¬ sobjWin c u) ∧ ¬ appended c ∧ ¬ sleeping c ∧
    ¬ popping c ∧ ¬ moving c := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try intro _) <;> (try intro _) <;> (try intro _) <;>
    simp only [tailStale, prevStale, priStale, enrolling, unlinked, cntLow, cntHigh, emptyWin,
      transit, swapWin, sobjWin, appended, sleeping, popping, moving] at * <;> omega

/-- Two CPUs before pc 4 play the same roles: none. -/
theorem RolesEqT.early {g : Store} {W : Nat → List Nat} {c c' : Cpu} (hc : c.pc ≤ 3)
    (hc' : c'.pc ≤ 3) : RolesEqT g W c c' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -, a10, a11, a12, a13, a14, a15⟩ := early_roles hc
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, -, b10, b11, b12, b13, b14, b15⟩ := early_roles hc'
  exact ⟨fun i h => absurd h (a1 i), fun b h => absurd h (a2 b), fun τ h => absurd h (a3 τ),
    fun τ h => absurd h (a4 τ), fun τ h => absurd h (a5 τ),
    fun l => iff_of_false (b6 l) (a6 l), fun l => iff_of_false (b7 l) (a7 l),
    fun l h => absurd h (a8 l), fun l => iff_of_false (b10 l) (a10 l), fun u h => absurd h (a11 u),
    iff_of_false b14 a14, iff_of_false b15 a15, fun h => absurd h a14, fun h => absurd h a15,
    fun h => absurd h a15, fun h => absurd h (not_or.2 ⟨a12, a13⟩)⟩

/-! ## The prologue's thread is nobody's -/

section fresh

variable {W : Nat → List Nat}

/-- No sleeper or linked blocker is a CPU before pc 4. -/
theorem early_not_as {k : Fin n} (hk : (s.cpu k).pc ≤ 3) (c : Fin n)
    (ha : appended (s.cpu c) ∨ sleeping (s.cpu c)) : c ≠ k := by
  rintro rfl; obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h1, h2, -, -⟩ := early_roles hk
  rcases ha with ha | ha
  · exact h1 ha
  · exact h2 ha

theorem early_not_sleep {k : Fin n} (hk : (s.cpu k).pc ≤ 3) (c : Fin n)
    (hs : sleeping (s.cpu c)) : c ≠ k := early_not_as hk c (Or.inr hs)

/-- No waker holds the thread of a CPU before pc 4. -/
theorem early_not_popped (hL : ListsOK s W) {k : Fin n} (hk : (s.cpu k).pc ≤ 3) (c : Fin n)
    (hp : popping (s.cpu c)) : poppedT (s.cpu c) ≠ k.val + 1 := by
  intro e
  obtain ⟨c', e', hs⟩ := hL.popSpin c hp
  exact early_not_sleep hk c' hs (Fin.ext (by omega))

/-- No mover holds it. -/
theorem early_not_moved (hL : ListsOK s W) {k : Fin n} (hk : (s.cpu k).pc ≤ 3) (c : Fin n)
    (hm : moving (s.cpu c)) : (s.cpu c).l "t" ≠ k.val + 1 := by
  intro e
  obtain ⟨-, c', e', hs, -⟩ := hL.movSpin c hm
  exact early_not_sleep hk c' hs (Fin.ext (by omega))

/-- It sleeps on no lock. -/
theorem early_not_member (hL : ListsOK s W) {k : Fin n} (hk : (s.cpu k).pc ≤ 3) (l : Nat)
    (hl : s.g "lts" l ≠ 0) : ¬ member s W l (k.val + 1) := by
  intro hm
  obtain ⟨c, e, -, ha, -⟩ := hL.mem l _ hl hm
  exact early_not_as hk c ha (Fin.ext (by omega))

/-- No CPU has it in transit. -/
theorem early_not_transit (hL : ListsOK s W) (hids : ∀ c, (s.cpu c).id = c.val)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) {k : Fin n} (hk : (s.cpu k).pc ≤ 3) (c : Fin n) (l : Nat) :
    ¬ transit (s.cpu c) l (k.val + 1) := by
  intro ht
  have hpop : ((s.cpu c).pc = 64 ∨ (66 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 87)) →
      popping (s.cpu c) := fun hh => by unfold popping; omega
  rcases ht with ⟨-, ⟨hpc, e⟩ | ⟨hpc, e⟩ | ⟨hm, e⟩⟩
  · have := (hC c).self (by omega)
    rw [hids c] at this
    by_cases hck : c = k
    · subst hck; omega
    · exact hck (Fin.ext (by omega))
  · exact early_not_popped hL hk c (hpop hpc) e
  · exact early_not_moved hL hk c hm e

/-- It is not live. -/
theorem early_not_live {k : Fin n} (hk : (s.cpu k).pc ≤ 2) : ¬ live s (k.val + 1) := by
  rintro ⟨c, e, h3⟩
  have : c = k := Fin.ext (by omega)
  subst this; omega

end fresh

/-! ## The prologue's frame -/

/-- The lists across a step of CPU `k` before pc 3 to a pc at most 3
that writes `state` and `ts` of its own thread only, `ts` to its own
turnstile if it becomes live and unchanged otherwise. -/
theorem ListsOK.prologue {W : Nat → List Nat} (hL : ListsOK s W)
    (hids : ∀ c, (s.cpu c).id = c.val) (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n)
    (c' : Cpu) (g' : Store) (ctx' : Nat → Ctxt) (hk : (s.cpu k).pc ≤ 2) (hk' : c'.pc ≤ 3)
    (hg : GSameT s.g g')
    (hst : ∀ τ, τ ≠ k.val + 1 → g' "state" τ = s.g "state" τ)
    (hts : ∀ τ, τ ≠ k.val + 1 → g' "ts" τ = s.g "ts" τ)
    (hts3 : 3 ≤ c'.pc → g' "ts" (k.val + 1) = k.val + 1)
    (hts0 : c'.pc < 3 → g' "ts" (k.val + 1) = s.g "ts" (k.val + 1)) :
    ListsOK ({ g := g', cpu := upd s.cpu k c', ctx := ctx' } : Sys n) W := by
  have hk3 : (s.cpu k).pc ≤ 3 := by omega
  have nv : ∀ c : Fin n, c ≠ k → c.val + 1 ≠ k.val + 1 := fun c hck e => hck (Fin.ext (by omega))
  have hne0 : (0 : Nat) ≠ k.val + 1 := by omega
  have ek' := early_roles hk'
  -- liveness grows by the prologue's thread alone
  have hLL : ∀ τ, live s τ →
      live ({ g := g', cpu := upd s.cpu k c', ctx := ctx' } : Sys n) τ := by
    rintro τ ⟨c, e, h3⟩
    have hck : c ≠ k := by rintro rfl; omega
    exact ⟨c, e, by simp only [upd_ne _ _ _ _ hck]; exact h3⟩
  have hLb : ∀ τ, τ ≠ k.val + 1 →
      live ({ g := g', cpu := upd s.cpu k c', ctx := ctx' } : Sys n) τ → live s τ := by
    rintro τ hτ ⟨c, e, h3⟩
    have hck : c ≠ k := by rintro rfl; exact hτ e.symm
    exact ⟨c, e, by simp only [upd_ne _ _ _ _ hck] at h3; exact h3⟩
  have hLk : live ({ g := g', cpu := upd s.cpu k c', ctx := ctx' } : Sys n) (k.val + 1) →
      3 ≤ c'.pc := by
    rintro ⟨c, e, h3⟩
    have : c = k := Fin.ext (by omega)
    subst this; simp only [upd_same] at h3; exact h3
  have hdead := early_not_live hk
  refine hL.congrT (s' := { g := g', cpu := upd s.cpu k c', ctx := ctx' }) hg (fun c => by
      by_cases hck : c = k
      · subst hck; simp only [upd_same]; exact RolesEqT.early hk3 hk'
      · simp only [upd_ne _ _ _ _ hck]; exact RolesEq.rfl.toL.toT)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hLL ?_ ?_
  · intro l τ c hl hm e hh hb
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hh
      rcases hh with hh | hh
      · omega
      · exact absurd hh ek'.2.2.2.2.2.2.2.2.2.2.2.2.1
    · simp only [upd_ne _ _ _ _ hck] at hh
      show g' "state" τ = BLOCKED
      rw [hst τ (by rw [← e]; exact nv c hck)]; exact hb hh
  · intro c hs hb
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hs; exact absurd hs ek'.2.2.2.2.2.2.2.2.2.2.2.2.1
    · simp only [upd_ne _ _ _ _ hck] at hs
      change g' "state" (c.val + 1) = BLOCKED at hb
      rw [hst _ (nv c hck)] at hb
      exact Or.inl ⟨hs, hb⟩
  · intro c hm hb
    show g' "state" _ = BLOCKED
    rw [hst _ (early_not_moved hL hk3 c hm)]; exact hb
  · intro l τ c hl hm e ha hb
    simp only [upd_ne _ _ _ _ (early_not_as hk3 c ha)]; exact ha
  · intro c c'' hp e hs
    simp only [upd_ne _ _ _ _ (early_not_sleep hk3 c'' hs)]; exact hs
  · intro c c'' hm e hs
    simp only [upd_ne _ _ _ _ (early_not_sleep hk3 c'' hs)]; exact hs
  · -- the carriers: the prologue's thread is none, before or after
    intro l τ hl
    have htr : ∀ c, transit (upd s.cpu k c' c) l τ ↔ transit (s.cpu c) l τ := fun c => by
      by_cases hck : c = k
      · subst hck; simp only [upd_same]
        exact iff_of_false (ek'.2.2.2.2.2.2.2.2.1 l τ)
          ((early_roles hk3).2.2.2.2.2.2.2.2.1 l τ)
      · simp only [upd_ne _ _ _ _ hck]
    unfold carrier
    simp only [member_congrT (s' := { g := g', cpu := upd s.cpu k c', ctx := ctx' }) hg, htr]
    show _ ∧ g' "ts" τ = g' "lts" l ↔ _
    rw [hg.lts]
    by_cases hτ : τ = k.val + 1
    · subst hτ
      have hno : ¬ (member s W l (k.val + 1) ∨ ∃ c, transit (s.cpu c) l (k.val + 1)) := by
        rintro (hm | ⟨c, ht⟩)
        · exact early_not_member hL hk3 l hl hm
        · exact early_not_transit hL hids hC hk3 c l ht
      exact iff_of_false (fun hh => hno hh.1) (fun hh => hno hh.1)
    · rw [hts τ hτ]
  · -- ownership stays one to one: the new owner's turnstile is its own
    intro τ τ' h1 h2 hne hw
    show g' "ts" τ ≠ g' "ts" τ'
    have key : ∀ σ, σ ≠ k.val + 1 →
        live ({ g := g', cpu := upd s.cpu k c', ctx := ctx' } : Sys n) σ →
        g' "ts" σ ≠ k.val + 1 := fun σ hσ hl e => by
      rw [hts σ hσ] at e
      have := hL.ownLiveT σ (hLb σ hσ hl)
      rw [e] at this; exact hdead this
    by_cases hτ : τ = k.val + 1
    · subst hτ
      have hτ' : τ' ≠ k.val + 1 := fun e => hne e.symm
      rw [hts3 (hLk h1)]; exact fun e => key τ' hτ' h2 e.symm
    · by_cases hτ' : τ' = k.val + 1
      · subst hτ'
        rw [hts3 (hLk h2)]; exact key τ hτ h1
      · rw [hts τ hτ, hts τ' hτ']
        refine hL.ownInj τ τ' (hLb τ hτ h1) (hLb τ' hτ' h2) hne (fun c hc => ?_)
        by_cases hck : c = k
        · subst hck; omega
        · exact hw c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
  · intro τ hl
    show live _ (g' "ts" τ)
    by_cases hτ : τ = k.val + 1
    · subst hτ; rw [hts3 (hLk hl)]; exact hl
    · rw [hts τ hτ]; exact hLL _ (hL.ownLiveT τ (hLb τ hτ hl))
  · intro τ hl
    refine ⟨fun hh => hl (hLL τ hh), ?_⟩
    show g' "ts" τ = s.g "ts" τ
    by_cases hτ : τ = k.val + 1
    · subst hτ
      exact hts0 (by
        apply Classical.byContradiction; intro h3
        exact hl ⟨k, rfl, by simp only [upd_same]; omega⟩)
    · exact hts τ hτ
  · exact hts 0 hne0

/-- `CpuOK.sameS` with `ts` and `current` let go where the CPU's
clauses do not read them. -/
theorem CpuOK.sameP {g g' : Store} {W : Nat → List Nat} {c : Cpu} (h : CpuOK g W c)
    (hg : GSameT g g') (hcur : g' "current" c.id = g "current" c.id)
    (hs1 : g' "state" (c.id + 1) = g "state" (c.id + 1))
    (hs2 : popping c → g' "state" (poppedT c) = g "state" (poppedT c))
    (ht1 : g' "ts" (c.id + 1) = g "ts" (c.id + 1))
    (ht2 : popping c → g' "ts" (poppedT c) = g "ts" (poppedT c))
    (ht3 : (86 ≤ c.pc ∧ c.pc ≤ 88) → g' "ts" (c.l "t") = g "ts" (c.l "t"))
    (ht4 : c.pc = 88 → ∀ τ, g' "ts" τ ≠ c.l "ts") :
    CpuOK g' W c := by
  have e : ∀ ts m, emptyBelow g' ts m ↔ emptyBelow g ts m := fun ts m => by
    simp only [emptyBelow, hg.head]
  have hbT : popping c → g' "state" (poppedT c) = BLOCKED := fun hh => by
    rw [hs2 hh]; exact h.blockedT hh
  have a1 : c.pc = 23 → g' "ts" (c.id + 1) = c.l "ts" ∧ g' "lts" (c.l "l") = 0 := fun hh => by
    rw [ht1, hg.lts]; exact h.tsOwn hh
  have a2 : c.pc = 79 → g' "ts" (c.l "t") = c.l "m" := fun hh => by
    have hp : popping c := by unfold popping; omega
    have e' : poppedT c = c.l "t" := by simp [poppedT, hh]
    have := ht2 hp; rw [e'] at this; rw [this]; exact h.mLoaded hh
  have a3 : (80 ≤ c.pc ∧ c.pc ≤ 87) → g' "ts" (poppedT c) = c.l "ts" := fun hh => by
    rw [ht2 (by unfold popping; omega)]; exact h.carries hh
  have a4 : c.pc = 87 → g' "ts" (c.l "t") = c.l "m" ∧ c.l "m" ≠ c.l "ts" := fun hh => by
    rw [ht3 (by omega)]; exact h.m86 hh
  have a5 : c.pc = 88 → g' "ts" (c.l "w") = c.l "m" ∧ g' "ts" (c.l "t") = c.l "m" := fun hh => by
    have hp : popping c := by unfold popping; omega
    have e' : poppedT c = c.l "w" := by simp [poppedT, hh]
    have := ht2 hp; rw [e'] at this
    rw [this, ht3 (by omega)]; exact h.p87 hh
  have a6 : (74 ≤ c.pc ∧ c.pc ≤ 77) → g' "ts" (c.l "t") = c.l "ts" := fun hh => by
    have hn : ¬ (81 ≤ c.pc ∧ c.pc ≤ 89) := by omega
    have e' : poppedT c = c.l "t" := by simp [poppedT, hn]
    have := ht2 (by unfold popping; omega); rw [e'] at this; rw [this]; exact h.lastKeeps hh
  cases h
  constructor <;>
    first
      | assumption
      | (simp only [hg.head, hg.tnext, hg.tail, hg.tprev, hg.tpri, hg.on, hg.lts, hg.cnt,
          hs1, hcur, e]; assumption)

/-- The invariant across a step of CPU `k` before pc 3 that writes
`current[k]` and its own thread's `state` and `ts` only (`ts` as
`ListsOK.prologue` asks) and lands where its own clauses hold. -/
theorem Inv.prologue (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (c' : Cpu) (g' : Store) (ctx' : Nat → Ctxt)
    (hk : (s.cpu k).pc ≤ 2) (hk' : c'.pc ≤ 3) (hid : c'.id = (s.cpu k).id)
    (hg : GSameT s.g g')
    (hcur : ∀ c : Fin n, c ≠ k → g' "current" c.val = s.g "current" c.val)
    (hst : ∀ τ, τ ≠ k.val + 1 → g' "state" τ = s.g "state" τ)
    (hts : ∀ τ, τ ≠ k.val + 1 → g' "ts" τ = s.g "ts" τ)
    (hts3 : 3 ≤ c'.pc → g' "ts" (k.val + 1) = k.val + 1)
    (hts0 : c'.pc < 3 → g' "ts" (k.val + 1) = s.g "ts" (k.val + 1))
    (hlo : ∀ b, g' "lk_owner" b = s.g "lk_owner" b) (hln : ∀ b, g' "lk_next" b = s.g "lk_next" b)
    (hc' : CpuOK g' W c') :
    Inv ({ g := g', cpu := upd s.cpu k c', ctx := ctx' } : Sys n) where
  ids c := by
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; rw [hid]; exact h.ids c
    · simp only [upd_ne _ _ _ _ hck]; exact h.ids c
  small := h.small
  lkLe b := by show g' "lk_owner" b ≤ g' "lk_next" b; rw [hlo, hln]; exact h.lkLe b
  lkCpu c := by
    show LockCpu (g' "lk_owner" _) (g' "lk_next" _) _
    rw [hlo, hln]
    by_cases hck : c = k
    · subst hck; simp only [upd_same]
      unfold LockCpu holding freshSv inCrit
      refine ⟨fun hh => ?_, fun hh => ?_, fun hh => ?_⟩ <;> omega
    · simp only [upd_ne _ _ _ _ hck]; exact h.lkCpu c
  lkTk c c'' hne hc hc'' hb := by
    have hnh : ¬ holding c' := by unfold holding; omega
    by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact absurd (hck.trans hck'.symm) hne
    · subst hck; simp only [upd_same] at hc; exact absurd hc hnh
    · subst hck'; simp only [upd_same] at hc''; exact absurd hc'' hnh
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hc hc'' hb ⊢
      exact h.lkTk c c'' hne hc hc'' hb
  lists := ⟨W, hL.prologue h.ids hC k c' g' ctx' hk hk' hg hst hts hts3 hts0, fun c => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hc'
    · simp only [upd_ne _ _ _ _ hck]
      have hk3 : (s.cpu k).pc ≤ 3 := by omega
      have nv : c.val + 1 ≠ k.val + 1 := fun e => hck (Fin.ext (by omega))
      refine (hC c).sameP hg ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [h.ids c]; exact hcur c hck
      · rw [h.ids c]; exact hst _ nv
      · intro hp; exact hst _ (early_not_popped hL hk3 c hp)
      · rw [h.ids c]; exact hts _ nv
      · intro hp; exact hts _ (early_not_popped hL hk3 c hp)
      · intro hh
        obtain ⟨-, j, hj, hm⟩ := (hC c).partner hh
        obtain ⟨hlts, hts0'⟩ := (hC c).tsActive (by omega)
        have hmem : member s W ((s.cpu c).l "l") ((s.cpu c).l "t") :=
          ⟨j, hj, by rw [hlts]; exact hm⟩
        obtain ⟨c'', e, -, ha, -⟩ := hL.mem _ _ (by rw [hlts]; exact hts0') hmem
        have := early_not_as hk3 c'' ha
        exact hts _ (fun e' => this (Fin.ext (by omega)))
      · -- The lock's turnstile is a live thread's, and `k`'s thread is
        -- not live yet: the prologue's store is of another turnstile.
        intro hh τ
        obtain ⟨hlts, hts0'⟩ := (hC c).tsActive (by omega)
        by_cases hτ : τ = k.val + 1
        · subst hτ
          by_cases h3 : 3 ≤ c'.pc
          · rw [hts3 h3]
            intro e
            obtain ⟨c'', e'', h3''⟩ := hL.ltsLive _ (by rw [hlts]; exact hts0')
            have hck'' : c'' = k := Fin.ext (by rw [hlts] at e''; omega)
            subst hck''; omega
          · rw [hts0 (by omega)]; exact (hC c).swapFree hh _
        · rw [hts τ hτ]; exact (hC c).swapFree hh τ⟩

/-! ## The three steps -/

set_option hygiene false in
/-- The prologue's CPU's own clauses after its step. -/
macro "p_own " hp:ident : tactic =>
  `(tactic| (have hq := hC k
             cases hq
             constructor <;> (try intro hh) <;>
               simp only [$hp:ident, upd_apply, Store.set_def, sleeping, popping, poppedT, iP, iQ,
                 chain, NLOCKS, NCHAIN, NPRIO, BLOCKED, WAKING, RUNNING, emptyBelow] at * <;>
               simp_all <;> omega))

set_option maxHeartbeats 1000000 in
/-- The exchange on `current[k]`: the CPU names its thread. -/
theorem step_0 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 0) :
    Inv (step prog s k v) := by
  have hid := h.ids k
  have nv : ∀ c : Fin n, c ≠ k → ¬ c.val = k.val := fun c hck e => hck (Fin.ext e)
  step_simp hp prog_eq
  refine Inv.prologue h hL hC k _ _ _ (by omega) (by simp) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · constructor <;> intro _ <;> simp [Store.set_def]
  · intro c hck; simp [Store.set_def, hid, nv c hck]
  · intro _ _; simp [Store.set_def]
  · intro _ _; simp [Store.set_def]
  · intro hh; simp at hh
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · p_own hp

set_option maxHeartbeats 1000000 in
/-- The exchange on its thread's `state`: RUNNING. -/
theorem step_1 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 1) :
    Inv (step prog s k v) := by
  have hid := h.ids k
  step_simp hp prog_eq
  refine Inv.prologue h hL hC k _ _ _ (by omega) (by simp) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · constructor <;> intro _ <;> simp [Store.set_def]
  · intro _ _; simp [Store.set_def]
  · intro τ hτ; simp [Store.set_def, hid]; omega
  · intro _ _; simp [Store.set_def]
  · intro hh; simp at hh
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · p_own hp

set_option maxHeartbeats 1000000 in
/-- The exchange on its thread's `ts`: its own turnstile. The thread
is live from here. -/
theorem step_2 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 2) :
    Inv (step prog s k v) := by
  have hid := h.ids k
  step_simp hp prog_eq
  refine Inv.prologue h hL hC k _ _ _ (by omega) (by simp) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · constructor <;> intro _ <;> simp [Store.set_def]
  · intro _ _; simp [Store.set_def]
  · intro _ _; simp [Store.set_def]
  · intro τ hτ; simp [Store.set_def, hid]; omega
  · intro _; simp [Store.set_def, hid]
  · intro hh; simp at hh
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · p_own hp

/-! No `sorry` beneath the steps. -/

/-- info: 'Concurrency.Turnstile2.step_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_0

/-- info: 'Concurrency.Turnstile2.step_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_1

/-- info: 'Concurrency.Turnstile2.step_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_2

end Concurrency.Turnstile2
