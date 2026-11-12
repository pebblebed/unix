-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.turnstile2_lem

/-!
# concurrency/turnstile2_fr.lean

The frame of concurrency/turnstile2_inv.lean's `ListsOK`: it reads
eleven words and, of each CPU, the roles it plays. Two states that
agree on the words and in which every CPU plays the same roles
satisfy it together (`ListsOK.congr`); so a step of one CPU that
writes none of the words and changes none of its roles keeps it
(`ListsOK.local`). The steps that write a word or cross a window's
edge are argued one by one, in the step theorem (owed).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.Turnstile2
open Model

variable {n : Nat}

/-- The words `ListsOK` reads agree. -/
structure GSame (g g' : Store) : Prop where
  head  : ∀ i, g' "head" i = g "head" i
  tnext : ∀ i, g' "tnext" i = g "tnext" i
  tail  : ∀ i, g' "tail" i = g "tail" i
  tprev : ∀ i, g' "tprev" i = g "tprev" i
  tpri  : ∀ i, g' "tpri" i = g "tpri" i
  on    : ∀ i, g' "on" i = g "on" i
  lts   : ∀ i, g' "lts" i = g "lts" i
  cnt   : ∀ i, g' "cnt" i = g "cnt" i
  sobj  : ∀ i, g' "sobj" i = g "sobj" i
  ts    : ∀ i, g' "ts" i = g "ts" i
  state : ∀ i, g' "state" i = g "state" i

/-- The words the lists' clauses read apart from `state`: a step that
writes a thread's state keeps these. -/
structure GSameL (g g' : Store) : Prop where
  head  : ∀ i, g' "head" i = g "head" i
  tnext : ∀ i, g' "tnext" i = g "tnext" i
  tail  : ∀ i, g' "tail" i = g "tail" i
  tprev : ∀ i, g' "tprev" i = g "tprev" i
  tpri  : ∀ i, g' "tpri" i = g "tpri" i
  on    : ∀ i, g' "on" i = g "on" i
  lts   : ∀ i, g' "lts" i = g "lts" i
  cnt   : ∀ i, g' "cnt" i = g "cnt" i
  sobj  : ∀ i, g' "sobj" i = g "sobj" i
  ts    : ∀ i, g' "ts" i = g "ts" i

theorem GSame.toL {g g' : Store} (h : GSame g g') : GSameL g g' :=
  ⟨h.head, h.tnext, h.tail, h.tprev, h.tpri, h.on, h.lts, h.cnt, h.sobj, h.ts⟩

theorem GSame.rfl {g : Store} : GSame g g :=
  ⟨fun _ => Eq.refl _, fun _ => Eq.refl _, fun _ => Eq.refl _, fun _ => Eq.refl _,
   fun _ => Eq.refl _, fun _ => Eq.refl _, fun _ => Eq.refl _, fun _ => Eq.refl _,
   fun _ => Eq.refl _, fun _ => Eq.refl _, fun _ => Eq.refl _⟩

/-- `RolesEq` without what it says of sleep: for a step that puts a
thread to sleep or ends its sleep. -/
structure RolesEqL (g : Store) (W : Nat → List Nat) (c c' : Cpu) : Prop where
  rTailStale : ∀ i, tailStale c i → tailStale c' i
  rPrevStale : ∀ b, prevStale c b → prevStale c' b
  rPriStale  : ∀ τ, priStale c τ → priStale c' τ
  rEnrolling : ∀ τ, enrolling c τ → enrolling c' τ
  rUnlinked  : ∀ τ, unlinked c τ → unlinked c' τ
  rCntLow    : ∀ l, cntLow c' l ↔ cntLow c l
  rCntHigh   : ∀ l, cntHigh c' l ↔ cntHigh c l
  /-- The empty window may end where the lock has a sleeper. -/
  rEmptyWin  : ∀ l, emptyWin c l → emptyWin c' l ∨ 0 < total W (g "lts" l)
  rTransit   : ∀ l τ, g "lts" l ≠ 0 → g "ts" τ = g "lts" l → (transit c' l τ ↔ transit c l τ)
  rSwapWin   : ∀ l, swapWin c' l ↔ swapWin c l
  rSobjWin   : ∀ u, sobjWin c u → sobjWin c' u
  rPopping   : popping c' ↔ popping c
  rMoving    : moving c' ↔ moving c
  rPoppedT   : popping c → poppedT c' = poppedT c
  movT      : moving c → c'.l "t" = c.l "t"
  movL      : moving c → c'.l "l" = c.l "l"
  lockL     : (appended c ∨ sleeping c) → c'.l "l" = c.l "l"
  live      : 3 ≤ c'.pc ↔ 3 ≤ c.pc
  swap87    : ∀ τ τ', (c'.pc = 88 ∧ ((c'.l "w" = τ ∧ c'.l "t" = τ') ∨ (c'.l "w" = τ' ∧ c'.l "t" = τ))) ↔
                (c.pc = 88 ∧ ((c.l "w" = τ ∧ c.l "t" = τ') ∨ (c.l "w" = τ' ∧ c.l "t" = τ)))

/-- A CPU plays the same roles before and after, as far as `ListsOK`
can tell: a role that only excuses a clause may begin (the clause is
then asked of less); a role a clause is asked of is the same; and the
thread in transit is the same where it matters, for a lock that names
a turnstile and a thread whose word names that turnstile. `g` is the
store before. -/
structure RolesEq (g : Store) (W : Nat → List Nat) (c c' : Cpu) : Prop where
  rTailStale : ∀ i, tailStale c i → tailStale c' i
  rPrevStale : ∀ b, prevStale c b → prevStale c' b
  rPriStale  : ∀ τ, priStale c τ → priStale c' τ
  rEnrolling : ∀ τ, enrolling c τ → enrolling c' τ
  rUnlinked  : ∀ τ, unlinked c τ → unlinked c' τ
  rCntLow    : ∀ l, cntLow c' l ↔ cntLow c l
  rCntHigh   : ∀ l, cntHigh c' l ↔ cntHigh c l
  /-- The empty window may end where the lock has a sleeper. -/
  rEmptyWin  : ∀ l, emptyWin c l → emptyWin c' l ∨ 0 < total W (g "lts" l)
  rTransit   : ∀ l τ, g "lts" l ≠ 0 → g "ts" τ = g "lts" l → (transit c' l τ ↔ transit c l τ)
  rSwapWin   : ∀ l, swapWin c' l ↔ swapWin c l
  rSobjWin   : ∀ u, sobjWin c u → sobjWin c' u
  /-- A linked blocker goes to sleep in one step, the release at 40. -/
  rAS        : appended c ∨ sleeping c → appended c' ∨ sleeping c'
  rSleeping  : sleeping c → sleeping c'
  rSleepNew  : sleeping c' → sleeping c ∨ c.pc = 40
  rPopping   : popping c' ↔ popping c
  rMoving    : moving c' ↔ moving c
  rPoppedT   : popping c → poppedT c' = poppedT c
  movT      : moving c → c'.l "t" = c.l "t"
  movL      : moving c → c'.l "l" = c.l "l"
  lockL     : (appended c ∨ sleeping c) → c'.l "l" = c.l "l"
  pc39      : c'.pc = 40 → c.pc = 40
  live      : 3 ≤ c'.pc ↔ 3 ≤ c.pc
  swap87    : ∀ τ τ', (c'.pc = 88 ∧ ((c'.l "w" = τ ∧ c'.l "t" = τ') ∨ (c'.l "w" = τ' ∧ c'.l "t" = τ))) ↔
                (c.pc = 88 ∧ ((c.l "w" = τ ∧ c.l "t" = τ') ∨ (c.l "w" = τ' ∧ c.l "t" = τ)))

theorem RolesEq.toL {g : Store} {W : Nat → List Nat} {c c' : Cpu} (h : RolesEq g W c c') :
    RolesEqL g W c c' :=
  ⟨h.rTailStale, h.rPrevStale, h.rPriStale, h.rEnrolling, h.rUnlinked, h.rCntLow, h.rCntHigh, h.rEmptyWin, h.rTransit, h.rSwapWin, h.rSobjWin, h.rPopping, h.rMoving, h.rPoppedT, h.movT, h.movL, h.lockL, h.live, h.swap87⟩

theorem RolesEq.rfl {g : Store} {W : Nat → List Nat} {c : Cpu} : RolesEq g W c c :=
  ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, fun _ => id,
   fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Or.inl, fun _ _ _ _ => Iff.rfl, fun _ => Iff.rfl,
   fun _ => id, id, id, Or.inl, Iff.rfl, Iff.rfl, fun _ => Eq.refl _, fun _ => Eq.refl _,
   fun _ => Eq.refl _, fun _ => Eq.refl _, id, Iff.rfl, fun _ _ => Iff.rfl⟩

section congr

variable {s s' : Sys n} {W : Nat → List Nat}

theorem live_congr (hr : ∀ c, RolesEqL s.g W (s.cpu c) (s'.cpu c)) (τ : Nat) : live s' τ ↔ live s τ :=
  ⟨fun ⟨c, e, h⟩ => ⟨c, e, (hr c).live.1 h⟩, fun ⟨c, e, h⟩ => ⟨c, e, (hr c).live.2 h⟩⟩

theorem member_congr (hg : GSameL s.g s'.g) (l τ : Nat) : member s' W l τ ↔ member s W l τ := by
  unfold member; rw [hg.lts]

theorem carrier_congr (hg : GSameL s.g s'.g) (hr : ∀ c, RolesEqL s.g W (s.cpu c) (s'.cpu c)) (l τ : Nat)
    (hl : s.g "lts" l ≠ 0) : carrier s' W l τ ↔ carrier s W l τ := by
  unfold carrier
  rw [member_congr hg, hg.ts, hg.lts]
  constructor
  · rintro ⟨h1, e⟩
    refine ⟨h1.imp id (fun ⟨c, h⟩ => ⟨c, ((hr c).rTransit l τ hl e).1 h⟩), e⟩
  · rintro ⟨h1, e⟩
    refine ⟨h1.imp id (fun ⟨c, h⟩ => ⟨c, ((hr c).rTransit l τ hl e).2 h⟩), e⟩

theorem Nxt_congr (hg : GSameL s.g s'.g) (a b : Nat) : Nxt s'.g a b ↔ Nxt s.g a b := by
  unfold Nxt; rw [hg.tnext]

/-- Two states that agree on the words and in every CPU's roles
satisfy `ListsOK` together. -/
theorem ListsOK.congrS (h : ListsOK s W) (hg : GSameL s.g s'.g)
    (hr : ∀ c, RolesEqL s.g W (s.cpu c) (s'.cpu c))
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
      sleeping (s.cpu c') → sleeping (s'.cpu c')) : ListsOK s' W where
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
    rw [hg.lts] at hl; rw [hg.on]; exact h.memOn l τ hl ((member_congr hg l τ).1 hm)
  onMem τ hon hu he := by
    rw [hg.on] at hon
    obtain ⟨h1, h2, h3⟩ := h.onMem τ hon (fun c hc => hu c ((hr c).rUnlinked τ hc))
      (fun c hc => he c ((hr c).rEnrolling τ hc))
    simp only [hg.on, hg.lts, hg.tpri, member_congr hg]
    exact ⟨h1, h2, fun hp => h3 (fun c hc => hp c ((hr c).rPriStale τ hc))⟩
  mem l τ hl hm := by
    rw [hg.lts] at hl
    obtain ⟨c, e, hll, ha, hb⟩ := h.mem l τ hl ((member_congr hg l τ).1 hm)
    refine ⟨c, e, ?_, ?_, ?_⟩
    · rw [(hr c).lockL ha]; exact hll
    · exact hAS l τ c hl ((member_congr hg l τ).1 hm) e ha hb
    · intro hh; exact hM l τ c hl ((member_congr hg l τ).1 hm) e hh hb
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
    exact ⟨τ, (carrier_congr hg hr l τ hl).2 h1,
      fun τ' h' => h2 τ' ((carrier_congr hg hr l τ' hl).1 h')⟩
  carry0 c l hl hc τ hcar := by
    rw [hg.lts] at hl
    exact h.carry0 c l hl (((hr c).rSwapWin l).1 hc) τ ((carrier_congr hg hr l τ hl).1 hcar)
  sobjOK l hl hw := by
    rw [hg.lts] at hl hw ⊢; rw [hg.sobj]
    exact h.sobjOK l hl (fun c hc => hw c ((hr c).rSobjWin _ hc))
  inactive u hu hw := by
    have := h.inactive u (fun l => by rw [← hg.lts]; exact hu l)
      (fun c hc => hw c ((hr c).rSobjWin u hc))
    simp only [hg.tail, hg.cnt, hg.sobj]; exact this
  ownInj τ τ' h1 h2 hne hw := by
    rw [hg.ts, hg.ts]
    exact h.ownInj τ τ' ((live_congr hr τ).1 h1) ((live_congr hr τ').1 h2) hne
      (fun c hc => hw c (((hr c).swap87 τ τ').2 hc))
  ownLiveT τ hl := by
    rw [hg.ts]; exact (live_congr hr _).2 (h.ownLiveT τ ((live_congr hr τ).1 hl))
  ltsLive l hl := by
    rw [hg.lts] at hl ⊢; exact (live_congr hr _).2 (h.ltsLive l hl)
  ltsInj l l' hl e := by
    rw [hg.lts] at hl e; rw [hg.lts] at e; exact h.ltsInj l l' hl e
  dead := by simp only [hg.tnext, hg.ts, hg.on]; exact h.dead
  ownDead τ hl := by
    simp only [hg.ts, hg.on]; exact h.ownDead τ (fun hh => hl ((live_congr hr τ).2 hh))
  ltsDead l hl := by rw [hg.lts]; exact h.ltsDead l hl
  zero := h.zero

/-- Two states that agree on the words and in every CPU's roles
satisfy `ListsOK` together. -/
theorem ListsOK.congr (h : ListsOK s W) (hg : GSame s.g s'.g)
    (hr : ∀ c, RolesEq s.g W (s.cpu c) (s'.cpu c))
    (h39 : ∀ c : Fin n, (s.cpu c).pc = 40 → ∃ i, c.val + 1 ∈ W i) : ListsOK s' W :=
  h.congrS hg.toL (fun c => (hr c).toL)
    (fun l τ c _ _ _ hh hb => by
      rw [hg.state]; refine hb ?_
      rcases hh with hh | hh
      · exact Or.inl ((hr c).pc39 hh)
      · exact ((hr c).rSleepNew hh).symm)
    (fun c hs hb => by
      rw [hg.state] at hb
      rcases (hr c).rSleepNew hs with hs' | h9
      · exact Or.inl ⟨hs', hb⟩
      · exact Or.inr (h39 c h9))
    (fun c _ hb => by rw [hg.state]; exact hb)
    (fun _ _ c _ _ _ ha _ => (hr c).rAS ha)
    (fun _ c' _ _ hs => (hr c').rSleeping hs)
    (fun _ c' _ _ hs => (hr c').rSleeping hs)

end congr

/-- A step of CPU `k` alone that writes none of the words and changes
none of its roles keeps `ListsOK`. -/
theorem ListsOK.local {s : Sys n} {W : Nat → List Nat} (h : ListsOK s W) (k : Fin n) (c' : Cpu)
    (g' : Store) (ctx' : Nat → Ctxt) (hg : GSame s.g g') (hr : RolesEq s.g W (s.cpu k) c')
    (h39 : ∀ c : Fin n, (s.cpu c).pc = 40 → ∃ i, c.val + 1 ∈ W i) :
    ListsOK ({ g := g', cpu := upd s.cpu k c', ctx := ctx' } : Sys n) W :=
  h.congr hg (fun c => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hr
    · simp only [upd_ne _ _ _ _ hck]; exact RolesEq.rfl) h39

/-- A blocker about to release is on its list. -/
theorem Inv.at39 {s : Sys n} (h : Inv s) {W : Nat → List Nat}
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (c : Fin n) (h9 : (s.cpu c).pc = 40) :
    ∃ i, c.val + 1 ∈ W i :=
  ⟨_, by rw [← h.ids c]; exact mem_of_getLast? ((hC c).last (by omega))⟩

/-- `CpuOK` reads the eleven words and `current`: with those unchanged
a CPU's clauses stand. -/
theorem CpuOK.same {g g' : Store} {W : Nat → List Nat} {c : Cpu} (h : CpuOK g W c)
    (hg : GSame g g') (hcur : ∀ i, g' "current" i = g "current" i) : CpuOK g' W c := by
  have e : ∀ ts m, emptyBelow g' ts m ↔ emptyBelow g ts m := fun ts m => by
    simp only [emptyBelow, hg.head]
  cases h
  constructor <;>
    (try simp only [hg.head, hg.tnext, hg.tail, hg.tprev, hg.tpri, hg.on, hg.lts, hg.cnt,
      hg.ts, hg.state, hcur, e]) <;> assumption

/-- `CpuOK.same` across a step that writes a state word this CPU's
clauses do not read. -/
theorem CpuOK.sameS {g g' : Store} {W : Nat → List Nat} {c : Cpu} (h : CpuOK g W c)
    (hg : GSameL g g') (hcur : ∀ i, g' "current" i = g "current" i)
    (hs1 : g' "state" (c.id + 1) = g "state" (c.id + 1))
    (hs2 : popping c → g' "state" (poppedT c) = g "state" (poppedT c)) : CpuOK g' W c := by
  have e : ∀ ts m, emptyBelow g' ts m ↔ emptyBelow g ts m := fun ts m => by
    simp only [emptyBelow, hg.head]
  have hbT : popping c → g' "state" (poppedT c) = BLOCKED := fun hh => by
    rw [hs2 hh]; exact h.blockedT hh
  cases h
  constructor <;>
    (try simp only [hg.head, hg.tnext, hg.tail, hg.tprev, hg.tpri, hg.on, hg.lts, hg.cnt,
      hg.ts, hs1, hcur, e]) <;> assumption

/-- The invariant survives a step of CPU `k` alone that writes none of
the words, keeps its roles and its ticket, and lands where its own
clauses hold. -/
theorem Inv.local {s : Sys n} (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (c' : Cpu) (g' : Store) (ctx' : Nat → Ctxt)
    (hg : GSame s.g g') (hcur : ∀ i, g' "current" i = s.g "current" i)
    (hlo : ∀ b, g' "lk_owner" b = s.g "lk_owner" b) (hln : ∀ b, g' "lk_next" b = s.g "lk_next" b)
    (hid : c'.id = (s.cpu k).id) (hr : RolesEq s.g W (s.cpu k) c')
    (hlk : LockCpu (s.g "lk_owner" (c'.l "b")) (s.g "lk_next" (c'.l "b")) c')
    (hhold : holding c' → holding (s.cpu k) ∧ c'.l "tk" = (s.cpu k).l "tk" ∧
      c'.l "b" = (s.cpu k).l "b")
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
    · subst hck; simp only [upd_same]; exact hlk
    · simp only [upd_ne _ _ _ _ hck]; exact h.lkCpu c
  lkTk c c'' hne hc hc'' hb := by
    by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact absurd (hck.trans hck'.symm) hne
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at hc hc'' hb ⊢
      obtain ⟨hk, htk, hbb⟩ := hhold hc
      rw [htk]; exact h.lkTk _ c'' hne hk hc'' (hbb ▸ hb)
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at hc hc'' hb ⊢
      obtain ⟨hk, htk, hbb⟩ := hhold hc''
      rw [htk]; exact h.lkTk c _ hne hc hk (hbb ▸ hb)
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hc hc'' hb ⊢
      exact h.lkTk c c'' hne hc hc'' hb
  lists := ⟨W, hL.local k c' g' ctx' hg hr (h.at39 hC), fun c => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hc'
    · simp only [upd_ne _ _ _ _ hck]; exact (hC c).same hg hcur⟩

/-! No `sorry` beneath the lemmas. -/

/-- info: 'Concurrency.Turnstile2.Inv.local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Inv.local

end Concurrency.Turnstile2
