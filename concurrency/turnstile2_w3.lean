-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.turnstile2_w1

/-!
# concurrency/turnstile2_w3.lean

The step theorem of concurrency/turnstile2_inv.lean's invariant,
continued (PLAN.md, B2's T.3): the block's writes that change no
list. Proved: 17 (`on`), 24 (`sobj`), 26 (`tnext`), 28 (`tprev`), 34
(`tpri`), 36 (`cnt`), 38 (`blk`). 23 (`lts`), the donation, is
concurrency/turnstile2_w3d.lean's.

The frame. `ListsOK.congrB` is `ListsOK.congr`
(concurrency/turnstile2_fr.lean) with six words let go: `on`,
`tnext`, `tprev`, `tpri`, `cnt` and `sobj`. The twelve clauses that
read them (`ListsW`) are asked of the step, and so are the roles
those clauses alone read, which a step may end (`priStale` at 34,
`cntLow` at 36, `sobjWin` at 24). `head`, `tail`, `lts`, `ts` and
`state` stay as they were (`GSameB`). `CpuOK.sameB` is
`CpuOK.same` with the same words let go, asking of the step only the
indices the clauses read at the CPU's pc. `Inv.frameB` puts them
together; each step is one application of it, the clauses of
`ListsW` the step leaves alone carried by `ListsOK.chainB` and its
siblings.

Why each store is read by no clause but the ones argued: the
blocker before its link is no sleeper (`mem`), no waker's or mover's
thread (`popSpin`, `movSpin`), and names no lock (`Inv.on_zero`); a
CPU in another chain section holds another lock, whose turnstile is
not this one (`ltsInj`) or is emptied (`lastOne`).

The two clauses T.3 found owed (PLAN.md, B2's T.3 and T.3b;
turnstile2_sim.py's `check_inv` keeps both under their names):

* `zero`, the lists of turnstile 0 are empty, now in `ListsOK`.
  `inactive` speaks only of a turnstile no lock names, and every idle
  lock names 0, so without it nothing stops the blocker's thread from
  sitting on a list at an index below NPRIO, whose chain and mirror
  the stores at 26 and 28 would then break.
* For 23, at the swap no thread names the lock's turnstile: now
  `swapFree` in `CpuOK`.
  The donation at 23 makes the blocker's own turnstile the lock's;
  that no other lock names it is `carry` and `ownInj` for every lock
  but one in its swap's instruction (`swapWin`), where `carry0` says
  only that no sleeper or thread in transit names it. Without the
  clause a state with the blocker's turnstile the swapping lock's
  satisfies `Inv`, and the store at 23 breaks `ltsInj` in it.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace Concurrency.Turnstile2
open Model

variable {n : Nat} {s : Sys n}

/-! ## The frame with six words let go -/

/-- The words the lists' clauses read that the block's writes before
its link leave alone. -/
structure GSameB (g g' : Store) : Prop where
  head  : ∀ i, g' "head" i = g "head" i
  tail  : ∀ i, g' "tail" i = g "tail" i
  lts   : ∀ i, g' "lts" i = g "lts" i
  ts    : ∀ i, g' "ts" i = g "ts" i
  state : ∀ i, g' "state" i = g "state" i

/-- `RolesEq` less the roles only the clauses of `ListsW` read. -/
structure RolesEqB (g : Store) (W : Nat → List Nat) (c c' : Cpu) : Prop where
  rTailStale : ∀ i, tailStale c i → tailStale c' i
  rEmptyWin  : ∀ l, emptyWin c l → emptyWin c' l ∨ 0 < total W (g "lts" l)
  rTransit   : ∀ l τ, g "lts" l ≠ 0 → g "ts" τ = g "lts" l → (transit c' l τ ↔ transit c l τ)
  rSwapWin   : ∀ l, swapWin c' l ↔ swapWin c l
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

theorem RolesEq.toB {g : Store} {W : Nat → List Nat} {c c' : Cpu} (h : RolesEq g W c c') :
    RolesEqB g W c c' :=
  ⟨h.rTailStale, h.rEmptyWin, h.rTransit, h.rSwapWin, h.rAS, h.rSleeping, h.rSleepNew,
   h.rPopping, h.rMoving, h.rPoppedT, h.movT, h.movL, h.lockL, h.pc39, h.live, h.swap87⟩

/-- The clauses of `ListsOK` that read `on`, `tnext`, `tprev`, `tpri`,
`cnt` or `sobj`: asked of a step that writes one of them. -/
structure ListsW (s : Sys n) (W : Nat → List Nat) : Prop where
  chain  : ∀ i, Chain (Nxt s.g) (s.g "head" i) (W i)
  mirror : ∀ i l1 b l2, W i = l1 ++ b :: l2 → (∀ c, ¬ prevStale (s.cpu c) b) →
             s.g "tprev" b = l1.getLast?.getD 0
  memPri : ∀ l p τ, p < NPRIO → s.g "lts" l ≠ 0 → τ ∈ W (s.g "lts" l * NPRIO + p) →
             (∀ c, ¬ priStale (s.cpu c) τ) → s.g "tpri" τ = p
  memOn  : ∀ l τ, s.g "lts" l ≠ 0 → member s W l τ → s.g "on" τ = l
  onMem  : ∀ τ, s.g "on" τ ≠ 0 → (∀ c, ¬ unlinked (s.cpu c) τ) →
             (∀ c, ¬ enrolling (s.cpu c) τ) →
             s.g "lts" (s.g "on" τ) ≠ 0 ∧ member s W (s.g "on" τ) τ ∧
             ((∀ c, ¬ priStale (s.cpu c) τ) → s.g "tpri" τ < NPRIO ∧
               τ ∈ W (s.g "lts" (s.g "on" τ) * NPRIO + s.g "tpri" τ))
  cntOK  : ∀ l, s.g "lts" l ≠ 0 → (∀ c, ¬ cntLow (s.cpu c) l) → (∀ c, ¬ cntHigh (s.cpu c) l) →
             s.g "cnt" (s.g "lts" l) = total W (s.g "lts" l)
  cntLowOK : ∀ c l, cntLow (s.cpu c) l → s.g "cnt" (s.g "lts" l) + 1 = total W (s.g "lts" l)
  cntHighOK : ∀ c l, cntHigh (s.cpu c) l → s.g "cnt" (s.g "lts" l) = total W (s.g "lts" l) + 1
  sobjOK : ∀ l, s.g "lts" l ≠ 0 → (∀ c, ¬ sobjWin (s.cpu c) (s.g "lts" l)) →
             s.g "sobj" (s.g "lts" l) = l
  inactive : ∀ u, (∀ l, s.g "lts" l ≠ u) → (∀ c, ¬ sobjWin (s.cpu c) u) →
               (∀ p, p < NPRIO → W (u * NPRIO + p) = [] ∧ s.g "tail" (u * NPRIO + p) = 0) ∧
               s.g "cnt" u = 0 ∧ s.g "sobj" u = 0
  dead   : s.g "tnext" 0 = 0 ∧ s.g "ts" 0 = 0 ∧ s.g "on" 0 = 0
  ownDead : ∀ τ, ¬ live s τ → s.g "ts" τ = 0 ∧ s.g "on" τ = 0

section congrB

variable {s s' : Sys n} {W : Nat → List Nat}

theorem live_congrB (hr : ∀ c, RolesEqB s.g W (s.cpu c) (s'.cpu c)) (τ : Nat) :
    live s' τ ↔ live s τ :=
  ⟨fun ⟨c, e, h⟩ => ⟨c, e, (hr c).live.1 h⟩, fun ⟨c, e, h⟩ => ⟨c, e, (hr c).live.2 h⟩⟩

theorem member_congrB (hg : GSameB s.g s'.g) (l τ : Nat) : member s' W l τ ↔ member s W l τ := by
  unfold member; rw [hg.lts]

theorem carrier_congrB (hg : GSameB s.g s'.g) (hr : ∀ c, RolesEqB s.g W (s.cpu c) (s'.cpu c))
    (l τ : Nat) (hl : s.g "lts" l ≠ 0) : carrier s' W l τ ↔ carrier s W l τ := by
  unfold carrier
  rw [member_congrB hg, hg.ts, hg.lts]
  constructor
  · rintro ⟨h1, e⟩
    exact ⟨h1.imp id (fun ⟨c, h⟩ => ⟨c, ((hr c).rTransit l τ hl e).1 h⟩), e⟩
  · rintro ⟨h1, e⟩
    exact ⟨h1.imp id (fun ⟨c, h⟩ => ⟨c, ((hr c).rTransit l τ hl e).2 h⟩), e⟩

/-- `ListsOK.congr` with the six words let go: the clauses that read
them are asked of the step. -/
theorem ListsOK.congrB (h : ListsOK s W) (hg : GSameB s.g s'.g)
    (hr : ∀ c, RolesEqB s.g W (s.cpu c) (s'.cpu c))
    (h39 : ∀ c : Fin n, (s.cpu c).pc = 40 → ∃ i, c.val + 1 ∈ W i)
    (hw : ListsW s' W) : ListsOK s' W where
  chain := hw.chain
  nodup := h.nodup
  disj := h.disj
  tail i hst := by
    rw [hg.tail]; exact h.tail i (fun c hc => hst c ((hr c).rTailStale i hc))
  mirror := hw.mirror
  memPri := hw.memPri
  memOn := hw.memOn
  onMem := hw.onMem
  mem l τ hl hm := by
    rw [hg.lts] at hl
    obtain ⟨c, e, hll, ha, hb⟩ := h.mem l τ hl ((member_congrB hg l τ).1 hm)
    refine ⟨c, e, ?_, (hr c).rAS ha, ?_⟩
    · rw [(hr c).lockL ha]; exact hll
    · intro hh; rw [hg.state]; refine hb ?_
      rcases hh with hh | hh
      · exact Or.inl ((hr c).pc39 hh)
      · exact ((hr c).rSleepNew hh).symm
  spinMem c hs hb := by
    rw [hg.state] at hb
    rcases (hr c).rSleepNew hs with hs' | h9
    · rcases h.spinMem c hs' hb with h1 | ⟨c', hp, e⟩ | ⟨c', hm, e⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨c', (hr c').rPopping.2 hp, by rw [(hr c').rPoppedT hp]; exact e⟩)
      · exact Or.inr (Or.inr ⟨c', (hr c').rMoving.2 hm, by rw [(hr c').movT hm]; exact e⟩)
    · exact Or.inl (h39 c h9)
  popSpin c hp := by
    have hp' := (hr c).rPopping.1 hp
    obtain ⟨c', e, hs⟩ := h.popSpin c hp'
    exact ⟨c', by rw [(hr c).rPoppedT hp']; exact e, (hr c').rSleeping hs⟩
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
    rw [(hr c).movT hm', hg.state]
    exact ⟨hb, c', e, (hr c').rSleeping hs, ((hr c').lockL (Or.inr hs)).trans (hl.trans ((hr c).movL hm').symm)⟩
  cntOK := hw.cntOK
  cntLowOK := hw.cntLowOK
  cntHighOK := hw.cntHighOK
  actNE l hl hw' := by
    rw [hg.lts] at hl ⊢
    apply Classical.byContradiction
    intro hn
    exact hn (h.actNE l hl (fun c hc => by
      rcases (hr c).rEmptyWin l hc with h1 | h1
      · exact hw' c h1
      · exact hn h1))
  carry l hl hw' := by
    rw [hg.lts] at hl
    obtain ⟨τ, h1, h2⟩ := h.carry l hl (fun c hc => hw' c (((hr c).rSwapWin l).2 hc))
    exact ⟨τ, (carrier_congrB hg hr l τ hl).2 h1,
      fun τ' h' => h2 τ' ((carrier_congrB hg hr l τ' hl).1 h')⟩
  carry0 c l hl hc τ hcar := by
    rw [hg.lts] at hl
    exact h.carry0 c l hl (((hr c).rSwapWin l).1 hc) τ ((carrier_congrB hg hr l τ hl).1 hcar)
  sobjOK := hw.sobjOK
  inactive := hw.inactive
  ownInj τ τ' h1 h2 hne hsw := by
    rw [hg.ts, hg.ts]
    exact h.ownInj τ τ' ((live_congrB hr τ).1 h1) ((live_congrB hr τ').1 h2) hne
      (fun c hc => hsw c (((hr c).swap87 τ τ').2 hc))
  ownLiveT τ hl := by
    rw [hg.ts]; exact (live_congrB hr _).2 (h.ownLiveT τ ((live_congrB hr τ).1 hl))
  ltsLive l hl := by
    rw [hg.lts] at hl ⊢; exact (live_congrB hr _).2 (h.ltsLive l hl)
  ltsInj l l' hl e := by
    rw [hg.lts] at hl e; rw [hg.lts] at e; exact h.ltsInj l l' hl e
  dead := hw.dead
  ownDead := hw.ownDead
  ltsDead l hl := by rw [hg.lts]; exact h.ltsDead l hl
  zero := h.zero

/-! ### The clauses of `ListsW` across a step that keeps what each reads -/

theorem ListsOK.chainB (h : ListsOK s W) (hg : GSameB s.g s'.g)
    (hn : ∀ a i, a ∈ W i → s'.g "tnext" a = s.g "tnext" a) :
    ∀ i, Chain (Nxt s'.g) (s'.g "head" i) (W i) := fun i => by
  rw [hg.head]
  exact (h.chain i).congr_on (fun a ha b => by simp only [Nxt, hn a i ha])

theorem ListsOK.mirrorB (h : ListsOK s W)
    (hp : ∀ b i, b ∈ W i → s'.g "tprev" b = s.g "tprev" b)
    (hr : ∀ c b, prevStale (s.cpu c) b → prevStale (s'.cpu c) b) :
    ∀ i l1 b l2, W i = l1 ++ b :: l2 → (∀ c, ¬ prevStale (s'.cpu c) b) →
      s'.g "tprev" b = l1.getLast?.getD 0 := fun i l1 b l2 e hst => by
  rw [hp b i (by rw [e]; simp)]
  exact h.mirror i l1 b l2 e (fun c hc => hst c (hr c b hc))

theorem ListsOK.memPriB (h : ListsOK s W) (hg : GSameB s.g s'.g)
    (htp : ∀ l τ, s.g "lts" l ≠ 0 → member s W l τ → s'.g "tpri" τ = s.g "tpri" τ)
    (hr : ∀ c τ, priStale (s.cpu c) τ → priStale (s'.cpu c) τ) :
    ∀ l p τ, p < NPRIO → s'.g "lts" l ≠ 0 → τ ∈ W (s'.g "lts" l * NPRIO + p) →
      (∀ c, ¬ priStale (s'.cpu c) τ) → s'.g "tpri" τ = p := fun l p τ hp hl hm hst => by
  rw [hg.lts] at hl hm
  rw [htp l τ hl ⟨p, hp, hm⟩]
  exact h.memPri l p τ hp hl hm (fun c hc => hst c (hr c τ hc))

theorem ListsOK.memOnB (h : ListsOK s W) (hg : GSameB s.g s'.g)
    (ho : ∀ l τ, s.g "lts" l ≠ 0 → member s W l τ → s'.g "on" τ = s.g "on" τ) :
    ∀ l τ, s'.g "lts" l ≠ 0 → member s' W l τ → s'.g "on" τ = l := fun l τ hl hm => by
  rw [hg.lts] at hl
  have hm' := (member_congrB hg l τ).1 hm
  rw [ho l τ hl hm']; exact h.memOn l τ hl hm'

theorem ListsOK.onMemB (h : ListsOK s W) (hg : GSameB s.g s'.g)
    (ho : ∀ τ, s'.g "on" τ ≠ s.g "on" τ → ∃ c, enrolling (s'.cpu c) τ)
    (htp : ∀ τ, s'.g "tpri" τ = s.g "tpri" τ)
    (hu : ∀ c τ, unlinked (s.cpu c) τ → unlinked (s'.cpu c) τ)
    (he : ∀ c τ, enrolling (s.cpu c) τ → enrolling (s'.cpu c) τ)
    (hp : ∀ c τ, priStale (s.cpu c) τ → priStale (s'.cpu c) τ) :
    ∀ τ, s'.g "on" τ ≠ 0 → (∀ c, ¬ unlinked (s'.cpu c) τ) → (∀ c, ¬ enrolling (s'.cpu c) τ) →
      s'.g "lts" (s'.g "on" τ) ≠ 0 ∧ member s' W (s'.g "on" τ) τ ∧
      ((∀ c, ¬ priStale (s'.cpu c) τ) → s'.g "tpri" τ < NPRIO ∧
        τ ∈ W (s'.g "lts" (s'.g "on" τ) * NPRIO + s'.g "tpri" τ)) := by
  intro τ hon hu' he'
  have e : s'.g "on" τ = s.g "on" τ := Classical.byContradiction fun hne => by
    obtain ⟨c, hc⟩ := ho τ hne; exact he' c hc
  rw [e] at hon ⊢
  obtain ⟨h1, h2, h3⟩ := h.onMem τ hon (fun c hc => hu' c (hu c τ hc))
    (fun c hc => he' c (he c τ hc))
  simp only [hg.lts, htp, member_congrB hg]
  exact ⟨h1, h2, fun hh => h3 (fun c hc => hh c (hp c τ hc))⟩

theorem ListsOK.cntOKB (h : ListsOK s W) (hg : GSameB s.g s'.g)
    (hc : ∀ u, s'.g "cnt" u = s.g "cnt" u)
    (hlo : ∀ c l, cntLow (s'.cpu c) l ↔ cntLow (s.cpu c) l)
    (hhi : ∀ c l, cntHigh (s'.cpu c) l ↔ cntHigh (s.cpu c) l) :
    (∀ l, s'.g "lts" l ≠ 0 → (∀ c, ¬ cntLow (s'.cpu c) l) → (∀ c, ¬ cntHigh (s'.cpu c) l) →
      s'.g "cnt" (s'.g "lts" l) = total W (s'.g "lts" l)) ∧
    (∀ c l, cntLow (s'.cpu c) l → s'.g "cnt" (s'.g "lts" l) + 1 = total W (s'.g "lts" l)) ∧
    (∀ c l, cntHigh (s'.cpu c) l → s'.g "cnt" (s'.g "lts" l) = total W (s'.g "lts" l) + 1) := by
  refine ⟨fun l hl hl1 hl2 => ?_, fun c l h1 => ?_, fun c l h1 => ?_⟩
  · rw [hg.lts] at hl ⊢; rw [hc]
    exact h.cntOK l hl (fun c h' => hl1 c ((hlo c l).2 h')) (fun c h' => hl2 c ((hhi c l).2 h'))
  · rw [hg.lts, hc]; exact h.cntLowOK c l ((hlo c l).1 h1)
  · rw [hg.lts, hc]; exact h.cntHighOK c l ((hhi c l).1 h1)

theorem ListsOK.sobjOKB (h : ListsOK s W) (hg : GSameB s.g s'.g)
    (hs : ∀ u, s'.g "sobj" u = s.g "sobj" u)
    (hr : ∀ c u, sobjWin (s.cpu c) u → sobjWin (s'.cpu c) u) :
    ∀ l, s'.g "lts" l ≠ 0 → (∀ c, ¬ sobjWin (s'.cpu c) (s'.g "lts" l)) →
      s'.g "sobj" (s'.g "lts" l) = l := fun l hl hw => by
  rw [hg.lts] at hl hw ⊢; rw [hs]
  exact h.sobjOK l hl (fun c hc => hw c (hr c _ hc))

theorem ListsOK.inactiveB (h : ListsOK s W) (hg : GSameB s.g s'.g)
    (hc : ∀ u, s'.g "cnt" u = s.g "cnt" u) (hs : ∀ u, s'.g "sobj" u = s.g "sobj" u)
    (hr : ∀ c u, sobjWin (s.cpu c) u → sobjWin (s'.cpu c) u) :
    ∀ u, (∀ l, s'.g "lts" l ≠ u) → (∀ c, ¬ sobjWin (s'.cpu c) u) →
      (∀ p, p < NPRIO → W (u * NPRIO + p) = [] ∧ s'.g "tail" (u * NPRIO + p) = 0) ∧
      s'.g "cnt" u = 0 ∧ s'.g "sobj" u = 0 := fun u hu hw => by
  have := h.inactive u (fun l => by rw [← hg.lts]; exact hu l)
    (fun c hc => hw c (hr c u hc))
  simp only [hg.tail, hc, hs]; exact this

theorem ListsOK.deadB (h : ListsOK s W) (hg : GSameB s.g s'.g)
    (hr : ∀ c, RolesEqB s.g W (s.cpu c) (s'.cpu c))
    (hn0 : s'.g "tnext" 0 = s.g "tnext" 0)
    (ho : ∀ τ, ¬ live s τ → s'.g "on" τ = s.g "on" τ) (ho0 : s'.g "on" 0 = s.g "on" 0) :
    (s'.g "tnext" 0 = 0 ∧ s'.g "ts" 0 = 0 ∧ s'.g "on" 0 = 0) ∧
    (∀ τ, ¬ live s' τ → s'.g "ts" τ = 0 ∧ s'.g "on" τ = 0) := by
  refine ⟨by rw [hn0, hg.ts, ho0]; exact h.dead, fun τ hl => ?_⟩
  have hl' : ¬ live s τ := fun hh => hl ((live_congrB hr τ).2 hh)
  rw [hg.ts, ho τ hl']; exact h.ownDead τ hl'

end congrB

/-- `CpuOK.same` with the six words let go: what the clauses read of
them at the CPU's pc is asked of the step. -/
theorem CpuOK.sameB {g g' : Store} {W : Nat → List Nat} {c : Cpu} (h : CpuOK g W c)
    (hg : GSameB g g') (hcur : g' "current" c.id = g "current" c.id)
    (ho : g' "on" (c.id + 1) = g "on" (c.id + 1))
    (hn : g' "tnext" (c.id + 1) = g "tnext" (c.id + 1))
    (hp : g' "tprev" (c.id + 1) = g "tprev" (c.id + 1))
    (hT : ((60 ≤ c.pc ∧ c.pc ≤ 70) ∨ (98 ≤ c.pc ∧ c.pc ≤ 122)) →
      g' "on" (c.l "t") = g "on" (c.l "t") ∧ g' "tnext" (c.l "t") = g "tnext" (c.l "t") ∧
      g' "tprev" (c.l "t") = g "tprev" (c.l "t"))
    (h99 : c.pc = 100 → g' "tpri" (c.l "t") = g "tpri" (c.l "t"))
    (hm96 : c.pc = 97 → c.l "m" = c.l "l" → g' "on" (c.l "t") = c.l "l")
    (hcnt : (c.pc = 36 ∨ (72 ≤ c.pc ∧ c.pc ≤ 91)) → g' "cnt" (c.l "ts") = g "cnt" (c.l "ts"))
    (hpo : (71 ≤ c.pc ∧ c.pc ≤ 92) → g' "on" (poppedT c) = g "on" (poppedT c)) :
    CpuOK g' W c := by
  have e : ∀ ts m, emptyBelow g' ts m ↔ emptyBelow g ts m := fun ts m => by
    simp only [emptyBelow, hg.head]
  have a1 : (18 ≤ c.pc ∧ c.pc ≤ 40) → g' "on" (c.id + 1) = c.l "l" := fun hh => by
    rw [ho]; exact h.onSelf hh
  have a2 : (c.pc = 64 ∨ (66 ≤ c.pc ∧ c.pc ≤ 70)) → g' "on" (c.l "t") = c.l "l" := fun hh => by
    rw [(hT (Or.inl (by omega))).1]; exact h.onPop hh
  have a4 : (98 ≤ c.pc ∧ c.pc ≤ 122) → g' "on" (c.l "t") = c.l "l" ∧ c.l "t" ≠ 0 := fun hh => by
    rw [(hT (Or.inr hh)).1]; exact h.onT hh
  have a5 : (27 ≤ c.pc ∧ c.pc ≤ 40) → g' "tnext" (c.id + 1) = 0 := fun hh => by
    rw [hn]; exact h.tnextSelf hh
  have a6 : (61 ≤ c.pc ∧ c.pc ≤ 63) → g' "tnext" (c.l "t") = c.l "n" := fun hh => by
    rw [(hT (Or.inl (by omega))).2.1]; exact h.nNext hh
  have a7 : ((104 ≤ c.pc ∧ c.pc ≤ 106) ∨ c.pc = 108) → g' "tnext" (c.l "t") = c.l "n" :=
    fun hh => by rw [(hT (Or.inr (by omega))).2.1]; exact h.nNext2 hh
  have a8 : (114 ≤ c.pc ∧ c.pc ≤ 119) → g' "tnext" (c.l "t") = 0 := fun hh => by
    rw [(hT (Or.inr (by omega))).2.1]; exact h.tnextT hh
  have a9 : (29 ≤ c.pc ∧ c.pc ≤ 32) → g' "tprev" (c.id + 1) = c.l "tl" := fun hh => by
    rw [hp]; exact h.tprevSelf hh
  have a10 : (c.pc = 62 ∨ c.pc = 63) → c.l "pv" = 0 ∧ g' "tprev" (c.l "t") = 0 := fun hh => by
    rw [(hT (Or.inl (by omega))).2.2]; exact h.pv0 hh
  have a11 : (c.pc = 105 ∨ c.pc = 106 ∨ c.pc = 108) → g' "tprev" (c.l "t") = c.l "pv" :=
    fun hh => by rw [(hT (Or.inr (by omega))).2.2]; exact h.pvPrev hh
  have a12 : (116 ≤ c.pc ∧ c.pc ≤ 119) → g' "tprev" (c.l "t") = c.l "tl" := fun hh => by
    rw [(hT (Or.inr (by omega))).2.2]; exact h.tprevT hh
  have a13 : c.pc = 100 → g' "tpri" (c.l "t") = c.l "q" := fun hh => by
    rw [h99 hh]; exact h.qPri hh
  have a14 : c.pc = 36 → g' "cnt" (c.l "ts") = c.l "c" := fun hh => by
    rw [hcnt (Or.inl hh)]; exact h.cLoaded hh
  have a15 : c.pc = 72 → g' "cnt" (c.l "ts") = c.l "c" := fun hh => by
    rw [hcnt (Or.inr (by omega))]; exact h.cLoaded71 hh
  have a16 : c.pc = 73 → g' "cnt" (c.l "ts") + 1 = c.l "c" := fun hh => by
    rw [hcnt (Or.inr (by omega))]; exact h.c72 hh
  have a17 : (74 ≤ c.pc ∧ c.pc ≤ 77) → g' "cnt" (c.l "ts") = 0 ∧
      ∀ j, j < NPRIO → W (c.l "ts" * NPRIO + j) = [] := fun hh => by
    rw [hcnt (Or.inr (by omega))]; exact h.lastOne hh
  have a18 : (78 ≤ c.pc ∧ c.pc ≤ 91) → 1 ≤ g' "cnt" (c.l "ts") := fun hh => by
    rw [hcnt (Or.inr (by omega))]; exact h.left hh
  have hbT : popping c → g' "state" (poppedT c) = BLOCKED := fun hh => by
    rw [hg.state]; exact h.blockedT hh
  have a19 : (71 ≤ c.pc ∧ c.pc ≤ 92) → g' "on" (poppedT c) = 0 := fun hh => by
    rw [hpo hh]; exact h.onClr hh
  cases h
  constructor <;>
    first
      | assumption
      | (simp only [hg.head, hg.tail, hg.lts, hg.ts, hg.state, hcur, e]; assumption)

/-- The invariant across a step of CPU `k` alone that writes, of the
words, only `on`, `tnext`, `tprev`, `tpri`, `cnt` and `sobj`: the
clauses that read them asked of the step (`hw`), and every CPU's own
clauses. -/
theorem Inv.frameB (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (c' : Cpu) (g' : Store) (ctx' : Nat → Ctxt)
    (hg : GSameB s.g g')
    (hlo : ∀ b, g' "lk_owner" b = s.g "lk_owner" b) (hln : ∀ b, g' "lk_next" b = s.g "lk_next" b)
    (hid : c'.id = (s.cpu k).id) (hr : RolesEqB s.g W (s.cpu k) c')
    (hlk : LockCpu (s.g "lk_owner" (c'.l "b")) (s.g "lk_next" (c'.l "b")) c')
    (hhold : holding c' → holding (s.cpu k) ∧ c'.l "tk" = (s.cpu k).l "tk" ∧
      c'.l "b" = (s.cpu k).l "b")
    (hc' : CpuOK g' W c')
    (hw : ListsW ({ g := g', cpu := upd s.cpu k c', ctx := ctx' } : Sys n) W)
    (hoth : ∀ c, c ≠ k → CpuOK g' W (s.cpu c)) :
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
  lists := ⟨W, hL.congrB (s' := { g := g', cpu := upd s.cpu k c', ctx := ctx' }) hg (fun c => by
      by_cases hck : c = k
      · subst hck; simp only [upd_same]; exact hr
      · simp only [upd_ne _ _ _ _ hck]; exact RolesEq.rfl.toB) (h.at39 hC) hw,
    fun c => by
      by_cases hck : c = k
      · subst hck; simp only [upd_same]; exact hc'
      · simp only [upd_ne _ _ _ _ hck]; exact hoth c hck⟩

/-! ## The block's store of its chain: no word -/

set_option maxHeartbeats 1000000 in
/-- The store of `blk`, which no clause reads. -/
theorem step_38 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 38) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  t_local hp

/-! ## A blocker's thread before its link is nobody's

A CPU in its block before the link is neither linked nor asleep, so
no sleeper is its thread (`mem`), no waker or mover holds it (theirs
is a sleeping CPU's thread, `popSpin`, `movSpin`), and the thread a
CPU in another chain section reads `t` at is not it. -/

section blocker

variable {W : Nat → List Nat}

theorem blk_not_member (hL : ListsOK s W) {k : Fin n} (hna : ¬ appended (s.cpu k))
    (hns : ¬ sleeping (s.cpu k)) (l : Nat) (hl : s.g "lts" l ≠ 0) :
    ¬ member s W l (k.val + 1) := by
  intro hm
  obtain ⟨c, e, -, ha, -⟩ := hL.mem l _ hl hm
  have : c = k := Fin.ext (by omega)
  subst this; exact ha.elim hna hns

theorem blk_not_popped (hL : ListsOK s W) {k : Fin n} (hns : ¬ sleeping (s.cpu k)) (c : Fin n)
    (hp : popping (s.cpu c)) : poppedT (s.cpu c) ≠ k.val + 1 := by
  intro e
  obtain ⟨c', e', hs⟩ := hL.popSpin c hp
  have : c' = k := Fin.ext (by omega)
  subst this; exact hns hs

theorem blk_not_moved (hL : ListsOK s W) {k : Fin n} (hns : ¬ sleeping (s.cpu k)) (c : Fin n)
    (hm : moving (s.cpu c)) : (s.cpu c).l "t" ≠ k.val + 1 := by
  intro e
  obtain ⟨-, c', e', hs, -⟩ := hL.movSpin c hm
  have : c' = k := Fin.ext (by omega)
  subst this; exact hns hs

/-- The thread another CPU reads at `t` in its wake's unlink or its
move is not the blocker's: a head is a sleeper, an unlinked thread a
sleeping CPU's, and a move's names the mover's lock. -/
theorem blk_not_t (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c)) {k : Fin n}
    (hna : ¬ appended (s.cpu k)) (hns : ¬ sleeping (s.cpu k)) (c : Fin n)
    (hon : (98 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 122) → s.g "on" (k.val + 1) ≠ (s.cpu c).l "l")
    (hpc : (60 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 70) ∨ (98 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 122)) :
    (s.cpu c).l "t" ≠ k.val + 1 := by
  rcases hpc with hpc | hpc
  · by_cases h62 : (s.cpu c).pc ≤ 63
    · obtain ⟨ht0, hq, hhd⟩ := (hC c).found ⟨hpc.1, h62⟩
      obtain ⟨hts, hts0⟩ := (hC c).tsActive (by omega)
      have hmem : (s.cpu c).l "t" ∈ W (iQ (s.cpu c)) := by
        have := hL.chain (iQ (s.cpu c)); rw [hhd] at this; exact this.head_mem ht0
      have hm : member s W ((s.cpu c).l "l") ((s.cpu c).l "t") :=
        ⟨_, hq, by rw [hts]; exact hmem⟩
      intro e; rw [e] at hm
      exact blk_not_member hL hna hns _ (by rw [hts]; exact hts0) hm
    · have hp : popping (s.cpu c) := by
        have := (hC c).dead; unfold popping; omega
      have := blk_not_popped hL hns c hp
      have e : poppedT (s.cpu c) = (s.cpu c).l "t" := by simp [poppedT]; omega
      rw [e] at this; exact this
  · intro e
    have := ((hC c).onT hpc).1
    rw [e] at this; exact hon hpc this

end blocker

/-! ## The block's exchange on `on` (pc 17) -/

set_option hygiene false in
/-- The blocker's own clauses after its step. -/
macro "b_own " hp:ident : tactic =>
  `(tactic| (have hq := hC k
             cases hq
             constructor <;> (try intro hh) <;>
               simp only [$hp:ident, upd_apply, Store.set_def, sleeping, popping, poppedT, iP, iQ,
                 chain, NLOCKS, NCHAIN, NPRIO, BLOCKED, WAKING, RUNNING, emptyBelow] at * <;>
               simp_all <;> omega))

set_option hygiene false in
/-- The blocker's roles, its lock clauses and its ticket after its
step. -/
macro "b_roles " hp:ident : tactic =>
  `(tactic| (constructor <;>
      simp [tailStale, prevStale, priStale, enrolling, unlinked, cntLow, cntHigh, emptyWin,
        transit, swapWin, sobjWin, appended, sleeping, popping, moving, poppedT, iP, iQ,
        $hp:ident, upd_apply]))

set_option hygiene false in
macro "b_lock " hp:ident : tactic =>
  `(tactic| (have hl0 := h.lkCpu k
             simp only [LockCpu, holding, freshSv, inCrit, $hp:ident, upd_apply] at hl0 ⊢
             simp_all <;> omega))

set_option hygiene false in
/-- A role the clause excuses persists across CPU `k`'s step: the
others' are the same, `k`'s by its pc. -/
macro "b_keep " hp:ident " [" fs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (intro c _ hc
             by_cases hck : c = k
             · subst hck; simp [upd_same, $hp:ident, $fs,*] at hc ⊢ <;> omega
             · simp only [upd_ne _ _ _ _ hck]; exact hc))

set_option hygiene false in
/-- A role is the same before and after CPU `k`'s step. -/
macro "b_same " hp:ident " [" fs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (intro c _
             by_cases hck : c = k
             · subst hck; simp [upd_same, $hp:ident, $fs,*] <;> omega
             · simp only [upd_ne _ _ _ _ hck]))

set_option hygiene false in
/-- `RolesEqB` of every CPU across `k`'s step. -/
macro "b_rolesB " hp:ident : tactic =>
  `(tactic| (intro c
             by_cases hck : c = k
             · subst hck; simp only [upd_same]; b_roles $hp
             · simp only [upd_ne _ _ _ _ hck]; exact RolesEq.rfl.toB))

/-- Before its exchange on `on`, a blocker's thread names no lock. -/
theorem Inv.on_zero (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (hp : (s.cpu k).pc = 17) :
    s.g "on" (k.val + 1) = 0 := by
  have hna : ¬ appended (s.cpu k) := by unfold appended; omega
  have hns : ¬ sleeping (s.cpu k) := by unfold sleeping; omega
  refine Classical.byContradiction fun hne => ?_
  have := hL.onMem (k.val + 1) hne
    (fun c ⟨e, hc⟩ => by
      rcases hc with hc | hc | hc
      · exact blk_not_popped hL hns c (by unfold popping; omega) (by simp [poppedT, hc, e])
      · exact blk_not_popped hL hns c (by unfold popping; omega)
          (by have : ¬ (81 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 89) := by omega
              simp [poppedT, this, e])
      · exact blk_not_moved hL hns c hc e)
    (fun c ⟨e, hc⟩ => by
      have := (hC c).self (by omega)
      rw [h.ids c] at this
      have hck : c = k := Fin.ext (by omega)
      subst hck; omega)
  exact blk_not_member hL hna hns _ this.1 this.2.1

set_option maxHeartbeats 4000000 in
/-- The exchange on `on`: the blocker says where it sleeps. It
enrols, which excuses it from `onMem`; no clause reads its index
else. -/
theorem step_17 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 17) :
    Inv (step prog s k v) := by
  have hself : (s.cpu k).l "self" = k.val + 1 := by rw [(hC k).self (by omega), h.ids k]
  have hid := h.ids k
  have hna : ¬ appended (s.cpu k) := by unfold appended; omega
  have hns : ¬ sleeping (s.cpu k) := by unfold sleeping; omega
  have hon0 := h.on_zero hL hC k hp
  have hl1 := ((hC k).lRange (by omega)).1
  have hlive : live s (k.val + 1) := ⟨k, rfl, by omega⟩
  have nv : ∀ c : Fin n, c ≠ k → c.val + 1 ≠ k.val + 1 := fun c hck e => hck (Fin.ext (by omega))
  have hnm := blk_not_member hL hna hns
  step_simp hp prog_eq
  rw [hself]
  refine Inv.frameB h hL hC k _ _ _ ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_
  · constructor <;> intro _ <;> simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · b_roles hp
  · b_lock hp
  · simp [holding, hp, upd_apply]
  · b_own hp
  · -- the lists' clauses that read `on`
    have hg : GSameB s.g (s.g.set "on" (k.val + 1) ((s.cpu k).l "l")) := by
      constructor <;> intro _ <;> simp [Store.set_def]
    refine ⟨hL.chainB hg (fun _ _ _ => by simp [Store.set_def]),
      hL.mirrorB (fun _ _ _ => by simp [Store.set_def]) (by b_keep hp [prevStale]),
      hL.memPriB hg (fun _ _ _ _ => by simp [Store.set_def]) (by b_keep hp [priStale]),
      hL.memOnB hg (fun l τ hl hm => by
        have : τ ≠ k.val + 1 := fun e => hnm l hl (e ▸ hm)
        simp [Store.set_def, this]),
      hL.onMemB hg (fun τ hne => by
          have e : τ = k.val + 1 := by
            refine Classical.byContradiction fun hτ => hne ?_
            simp [Store.set_def, hτ]
          subst e
          exact ⟨k, by simp [upd_same, enrolling, hself]⟩)
        (fun _ => by simp [Store.set_def]) (by b_keep hp [unlinked, moving])
        (by b_keep hp [enrolling]) (by b_keep hp [priStale]), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | exact (hL.cntOKB hg (fun _ => by simp [Store.set_def]) (by b_same hp [cntLow])
          (by b_same hp [cntHigh, moving])).1
      | exact (hL.cntOKB hg (fun _ => by simp [Store.set_def]) (by b_same hp [cntLow])
          (by b_same hp [cntHigh, moving])).2.1
      | exact (hL.cntOKB hg (fun _ => by simp [Store.set_def]) (by b_same hp [cntLow])
          (by b_same hp [cntHigh, moving])).2.2
      | exact hL.sobjOKB hg (fun _ => by simp [Store.set_def]) (by b_keep hp [sobjWin])
      | exact hL.inactiveB hg (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
          (by b_keep hp [sobjWin])
      | exact (hL.deadB hg (by b_rolesB hp) (by simp [Store.set_def])
          (fun τ hl => by
            have : τ ≠ k.val + 1 := fun e => hl (e ▸ hlive)
            simp [Store.set_def, this])
          (by simp [Store.set_def])).1
      | exact (hL.deadB hg (by b_rolesB hp) (by simp [Store.set_def])
          (fun τ hl => by
            have : τ ≠ k.val + 1 := fun e => hl (e ▸ hlive)
            simp [Store.set_def, this])
          (by simp [Store.set_def])).2
  · -- the other CPUs' clauses
    intro c hck
    have hg : GSameB s.g (s.g.set "on" (k.val + 1) ((s.cpu k).l "l")) := by
      constructor <;> intro _ <;> simp [Store.set_def]
    have htk : ((60 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 70) ∨
        (98 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 122)) → (s.cpu c).l "t" ≠ k.val + 1 :=
      blk_not_t hL hC hna hns c (fun hh => by
        rw [hon0]; have := ((hC c).lRange (by omega)).1; omega)
    refine (hC c).sameB hg (by simp [Store.set_def]) (by
        have hck' : (c : Nat) ≠ k := fun e => hck (Fin.ext e)
        simp [Store.set_def, h.ids c, hck'])
      (by simp [Store.set_def]) (by simp [Store.set_def]) (fun hh => by
        simp [Store.set_def, htk hh]) (fun _ => by simp [Store.set_def]) (fun hh hm => ?_)
      (fun _ => by simp [Store.set_def]) (fun hh => by
        have hpc : popping (s.cpu c) := by unfold popping; omega
        obtain ⟨cw, ecw, hsl⟩ := hL.popSpin c hpc
        have hne : poppedT (s.cpu c) ≠ k.val + 1 := fun e => by
          have : cw = k := Fin.ext (by omega)
          rw [this] at hsl; unfold sleeping at hsl; omega
        simp [Store.set_def, hne])
    have hmon := (hC c).mOn hh hm
    have ht : (s.cpu c).l "t" ≠ k.val + 1 := fun e => by
      rw [e, hon0] at hmon; have := ((hC c).lRange (by omega)).1; omega
    simp [Store.set_def, ht]; exact hmon

/-! ## The donation's mark (pc 24) -/

set_option maxHeartbeats 4000000 in
/-- The store of `sobj`: the donated turnstile names its lock, and the
window `sobjWin` closes. No other lock names the turnstile. -/
theorem step_24 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 24) :
    Inv (step prog s k v) := by
  have hid := h.ids k
  obtain ⟨hts, hts0⟩ := (hC k).tsActive (by omega)
  step_simp hp prog_eq
  refine Inv.frameB h hL hC k _ _ _ ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_
  · constructor <;> intro _ <;> simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · b_roles hp
  · b_lock hp
  · simp [holding, hp, upd_apply]
  · b_own hp
  · have hg : GSameB s.g (s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) := by
      constructor <;> intro _ <;> simp [Store.set_def]
    refine ⟨hL.chainB hg (fun _ _ _ => by simp [Store.set_def]),
      hL.mirrorB (fun _ _ _ => by simp [Store.set_def]) (by b_keep hp [prevStale]),
      hL.memPriB hg (fun _ _ _ _ => by simp [Store.set_def]) (by b_keep hp [priStale]),
      hL.memOnB hg (fun _ _ _ _ => by simp [Store.set_def]),
      hL.onMemB hg (fun τ hne => absurd (by simp [Store.set_def]) hne)
        (fun _ => by simp [Store.set_def]) (by b_keep hp [unlinked, moving])
        (by b_keep hp [enrolling]) (by b_keep hp [priStale]), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    rotate_left 3
    · -- `sobjOK`: the donated turnstile is the lock's own
      intro l hl hw
      show s.g.set "sobj" _ _ "sobj" (s.g "lts" l) = l
      change s.g "lts" l ≠ 0 at hl
      by_cases e : s.g "lts" l = (s.cpu k).l "ts"
      · have := hL.ltsInj _ _ (by rw [hts]; exact hts0) (hts.trans e.symm)
        subst this; simp [Store.set_def, e]
      · simp only [Store.set_def, e, and_false, ↓reduceIte]
        refine hL.sobjOK l hl (fun c hc => ?_)
        by_cases hck : c = k
        · subst hck; exact e hc.1.symm
        · exact hw c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · -- `inactive`: a turnstile no lock names is not the donated one
      intro u hu hw
      have e : u ≠ (s.cpu k).l "ts" := fun e => hu ((s.cpu k).l "l") (hts.trans e.symm)
      have := hL.inactive u hu (fun c hc => by
        by_cases hck : c = k
        · subst hck; exact e hc.1.symm
        · exact hw c (by simp only [upd_ne _ _ _ _ hck]; exact hc))
      simp only [Store.set_def, e, and_false, ↓reduceIte, Ne.symm e]
      simpa using this
    all_goals first
      | exact (hL.cntOKB hg (fun _ => by simp [Store.set_def]) (by b_same hp [cntLow])
          (by b_same hp [cntHigh, moving])).1
      | exact (hL.cntOKB hg (fun _ => by simp [Store.set_def]) (by b_same hp [cntLow])
          (by b_same hp [cntHigh, moving])).2.1
      | exact (hL.cntOKB hg (fun _ => by simp [Store.set_def]) (by b_same hp [cntLow])
          (by b_same hp [cntHigh, moving])).2.2
      | exact (hL.deadB hg (by b_rolesB hp) (by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (by simp [Store.set_def])).1
      | exact (hL.deadB hg (by b_rolesB hp) (by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (by simp [Store.set_def])).2
  · intro c hck
    have hg : GSameB s.g (s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) := by
      constructor <;> intro _ <;> simp [Store.set_def]
    exact (hC c).sameB hg (by simp [Store.set_def]) (by simp [Store.set_def])
      (by simp [Store.set_def]) (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def])
      (fun hh hm => by simp [Store.set_def]; exact (hC c).mOn hh hm)
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])

/-! ## The linked blocker's level (pc 34) and count (pc 36)

The blocker is linked from pc 30 or 32: its thread is the last of
level `p` of the lock's turnstile (`last`). -/

set_option maxHeartbeats 4000000 in
/-- The store of `tpri`: the blocker's level is written and `priStale`
closes. The level said is the level it is on, by `disj`; a mover in
another chain section holds another lock's thread. -/
theorem step_34 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 34) :
    Inv (step prog s k v) := by
  have hself : (s.cpu k).l "self" = k.val + 1 := by rw [(hC k).self (by omega), h.ids k]
  have hid := h.ids k
  have hk : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hts, hts0⟩ := (hC k).tsActive (by omega)
  have hpr := (hC k).pRange (by omega)
  have honk : s.g "on" (k.val + 1) = (s.cpu k).l "l" := by
    have := (hC k).onSelf (by omega); rw [hid] at this; exact this
  have hmemk : k.val + 1 ∈ W ((s.cpu k).l "ts" * NPRIO + (s.cpu k).l "p") := by
    have := (hC k).last (by omega); rw [hid] at this; exact mem_of_getLast? this
  step_simp hp prog_eq
  rw [hself]
  have hg : GSameB s.g (s.g.set "tpri" (k.val + 1) ((s.cpu k).l "p")) := by
    constructor <;> intro _ <;> simp [Store.set_def]
  refine Inv.frameB h hL hC k _ _ _ hg ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · b_roles hp
  · b_lock hp
  · simp [holding, hp, upd_apply]
  · b_own hp
  · refine ⟨hL.chainB hg (fun _ _ _ => by simp [Store.set_def]),
      hL.mirrorB (fun _ _ _ => by simp [Store.set_def]) (by b_keep hp [prevStale]), ?_,
      hL.memOnB hg (fun _ _ _ _ => by simp [Store.set_def]), ?_,
      (hL.cntOKB hg (fun _ => by simp [Store.set_def]) (by b_same hp [cntLow])
          (by b_same hp [cntHigh, moving])).1,
      (hL.cntOKB hg (fun _ => by simp [Store.set_def]) (by b_same hp [cntLow])
          (by b_same hp [cntHigh, moving])).2.1,
      (hL.cntOKB hg (fun _ => by simp [Store.set_def]) (by b_same hp [cntLow])
          (by b_same hp [cntHigh, moving])).2.2,
      hL.sobjOKB hg (fun _ => by simp [Store.set_def]) (by b_keep hp [sobjWin]),
      hL.inactiveB hg (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
          (by b_keep hp [sobjWin]),
      (hL.deadB hg (by b_rolesB hp) (by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (by simp [Store.set_def])).1,
      (hL.deadB hg (by b_rolesB hp) (by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (by simp [Store.set_def])).2⟩
    · -- `memPri`: the level the blocker says is the level it is on
      intro l p τ hp' hl hm hst
      simp only [Store.set_def, hg.lts] at hl hm ⊢
      by_cases e : τ = k.val + 1
      · subst e
        have := hL.disj _ _ _ hm hmemk
        simp only [NPRIO] at this hp' hpr
        simp; omega
      · simp only [e, and_false, ↓reduceIte]
        refine hL.memPri l p τ hp' hl hm (fun c hc => ?_)
        by_cases hck : c = k
        · subst hck
          rcases hc with ⟨e', _⟩ | ⟨_, hc⟩
          · exact e (e'.symm.trans hself)
          · omega
        · exact hst c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · -- `onMem`: the blocker sleeps where it says
      intro τ hon hu he
      dsimp only at hon hu he ⊢
      by_cases e : τ = k.val + 1
      · subst e
        have hon' : s.g.set "tpri" (k.val + 1) ((s.cpu k).l "p") "on" (k.val + 1) =
            (s.cpu k).l "l" := by simp [Store.set_def, honk]
        have htp : s.g.set "tpri" (k.val + 1) ((s.cpu k).l "p") "tpri" (k.val + 1) =
            (s.cpu k).l "p" := by simp [Store.set_def]
        rw [hon', htp, member_congrB hg]
        refine ⟨by rw [hg.lts, hts]; exact hts0, ⟨_, hpr, by rw [hts]; exact hmemk⟩,
          fun _ => ⟨hpr, by rw [hg.lts, hts]; exact hmemk⟩⟩
      · have hon' : s.g.set "tpri" (k.val + 1) ((s.cpu k).l "p") "on" τ = s.g "on" τ := by
          simp [Store.set_def]
        have htp : s.g.set "tpri" (k.val + 1) ((s.cpu k).l "p") "tpri" τ = s.g "tpri" τ := by
          simp [Store.set_def, e]
        rw [hon'] at hon ⊢
        rw [htp, member_congrB hg, hg.lts]
        obtain ⟨h1, h2, h3⟩ := hL.onMem τ hon
          (fun c hc => by
            by_cases hck : c = k
            · subst hck; simp [unlinked, moving, hp] at hc
            · exact hu c (by simp only [upd_ne _ _ _ _ hck]; exact hc))
          (fun c hc => by
            by_cases hck : c = k
            · subst hck; simp [enrolling, hp] at hc
            · exact he c (by simp only [upd_ne _ _ _ _ hck]; exact hc))
        refine ⟨h1, h2, fun hst => h3 (fun c hc => ?_)⟩
        by_cases hck : c = k
        · subst hck
          rcases hc with ⟨e', _⟩ | ⟨_, hc⟩
          · exact e (e'.symm.trans hself)
          · omega
        · exact hst c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
  · intro c hck
    refine (hC c).sameB hg (by simp [Store.set_def]) (by simp [Store.set_def])
      (by simp [Store.set_def]) (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun hh => ?_) (fun hh hm => by simp [Store.set_def]; exact (hC c).mOn hh hm)
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    have ht : (s.cpu c).l "t" ≠ k.val + 1 := fun e => by
      have := ((hC c).onT (by omega)).1
      rw [e, honk] at this
      exact hck (h.sameLock hC c k (by unfold inCrit; omega) hk this.symm)
    simp [Store.set_def, ht]

set_option maxHeartbeats 4000000 in
/-- The store of the count: `cntLow` closes, the count is the lists'
total again. No other CPU reads this turnstile's count: one in
another chain section has another lock's turnstile, or one emptied. -/
theorem step_36 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 36) :
    Inv (step prog s k v) := by
  have hid := h.ids k
  have hk : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hts, hts0⟩ := (hC k).tsActive (by omega)
  have hpr := (hC k).pRange (by omega)
  have hcl := (hC k).cLoaded hp
  have hlow := hL.cntLowOK k ((s.cpu k).l "l") ⟨rfl, by omega⟩
  rw [hts] at hlow
  have hmemk : k.val + 1 ∈ W ((s.cpu k).l "ts" * NPRIO + (s.cpu k).l "p") := by
    have := (hC k).last (by omega); rw [hid] at this; exact mem_of_getLast? this
  have hown : ∀ l, s.g "lts" l = (s.cpu k).l "ts" → l = (s.cpu k).l "l" := fun l e =>
    (hL.ltsInj _ _ (by rw [hts]; exact hts0) (hts.trans e.symm)).symm
  step_simp hp prog_eq
  have hg : GSameB s.g (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) := by
    constructor <;> intro _ <;> simp [Store.set_def]
  refine Inv.frameB h hL hC k _ _ _ hg ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · b_roles hp
  · b_lock hp
  · simp [holding, hp, upd_apply]
  · clear hown hlow hmemk hg hk hpr
    b_own hp
  · refine ⟨hL.chainB hg (fun _ _ _ => by simp [Store.set_def]),
      hL.mirrorB (fun _ _ _ => by simp [Store.set_def]) (by b_keep hp [prevStale]),
      hL.memPriB hg (fun _ _ _ _ => by simp [Store.set_def]) (by b_keep hp [priStale]),
      hL.memOnB hg (fun _ _ _ _ => by simp [Store.set_def]),
      hL.onMemB hg (fun τ hne => absurd (by simp [Store.set_def]) hne)
        (fun _ => by simp [Store.set_def]) (by b_keep hp [unlinked, moving])
        (by b_keep hp [enrolling]) (by b_keep hp [priStale]), ?_, ?_, ?_,
      hL.sobjOKB hg (fun _ => by simp [Store.set_def]) (by b_keep hp [sobjWin]), ?_,
      (hL.deadB hg (by b_rolesB hp) (by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (by simp [Store.set_def])).1,
      (hL.deadB hg (by b_rolesB hp) (by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (by simp [Store.set_def])).2⟩
    · -- `cntOK`: the blocker's lock's count is its total again
      intro l hl hlo hhi
      simp only [hg.lts] at hl ⊢
      by_cases e : s.g "lts" l = (s.cpu k).l "ts"
      · rw [e]; simp [Store.set_def]; rw [← hcl]; exact hlow
      · simp only [Store.set_def, e, and_false, ↓reduceIte]
        refine hL.cntOK l hl (fun c hc => ?_) (fun c hc => ?_)
        · by_cases hck : c = k
          · subst hck; exact e (by rw [← hc.1]; exact hts)
          · exact hlo c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
        · by_cases hck : c = k
          · subst hck; simp [cntHigh, moving, hp] at hc
          · exact hhi c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · intro c l hc
      by_cases hck : c = k
      · subst hck; simp [upd_same, cntLow] at hc
      · simp only [upd_ne _ _ _ _ hck] at hc
        have hne : s.g "lts" l ≠ (s.cpu k).l "ts" := fun e =>
          hck (h.win_unique hC (inCrit_of_cntLow hc) hk hc.1 (hown l e).symm)
        simp only [hg.lts, Store.set_def, hne, and_false, ↓reduceIte]
        exact hL.cntLowOK c l hc
    · intro c l hc
      by_cases hck : c = k
      · subst hck; simp [upd_same, cntHigh, moving] at hc
      · simp only [upd_ne _ _ _ _ hck] at hc
        have hne : s.g "lts" l ≠ (s.cpu k).l "ts" := fun e =>
          hck (h.win_unique hC (inCrit_of_cntHigh hc) hk hc.1 (hown l e).symm)
        simp only [hg.lts, Store.set_def, hne, and_false, ↓reduceIte]
        exact hL.cntHighOK c l hc
    · intro u hu hw
      have e : u ≠ (s.cpu k).l "ts" := fun e => hu ((s.cpu k).l "l") (hts.trans e.symm)
      have := hL.inactive u hu (fun c hc => by
        by_cases hck : c = k
        · subst hck; simp [sobjWin, hp] at hc
        · exact hw c (by simp only [upd_ne _ _ _ _ hck]; exact hc))
      simp only [Store.set_def, e, and_false, ↓reduceIte]
      simpa using this
  · intro c hck
    refine (hC c).sameB hg (by simp [Store.set_def]) (by simp [Store.set_def])
      (by simp [Store.set_def]) (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def])
      (fun hh hm => by simp [Store.set_def]; exact (hC c).mOn hh hm) (fun hh => ?_)
      (fun _ => by simp [Store.set_def])
    have hne : (s.cpu c).l "ts" ≠ (s.cpu k).l "ts" := fun e => by
      by_cases h73 : 74 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 77
      · have := ((hC c).lastOne h73).2 _ hpr
        rw [e] at this; rw [this] at hmemk; simp at hmemk
      · obtain ⟨htc, htc0⟩ := (hC c).tsActive (by omega)
        exact hck (h.sameLock hC c k (by unfold inCrit; omega) hk (hown _ (htc.trans e)))
    simp [Store.set_def, hne]


/-! ## The blocker's own links (pcs 26 and 28)

The blocker is on no list before its link: a list of an active
turnstile holds sleepers (`mem`), one of a turnstile no lock names is
empty (`inactive`, and `lastOne` for one just handed back). But the
lists of turnstile 0 (`TURNSTILE_NONE`, indices below NPRIO) no clause
of `Inv` speaks of: `inactive` asks that no lock name the turnstile,
and every idle lock names 0. Those lists are empty by `ListsOK`'s
`zero` (PLAN.md, B2's T.3b). -/

/-- A blocker before its link is on no list. -/
theorem blk_not_listed {W : Nat → List Nat} (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c))
    {k : Fin n} (hna : ¬ appended (s.cpu k))
    (hns : ¬ sleeping (s.cpu k)) (i : Nat) : k.val + 1 ∉ W i := by
  intro hm
  have hi : i = (i / NPRIO) * NPRIO + i % NPRIO := by simp only [NPRIO]; omega
  have hp : i % NPRIO < NPRIO := by simp only [NPRIO]; omega
  rw [hi] at hm
  by_cases hu0 : i / NPRIO = 0
  · rw [hu0, Nat.zero_mul, Nat.zero_add, hL.zero _ hp] at hm; simp at hm
  by_cases hn : ∃ l, s.g "lts" l = i / NPRIO
  · obtain ⟨l, hl⟩ := hn
    exact blk_not_member hL hna hns l (by rw [hl]; exact hu0) ⟨_, hp, by rw [hl]; exact hm⟩
  by_cases hw : ∃ c, sobjWin (s.cpu c) (i / NPRIO)
  · obtain ⟨c, e, hc⟩ := hw
    rcases hc with hc | hc
    · exact hn ⟨_, ((hC c).tsActive (by omega)).1.trans e⟩
    · rw [← e, ((hC c).lastOne (by omega)).2 _ hp] at hm; simp at hm
  · have := ((hL.inactive _ (fun l hl => hn ⟨l, hl⟩) (fun c hc => hw ⟨c, hc⟩)).1 _ hp).1
    rw [this] at hm; simp at hm

set_option maxHeartbeats 4000000 in
/-- The store of the blocker's link: no list holds it, so no chain
reads its link. -/
theorem step_26 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 26) : Inv (step prog s k v) := by
  have hself : (s.cpu k).l "self" = k.val + 1 := by rw [(hC k).self (by omega), h.ids k]
  have hid := h.ids k
  have hk : inCrit (s.cpu k) := by unfold inCrit; omega
  have hna : ¬ appended (s.cpu k) := by unfold appended; omega
  have hns : ¬ sleeping (s.cpu k) := by unfold sleeping; omega
  have hnl := blk_not_listed hL hC hna hns
  have honk : s.g "on" (k.val + 1) = (s.cpu k).l "l" := by
    have := (hC k).onSelf (by omega); rw [hid] at this; exact this
  step_simp hp prog_eq
  rw [hself]
  have hg : GSameB s.g (s.g.set "tnext" (k.val + 1) 0) := by
    constructor <;> intro _ <;> simp [Store.set_def]
  refine Inv.frameB h hL hC k _ _ _ hg ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · b_roles hp
  · b_lock hp
  · simp [holding, hp, upd_apply]
  · clear hnl hg hk
    b_own hp
  · exact ⟨hL.chainB hg (fun a i ha => by
        have : a ≠ k.val + 1 := fun e => hnl i (e ▸ ha)
        simp [Store.set_def, this]),
      hL.mirrorB (fun _ _ _ => by simp [Store.set_def]) (by b_keep hp [prevStale]),
      hL.memPriB hg (fun _ _ _ _ => by simp [Store.set_def]) (by b_keep hp [priStale]),
      hL.memOnB hg (fun _ _ _ _ => by simp [Store.set_def]),
      hL.onMemB hg (fun τ hne => absurd (by simp [Store.set_def]) hne)
        (fun _ => by simp [Store.set_def]) (by b_keep hp [unlinked, moving])
        (by b_keep hp [enrolling]) (by b_keep hp [priStale]),
      (hL.cntOKB hg (fun _ => by simp [Store.set_def]) (by b_same hp [cntLow])
          (by b_same hp [cntHigh, moving])).1,
      (hL.cntOKB hg (fun _ => by simp [Store.set_def]) (by b_same hp [cntLow])
          (by b_same hp [cntHigh, moving])).2.1,
      (hL.cntOKB hg (fun _ => by simp [Store.set_def]) (by b_same hp [cntLow])
          (by b_same hp [cntHigh, moving])).2.2,
      hL.sobjOKB hg (fun _ => by simp [Store.set_def]) (by b_keep hp [sobjWin]),
      hL.inactiveB hg (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
          (by b_keep hp [sobjWin]),
      (hL.deadB hg (by b_rolesB hp) (by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (by simp [Store.set_def])).1,
      (hL.deadB hg (by b_rolesB hp) (by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (by simp [Store.set_def])).2⟩
  · intro c hck
    have hck' : (c : Nat) ≠ k := fun e => hck (Fin.ext e)
    have htk : ((60 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 70) ∨
        (98 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 122)) → (s.cpu c).l "t" ≠ k.val + 1 :=
      blk_not_t hL hC hna hns c (fun hh e => by
        rw [honk] at e
        exact hck (h.sameLock hC c k (by unfold inCrit; omega) hk e.symm))
    exact (hC c).sameB hg (by simp [Store.set_def]) (by simp [Store.set_def])
      (by simp [Store.set_def, h.ids c, hck']) (by simp [Store.set_def])
      (fun hh => by simp [Store.set_def, htk hh]) (fun _ => by simp [Store.set_def])
      (fun hh hm => by simp [Store.set_def]; exact (hC c).mOn hh hm)
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])

set_option maxHeartbeats 4000000 in
/-- The store of the blocker's back link: no list holds it, so no
mirror reads it. -/
theorem step_28 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 28) : Inv (step prog s k v) := by
  have hself : (s.cpu k).l "self" = k.val + 1 := by rw [(hC k).self (by omega), h.ids k]
  have hid := h.ids k
  have hk : inCrit (s.cpu k) := by unfold inCrit; omega
  have hna : ¬ appended (s.cpu k) := by unfold appended; omega
  have hns : ¬ sleeping (s.cpu k) := by unfold sleeping; omega
  have hnl := blk_not_listed hL hC hna hns
  have honk : s.g "on" (k.val + 1) = (s.cpu k).l "l" := by
    have := (hC k).onSelf (by omega); rw [hid] at this; exact this
  step_simp hp prog_eq
  rw [hself]
  have hg : GSameB s.g (s.g.set "tprev" (k.val + 1) ((s.cpu k).l "tl")) := by
    constructor <;> intro _ <;> simp [Store.set_def]
  refine Inv.frameB h hL hC k _ _ _ hg ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · b_roles hp
  · b_lock hp
  · simp [holding, hp, upd_apply]
  · clear hnl hg hk
    b_own hp
  · exact ⟨hL.chainB hg (fun _ _ _ => by simp [Store.set_def]),
      hL.mirrorB (fun b i hb => by
        have : b ≠ k.val + 1 := fun e => hnl i (e ▸ hb)
        simp [Store.set_def, this]) (by b_keep hp [prevStale]),
      hL.memPriB hg (fun _ _ _ _ => by simp [Store.set_def]) (by b_keep hp [priStale]),
      hL.memOnB hg (fun _ _ _ _ => by simp [Store.set_def]),
      hL.onMemB hg (fun τ hne => absurd (by simp [Store.set_def]) hne)
        (fun _ => by simp [Store.set_def]) (by b_keep hp [unlinked, moving])
        (by b_keep hp [enrolling]) (by b_keep hp [priStale]),
      (hL.cntOKB hg (fun _ => by simp [Store.set_def]) (by b_same hp [cntLow])
          (by b_same hp [cntHigh, moving])).1,
      (hL.cntOKB hg (fun _ => by simp [Store.set_def]) (by b_same hp [cntLow])
          (by b_same hp [cntHigh, moving])).2.1,
      (hL.cntOKB hg (fun _ => by simp [Store.set_def]) (by b_same hp [cntLow])
          (by b_same hp [cntHigh, moving])).2.2,
      hL.sobjOKB hg (fun _ => by simp [Store.set_def]) (by b_keep hp [sobjWin]),
      hL.inactiveB hg (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
          (by b_keep hp [sobjWin]),
      (hL.deadB hg (by b_rolesB hp) (by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (by simp [Store.set_def])).1,
      (hL.deadB hg (by b_rolesB hp) (by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (by simp [Store.set_def])).2⟩
  · intro c hck
    have hck' : (c : Nat) ≠ k := fun e => hck (Fin.ext e)
    have htk : ((60 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 70) ∨
        (98 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 122)) → (s.cpu c).l "t" ≠ k.val + 1 :=
      blk_not_t hL hC hna hns c (fun hh e => by
        rw [honk] at e
        exact hck (h.sameLock hC c k (by unfold inCrit; omega) hk e.symm))
    exact (hC c).sameB hg (by simp [Store.set_def]) (by simp [Store.set_def])
      (by simp [Store.set_def]) (by simp [Store.set_def, h.ids c, hck'])
      (fun hh => by simp [Store.set_def, htk hh]) (fun _ => by simp [Store.set_def])
      (fun hh hm => by simp [Store.set_def]; exact (hC c).mOn hh hm)
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])

/-! No `sorry` beneath the steps. -/

/-- info: 'Concurrency.Turnstile2.step_17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_17

/-- info: 'Concurrency.Turnstile2.step_24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_24

/-- info: 'Concurrency.Turnstile2.step_38' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_38

/-- info: 'Concurrency.Turnstile2.step_34' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_34

/-- info: 'Concurrency.Turnstile2.step_36' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_36

/-- info: 'Concurrency.Turnstile2.step_26' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_26

/-- info: 'Concurrency.Turnstile2.step_28' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_28

end Concurrency.Turnstile2
