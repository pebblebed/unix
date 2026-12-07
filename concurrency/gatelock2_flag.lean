-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock2_lists

/-!
# concurrency/gatelock2_flag.lean

The lock's `waiters` flag past the fast path, of
concurrency/gatelock2.lean's listing, on every state reached on at
most `MAX_CPUS = 8` CPUs under SC. This is
concurrency/gatelock_flag.lean at this listing's pcs, with the
release that has lost the gate's retake.

* `waiters_flagged`: while a thread is enrolled on a lock
  (`on[τ] = l ≠ 0`), `waiters[l] = 1`.
* `flag_while_lends`: while a lock's record lends (`inh[l] ≠ 0`),
  `waiters[l] = 1`.

The gate changes nothing of it: the flag is set under the lock's
chain before the gate's second compare-and-swap, and cleared only
by a release under that chain, as before. What the gate adds to the
release's fast path, a second look at the flag after the gate is
freed, reads the flag and writes none.

The release that loses the retake (313 to 460) writes records as an
enroller's walk does, and the invariant says of its walk what it
says of the enroller's (`tsX`, `hopFlag`, `walk_ts`). Three things
are its own:

* Before its first hop it lends at its own lock, whose flag no
  enroller of its own set. It read the lock's turnstile under the
  lock's chain and found one, so the flag is set (`twFlag`), and it
  stays set through the walk (`relFlag`): only a release under that
  chain, or the lock's retirement, clears it.
* It leaves with `more = 1` (`more1` on 315 to 460), so the wake's
  end, which it shares with the popping release, clears no flag.
* Its walk leaves the local `ts` at the last lock it lent at, not
  at its own lock. The wake's end reads `inh[ts]` (548): in the
  losing release that read is of another lock's record, and decides
  nothing, `more` being 1 already. So `tsRel` is stated outside the
  walk only, and `tsEnd` and `iRead` under `more = 0`. THIS IS A
  FACT OF THE LISTING worth a reader's eye: the model's locals are
  one frame, where C's `ts` would be the callee's own.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Concurrency.GateLock2
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS BLOCKED RUNNING RUNNABLE)

variable {n : Nat} {s : Sys n} {s2 : Sys (n + n)}

/-- Boolean mirror of `hopOldP`. -/
def hopOldB (p : Nat) : Bool :=
  p == 240 || rg 101 108 p || rg 113 179 p || p == 459 || rg 320 327 p || rg 332 398 p

theorem hopOldB_true {p : Nat} : hopOldB p = true ↔ hopOldP p := by
  simp only [hopOldB, hopOldP, rg, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc]

/-- Any instruction except `.switch` and `.ctxinit` executes via `execInstr`. -/
def execOK : Instr → Bool
  | .switch _ _ => false
  | .ctxinit _ _ => false
  | _ => true

theorem step_execOK {ins : Instr} {k : Fin n} {v : Nat}
    (hi : prog[(s.cpu k).pc]? = some ins) (he : execOK ins = true) :
    step prog s k v =
      let r := execInstr s.g (s.cpu k) v ins
      { g := r.1, cpu := upd s.cpu k r.2, ctx := s.ctx } := by
  cases ins <;> simp [step, hi, execOK] at he ⊢

/-- The per-CPU clauses of the flag invariant. -/
structure FlagCpu (g : Store) (c : Cpu) : Prop where
  /-- The record's index is the lock: own lock in block/release, walked lock `x` in walk. -/
  tsBlk : (59 ≤ c.pc ∧ c.pc ≤ 67) → c.l "ts" = c.l "l"
  tsX : ((127 ≤ c.pc ∧ c.pc ≤ 175) ∨ (346 ≤ c.pc ∧ c.pc ≤ 394)) → c.l "ts" = c.l "x"
  /-- In the release, outside the losing release's walk. -/
  tsRel : ((297 ≤ c.pc ∧ c.pc ≤ 319) ∨ (461 ≤ c.pc ∧ c.pc ≤ 547)) → c.l "ts" = c.l "l"
  /-- Sleepers remain: the wake said so, or the release lost the
  gate's retake (`315..460`) and clears nothing. -/
  more1 : ((506 ≤ c.pc ∧ c.pc ≤ 539) ∨ (315 ≤ c.pc ∧ c.pc ≤ 460)) → c.l "more" = 1
  /-- The lock names no turnstile: none was found, or the clear is about to be made. -/
  ltsZ : ((463 ≤ c.pc ∧ c.pc ≤ 467) ∨ c.pc = 553) → g "lts" (c.l "l") = 0
  moreZ : (548 ≤ c.pc ∧ c.pc ≤ 552) → c.l "more" = 0 → g "lts" (c.l "l") = 0
  /-- The record as the wake's end read it. -/
  iRead : c.pc = 549 → c.l "more" = 0 → c.l "i" = g "inh" (c.l "l")
  inhZ : (551 ≤ c.pc ∧ c.pc ≤ 552) → c.l "more" = 0 → g "inh" (c.l "l") = 0
  inhZ1 : c.pc = 553 → g "inh" (c.l "l") = 0
  /-- A lock the walk has hopped to (`ch ≠ 0`) is flagged. -/
  hopFlag : hopOldP c.pc → c.l "ch" ≠ 0 → g "waiters" (c.l "x") = 1
  /-- Right before `retire` clears `waiters[rl]` (592), `inh[rl]` was just cleared (591). -/
  retInhZ : c.pc = 592 → g "inh" (c.l "rl") = 0
  /-- At the wake's end the record read is the lock's unless the
  release lost the retake: its walk leaves `ts` at the last lock it
  lent at, and `more` at 1, so what it reads there decides nothing. -/
  tsEnd : c.pc = 548 → c.l "more" = 0 → c.l "ts" = c.l "l"
  /-- The losing release found its lock's turnstile under the lock's
  chain, so the flag is set, and stays set through its walk. -/
  twFlag : (314 ≤ c.pc ∧ c.pc ≤ 315) → c.l "tw" ≠ 0 → g "waiters" (c.l "l") = 1
  relFlag : (317 ≤ c.pc ∧ c.pc ≤ 459) → g "waiters" (c.l "l") = 1

/-- **The flag's invariant.** -/
structure FInv (s : Sys n) : Prop where
  wf : ∀ l, s.g "lts" l ≠ 0 → s.g "waiters" l = 1
  lf : ∀ l, s.g "inh" l ≠ 0 → s.g "waiters" l = 1
  cpu : ∀ c, FlagCpu s.g (s.cpu c)

/-! ## `WaitersFlagged` from the current state (`FInv` + `Inv` + `Rel` + `Turnstile2.Inv`) -/

/-- While a thread is enrolled on a lock, the lock's flag is set. -/
def WaitersFlagged (s : Sys n) : Prop :=
  ∀ τ l, s.g "on" τ = l → l ≠ 0 → s.g "waiters" l = 1

/-- While a lock's record lends, the lock's flag is set. -/
def FlagWhileLends (s : Sys n) : Prop :=
  ∀ l, s.g "inh" l ≠ 0 → s.g "waiters" l = 1

set_option maxRecDepth 100000 in
theorem phiA_enrol : ∀ p, p < 598 → ((18 ≤ phiA p ∧ phiA p ≤ 30) ∨ phiA p = 32) →
    57 ≤ p ∧ p ≤ 93 := by
  decide +kernel

theorem phiA_big {p : Nat} (h : 598 ≤ p) : phiA p = 3 := by
  simp only [phiA]
  repeat (first | rfl | (rw [ite_eq_right (fun hc => by omega)]))

/-- `WaitersFlagged` holds of any state satisfying `Inv`, `Turnstile2.Inv`, `Rel`, and `FInv`. -/
theorem waiters_flagged_of (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hR : Rel s s2) (hF : FInv s) : WaitersFlagged s := by
  intro τ l hon hl0
  subst hon
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hon2 : s2.g "on" τ = s.g "on" τ := hR.mem.lw "on" (by decide) τ
  have hlts : ∀ l, s2.g "lts" l = s.g "lts" l := hR.mem.lw "lts" (by decide)
  by_cases hu : ∃ c, Concurrency.Turnstile2.unlinked (s2.cpu c) τ
  · obtain ⟨c, ht, hc⟩ := hu
    have key : s2.g "lts" ((s2.cpu c).l "l") ≠ 0 ∧ s2.g "on" τ = (s2.cpu c).l "l" := by
      rcases hc with hc | hc | hc
      · obtain ⟨a, b⟩ := (hC2 c).tsActive (Or.inr (Or.inl (by omega)))
        exact ⟨by rw [a]; exact b, by rw [← ht]; exact (hC2 c).onPop (Or.inl hc)⟩
      · obtain ⟨a, b⟩ := (hC2 c).tsActive (Or.inr (Or.inl (by omega)))
        exact ⟨by rw [a]; exact b, by rw [← ht]; exact (hC2 c).onPop (Or.inr hc)⟩
      · unfold Concurrency.Turnstile2.moving at hc
        obtain ⟨a, b⟩ := (hC2 c).tsActive (Or.inr (Or.inr (Or.inr (by omega))))
        exact ⟨by rw [a]; exact b, by rw [← ht]; exact ((hC2 c).onT (by omega)).1⟩
    rw [← hon2, key.2]
    exact hF.wf _ (by rw [← hlts]; exact key.1)
  · by_cases he : ∃ c, Concurrency.Turnstile2.enrolling (s2.cpu c) τ
    · obtain ⟨c, hs, hc⟩ := he
      rcases agent_cases c with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hC := hR.cpu j
        rw [hC.apc] at hc
        have hpj : 57 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 93 := by
          by_cases hN : (s.cpu j).pc < 598
          · exact phiA_enrol _ hN hc
          · rw [phiA_big (by omega)] at hc; omega
        have hpa : 18 ≤ (s2.cpu (aI j)).pc ∧ (s2.cpu (aI j)).pc ≤ 32 := by rw [hC.apc]; omega
        have hself := (hC2 (aI j)).self (by omega)
        have hons := (hC2 (aI j)).onSelf (by omega)
        have hl : (s2.cpu (aI j)).l "l" = (s.cpu j).l "l" := by
          simpa [ρa] using hC.la "l" (by simp [tracked, trA, lA, rg]; omega)
        rw [← hon2, ← hs, hself, hons, hl]
        exact (hI.cpu j).flagOuter (Or.inr (by omega))
      · have := phiM_range (s.cpu j).pc
        rw [(hR.cpu j).mpc] at hc; omega
    · have hne : s2.g "on" τ ≠ 0 := by rw [hon2]; exact hl0
      obtain ⟨a, -, -⟩ := hL.onMem τ hne (fun c hc => hu ⟨c, hc⟩) (fun c hc => he ⟨c, hc⟩)
      rw [hon2, hlts] at a
      exact hF.wf _ a

/-! ## The table -/

def hopStay (p q : Nat) (d : Option String) : Bool :=
  !hopOldB q || (hopOldB p && d != some "x" && d != some "ch")

/-- An instruction that writes none of `lts`, `waiters`, `inh` and brings its CPU
into no `FlagCpu` range nor modifies a tracked local. -/
def fOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && ins.keepsW "lts" && ins.keepsW "waiters" && ins.keepsW "inh" &&
  (ins.nextPcs p).all fun q =>
    stayOK (rg 59 67) ["ts", "l"] p q ins.def? &&
    stayOK (fun p => rg 127 175 p || rg 346 394 p) ["ts", "x"] p q ins.def? &&
    stayOK (fun p => rg 297 319 p || rg 461 547 p) ["ts", "l"] p q ins.def? &&
    stayOK (fun p => rg 506 539 p || rg 315 460 p) ["more"] p q ins.def? &&
    stayOK (fun p => rg 463 467 p || p == 553) ["l"] p q ins.def? &&
    stayOK (rg 548 552) ["more", "l"] p q ins.def? &&
    stayOK (fun p => p == 549) ["i", "l", "more"] p q ins.def? &&
    stayOK (rg 551 552) ["more", "l"] p q ins.def? &&
    stayOK (fun p => p == 553) ["l"] p q ins.def? &&
    hopStay p q ins.def? &&
    stayOK (fun p => p == 592) ["rl"] p q ins.def? &&
    stayOK (fun p => p == 548) ["ts", "l", "more"] p q ins.def? &&
    stayOK (rg 314 315) ["tw", "l"] p q ins.def? &&
    stayOK (rg 317 459) ["l"] p q ins.def?

def fPcs : List Nat :=
  [47, 58, 65, 84, 100, 112, 126, 136, 152, 165, 239, 296, 303, 313, 314, 315, 319, 331,
   345, 355, 371, 384, 458, 460, 462, 467, 488, 505, 529, 547, 548, 549, 550, 552, 553,
   591, 592]

set_option maxRecDepth 100000 in
theorem tblF : allPcs progL.1 598 (fun p => fPcs.contains p) fOK = true := by
  decide +kernel

/-- A CPU's clauses across its own step that passes the table check. -/
theorem FlagCpu.keep {g : Store} {c c' : Cpu} {d : Option String} (h : FlagCpu g c)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (hk : (stayOK (rg 59 67) ["ts", "l"] c.pc c'.pc d &&
      stayOK (fun p => rg 127 175 p || rg 346 394 p) ["ts", "x"] c.pc c'.pc d &&
      stayOK (fun p => rg 297 319 p || rg 461 547 p) ["ts", "l"] c.pc c'.pc d &&
      stayOK (fun p => rg 506 539 p || rg 315 460 p) ["more"] c.pc c'.pc d &&
      stayOK (fun p => rg 463 467 p || p == 553) ["l"] c.pc c'.pc d &&
      stayOK (rg 548 552) ["more", "l"] c.pc c'.pc d &&
      stayOK (fun p => p == 549) ["i", "l", "more"] c.pc c'.pc d &&
      stayOK (rg 551 552) ["more", "l"] c.pc c'.pc d &&
      stayOK (fun p => p == 553) ["l"] c.pc c'.pc d &&
      hopStay c.pc c'.pc d &&
      stayOK (fun p => p == 592) ["rl"] c.pc c'.pc d &&
      stayOK (fun p => p == 548) ["ts", "l", "more"] c.pc c'.pc d &&
      stayOK (rg 314 315) ["tw", "l"] c.pc c'.pc d &&
      stayOK (rg 317 459) ["l"] c.pc c'.pc d) = true) :
    FlagCpu g c' := by
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩, k11⟩, k12⟩, k13⟩, k14⟩ := hk
  refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq hm => ?_,
    fun hq hm => ?_, fun hq hm => ?_, fun hq => ?_, fun hh hne => ?_, fun hq => ?_,
    fun hq hm => ?_, fun hq hm => ?_, fun hq => ?_⟩
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 59 67) k1 (by simpa [rg] using hq)
    rw [hl _ (a2 "ts" (by simp)), hl _ (a2 "l" (by simp))]; exact h.tsBlk (by simpa [rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => rg 127 175 p || rg 346 394 p) k2
      (by simpa [rg] using hq)
    rw [hl _ (a2 "ts" (by simp)), hl _ (a2 "x" (by simp))]; exact h.tsX (by simpa [rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => rg 297 319 p || rg 461 547 p) k3
      (by simpa [rg] using hq)
    rw [hl _ (a2 "ts" (by simp)), hl _ (a2 "l" (by simp))]; exact h.tsRel (by simpa [rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => rg 506 539 p || rg 315 460 p) k4
      (by simpa [rg] using hq)
    rw [hl _ (a2 "more" (by simp))]; exact h.more1 (by simpa [rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => rg 463 467 p || p == 553) k5
      (by simpa [rg] using hq)
    rw [hl _ (a2 "l" (by simp))]; exact h.ltsZ (by simpa [rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 548 552) k6 (by simpa [rg] using hq)
    rw [hl _ (a2 "more" (by simp))] at hm
    rw [hl _ (a2 "l" (by simp))]; exact h.moreZ (by simpa [rg] using a1) hm
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 549) k7 (by simpa using hq)
    rw [hl _ (a2 "more" (by simp))] at hm
    rw [hl _ (a2 "i" (by simp)), hl _ (a2 "l" (by simp))]; exact h.iRead (by simpa using a1) hm
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 551 552) k8 (by simpa [rg] using hq)
    rw [hl _ (a2 "more" (by simp))] at hm
    rw [hl _ (a2 "l" (by simp))]; exact h.inhZ (by simpa [rg] using a1) hm
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 553) k9 (by simpa using hq)
    rw [hl _ (a2 "l" (by simp))]; exact h.inhZ1 (by simpa using a1)
  · simp only [hopStay, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, bne_iff_ne,
      ne_eq] at k10
    rcases k10 with k10 | ⟨⟨b1, b2⟩, b3⟩
    · rw [hopOldB_true.2 hh] at k10; exact absurd k10 (by simp)
    · rw [hl _ b3] at hne
      rw [hl _ b2]; exact h.hopFlag (hopOldB_true.1 b1) hne
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 592) k11 (by simpa using hq)
    rw [hl _ (a2 "rl" (by simp))]; exact h.retInhZ (by simpa using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 548) k12 (by simpa using hq)
    rw [hl _ (a2 "more" (by simp))] at hm
    rw [hl _ (a2 "ts" (by simp)), hl _ (a2 "l" (by simp))]; exact h.tsEnd (by simpa using a1) hm
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 314 315) k13 (by simpa [rg] using hq)
    rw [hl _ (a2 "tw" (by simp))] at hm
    rw [hl _ (a2 "l" (by simp))]; exact h.twFlag (by simpa [rg] using a1) hm
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 317 459) k14 (by simpa [rg] using hq)
    rw [hl _ (a2 "l" (by simp))]; exact h.relFlag (by simpa [rg] using a1)

/-- A CPU's clauses across another's write. -/
theorem FlagCpu.frame {g g' : Store} {c : Cpu} (h : FlagCpu g c)
    (hL : relP c.pc → g' "lts" (c.l "l") = g "lts" (c.l "l") ∨ g' "lts" (c.l "l") = 0)
    (hI : relP c.pc → g' "inh" (c.l "l") = g "inh" (c.l "l"))
    (hW : hopOldP c.pc → c.l "ch" ≠ 0 →
      g' "waiters" (c.l "x") = g "waiters" (c.l "x") ∨ g' "waiters" (c.l "x") = 1)
    (hWL : (314 ≤ c.pc ∧ c.pc ≤ 459) →
      g' "waiters" (c.l "l") = g "waiters" (c.l "l") ∨ g' "waiters" (c.l "l") = 1)
    (hR : c.pc = 592 → g' "inh" (c.l "rl") = g "inh" (c.l "rl") ∨ g' "inh" (c.l "rl") = 0) :
    FlagCpu g' c where
  tsBlk := h.tsBlk
  tsX := h.tsX
  tsRel := h.tsRel
  more1 := h.more1
  ltsZ := fun hp => by
    rcases hL (by unfold relP; omega) with e | e
    · rw [e]; exact h.ltsZ hp
    · exact e
  moreZ := fun hp hm => by
    rcases hL (by unfold relP; omega) with e | e
    · rw [e]; exact h.moreZ hp hm
    · exact e
  iRead := fun hp hm => by rw [hI (by unfold relP; omega)]; exact h.iRead hp hm
  inhZ := fun hp hm => by rw [hI (by unfold relP; omega)]; exact h.inhZ hp hm
  inhZ1 := fun hp => by rw [hI (by unfold relP; omega)]; exact h.inhZ1 hp
  hopFlag := fun hh hne => by
    rcases hW hh hne with e | e
    · rw [e]; exact h.hopFlag hh hne
    · exact e
  retInhZ := fun hp => by
    rcases hR hp with e | e
    · rw [e]; exact h.retInhZ hp
    · exact e
  tsEnd := h.tsEnd
  twFlag := fun hp ht => by
    rcases hWL (by omega) with e | e
    · rw [e]; exact h.twFlag hp ht
    · exact e
  relFlag := fun hp => by
    rcases hWL (by omega) with e | e
    · rw [e]; exact h.relFlag hp
    · exact e

theorem FlagCpu.congr {g g' : Store} {c : Cpu} (h : FlagCpu g c) (h1 : g' "lts" = g "lts")
    (h2 : g' "waiters" = g "waiters") (h3 : g' "inh" = g "inh") : FlagCpu g' c :=
  h.frame (fun _ => Or.inl (by rw [h1])) (fun _ => by rw [h3])
    (fun _ _ => Or.inl (by rw [h2])) (fun _ => Or.inl (by rw [h2])) (fun _ => Or.inl (by rw [h3]))

theorem FInv.mk' (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (hwf : ∀ l, g' "lts" l ≠ 0 → g' "waiters" l = 1)
    (hlf : ∀ l, g' "inh" l ≠ 0 → g' "waiters" l = 1)
    (hk : FlagCpu g' c') (ho : ∀ c, c ≠ k → FlagCpu g' (s.cpu c)) :
    FInv { g := g', cpu := upd s.cpu k c', ctx := ctx } where
  wf := hwf
  lf := hlf
  cpu c := by
    show FlagCpu g' (upd s.cpu k c' c)
    by_cases e : c = k
    · subst e; rw [upd_same]; exact hk
    · rw [upd_ne _ _ _ _ e]; exact ho c e

theorem FInv.loc (hF : FInv s) (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (h1 : g' "lts" = s.g "lts") (h2 : g' "waiters" = s.g "waiters") (h3 : g' "inh" = s.g "inh")
    (hk : FlagCpu g' c') : FInv { g := g', cpu := upd s.cpu k c', ctx := ctx } :=
  FInv.mk' k (fun l => by rw [h1, h2]; exact hF.wf l) (fun l => by rw [h3, h2]; exact hF.lf l) hk
    (fun c _ => (hF.cpu c).congr h1 h2 h3)

theorem neutral_f {k : Fin n} {v : Nat} {ins : Instr} (hF : FInv s)
    (hi : prog[(s.cpu k).pc]? = some ins) (hx : fOK (s.cpu k).pc ins = true) :
    FInv (step prog s k v) := by
  simp only [fOK, Bool.and_eq_true, List.all_eq_true] at hx
  obtain ⟨⟨⟨⟨he, k1⟩, k2⟩, k3⟩, hq⟩ := hx
  rw [step_execOK hi he]
  have hq' := hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
  exact hF.loc k (exec_keepsW k1 _ _ _) (exec_keepsW k2 _ _ _) (exec_keepsW k3 _ _ _)
    (((hF.cpu k).congr (exec_keepsW k1 _ _ _) (exec_keepsW k2 _ _ _) (exec_keepsW k3 _ _ _)).keep
      (exec_frame _ _ _ _) (by simpa only [Bool.and_eq_true] using hq'))

/-! ## Helpers for chain exclusion & live-vs-dead exclusion -/

/-- Two distinct CPUs holding the chains of locks `y` and `y'` must hold distinct locks. -/
theorem lock_ne_of_chain (h : Inv s) {c k : Fin n} (hck : c ≠ k) {y y' : Nat}
    (hc : Holds (s.cpu c) (s.g "cls" y + 1)) (hk : Holds (s.cpu k) (s.g "cls" y' + 1)) :
    y ≠ y' :=
  fun e => hck (h.chains.one c k _ hc (e ▸ hk))

theorem relHolds (h : Inv s) {c : Fin n} (hp : relP (s.cpu c).pc) :
    Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "l") + 1) :=
  Or.inl ⟨Or.inr hp, ((h.cpu c).ocK (Or.inr (by unfold relP at hp; omega))).symm⟩

theorem outHolds (h : Inv s) {c : Fin n} (hp : outerP (s.cpu c).pc) :
    Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "l") + 1) :=
  Or.inl ⟨Or.inl hp, ((h.cpu c).ocK (Or.inl (by unfold outerP at hp; omega))).symm⟩

theorem hopHolds (hK : Claim s) {c : Fin n} (hh : hopOldP (s.cpu c).pc)
    (hne : (s.cpu c).l "ch" ≠ 0) :
    Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "x") + 1) :=
  Or.inr (Or.inr ⟨hh, hne, ((hK.cpu c).standK hh hne).1.symm⟩)

/-- A live lock (`gets[y] % 2 = 0`) cannot equal a retiring dead lock (`pc = 592`). -/
theorem live_ne_ret (h : Inv s) {c : Fin n} (h592 : (s.cpu c).pc = 592) {y : Nat}
    (hal : s.g "gets" y % 2 = 0) : (s.cpu c).l "rl" ≠ y := by
  have hdead := ((h.cpu c).retB (by omega)).1
  intro e; rw [e] at hdead; omega

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

set_option hygiene false in
macro "fk " hp:ident : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (first
    | (intro hq; dsimp only at hq; omega)
    | (intro hh; unfold hopOldP at hh; dsimp only at hh; omega)
    | (intro hq
       have hf := (hF.cpu k).tsBlk (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hF.cpu k).tsX (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hF.cpu k).tsRel (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hF.cpu k).more1 (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hF.cpu k).ltsZ (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq hm
       have hf := (hF.cpu k).moreZ (by dsimp only at hq; omega)
         (by first | (simp [upd_apply] at hm; done) | simpa [upd_apply] using hm)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq hm
       have hf := (hF.cpu k).iRead (by dsimp only at hq; omega)
         (by first | (simp [upd_apply] at hm; done) | simpa [upd_apply] using hm)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq hm
       have hf := (hF.cpu k).inhZ (by dsimp only at hq; omega)
         (by first | (simp [upd_apply] at hm; done) | simpa [upd_apply] using hm)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hF.cpu k).inhZ1 (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hh hne
       have hf := (hF.cpu k).hopFlag (by unfold hopOldP at hh ⊢; dsimp only at hh; omega)
         (by simpa [upd_apply] using hne)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hF.cpu k).retInhZ (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq hm
       have hf := (hF.cpu k).tsEnd (by dsimp only at hq; omega)
         (by first | (simp [upd_apply] at hm; done) | simpa [upd_apply] using hm)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq hm
       have hf := (hF.cpu k).twFlag (by dsimp only at hq; omega)
         (by first | (simp [upd_apply] at hm; done) | simpa [upd_apply] using hm)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hF.cpu k).relFlag (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf))))

set_option hygiene false in
macro "floc " hp:ident : tactic => `(tactic| (
  step_simp $hp prog_eq
  refine hF.loc k rfl rfl rfl ?_
  fk $hp))

/-! ## The hand cases -/

theorem f_58 (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 58) :
    FInv (step prog s k v) := by
  floc hp; intro _; simp [upd_apply]

theorem f_126 (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 126) :
    FInv (step prog s k v) := by
  floc hp; intro _; simp [upd_apply]

theorem f_296 (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 296) :
    FInv (step prog s k v) := by
  floc hp; intro _; simp [upd_apply]

theorem f_100 (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 100) :
    FInv (step prog s k v) := by
  floc hp; intro _ hne; exact absurd (by simp [upd_apply]) hne

theorem f_112 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 112) :
    FInv (step prog s k v) :=
  ((h.cpu k).dead (by omega)).elim

theorem f_345 (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 345) :
    FInv (step prog s k v) := by
  floc hp

theorem f_319 (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 319) :
    FInv (step prog s k v) := by
  floc hp

theorem f_331 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 331) :
    FInv (step prog s k v) :=
  ((h.cpu k).dead (by omega)).elim

/-- The losing release reads its lock's turnstile under the lock's
chain: one found means the flag is set. -/
theorem f_313 (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 313) :
    FInv (step prog s k v) := by
  have hw := hF.wf ((s.cpu k).l "l")
  floc hp
  intro _ ht; exact hw (by simpa [upd_apply] using ht)

theorem f_314 (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 314) :
    FInv (step prog s k v) := by
  floc hp

theorem f_315 (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 315) :
    FInv (step prog s k v) := by
  have hw := (hF.cpu k).twFlag (by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine hF.loc k rfl rfl rfl ?_
    fk hp
  · refine hF.loc k rfl rfl rfl ?_
    fk hp
    intro _; exact hw (by simpa using hc)

/-- The losing release's walk is over: `more` is 1, so the wake's
end reads its record and clears nothing. -/
theorem f_460 (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 460) :
    FInv (step prog s k v) := by
  have hm := (hF.cpu k).more1 (by omega)
  floc hp
  all_goals (intro _ hm0; dsimp only at hm0; omega)

theorem f_505 (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 505) :
    FInv (step prog s k v) := by
  floc hp

theorem f_239 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2)
    (hK : Claim s) (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 239) :
    FInv (step prog s k v) := by
  have hfl : s.g "waiters" ((s.cpu k).l "l2") = 1 :=
    waiters_flagged_of h hT hR hF _ _ ((hK.cpu k).passK (by omega)).1
      ((h.cpu k).l2Pos (by omega))
  floc hp
  intro _ _; simpa [upd_apply] using hfl

theorem f_458 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2)
    (hK : Claim s) (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 458) :
    FInv (step prog s k v) := by
  have hfl : s.g "waiters" ((s.cpu k).l "l2") = 1 :=
    waiters_flagged_of h hT hR hF _ _ ((hK.cpu k).passK (by omega)).1
      ((h.cpu k).l2Pos (by omega))
  floc hp
  intro _ _; simpa [upd_apply] using hfl

theorem f_462 (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hF : FInv s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 462) : FInv (step prog s k v) := by
  have hC := hR.cpu k
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hp2 : (s2.cpu (aI k)).pc = 50 := by rw [hC.apc, hp]; rfl
  have hl : (s2.cpu (aI k)).l "l" = (s.cpu k).l "l" := by
    simpa [ρa] using hC.la "l" (by rw [hp]; decide)
  have htq : (s2.cpu (aI k)).l "ts" = (s.cpu k).l "tq" := by
    simpa [ρa] using hC.la "tq" (by rw [hp]; decide)
  have hld := (hC2 (aI k)).tsLoaded (Or.inr hp2)
  rw [hl, htq, hR.mem.lw "lts" (by decide)] at hld
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine hF.loc k rfl rfl rfl ?_
    fk hp
    intro _; rw [hld]; simpa using hc
  · refine hF.loc k rfl rfl rfl ?_
    fk hp

theorem f_467 (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 467) :
    FInv (step prog s k v) := by
  have hts := (hF.cpu k).tsRel (by omega)
  floc hp
  · intro _ _; exact (hF.cpu k).ltsZ (Or.inl (by omega))
  · intro _ _; exact hts

theorem f_547 (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hF : FInv s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 547) : FInv (step prog s k v) := by
  have hC := hR.cpu k
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hp2 : (s2.cpu (aI k)).pc = 92 := by rw [hC.apc, hp]; rfl
  have hl : (s2.cpu (aI k)).l "l" = (s.cpu k).l "l" := by
    simpa [ρa] using hC.la "l" (by rw [hp]; decide)
  have hm : (s2.cpu (aI k)).l "more" = (s.cpu k).l "more" := by
    simpa [ρa] using hC.la "more" (by rw [hp]; decide)
  have h91 := (hC2 (aI k)).more91 hp2
  rw [hl, hm, hR.mem.lw "lts" (by decide)] at h91
  have hts := (hF.cpu k).tsRel (by omega)
  step_simp hp prog_eq
  by_cases hc : s.g "state" ((s.cpu k).l "t") = 0
  · simp only [hc, ↓reduceIte]
    refine hF.loc k (by funext x; simp [Store.set_def]) (by funext x; simp [Store.set_def])
      (by funext x; simp [Store.set_def]) ?_
    fk hp
    · intro _ hm0; simpa [Store.set_def] using h91.1 (by simpa [upd_apply] using hm0)
    · intro _ _; simpa [upd_apply] using hts
  · simp only [hc, ↓reduceIte]
    refine hF.loc k rfl rfl rfl ?_
    fk hp
    · intro _ hm0; exact h91.1 (by simpa [upd_apply] using hm0)
    · intro _ _; exact hts

theorem f_548 (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 548) :
    FInv (step prog s k v) := by
  have hts := (hF.cpu k).tsEnd hp
  floc hp; intro _ hm; simp [upd_apply, hts (by simpa [upd_apply] using hm)]

theorem f_549 (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 549) :
    FInv (step prog s k v) := by
  have hi := (hF.cpu k).iRead hp
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine hF.loc k rfl rfl rfl ?_
    fk hp
  · refine hF.loc k rfl rfl rfl ?_
    fk hp
    intro _ hm; rw [← hi (by simpa [upd_apply] using hm)]; simpa using hc

theorem f_550 (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 550) :
    FInv (step prog s k v) := by
  floc hp
  all_goals (intro _ hm; simp [upd_apply] at hm)

theorem f_552 (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 552) :
    FInv (step prog s k v) := by
  have h1 := (hF.cpu k).moreZ (by omega)
  have h2' := (hF.cpu k).inhZ (by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · have hm : (s.cpu k).l "more" = 0 := by simpa using hc
    refine hF.loc k rfl rfl rfl ?_
    fk hp
    · intro _; exact h1 hm
    · intro _; exact h2' hm
  · refine hF.loc k rfl rfl rfl ?_
    fk hp

theorem f_47 (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 47) :
    FInv (step prog s k v) := by
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun _ => by simp [Store.set_def]) (fun hh hne => ?_) (fun hw => ?_)
      (fun _ => Or.inl (by simp [Store.set_def])))
  · by_cases e : l = (s.cpu k).l "l"
    · simp [Store.set_def, e]
    · simpa [Store.set_def, e] using hF.wf l (by simpa [Store.set_def] using hl)
  · by_cases e : l = (s.cpu k).l "l"
    · simp [Store.set_def, e]
    · simpa [Store.set_def, e] using hF.lf l (by simp [Store.set_def, e] at hl; exact hl)
  · fk hp
  · by_cases e : (s.cpu c).l "x" = (s.cpu k).l "l"
    · exact Or.inr (by simp [Store.set_def, e])
    · exact Or.inl (by simp [Store.set_def, e])
  · by_cases e : (s.cpu c).l "l" = (s.cpu k).l "l"
    · exact Or.inr (by simp [Store.set_def, e])
    · exact Or.inl (by simp [Store.set_def, e])

theorem f_553 (h : Inv s) (hK : Claim s) (hF : FInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 553) : FInv (step prog s k v) := by
  have hz := (hF.cpu k).ltsZ (Or.inr hp)
  have hi := (hF.cpu k).inhZ1 hp
  have hrel := relHolds h (c := k) (by unfold relP; omega)
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun _ => by simp [Store.set_def]) (fun hh hne => ?_) (fun hw => ?_)
      (fun _ => Or.inl (by simp [Store.set_def])))
  · have hl' : s.g "lts" l ≠ 0 := by simpa [Store.set_def] using hl
    have e : l ≠ (s.cpu k).l "l" := fun e => hl' (e ▸ hz)
    simpa [Store.set_def, e] using hF.wf l hl'
  · have hl' : s.g "inh" l ≠ 0 := by simpa [Store.set_def] using hl
    have e : l ≠ (s.cpu k).l "l" := fun e => hl' (e ▸ hi)
    simpa [Store.set_def, e] using hF.lf l hl'
  · fk hp
  · have e := lock_ne_of_chain h hck (hopHolds hK hh hne) hrel
    exact Or.inl (by simp [Store.set_def, e])
  · have e := lock_ne_of_chain h hck (relHolds h (c := c) (by unfold relP; omega)) hrel
    exact Or.inl (by simp [Store.set_def, e])

theorem f_84 (h : Inv s) (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 84) :
    FInv (step prog s k v) := by
  have hfo := (h.cpu k).flagOuter (Or.inr (by omega))
  have hout := outHolds h (c := k) (by unfold outerP; omega)
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun hr => ?_)
      (fun _ => by simp [Store.set_def]) (fun _ _ => Or.inl (by simp [Store.set_def]))
      (fun _ => Or.inl (by simp [Store.set_def]))
      (fun _ => Or.inl (by simp [Store.set_def])))
  · by_cases e : l = (s.cpu k).l "l"
    · simpa [Store.set_def, e] using hfo
    · simpa [Store.set_def, e] using hF.wf l (by simpa [Store.set_def, e] using hl)
  · simpa [Store.set_def] using hF.lf l (by simpa [Store.set_def] using hl)
  · fk hp
  · have e := lock_ne_of_chain h hck (relHolds h hr) hout
    exact Or.inl (by simp [Store.set_def, e])

theorem f_488 (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 488) :
    FInv (step prog s k v) := by
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun hr => ?_)
      (fun _ => by simp [Store.set_def]) (fun _ _ => Or.inl (by simp [Store.set_def]))
      (fun _ => Or.inl (by simp [Store.set_def]))
      (fun _ => Or.inl (by simp [Store.set_def])))
  · by_cases e : l = (s.cpu k).l "l"
    · simp [Store.set_def, e] at hl
    · simpa [Store.set_def, e] using hF.wf l (by simpa [Store.set_def, e] using hl)
  · simpa [Store.set_def] using hF.lf l (by simpa [Store.set_def] using hl)
  · fk hp
  · by_cases e : (s.cpu c).l "l" = (s.cpu k).l "l"
    · exact Or.inr (by simp [Store.set_def, e])
    · exact Or.inl (by simp [Store.set_def, e])

theorem f_65 (h : Inv s) (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 65) :
    FInv (step prog s k v) := by
  have hts := (hF.cpu k).tsBlk (by omega)
  have hhold : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by
    rw [hts]; exact outHolds h (by unfold outerP; omega)
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun hr => ?_) (fun _ _ => Or.inl (by simp [Store.set_def]))
      (fun _ => Or.inl (by simp [Store.set_def]))
      (fun h592 => by
        by_cases e : (s.cpu c).l "rl" = (s.cpu k).l "ts"
        · exact Or.inr (by simp [Store.set_def, e])
        · exact Or.inl (by simp [Store.set_def, e])))
  · simpa [Store.set_def] using hF.wf l (by simpa [Store.set_def] using hl)
  · by_cases e : l = (s.cpu k).l "ts"
    · simp [Store.set_def, e] at hl
    · simpa [Store.set_def, e] using hF.lf l (by simp [Store.set_def, e] at hl; exact hl)
  · fk hp
  · have e := lock_ne_of_chain h hck (relHolds h hr) hhold
    simp [Store.set_def, e]

/-- Inside the walk's lending (`127..175`, and `346..394` in the
losing release's walk) the record written is of a lock whose chain
the walker holds, that is flagged, and that is alive. Before the
first hop it is the walker's own lock: the enroller set the flag
itself, and the losing release found the lock's turnstile. -/
theorem walk_ts (h : Inv s) (hK : Claim s) (hF : FInv s) (k : Fin n)
    (hw : (127 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 175) ∨
      (346 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 394)) :
    Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) ∧
    s.g "waiters" ((s.cpu k).l "ts") = 1 ∧ s.g "gets" ((s.cpu k).l "ts") % 2 = 0 := by
  rw [(hF.cpu k).tsX hw]
  by_cases hch : (s.cpu k).l "ch" = 0
  · rw [(hK.cpu k).xOwn (by omega) hch]
    have hu : inUse (s.cpu k) := by unfold inUse; omega
    rcases hw with hw | hw
    · exact ⟨outHolds h (by unfold outerP; omega), (h.cpu k).flagOuter (Or.inr (by omega)),
        inUse_alive h hu⟩
    · exact ⟨relHolds h (by unfold relP; omega), (hF.cpu k).relFlag (by omega),
        inUse_alive h hu⟩
  · have hh : hopOldP (s.cpu k).pc := by unfold hopOldP; omega
    exact ⟨hopHolds hK hh hch, (hF.cpu k).hopFlag hh hch, ((hK.cpu k).standK hh hch).2.1⟩

theorem f_136 (h : Inv s) (hK : Claim s) (hF : FInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 136) : FInv (step prog s k v) := by
  obtain ⟨hhold, hfl, hal⟩ := walk_ts h hK hF k (by omega)
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun hr => ?_) (fun _ _ => Or.inl (by simp [Store.set_def]))
      (fun _ => Or.inl (by simp [Store.set_def]))
      (fun h592 => Or.inl (by simp [Store.set_def, live_ne_ret h h592 hal])))
  · simpa [Store.set_def] using hF.wf l (by simpa [Store.set_def] using hl)
  · by_cases e : l = (s.cpu k).l "ts"
    · simpa [Store.set_def, e] using hfl
    · simpa [Store.set_def, e] using hF.lf l (by simp [Store.set_def, e] at hl; exact hl)
  · fk hp
  · have e := lock_ne_of_chain h hck (relHolds h hr) hhold
    simp [Store.set_def, e]

theorem f_152 (h : Inv s) (hK : Claim s) (hF : FInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 152) : FInv (step prog s k v) := by
  obtain ⟨hhold, hfl, hal⟩ := walk_ts h hK hF k (by omega)
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun hr => ?_) (fun _ _ => Or.inl (by simp [Store.set_def]))
      (fun _ => Or.inl (by simp [Store.set_def]))
      (fun h592 => by
        by_cases e : (s.cpu c).l "rl" = (s.cpu k).l "ts"
        · exact Or.inr (by simp [Store.set_def, e])
        · exact Or.inl (by simp [Store.set_def, e])))
  · simpa [Store.set_def] using hF.wf l (by simpa [Store.set_def] using hl)
  · by_cases e : l = (s.cpu k).l "ts"
    · simp [Store.set_def, e] at hl
    · simpa [Store.set_def, e] using hF.lf l (by simp [Store.set_def, e] at hl; exact hl)
  · fk hp
  · have e := lock_ne_of_chain h hck (relHolds h hr) hhold
    simp [Store.set_def, e]

theorem f_165 (h : Inv s) (hK : Claim s) (hF : FInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 165) : FInv (step prog s k v) := by
  obtain ⟨hhold, hfl, hal⟩ := walk_ts h hK hF k (by omega)
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun hr => ?_) (fun _ _ => Or.inl (by simp [Store.set_def]))
      (fun _ => Or.inl (by simp [Store.set_def]))
      (fun h592 => Or.inl (by simp [Store.set_def, live_ne_ret h h592 hal])))
  · simpa [Store.set_def] using hF.wf l (by simpa [Store.set_def] using hl)
  · by_cases e : l = (s.cpu k).l "ts"
    · simpa [Store.set_def, e] using hfl
    · simpa [Store.set_def, e] using hF.lf l (by simp [Store.set_def, e] at hl; exact hl)
  · fk hp
  · have e := lock_ne_of_chain h hck (relHolds h hr) hhold
    simp [Store.set_def, e]

theorem f_355 (h : Inv s) (hK : Claim s) (hF : FInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 355) : FInv (step prog s k v) := by
  obtain ⟨hhold, hfl, hal⟩ := walk_ts h hK hF k (by omega)
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun hr => ?_) (fun _ _ => Or.inl (by simp [Store.set_def]))
      (fun _ => Or.inl (by simp [Store.set_def]))
      (fun h592 => Or.inl (by simp [Store.set_def, live_ne_ret h h592 hal])))
  · simpa [Store.set_def] using hF.wf l (by simpa [Store.set_def] using hl)
  · by_cases e : l = (s.cpu k).l "ts"
    · simpa [Store.set_def, e] using hfl
    · simpa [Store.set_def, e] using hF.lf l (by simp [Store.set_def, e] at hl; exact hl)
  · fk hp
  · have e := lock_ne_of_chain h hck (relHolds h hr) hhold
    simp [Store.set_def, e]

theorem f_371 (h : Inv s) (hK : Claim s) (hF : FInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 371) : FInv (step prog s k v) := by
  obtain ⟨hhold, hfl, hal⟩ := walk_ts h hK hF k (by omega)
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun hr => ?_) (fun _ _ => Or.inl (by simp [Store.set_def]))
      (fun _ => Or.inl (by simp [Store.set_def]))
      (fun h592 => by
        by_cases e : (s.cpu c).l "rl" = (s.cpu k).l "ts"
        · exact Or.inr (by simp [Store.set_def, e])
        · exact Or.inl (by simp [Store.set_def, e])))
  · simpa [Store.set_def] using hF.wf l (by simpa [Store.set_def] using hl)
  · by_cases e : l = (s.cpu k).l "ts"
    · simp [Store.set_def, e] at hl
    · simpa [Store.set_def, e] using hF.lf l (by simp [Store.set_def, e] at hl; exact hl)
  · fk hp
  · have e := lock_ne_of_chain h hck (relHolds h hr) hhold
    simp [Store.set_def, e]

theorem f_384 (h : Inv s) (hK : Claim s) (hF : FInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 384) : FInv (step prog s k v) := by
  obtain ⟨hhold, hfl, hal⟩ := walk_ts h hK hF k (by omega)
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun hr => ?_) (fun _ _ => Or.inl (by simp [Store.set_def]))
      (fun _ => Or.inl (by simp [Store.set_def]))
      (fun h592 => Or.inl (by simp [Store.set_def, live_ne_ret h h592 hal])))
  · simpa [Store.set_def] using hF.wf l (by simpa [Store.set_def] using hl)
  · by_cases e : l = (s.cpu k).l "ts"
    · simpa [Store.set_def, e] using hfl
    · simpa [Store.set_def, e] using hF.lf l (by simp [Store.set_def, e] at hl; exact hl)
  · fk hp
  · have e := lock_ne_of_chain h hck (relHolds h hr) hhold
    simp [Store.set_def, e]

theorem f_303 (h : Inv s) (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 303) :
    FInv (step prog s k v) := by
  have hts := (hF.cpu k).tsRel (by omega)
  have hhold : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by
    rw [hts]; exact relHolds h (by unfold relP; omega)
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun hr => ?_) (fun _ _ => Or.inl (by simp [Store.set_def]))
      (fun _ => Or.inl (by simp [Store.set_def]))
      (fun h592 => by
        by_cases e : (s.cpu c).l "rl" = (s.cpu k).l "ts"
        · exact Or.inr (by simp [Store.set_def, e])
        · exact Or.inl (by simp [Store.set_def, e])))
  · simpa [Store.set_def] using hF.wf l (by simpa [Store.set_def] using hl)
  · by_cases e : l = (s.cpu k).l "ts"
    · simp [Store.set_def, e] at hl
    · simpa [Store.set_def, e] using hF.lf l (by simp [Store.set_def, e] at hl; exact hl)
  · fk hp
  · have e := lock_ne_of_chain h hck (relHolds h hr) hhold
    simp [Store.set_def, e]

theorem f_529 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2)
    (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 529) :
    FInv (step prog s k v) := by
  have hts := (hF.cpu k).tsRel (by omega)
  have hhold : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by
    rw [hts]; exact relHolds h (by unfold relP; omega)
  have hal : s.g "gets" ((s.cpu k).l "ts") % 2 = 0 := by
    rw [hts]
    exact inUse_alive h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))
  have hC := hR.cpu k
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hp2 : (s2.cpu (aI k)).pc = 92 := by rw [hC.apc, hp]; rfl
  have hl2 : (s2.cpu (aI k)).l "l" = (s.cpu k).l "l" := by
    simpa [ρa] using hC.la "l" (by rw [hp]; decide)
  have hm : (s2.cpu (aI k)).l "more" = (s.cpu k).l "more" := by
    simpa [ρa] using hC.la "more" (by rw [hp]; decide)
  have h91 := (hC2 (aI k)).more91 hp2
  rw [hl2, hm, hR.mem.lw "lts" (by decide), (hF.cpu k).more1 (by omega)] at h91
  have hfl : s.g "waiters" ((s.cpu k).l "ts") = 1 := by
    rw [hts]; exact hF.wf _ (fun e => absurd (h91.2 e) (by decide))
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun hr => ?_) (fun _ _ => Or.inl (by simp [Store.set_def]))
      (fun _ => Or.inl (by simp [Store.set_def]))
      (fun h592 => Or.inl (by simp [Store.set_def, live_ne_ret h h592 hal])))
  · simpa [Store.set_def] using hF.wf l (by simpa [Store.set_def] using hl)
  · by_cases e : l = (s.cpu k).l "ts"
    · simpa [Store.set_def, e] using hfl
    · simpa [Store.set_def, e] using hF.lf l (by simp [Store.set_def, e] at hl; exact hl)
  · fk hp
  · have e := lock_ne_of_chain h hck (relHolds h hr) hhold
    simp [Store.set_def, e]

theorem f_591 (h : Inv s) (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 591) :
    FInv (step prog s k v) := by
  have hdead := ((h.cpu k).retB (by omega)).1
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun hr => ?_) (fun _ _ => Or.inl (by simp [Store.set_def]))
      (fun _ => Or.inl (by simp [Store.set_def]))
      (fun h592 => by
        by_cases e : (s.cpu c).l "rl" = (s.cpu k).l "rl"
        · exact Or.inr (by simp [Store.set_def, e])
        · exact Or.inl (by simp [Store.set_def, e])))
  · simpa [Store.set_def] using hF.wf l (by simpa [Store.set_def] using hl)
  · by_cases e : l = (s.cpu k).l "rl"
    · simp [Store.set_def, e] at hl
    · simpa [Store.set_def, e] using hF.lf l (by simp [Store.set_def, e] at hl; exact hl)
  · fk hp
    intro _; simp [Store.set_def, upd_apply]
  · have hal : s.g "gets" ((s.cpu c).l "l") % 2 = 0 :=
      inUse_alive h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by unfold relP at hr; omega)))))))
    have hne : (s.cpu c).l "l" ≠ (s.cpu k).l "rl" := fun e => by rw [e] at hal; omega
    simp [Store.set_def, hne]

theorem f_592 (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (h : Inv s) (hK : Claim s)
    (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 592) :
    FInv (step prog s k v) := by
  have hdead := ((h.cpu k).retB (by omega)).1
  have hltsZ : s.g "lts" ((s.cpu k).l "rl") = 0 := (retire_clean_queue hn hr _ hdead).2.1
  have hinhZ : s.g "inh" ((s.cpu k).l "rl") = 0 := (hF.cpu k).retInhZ hp
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun _ => by simp [Store.set_def]) (fun hh hne => ?_) (fun hw => ?_)
      (fun _ => Or.inl (by simp [Store.set_def])))
  · have hl' : s.g "lts" l ≠ 0 := by simpa [Store.set_def] using hl
    have e : l ≠ (s.cpu k).l "rl" := fun e => hl' (e ▸ hltsZ)
    simpa [Store.set_def, e] using hF.wf l hl'
  · have hl' : s.g "inh" l ≠ 0 := by simpa [Store.set_def] using hl
    have e : l ≠ (s.cpu k).l "rl" := fun e => hl' (e ▸ hinhZ)
    simpa [Store.set_def, e] using hF.lf l hl'
  · fk hp
  · have hal := ((hK.cpu c).standK hh hne).2.1
    have hne' : (s.cpu c).l "x" ≠ (s.cpu k).l "rl" := fun e => by rw [e] at hal; omega
    exact Or.inl (by simp [Store.set_def, hne'])
  · have hal : s.g "gets" ((s.cpu c).l "l") % 2 = 0 :=
      inUse_alive h (by unfold inUse; omega)
    have hne' : (s.cpu c).l "l" ≠ (s.cpu k).l "rl" := fun e => by rw [e] at hal; omega
    exact Or.inl (by simp [Store.set_def, hne'])

/-! ## Every step, every reachable state -/

theorem finv_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (h : Inv s)
    (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hK : Claim s) (hF : FInv s)
    (k : Fin n) (v : Nat) : FInv (step prog s k v) := by
  by_cases hN' : 598 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hF
  have hN : (s.cpu k).pc < 598 := by omega
  cases hx : fPcs.contains (s.cpu k).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblF hN hx
    rw [← progL.2] at hi
    exact neutral_f hF hi ho
  | true =>
    simp only [fPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp
    · exact f_47 hF k v hp
    · exact f_58 hF k v hp
    · exact f_65 h hF k v hp
    · exact f_84 h hF k v hp
    · exact f_100 hF k v hp
    · exact f_112 h k v hp
    · exact f_126 hF k v hp
    · exact f_136 h hK hF k v hp
    · exact f_152 h hK hF k v hp
    · exact f_165 h hK hF k v hp
    · exact f_239 h hT hR hK hF k v hp
    · exact f_296 hF k v hp
    · exact f_303 h hF k v hp
    · exact f_313 hF k v hp
    · exact f_314 hF k v hp
    · exact f_315 hF k v hp
    · exact f_319 hF k v hp
    · exact f_331 h k v hp
    · exact f_345 hF k v hp
    · exact f_355 h hK hF k v hp
    · exact f_371 h hK hF k v hp
    · exact f_384 h hK hF k v hp
    · exact f_458 h hT hR hK hF k v hp
    · exact f_460 hF k v hp
    · exact f_462 hT hR hF k v hp
    · exact f_467 hF k v hp
    · exact f_488 hF k v hp
    · exact f_505 hF k v hp
    · exact f_529 h hT hR hF k v hp
    · exact f_547 hT hR hF k v hp
    · exact f_548 hF k v hp
    · exact f_549 hF k v hp
    · exact f_550 hF k v hp
    · exact f_552 hF k v hp
    · exact f_553 h hK hF k v hp
    · exact f_591 h hF k v hp
    · exact f_592 hn hr h hK hF k v hp

theorem finv_init : FInv (init n) where
  wf := fun l hl => absurd rfl hl
  lf := fun l hl => absurd rfl hl
  cpu := fun c => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hq <;>
      simp [init, hopOldP] at hq

/-- **The flag's invariant, of every reachable state.** -/
theorem finv_reach (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) :
    FInv s := by
  induction h with
  | refl => exact finv_init
  | next i v hr ih =>
    obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
    exact finv_step hn hr (inv_reach hr) hT hR (claim_reach hn hr) ih i v

/-- **Waiters flagged.** While a thread is enrolled on a lock, its flag is set. -/
theorem waiters_flagged (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) :
    WaitersFlagged s := by
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn h
  exact waiters_flagged_of (inv_reach h) hT hR (finv_reach hn h)

/-- **The flag while the record lends.** -/
theorem flag_while_lends (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) :
    FlagWhileLends s :=
  (finv_reach hn h).lf

/-- info: 'Concurrency.GateLock2.waiters_flagged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms waiters_flagged

/-- info: 'Concurrency.GateLock2.flag_while_lends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flag_while_lends

end Concurrency.GateLock2
