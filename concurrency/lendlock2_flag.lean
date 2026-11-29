-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock2_lists

/-!
# concurrency/lendlock2_flag.lean

The lock's `waiters` flag past the fast path, of `concurrency/lendlock2.lean`'s
listing, on every state reached on at most `MAX_CPUS = 8` CPUs under SC:

* `waiters_flagged`: while a thread is enrolled on a lock (`on[τ] = l ≠ 0`),
  `waiters[l] = 1`.
* `flag_while_lends`: while a lock's record lends (`inh[l] ≠ 0`),
  `waiters[l] = 1`.

Same proof shape as `concurrency/lendlock_flag.lean`, extended for:
* class-indexed chains (`cls[y] + 1`): two distinct CPUs holding `cls[y] + 1`
  and `cls[y'] + 1` still imply `y ≠ y'` (`lock_ne_of_chain`);
* `hopFlag` keyed on `ch ≠ 0` (`standK`) rather than `x ≠ l`, using
  `waiters_flagged_of` + `Claim.passK` at pc `230`;
* lock retirement (`405` clears `inh[rl]`, `406` clears `waiters[rl]`):
  `retInhZ` tracks `inh[rl] = 0` at `406`, while `retire_clean_queue`
  gives `lts[rl] = 0` and `dead_untouched` keeps every active `l`/`x`
  distinct from the dead `rl`.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Concurrency.LendLock2
open Model

variable {n : Nat} {s : Sys n} {s2 : Sys (n + n)}

/-- Boolean mirror of `hopOldP`. -/
def hopOldB (p : Nat) : Bool := p == 231 || rg 92 99 p || rg 104 170 p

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
  tsBlk : (50 ≤ c.pc ∧ c.pc ≤ 58) → c.l "ts" = c.l "l"
  tsX : (118 ≤ c.pc ∧ c.pc ≤ 166) → c.l "ts" = c.l "x"
  tsRel : (276 ≤ c.pc ∧ c.pc ≤ 367) → c.l "ts" = c.l "l"
  /-- Sleepers remain: the wake said so. -/
  more1 : (327 ≤ c.pc ∧ c.pc ≤ 360) → c.l "more" = 1
  /-- The lock names no turnstile: none was found, or the clear is about to be made. -/
  ltsZ : ((287 ≤ c.pc ∧ c.pc ≤ 288) ∨ c.pc = 367) → g "lts" (c.l "l") = 0
  moreZ : (362 ≤ c.pc ∧ c.pc ≤ 366) → c.l "more" = 0 → g "lts" (c.l "l") = 0
  /-- The record as the wake's end read it. -/
  iRead : c.pc = 363 → c.l "i" = g "inh" (c.l "l")
  inhZ : (365 ≤ c.pc ∧ c.pc ≤ 366) → c.l "more" = 0 → g "inh" (c.l "l") = 0
  inhZ1 : c.pc = 367 → g "inh" (c.l "l") = 0
  /-- A lock the walk has hopped to (`ch ≠ 0`) is flagged. -/
  hopFlag : hopOldP c.pc → c.l "ch" ≠ 0 → g "waiters" (c.l "x") = 1
  /-- Right before `retire` clears `waiters[rl]` (406), `inh[rl]` was just cleared (405). -/
  retInhZ : c.pc = 406 → g "inh" (c.l "rl") = 0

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
theorem phiA_enrol : ∀ p, p < 412 → ((18 ≤ phiA p ∧ phiA p ≤ 30) ∨ phiA p = 32) →
    48 ≤ p ∧ p ≤ 84 := by
  decide +kernel

theorem phiA_big {p : Nat} (h : 412 ≤ p) : phiA p = 3 := by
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
        have hpj : 48 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 84 := by
          by_cases hN : (s.cpu j).pc < 412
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
    stayOK (rg 50 58) ["ts", "l"] p q ins.def? &&
    stayOK (rg 118 166) ["ts", "x"] p q ins.def? &&
    stayOK (rg 276 367) ["ts", "l"] p q ins.def? &&
    stayOK (rg 327 360) ["more"] p q ins.def? &&
    stayOK (fun p => rg 287 288 p || p == 367) ["l"] p q ins.def? &&
    stayOK (rg 362 366) ["more", "l"] p q ins.def? &&
    stayOK (fun p => p == 363) ["i", "l"] p q ins.def? &&
    stayOK (rg 365 366) ["more", "l"] p q ins.def? &&
    stayOK (fun p => p == 367) ["l"] p q ins.def? &&
    hopStay p q ins.def? &&
    stayOK (fun p => p == 406) ["rl"] p q ins.def?

def fPcs : List Nat :=
  [39, 49, 56, 75, 91, 103, 117, 127, 143, 156, 230, 275, 282, 286, 288, 309, 326, 350,
   361, 362, 363, 364, 366, 367, 405, 406]

set_option maxRecDepth 100000 in
theorem tblF : allPcs progL.1 412 (fun p => fPcs.contains p) fOK = true := by
  decide +kernel

/-- A CPU's clauses across its own step that passes the table check. -/
theorem FlagCpu.keep {g : Store} {c c' : Cpu} {d : Option String} (h : FlagCpu g c)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (hk : (stayOK (rg 50 58) ["ts", "l"] c.pc c'.pc d &&
      stayOK (rg 118 166) ["ts", "x"] c.pc c'.pc d &&
      stayOK (rg 276 367) ["ts", "l"] c.pc c'.pc d &&
      stayOK (rg 327 360) ["more"] c.pc c'.pc d &&
      stayOK (fun p => rg 287 288 p || p == 367) ["l"] c.pc c'.pc d &&
      stayOK (rg 362 366) ["more", "l"] c.pc c'.pc d &&
      stayOK (fun p => p == 363) ["i", "l"] c.pc c'.pc d &&
      stayOK (rg 365 366) ["more", "l"] c.pc c'.pc d &&
      stayOK (fun p => p == 367) ["l"] c.pc c'.pc d &&
      hopStay c.pc c'.pc d &&
      stayOK (fun p => p == 406) ["rl"] c.pc c'.pc d) = true) :
    FlagCpu g c' := by
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩, k11⟩ := hk
  refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq hm => ?_,
    fun hq => ?_, fun hq hm => ?_, fun hq => ?_, fun hh hne => ?_, fun hq => ?_⟩
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 50 58) k1 (by simpa [rg] using hq)
    rw [hl _ (a2 "ts" (by simp)), hl _ (a2 "l" (by simp))]; exact h.tsBlk (by simpa [rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 118 166) k2 (by simpa [rg] using hq)
    rw [hl _ (a2 "ts" (by simp)), hl _ (a2 "x" (by simp))]; exact h.tsX (by simpa [rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 276 367) k3 (by simpa [rg] using hq)
    rw [hl _ (a2 "ts" (by simp)), hl _ (a2 "l" (by simp))]; exact h.tsRel (by simpa [rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 327 360) k4 (by simpa [rg] using hq)
    rw [hl _ (a2 "more" (by simp))]; exact h.more1 (by simpa [rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => rg 287 288 p || p == 367) k5
      (by simpa [rg] using hq)
    rw [hl _ (a2 "l" (by simp))]; exact h.ltsZ (by simpa [rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 362 366) k6 (by simpa [rg] using hq)
    rw [hl _ (a2 "more" (by simp))] at hm
    rw [hl _ (a2 "l" (by simp))]; exact h.moreZ (by simpa [rg] using a1) hm
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 363) k7 (by simpa using hq)
    rw [hl _ (a2 "i" (by simp)), hl _ (a2 "l" (by simp))]; exact h.iRead (by simpa using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 365 366) k8 (by simpa [rg] using hq)
    rw [hl _ (a2 "more" (by simp))] at hm
    rw [hl _ (a2 "l" (by simp))]; exact h.inhZ (by simpa [rg] using a1) hm
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 367) k9 (by simpa using hq)
    rw [hl _ (a2 "l" (by simp))]; exact h.inhZ1 (by simpa using a1)
  · simp only [hopStay, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, bne_iff_ne,
      ne_eq] at k10
    rcases k10 with k10 | ⟨⟨b1, b2⟩, b3⟩
    · rw [hopOldB_true.2 hh] at k10; exact absurd k10 (by simp)
    · rw [hl _ b3] at hne
      rw [hl _ b2]; exact h.hopFlag (hopOldB_true.1 b1) hne
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 406) k11 (by simpa using hq)
    rw [hl _ (a2 "rl" (by simp))]; exact h.retInhZ (by simpa using a1)

/-- A CPU's clauses across another's write. -/
theorem FlagCpu.frame {g g' : Store} {c : Cpu} (h : FlagCpu g c)
    (hL : relP c.pc → g' "lts" (c.l "l") = g "lts" (c.l "l") ∨ g' "lts" (c.l "l") = 0)
    (hI : relP c.pc → g' "inh" (c.l "l") = g "inh" (c.l "l"))
    (hW : hopOldP c.pc → c.l "ch" ≠ 0 →
      g' "waiters" (c.l "x") = g "waiters" (c.l "x") ∨ g' "waiters" (c.l "x") = 1)
    (hR : c.pc = 406 → g' "inh" (c.l "rl") = g "inh" (c.l "rl") ∨ g' "inh" (c.l "rl") = 0) :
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
  iRead := fun hp => by rw [hI (by unfold relP; omega)]; exact h.iRead hp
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

theorem FlagCpu.congr {g g' : Store} {c : Cpu} (h : FlagCpu g c) (h1 : g' "lts" = g "lts")
    (h2 : g' "waiters" = g "waiters") (h3 : g' "inh" = g "inh") : FlagCpu g' c :=
  h.frame (fun _ => Or.inl (by rw [h1])) (fun _ => by rw [h3])
    (fun _ _ => Or.inl (by rw [h2])) (fun _ => Or.inl (by rw [h3]))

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

/-- A live lock (`gets[y] % 2 = 0`) cannot equal a retiring dead lock (`pc = 406`). -/
theorem live_ne_ret (h : Inv s) {c : Fin n} (h406 : (s.cpu c).pc = 406) {y : Nat}
    (hal : s.g "gets" y % 2 = 0) : (s.cpu c).l "rl" ≠ y := by
  have hdead := ((h.cpu c).retB (by omega)).1
  intro e; rw [e] at hdead; omega

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

set_option hygiene false in
macro "fk " hp:ident : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    | (intro hq
       have hf := (hF.cpu k).iRead (by dsimp only at hq; omega)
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
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf))))

set_option hygiene false in
macro "floc " hp:ident : tactic => `(tactic| (
  step_simp $hp prog_eq
  refine hF.loc k rfl rfl rfl ?_
  fk $hp))

/-! ## The 26 hand cases -/

theorem f_49 (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 49) :
    FInv (step prog s k v) := by
  floc hp; intro _; simp [upd_apply]

theorem f_117 (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 117) :
    FInv (step prog s k v) := by
  floc hp; intro _; simp [upd_apply]

theorem f_275 (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 275) :
    FInv (step prog s k v) := by
  floc hp; intro _; simp [upd_apply]

theorem f_91 (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 91) :
    FInv (step prog s k v) := by
  floc hp; intro _ hne; exact absurd (by simp [upd_apply]) hne

theorem f_103 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 103) :
    FInv (step prog s k v) :=
  ((h.cpu k).dead (Or.inl hp)).elim

theorem f_326 (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 326) :
    FInv (step prog s k v) := by
  floc hp

theorem f_230 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2)
    (hK : Claim s) (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 230) :
    FInv (step prog s k v) := by
  have hfl : s.g "waiters" ((s.cpu k).l "l2") = 1 :=
    waiters_flagged_of h hT hR hF _ _ ((hK.cpu k).passK (Or.inr (by omega))).1
      ((h.cpu k).l2Pos (by omega))
  floc hp
  intro _ _; simpa [upd_apply] using hfl

theorem f_286 (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hF : FInv s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 286) : FInv (step prog s k v) := by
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

theorem f_288 (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 288) :
    FInv (step prog s k v) := by
  floc hp
  intro _ _; exact (hF.cpu k).ltsZ (Or.inl (by omega))

theorem f_361 (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hF : FInv s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 361) : FInv (step prog s k v) := by
  have hC := hR.cpu k
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hp2 : (s2.cpu (aI k)).pc = 92 := by rw [hC.apc, hp]; rfl
  have hl : (s2.cpu (aI k)).l "l" = (s.cpu k).l "l" := by
    simpa [ρa] using hC.la "l" (by rw [hp]; decide)
  have hm : (s2.cpu (aI k)).l "more" = (s.cpu k).l "more" := by
    simpa [ρa] using hC.la "more" (by rw [hp]; decide)
  have h91 := (hC2 (aI k)).more91 hp2
  rw [hl, hm, hR.mem.lw "lts" (by decide)] at h91
  step_simp hp prog_eq
  by_cases hc : s.g "state" ((s.cpu k).l "t") = 0
  · simp only [hc, ↓reduceIte]
    refine hF.loc k (by funext x; simp [Store.set_def]) (by funext x; simp [Store.set_def])
      (by funext x; simp [Store.set_def]) ?_
    fk hp
    intro _ hm0; simpa [Store.set_def] using h91.1 (by simpa [upd_apply] using hm0)
  · simp only [hc, ↓reduceIte]
    refine hF.loc k rfl rfl rfl ?_
    fk hp
    intro _ hm0; exact h91.1 (by simpa [upd_apply] using hm0)

theorem f_362 (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 362) :
    FInv (step prog s k v) := by
  have hts := (hF.cpu k).tsRel (by omega)
  floc hp; intro _; simp [upd_apply, hts]

theorem f_363 (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 363) :
    FInv (step prog s k v) := by
  have hi := (hF.cpu k).iRead hp
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine hF.loc k rfl rfl rfl ?_
    fk hp
  · refine hF.loc k rfl rfl rfl ?_
    fk hp
    intro _ _; rw [← hi]; simpa using hc

theorem f_364 (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 364) :
    FInv (step prog s k v) := by
  floc hp
  all_goals (intro _ hm; simp [upd_apply] at hm)

theorem f_366 (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 366) :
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

theorem f_39 (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 39) :
    FInv (step prog s k v) := by
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun _ => by simp [Store.set_def]) (fun hh hne => ?_)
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

theorem f_367 (h : Inv s) (hK : Claim s) (hF : FInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 367) : FInv (step prog s k v) := by
  have hz := (hF.cpu k).ltsZ (Or.inr hp)
  have hi := (hF.cpu k).inhZ1 hp
  have hrel := relHolds h (c := k) (by unfold relP; omega)
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun _ => by simp [Store.set_def]) (fun hh hne => ?_)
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

theorem f_75 (h : Inv s) (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 75) :
    FInv (step prog s k v) := by
  have hfo := (h.cpu k).flagOuter (Or.inr (by omega))
  have hout := outHolds h (c := k) (by unfold outerP; omega)
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun hr => ?_)
      (fun _ => by simp [Store.set_def]) (fun _ _ => Or.inl (by simp [Store.set_def]))
      (fun _ => Or.inl (by simp [Store.set_def])))
  · by_cases e : l = (s.cpu k).l "l"
    · simpa [Store.set_def, e] using hfo
    · simpa [Store.set_def, e] using hF.wf l (by simpa [Store.set_def, e] using hl)
  · simpa [Store.set_def] using hF.lf l (by simpa [Store.set_def] using hl)
  · fk hp
  · have e := lock_ne_of_chain h hck (relHolds h hr) hout
    exact Or.inl (by simp [Store.set_def, e])

theorem f_309 (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 309) :
    FInv (step prog s k v) := by
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun hr => ?_)
      (fun _ => by simp [Store.set_def]) (fun _ _ => Or.inl (by simp [Store.set_def]))
      (fun _ => Or.inl (by simp [Store.set_def])))
  · by_cases e : l = (s.cpu k).l "l"
    · simp [Store.set_def, e] at hl
    · simpa [Store.set_def, e] using hF.wf l (by simpa [Store.set_def, e] using hl)
  · simpa [Store.set_def] using hF.lf l (by simpa [Store.set_def] using hl)
  · fk hp
  · by_cases e : (s.cpu c).l "l" = (s.cpu k).l "l"
    · exact Or.inr (by simp [Store.set_def, e])
    · exact Or.inl (by simp [Store.set_def, e])

theorem f_56 (h : Inv s) (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 56) :
    FInv (step prog s k v) := by
  have hts := (hF.cpu k).tsBlk (by omega)
  have hhold : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by
    rw [hts]; exact outHolds h (by unfold outerP; omega)
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun hr => ?_) (fun _ _ => Or.inl (by simp [Store.set_def]))
      (fun h406 => by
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

theorem f_127 (h : Inv s) (hK : Claim s) (hF : FInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 127) : FInv (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hhold : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by
    rw [hts]
    by_cases hch : (s.cpu k).l "ch" = 0
    · rw [(hK.cpu k).xOwn (by omega) hch]; exact outHolds h (by unfold outerP; omega)
    · exact hopHolds hK (by unfold hopOldP; omega) hch
  have hfl : s.g "waiters" ((s.cpu k).l "ts") = 1 := by
    rw [hts]
    by_cases hch : (s.cpu k).l "ch" = 0
    · rw [(hK.cpu k).xOwn (by omega) hch]; exact (h.cpu k).flagOuter (Or.inr (by omega))
    · exact (hF.cpu k).hopFlag (by unfold hopOldP; omega) hch
  have hal : s.g "gets" ((s.cpu k).l "ts") % 2 = 0 := by
    rw [hts]
    by_cases hch : (s.cpu k).l "ch" = 0
    · rw [(hK.cpu k).xOwn (by omega) hch]
      exact inUse_alive h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    · exact ((hK.cpu k).standK (by unfold hopOldP; omega) hch).2.1
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun hr => ?_) (fun _ _ => Or.inl (by simp [Store.set_def]))
      (fun h406 => Or.inl (by simp [Store.set_def, live_ne_ret h h406 hal])))
  · simpa [Store.set_def] using hF.wf l (by simpa [Store.set_def] using hl)
  · by_cases e : l = (s.cpu k).l "ts"
    · simpa [Store.set_def, e] using hfl
    · simpa [Store.set_def, e] using hF.lf l (by simp [Store.set_def, e] at hl; exact hl)
  · fk hp
  · have e := lock_ne_of_chain h hck (relHolds h hr) hhold
    simp [Store.set_def, e]

theorem f_143 (h : Inv s) (hK : Claim s) (hF : FInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 143) : FInv (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hhold : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by
    rw [hts]
    by_cases hch : (s.cpu k).l "ch" = 0
    · rw [(hK.cpu k).xOwn (by omega) hch]; exact outHolds h (by unfold outerP; omega)
    · exact hopHolds hK (by unfold hopOldP; omega) hch
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun hr => ?_) (fun _ _ => Or.inl (by simp [Store.set_def]))
      (fun h406 => by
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

theorem f_156 (h : Inv s) (hK : Claim s) (hF : FInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 156) : FInv (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hhold : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by
    rw [hts]
    by_cases hch : (s.cpu k).l "ch" = 0
    · rw [(hK.cpu k).xOwn (by omega) hch]; exact outHolds h (by unfold outerP; omega)
    · exact hopHolds hK (by unfold hopOldP; omega) hch
  have hfl : s.g "waiters" ((s.cpu k).l "ts") = 1 := by
    rw [hts]
    by_cases hch : (s.cpu k).l "ch" = 0
    · rw [(hK.cpu k).xOwn (by omega) hch]; exact (h.cpu k).flagOuter (Or.inr (by omega))
    · exact (hF.cpu k).hopFlag (by unfold hopOldP; omega) hch
  have hal : s.g "gets" ((s.cpu k).l "ts") % 2 = 0 := by
    rw [hts]
    by_cases hch : (s.cpu k).l "ch" = 0
    · rw [(hK.cpu k).xOwn (by omega) hch]
      exact inUse_alive h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    · exact ((hK.cpu k).standK (by unfold hopOldP; omega) hch).2.1
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun hr => ?_) (fun _ _ => Or.inl (by simp [Store.set_def]))
      (fun h406 => Or.inl (by simp [Store.set_def, live_ne_ret h h406 hal])))
  · simpa [Store.set_def] using hF.wf l (by simpa [Store.set_def] using hl)
  · by_cases e : l = (s.cpu k).l "ts"
    · simpa [Store.set_def, e] using hfl
    · simpa [Store.set_def, e] using hF.lf l (by simp [Store.set_def, e] at hl; exact hl)
  · fk hp
  · have e := lock_ne_of_chain h hck (relHolds h hr) hhold
    simp [Store.set_def, e]

theorem f_282 (h : Inv s) (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 282) :
    FInv (step prog s k v) := by
  have hts := (hF.cpu k).tsRel (by omega)
  have hhold : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by
    rw [hts]; exact relHolds h (by unfold relP; omega)
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun hr => ?_) (fun _ _ => Or.inl (by simp [Store.set_def]))
      (fun h406 => by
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

theorem f_350 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2)
    (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 350) :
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
      (fun h406 => Or.inl (by simp [Store.set_def, live_ne_ret h h406 hal])))
  · simpa [Store.set_def] using hF.wf l (by simpa [Store.set_def] using hl)
  · by_cases e : l = (s.cpu k).l "ts"
    · simpa [Store.set_def, e] using hfl
    · simpa [Store.set_def, e] using hF.lf l (by simp [Store.set_def, e] at hl; exact hl)
  · fk hp
  · have e := lock_ne_of_chain h hck (relHolds h hr) hhold
    simp [Store.set_def, e]

theorem f_405 (h : Inv s) (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 405) :
    FInv (step prog s k v) := by
  have hdead := ((h.cpu k).retB (by omega)).1
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun hr => ?_) (fun _ _ => Or.inl (by simp [Store.set_def]))
      (fun h406 => by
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

theorem f_406 (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (h : Inv s) (hK : Claim s)
    (hF : FInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 406) :
    FInv (step prog s k v) := by
  have hdead := ((h.cpu k).retB (by omega)).1
  have hltsZ : s.g "lts" ((s.cpu k).l "rl") = 0 := (retire_clean_queue hn hr _ hdead).2.1
  have hinhZ : s.g "inh" ((s.cpu k).l "rl") = 0 := (hF.cpu k).retInhZ hp
  step_simp hp prog_eq
  refine FInv.mk' k (fun l hl => ?_) (fun l hl => ?_) ?_
    (fun c hck => (hF.cpu c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun _ => by simp [Store.set_def]) (fun hh hne => ?_)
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

/-! ## Every step, every reachable state -/

theorem finv_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (h : Inv s)
    (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hK : Claim s) (hF : FInv s)
    (k : Fin n) (v : Nat) : FInv (step prog s k v) := by
  by_cases hN' : 412 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hF
  have hN : (s.cpu k).pc < 412 := by omega
  cases hx : fPcs.contains (s.cpu k).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblF hN hx
    rw [← progL.2] at hi
    exact neutral_f hF hi ho
  | true =>
    simp only [fPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · exact f_39 hF k v hp
    · exact f_49 hF k v hp
    · exact f_56 h hF k v hp
    · exact f_75 h hF k v hp
    · exact f_91 hF k v hp
    · exact f_103 h k v hp
    · exact f_117 hF k v hp
    · exact f_127 h hK hF k v hp
    · exact f_143 h hK hF k v hp
    · exact f_156 h hK hF k v hp
    · exact f_230 h hT hR hK hF k v hp
    · exact f_275 hF k v hp
    · exact f_282 h hF k v hp
    · exact f_286 hT hR hF k v hp
    · exact f_288 hF k v hp
    · exact f_309 hF k v hp
    · exact f_326 hF k v hp
    · exact f_350 h hT hR hF k v hp
    · exact f_361 hT hR hF k v hp
    · exact f_362 hF k v hp
    · exact f_363 hF k v hp
    · exact f_364 hF k v hp
    · exact f_366 hF k v hp
    · exact f_367 h hK hF k v hp
    · exact f_405 h hF k v hp
    · exact f_406 hn hr h hK hF k v hp

theorem finv_init : FInv (init n) where
  wf := fun l hl => absurd rfl hl
  lf := fun l hl => absurd rfl hl
  cpu := fun c => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hq <;> simp [init, hopOldP] at hq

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

/-- info: 'Concurrency.LendLock2.waiters_flagged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms waiters_flagged

/-- info: 'Concurrency.LendLock2.flag_while_lends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flag_while_lends

end Concurrency.LendLock2
