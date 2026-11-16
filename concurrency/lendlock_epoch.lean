-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_whole

/-!
# concurrency/lendlock_epoch.lean

What the walk knows of the thread it lent to, of
concurrency/lendlock.lean's listing (PLAN.md, "G8h"): three small
layers under lendlock_hopn.lean and lendlock_warr.lean, each of every
state the listing reaches on at most four CPUs (`n + n ≤ 8`, the
view's bound), under SC.

`walker_on : WalkerOn s`: at the walk's comparison with the thread's
lock read again as before (177, 178), and past it to the move's end
(183 to 212), the thread sleeps on the hop's lock, whose chain the
walker holds. From the view (lendlock_view_step.lean's `OnK` and the
second agent's `onT`).

`wmoveup_reach : WMoveUp s`: the walk's test of its thread's level
(184: `q` is the thread's `tpri`), and that the move is to a better
level (185, 189 to 212: `p` is below the thread's level; 191 to 203:
below the level read). This is lendlock_move.lean's `MoveUp`, clause
for clause, PROVED AGAIN here because that module cannot be imported
beside lendlock_whole.lean: concurrency/turnstile2_fifo.lean and
turnstile2_tso.lean each declare `Concurrency.Turnstile2.lts_keep`,
so no module imports both families of the listing's layers (found
2026-11-16, importing them; neither file is this grain's to edit).
The block's store of its level (77) is argued from `asleep_above`
here, where that module reads the view.

`ep_reach : EpInv s`, per CPU, of the count a walker read (158) of
the thread it lent to: `e0le` (the reading is not ahead of the
count, from the read to the move's end), `e1rd` (at the comparison,
178, with the thread's lock read again as before, `e1` is the
count), `passed` (past the comparison, 183 to 212, `e0` is the
count), and `tS` (the block's `t` is its own thread through the scan
of its counts, 50 to 55). The count is written at 39 only, by a
thread that holds the chain of the lock it enrols on; a walker past
the comparison holds the chain of the lock its thread sleeps on, so
the thread is not that one (`walker_ne`).

The count is a natural number here and a 64-bit word in the C;
lendlock_exact.lean's header says where its not wrapping is assumed.
`e0le` is the one clause that would be false of a count that wraps.

The method is lendlock_count.lean's: a Bool of an instruction, one
`decide +kernel` over the listing, the rest a case each.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Concurrency.LendLock
open Model
open Concurrency.LendWalk2.Base (lk lockSum lk_le_lockSum)

variable {n : Nat} {s : Sys n}

/-! ## The move is to a better level (lendlock_move.lean's layer) -/

/-- From the walk's test that lets a move begin to the move's last
store. -/
abbrev wUpP (p : Nat) : Prop := p = 185 ∨ (189 ≤ p ∧ p ≤ 212)

def wUpB (p : Nat) : Bool := p == 185 || rg 189 212 p

theorem phiM0_wmove : ∀ p, p < 351 → 189 ≤ p → p ≤ 212 → 98 ≤ phiM0 p ∧ phiM0 p ≤ 122 := by
  decide +kernel

/-- A walker from its test to the move's end: its thread sleeps on
the hop's lock, whose chain it holds. -/
theorem wmover_on {s2 : Sys (n + n)} (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (j : Fin n) (hp : (s.cpu j).pc = 184 ∨ wUpP (s.cpu j).pc) :
    s.g "on" ((s.cpu j).l "o") = (s.cpu j).l "l2" := by
  by_cases h85 : (s.cpu j).pc = 184 ∨ (s.cpu j).pc = 185
  · exact (hK j).2 (by omega)
  have hr : 189 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 212 := by unfold wUpP at hp; omega
  obtain ⟨W, -, hC2⟩ := hT.lists
  have hC := hR.cpu j
  have hmpc : (s2.cpu (mI j)).pc = phiM0 (s.cpu j).pc := by
    rw [hC.mpc, phiM_eq (by unfold hopOldP; omega)]
  have hrng := phiM0_wmove _ (by omega) hr.1 hr.2
  rw [← hmpc] at hrng
  have h1 := ((hC2 (mI j)).onT hrng).1
  have et : (s2.cpu (mI j)).l "t" = (s.cpu j).l "o" := by
    simpa [ρm] using hC.lm "o" (by simp [tracked, trM, rg]; omega)
  have el : (s2.cpu (mI j)).l "l" = (s.cpu j).l "l2" := by
    simpa [ρm] using hC.lm "l2" (by simp [tracked, trM, bM, rg]; omega)
  rw [et, el, hR.mem.lw "on" (by decide)] at h1
  exact h1

/-- Past the walk's comparison of the count. -/
abbrev wPastCmp (p : Nat) : Prop := (183 ≤ p ∧ p ≤ 185) ∨ (189 ≤ p ∧ p ≤ 212)

/-- At the comparison with the thread's lock read again as before,
and past it, the thread a walker lent to sleeps on the hop's lock. -/
def WalkerOn (s : Sys n) : Prop :=
  ∀ c : Fin n,
    ((((s.cpu c).pc = 177 ∨ (s.cpu c).pc = 178) ∧ (s.cpu c).l "ml" = (s.cpu c).l "l2") ∨
      wPastCmp (s.cpu c).pc) →
    s.g "on" ((s.cpu c).l "o") = (s.cpu c).l "l2"

theorem walker_on (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    WalkerOn s := by
  intro c hp
  obtain ⟨hI, hK, s2, hr2, hR⟩ := vinv_reach hn h
  rcases hp with ⟨hp, hm⟩ | hp
  · exact (hK c).1 hp hm
  · by_cases h3 : 183 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 185
    · exact (hK c).2 h3
    · exact wmover_on (Concurrency.Turnstile2.inv_reach hn hr2) hR hK c
        (Or.inr (show wUpP (s.cpu c).pc from Or.inr (by omega)))

/-- A walker that holds the hop's chain with its thread asleep on the
hop's lock: the thread is not one that holds its own lock's chain. -/
theorem walker_ne (hI : Inv s) (hA : AsleepAbove s) (hW : WalkerOn s) {c m : Fin n} (hcm : c ≠ m)
    (hc : (((s.cpu c).pc = 177 ∨ (s.cpu c).pc = 178) ∧ (s.cpu c).l "ml" = (s.cpu c).l "l2") ∨
      wPastCmp (s.cpu c).pc)
    (hm : 37 ≤ (s.cpu m).pc ∧ (s.cpu m).pc ≤ 218) : (s.cpu c).l "o" ≠ m.val + 1 := by
  intro ho
  have hon := hW c hc
  have hl2 := (hI.cpu c).l2Pos (by omega)
  rw [ho] at hon
  have hl := (hA m (by rw [hon]; exact hl2)).2
  have h1 : Holds (s.cpu c) ((s.cpu c).l "l2") :=
    Or.inr (Or.inl ⟨by unfold hopNewP; omega, rfl⟩)
  have h2 : Holds (s.cpu m) ((s.cpu m).l "l") := outHolds (Or.inr hm)
  rw [← hon, hl] at h1
  exact hcm (hI.chains.one c m _ h1 h2)

/-- The per-CPU clauses. -/
structure WUpCpu (g : Store) (c : Cpu) : Prop where
  /-- What the walk read of its thread's level, under the hop's
  chain. -/
  qRead : c.pc = 184 → c.l "q" = g "tpri" (c.l "o")
  /-- The level asked is better than the level the thread is at. -/
  up : wUpP c.pc → c.l "p" < g "tpri" (c.l "o")
  /-- And than the level the move read and unlinks from. -/
  upq : (191 ≤ c.pc ∧ c.pc ≤ 203) → c.l "p" < c.l "q"

/-- **The layer.** -/
def WMoveUp (s : Sys n) : Prop := ∀ k, WUpCpu s.g (s.cpu k)

def wuOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "tpri" &&
  (ins.nextPcs p).all fun q =>
    stayOK (fun p => p == 184) ["q", "o"] p q ins.def? && stayOK wUpB ["p", "o"] p q ins.def? &&
    stayOK (rg 191 203) ["p", "q"] p q ins.def?

def wuPcs : List Nat := [77, 183, 184, 190, 212]

set_option maxRecDepth 100000 in
theorem tblWU : allPcs progL.1 351 (fun p => wuPcs.contains p) wuOK = true := by
  decide +kernel

theorem wUpB_true {p : Nat} : wUpB p = true ↔ wUpP p := by
  simp [wUpB, rg, wUpP]

theorem WUpCpu.keep {g : Store} {c c' : Cpu} {d : Option String} (h : WUpCpu g c)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (hk : (stayOK (fun p => p == 184) ["q", "o"] c.pc c'.pc d &&
      stayOK wUpB ["p", "o"] c.pc c'.pc d && stayOK (rg 191 203) ["p", "q"] c.pc c'.pc d) = true) :
    WUpCpu g c' := by
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨k1, k2⟩, k3⟩ := hk
  refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 184) k1 (by simpa using hq)
    rw [hl _ (a2 "q" (by simp)), hl _ (a2 "o" (by simp))]; exact h.qRead (by simpa using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := wUpB) k2 (wUpB_true.2 hq)
    rw [hl _ (a2 "p" (by simp)), hl _ (a2 "o" (by simp))]; exact h.up (wUpB_true.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 191 203) k3 (by simpa [rg] using hq)
    rw [hl _ (a2 "p" (by simp)), hl _ (a2 "q" (by simp))]; exact h.upq (by simpa [rg] using a1)

theorem WUpCpu.frame {g g' : Store} {c : Cpu} (h : WUpCpu g c)
    (hf : (c.pc = 184 ∨ wUpP c.pc) → g' "tpri" (c.l "o") = g "tpri" (c.l "o")) : WUpCpu g' c where
  qRead := fun hp => by rw [hf (Or.inl hp)]; exact h.qRead hp
  up := fun hp => by rw [hf (Or.inr hp)]; exact h.up hp
  upq := h.upq

theorem WUpCpu.congr {g g' : Store} {c : Cpu} (h : WUpCpu g c) (e : g' "tpri" = g "tpri") :
    WUpCpu g' c :=
  h.frame (fun _ => by rw [e])

theorem WMoveUp.mk' (m : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (hk : WUpCpu g' c') (ho : ∀ c, c ≠ m → WUpCpu g' (s.cpu c)) :
    WMoveUp { g := g', cpu := upd s.cpu m c', ctx := ctx } := by
  intro c
  show WUpCpu g' (upd s.cpu m c' c)
  by_cases e : c = m
  · subst e; rw [upd_same]; exact hk
  · rw [upd_ne _ _ _ _ e]; exact ho c e

theorem neutral_wu {m : Fin n} {v : Nat} {ins : Instr} (hM : WMoveUp s)
    (hi : prog[(s.cpu m).pc]? = some ins) (hx : wuOK (s.cpu m).pc ins = true) :
    WMoveUp (step prog s m v) := by
  simp only [wuOK, Bool.and_eq_true, List.all_eq_true] at hx
  obtain ⟨⟨hpl, k1⟩, hq⟩ := hx
  rw [step_plain hi hpl]
  have hq' := hq _ (Wait.exec_pc_mem s.g (s.cpu m) v ins)
  have e := exec_keepsW k1 s.g (s.cpu m) v
  exact WMoveUp.mk' m (((hM m).congr e).keep (exec_frame _ _ _ _)
    (by simpa only [Bool.and_eq_true] using hq')) (fun c _ => (hM c).congr e)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem wu_183 (hM : WMoveUp s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 183) :
    WMoveUp (step prog s m v) := by
  step_simp hp prog_eq
  refine WMoveUp.mk' m ⟨fun _ => ?_, fun hq => ?_, fun hq => ?_⟩ (fun c _ => (hM c).congr rfl)
  · simp [upd_apply]
  · unfold wUpP at hq; dsimp only at hq; omega
  · dsimp only at hq; omega

theorem wu_184 (hM : WMoveUp s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 184) :
    WMoveUp (step prog s m v) := by
  have hq0 := (hM m).qRead hp
  step_simp hp prog_eq
  split
  · rename_i hc
    refine WMoveUp.mk' m ⟨fun hq => ?_, fun _ => ?_, fun hq => ?_⟩ (fun c _ => (hM c).congr rfl)
    · dsimp only at hq; omega
    · dsimp only
      rw [← hq0]
      exact decide_eq_true_iff.1 hc
    · dsimp only at hq; omega
  · refine WMoveUp.mk' m ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_⟩ (fun c _ => (hM c).congr rfl)
    · dsimp only at hq; omega
    · unfold wUpP at hq; dsimp only at hq; omega
    · dsimp only at hq; omega

theorem wu_190 (hM : WMoveUp s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 190) :
    WMoveUp (step prog s m v) := by
  have hu := (hM m).up (Or.inr ⟨by omega, by omega⟩)
  step_simp hp prog_eq
  refine WMoveUp.mk' m ⟨fun hq => ?_, fun _ => ?_, fun _ => ?_⟩ (fun c _ => (hM c).congr rfl)
  · dsimp only at hq; omega
  · simpa [upd_apply] using hu
  · simpa [upd_apply] using hu

/-- A walker at its test or in the move lent to another thread than
one that holds its own lock's chain. -/
theorem mover_ne (hI : Inv s) (hA : AsleepAbove s) (hW : WalkerOn s) {c m : Fin n} (hcm : c ≠ m)
    (hc : (s.cpu c).pc = 184 ∨ wUpP (s.cpu c).pc)
    (hm : 37 ≤ (s.cpu m).pc ∧ (s.cpu m).pc ≤ 218) : (s.cpu c).l "o" ≠ m.val + 1 :=
  walker_ne hI hA hW hcm (Or.inr (by unfold wUpP at hc; unfold wPastCmp; omega)) hm

/-- The block's store of its own level: the thread is not one a
walker is moving, who would hold the chain the blocker holds. -/
theorem wu_77 (hI : Inv s) (hA : AsleepAbove s) (hW : WalkerOn s) (hM : WMoveUp s) (m : Fin n)
    (v : Nat) (hp : (s.cpu m).pc = 77) : WMoveUp (step prog s m v) := by
  have hself : (s.cpu m).l "self" = m.val + 1 := by
    rw [(hI.cpu m).selfId (by omega), hI.ids m]
  step_simp hp prog_eq
  refine WMoveUp.mk' m ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_⟩ (fun c hc => ?_)
  · dsimp only at hq; omega
  · unfold wUpP at hq; dsimp only at hq; omega
  · dsimp only at hq; omega
  · refine (hM c).frame (fun hpc => ?_)
    have hne : (s.cpu c).l "o" ≠ (s.cpu m).l "self" := by
      rw [hself]; exact mover_ne hI hA hW hc hpc (by omega)
    simp [Store.set_def, hne]

/-- The move's store of the new level: no other walker is moving
this thread, who would hold the chain this one holds. -/
theorem wu_212 (hI : Inv s) (hW : WalkerOn s) (hM : WMoveUp s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 212) : WMoveUp (step prog s m v) := by
  have hom := hW m (Or.inr (Or.inr ⟨by omega, by omega⟩))
  have hHm : Holds (s.cpu m) ((s.cpu m).l "l2") := Or.inr (Or.inl ⟨by unfold hopNewP; omega, rfl⟩)
  step_simp hp prog_eq
  refine WMoveUp.mk' m ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_⟩ (fun c hc => ?_)
  · dsimp only at hq; omega
  · unfold wUpP at hq; dsimp only at hq; omega
  · dsimp only at hq; omega
  · refine (hM c).frame (fun hpc => ?_)
    have hoc := hW c (Or.inr (by unfold wUpP at hpc; unfold wPastCmp; omega))
    have hHc : Holds (s.cpu c) ((s.cpu c).l "l2") :=
      Or.inr (Or.inl ⟨by unfold hopNewP; unfold wUpP at hpc; omega, rfl⟩)
    have hne : (s.cpu c).l "o" ≠ (s.cpu m).l "o" := fun e => by
      rw [e, hom] at hoc
      exact holds_ne hI hc hHc hHm hoc.symm
    simp [Store.set_def, hne]

theorem wmoveup_step (hI : Inv s) (hA : AsleepAbove s) (hW : WalkerOn s) (hM : WMoveUp s)
    (m : Fin n) (v : Nat) : WMoveUp (step prog s m v) := by
  by_cases hN' : 351 ≤ (s.cpu m).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hM
  have hN : (s.cpu m).pc < 351 := by omega
  cases hx : wuPcs.contains (s.cpu m).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblWU hN hx
    rw [← progL.2] at hi
    exact neutral_wu hM hi ho
  | true =>
    simp only [wuPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    rcases hx with hp | hp | hp | hp | hp
    · exact wu_77 hI hA hW hM m v hp
    · exact wu_183 hM m v hp
    · exact wu_184 hM m v hp
    · exact wu_190 hM m v hp
    · exact wu_212 hI hW hM m v hp

theorem wmoveup_init : WMoveUp (init n) := fun k =>
  ⟨fun hq => by simp [init] at hq, fun hq => by simp [init, wUpP] at hq,
    fun hq => by simp [init] at hq⟩

/-- **The layer, of every reachable state.** -/
theorem wmoveup_reach (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    WMoveUp s := by
  induction h with
  | refl => exact wmoveup_init
  | next i v hr ih =>
    obtain ⟨hI, -, -⟩ := vinv_reach hn hr
    exact wmoveup_step hI (asleep_above hn hr) (walker_on hn hr) ih i v

/-! ## The count a walker read -/

/-- The pcs at which a walker has read its thread's count. -/
abbrev wReadE0 (p : Nat) : Prop :=
  (159 ≤ p ∧ p ≤ 178) ∨ (183 ≤ p ∧ p ≤ 185) ∨ (189 ≤ p ∧ p ≤ 212)

def reB (p : Nat) : Bool := rg 159 178 p || rg 183 185 p || rg 189 212 p
def pcB (p : Nat) : Bool := rg 183 185 p || rg 189 212 p

theorem reB_iff {p : Nat} : reB p = true ↔ wReadE0 p := by
  simp only [reB, Bool.or_eq_true, rg_iff]; omega

theorem pcB_iff {p : Nat} : pcB p = true ↔ wPastCmp p := by
  simp only [pcB, Bool.or_eq_true, rg_iff]

/-- What a CPU knows of the count of the thread it lent to. -/
structure EpCpu (g : Store) (c : Cpu) : Prop where
  /-- A reading is not ahead of the count. -/
  e0le : wReadE0 c.pc → c.l "e0" ≤ g "ep" (c.l "o")
  /-- At the comparison, the second reading is the count. -/
  e1rd : c.pc = 178 → c.l "ml" = c.l "l2" → c.l "e1" = g "ep" (c.l "o")
  /-- Past the comparison the first reading is the count. -/
  passed : wPastCmp c.pc → c.l "e0" = g "ep" (c.l "o")
  /-- The block's `t` is its own thread through its scan. -/
  tS : (50 ≤ c.pc ∧ c.pc ≤ 62) → c.l "t" = c.id + 1

/-- **The count's layer.** -/
def EpInv (s : Sys n) : Prop := ∀ c, EpCpu s.g (s.cpu c)

def epOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "ep" &&
  (ins.nextPcs p).all fun q =>
    stayOK reB ["e0", "o"] p q ins.def? &&
    stayOK (fun p => p == 178) ["ml", "l2", "e1", "o"] p q ins.def? &&
    stayOK pcB ["e0", "o"] p q ins.def? && stayOK (rg 50 62) ["t"] p q ins.def?

def epPcs : List Nat := [39, 44, 49, 158, 177, 178, 182]

set_option maxRecDepth 100000 in
theorem tblE : allPcs progL.1 351 (fun p => epPcs.contains p) epOK = true := by
  decide +kernel

theorem EpCpu.keep {g : Store} {c c' : Cpu} {d : Option String} (h : EpCpu g c)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y) (hid : c'.id = c.id)
    (hk : (stayOK reB ["e0", "o"] c.pc c'.pc d &&
      stayOK (fun p => p == 178) ["ml", "l2", "e1", "o"] c.pc c'.pc d &&
      stayOK pcB ["e0", "o"] c.pc c'.pc d && stayOK (rg 50 62) ["t"] c.pc c'.pc d) = true) :
    EpCpu g c' := by
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := hk
  refine ⟨fun hq => ?_, fun hq hm => ?_, fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨a1, a2⟩ := stay_sound (R := reB) k1 (reB_iff.2 hq)
    rw [hl _ (a2 "e0" (by simp)), hl _ (a2 "o" (by simp))]; exact h.e0le (reB_iff.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 178) k2 (by simpa using hq)
    rw [hl _ (a2 "ml" (by simp)), hl _ (a2 "l2" (by simp))] at hm
    rw [hl _ (a2 "e1" (by simp)), hl _ (a2 "o" (by simp))]
    exact h.e1rd (by simpa using a1) hm
  · obtain ⟨a1, a2⟩ := stay_sound (R := pcB) k3 (pcB_iff.2 hq)
    rw [hl _ (a2 "e0" (by simp)), hl _ (a2 "o" (by simp))]; exact h.passed (pcB_iff.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 50 62) k4 (rg_iff.2 hq)
    rw [hl _ (a2 "t" (by simp)), hid]; exact h.tS (rg_iff.1 a1)

theorem EpCpu.congr {g g' : Store} {c : Cpu} (h : EpCpu g c) (e : g' "ep" = g "ep") :
    EpCpu g' c :=
  ⟨by rw [e]; exact h.e0le, by rw [e]; exact h.e1rd, by rw [e]; exact h.passed, h.tS⟩

theorem EpInv.mk' (m : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (hk : EpCpu g' c') (ho : ∀ c, c ≠ m → EpCpu g' (s.cpu c)) :
    EpInv { g := g', cpu := upd s.cpu m c', ctx := ctx } := by
  intro c
  show EpCpu g' (upd s.cpu m c' c)
  by_cases e : c = m
  · subst e; rw [upd_same]; exact hk
  · rw [upd_ne _ _ _ _ e]; exact ho c e

theorem neutral_ep {m : Fin n} {v : Nat} {ins : Instr} (hE : EpInv s)
    (hi : prog[(s.cpu m).pc]? = some ins) (hx : epOK (s.cpu m).pc ins = true) :
    EpInv (step prog s m v) := by
  simp only [epOK, Bool.and_eq_true, List.all_eq_true] at hx
  obtain ⟨⟨hpl, k1⟩, hq⟩ := hx
  rw [step_plain hi hpl]
  have hq' := hq _ (Wait.exec_pc_mem s.g (s.cpu m) v ins)
  have e := exec_keepsW k1 s.g (s.cpu m) v
  exact EpInv.mk' m (((hE m).congr e).keep (exec_frame _ _ _ _) (Wait.exec_id _ _ _ _)
    (by simpa only [Bool.and_eq_true] using hq')) (fun c _ => (hE c).congr e)

/-- The count: a walker past its comparison lent to another thread. -/
theorem ep_39 (hI : Inv s) (hA : AsleepAbove s) (hW : WalkerOn s) (hE : EpInv s) (m : Fin n)
    (v : Nat) (hp : (s.cpu m).pc = 39) : EpInv (step prog s m v) := by
  have hself := (hI.cpu m).selfId (by omega)
  have hid := hI.ids m
  step_simp hp prog_eq
  refine EpInv.mk' m ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_⟩ (fun c hc => ?_)
  · exfalso; simp [wReadE0] at hq
  · exfalso; simp at hq
  · exfalso; simp [wPastCmp] at hq
  · exfalso; simp at hq
  · have old := hE c
    refine ⟨fun hq => ?_, fun hq hm => ?_, fun hq => ?_, old.tS⟩
    · have h0 := old.e0le hq
      by_cases e : (s.cpu c).l "o" = (s.cpu m).l "self"
      · rw [e] at h0; simp [Store.set_def, e]; omega
      · simpa [Store.set_def, e] using h0
    · have hne := walker_ne hI hA hW hc (Or.inl ⟨Or.inr hq, hm⟩) (by omega)
      have := old.e1rd hq hm
      simpa [Store.set_def, hself, hid, hne] using this
    · have hne := walker_ne hI hA hW hc (Or.inr hq) (by omega)
      have := old.passed hq
      simpa [Store.set_def, hself, hid, hne] using this

set_option hygiene false in
/-- The stepping CPU's four clauses at its new pc, the others' kept:
a clause out of force is closed, one in force before is carried, and
one that comes into force is left, in order. -/
macro "epk " : tactic => `(tactic| (
  refine EpInv.mk' m ⟨?_, ?_, ?_, ?_⟩ (fun c _ => (hE c).congr rfl)
  first
    | (focus (intro hq; exfalso; simp [wReadE0] at hq; done))
    | (focus (
        intro hq
        have hold : wReadE0 (s.cpu m).pc := by first | omega | (simp [wReadE0, hp]; done)
        have hf := (hE m).e0le hold
        simpa [upd_apply] using hf))
    | rotate_left
  first
    | (focus (intro hq; exfalso; simp at hq; done))
    | rotate_left
  first
    | (focus (intro hq; exfalso; simp [wPastCmp] at hq; done))
    | (focus (
        intro hq
        have hold : wPastCmp (s.cpu m).pc := by first | omega | (simp [wPastCmp, hp]; done)
        have hf := (hE m).passed hold
        simpa [upd_apply] using hf))
    | rotate_left
  first
    | (focus (intro hq; exfalso; simp at hq; done))
    | (focus (
        intro hq
        have hold : 50 ≤ (s.cpu m).pc ∧ (s.cpu m).pc ≤ 62 := by omega
        have hf := (hE m).tS hold
        simpa [upd_apply] using hf))
    | rotate_left))

/-- lend_return is done, or found nothing to give back: the scan's
thread is the block's own. -/
theorem ep_ts (hC : CInv s) (hE : EpInv s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 44 ∨ (s.cpu m).pc = 49) : EpInv (step prog s m v) := by
  have ht := (hC.cpu m).tSelf (Or.inl (by omega))
  rcases hp with hp | hp
  all_goals
    step_simp hp prog_eq
    epk
    intro _; exact ht

/-- The walker's read of the count. -/
theorem ep_158 (hE : EpInv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 158) :
    EpInv (step prog s m v) := by
  step_simp hp prog_eq
  epk
  intro _; simp [upd_apply]

/-- The second read, under the hop's chain. -/
theorem ep_177 (hE : EpInv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 177) :
    EpInv (step prog s m v) := by
  step_simp hp prog_eq
  epk
  intro _ _; simp [upd_apply]

/-- The comparison: equal readings, the first is the count. -/
theorem ep_178 (hE : EpInv s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 178) :
    EpInv (step prog s m v) := by
  have h1 := (hE m).e1rd hp
  step_simp hp prog_eq
  split <;> rename_i hc
  · epk
  · have hc' : (s.cpu m).l "e1" = (s.cpu m).l "e0" ∧ (s.cpu m).l "ml" = (s.cpu m).l "l2" := by
      simpa [Bool.or_eq_true, bne_iff_ne, not_or] using hc
    epk
    intro _; rw [← hc'.1]; exact h1 hc'.2

theorem ep_step (hI : Inv s) (hC : CInv s) (hA : AsleepAbove s) (hW : WalkerOn s) (hE : EpInv s)
    (m : Fin n) (v : Nat) : EpInv (step prog s m v) := by
  by_cases hN' : 351 ≤ (s.cpu m).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hE
  have hN : (s.cpu m).pc < 351 := by omega
  cases hx : epPcs.contains (s.cpu m).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblE hN hx
    rw [← progL.2] at hi
    exact neutral_ep hE hi ho
  | true =>
    simp only [epPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    rcases hx with hp | hp | hp | hp | hp | hp | hp
    · exact ep_39 hI hA hW hE m v hp
    · exact ep_ts hC hE m v (Or.inl hp)
    · exact ep_ts hC hE m v (Or.inr hp)
    · exact ep_158 hE m v hp
    · exact ep_177 hE m v hp
    · exact ep_178 hE m v hp
    · exact absurd (Or.inr hp) (hI.cpu m).dead

theorem ep_init : EpInv (init n) := fun c => by
  constructor <;> intro hq <;> simp [init, wReadE0, wPastCmp] at hq

/-- **The count's layer, of every reachable state.** -/
theorem ep_reach (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    EpInv s := by
  induction h with
  | refl => exact ep_init
  | next i v hr ih =>
    obtain ⟨hI, -, -⟩ := vinv_reach hn hr
    exact ep_step hI (cinv_reach hn hr) (asleep_above hn hr) (walker_on hn hr) ih i v

/-- info: 'Concurrency.LendLock.ep_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ep_reach

/-- info: 'Concurrency.LendLock.wmoveup_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wmoveup_reach

end Concurrency.LendLock
