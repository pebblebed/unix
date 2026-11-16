-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_fifo

/-!
# concurrency/lendlock_move.lean

The walk's move is to a strictly better level, of concurrency/
lendlock.lean's listing (PLAN.md, "G8i"). A layer of its invariant,
on the first (concurrency/lendlock_step.lean) and the view
(concurrency/lendlock_view_step.lean), by concurrency/
lendlock_flag.lean's method. Of every state the listing reaches on
at most four CPUs (`n + n ≤ 8`), under SC.

concurrency/lendlock_fifo.lean's `leaves_by` says a sleeper leaves
its level, other than by a pop that found it first, only by the
walk's unlink of it; `move_last`, that the move's link then puts it
at the back of the level the mover asks, `p`. This module says which
way that is:

* `move_better`: at the unlink (197, 199) the level asked is better
  than the level left, `p < q`. So a sleeper is never moved to a
  worse level, and is moved at most NPRIO - 1 times while it sleeps
  on one lock.

turnstile2.lean's program moves a thread to any level; that the
listing's walk moves it only up is the listing's own test (184: the
level it lends is better than the level its thread is queued at).
What the test read must still be so at the unlink, six instructions
on: `tpri` of the thread is written by the thread's own block (77)
and by a move of it (212), each under the chain of the lock the
thread sleeps on, which the walker holds from its second read of
where the thread sleeps (`OnK`; the view's `onT`) to the move's end.

The layer (`UpCpu`): at 184 `q` is the thread's `tpri`; at 185 and
from 189 to 212 `p` is below that word; from 191 to 203 `p` is below
`q`, read again at 190. By a table (`uOK`, `tblU`: 346 of 351
instructions) and five cases.

No sorry, no axiom beyond the three standard ones.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Concurrency.LendLock
open Model

variable {n : Nat} {s : Sys n} {s2 : Sys (n + n)}

/-- From the walk's test that lets a move begin to the move's last
store. -/
abbrev upP (p : Nat) : Prop := p = 185 ∨ (189 ≤ p ∧ p ≤ 212)

def upB (p : Nat) : Bool := p == 185 || rg 189 212 p

/-- The per-CPU clauses. -/
structure UpCpu (g : Store) (c : Cpu) : Prop where
  /-- What the walk read of its thread's level, under the hop's
  chain. -/
  qRead : c.pc = 184 → c.l "q" = g "tpri" (c.l "o")
  /-- The level asked is better than the level the thread is at. -/
  up : upP c.pc → c.l "p" < g "tpri" (c.l "o")
  /-- And than the level the move read and unlinks from. -/
  upq : (191 ≤ c.pc ∧ c.pc ≤ 203) → c.l "p" < c.l "q"

/-- **The layer.** -/
def MoveUp (s : Sys n) : Prop := ∀ k, UpCpu s.g (s.cpu k)

/-! ## The table -/

/-- The instruction writes no `tpri`, brings its CPU into no clause's
range and assigns no local a clause reads. -/
def uOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "tpri" &&
  (ins.nextPcs p).all fun q =>
    stayOK (fun p => p == 184) ["q", "o"] p q ins.def? && stayOK upB ["p", "o"] p q ins.def? &&
    stayOK (rg 191 203) ["p", "q"] p q ins.def?

def uPcs : List Nat := [77, 183, 184, 190, 212]

set_option maxRecDepth 100000 in
theorem tblU : allPcs progL.1 351 (fun p => uPcs.contains p) uOK = true := by
  decide +kernel

theorem upB_true {p : Nat} : upB p = true ↔ upP p := by
  simp [upB, rg, upP]

theorem UpCpu.keep {g : Store} {c c' : Cpu} {d : Option String} (h : UpCpu g c)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (hk : (stayOK (fun p => p == 184) ["q", "o"] c.pc c'.pc d &&
      stayOK upB ["p", "o"] c.pc c'.pc d && stayOK (rg 191 203) ["p", "q"] c.pc c'.pc d) = true) :
    UpCpu g c' := by
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨k1, k2⟩, k3⟩ := hk
  refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 184) k1 (by simpa using hq)
    rw [hl _ (a2 "q" (by simp)), hl _ (a2 "o" (by simp))]; exact h.qRead (by simpa using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := upB) k2 (upB_true.2 hq)
    rw [hl _ (a2 "p" (by simp)), hl _ (a2 "o" (by simp))]; exact h.up (upB_true.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 191 203) k3 (by simpa [rg] using hq)
    rw [hl _ (a2 "p" (by simp)), hl _ (a2 "q" (by simp))]; exact h.upq (by simpa [rg] using a1)

/-- A CPU's clauses across another's write: its thread's `tpri` is
not the word written. -/
theorem UpCpu.frame {g g' : Store} {c : Cpu} (h : UpCpu g c)
    (hf : (c.pc = 184 ∨ upP c.pc) → g' "tpri" (c.l "o") = g "tpri" (c.l "o")) : UpCpu g' c where
  qRead := fun hp => by rw [hf (Or.inl hp)]; exact h.qRead hp
  up := fun hp => by rw [hf (Or.inr hp)]; exact h.up hp
  upq := h.upq

theorem UpCpu.congr {g g' : Store} {c : Cpu} (h : UpCpu g c) (e : g' "tpri" = g "tpri") :
    UpCpu g' c :=
  h.frame (fun _ => by rw [e])

/-- The layer after a step of CPU `m`, from its parts. -/
theorem MoveUp.mk' (m : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (hk : UpCpu g' c') (ho : ∀ c, c ≠ m → UpCpu g' (s.cpu c)) :
    MoveUp { g := g', cpu := upd s.cpu m c', ctx := ctx } := by
  intro c
  show UpCpu g' (upd s.cpu m c' c)
  by_cases e : c = m
  · subst e; rw [upd_same]; exact hk
  · rw [upd_ne _ _ _ _ e]; exact ho c e

theorem neutral_u {m : Fin n} {v : Nat} {ins : Instr} (hM : MoveUp s)
    (hi : prog[(s.cpu m).pc]? = some ins) (hx : uOK (s.cpu m).pc ins = true) :
    MoveUp (step prog s m v) := by
  simp only [uOK, Bool.and_eq_true, List.all_eq_true] at hx
  obtain ⟨⟨hpl, k1⟩, hq⟩ := hx
  rw [step_plain hi hpl]
  have hq' := hq _ (Wait.exec_pc_mem s.g (s.cpu m) v ins)
  have e := exec_keepsW k1 s.g (s.cpu m) v
  exact MoveUp.mk' m (((hM m).congr e).keep (exec_frame _ _ _ _)
    (by simpa only [Bool.and_eq_true] using hq')) (fun c _ => (hM c).congr e)

/-! ## The chain the mover holds -/

theorem phiM0_move : ∀ p, p < 351 → 189 ≤ p → p ≤ 212 → 98 ≤ phiM0 p ∧ phiM0 p ≤ 122 := by
  decide +kernel

/-- A walker from its test to the move's end: its thread sleeps on
the hop's lock, whose chain it holds. -/
theorem mover_on (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (j : Fin n) (hp : (s.cpu j).pc = 184 ∨ upP (s.cpu j).pc) :
    s.g "on" ((s.cpu j).l "o") = (s.cpu j).l "l2" ∧ Holds (s.cpu j) ((s.cpu j).l "l2") := by
  refine ⟨?_, Or.inr (Or.inl ⟨by unfold hopNewP; unfold upP at hp; omega, rfl⟩)⟩
  by_cases h85 : (s.cpu j).pc = 184 ∨ (s.cpu j).pc = 185
  · exact (hK j).2 (by omega)
  have hr : 189 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 212 := by unfold upP at hp; omega
  obtain ⟨W, -, hC2⟩ := hT.lists
  have hC := hR.cpu j
  have hmpc : (s2.cpu (mI j)).pc = phiM0 (s.cpu j).pc := by
    rw [hC.mpc, phiM_eq (by unfold hopOldP; omega)]
  have hrng := phiM0_move _ (by omega) hr.1 hr.2
  rw [← hmpc] at hrng
  have h1 := ((hC2 (mI j)).onT hrng).1
  have et : (s2.cpu (mI j)).l "t" = (s.cpu j).l "o" := by
    simpa [ρm] using hC.lm "o" (by simp [tracked, trM, rg]; omega)
  have el : (s2.cpu (mI j)).l "l" = (s.cpu j).l "l2" := by
    simpa [ρm] using hC.lm "l2" (by simp [tracked, trM, bM, rg]; omega)
  rw [et, el, hR.mem.lw "on" (by decide)] at h1
  exact h1

/-! ## The cases by name -/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- The walk's read of its thread's level. -/
theorem u_183 (hM : MoveUp s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 183) :
    MoveUp (step prog s m v) := by
  step_simp hp prog_eq
  refine MoveUp.mk' m ⟨fun _ => ?_, fun hq => ?_, fun hq => ?_⟩ (fun c _ => (hM c).congr rfl)
  · simp [upd_apply]
  · unfold upP at hq; dsimp only at hq; omega
  · dsimp only at hq; omega

/-- The walk's test: the move begins only for a better level. -/
theorem u_184 (hM : MoveUp s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 184) :
    MoveUp (step prog s m v) := by
  have hq0 := (hM m).qRead hp
  step_simp hp prog_eq
  split
  · rename_i hc
    refine MoveUp.mk' m ⟨fun hq => ?_, fun _ => ?_, fun hq => ?_⟩ (fun c _ => (hM c).congr rfl)
    · dsimp only at hq; omega
    · dsimp only
      rw [← hq0]
      exact decide_eq_true_iff.1 hc
    · dsimp only at hq; omega
  · refine MoveUp.mk' m ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_⟩ (fun c _ => (hM c).congr rfl)
    · dsimp only at hq; omega
    · unfold upP at hq; dsimp only at hq; omega
    · dsimp only at hq; omega

/-- The move's own read of the level it unlinks from. -/
theorem u_190 (hM : MoveUp s) (m : Fin n) (v : Nat) (hp : (s.cpu m).pc = 190) :
    MoveUp (step prog s m v) := by
  have hu := (hM m).up (Or.inr ⟨by omega, by omega⟩)
  step_simp hp prog_eq
  refine MoveUp.mk' m ⟨fun hq => ?_, fun _ => ?_, fun _ => ?_⟩ (fun c _ => (hM c).congr rfl)
  · dsimp only at hq; omega
  · simpa [upd_apply] using hu
  · simpa [upd_apply] using hu

/-- The block's store of its own level: the thread is not one a
walker is moving, who would hold the chain the blocker holds. -/
theorem u_77 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (hM : MoveUp s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 77) : MoveUp (step prog s m v) := by
  obtain ⟨W, -, hC2⟩ := hT.lists
  have hself : (s.cpu m).l "self" = m.val + 1 := by
    rw [(h.cpu m).selfId (by omega), h.ids m]
  have hon : s.g "on" (m.val + 1) = (s.cpu m).l "l" := by
    have h1 := (hC2 (aI m)).onSelf (by rw [(hR.cpu m).apc, hp]; decide)
    rw [hT.ids, aI_val, l_of hR m (by rw [hp]; decide), hR.mem.lw "on" (by decide)] at h1
    exact h1
  have hHm : Holds (s.cpu m) ((s.cpu m).l "l") := outHolds (by unfold outerP; omega)
  step_simp hp prog_eq
  refine MoveUp.mk' m ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_⟩ (fun c hc => ?_)
  · dsimp only at hq; omega
  · unfold upP at hq; dsimp only at hq; omega
  · dsimp only at hq; omega
  · refine (hM c).frame (fun hpc => ?_)
    obtain ⟨hoc, hHc⟩ := mover_on hT hR hK c hpc
    have hne : (s.cpu c).l "o" ≠ (s.cpu m).l "self" := fun e => by
      rw [e, hself, hon] at hoc
      exact holds_ne h hc hHc hHm hoc.symm
    simp [Store.set_def, hne]

/-- The move's store of the new level: no other walker is moving
this thread, who would hold the chain this one holds. -/
theorem u_212 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (hM : MoveUp s) (m : Fin n) (v : Nat)
    (hp : (s.cpu m).pc = 212) : MoveUp (step prog s m v) := by
  obtain ⟨hom, hHm⟩ := mover_on hT hR hK m (Or.inr (Or.inr ⟨by omega, by omega⟩))
  step_simp hp prog_eq
  refine MoveUp.mk' m ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_⟩ (fun c hc => ?_)
  · dsimp only at hq; omega
  · unfold upP at hq; dsimp only at hq; omega
  · dsimp only at hq; omega
  · refine (hM c).frame (fun hpc => ?_)
    obtain ⟨hoc, hHc⟩ := mover_on hT hR hK c hpc
    have hne : (s.cpu c).l "o" ≠ (s.cpu m).l "o" := fun e => by
      rw [e, hom] at hoc
      exact holds_ne h hc hHc hHm hoc.symm
    simp [Store.set_def, hne]

/-! ## Every step, every reachable state -/

theorem moveup_step (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (hM : MoveUp s) (m : Fin n) (v : Nat) :
    MoveUp (step prog s m v) := by
  by_cases hN' : 351 ≤ (s.cpu m).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hM
  have hN : (s.cpu m).pc < 351 := by omega
  cases hx : uPcs.contains (s.cpu m).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblU hN hx
    rw [← progL.2] at hi
    exact neutral_u hM hi ho
  | true =>
    simp only [uPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    rcases hx with hp | hp | hp | hp | hp
    · exact u_77 h hT hR hK hM m v hp
    · exact u_183 hM m v hp
    · exact u_184 hM m v hp
    · exact u_190 hM m v hp
    · exact u_212 h hT hR hK hM m v hp

theorem moveup_init : MoveUp (init n) := fun k =>
  ⟨fun hq => by simp [init] at hq, fun hq => by simp [init, upP] at hq,
    fun hq => by simp [init] at hq⟩

/-- **The layer, of every reachable state.** -/
theorem moveup_reach (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    MoveUp s := by
  induction h with
  | refl => exact moveup_init
  | next i v hr ih =>
    obtain ⟨hI, hK, s2, hr2, hR⟩ := vinv_reach hn hr
    exact moveup_step hI (Concurrency.Turnstile2.inv_reach hn hr2) hR hK ih i v

/-- **The walk moves a sleeper only to a better level.** At the
move's unlink of thread `τ` from level `q` of lock `l`, the level
the mover asks, where its link will put the thread at the back
(concurrency/lendlock_fifo.lean, `move_last`), is better than `q`. -/
theorem move_better (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (hr : Reach prog (init n) s)
    {k : Fin n} {l q τ : Nat} (hm : movesOf l q τ s k) : (s.cpu k).l "p" < q := by
  obtain ⟨hp, -, hq, -⟩ := hm
  rw [← hq]
  exact (moveup_reach hn hr k).upq (by omega)

/-- The same of the word: from the walk's test to the move's last
store, the level asked is better than the level the thread's `tpri`
says. -/
theorem move_up (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (hr : Reach prog (init n) s)
    (k : Fin n) (hp : upP (s.cpu k).pc) : (s.cpu k).l "p" < s.g "tpri" ((s.cpu k).l "o") :=
  (moveup_reach hn hr k).up hp

/-- info: 'Concurrency.LendLock.moveup_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms moveup_reach
/-- info: 'Concurrency.LendLock.move_better' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms move_better

end Concurrency.LendLock
