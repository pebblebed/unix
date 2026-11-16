-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_cand

/-!
# concurrency/lendlock_order.lean

The lock order of concurrency/lendlock.lean's listing (PLAN.md,
"G8d"): lend_walk2_inv.lean's `xAbove` and `l2Above` at this
listing's pcs, a layer on the candidates' (concurrency/
lendlock_cand.lean) and on `asleep_above` (concurrency/
lendlock_sleep.lean). Of every state the listing reaches on at most
four CPUs (`n + n ≤ 8`), under SC:

* `lock_order`: a CPU waits for a chain only while every chain it
  holds has a lower index. No deadlock among the chain locks by the
  ranks.
* `two_chains_ascend`: of two chains one CPU holds, the lower is its
  own lock's, held by the block path. With lendlock_step.lean's
  `two_chains` (two at most, one of them the CPU's own lock's) this
  is the family's `TwoChains` whole.
* `hop_bound`: a walk stands at a lock at or above its own; and
  `hop_ascends`: the lock it moves to is above the one it stands at,
  so it moves at most NLOCKS - 1 times.

The two clauses (`OrdCpu`): the walk stands at or above the walker's
own lock (`xAbove`, 82 to 214), and what it read of where the thread
lent to sleeps is no lock or a lock above where the walk stands
(`l2Above`, 160 to 213). They read no shared word, so every
instruction but three carries them by its text (`oOK`, `tblO`). The
three: the walk's start (81), its move (213), and the read (159),
which is the argument: the thread `o` is a candidate of `x`
(`ownerPinned`), and a thread asleep sleeps on its own lock, above
its top (`asleep_above`, `lAbove`). An owner of `x` has `x` on its
stack, at or below its top (`ownsA`). A candidate in a window is not
asleep, but for one enrolled again and not yet through its
lend_return (39 to 47): that one holds `x`'s chain, which the walker
holds.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Concurrency.LendLock
open Model

variable {n : Nat} {s : Sys n}

/-- The per-CPU clauses. -/
structure OrdCpu (c : Cpu) : Prop where
  /-- The walk stands at or above its own lock. -/
  xAbove : (82 ≤ c.pc ∧ c.pc ≤ 214) → c.l "l" ≤ c.l "x"
  /-- The next hop is above where the walk stands. -/
  l2Above : (160 ≤ c.pc ∧ c.pc ≤ 213) → c.l "l2" = 0 ∨ c.l "x" < c.l "l2"

/-- **The order's invariant.** -/
def OInv (s : Sys n) : Prop := ∀ c, OrdCpu (s.cpu c)

/-! ## The table -/

/-- The instruction brings its CPU into neither clause's range and
assigns no local a clause reads. -/
def oOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && (ins.nextPcs p).all fun q =>
    stayOK (rg 82 214) ["l", "x"] p q ins.def? && stayOK (rg 160 213) ["l2", "x"] p q ins.def?

def oPcs : List Nat := [81, 159, 213]

set_option maxRecDepth 100000 in
theorem tblO : allPcs progL.1 351 (fun p => oPcs.contains p) oOK = true := by
  decide +kernel

theorem OrdCpu.keep {c c' : Cpu} {d : Option String} (h : OrdCpu c)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (k1 : stayOK (rg 82 214) ["l", "x"] c.pc c'.pc d = true)
    (k2 : stayOK (rg 160 213) ["l2", "x"] c.pc c'.pc d = true) : OrdCpu c' := by
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 82 214) k1 (rg_iff.2 hq)
    rw [hl _ (a2 "l" (by simp)), hl _ (a2 "x" (by simp))]
    exact h.xAbove (rg_iff.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 160 213) k2 (rg_iff.2 hq)
    rw [hl _ (a2 "l2" (by simp)), hl _ (a2 "x" (by simp))]
    exact h.l2Above (rg_iff.1 a1)

/-- The invariant after a step of CPU `k`: its clauses at the new
pc. No clause reads a shared word. -/
theorem OInv.mk (hO : OInv s) (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (hk : OrdCpu c') : OInv { g := g', cpu := upd s.cpu k c', ctx := ctx } := by
  intro c
  show OrdCpu (upd s.cpu k c' c)
  by_cases e : c = k
  · subst e; rw [upd_same]; exact hk
  · rw [upd_ne _ _ _ _ e]; exact hO c

theorem neutral_o {k : Fin n} {v : Nat} {ins : Instr} (hO : OInv s)
    (hi : prog[(s.cpu k).pc]? = some ins) (hx : oOK (s.cpu k).pc ins = true) :
    OInv (step prog s k v) := by
  simp only [oOK, Bool.and_eq_true, List.all_eq_true] at hx
  obtain ⟨hpl, hq⟩ := hx
  rw [step_plain hi hpl]
  obtain ⟨q1, q2⟩ := hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
  exact hO.mk k ((hO k).keep (exec_frame s.g (s.cpu k) v ins) q1 q2)

/-! ## The cases by name -/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- The walk's read of where the thread it lends to sleeps: no lock,
or a lock above the one the walk stands at. -/
theorem l2_read (hI : Inv s) (hC : CInv s) (hA : AsleepAbove s) (k : Fin n)
    (hp : (s.cpu k).pc = 159) :
    s.g "on" ((s.cpu k).l "o") = 0 ∨ (s.cpu k).l "x" < s.g "on" ((s.cpu k).l "o") := by
  by_cases hv : s.g "on" ((s.cpu k).l "o") = 0
  · exact Or.inl hv
  right
  have hpin : pinP (s.cpu k).pc :=
    show (84 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 87) ∨ (95 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 159) by omega
  have hr : ¬ ((s.cpu k).l "o" = 0 ∨ n < (s.cpu k).l "o") := fun h => hv (hC.onDead _ h)
  obtain ⟨j, ej⟩ : ∃ j : Fin n, j.val + 1 = (s.cpu k).l "o" :=
    ⟨⟨(s.cpu k).l "o" - 1, by omega⟩, by show (s.cpu k).l "o" - 1 + 1 = _; omega⟩
  have hcand := hC.pinned k hpin (by omega)
  rw [← ej] at hv hcand ⊢
  obtain ⟨hjp, hjl⟩ := hA j hv
  have hla := (hI.cpu j).lAbove (by omega)
  have hidj := hI.ids j
  rw [hjl]
  rcases hcand with e | ⟨k2, e1, e2, e3⟩
  · have := (hI.cpu j).ownsA (Or.inr (Or.inr (Or.inl (by omega)))) _ (by rw [hidj]; exact e)
    omega
  · have ek : k2 = j := Fin.ext (by omega)
    rw [ek] at e2 e3
    exfalso
    rcases e3 with e3 | e3
    · unfold relWin at e3; omega
    · unfold tranWin at e3
      rcases e3 with ⟨-, -, h0⟩ | e3 | e3 | e3 | e3
      · rw [hidj] at h0; exact hv h0
      · omega
      · omega
      · omega
      · have hj : Holds (s.cpu j) ((s.cpu j).l "l") :=
          outHolds (show (30 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 33) ∨
            (37 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 218) by omega)
        rw [e2] at hj
        have ejk := hI.chains.one j k _ hj (pin_holds hpin)
        rw [ejk] at e3
        omega

theorem o_81 (hO : OInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 81) :
    OInv (step prog s k v) := by
  step_simp hp prog_eq
  exact hO.mk k ⟨fun _ => by simp [upd_apply], fun hq => by dsimp only at hq; omega⟩

theorem o_159 (hI : Inv s) (hC : CInv s) (hA : AsleepAbove s) (hO : OInv s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 159) : OInv (step prog s k v) := by
  have hx := (hO k).xAbove (by omega)
  have hr := l2_read hI hC hA k hp
  step_simp hp prog_eq
  exact hO.mk k ⟨fun _ => by simpa [upd_apply] using hx, fun _ => by simpa [upd_apply] using hr⟩

theorem o_213 (hI : Inv s) (hO : OInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 213) :
    OInv (step prog s k v) := by
  have hx := (hO k).xAbove (by omega)
  have h2 := (hO k).l2Above (by omega)
  have hpos := (hI.cpu k).l2Pos (by omega)
  step_simp hp prog_eq
  refine hO.mk k ⟨fun _ => ?_, fun hq => by dsimp only at hq; omega⟩
  simp only [upd_apply]
  simp
  omega

/-! ## Every step, every reachable state -/

theorem ord_step (hI : Inv s) (hC : CInv s) (hA : AsleepAbove s) (hO : OInv s) (k : Fin n)
    (v : Nat) : OInv (step prog s k v) := by
  by_cases hN' : 351 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hO
  have hN : (s.cpu k).pc < 351 := by omega
  cases hx : oPcs.contains (s.cpu k).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblO hN hx
    rw [← progL.2] at hi
    exact neutral_o hO hi ho
  | true =>
    simp only [oPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    rcases hx with hp | hp | hp
    · exact o_81 hO k v hp
    · exact o_159 hI hC hA hO k v hp
    · exact o_213 hI hO k v hp

theorem ord_init : OInv (init n) := fun c => by
  refine ⟨?_, ?_⟩ <;> intro hq <;> simp [init] at hq

/-- **The order's invariant, of every reachable state.** -/
theorem ord_reach (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    OInv s := by
  induction h with
  | refl => exact ord_init
  | next i v hr ih =>
    obtain ⟨hI, -, -⟩ := vinv_reach hn hr
    exact ord_step hI (cinv_reach hn hr) (asleep_above hn hr) ih i v

/-! ## The theorems -/

/-- Lock order: a CPU waits for a chain only while every chain it
holds has a lower index (lend_walk2_inv.lean's `LockOrder`; the
chain waited for is `wch`). -/
def LockOrder (s : Sys n) : Prop :=
  ∀ c : Fin n, waitP (s.cpu c).pc → ∀ b, Holds (s.cpu c) b → b < wch (s.cpu c)

/-- Of two chains one CPU holds, the lower is its own lock's, held
by the block path (lend_walk2_inv.lean's `TwoChains`). -/
def TwoChainsAscend (s : Sys n) : Prop :=
  ∀ c : Fin n, ∀ b b', Holds (s.cpu c) b → Holds (s.cpu c) b' → b < b' →
    b = (s.cpu c).l "l" ∧ outerP (s.cpu c).pc

/-- The hop bound: a walk stands at a lock at or above its own
(lend_walk2_inv.lean's `HopBound`). -/
def HopBound (s : Sys n) : Prop :=
  ∀ c : Fin n, (82 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 214) →
    (s.cpu c).l "l" ≤ (s.cpu c).l "x" ∧ (s.cpu c).l "x" ≤ NLOCKS

/-- A walk moves only upward: at its move (213) the lock it goes to
is a lock above the one it stands at. -/
def HopAscends (s : Sys n) : Prop :=
  ∀ c : Fin n, (167 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 213) →
    (s.cpu c).l "x" < (s.cpu c).l "l2" ∧ (s.cpu c).l "l2" ≤ NLOCKS

/-- The clause `xAbove`. -/
theorem x_above (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s)
    (c : Fin n) (hp : 82 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 214) :
    (s.cpu c).l "l" ≤ (s.cpu c).l "x" :=
  (ord_reach hn h c).xAbove hp

/-- The clause `l2Above`. -/
theorem l2_above (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s)
    (c : Fin n) (hp : 160 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 213) :
    (s.cpu c).l "l2" = 0 ∨ (s.cpu c).l "x" < (s.cpu c).l "l2" :=
  (ord_reach hn h c).l2Above hp

/-- **Lock order.** Only the walk's hop waits with a chain held: its
own lock's, and the chain it waits for is that of a lock above where
the walk stands, which is at or above its own. -/
theorem lock_order (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    LockOrder s := by
  intro c hw b hb
  obtain ⟨hI, -, -⟩ := vinv_reach hn h
  have hO := ord_reach hn h c
  have hw' : (25 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 29) ∨ (171 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 175) ∨
      (243 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 247) := hw
  have hb' : (((30 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 33) ∨ (37 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 218)) ∨
      (248 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 343)) ∧ b = (s.cpu c).l "l" ∨
      (((176 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 179) ∨ (183 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 186) ∨
        (189 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 213)) ∧ b = (s.cpu c).l "l2") ∨
      (((s.cpu c).pc = 214 ∨ (82 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 90) ∨
        (95 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 162)) ∧
        ((s.cpu c).l "x" ≠ (s.cpu c).l "l" ∧ b = (s.cpu c).l "x")) := hb
  have hhop : 171 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 175 := by omega
  have hbl : b = (s.cpu c).l "l" := by omega
  have hch := (hI.cpu c).chHop (by omega)
  have hpos := (hI.cpu c).l2Pos (by omega)
  have hx := hO.xAbove (by omega)
  have h2 := hO.l2Above (by omega)
  have hwc : wch (s.cpu c) = (s.cpu c).l "ch" := by
    have hh : hopP (s.cpu c).pc := ⟨by omega, by omega⟩
    simp only [wch, eq_true hh, ↓reduceIte]
  rw [hwc, hch, hbl]
  omega

/-- **The ascending half of two_chains.** -/
theorem two_chains_ascend (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
    (h : Reach prog (init n) s) : TwoChainsAscend s := by
  intro c b b' hb hb2 hlt
  obtain ⟨hI, -, -⟩ := vinv_reach hn h
  have hO := ord_reach hn h c
  have hx := hO.xAbove
  have h2 := hO.l2Above
  have hpos := (hI.cpu c).l2Pos
  have hb' : (((30 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 33) ∨ (37 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 218)) ∨
      (248 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 343)) ∧ b = (s.cpu c).l "l" ∨
      (((176 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 179) ∨ (183 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 186) ∨
        (189 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 213)) ∧ b = (s.cpu c).l "l2") ∨
      (((s.cpu c).pc = 214 ∨ (82 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 90) ∨
        (95 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 162)) ∧
        ((s.cpu c).l "x" ≠ (s.cpu c).l "l" ∧ b = (s.cpu c).l "x")) := hb
  have hb2' : (((30 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 33) ∨
      (37 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 218)) ∨
      (248 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 343)) ∧ b' = (s.cpu c).l "l" ∨
      (((176 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 179) ∨ (183 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 186) ∨
        (189 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 213)) ∧ b' = (s.cpu c).l "l2") ∨
      (((s.cpu c).pc = 214 ∨ (82 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 90) ∨
        (95 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 162)) ∧
        ((s.cpu c).l "x" ≠ (s.cpu c).l "l" ∧ b' = (s.cpu c).l "x")) := hb2
  show b = (s.cpu c).l "l" ∧
    ((30 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 33) ∨ (37 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 218))
  by_cases hr1 : 82 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 214
  · have hx' := hx hr1
    by_cases hr2 : 167 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 213
    · have h2' := h2 (by omega)
      have hpos' := hpos (by omega)
      omega
    · omega
  · omega

/-- **The hop bound.** -/
theorem hop_bound (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    HopBound s := by
  intro c hp
  obtain ⟨hI, -, -⟩ := vinv_reach hn h
  exact ⟨(ord_reach hn h c).xAbove hp, ((hI.cpu c).xB hp).2⟩

/-- **A walk moves only upward.** -/
theorem hop_ascends (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    HopAscends s := by
  intro c hp
  obtain ⟨hI, -, -⟩ := vinv_reach hn h
  have h2 := (ord_reach hn h c).l2Above (by omega)
  have hpos := (hI.cpu c).l2Pos (by omega)
  exact ⟨by omega, (hI.cpu c).l2B (by omega)⟩

/-- info: 'Concurrency.LendLock.ord_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ord_reach

/-- info: 'Concurrency.LendLock.lock_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lock_order

/-- info: 'Concurrency.LendLock.two_chains_ascend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms two_chains_ascend

/-- info: 'Concurrency.LendLock.hop_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hop_bound

/-- info: 'Concurrency.LendLock.hop_ascends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hop_ascends

end Concurrency.LendLock
