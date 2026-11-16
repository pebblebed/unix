-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_cover
import concurrency.lend_walk2_count

/-!
# concurrency/lendlock_count.lean

The lending is counted, of concurrency/lendlock.lean's listing
(PLAN.md, "G8f"): lend_walk2_count.lean carried to this listing.
lend.lean's equation over the locks' records,

  lent(t, p) = back(t, p) + the records that lend t level p
                          + the CPUs between a count and its words

(`Cnt.cnt`; `lockSum` and `lk` are that module's, `J` this listing's
pcs), a layer on lendlock_cover.lean's `Cov`. Of every state the
listing reaches on at most four CPUs (`n + n ≤ 8`), under SC.

  `lend_counts`      the equation, of every reachable state
  `lends_counted`    a record that lends is counted, at every
                     instant (the simulator's `C:`, lend.lean's
                     lent_covers)
  `epri_covers`      so the effective priority computed from the
                     counts (lend.lean's `best`) is at least the
                     level of every record that lends to the thread
  `hop_covers`       with `hop_lends`: when a hop is done with
                     lend_inherit, the effective priority of the
                     thread it read is at least as good as the level
                     the walk carries
  `counted_attained` nothing is counted that nobody lends
  `counts_exact`     with no CPU between a count and its words, so
                     with no chain lock held, the count is the
                     records that lend, exactly (the simulator's
                     `C=`)

A CPU is between a count and its words (`J`) only inside
lend_return, lend_inherit and lend_waive, under the chain of the
lock whose record it is at (`j_holds`).

What is not the family's: nothing in the statements. The listing's
fast path of the release and its spin touch no count and no record.
The assumption is lendlock.lean's: a count is a natural number here
and a 64-bit word in the C (concurrency/INVARIANTS.md, "Priority is
lent", states the no-wrap assumption).

The method is lendlock_flag.lean's: the carry a Bool of an
instruction (`cnOK`, `tblN`), the counts' and the words' steps a
case each over three lemmas (`Cnt.keep`, `Cnt.count`, `Cnt.words`).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Concurrency.LendLock
open Model
open Concurrency.LendWalk2.Base (lk lockSum lockSum_step lk_le_lockSum lockSum_zero)

variable {n : Nat} {s : Sys n}

/-- What a CPU holds of a count that its record's words do not show:
a `lent` added before the words are set, a `back` not yet added
after they are changed. -/
def J (t p : Nat) (c : Cpu) : Nat :=
  if ((c.pc = 117 ∨ c.pc = 118 ∨ c.pc = 123 ∨ c.pc = 146 ∨ c.pc = 147 ∨ c.pc = 152 ∨ c.pc = 323 ∨
        c.pc = 324 ∨ c.pc = 329) ∧ t = c.l "t" ∧ p = c.l "p") ∨
      ((c.pc = 48 ∨ c.pc = 124 ∨ c.pc = 153 ∨ c.pc = 257 ∨ c.pc = 330) ∧ t = c.l "t" ∧
        p = c.l "e") ∨
      (c.pc = 135 ∧ t = c.l "i" ∧ p = c.l "e") then 1 else 0

/-- The levels a CPU has in hand are levels (lendlock_inv.lean has
the walk's `p`, `pB`). -/
structure CntOK (c : Cpu) : Prop where
  pBR : (316 ≤ c.pc ∧ c.pc ≤ 333) → c.l "p" < 4
  eB : ((47 ≤ c.pc ∧ c.pc ≤ 48) ∨ (121 ≤ c.pc ∧ c.pc ≤ 124) ∨ (134 ≤ c.pc ∧ c.pc ≤ 135) ∨
    (256 ≤ c.pc ∧ c.pc ≤ 257) ∨ (327 ≤ c.pc ∧ c.pc ≤ 330)) → c.l "e" < 4

/-- **The counts' invariant.** -/
structure Cnt (s : Sys n) : Prop where
  cpu : ∀ c, CntOK (s.cpu c)
  tepB : ∀ u, s.g "tepri" u < 4
  inhR : ∀ b, s.g "inh" b ≠ 0 → 1 ≤ b ∧ b ≤ NLOCKS
  /-- A thread's count at a level is the records that lend it that
  level, and the CPUs between a count and its words. -/
  cnt : ∀ t p, t ≠ 0 → p < 4 →
    s.g "lent" (t * 4 + p) =
      s.g "back" (t * 4 + p) + lockSum s.g t p NLOCKS + cpuSum s.cpu (J t p)

/-! ## Across a step -/

theorem cnt_upd {P : Cpu → Prop} (h : ∀ c : Fin n, P (s.cpu c)) (k : Fin n) (c' : Cpu)
    (hc : P c') : ∀ c, P (upd s.cpu k c' c) := by
  intro c
  by_cases e : c = k
  · subst e; rw [upd_same]; exact hc
  · rw [upd_ne _ _ _ _ e]; exact h c

/-- A step that writes no count and no record. -/
theorem Cnt.keep (h : Cnt s) (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (hl : g' "lent" = s.g "lent") (hb : g' "back" = s.g "back")
    (hi : g' "inh" = s.g "inh") (ht : g' "tepri" = s.g "tepri")
    (hc : CntOK c') (hJ : ∀ t p, J t p c' = J t p (s.cpu k)) :
    Cnt { g := g', cpu := upd s.cpu k c', ctx := ctx } := by
  refine ⟨cnt_upd h.cpu k c' hc, fun u => ?_, fun b hb' => ?_, fun t p ht' hp' => ?_⟩
  · show g' "tepri" u < 4
    rw [ht]; exact h.tepB u
  · replace hb' : g' "inh" b ≠ 0 := hb'
    rw [hi] at hb'; exact h.inhR b hb'
  · show g' "lent" (t * 4 + p) =
      g' "back" (t * 4 + p) + lockSum g' t p NLOCKS + cpuSum (upd s.cpu k c') (J t p)
    have h1 := h.cnt t p ht' hp'
    have h2 := cpuSum_upd s.cpu k c' (J t p)
    have h3 := (lockSum_step s.g g' t p 0 (fun b _ => by unfold lk; rw [hi, ht]) NLOCKS).2
      (by omega)
    rw [hl, hb, h3, hJ] at *
    omega

/-- A step that adds to a count: `lent` or `back`. -/
theorem Cnt.count (h : Cnt s) (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (hi : g' "inh" = s.g "inh") (ht : g' "tepri" = s.g "tepri")
    (hc : CntOK c')
    (hcnt : ∀ t p, t ≠ 0 → p < 4 →
      g' "lent" (t * 4 + p) + s.g "back" (t * 4 + p) + J t p (s.cpu k) =
      s.g "lent" (t * 4 + p) + g' "back" (t * 4 + p) + J t p c') :
    Cnt { g := g', cpu := upd s.cpu k c', ctx := ctx } := by
  refine ⟨cnt_upd h.cpu k c' hc, fun u => ?_, fun b hb' => ?_, fun t p ht' hp' => ?_⟩
  · show g' "tepri" u < 4
    rw [ht]; exact h.tepB u
  · replace hb' : g' "inh" b ≠ 0 := hb'
    rw [hi] at hb'; exact h.inhR b hb'
  · show g' "lent" (t * 4 + p) =
      g' "back" (t * 4 + p) + lockSum g' t p NLOCKS + cpuSum (upd s.cpu k c') (J t p)
    have h1 := h.cnt t p ht' hp'
    have h2 := cpuSum_upd s.cpu k c' (J t p)
    have h3 := (lockSum_step s.g g' t p 0 (fun b _ => by unfold lk; rw [hi, ht]) NLOCKS).2
      (by omega)
    have h4 := hcnt t p ht' hp'
    rw [h3]
    omega

/-- A step that writes a word of the record of lock `x`. -/
theorem Cnt.words (h : Cnt s) (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt} (x : Nat)
    (hl : g' "lent" = s.g "lent") (hb : g' "back" = s.g "back")
    (hfr : ∀ b, b ≠ x → g' "inh" b = s.g "inh" b ∧ g' "tepri" b = s.g "tepri" b)
    (hx : 1 ≤ x ∧ x ≤ NLOCKS)
    (hc : CntOK c')
    (htep : g' "tepri" x < 4)
    (hcnt : ∀ t p, t ≠ 0 → p < 4 →
      lk s.g t p x + J t p (s.cpu k) = lk g' t p x + J t p c') :
    Cnt { g := g', cpu := upd s.cpu k c', ctx := ctx } := by
  refine ⟨cnt_upd h.cpu k c' hc, fun u => ?_, fun b hb' => ?_, fun t p ht' hp' => ?_⟩
  · show g' "tepri" u < 4
    by_cases e : u = x
    · rw [e]; exact htep
    · rw [(hfr u e).2]; exact h.tepB u
  · replace hb' : g' "inh" b ≠ 0 := hb'
    by_cases e : b = x
    · rw [e]; exact hx
    · rw [(hfr b e).1] at hb'; exact h.inhR b hb'
  · show g' "lent" (t * 4 + p) =
      g' "back" (t * 4 + p) + lockSum g' t p NLOCKS + cpuSum (upd s.cpu k c') (J t p)
    have h1 := h.cnt t p ht' hp'
    have h2 := cpuSum_upd s.cpu k c' (J t p)
    have h3 := (lockSum_step s.g g' t p x (fun b e => by
      unfold lk; rw [(hfr b e).1, (hfr b e).2]) NLOCKS).1 hx
    have h4 := hcnt t p ht' hp'
    rw [hl, hb]
    omega

/-! ## The table -/

/-- The pcs at which a CPU holds something of a count. -/
def jB (p : Nat) : Bool :=
  p == 117 || p == 118 || p == 123 || p == 146 || p == 147 || p == 152 || p == 323 || p == 324 ||
  p == 329 || p == 48 || p == 124 || p == 153 || p == 257 || p == 330 || p == 135

theorem J_out {c : Cpu} (h : jB c.pc = false) (t p : Nat) : J t p c = 0 := by
  simp only [jB, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  unfold J
  split
  · rename_i hc; omega
  · rfl

def nPBR (p : Nat) : Bool := rg 316 333 p
def nEB (p : Nat) : Bool := rg 47 48 p || rg 121 124 p || rg 134 135 p || rg 256 257 p || rg 327 330 p

/-- The instruction writes no count and no record, is at no pc of
`J` and goes to none, and brings its CPU into no range of `CntOK`. -/
def cnOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "lent" && ins.keepsW "back" && ins.keepsW "inh" &&
  ins.keepsW "tepri" && !jB p &&
  (ins.nextPcs p).all fun q =>
    !jB q && stayOK nPBR ["p"] p q ins.def? && stayOK nEB ["e"] p q ins.def?

def nPcs : List Nat :=
  [46, 47, 48, 116, 117, 118, 120, 122, 123, 124, 133, 134, 135, 141, 142, 143, 145, 146, 147,
   149, 150, 151, 152, 153, 154, 255, 256, 257, 315, 322, 323, 324, 326, 328, 329, 330]

set_option maxRecDepth 100000 in
theorem tblN : allPcs progL.1 351 (fun p => nPcs.contains p) cnOK = true := by
  decide +kernel

theorem CntOK.keep {c c' : Cpu} {d : Option String} (h : CntOK c)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (k1 : stayOK nPBR ["p"] c.pc c'.pc d = true) (k2 : stayOK nEB ["e"] c.pc c'.pc d = true) :
    CntOK c' := by
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨a1, a2⟩ := stay_sound (R := nPBR) k1 (by simp only [nPBR, rg_iff]; omega)
    simp only [nPBR, rg_iff] at a1
    rw [hl _ (a2 "p" (by simp))]
    exact h.pBR (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := nEB) k2
      (by simp only [nEB, Bool.or_eq_true, rg_iff]; omega)
    simp only [nEB, Bool.or_eq_true, rg_iff] at a1
    rw [hl _ (a2 "e" (by simp))]
    exact h.eB (by omega)

theorem neutral_n {k : Fin n} {v : Nat} {ins : Instr} (h : Cnt s)
    (hi : prog[(s.cpu k).pc]? = some ins) (hx : cnOK (s.cpu k).pc ins = true) :
    Cnt (step prog s k v) := by
  simp only [cnOK, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hx
  obtain ⟨⟨⟨⟨⟨⟨hpl, k1⟩, k2⟩, k3⟩, k4⟩, hj⟩, hq⟩ := hx
  rw [step_plain hi hpl]
  obtain ⟨⟨q1, q2⟩, q3⟩ := hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
  exact h.keep k (exec_keepsW k1 _ _ _) (exec_keepsW k2 _ _ _) (exec_keepsW k3 _ _ _)
    (exec_keepsW k4 _ _ _) ((h.cpu k).keep (exec_frame _ _ _ _) q2 q3)
    (fun t p => by rw [J_out q1, J_out hj])

/-! ## The cases by name -/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- Two levels below NPRIO: the count's index names the thread and
the level. -/
theorem idx_inj {t p a q : Nat} (hp : p < 4) (hq : q < 4) :
    t * 4 + p = a * 4 + q ↔ t = a ∧ p = q := by omega

/-- A `lent` added: the CPU holds one more of that count. -/
theorem Cnt.lentAdd (h : Cnt s) (k : Fin n) {c' : Cpu} {ctx : Nat → Ctxt} (a q : Nat)
    (hq : q < 4) (hc : CntOK c')
    (hJ : ∀ t p, J t p c' = J t p (s.cpu k) + (if t = a ∧ p = q then 1 else 0)) :
    Cnt { g := s.g.set "lent" (a * 4 + q) (s.g "lent" (a * 4 + q) + 1), cpu := upd s.cpu k c',
          ctx := ctx } := by
  refine h.count k (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def]) hc
    (fun t p ht hp => ?_)
  rw [hJ t p]
  by_cases e : t = a ∧ p = q
  · obtain ⟨rfl, rfl⟩ := e
    simp [Store.set_def] <;> omega
  · have : t * 4 + p ≠ a * 4 + q := fun e' => e ((idx_inj hp hq).1 e')
    simp [Store.set_def, this, e] <;> omega

/-- A `back` added: the CPU holds one less. -/
theorem Cnt.backAdd (h : Cnt s) (k : Fin n) {c' : Cpu} {ctx : Nat → Ctxt} (a q : Nat)
    (hq : q < 4) (hc : CntOK c')
    (hJ : ∀ t p, J t p (s.cpu k) = J t p c' + (if t = a ∧ p = q then 1 else 0)) :
    Cnt { g := s.g.set "back" (a * 4 + q) (s.g "back" (a * 4 + q) + 1), cpu := upd s.cpu k c',
          ctx := ctx } := by
  refine h.count k (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def]) hc
    (fun t p ht hp => ?_)
  rw [hJ t p]
  by_cases e : t = a ∧ p = q
  · obtain ⟨rfl, rfl⟩ := e
    simp [Store.set_def] <;> omega
  · have : t * 4 + p ≠ a * 4 + q := fun e' => e ((idx_inj hp hq).1 e')
    simp [Store.set_def, this, e] <;> omega

set_option hygiene false in
/-- The stepping CPU's two clauses at its new pc. -/
macro "jk " hp:ident : tactic => `(tactic| (
  refine ⟨?_, ?_⟩
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (h.cpu k).pBR (by dsimp only at hq; omega)
        first | (simp [upd_apply]; done) | (simpa [upd_apply] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (h.cpu k).eB (by dsimp only at hq; omega)
        first | (simp [upd_apply]; done) | (simpa [upd_apply] using hf)))
    | rotate_left))

/-- A load of the level a record lends: a level. -/
theorem n_lde (h : Cnt s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 46 ∨ (s.cpu k).pc = 120 ∨ (s.cpu k).pc = 133 ∨ (s.cpu k).pc = 255 ∨
      (s.cpu k).pc = 326) : Cnt (step prog s k v) := by
  rcases hp with hp | hp | hp | hp | hp
  all_goals
    step_simp hp prog_eq
    refine h.keep k rfl rfl rfl rfl ?_ (fun t p => by simp [J, hp])
    jk hp
    intro _; simpa [upd_apply] using h.tepB _

/-- The release found a level among the sleepers that remain. -/
theorem n_315 (h : Cnt s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 315) :
    Cnt (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine h.keep k rfl rfl rfl rfl ?_ (fun t p => by simp [J, hp])
    jk hp
    intro _; exact of_decide_eq_true hc
  · refine h.keep k rfl rfl rfl rfl ?_ (fun t p => by simp [J, hp])
    jk hp

/-- The lock whose record the CPU is at is a lock. -/
theorem ts_lock (hI : Inv s) (hF : FInv s) (k : Fin n)
    (hp : (43 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 47) ∨ (110 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 147) ∨
      (252 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 256) ∨ (316 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 333)) :
    1 ≤ (s.cpu k).l "ts" ∧ (s.cpu k).l "ts" ≤ NLOCKS := by
  rcases hp with hp | hp | hp | hp
  · rw [(hF.cpu k).tsBlk (by omega)]; exact (hI.cpu k).lRange (by omega)
  · rw [(hF.cpu k).tsX (by omega)]; exact (hI.cpu k).xB (by omega)
  · rw [(hF.cpu k).tsRel (by omega)]
    have h1 := (hI.cpu k).relL (by omega)
    have h2 := (hI.cpu k).topB
    omega
  · rw [(hF.cpu k).tsRel (by omega)]
    have h1 := (hI.cpu k).relL (by omega)
    have h2 := (hI.cpu k).topB
    omega

/-- lend_inherit counts the level it is about to lend. -/
theorem n_lent (hI : Inv s) (hF : FInv s) (hV : Cov s) (h : Cnt s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 116 ∨ (s.cpu k).pc = 122 ∨ (s.cpu k).pc = 145 ∨ (s.cpu k).pc = 322 ∨
      (s.cpu k).pc = 328) : Cnt (step prog s k v) := by
  have hpb : (s.cpu k).l "p" < 4 := by
    by_cases hw : (s.cpu k).pc ≤ 215
    · simpa [NPRIO, Concurrency.Lend.NPRIO] using (hI.cpu k).pB (by omega)
    · exact (h.cpu k).pBR (by omega)
  rcases hp with hp | hp | hp | hp | hp
  all_goals
    step_simp hp prog_eq
    refine h.lentAdd k _ _ hpb ?_ (fun t p => by simp [J, hp, upd_apply])
    jk hp

/-- The old level is given back: by lend_return, by lend_inherit
after a raise, by the waive. -/
theorem n_back (hI : Inv s) (hF : FInv s) (hV : Cov s) (h : Cnt s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 48 ∨ (s.cpu k).pc = 124 ∨ (s.cpu k).pc = 135 ∨ (s.cpu k).pc = 257 ∨
      (s.cpu k).pc = 330) : Cnt (step prog s k v) := by
  have heb : (s.cpu k).l "e" < 4 := (h.cpu k).eB (by omega)
  rcases hp with hp | hp | hp | hp | hp
  all_goals
    step_simp hp prog_eq
    refine h.backAdd k _ _ heb ?_ (fun t p => by simp [J, hp, upd_apply])
    jk hp

set_option hygiene false in
/-- A write of a record's word, the equation of `lk` and `J` left. -/
macro "jwr " hp:ident : tactic => `(tactic| (
  have hx := ts_lock hI hF k (by omega)
  step_simp $hp prog_eq
  refine h.words k ((s.cpu k).l "ts") (by first | rfl | (funext y; simp [Store.set_def]))
    (by first | rfl | (funext y; simp [Store.set_def]))
    (fun b hb => by simp [Store.set_def, hb]) hx ?_ ?_ (fun t p ht hp4 => ?_)
  · jk $hp))

/-- The record's thread cleared: what it lent is owed back. -/
theorem n_clr (hI : Inv s) (hF : FInv s) (hV : Cov s) (h : Cnt s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 47 ∨ (s.cpu k).pc = 256) : Cnt (step prog s k v) := by
  rcases hp with hp | hp
  all_goals
    have hi := (hV.cpu k).iRd (by omega)
    have him := (hV.cpu k).iMine (by omega)
    have he := (hV.cpu k).eRd (by omega)
    jwr hp
    · simpa [Store.set_def] using h.tepB _
    · have e1 : s.g "inh" ((s.cpu k).l "ts") = (s.cpu k).l "t" := by rw [← hi]; exact him
      by_cases e : t = (s.cpu k).l "t" ∧ p = (s.cpu k).l "e"
      · obtain ⟨rfl, rfl⟩ := e
        simp [lk, J, hp, upd_apply, Store.set_def, e1, ← he, ht]
      · have e' : ¬ (t = (s.cpu k).l "t" ∧ p = s.g "tepri" ((s.cpu k).l "ts")) := by
          rw [← he]; exact e
        simp [lk, J, hp, upd_apply, Store.set_def, e1, e, e', ht]

theorem n_134 (hI : Inv s) (hF : FInv s) (hV : Cov s) (h : Cnt s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 134) : Cnt (step prog s k v) := by
  have hi := (hV.cpu k).iRd (by omega)
  have he := (hV.cpu k).eRd (by omega)
  jwr hp
  · simpa [Store.set_def] using h.tepB _
  · by_cases e : t = (s.cpu k).l "i" ∧ p = (s.cpu k).l "e"
    · obtain ⟨rfl, rfl⟩ := e
      simp [lk, J, hp, upd_apply, Store.set_def, ← hi, ← he, ht]
    · have e' : ¬ (t = s.g "inh" ((s.cpu k).l "ts") ∧ p = s.g "tepri" ((s.cpu k).l "ts")) := by
        rw [← he, ← hi]; exact e
      simp [lk, J, hp, upd_apply, Store.set_def, e, e', ht]

/-- The level written before the thread: the record lends to nobody
yet, and the count is still the CPU's. -/
theorem n_lvl0 (hI : Inv s) (hF : FInv s) (hV : Cov s) (h : Cnt s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 117 ∨ (s.cpu k).pc = 146 ∨ (s.cpu k).pc = 323) :
    Cnt (step prog s k v) := by
  have hpb : (s.cpu k).l "p" < 4 := by
    by_cases hw : (s.cpu k).pc ≤ 215
    · simpa [NPRIO, Concurrency.Lend.NPRIO] using (hI.cpu k).pB (by omega)
    · exact (h.cpu k).pBR (by omega)
  rcases hp with hp | hp | hp
  all_goals
    have hn := (hV.cpu k).none (by omega)
    jwr hp
    · simpa [Store.set_def] using hpb
    · have e0 : t ≠ 0 := ht
      simp [lk, J, hp, upd_apply, Store.set_def, hn, e0]

/-- The thread written: the record shows what the CPU counted. -/
theorem n_inh (hI : Inv s) (hF : FInv s) (hV : Cov s) (h : Cnt s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 118 ∨ (s.cpu k).pc = 147 ∨ (s.cpu k).pc = 324) :
    Cnt (step prog s k v) := by
  rcases hp with hp | hp | hp
  all_goals
    have hn := (hV.cpu k).none (by omega)
    have htp := (hV.cpu k).tepEq (by omega)
    jwr hp
    · simpa [Store.set_def] using h.tepB _
    · have e0 : t ≠ 0 := ht
      simp [lk, J, hp, upd_apply, Store.set_def, hn, htp, e0]

/-- A raise: the new level is the record's, the old one owed back. -/
theorem n_lvl1 (hI : Inv s) (hF : FInv s) (hV : Cov s) (h : Cnt s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 123 ∨ (s.cpu k).pc = 329) : Cnt (step prog s k v) := by
  have hpb : (s.cpu k).l "p" < 4 := by
    by_cases hw : (s.cpu k).pc ≤ 215
    · simpa [NPRIO, Concurrency.Lend.NPRIO] using (hI.cpu k).pB (by omega)
    · exact (h.cpu k).pBR (by omega)
  rcases hp with hp | hp
  all_goals
    have hm := (hV.cpu k).mine (by omega)
    have he := (hV.cpu k).eRd (by omega)
    jwr hp
    · simpa [Store.set_def] using hpb
    · by_cases e1 : t = (s.cpu k).l "t" <;> by_cases e2 : p = (s.cpu k).l "p" <;>
        by_cases e3 : p = (s.cpu k).l "e" <;>
        simp [lk, J, hp, upd_apply, Store.set_def, hm, ← he, e1, e2, e3] <;> omega

/-! ## Every step, every reachable state -/

theorem cnt_step (hI : Inv s) (hF : FInv s) (hV : Cov s) (h : Cnt s) (k : Fin n) (v : Nat) :
    Cnt (step prog s k v) := by
  by_cases hN' : 351 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact h
  have hN : (s.cpu k).pc < 351 := by omega
  by_cases hnv : (141 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 143) ∨ (149 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 154)
  · exact absurd hnv (hV.cpu k).never
  cases hx : nPcs.contains (s.cpu k).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblN hN hx
    rw [← progL.2] at hi
    exact neutral_n h hi ho
  | true =>
    simp only [nPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    have a1 := n_lde h k v
    have a2 := n_lent hI hF hV h k v
    have a3 := n_back hI hF hV h k v
    have a4 := n_clr hI hF hV h k v
    have a5 := n_lvl0 hI hF hV h k v
    have a6 := n_inh hI hF hV h k v
    have a7 := n_lvl1 hI hF hV h k v
    have a8 := n_134 hI hF hV h k v
    have a9 := n_315 h k v
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp
    all_goals first
      | exact a1 (by omega) | exact a2 (by omega) | exact a3 (by omega) | exact a4 (by omega)
      | exact a5 (by omega) | exact a6 (by omega) | exact a7 (by omega) | exact a8 (by omega)
      | exact a9 (by omega) | exact absurd (by omega) hnv

theorem cnt_init : Cnt (init n) where
  cpu := fun c => by constructor <;> simp [init]
  tepB := fun u => by simp [init]
  inhR := fun b hb => by simp [init] at hb
  cnt := fun t p ht _ => by
    have h1 : cpuSum (init n).cpu (J t p) = 0 := cpuSum_eq_zero (fun c => by simp [J, init])
    have h2 := lockSum_zero (init n).g t p (fun b => by simpa [init] using Ne.symm ht) NLOCKS
    rw [h1, h2]; rfl

/-- **The counts' invariant, of every reachable state.** -/
theorem cnt_reach (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    Cnt s := by
  induction h with
  | refl => exact cnt_init
  | next i v hr ih =>
    obtain ⟨hI, -, -⟩ := vinv_reach hn hr
    exact cnt_step hI (finv_reach hn hr) (cov_reach hn hr) ih i v

/-! ## The theorems -/

/-- **A count is its lenders.** What thread `t` has been lent at
level `p` and not given back is the records that lend it `p`, and
the CPUs between a count and the words (`J`). -/
theorem lend_counts (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s)
    (t p : Nat) (ht : t ≠ 0) (hp : p < NPRIO) :
    s.g "lent" (t * NPRIO + p) =
      s.g "back" (t * NPRIO + p) + lockSum s.g t p NLOCKS + cpuSum s.cpu (J t p) :=
  (cnt_reach hn h).cnt t p ht hp

/-- **Never less than is lent.** At every instant a record that lends
is counted: the count of its thread at its level stands above what
has been given back. -/
theorem lends_counted (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s)
    (b : Nat) (hb : s.g "inh" b ≠ 0) :
    s.g "back" (s.g "inh" b * NPRIO + s.g "tepri" b) <
      s.g "lent" (s.g "inh" b * NPRIO + s.g "tepri" b) := by
  have hI := cnt_reach hn h
  obtain ⟨h1, h2⟩ := hI.inhR b hb
  have hc := hI.cnt _ _ hb (hI.tepB b)
  have hle := lk_le_lockSum s.g (s.g "inh" b) (s.g "tepri" b) b NLOCKS h1 h2
  have : lk s.g (s.g "inh" b) (s.g "tepri" b) b = 1 := by simp [lk]
  show s.g "back" (s.g "inh" b * 4 + s.g "tepri" b) < s.g "lent" (s.g "inh" b * 4 + s.g "tepri" b)
  omega

/-- **Effective priority.** Computed from a base `b` and the counts
(lend.lean's `best`, what lend_epri returns of a quiet thread), it
is at least the level of every record that lends to the thread. -/
theorem epri_covers (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s)
    (u : Nat) (hu : s.g "inh" u ≠ 0) (b : Nat) :
    Concurrency.Lend.best s.g (s.g "inh" u) b ≤ s.g "tepri" u := by
  by_cases e : s.g "tepri" u < b
  · exact Concurrency.Lend.best_min _ _ _ _ e (lends_counted hn h u hu)
  · have := Concurrency.Lend.best_le s.g (s.g "inh" u) b; omega

/-- **What a hop leaves, in the counts.** When the walk has done with
lend_inherit at a lock, and while it holds that lock's chain, the
effective priority of the thread it read, computed from the counts
and any base, is at least as good as the walker's level. -/
theorem hop_covers (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s)
    (c : Fin n)
    (hp : (155 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 159) ∨
      (160 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 162 ∧ (s.cpu c).l "x" ≠ (s.cpu c).l "l"))
    (b : Nat) :
    Concurrency.Lend.best s.g ((s.cpu c).l "o") b ≤ (s.cpu c).l "p" := by
  obtain ⟨a1, a2, a3⟩ := hop_lends hn h c hp
  have := epri_covers hn h ((s.cpu c).l "x") (by rw [a1]; exact a2) b
  rw [a1] at this
  omega

/-- **Nothing is counted that nobody lends.** A count that stands
above what was given back has a record behind it, or a CPU in the
few instructions between a count and its words. -/
theorem counted_attained (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
    (h : Reach prog (init n) s) (t p : Nat) (ht : t ≠ 0) (hp : p < NPRIO)
    (hlt : s.g "back" (t * NPRIO + p) < s.g "lent" (t * NPRIO + p)) :
    0 < lockSum s.g t p NLOCKS ∨ ∃ c, 0 < J t p (s.cpu c) := by
  refine Classical.byContradiction fun hno => ?_
  have hz : cpuSum s.cpu (J t p) = 0 := cpuSum_eq_zero (fun c => by
    by_cases hz : J t p (s.cpu c) = 0
    · exact hz
    · exact absurd (Or.inr ⟨c, by omega⟩) hno)
  have h0 : lockSum s.g t p NLOCKS = 0 := by
    by_cases hz : lockSum s.g t p NLOCKS = 0
    · exact hz
    · exact absurd (Or.inl (by omega)) hno
  have := lend_counts hn h t p ht hp
  omega

/-- A CPU between a count and its words holds the chain of the lock
whose record it is at. -/
theorem j_holds (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s)
    (c : Fin n) (t p : Nat) (hj : 0 < J t p (s.cpu c)) :
    Holds (s.cpu c) ((s.cpu c).l "l") ∨ Holds (s.cpu c) ((s.cpu c).l "x") := by
  have hb : jB (s.cpu c).pc = true := by
    cases hb : jB (s.cpu c).pc with
    | true => rfl
    | false => rw [J_out hb] at hj; omega
  simp only [jB, Bool.or_eq_true, beq_iff_eq] at hb
  by_cases hw : 110 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 159
  · exact Or.inr (pin_holds (show (84 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 87) ∨
      (95 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 159) by omega))
  · by_cases hr : 248 ≤ (s.cpu c).pc
    · exact Or.inl (relHolds (show 248 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 343 by omega))
    · exact Or.inl (outHolds (show (30 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 33) ∨
        (37 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 218) by omega))

/-- **The counts are exact where no chain lock is held.** With no CPU
holding a chain lock, a thread's count at a level is the records
that lend it that level: the simulator's `C=`. -/
theorem counts_exact (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s)
    (hq : ∀ c : Fin n, ∀ b, ¬ Holds (s.cpu c) b) (t p : Nat) (ht : t ≠ 0) (hp : p < NPRIO) :
    s.g "lent" (t * NPRIO + p) = s.g "back" (t * NPRIO + p) + lockSum s.g t p NLOCKS := by
  have hz : cpuSum s.cpu (J t p) = 0 := cpuSum_eq_zero (fun c => by
    by_cases hz : J t p (s.cpu c) = 0
    · exact hz
    · rcases j_holds hn h c t p (by omega) with a | a
      · exact absurd a (hq c _)
      · exact absurd a (hq c _))
  have := lend_counts hn h t p ht hp
  omega

/-- info: 'Concurrency.LendLock.cnt_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cnt_reach

/-- info: 'Concurrency.LendLock.lends_counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lends_counted

/-- info: 'Concurrency.LendLock.epri_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms epri_covers

/-- info: 'Concurrency.LendLock.counts_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms counts_exact

end Concurrency.LendLock
