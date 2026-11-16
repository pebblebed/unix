-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_flag

/-!
# concurrency/lendlock_tso_scan.lean

What the two scans of the level heads read, of concurrency/
lendlock.lean's listing (PLAN.md, "G8j"): the walk's
`turnstile_best` (95 to 107) and the wake's (302 to 315) read the
heads of the turnstile they loaded from the lock's `lts` word, under
the lock's chain. concurrency/lendlock_tso.lean needs to know that
the turnstile is still the lock's at each head it reads, so that the
read is of a word the reading CPU claims; neither the first invariant
nor the view says so, because turnstile2.lean's program has no such
scan (the view's agents stand still while it runs).

The clauses (`ScanCpu`): from the load to the end of the scan the
local `tq` is the lock's `lts` word (`wq`, `rq`), not none past the
test of it (`wz`, `rz`), and in the wake's scan the level `p` is at
most NPRIO and the level read below it (`rp`, `rqp`). They hold
across another CPU's step because `lts` is written at 66 and 283
only, each by a holder of the written lock's chain, and the scanning
CPU holds the chain of the lock it scans (`Chains.one`).

The method is concurrency/lendlock_flag.lean's: a Bool of an
instruction and its pc (`scOK`), one table by the kernel over the
listing (`tblSc`, 342 of 351 instructions), and nine cases by name.
Proved of every reachable state, any number of CPUs, SC:
`sinv_reach`.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.LendLock
open Model

variable {n : Nat} {s : Sys n}

/-- The per-CPU clauses of the two scans. -/
structure ScanCpu (g : Store) (c : Cpu) : Prop where
  /-- The walk's scan reads the turnstile of the lock it stands at. -/
  wq : (96 ≤ c.pc ∧ c.pc ≤ 107) → c.l "tq" = g "lts" (c.l "x")
  wz : (98 ≤ c.pc ∧ c.pc ≤ 107) → c.l "tq" ≠ 0
  /-- The wake's scan reads the turnstile of the lock it releases. -/
  rq : (303 ≤ c.pc ∧ c.pc ≤ 314) → c.l "tq" = g "lts" (c.l "l")
  rz : (305 ≤ c.pc ∧ c.pc ≤ 314) → c.l "tq" ≠ 0
  /-- The wake's scan: its bound, and the level it reads below it. -/
  rp : (302 ≤ c.pc ∧ c.pc ≤ 315) → c.l "p" ≤ NPRIO
  rqp : (308 ≤ c.pc ∧ c.pc ≤ 310) → c.l "q" < c.l "p"

/-- **The scans' invariant.** -/
def SInv (s : Sys n) : Prop := ∀ c, ScanCpu s.g (s.cpu c)

/-! ## The table -/

/-- The instruction writes no `lts` word, and brings its CPU into no
clause's range nor assigns a local a clause in force reads. -/
def scOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "lts" &&
  (ins.nextPcs p).all fun q =>
    stayOK (rg 96 107) ["tq", "x"] p q ins.def? && stayOK (rg 98 107) ["tq"] p q ins.def? &&
    stayOK (rg 303 314) ["tq", "l"] p q ins.def? && stayOK (rg 305 314) ["tq"] p q ins.def? &&
    stayOK (rg 302 315) ["p"] p q ins.def? && stayOK (rg 308 310) ["q", "p"] p q ins.def?

/-- The writers of `lts` and the instructions that bring a clause
into force. -/
def scPcs : List Nat := [66, 95, 96, 283, 301, 302, 303, 307, 310]

set_option maxRecDepth 100000 in
theorem tblSc : allPcs progL.1 351 (fun p => scPcs.contains p) scOK = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Only 66 and 283 write an `lts` word. -/
theorem tblLts : allPcs progL.1 351 (fun p => p == 66 || p == 283)
    (fun _ ins => ins.keepsW "lts") = true := by
  decide +kernel

theorem ScanCpu.congr {g g' : Store} {c : Cpu} (h : ScanCpu g c) (he : g' "lts" = g "lts") :
    ScanCpu g' c where
  wq hp := by rw [he]; exact h.wq hp
  wz := h.wz
  rq hp := by rw [he]; exact h.rq hp
  rz := h.rz
  rp := h.rp
  rqp := h.rqp

/-- A CPU's clauses across its own step that passes the check. -/
theorem ScanCpu.keep {g : Store} {c c' : Cpu} {d : Option String} (h : ScanCpu g c)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (hk : (stayOK (rg 96 107) ["tq", "x"] c.pc c'.pc d && stayOK (rg 98 107) ["tq"] c.pc c'.pc d &&
      stayOK (rg 303 314) ["tq", "l"] c.pc c'.pc d && stayOK (rg 305 314) ["tq"] c.pc c'.pc d &&
      stayOK (rg 302 315) ["p"] c.pc c'.pc d &&
      stayOK (rg 308 310) ["q", "p"] c.pc c'.pc d) = true) :
    ScanCpu g c' := by
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := hk
  refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 96 107) k1 (by simpa [rg] using hq)
    rw [hl _ (a2 "tq" (by simp)), hl _ (a2 "x" (by simp))]; exact h.wq (by simpa [rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 98 107) k2 (by simpa [rg] using hq)
    rw [hl _ (a2 "tq" (by simp))]; exact h.wz (by simpa [rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 303 314) k3 (by simpa [rg] using hq)
    rw [hl _ (a2 "tq" (by simp)), hl _ (a2 "l" (by simp))]; exact h.rq (by simpa [rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 305 314) k4 (by simpa [rg] using hq)
    rw [hl _ (a2 "tq" (by simp))]; exact h.rz (by simpa [rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 302 315) k5 (by simpa [rg] using hq)
    rw [hl _ (a2 "p" (by simp))]; exact h.rp (by simpa [rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 308 310) k6 (by simpa [rg] using hq)
    rw [hl _ (a2 "q" (by simp)), hl _ (a2 "p" (by simp))]; exact h.rqp (by simpa [rg] using a1)

/-- The scanning CPU holds the chain of the lock it scans. -/
theorem scan_holds_w {c : Cpu} (hp : 96 ≤ c.pc ∧ c.pc ≤ 107) : Holds c (c.l "x") := by
  by_cases hx : c.l "x" = c.l "l"
  · rw [hx]; exact outHolds (by unfold outerP; omega)
  · exact hopHolds (by unfold hopOldP; omega) hx

theorem scan_holds_r {c : Cpu} (hp : 303 ≤ c.pc ∧ c.pc ≤ 314) : Holds c (c.l "l") :=
  relHolds (by unfold relP; omega)

/-- Another CPU's clauses across a write of one lock's `lts` word,
the lock's chain held by the writer. -/
theorem ScanCpu.frame {g : Store} {c : Cpu} {b v : Nat} (h : ScanCpu g c)
    (hne : ∀ b', Holds c b' → b' ≠ b) : ScanCpu (g.set "lts" b v) c where
  wq hp := by
    have := hne _ (scan_holds_w hp)
    simp only [Store.set_def, true_and, this, ↓reduceIte]; exact h.wq hp
  wz := h.wz
  rq hp := by
    have := hne _ (scan_holds_r hp)
    simp only [Store.set_def, true_and, this, ↓reduceIte]; exact h.rq hp
  rz := h.rz
  rp := h.rp
  rqp := h.rqp

/-! ## A step -/

/-- A step whose instruction writes no `lts` word: the others keep
their clauses, and the stepping CPU's are what is asked. -/
theorem sc_loc {k : Fin n} {v : Nat} {ins : Instr} (hS : SInv s)
    (hi : prog[(s.cpu k).pc]? = some ins) (hpl : ins.plain = true) (hw : ins.keepsW "lts" = true)
    (hk : ScanCpu s.g (execInstr s.g (s.cpu k) v ins).2) : SInv (step prog s k v) := by
  rw [step_plain hi hpl]
  intro c
  show ScanCpu (execInstr s.g (s.cpu k) v ins).1 (upd s.cpu k (execInstr s.g (s.cpu k) v ins).2 c)
  by_cases e : c = k
  · subst e; rw [upd_same]; exact hk.congr (exec_keepsW hw _ _ _)
  · rw [upd_ne _ _ _ _ e]; exact (hS c).congr (exec_keepsW hw _ _ _)

/-- A store to `lts` by a holder of the lock's chain. -/
theorem sc_lts {k : Fin n} {v : Nat} {e : Expr} (h : Inv s) (hS : SInv s)
    (hi : prog[(s.cpu k).pc]? = some (.store (Ref.at "lts" (.var "l")) e))
    (hk : Holds (s.cpu k) ((s.cpu k).l "l"))
    (hk' : ScanCpu (s.g.set "lts" ((s.cpu k).l "l") (e.eval (s.cpu k)))
      { s.cpu k with pc := (s.cpu k).pc + 1 }) : SInv (step prog s k v) := by
  rw [step_plain hi rfl]
  intro c
  show ScanCpu (s.g.set "lts" ((s.cpu k).l "l") (e.eval (s.cpu k)))
    (upd s.cpu k { s.cpu k with pc := (s.cpu k).pc + 1 } c)
  by_cases ec : c = k
  · subst ec; rw [upd_same]; exact hk'
  · rw [upd_ne _ _ _ _ ec]
    exact (hS c).frame fun b' hb' => holds_ne h ec hb' hk

theorem sc_neutral {k : Fin n} {v : Nat} (hS : SInv s) (hN : (s.cpu k).pc < 351)
    (hx : scPcs.contains (s.cpu k).pc = false) : SInv (step prog s k v) := by
  obtain ⟨ins, hi, ho⟩ := allPcs_get tblSc hN hx
  rw [← progL.2] at hi
  simp only [scOK, Bool.and_eq_true, List.all_eq_true] at ho
  obtain ⟨⟨hpl, hw⟩, hq⟩ := ho
  exact sc_loc hS hi hpl hw ((hS k).keep (exec_frame _ _ _ _)
    (by simpa only [Bool.and_eq_true] using hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)))

/-! ## The cases by name -/

theorem p66 : prog[66]? = some (.store (Ref.at "lts" (.var "l")) (.var "tq")) := by
  rw [progL.2]; rfl
theorem p283 : prog[283]? = some (.store (Ref.at "lts" (.var "l")) (.sym "TURNSTILE_NONE" 0)) := by
  rw [progL.2]; rfl
theorem p95 : prog[95]? = some (.load "tq" (Ref.at "lts" (.var "x"))) := by rw [progL.2]; rfl
theorem p96 : prog[96]? = some (.br (.eq (.var "tq") (.sym "TURNSTILE_NONE" 0)) 99) := by
  rw [progL.2]; rfl
theorem p301 : prog[301]? = some (.assign "p" (.sym "NPRIO" 4)) := by rw [progL.2]; rfl
theorem p302 : prog[302]? = some (.load "tq" (Ref.at "lts" (.var "l"))) := by rw [progL.2]; rfl
theorem p303 : prog[303]? = some (.br (.eq (.var "tq") (.sym "TURNSTILE_NONE" 0)) 306) := by
  rw [progL.2]; rfl
theorem p307 : prog[307]? = some (.br (.lt (.var "q") (.var "p")) 315) := by rw [progL.2]; rfl
theorem p310 : prog[310]? = some (.assign "p" (.var "q")) := by rw [progL.2]; rfl

/-- Every clause out of force at the new pc. -/
macro "sc_out" : tactic => `(tactic|
  exact ⟨fun hq => by simp at hq, fun hq => by simp at hq,
    fun hq => by simp at hq, fun hq => by simp at hq,
    fun hq => by simp at hq, fun hq => by simp at hq⟩)

theorem scan_step (h : Inv s) (hS : SInv s) (k : Fin n) (v : Nat) : SInv (step prog s k v) := by
  by_cases hN' : 351 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hS
  have hN : (s.cpu k).pc < 351 := by omega
  cases hx : scPcs.contains (s.cpu k).pc with
  | false => exact sc_neutral hS hN hx
  | true =>
  have hk := hS k
  simp only [scPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq] at hx
  rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp
  · refine sc_lts h hS (by rw [hp]; exact p66) (outHolds (by unfold outerP; omega)) ?_
    simp only [hp]; sc_out
  · refine sc_loc hS (by rw [hp]; exact p95) rfl rfl ?_
    refine ⟨fun _ => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_⟩
    · simp [execInstr, upd_apply, Expr.eval]
    all_goals simp [execInstr, hp] at hq
  · refine sc_loc hS (by rw [hp]; exact p96) rfl rfl ?_
    by_cases ht : (s.cpu k).l "tq" = 0
    · have e : (execInstr s.g (s.cpu k) v (.br (.eq (.var "tq") (.sym "TURNSTILE_NONE" 0)) 99)).2 =
          { s.cpu k with pc := 97 } := by simp [execInstr, Cond.eval, Expr.eval, ht, hp]
      rw [e]
      refine ⟨fun _ => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_⟩
      · exact hk.wq (by omega)
      all_goals simp at hq
    · have e : (execInstr s.g (s.cpu k) v (.br (.eq (.var "tq") (.sym "TURNSTILE_NONE" 0)) 99)).2 =
          { s.cpu k with pc := 99 } := by simp [execInstr, Cond.eval, Expr.eval, ht]
      rw [e]
      refine ⟨fun _ => ?_, fun _ => ht, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_⟩
      · exact hk.wq (by omega)
      all_goals simp at hq
  · refine sc_lts h hS (by rw [hp]; exact p283) (relHolds (by unfold relP; omega)) ?_
    simp only [hp]; sc_out
  · refine sc_loc hS (by rw [hp]; exact p301) rfl rfl ?_
    refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun _ => ?_, fun hq => ?_⟩
    · simp [execInstr, hp] at hq
    · simp [execInstr, hp] at hq
    · simp [execInstr, hp] at hq
    · simp [execInstr, hp] at hq
    · simp [execInstr, Expr.eval, NPRIO, Concurrency.Lend.NPRIO]
    · simp [execInstr, hp] at hq
  · refine sc_loc hS (by rw [hp]; exact p302) rfl rfl ?_
    refine ⟨fun hq => ?_, fun hq => ?_, fun _ => ?_, fun hq => ?_, fun _ => ?_, fun hq => ?_⟩
    · simp [execInstr, hp] at hq
    · simp [execInstr, hp] at hq
    · simp [execInstr, upd_apply, Expr.eval]
    · simp [execInstr, hp] at hq
    · simpa [execInstr, upd_apply] using hk.rp (by omega)
    · simp [execInstr, hp] at hq
  · refine sc_loc hS (by rw [hp]; exact p303) rfl rfl ?_
    by_cases ht : (s.cpu k).l "tq" = 0
    · have e : (execInstr s.g (s.cpu k) v (.br (.eq (.var "tq") (.sym "TURNSTILE_NONE" 0)) 306)).2 =
          { s.cpu k with pc := 304 } := by simp [execInstr, Cond.eval, Expr.eval, ht, hp]
      rw [e]
      refine ⟨fun hq => ?_, fun hq => ?_, fun _ => ?_, fun hq => ?_, fun _ => ?_, fun hq => ?_⟩
      · simp at hq
      · simp at hq
      · exact hk.rq (by omega)
      · simp at hq
      · exact hk.rp (by omega)
      · simp at hq
    · have e : (execInstr s.g (s.cpu k) v (.br (.eq (.var "tq") (.sym "TURNSTILE_NONE" 0)) 306)).2 =
          { s.cpu k with pc := 306 } := by simp [execInstr, Cond.eval, Expr.eval, ht]
      rw [e]
      refine ⟨fun hq => ?_, fun hq => ?_, fun _ => ?_, fun _ => ht, fun _ => ?_, fun hq => ?_⟩
      · simp at hq
      · simp at hq
      · exact hk.rq (by omega)
      · exact hk.rp (by omega)
      · simp at hq
  · refine sc_loc hS (by rw [hp]; exact p307) rfl rfl ?_
    by_cases ht : (s.cpu k).l "q" < (s.cpu k).l "p"
    · have e : (execInstr s.g (s.cpu k) v (.br (.lt (.var "q") (.var "p")) 315)).2 =
          { s.cpu k with pc := 308 } := by simp [execInstr, Cond.eval, Expr.eval, ht, hp]
      rw [e]
      refine ⟨fun hq => ?_, fun hq => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ht⟩
      · simp at hq
      · simp at hq
      · exact hk.rq (by omega)
      · exact hk.rz (by omega)
      · exact hk.rp (by omega)
    · have e : (execInstr s.g (s.cpu k) v (.br (.lt (.var "q") (.var "p")) 315)).2 =
          { s.cpu k with pc := 315 } := by simp [execInstr, Cond.eval, Expr.eval, ht]
      rw [e]
      refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun _ => ?_, fun hq => ?_⟩
      · simp at hq
      · simp at hq
      · simp at hq
      · simp at hq
      · exact hk.rp (by omega)
      · simp at hq
  · refine sc_loc hS (by rw [hp]; exact p310) rfl rfl ?_
    have h1 := hk.rp (by omega)
    have h2 := hk.rqp (by omega)
    refine ⟨fun hq => ?_, fun hq => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun hq => ?_⟩
    · simp [execInstr, hp] at hq
    · simp [execInstr, hp] at hq
    · simpa [execInstr, upd_apply] using hk.rq (by omega)
    · simpa [execInstr, upd_apply] using hk.rz (by omega)
    · simp only [execInstr, Expr.eval, upd_same]; omega
    · simp [execInstr, hp] at hq

theorem sinv_init : SInv (init n) := fun c => by
  constructor <;> intro hq <;> simp [init] at hq

/-- **The scans read the scanned lock's turnstile**, of every state
the listing reaches. -/
theorem sinv_reach (h : Reach prog (init n) s) : SInv s := by
  induction h with
  | refl => exact sinv_init
  | next i v hr ih => exact scan_step (inv_reach hr) ih i v

/-- info: 'Concurrency.LendLock.sinv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sinv_reach

end Concurrency.LendLock
