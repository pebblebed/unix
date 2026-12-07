-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock2_cover
import concurrency.lend_walk2_count

/-!
# concurrency/gatelock2_count.lean

The counts of what is lent, of concurrency/gatelock2.lean's listing,
on at most `MAX_CPUS = 8` CPUs under SC (Linear PEB-1144). This is
concurrency/lendlock2_count.lean at the gate-word listing's pcs.

* `cnt_reach`: the invariant (`Cnt`), of every reachable state.
* `lends_counted`: at every instant a record that lends is
  counted (`back < lent` at its thread and level).
* `counts_exact`: the counts are exact where no chain lock is held.
* `epri_covers`: the effective priority computed from the counts is
  at least as good as the level of every record that lends to the
  thread.
* `recycle_clean_loans`: of a thread recycling its record, no
  record lends to it and its counts agree at every level but the
  one being zeroed.

What differs. A thread recycling its record is nobody's candidate:
no gate names it (concurrency/gatelock2_hold.lean's `gate_back`: it
owns no lock and stands at no holder's place).

Of this listing: the losing release's walk adds to `lent` and
`back` at the same instructions as the enroller's, 219 later, and
`J`, what a CPU holds of a count that the record's words do not yet
show, names both walks' pcs; so do `waiveC` (153, 372) and the
bound on the level read (`eB`). The level the losing release lends
is a level by gatelock2_scan.lean's `pW`, where the enroller's is
by the first invariant's `pB`. `hop_covers` is of either walk. The
statements `lends_counted`, `counts_exact` and `epri_covers` are of
states, not pcs, and unchanged; gatelock2_sim.py runs the first two
at every step (C:, C=:). `J`'s second-walk pcs were made by the map
and read against the listing (the two walks' instructions are the
same, 219 apart).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Concurrency.GateLock2
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS BLOCKED RUNNING RUNNABLE)
open Concurrency.LendWalk2.Base (lk lockSum lockSum_step lk_le_lockSum lockSum_zero)

variable {n : Nat} {s : Sys n}

/-- What a CPU holds of a count that its record's words do not show:
a `lent` added before the words are set, a `back` not yet added
after they are changed. -/
def J (t p : Nat) (c : Cpu) : Nat :=
  if ((c.pc = 135 ∨ c.pc = 136 ∨ c.pc = 141 ∨ c.pc = 164 ∨ c.pc = 165 ∨ c.pc = 170 ∨ c.pc = 528 ∨
        c.pc = 529 ∨ c.pc = 534 ∨ c.pc = 354 ∨ c.pc = 355 ∨ c.pc = 360 ∨ c.pc = 383 ∨
        c.pc = 384 ∨ c.pc = 389) ∧ t = c.l "t" ∧ p = c.l "p") ∨
      ((c.pc = 66 ∨ c.pc = 142 ∨ c.pc = 171 ∨ c.pc = 304 ∨ c.pc = 535 ∨ c.pc = 361 ∨
        c.pc = 390) ∧ t = c.l "t" ∧ p = c.l "e") ∨
      ((c.pc = 153 ∨ c.pc = 372) ∧ t = c.l "i" ∧ p = c.l "e") then 1 else 0

/-- Thread `t` is between zeroing `lent[t*4+p]` (pc `576`) and zeroing
`back[t*4+p]` (pc `577`) during record recycling. -/
def recZeroing (s : Sys n) (t p : Nat) : Prop :=
  ∃ c : Fin n, c.val + 1 = t ∧ (s.cpu c).pc = 577 ∧ (s.cpu c).l "q" = p

/-- Per-CPU auxiliary bounds for `Cnt`. -/
structure CntOK (c : Cpu) : Prop where
  pBR : (521 ≤ c.pc ∧ c.pc ≤ 538) → c.l "p" < 4
  eB : ((65 ≤ c.pc ∧ c.pc ≤ 66) ∨ (139 ≤ c.pc ∧ c.pc ≤ 142) ∨ (152 ≤ c.pc ∧ c.pc ≤ 153) ∨
    (303 ≤ c.pc ∧ c.pc ≤ 304) ∨ (532 ≤ c.pc ∧ c.pc ≤ 535) ∨ (358 ≤ c.pc ∧ c.pc ≤ 361) ∨
    (371 ≤ c.pc ∧ c.pc ≤ 372)) → c.l "e" < 4
  recTop : (572 ≤ c.pc ∧ c.pc ≤ 581) → c.l "top" = 0
  recQ : (576 ≤ c.pc ∧ c.pc ≤ 577) → c.l "q" < 4

/-- **The counts' invariant.** -/
structure Cnt (s : Sys n) : Prop where
  cpu : ∀ c, CntOK (s.cpu c)
  tepB : ∀ u, s.g "tepri" u < 4
  inhR : ∀ b, s.g "inh" b ≠ 0 → 1 ≤ b ∧ b ≤ NLOCKS
  /-- A CPU at pc `153` (between `inh[ts] := 0` and `back[i*4+e] += 1` in
  `lend_waive`) still has `i` as a candidate of `x`, because it holds `x`'s
  chain and `waiters[x] = 1`. -/
  waiveC : ∀ c : Fin n, ((s.cpu c).pc = 153 ∨ (s.cpu c).pc = 372) → Cand s ((s.cpu c).l "i") ((s.cpu c).l "x")
  /-- At pc `577`, `lent[(c+1)*4+q]` was just zeroed at pc `576`. -/
  recLent : ∀ c : Fin n, (s.cpu c).pc = 577 →
    s.g "lent" ((c.val + 1) * 4 + (s.cpu c).l "q") = 0
  /-- Off the one-instruction recycle window `576 -> 577`, a thread's count
  at a level equals the lending records plus the CPUs in `J`. -/
  cnt : ∀ t p, t ≠ 0 → p < 4 → ¬ recZeroing s t p →
    s.g "lent" (t * 4 + p) =
      s.g "back" (t * 4 + p) + lockSum s.g t p NLOCKS + cpuSum s.cpu (J t p)

/-! ## General helpers -/

theorem cnt_upd {P : Cpu → Prop} (h : ∀ c : Fin n, P (s.cpu c)) (k : Fin n) (c' : Cpu)
    (hc : P c') : ∀ c, P (upd s.cpu k c' c) := by
  intro c
  by_cases e : c = k
  · subst e; rw [upd_same]; exact hc
  · rw [upd_ne _ _ _ _ e]; exact h c

/-- Two levels below `NPRIO`: the count's index names the thread and level. -/
theorem idx_inj {t p a q : Nat} (hp : p < 4) (hq : q < 4) :
    t * 4 + p = a * 4 + q ↔ t = a ∧ p = q := by omega

/-- A recycling thread (`572..581`) is not a candidate of any lock. -/
theorem rec_not_cand (hI : Inv s) (hC : CInv s) (h : Cnt s) {c : Fin n}
    (hr : 572 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 581) (b : Nat) :
    ¬ Cand s (c.val + 1) b := by
  intro hc
  rcases hc with ho | ⟨j, ej, -, hw⟩
  · rcases hC.hold.back c b ho with ho | ⟨-, a⟩
    · have htop := (h.cpu c).recTop hr
      have hown := (hI.cpu c).ownsA (by omega) b (by rw [hI.ids c]; exact ho)
      exact hown.1 htop
    · dsimp only [holdP] at a; omega
  · have hje : j = c := Fin.ext (by omega)
    subst hje
    rcases hw with h1 | h2
    · unfold relWin at h1; omega
    · unfold tranWin at h2; omega

/-- A recycling thread (`572..581`) has no lock lending to it (`lockSum = 0`). -/
theorem rec_lockSum_zero (hI : Inv s) (hC : CInv s) (h : Cnt s) {c : Fin n}
    (hr : 572 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 581) (p : Nat) :
    lockSum s.g (c.val + 1) p NLOCKS = 0 := by
  apply lockSum_zero
  intro b he
  have hcand := hC.lends b (by rw [he]; omega)
  rw [he] at hcand
  exact rec_not_cand hI hC h hr b hcand

/-- No CPU `j` has `J (c.val + 1) p (s.cpu j) ≠ 0` while `c` is recycling (`572..581`). -/
theorem rec_J_zero (hI : Inv s) (hC : CInv s) (hPop : Popped s) (hV : Cov s) (h : Cnt s)
    {c : Fin n} (hr : 572 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 581) (j : Fin n) (p : Nat) :
    J (c.val + 1) p (s.cpu j) = 0 := by
  unfold J
  split
  · rename_i hJ
    exfalso
    rcases hJ with ⟨hp, ht, -⟩ | ⟨hp, ht, -⟩ | ⟨hp, ht, -⟩
    · rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
      · have hto := (hC.cpu j).tO (by omega)
        have ho := (hV.cpu j).oPos (by omega)
        have hcand := hC.pinned j (by unfold pinP; omega) ho
        rw [← hto, ← ht] at hcand; exact rec_not_cand hI hC h hr _ hcand
      · have hto := (hC.cpu j).tO (by omega)
        have ho := (hV.cpu j).oPos (by omega)
        have hcand := hC.pinned j (by unfold pinP; omega) ho
        rw [← hto, ← ht] at hcand; exact rec_not_cand hI hC h hr _ hcand
      · have hto := (hC.cpu j).tO (by omega)
        have ho := (hV.cpu j).oPos (by omega)
        have hcand := hC.pinned j (by unfold pinP; omega) ho
        rw [← hto, ← ht] at hcand; exact rec_not_cand hI hC h hr _ hcand
      · have hto := (hC.cpu j).tO (by omega)
        have ho := (hV.cpu j).oPos (by omega)
        have hcand := hC.pinned j (by unfold pinP; omega) ho
        rw [← hto, ← ht] at hcand; exact rec_not_cand hI hC h hr _ hcand
      · have hto := (hC.cpu j).tO (by omega)
        have ho := (hV.cpu j).oPos (by omega)
        have hcand := hC.pinned j (by unfold pinP; omega) ho
        rw [← hto, ← ht] at hcand; exact rec_not_cand hI hC h hr _ hcand
      · have hto := (hC.cpu j).tO (by omega)
        have ho := (hV.cpu j).oPos (by omega)
        have hcand := hC.pinned j (by unfold pinP; omega) ho
        rw [← hto, ← ht] at hcand; exact rec_not_cand hI hC h hr _ hcand
      · obtain ⟨w, hw1, hw2, -⟩ := hPop j (by omega)
        simp only [pT, hp, show ¬ (495 ≤ 528 ∧ 528 ≤ 503) by omega, ↓reduceIte] at hw1
        have hwc : w = c := Fin.ext (by omega)
        subst hwc; omega
      · obtain ⟨w, hw1, hw2, -⟩ := hPop j (by omega)
        simp only [pT, hp, show ¬ (495 ≤ 529 ∧ 529 ≤ 503) by omega, ↓reduceIte] at hw1
        have hwc : w = c := Fin.ext (by omega)
        subst hwc; omega
      · obtain ⟨w, hw1, hw2, -⟩ := hPop j (by omega)
        simp only [pT, hp, show ¬ (495 ≤ 534 ∧ 534 ≤ 503) by omega, ↓reduceIte] at hw1
        have hwc : w = c := Fin.ext (by omega)
        subst hwc; omega
      · have hto := (hC.cpu j).tO (by omega)
        have ho := (hV.cpu j).oPos (by omega)
        have hcand := hC.pinned j (by unfold pinP; omega) ho
        rw [← hto, ← ht] at hcand; exact rec_not_cand hI hC h hr _ hcand
      · have hto := (hC.cpu j).tO (by omega)
        have ho := (hV.cpu j).oPos (by omega)
        have hcand := hC.pinned j (by unfold pinP; omega) ho
        rw [← hto, ← ht] at hcand; exact rec_not_cand hI hC h hr _ hcand
      · have hto := (hC.cpu j).tO (by omega)
        have ho := (hV.cpu j).oPos (by omega)
        have hcand := hC.pinned j (by unfold pinP; omega) ho
        rw [← hto, ← ht] at hcand; exact rec_not_cand hI hC h hr _ hcand
      · have hto := (hC.cpu j).tO (by omega)
        have ho := (hV.cpu j).oPos (by omega)
        have hcand := hC.pinned j (by unfold pinP; omega) ho
        rw [← hto, ← ht] at hcand; exact rec_not_cand hI hC h hr _ hcand
      · have hto := (hC.cpu j).tO (by omega)
        have ho := (hV.cpu j).oPos (by omega)
        have hcand := hC.pinned j (by unfold pinP; omega) ho
        rw [← hto, ← ht] at hcand; exact rec_not_cand hI hC h hr _ hcand
      · have hto := (hC.cpu j).tO (by omega)
        have ho := (hV.cpu j).oPos (by omega)
        have hcand := hC.pinned j (by unfold pinP; omega) ho
        rw [← hto, ← ht] at hcand; exact rec_not_cand hI hC h hr _ hcand
    · rcases hp with hp | hp | hp | hp | hp | hp | hp
      · have hts := (hC.cpu j).tSelf (by omega)
        have hjc : j = c := Fin.ext (by have := hI.ids j; omega)
        subst hjc; omega
      · have hto := (hC.cpu j).tO (by omega)
        have ho := (hV.cpu j).oPos (by omega)
        have hcand := hC.pinned j (by unfold pinP; omega) ho
        rw [← hto, ← ht] at hcand; exact rec_not_cand hI hC h hr _ hcand
      · have hto := (hC.cpu j).tO (by omega)
        have ho := (hV.cpu j).oPos (by omega)
        have hcand := hC.pinned j (by unfold pinP; omega) ho
        rw [← hto, ← ht] at hcand; exact rec_not_cand hI hC h hr _ hcand
      · have hts := (hC.cpu j).tSelf (by omega)
        have hjc : j = c := Fin.ext (by have := hI.ids j; omega)
        subst hjc; omega
      · obtain ⟨w, hw1, hw2, -⟩ := hPop j (by omega)
        simp only [pT, hp, show ¬ (495 ≤ 535 ∧ 535 ≤ 503) by omega, ↓reduceIte] at hw1
        have hwc : w = c := Fin.ext (by omega)
        subst hwc; omega
      · have hto := (hC.cpu j).tO (by omega)
        have ho := (hV.cpu j).oPos (by omega)
        have hcand := hC.pinned j (by unfold pinP; omega) ho
        rw [← hto, ← ht] at hcand; exact rec_not_cand hI hC h hr _ hcand
      · have hto := (hC.cpu j).tO (by omega)
        have ho := (hV.cpu j).oPos (by omega)
        have hcand := hC.pinned j (by unfold pinP; omega) ho
        rw [← hto, ← ht] at hcand; exact rec_not_cand hI hC h hr _ hcand
    · have hcand := h.waiveC j hp
      rw [← ht] at hcand
      exact rec_not_cand hI hC h hr _ hcand
  · rfl

theorem rec_cpuSum_zero (hI : Inv s) (hC : CInv s) (hPop : Popped s) (hV : Cov s) (h : Cnt s)
    {c : Fin n} (hr : 572 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 581) (p : Nat) :
    cpuSum s.cpu (J (c.val + 1) p) = 0 :=
  cpuSum_eq_zero (fun j => rec_J_zero hI hC hPop hV h hr j p)

/-- Preservation of `waiveC` when `k` is not entering pc `153`. -/
theorem waiveC_step_other (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s)
    (h : Cnt s) (k : Fin n) (v : Nat) (hnotEnter : ((step prog s k v).cpu k).pc ≠ 153 ∧ ((step prog s k v).cpu k).pc ≠ 372) :
    ∀ c : Fin n, (((step prog s k v).cpu c).pc = 153 ∨ ((step prog s k v).cpu c).pc = 372) →
      Cand (step prog s k v) (((step prog s k v).cpu c).l "i")
        (((step prog s k v).cpu c).l "x") := by
  intro c hc
  by_cases e : c = k
  · subst e
    rcases hc with hc | hc
    · exact absurd hc hnotEnter.1
    · exact absurd hc hnotEnter.2
  · have hc' : (step prog s k v).cpu c = s.cpu c := step_cpu_other prog s k c v e
    rw [hc'] at hc ⊢
    exact cand_step_pin hI hK hF hC e (by unfold pinP; omega) ((hV.cpu c).iPos (by omega))
      (h.waiveC c hc) v

/-! ## Across a step -/

/-- Helper: `recZeroing` is unchanged when `k` neither enters nor leaves pc `577`. -/
theorem recZeroing_same {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt} (k : Fin n)
    (h0 : (s.cpu k).pc ≠ 577) (h1 : c'.pc ≠ 577) (t p : Nat) :
    recZeroing { g := g', cpu := upd s.cpu k c', ctx := ctx } t p ↔ recZeroing s t p := by
  unfold recZeroing
  constructor
  · rintro ⟨c, e1, e2, e3⟩
    by_cases e : c = k
    · subst e; simp only [upd_same] at e2; exact absurd e2 h1
    · simp only [upd_ne _ _ _ _ e] at e2 e3; exact ⟨c, e1, e2, e3⟩
  · rintro ⟨c, e1, e2, e3⟩
    by_cases e : c = k
    · subst e; exact absurd e2 h0
    · refine ⟨c, e1, ?_, ?_⟩ <;> simp only [upd_ne _ _ _ _ e] <;> assumption

/-- A step that writes no count and no record, and neither enters nor leaves `577`. -/
theorem Cnt.keep (h : Cnt s) (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (hl : g' "lent" = s.g "lent") (hb : g' "back" = s.g "back")
    (hi : g' "inh" = s.g "inh") (ht : g' "tepri" = s.g "tepri")
    (hno577a : (s.cpu k).pc ≠ 577) (hno577b : c'.pc ≠ 577)
    (hwaive : ∀ c : Fin n, ((upd s.cpu k c' c).pc = 153 ∨ (upd s.cpu k c' c).pc = 372) →
      Cand { g := g', cpu := upd s.cpu k c', ctx := ctx }
        ((upd s.cpu k c' c).l "i") ((upd s.cpu k c' c).l "x"))
    (hc : CntOK c') (hJ : ∀ t p, J t p c' = J t p (s.cpu k)) :
    Cnt { g := g', cpu := upd s.cpu k c', ctx := ctx } := by
  refine ⟨cnt_upd h.cpu k c' hc, fun u => ?_, fun b hb' => ?_, hwaive, ?_, fun t p ht' hp' hrz => ?_⟩
  · show g' "tepri" u < 4
    rw [ht]; exact h.tepB u
  · replace hb' : g' "inh" b ≠ 0 := hb'
    rw [hi] at hb'; exact h.inhR b hb'
  · intro c hc577
    by_cases e : c = k
    · subst e; simp only [upd_same] at hc577; exact absurd hc577 hno577b
    · simp only [upd_ne _ _ _ _ e] at hc577 ⊢; rw [hl]; exact h.recLent c hc577
  · show g' "lent" (t * 4 + p) =
      g' "back" (t * 4 + p) + lockSum g' t p NLOCKS + cpuSum (upd s.cpu k c') (J t p)
    have hrz0 : ¬ recZeroing s t p := fun hr => hrz ((recZeroing_same k hno577a hno577b t p).2 hr)
    have h1 := h.cnt t p ht' hp' hrz0
    have h2 := cpuSum_upd s.cpu k c' (J t p)
    have h3 := (lockSum_step s.g g' t p 0 (fun b _ => by unfold lk; rw [hi, ht]) NLOCKS).2
      (by omega)
    rw [hl, hb, h3, hJ] at *
    omega

/-- A step that adds to a count (`lent` or `back`). -/
theorem Cnt.count (h : Cnt s) (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (hi : g' "inh" = s.g "inh") (ht : g' "tepri" = s.g "tepri")
    (hno577a : (s.cpu k).pc ≠ 577) (hno577b : c'.pc ≠ 577)
    (hwaive : ∀ c : Fin n, ((upd s.cpu k c' c).pc = 153 ∨ (upd s.cpu k c' c).pc = 372) →
      Cand { g := g', cpu := upd s.cpu k c', ctx := ctx }
        ((upd s.cpu k c' c).l "i") ((upd s.cpu k c' c).l "x"))
    (hrecL : ∀ c : Fin n, (s.cpu c).pc = 577 →
      g' "lent" ((c.val + 1) * 4 + (s.cpu c).l "q") = 0)
    (hc : CntOK c')
    (hcnt : ∀ t p, t ≠ 0 → p < 4 →
      g' "lent" (t * 4 + p) + s.g "back" (t * 4 + p) + J t p (s.cpu k) =
      s.g "lent" (t * 4 + p) + g' "back" (t * 4 + p) + J t p c') :
    Cnt { g := g', cpu := upd s.cpu k c', ctx := ctx } := by
  refine ⟨cnt_upd h.cpu k c' hc, fun u => ?_, fun b hb' => ?_, hwaive, ?_, fun t p ht' hp' hrz => ?_⟩
  · show g' "tepri" u < 4
    rw [ht]; exact h.tepB u
  · replace hb' : g' "inh" b ≠ 0 := hb'
    rw [hi] at hb'; exact h.inhR b hb'
  · intro c hc577
    by_cases e : c = k
    · subst e; simp only [upd_same] at hc577; exact absurd hc577 hno577b
    · simp only [upd_ne _ _ _ _ e] at hc577 ⊢; exact hrecL c hc577
  · show g' "lent" (t * 4 + p) =
      g' "back" (t * 4 + p) + lockSum g' t p NLOCKS + cpuSum (upd s.cpu k c') (J t p)
    have hrz0 : ¬ recZeroing s t p := fun hr => hrz ((recZeroing_same k hno577a hno577b t p).2 hr)
    have h1 := h.cnt t p ht' hp' hrz0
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
    (hno577a : (s.cpu k).pc ≠ 577) (hno577b : c'.pc ≠ 577)
    (hwaive : ∀ c : Fin n, ((upd s.cpu k c' c).pc = 153 ∨ (upd s.cpu k c' c).pc = 372) →
      Cand { g := g', cpu := upd s.cpu k c', ctx := ctx }
        ((upd s.cpu k c' c).l "i") ((upd s.cpu k c' c).l "x"))
    (hc : CntOK c')
    (htep : g' "tepri" x < 4)
    (hcnt : ∀ t p, t ≠ 0 → p < 4 →
      lk s.g t p x + J t p (s.cpu k) = lk g' t p x + J t p c') :
    Cnt { g := g', cpu := upd s.cpu k c', ctx := ctx } := by
  refine ⟨cnt_upd h.cpu k c' hc, fun u => ?_, fun b hb' => ?_, hwaive, ?_, fun t p ht' hp' hrz => ?_⟩
  · show g' "tepri" u < 4
    by_cases e : u = x
    · rw [e]; exact htep
    · rw [(hfr u e).2]; exact h.tepB u
  · replace hb' : g' "inh" b ≠ 0 := hb'
    by_cases e : b = x
    · rw [e]; exact hx
    · rw [(hfr b e).1] at hb'; exact h.inhR b hb'
  · intro c hc577
    by_cases e : c = k
    · subst e; simp only [upd_same] at hc577; exact absurd hc577 hno577b
    · simp only [upd_ne _ _ _ _ e] at hc577 ⊢; rw [hl]; exact h.recLent c hc577
  · show g' "lent" (t * 4 + p) =
      g' "back" (t * 4 + p) + lockSum g' t p NLOCKS + cpuSum (upd s.cpu k c') (J t p)
    have hrz0 : ¬ recZeroing s t p := fun hr => hrz ((recZeroing_same k hno577a hno577b t p).2 hr)
    have h1 := h.cnt t p ht' hp' hrz0
    have h2 := cpuSum_upd s.cpu k c' (J t p)
    have h3 := (lockSum_step s.g g' t p x (fun b e => by
      unfold lk; rw [(hfr b e).1, (hfr b e).2]) NLOCKS).1 hx
    have h4 := hcnt t p ht' hp'
    rw [hl, hb]
    omega

/-! ## The table -/

/-- The pcs at which a CPU holds something of a count. -/
def jB (p : Nat) : Bool :=
  p == 135 || p == 136 || p == 141 || p == 164 || p == 165 || p == 170 || p == 528 || p == 529 ||
  p == 534 || p == 66 || p == 142 || p == 171 || p == 304 || p == 535 || p == 153 ||
  p == 354 || p == 355 || p == 360 || p == 383 || p == 384 || p == 389 || p == 361 || p == 390 ||
  p == 372

theorem J_out {c : Cpu} (h : jB c.pc = false) (t p : Nat) : J t p c = 0 := by
  simp only [jB, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  unfold J
  split
  · rename_i hc; omega
  · rfl

def nPBR (p : Nat) : Bool := rg 521 538 p
def nEB (p : Nat) : Bool :=
  rg 65 66 p || rg 139 142 p || rg 152 153 p || rg 303 304 p || rg 532 535 p || rg 358 361 p ||
  rg 371 372 p
def nRecTop (p : Nat) : Bool := rg 572 581 p
def nRecQ (p : Nat) : Bool := rg 576 577 p

/-- The instruction writes no count and no record, is outside `J`, `577`, `152`, `153`,
and carries every clause of `CntOK`. -/
def cnOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "lent" && ins.keepsW "back" && ins.keepsW "inh" &&
  ins.keepsW "tepri" && !jB p && p != 577 && p != 152 && p != 371 &&
  (ins.nextPcs p).all fun q =>
    !jB q && q != 577 && q != 153 && q != 372 &&
    stayOK nPBR ["p"] p q ins.def? &&
    stayOK nEB ["e"] p q ins.def? &&
    stayOK nRecTop ["top"] p q ins.def? &&
    stayOK nRecQ ["q"] p q ins.def?

def nPcs : List Nat :=
  [64, 65, 66, 134, 135, 136, 138, 140, 141, 142, 151, 152, 153, 159, 160, 161, 163, 164, 165,
   167, 168, 169, 170, 171, 172, 302, 303, 304, 353, 354, 355, 357, 359, 360, 361, 370, 371,
   372, 378, 379, 380, 382, 383, 384, 386, 387, 388, 389, 390, 391, 520, 527, 528, 529, 531,
   533, 534, 535, 571, 575, 576, 577, 591]

theorem tblN : allPcs progL.1 598 (fun p => nPcs.contains p) cnOK = true := by
  decide +kernel

theorem CntOK.keep {c c' : Cpu} {d : Option String} (h : CntOK c)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (k1 : stayOK nPBR ["p"] c.pc c'.pc d = true)
    (k2 : stayOK nEB ["e"] c.pc c'.pc d = true)
    (k3 : stayOK nRecTop ["top"] c.pc c'.pc d = true)
    (k4 : stayOK nRecQ ["q"] c.pc c'.pc d = true) :
    CntOK c' := by
  refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨a1, a2⟩ := stay_sound (R := nPBR) k1 (by simp only [nPBR, rg_iff]; omega)
    simp only [nPBR, rg_iff] at a1
    rw [hl _ (a2 "p" (by simp))]
    exact h.pBR (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := nEB) k2
      (by simp only [nEB, Bool.or_eq_true, rg_iff]; omega)
    simp only [nEB, Bool.or_eq_true, rg_iff] at a1
    rw [hl _ (a2 "e" (by simp))]
    exact h.eB (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := nRecTop) k3 (by simp only [nRecTop, rg_iff]; omega)
    simp only [nRecTop, rg_iff] at a1
    rw [hl _ (a2 "top" (by simp))]
    exact h.recTop (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := nRecQ) k4 (by simp only [nRecQ, rg_iff]; omega)
    simp only [nRecQ, rg_iff] at a1
    rw [hl _ (a2 "q" (by simp))]
    exact h.recQ (by omega)

theorem neutral_n (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s)
    {k : Fin n} {v : Nat} {ins : Instr} (h : Cnt s)
    (hi : prog[(s.cpu k).pc]? = some ins) (hx : cnOK (s.cpu k).pc ins = true) :
    Cnt (step prog s k v) := by
  simp only [cnOK, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', bne_iff_ne] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hpl, k1⟩, k2⟩, k3⟩, k4⟩, hj⟩, h577a⟩, h152⟩, h371⟩, hq⟩ := hx
  obtain ⟨⟨⟨⟨⟨⟨⟨q1, q577⟩, q153⟩, q372⟩, q2⟩, q3⟩, q4⟩, q5⟩ :=
    hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
  have hw := waiveC_step_other hI hK hF hC hV h k v
    (by rw [step_plain hi hpl]; simp [upd_same, q153, q372])
  rw [step_plain hi hpl] at hw ⊢
  exact h.keep k (exec_keepsW k1 _ _ _) (exec_keepsW k2 _ _ _)
    (exec_keepsW k3 _ _ _) (exec_keepsW k4 _ _ _) h577a q577 hw
    ((h.cpu k).keep (exec_frame _ _ _ _) q2 q3 q4 q5)
    (fun t p => by rw [J_out q1, J_out hj])

/-! ## The cases by name -/

/-- A `lent` added for a non-recycling thread `a`: the CPU holds one more of that count. -/
theorem Cnt.lentAdd (h : Cnt s) (k : Fin n) {c' : Cpu} {ctx : Nat → Ctxt} (a q : Nat)
    (hq : q < 4)
    (hno577a : (s.cpu k).pc ≠ 577) (hno577b : c'.pc ≠ 577)
    (hwaive : ∀ c : Fin n, ((upd s.cpu k c' c).pc = 153 ∨ (upd s.cpu k c' c).pc = 372) →
      Cand { g := s.g.set "lent" (a * 4 + q) (s.g "lent" (a * 4 + q) + 1),
             cpu := upd s.cpu k c', ctx := ctx }
        ((upd s.cpu k c' c).l "i") ((upd s.cpu k c' c).l "x"))
    (hnotRec : ∀ c : Fin n, (s.cpu c).pc = 577 → a ≠ c.val + 1)
    (hc : CntOK c')
    (hJ : ∀ t p, J t p c' = J t p (s.cpu k) + (if t = a ∧ p = q then 1 else 0)) :
    Cnt { g := s.g.set "lent" (a * 4 + q) (s.g "lent" (a * 4 + q) + 1),
          cpu := upd s.cpu k c', ctx := ctx } := by
  refine h.count k
    (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
    hno577a hno577b hwaive ?_ hc (fun t p ht hp => ?_)
  · intro c hc577
    have hq' := (h.cpu c).recQ (by omega)
    have hne : (c.val + 1) * 4 + (s.cpu c).l "q" ≠ a * 4 + q := fun e =>
      hnotRec c hc577 ((idx_inj hq' hq).1 e).1.symm
    simp only [Store.set_def, hne, and_false, ↓reduceIte]
    exact h.recLent c hc577
  · rw [hJ t p]
    by_cases e : t = a ∧ p = q
    · obtain ⟨rfl, rfl⟩ := e
      simp [Store.set_def] <;> omega
    · have : t * 4 + p ≠ a * 4 + q := fun e' => e ((idx_inj hp hq).1 e')
      simp [Store.set_def, this, e] <;> omega

/-- A `back` added: the CPU holds one less. -/
theorem Cnt.backAdd (h : Cnt s) (k : Fin n) {c' : Cpu} {ctx : Nat → Ctxt} (a q : Nat)
    (hq : q < 4)
    (hno577a : (s.cpu k).pc ≠ 577) (hno577b : c'.pc ≠ 577)
    (hwaive : ∀ c : Fin n, ((upd s.cpu k c' c).pc = 153 ∨ (upd s.cpu k c' c).pc = 372) →
      Cand { g := s.g.set "back" (a * 4 + q) (s.g "back" (a * 4 + q) + 1),
             cpu := upd s.cpu k c', ctx := ctx }
        ((upd s.cpu k c' c).l "i") ((upd s.cpu k c' c).l "x"))
    (hc : CntOK c')
    (hJ : ∀ t p, J t p (s.cpu k) = J t p c' + (if t = a ∧ p = q then 1 else 0)) :
    Cnt { g := s.g.set "back" (a * 4 + q) (s.g "back" (a * 4 + q) + 1),
          cpu := upd s.cpu k c', ctx := ctx } := by
  refine h.count k
    (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
    hno577a hno577b hwaive
    (fun c hc577 => by simp only [Store.set_def]; exact h.recLent c hc577) hc (fun t p ht hp => ?_)
  rw [hJ t p]
  by_cases e : t = a ∧ p = q
  · obtain ⟨rfl, rfl⟩ := e
    simp [Store.set_def] <;> omega
  · have : t * 4 + p ≠ a * 4 + q := fun e' => e ((idx_inj hp hq).1 e')
    simp [Store.set_def, this, e] <;> omega

set_option hygiene false in
/-- The stepping CPU's four `CntOK` clauses at its new pc. -/
macro "jk " hp:ident : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_⟩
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
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (h.cpu k).recTop (by dsimp only at hq; omega)
        first | (simp [upd_apply]; done) | (simpa [upd_apply] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (h.cpu k).recQ (by dsimp only at hq; omega)
        first | (simp [upd_apply]; done) | (simpa [upd_apply] using hf)))
    | rotate_left))

/-- A load of the level a record lends: a level. -/
theorem n_lde (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (h : Cnt s)
    (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 64 ∨ (s.cpu k).pc = 138 ∨ (s.cpu k).pc = 151 ∨ (s.cpu k).pc = 302 ∨
      (s.cpu k).pc = 531 ∨
      (s.cpu k).pc = 357 ∨ (s.cpu k).pc = 370) : Cnt (step prog s k v) := by
  rcases hp with hp | hp | hp | hp | hp | hp | hp
  all_goals
    have hw := waiveC_step_other hI hK hF hC hV h k v (by step_simp hp prog_eq; simp [upd_same])
    revert hw; step_simp hp prog_eq; intro hw
    refine h.keep k rfl rfl rfl rfl (by omega) (by simp) hw ?_ (fun t p => by simp [J, hp])
    jk hp
    intro _; simpa [upd_apply] using h.tepB _

/-- The release found a level among the sleepers that remain. -/
theorem n_520 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (h : Cnt s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 520) :
    Cnt (step prog s k v) := by
  have hw := waiveC_step_other hI hK hF hC hV h k v (by
    step_simp hp prog_eq; split <;> simp [upd_same])
  revert hw; step_simp hp prog_eq; intro hw
  split <;> rename_i hc
  · simp only [hc, ↓reduceIte] at hw
    refine h.keep k rfl rfl rfl rfl (by omega) (by simp) hw ?_ (fun t p => by simp [J, hp])
    jk hp; intro _; exact of_decide_eq_true hc
  · simp only [hc, ↓reduceIte] at hw
    refine h.keep k rfl rfl rfl rfl (by omega) (by simp) hw ?_ (fun t p => by simp [J, hp])
    jk hp

/-- The lock whose record the CPU is at is a lock. -/
theorem ts_lock (hI : Inv s) (hF : FInv s) (k : Fin n)
    (hp : (61 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 65) ∨ (128 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 165) ∨
      (299 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 303) ∨ (521 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 538) ∨
      (347 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 384)) :
    1 ≤ (s.cpu k).l "ts" ∧ (s.cpu k).l "ts" ≤ NLOCKS := by
  rcases hp with hp | hp | hp | hp | hp
  rotate_left 4
  · rw [(hF.cpu k).tsX (by omega)]; exact (hI.cpu k).xB (by omega)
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

/-- `lend_inherit` counts the level it is about to lend. -/
theorem n_lent (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hPop : Popped s)
    (hV : Cov s) (hS : Scan s) (h : Cnt s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 134 ∨ (s.cpu k).pc = 140 ∨ (s.cpu k).pc = 163 ∨ (s.cpu k).pc = 527 ∨
      (s.cpu k).pc = 533 ∨
      (s.cpu k).pc = 353 ∨ (s.cpu k).pc = 359 ∨ (s.cpu k).pc = 382) : Cnt (step prog s k v) := by
  have hpb : (s.cpu k).l "p" < 4 := by
    by_cases hw : (s.cpu k).pc ≤ 242
    · simpa [NPRIO, Concurrency.Lend.NPRIO] using (hI.cpu k).pB (by omega)
    · by_cases hw2 : (s.cpu k).pc ≤ 459
      · simpa [NPRIO, Concurrency.Lend.NPRIO] using
          (hS k).pW (by omega) (Or.inr (Or.inl (by omega)))
      · exact (h.cpu k).pBR (by omega)
  have hnotRec : ∀ c : Fin n, (s.cpu c).pc = 577 → (s.cpu k).l "t" ≠ c.val + 1 := by
    intro c hc577 he
    rcases hp with hp | hp | hp | hp | hp | hp | hp | hp
    · have hto := (hC.cpu k).tO (by omega)
      have ho := (hV.cpu k).oPos (by omega)
      have hcand := hC.pinned k (by unfold pinP; omega) ho
      rw [← hto, he] at hcand; exact rec_not_cand hI hC h (by omega) _ hcand
    · have hto := (hC.cpu k).tO (by omega)
      have ho := (hV.cpu k).oPos (by omega)
      have hcand := hC.pinned k (by unfold pinP; omega) ho
      rw [← hto, he] at hcand; exact rec_not_cand hI hC h (by omega) _ hcand
    · have hto := (hC.cpu k).tO (by omega)
      have ho := (hV.cpu k).oPos (by omega)
      have hcand := hC.pinned k (by unfold pinP; omega) ho
      rw [← hto, he] at hcand; exact rec_not_cand hI hC h (by omega) _ hcand
    · obtain ⟨w, hw1, hw2, -⟩ := hPop k (by omega)
      simp only [pT, hp, show ¬ (495 ≤ 527 ∧ 527 ≤ 503) by omega, ↓reduceIte] at hw1
      have hwc : w = c := Fin.ext (by omega); subst hwc; omega
    · obtain ⟨w, hw1, hw2, -⟩ := hPop k (by omega)
      simp only [pT, hp, show ¬ (495 ≤ 533 ∧ 533 ≤ 503) by omega, ↓reduceIte] at hw1
      have hwc : w = c := Fin.ext (by omega); subst hwc; omega
    · have hto := (hC.cpu k).tO (by omega)
      have ho := (hV.cpu k).oPos (by omega)
      have hcand := hC.pinned k (by unfold pinP; omega) ho
      rw [← hto, he] at hcand; exact rec_not_cand hI hC h (by omega) _ hcand
    · have hto := (hC.cpu k).tO (by omega)
      have ho := (hV.cpu k).oPos (by omega)
      have hcand := hC.pinned k (by unfold pinP; omega) ho
      rw [← hto, he] at hcand; exact rec_not_cand hI hC h (by omega) _ hcand
    · have hto := (hC.cpu k).tO (by omega)
      have ho := (hV.cpu k).oPos (by omega)
      have hcand := hC.pinned k (by unfold pinP; omega) ho
      rw [← hto, he] at hcand; exact rec_not_cand hI hC h (by omega) _ hcand
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp
  all_goals
    have hw := waiveC_step_other hI hK hF hC hV h k v (by step_simp hp prog_eq; simp [upd_same])
    revert hw; step_simp hp prog_eq; intro hw
    refine h.lentAdd k _ _ hpb (by omega) (by simp) hw hnotRec ?_
      (fun t p => by simp [J, hp, upd_apply])
    jk hp

/-- The old level is given back: by `lend_return`, `lend_inherit` after a raise, or `lend_waive`. -/
theorem n_back (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s)
    (h : Cnt s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 66 ∨ (s.cpu k).pc = 142 ∨ (s.cpu k).pc = 153 ∨ (s.cpu k).pc = 304 ∨
      (s.cpu k).pc = 535 ∨
      (s.cpu k).pc = 361 ∨ (s.cpu k).pc = 372) : Cnt (step prog s k v) := by
  have heb : (s.cpu k).l "e" < 4 := (h.cpu k).eB (by omega)
  rcases hp with hp | hp | hp | hp | hp | hp | hp
  all_goals
    have hw := waiveC_step_other hI hK hF hC hV h k v (by step_simp hp prog_eq; simp [upd_same])
    revert hw; step_simp hp prog_eq; intro hw
    refine h.backAdd k _ _ heb (by omega) (by simp) hw ?_
      (fun t p => by simp [J, hp, upd_apply])
    jk hp

set_option hygiene false in
/-- A write of a record's word (not pc `152`), leaving `htep` and the `lk`/`J` equation. -/
macro "jwr " hp:ident : tactic => `(tactic| (
  have hx := ts_lock hI hF k (by omega)
  have hw := waiveC_step_other hI hK hF hC hV h k v (by step_simp $hp prog_eq; simp [upd_same])
  revert hw; step_simp $hp prog_eq; intro hw
  refine h.words k ((s.cpu k).l "ts")
    (by first | rfl | (funext y; simp [Store.set_def]))
    (by first | rfl | (funext y; simp [Store.set_def]))
    (fun b hb => by simp [Store.set_def, hb]) hx (by omega) (by simp) hw ?_ ?_ (fun t p ht hp4 => ?_)
  · jk $hp))

/-- The record's thread cleared: what it lent is owed back. -/
theorem n_clr (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (h : Cnt s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 65 ∨ (s.cpu k).pc = 303) :
    Cnt (step prog s k v) := by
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

/-- `lend_waive` clears `inh[ts]` and enters pc `153`, establishing `waiveC`. -/
theorem n_152 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (h : Cnt s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 152) : Cnt (step prog s k v) := by
  have hx := ts_lock hI hF k (by omega)
  have hi := (hV.cpu k).iRd (by omega)
  have he := (hV.cpu k).eRd (by omega)
  have hipos := (hV.cpu k).iPos (by omega)
  have hts := (hF.cpu k).tsX (by omega)
  have hcandK : Cand s ((s.cpu k).l "i") ((s.cpu k).l "x") := by
    have hinh : s.g "inh" ((s.cpu k).l "x") = (s.cpu k).l "i" := by rw [← hts, hi]
    have hne : s.g "inh" ((s.cpu k).l "x") ≠ 0 := by rw [hinh]; exact hipos
    rw [← hinh]; exact hC.lends _ hne
  have hother : ∀ c : Fin n, c ≠ k → ((s.cpu c).pc = 153 ∨ (s.cpu c).pc = 372) →
      Cand (step prog s k v) ((s.cpu c).l "i") ((s.cpu c).l "x") :=
    fun c ek hc => cand_step_pin hI hK hF hC ek (by unfold pinP; omega) ((hV.cpu c).iPos (by omega))
      (h.waiveC c hc) v
  revert hother; step_simp hp prog_eq; intro hother
  refine h.words k ((s.cpu k).l "ts")
    (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
    (fun b hb => by simp [Store.set_def, hb]) hx (by omega) (by simp) ?_ ?_ ?_ (fun t p ht hp4 => ?_)
  · intro c hc
    by_cases ek : c = k
    · subst ek
      simp only [upd_same, upd_apply]
      exact hcandK.keep hI.ids c
        (fun h1 => Or.inl (by simp [Store.set_def, h1]))
        (fun _ hu _ => by simp [Store.set_def, hu])
        (fun hw _ _ => by simp only [relWin, tranWin] at hw; omega)
    · simp only [upd_ne _ _ _ _ ek] at hc ⊢
      exact hother c ek hc
  · jk hp
  · simpa [Store.set_def] using h.tepB _
  · by_cases e : t = (s.cpu k).l "i" ∧ p = (s.cpu k).l "e"
    · obtain ⟨rfl, rfl⟩ := e
      simp [lk, J, hp, upd_apply, Store.set_def, ← hi, ← he, ht]
    · have e' : ¬ (t = s.g "inh" ((s.cpu k).l "ts") ∧ p = s.g "tepri" ((s.cpu k).l "ts")) := by
        rw [← he, ← hi]; exact e
      simp [lk, J, hp, upd_apply, Store.set_def, e, e', ht]

/-- `lend_waive` clears `inh[ts]` and enters pc `372`, establishing `waiveC`. -/
theorem n_371 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (h : Cnt s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 371) : Cnt (step prog s k v) := by
  have hx := ts_lock hI hF k (by omega)
  have hi := (hV.cpu k).iRd (by omega)
  have he := (hV.cpu k).eRd (by omega)
  have hipos := (hV.cpu k).iPos (by omega)
  have hts := (hF.cpu k).tsX (by omega)
  have hcandK : Cand s ((s.cpu k).l "i") ((s.cpu k).l "x") := by
    have hinh : s.g "inh" ((s.cpu k).l "x") = (s.cpu k).l "i" := by rw [← hts, hi]
    have hne : s.g "inh" ((s.cpu k).l "x") ≠ 0 := by rw [hinh]; exact hipos
    rw [← hinh]; exact hC.lends _ hne
  have hother : ∀ c : Fin n, c ≠ k → ((s.cpu c).pc = 153 ∨ (s.cpu c).pc = 372) →
      Cand (step prog s k v) ((s.cpu c).l "i") ((s.cpu c).l "x") :=
    fun c ek hc => cand_step_pin hI hK hF hC ek (by unfold pinP; omega) ((hV.cpu c).iPos (by omega))
      (h.waiveC c hc) v
  revert hother; step_simp hp prog_eq; intro hother
  refine h.words k ((s.cpu k).l "ts")
    (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
    (fun b hb => by simp [Store.set_def, hb]) hx (by omega) (by simp) ?_ ?_ ?_ (fun t p ht hp4 => ?_)
  · intro c hc
    by_cases ek : c = k
    · subst ek
      simp only [upd_same, upd_apply]
      exact hcandK.keep hI.ids c
        (fun h1 => Or.inl (by simp [Store.set_def, h1]))
        (fun _ hu _ => by simp [Store.set_def, hu])
        (fun hw _ _ => by simp only [relWin, tranWin] at hw; omega)
    · simp only [upd_ne _ _ _ _ ek] at hc ⊢
      exact hother c ek hc
  · jk hp
  · simpa [Store.set_def] using h.tepB _
  · by_cases e : t = (s.cpu k).l "i" ∧ p = (s.cpu k).l "e"
    · obtain ⟨rfl, rfl⟩ := e
      simp [lk, J, hp, upd_apply, Store.set_def, ← hi, ← he, ht]
    · have e' : ¬ (t = s.g "inh" ((s.cpu k).l "ts") ∧ p = s.g "tepri" ((s.cpu k).l "ts")) := by
        rw [← he, ← hi]; exact e
      simp [lk, J, hp, upd_apply, Store.set_def, e, e', ht]

/-- The level written before the thread: the record lends to nobody yet. -/
theorem n_lvl0 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (hS : Scan s) (h : Cnt s)
    (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 135 ∨ (s.cpu k).pc = 164 ∨ (s.cpu k).pc = 528 ∨
      (s.cpu k).pc = 354 ∨ (s.cpu k).pc = 383) :
    Cnt (step prog s k v) := by
  have hpb : (s.cpu k).l "p" < 4 := by
    by_cases hw : (s.cpu k).pc ≤ 242
    · simpa [NPRIO, Concurrency.Lend.NPRIO] using (hI.cpu k).pB (by omega)
    · by_cases hw2 : (s.cpu k).pc ≤ 459
      · simpa [NPRIO, Concurrency.Lend.NPRIO] using
          (hS k).pW (by omega) (Or.inr (Or.inl (by omega)))
      · exact (h.cpu k).pBR (by omega)
  rcases hp with hp | hp | hp | hp | hp
  all_goals
    have hn := (hV.cpu k).none (by omega)
    jwr hp
    · simpa [Store.set_def] using hpb
    · have e0 : t ≠ 0 := ht
      simp [lk, J, hp, upd_apply, Store.set_def, hn, e0]

/-- The thread written: the record shows what the CPU counted. -/
theorem n_inh (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (h : Cnt s)
    (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 136 ∨ (s.cpu k).pc = 165 ∨ (s.cpu k).pc = 529 ∨
      (s.cpu k).pc = 355 ∨ (s.cpu k).pc = 384) :
    Cnt (step prog s k v) := by
  rcases hp with hp | hp | hp | hp | hp
  all_goals
    have hn := (hV.cpu k).none (by omega)
    have htp := (hV.cpu k).tepEq (by omega)
    jwr hp
    · simpa [Store.set_def] using h.tepB _
    · have e0 : t ≠ 0 := ht
      simp [lk, J, hp, upd_apply, Store.set_def, hn, htp, e0]

/-- A raise: the new level is the record's, the old one owed back. -/
theorem n_lvl1 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (hS : Scan s) (h : Cnt s)
    (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 141 ∨ (s.cpu k).pc = 534 ∨
      (s.cpu k).pc = 360) : Cnt (step prog s k v) := by
  have hpb : (s.cpu k).l "p" < 4 := by
    by_cases hw : (s.cpu k).pc ≤ 242
    · simpa [NPRIO, Concurrency.Lend.NPRIO] using (hI.cpu k).pB (by omega)
    · by_cases hw2 : (s.cpu k).pc ≤ 459
      · simpa [NPRIO, Concurrency.Lend.NPRIO] using
          (hS k).pW (by omega) (Or.inr (Or.inl (by omega)))
      · exact (h.cpu k).pBR (by omega)
  rcases hp with hp | hp | hp
  all_goals
    have hm := (hV.cpu k).mine (by omega)
    have he := (hV.cpu k).eRd (by omega)
    jwr hp
    · simpa [Store.set_def] using hpb
    · by_cases e1 : t = (s.cpu k).l "t" <;> by_cases e2 : p = (s.cpu k).l "p" <;>
        by_cases e3 : p = (s.cpu k).l "e" <;>
        simp [lk, J, hp, upd_apply, Store.set_def, hm, ← he, e1, e2, e3] <;> omega

/-- Recycle entry check (`571: br (top == 0) 583`): establishes `recTop`. -/
theorem n_571 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (h : Cnt s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 571) : Cnt (step prog s k v) := by
  have hw := waiveC_step_other hI hK hF hC hV h k v (by
    step_simp hp prog_eq; split <;> simp [upd_same])
  revert hw; step_simp hp prog_eq; intro hw
  split <;> rename_i hc
  · simp only [hc, ↓reduceIte] at hw
    refine h.keep k rfl rfl rfl rfl (by omega) (by simp) hw ?_ (fun t p => by simp [J, hp])
    jk hp; intro _; exact beq_iff_eq.1 hc
  · simp only [hc, ↓reduceIte] at hw
    refine h.keep k rfl rfl rfl rfl (by omega) (by simp) hw ?_ (fun t p => by simp [J, hp])
    jk hp

/-- Recycle loop header (`575: br (q < 4) 580`): establishes `recQ`. -/
theorem n_575 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (h : Cnt s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 575) : Cnt (step prog s k v) := by
  have hw := waiveC_step_other hI hK hF hC hV h k v (by
    step_simp hp prog_eq; split <;> simp [upd_same])
  revert hw; step_simp hp prog_eq; intro hw
  split <;> rename_i hc
  · simp only [hc, ↓reduceIte] at hw
    refine h.keep k rfl rfl rfl rfl (by omega) (by simp) hw ?_ (fun t p => by simp [J, hp])
    jk hp; intro _; exact of_decide_eq_true hc
  · simp only [hc, ↓reduceIte] at hw
    refine h.keep k rfl rfl rfl rfl (by omega) (by simp) hw ?_ (fun t p => by simp [J, hp])
    jk hp

/-- Recycle zeroes `lent[self*4+q]` (`576 -> 577`), entering `recZeroing` with `recLent = 0`. -/
theorem n_576 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (h : Cnt s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 576) : Cnt (step prog s k v) := by
  have hself : (s.cpu k).l "self" = k.val + 1 := by
    rw [(hI.cpu k).selfOff (by omega), hI.ids k]
  have hq4 : (s.cpu k).l "q" < 4 := (h.cpu k).recQ (by omega)
  have hw := waiveC_step_other hI hK hF hC hV h k v (by step_simp hp prog_eq; simp [upd_same])
  revert hw; step_simp hp prog_eq; intro hw
  refine ⟨cnt_upd h.cpu k _ (by jk hp), h.tepB, h.inhR, hw, ?_, fun t p ht hp4 hrz => ?_⟩
  · intro c hc577
    by_cases e : c = k
    · subst e; simp [upd_same, Store.set_def, hself]
    · simp only [upd_ne _ _ _ _ e] at hc577 ⊢
      have hqc := (h.cpu c).recQ (by omega)
      have hne : (c.val + 1) * 4 + (s.cpu c).l "q" ≠ (s.cpu k).l "self" * 4 + (s.cpu k).l "q" := by
        rw [hself]; intro e'; exact e (Fin.ext (by have := (idx_inj hqc hq4).1 e'; omega))
      simp only [Store.set_def, hne, and_false, ↓reduceIte]
      exact h.recLent c hc577
  · have hne : t ≠ k.val + 1 ∨ p ≠ (s.cpu k).l "q" := by
      refine Classical.byContradiction fun hne' => hrz ⟨k, ?_, ?_, ?_⟩
      · omega
      · simp [upd_same]
      · simp [upd_same, upd_apply]; omega
    have hidx : t * 4 + p ≠ (s.cpu k).l "self" * 4 + (s.cpu k).l "q" := by
      rw [hself]; intro e'; have := (idx_inj hp4 hq4).1 e'; omega
    have hrz0 : ¬ recZeroing s t p := by
      rintro ⟨c, ec1, ec2, ec3⟩
      have eck : c ≠ k := fun e => by subst e; omega
      exact hrz ⟨c, ec1, by simp only [upd_ne _ _ _ _ eck]; exact ec2,
        by simp only [upd_ne _ _ _ _ eck]; exact ec3⟩
    have h1 := h.cnt t p ht hp4 hrz0
    let c' : Cpu := { pc := 576 + 1, id := (s.cpu k).id, l := upd (s.cpu k).l "_" (s.g "lent" ((s.cpu k).l "self" * 4 + (s.cpu k).l "q")) }
    have h2 := cpuSum_upd s.cpu k c' (J t p)
    have hJ0 : J t p c' = J t p (s.cpu k) := by simp [c', J, hp]
    have hls : lockSum (s.g.set "lent" ((s.cpu k).l "self" * 4 + (s.cpu k).l "q") 0) t p NLOCKS =
        lockSum s.g t p NLOCKS :=
      (lockSum_step s.g _ t p 0 (fun _ _ => by simp [lk, Store.set_def]) NLOCKS).2 (by omega)
    show (s.g.set "lent" ((s.cpu k).l "self" * 4 + (s.cpu k).l "q") 0) "lent" (t * 4 + p) =
      (s.g.set "lent" ((s.cpu k).l "self" * 4 + (s.cpu k).l "q") 0) "back" (t * 4 + p) +
        lockSum (s.g.set "lent" ((s.cpu k).l "self" * 4 + (s.cpu k).l "q") 0) t p NLOCKS +
        cpuSum (upd s.cpu k c') (J t p)
    simp only [Store.set_def, hidx, and_false, ↓reduceIte, hls] at *
    omega

/-- Recycle zeroes `back[self*4+q]` (`577 -> 578`), restoring `0 = 0 + 0 + 0`. -/
theorem n_577 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hPop : Popped s)
    (hV : Cov s) (h : Cnt s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 577) :
    Cnt (step prog s k v) := by
  have hself : (s.cpu k).l "self" = k.val + 1 := by
    rw [(hI.cpu k).selfOff (by omega), hI.ids k]
  have hq4 : (s.cpu k).l "q" < 4 := (h.cpu k).recQ (by omega)
  have hw := waiveC_step_other hI hK hF hC hV h k v (by step_simp hp prog_eq; simp [upd_same])
  revert hw; step_simp hp prog_eq; intro hw
  refine ⟨cnt_upd h.cpu k _ (by jk hp), h.tepB, h.inhR, hw, ?_, fun t p ht hp4 hrz => ?_⟩
  · intro c hc577
    by_cases e : c = k
    · subst e; simp [upd_same] at hc577
    · simp only [upd_ne _ _ _ _ e] at hc577 ⊢
      simp only [Store.set_def]
      exact h.recLent c hc577
  · let c' : Cpu := { pc := 577 + 1, id := (s.cpu k).id, l := upd (s.cpu k).l "_" (s.g "back" ((s.cpu k).l "self" * 4 + (s.cpu k).l "q")) }
    have h2 := cpuSum_upd s.cpu k c' (J t p)
    have hJ0 : J t p c' = J t p (s.cpu k) := by simp [c', J, hp]
    have hls : lockSum (s.g.set "back" ((s.cpu k).l "self" * 4 + (s.cpu k).l "q") 0) t p NLOCKS =
        lockSum s.g t p NLOCKS :=
      (lockSum_step s.g _ t p 0 (fun _ _ => by simp [lk, Store.set_def]) NLOCKS).2 (by omega)
    show (s.g.set "back" ((s.cpu k).l "self" * 4 + (s.cpu k).l "q") 0) "lent" (t * 4 + p) =
      (s.g.set "back" ((s.cpu k).l "self" * 4 + (s.cpu k).l "q") 0) "back" (t * 4 + p) +
        lockSum (s.g.set "back" ((s.cpu k).l "self" * 4 + (s.cpu k).l "q") 0) t p NLOCKS +
        cpuSum (upd s.cpu k c') (J t p)
    by_cases etp : t = k.val + 1 ∧ p = (s.cpu k).l "q"
    · obtain ⟨rfl, rfl⟩ := etp
      have hl0 := h.recLent k hp
      have hls0 := rec_lockSum_zero hI hC h (c := k) (by omega) ((s.cpu k).l "q")
      have hcs0 := rec_cpuSum_zero hI hC hPop hV h (c := k) (by omega) ((s.cpu k).l "q")
      simp only [Store.set_def, hself, and_self, show ("lent" = "back") = False by decide,
        false_and, ↓reduceIte, hls, hls0, hl0, hJ0, hcs0] at *
      omega
    · have hidx : t * 4 + p ≠ (s.cpu k).l "self" * 4 + (s.cpu k).l "q" := by
        rw [hself]; intro e'; exact etp ((idx_inj hp4 hq4).1 e')
      have hrz0 : ¬ recZeroing s t p := by
        rintro ⟨c, ec1, ec2, ec3⟩
        by_cases eck : c = k
        · subst eck; exact etp ⟨ec1.symm, ec3.symm⟩
        · exact hrz ⟨c, ec1, by simp only [upd_ne _ _ _ _ eck]; exact ec2,
            by simp only [upd_ne _ _ _ _ eck]; exact ec3⟩
      have h1 := h.cnt t p ht hp4 hrz0
      simp only [Store.set_def, hidx, and_false, ↓reduceIte, hls] at *
      omega

/-- Retire clears `inh[rl]` on a dead lock whose `inh` is already `0`. -/
theorem n_591 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (h : Cnt s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 591) : Cnt (step prog s k v) := by
  have hdead : s.g "gets" ((s.cpu k).l "rl") % 2 = 1 :=
    ((hI.cpu k).retB (by omega)).1
  have hinh0 : s.g "inh" ((s.cpu k).l "rl") = 0 :=
    retire_clean_inh_of hI hC hdead
  have hw := waiveC_step_other hI hK hF hC hV h k v (by step_simp hp prog_eq; simp [upd_same])
  revert hw; step_simp hp prog_eq; intro hw
  refine h.keep k rfl rfl (funext fun y => by
      simp only [Store.set_def]
      split
      · rename_i ey; rw [ey.2, hinh0]
      · rfl) rfl (by omega) (by simp) hw (by jk hp)
    (fun t p => by simp [J, hp])

/-! ## Every step, every reachable state -/

theorem cnt_step (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hPop : Popped s)
    (hV : Cov s) (hS : Scan s) (h : Cnt s) (k : Fin n) (v : Nat) :
    Cnt (step prog s k v) := by
  by_cases hN' : 598 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact h
  have hN : (s.cpu k).pc < 598 := by omega
  by_cases hnv : (159 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 161) ∨
      (167 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 172) ∨ (378 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 380) ∨
      (386 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 391)
  · exact absurd hnv (hV.cpu k).never
  cases hx : nPcs.contains (s.cpu k).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblN hN hx
    rw [← progL.2] at hi
    exact neutral_n hI hK hF hC hV h hi ho
  | true =>
    simp only [nPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    have a1 := n_lde hI hK hF hC hV h k v
    have a2 := n_lent hI hK hF hC hPop hV hS h k v
    have a3 := n_back hI hK hF hC hV h k v
    have a4 := n_clr hI hK hF hC hV h k v
    have a5 := n_lvl0 hI hK hF hC hV hS h k v
    have a6 := n_inh hI hK hF hC hV h k v
    have a7 := n_lvl1 hI hK hF hC hV hS h k v
    have a8 := n_152 hI hK hF hC hV h k v
    have a8' := n_371 hI hK hF hC hV h k v
    have a9 := n_520 hI hK hF hC hV h k v
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    all_goals first
      | exact a1 (by omega) | exact a2 (by omega) | exact a3 (by omega) | exact a4 (by omega)
      | exact a5 (by omega) | exact a6 (by omega) | exact a7 (by omega) | exact a8 (by omega) | exact a8' (by omega)
      | exact a9 (by omega) | exact n_571 hI hK hF hC hV h k v hp
      | exact n_575 hI hK hF hC hV h k v hp | exact n_576 hI hK hF hC hV h k v hp
      | exact n_577 hI hK hF hC hPop hV h k v hp | exact n_591 hI hK hF hC hV h k v hp
      | exact absurd (by omega) hnv

theorem cnt_init : Cnt (init n) where
  cpu := fun c => by constructor <;> simp [init]
  tepB := fun u => by simp [init]
  inhR := fun b hb => by simp [init] at hb
  waiveC := fun c hc => by simp [init] at hc
  recLent := fun c hc => by simp [init] at hc
  cnt := fun t p ht _ _ => by
    have h1 : cpuSum (init n).cpu (J t p) = 0 := cpuSum_eq_zero (fun c => by simp [J, init])
    have h2 := lockSum_zero (init n).g t p (fun b => by simpa [init] using Ne.symm ht) NLOCKS
    rw [h1, h2]; rfl

/-- **The counts' invariant, of every reachable state.** -/
theorem cnt_reach (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) :
    Cnt s := by
  induction h with
  | refl => exact cnt_init
  | next i v hr ih =>
    exact cnt_step (inv_reach hr) (claim_reach hn hr) (finv_reach hn hr) (cinv_reach hn hr)
      (popped hn hr) (lcov_reach hn hr) (vinv_reach hn hr).scan ih i v

/-! ## The theorems -/

/-- **A count is its lenders.** Off the one-instruction recycle window `576 -> 577`,
what thread `t` has been lent at level `p` and not given back equals the records
lending it `p` plus the CPUs in `J`. -/
theorem lend_counts (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (t p : Nat) (ht : t ≠ 0) (hp : p < NPRIO) (hrz : ¬ recZeroing s t p) :
    s.g "lent" (t * NPRIO + p) =
      s.g "back" (t * NPRIO + p) + lockSum s.g t p NLOCKS + cpuSum s.cpu (J t p) :=
  (cnt_reach hn h).cnt t p ht hp hrz

/-- **Never less than is lent (`C:`).** At every instant, unconditionally, a record
that lends is counted (`back < lent`). -/
theorem lends_counted (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (b : Nat) (hb : s.g "inh" b ≠ 0) :
    s.g "back" (s.g "inh" b * NPRIO + s.g "tepri" b) <
      s.g "lent" (s.g "inh" b * NPRIO + s.g "tepri" b) := by
  have hCnt := cnt_reach hn h
  have hI := inv_reach h
  have hC := cinv_reach hn h
  obtain ⟨h1, h2⟩ := hCnt.inhR b hb
  have hrz : ¬ recZeroing s (s.g "inh" b) (s.g "tepri" b) := by
    rintro ⟨c, ec1, ec2, -⟩
    have hcand := hC.lends b hb
    rw [← ec1] at hcand
    exact rec_not_cand hI hC hCnt (by omega) b hcand
  have hc := hCnt.cnt _ _ hb (hCnt.tepB b) hrz
  have hle := lk_le_lockSum s.g (s.g "inh" b) (s.g "tepri" b) b NLOCKS h1 h2
  have : lk s.g (s.g "inh" b) (s.g "tepri" b) b = 1 := by simp [lk]
  show s.g "back" (s.g "inh" b * 4 + s.g "tepri" b) < s.g "lent" (s.g "inh" b * 4 + s.g "tepri" b)
  omega

/-- **Effective priority.** Computed from any base `b` and the counts (`Lend.best`),
it is at least as good as the level of every record that lends to the thread. -/
theorem epri_covers (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (u : Nat) (hu : s.g "inh" u ≠ 0) (b : Nat) :
    Concurrency.Lend.best s.g (s.g "inh" u) b ≤ s.g "tepri" u := by
  by_cases e : s.g "tepri" u < b
  · exact Concurrency.Lend.best_min _ _ _ _ e (lends_counted hn h u hu)
  · have := Concurrency.Lend.best_le s.g (s.g "inh" u) b; omega

/-- **What a hop leaves, in the counts.** -/
theorem hop_covers (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (c : Fin n)
    (hp : ((173 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 177) ∨ (392 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 396)) ∨
      (((178 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 179) ∨ (397 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 398)) ∧
        (s.cpu c).l "x" ≠ (s.cpu c).l "l"))
    (b : Nat) :
    Concurrency.Lend.best s.g ((s.cpu c).l "o") b ≤ (s.cpu c).l "p" := by
  obtain ⟨a1, a2, a3⟩ := hop_lends hn h c hp
  have := epri_covers hn h ((s.cpu c).l "x") (by rw [a1]; exact a2) b
  rw [a1] at this
  omega

/-- **Nothing is counted that nobody lends.** -/
theorem counted_attained (hn : n ≤ MAX_CPUS)
    (h : Reach prog (init n) s) (t p : Nat) (ht : t ≠ 0) (hp : p < NPRIO)
    (hrz : ¬ recZeroing s t p)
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
  have := lend_counts hn h t p ht hp hrz
  omega

/-- A CPU between a count and its words holds the chain of the lock whose record it is at. -/
theorem j_holds (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (c : Fin n) (t p : Nat) (hj : 0 < J t p (s.cpu c)) :
    Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "l") + 1) ∨
    Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "x") + 1) := by
  have hb : jB (s.cpu c).pc = true := by
    cases hb : jB (s.cpu c).pc with
    | true => rfl
    | false => rw [J_out hb] at hj; omega
  have hI := inv_reach h
  have hK := claim_reach hn h
  simp only [jB, Bool.or_eq_true, beq_iff_eq] at hb
  by_cases hw : 128 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 177
  · exact Or.inr (pin_holds hI hK (by unfold pinP; omega))
  · by_cases hr : 295 ≤ (s.cpu c).pc
    · exact Or.inl (relHolds hI (by unfold relP; omega))
    · exact Or.inl (outHolds hI (by unfold outerP; omega))

/-- **The counts are exact where no chain lock is held (`C=`).** -/
theorem counts_exact (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (hq : ∀ c : Fin n, ∀ b, ¬ Holds (s.cpu c) b) (t p : Nat) (ht : t ≠ 0) (hp : p < NPRIO)
    (hrz : ¬ recZeroing s t p) :
    s.g "lent" (t * NPRIO + p) = s.g "back" (t * NPRIO + p) + lockSum s.g t p NLOCKS := by
  have hz : cpuSum s.cpu (J t p) = 0 := cpuSum_eq_zero (fun c => by
    by_cases hz : J t p (s.cpu c) = 0
    · exact hz
    · rcases j_holds hn h c t p (by omega) with a | a
      · exact absurd a (hq c _)
      · exact absurd a (hq c _))
  have := lend_counts hn h t p ht hp hrz
  omega

/-- **`R:` (loan half)** — a recycling thread across the whole recycle sequence
(`572..581`) has no record lending to it, no CPU in `J` for it, and
`lent = back` at every level not in the one-instruction zeroing window
`576 -> 577` (`pc = 577 ∧ q = p`).
(At pc `577`, `lent` is zeroed before `back`, so `back > lent = 0` transiently;
`Lend.best` tests `back < lent`, while `lend_epri` tests `bk != ln`, relying on
the lifecycle invariant that a recycling thread record is unreachable to
`lend_epri` until republished.) -/
theorem recycle_clean_loans (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (c : Fin n) (hr : 572 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 581) :
    (∀ b, s.g "inh" b ≠ c.val + 1) ∧
    (∀ j p, J (c.val + 1) p (s.cpu j) = 0) ∧
    (∀ p, p < NPRIO → ¬ ((s.cpu c).pc = 577 ∧ (s.cpu c).l "q" = p) →
      s.g "lent" ((c.val + 1) * NPRIO + p) =
        s.g "back" ((c.val + 1) * NPRIO + p)) := by
  have hI := inv_reach h
  have hC := cinv_reach hn h
  have hCnt := cnt_reach hn h
  have hPop := popped hn h
  have hV := lcov_reach hn h
  refine ⟨fun b he => by
      have hcand := hC.lends b (by rw [he]; omega)
      rw [he] at hcand
      exact rec_not_cand hI hC hCnt hr b hcand,
    fun j p => rec_J_zero hI hC hPop hV hCnt hr j p, fun p hp hnr => ?_⟩
  have hrz : ¬ recZeroing s (c.val + 1) p := by
    rintro ⟨c', ec1, ec2, ec3⟩
    have e : c' = c := Fin.ext (by omega)
    subst e; exact hnr ⟨ec2, ec3⟩
  have hc := lend_counts hn h (c.val + 1) p (by omega) hp hrz
  have hls := rec_lockSum_zero hI hC hCnt hr p
  have hcs := rec_cpuSum_zero hI hC hPop hV hCnt hr p
  rw [hls, hcs] at hc; omega

/-- info: 'Concurrency.GateLock2.cnt_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cnt_reach

/-- info: 'Concurrency.GateLock2.lends_counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lends_counted

/-- info: 'Concurrency.GateLock2.epri_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms epri_covers

/-- info: 'Concurrency.GateLock2.counts_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms counts_exact

/-- info: 'Concurrency.GateLock2.recycle_clean_loans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recycle_clean_loans

end Concurrency.GateLock2
