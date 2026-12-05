-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock2_view
import concurrency.turnstile2_named
import concurrency.turnstile2_export

/-!
# concurrency/gatelock2_view_step.lean

The view and the joining line of concurrency/gatelock2_view.lean
across a step: from a state of concurrency/gatelock2.lean's
listing, on at most `MAX_CPUS = 8` CPUs, that is

1. seen as a reachable state `s2 : Sys (n + n)` of
   concurrency/turnstile2.lean's program (`Rel s s2`), with
   decoupled per-lock chain locks (`lkFree`, `lkBusy`),
2. compliant with the joining-line invariant `Claim s`, and
3. compliant with `Scan s`, the losing release's walk lends at a
   level,

every step reaches a state that is 1 (`view_step`) and 2
(`claim_step`). That it is 3, and so the joint theorem
(`vinv_reach`), is concurrency/gatelock2_scan.lean's.

This is concurrency/lendlock2_view_step.lean at the gate-word
listing's pcs. Structure, as there:

* `tblS`, `tblA`, `tblM`: the instructions that are stutters of the
  view, the thread agent's own and the mover's own, discharged for
  `Rel` by `decide +kernel` (467, 58 and 44 of the 598). Every
  instruction the gate added is in `tblS`; the losing release's
  walk adds its 22 to the mover's.
* `hPcs` (29 pcs): hand-proved cases (`v_*`) over compound
  turnstile2 lemmas (`t2_*`), using `t2_chain_free`. The second
  walk's are `v_430`, `v_437` and `v_457`, with `v_312`, the wake's
  branch on the gate. `v_430`, the mover's entry, is where `Scan`
  is used: turnstile2's mover takes a level.
* `claim_step`: preserves `Claim`. `gateB_step`: the gate word
  names a thread or none; at the hand-off (543) the thread written
  is the one the release has just popped, a real thread
  (`popped_real`). The second walk's cases are the first's, 219
  later, but for `asleep`: the walker there is a release, which is
  on no turnstile.

No sorry, no custom axioms.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.GateLock2
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS BLOCKED RUNNING RUNNABLE)

variable {n : Nat}

/-- `turnstile2.lean`'s listing as a term the kernel reads. -/
def t2L : { L : List Instr // Concurrency.Turnstile2.prog = L } :=
  ⟨_, Concurrency.Turnstile2.prog_eq⟩

def aTab (p : Nat) (ins : Instr) : Bool :=
  aOK p ins && (t2L.1[phiA p]? == some (rnI ρa phiA ins))

def mTab (p : Nat) (ins : Instr) : Bool :=
  mOK p ins && (t2L.1[phiM p]? == some (rnI ρm phiM ins))

def aPcs : List Nat :=
  [56, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98,
   248, 250, 461, 462, 463,
   468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483,
   485, 486, 487, 488, 489, 490, 491,
   493, 494, 495, 496, 497, 498, 499,
   501, 502, 503, 504, 505]

def mPcs : List Nat :=
  [215, 216, 217, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231,
   232, 233, 234, 235, 236, 237,
   434, 435, 436, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450,
   451, 452, 453, 454, 455, 456]

def hPcs : List Nat :=
  [0, 1, 2, 3, 49, 55, 80, 83, 211, 218, 238, 243, 244, 245, 246, 247, 249, 251,
   312, 430, 437, 457, 467, 484, 492, 500, 547, 567, 568]

set_option maxRecDepth 100000 in
theorem tblS : allPcs progL.1 598
    (fun p => aPcs.contains p || mPcs.contains p || hPcs.contains p) sOK = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem tblA : allPcs progL.1 598 (fun p => !aPcs.contains p) aTab = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem tblM : allPcs progL.1 598 (fun p => !mPcs.contains p) mTab = true := by
  decide +kernel

/-! ## Agent bookkeeping & `Rel` step builders -/

theorem upd_aI {s2 : Sys (n + n)} (k : Fin n) (a' : Cpu) :
    upd s2.cpu (aI k) a' (aI k) = a' ∧ upd s2.cpu (aI k) a' (mI k) = s2.cpu (mI k) ∧
    ∀ j, j ≠ k → upd s2.cpu (aI k) a' (aI j) = s2.cpu (aI j) ∧
      upd s2.cpu (aI k) a' (mI j) = s2.cpu (mI j) :=
  ⟨upd_same _ _ _, upd_ne _ _ _ _ (Ne.symm (aI_ne_mI k k)), fun j hj =>
    ⟨upd_ne _ _ _ _ (fun e => hj (aI_inj e)), upd_ne _ _ _ _ (Ne.symm (aI_ne_mI k j))⟩⟩

theorem upd_mI {s2 : Sys (n + n)} (k : Fin n) (m' : Cpu) :
    upd s2.cpu (mI k) m' (mI k) = m' ∧ upd s2.cpu (mI k) m' (aI k) = s2.cpu (aI k) ∧
    ∀ j, j ≠ k → upd s2.cpu (mI k) m' (aI j) = s2.cpu (aI j) ∧
      upd s2.cpu (mI k) m' (mI j) = s2.cpu (mI j) :=
  ⟨upd_same _ _ _, upd_ne _ _ _ _ (aI_ne_mI k k), fun j hj =>
    ⟨upd_ne _ _ _ _ (aI_ne_mI j k), upd_ne _ _ _ _ (fun e => hj (mI_inj e))⟩⟩

theorem Rel.mk' {s : Sys n} {s2 : Sys (n + n)} (h : Rel s s2) (k : Fin n) {g' g2' : Store}
    {c' : Cpu} {cpu2' : Fin (n + n) → Cpu} {ctx ctx2 : Nat → Ctxt}
    (hm : MemRel n g' g2') (hc : CpuRel n c' (cpu2' (aI k)) (cpu2' (mI k)))
    (ho : ∀ j, j ≠ k → cpu2' (aI j) = s2.cpu (aI j) ∧ cpu2' (mI j) = s2.cpu (mI j))
    (hf : ∀ b, (∀ i : Fin (n + n), Concurrency.Turnstile2.inCrit (cpu2' i) → (cpu2' i).l "b" ≠ b) →
      g2' "lk_owner" b = g2' "lk_next" b)
    (hb : ∀ i : Fin (n + n), Concurrency.Turnstile2.inCrit (cpu2' i) →
      g2' "lk_owner" ((cpu2' i).l "b") + 1 = g2' "lk_next" ((cpu2' i).l "b")) :
    Rel { g := g', cpu := upd s.cpu k c', ctx := ctx }
      { g := g2', cpu := cpu2', ctx := ctx2 } where
  mem := hm
  cpu j := by
    show CpuRel n (upd s.cpu k c' j) (cpu2' (aI j)) (cpu2' (mI j))
    by_cases e : j = k
    · subst e; rw [upd_same]; exact hc
    · rw [upd_ne _ _ _ _ e, (ho j e).1, (ho j e).2]; exact h.cpu j
  lkFree := hf
  lkBusy := hb

/-- When one agent `j0` changes without entering/leaving `inCrit` or changing `"b"`,
and `lk_owner`/`lk_next` do not change, `lkFree` and `lkBusy` are preserved. -/
theorem lk_same {s2 : Sys (n + n)} {g2' : Store} {cpu2' : Fin (n + n) → Cpu}
    (hF : ∀ b, (∀ i : Fin (n + n), Concurrency.Turnstile2.inCrit (s2.cpu i) → (s2.cpu i).l "b" ≠ b) →
      s2.g "lk_owner" b = s2.g "lk_next" b)
    (hB : ∀ i : Fin (n + n), Concurrency.Turnstile2.inCrit (s2.cpu i) →
      s2.g "lk_owner" ((s2.cpu i).l "b") + 1 = s2.g "lk_next" ((s2.cpu i).l "b"))
    (ho : g2' "lk_owner" = s2.g "lk_owner") (hn : g2' "lk_next" = s2.g "lk_next")
    (hc : ∀ i : Fin (n + n),
      (Concurrency.Turnstile2.inCrit (cpu2' i) ↔ Concurrency.Turnstile2.inCrit (s2.cpu i)) ∧
      (Concurrency.Turnstile2.inCrit (cpu2' i) → (cpu2' i).l "b" = (s2.cpu i).l "b")) :
    (∀ b, (∀ i : Fin (n + n), Concurrency.Turnstile2.inCrit (cpu2' i) → (cpu2' i).l "b" ≠ b) →
      g2' "lk_owner" b = g2' "lk_next" b) ∧
    (∀ i : Fin (n + n), Concurrency.Turnstile2.inCrit (cpu2' i) →
      g2' "lk_owner" ((cpu2' i).l "b") + 1 = g2' "lk_next" ((cpu2' i).l "b")) := by
  refine ⟨fun b hnone => ?_, fun i hi => ?_⟩
  · rw [ho, hn]
    refine hF b fun i hi => ?_
    have hi' := (hc i).2 ((hc i).1.2 hi)
    rw [← hi']; exact hnone i ((hc i).1.2 hi)
  · rw [ho, hn, (hc i).2 hi]
    exact hB i ((hc i).1.1 hi)

/-- When one agent `j0` (previously not in `inCrit`) ENTERS `inCrit` on a free chain `b0`
(`lk_next[b0]` incremented by 1), `lkFree` and `lkBusy` are preserved. -/
theorem lk_enter {s2 : Sys (n + n)} {g2' : Store} {cpu2' : Fin (n + n) → Cpu}
    (j0 : Fin (n + n)) (b0 : Nat)
    (hF : ∀ b, (∀ i : Fin (n + n), Concurrency.Turnstile2.inCrit (s2.cpu i) → (s2.cpu i).l "b" ≠ b) →
      s2.g "lk_owner" b = s2.g "lk_next" b)
    (hB : ∀ i : Fin (n + n), Concurrency.Turnstile2.inCrit (s2.cpu i) →
      s2.g "lk_owner" ((s2.cpu i).l "b") + 1 = s2.g "lk_next" ((s2.cpu i).l "b"))
    (hncr0 : ¬ Concurrency.Turnstile2.inCrit (s2.cpu j0))
    (hfree : ∀ i : Fin (n + n), Concurrency.Turnstile2.inCrit (s2.cpu i) → (s2.cpu i).l "b" ≠ b0)
    (ho : g2' "lk_owner" = s2.g "lk_owner")
    (hn : g2' "lk_next" = upd (s2.g "lk_next") b0 (s2.g "lk_next" b0 + 1))
    (hcr : Concurrency.Turnstile2.inCrit (cpu2' j0)) (hb0 : (cpu2' j0).l "b" = b0)
    (hoth : ∀ i : Fin (n + n), i ≠ j0 → cpu2' i = s2.cpu i) :
    (∀ b, (∀ i : Fin (n + n), Concurrency.Turnstile2.inCrit (cpu2' i) → (cpu2' i).l "b" ≠ b) →
      g2' "lk_owner" b = g2' "lk_next" b) ∧
    (∀ i : Fin (n + n), Concurrency.Turnstile2.inCrit (cpu2' i) →
      g2' "lk_owner" ((cpu2' i).l "b") + 1 = g2' "lk_next" ((cpu2' i).l "b")) := by
  have heq : s2.g "lk_owner" b0 = s2.g "lk_next" b0 := hF b0 hfree
  refine ⟨fun b hnone => ?_, fun i hi => ?_⟩
  · by_cases eb : b = b0
    · exfalso; exact hnone j0 hcr (hb0.trans eb.symm)
    · rw [ho, hn, upd_ne _ _ _ _ eb]
      refine hF b fun i hi => ?_
      by_cases e : i = j0
      · subst e; exact absurd hi hncr0
      · rw [← hoth i e] at hi ⊢; exact hnone i hi
  · by_cases e : i = j0
    · subst e; rw [hb0, ho, hn, upd_same, heq]
    · rw [hoth i e] at hi ⊢
      have hne : (s2.cpu i).l "b" ≠ b0 := hfree i hi
      rw [ho, hn, upd_ne _ _ _ _ hne]
      exact hB i hi

/-- When one agent `j0` EXITS `inCrit` from chain `b0` (`lk_owner[b0]` incremented by 1),
using `Turnstile2.Inv.chain_exclusive` (no other agent holds `b0`), `lkFree` and `lkBusy` hold. -/
theorem lk_exit {s2 : Sys (n + n)} {g2' : Store} {cpu2' : Fin (n + n) → Cpu}
    (hT : Concurrency.Turnstile2.Inv s2) (j0 : Fin (n + n)) (b0 : Nat)
    (hF : ∀ b, (∀ i : Fin (n + n), Concurrency.Turnstile2.inCrit (s2.cpu i) → (s2.cpu i).l "b" ≠ b) →
      s2.g "lk_owner" b = s2.g "lk_next" b)
    (hB : ∀ i : Fin (n + n), Concurrency.Turnstile2.inCrit (s2.cpu i) →
      s2.g "lk_owner" ((s2.cpu i).l "b") + 1 = s2.g "lk_next" ((s2.cpu i).l "b"))
    (hcr0 : Concurrency.Turnstile2.inCrit (s2.cpu j0)) (hb0 : (s2.cpu j0).l "b" = b0)
    (ho : g2' "lk_owner" = upd (s2.g "lk_owner") b0 (s2.g "lk_owner" b0 + 1))
    (hn : g2' "lk_next" = s2.g "lk_next")
    (hncr : ¬ Concurrency.Turnstile2.inCrit (cpu2' j0))
    (hoth : ∀ i : Fin (n + n), i ≠ j0 → cpu2' i = s2.cpu i) :
    (∀ b, (∀ i : Fin (n + n), Concurrency.Turnstile2.inCrit (cpu2' i) → (cpu2' i).l "b" ≠ b) →
      g2' "lk_owner" b = g2' "lk_next" b) ∧
    (∀ i : Fin (n + n), Concurrency.Turnstile2.inCrit (cpu2' i) →
      g2' "lk_owner" ((cpu2' i).l "b") + 1 = g2' "lk_next" ((cpu2' i).l "b")) := by
  have hbusy : s2.g "lk_owner" b0 + 1 = s2.g "lk_next" b0 := by rw [← hb0]; exact hB j0 hcr0
  have huniq : ∀ i : Fin (n + n), i ≠ j0 → Concurrency.Turnstile2.inCrit (s2.cpu i) →
      (s2.cpu i).l "b" ≠ b0 := fun i hne hi eb => by
    have h1 := ((hT.lkCpu j0).2.2 hcr0)
    have h2 := ((hT.lkCpu i).2.2 hi)
    have ht1 : Concurrency.Turnstile2.holding (s2.cpu j0) := by
      unfold Concurrency.Turnstile2.inCrit at hcr0; unfold Concurrency.Turnstile2.holding; omega
    have ht2 : Concurrency.Turnstile2.holding (s2.cpu i) := by
      unfold Concurrency.Turnstile2.inCrit at hi; unfold Concurrency.Turnstile2.holding; omega
    have htk := hT.lkTk i j0 hne ht2 ht1 (eb.trans hb0.symm)
    rw [h2, h1, eb, hb0] at htk
    exact htk rfl
  refine ⟨fun b hnone => ?_, fun i hi => ?_⟩
  · by_cases eb : b = b0
    · subst eb; rw [ho, hn, upd_same, hbusy]
    · rw [ho, hn, upd_ne _ _ _ _ eb]
      refine hF b fun i hi => ?_
      by_cases e : i = j0
      · subst e; rw [hb0]; exact Ne.symm eb
      · rw [← hoth i e] at hi ⊢; exact hnone i hi
  · by_cases e : i = j0
    · subst e; exact absurd hi hncr
    · rw [hoth i e] at hi ⊢
      have hne := huniq i e hi
      rw [ho, hn, upd_ne _ _ _ _ hne]
      exact hB i hi

theorem rnI_plain {ρ : String → String} {φ : Nat → Nat} {ins : Instr} (h : ins.plain = true) :
    (rnI ρ φ ins).plain = true := by
  cases ins <;> first | rfl | exact h

theorem ρa_fix {y z : String} (h1 : z ≠ "ts") (h2 : z ≠ "w") (e : ρa y = z) : y = z := by
  unfold ρa at e
  split at e
  · exact absurd e.symm h1
  · split at e
    · exact absurd e.symm h2
    · exact e

theorem ρm_fix {y z : String} (h1 : z ≠ "ts") (h2 : z ≠ "t") (h3 : z ≠ "l") (e : ρm y = z) :
    y = z := by
  unfold ρm at e
  split at e
  · exact absurd e.symm h1
  · split at e
    · exact absurd e.symm h2
    · split at e
      · exact absurd e.symm h3
      · exact e

theorem Rel.stut {s : Sys n} {s2 : Sys (n + n)} (h : Rel s s2) {k : Fin n} {v : Nat}
    {ins : Instr} (hi : prog[(s.cpu k).pc]? = some ins) (hk : sOK (s.cpu k).pc ins = true) :
    Rel (step prog s k v) s2 := by
  have hpl : ins.plain = true := by
    simp only [sOK, Bool.and_eq_true] at hk; exact hk.1.1
  rw [step_plain hi hpl]
  obtain ⟨hm, hc⟩ := exec_stut (v := v) h.mem (h.cpu k) hk
  exact h.mk' k (cpu2' := s2.cpu) (ctx2 := s2.ctx) hm hc (fun _ _ => ⟨rfl, rfl⟩) h.lkFree h.lkBusy

theorem Rel.matchA {s : Sys n} {s2 : Sys (n + n)} (h : Rel s s2) {k : Fin n} {v v2 : Nat}
    {ins : Instr} (hi : prog[(s.cpu k).pc]? = some ins) (hpl : ins.plain = true)
    (hk : aTab (s.cpu k).pc ins = true) :
    Rel (step prog s k v) (step Concurrency.Turnstile2.prog s2 (aI k) v2) := by
  simp only [aTab, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨hk, h2⟩ := hk
  have hC := h.cpu k
  have h2' : Concurrency.Turnstile2.prog[(s2.cpu (aI k)).pc]? = some (rnI ρa phiA ins) := by
    rw [hC.apc, t2L.2]; exact h2
  rw [step_plain hi hpl, step_plain h2' (rnI_plain hpl)]
  simp only [aOK, Bool.and_eq_true, List.all_eq_true] at hk
  obtain ⟨⟨ho, hp⟩, hq⟩ := hk
  have E := exec_match (v := v) (v2 := v2) h.mem hC.la (fun _ => hC.aid) hC.apc ho hp
    (fun q hq' => (hq q hq').1.1.1.1.1.1.2)
  obtain ⟨⟨⟨⟨⟨⟨⟨q0, _⟩, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩ :=
    hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
  have hl := exec_frame s.g (s.cpu k) v ins
  have hid := Wait.exec_id s.g (s.cpu k) v ins
  obtain ⟨u1, u2, u3⟩ := upd_aI (s2 := s2) k (execInstr s2.g (s2.cpu (aI k)) v2 (rnI ρa phiA ins)).2
  have hfr : ∀ z, z ≠ "ts" → z ≠ "w" → ins.def? ≠ some z →
      (execInstr s2.g (s2.cpu (aI k)) v2 (rnI ρa phiA ins)).2.l z = (s2.cpu (aI k)).l z :=
    fun z h1 h2 hz => E.fr z (fun e => by
      cases hd : ins.def? with
      | none => rw [hd] at e; simp at e
      | some y =>
        rw [hd] at e hz
        simp only [Option.map_some, Option.some.injEq] at e
        exact hz (by rw [ρa_fix h1 h2 e]))
  have hbne : ins.def? ≠ some "b" := by simpa [bne_iff_ne] using q7
  have hq0 : inCritB (phiA (execInstr s.g (s.cpu k) v ins).2.pc) = inCritB (phiA (s.cpu k).pc) :=
    beq_iff_eq.1 q0
  have hlk := lk_same (cpu2' := upd s2.cpu (aI k) (execInstr s2.g (s2.cpu (aI k)) v2 (rnI ρa phiA ins)).2)
    h.lkFree h.lkBusy E.lko E.lkn fun i => by
    by_cases ei : i = aI k
    · subst ei; rw [upd_same]
      refine ⟨?_, fun _ => hfr "b" (by decide) (by decide) hbne⟩
      rw [← inCritB_iff, ← inCritB_iff, E.pc, hC.apc, hq0]
    · rw [upd_ne _ _ _ _ ei]; exact ⟨Iff.rfl, fun _ => rfl⟩
  refine h.mk' k E.mem ?_ u3 hlk.1 hlk.2
  rw [u1, u2]
  rw [beq_iff_eq] at q2
  exact {
    aid := E.id.trans (hC.aid.trans hid.symm)
    mid := by rw [hC.mid, hid]
    apc := E.pc
    mpc := by rw [hC.mpc, q2]
    la := E.lrel
    lm := hC.lm.frame q3 hl
    ab := fun hh => by
      obtain ⟨a1, a2⟩ := stay_sound q4 hh
      rw [hfr "b" (by decide) (by decide) (a2 "b" (by simp)), hC.ab a1,
        hl "l" (a2 "l" (by simp))]
    mb := fun hh => by
      obtain ⟨a1, a2⟩ := stay_sound q5 hh
      rw [hC.mb a1, hl "l2" (a2 "l2" (by simp))]
    st2 := fun hh => by
      obtain ⟨a1, a2⟩ := stay_sound (R := rg 247 250) q6 (by simpa [rg] using hh)
      rw [hfr "st2" (by decide) (by decide) (a2 "st2" (by simp)),
        hC.st2 (by simpa [rg] using a1), hl "st2" (a2 "st2" (by simp))] }

theorem Rel.matchM {s : Sys n} {s2 : Sys (n + n)} (h : Rel s s2) {k : Fin n} {v v2 : Nat}
    {ins : Instr} (hi : prog[(s.cpu k).pc]? = some ins) (hpl : ins.plain = true)
    (hk : mTab (s.cpu k).pc ins = true) :
    Rel (step prog s k v) (step Concurrency.Turnstile2.prog s2 (mI k) v2) := by
  simp only [mTab, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨hk, h2⟩ := hk
  have hC := h.cpu k
  have h2' : Concurrency.Turnstile2.prog[(s2.cpu (mI k)).pc]? = some (rnI ρm phiM ins) := by
    rw [hC.mpc, t2L.2]; exact h2
  rw [step_plain hi hpl, step_plain h2' (rnI_plain hpl)]
  simp only [mOK, Bool.and_eq_true, List.all_eq_true] at hk
  obtain ⟨⟨ho, hp⟩, hq⟩ := hk
  have E := exec_match (cpu := false) (v := v) (v2 := v2) h.mem hC.lm (fun e => by cases e) hC.mpc
    ho hp (fun q hq' => (hq q hq').1.1.1.1.1.1.2)
  obtain ⟨⟨⟨⟨⟨⟨⟨q0, _⟩, q1⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩ :=
    hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
  have hl := exec_frame s.g (s.cpu k) v ins
  have hid := Wait.exec_id s.g (s.cpu k) v ins
  obtain ⟨u1, u2, u3⟩ := upd_mI (s2 := s2) k (execInstr s2.g (s2.cpu (mI k)) v2 (rnI ρm phiM ins)).2
  have hfr : ∀ z, z ≠ "ts" → z ≠ "t" → z ≠ "l" → ins.def? ≠ some z →
      (execInstr s2.g (s2.cpu (mI k)) v2 (rnI ρm phiM ins)).2.l z = (s2.cpu (mI k)).l z :=
    fun z h1 h2 h3 hz => E.fr z (fun e => by
      cases hd : ins.def? with
      | none => rw [hd] at e; simp at e
      | some y =>
        rw [hd] at e hz
        simp only [Option.map_some, Option.some.injEq] at e
        exact hz (by rw [ρm_fix h1 h2 h3 e]))
  have hbne : ins.def? ≠ some "b" := by simpa [bne_iff_ne] using q7
  have hq0 : inCritB (phiM (execInstr s.g (s.cpu k) v ins).2.pc) = inCritB (phiM (s.cpu k).pc) :=
    beq_iff_eq.1 q0
  have hlk := lk_same (cpu2' := upd s2.cpu (mI k) (execInstr s2.g (s2.cpu (mI k)) v2 (rnI ρm phiM ins)).2)
    h.lkFree h.lkBusy E.lko E.lkn fun i => by
    by_cases ei : i = mI k
    · subst ei; rw [upd_same]
      refine ⟨?_, fun _ => hfr "b" (by decide) (by decide) (by decide) hbne⟩
      rw [← inCritB_iff, ← inCritB_iff, E.pc, hC.mpc, hq0]
    · rw [upd_ne _ _ _ _ ei]; exact ⟨Iff.rfl, fun _ => rfl⟩
  refine h.mk' k E.mem ?_ u3 hlk.1 hlk.2
  rw [u1, u2]
  rw [beq_iff_eq] at q1
  exact {
    aid := hC.aid.trans hid.symm
    mid := by rw [E.id, hC.mid, hid]
    apc := by rw [hC.apc, q1]
    mpc := E.pc
    la := hC.la.frame q3 hl
    lm := E.lrel
    ab := fun hh => by
      obtain ⟨a1, a2⟩ := stay_sound q4 hh
      rw [hC.ab a1, hl "l" (a2 "l" (by simp))]
    mb := fun hh => by
      obtain ⟨a1, a2⟩ := stay_sound q5 hh
      rw [hfr "b" (by decide) (by decide) (by decide) (a2 "b" (by simp)), hC.mb a1,
        hl "l2" (a2 "l2" (by simp))]
    st2 := fun hh => by
      obtain ⟨a1, a2⟩ := stay_sound (R := rg 247 250) q6 (by simpa [rg] using hh)
      rw [hC.st2 (by simpa [rg] using a1), hl "st2" (a2 "st2" (by simp))] }

/-! ## Compound `turnstile2` transitions -/

section agent

variable {N : Nat} {t : Sys N} {j : Fin N}

macro "t2run " hp:ident " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [stepsK, step, Concurrency.Turnstile2.prog_eq, $hp:ident, execInstr, Expr.eval,
      Cond.eval, Ref.eval, Ref.at, upd_apply, $ls,*])

theorem chain_succ {l : Nat} (h : l ≤ NLOCKS) : Concurrency.Turnstile2.chain l = l + 1 := by
  simp only [Concurrency.Turnstile2.chain, Concurrency.Turnstile2.NCHAIN, NLOCKS] at *
  omega

theorem chain_inj {l l' : Nat} (h : l ≤ NLOCKS) (h' : l' ≤ NLOCKS)
    (e : Concurrency.Turnstile2.chain l = Concurrency.Turnstile2.chain l') : l = l' := by
  rw [chain_succ h, chain_succ h'] at e; omega

theorem t2_prologue (hp : (t.cpu j).pc = 0) :
    (∀ w, w ≠ "ts" → w ≠ "state" → w ≠ "current" →
      (stepsK Concurrency.Turnstile2.prog j t [0, 0, 0]).g w = t.g w) ∧
    (∀ τ, τ ≠ (t.cpu j).id + 1 →
      (stepsK Concurrency.Turnstile2.prog j t [0, 0, 0]).g "ts" τ = t.g "ts" τ ∧
      (stepsK Concurrency.Turnstile2.prog j t [0, 0, 0]).g "state" τ = t.g "state" τ) ∧
    (∀ i, i ≠ (t.cpu j).id →
      (stepsK Concurrency.Turnstile2.prog j t [0, 0, 0]).g "current" i = t.g "current" i) ∧
    ((stepsK Concurrency.Turnstile2.prog j t [0, 0, 0]).cpu j).pc = 3 ∧
    ((stepsK Concurrency.Turnstile2.prog j t [0, 0, 0]).cpu j).id = (t.cpu j).id ∧
    ∀ z, z ∉ ["_"] → ((stepsK Concurrency.Turnstile2.prog j t [0, 0, 0]).cpu j).l z =
      (t.cpu j).l z := by
  refine ⟨fun w h1 h2 h3 => ?_, fun τ hτ => ⟨?_, ?_⟩, fun i hi => ?_, ?_, ?_, fun z hz => ?_⟩
  · funext i; t2run hp [Store.set_def, h1, h2, h3]
  · t2run hp [Store.set_def, hτ]
  · t2run hp [Store.set_def, hτ]
  · t2run hp [Store.set_def, hi]
  · t2run hp []
  · t2run hp []
  · simp only [List.mem_singleton] at hz; t2run hp [hz]

theorem t2_enterBlock (hp : (t.cpu j).pc = 3) (l : Nat) (h1 : 1 ≤ l) (h2 : l ≤ NLOCKS)
    (hfree : t.g "lk_owner" (Concurrency.Turnstile2.chain l) =
      t.g "lk_next" (Concurrency.Turnstile2.chain l)) :
    let vs := [0, l - 1, 0, 0, 0, 0, 0, 0, 0, 0]
    let t' := stepsK Concurrency.Turnstile2.prog j t vs
    t'.g = t.g.set "lk_next" (Concurrency.Turnstile2.chain l)
      (t.g "lk_next" (Concurrency.Turnstile2.chain l) + 1) ∧
    (t'.cpu j).pc = 16 ∧ (t'.cpu j).id = (t.cpu j).id ∧
    (t'.cpu j).l "l" = l ∧ (t'.cpu j).l "b" = Concurrency.Turnstile2.chain l ∧
    ∀ z, z ∉ ["l", "b", "tk", "sv", "op"] → (t'.cpu j).l z = (t.cpu j).l z := by
  have hv : l - 1 < 3 := by simp only [NLOCKS] at h2; omega
  have hl : l - 1 + 1 = l := by omega
  have hc : l % 4 + 1 = Concurrency.Turnstile2.chain l := rfl
  have hown : t.g.set "lk_next" (Concurrency.Turnstile2.chain l)
      (t.g "lk_next" (Concurrency.Turnstile2.chain l) + 1) "lk_owner"
      (Concurrency.Turnstile2.chain l) = t.g "lk_next" (Concurrency.Turnstile2.chain l) := by
    simp [Store.set_def, hfree]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun z hz => ?_⟩
  · t2run hp [hv, hl, hc, hown, hfree]
  · t2run hp [hv, hl, hc, hown, hfree]
  · t2run hp [hv, hl, hc, hown, hfree]
  · t2run hp [hv, hl, hc, hown, hfree]
  · t2run hp [hv, hl, hc, hown, hfree]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    t2run hp [hv, hl, hc, hown, hfree, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2]

theorem t2_enterWake (hp : (t.cpu j).pc = 3) (l : Nat) (h1 : 1 ≤ l) (h2 : l ≤ NLOCKS)
    (hfree : t.g "lk_owner" (Concurrency.Turnstile2.chain l) =
      t.g "lk_next" (Concurrency.Turnstile2.chain l)) :
    let vs := [0, l - 1, 0, 0, 0, 0, 0, 0, 1, 0, 0]
    let t' := stepsK Concurrency.Turnstile2.prog j t vs
    t'.g = t.g.set "lk_next" (Concurrency.Turnstile2.chain l)
      (t.g "lk_next" (Concurrency.Turnstile2.chain l) + 1) ∧
    (t'.cpu j).pc = 49 ∧ (t'.cpu j).id = (t.cpu j).id ∧
    (t'.cpu j).l "l" = l ∧ (t'.cpu j).l "b" = Concurrency.Turnstile2.chain l ∧
    ∀ z, z ∉ ["l", "b", "tk", "sv", "op"] → (t'.cpu j).l z = (t.cpu j).l z := by
  have hv : l - 1 < 3 := by simp only [NLOCKS] at h2; omega
  have hl : l - 1 + 1 = l := by omega
  have hc : l % 4 + 1 = Concurrency.Turnstile2.chain l := rfl
  have hown : t.g.set "lk_next" (Concurrency.Turnstile2.chain l)
      (t.g "lk_next" (Concurrency.Turnstile2.chain l) + 1) "lk_owner"
      (Concurrency.Turnstile2.chain l) = t.g "lk_next" (Concurrency.Turnstile2.chain l) := by
    simp [Store.set_def, hfree]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun z hz => ?_⟩
  · t2run hp [hv, hl, hc, hown, hfree]
  · t2run hp [hv, hl, hc, hown, hfree]
  · t2run hp [hv, hl, hc, hown, hfree]
  · t2run hp [hv, hl, hc, hown, hfree]
  · t2run hp [hv, hl, hc, hown, hfree]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    t2run hp [hv, hl, hc, hown, hfree, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2]

theorem t2_enterMove (hp : (t.cpu j).pc = 3) (l p o : Nat) (h1 : 1 ≤ l) (h2 : l ≤ NLOCKS)
    (hpp : p < 4) (ho : o < 17) (hon : t.g "on" o = l)
    (hfree : t.g "lk_owner" (Concurrency.Turnstile2.chain l) =
      t.g "lk_next" (Concurrency.Turnstile2.chain l)) :
    let vs := [0, l - 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, p, o, 0, 0]
    let t' := stepsK Concurrency.Turnstile2.prog j t vs
    t'.g = t.g.set "lk_next" (Concurrency.Turnstile2.chain l)
      (t.g "lk_next" (Concurrency.Turnstile2.chain l) + 1) ∧
    (t'.cpu j).pc = 98 ∧ (t'.cpu j).id = (t.cpu j).id ∧
    (t'.cpu j).l "l" = l ∧ (t'.cpu j).l "b" = Concurrency.Turnstile2.chain l ∧
    (t'.cpu j).l "p" = p ∧ (t'.cpu j).l "t" = o ∧
    ∀ z, z ∉ ["l", "b", "tk", "sv", "op", "p", "t", "m"] → (t'.cpu j).l z = (t.cpu j).l z := by
  have hv : l - 1 < 3 := by simp only [NLOCKS] at h2; omega
  have hl : l - 1 + 1 = l := by omega
  have hc : l % 4 + 1 = Concurrency.Turnstile2.chain l := rfl
  have hown : t.g.set "lk_next" (Concurrency.Turnstile2.chain l)
      (t.g "lk_next" (Concurrency.Turnstile2.chain l) + 1) "lk_owner"
      (Concurrency.Turnstile2.chain l) = t.g "lk_next" (Concurrency.Turnstile2.chain l) := by
    simp [Store.set_def, hfree]
  have hon' : t.g.set "lk_next" (Concurrency.Turnstile2.chain l)
      (t.g "lk_next" (Concurrency.Turnstile2.chain l) + 1) "on" o = l := by
    simp [Store.set_def, hon]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun z hz => ?_⟩
  · t2run hp [hv, hl, hc, hown, hfree, hpp, ho, hon, hon']
  · t2run hp [hv, hl, hc, hown, hfree, hpp, ho, hon, hon']
  · t2run hp [hv, hl, hc, hown, hfree, hpp, ho, hon, hon']
  · t2run hp [hv, hl, hc, hown, hfree, hpp, ho, hon, hon']
  · t2run hp [hv, hl, hc, hown, hfree, hpp, ho, hon, hon']
  · t2run hp [hv, hl, hc, hown, hfree, hpp, ho, hon, hon']
  · t2run hp [hv, hl, hc, hown, hfree, hpp, ho, hon, hon']
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    t2run hp [hv, hl, hc, hown, hfree, hpp, ho, hon, hon', hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1,
      hz.2.2.2.2.1, hz.2.2.2.2.2.1, hz.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2]

theorem t2_level (hp : (t.cpu j).pc = 18) (r : Nat) (hr : r < 4) :
    (stepsK Concurrency.Turnstile2.prog j t [0, r]).g = t.g ∧
    ((stepsK Concurrency.Turnstile2.prog j t [0, r]).cpu j).pc = 20 ∧
    ((stepsK Concurrency.Turnstile2.prog j t [0, r]).cpu j).id = (t.cpu j).id ∧
    ((stepsK Concurrency.Turnstile2.prog j t [0, r]).cpu j).l "p" = r ∧
    ∀ z, z ∉ ["p"] → ((stepsK Concurrency.Turnstile2.prog j t [0, r]).cpu j).l z =
      (t.cpu j).l z := by
  refine ⟨?_, ?_, ?_, ?_, fun z hz => ?_⟩
  · t2run hp [hr]
  · t2run hp [hr]
  · t2run hp [hr]
  · t2run hp [hr]
  · simp only [List.mem_singleton] at hz; t2run hp [hr, hz]

theorem t2_awake (hp : (t.cpu j).pc = 46) :
    (stepsK Concurrency.Turnstile2.prog j t [0, 0, 0]).g =
      t.g.set "state" ((t.cpu j).l "self") 1 ∧
    ((stepsK Concurrency.Turnstile2.prog j t [0, 0, 0]).cpu j).pc = 3 ∧
    ((stepsK Concurrency.Turnstile2.prog j t [0, 0, 0]).cpu j).id = (t.cpu j).id ∧
    ∀ z, z ∉ ["_"] → ((stepsK Concurrency.Turnstile2.prog j t [0, 0, 0]).cpu j).l z =
      (t.cpu j).l z := by
  refine ⟨?_, ?_, ?_, fun z hz => ?_⟩
  · t2run hp [Concurrency.Turnstile2.RUNNING]
  · t2run hp []
  · t2run hp []
  · simp only [List.mem_singleton] at hz; t2run hp [hz]

theorem t2_wakeEmptyExit (hp : (t.cpu j).pc = 52) :
    let t' := stepsK Concurrency.Turnstile2.prog j t [0, 0, 0, 0, 0]
    t'.g = t.g.set "lk_owner" ((t.cpu j).l "b") (t.g "lk_owner" ((t.cpu j).l "b") + 1) ∧
    (t'.cpu j).pc = 3 ∧ (t'.cpu j).id = (t.cpu j).id ∧
    ∀ z, z ∉ ["_"] → (t'.cpu j).l z = (t.cpu j).l z := by
  refine ⟨?_, ?_, ?_, fun z hz => ?_⟩
  · t2run hp []
  · t2run hp []
  · t2run hp []
  · simp only [List.mem_singleton] at hz; t2run hp [hz]

theorem t2_wakeExit (hp : (t.cpu j).pc = 92) (hst : t.g "state" ((t.cpu j).l "t") = 0) :
    let t' := stepsK Concurrency.Turnstile2.prog j t [0, 0, 0, 0, 0]
    t'.g = (t.g.set "state" ((t.cpu j).l "t") 3).set "lk_owner" ((t.cpu j).l "b")
      (t.g "lk_owner" ((t.cpu j).l "b") + 1) ∧
    (t'.cpu j).pc = 3 ∧ (t'.cpu j).id = (t.cpu j).id ∧
    ∀ z, z ∉ ["wo", "_"] → (t'.cpu j).l z = (t.cpu j).l z := by
  have hlk : (t.g.set "state" ((t.cpu j).l "t") 3) "lk_owner" ((t.cpu j).l "b") =
      t.g "lk_owner" ((t.cpu j).l "b") := by simp [Store.set_def]
  refine ⟨?_, ?_, ?_, fun z hz => ?_⟩
  · t2run hp [hst, hlk]
  · t2run hp [hst, hlk]
  · t2run hp [hst, hlk]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    t2run hp [hst, hlk, hz.1, hz.2]

theorem t2_moveStayExit (hp : (t.cpu j).pc = 101) :
    let t' := stepsK Concurrency.Turnstile2.prog j t [0, 0, 0, 0, 0]
    t'.g = t.g.set "lk_owner" ((t.cpu j).l "b") (t.g "lk_owner" ((t.cpu j).l "b") + 1) ∧
    (t'.cpu j).pc = 3 ∧ (t'.cpu j).id = (t.cpu j).id ∧
    ∀ z, z ∉ ["_"] → (t'.cpu j).l z = (t.cpu j).l z := by
  refine ⟨?_, ?_, ?_, fun z hz => ?_⟩
  · t2run hp []
  · t2run hp []
  · t2run hp []
  · simp only [List.mem_singleton] at hz; t2run hp [hz]

theorem t2_moveExit (hp : (t.cpu j).pc = 121) :
    let t' := stepsK Concurrency.Turnstile2.prog j t [0, 0, 0, 0, 0]
    t'.g = (t.g.set "tpri" ((t.cpu j).l "t") ((t.cpu j).l "p")).set "lk_owner" ((t.cpu j).l "b")
      (t.g "lk_owner" ((t.cpu j).l "b") + 1) ∧
    (t'.cpu j).pc = 3 ∧ (t'.cpu j).id = (t.cpu j).id ∧
    ∀ z, z ∉ ["_"] → (t'.cpu j).l z = (t.cpu j).l z := by
  have hlk : (t.g.set "tpri" ((t.cpu j).l "t") ((t.cpu j).l "p")) "lk_owner" ((t.cpu j).l "b") =
      t.g "lk_owner" ((t.cpu j).l "b") := by simp [Store.set_def]
  refine ⟨?_, ?_, ?_, fun z hz => ?_⟩
  · t2run hp [hlk]
  · t2run hp [hlk]
  · t2run hp [hlk]
  · simp only [List.mem_singleton] at hz; t2run hp [hlk, hz]

end agent

/-! ## Chain-exclusivity bridge (`t2_chain_free`) -/

/-- Any `turnstile2` agent currently inside `inCrit` on `chain l` corresponds to a
`gatelock2` CPU holding `cls[l] + 1`. -/
theorem inCrit_holds_class {s : Sys n} {s2 : Sys (n + n)} (hI : Inv s) (hR : Rel s s2)
    (hK : Claim s) {i : Fin (n + n)} {l : Nat} (hl2 : l ≤ NLOCKS)
    (hcr : Concurrency.Turnstile2.inCrit (s2.cpu i))
    (hb : (s2.cpu i).l "b" = Concurrency.Turnstile2.chain l) :
    ∃ c : Fin n, Holds (s.cpu c) (s.g "cls" l + 1) ∧
      ((i = aI c ∧ ((54 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 245) ∨
          (461 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 547)) ∧ (s.cpu c).l "l" = l) ∨
       (i = mI c ∧ ((215 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 238) ∨
          (434 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 457)) ∧ (s.cpu c).l "l2" = l)) := by
  rcases agent_cases i with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · have hC := hR.cpu c
    have hpc := (phiA_inCrit_iff (s.cpu c).pc).1 (by rw [← hC.apc]; exact hcr)
    have hlA : lA (s.cpu c).pc = true := by unfold lA rg; simp; omega
    have hbl := hC.ab hlA
    rw [hb] at hbl
    have hcl : (s.cpu c).l "l" ≤ NLOCKS := by
      rcases hpc with hp | hp
      · exact ((hI.cpu c).lRange (by omega)).2
      · have := (hI.cpu c).relL (by omega); have := (hI.cpu c).topB; omega
    have el : (s.cpu c).l "l" = l := chain_inj hcl hl2 hbl.symm
    have hoc : (s.cpu c).l "oc" = s.g "cls" l + 1 := by
      rw [← el]
      exact (hI.cpu c).ocK (by omega)
    refine ⟨c, Or.inl ⟨?_, hoc.symm⟩, Or.inl ⟨rfl, hpc, el⟩⟩
    rcases hpc with hp | hp
    · left; unfold outerP; omega
    · right; unfold relP; omega
  · have hC := hR.cpu c
    have hpc := (phiM_inCrit_iff (s.cpu c).pc).1 (by rw [← hC.mpc]; exact hcr)
    have hbM : bM (s.cpu c).pc = true := by unfold bM rg; simp; omega
    have hbl := hC.mb hbM
    rw [hb] at hbl
    have hcl : (s.cpu c).l "l2" ≤ NLOCKS := (hI.cpu c).l2B (by omega)
    have el : (s.cpu c).l "l2" = l := chain_inj hcl hl2 hbl.symm
    have hch : (s.cpu c).l "ch" = s.g "cls" l + 1 := by
      rw [← el]
      rcases hpc with h | h
      · exact ((hK.cpu c).passK (Or.inr (Or.inl (by omega)))).2.1
      · exact ((hK.cpu c).passK (Or.inr (Or.inr (Or.inr (by omega))))).2.1
    refine ⟨c, Or.inr (Or.inl ⟨?_, hch.symm⟩), Or.inr ⟨rfl, hpc, el⟩⟩
    unfold hopNewP; omega

/-- When `gatelock2` CPU `k` is about to enter `block` (`pc = 49`) or `wakeone`
(`pc = 312`) on `l`, `turnstile2`'s chain `chain l` is free. -/
theorem t2_chain_free_A {s : Sys n} {s2 : Sys (n + n)} (hI : Inv s) (hR : Rel s s2)
    (hK : Claim s) {k : Fin n} (hp : (s.cpu k).pc = 49 ∨ (s.cpu k).pc = 312) :
    ∀ i : Fin (n + n), Concurrency.Turnstile2.inCrit (s2.cpu i) →
      (s2.cpu i).l "b" ≠ Concurrency.Turnstile2.chain ((s.cpu k).l "l") := by
  intro i hcr hb
  have hl12 : 1 ≤ (s.cpu k).l "l" ∧ (s.cpu k).l "l" ≤ NLOCKS := by
    rcases hp with hp | hp
    · exact (hI.cpu k).lRange (by omega)
    · have := (hI.cpu k).relL (by omega); have := (hI.cpu k).topB; omega
  obtain ⟨c, hHc, hcase⟩ := inCrit_holds_class hI hR hK hl12.2 hcr hb
  have hHk : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "l") + 1) := by
    have hoc := (hI.cpu k).ocK (by omega)
    refine Or.inl ⟨?_, hoc.symm⟩
    rcases hp with hp | hp
    · left; unfold outerP; omega
    · right; unfold relP; omega
  have eck := hI.chains.one c k _ hHc hHk
  subst eck
  rcases hcase with ⟨_, hpc, _⟩ | ⟨_, hpc, _⟩ <;> omega

/-- When `gatelock2` CPU `k` is about to enter `changePri` (`pc = 211`) on `l2`,
`turnstile2`'s chain `chain l2` is free (in particular `l2 ≠ l`, since `oc < ch`). -/
theorem t2_chain_free_M {s : Sys n} {s2 : Sys (n + n)} (hI : Inv s) (hR : Rel s s2)
    (hK : Claim s) {k : Fin n} (hp : (s.cpu k).pc = 211 ∨ (s.cpu k).pc = 430) :
    ∀ i : Fin (n + n), Concurrency.Turnstile2.inCrit (s2.cpu i) →
      (s2.cpu i).l "b" ≠ Concurrency.Turnstile2.chain ((s.cpu k).l "l2") := by
  intro i hcr hb
  have hl2 : (s.cpu k).l "l2" ≤ NLOCKS := (hI.cpu k).l2B (by omega)
  obtain ⟨c, hHc, hcase⟩ := inCrit_holds_class hI hR hK hl2 hcr hb
  have hpass : s.g "on" ((s.cpu k).l "o") = (s.cpu k).l "l2" ∧
      (s.cpu k).l "ch" = s.g "cls" ((s.cpu k).l "l2") + 1 ∧
      s.g "gets" ((s.cpu k).l "l2") % 2 = 0 := by
    rcases hp with hp | hp
    · exact (hK.cpu k).passK (Or.inl (by omega))
    · exact (hK.cpu k).passK (Or.inr (Or.inr (Or.inl (by omega))))
  have hHk : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "l2") + 1) :=
    Or.inr (Or.inl ⟨by unfold hopNewP; omega, hpass.2.1.symm⟩)
  have eck := hI.chains.one c k _ hHc hHk
  subst eck
  rcases hcase with ⟨_, _, el⟩ | ⟨_, hpc, _⟩
  · have hoc := (hI.cpu c).ocK (by omega)
    have hch := (hI.cpu c).chAbove (by omega) ((hI.cpu c).chPos (by omega))
    rw [el] at hoc
    rw [hoc, hpass.2.1] at hch
    omega
  · omega

/-! ## Helpers for hand cases (`nextA`, `nextM`, `stepsA`, `stepsM`, `agent_real`) -/

def View (s : Sys n) : Prop :=
  ∃ s2 : Sys (n + n), Reach Concurrency.Turnstile2.prog (init (n + n)) s2 ∧ Rel s s2

theorem agent_real {s : Sys n} {s2 : Sys (n + n)} (hR : Rel s s2) {i : Fin (n + n)}
    (h : 18 ≤ (s2.cpu i).pc ∧ (s2.cpu i).pc ≤ 46) : i.val < n := by
  rcases agent_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact j.isLt
  · have := phiM_range (s.cpu j).pc
    rw [(hR.cpu j).mpc] at h; omega

theorem popped_real {s : Sys n} {s2 : Sys (n + n)} (hR : Rel s s2) {W : Nat → List Nat}
    (hL : Concurrency.Turnstile2.ListsOK s2 W) (i : Fin (n + n))
    (hpop : Concurrency.Turnstile2.popping (s2.cpu i)) :
    Concurrency.Turnstile2.poppedT (s2.cpu i) ≤ n := by
  obtain ⟨c', e, hs⟩ := hL.popSpin i hpop
  have := agent_real hR (i := c') (by unfold Concurrency.Turnstile2.sleeping at hs; omega)
  omega

theorem upd1 {l : String → Nat} {x z : String} {v : Nat} (h : z ∉ [x]) : upd l x v z = l z := by
  simp only [List.mem_singleton] at h
  simp only [upd_apply, h, ↓reduceIte]

theorem Rel.nextA {s : Sys n} {s2 : Sys (n + n)} (h : Rel s s2) (k : Fin n) {g' g2' : Store}
    {c' a' : Cpu} {ctx ctx2 : Nat → Ctxt} (hm : MemRel n g' g2')
    (hc : CpuRel n c' a' (s2.cpu (mI k)))
    (hf : ∀ b, (∀ i : Fin (n + n), Concurrency.Turnstile2.inCrit (upd s2.cpu (aI k) a' i) →
        (upd s2.cpu (aI k) a' i).l "b" ≠ b) → g2' "lk_owner" b = g2' "lk_next" b)
    (hb : ∀ i : Fin (n + n), Concurrency.Turnstile2.inCrit (upd s2.cpu (aI k) a' i) →
        g2' "lk_owner" ((upd s2.cpu (aI k) a' i).l "b") + 1 =
          g2' "lk_next" ((upd s2.cpu (aI k) a' i).l "b")) :
    Rel { g := g', cpu := upd s.cpu k c', ctx := ctx }
      { g := g2', cpu := upd s2.cpu (aI k) a', ctx := ctx2 } := by
  obtain ⟨u1, u2, u3⟩ := upd_aI (s2 := s2) k a'
  exact h.mk' k hm (by rw [u1, u2]; exact hc) u3 hf hb

theorem Rel.stepsA {s : Sys n} {s2 : Sys (n + n)} (h : Rel s s2) (k : Fin n) (vs : List Nat)
    {g' : Store} {c' : Cpu} {ctx : Nat → Ctxt}
    (hm : MemRel n g' (stepsK Concurrency.Turnstile2.prog (aI k) s2 vs).g)
    (hc : CpuRel n c' ((stepsK Concurrency.Turnstile2.prog (aI k) s2 vs).cpu (aI k))
      (s2.cpu (mI k)))
    (hf : ∀ b, (∀ i : Fin (n + n),
        Concurrency.Turnstile2.inCrit ((stepsK Concurrency.Turnstile2.prog (aI k) s2 vs).cpu i) →
        ((stepsK Concurrency.Turnstile2.prog (aI k) s2 vs).cpu i).l "b" ≠ b) →
      (stepsK Concurrency.Turnstile2.prog (aI k) s2 vs).g "lk_owner" b =
      (stepsK Concurrency.Turnstile2.prog (aI k) s2 vs).g "lk_next" b)
    (hb : ∀ i : Fin (n + n),
        Concurrency.Turnstile2.inCrit ((stepsK Concurrency.Turnstile2.prog (aI k) s2 vs).cpu i) →
      (stepsK Concurrency.Turnstile2.prog (aI k) s2 vs).g "lk_owner"
          (((stepsK Concurrency.Turnstile2.prog (aI k) s2 vs).cpu i).l "b") + 1 =
      (stepsK Concurrency.Turnstile2.prog (aI k) s2 vs).g "lk_next"
          (((stepsK Concurrency.Turnstile2.prog (aI k) s2 vs).cpu i).l "b")) :
    Rel { g := g', cpu := upd s.cpu k c', ctx := ctx }
      (stepsK Concurrency.Turnstile2.prog (aI k) s2 vs) :=
  h.mk' k (cpu2' := (stepsK Concurrency.Turnstile2.prog (aI k) s2 vs).cpu)
    (ctx2 := (stepsK Concurrency.Turnstile2.prog (aI k) s2 vs).ctx) hm
    (by rw [stepsK_cpu_other _ _ _ (Ne.symm (aI_ne_mI k k)) _ _]; exact hc)
    (fun j hj => ⟨stepsK_cpu_other _ _ _ (fun e => hj (aI_inj e)) _ _,
      stepsK_cpu_other _ _ _ (Ne.symm (aI_ne_mI k j)) _ _⟩)
    hf hb

theorem Rel.stepsM {s : Sys n} {s2 : Sys (n + n)} (h : Rel s s2) (k : Fin n) (vs : List Nat)
    {g' : Store} {c' : Cpu} {ctx : Nat → Ctxt}
    (hm : MemRel n g' (stepsK Concurrency.Turnstile2.prog (mI k) s2 vs).g)
    (hc : CpuRel n c' (s2.cpu (aI k))
      ((stepsK Concurrency.Turnstile2.prog (mI k) s2 vs).cpu (mI k)))
    (hf : ∀ b, (∀ i : Fin (n + n),
        Concurrency.Turnstile2.inCrit ((stepsK Concurrency.Turnstile2.prog (mI k) s2 vs).cpu i) →
        ((stepsK Concurrency.Turnstile2.prog (mI k) s2 vs).cpu i).l "b" ≠ b) →
      (stepsK Concurrency.Turnstile2.prog (mI k) s2 vs).g "lk_owner" b =
      (stepsK Concurrency.Turnstile2.prog (mI k) s2 vs).g "lk_next" b)
    (hb : ∀ i : Fin (n + n),
        Concurrency.Turnstile2.inCrit ((stepsK Concurrency.Turnstile2.prog (mI k) s2 vs).cpu i) →
      (stepsK Concurrency.Turnstile2.prog (mI k) s2 vs).g "lk_owner"
          (((stepsK Concurrency.Turnstile2.prog (mI k) s2 vs).cpu i).l "b") + 1 =
      (stepsK Concurrency.Turnstile2.prog (mI k) s2 vs).g "lk_next"
          (((stepsK Concurrency.Turnstile2.prog (mI k) s2 vs).cpu i).l "b")) :
    Rel { g := g', cpu := upd s.cpu k c', ctx := ctx }
      (stepsK Concurrency.Turnstile2.prog (mI k) s2 vs) :=
  h.mk' k (cpu2' := (stepsK Concurrency.Turnstile2.prog (mI k) s2 vs).cpu)
    (ctx2 := (stepsK Concurrency.Turnstile2.prog (mI k) s2 vs).ctx) hm
    (by rw [stepsK_cpu_other _ _ _ (aI_ne_mI k k) _ _]; exact hc)
    (fun j hj => ⟨stepsK_cpu_other _ _ _ (aI_ne_mI j k) _ _,
      stepsK_cpu_other _ _ _ (fun e => hj (mI_inj e)) _ _⟩)
    hf hb

theorem set_lk_next_eq (g : Store) (b v : Nat) :
    (g.set "lk_next" b v) "lk_owner" = g "lk_owner" ∧
    (g.set "lk_next" b v) "lk_next" = upd (g "lk_next") b v := by
  constructor
  · funext x; simp [Store.set_def]
  · funext x; simp [Store.set_def, upd_apply]

theorem set_lk_owner_eq (g : Store) (b v : Nat) :
    (g.set "lk_owner" b v) "lk_owner" = upd (g "lk_owner") b v ∧
    (g.set "lk_owner" b v) "lk_next" = g "lk_next" := by
  constructor
  · funext x; simp [Store.set_def, upd_apply]
  · funext x; simp [Store.set_def]

/-! ## The 35 hand cases for `Rel` -/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

variable {s : Sys n} {s2 : Sys (n + n)}

set_option hygiene false in
macro "a_one " hp:ident hp2:ident : tactic => `(tactic| (
  refine ⟨step Concurrency.Turnstile2.prog s2 (aI k) 0, hr.next _ _, ?_⟩
  step_simp $hp prog_eq
  step_simp $hp2 Concurrency.Turnstile2.prog_eq))

/-- `Rel.nextA` specialized to steps where neither `inCrit` nor `"b"` nor `lk_*` changes. -/
theorem Rel.nextA_same {s : Sys n} {s2 : Sys (n + n)} (h : Rel s s2) (k : Fin n) {g' g2' : Store}
    {c' a' : Cpu} {ctx ctx2 : Nat → Ctxt} (hm : MemRel n g' g2')
    (hc : CpuRel n c' a' (s2.cpu (mI k)))
    (ho : g2' "lk_owner" = s2.g "lk_owner") (hn : g2' "lk_next" = s2.g "lk_next")
    (hcr : Concurrency.Turnstile2.inCrit a' ↔ Concurrency.Turnstile2.inCrit (s2.cpu (aI k)))
    (hb : Concurrency.Turnstile2.inCrit a' → a'.l "b" = (s2.cpu (aI k)).l "b") :
    Rel { g := g', cpu := upd s.cpu k c', ctx := ctx }
      { g := g2', cpu := upd s2.cpu (aI k) a', ctx := ctx2 } := by
  have hlk := lk_same (cpu2' := upd s2.cpu (aI k) a') h.lkFree h.lkBusy ho hn fun i => by
    by_cases e : i = aI k
    · subst e; rw [upd_same]; exact ⟨hcr, hb⟩
    · rw [upd_ne _ _ _ _ e]; exact ⟨Iff.rfl, fun _ => rfl⟩
  exact h.nextA k hm hc hlk.1 hlk.2

theorem v_0 (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 0) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 0 := by rw [hC.apc, hp]; rfl
  a_one hp hp2
  refine hR.nextA_same k ?_ ?_ (by funext x; simp [Store.set_def])
    (by funext x; simp [Store.set_def])
    (by simp [Concurrency.Turnstile2.inCrit, hp2]) (fun h => by simp [Concurrency.Turnstile2.inCrit] at h)
  · rw [hC.aid]; exact hR.mem.setCur _ _
  · exact hC.stepA (p := 0) (q := 1) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
      (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
      (Or.inl (by decide)) (Or.inl (by decide))

theorem v_1 (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 1) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 1 := by rw [hC.apc, hp]; rfl
  a_one hp hp2
  refine hR.nextA_same k ?_ ?_ (by funext x; simp [Store.set_def])
    (by funext x; simp [Store.set_def])
    (by simp [Concurrency.Turnstile2.inCrit, hp2]) (fun h => by simp [Concurrency.Turnstile2.inCrit] at h)
  · rw [hC.aid]; exact hR.mem.setSt _ _ _ (by decide)
  · exact hC.stepA (p := 1) (q := 2) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
      (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
      (Or.inl (by decide)) (Or.inl (by decide))

theorem v_2 (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 2) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 2 := by rw [hC.apc, hp]; rfl
  a_one hp hp2
  refine hR.nextA_same k ?_ ?_ (by funext x; simp [Store.set_def])
    (by funext x; simp [Store.set_def])
    (by simp [Concurrency.Turnstile2.inCrit, hp2]) (fun h => by simp [Concurrency.Turnstile2.inCrit] at h)
  · rw [hC.aid]; exact hR.mem.set (Or.inr rfl) _ _
  · exact hC.stepA (p := 2) (q := 3) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
      (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
      (Or.inl (by decide)) (Or.inl (by decide))

theorem v_3 (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 3) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 0 := by rw [hC.mpc, hp]; rfl
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := t2_prologue hp2
  refine ⟨_, hr.stepsK (mI k) [0, 0, 0], ?_⟩
  step_simp hp prog_eq
  have hlk := lk_same (s2 := s2) (g2' := (stepsK Concurrency.Turnstile2.prog (mI k) s2 [0, 0, 0]).g)
    (cpu2' := (stepsK Concurrency.Turnstile2.prog (mI k) s2 [0, 0, 0]).cpu) hR.lkFree hR.lkBusy
    (e1 "lk_owner" (by decide) (by decide) (by decide))
    (e1 "lk_next" (by decide) (by decide) (by decide)) fun i => by
    by_cases ei : i = mI k
    · subst ei; exact ⟨by simp only [Concurrency.Turnstile2.inCrit, hp2, e4]; omega,
        fun h => by simp only [Concurrency.Turnstile2.inCrit, e4] at h; omega⟩
    · rw [stepsK_cpu_other _ _ _ ei]; exact ⟨Iff.rfl, fun _ => rfl⟩
  refine hR.stepsM k _ ?_ ?_ hlk.1 hlk.2
  · refine hR.mem.right (fun w a b c _ => e1 w a b c) (fun τ hτ => (e2 τ ?_).1)
      (fun τ hτ => (e2 τ ?_).2) (fun i hi => e3 i ?_)
    · rw [hC.mid]; omega
    · rw [hC.mid]; omega
    · rw [hC.mid]; omega
  · exact hC.stepM (p := 3) (q := 4) (d := some "p") (zs := ["_"]) (nw := []) hp rfl
      (upd_frame _ _ _) e6 rfl e5 (by rw [e4]; rfl) (by decide) (fun _ hx => nomatch hx)
      (fun hh => by simp [bM, rg] at hh)

theorem v_49 (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 49) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  by_cases ho : ((s.cpu k).l "gt" == 0 || (s.cpu k).l "gt" == (s.cpu k).l "self") = true
  · refine ⟨s2, hr, ?_⟩
    step_simp hp prog_eq
    simp only [ho, ↓reduceIte]
    refine hR.mk' k (cpu2' := s2.cpu) (ctx2 := s2.ctx) hR.mem ?_ (fun _ _ => ⟨rfl, rfl⟩)
      hR.lkFree hR.lkBusy
    exact hC.stepA (p := 49) (q := 50) (d := none) (zs := []) (nw := []) hp rfl
      (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl (by rw [hC.apc, hp]; rfl) (by decide)
      (fun _ hx => nomatch hx) (Or.inl (by decide)) (Or.inl (by decide))
  · have hp2 : (s2.cpu (aI k)).pc = 3 := by rw [hC.apc, hp]; rfl
    have hlr := (hI.cpu k).lRange (by omega)
    have hfr := t2_chain_free_A hI hR hK (Or.inl hp)
    have hfeq := hR.lkFree _ hfr
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := t2_enterBlock hp2 ((s.cpu k).l "l") hlr.1 hlr.2 hfeq
    generalize ([0, (s.cpu k).l "l" - 1, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat) = vs at e1 e2 e3 e4 e5 e6
    refine ⟨_, hr.stepsK (aI k) vs, ?_⟩
    step_simp hp prog_eq
    simp only [ho, ↓reduceIte]
    have hlk := lk_enter (s2 := s2) (g2' := (stepsK Concurrency.Turnstile2.prog (aI k) s2 vs).g)
      (cpu2' := (stepsK Concurrency.Turnstile2.prog (aI k) s2 vs).cpu)
      (aI k) (Concurrency.Turnstile2.chain ((s.cpu k).l "l"))
      hR.lkFree hR.lkBusy (by simp [Concurrency.Turnstile2.inCrit, hp2]) hfr
      (by rw [e1]; exact (set_lk_next_eq _ _ _).1)
      (by rw [e1]; exact (set_lk_next_eq _ _ _).2)
      (by simp [Concurrency.Turnstile2.inCrit, e2]) e5
      (fun i hi => stepsK_cpu_other _ _ _ hi _ _)
    refine hR.stepsA k vs (by rw [e1]; exact hR.mem.rightO (by simp [relW]) _ _) ?_ hlk.1 hlk.2
    refine hC.stepA (p := 49) (q := 54) (d := none) (zs := ["l", "b", "tk", "sv", "op"])
      (nw := ["l"]) hp rfl (fun _ _ => rfl) e6 rfl e3 (by rw [e2]; rfl) (by decide)
      (fun x hx => ?_) (Or.inr (fun _ => e5)) (Or.inl (by decide))
    simp only [List.mem_singleton] at hx; subst hx; simpa [ρa] using e4

theorem v_55 (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 55) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 16 := by rw [hC.apc, hp]; rfl
  a_one hp hp2
  refine hR.nextA_same k hR.mem ?_ rfl rfl
    (by simp [Concurrency.Turnstile2.inCrit, hp2]) (fun _ => by simp [upd_apply])
  refine hC.stepA (p := 55) (q := 56) (d := some "self") (zs := ["self"]) (nw := ["self"]) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun x hx => ?_)
    (Or.inl (by decide)) (Or.inl (by decide))
  simp only [List.mem_singleton] at hx; subst hx
  simp only [ρa, upd_same, hC.aid]
  exact hR.mem.cur _ (by rw [hI.ids k]; exact k.isLt)

theorem v_80 (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 80) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 18 := by rw [hC.apc, hp]; rfl
  have hrb := (hI.cpu k).rB (Or.inr hp)
  obtain ⟨e1, e2, e3, e4, e5⟩ := t2_level hp2 ((s.cpu k).l "r") hrb
  generalize ([0, (s.cpu k).l "r"] : List Nat) = vs at e1 e2 e3 e4 e5
  refine ⟨_, hr.stepsK (aI k) vs, ?_⟩
  step_simp hp prog_eq
  have hlk := lk_same (s2 := s2) (g2' := (stepsK Concurrency.Turnstile2.prog (aI k) s2 vs).g)
    (cpu2' := (stepsK Concurrency.Turnstile2.prog (aI k) s2 vs).cpu)
    hR.lkFree hR.lkBusy (by rw [e1]) (by rw [e1]) fun i => by
    by_cases ei : i = aI k
    · subst ei; exact ⟨by simp [Concurrency.Turnstile2.inCrit, hp2, e2],
        fun _ => e5 "b" (by simp)⟩
    · rw [stepsK_cpu_other _ _ _ ei]; exact ⟨Iff.rfl, fun _ => rfl⟩
  refine hR.stepsA k vs (by rw [e1]; exact hR.mem) ?_ hlk.1 hlk.2
  refine hC.stepA (p := 80) (q := 81) (d := some "p") (zs := ["p"]) (nw := ["p"]) hp rfl
    (upd_frame _ _ _) e5 rfl e3 (by rw [e2]; rfl) (by decide) (fun x hx => ?_)
    (Or.inl (by decide)) (Or.inl (by decide))
  simp only [List.mem_singleton] at hx; subst hx; simpa [ρa] using e4

theorem v_83 (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 83) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 22 := by rw [hC.apc, hp]; rfl
  have hs : (s2.cpu (aI k)).l "self" = (s.cpu k).l "self" := by
    simpa [ρa] using hC.la "self" (by rw [hp]; decide)
  have hsid := (hI.cpu k).selfId (by omega)
  a_one hp hp2
  refine hR.nextA_same k hR.mem ?_ rfl rfl
    (by simp [Concurrency.Turnstile2.inCrit, hp2]) (fun _ => by simp [upd_apply])
  refine hC.stepA (p := 83) (q := 84) (d := some "tq") (zs := ["ts"]) (nw := ["tq"]) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun x hx => ?_)
    (Or.inl (by decide)) (Or.inl (by decide))
  simp only [List.mem_singleton] at hx; subst hx
  simp only [ρa, ↓reduceIte, upd_same, hs]
  exact hR.mem.ts _ (by rw [hsid, hI.ids k]; omega)

theorem v_211 (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 211) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 3 := by rw [hC.mpc, hp]; rfl
  have hl1 : 1 ≤ (s.cpu k).l "l2" := by have := (hI.cpu k).l2Pos (by omega); omega
  have hl2 : (s.cpu k).l "l2" ≤ NLOCKS := (hI.cpu k).l2B (by omega)
  have hpp : (s.cpu k).l "p" < 4 := (hI.cpu k).pB (by omega)
  have ho : (s.cpu k).l "o" < 17 := by
    have := ((hK.cpu k).oRange (by omega)).2
    have := hT.small
    simp only [Concurrency.Turnstile2.NTHREADS] at this; omega
  have hon : s2.g "on" ((s.cpu k).l "o") = (s.cpu k).l "l2" := by
    rw [hR.mem.lw "on" (by decide)]; exact ((hK.cpu k).passK (Or.inl (by omega))).1
  have hfr := t2_chain_free_M hI hR hK (Or.inl hp)
  have hfeq := hR.lkFree _ hfr
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ :=
    t2_enterMove hp2 ((s.cpu k).l "l2") ((s.cpu k).l "p") ((s.cpu k).l "o") hl1 hl2 hpp ho hon hfeq
  generalize ([0, (s.cpu k).l "l2" - 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, (s.cpu k).l "p", (s.cpu k).l "o", 0, 0] : List Nat) =
    vs at e1 e2 e3 e4 e5 e6 e7 e8
  refine ⟨_, hr.stepsK (mI k) vs, ?_⟩
  step_simp hp prog_eq
  have hlk := lk_enter (s2 := s2) (g2' := (stepsK Concurrency.Turnstile2.prog (mI k) s2 vs).g)
    (cpu2' := (stepsK Concurrency.Turnstile2.prog (mI k) s2 vs).cpu)
    (mI k) (Concurrency.Turnstile2.chain ((s.cpu k).l "l2"))
    hR.lkFree hR.lkBusy (by simp [Concurrency.Turnstile2.inCrit, hp2]) hfr
    (by rw [e1]; exact (set_lk_next_eq _ _ _).1)
    (by rw [e1]; exact (set_lk_next_eq _ _ _).2)
    (by simp [Concurrency.Turnstile2.inCrit, e2]) e5
    (fun i hi => stepsK_cpu_other _ _ _ hi _ _)
  refine hR.stepsM k vs (by rw [e1]; exact hR.mem.rightO (by simp [relW]) _ _) ?_ hlk.1 hlk.2
  refine hC.stepM (p := 211) (q := 215) (d := none)
    (zs := ["l", "b", "tk", "sv", "op", "p", "t", "m"]) (nw := ["l2", "p", "o"]) hp rfl
    (fun _ _ => rfl) e8 rfl e3 (by rw [e2]; rfl) (by decide) (fun x hx => ?_) (fun _ => e5)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> simp [ρm, e4, e6, e7]

theorem v_218 (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 218) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 101 := by rw [hC.mpc, hp]; rfl
  obtain ⟨e1, e2, e3, e4⟩ := t2_moveStayExit hp2
  generalize ([0, 0, 0, 0, 0] : List Nat) = vs at e1 e2 e3 e4
  refine ⟨_, hr.stepsK (mI k) vs, ?_⟩
  step_simp hp prog_eq
  have hlk := lk_exit (s2 := s2) (g2' := (stepsK Concurrency.Turnstile2.prog (mI k) s2 vs).g)
    (cpu2' := (stepsK Concurrency.Turnstile2.prog (mI k) s2 vs).cpu)
    hT (mI k) ((s2.cpu (mI k)).l "b") hR.lkFree hR.lkBusy
    (by simp [Concurrency.Turnstile2.inCrit, hp2]) rfl
    (by rw [e1]; exact (set_lk_owner_eq _ _ _).1)
    (by rw [e1]; exact (set_lk_owner_eq _ _ _).2)
    (by simp [Concurrency.Turnstile2.inCrit, e2])
    (fun i hi => stepsK_cpu_other _ _ _ hi _ _)
  refine hR.stepsM k vs (by rw [e1]; exact hR.mem.rightO (by simp [relW]) _ _) ?_ hlk.1 hlk.2
  exact hC.stepM (p := 218) (q := 239) (d := none) (zs := ["_"]) (nw := []) hp rfl
    (fun _ _ => rfl) e4 rfl e3 (by rw [e2]; rfl) (by decide) (fun _ hx => nomatch hx)
    (fun hh => by simp [bM, rg] at hh)

theorem v_238 (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 238) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 121 := by rw [hC.mpc, hp]; rfl
  have ho : (s2.cpu (mI k)).l "t" = (s.cpu k).l "o" := by
    simpa [ρm] using hC.lm "o" (by rw [hp]; decide)
  have hpr : (s2.cpu (mI k)).l "p" = (s.cpu k).l "p" := by
    simpa [ρm] using hC.lm "p" (by rw [hp]; decide)
  obtain ⟨e1, e2, e3, e4⟩ := t2_moveExit hp2
  generalize ([0, 0, 0, 0, 0] : List Nat) = vs at e1 e2 e3 e4
  refine ⟨_, hr.stepsK (mI k) vs, ?_⟩
  step_simp hp prog_eq
  have hlk := lk_exit (s2 := s2) (g2' := (stepsK Concurrency.Turnstile2.prog (mI k) s2 vs).g)
    (cpu2' := (stepsK Concurrency.Turnstile2.prog (mI k) s2 vs).cpu)
    hT (mI k) ((s2.cpu (mI k)).l "b") hR.lkFree hR.lkBusy
    (by simp [Concurrency.Turnstile2.inCrit, hp2]) rfl
    (by rw [e1]; funext x; simp [Store.set_def, upd_apply])
    (by rw [e1]; funext x; simp [Store.set_def])
    (by simp [Concurrency.Turnstile2.inCrit, e2])
    (fun i hi => stepsK_cpu_other _ _ _ hi _ _)
  refine hR.stepsM k vs ?_ ?_ hlk.1 hlk.2
  · rw [e1, ho, hpr]
    exact (hR.mem.set (w := "tpri") (Or.inl (by decide)) _ _).rightO (by simp [relW]) _ _
  · exact hC.stepM (p := 238) (q := 239) (d := none) (zs := ["_"]) (nw := []) hp rfl
      (fun _ _ => rfl) e4 rfl e3 (by rw [e2]; rfl) (by decide) (fun _ hx => nomatch hx)
      (fun hh => by simp [bM, rg] at hh)

theorem v_430 (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 430) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 3 := by rw [hC.mpc, hp]; rfl
  have hl1 : 1 ≤ (s.cpu k).l "l2" := by have := (hI.cpu k).l2Pos (by omega); omega
  have hl2 : (s.cpu k).l "l2" ≤ NLOCKS := (hI.cpu k).l2B (by omega)
  have hpp : (s.cpu k).l "p" < 4 := (hS k).pW (by omega) (Or.inr (Or.inl (by omega)))
  have ho : (s.cpu k).l "o" < 17 := by
    have := ((hK.cpu k).oRange (by omega)).2
    have := hT.small
    simp only [Concurrency.Turnstile2.NTHREADS] at this; omega
  have hon : s2.g "on" ((s.cpu k).l "o") = (s.cpu k).l "l2" := by
    rw [hR.mem.lw "on" (by decide)]; exact ((hK.cpu k).passK (Or.inr (Or.inr (Or.inl (by omega))))).1
  have hfr := t2_chain_free_M hI hR hK (Or.inr hp)
  have hfeq := hR.lkFree _ hfr
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ :=
    t2_enterMove hp2 ((s.cpu k).l "l2") ((s.cpu k).l "p") ((s.cpu k).l "o") hl1 hl2 hpp ho hon hfeq
  generalize ([0, (s.cpu k).l "l2" - 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, (s.cpu k).l "p", (s.cpu k).l "o", 0, 0] : List Nat) =
    vs at e1 e2 e3 e4 e5 e6 e7 e8
  refine ⟨_, hr.stepsK (mI k) vs, ?_⟩
  step_simp hp prog_eq
  have hlk := lk_enter (s2 := s2) (g2' := (stepsK Concurrency.Turnstile2.prog (mI k) s2 vs).g)
    (cpu2' := (stepsK Concurrency.Turnstile2.prog (mI k) s2 vs).cpu)
    (mI k) (Concurrency.Turnstile2.chain ((s.cpu k).l "l2"))
    hR.lkFree hR.lkBusy (by simp [Concurrency.Turnstile2.inCrit, hp2]) hfr
    (by rw [e1]; exact (set_lk_next_eq _ _ _).1)
    (by rw [e1]; exact (set_lk_next_eq _ _ _).2)
    (by simp [Concurrency.Turnstile2.inCrit, e2]) e5
    (fun i hi => stepsK_cpu_other _ _ _ hi _ _)
  refine hR.stepsM k vs (by rw [e1]; exact hR.mem.rightO (by simp [relW]) _ _) ?_ hlk.1 hlk.2
  refine hC.stepM (p := 430) (q := 434) (d := none)
    (zs := ["l", "b", "tk", "sv", "op", "p", "t", "m"]) (nw := ["l2", "p", "o"]) hp rfl
    (fun _ _ => rfl) e8 rfl e3 (by rw [e2]; rfl) (by decide) (fun x hx => ?_) (fun _ => e5)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> simp [ρm, e4, e6, e7]

theorem v_437 (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 437) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 101 := by rw [hC.mpc, hp]; rfl
  obtain ⟨e1, e2, e3, e4⟩ := t2_moveStayExit hp2
  generalize ([0, 0, 0, 0, 0] : List Nat) = vs at e1 e2 e3 e4
  refine ⟨_, hr.stepsK (mI k) vs, ?_⟩
  step_simp hp prog_eq
  have hlk := lk_exit (s2 := s2) (g2' := (stepsK Concurrency.Turnstile2.prog (mI k) s2 vs).g)
    (cpu2' := (stepsK Concurrency.Turnstile2.prog (mI k) s2 vs).cpu)
    hT (mI k) ((s2.cpu (mI k)).l "b") hR.lkFree hR.lkBusy
    (by simp [Concurrency.Turnstile2.inCrit, hp2]) rfl
    (by rw [e1]; exact (set_lk_owner_eq _ _ _).1)
    (by rw [e1]; exact (set_lk_owner_eq _ _ _).2)
    (by simp [Concurrency.Turnstile2.inCrit, e2])
    (fun i hi => stepsK_cpu_other _ _ _ hi _ _)
  refine hR.stepsM k vs (by rw [e1]; exact hR.mem.rightO (by simp [relW]) _ _) ?_ hlk.1 hlk.2
  exact hC.stepM (p := 437) (q := 458) (d := none) (zs := ["_"]) (nw := []) hp rfl
    (fun _ _ => rfl) e4 rfl e3 (by rw [e2]; rfl) (by decide) (fun _ hx => nomatch hx)
    (fun hh => by simp [bM, rg] at hh)

theorem v_457 (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 457) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 121 := by rw [hC.mpc, hp]; rfl
  have ho : (s2.cpu (mI k)).l "t" = (s.cpu k).l "o" := by
    simpa [ρm] using hC.lm "o" (by rw [hp]; decide)
  have hpr : (s2.cpu (mI k)).l "p" = (s.cpu k).l "p" := by
    simpa [ρm] using hC.lm "p" (by rw [hp]; decide)
  obtain ⟨e1, e2, e3, e4⟩ := t2_moveExit hp2
  generalize ([0, 0, 0, 0, 0] : List Nat) = vs at e1 e2 e3 e4
  refine ⟨_, hr.stepsK (mI k) vs, ?_⟩
  step_simp hp prog_eq
  have hlk := lk_exit (s2 := s2) (g2' := (stepsK Concurrency.Turnstile2.prog (mI k) s2 vs).g)
    (cpu2' := (stepsK Concurrency.Turnstile2.prog (mI k) s2 vs).cpu)
    hT (mI k) ((s2.cpu (mI k)).l "b") hR.lkFree hR.lkBusy
    (by simp [Concurrency.Turnstile2.inCrit, hp2]) rfl
    (by rw [e1]; funext x; simp [Store.set_def, upd_apply])
    (by rw [e1]; funext x; simp [Store.set_def])
    (by simp [Concurrency.Turnstile2.inCrit, e2])
    (fun i hi => stepsK_cpu_other _ _ _ hi _ _)
  refine hR.stepsM k vs ?_ ?_ hlk.1 hlk.2
  · rw [e1, ho, hpr]
    exact (hR.mem.set (w := "tpri") (Or.inl (by decide)) _ _).rightO (by simp [relW]) _ _
  · exact hC.stepM (p := 457) (q := 458) (d := none) (zs := ["_"]) (nw := []) hp rfl
      (fun _ _ => rfl) e4 rfl e3 (by rw [e2]; rfl) (by decide) (fun _ hx => nomatch hx)
      (fun hh => by simp [bM, rg] at hh)

theorem v_243 (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 243) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 38 := by rw [hC.apc, hp]; rfl
  a_one hp hp2
  refine hR.nextA_same k ((hR.mem.left (set_other (by simp [relW]) _ _)).rightO (by simp [relW]) _ _)
    ?_ (by funext x; simp [Store.set_def]) (by funext x; simp [Store.set_def])
    (by simp [Concurrency.Turnstile2.inCrit, hp2]) (fun _ => rfl)
  exact hC.stepA (p := 243) (q := 244) (d := none) (zs := []) (nw := []) hp rfl
    (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
    (Or.inl (by decide)) (Or.inl (by decide))

theorem v_244 (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 244) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 39 := by rw [hC.apc, hp]; rfl
  have hs : (s2.cpu (aI k)).l "self" = (s.cpu k).l "self" := by
    simpa [ρa] using hC.la "self" (by rw [hp]; decide)
  a_one hp hp2
  refine hR.nextA_same k ?_ ?_ (by funext x; simp [Store.set_def])
    (by funext x; simp [Store.set_def])
    (by simp [Concurrency.Turnstile2.inCrit, hp2]) (fun _ => by simp [upd_apply])
  · rw [hs]; exact hR.mem.setSt _ _ _ mask_zero.symm
  · exact hC.stepA (p := 244) (q := 245) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
      (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
      (Or.inl (by decide)) (Or.inl (by decide))

theorem v_245 (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 245) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 40 := by rw [hC.apc, hp]; rfl
  a_one hp hp2
  refine hR.nextA k ((hR.mem.left (set_other (by simp [relW]) _ _)).rightO (by simp [relW]) _ _)
    ?_ ?_ ?_
  · exact hC.stepA (p := 245) (q := 246) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
      (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
      (Or.inl (by decide)) (Or.inl (by decide))
  · exact (lk_exit hT (aI k) ((s2.cpu (aI k)).l "b") hR.lkFree hR.lkBusy
      (by simp [Concurrency.Turnstile2.inCrit, hp2]) rfl
      (set_lk_owner_eq _ _ _).1 (set_lk_owner_eq _ _ _).2
      (by simp [Concurrency.Turnstile2.inCrit])
      (fun i hi => upd_ne _ _ _ _ hi)).1
  · exact (lk_exit hT (aI k) ((s2.cpu (aI k)).l "b") hR.lkFree hR.lkBusy
      (by simp [Concurrency.Turnstile2.inCrit, hp2]) rfl
      (set_lk_owner_eq _ _ _).1 (set_lk_owner_eq _ _ _).2
      (by simp [Concurrency.Turnstile2.inCrit])
      (fun i hi => upd_ne _ _ _ _ hi)).2

theorem v_246 (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 246) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 41 := by rw [hC.apc, hp]; rfl
  have hs : (s2.cpu (aI k)).l "self" = (s.cpu k).l "self" := by
    simpa [ρa] using hC.la "self" (by rw [hp]; decide)
  have hsid := (hI.cpu k).selfId (by omega)
  a_one hp hp2
  refine hR.nextA_same k hR.mem ?_ rfl rfl
    (by simp [Concurrency.Turnstile2.inCrit, hp2]) (fun h => by simp [Concurrency.Turnstile2.inCrit] at h)
  refine hC.stepA (p := 246) (q := 247) (d := some "st2") (zs := ["st2"]) (nw := []) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
    (Or.inl (by decide)) (Or.inr fun _ => ?_)
  simp only [upd_same, hs]
  exact hR.mem.st _ (by rw [hsid, hI.ids k]; omega)

theorem v_247 (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 247) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 42 := by rw [hC.apc, hp]; rfl
  have hst := hC.st2 (by omega)
  a_one hp hp2
  have hb : ((s2.cpu (aI k)).l "st2" == 0) = ((s.cpu k).l "st2" == 0) := by
    rw [hst]; cases h0 : ((s.cpu k).l "st2" == 0) <;>
      simp_all [beq_iff_eq, mask_eq_zero]
  rw [hb]
  by_cases h0 : (s.cpu k).l "st2" = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    refine hR.nextA_same k hR.mem ?_ rfl rfl
      (by simp [Concurrency.Turnstile2.inCrit, hp2]) (fun h => by simp [Concurrency.Turnstile2.inCrit] at h)
    exact hC.stepA (p := 247) (q := 248) (d := none) (zs := []) (nw := []) hp rfl
      (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
      (Or.inl (by decide)) (Or.inl (by decide))
  · simp only [h0, beq_iff_eq, ↓reduceIte]
    refine hR.nextA_same k hR.mem ?_ rfl rfl
      (by simp [Concurrency.Turnstile2.inCrit, hp2]) (fun h => by simp [Concurrency.Turnstile2.inCrit] at h)
    exact hC.stepA (p := 247) (q := 251) (d := none) (zs := []) (nw := []) hp rfl
      (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
      (Or.inl (by decide)) (Or.inl (by decide))

theorem v_249 (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 249) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 44 := by rw [hC.apc, hp]; rfl
  have hs : (s2.cpu (aI k)).l "self" = (s.cpu k).l "self" := by
    simpa [ρa] using hC.la "self" (by rw [hp]; decide)
  have hsid := (hI.cpu k).selfId (by omega)
  a_one hp hp2
  refine hR.nextA_same k hR.mem ?_ rfl rfl
    (by simp [Concurrency.Turnstile2.inCrit, hp2]) (fun h => by simp [Concurrency.Turnstile2.inCrit] at h)
  refine hC.stepA (p := 249) (q := 250) (d := some "st2") (zs := ["st2"]) (nw := []) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
    (Or.inl (by decide)) (Or.inr fun _ => ?_)
  simp only [upd_same, hs]
  exact hR.mem.st _ (by rw [hsid, hI.ids k]; omega)

theorem v_251 (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 251) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 46 := by rw [hC.apc, hp]; rfl
  have hs : (s2.cpu (aI k)).l "self" = (s.cpu k).l "self" := by
    simpa [ρa] using hC.la "self" (by rw [hp]; decide)
  obtain ⟨e1, e2, e3, e4⟩ := t2_awake hp2
  generalize ([0, 0, 0] : List Nat) = vs at e1 e2 e3 e4
  refine ⟨_, hr.stepsK (aI k) vs, ?_⟩
  step_simp hp prog_eq
  have hlk := lk_same (s2 := s2) (g2' := (stepsK Concurrency.Turnstile2.prog (aI k) s2 vs).g)
    (cpu2' := (stepsK Concurrency.Turnstile2.prog (aI k) s2 vs).cpu)
    hR.lkFree hR.lkBusy
    (by rw [e1]; funext x; simp [Store.set_def])
    (by rw [e1]; funext x; simp [Store.set_def]) fun i => by
    by_cases ei : i = aI k
    · subst ei; exact ⟨by simp only [Concurrency.Turnstile2.inCrit, hp2, e2]; omega,
        fun h => by simp only [Concurrency.Turnstile2.inCrit, e2] at h; omega⟩
    · rw [stepsK_cpu_other _ _ _ ei]; exact ⟨Iff.rfl, fun _ => rfl⟩
  refine hR.stepsA k vs ?_ ?_ hlk.1 hlk.2
  · rw [e1, hs]; exact hR.mem.setSt _ _ _ (by decide)
  · exact hC.stepA (p := 251) (q := 252) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
      (upd_frame _ _ _) e4 rfl e3 (by rw [e2]; rfl) (by decide) (fun _ hx => nomatch hx)
      (Or.inl (by decide)) (Or.inl (by decide))


theorem v_312 (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 312) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 3 := by rw [hC.apc, hp]; rfl
  have hl1 : 1 ≤ (s.cpu k).l "l" := by have := (hI.cpu k).relL (by omega); omega
  have hl2 : (s.cpu k).l "l" ≤ NLOCKS := by
    have := (hI.cpu k).relL (by omega); have := (hI.cpu k).topB; omega
  by_cases hg : (s.cpu k).l "hg" = 0
  · refine ⟨s2, hr, ?_⟩
    step_simp hp prog_eq
    simp only [hg, ↓reduceIte]
    exact hR.mk' k (cpu2' := s2.cpu) (ctx2 := s2.ctx) hR.mem
      ⟨hC.aid, hC.mid, by rw [hC.apc, hp]; rfl, by rw [hC.mpc, hp]; rfl,
        fun x hx => by simp [tracked, trA, lA, rg] at hx,
        fun x hx => by simp [tracked, trM, bM, rg] at hx,
        fun h => by simp [lA, rg] at h, fun h => by simp [bM, rg] at h,
        fun h => by simp at h⟩
      (fun _ _ => ⟨rfl, rfl⟩) hR.lkFree hR.lkBusy
  · have hfr := t2_chain_free_A hI hR hK (Or.inr hp)
    have hfeq := hR.lkFree _ hfr
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := t2_enterWake hp2 ((s.cpu k).l "l") hl1 hl2 hfeq
    generalize ([0, (s.cpu k).l "l" - 1, 0, 0, 0, 0, 0, 0, 1, 0, 0] : List Nat) = vs at e1 e2 e3 e4 e5 e6
    refine ⟨_, hr.stepsK (aI k) vs, ?_⟩
    step_simp hp prog_eq
    rw [ite_eq_right (by simpa using hg)]
    have hlk := lk_enter (s2 := s2) (g2' := (stepsK Concurrency.Turnstile2.prog (aI k) s2 vs).g)
      (cpu2' := (stepsK Concurrency.Turnstile2.prog (aI k) s2 vs).cpu)
      (aI k) (Concurrency.Turnstile2.chain ((s.cpu k).l "l"))
      hR.lkFree hR.lkBusy (by simp [Concurrency.Turnstile2.inCrit, hp2]) hfr
      (by rw [e1]; exact (set_lk_next_eq _ _ _).1)
      (by rw [e1]; exact (set_lk_next_eq _ _ _).2)
      (by simp [Concurrency.Turnstile2.inCrit, e2]) e5
      (fun i hi => stepsK_cpu_other _ _ _ hi _ _)
    refine hR.stepsA k vs (by rw [e1]; exact hR.mem.rightO (by simp [relW]) _ _) ?_ hlk.1 hlk.2
    refine hC.stepA (p := 312) (q := 461) (d := none) (zs := ["l", "b", "tk", "sv", "op"])
      (nw := ["l"]) hp rfl (fun _ _ => rfl) e6 rfl e3 (by rw [e2]; rfl) (by decide)
      (fun x hx => ?_) (Or.inr (fun _ => e5)) (Or.inl (by decide))
    simp only [List.mem_singleton] at hx; subst hx; simpa [ρa] using e4

theorem v_467 (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 467) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 52 := by rw [hC.apc, hp]; rfl
  obtain ⟨e1, e2, e3, e4⟩ := t2_wakeEmptyExit hp2
  generalize ([0, 0, 0, 0, 0] : List Nat) = vs at e1 e2 e3 e4
  refine ⟨_, hr.stepsK (aI k) vs, ?_⟩
  step_simp hp prog_eq
  have hlk := lk_exit (s2 := s2) (g2' := (stepsK Concurrency.Turnstile2.prog (aI k) s2 vs).g)
    (cpu2' := (stepsK Concurrency.Turnstile2.prog (aI k) s2 vs).cpu)
    hT (aI k) ((s2.cpu (aI k)).l "b") hR.lkFree hR.lkBusy
    (by simp [Concurrency.Turnstile2.inCrit, hp2]) rfl
    (by rw [e1]; exact (set_lk_owner_eq _ _ _).1)
    (by rw [e1]; exact (set_lk_owner_eq _ _ _).2)
    (by simp [Concurrency.Turnstile2.inCrit, e2])
    (fun i hi => stepsK_cpu_other _ _ _ hi _ _)
  refine hR.stepsA k vs (by rw [e1]; exact hR.mem.rightO (by simp [relW]) _ _) ?_ hlk.1 hlk.2
  exact hC.stepA (p := 467) (q := 548) (d := none) (zs := ["_"]) (nw := []) hp rfl
    (fun _ _ => rfl) e4 rfl e3 (by rw [e2]; rfl) (by decide) (fun _ hx => nomatch hx)
    (Or.inl (by decide)) (Or.inl (by decide))

theorem v_484 (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 484) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 70 := by rw [hC.apc, hp]; rfl
  have ht : (s2.cpu (aI k)).l "t" = (s.cpu k).l "t" := by
    simpa [ρa] using hC.la "t" (by rw [hp]; decide)
  a_one hp hp2
  refine hR.nextA_same k ?_ ?_ (by funext x; simp [Store.set_def])
    (by funext x; simp [Store.set_def])
    (by simp [Concurrency.Turnstile2.inCrit, hp2]) (fun _ => by simp [upd_apply])
  · rw [ht]; exact hR.mem.set (w := "on") (Or.inl (by decide)) _ _
  · exact hC.stepA (p := 484) (q := 485) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
      (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
      (Or.inl (by decide)) (Or.inl (by decide))

theorem v_492 (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 492) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 78 := by rw [hC.apc, hp]; rfl
  have ht : (s2.cpu (aI k)).l "t" = (s.cpu k).l "t" := by
    simpa [ρa] using hC.la "t" (by rw [hp]; decide)
  obtain ⟨W, hL, -⟩ := hT.lists
  have hle : (s.cpu k).l "t" ≤ n := by
    have := popped_real hR hL (aI k) (by unfold Concurrency.Turnstile2.popping; omega)
    simpa [Concurrency.Turnstile2.poppedT, hp2, ht] using this
  a_one hp hp2
  refine hR.nextA_same k hR.mem ?_ rfl rfl
    (by simp [Concurrency.Turnstile2.inCrit, hp2]) (fun _ => by simp [upd_apply])
  refine hC.stepA (p := 492) (q := 493) (d := some "m") (zs := ["m"]) (nw := ["m"]) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun x hx => ?_)
    (Or.inl (by decide)) (Or.inl (by decide))
  simp only [List.mem_singleton] at hx; subst hx
  simp only [ρa, upd_same, ht]
  exact hR.mem.ts _ hle

theorem v_500 (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 500) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 86 := by rw [hC.apc, hp]; rfl
  have ht : (s2.cpu (aI k)).l "t" = (s.cpu k).l "t" := by
    simpa [ρa] using hC.la "t" (by rw [hp]; decide)
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hle : (s.cpu k).l "t" ≤ n := by
    obtain ⟨_, j, hj, hmem⟩ := (hC2 (aI k)).partner (by omega)
    have hlts := ((hC2 (aI k)).tsActive (by omega)).1
    have hlts0 := ((hC2 (aI k)).tsActive (by omega)).2
    rw [← hlts] at hmem
    obtain ⟨c', ec', _, hsp, _⟩ := hL.mem _ _ (by rw [hlts]; exact hlts0) ⟨j, hj, hmem⟩
    have hc' : c'.val < n := agent_real hR (i := c') (by
      rcases hsp with hsp | hsp
      · unfold Concurrency.Turnstile2.appended at hsp; omega
      · unfold Concurrency.Turnstile2.sleeping at hsp; omega)
    omega
  a_one hp hp2
  refine hR.nextA_same k hR.mem ?_ rfl rfl
    (by simp [Concurrency.Turnstile2.inCrit, hp2]) (fun _ => by simp [upd_apply])
  refine hC.stepA (p := 500) (q := 501) (d := some "m") (zs := ["m"]) (nw := ["m"]) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun x hx => ?_)
    (Or.inl (by decide)) (Or.inl (by decide))
  simp only [List.mem_singleton] at hx; subst hx
  simp only [ρa, upd_same, ht]
  exact hR.mem.ts _ hle

theorem v_547 (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 547) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 92 := by rw [hC.apc, hp]; rfl
  have ht : (s2.cpu (aI k)).l "t" = (s.cpu k).l "t" := by
    simpa [ρa] using hC.la "t" (by rw [hp]; decide)
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hpop : Concurrency.Turnstile2.popping (s2.cpu (aI k)) := by
    unfold Concurrency.Turnstile2.popping; omega
  have hle : (s.cpu k).l "t" ≤ n := by
    have := popped_real hR hL (aI k) hpop
    simpa [Concurrency.Turnstile2.poppedT, hp2, ht] using this
  have hst2 : s2.g "state" ((s2.cpu (aI k)).l "t") = 0 := by
    have := (hC2 (aI k)).blockedT hpop
    simpa [Concurrency.Turnstile2.poppedT, hp2, Concurrency.Turnstile2.BLOCKED] using this
  have hst1 : s.g "state" ((s.cpu k).l "t") = 0 := by
    rw [ht] at hst2
    rw [hR.mem.st _ hle] at hst2
    exact mask_eq_zero.1 hst2
  obtain ⟨e1, e2, e3, e4⟩ := t2_wakeExit hp2 hst2
  generalize ([0, 0, 0, 0, 0] : List Nat) = vs at e1 e2 e3 e4
  refine ⟨_, hr.stepsK (aI k) vs, ?_⟩
  step_simp hp prog_eq
  simp only [hst1, ↓reduceIte]
  have hlk := lk_exit (s2 := s2) (g2' := (stepsK Concurrency.Turnstile2.prog (aI k) s2 vs).g)
    (cpu2' := (stepsK Concurrency.Turnstile2.prog (aI k) s2 vs).cpu)
    hT (aI k) ((s2.cpu (aI k)).l "b") hR.lkFree hR.lkBusy
    (by simp [Concurrency.Turnstile2.inCrit, hp2]) rfl
    (by rw [e1]; funext x; simp [Store.set_def, upd_apply])
    (by rw [e1]; funext x; simp [Store.set_def])
    (by simp [Concurrency.Turnstile2.inCrit, e2])
    (fun i hi => stepsK_cpu_other _ _ _ hi _ _)
  refine hR.stepsA k vs ?_ ?_ hlk.1 hlk.2
  · rw [e1, ht]
    exact (hR.mem.setSt _ 3 3 (by decide)).rightO (by simp [relW]) _ _
  · exact hC.stepA (p := 547) (q := 548) (d := some "wo") (zs := ["wo", "_"]) (nw := []) hp rfl
      (upd_frame _ _ _) e4 rfl e3 (by rw [e2]; rfl) (by decide) (fun _ hx => nomatch hx)
      (Or.inl (by decide)) (Or.inl (by decide))

theorem v_567 (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 567) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 3 := by rw [hC.apc, hp]; rfl
  have hsid := (hI.cpu k).selfOff (Or.inl hp)
  obtain ⟨W, -, hC2⟩ := hT.lists
  have hrun : s2.g "state" ((s.cpu k).l "self") = 1 := by
    have := (hC2 (aI k)).running (Or.inl (by omega))
    simpa [hC.aid, hsid, Concurrency.Turnstile2.RUNNING] using this
  refine ⟨s2, hr, ?_⟩
  step_simp hp prog_eq
  refine hR.mk' k (cpu2' := s2.cpu) (ctx2 := s2.ctx)
    (hR.mem.setStL _ _ fun _ => by rw [hrun]; decide) ?_ (fun _ _ => ⟨rfl, rfl⟩)
    hR.lkFree hR.lkBusy
  exact hC.stepA (p := 567) (q := 568) (d := some "_") (zs := []) (nw := []) hp rfl
    (upd_frame _ _ _) (fun _ _ => rfl) rfl rfl (by rw [hC.apc, hp]; rfl) (by decide)
    (fun _ hx => nomatch hx) (Or.inl (by decide)) (Or.inl (by decide))

theorem v_568 (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 568) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 3 := by rw [hC.apc, hp]; rfl
  have hsid := (hI.cpu k).selfOff (Or.inr (Or.inl hp))
  obtain ⟨W, -, hC2⟩ := hT.lists
  have hrun : s2.g "state" ((s.cpu k).l "self") = 1 := by
    have := (hC2 (aI k)).running (Or.inl (by omega))
    simpa [hC.aid, hsid, Concurrency.Turnstile2.RUNNING] using this
  refine ⟨s2, hr, ?_⟩
  step_simp hp prog_eq
  refine hR.mk' k (cpu2' := s2.cpu) (ctx2 := s2.ctx)
    (hR.mem.setStL _ _ fun _ => by rw [hrun]; decide) ?_ (fun _ _ => ⟨rfl, rfl⟩)
    hR.lkFree hR.lkBusy
  exact hC.stepA (p := 568) (q := 569) (d := some "_") (zs := []) (nw := []) hp rfl
    (upd_frame _ _ _) (fun _ _ => rfl) rfl rfl (by rw [hC.apc, hp]; rfl) (by decide)
    (fun _ hx => nomatch hx) (Or.inl (by decide)) (Or.inl (by decide))

theorem hand_view (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat)
    (hh : hPcs.contains (s.cpu k).pc = true) : View (step prog s k v) := by
  simp only [hPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq] at hh
  rcases hh with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · exact v_0 hI hT hr hR hK k v hp
  · exact v_1 hI hT hr hR hK k v hp
  · exact v_2 hI hT hr hR hK k v hp
  · exact v_3 hI hT hr hR hK k v hp
  · exact v_49 hI hT hr hR hK k v hp
  · exact v_55 hI hT hr hR hK k v hp
  · exact v_80 hI hT hr hR hK k v hp
  · exact v_83 hI hT hr hR hK k v hp
  · exact v_211 hI hT hr hR hK k v hp
  · exact v_218 hI hT hr hR hK k v hp
  · exact v_238 hI hT hr hR hK k v hp
  · exact v_243 hI hT hr hR hK k v hp
  · exact v_244 hI hT hr hR hK k v hp
  · exact v_245 hI hT hr hR hK k v hp
  · exact v_246 hI hT hr hR hK k v hp
  · exact v_247 hI hT hr hR hK k v hp
  · exact v_249 hI hT hr hR hK k v hp
  · exact v_251 hI hT hr hR hK k v hp
  · exact v_312 hI hT hr hR hK k v hp
  · exact v_430 hI hT hr hR hK hS k v hp
  · exact v_437 hI hT hr hR hK k v hp
  · exact v_457 hI hT hr hR hK k v hp
  · exact v_467 hI hT hr hR hK k v hp
  · exact v_484 hI hT hr hR hK k v hp
  · exact v_492 hI hT hr hR hK k v hp
  · exact v_500 hI hT hr hR hK k v hp
  · exact v_547 hI hT hr hR hK k v hp
  · exact v_567 hI hT hr hR hK k v hp
  · exact v_568 hI hT hr hR hK k v hp

theorem view_step (hn : n ≤ MAX_CPUS) (hI : Inv s)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : Claim s) (hS : Scan s) (k : Fin n) (v : Nat) : View (step prog s k v) := by
  by_cases hlt : (s.cpu k).pc < 598
  · cases hh : hPcs.contains (s.cpu k).pc with
    | true =>
      exact hand_view hI (Concurrency.Turnstile2.inv_reach (agents_le hn) hr) hr hR hK hS k v hh
    | false =>
      cases ha : aPcs.contains (s.cpu k).pc with
      | true =>
        obtain ⟨ins, hi, hk⟩ := allPcs_get tblA hlt (by simp only [ha]; rfl)
        rw [← progL.2] at hi
        have hpl : ins.plain = true := by
          simp only [aTab, aOK, opsOK, Bool.and_eq_true] at hk
          cases ins <;> first | rfl | (simp at hk)
        exact ⟨_, hr.next (aI k) 0, hR.matchA hi hpl hk⟩
      | false =>
        cases hm : mPcs.contains (s.cpu k).pc with
        | true =>
          obtain ⟨ins, hi, hk⟩ := allPcs_get tblM hlt (by simp only [hm]; rfl)
          rw [← progL.2] at hi
          have hpl : ins.plain = true := by
            simp only [mTab, mOK, opsOK, Bool.and_eq_true] at hk
            cases ins <;> first | rfl | (simp at hk)
          exact ⟨_, hr.next (mI k) 0, hR.matchM hi hpl hk⟩
        | false =>
          obtain ⟨ins, hi, hk⟩ := allPcs_get tblS hlt (by simp only [ha, hm, hh]; decide)
          rw [← progL.2] at hi
          exact ⟨s2, hr, hR.stut hi hk⟩
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]
    exact ⟨s2, hr, hR⟩

/-! ## Joining-line (`Claim`) step proof -/

/-- A live lock with a thread enrolled on it has `gets[y] ≥ puts[y] + 2` and `gets[y] % 2 = 0`. -/
theorem enrolled_live {s : Sys n} (hI : Inv s) (hK : Claim s) {y : Nat} {j : Fin n}
    (hon : s.g "on" (j.val + 1) = y) (hy : y ≠ 0) :
    s.g "gets" y % 2 = 0 ∧ s.g "puts" y + 2 ≤ s.g "gets" y := by
  have h1 : s.g "on" ((s.cpu j).id + 1) ≠ 0 := by rw [hI.ids j, hon]; exact hy
  obtain ⟨hp1, hp2, hl⟩ := (hK.cpu j).asleep h1
  rw [hI.ids j, hon] at hl
  have huse : inUse (s.cpu j) := by unfold inUse; omega
  have hpos : 0 < cpuSum s.cpu (fun c => (useL c).count y) := by
    have hge := cpuSum_ge s.cpu (fun c => (useL c).count y) j
    have hcnt : (useL (s.cpu j)).count y = 1 := by simp [useL, huse, hl]
    omega
  have hev : s.g "gets" y % 2 = 0 := by
    by_cases h0 : s.g "gets" y % 2 = 0
    · exact h0
    · have h1' : s.g "gets" y % 2 = 1 := by omega
      have := (hI.life.dead y h1').1
      omega
  have hcnt := hI.life.cnt y hev
  exact ⟨hev, by omega⟩

/-- At pc `484`, the thread `t` being un-enrolled is enrolled on `l` (`K: pop`). -/
theorem pop_on_l (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) {k : Fin n}
    (hp : (s.cpu k).pc = 484) : s.g "on" ((s.cpu k).l "t") = (s.cpu k).l "l" := by
  obtain ⟨W, -, hC2⟩ := hT.lists
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 70 := by rw [hC.apc, hp]; rfl
  have ht : (s2.cpu (aI k)).l "t" = (s.cpu k).l "t" := by
    simpa [ρa] using hC.la "t" (by rw [hp]; decide)
  have hl : (s2.cpu (aI k)).l "l" = (s.cpu k).l "l" := by
    simpa [ρa] using hC.la "l" (by rw [hp]; decide)
  have hon := (hC2 (aI k)).onPop (Or.inr (by omega))
  rw [hR.mem.lw "on" (by decide), ht, hl] at hon
  exact hon

set_option maxRecDepth 100000 in
/-- Tables checking which instructions leave `owner`, `inh`, `on`, `cls`, `gets` untouched. -/
theorem ownWTbl : allPcs progL.1 598 (fun p => p == 254 || p == 271)
    (fun _ ins => ins.keepsW "owner") = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem inhWTbl : allPcs progL.1 598
    (fun p => p == 65 || p == 136 || p == 152 || p == 165 || p == 303 || p == 355 ||
      p == 371 || p == 384 || p == 529 || p == 591)
    (fun _ ins => ins.keepsW "inh") = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem onWTbl : allPcs progL.1 598 (fun p => p == 56 || p == 484)
    (fun _ ins => ins.keepsW "on") = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem clsWTbl : allPcs progL.1 598 (fun p => p == 590 || p == 594)
    (fun _ ins => ins.keepsW "cls") = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem getsWTbl : allPcs progL.1 598 (fun p => p == 10 || p == 587 || p == 595)
    (fun _ ins => ins.keepsW "gets") = true := by decide +kernel

theorem step_keeps_w {w : String} {P : Nat → Bool}
    (htbl : allPcs progL.1 598 P (fun _ ins => ins.keepsW w) = true)
    (k : Fin n) (v : Nat) (hP : P (s.cpu k).pc = false) (i : Nat) :
    (step prog s k v).g w i = s.g w i := by
  by_cases hlt : (s.cpu k).pc < 598
  · obtain ⟨ins, hi, hk⟩ := allPcs_get htbl hlt hP
    rw [← progL.2] at hi
    exact step_keepsW (fun ins' hi' => by rw [hi] at hi'; cases hi'; exact hk) i
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]

theorem ownB_step (hI : Inv s) (hK : Claim s) (k : Fin n) (v : Nat) :
    ∀ y, (step prog s k v).g "owner" y ≤ n := by
  intro y
  cases hx : ((s.cpu k).pc == 254 || (s.cpu k).pc == 271) with
  | false => rw [step_keeps_w ownWTbl k v hx]; exact hK.ownB y
  | true =>
    have hx' : (s.cpu k).pc = 254 ∨ (s.cpu k).pc = 271 := by
      simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hx
    rcases hx' with hp | hp
    · have hsid := (hI.cpu k).selfId (by omega); have hid := hI.ids k
      step_simp hp prog_eq
      by_cases hcas : s.g "owner" ((s.cpu k).l "l") = 0
      · simp only [hcas, ↓reduceIte, Store.set_def]
        by_cases ey : y = (s.cpu k).l "l"
        · simp [ey]; omega
        · simp [ey]; exact hK.ownB y
      · simp only [hcas, ↓reduceIte]; exact hK.ownB y
    · step_simp hp prog_eq; simp only [Store.set_def]; split
      · omega
      · exact hK.ownB y

set_option maxRecDepth 100000 in
theorem gateWTbl : allPcs progL.1 598
    (fun p => p == 22 || p == 48 || p == 275 || p == 307 || p == 465 || p == 543 || p == 545)
    (fun _ ins => ins.keepsW "gate") = true := by decide +kernel

/-- The gate word names a thread or none: it is written with the
taker's own name, with none, or, at the hand-off, with the thread
the release has just popped. -/
theorem gateB_step (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2)
    (hK : Claim s) (k : Fin n) (v : Nat) :
    ∀ y, (step prog s k v).g "gate" y ≤ n := by
  intro y
  cases hx : ((s.cpu k).pc == 22 || (s.cpu k).pc == 48 || (s.cpu k).pc == 275 ||
      (s.cpu k).pc == 307 || (s.cpu k).pc == 465 || (s.cpu k).pc == 543 ||
      (s.cpu k).pc == 545) with
  | false => rw [step_keeps_w gateWTbl k v hx]; exact hK.gateB y
  | true =>
    have hx' : (s.cpu k).pc = 307 ∨ (s.cpu k).pc = 22 ∨ (s.cpu k).pc = 48 ∨
        (s.cpu k).pc = 275 ∨ (s.cpu k).pc = 465 ∨ (s.cpu k).pc = 543 ∨ (s.cpu k).pc = 545 := by
      have : (s.cpu k).pc = 22 ∨ (s.cpu k).pc = 48 ∨ (s.cpu k).pc = 275 ∨
          (s.cpu k).pc = 307 ∨ (s.cpu k).pc = 465 ∨ (s.cpu k).pc = 543 ∨
          (s.cpu k).pc = 545 := by
        simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hx
      omega
    rcases hx' with hp | hp | hp | hp | hp | hp | hp
    · have hsid := (hI.cpu k).selfOff (by omega); have hid := hI.ids k
      step_simp hp prog_eq
      by_cases hcas : s.g "gate" ((s.cpu k).l "l") = 0
      · simp only [hcas, ↓reduceIte, Store.set_def]
        by_cases ey : y = (s.cpu k).l "l"
        · simp [ey]; omega
        · simp [ey]; exact hK.gateB y
      · simp only [hcas, ↓reduceIte]; exact hK.gateB y
    · have hsid := (hI.cpu k).selfId (by omega); have hid := hI.ids k
      step_simp hp prog_eq
      by_cases hcas : s.g "gate" ((s.cpu k).l "l") = 0
      · simp only [hcas, ↓reduceIte, Store.set_def]
        by_cases ey : y = (s.cpu k).l "l"
        · simp [ey]; omega
        · simp [ey]; exact hK.gateB y
      · simp only [hcas, ↓reduceIte]; exact hK.gateB y
    · have hsid := (hI.cpu k).selfId (by omega); have hid := hI.ids k
      step_simp hp prog_eq
      by_cases hcas : s.g "gate" ((s.cpu k).l "l") = 0
      · simp only [hcas, ↓reduceIte, Store.set_def]
        by_cases ey : y = (s.cpu k).l "l"
        · simp [ey]; omega
        · simp [ey]; exact hK.gateB y
      · simp only [hcas, ↓reduceIte]; exact hK.gateB y
    · step_simp hp prog_eq; simp only [Store.set_def]; split
      · omega
      · exact hK.gateB y
    · step_simp hp prog_eq; simp only [Store.set_def]; split
      · omega
      · exact hK.gateB y
    · obtain ⟨W, hL, -⟩ := hT.lists
      have hC := hR.cpu k
      have hp2 : (s2.cpu (aI k)).pc = 92 := by rw [hC.apc, hp]; rfl
      have ht : (s2.cpu (aI k)).l "t" = (s.cpu k).l "t" := by
        simpa [ρa] using hC.la "t" (by rw [hp]; decide)
      have hle : (s.cpu k).l "t" ≤ n := by
        have := popped_real hR hL (aI k) (by unfold Concurrency.Turnstile2.popping; omega)
        simpa [Concurrency.Turnstile2.poppedT, hp2, ht] using this
      step_simp hp prog_eq; simp only [Store.set_def]; split
      · omega
      · exact hK.gateB y
    · step_simp hp prog_eq; simp only [Store.set_def]; split
      · omega
      · exact hK.gateB y

theorem inhB_step (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hK : Claim s)
    (k : Fin n) (v : Nat) :
    ∀ y, (step prog s k v).g "inh" y ≤ n := by
  intro y
  cases hx : ((s.cpu k).pc == 65 || (s.cpu k).pc == 136 || (s.cpu k).pc == 152 ||
      (s.cpu k).pc == 165 || (s.cpu k).pc == 303 || (s.cpu k).pc == 355 ||
      (s.cpu k).pc == 371 || (s.cpu k).pc == 384 || (s.cpu k).pc == 529 ||
      (s.cpu k).pc == 591) with
  | false => rw [step_keeps_w inhWTbl k v hx]; exact hK.inhB y
  | true =>
    have hx' : (s.cpu k).pc = 355 ∨ (s.cpu k).pc = 371 ∨ (s.cpu k).pc = 384 ∨
        (s.cpu k).pc = 65 ∨ (s.cpu k).pc = 136 ∨ (s.cpu k).pc = 152 ∨
        (s.cpu k).pc = 165 ∨ (s.cpu k).pc = 303 ∨ (s.cpu k).pc = 529 ∨
        (s.cpu k).pc = 591 := by
      have : (s.cpu k).pc = 65 ∨ (s.cpu k).pc = 136 ∨ (s.cpu k).pc = 152 ∨
          (s.cpu k).pc = 165 ∨ (s.cpu k).pc = 303 ∨ (s.cpu k).pc = 355 ∨
          (s.cpu k).pc = 371 ∨ (s.cpu k).pc = 384 ∨ (s.cpu k).pc = 529 ∨
          (s.cpu k).pc = 591 := by
        simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hx
      omega
    rcases hx' with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · have ht := (hK.cpu k).tWalk (Or.inr (Or.inr (Or.inl (by omega))))
      have ho := ((hK.cpu k).oRange (by omega)).2
      step_simp hp prog_eq; simp only [Store.set_def]; split
      · omega
      · exact hK.inhB y
    · step_simp hp prog_eq; simp only [Store.set_def]; split
      · omega
      · exact hK.inhB y
    · have ht := (hK.cpu k).tWalk (Or.inr (Or.inr (Or.inr (by omega))))
      have ho := ((hK.cpu k).oRange (by omega)).2
      step_simp hp prog_eq; simp only [Store.set_def]; split
      · omega
      · exact hK.inhB y
    · step_simp hp prog_eq; simp only [Store.set_def]; split
      · omega
      · exact hK.inhB y
    · have ht := (hK.cpu k).tWalk (Or.inl (by omega))
      have ho := ((hK.cpu k).oRange (by omega)).2
      step_simp hp prog_eq; simp only [Store.set_def]; split
      · omega
      · exact hK.inhB y
    · step_simp hp prog_eq; simp only [Store.set_def]; split
      · omega
      · exact hK.inhB y
    · have ht := (hK.cpu k).tWalk (Or.inr (Or.inl (by omega)))
      have ho := ((hK.cpu k).oRange (by omega)).2
      step_simp hp prog_eq; simp only [Store.set_def]; split
      · omega
      · exact hK.inhB y
    · step_simp hp prog_eq; simp only [Store.set_def]; split
      · omega
      · exact hK.inhB y
    · obtain ⟨W, hL, -⟩ := hT.lists
      have hC := hR.cpu k
      have hp2 : (s2.cpu (aI k)).pc = 92 := by rw [hC.apc, hp]; rfl
      have ht : (s2.cpu (aI k)).l "t" = (s.cpu k).l "t" := by
        simpa [ρa] using hC.la "t" (by rw [hp]; decide)
      have hle : (s.cpu k).l "t" ≤ n := by
        have := popped_real hR hL (aI k) (by unfold Concurrency.Turnstile2.popping; omega)
        simpa [Concurrency.Turnstile2.poppedT, hp2, ht] using this
      step_simp hp prog_eq; simp only [Store.set_def]; split
      · omega
      · exact hK.inhB y
    · step_simp hp prog_eq; simp only [Store.set_def]; split
      · omega
      · exact hK.inhB y

/-- Any instruction outside `587, 590, 594, 595` keeps `cls[y]` and keeps `gets[y] % 2 = 0`.
And at `587, 590, 594, 595`, a lock `y` with a thread enrolled on it (`on[j+1] = y ≠ 0`)
cannot be `rl` (since `gets[y] ≥ puts[y] + 2` and `gets[y] % 2 = 0`). -/
theorem enrolled_keeps_cls_gets (hI : Inv s) (hK : Claim s) (k : Fin n) (v : Nat)
    {y : Nat} {j : Fin n} (hon : s.g "on" (j.val + 1) = y) (hy : y ≠ 0) :
    (step prog s k v).g "cls" y = s.g "cls" y ∧ (step prog s k v).g "gets" y % 2 = 0 := by
  obtain ⟨hev, hge⟩ := enrolled_live hI hK hon hy
  constructor
  · cases hx : ((s.cpu k).pc == 590 || (s.cpu k).pc == 594) with
    | false => exact step_keeps_w clsWTbl k v hx y
    | true =>
      have hx' : (s.cpu k).pc = 590 ∨ (s.cpu k).pc = 594 := by
        simpa [Bool.or_eq_true, beq_iff_eq] using hx
      rcases hx' with hp | hp <;> {
        have hret := (hI.cpu k).retB (by omega)
        have hne : y ≠ (s.cpu k).l "rl" := fun e => by rw [e] at hev; omega
        step_simp hp prog_eq; simp [Store.set_def, hne] }
  · cases hx : ((s.cpu k).pc == 10 || (s.cpu k).pc == 587 || (s.cpu k).pc == 595) with
    | false => rw [step_keeps_w getsWTbl k v hx y]; exact hev
    | true =>
      have hx' : (s.cpu k).pc = 10 ∨ (s.cpu k).pc = 587 ∨ (s.cpu k).pc = 595 := by
        simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hx
      rcases hx' with hp | hp | hp
      · step_simp hp prog_eq; simp only [Store.set_def]; split
        · rename_i e; rw [← e.2]; omega
        · exact hev
      · have hrp := (hI.cpu k).rpPuts (Or.inl hp)
        step_simp hp prog_eq
        by_cases hcas : s.g "gets" ((s.cpu k).l "rl") = (s.cpu k).l "rp"
        · have hne : y ≠ (s.cpu k).l "rl" := fun e => by rw [← e] at hcas hrp; omega
          simp [hcas, Store.set_def, hne, hev]
        · simp [hcas, hev]
      · have hret := (hI.cpu k).retB (by omega)
        have hne : y ≠ (s.cpu k).l "rl" := fun e => by rw [e] at hev; omega
        step_simp hp prog_eq; simp [Store.set_def, hne, hev]

/-- No step of `k` clears `on[j+1] = y` when another CPU `c ≠ k` holds `cls[y] + 1` (chain exclusion). -/
theorem held_keeps_on (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2)
    (hK : Claim s) (k c : Fin n) (v : Nat) (hck : c ≠ k) {y : Nat} {j : Fin n}
    (hon : s.g "on" (j.val + 1) = y) (hy : y ≠ 0) (hh : Holds (s.cpu c) (s.g "cls" y + 1)) :
    (step prog s k v).g "on" (j.val + 1) = y := by
  cases hx : ((s.cpu k).pc == 56 || (s.cpu k).pc == 484) with
  | false => rw [step_keeps_w onWTbl k v hx]; exact hon
  | true =>
    have hx' : (s.cpu k).pc = 56 ∨ (s.cpu k).pc = 484 := by
      simpa [Bool.or_eq_true, beq_iff_eq] using hx
    rcases hx' with hp | hp
    · have hsid := (hI.cpu k).selfId (by omega); have hid := hI.ids k
      have hne : j.val + 1 ≠ (s.cpu k).l "self" := fun e => by
        have ej : j = k := Fin.ext (by omega)
        subst ej
        have h1 : s.g "on" ((s.cpu j).id + 1) ≠ 0 := by rw [hid, hon]; exact hy
        have := ((hK.cpu j).asleep h1).1; omega
      step_simp hp prog_eq; simp [Store.set_def, hne, hon]
    · have hpop := pop_on_l hT hR hp
      have hne : j.val + 1 ≠ (s.cpu k).l "t" := fun e => by
        rw [← e, hon] at hpop
        have hoc := (hI.cpu k).ocK (by omega)
        rw [← hpop] at hoc
        have hHk : Holds (s.cpu k) (s.g "cls" y + 1) :=
          Or.inl ⟨Or.inr (by unfold relP; omega), hoc.symm⟩
        exact hck (hI.chains.one c k _ hh hHk)
      step_simp hp prog_eq; simp [Store.set_def, hne, hon]

/-- Whether an instruction is not `.switch` (all instructions in `gatelock2.prog`). -/
def noSwitch : Instr → Bool
  | .switch _ _ => false
  | _ => true

set_option maxRecDepth 100000 in
/-- Decidable check that instruction `ins` at pc `p` never moves into `36..56`. -/
theorem enter36Tbl : allPcs progL.1 598 (fun p => p == 35 || rg 36 56 p)
    (fun p ins => noSwitch ins && (ins.nextPcs p).all fun q => !rg 36 56 q) = true := by
  decide +kernel

theorem not_in_36_56_step (k : Fin n) (v : Nat)
    (h35 : (s.cpu k).pc ≠ 35) (hout : ¬ (36 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 56)) :
    ¬ (36 ≤ ((step prog s k v).cpu k).pc ∧ ((step prog s k v).cpu k).pc ≤ 56) := by
  by_cases hlt : (s.cpu k).pc < 598
  · have hP : ((s.cpu k).pc == 35 || rg 36 56 (s.cpu k).pc) = false := by
      simp [rg, h35]; omega
    obtain ⟨ins, hi, hk⟩ := allPcs_get enter36Tbl hlt hP
    rw [← progL.2] at hi
    simp only [Bool.and_eq_true] at hk
    have hmem := step_pc_mem s k v hi (fun a b h => by subst h; simp [noSwitch] at hk)
    have hq := List.all_eq_true.1 hk.2 _ hmem
    simp only [rg, Bool.not_eq_true', decide_eq_false_iff_not] at hq
    exact hq
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]
    exact hout

/-- `ClaimCpu` for any CPU `c ≠ k` across a step of `k`. -/
theorem claim_other (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2)
    (hK : Claim s) (k c : Fin n) (v : Nat) (hck : c ≠ k) :
    ClaimCpu (step prog s k v) ((step prog s k v).cpu c) := by
  have hco : (step prog s k v).cpu c = s.cpu c := step_cpu_other prog s k c v hck
  have hKc := hK.cpu c
  rw [hco]
  have hep_inc : ∀ τ, s.g "ep" τ ≤ (step prog s k v).g "ep" τ := count_kept s k v
  have hep_strict : (s.cpu k).pc = 35 → (step prog s k v).g "ep" (k.val + 1) = s.g "ep" (k.val + 1) + 1 := by
    intro hp
    have hcs := (hI.cpu k).csId (Or.inl (by omega)); have hid := hI.ids k
    step_simp hp prog_eq; simp [Store.set_def, hcs, hid]
  -- Helper: if `e0 = s'.g "ep" o` for `c` in `178..204`, then `s.g "ep" o = e0` AND `k` did not bump `ep[o]`.
  have hep_eq : ((178 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 204) ∨
      (397 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 423)) →
      (step prog s k v).g "ep" ((s.cpu c).l "o") = (s.cpu c).l "e0" →
      s.g "ep" ((s.cpu c).l "o") = (s.cpu c).l "e0" ∧
      ¬ ((s.cpu k).pc = 35 ∧ k.val + 1 = (s.cpu c).l "o") := by
    intro hpc he
    have hle := (hI.cpu c).e0le (by omega)
    have hge := hep_inc ((s.cpu c).l "o")
    refine ⟨by omega, fun ⟨hp35, ek⟩ => ?_⟩
    have := hep_strict hp35
    rw [ek] at this; omega
  refine {
    asleep := fun hon' => ?_
    same := fun hpc hl2 he => ?_
    scK := fun hpc he hon' => ?_
    mlK := fun hpc hml he => ?_
    e1K := fun hpc hml he1 => ?_
    passK := fun hpc => ?_
    standK := fun hpc hch => ?_
    xInit := hKc.xInit
    xOwn := hKc.xOwn
    oLe := hKc.oLe
    oRange := hKc.oRange
    tWalk := hKc.tWalk }
  · -- asleep for c ≠ k
    have hon : (step prog s k v).g "on" ((s.cpu c).id + 1) = s.g "on" ((s.cpu c).id + 1) := by
      cases hx : ((s.cpu k).pc == 56 || (s.cpu k).pc == 484) with
      | false => exact step_keeps_w onWTbl k v hx _
      | true =>
        have hx' : (s.cpu k).pc = 56 ∨ (s.cpu k).pc = 484 := by
          simpa [Bool.or_eq_true, beq_iff_eq] using hx
        rcases hx' with hp | hp
        · have hsid := (hI.cpu k).selfId (by omega); have hid := hI.ids k; have hidc := hI.ids c
          have hne : (s.cpu c).id + 1 ≠ (s.cpu k).l "self" := fun e => hck (Fin.ext (by omega))
          step_simp hp prog_eq; simp [Store.set_def, hne]
        · have hst : (step prog s k v).g = s.g.set "on" ((s.cpu k).l "t") 0 := by step_simp hp prog_eq
          rw [hst] at hon' ⊢
          simp only [Store.set_def] at hon' ⊢
          by_cases heq : (s.cpu c).id + 1 = (s.cpu k).l "t"
          · simp [heq] at hon'
          · simp [heq]
    rw [hon] at hon' ⊢
    exact hKc.asleep hon'
  · -- same for c ≠ k
    obtain ⟨he0, hnot35⟩ := hep_eq hpc he
    cases hx : ((s.cpu k).pc == 56 || (s.cpu k).pc == 484) with
    | false =>
      rw [step_keeps_w onWTbl k v hx]
      rcases hKc.same hpc hl2 he0 with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · refine Or.inr ⟨h1, fun j ej => ?_⟩
        by_cases ejk : j = k
        · subst ejk
          have h35 : (s.cpu j).pc ≠ 35 := fun hp => hnot35 ⟨hp, ej⟩
          exact not_in_36_56_step j v h35 (h2 j ej)
        · rw [step_cpu_other prog s k j v ejk]; exact h2 j ej
    | true =>
      have hx' : (s.cpu k).pc = 56 ∨ (s.cpu k).pc = 484 := by
        simpa [Bool.or_eq_true, beq_iff_eq] using hx
      rcases hx' with hp | hp
      · have hsid := (hI.cpu k).selfId (by omega); have hid := hI.ids k
        have hne : (s.cpu c).l "o" ≠ (s.cpu k).l "self" := fun e => by
          rcases hKc.same hpc hl2 he0 with h1 | ⟨_, h2⟩
          · have h1' : s.g "on" ((s.cpu k).id + 1) ≠ 0 := by rw [← hsid, ← e, h1]; exact hl2
            have := ((hK.cpu k).asleep h1').1; omega
          · exact h2 k (by omega) (by omega)
        have hon' : (step prog s k v).g "on" ((s.cpu c).l "o") = s.g "on" ((s.cpu c).l "o") := by
          step_simp hp prog_eq; simp [Store.set_def, hne]
        rw [hon']
        rcases hKc.same hpc hl2 he0 with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · refine Or.inr ⟨h1, fun j ej => ?_⟩
          have ejk : j ≠ k := fun e' => hne (by rw [hsid, hid, ← e', ej])
          rw [step_cpu_other prog s k j v ejk]; exact h2 j ej
      · by_cases et : (s.cpu c).l "o" = (s.cpu k).l "t"
        · have hon' : (step prog s k v).g "on" ((s.cpu c).l "o") = 0 := by
            step_simp hp prog_eq; simp [Store.set_def, et]
          refine Or.inr ⟨hon', fun j ej => ?_⟩
          have hpop := pop_on_l hT hR hp
          have hlpos : (s.cpu k).l "l" ≠ 0 := ((hI.cpu k).relL (by omega)).2
          have honj : s.g "on" ((s.cpu j).id + 1) ≠ 0 := by
            rw [hI.ids j, ej, et, hpop]; exact hlpos
          have hjp := (hK.cpu j).asleep honj
          have ejk : j ≠ k := fun e' => by subst e'; omega
          rw [step_cpu_other prog s k j v ejk]; omega
        · have hon' : (step prog s k v).g "on" ((s.cpu c).l "o") = s.g "on" ((s.cpu c).l "o") := by
            step_simp hp prog_eq; simp [Store.set_def, et]
          rw [hon']
          rcases hKc.same hpc hl2 he0 with h1 | ⟨h1, h2⟩
          · exact Or.inl h1
          · refine Or.inr ⟨h1, fun j ej => ?_⟩
            by_cases ejk : j = k
            · subst ejk; step_simp hp prog_eq; simp
            · rw [step_cpu_other prog s k j v ejk]; exact h2 j ej
  · -- scK for c ≠ k
    obtain ⟨he0, _⟩ := hep_eq (by omega) he
    have hl2 : (s.cpu c).l "l2" ≠ 0 := (hI.cpu c).l2Pos (by omega)
    have hon : s.g "on" ((s.cpu c).l "o") = (s.cpu c).l "l2" := by
      cases hx : ((s.cpu k).pc == 56 || (s.cpu k).pc == 484) with
      | false => rw [step_keeps_w onWTbl k v hx] at hon'; exact hon'
      | true =>
        have hx' : (s.cpu k).pc = 56 ∨ (s.cpu k).pc = 484 := by
          simpa [Bool.or_eq_true, beq_iff_eq] using hx
        rcases hx' with hp | hp
        · have hsid := (hI.cpu k).selfId (by omega); have hid := hI.ids k
          have hne : (s.cpu c).l "o" ≠ (s.cpu k).l "self" := fun e => by
            rcases hKc.same (by omega) hl2 he0 with h1 | ⟨_, h2⟩
            · have h1' : s.g "on" ((s.cpu k).id + 1) ≠ 0 := by rw [← hsid, ← e, h1]; exact hl2
              have := ((hK.cpu k).asleep h1').1; omega
            · exact h2 k (by omega) (by omega)
          have hst : (step prog s k v).g = s.g.set "on" ((s.cpu k).l "self") ((s.cpu k).l "l") := by
            step_simp hp prog_eq
          rw [hst] at hon'
          simp only [Store.set_def, hne, and_false, ↓reduceIte] at hon'
          exact hon'
        · have hst : (step prog s k v).g = s.g.set "on" ((s.cpu k).l "t") 0 := by step_simp hp prog_eq
          rw [hst] at hon'
          simp only [Store.set_def] at hon'
          by_cases heq : (s.cpu c).l "o" = (s.cpu k).l "t"
          · simp [heq] at hon'; exact absurd hon'.symm hl2
          · simp [heq] at hon'; exact hon'
    have hoR := hKc.oRange (by omega)
    let j : Fin n := ⟨(s.cpu c).l "o" - 1, by omega⟩
    have honj : s.g "on" (j.val + 1) = (s.cpu c).l "l2" := by
      show s.g "on" ((s.cpu c).l "o" - 1 + 1) = _; rw [Nat.sub_add_cancel hoR.1]; exact hon
    have hcls := (enrolled_keeps_cls_gets hI hK k v honj hl2).1
    rw [hcls]
    exact hKc.scK hpc he0 hon
  · -- mlK for c ≠ k
    obtain ⟨he0, _⟩ := hep_eq (by omega) he
    obtain ⟨hon, hch, hgv⟩ := hKc.mlK hpc hml he0
    have hl2 : (s.cpu c).l "l2" ≠ 0 := (hI.cpu c).l2Pos (by omega)
    have hoR := hKc.oRange (by omega)
    let j : Fin n := ⟨(s.cpu c).l "o" - 1, by omega⟩
    have honj : s.g "on" (j.val + 1) = (s.cpu c).l "l2" := by
      show s.g "on" ((s.cpu c).l "o" - 1 + 1) = _; rw [Nat.sub_add_cancel hoR.1]; exact hon
    have hHc : Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "l2") + 1) :=
      Or.inr (Or.inl ⟨by unfold hopNewP; omega, hch.symm⟩)
    have hon' := held_keeps_on hI hT hR hK k c v hck honj hl2 hHc
    have hon'' : (step prog s k v).g "on" ((s.cpu c).l "o") = (s.cpu c).l "l2" := by
      simpa [j, Nat.sub_add_cancel hoR.1] using hon'
    obtain ⟨hcls, hgv'⟩ := enrolled_keeps_cls_gets hI hK k v honj hl2
    exact ⟨hon'', by rw [hcls]; exact hch, hgv'⟩
  · -- e1K for c ≠ k
    obtain ⟨hon, hch, hgv⟩ := hKc.e1K hpc hml he1
    have hl2 : (s.cpu c).l "l2" ≠ 0 := (hI.cpu c).l2Pos (by omega)
    have hoR := hKc.oRange (by omega)
    let j : Fin n := ⟨(s.cpu c).l "o" - 1, by omega⟩
    have honj : s.g "on" (j.val + 1) = (s.cpu c).l "l2" := by
      show s.g "on" ((s.cpu c).l "o" - 1 + 1) = _; rw [Nat.sub_add_cancel hoR.1]; exact hon
    have hHc : Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "l2") + 1) :=
      Or.inr (Or.inl ⟨by unfold hopNewP; omega, hch.symm⟩)
    have hon' := held_keeps_on hI hT hR hK k c v hck honj hl2 hHc
    have hon'' : (step prog s k v).g "on" ((s.cpu c).l "o") = (s.cpu c).l "l2" := by
      simpa [j, Nat.sub_add_cancel hoR.1] using hon'
    obtain ⟨hcls, hgv'⟩ := enrolled_keeps_cls_gets hI hK k v honj hl2
    exact ⟨hon'', by rw [hcls]; exact hch, hgv'⟩
  · -- passK for c ≠ k
    obtain ⟨hon, hch, hgv⟩ := hKc.passK hpc
    have hl2 : (s.cpu c).l "l2" ≠ 0 := (hI.cpu c).l2Pos (by omega)
    have hoR := hKc.oRange (by omega)
    let j : Fin n := ⟨(s.cpu c).l "o" - 1, by omega⟩
    have honj : s.g "on" (j.val + 1) = (s.cpu c).l "l2" := by
      show s.g "on" ((s.cpu c).l "o" - 1 + 1) = _; rw [Nat.sub_add_cancel hoR.1]; exact hon
    have hHc : Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "l2") + 1) :=
      Or.inr (Or.inl ⟨by unfold hopNewP; omega, hch.symm⟩)
    have hon' := held_keeps_on hI hT hR hK k c v hck honj hl2 hHc
    have hon'' : (step prog s k v).g "on" ((s.cpu c).l "o") = (s.cpu c).l "l2" := by
      simpa [j, Nat.sub_add_cancel hoR.1] using hon'
    obtain ⟨hcls, hgv'⟩ := enrolled_keeps_cls_gets hI hK k v honj hl2
    exact ⟨hon'', by rw [hcls]; exact hch, hgv'⟩
  · -- standK for c ≠ k
    obtain ⟨hcheq, hgv, j, honj⟩ := hKc.standK hpc hch
    have hx0 : (s.cpu c).l "x" ≠ 0 := by
      have := ((hI.cpu c).xB (by unfold hopOldP at hpc; omega)).1; omega
    have hHc : Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "x") + 1) :=
      Or.inr (Or.inr ⟨hpc, hch, hcheq.symm⟩)
    have hon' := held_keeps_on hI hT hR hK k c v hck honj hx0 hHc
    obtain ⟨hcls, hgv'⟩ := enrolled_keeps_cls_gets hI hK k v honj hx0
    exact ⟨by rw [hcls]; exact hcheq, hgv', j, hon'⟩

/-- Locals that `ClaimCpu` reads of its own CPU. -/
def claimLocs : List String := ["l", "o", "e0", "l2", "sc", "ml", "e1", "ch", "x", "t"]

/-- Words that `ClaimCpu` reads of shared memory. -/
def claimWords : List String := ["on", "ep", "cls", "gets"]

/-- Predicate checking that `ins` at pc `p` does not touch `claimWords` or `claimLocs`
and does not cross into any new `ClaimCpu` range (nor leave `asleep` `57..250`). -/
def claimFrameOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain &&
  claimWords.all (fun w => ins.keepsW w) &&
  (match ins.def? with | some y => !claimLocs.contains y | none => true) &&
  (ins.nextPcs p).all fun q =>
    (!rg 57 250 p || rg 57 250 q) &&
    (!rg 178 204 q || rg 178 204 p) &&
    (!rg 186 204 q || rg 186 204 p) &&
    (q != 203 || p == 203) &&
    (q != 204 || p == 204) &&
    (!(rg 209 212 q || rg 215 239 q) || (rg 209 212 p || rg 215 239 p)) &&
    (!(q == 240 || rg 101 108 q || rg 113 179 q) || (p == 240 || rg 101 108 p || rg 113 179 p)) &&
    (q != 100 || p == 100) &&
    (!rg 101 179 q || rg 101 179 p) &&
    (!rg 103 106 q || rg 103 106 p) &&
    (!rg 113 240 q || rg 113 240 p) &&
    (!(rg 128 145 q || rg 157 174 q) || (rg 128 145 p || rg 157 174 p)) &&
    (!rg 397 423 q || rg 397 423 p) &&
    (!rg 405 423 q || rg 405 423 p) &&
    (q != 422 || p == 422) &&
    (q != 423 || p == 423) &&
    (!(rg 428 431 q || rg 434 458 q) || (rg 428 431 p || rg 434 458 p)) &&
    (!(q == 459 || rg 320 327 q || rg 332 398 q) || (p == 459 || rg 320 327 p || rg 332 398 p)) &&
    (q != 319 || p == 319) &&
    (!rg 320 398 q || rg 320 398 p) &&
    (!rg 322 325 q || rg 322 325 p) &&
    (!rg 332 459 q || rg 332 459 p) &&
    (!(rg 347 364 q || rg 376 393 q) || (rg 347 364 p || rg 376 393 p))

/-- Every next pc is strictly outside `57..250`, where all 12 `ClaimCpu` clauses hold
from `asleep_of_view` alone. -/
def claimOutOK (p : Nat) (ins : Instr) : Bool :=
  noSwitch ins && (ins.nextPcs p).all fun q => !rg 57 250 q && !rg 319 459 q

/-- The 30 pcs (all in `56..250`) where `ClaimCpu` for `k` itself needs an explicit case. -/
def cPcs : List Nat :=
  [56, 57, 59, 99, 100, 102, 104, 106, 112, 127, 154, 156, 176, 177, 185, 189, 191,
   202, 203, 204, 208, 239, 240, 242, 247,
   318, 319, 321, 323, 325, 331, 346, 373, 375, 395, 396, 404, 408, 410, 421, 422,
   423, 427, 458, 459]

set_option maxRecDepth 100000 in
theorem tblC : allPcs progL.1 598 (fun p => cPcs.contains p)
    (fun p ins => claimOutOK p ins || claimFrameOK p ins) = true := by
  decide +kernel

theorem claim_self_frame (hK : Claim s) {k : Fin n} {v : Nat} {ins : Instr}
    (hi : prog[(s.cpu k).pc]? = some ins) (hk : claimFrameOK (s.cpu k).pc ins = true) :
    ClaimCpu (step prog s k v) ((step prog s k v).cpu k) := by
  simp only [claimFrameOK, Bool.and_eq_true, List.all_eq_true] at hk
  obtain ⟨⟨⟨hpl, hw⟩, hd⟩, hq⟩ := hk
  have hmem := step_pc_mem s k v hi (fun a b h => by subst h; simp [Instr.plain] at hpl)
  have hq' := hq _ hmem
  have hkc := hK.cpu k
  have hfr : ∀ x, x ∈ claimLocs → ((step prog s k v).cpu k).l x = (s.cpu k).l x := fun x hx => by
    rw [step_plain hi hpl]; simp only [upd_same]
    apply exec_frame
    cases hdef : ins.def? with
    | none => simp
    | some y =>
      rw [hdef] at hd
      simp only [Bool.not_eq_true'] at hd
      intro e; cases e
      have h1 := List.contains_iff_mem.2 hx
      rw [hd] at h1; exact Bool.false_ne_true h1
  have hid : ((step prog s k v).cpu k).id = (s.cpu k).id := by
    rw [step_plain hi hpl]; simp only [upd_same]; exact Wait.exec_id _ _ _ _
  have hgw : ∀ w, w ∈ claimWords → ∀ i, (step prog s k v).g w i = s.g w i := fun w hwm i =>
    step_keepsW (fun ins' hi' => by rw [hi] at hi'; cases hi'; exact hw w hwm) i
  have hwon : ∀ i, (step prog s k v).g "on" i = s.g "on" i := hgw "on" (by simp [claimWords])
  have hwep : ∀ i, (step prog s k v).g "ep" i = s.g "ep" i := hgw "ep" (by simp [claimWords])
  have hwcls : ∀ i, (step prog s k v).g "cls" i = s.g "cls" i := hgw "cls" (by simp [claimWords])
  have hwgets : ∀ i, (step prog s k v).g "gets" i = s.g "gets" i := hgw "gets" (by simp [claimWords])
  have hl : ((step prog s k v).cpu k).l "l" = (s.cpu k).l "l" := hfr "l" (by simp [claimLocs])
  have ho : ((step prog s k v).cpu k).l "o" = (s.cpu k).l "o" := hfr "o" (by simp [claimLocs])
  have he0 : ((step prog s k v).cpu k).l "e0" = (s.cpu k).l "e0" := hfr "e0" (by simp [claimLocs])
  have hl2 : ((step prog s k v).cpu k).l "l2" = (s.cpu k).l "l2" := hfr "l2" (by simp [claimLocs])
  have hsc : ((step prog s k v).cpu k).l "sc" = (s.cpu k).l "sc" := hfr "sc" (by simp [claimLocs])
  have hml : ((step prog s k v).cpu k).l "ml" = (s.cpu k).l "ml" := hfr "ml" (by simp [claimLocs])
  have he1 : ((step prog s k v).cpu k).l "e1" = (s.cpu k).l "e1" := hfr "e1" (by simp [claimLocs])
  have hch : ((step prog s k v).cpu k).l "ch" = (s.cpu k).l "ch" := hfr "ch" (by simp [claimLocs])
  have hx : ((step prog s k v).cpu k).l "x" = (s.cpu k).l "x" := hfr "x" (by simp [claimLocs])
  have ht : ((step prog s k v).cpu k).l "t" = (s.cpu k).l "t" := hfr "t" (by simp [claimLocs])
  simp only [Bool.not_or, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, rg, beq_iff_eq, beq_eq_false_iff_ne, bne_iff_ne, ne_eq,
    decide_eq_true_eq, decide_eq_false_iff_not] at hq'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩, q8⟩, q9⟩, q10⟩, q11⟩, q12⟩,
    r2⟩, r3⟩, r4⟩, r5⟩, r6⟩, r7⟩, r8⟩, r9⟩, r10⟩, r11⟩, r12⟩ := hq'
  refine {
    asleep := fun hon => ?_
    same := fun hpc hl2' he => ?_
    scK := fun hpc he hon => ?_
    mlK := fun hpc hml' he => ?_
    e1K := fun hpc hml' he1' => ?_
    passK := fun hpc => ?_
    standK := fun hpc hch' => ?_
    xInit := fun hpc => ?_
    xOwn := fun hpc hch' => ?_
    oLe := fun hpc => ?_
    oRange := fun hpc => ?_
    tWalk := fun hpc => ?_ }
  · rw [hid, hwon] at hon ⊢; rw [hl]
    obtain ⟨a1, a2, a3⟩ := hkc.asleep hon
    rcases q1 with q1 | q1
    · exact absurd ⟨a1, a2⟩ q1
    · exact ⟨q1.1, q1.2, a3⟩
  · simp only [ho, he0, hl2, hwon, hwep] at hl2' he ⊢
    have hp : (178 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 204) ∨
        (397 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 423) := by omega
    rcases hkc.same hp hl2' he with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · refine Or.inr ⟨h1, fun j ej => ?_⟩
      by_cases ejk : j = k
      · subst ejk; omega
      · rw [step_cpu_other prog s k j v ejk]; exact h2 j ej
  · simp only [ho, he0, hl2, hsc, hwon, hwep, hwcls] at he hon ⊢
    exact hkc.scK (by omega) he hon
  · simp only [ho, he0, hl2, hml, hch, hwon, hwep, hwcls, hwgets] at hml' he ⊢
    exact hkc.mlK (by omega) hml' he
  · simp only [ho, he0, hl2, hml, he1, hch, hwon, hwcls, hwgets] at hml' he1' ⊢
    exact hkc.e1K (by omega) hml' he1'
  · simp only [ho, hl2, hch, hwon, hwcls, hwgets]
    exact hkc.passK (by omega)
  · simp only [hx, hch, hwon, hwcls, hwgets] at hch' ⊢
    have hp : hopOldP (s.cpu k).pc := by unfold hopOldP at hpc ⊢; omega
    obtain ⟨a1, a2, j, a3⟩ := hkc.standK hp hch'
    exact ⟨a1, a2, j, a3⟩
  · simp only [hx, hl]; exact hkc.xInit (by omega)
  · simp only [hx, hl, hch] at hch' ⊢; exact hkc.xOwn (by omega) hch'
  · simp only [ho]; exact hkc.oLe (by omega)
  · simp only [ho]; exact hkc.oRange (by omega)
  · simp only [ht, ho]; exact hkc.tWalk (by omega)

/-- Helper: if `k`'s post-state pc is not in `57..250`, then `on[k+1] = 0` using `Turnstile2.awake_off`
on the post-state view `s2'`. -/
theorem asleep_of_view (hn : n ≤ MAX_CPUS) {s' : Sys n} (hI' : Inv s')
    (hV' : View s') (k : Fin n) (hout : ¬ (57 ≤ (s'.cpu k).pc ∧ (s'.cpu k).pc ≤ 250)) :
    s'.g "on" ((s'.cpu k).id + 1) = 0 := by
  obtain ⟨s2', hr2', hR'⟩ := hV'
  have hC' := hR'.cpu k
  have hpc2 : (s2'.cpu (aI k)).pc ≤ 17 ∨ 46 ≤ (s2'.cpu (aI k)).pc := by
    rw [hC'.apc]; exact phiA_awake_iff (s'.cpu k).pc hout
  have hoff := Concurrency.Turnstile2.awake_off (agents_le hn) hr2' (aI k) hpc2
  rw [hR'.mem.lw "on" (by decide)] at hoff
  simpa [aI, hI'.ids k] using hoff

/-- Any state where `k` is outside `57..250` satisfies `ClaimCpu` for `k` via `asleep_of_view`. -/
theorem claimCpu_outside (hn : n ≤ MAX_CPUS) {s' : Sys n} (hI' : Inv s')
    (hV' : View s') (k : Fin n) (hout : ¬ (57 ≤ (s'.cpu k).pc ∧ (s'.cpu k).pc ≤ 250))
    (hout2 : ¬ (319 ≤ (s'.cpu k).pc ∧ (s'.cpu k).pc ≤ 459)) :
    ClaimCpu s' (s'.cpu k) where
  asleep hon := absurd (asleep_of_view hn hI' hV' k hout) hon
  same h := by omega
  scK h := by omega
  mlK h := by omega
  e1K h := by omega
  passK h := by omega
  standK h := by unfold hopOldP at h; omega
  xInit h := by omega
  xOwn h := by omega
  oLe h := by omega
  oRange h := by omega
  tWalk h := by omega

theorem claim_self_out (hn : n ≤ MAX_CPUS) (hI : Inv s) {k : Fin n} {v : Nat} {ins : Instr}
    (hV' : View (step prog s k v)) (hi : prog[(s.cpu k).pc]? = some ins)
    (hk : claimOutOK (s.cpu k).pc ins = true) :
    ClaimCpu (step prog s k v) ((step prog s k v).cpu k) := by
  simp only [claimOutOK, Bool.and_eq_true, List.all_eq_true] at hk
  have hmem := step_pc_mem s k v hi (fun a b h => by subst h; simp [noSwitch] at hk)
  have hout := hk.2 _ hmem
  simp only [rg, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hout
  exact claimCpu_outside hn (inv_step hI k v) hV' k hout.1 hout.2

/-- A step from the losing release's walk lands outside the block path. -/
def w2OutOK (p : Nat) (ins : Instr) : Bool :=
  noSwitch ins && (ins.nextPcs p).all fun q => !rg 57 250 q

set_option maxRecDepth 100000 in
theorem tblW2 : allPcs progL.1 598 (fun p => !rg 318 459 p) w2OutOK = true := by
  decide +kernel

theorem walk2_out (k : Fin n) (v : Nat) (hq : 318 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 459) :
    ¬ (57 ≤ ((step prog s k v).cpu k).pc ∧ ((step prog s k v).cpu k).pc ≤ 250) := by
  obtain ⟨ins, hi, hk⟩ := allPcs_get tblW2 (p := (s.cpu k).pc) (by omega)
    (by simp [rg]; omega)
  rw [← progL.2] at hi
  simp only [w2OutOK, Bool.and_eq_true, List.all_eq_true] at hk
  have hmem := step_pc_mem s k v hi (fun a b h => by subst h; simp [noSwitch] at hk)
  have hout := hk.2 _ hmem
  simpa only [rg, Bool.not_eq_true', decide_eq_false_iff_not] using hout

/-- Helper: `ClaimCpu` for `k` itself when `k` is at one of the 30 `cPcs`. -/
theorem claim_self_hand (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hR : Rel s s2) (hK : Claim s) (k : Fin n) (v : Nat)
    (hI' : Inv (step prog s k v)) (hV' : View (step prog s k v))
    (hc : cPcs.contains (s.cpu k).pc = true) :
    ClaimCpu (step prog s k v) ((step prog s k v).cpu k) := by
  have hkc := hK.cpu k
  have hid := hI.ids k
  simp only [cPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq] at hc
  have hzw : (318 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 459) →
      (step prog s k v).g "on" (((step prog s k v).cpu k).id + 1) = 0 := fun hq =>
    asleep_of_view hn hI' hV' k (walk2_out k v hq)
  rcases hc with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  -- 56: xchg _ on[self] l -> 57
  · have hsid := (hI.cpu k).selfId (by omega)
    step_simp hp prog_eq; simp only [upd_same]
    exact {
      asleep := fun _ => ⟨by (try dsimp only); omega, by (try dsimp only); omega, by simp [Store.set_def, hsid, hid, upd_apply]⟩
      same := fun h => by dsimp only at h; omega
      scK := fun h => by dsimp only at h; omega
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun h => by unfold hopOldP at h; dsimp only at h; omega
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun h => by dsimp only at h; omega
      oLe := fun h => by dsimp only at h; omega
      oRange := fun h => by dsimp only at h; omega
      tWalk := fun h => by dsimp only at h; omega }
  -- 57: fetchAdd _ ep[self] 1 -> 58
  · step_simp hp prog_eq; simp only [upd_same]
    exact {
      asleep := fun hon => by
        simp only [Store.set_def, String.reduceEq, false_and, ↓reduceIte, upd_apply] at hon ⊢
        exact ⟨by omega, by omega, (hkc.asleep hon).2.2⟩
      same := fun h => by dsimp only at h; omega
      scK := fun h => by dsimp only at h; omega
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun h => by unfold hopOldP at h; dsimp only at h; omega
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun h => by dsimp only at h; omega
      oLe := fun h => by dsimp only at h; omega
      oRange := fun h => by dsimp only at h; omega
      tWalk := fun h => by dsimp only at h; omega }
  -- 59: assign t self -> 60
  · step_simp hp prog_eq; simp only [upd_same]
    exact {
      asleep := fun hon => by simp only [upd_apply]; exact ⟨by (try dsimp only); omega, by (try dsimp only); omega, (hkc.asleep hon).2.2⟩
      same := fun h => by dsimp only at h; omega
      scK := fun h => by dsimp only at h; omega
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun h => by unfold hopOldP at h; dsimp only at h; omega
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun h => by dsimp only at h; omega
      oLe := fun h => by dsimp only at h; omega
      oRange := fun h => by dsimp only at h; omega
      tWalk := fun h => by dsimp only at h; omega }
  -- 99: assign x l -> 100
  · step_simp hp prog_eq; simp only [upd_same]
    exact {
      asleep := fun hon => by simp only [upd_apply]; exact ⟨by (try dsimp only); omega, by (try dsimp only); omega, (hkc.asleep hon).2.2⟩
      same := fun h => by dsimp only at h; omega
      scK := fun h => by dsimp only at h; omega
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun h => by unfold hopOldP at h; dsimp only at h; omega
      xInit := fun _ => by simp [upd_apply]
      xOwn := fun h => by dsimp only at h; omega
      oLe := fun h => by dsimp only at h; omega
      oRange := fun h => by dsimp only at h; omega
      tWalk := fun h => by dsimp only at h; omega }
  -- 100: assign ch 0 -> 101
  · have hxi := hkc.xInit (by omega)
    step_simp hp prog_eq; simp only [upd_same]
    exact {
      asleep := fun hon => by simp only [upd_apply]; exact ⟨by (try dsimp only); omega, by (try dsimp only); omega, (hkc.asleep hon).2.2⟩
      same := fun h => by dsimp only at h; omega
      scK := fun h => by dsimp only at h; omega
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun _ hch => by simp [upd_apply] at hch
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun _ _ => by simp [upd_apply, hxi]
      oLe := fun h => by dsimp only at h; omega
      oRange := fun h => by dsimp only at h; omega
      tWalk := fun h => by dsimp only at h; omega }
  -- 102: load o owner[x] -> 103
  · step_simp hp prog_eq; simp only [upd_same]
    exact {
      asleep := fun hon => by simp only [upd_apply]; exact ⟨by (try dsimp only); omega, by (try dsimp only); omega, (hkc.asleep hon).2.2⟩
      same := fun h => by dsimp only at h; omega
      scK := fun h => by dsimp only at h; omega
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun _ hch => by simp only [upd_apply] at hch ⊢; exact hkc.standK (by unfold hopOldP; omega) hch
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun _ hch => by simp only [upd_apply] at hch ⊢; exact hkc.xOwn (by omega) hch
      oLe := fun _ => by simp only [upd_apply]; exact hK.gateB _
      oRange := fun h => by dsimp only at h; omega
      tWalk := fun h => by dsimp only at h; omega }
  -- 104: load o inh[x] -> 105
  · step_simp hp prog_eq; simp only [upd_same]
    exact {
      asleep := fun hon => by simp only [upd_apply]; exact ⟨by (try dsimp only); omega, by (try dsimp only); omega, (hkc.asleep hon).2.2⟩
      same := fun h => by dsimp only at h; omega
      scK := fun h => by dsimp only at h; omega
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun _ hch => by simp only [upd_apply] at hch ⊢; exact hkc.standK (by unfold hopOldP; omega) hch
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun _ hch => by simp only [upd_apply] at hch ⊢; exact hkc.xOwn (by omega) hch
      oLe := fun _ => by simp only [upd_apply]; exact hK.inhB _
      oRange := fun h => by dsimp only at h; omega
      tWalk := fun h => by dsimp only at h; omega }
  -- 106: br (o == 0) 113 -> 107 or 113
  · have hole := hkc.oLe (by omega)
    step_simp hp prog_eq; simp only [upd_same]
    by_cases ho0 : (s.cpu k).l "o" = 0
    · simp only [ho0, beq_self_eq_true, ↓reduceIte]
      exact {
        asleep := fun hon => ⟨by (try dsimp only); omega, by (try dsimp only); omega, (hkc.asleep hon).2.2⟩
        same := fun h => by dsimp only at h; omega
        scK := fun h => by dsimp only at h; omega
        mlK := fun h => by dsimp only at h; omega
        e1K := fun h => by dsimp only at h; omega
        passK := fun h => by dsimp only at h; omega
        standK := fun _ hch => hkc.standK (by unfold hopOldP; omega) hch
        xInit := fun h => by dsimp only at h; omega
        xOwn := fun _ hch => hkc.xOwn (by omega) hch
        oLe := fun h => by dsimp only at h; omega
        oRange := fun h => by dsimp only at h; omega
        tWalk := fun h => by dsimp only at h; omega }
    · simp only [ho0, beq_iff_eq, ↓reduceIte]
      exact {
        asleep := fun hon => ⟨by (try dsimp only); omega, by (try dsimp only); omega, (hkc.asleep hon).2.2⟩
        same := fun h => by dsimp only at h; omega
        scK := fun h => by dsimp only at h; omega
        mlK := fun h => by dsimp only at h; omega
        e1K := fun h => by dsimp only at h; omega
        passK := fun h => by dsimp only at h; omega
        standK := fun _ hch => hkc.standK (by unfold hopOldP; omega) hch
        xInit := fun h => by dsimp only at h; omega
        xOwn := fun _ hch => hkc.xOwn (by omega) hch
        oLe := fun h => by dsimp only at h; omega
        oRange := fun _ => ⟨by dsimp only; omega, hole⟩
        tWalk := fun h => by dsimp only at h; omega }
  -- 112: dead
  · exact absurd (by first | omega | (unfold hopOldP; omega)) (hI.cpu k).dead
  -- 127: assign t o -> 128
  · step_simp hp prog_eq; simp only [upd_same]
    exact {
      asleep := fun hon => by simp only [upd_apply]; exact ⟨by (try dsimp only); omega, by (try dsimp only); omega, (hkc.asleep hon).2.2⟩
      same := fun h => by dsimp only at h; omega
      scK := fun h => by dsimp only at h; omega
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun _ hch => by simp only [upd_apply] at hch ⊢; exact hkc.standK (by unfold hopOldP; omega) hch
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun _ hch => by simp only [upd_apply] at hch ⊢; exact hkc.xOwn (by omega) hch
      oLe := fun h => by dsimp only at h; omega
      oRange := fun _ => by simp only [upd_apply]; exact hkc.oRange (by omega)
      tWalk := fun _ => by simp [upd_apply] }
  -- 154: assign t i -> 155
  · step_simp hp prog_eq; simp only [upd_same]
    exact {
      asleep := fun hon => by simp only [upd_apply]; exact ⟨by (try dsimp only); omega, by (try dsimp only); omega, (hkc.asleep hon).2.2⟩
      same := fun h => by dsimp only at h; omega
      scK := fun h => by dsimp only at h; omega
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun _ hch => by simp only [upd_apply] at hch ⊢; exact hkc.standK (by unfold hopOldP; omega) hch
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun _ hch => by simp only [upd_apply] at hch ⊢; exact hkc.xOwn (by omega) hch
      oLe := fun h => by dsimp only at h; omega
      oRange := fun _ => by simp only [upd_apply]; exact hkc.oRange (by omega)
      tWalk := fun h => by dsimp only at h; omega }
  -- 156: assign t o -> 157
  · step_simp hp prog_eq; simp only [upd_same]
    exact {
      asleep := fun hon => by simp only [upd_apply]; exact ⟨by (try dsimp only); omega, by (try dsimp only); omega, (hkc.asleep hon).2.2⟩
      same := fun h => by dsimp only at h; omega
      scK := fun h => by dsimp only at h; omega
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun _ hch => by simp only [upd_apply] at hch ⊢; exact hkc.standK (by unfold hopOldP; omega) hch
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun _ hch => by simp only [upd_apply] at hch ⊢; exact hkc.xOwn (by omega) hch
      oLe := fun h => by dsimp only at h; omega
      oRange := fun _ => by simp only [upd_apply]; exact hkc.oRange (by omega)
      tWalk := fun _ => by simp [upd_apply] }
  -- 176: load e0 ep[o] -> 177
  · step_simp hp prog_eq; simp only [upd_same]
    exact {
      asleep := fun hon => by simp only [upd_apply]; exact ⟨by (try dsimp only); omega, by (try dsimp only); omega, (hkc.asleep hon).2.2⟩
      same := fun h => by dsimp only at h; omega
      scK := fun h => by dsimp only at h; omega
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun _ hch => by simp only [upd_apply] at hch ⊢; exact hkc.standK (by unfold hopOldP; omega) hch
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun _ hch => by simp only [upd_apply] at hch ⊢; exact hkc.xOwn (by omega) hch
      oLe := fun h => by dsimp only at h; omega
      oRange := fun _ => by simp only [upd_apply]; exact hkc.oRange (by omega)
      tWalk := fun h => by dsimp only at h; omega }
  -- 177: load l2 on[o] -> 178 (establishes `same`)
  · step_simp hp prog_eq; simp only [upd_same]
    exact {
      asleep := fun hon => by simp only [upd_apply]; exact ⟨by (try dsimp only); omega, by (try dsimp only); omega, (hkc.asleep hon).2.2⟩
      same := fun _ _ _ => by simp [upd_apply]
      scK := fun h => by dsimp only at h; omega
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun _ hch => by simp only [upd_apply] at hch ⊢; exact hkc.standK (by unfold hopOldP; omega) hch
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun _ hch => by simp only [upd_apply] at hch ⊢; exact hkc.xOwn (by omega) hch
      oLe := fun h => by dsimp only at h; omega
      oRange := fun _ => by simp only [upd_apply]; exact hkc.oRange (by omega)
      tWalk := fun h => by dsimp only at h; omega }
  -- 185: load sc tchain[o] -> 186 (establishes `scK`)
  · have hl2 := (hI.cpu k).l2Pos (by omega)
    have hoR := hkc.oRange (by omega)
    step_simp hp prog_eq; simp only [upd_same]
    exact {
      asleep := fun hon => by simp only [upd_apply]; exact ⟨by (try dsimp only); omega, by (try dsimp only); omega, (hkc.asleep hon).2.2⟩
      same := fun _ _ he => by
        simp only [upd_apply, String.reduceEq, ↓reduceIte] at he ⊢
        rcases hkc.same (by omega) hl2 he with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · refine Or.inr ⟨h1, fun j ej => ?_⟩
          by_cases ejk : j = k
          · subst ejk; simp only [↓reduceIte]; omega
          · simp only [ejk, ↓reduceIte]; exact h2 j ej
      scK := fun _ _ hon => by
        simp only [upd_apply] at hon ⊢
        let j : Fin n := ⟨(s.cpu k).l "o" - 1, by omega⟩
        have honj : s.g "on" ((s.cpu j).id + 1) = (s.cpu k).l "l2" := by
          rw [hI.ids j]; show s.g "on" ((s.cpu k).l "o" - 1 + 1) = _
          rw [Nat.sub_add_cancel hoR.1]; exact hon
        obtain ⟨hp1, hp2, hl⟩ := (hK.cpu j).asleep (by rw [honj]; exact hl2)
        rw [honj] at hl
        have htch := (hI.cpu j).tchK (by omega)
        rw [hI.ids j, ← hl] at htch
        simpa [j, Nat.sub_add_cancel hoR.1] using htch
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun h => by unfold hopOldP at h; dsimp only at h; omega
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun h => by dsimp only at h; omega
      oLe := fun h => by dsimp only at h; omega
      oRange := fun _ => by simp only [upd_apply]; exact hoR
      tWalk := fun h => by dsimp only at h; omega }
  -- 189: assign ch sc -> 190
  · have hl2 := (hI.cpu k).l2Pos (by omega)
    step_simp hp prog_eq; simp only [upd_same]
    exact {
      asleep := fun hon => by simp only [upd_apply]; exact ⟨by (try dsimp only); omega, by (try dsimp only); omega, (hkc.asleep hon).2.2⟩
      same := fun _ _ he => by
        simp only [upd_apply, String.reduceEq, ↓reduceIte] at he ⊢
        rcases hkc.same (by omega) hl2 he with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · refine Or.inr ⟨h1, fun j ej => ?_⟩
          by_cases ejk : j = k
          · subst ejk; simp only [↓reduceIte]; omega
          · simp only [ejk, ↓reduceIte]; exact h2 j ej
      scK := fun _ he hon => by simp only [upd_apply] at he hon ⊢; exact hkc.scK (by omega) he hon
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun h => by unfold hopOldP at h; dsimp only at h; omega
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun h => by dsimp only at h; omega
      oLe := fun h => by dsimp only at h; omega
      oRange := fun _ => by simp only [upd_apply]; exact hkc.oRange (by omega)
      tWalk := fun h => by dsimp only at h; omega }
  -- 191: assign ch 0 -> 192
  · have hl2 := (hI.cpu k).l2Pos (by omega)
    step_simp hp prog_eq; simp only [upd_same]
    exact {
      asleep := fun hon => by simp only [upd_apply]; exact ⟨by (try dsimp only); omega, by (try dsimp only); omega, (hkc.asleep hon).2.2⟩
      same := fun _ _ he => by
        simp only [upd_apply, String.reduceEq, ↓reduceIte] at he ⊢
        rcases hkc.same (by omega) hl2 he with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · refine Or.inr ⟨h1, fun j ej => ?_⟩
          by_cases ejk : j = k
          · subst ejk; simp only [↓reduceIte]; omega
          · simp only [ejk, ↓reduceIte]; exact h2 j ej
      scK := fun _ he hon => by simp only [upd_apply] at he hon ⊢; exact hkc.scK (by omega) he hon
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun h => by unfold hopOldP at h; dsimp only at h; omega
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun h => by dsimp only at h; omega
      oLe := fun h => by dsimp only at h; omega
      oRange := fun _ => by simp only [upd_apply]; exact hkc.oRange (by omega)
      tWalk := fun h => by dsimp only at h; omega }
  -- 202: load ml on[o] -> 203 (establishes `mlK`)
  · have hl2 := (hI.cpu k).l2Pos (by omega)
    have hoR := hkc.oRange (by omega)
    have hchsc := (hI.cpu k).chSc (by omega) ((hI.cpu k).chPos (by omega))
    step_simp hp prog_eq; simp only [upd_same]
    exact {
      asleep := fun hon => by simp only [upd_apply]; exact ⟨by (try dsimp only); omega, by (try dsimp only); omega, (hkc.asleep hon).2.2⟩
      same := fun _ _ he => by
        simp only [upd_apply, String.reduceEq, ↓reduceIte] at he ⊢
        rcases hkc.same (by omega) hl2 he with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · refine Or.inr ⟨h1, fun j ej => ?_⟩
          by_cases ejk : j = k
          · subst ejk; simp only [↓reduceIte]; omega
          · simp only [ejk, ↓reduceIte]; exact h2 j ej
      scK := fun _ he hon => by simp only [upd_apply] at he hon ⊢; exact hkc.scK (by omega) he hon
      mlK := fun _ hon he => by
        simp only [upd_apply] at hon he ⊢
        have hsc := hkc.scK (by omega) he hon
        let j : Fin n := ⟨(s.cpu k).l "o" - 1, by omega⟩
        have honj : s.g "on" (j.val + 1) = (s.cpu k).l "l2" := by
          show s.g "on" ((s.cpu k).l "o" - 1 + 1) = _; rw [Nat.sub_add_cancel hoR.1]; exact hon
        exact ⟨hon, hchsc.trans hsc, (enrolled_live hI hK honj hl2).1⟩
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun h => by unfold hopOldP at h; dsimp only at h; omega
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun h => by dsimp only at h; omega
      oLe := fun h => by dsimp only at h; omega
      oRange := fun _ => by simp only [upd_apply]; exact hoR
      tWalk := fun h => by dsimp only at h; omega }
  -- 203: load e1 ep[o] -> 204 (establishes `e1K`)
  · have hl2 := (hI.cpu k).l2Pos (by omega)
    step_simp hp prog_eq; simp only [upd_same]
    exact {
      asleep := fun hon => by simp only [upd_apply]; exact ⟨by (try dsimp only); omega, by (try dsimp only); omega, (hkc.asleep hon).2.2⟩
      same := fun _ _ he => by
        simp only [upd_apply, String.reduceEq, ↓reduceIte] at he ⊢
        rcases hkc.same (by omega) hl2 he with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · refine Or.inr ⟨h1, fun j ej => ?_⟩
          by_cases ejk : j = k
          · subst ejk; simp only [↓reduceIte]; omega
          · simp only [ejk, ↓reduceIte]; exact h2 j ej
      scK := fun _ he hon => by simp only [upd_apply] at he hon ⊢; exact hkc.scK (by omega) he hon
      mlK := fun h => by dsimp only at h; omega
      e1K := fun _ hml he1 => by simp only [upd_apply] at hml he1 ⊢; exact hkc.mlK (by omega) hml he1
      passK := fun h => by dsimp only at h; omega
      standK := fun h => by unfold hopOldP at h; dsimp only at h; omega
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun h => by dsimp only at h; omega
      oLe := fun h => by dsimp only at h; omega
      oRange := fun _ => by simp only [upd_apply]; exact hkc.oRange (by omega)
      tWalk := fun h => by dsimp only at h; omega }
  -- 204: br (e1 != e0 || ml != l2) 209 -> 205 or 209 (establishes `passK`)
  · step_simp hp prog_eq; simp only [upd_same]
    by_cases hfail : (s.cpu k).l "e1" ≠ (s.cpu k).l "e0" ∨ (s.cpu k).l "ml" ≠ (s.cpu k).l "l2"
    · have hb : (((s.cpu k).l "e1" != (s.cpu k).l "e0") ||
          ((s.cpu k).l "ml" != (s.cpu k).l "l2")) = true := by
        simp only [Bool.or_eq_true, bne_iff_ne]; exact hfail
      simp only [hb, ↓reduceIte]
      exact {
        asleep := fun hon => ⟨by dsimp only; omega, by dsimp only; omega, (hkc.asleep hon).2.2⟩
        same := fun h => by dsimp only at h; omega
        scK := fun h => by dsimp only at h; omega
        mlK := fun h => by dsimp only at h; omega
        e1K := fun h => by dsimp only at h; omega
        passK := fun h => by dsimp only at h; omega
        standK := fun h => by unfold hopOldP at h; dsimp only at h; omega
        xInit := fun h => by dsimp only at h; omega
        xOwn := fun h => by dsimp only at h; omega
        oLe := fun h => by dsimp only at h; omega
        oRange := fun _ => hkc.oRange (by omega)
        tWalk := fun h => by dsimp only at h; omega }
    · have hok : (s.cpu k).l "e1" = (s.cpu k).l "e0" ∧ (s.cpu k).l "ml" = (s.cpu k).l "l2" :=
        ⟨Classical.byContradiction fun h => hfail (Or.inl h),
         Classical.byContradiction fun h => hfail (Or.inr h)⟩
      have hb : (((s.cpu k).l "e1" != (s.cpu k).l "e0") ||
          ((s.cpu k).l "ml" != (s.cpu k).l "l2")) = false := by
        simp [hok.1, hok.2]
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact {
        asleep := fun hon => ⟨by (try dsimp only); omega, by (try dsimp only); omega, (hkc.asleep hon).2.2⟩
        same := fun h => by dsimp only at h; omega
        scK := fun h => by dsimp only at h; omega
        mlK := fun h => by dsimp only at h; omega
        e1K := fun h => by dsimp only at h; omega
        passK := fun _ => hkc.e1K (by omega) hok.2 hok.1
        standK := fun h => by unfold hopOldP at h; dsimp only at h; omega
        xInit := fun h => by dsimp only at h; omega
        xOwn := fun h => by dsimp only at h; omega
        oLe := fun h => by dsimp only at h; omega
        oRange := fun _ => hkc.oRange (by omega)
        tWalk := fun h => by dsimp only at h; omega }
  -- 208: dead
  · exact absurd (by first | omega | (unfold hopOldP; omega)) (hI.cpu k).dead
  -- 239: assign x l2 -> 240 (establishes `standK`)
  · obtain ⟨hon, hch, hgv⟩ := hkc.passK (by first | omega | (unfold hopOldP; omega))
    have hoR := hkc.oRange (by omega)
    step_simp hp prog_eq; simp only [upd_same]
    exact {
      asleep := fun hon' => by simp only [upd_apply]; exact ⟨by (try dsimp only); omega, by (try dsimp only); omega, (hkc.asleep hon').2.2⟩
      same := fun h => by dsimp only at h; omega
      scK := fun h => by dsimp only at h; omega
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun _ _ => by
        simp only [upd_apply]
        refine ⟨hch, hgv, ⟨(s.cpu k).l "o" - 1, by omega⟩, ?_⟩
        show s.g "on" ((s.cpu k).l "o" - 1 + 1) = _; rw [Nat.sub_add_cancel hoR.1]; exact hon
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun h => by dsimp only at h; omega
      oLe := fun h => by dsimp only at h; omega
      oRange := fun _ => by simp only [upd_apply]; exact hoR
      tWalk := fun h => by dsimp only at h; omega }
  -- 240: jmp 101 -> 101 (carries `standK`; `ch ≠ 0` by `chPos`)
  · have hch0 := (hI.cpu k).chPos (by omega)
    have hst := hkc.standK (by first | omega | (unfold hopOldP; omega)) hch0
    step_simp hp prog_eq; simp only [upd_same]
    exact {
      asleep := fun hon => ⟨by (try dsimp only); omega, by (try dsimp only); omega, (hkc.asleep hon).2.2⟩
      same := fun h => by dsimp only at h; omega
      scK := fun h => by dsimp only at h; omega
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun _ _ => hst
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun _ h => absurd h hch0
      oLe := fun h => by dsimp only at h; omega
      oRange := fun h => by dsimp only at h; omega
      tWalk := fun h => by dsimp only at h; omega }
  -- 242: assign ch (kc + 1) -> 243
  · step_simp hp prog_eq; simp only [upd_same]
    exact {
      asleep := fun hon => by simp only [upd_apply]; exact ⟨by (try dsimp only); omega, by (try dsimp only); omega, (hkc.asleep hon).2.2⟩
      same := fun h => by dsimp only at h; omega
      scK := fun h => by dsimp only at h; omega
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun h => by unfold hopOldP at h; dsimp only at h; omega
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun h => by dsimp only at h; omega
      oLe := fun h => by dsimp only at h; omega
      oRange := fun h => by dsimp only at h; omega
      tWalk := fun h => by dsimp only at h; omega }
  -- 247: br (st2 == 0) 251 -> 248 or 251 (uses `claimCpu_outside` when exiting!)
  · by_cases h0 : (s.cpu k).l "st2" = 0
    · step_simp hp prog_eq; simp only [upd_same, h0, beq_self_eq_true, ↓reduceIte]
      exact {
        asleep := fun hon => ⟨by (try dsimp only); omega, by (try dsimp only); omega, (hkc.asleep hon).2.2⟩
        same := fun h => by dsimp only at h; omega
        scK := fun h => by dsimp only at h; omega
        mlK := fun h => by dsimp only at h; omega
        e1K := fun h => by dsimp only at h; omega
        passK := fun h => by dsimp only at h; omega
        standK := fun h => by unfold hopOldP at h; dsimp only at h; omega
        xInit := fun h => by dsimp only at h; omega
        xOwn := fun h => by dsimp only at h; omega
        oLe := fun h => by dsimp only at h; omega
        oRange := fun h => by dsimp only at h; omega
        tWalk := fun h => by dsimp only at h; omega }
    · exact claimCpu_outside hn hI' hV' k (by step_simp hp prog_eq; simp [h0])
        (by step_simp hp prog_eq; simp [h0])
  -- 318: assign x l -> 319
  · have hz := hzw (by omega)
    revert hz; step_simp hp prog_eq; simp only [upd_same]; intro hz
    exact {
      asleep := fun hon => absurd hz hon
      same := fun h => by dsimp only at h; omega
      scK := fun h => by dsimp only at h; omega
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun h => by unfold hopOldP at h; dsimp only at h; omega
      xInit := fun _ => by simp [upd_apply]
      xOwn := fun h => by dsimp only at h; omega
      oLe := fun h => by dsimp only at h; omega
      oRange := fun h => by dsimp only at h; omega
      tWalk := fun h => by dsimp only at h; omega }
  -- 319: assign ch 0 -> 320
  · have hxi := hkc.xInit (by omega)
    have hz := hzw (by omega)
    revert hz; step_simp hp prog_eq; simp only [upd_same]; intro hz
    exact {
      asleep := fun hon => absurd hz hon
      same := fun h => by dsimp only at h; omega
      scK := fun h => by dsimp only at h; omega
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun _ hch => by simp [upd_apply] at hch
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun _ _ => by simp [upd_apply, hxi]
      oLe := fun h => by dsimp only at h; omega
      oRange := fun h => by dsimp only at h; omega
      tWalk := fun h => by dsimp only at h; omega }
  -- 321: load o owner[x] -> 322
  · have hz := hzw (by omega)
    revert hz; step_simp hp prog_eq; simp only [upd_same]; intro hz
    exact {
      asleep := fun hon => absurd hz hon
      same := fun h => by dsimp only at h; omega
      scK := fun h => by dsimp only at h; omega
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun _ hch => by simp only [upd_apply] at hch ⊢; exact hkc.standK (by unfold hopOldP; omega) hch
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun _ hch => by simp only [upd_apply] at hch ⊢; exact hkc.xOwn (by omega) hch
      oLe := fun _ => by simp only [upd_apply]; exact hK.gateB _
      oRange := fun h => by dsimp only at h; omega
      tWalk := fun h => by dsimp only at h; omega }
  -- 323: load o inh[x] -> 324
  · have hz := hzw (by omega)
    revert hz; step_simp hp prog_eq; simp only [upd_same]; intro hz
    exact {
      asleep := fun hon => absurd hz hon
      same := fun h => by dsimp only at h; omega
      scK := fun h => by dsimp only at h; omega
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun _ hch => by simp only [upd_apply] at hch ⊢; exact hkc.standK (by unfold hopOldP; omega) hch
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun _ hch => by simp only [upd_apply] at hch ⊢; exact hkc.xOwn (by omega) hch
      oLe := fun _ => by simp only [upd_apply]; exact hK.inhB _
      oRange := fun h => by dsimp only at h; omega
      tWalk := fun h => by dsimp only at h; omega }
  -- 325: br (o == 0) 332 -> 326 or 332
  · have hole := hkc.oLe (by omega)
    have hz := hzw (by omega)
    revert hz; step_simp hp prog_eq; simp only [upd_same]; intro hz
    by_cases ho0 : (s.cpu k).l "o" = 0
    · simp only [ho0, beq_self_eq_true, ↓reduceIte]
      exact {
        asleep := fun hon => absurd hz hon
        same := fun h => by dsimp only at h; omega
        scK := fun h => by dsimp only at h; omega
        mlK := fun h => by dsimp only at h; omega
        e1K := fun h => by dsimp only at h; omega
        passK := fun h => by dsimp only at h; omega
        standK := fun _ hch => hkc.standK (by unfold hopOldP; omega) hch
        xInit := fun h => by dsimp only at h; omega
        xOwn := fun _ hch => hkc.xOwn (by omega) hch
        oLe := fun h => by dsimp only at h; omega
        oRange := fun h => by dsimp only at h; omega
        tWalk := fun h => by dsimp only at h; omega }
    · simp only [ho0, beq_iff_eq, ↓reduceIte]
      exact {
        asleep := fun hon => absurd hz hon
        same := fun h => by dsimp only at h; omega
        scK := fun h => by dsimp only at h; omega
        mlK := fun h => by dsimp only at h; omega
        e1K := fun h => by dsimp only at h; omega
        passK := fun h => by dsimp only at h; omega
        standK := fun _ hch => hkc.standK (by unfold hopOldP; omega) hch
        xInit := fun h => by dsimp only at h; omega
        xOwn := fun _ hch => hkc.xOwn (by omega) hch
        oLe := fun h => by dsimp only at h; omega
        oRange := fun _ => ⟨by dsimp only; omega, hole⟩
        tWalk := fun h => by dsimp only at h; omega }
  -- 331: dead
  · exact absurd (by first | omega | (unfold hopOldP; omega)) (hI.cpu k).dead
  -- 346: assign t o -> 347
  · have hz := hzw (by omega)
    revert hz; step_simp hp prog_eq; simp only [upd_same]; intro hz
    exact {
      asleep := fun hon => absurd hz hon
      same := fun h => by dsimp only at h; omega
      scK := fun h => by dsimp only at h; omega
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun _ hch => by simp only [upd_apply] at hch ⊢; exact hkc.standK (by unfold hopOldP; omega) hch
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun _ hch => by simp only [upd_apply] at hch ⊢; exact hkc.xOwn (by omega) hch
      oLe := fun h => by dsimp only at h; omega
      oRange := fun _ => by simp only [upd_apply]; exact hkc.oRange (by omega)
      tWalk := fun _ => by simp [upd_apply] }
  -- 373: assign t i -> 374
  · have hz := hzw (by omega)
    revert hz; step_simp hp prog_eq; simp only [upd_same]; intro hz
    exact {
      asleep := fun hon => absurd hz hon
      same := fun h => by dsimp only at h; omega
      scK := fun h => by dsimp only at h; omega
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun _ hch => by simp only [upd_apply] at hch ⊢; exact hkc.standK (by unfold hopOldP; omega) hch
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun _ hch => by simp only [upd_apply] at hch ⊢; exact hkc.xOwn (by omega) hch
      oLe := fun h => by dsimp only at h; omega
      oRange := fun _ => by simp only [upd_apply]; exact hkc.oRange (by omega)
      tWalk := fun h => by dsimp only at h; omega }
  -- 375: assign t o -> 376
  · have hz := hzw (by omega)
    revert hz; step_simp hp prog_eq; simp only [upd_same]; intro hz
    exact {
      asleep := fun hon => absurd hz hon
      same := fun h => by dsimp only at h; omega
      scK := fun h => by dsimp only at h; omega
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun _ hch => by simp only [upd_apply] at hch ⊢; exact hkc.standK (by unfold hopOldP; omega) hch
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun _ hch => by simp only [upd_apply] at hch ⊢; exact hkc.xOwn (by omega) hch
      oLe := fun h => by dsimp only at h; omega
      oRange := fun _ => by simp only [upd_apply]; exact hkc.oRange (by omega)
      tWalk := fun _ => by simp [upd_apply] }
  -- 395: load e0 ep[o] -> 396
  · have hz := hzw (by omega)
    revert hz; step_simp hp prog_eq; simp only [upd_same]; intro hz
    exact {
      asleep := fun hon => absurd hz hon
      same := fun h => by dsimp only at h; omega
      scK := fun h => by dsimp only at h; omega
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun _ hch => by simp only [upd_apply] at hch ⊢; exact hkc.standK (by unfold hopOldP; omega) hch
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun _ hch => by simp only [upd_apply] at hch ⊢; exact hkc.xOwn (by omega) hch
      oLe := fun h => by dsimp only at h; omega
      oRange := fun _ => by simp only [upd_apply]; exact hkc.oRange (by omega)
      tWalk := fun h => by dsimp only at h; omega }
  -- 396: load l2 on[o] -> 397 (establishes `same`)
  · have hz := hzw (by omega)
    revert hz; step_simp hp prog_eq; simp only [upd_same]; intro hz
    exact {
      asleep := fun hon => absurd hz hon
      same := fun _ _ _ => by simp [upd_apply]
      scK := fun h => by dsimp only at h; omega
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun _ hch => by simp only [upd_apply] at hch ⊢; exact hkc.standK (by unfold hopOldP; omega) hch
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun _ hch => by simp only [upd_apply] at hch ⊢; exact hkc.xOwn (by omega) hch
      oLe := fun h => by dsimp only at h; omega
      oRange := fun _ => by simp only [upd_apply]; exact hkc.oRange (by omega)
      tWalk := fun h => by dsimp only at h; omega }
  -- 404: load sc tchain[o] -> 405 (establishes `scK`)
  · have hl2 := (hI.cpu k).l2Pos (by omega)
    have hoR := hkc.oRange (by omega)
    have hz := hzw (by omega)
    revert hz; step_simp hp prog_eq; simp only [upd_same]; intro hz
    exact {
      asleep := fun hon => absurd hz hon
      same := fun _ _ he => by
        simp only [upd_apply, String.reduceEq, ↓reduceIte] at he ⊢
        rcases hkc.same (by omega) hl2 he with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · refine Or.inr ⟨h1, fun j ej => ?_⟩
          by_cases ejk : j = k
          · subst ejk; simp only [↓reduceIte]; omega
          · simp only [ejk, ↓reduceIte]; exact h2 j ej
      scK := fun _ _ hon => by
        simp only [upd_apply] at hon ⊢
        let j : Fin n := ⟨(s.cpu k).l "o" - 1, by omega⟩
        have honj : s.g "on" ((s.cpu j).id + 1) = (s.cpu k).l "l2" := by
          rw [hI.ids j]; show s.g "on" ((s.cpu k).l "o" - 1 + 1) = _
          rw [Nat.sub_add_cancel hoR.1]; exact hon
        obtain ⟨hp1, hp2, hl⟩ := (hK.cpu j).asleep (by rw [honj]; exact hl2)
        rw [honj] at hl
        have htch := (hI.cpu j).tchK (by omega)
        rw [hI.ids j, ← hl] at htch
        simpa [j, Nat.sub_add_cancel hoR.1] using htch
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun h => by unfold hopOldP at h; dsimp only at h; omega
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun h => by dsimp only at h; omega
      oLe := fun h => by dsimp only at h; omega
      oRange := fun _ => by simp only [upd_apply]; exact hoR
      tWalk := fun h => by dsimp only at h; omega }
  -- 408: assign ch sc -> 409
  · have hl2 := (hI.cpu k).l2Pos (by omega)
    have hz := hzw (by omega)
    revert hz; step_simp hp prog_eq; simp only [upd_same]; intro hz
    exact {
      asleep := fun hon => absurd hz hon
      same := fun _ _ he => by
        simp only [upd_apply, String.reduceEq, ↓reduceIte] at he ⊢
        rcases hkc.same (by omega) hl2 he with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · refine Or.inr ⟨h1, fun j ej => ?_⟩
          by_cases ejk : j = k
          · subst ejk; simp only [↓reduceIte]; omega
          · simp only [ejk, ↓reduceIte]; exact h2 j ej
      scK := fun _ he hon => by simp only [upd_apply] at he hon ⊢; exact hkc.scK (by omega) he hon
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun h => by unfold hopOldP at h; dsimp only at h; omega
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun h => by dsimp only at h; omega
      oLe := fun h => by dsimp only at h; omega
      oRange := fun _ => by simp only [upd_apply]; exact hkc.oRange (by omega)
      tWalk := fun h => by dsimp only at h; omega }
  -- 410: assign ch 0 -> 411
  · have hl2 := (hI.cpu k).l2Pos (by omega)
    have hz := hzw (by omega)
    revert hz; step_simp hp prog_eq; simp only [upd_same]; intro hz
    exact {
      asleep := fun hon => absurd hz hon
      same := fun _ _ he => by
        simp only [upd_apply, String.reduceEq, ↓reduceIte] at he ⊢
        rcases hkc.same (by omega) hl2 he with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · refine Or.inr ⟨h1, fun j ej => ?_⟩
          by_cases ejk : j = k
          · subst ejk; simp only [↓reduceIte]; omega
          · simp only [ejk, ↓reduceIte]; exact h2 j ej
      scK := fun _ he hon => by simp only [upd_apply] at he hon ⊢; exact hkc.scK (by omega) he hon
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun h => by unfold hopOldP at h; dsimp only at h; omega
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun h => by dsimp only at h; omega
      oLe := fun h => by dsimp only at h; omega
      oRange := fun _ => by simp only [upd_apply]; exact hkc.oRange (by omega)
      tWalk := fun h => by dsimp only at h; omega }
  -- 421: load ml on[o] -> 422 (establishes `mlK`)
  · have hl2 := (hI.cpu k).l2Pos (by omega)
    have hoR := hkc.oRange (by omega)
    have hchsc := (hI.cpu k).chSc (by omega) ((hI.cpu k).chPos (by omega))
    have hz := hzw (by omega)
    revert hz; step_simp hp prog_eq; simp only [upd_same]; intro hz
    exact {
      asleep := fun hon => absurd hz hon
      same := fun _ _ he => by
        simp only [upd_apply, String.reduceEq, ↓reduceIte] at he ⊢
        rcases hkc.same (by omega) hl2 he with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · refine Or.inr ⟨h1, fun j ej => ?_⟩
          by_cases ejk : j = k
          · subst ejk; simp only [↓reduceIte]; omega
          · simp only [ejk, ↓reduceIte]; exact h2 j ej
      scK := fun _ he hon => by simp only [upd_apply] at he hon ⊢; exact hkc.scK (by omega) he hon
      mlK := fun _ hon he => by
        simp only [upd_apply] at hon he ⊢
        have hsc := hkc.scK (by omega) he hon
        let j : Fin n := ⟨(s.cpu k).l "o" - 1, by omega⟩
        have honj : s.g "on" (j.val + 1) = (s.cpu k).l "l2" := by
          show s.g "on" ((s.cpu k).l "o" - 1 + 1) = _; rw [Nat.sub_add_cancel hoR.1]; exact hon
        exact ⟨hon, hchsc.trans hsc, (enrolled_live hI hK honj hl2).1⟩
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun h => by unfold hopOldP at h; dsimp only at h; omega
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun h => by dsimp only at h; omega
      oLe := fun h => by dsimp only at h; omega
      oRange := fun _ => by simp only [upd_apply]; exact hoR
      tWalk := fun h => by dsimp only at h; omega }
  -- 422: load e1 ep[o] -> 423 (establishes `e1K`)
  · have hl2 := (hI.cpu k).l2Pos (by omega)
    have hz := hzw (by omega)
    revert hz; step_simp hp prog_eq; simp only [upd_same]; intro hz
    exact {
      asleep := fun hon => absurd hz hon
      same := fun _ _ he => by
        simp only [upd_apply, String.reduceEq, ↓reduceIte] at he ⊢
        rcases hkc.same (by omega) hl2 he with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · refine Or.inr ⟨h1, fun j ej => ?_⟩
          by_cases ejk : j = k
          · subst ejk; simp only [↓reduceIte]; omega
          · simp only [ejk, ↓reduceIte]; exact h2 j ej
      scK := fun _ he hon => by simp only [upd_apply] at he hon ⊢; exact hkc.scK (by omega) he hon
      mlK := fun h => by dsimp only at h; omega
      e1K := fun _ hml he1 => by simp only [upd_apply] at hml he1 ⊢; exact hkc.mlK (by omega) hml he1
      passK := fun h => by dsimp only at h; omega
      standK := fun h => by unfold hopOldP at h; dsimp only at h; omega
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun h => by dsimp only at h; omega
      oLe := fun h => by dsimp only at h; omega
      oRange := fun _ => by simp only [upd_apply]; exact hkc.oRange (by omega)
      tWalk := fun h => by dsimp only at h; omega }
  -- 423: br (e1 != e0 || ml != l2) 428 -> 424 or 428 (establishes `passK`)
  · have hz := hzw (by omega)
    revert hz; step_simp hp prog_eq; simp only [upd_same]; intro hz
    by_cases hfail : (s.cpu k).l "e1" ≠ (s.cpu k).l "e0" ∨ (s.cpu k).l "ml" ≠ (s.cpu k).l "l2"
    · have hb : (((s.cpu k).l "e1" != (s.cpu k).l "e0") ||
          ((s.cpu k).l "ml" != (s.cpu k).l "l2")) = true := by
        simp only [Bool.or_eq_true, bne_iff_ne]; exact hfail
      simp only [hb, ↓reduceIte]
      exact {
        asleep := fun hon => absurd hz hon
        same := fun h => by dsimp only at h; omega
        scK := fun h => by dsimp only at h; omega
        mlK := fun h => by dsimp only at h; omega
        e1K := fun h => by dsimp only at h; omega
        passK := fun h => by dsimp only at h; omega
        standK := fun h => by unfold hopOldP at h; dsimp only at h; omega
        xInit := fun h => by dsimp only at h; omega
        xOwn := fun h => by dsimp only at h; omega
        oLe := fun h => by dsimp only at h; omega
        oRange := fun _ => hkc.oRange (by omega)
        tWalk := fun h => by dsimp only at h; omega }
    · have hok : (s.cpu k).l "e1" = (s.cpu k).l "e0" ∧ (s.cpu k).l "ml" = (s.cpu k).l "l2" :=
        ⟨Classical.byContradiction fun h => hfail (Or.inl h),
         Classical.byContradiction fun h => hfail (Or.inr h)⟩
      have hb : (((s.cpu k).l "e1" != (s.cpu k).l "e0") ||
          ((s.cpu k).l "ml" != (s.cpu k).l "l2")) = false := by
        simp [hok.1, hok.2]
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact {
        asleep := fun hon => absurd hz hon
        same := fun h => by dsimp only at h; omega
        scK := fun h => by dsimp only at h; omega
        mlK := fun h => by dsimp only at h; omega
        e1K := fun h => by dsimp only at h; omega
        passK := fun _ => hkc.e1K (by omega) hok.2 hok.1
        standK := fun h => by unfold hopOldP at h; dsimp only at h; omega
        xInit := fun h => by dsimp only at h; omega
        xOwn := fun h => by dsimp only at h; omega
        oLe := fun h => by dsimp only at h; omega
        oRange := fun _ => hkc.oRange (by omega)
        tWalk := fun h => by dsimp only at h; omega }
  -- 427: dead
  · exact absurd (by first | omega | (unfold hopOldP; omega)) (hI.cpu k).dead
  -- 458: assign x l2 -> 459 (establishes `standK`)
  · obtain ⟨hon, hch, hgv⟩ := hkc.passK (by first | omega | (unfold hopOldP; omega))
    have hoR := hkc.oRange (by omega)
    have hz := hzw (by omega)
    revert hz; step_simp hp prog_eq; simp only [upd_same]; intro hz
    exact {
      asleep := fun hon' => absurd hz hon'
      same := fun h => by dsimp only at h; omega
      scK := fun h => by dsimp only at h; omega
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun _ _ => by
        simp only [upd_apply]
        refine ⟨hch, hgv, ⟨(s.cpu k).l "o" - 1, by omega⟩, ?_⟩
        show s.g "on" ((s.cpu k).l "o" - 1 + 1) = _; rw [Nat.sub_add_cancel hoR.1]; exact hon
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun h => by dsimp only at h; omega
      oLe := fun h => by dsimp only at h; omega
      oRange := fun _ => by simp only [upd_apply]; exact hoR
      tWalk := fun h => by dsimp only at h; omega }
  -- 459: jmp 320 -> 320 (carries `standK`; `ch ≠ 0` by `chPos`)
  · have hch0 := (hI.cpu k).chPos (by omega)
    have hst := hkc.standK (by first | omega | (unfold hopOldP; omega)) hch0
    have hz := hzw (by omega)
    revert hz; step_simp hp prog_eq; simp only [upd_same]; intro hz
    exact {
      asleep := fun hon => absurd hz hon
      same := fun h => by dsimp only at h; omega
      scK := fun h => by dsimp only at h; omega
      mlK := fun h => by dsimp only at h; omega
      e1K := fun h => by dsimp only at h; omega
      passK := fun h => by dsimp only at h; omega
      standK := fun _ _ => hst
      xInit := fun h => by dsimp only at h; omega
      xOwn := fun _ h => absurd h hch0
      oLe := fun h => by dsimp only at h; omega
      oRange := fun h => by dsimp only at h; omega
      tWalk := fun h => by dsimp only at h; omega }

theorem claim_step (hn : n ≤ MAX_CPUS) (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hR : Rel s s2) (hK : Claim s) (k : Fin n) (v : Nat) (hV' : View (step prog s k v)) :
    Claim (step prog s k v) where
  ownB := ownB_step hI hK k v
  gateB := gateB_step hI hT hR hK k v
  inhB := inhB_step hT hR hK k v
  cpu c := by
    by_cases e : c = k
    · subst e
      by_cases hlt : (s.cpu c).pc < 598
      · cases hc : cPcs.contains (s.cpu c).pc with
        | true =>
          exact claim_self_hand hn hI hT hR hK c v (inv_step hI c v) hV' hc
        | false =>
          obtain ⟨ins, hi, hk⟩ := allPcs_get tblC hlt hc
          rw [← progL.2] at hi
          simp only [Bool.or_eq_true] at hk
          rcases hk with hout | hfr
          · exact claim_self_out hn hI hV' hi hout
          · exact claim_self_frame hK hi hfr
      · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]
        exact hK.cpu c
    · exact claim_other hI hT hR hK k c v e

end Concurrency.GateLock2
