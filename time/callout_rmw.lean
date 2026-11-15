-- Copyright 2026 Pebblebed Management Company, LLC.
import time.callout_ls

/-!
# time/callout_rmw.lean

The callouts' step theorem at the ten locked instructions: the core
lock's fetch-add of a ticket (23, 67, 115) and of the owner word (48,
100, 145), over time/callout_inv.lean's `LockInv.take` and
`LockInv.serve`; and the owner's claim, taken by compare-and-swap (61,
106) and given back by exchange (103, 149), over `Inv.cown_store`. The
claim is where two clauses of the invariant are used: a callout whose
claim word is 0 is unarmed and unpopped, so the set finds it so
(`setFresh`); and the cancel that has finished leaves it so
(`cancDone`), so 0 may be written.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Time.Callout
open Model

variable {n : Nat} {s : Sys n}

/-! ## The lock -/

theorem st_23 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 23) :
    Inv (step prog s k v) Q := by
  cl_step hp
  cl_goals0 hp
  cl_quiet hp
  cl_nolist
  case lock =>
    exact h.lock.take k _ _ (by simp [lq, hp]) (by simp [freshSv, hp]) (by simp [inCrit, hp]) (by simp)
  case cpu => refine (h.cpu k).after_set (by cl_reads) ?_; cl_cpug hp
  case oth => intro j hjk; refine Same.of_set ?_; cl_reads
  case armedOn =>
    refine h.armedOn_same (fun x => by simp [Store.set_def]) (fun x _ => by simp [Store.set_def]) ?_
    cl_roles hp

theorem st_67 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 67) :
    Inv (step prog s k v) Q := by
  cl_step hp
  cl_goals0 hp
  cl_quiet hp
  cl_nolist
  case lock =>
    exact h.lock.take k _ _ (by simp [lq, hp]) (by simp [freshSv, hp]) (by simp [inCrit, hp]) (by simp)
  case cpu => refine (h.cpu k).after_set (by cl_reads) ?_; cl_cpug hp
  case oth => intro j hjk; refine Same.of_set ?_; cl_reads
  case armedOn =>
    refine h.armedOn_same (fun x => by simp [Store.set_def]) (fun x _ => by simp [Store.set_def]) ?_
    cl_roles hp

theorem st_115 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 115) :
    Inv (step prog s k v) Q := by
  cl_step hp
  cl_goals0 hp
  cl_quiet hp
  cl_nolist
  case lock =>
    exact h.lock.take k _ _ (by simp [lq, hp]) (by simp [freshSv, hp]) (by simp [inCrit, hp]) (by simp)
  case cpu => refine (h.cpu k).after_set (by cl_reads) ?_; cl_cpug hp
  case oth => intro j hjk; refine Same.of_set ?_; cl_reads
  case armedOn =>
    refine h.armedOn_same (fun x => by simp [Store.set_def]) (fun x _ => by simp [Store.set_def]) ?_
    cl_roles hp

theorem st_48 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 48) :
    Inv (step prog s k v) Q := by
  cl_step hp
  cl_goals0 hp
  cl_quiet hp
  cl_nolist
  case lock =>
    exact h.lock.serve k _ _ (by simp [lq, hp]) (by simp [inCrit, hp]) (by simp [holding, hp])
  case cpu => refine (h.cpu k).after_set (by cl_reads) ?_; cl_cpug hp
  case oth => intro j hjk; refine Same.of_set ?_; cl_reads
  case armedOn =>
    refine h.armedOn_same (fun x => by simp [Store.set_def]) (fun x _ => by simp [Store.set_def]) ?_
    cl_roles hp

theorem st_100 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 100) :
    Inv (step prog s k v) Q := by
  cl_step hp
  cl_goals0 hp
  cl_quiet hp
  cl_nolist
  case lock =>
    exact h.lock.serve k _ _ (by simp [lq, hp]) (by simp [inCrit, hp]) (by simp [holding, hp])
  case cpu => refine (h.cpu k).after_set (by cl_reads) ?_; cl_cpug hp
  case oth => intro j hjk; refine Same.of_set ?_; cl_reads
  case armedOn =>
    refine h.armedOn_same (fun x => by simp [Store.set_def]) (fun x _ => by simp [Store.set_def]) ?_
    cl_roles hp

theorem st_145 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 145) :
    Inv (step prog s k v) Q := by
  cl_step hp
  cl_goals0 hp
  cl_quiet hp
  cl_nolist
  case lock =>
    exact h.lock.serve k _ _ (by simp [lq, hp]) (by simp [inCrit, hp]) (by simp [holding, hp])
  case cpu => refine (h.cpu k).after_set (by cl_reads) ?_; cl_cpug hp
  case oth => intro j hjk; refine Same.of_set ?_; cl_reads
  case armedOn =>
    refine h.armedOn_same (fun x => by simp [Store.set_def]) (fun x _ => by simp [Store.set_def]) ?_
    cl_roles hp

/-! ## The running word

`crun[me]` is the timer thread's own: named under the lock after the
disarm (42), cleared after the function (53). No other CPU's fact
reads it, the ids being distinct. -/

theorem st_42 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 42) :
    Inv (step prog s k v) Q := by
  have hme := (h.cpu k).me (Or.inl ⟨by omega, by omega⟩)
  cl_store hp
  cl_quiet hp
  cl_nolist
  case cpu => cl_cpu0 hp
  case oth =>
    intro j hjk; refine Same.of_set ?_; cl_reads
    rw [hme]; exact fun e => h.id_ne hjk e.symm
  case armedOn =>
    refine h.armedOn_same (fun x => by simp [Store.set_def]) (fun x _ => by simp [Store.set_def]) ?_
    cl_roles hp

theorem st_53 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 53) :
    Inv (step prog s k v) Q := by
  have hme := (h.cpu k).me (Or.inl ⟨by omega, by omega⟩)
  cl_store hp
  cl_quiet hp
  cl_nolist
  case cpu => cl_cpu0 hp
  case oth =>
    intro j hjk; refine Same.of_set ?_; cl_reads
    rw [hme]; exact fun e => h.id_ne hjk e.symm
  case armedOn =>
    refine h.armedOn_same (fun x => by simp [Store.set_def]) (fun x _ => by simp [Store.set_def]) ?_
    cl_roles hp

/-! ## The claim -/

/-- The step of a CPU `k` that writes `v0` to the claim word of `x0`
and nothing else. -/
theorem Inv.cown_store {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (c' : Cpu) (x0 v0 : Nat)
    (hid : c'.id = (s.cpu k).id)
    (hcpu : CpuOK s.g Q c')
    (hlk : LockCpu (s.g "cl_owner" (lq c')) (s.g "cl_next" (lq c')) c')
    (hhold : holding c' → holding (s.cpu k) ∧ c'.l "tk" = (s.cpu k).l "tk" ∧ lq c' = lq (s.cpu k))
    (hpop : ∀ x, popped c' x → popped (s.cpu k) x)
    (hoff : ∀ x, offWin (s.cpu k) x → offWin c' x)
    (hv : v0 = 0 ∨ v0 = 1 ∨ v0 = 2)
    (hactne : ∀ x, x ≠ x0 → (acting c' x ↔ acting (s.cpu k) x))
    (hothers : ∀ j, j ≠ k → ¬ acting (s.cpu j) x0)
    (hv2 : v0 = 2 ↔ acting c' x0)
    (hfree : v0 = 0 → s.g "armed" x0 = 0 ∧ ∀ j, ¬ popped (s.cpu j) x0)
    (hset : ∀ x, setting c' x → c'.pc ≤ 83 → s.g "armed" x = 0 ∧ ∀ j, ¬ popped (s.cpu j) x)
    (hcan : ∀ x, cancelling c' x → cancelDone c' →
      s.g "armed" x = 0 ∧ ∀ j, ¬ popped (s.cpu j) x) :
    Inv ({ s with g := s.g.set "cown" x0 v0, cpu := upd s.cpu k c' } : Sys n) Q := by
  have hw : ∀ w, w ≠ "cown" → ∀ x, (s.g.set "cown" x0 v0) w x = s.g w x := by
    intro w hne x; simp [Store.set_def, hne]
  have hsame : ∀ c : Cpu, Same s.g (s.g.set "cown" x0 v0) Q Q c := fun c =>
    Same.of_set (by simp [reads])
  have hpop' : ∀ j x, popped (upd s.cpu k c' j) x → popped (s.cpu j) x := by
    intro j x hj
    by_cases hjk : j = k
    · subst hjk; simp only [upd_same] at hj; exact hpop x hj
    · simpa [upd_ne _ _ _ _ hjk] using hj
  have hact' : ∀ j x, x ≠ x0 → (acting (upd s.cpu k c' j) x ↔ acting (s.cpu j) x) := by
    intro j x hx
    by_cases hjk : j = k
    · subst hjk; simp only [upd_same]; exact hactne x hx
    · simp [upd_ne _ _ _ _ hjk]
  have hx0 : ∀ j, acting (upd s.cpu k c' j) x0 → j = k := by
    intro j hj
    by_cases hjk : j = k
    · exact hjk
    · exact absurd (by simpa [upd_ne _ _ _ _ hjk] using hj) (hothers j hjk)
  refine
    { ids := fun c => ?_, lock := ?_, cpu := fun c => ?_, chain := fun c => ?_, nodup := h.nodup,
      sorted := fun c => ?_, mem := fun c x hx => ?_, armedOn := fun x hx => ?_,
      armed01 := fun x => ?_, claim := fun x => ?_, claimU := fun a b x ha hb => ?_,
      cown := fun x => ?_, free := fun x hx => ?_, setFresh := fun j x hj hp => ?_,
      cancDone := fun j x hj hd => ?_ }
  · show (upd s.cpu k c' c).id = c.val
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; rw [hid]; exact h.ids c
    · simp only [upd_ne _ _ _ _ hck]; exact h.ids c
  · exact h.lock.local k c' _ (fun q => hw _ (by decide) q) (fun q => hw _ (by decide) q) hlk hhold
  · show CpuOK (s.g.set "cown" x0 v0) Q (upd s.cpu k c' c)
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hcpu.frame (hsame _)
    · simp only [upd_ne _ _ _ _ hck]; exact (h.cpu c).frame (hsame _)
  · exact h.chain_same (fun c => hw _ (by decide) c) (fun c a _ => hw _ (by decide) a) c
  · exact h.sorted_same (fun c a _ => hw _ (by decide) a) c
  · exact h.mem_same (fun c a _ => hw _ (by decide) a) (fun c a _ => hw _ (by decide) a) c x hx
  · have hx' : s.g "armed" x = 1 := by rw [← hw "armed" (by decide) x]; exact hx
    show x ∈ Q ((s.g.set "cown" x0 v0) "ccpu" x) ∨ _
    rw [hw "ccpu" (by decide) x]
    rcases h.armedOn x hx' with hq | ⟨j, hj⟩
    · exact Or.inl hq
    · refine Or.inr ⟨j, ?_⟩
      show offWin (upd s.cpu k c' j) x
      by_cases hjk : j = k
      · subst hjk; simp only [upd_same]; exact hoff x hj
      · simpa [upd_ne _ _ _ _ hjk] using hj
  · show (s.g.set "cown" x0 v0) "armed" x = 0 ∨ (s.g.set "cown" x0 v0) "armed" x = 1
    rw [hw "armed" (by decide) x]; exact h.armed01 x
  · show (s.g.set "cown" x0 v0) "cown" x = 2 ↔ ∃ j, acting (upd s.cpu k c' j) x
    by_cases hx : x = x0
    · subst hx
      simp only [Store.set_def, and_self, ite_true]
      refine ⟨fun h2 => ⟨k, by simpa using hv2.1 h2⟩, fun ⟨j, hj⟩ => ?_⟩
      have := hx0 j hj; subst this
      exact hv2.2 (by simpa using hj)
    · simp only [Store.set_def, hx, and_false, ite_false]
      rw [h.claim x]
      exact ⟨fun ⟨j, hj⟩ => ⟨j, (hact' j x hx).2 hj⟩, fun ⟨j, hj⟩ => ⟨j, (hact' j x hx).1 hj⟩⟩
  · by_cases hx : x = x0
    · subst hx; exact (hx0 a ha).trans (hx0 b hb).symm
    · exact h.claimU a b x ((hact' a x hx).1 ha) ((hact' b x hx).1 hb)
  · show (s.g.set "cown" x0 v0) "cown" x = 0 ∨ (s.g.set "cown" x0 v0) "cown" x = 1 ∨
      (s.g.set "cown" x0 v0) "cown" x = 2
    by_cases hx : x = x0
    · subst hx; simp only [Store.set_def, and_self, ite_true]; exact hv
    · simp only [Store.set_def, hx, and_false, ite_false]; exact h.cown x
  · show (s.g.set "cown" x0 v0) "armed" x = 0 ∧ _
    rw [hw "armed" (by decide) x]
    have hx' : (s.g.set "cown" x0 v0) "cown" x = 0 := hx
    by_cases hxx : x = x0
    · subst hxx
      simp only [Store.set_def, and_self, ite_true] at hx'
      exact ⟨(hfree hx').1, fun j hj => (hfree hx').2 j (hpop' j x hj)⟩
    · simp only [Store.set_def, hxx, and_false, ite_false] at hx'
      exact ⟨(h.free x hx').1, fun j hj => (h.free x hx').2 j (hpop' j x hj)⟩
  · show (s.g.set "cown" x0 v0) "armed" x = 0 ∧ _
    rw [hw "armed" (by decide) x]
    have hj' : setting (upd s.cpu k c' j) x := hj
    have hp' : (upd s.cpu k c' j).pc ≤ 83 := hp
    by_cases hjk : j = k
    · subst hjk; simp only [upd_same] at hj' hp'
      exact ⟨(hset x hj' hp').1, fun i hi => (hset x hj' hp').2 i (hpop' i x hi)⟩
    · simp only [upd_ne _ _ _ _ hjk] at hj' hp'
      exact ⟨(h.setFresh j x hj' hp').1, fun i hi => (h.setFresh j x hj' hp').2 i (hpop' i x hi)⟩
  · show (s.g.set "cown" x0 v0) "armed" x = 0 ∧ _
    rw [hw "armed" (by decide) x]
    have hj' : cancelling (upd s.cpu k c' j) x := hj
    have hd' : cancelDone (upd s.cpu k c' j) := hd
    by_cases hjk : j = k
    · subst hjk; simp only [upd_same] at hj' hd'
      exact ⟨(hcan x hj' hd').1, fun i hi => (hcan x hj' hd').2 i (hpop' i x hi)⟩
    · simp only [upd_ne _ _ _ _ hjk] at hj' hd'
      exact ⟨(h.cancDone j x hj' hd').1, fun i hi => (h.cancDone j x hj' hd').2 i (hpop' i x hi)⟩

set_option hygiene false in
/-- A write of the claim word alone, as `Inv.cown_store`'s goals; the
storing CPU's facts, the lock's and the roles' are tried. -/
macro "cl_cown " hp:ident : tactic =>
  `(tactic| (refine Inv.cown_store h k _ _ _ rfl ?cpu ?lk ?hold ?pop ?off ?v ?actne ?others ?v2 ?free
               ?set ?can
             case' cpu => (cl_fields $hp; constructor <;> cl_clause)
             case' lk =>
               (have hl := h.lock.2.1 k
                simp only [LockCpu, holding, freshSv, inCrit, lq, $hp:ident, upd_apply] at hl ⊢
                simp at hl ⊢ <;> first | omega | exact hl | simp_all)
             case' hold => simp [holding, lq, $hp:ident, upd_apply]
             case' pop => cl_roles $hp
             case' off => cl_roles $hp
             case' v => simp
             case' actne =>
               (intro x hx; have hx' := Ne.symm hx
                simp [acting, setting, cancelling, $hp:ident, upd_apply, hx'])))

theorem st_61 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 61) :
    Inv (step prog s k v) Q := by
  cl_step hp
  by_cases h0 : s.g "cown" ((s.cpu k).l "co") = 0
  · simp only [h0, ite_true]
    cl_cown hp
    case others => intro j hjk hj; have := (h.claim _).2 ⟨j, hj⟩; omega
    case v2 => simp [acting, setting, upd_apply]
    case free => intro h2; omega
    case set =>
      intro x hs _
      have e : (s.cpu k).l "co" = x := hs.1
      subst e; exact h.free _ h0
    case can => intro x hc hd; simp [cancelDone] at hd
  · simp only [h0, ite_false]
    cl_rest hp

theorem st_106 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 106) :
    Inv (step prog s k v) Q := by
  cl_step hp
  by_cases h0 : s.g "cown" ((s.cpu k).l "co") = 1
  · simp only [h0, ite_true]
    cl_cown hp
    case others => intro j hjk hj; have := (h.claim _).2 ⟨j, hj⟩; omega
    case v2 => simp [acting, cancelling, upd_apply]
    case free => intro h2; omega
    case set => intro x hs; simp [setting] at hs
    case can => intro x hc hd; simp [cancelDone] at hd
  · simp only [h0, ite_false]
    cl_rest hp

theorem st_103 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 103) :
    Inv (step prog s k v) Q := by
  cl_step hp
  cl_cown hp
  case others =>
    intro j hjk hj
    exact hjk (h.claimU j k _ hj (Or.inl ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩))
  case v2 => simp [acting, setting, cancelling, upd_apply]
  case free => intro h2; omega
  case set => intro x hs; simp [setting] at hs
  case can => intro x hc; simp [cancelling] at hc

theorem st_149 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 149) :
    Inv (step prog s k v) Q := by
  cl_step hp
  cl_cown hp
  case others =>
    intro j hjk hj
    exact hjk (h.claimU j k _ hj (Or.inr ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩))
  case v2 => simp [acting, setting, cancelling, upd_apply]
  case free =>
    intro _
    exact h.cancDone k _ ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩ (Or.inr (Or.inl hp))
  case set => intro x hs; simp [setting] at hs
  case can => intro x hc; simp [cancelling] at hc
end Time.Callout
