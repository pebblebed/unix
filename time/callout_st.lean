-- Copyright 2026 Pebblebed Management Company, LLC.
import time.callout_mem

/-!
# time/callout_st.lean

The callouts' step theorem at the stores that leave every list as it
was: the tick (4), the set's stores of its callout's fields, its
arming store and its link (106 to 117, 115), and the two disarming
stores, the timer thread's (60) and the cancel's (158). Each is
`Inv.store` with the storing CPU's facts and, of every other CPU,
that it does not read the word stored: the callout is the storer's
alone (the owner's claim, or popped, or on no list).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Time.Callout
open Model

variable {n : Nat} {s : Sys n}

/-! ## The cursor, the hint and the back links across a store -/

/-- The cursors and the hints across a store that changes those of one
list `q0`, where that list's cut is given anew. -/
theorem Inv.scan_upd {Q : Nat → List Nat} (h : Inv s Q) {k : Fin n} {g' : Store} {c' : Cpu} (q0 : Nat)
    (hid : c'.id = (s.cpu k).id)
    (hsc : ∀ q, q ≠ q0 → g' "cscan" q = s.g "cscan" q) (hmn : ∀ q, q ≠ q0 → g' "cmin" q = s.g "cmin" q)
    (hdl : ∀ c a, a ∈ Q c → g' "dl" a = s.g "dl" a)
    (hs : scanAt (s.cpu k) → scanAt c' ∨ (s.cpu k).id = q0)
    (hl : ∀ x, leaving (s.cpu k) x → leaving c' x)
    (h0 : (scanAt c' → c'.id ≠ q0) → (∀ j, j ≠ k → scanAt (s.cpu j) → (s.cpu j).id ≠ q0) →
      ∃ A B, Cut (Q q0) (g' "cscan" q0) A B ∧
        ∀ a ∈ A, HintOK g' q0 a ∨ leaving c' a ∨ ∃ j, j ≠ k ∧ leaving (s.cpu j) a)
    (q : Nat) (h1 : scanAt c' → c'.id ≠ q) (h2 : ∀ j, j ≠ k → scanAt (s.cpu j) → (s.cpu j).id ≠ q) :
    ∃ A B, Cut (Q q) (g' "cscan" q) A B ∧
      ∀ a ∈ A, HintOK g' q a ∨ leaving c' a ∨ ∃ j, j ≠ k ∧ leaving (s.cpu j) a := by
  by_cases hq : q = q0
  · subst hq; exact h0 h1 h2
  · obtain ⟨A, B, hcut, hA⟩ := h.scanG q (fun j hj => by
      by_cases hjk : j = k
      · subst hjk
        rcases hs hj with h3 | h3
        · rw [← hid]; exact h1 h3
        · rw [h3]; exact fun e => hq e.symm
      · exact h2 j hjk hj)
    refine ⟨A, B, by rw [hsc q hq]; exact hcut, fun a ha => ?_⟩
    rcases hA a ha with h3 | ⟨j, hj⟩
    · exact Or.inl (h3.congr (hmn q hq) (hdl q a (hcut.1 ▸ List.mem_append_left _ ha)))
    · by_cases hjk : j = k
      · subst hjk; exact Or.inr (Or.inl (hl a hj))
      · exact Or.inr (Or.inr ⟨j, hjk, hj⟩)

/-- A list cut at its head has nothing behind the cut. -/
theorem Inv.cut_head {Q : Nat → List Nat} (h : Inv s Q) {q : Nat} {A B : List Nat}
    (hcut : Cut (Q q) (s.g "chead" q) A B) : A = [] := by
  obtain ⟨hQ, hcu⟩ := hcut
  have hch := h.chain q
  have hnd := h.nodup q
  rw [hQ] at hch hnd
  cases A with
  | nil => rfl
  | cons a A =>
    exfalso
    have ha : s.g "chead" q = a := hch.head_eq
    cases B with
    | nil =>
      have := hch.mem_ne_zero (a := a) (by simp)
      simp only [head0] at hcu; omega
    | cons b B =>
      simp only [head0] at hcu
      have : a = b := ha.symm.trans hcu
      subst this
      simp at hnd

/-- The back links across a store of one of list `q0`'s, by a CPU
that is then inside a window on that list. -/
theorem Inv.prev_win {Q : Nat → List Nat} (h : Inv s Q) {k : Fin n} {c' : Cpu} {x v0 : Nat} (q0 : Nat)
    (hx : x ∈ Q q0) (hw' : prevWin c' ∧ lq c' = q0) (hw : prevWin (s.cpu k) → lq (s.cpu k) = q0) (q : Nat) :
    PrevOK (s.g.set "cprev" x v0) 0 (Q q) ∨ (prevWin c' ∧ lq c' = q) ∨
      ∃ j, j ≠ k ∧ prevWin (s.cpu j) ∧ lq (s.cpu j) = q := by
  by_cases hq : q = q0
  · subst hq; exact Or.inr (Or.inl hw')
  · rcases h.prev q with h1 | ⟨j, hj, hjq⟩
    · refine Or.inl (h1.congr (fun a ha => ?_))
      have : a ≠ x := fun e => hq (h.list_of ha (e ▸ hx))
      simp [Store.set_def, this]
    · by_cases hjk : j = k
      · subst hjk; exact absurd ((hw hj).symm.trans hjq).symm hq
      · exact Or.inr (Or.inr ⟨j, hjk, hj, hjq⟩)

/-- The store that mends the back link after an unlink. -/
theorem Inv.prev_fix {Q : Nat → List Nat} (h : Inv s Q) {k : Fin n} {c' : Cpu} {pv nx : Nat} (q0 : Nat)
    (hg : Gap s.g (Q q0) pv nx) (hnx : nx ≠ 0) (hw : prevWin (s.cpu k) → lq (s.cpu k) = q0) (q : Nat) :
    PrevOK (s.g.set "cprev" nx pv) 0 (Q q) ∨ (prevWin c' ∧ lq c' = q) ∨
      ∃ j, j ≠ k ∧ prevWin (s.cpu j) ∧ lq (s.cpu j) = q := by
  obtain ⟨A, B, hQ, hpv, hn, hcut⟩ := hg
  have hB : ∃ r, B = nx :: r := by
    cases B with
    | nil => exact absurd hn hnx
    | cons b r => exact ⟨r, by simp only [head0] at hn; rw [hn]⟩
  obtain ⟨r, rfl⟩ := hB
  have hx : nx ∈ Q q0 := by rw [hQ]; simp
  by_cases hq : q = q0
  · subst hq
    refine Or.inl ?_
    rw [hQ, hpv]
    exact hcut.fix (hQ ▸ h.nodup q)
  · rcases h.prev q with h1 | ⟨j, hj, hjq⟩
    · refine Or.inl (h1.congr (fun a ha => ?_))
      have : a ≠ nx := fun e => hq (h.list_of ha (e ▸ hx))
      simp [Store.set_def, this]
    · by_cases hjk : j = k
      · subst hjk; exact absurd ((hw hj).symm.trans hjq).symm hq
      · exact Or.inr (Or.inr ⟨j, hjk, hj, hjq⟩)

/-- The back links across a store of a callout's that is on no
list. -/
theorem Inv.prev_off {Q : Nat → List Nat} (h : Inv s Q) {k : Fin n} {c' : Cpu} {x v0 : Nat}
    (hx : ∀ q, x ∉ Q q) (hw : prevWin (s.cpu k) → prevWin c' ∧ lq c' = lq (s.cpu k)) (q : Nat) :
    PrevOK (s.g.set "cprev" x v0) 0 (Q q) ∨ (prevWin c' ∧ lq c' = q) ∨
      ∃ j, j ≠ k ∧ prevWin (s.cpu j) ∧ lq (s.cpu j) = q :=
  h.prev_same (k := k) (fun c a ha => by
    have : a ≠ x := fun e => hx c (e ▸ ha)
    simp [Store.set_def, this]) hw q

/-- A listed callout does not link to itself. -/
theorem Inv.next_ne {Q : Nat → List Nat} (h : Inv s Q) {q x : Nat} (hx : x ∈ Q q) :
    s.g "cnext" x ≠ x := by
  obtain ⟨A, B, hQ⟩ := List.append_of_mem hx
  have hch := h.chain q
  have hnd := h.nodup q
  rw [hQ] at hch hnd
  have hnx : s.g "cnext" x = head0 B := (chain_next hch : Nxt s.g x (head0 B))
  have hxB : x ∉ B := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  have hx0 : x ≠ 0 := hch.mem_ne_zero (by simp)
  rw [hnx]
  cases B with
  | nil => exact fun e => hx0 e.symm
  | cons b r => exact fun e => hxB (by simp [head0] at e; simp [e])

/-- The cut at a listed callout, moved past it. -/
theorem Inv.cut_next {Q : Nat → List Nat} (h : Inv s Q) {q x : Nat} {A B : List Nat}
    (hcut : Cut (Q q) x A B) (hx : x ≠ 0) :
    ∃ r, B = x :: r ∧ Cut (Q q) (s.g "cnext" x) (A ++ [x]) r := by
  obtain ⟨hQ, hcu⟩ := hcut
  cases B with
  | nil => exact absurd hcu hx
  | cons b r =>
    simp only [head0] at hcu
    subst hcu
    have hch := h.chain q
    rw [hQ] at hch
    exact ⟨r, rfl, by rw [hQ]; simp, (chain_next hch : Nxt s.g x (head0 r))⟩

/-- A cut whose cursor is null has the whole list behind it. -/
theorem Inv.cut_end {Q : Nat → List Nat} (h : Inv s Q) {q : Nat} {A B : List Nat}
    (hcut : Cut (Q q) 0 A B) : Q q = A := by
  obtain ⟨hQ, hcu⟩ := hcut
  cases B with
  | nil => simpa using hQ
  | cons b r =>
    exfalso
    have := (h.chain q).mem_ne_zero (a := b) (by rw [hQ]; simp)
    simp only [head0] at hcu; omega

theorem PrevOK.rehead {g : Store} {p x v0 : Nat} {r : List Nat} (h : PrevOK g p (x :: r)) (hx : x ∉ r) :
    PrevOK (g.set "cprev" x v0) v0 (x :: r) := by
  refine ⟨by simp [Store.set_def], h.2.congr (fun a ha => ?_)⟩
  have : a ≠ x := fun e => hx (e ▸ ha)
  simp [Store.set_def, this]

/-- A callout on the list whose lock `k` is inside: no other CPU's
fact reads its back link. -/
theorem Inv.listed_reads {Q : Nat → List Nat} (h : Inv s Q) {j k : Fin n} (hjk : j ≠ k)
    (hk : inCrit (s.cpu k)) {x : Nat} (hx : x ∈ Q (lq (s.cpu k))) :
    (x ∈ Q (s.cpu j).id → ¬ownSec (s.cpu j)) ∧
    (x = (s.cpu j).l "co" → 117 ≤ (s.cpu j).pc → ¬(s.cpu j).pc ≤ 121) ∧
    (x ∈ Q ((s.cpu j).l "cc") → ¬ccSec (s.cpu j)) := by
  refine ⟨fun hm hj => (h.listed_not_read hjk hk hx).1 hj hm, fun e h1 h2 => ?_,
    fun hm hj => (h.listed_not_read hjk hk hx).2 hj hm⟩
  subst e
  by_cases h117 : (s.cpu j).pc = 117
  · exact h.unlisted (h.setFresh j _ ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩ (by omega)).1 _ hx
  · exact ((h.cpu j).sOff (by omega)).2.2 _ hx

/-- The callout ahead of an unlink's gap is on the list. -/
theorem Gap.nx_mem {g : Store} {L : List Nat} {pv nx : Nat} (hg : Gap g L pv nx) (hnx : nx ≠ 0) : nx ∈ L := by
  obtain ⟨A, B, hQ, -, hn, -⟩ := hg
  cases B with
  | nil => exact absurd hn hnx
  | cons b r => simp only [head0] at hn; rw [hQ, hn]; simp

theorem st_4 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 4) :
    Inv (step prog s k v) Q := by
  cl_store hp
  cl_quiet hp
  cl_nolist
  cl_noscan hp
  case cpu => constructor <;> first | (intro hh; exfalso; dsimp only [popAt, scanAt] at hh; omega) | (dsimp only; omega)
  case oth =>
    intro j hjk
    refine Same.of_set ?_
    cl_reads
    exact fun e => h.id_ne hjk e.symm
  case armedOn =>
    refine h.armedOn_same (fun x => by simp [Store.set_def]) (fun x _ => by simp [Store.set_def]) ?_
    cl_roles hp

theorem st_29 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 29) :
    Inv (step prog s k v) Q := by
  have hme := (h.cpu k).me (by omega)
  have hck : inCrit (s.cpu k) := Or.inl ⟨by omega, by omega⟩
  have hlq : lq (s.cpu k) = (s.cpu k).l "me" := lq_me (Or.inl (by omega))
  have hscan := (h.cpu k).scan (by unfold scanAt; omega)
  have hhead := (h.cpu k).cuHead hp
  cl_store hp
  cl_quiet hp
  cl_nolist
  case prev => (refine h.prev_same (k := k) (fun c a _ => by simp [Store.set_def]) ?_; cl_role0 hp)
  case minLe =>
    intro q; simp only [Store.set_def]; split
    · exact Nat.le_refl _
    · exact h.minLe q
  case scanG =>
    refine h.scan_upd (k := k) ((s.cpu k).l "me") rfl (fun q hq => by simp [Store.set_def])
      (fun q hq => by simp [Store.set_def, hq]) (fun c a _ => by simp [Store.set_def])
      (fun _ => Or.inl (by simp [scanAt])) (by intro x; simp [leaving, hp]) (fun h1 _ => ?_)
    exact absurd hme.symm (h1 (by simp [scanAt]))
  case cpu =>
    cl_cpu0 hp
    case scan =>
      obtain ⟨A, B, hcut, -⟩ := hscan
      have hA0 : A = [] := h.cut_head (hhead ▸ hcut)
      subst hA0
      exact ⟨[], B, hcut, fun a ha => by simp at ha⟩
  case oth =>
    intro j hjk; refine Same.of_set ?_; cl_reads
    exact fun e hj => h.own_ne hjk hck hj (by rw [hlq, e])
  case armedOn =>
    refine h.armedOn_same (fun x => by simp [Store.set_def]) (fun x _ => by simp [Store.set_def]) ?_
    cl_roles hp

theorem st_41 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 41) :
    Inv (step prog s k v) Q := by
  have hmn := (h.cpu k).mn40 (by omega)
  have hlow := (h.cpu k).low41 hp
  have hme := (h.cpu k).me (by omega)
  have hmin := h.minLe (s.cpu k).id
  have hck : inCrit (s.cpu k) := Or.inl ⟨by omega, by omega⟩
  have hlq : lq (s.cpu k) = (s.cpu k).l "me" := lq_me (Or.inl (by omega))
  have hrd := (h.cpu k).rd (by omega)
  have hscan := (h.cpu k).scan (by unfold scanAt; omega)
  cl_store hp
  cl_quiet hp
  cl_nolist
  case prev => (refine h.prev_same (k := k) (fun c a _ => by simp [Store.set_def]) ?_; cl_role0 hp)
  case minLe =>
    intro q; simp only [Store.set_def]; split
    · omega
    · exact h.minLe q
  case scanG =>
    refine h.scan_upd (k := k) ((s.cpu k).l "me") rfl (fun q hq => by simp [Store.set_def])
      (fun q hq => by simp [Store.set_def, hq]) (fun c a _ => by simp [Store.set_def])
      (fun _ => Or.inl (by simp [scanAt])) (by intro x; simp [leaving, hp]) (fun h1 _ => ?_)
    exact absurd hme.symm (h1 (by simp [scanAt]))
  case cpu =>
    cl_cpu0 hp
    case scan =>
      obtain ⟨A, B, hcut, hA⟩ := hscan
      refine ⟨A, B, hcut, fun a ha => ?_⟩
      have := hA a ha
      unfold HintOK at this ⊢
      simp only [Store.set_def, String.reduceEq, false_and, ite_false, hme, and_self, ite_true]
      omega
    case hintCu =>
      unfold HintOK
      simp only [Store.set_def, String.reduceEq, false_and, ite_false, hme, and_self, ite_true]
      omega
  case oth =>
    intro j hjk; refine Same.of_set ?_; cl_reads
    exact fun e hj => h.own_ne hjk hck hj (by rw [hlq, e])
  case armedOn =>
    refine h.armedOn_same (fun x => by simp [Store.set_def]) (fun x _ => by simp [Store.set_def]) ?_
    cl_roles hp

theorem st_52 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 52) :
    Inv (step prog s k v) Q := by
  have hme := (h.cpu k).me (by omega)
  have hck : inCrit (s.cpu k) := Or.inl ⟨by omega, by omega⟩
  have hlq : lq (s.cpu k) = (s.cpu k).l "me" := lq_me (Or.inl (by omega))
  have hscan := (h.cpu k).scan (by unfold scanAt; omega)
  have hrc := (h.cpu k).rcCu (by omega)
  have hnx := (h.cpu k).pNx (by omega)
  have hon := (h.cpu k).rcOn (by omega)
  have hnz : (s.cpu k).l "cu" ≠ 0 := hrc ▸ (h.chain _).mem_ne_zero hon
  have hne := h.next_ne hon
  cl_store hp
  cl_quiet hp
  cl_nolist
  case prev => (refine h.prev_same (k := k) (fun c a _ => by simp [Store.set_def]) ?_; cl_role0 hp)
  case scanG =>
    refine h.scan_upd (k := k) ((s.cpu k).l "me") rfl (fun q hq => by simp [Store.set_def, hq])
      (fun q hq => by simp [Store.set_def]) (fun c a _ => by simp [Store.set_def])
      (fun _ => Or.inr hme.symm) (by intro x; simp [leaving, hp]) (fun _ _ => ?_)
    obtain ⟨A, B, hcut, hA⟩ := hscan
    obtain ⟨r, rfl, hcut'⟩ := h.cut_next hcut hnz
    refine ⟨A ++ [(s.cpu k).l "cu"], r, by simpa [Store.set_def, hme, hnx, hrc] using hcut', fun a ha => ?_⟩
    rcases List.mem_append.1 ha with h1 | h1
    · left; have := hA a h1
      unfold HintOK at this ⊢; simpa [Store.set_def, hme] using this
    · right; left; simp at h1; simp [leaving, h1, hrc]
  case cpu =>
    cl_cpu0 hp
  case oth =>
    intro j hjk; refine Same.of_set ?_; cl_reads
    exact ⟨fun e hj => h.own_ne hjk hck hj (by rw [hlq, e]), fun e hj => h.cc_ne hjk hck hj (by rw [hlq, e])⟩
  case armedOn =>
    refine h.armedOn_same (fun x => by simp [Store.set_def]) (fun x _ => by simp [Store.set_def]) ?_
    cl_roles hp

theorem st_58 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 58) :
    Inv (step prog s k v) Q := by
  have hme := (h.cpu k).me (by omega)
  have hck : inCrit (s.cpu k) := Or.inl ⟨by omega, by omega⟩
  have hlq : lq (s.cpu k) = (s.cpu k).l "me" := lq_me (Or.inl (by omega))
  have hgap := (h.cpu k).pGap (by omega)
  have hnz := (h.cpu k).pNxNZ hp
  have hon := hgap.nx_mem hnz
  cl_store hp
  cl_quiet hp
  cl_nolist
  case prev => exact h.prev_fix (k := k) (s.cpu k).id hgap hnz (fun _ => hlq.trans hme)
  case scanG =>
    refine h.scan_same (k := k) rfl (fun q => by simp [Store.set_def]) (fun q => by simp [Store.set_def])
      (fun c a _ => by simp [Store.set_def]) ?_ ?_
    · cl_role0 hp
    · cl_roles hp
  case cpu =>
    cl_cpu0 hp
  case oth =>
    intro j hjk; refine Same.of_set ?_; cl_reads
    exact h.listed_reads hjk hck (by rw [hlq, hme]; exact hon)
  case armedOn =>
    refine h.armedOn_same (fun x => by simp [Store.set_def]) (fun x _ => by simp [Store.set_def]) ?_
    cl_roles hp

theorem st_60 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 60) :
    Inv (step prog s k v) Q := by
  have hpk : popped (s.cpu k) ((s.cpu k).l "rc") := ⟨rfl, by unfold popAt; omega⟩
  obtain ⟨hun, hcc, ha1, -⟩ := (h.cpu k).pop hpk.2
  have ha1 := ha1 (by omega)
  cl_store hp
  cl_nolist
  cl_noscan hp
  case cpu => cl_cpu0 hp
  case mem =>
    exact h.mem_same (fun c a ha => by
      have : a ≠ (s.cpu k).l "rc" := fun e => hun c (e ▸ ha)
      simp [Store.set_def, this]) (fun c a _ => by simp [Store.set_def])
  case oth =>
    intro j hjk; refine Same.of_set ?_; cl_reads
    refine ⟨?_, ?_⟩
    · intro e h1
      have := ((h.cpu j).pop h1).2.1
      rw [← e, hcc] at this
      exact h.id_ne hjk this.symm
    · intro e
      have hne := fun hj => h.popped_co_ne hjk hpk (j := j) hj e.symm
      exact ⟨fun _ => hne (by omega), fun _ _ => hne (by omega), fun _ _ => hne (by omega)⟩
  case armed01 =>
    intro x; simp only [Store.set_def]; split
    · exact Or.inl rfl
    · exact h.armed01 x
  case arm0 =>
    intro x hx; left; simp only [Store.set_def]; split
    · rfl
    · exact hx
  case setk => intro x hs; simp [setting] at hs
  case cank => intro x hc; simp [cancelling] at hc
  case armedOn =>
    have hne : ∀ x, (s.g.set "armed" ((s.cpu k).l "rc") 0) "armed" x = 1 →
        x ≠ (s.cpu k).l "rc" ∧ s.g "armed" x = 1 := by
      intro x hx
      by_cases e : x = (s.cpu k).l "rc"
      · simp [Store.set_def, e] at hx
      · exact ⟨e, by simpa [Store.set_def, e] using hx⟩
    refine h.armedOn_of (fun x hx => Or.inl (hne x hx).2) (fun x _ => by simp [Store.set_def])
      (fun x hx hk => ?_) (fun _ _ hq => Or.inl hq)
    simp [offWin, hp] at hk
    exact absurd hk.symm (hne x hx).1

theorem st_66 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 66) :
    Inv (step prog s k v) Q := by
  have hme := (h.cpu k).me (by omega)
  have hck : inCrit (s.cpu k) := Or.inl ⟨by omega, by omega⟩
  have hlq : lq (s.cpu k) = (s.cpu k).l "me" := lq_me (Or.inl (by omega))
  have hscan := (h.cpu k).scan (by unfold scanAt; omega)
  cl_store hp
  cl_quiet hp
  cl_nolist
  case prev => (refine h.prev_same (k := k) (fun c a _ => by simp [Store.set_def]) ?_; cl_role0 hp)
  case scanG =>
    refine h.scan_upd (k := k) ((s.cpu k).l "me") rfl (fun q hq => by simp [Store.set_def, hq])
      (fun q hq => by simp [Store.set_def]) (fun c a _ => by simp [Store.set_def])
      (fun _ => Or.inr hme.symm) (by intro x; simp [leaving, hp]) (fun _ _ => ?_)
    obtain ⟨A, B, hcut, hA⟩ := hscan
    refine ⟨A, B, by simpa [Store.set_def, hme] using hcut, fun a ha => Or.inl ?_⟩
    have := hA a ha
    unfold HintOK at this ⊢; simpa [Store.set_def, hme] using this
  case cpu =>
    cl_cpu0 hp
    case sAll =>
      intro hcu0 a ha
      obtain ⟨A, B, hcut, hA⟩ := hscan
      rw [hcu0] at hcut
      have := hA a (h.cut_end hcut ▸ ha)
      unfold HintOK at this ⊢; simpa [Store.set_def] using this
  case oth =>
    intro j hjk; refine Same.of_set ?_; cl_reads
    exact ⟨fun e hj => h.own_ne hjk hck hj (by rw [hlq, e]), fun e hj => h.cc_ne hjk hck hj (by rw [hlq, e])⟩
  case armedOn =>
    refine h.armedOn_same (fun x => by simp [Store.set_def]) (fun x _ => by simp [Store.set_def]) ?_
    cl_roles hp

theorem st_106 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 106) :
    Inv (step prog s k v) Q := by
  have hsf := h.setFresh k ((s.cpu k).l "co") ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩ (by omega)
  have hun := h.unlisted hsf.1
  cl_store hp
  cl_quiet hp
  cl_nolist
  case prev => (refine h.prev_same (k := k) (fun c a _ => by simp [Store.set_def]) ?_; cl_role0 hp)
  case scanG =>
    refine h.scan_same (k := k) rfl (fun q => by simp [Store.set_def]) (fun q => by simp [Store.set_def])
      (fun c a ha => by
        have : a ≠ (s.cpu k).l "co" := fun e => hun c (e ▸ ha)
        simp [Store.set_def, this]) ?_ ?_
    · cl_role0 hp
    · cl_roles hp
  case cpu => refine (h.cpu k).after_set (by cl_reads; simp [hp, rcLive, popAt, ownSec]; exact hun _) ?_; cl_cpu hp
  case oth =>
    intro j hjk; refine Same.of_set ?_; cl_reads
    refine ⟨fun hm _ => hun _ hm, fun e hl => h.rc_ne j hl hun (hsf.2 j) e.symm, fun e h1 h2 => ?_⟩
    exact h.co_ne hjk (Or.inl ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩) (Or.inl ⟨by omega, by omega⟩) e.symm
  case armedOn =>
    refine h.armedOn_same (fun x => by simp [Store.set_def]) (fun x _ => by simp [Store.set_def]) ?_
    cl_roles hp

theorem st_107 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 107) :
    Inv (step prog s k v) Q := by
  cl_store hp
  cl_quiet hp
  cl_nolist
  cl_noscan hp
  case cpu => refine (h.cpu k).after_set (by cl_reads) ?_; cl_cpu hp
  case oth => intro j hjk; refine Same.of_set ?_; cl_reads
  case armedOn =>
    refine h.armedOn_same (fun x => by simp [Store.set_def]) (fun x _ => by simp [Store.set_def]) ?_
    cl_roles hp

theorem st_108 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 108) :
    Inv (step prog s k v) Q := by
  cl_store hp
  cl_quiet hp
  cl_nolist
  cl_noscan hp
  case cpu => refine (h.cpu k).after_set (by cl_reads) ?_; cl_cpu hp
  case oth => intro j hjk; refine Same.of_set ?_; cl_reads
  case armedOn =>
    refine h.armedOn_same (fun x => by simp [Store.set_def]) (fun x _ => by simp [Store.set_def]) ?_
    cl_roles hp

theorem st_109 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 109) :
    Inv (step prog s k v) Q := by
  have hsf := h.setFresh k ((s.cpu k).l "co") ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩ (by omega)
  have hun := h.unlisted hsf.1
  cl_store hp
  cl_quiet hp
  cl_nolist
  cl_noscan hp
  case cpu => refine (h.cpu k).after_set (by cl_reads; simp [hp, rcLive, popAt]) ?_; cl_cpu hp
  case mem =>
    exact h.mem_same (fun c a _ => by simp [Store.set_def]) (fun c a ha => by
        have : a ≠ (s.cpu k).l "co" := fun e => hun c (e ▸ ha)
        simp [Store.set_def, this])
  case oth =>
    intro j hjk; refine Same.of_set ?_; cl_reads
    refine ⟨fun e h1 => hsf.2 j ⟨e.symm, h1⟩, fun e => ?_⟩
    have := h.co_ne hjk (Or.inl ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩) (j := j) (x := (s.cpu k).l "co")
    exact ⟨fun h1 h2 => this (Or.inl ⟨by omega, by omega⟩) e.symm,
      fun h1 h2 => this (Or.inr ⟨by omega, by omega⟩) e.symm⟩
  case armedOn =>
    refine h.armedOn_same (fun x => by simp [Store.set_def]) (fun x hx => ?_) ?_
    · have : x ≠ (s.cpu k).l "co" := fun e => by rw [e] at hx; omega
      simp [Store.set_def, this]
    · cl_roles hp

theorem st_112 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 112) :
    Inv (step prog s k v) Q := by
  have hmn := (h.cpu k).sMn (by omega)
  have hlow := (h.cpu k).sLow hp
  have hme := (h.cpu k).me (by omega)
  have hmin := h.minLe (s.cpu k).id
  have hck : inCrit (s.cpu k) := Or.inr (Or.inl ⟨by omega, by omega⟩)
  have hlq : lq (s.cpu k) = (s.cpu k).l "me" := lq_me (Or.inl (by omega))
  have hsc := h.scan_ok k hck (by unfold scanAt; omega) (fun x => by unfold leaving; omega)
  cl_store hp
  cl_quiet hp
  cl_nolist
  case prev => (refine h.prev_same (k := k) (fun c a _ => by simp [Store.set_def]) ?_; cl_role0 hp)
  case minLe =>
    intro q; simp only [Store.set_def]; split
    · omega
    · exact h.minLe q
  case scanG =>
    refine h.scan_upd (k := k) ((s.cpu k).l "me") rfl (fun q hq => by simp [Store.set_def])
      (fun q hq => by simp [Store.set_def, hq]) (fun c a _ => by simp [Store.set_def])
      (by simp [scanAt, hp]) (by intro x; simp [leaving, hp]) (fun _ _ => ?_)
    obtain ⟨A, B, hcut, hA⟩ := hsc
    rw [hlq] at hcut hA
    refine ⟨A, B, by simpa [Store.set_def] using hcut, fun a ha => Or.inl ?_⟩
    have := hA a ha
    unfold HintOK at this ⊢
    simp only [Store.set_def, String.reduceEq, false_and, ite_false, and_self, ite_true]
    rw [hme] at this; omega
  case cpu => cl_cpu0 hp
  case oth =>
    intro j hjk; refine Same.of_set ?_; cl_reads
    exact fun e hj => h.own_ne hjk hck hj (by rw [hlq, e])
  case armedOn =>
    refine h.armedOn_same (fun x => by simp [Store.set_def]) (fun x _ => by simp [Store.set_def]) ?_
    cl_roles hp

theorem st_115 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 115) :
    Inv (step prog s k v) Q := by
  have hsf := h.setFresh k ((s.cpu k).l "co") ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩ (by omega)
  have hun := h.unlisted hsf.1
  cl_store hp
  cl_quiet hp
  cl_nolist
  cl_noscan hp
  case chain => exact h.chain_same (fun c => by simp [Store.set_def]) (fun c a ha => by
      have : a ≠ (s.cpu k).l "co" := fun e => hun c (e ▸ ha)
      simp [Store.set_def, this])
  case cpu =>
    refine (h.cpu k).after_set (by cl_reads; simp [hp, rcLive, popAt, ownSec, ccSec]; exact hun _) ?_
    intro hk'
    cl_fields_of hp hk'
    simp only [Store.set_def, String.reduceEq, false_and, ite_false] at sCu
    constructor <;> (try cl_clause_s) <;> (try cl_norm)
  case oth =>
    intro j hjk; refine Same.of_set ?_; cl_reads
    refine ⟨fun hm _ => hun _ hm, fun e h1 h2 => ?_, fun hm _ => hun _ hm⟩
    exact h.co_ne hjk (Or.inl ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩) (Or.inl ⟨by omega, by omega⟩) e.symm
  case armedOn =>
    refine h.armedOn_same (fun x => by simp [Store.set_def]) (fun x _ => by simp [Store.set_def]) ?_
    cl_roles hp

theorem st_116 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 116) :
    Inv (step prog s k v) Q := by
  have hsf := h.setFresh k ((s.cpu k).l "co") ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩ (by omega)
  have hun := h.unlisted hsf.1
  cl_store hp
  cl_quiet hp
  cl_nolist
  case prev => (refine h.prev_off hun ?_; cl_role0 hp)
  case scanG =>
    refine h.scan_same (k := k) rfl (fun q => by simp [Store.set_def]) (fun q => by simp [Store.set_def])
      (fun c a _ => by simp [Store.set_def]) ?_ ?_
    · cl_role0 hp
    · cl_roles hp
  case cpu => refine (h.cpu k).after_set (by cl_reads; simp [hp, rcLive, popAt, ownSec, ccSec]; exact hun _) ?_; cl_cpu hp
  case oth =>
    intro j hjk; refine Same.of_set ?_; cl_reads
    refine ⟨fun hm _ => hun _ hm, fun e h1 h2 => ?_, fun hm _ => hun _ hm⟩
    exact h.co_ne hjk (Or.inl ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩) (Or.inl ⟨by omega, by omega⟩) e.symm
  case armedOn =>
    refine h.armedOn_same (fun x => by simp [Store.set_def]) (fun x _ => by simp [Store.set_def]) ?_
    cl_roles hp

theorem st_117 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 117) :
    Inv (step prog s k v) Q := by
  have hsf := h.setFresh k ((s.cpu k).l "co") ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩ (by omega)
  have hun := h.unlisted hsf.1
  cl_store hp
  cl_nolist
  cl_noscan hp
  case cpu =>
    refine (h.cpu k).after_set (by cl_reads; simp [hp, rcLive, popAt]) ?_; cl_cpu hp
  case mem =>
    exact h.mem_same (fun c a ha => by
      have : a ≠ (s.cpu k).l "co" := fun e => hun c (e ▸ ha)
      simp [Store.set_def, this]) (fun c a _ => by simp [Store.set_def])
  case oth =>
    intro j hjk; refine Same.of_set ?_; cl_reads
    refine ⟨?_, ?_⟩
    · intro e h1; exact hsf.2 j ⟨e.symm, h1⟩
    · intro e; have := h.co_ne hjk (Or.inl ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩) (j := j); omega
  case armed01 =>
    intro x; simp only [Store.set_def]; split
    · exact Or.inr rfl
    · exact h.armed01 x
  case arm0 =>
    intro x hx
    by_cases e : x = (s.cpu k).l "co"
    · exact Or.inr (Or.inl ⟨e.symm, Or.inr ⟨by omega, by omega⟩⟩)
    · left; simp [Store.set_def, e]; exact hx
  case setk => intro x _ h117; simp at h117
  case cank => intro x hc; simp [cancelling] at hc
  case armedOn =>
    refine h.armedOn_of (fun x hx => ?_) (fun x _ => by simp [Store.set_def]) (fun x _ hk => ?_)
      (fun _ _ hq => Or.inl hq)
    · by_cases e : x = (s.cpu k).l "co"
      · right; simp [offWin, e]
      · left; simpa [Store.set_def, e] using hx
    · simp [offWin, hp] at hk

theorem st_119 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 119) :
    Inv (step prog s k v) Q := by
  have hme := (h.cpu k).me (by omega)
  have hck : inCrit (s.cpu k) := Or.inr (Or.inl ⟨by omega, by omega⟩)
  have hlq : lq (s.cpu k) = (s.cpu k).l "me" := lq_me (Or.inl (by omega))
  have hcu := (h.cpu k).sCu (by omega)
  have hnz := (h.cpu k).sCuNZ hp
  have hun := ((h.cpu k).sOff (by omega)).2.2
  have hon : (s.cpu k).l "cu" ∈ Q (s.cpu k).id := (h.chain _).head_mem (hcu ▸ hnz) |> fun m => by rw [hcu]; exact m
  have hpk := h.prev_ok k hck (by unfold prevWin; omega)
  rw [hlq, hme] at hpk
  have hne : (s.cpu k).l "cu" ≠ (s.cpu k).l "co" := fun e => hun _ (e ▸ hon)
  cl_store hp
  cl_quiet hp
  cl_nolist
  case prev =>
    refine h.prev_win (k := k) (s.cpu k).id hon ?_ (by simp [prevWin, hp])
    simp [prevWin, lq, hme]
  case scanG =>
    refine h.scan_same (k := k) rfl (fun q => by simp [Store.set_def]) (fun q => by simp [Store.set_def])
      (fun c a _ => by simp [Store.set_def]) ?_ ?_
    · cl_role0 hp
    · cl_roles hp
  case cpu =>
    cl_cpu0 hp
    case sP =>
      have hhd := (h.chain (s.cpu k).id).head_eq
      have hnd := h.nodup (s.cpu k).id
      revert hpk hhd hnd hon
      cases Q (s.cpu k).id with
      | nil => intro hon; simp at hon
      | cons b r =>
        intro _ hpk hhd hnd
        simp only [head0] at hhd
        have hb : (s.cpu k).l "cu" = b := hcu.trans hhd
        rw [hb]
        exact hpk.rehead (List.nodup_cons.1 hnd).1
  case oth =>
    intro j hjk; refine Same.of_set ?_; cl_reads
    exact h.listed_reads hjk hck (by rw [hlq, hme]; exact hon)
  case armedOn =>
    refine h.armedOn_same (fun x => by simp [Store.set_def]) (fun x _ => by simp [Store.set_def]) ?_
    cl_roles hp

theorem st_149 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 149) :
    Inv (step prog s k v) Q := by
  have hcc := (h.cpu k).cCc (by omega)
  have hck : inCrit (s.cpu k) := Or.inr (Or.inr ⟨by omega, by omega⟩)
  have hlq : lq (s.cpu k) = (s.cpu k).l "cc" := lq_cc (by omega) (by omega)
  have hsc := h.scan_ok k hck (by unfold scanAt; omega) (fun x => by unfold leaving; omega)
  have heq := (h.cpu k).cScEq hp
  have hnx := (h.cpu k).cNx (by omega)
  have hon := (h.cpu k).cOn (by omega)
  have hnz : (s.cpu k).l "co" ≠ 0 := (h.chain _).mem_ne_zero hon
  have hne := h.next_ne hon
  cl_store hp
  cl_quiet hp
  cl_nolist
  case prev => (refine h.prev_same (k := k) (fun c a _ => by simp [Store.set_def]) ?_; cl_role0 hp)
  case scanG =>
    refine h.scan_upd (k := k) ((s.cpu k).l "cc") rfl (fun q hq => by simp [Store.set_def, hq])
      (fun q hq => by simp [Store.set_def]) (fun c a _ => by simp [Store.set_def])
      (by simp [scanAt, hp]) (by intro x; simp [leaving, hp]) (fun _ _ => ?_)
    obtain ⟨A, B, hcut, hA⟩ := hsc
    rw [hlq, heq] at hcut; rw [hlq] at hA
    obtain ⟨r, rfl, hcut'⟩ := h.cut_next hcut hnz
    refine ⟨A ++ [(s.cpu k).l "co"], r, by simpa [Store.set_def, hnx] using hcut', fun a ha => ?_⟩
    rcases List.mem_append.1 ha with h1 | h1
    · left; have := hA a h1
      unfold HintOK at this ⊢; simpa [Store.set_def] using this
    · right; left; simp at h1; simp [leaving, h1]
  case cpu =>
    cl_cpu0 hp
  case oth =>
    intro j hjk; refine Same.of_set ?_; cl_reads
    exact ⟨fun e hj => h.own_ne hjk hck hj (by rw [hlq, e]), fun e hj => h.cc_ne hjk hck hj (by rw [hlq, e])⟩
  case armedOn =>
    refine h.armedOn_same (fun x => by simp [Store.set_def]) (fun x _ => by simp [Store.set_def]) ?_
    cl_roles hp

theorem st_156 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 156) :
    Inv (step prog s k v) Q := by
  have hck : inCrit (s.cpu k) := Or.inr (Or.inr ⟨by omega, by omega⟩)
  have hlq : lq (s.cpu k) = (s.cpu k).l "cc" := lq_cc (by omega) (by omega)
  have hgap := (h.cpu k).cGap (by omega)
  have hnz := (h.cpu k).cNxNZ hp
  have hon := hgap.nx_mem hnz
  have hun := (h.cpu k).cOff (by omega)
  cl_store hp
  cl_quiet hp
  cl_nolist
  case prev => exact h.prev_fix (k := k) ((s.cpu k).l "cc") hgap hnz (fun _ => hlq)
  case scanG =>
    refine h.scan_same (k := k) rfl (fun q => by simp [Store.set_def]) (fun q => by simp [Store.set_def])
      (fun c a _ => by simp [Store.set_def]) ?_ ?_
    · cl_role0 hp
    · cl_roles hp
  case cpu =>
    cl_cpu0 hp
  case oth =>
    intro j hjk; refine Same.of_set ?_; cl_reads
    exact h.listed_reads hjk hck (by rw [hlq]; exact hon)
  case armedOn =>
    refine h.armedOn_same (fun x => by simp [Store.set_def]) (fun x _ => by simp [Store.set_def]) ?_
    cl_roles hp

theorem st_158 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 158) :
    Inv (step prog s k v) Q := by
  have hun := (h.cpu k).cOff (Or.inr ⟨by omega, by omega⟩)
  have hcc := (h.cpu k).cCc (by omega)
  have hact : acting (s.cpu k) ((s.cpu k).l "co") := Or.inr ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
  have hnp := h.no_pop k ((s.cpu k).l "co") (Or.inr (Or.inr ⟨by omega, by omega⟩))
    ((lq_cc (by omega) (by omega)).trans hcc)
    ((h.cpu k).cArmed (by omega)) (by unfold popped popAt; omega)
  cl_store hp
  cl_nolist
  cl_noscan hp
  case cpu => cl_cpu0 hp
  case mem =>
    exact h.mem_same (fun c a ha => by
      have : a ≠ (s.cpu k).l "co" := fun e => hun c (e ▸ ha)
      simp [Store.set_def, this]) (fun c a _ => by simp [Store.set_def])
  case oth =>
    intro j hjk; refine Same.of_set ?_; cl_reads
    refine ⟨?_, ?_⟩
    · intro e h1; exact hnp j ⟨e.symm, h1⟩
    · intro e; have := h.co_ne hjk hact (j := j); omega
  case armed01 =>
    intro x; simp only [Store.set_def]; split
    · exact Or.inl rfl
    · exact h.armed01 x
  case arm0 =>
    intro x hx; left; simp only [Store.set_def]; split
    · rfl
    · exact hx
  case setk => intro x hs; simp [setting] at hs
  case cank =>
    intro x hc _
    have e : (s.cpu k).l "co" = x := hc.1
    subst e
    exact ⟨by simp [Store.set_def], hnp⟩
  case armedOn =>
    have hne : ∀ x, (s.g.set "armed" ((s.cpu k).l "co") 0) "armed" x = 1 →
        x ≠ (s.cpu k).l "co" ∧ s.g "armed" x = 1 := by
      intro x hx
      by_cases e : x = (s.cpu k).l "co"
      · simp [Store.set_def, e] at hx
      · exact ⟨e, by simpa [Store.set_def, e] using hx⟩
    refine h.armedOn_of (fun x hx => Or.inl (hne x hx).2) (fun x _ => by simp [Store.set_def])
      (fun x hx hk => ?_) (fun _ _ hq => Or.inl hq)
    simp [offWin, hp] at hk
    exact absurd hk.symm (hne x hx).1

end Time.Callout
