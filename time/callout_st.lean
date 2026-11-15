-- Copyright 2026 Pebblebed Management Company, LLC.
import time.callout_mem

/-!
# time/callout_st.lean

The callouts' step theorem at the stores that leave every list as it
was: the tick (4), the set's stores of its callout's fields, its
arming store and its link (79 to 83, 95), and the two disarming
stores, the timer thread's (41) and the cancel's (133). Each is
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

theorem st_4 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 4) :
    Inv (step prog s k v) Q := by
  cl_store hp
  cl_quiet hp
  cl_nolist
  case cpu => constructor <;> first | (intro hh; exfalso; dsimp only [popAt] at hh; omega) | (dsimp only; omega)
  case oth =>
    intro j hjk
    refine Same.of_set ?_
    cl_reads
    exact fun e => h.id_ne hjk e.symm
  case armedOn =>
    refine h.armedOn_same (fun x => by simp [Store.set_def]) (fun x _ => by simp [Store.set_def]) ?_
    cl_roles hp

theorem st_41 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 41) :
    Inv (step prog s k v) Q := by
  have hpk : popped (s.cpu k) ((s.cpu k).l "rc") := ⟨rfl, Or.inl ⟨by omega, by omega⟩⟩
  obtain ⟨hun, hcc, ha1, -⟩ := (h.cpu k).pop hpk.2
  have ha1 := ha1 hp
  cl_store hp
  cl_nolist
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

theorem st_79 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 79) :
    Inv (step prog s k v) Q := by
  have hsf := h.setFresh k ((s.cpu k).l "co") ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩ (by omega)
  have hun := h.unlisted hsf.1
  cl_store hp
  cl_quiet hp
  cl_nolist
  case cpu => refine (h.cpu k).after_set (by cl_reads; simp [hp, rcLive, popAt]) ?_; cl_cpu hp
  case sorted =>
    exact h.sorted_same (fun c a ha => by
      have : a ≠ (s.cpu k).l "co" := fun e => hun c (e ▸ ha)
      simp [Store.set_def, this])
  case oth =>
    intro j hjk; refine Same.of_set ?_; cl_reads
    refine ⟨?_, ?_, ?_⟩
    · intro e hl; exact h.rc_ne j hl hun (hsf.2 j) e.symm
    · intro hm; exact absurd hm (hun _)
    · intro e h1 h2; exact h.co_ne hjk (Or.inl ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩) (Or.inl ⟨by omega, by omega⟩) e.symm
  case armedOn =>
    refine h.armedOn_same (fun x => by simp [Store.set_def]) (fun x _ => by simp [Store.set_def]) ?_
    cl_roles hp

theorem st_80 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 80) :
    Inv (step prog s k v) Q := by
  cl_store hp
  cl_quiet hp
  cl_nolist
  case cpu => refine (h.cpu k).after_set (by cl_reads) ?_; cl_cpu hp
  case oth => intro j hjk; refine Same.of_set ?_; cl_reads
  case armedOn =>
    refine h.armedOn_same (fun x => by simp [Store.set_def]) (fun x _ => by simp [Store.set_def]) ?_
    cl_roles hp

theorem st_81 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 81) :
    Inv (step prog s k v) Q := by
  cl_store hp
  cl_quiet hp
  cl_nolist
  case cpu => refine (h.cpu k).after_set (by cl_reads) ?_; cl_cpu hp
  case oth => intro j hjk; refine Same.of_set ?_; cl_reads
  case armedOn =>
    refine h.armedOn_same (fun x => by simp [Store.set_def]) (fun x _ => by simp [Store.set_def]) ?_
    cl_roles hp

theorem st_82 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 82) :
    Inv (step prog s k v) Q := by
  have hsf := h.setFresh k ((s.cpu k).l "co") ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩ (by omega)
  have hun := h.unlisted hsf.1
  cl_store hp
  cl_quiet hp
  cl_nolist
  case cpu =>
    refine (h.cpu k).after_set (by cl_reads; simp [hp, rcLive, popAt]) ?_; cl_cpu hp
  case mem =>
    exact h.mem_same (fun c a _ => by simp [Store.set_def]) (fun c a ha => by
      have : a ≠ (s.cpu k).l "co" := fun e => hun c (e ▸ ha)
      simp [Store.set_def, this])
  case oth =>
    intro j hjk; refine Same.of_set ?_; cl_reads
    refine ⟨?_, ?_⟩
    · intro e h1; exact hsf.2 j ⟨e.symm, h1⟩
    · intro e; have := h.co_ne hjk (Or.inl ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩) (j := j); omega
  case armedOn =>
    refine h.armedOn_same (fun x => by simp [Store.set_def]) (fun x hx => ?_) ?_
    · have : x ≠ (s.cpu k).l "co" := fun e => by rw [e] at hx; omega
      simp [Store.set_def, this]
    · cl_roles hp

theorem st_83 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 83) :
    Inv (step prog s k v) Q := by
  have hsf := h.setFresh k ((s.cpu k).l "co") ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩ (by omega)
  have hun := h.unlisted hsf.1
  cl_store hp
  cl_nolist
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
  case setk => intro x _ h83; simp at h83
  case cank => intro x hc; simp [cancelling] at hc
  case armedOn =>
    refine h.armedOn_of (fun x hx => ?_) (fun x _ => by simp [Store.set_def]) (fun x _ hk => ?_)
      (fun _ _ hq => Or.inl hq)
    · by_cases e : x = (s.cpu k).l "co"
      · right; simp [offWin, e]
      · left; simpa [Store.set_def, e] using hx
    · simp [offWin, hp] at hk

theorem st_95 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 95) :
    Inv (step prog s k v) Q := by
  have hun := ((h.cpu k).sOff (by omega)).2.2
  cl_store hp
  cl_quiet hp
  cl_nolist
  case cpu =>
    refine (h.cpu k).after_set (by cl_reads; simp [hp, rcLive, popAt]) ?_; cl_cpu hp
  case chain =>
    exact h.chain_same (fun c => by simp [Store.set_def]) (fun c a ha => by
      have : a ≠ (s.cpu k).l "co" := fun e => hun c (e ▸ ha)
      simp [Store.set_def, this])
  case oth =>
    intro j hjk; refine Same.of_set ?_; cl_reads
    refine ⟨?_, ?_⟩
    · intro e h40
      exact h.rc_ne j (by unfold rcLive; omega) hun (by unfold popped popAt; omega) e.symm
    · intro e; have := h.co_ne hjk (Or.inl ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩) (j := j); omega
  case armedOn =>
    refine h.armedOn_same (fun x => by simp [Store.set_def]) (fun x _ => by simp [Store.set_def]) ?_
    cl_roles hp

theorem st_133 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 133) :
    Inv (step prog s k v) Q := by
  have hun := (h.cpu k).cOff (Or.inr hp)
  have hcc := (h.cpu k).cCc (by omega)
  have hact : acting (s.cpu k) ((s.cpu k).l "co") := Or.inr ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
  have hnp := h.no_pop k ((s.cpu k).l "co") (Or.inr (Or.inr ⟨by omega, by omega⟩))
    ((lq_cc (by omega) (by omega)).trans hcc)
    ((h.cpu k).cArmed (by omega) (by unfold cancelDone; omega)) (by unfold popped popAt; omega)
  cl_store hp
  cl_nolist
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
