-- Copyright 2026 Pebblebed Management Company, LLC.
import time.callout_mem

/-!
# time/callout_ls.lean

The callouts' step theorem at the five stores of a list: the timer
thread's pop (40), the set's link at the head (89) and behind a node
(91), the cancel's unlink at the head (119) and behind a node (121).
`insert_lists` and `unlink_lists` are the shared clauses of the lists
after one, over time/callout_list.lean's two chain lemmas; the lock
gives that no other CPU reads the list or the word stored
(`Same.of_setQ`, `lock_me_ne`, `lock_cc_ne`, `listed_not_read`).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Time.Callout
open Model

variable {n : Nat} {s : Sys n}

/-- The lists with list `i` replaced. -/
def setQ (Q : Nat → List Nat) (i : Nat) (L : List Nat) : Nat → List Nat :=
  fun q => if q = i then L else Q q

theorem setQ_same (Q : Nat → List Nat) (i : Nat) (L : List Nat) : setQ Q i L i = L := by
  simp [setQ]
theorem setQ_ne (Q : Nat → List Nat) {i q : Nat} (L : List Nat) (h : q ≠ i) : setQ Q i L q = Q q := by
  simp [setQ, h]

theorem nodup_mid {A B : List Nat} {x : Nat} :
    (A ++ x :: B).Nodup ↔ x ∉ A ++ B ∧ (A ++ B).Nodup := by
  simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons]
  constructor
  · rintro ⟨hA, ⟨hxB, hB⟩, hd⟩
    exact ⟨fun h => h.elim (fun ha => hd x ha x (Or.inl rfl) rfl) hxB, hA, hB,
      fun a ha b hb => hd a ha b (Or.inr hb)⟩
  · rintro ⟨hx, hA, hB, hd⟩
    exact ⟨hA, ⟨fun h => hx (Or.inr h), hB⟩, fun a ha b hb =>
      hb.elim (fun e e' => hx (Or.inl (e ▸ e' ▸ ha))) (hd a ha b)⟩

/-- Two lists share no callout. -/
theorem Inv.list_of {Q : Nat → List Nat} (h : Inv s Q) {x q q' : Nat} (hx : x ∈ Q q) (hx' : x ∈ Q q') :
    q = q' := (h.mem q x hx).2.symm.trans (h.mem q' x hx').2

/-- `Same` across a store that replaces list `i`. -/
theorem Same.of_setQ {g g' : Store} {Q : Nat → List Nat} {c : Cpu} {i : Nat} {L : List Nat}
    (h : ∀ w x, reads Q c w x → g' w x = g w x)
    (hme : (76 ≤ c.pc ∧ c.pc ≤ 92) → c.id ≠ i)
    (hcc : (113 ≤ c.pc ∧ c.pc ≤ 128) → c.l "cc" ≠ i)
    (hrc : (41 ≤ c.pc ∧ c.pc ≤ 43) → (∀ q, c.l "rc" ∉ Q q) → c.l "rc" ∉ L)
    (hco : ((76 ≤ c.pc ∧ c.pc ≤ 91) ∨ c.pc = 120 ∨ c.pc = 122) → (∀ q, c.l "co" ∉ Q q) →
      c.l "co" ∉ L) : Same g g' Q (setQ Q i L) c :=
  Same.of_reads h (fun hp => setQ_ne Q L (hme hp)) (fun hp => setQ_ne Q L (hcc hp))
    (fun hp hq q => by
      by_cases e : q = i
      · subst e; rw [setQ_same]; exact hrc hp hq
      · rw [setQ_ne Q L e]; exact hq q)
    (fun hp hq q => by
      by_cases e : q = i
      · subst e; rw [setQ_same]; exact hco hp hq
      · rw [setQ_ne Q L e]; exact hq q)

/-- The same, of one store. -/
theorem Same.of_setQ_set {g : Store} {Q : Nat → List Nat} {c : Cpu} {i : Nat} {L : List Nat}
    {w : String} {i0 v : Nat} (h : ¬ reads Q c w i0)
    (hme : (76 ≤ c.pc ∧ c.pc ≤ 92) → c.id ≠ i)
    (hcc : (113 ≤ c.pc ∧ c.pc ≤ 128) → c.l "cc" ≠ i)
    (hrc : (41 ≤ c.pc ∧ c.pc ≤ 43) → (∀ q, c.l "rc" ∉ Q q) → c.l "rc" ∉ L)
    (hco : ((76 ≤ c.pc ∧ c.pc ≤ 91) ∨ c.pc = 120 ∨ c.pc = 122) → (∀ q, c.l "co" ∉ Q q) →
      c.l "co" ∉ L) : Same g (g.set w i0 v) Q (setQ Q i L) c :=
  Same.of_setQ (fun w' x hr => by
    rw [Store.set_def]; split
    · rename_i e; exact absurd (e.1 ▸ e.2 ▸ hr) h
    · rfl) hme hcc hrc hco

/-- Another CPU inside a section whose lock is its own is not in `k`'s. -/
theorem Inv.lock_me_ne {Q : Nat → List Nat} (h : Inv s Q) {j k : Fin n} (hjk : j ≠ k)
    (hk : inCrit (s.cpu k))
    (hj : (29 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 45) ∨ (65 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 92)) :
    (s.cpu j).id ≠ lq (s.cpu k) := by
  have hc : inCrit (s.cpu j) := by unfold inCrit; omega
  have := h.lock_ne hjk hc hk
  rwa [lq_me (Or.inl (by omega)), (h.cpu j).me (by omega)] at this

/-- Another CPU inside a cancel's section is not in `k`'s. -/
theorem Inv.lock_cc_ne {Q : Nat → List Nat} (h : Inv s Q) {j k : Fin n} (hjk : j ≠ k)
    (hk : inCrit (s.cpu k)) (hj : 110 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 130) :
    (s.cpu j).l "cc" ≠ lq (s.cpu k) := by
  have := h.lock_ne hjk (Or.inr (Or.inr hj)) hk
  rwa [lq_cc (by omega) (by omega)] at this

/-- No other CPU reads the link of a callout on the list whose lock
`k` holds. -/
theorem Inv.listed_not_read {Q : Nat → List Nat} (h : Inv s Q) {j k : Fin n} (hjk : j ≠ k)
    (hk : inCrit (s.cpu k)) {x : Nat} (hx : x ∈ Q (lq (s.cpu k))) :
    ¬ reads Q (s.cpu j) "cnext" x := by
  simp only [reads, String.reduceEq, false_and, and_false, false_or, or_false, true_and, not_or,
    not_and]
  have hcj := h.cpu j
  refine ⟨fun e h40 => ?_, fun e => ?_⟩
  · rcases h.rc_mem j (by unfold rcLive; omega) with ⟨-, hm⟩ | hpj
    · exact h.lock_me_ne hjk hk (by omega) (h.list_of (e ▸ hm) hx)
    · have := hpj.2; omega
  · have key : ((s.cpu j).pc = 88 ∨ (s.cpu j).pc = 89 ∨ (s.cpu j).pc = 91 ∨ (s.cpu j).pc = 118 ∨
        (s.cpu j).pc = 119 ∨ (s.cpu j).pc = 121) → False := fun hp => by
      by_cases hset : (s.cpu j).pc ≤ 91
      · exact (hcj.sOff (by omega)).2.2 _ (e ▸ hx)
      · have hcc := hcj.cCc (by omega)
        have hon := h.on_list j ((s.cpu j).l "co") (Or.inr ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩)
          (Or.inr (Or.inr ⟨by omega, by omega⟩)) ((lq_cc (by omega) (by omega)).trans hcc)
          (hcj.cArmed (by omega) (by unfold cancelDone; omega)) (by unfold offWin; omega)
          (by unfold popped; omega)
        rw [← hcc] at hon
        exact h.lock_cc_ne hjk hk (by omega) (h.list_of hon (e ▸ hx))
    exact ⟨fun h1 => key (by omega), fun h1 => key (by omega), fun h1 => key (by omega),
      fun h1 => key (by omega), fun h1 => key (by omega), fun h1 => key (by omega)⟩

/-- The lists after an insert of `co` into list `i` between `A` and
`B`. -/
theorem Inv.insert_lists {Q : Nat → List Nat} (h : Inv s Q) {g' : Store} {i co : Nat}
    {A B : List Nat} (hQ : Q i = A ++ B) (hco : co ≠ 0) (hun : ∀ q, co ∉ Q q)
    (harm : ∀ x, g' "armed" x = s.g "armed" x) (hccpu : ∀ x, g' "ccpu" x = s.g "ccpu" x)
    (hdl : ∀ x, g' "dl" x = s.g "dl" x)
    (hmemco : s.g "armed" co = 1 ∧ s.g "ccpu" co = i)
    (hlink : g' "cnext" co = head0 B)
    (hhead : g' "chead" i = if A = [] then co else s.g "chead" i)
    (hheads : ∀ q, q ≠ i → g' "chead" q = s.g "chead" q)
    (hnx : ∀ a, a ≠ 0 → a ≠ last0 A → a ≠ co → g' "cnext" a = s.g "cnext" a)
    (hlast : A ≠ [] → g' "cnext" (last0 A) = co)
    (hA : ∀ a ∈ A, s.g "dl" a ≤ s.g "dl" co) (hB : B ≠ [] → s.g "dl" co ≤ s.g "dl" (head0 B)) :
    (∀ c, Chain (Nxt g') (g' "chead" c) (setQ Q i (A ++ co :: B) c)) ∧
    (∀ c, (setQ Q i (A ++ co :: B) c).Nodup) ∧
    (∀ c, SortedBy (g' "dl") (setQ Q i (A ++ co :: B) c)) ∧
    (∀ c x, x ∈ setQ Q i (A ++ co :: B) c → g' "armed" x = 1 ∧ g' "ccpu" x = c) := by
  have hnd : (A ++ B).Nodup := hQ ▸ h.nodup i
  have hcoAB : co ∉ A ++ B := hQ ▸ hun i
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c x hx => ?_⟩
  · by_cases e : c = i
    · subst e
      rw [setQ_same, hhead]
      refine chain_insert hco hlink (hQ ▸ h.chain c) hnd (fun a b ha hne hr => ?_) hlast
      have ha0 : a ≠ 0 := (h.chain c).mem_ne_zero (hQ ▸ ha)
      have hac : a ≠ co := fun e => hcoAB (e ▸ ha)
      unfold Nxt at hr ⊢; rw [hnx a ha0 hne hac]; exact hr
    · rw [setQ_ne Q _ e, hheads c e]
      refine (h.chain c).mono_on (fun a ha b hr => ?_)
      have ha0 : a ≠ 0 := (h.chain c).mem_ne_zero ha
      have hne : a ≠ last0 A := by
        intro e'
        by_cases hA0 : A = []
        · subst hA0; exact ha0 e'
        · exact e (h.list_of ha (hQ ▸ List.mem_append_left _ (e' ▸ last0_mem hA0)))
      have hac : a ≠ co := fun e' => hun c (e' ▸ ha)
      unfold Nxt at hr ⊢; rw [hnx a ha0 hne hac]; exact hr
  · by_cases e : c = i
    · subst e; rw [setQ_same]
      exact nodup_mid.2 ⟨hcoAB, hnd⟩
    · rw [setQ_ne Q _ e]; exact h.nodup c
  · have hd : g' "dl" = s.g "dl" := funext hdl
    rw [hd]
    by_cases e : c = i
    · subst e; rw [setQ_same]
      exact sorted_insert (hQ ▸ h.sorted c) hA hB
    · rw [setQ_ne Q _ e]; exact h.sorted c
  · rw [harm, hccpu]
    by_cases e : c = i
    · subst e; rw [setQ_same] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact h.mem c x (hQ ▸ List.mem_append_left _ hx)
      · rcases List.mem_cons.1 hx with hx | hx
        · subst hx; exact hmemco
        · exact h.mem c x (hQ ▸ List.mem_append_right _ hx)
    · rw [setQ_ne Q _ e] at hx; exact h.mem c x hx

/-- The lists after the unlink of `co` from list `i`, where it stood
between `A` and `B`; and `co` is on none. -/
theorem Inv.unlink_lists {Q : Nat → List Nat} (h : Inv s Q) {g' : Store} {i co : Nat}
    {A B : List Nat} (hQ : Q i = A ++ co :: B)
    (harm : ∀ x, g' "armed" x = s.g "armed" x) (hccpu : ∀ x, g' "ccpu" x = s.g "ccpu" x)
    (hdl : ∀ x, g' "dl" x = s.g "dl" x)
    (hhead : g' "chead" i = if A = [] then head0 B else s.g "chead" i)
    (hheads : ∀ q, q ≠ i → g' "chead" q = s.g "chead" q)
    (hnx : ∀ a, a ≠ 0 → a ≠ last0 A → g' "cnext" a = s.g "cnext" a)
    (hlast : A ≠ [] → g' "cnext" (last0 A) = head0 B) :
    (∀ c, Chain (Nxt g') (g' "chead" c) (setQ Q i (A ++ B) c)) ∧
    (∀ c, (setQ Q i (A ++ B) c).Nodup) ∧
    (∀ c, SortedBy (g' "dl") (setQ Q i (A ++ B) c)) ∧
    (∀ c x, x ∈ setQ Q i (A ++ B) c → g' "armed" x = 1 ∧ g' "ccpu" x = c) ∧
    (∀ q, co ∉ setQ Q i (A ++ B) q) := by
  have hnd : (A ++ co :: B).Nodup := hQ ▸ h.nodup i
  have hnd' : co ∉ A ++ B ∧ (A ++ B).Nodup := nodup_mid.1 hnd
  have hsub : ∀ x, x ∈ A ++ B → x ∈ Q i := by
    intro x hx; rw [hQ]
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
  have hcoi : co ∈ Q i := by rw [hQ]; simp
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c x hx => ?_, fun q => ?_⟩
  · by_cases e : c = i
    · subst e
      rw [setQ_same, hhead]
      refine chain_unlink (hQ ▸ h.chain c) hnd (fun a b ha hne hr => ?_) hlast
      have ha0 : a ≠ 0 := (h.chain c).mem_ne_zero (hQ ▸ ha)
      unfold Nxt at hr ⊢; rw [hnx a ha0 hne]; exact hr
    · rw [setQ_ne Q _ e, hheads c e]
      refine (h.chain c).mono_on (fun a ha b hr => ?_)
      have ha0 : a ≠ 0 := (h.chain c).mem_ne_zero ha
      have hne : a ≠ last0 A := by
        intro e'
        by_cases hA0 : A = []
        · subst hA0; exact ha0 e'
        · exact e (h.list_of ha (hQ ▸ List.mem_append_left _ (e' ▸ last0_mem hA0)))
      unfold Nxt at hr ⊢; rw [hnx a ha0 hne]; exact hr
  · by_cases e : c = i
    · subst e; rw [setQ_same]; exact hnd'.2
    · rw [setQ_ne Q _ e]; exact h.nodup c
  · have hd : g' "dl" = s.g "dl" := funext hdl
    rw [hd]
    by_cases e : c = i
    · subst e; rw [setQ_same]
      exact sorted_unlink (hQ ▸ h.sorted c)
    · rw [setQ_ne Q _ e]; exact h.sorted c
  · rw [harm, hccpu]
    by_cases e : c = i
    · subst e; rw [setQ_same] at hx; exact h.mem c x (hsub x hx)
    · rw [setQ_ne Q _ e] at hx; exact h.mem c x hx
  · by_cases e : q = i
    · subst e; rw [setQ_same]; exact hnd'.1
    · rw [setQ_ne Q _ e]; exact fun hm => e (h.list_of hm hcoi)

/-! ## A walk's two halves -/

theorem Inv.walk_nil {Q : Nat → List Nat} (h : Inv s Q) {i pv cu : Nat} {A B : List Nat}
    (hw : Walk (Q i) pv cu A B) (hpv : pv = 0) : A = [] := by
  by_cases hA : A = []
  · exact hA
  · exact absurd (hw.2.1.symm.trans hpv)
      ((h.chain i).mem_ne_zero (hw.1 ▸ List.mem_append_left _ (last0_mem hA)))

theorem Walk.ne_nil {L A B : List Nat} {pv cu : Nat} (hw : Walk L pv cu A B) (hpv : pv ≠ 0) :
    A ≠ [] := fun hA => hpv (by rw [hw.2.1, hA]; rfl)

theorem Walk.cons {L A B : List Nat} {pv cu : Nat} (hw : Walk L pv cu A B) (hcu : cu ≠ 0) :
    ∃ B', B = cu :: B' := by
  obtain ⟨-, -, hc⟩ := hw
  cases B with
  | nil => exact absurd hc hcu
  | cons b B' => exact ⟨B', by rw [hc]; rfl⟩

/-! ## The five stores -/

theorem st_40 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 40) :
    ∃ Q', Inv (step prog s k v) Q' := by
  have hc := h.cpu k
  have hme := hc.me (by omega)
  have hrcH := hc.rcHead (by omega)
  have hrcNZ := hc.rcNZ (by omega)
  have hnx := hc.nx hp
  have hcrit : inCrit (s.cpu k) := Or.inl ⟨by omega, by omega⟩
  have hlq : lq (s.cpu k) = (s.cpu k).id := (lq_me (Or.inl (by omega))).trans hme
  obtain ⟨h', L', hQ, hR, hC⟩ := (h.chain (s.cpu k).id).uncons (by rw [← hrcH]; exact hrcNZ)
  rw [← hrcH] at hQ hR
  have hB : (s.cpu k).l "nx" = head0 L' := hnx.trans (hR.trans hC.head_eq)
  have hQ' : Q (s.cpu k).id = [] ++ (s.cpu k).l "rc" :: L' := hQ
  obtain ⟨l1, l2, l3, l4, l5⟩ := h.unlink_lists
    (g' := s.g.set "chead" (s.cpu k).id ((s.cpu k).l "nx")) hQ'
    (fun x => by simp [Store.set_def]) (fun x => by simp [Store.set_def])
    (fun x => by simp [Store.set_def]) (by simp [Store.set_def, hB])
    (fun q hq => by simp [Store.set_def, hq]) (fun a _ _ => by simp [Store.set_def])
    (fun hA => absurd rfl hA)
  have hmemrc := h.mem (s.cpu k).id ((s.cpu k).l "rc") (by rw [hQ]; simp)
  refine ⟨setQ Q (s.cpu k).id ([] ++ L'), ?_⟩
  cl_step hp
  simp only [hme]
  cl_goals hp
  cl_quiet hp
  case chain => exact l1
  case nodup => exact l2
  case sorted => exact l3
  case mem => exact l4
  case cpu =>
    cl_cpu0 hp
  case oth =>
    intro j hjk
    refine Same.of_setQ_set ?_ ?_ ?_ ?_ ?_
    · cl_reads
      intro e h1 h2; exact h.lock_me_ne hjk hcrit (Or.inl ⟨by omega, by omega⟩) (hlq ▸ e.symm)
    · intro hj; exact hlq ▸ h.lock_me_ne hjk hcrit (by omega)
    · intro hj; exact hlq ▸ h.lock_cc_ne hjk hcrit (by omega)
    · intro _ hq hm; exact hq (s.cpu k).id (by rw [hQ]; exact List.mem_cons_of_mem _ hm)
    · intro _ hq hm; exact hq (s.cpu k).id (by rw [hQ]; exact List.mem_cons_of_mem _ hm)
  case armedOn =>
    refine h.armedOn_of (fun x hx => Or.inl (by simpa [Store.set_def] using hx))
      (fun x _ => by simp [Store.set_def]) (fun x _ hk => ?_) (fun x _ hq => ?_)
    · simp [offWin, hp] at hk
    · by_cases e : s.g "ccpu" x = (s.cpu k).id
      · rw [e, hQ] at hq
        rcases List.mem_cons.1 hq with hq | hq
        · right; simp [offWin, hq]
        · left; rw [e, setQ_same]; exact hq
      · left; rw [setQ_ne Q _ e]; exact hq

theorem st_119 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 119) :
    ∃ Q', Inv (step prog s k v) Q' := by
  have hc := h.cpu k
  have hco := hc.co (by omega)
  have hcu := hc.cFound (by omega)
  have hnx := hc.cNx (by omega)
  have hcrit : inCrit (s.cpu k) := Or.inr (Or.inr ⟨by omega, by omega⟩)
  have hlq : lq (s.cpu k) = (s.cpu k).l "cc" := lq_cc (by omega) (by omega)
  obtain ⟨A, B, hw, -⟩ := hc.cWalk (by omega) (by unfold cancelDone; omega)
  have hA := h.walk_nil hw (hc.cPvH hp)
  subst hA
  obtain ⟨B', hB⟩ := hw.cons (by rw [hcu]; omega)
  rw [hcu] at hB
  subst hB
  have hQ : Q ((s.cpu k).l "cc") = [] ++ (s.cpu k).l "co" :: B' := hw.1
  have hB : (s.cpu k).l "nx" = head0 B' :=
    hnx.trans ((hQ ▸ h.chain ((s.cpu k).l "cc")).last_link (A := [(s.cpu k).l "co"]) (by simp))
  obtain ⟨l1, l2, l3, l4, l5⟩ := h.unlink_lists
    (g' := s.g.set "chead" ((s.cpu k).l "cc") ((s.cpu k).l "nx")) hQ
    (fun x => by simp [Store.set_def]) (fun x => by simp [Store.set_def])
    (fun x => by simp [Store.set_def]) (by simp [Store.set_def, hB])
    (fun q hq => by simp [Store.set_def, hq]) (fun a _ _ => by simp [Store.set_def])
    (fun hA => absurd rfl hA)
  refine ⟨setQ Q ((s.cpu k).l "cc") ([] ++ B'), ?_⟩
  cl_store hp
  cl_quiet hp
  case chain => exact l1
  case nodup => exact l2
  case sorted => exact l3
  case mem => exact l4
  case cpu => cl_cpu0 hp
  case oth =>
    intro j hjk
    refine Same.of_setQ_set ?_ ?_ ?_ ?_ ?_
    · cl_reads
      intro e h1 h2; exact h.lock_me_ne hjk hcrit (Or.inl ⟨by omega, by omega⟩) (hlq ▸ e.symm)
    · intro hj; exact hlq ▸ h.lock_me_ne hjk hcrit (by omega)
    · intro hj; exact hlq ▸ h.lock_cc_ne hjk hcrit (by omega)
    · intro _ hq hm; exact hq _ (by rw [hQ]; exact List.mem_cons_of_mem _ hm)
    · intro _ hq hm; exact hq _ (by rw [hQ]; exact List.mem_cons_of_mem _ hm)
  case armedOn =>
    refine h.armedOn_of (fun x hx => Or.inl (by simpa [Store.set_def] using hx))
      (fun x _ => by simp [Store.set_def]) (fun x _ hk => ?_) (fun x _ hq => ?_)
    · simp [offWin, hp] at hk
    · by_cases e : s.g "ccpu" x = (s.cpu k).l "cc"
      · rw [e, hQ] at hq
        rcases List.mem_cons.1 hq with hq | hq
        · right; simp [offWin, hq]
        · left; rw [e, setQ_same]; exact hq
      · left; rw [setQ_ne Q _ e]; exact hq

theorem st_121 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 121) :
    ∃ Q', Inv (step prog s k v) Q' := by
  have hc := h.cpu k
  have hco := hc.co (by omega)
  have hcu := hc.cFound (by omega)
  have hnx := hc.cNx (by omega)
  have hcrit : inCrit (s.cpu k) := Or.inr (Or.inr ⟨by omega, by omega⟩)
  have hlq : lq (s.cpu k) = (s.cpu k).l "cc" := lq_cc (by omega) (by omega)
  obtain ⟨A, B, hw, -⟩ := hc.cWalk (by omega) (by unfold cancelDone; omega)
  have hA := hw.ne_nil (hc.cPvM hp)
  obtain ⟨B', hB⟩ := hw.cons (by rw [hcu]; omega)
  rw [hcu] at hB
  subst hB
  have hQ : Q ((s.cpu k).l "cc") = A ++ (s.cpu k).l "co" :: B' := hw.1
  have hpv : (s.cpu k).l "pv" = last0 A := hw.2.1
  have hpvm : (s.cpu k).l "pv" ∈ Q (lq (s.cpu k)) := by
    rw [hlq, hQ, hpv]; exact List.mem_append_left _ (last0_mem hA)
  have hB : (s.cpu k).l "nx" = head0 B' := by
    have hch := h.chain ((s.cpu k).l "cc")
    rw [hQ, List.append_cons] at hch
    have := hch.last_link (A := A ++ [(s.cpu k).l "co"]) (by simp)
    rw [last0_snoc] at this
    exact hnx.trans this
  obtain ⟨l1, l2, l3, l4, l5⟩ := h.unlink_lists
    (g' := s.g.set "cnext" ((s.cpu k).l "pv") ((s.cpu k).l "nx")) hQ
    (fun x => by simp [Store.set_def]) (fun x => by simp [Store.set_def])
    (fun x => by simp [Store.set_def]) (by simp [Store.set_def, hA])
    (fun q hq => by simp [Store.set_def]) (fun a _ hne => by simp [Store.set_def, hpv, hne])
    (fun _ => by simp [Store.set_def, hpv, hB])
  refine ⟨setQ Q ((s.cpu k).l "cc") (A ++ B'), ?_⟩
  cl_store hp
  cl_quiet hp
  case chain => exact l1
  case nodup => exact l2
  case sorted => exact l3
  case mem => exact l4
  case cpu => cl_cpu0 hp
  case oth =>
    intro j hjk
    refine Same.of_setQ_set (h.listed_not_read hjk hcrit hpvm) ?_ ?_ ?_ ?_
    · intro hj; exact hlq ▸ h.lock_me_ne hjk hcrit (by omega)
    · intro hj; exact hlq ▸ h.lock_cc_ne hjk hcrit (by omega)
    · intro _ hq hm
      refine hq ((s.cpu k).l "cc") ?_
      rw [hQ]
      rcases List.mem_append.1 hm with hm | hm
      · exact List.mem_append_left _ hm
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hm)
    · intro _ hq hm
      refine hq ((s.cpu k).l "cc") ?_
      rw [hQ]
      rcases List.mem_append.1 hm with hm | hm
      · exact List.mem_append_left _ hm
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hm)
  case armedOn =>
    refine h.armedOn_of (fun x hx => Or.inl (by simpa [Store.set_def] using hx))
      (fun x _ => by simp [Store.set_def]) (fun x _ hk => ?_) (fun x _ hq => ?_)
    · simp [offWin, hp] at hk
    · by_cases e : s.g "ccpu" x = (s.cpu k).l "cc"
      · rw [e, hQ] at hq
        rcases List.mem_append.1 hq with hq | hq
        · left; rw [e, setQ_same]; exact List.mem_append_left _ hq
        · rcases List.mem_cons.1 hq with hq | hq
          · right; simp [offWin, hq]
          · left; rw [e, setQ_same]; exact List.mem_append_right _ hq
      · left; rw [setQ_ne Q _ e]; exact hq

/-- The set's two links, what they share: `co` goes between the
walk's two halves, no other CPU reads that list, and every armed
callout is where it was or is `co`, now listed. -/
theorem Inv.link_pre {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n)
    (hp : (s.cpu k).pc = 89 ∨ (s.cpu k).pc = 91) :
    ∃ A B, Walk (Q (s.cpu k).id) ((s.cpu k).l "pv") ((s.cpu k).l "cu") A B ∧
      s.g "cnext" ((s.cpu k).l "co") = head0 B ∧
      (∀ a ∈ A, s.g "dl" a ≤ s.g "dl" ((s.cpu k).l "co")) ∧
      (B ≠ [] → s.g "dl" ((s.cpu k).l "co") ≤ s.g "dl" (head0 B)) ∧
      (∀ g' : Store, (∀ j, j ≠ k → ∀ w x, reads Q (s.cpu j) w x → g' w x = s.g w x) →
        ∀ j, j ≠ k →
          Same s.g g' Q (setQ Q (s.cpu k).id (A ++ (s.cpu k).l "co" :: B)) (s.cpu j)) ∧
      (∀ (g' : Store) (c' : Cpu), (∀ x, g' "armed" x = s.g "armed" x) →
        (∀ x, g' "ccpu" x = s.g "ccpu" x) → (∀ x, ¬ offWin c' x) → ∀ x, g' "armed" x = 1 →
        x ∈ setQ Q (s.cpu k).id (A ++ (s.cpu k).l "co" :: B) (g' "ccpu" x) ∨ offWin c' x ∨
          ∃ j, j ≠ k ∧ offWin (s.cpu j) x) := by
  have hc := h.cpu k
  have hme := hc.me (by omega)
  have hco := hc.co (by omega)
  have hdl := hc.sDl (by omega)
  have hlk := hc.sLink (by omega)
  obtain ⟨harm, hccpu, hun⟩ := hc.sOff (by omega)
  have hcrit : inCrit (s.cpu k) := Or.inr (Or.inl ⟨by omega, by omega⟩)
  have hlq : lq (s.cpu k) = (s.cpu k).id := (lq_me (Or.inl (by omega))).trans hme
  have hact : acting (s.cpu k) ((s.cpu k).l "co") := Or.inl ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
  obtain ⟨A, B, hw, hAd, hBd⟩ := hc.sWalk (by omega)
  have hQ : Q (s.cpu k).id = A ++ B := hw.1
  have hpv : (s.cpu k).l "pv" = last0 A := hw.2.1
  have hlinkB : s.g "cnext" ((s.cpu k).l "co") = head0 B := hlk.trans hw.2.2
  have hAd' : ∀ a ∈ A, s.g "dl" a ≤ s.g "dl" ((s.cpu k).l "co") := fun a ha => hdl ▸ hAd a ha
  have hBd' : B ≠ [] → s.g "dl" ((s.cpu k).l "co") ≤ s.g "dl" (head0 B) := fun hB => by
    have := (hBd (Or.inr (Or.inr (Or.inr ⟨by omega, hB⟩)))).2
    rw [hdl]; omega
  have hoth : ∀ g' : Store, (∀ j, j ≠ k → ∀ w x, reads Q (s.cpu j) w x → g' w x = s.g w x) →
      ∀ j, j ≠ k → Same s.g g' Q (setQ Q (s.cpu k).id (A ++ (s.cpu k).l "co" :: B)) (s.cpu j) := by
    intro g' hg j hjk
    have hsub : ∀ x, x ≠ (s.cpu k).l "co" → (∀ q, x ∉ Q q) → x ∉ A ++ (s.cpu k).l "co" :: B := by
      intro x hne hq hm
      refine hq (s.cpu k).id (hQ ▸ ?_)
      rcases List.mem_append.1 hm with hm | hm
      · exact List.mem_append_left _ hm
      · rcases List.mem_cons.1 hm with hm | hm
        · exact absurd hm hne
        · exact List.mem_append_right _ hm
    refine Same.of_setQ (hg j hjk) ?_ ?_ ?_ ?_
    · intro hj; exact hlq ▸ h.lock_me_ne hjk hcrit (by omega)
    · intro hj; exact hlq ▸ h.lock_cc_ne hjk hcrit (by omega)
    · intro hj hq
      exact hsub _ (fun e => h.popped_co_ne (Ne.symm hjk) (j := k) ⟨rfl, hj.1, hj.2⟩ (by omega) e.symm) hq
    · intro hj hq
      exact hsub _ (h.co_ne hjk hact (by omega)) hq
  have harmedOn : ∀ (g' : Store) (c' : Cpu), (∀ x, g' "armed" x = s.g "armed" x) →
      (∀ x, g' "ccpu" x = s.g "ccpu" x) → (∀ x, ¬ offWin c' x) → ∀ x, g' "armed" x = 1 →
      x ∈ setQ Q (s.cpu k).id (A ++ (s.cpu k).l "co" :: B) (g' "ccpu" x) ∨ offWin c' x ∨
        ∃ j, j ≠ k ∧ offWin (s.cpu j) x := by
    intro g' c' ha hcc hno
    refine h.armedOn_of (fun x hx => Or.inl (by rw [← ha]; exact hx)) (fun x _ => hcc x)
      (fun x _ hk => ?_) (fun x _ hq => ?_)
    · right
      have e : (s.cpu k).l "co" = x := by
        unfold offWin at hk; omega
      rw [← e, hccpu, setQ_same]; simp
    · left
      by_cases e : s.g "ccpu" x = (s.cpu k).id
      · rw [e, hQ] at hq; rw [e, setQ_same]
        rcases List.mem_append.1 hq with hq | hq
        · exact List.mem_append_left _ hq
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)
      · rw [setQ_ne Q _ e]; exact hq
  exact ⟨A, B, hw, hlinkB, hAd', hBd', hoth, harmedOn⟩

theorem st_89 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 89) :
    ∃ Q', Inv (step prog s k v) Q' := by
  have hc := h.cpu k
  have hme := hc.me (by omega)
  have hco := hc.co (by omega)
  obtain ⟨harm, hccpu, hun⟩ := hc.sOff (by omega)
  have hcrit : inCrit (s.cpu k) := Or.inr (Or.inl ⟨by omega, by omega⟩)
  have hlq : lq (s.cpu k) = (s.cpu k).id := (lq_me (Or.inl (by omega))).trans hme
  obtain ⟨A, B, hw, hlinkB, hAd', hBd', hoth, harmedOn⟩ := h.link_pre k (by omega)
  have hQ : Q (s.cpu k).id = A ++ B := hw.1
  have hpv : (s.cpu k).l "pv" = last0 A := hw.2.1
  refine ⟨setQ Q (s.cpu k).id (A ++ (s.cpu k).l "co" :: B), ?_⟩
  have hA := h.walk_nil hw (hc.sPvH hp)
  obtain ⟨l1, l2, l3, l4⟩ := h.insert_lists
    (g' := s.g.set "chead" (s.cpu k).id ((s.cpu k).l "co")) hQ (by omega) hun
    (fun x => by simp [Store.set_def]) (fun x => by simp [Store.set_def])
    (fun x => by simp [Store.set_def]) ⟨harm, hccpu⟩ (by simp [Store.set_def]; exact hlinkB)
    (by simp [Store.set_def, hA]) (fun q hq => by simp [Store.set_def, hq])
    (fun a _ _ _ => by simp [Store.set_def]) (fun hne => absurd hA hne) hAd' hBd'
  cl_step hp
  simp only [hme]
  cl_goals hp
  cl_quiet hp
  case chain => exact l1
  case nodup => exact l2
  case sorted => exact l3
  case mem => exact l4
  case cpu =>
    cl_cpu0 hp
    rw [setQ_same]; simp
  case oth =>
    refine hoth _ (fun j hjk w x hr => ?_)
    rw [Store.set_def]; split
    · rename_i e
      obtain ⟨rfl, rfl⟩ := e
      simp only [reads, String.reduceEq, false_and, and_false, false_or, or_false, true_and] at hr
      obtain ⟨e1, h1, h2⟩ := hr
      exact absurd e1.symm (hlq ▸ h.lock_me_ne hjk hcrit (Or.inl ⟨by omega, by omega⟩))
    · rfl
  case armedOn =>
    exact harmedOn _ _ (fun x => by simp [Store.set_def]) (fun x => by simp [Store.set_def])
      (fun x => by simp [offWin])

theorem st_91 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 91) :
    ∃ Q', Inv (step prog s k v) Q' := by
  have hc := h.cpu k
  have hme := hc.me (by omega)
  have hco := hc.co (by omega)
  obtain ⟨harm, hccpu, hun⟩ := hc.sOff (by omega)
  have hcrit : inCrit (s.cpu k) := Or.inr (Or.inl ⟨by omega, by omega⟩)
  have hlq : lq (s.cpu k) = (s.cpu k).id := (lq_me (Or.inl (by omega))).trans hme
  obtain ⟨A, B, hw, hlinkB, hAd', hBd', hoth, harmedOn⟩ := h.link_pre k (by omega)
  have hQ : Q (s.cpu k).id = A ++ B := hw.1
  have hpv : (s.cpu k).l "pv" = last0 A := hw.2.1
  refine ⟨setQ Q (s.cpu k).id (A ++ (s.cpu k).l "co" :: B), ?_⟩
  have hA := hw.ne_nil (hc.sPvM hp)
  have hpvm : (s.cpu k).l "pv" ∈ Q (lq (s.cpu k)) := by
    rw [hlq, hQ, hpv]; exact List.mem_append_left _ (last0_mem hA)
  have hne : (s.cpu k).l "co" ≠ (s.cpu k).l "pv" := fun e => hun _ (e ▸ hpvm)
  obtain ⟨l1, l2, l3, l4⟩ := h.insert_lists
    (g' := s.g.set "cnext" ((s.cpu k).l "pv") ((s.cpu k).l "co")) hQ (by omega) hun
    (fun x => by simp [Store.set_def]) (fun x => by simp [Store.set_def])
    (fun x => by simp [Store.set_def]) ⟨harm, hccpu⟩ (by simp [Store.set_def, hne]; exact hlinkB)
    (by simp [Store.set_def, hA]) (fun q hq => by simp [Store.set_def])
    (fun a _ hna _ => by simp [Store.set_def, hpv, hna]) (fun _ => by simp [Store.set_def, hpv])
    hAd' hBd'
  cl_store hp
  cl_quiet hp
  case chain => exact l1
  case nodup => exact l2
  case sorted => exact l3
  case mem => exact l4
  case cpu =>
    cl_cpu0 hp
    rw [setQ_same]; simp
  case oth =>
    refine hoth _ (fun j hjk w x hr => ?_)
    rw [Store.set_def]; split
    · rename_i e
      obtain ⟨rfl, rfl⟩ := e
      exact absurd hr (h.listed_not_read hjk hcrit hpvm)
    · rfl
  case armedOn =>
    exact harmedOn _ _ (fun x => by simp [Store.set_def]) (fun x => by simp [Store.set_def])
      (fun x => by simp [offWin])

end Time.Callout
