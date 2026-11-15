-- Copyright 2026 Pebblebed Management Company, LLC.
import time.callout_st

/-!
# time/callout_ls.lean

The callouts' step theorem at the five stores that change a list:
the pass's unlink of a due callout (54 at the head, 56 behind
another), the cancel's unlink (152, 154) and the set's link at the
head (121). The list after the store is named (`setQ`), so these
steps have `∃ Q'`. An unlink finds its place by the callout's back
link (`Inv.at_gap`), where the first family walked to it; the cursor
of the list stands elsewhere (it was moved on before the unlink) and
so the cut it makes survives (`Inv.scan_unlink`); a link at the head
goes behind every cursor (`Inv.scan_insert`).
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

theorem last0_nil {A : List Nat} (hnz : ∀ a ∈ A, a ≠ 0) (h : last0 A = 0) : A = [] := by
  cases A with
  | nil => rfl
  | cons a r => exact absurd h (hnz _ (last0_mem (by simp)))

/-- `Same` across a store that replaces list `i`. -/
theorem Same.of_setQ {g g' : Store} {Q : Nat → List Nat} {c : Cpu} {i : Nat} {L : List Nat}
    (h : ∀ w x, reads Q c w x → g' w x = g w x)
    (hme : ownSec c → c.id ≠ i)
    (hcc : ccSec c → c.l "cc" ≠ i)
    (hrc : popAt c → (∀ q, c.l "rc" ∉ Q q) → c.l "rc" ∉ L)
    (hco : ((118 ≤ c.pc ∧ c.pc ≤ 121) ∨ c.pc = 153 ∨ (155 ≤ c.pc ∧ c.pc ≤ 158)) →
      (∀ q, c.l "co" ∉ Q q) → c.l "co" ∉ L) : Same g g' Q (setQ Q i L) c :=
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
    (hme : ownSec c → c.id ≠ i)
    (hcc : ccSec c → c.l "cc" ≠ i)
    (hrc : popAt c → (∀ q, c.l "rc" ∉ Q q) → c.l "rc" ∉ L)
    (hco : ((118 ≤ c.pc ∧ c.pc ≤ 121) ∨ c.pc = 153 ∨ (155 ≤ c.pc ∧ c.pc ≤ 158)) →
      (∀ q, c.l "co" ∉ Q q) → c.l "co" ∉ L) : Same g (g.set w i0 v) Q (setQ Q i L) c :=
  Same.of_setQ (fun w' x hr => by
    rw [Store.set_def]; split
    · rename_i e; exact absurd (e.1 ▸ e.2 ▸ hr) h
    · rfl) hme hcc hrc hco

/-- A listed callout's place, from its back link: what is behind it,
what is ahead, and the back links as its unlink will leave them. -/
theorem Inv.at_gap {Q : Nat → List Nat} (h : Inv s Q) {q x : Nat} (hx : x ∈ Q q)
    (hpk : PrevOK s.g 0 (Q q)) :
    ∃ A B, Q q = A ++ x :: B ∧ s.g "cprev" x = last0 A ∧ s.g "cnext" x = head0 B ∧ PrevCut s.g A B := by
  obtain ⟨A, B, hQ, hpv⟩ := hpk.split hx
  have hch := h.chain q
  rw [hQ] at hch hpk
  exact ⟨A, B, hQ, hpv, (chain_next hch : Nxt s.g x (head0 B)), PrevCut.of_ok hpk⟩

/-- The lists after a link of `co` at the head of list `i`. -/
theorem Inv.insert_head {Q : Nat → List Nat} (h : Inv s Q) {g' : Store} {i co : Nat}
    (hco : co ≠ 0) (hun : ∀ q, co ∉ Q q)
    (harm : ∀ x, g' "armed" x = s.g "armed" x) (hccpu : ∀ x, g' "ccpu" x = s.g "ccpu" x)
    (hmemco : s.g "armed" co = 1 ∧ s.g "ccpu" co = i)
    (hlink : s.g "cnext" co = s.g "chead" i)
    (hhead : g' "chead" i = co)
    (hheads : ∀ q, q ≠ i → g' "chead" q = s.g "chead" q)
    (hnx : ∀ a, g' "cnext" a = s.g "cnext" a) :
    (∀ c, Chain (Nxt g') (g' "chead" c) (setQ Q i (co :: Q i) c)) ∧
    (∀ c, (setQ Q i (co :: Q i) c).Nodup) ∧
    (∀ c x, x ∈ setQ Q i (co :: Q i) c → g' "armed" x = 1 ∧ g' "ccpu" x = c) := by
  have hsame : ∀ c, Chain (Nxt g') (s.g "chead" c) (Q c) := fun c =>
    (h.chain c).mono_on (fun a _ b hr => by unfold Nxt at hr ⊢; rw [hnx a]; exact hr)
  refine ⟨fun c => ?_, fun c => ?_, fun c x hx => ?_⟩
  · by_cases e : c = i
    · subst e
      rw [setQ_same, hhead]
      exact .cons hco (by unfold Nxt; rw [hnx, hlink]) (hsame c)
    · rw [setQ_ne Q _ e, hheads c e]; exact hsame c
  · by_cases e : c = i
    · subst e; rw [setQ_same]; exact List.nodup_cons.2 ⟨hun c, h.nodup c⟩
    · rw [setQ_ne Q _ e]; exact h.nodup c
  · rw [harm, hccpu]
    by_cases e : c = i
    · subst e; rw [setQ_same] at hx
      rcases List.mem_cons.1 hx with hx | hx
      · subst hx; exact hmemco
      · exact h.mem c x hx
    · rw [setQ_ne Q _ e] at hx; exact h.mem c x hx

/-- The lists after the unlink of `co` from list `i`, where it stood
between `A` and `B`; and `co` is on none. -/
theorem Inv.unlink_lists {Q : Nat → List Nat} (h : Inv s Q) {g' : Store} {i co : Nat}
    {A B : List Nat} (hQ : Q i = A ++ co :: B)
    (harm : ∀ x, g' "armed" x = s.g "armed" x) (hccpu : ∀ x, g' "ccpu" x = s.g "ccpu" x)
    (hhead : g' "chead" i = if A = [] then head0 B else s.g "chead" i)
    (hheads : ∀ q, q ≠ i → g' "chead" q = s.g "chead" q)
    (hnx : ∀ a, a ≠ 0 → a ≠ last0 A → g' "cnext" a = s.g "cnext" a)
    (hlast : A ≠ [] → g' "cnext" (last0 A) = head0 B) :
    (∀ c, Chain (Nxt g') (g' "chead" c) (setQ Q i (A ++ B) c)) ∧
    (∀ c, (setQ Q i (A ++ B) c).Nodup) ∧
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
  refine ⟨fun c => ?_, fun c => ?_, fun c x hx => ?_, fun q => ?_⟩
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
  · rw [harm, hccpu]
    by_cases e : c = i
    · subst e; rw [setQ_same] at hx; exact h.mem c x (hsub x hx)
    · rw [setQ_ne Q _ e] at hx; exact h.mem c x hx
  · by_cases e : q = i
    · subst e; rw [setQ_same]; exact hnd'.1
    · rw [setQ_ne Q _ e]; exact fun hm => e (h.list_of hm hcoi)

/-- The back links across a store that replaces list `i` and writes
none of them: the new list's are right, or the storing CPU is then in
a window on it. -/
theorem Inv.prev_setQ {Q : Nat → List Nat} (h : Inv s Q) {k : Fin n} {g' : Store} {c' : Cpu} {i : Nat}
    {L : List Nat} (hpv : ∀ x, g' "cprev" x = s.g "cprev" x)
    (hi : PrevOK g' 0 L ∨ (prevWin c' ∧ lq c' = i)) (hw : prevWin (s.cpu k) → lq (s.cpu k) = i) (q : Nat) :
    PrevOK g' 0 (setQ Q i L q) ∨ (prevWin c' ∧ lq c' = q) ∨
      ∃ j, j ≠ k ∧ prevWin (s.cpu j) ∧ lq (s.cpu j) = q := by
  by_cases hq : q = i
  · subst hq; rw [setQ_same]
    rcases hi with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  · rw [setQ_ne Q L hq]
    rcases h.prev q with h1 | ⟨j, hj, hjq⟩
    · exact Or.inl (h1.congr (fun a _ => hpv a))
    · by_cases hjk : j = k
      · subst hjk; exact absurd ((hw hj).symm.trans hjq).symm hq
      · exact Or.inr (Or.inr ⟨j, hjk, hj, hjq⟩)

/-- The cursors and the hints across the unlink of `x` from list `i`
by a CPU that had moved the cursor on: the cut stands. -/
theorem Inv.scan_unlink {Q : Nat → List Nat} (h : Inv s Q) {k : Fin n} {g' : Store} {c' : Cpu} {i x : Nat}
    {A B : List Nat} (hQ : Q i = A ++ x :: B) (hid : c'.id = (s.cpu k).id)
    (hsc : ∀ q, g' "cscan" q = s.g "cscan" q) (hmn : ∀ q, g' "cmin" q = s.g "cmin" q)
    (hdl : ∀ a, g' "dl" a = s.g "dl" a) (hne : s.g "cscan" i ≠ x)
    (hs : ¬ scanAt (s.cpu k)) (hl : ∀ y, y ≠ x → leaving (s.cpu k) y → leaving c' y) (q : Nat)
    (h1 : scanAt c' → c'.id ≠ q) (h2 : ∀ j, j ≠ k → scanAt (s.cpu j) → (s.cpu j).id ≠ q) :
    ∃ A' B', Cut (setQ Q i (A ++ B) q) (g' "cscan" q) A' B' ∧
      ∀ a ∈ A', HintOK g' q a ∨ leaving c' a ∨ ∃ j, j ≠ k ∧ leaving (s.cpu j) a := by
  obtain ⟨A1, B1, hcut, hA⟩ := h.scanG q (fun j hj => by
    by_cases hjk : j = k
    · subst hjk; exact absurd hj hs
    · exact h2 j hjk hj)
  have key : ∀ a, a ≠ x ∨ q ≠ i → a ∈ A1 → HintOK g' q a ∨ leaving c' a ∨ ∃ j, j ≠ k ∧ leaving (s.cpu j) a := by
    intro a hax ha
    rcases hA a ha with h3 | ⟨j, hj⟩
    · exact Or.inl (h3.congr (hmn q) (hdl a))
    · by_cases hjk : j = k
      · subst hjk
        rcases hax with hax | hqi
        · exact Or.inr (Or.inl (hl a hax hj))
        · exact Or.inr (Or.inl (hl a (fun e => hqi (h.list_of (hcut.1 ▸ List.mem_append_left _ ha)
            (e ▸ (hQ ▸ (by simp : x ∈ A ++ x :: B))))) hj))
      · exact Or.inr (Or.inr ⟨j, hjk, hj⟩)
  by_cases hq : q = i
  · subst hq
    rw [setQ_same, hsc]
    obtain ⟨A1', B1', he, hhd, hmem⟩ := cut_unlink (hcut.1.symm.trans hQ) (hQ ▸ h.nodup q)
      (by rw [← hcut.2]; exact hne)
    exact ⟨A1', B1', ⟨he, by rw [hhd]; exact hcut.2⟩, fun a ha => key a (Or.inl (hmem a ha).2) (hmem a ha).1⟩
  · rw [setQ_ne Q _ hq, hsc]
    exact ⟨A1, B1, hcut, fun a ha => key a (Or.inr hq) ha⟩

/-- The cursors and the hints across a link at the head of list `i`:
the new callout is behind every cursor, and the hint was lowered to
its deadline before. -/
theorem Inv.scan_insert {Q : Nat → List Nat} (h : Inv s Q) {k : Fin n} {g' : Store} {c' : Cpu} {i co : Nat}
    (hid : c'.id = (s.cpu k).id)
    (hsc : ∀ q, g' "cscan" q = s.g "cscan" q) (hmn : ∀ q, g' "cmin" q = s.g "cmin" q)
    (hdl : ∀ a, g' "dl" a = s.g "dl" a) (hco : HintOK s.g i co)
    (hs : ¬ scanAt (s.cpu k)) (hl : ∀ y, leaving (s.cpu k) y → leaving c' y) (q : Nat)
    (h1 : scanAt c' → c'.id ≠ q) (h2 : ∀ j, j ≠ k → scanAt (s.cpu j) → (s.cpu j).id ≠ q) :
    ∃ A' B', Cut (setQ Q i (co :: Q i) q) (g' "cscan" q) A' B' ∧
      ∀ a ∈ A', HintOK g' q a ∨ leaving c' a ∨ ∃ j, j ≠ k ∧ leaving (s.cpu j) a := by
  obtain ⟨A1, B1, hcut, hA⟩ := h.scanG q (fun j hj => by
    by_cases hjk : j = k
    · subst hjk; exact absurd hj hs
    · exact h2 j hjk hj)
  have key : ∀ a, a ∈ A1 → HintOK g' q a ∨ leaving c' a ∨ ∃ j, j ≠ k ∧ leaving (s.cpu j) a := by
    intro a ha
    rcases hA a ha with h3 | ⟨j, hj⟩
    · exact Or.inl (h3.congr (hmn q) (hdl a))
    · by_cases hjk : j = k
      · subst hjk; exact Or.inr (Or.inl (hl a hj))
      · exact Or.inr (Or.inr ⟨j, hjk, hj⟩)
  by_cases hq : q = i
  · subst hq
    rw [setQ_same, hsc]
    refine ⟨co :: A1, B1, ⟨by rw [hcut.1]; rfl, hcut.2⟩, fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with e | ha
    · subst e; exact Or.inl (hco.congr (hmn q) (hdl a))
    · exact key a ha
  · rw [setQ_ne Q _ hq, hsc]
    exact ⟨A1, B1, hcut, key⟩

theorem mem_mid {A B : List Nat} {x y : Nat} (h : x ∈ A ++ B) : x ∈ A ++ y :: B := by
  rcases List.mem_append.1 h with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

theorem PrevCut.congr {g g' : Store} {A B : List Nat} (he : ∀ x, g' "cprev" x = g "cprev" x)
    (h : PrevCut g A B) : PrevCut g' A B :=
  ⟨h.1.congr (fun x _ => he x), fun b r e => (h.2 b r e).congr (fun x _ => he x)⟩

/-- A callout on the list whose lock `k` is inside: no other CPU's
fact reads its link. -/
theorem Inv.listed_reads_nx {Q : Nat → List Nat} (h : Inv s Q) {j k : Fin n} (hjk : j ≠ k)
    (hk : inCrit (s.cpu k)) {x : Nat} (hx : x ∈ Q (lq (s.cpu k))) :
    (x ∈ Q (s.cpu j).id → ¬ownSec (s.cpu j)) ∧
    (x = (s.cpu j).l "co" → 116 ≤ (s.cpu j).pc → ¬(s.cpu j).pc ≤ 121) ∧
    (x ∈ Q ((s.cpu j).l "cc") → ¬ccSec (s.cpu j)) := by
  refine ⟨fun hm hj => (h.listed_not_read hjk hk hx).1 hj hm, fun e h1 h2 => ?_,
    fun hm hj => (h.listed_not_read hjk hk hx).2 hj hm⟩
  subst e
  by_cases h117 : (s.cpu j).pc ≤ 117
  · exact h.unlisted (h.setFresh j _ ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩ (by omega)).1 _ hx
  · exact ((h.cpu j).sOff (by omega)).2.2 _ hx

theorem st_54 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 54) :
    ∃ Q', Inv (step prog s k v) Q' := by
  have hc := h.cpu k
  have hme := hc.me (by omega)
  have hcrit : inCrit (s.cpu k) := Or.inl ⟨by omega, by omega⟩
  have hlq : lq (s.cpu k) = (s.cpu k).id := (lq_me (Or.inl (by omega))).trans hme
  have hon := hc.rcOn (by omega)
  have hpk := h.prev_ok k hcrit (by unfold prevWin; omega)
  rw [hlq] at hpk
  obtain ⟨A, B, hQ, hpvA, hnxB, hcutAB⟩ := h.at_gap hon hpk
  have hpv : (s.cpu k).l "pv" = last0 A := (hc.pPv (by omega)).trans hpvA
  have hnx : (s.cpu k).l "nx" = head0 B := (hc.pNx (by omega)).trans hnxB
  have hsne := hc.pScNe (by omega)
  have hmemrc := h.mem _ _ hon
  have hAnz : ∀ a ∈ A, a ≠ 0 := fun a ha =>
    (h.chain _).mem_ne_zero (hQ ▸ List.mem_append_left _ ha)
  have hA : A = [] := last0_nil hAnz (hpv ▸ hc.pHead hp)
  subst hA
  obtain ⟨l1, l2, l4, l5⟩ := h.unlink_lists
    (g' := s.g.set "chead" ((s.cpu k).id) ((s.cpu k).l "nx")) hQ
    (fun x => by simp [Store.set_def]) (fun x => by simp [Store.set_def])
    (by simp [Store.set_def, hnx]) (fun q hq => by simp [Store.set_def, hq])
    (fun a _ _ => by simp [Store.set_def]) (fun hA => absurd rfl hA)
  refine ⟨setQ Q ((s.cpu k).id) ([] ++ B), ?_⟩
  cl_step hp
  try simp only [hme]
  cl_goals hp
  cl_quiet hp
  case chain => exact l1
  case nodup => exact l2
  case mem => exact l4
  case minLe => intro q; simp only [Store.set_def, String.reduceEq, false_and, ite_false]; exact h.minLe q
  case prev =>
    exact h.prev_setQ (k := k) (fun x => by simp [Store.set_def])
      (Or.inr ⟨by simp [prevWin], by first | (simp [lq]; done) | (simp [lq]; exact hme)⟩) (by simp [prevWin, hp])
  case scanG =>
    exact h.scan_unlink (k := k) hQ rfl (fun q => by simp [Store.set_def]) (fun q => by simp [Store.set_def])
      (fun a => by simp [Store.set_def]) hsne (by simp [scanAt, hp])
      (fun y hy hl => by simp [leaving, hp] at hl; exact absurd hl.symm hy)
  case cpu =>
    cl_cpu0 hp
    case pGap => rw [setQ_same]; exact ⟨[], B, rfl, hpv, hnx, PrevCut.congr (g := s.g) (fun x => by simp [Store.set_def]) hcutAB⟩
    all_goals first | exact l5 | exact ⟨l5, hmemrc.2, hmemrc.1⟩
  case oth =>
    intro j hjk
    refine Same.of_setQ_set ?_ ?_ ?_ ?_ ?_
    · cl_reads
      exact fun e hj => h.own_ne hjk hcrit hj (by rw [hlq]; first | exact e.symm | rw [e])
    · intro hj; exact hlq ▸ h.own_ne hjk hcrit hj
    · intro hj; exact hlq ▸ h.cc_ne hjk hcrit hj
    · intro _ hq hm; exact hq _ (by rw [hQ]; exact mem_mid hm)
    · intro _ hq hm; exact hq _ (by rw [hQ]; exact mem_mid hm)
  case armedOn =>
    refine h.armedOn_of (fun x hx => Or.inl (by simpa [Store.set_def] using hx))
      (fun x _ => by simp [Store.set_def]) (fun x _ hk => ?_) (fun x _ hq => ?_)
    · simp [offWin, hp] at hk
    · by_cases e : s.g "ccpu" x = (s.cpu k).id
      · rw [e, hQ] at hq
        rcases List.mem_append.1 hq with hq | hq
        · left; rw [e, setQ_same]; exact List.mem_append_left _ hq
        · rcases List.mem_cons.1 hq with hq | hq
          · right; simp [offWin, hq]
          · left; rw [e, setQ_same]; exact List.mem_append_right _ hq
      · left; rw [setQ_ne Q _ e]; exact hq

theorem st_56 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 56) :
    ∃ Q', Inv (step prog s k v) Q' := by
  have hc := h.cpu k
  have hme := hc.me (by omega)
  have hcrit : inCrit (s.cpu k) := Or.inl ⟨by omega, by omega⟩
  have hlq : lq (s.cpu k) = (s.cpu k).id := (lq_me (Or.inl (by omega))).trans hme
  have hon := hc.rcOn (by omega)
  have hpk := h.prev_ok k hcrit (by unfold prevWin; omega)
  rw [hlq] at hpk
  obtain ⟨A, B, hQ, hpvA, hnxB, hcutAB⟩ := h.at_gap hon hpk
  have hpv : (s.cpu k).l "pv" = last0 A := (hc.pPv (by omega)).trans hpvA
  have hnx : (s.cpu k).l "nx" = head0 B := (hc.pNx (by omega)).trans hnxB
  have hsne := hc.pScNe (by omega)
  have hmemrc := h.mem _ _ hon
  have hAnz : ∀ a ∈ A, a ≠ 0 := fun a ha =>
    (h.chain _).mem_ne_zero (hQ ▸ List.mem_append_left _ ha)
  have hA : A ≠ [] := fun e => hc.pMid hp (by rw [hpv, e]; rfl)
  have hpvm : (s.cpu k).l "pv" ∈ Q ((s.cpu k).id) := by
    rw [hQ, hpv]; exact List.mem_append_left _ (last0_mem hA)
  obtain ⟨l1, l2, l4, l5⟩ := h.unlink_lists
    (g' := s.g.set "cnext" ((s.cpu k).l "pv") ((s.cpu k).l "nx")) hQ
    (fun x => by simp [Store.set_def]) (fun x => by simp [Store.set_def])
    (by simp [Store.set_def, hA]) (fun q hq => by simp [Store.set_def])
    (fun a _ hne => by simp [Store.set_def, hpv, hne]) (fun _ => by simp [Store.set_def, hpv, hnx])
  refine ⟨setQ Q ((s.cpu k).id) (A ++ B), ?_⟩
  cl_step hp
  try simp only [hme]
  cl_goals hp
  cl_quiet hp
  case chain => exact l1
  case nodup => exact l2
  case mem => exact l4
  case minLe => intro q; simp only [Store.set_def, String.reduceEq, false_and, ite_false]; exact h.minLe q
  case prev =>
    exact h.prev_setQ (k := k) (fun x => by simp [Store.set_def])
      (Or.inr ⟨by simp [prevWin], by first | (simp [lq]; done) | (simp [lq]; exact hme)⟩) (by simp [prevWin, hp])
  case scanG =>
    exact h.scan_unlink (k := k) hQ rfl (fun q => by simp [Store.set_def]) (fun q => by simp [Store.set_def])
      (fun a => by simp [Store.set_def]) hsne (by simp [scanAt, hp])
      (fun y hy hl => by simp [leaving, hp] at hl; exact absurd hl.symm hy)
  case cpu =>
    cl_cpu0 hp
    case pGap => rw [setQ_same]; exact ⟨A, B, rfl, hpv, hnx, PrevCut.congr (g := s.g) (fun x => by simp [Store.set_def]) hcutAB⟩
    all_goals first | exact l5 | exact ⟨l5, hmemrc.2, hmemrc.1⟩
  case oth =>
    intro j hjk
    refine Same.of_setQ_set ?_ ?_ ?_ ?_ ?_
    · cl_reads
      exact h.listed_reads_nx hjk hcrit (by rw [hlq]; exact hpvm)
    · intro hj; exact hlq ▸ h.own_ne hjk hcrit hj
    · intro hj; exact hlq ▸ h.cc_ne hjk hcrit hj
    · intro _ hq hm; exact hq _ (by rw [hQ]; exact mem_mid hm)
    · intro _ hq hm; exact hq _ (by rw [hQ]; exact mem_mid hm)
  case armedOn =>
    refine h.armedOn_of (fun x hx => Or.inl (by simpa [Store.set_def] using hx))
      (fun x _ => by simp [Store.set_def]) (fun x _ hk => ?_) (fun x _ hq => ?_)
    · simp [offWin, hp] at hk
    · by_cases e : s.g "ccpu" x = (s.cpu k).id
      · rw [e, hQ] at hq
        rcases List.mem_append.1 hq with hq | hq
        · left; rw [e, setQ_same]; exact List.mem_append_left _ hq
        · rcases List.mem_cons.1 hq with hq | hq
          · right; simp [offWin, hq]
          · left; rw [e, setQ_same]; exact List.mem_append_right _ hq
      · left; rw [setQ_ne Q _ e]; exact hq

theorem st_121 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 121) :
    ∃ Q', Inv (step prog s k v) Q' := by
  have hc := h.cpu k
  have hme := hc.me (by omega)
  have hco := hc.co (by omega)
  obtain ⟨harm, hccpu, hun⟩ := hc.sOff (by omega)
  have hcrit : inCrit (s.cpu k) := Or.inr (Or.inl ⟨by omega, by omega⟩)
  have hlq : lq (s.cpu k) = (s.cpu k).id := (lq_me (Or.inl (by omega))).trans hme
  have hcu := hc.sCu (by omega)
  have hlink := hc.sLink (by omega)
  have hp0 := hc.sPrev0 (by omega)
  have hsp := hc.sP (by omega)
  have hdl := hc.sDl (by omega)
  have hhint := hc.sHint (by omega)
  obtain ⟨l1, l2, l4⟩ := h.insert_head
    (g' := s.g.set "chead" (s.cpu k).id ((s.cpu k).l "co")) (by omega) hun
    (fun x => by simp [Store.set_def]) (fun x => by simp [Store.set_def]) ⟨harm, hccpu⟩
    (hlink.trans hcu) (by simp [Store.set_def]) (fun q hq => by simp [Store.set_def, hq])
    (fun a => by simp [Store.set_def])
  refine ⟨setQ Q (s.cpu k).id ((s.cpu k).l "co" :: Q (s.cpu k).id), ?_⟩
  cl_step hp
  simp only [hme]
  cl_goals hp
  cl_quiet hp
  case chain => exact l1
  case nodup => exact l2
  case mem => exact l4
  case minLe => intro q; simp only [Store.set_def, String.reduceEq, false_and, ite_false]; exact h.minLe q
  case prev =>
    exact h.prev_setQ (k := k) (fun x => by simp [Store.set_def])
      (Or.inl ⟨by simpa [Store.set_def] using hp0, hsp.congr (fun x _ => by simp [Store.set_def])⟩)
      (fun _ => hlq)
  case scanG =>
    exact h.scan_insert (k := k) rfl (fun q => by simp [Store.set_def]) (fun q => by simp [Store.set_def])
      (fun a => by simp [Store.set_def]) (Or.inl (by rw [hdl]; exact hhint)) (by simp [scanAt, hp])
      (fun y hl => by simp [leaving, hp] at hl)
  case cpu =>
    cl_cpu0 hp
    all_goals (rw [setQ_same]; simp)
  case oth =>
    intro j hjk
    refine Same.of_setQ_set ?_ ?_ ?_ ?_ ?_
    · cl_reads
      exact fun e hj => h.own_ne hjk hcrit hj (by rw [hlq]; first | exact e.symm | rw [e])
    · intro hj; exact hlq ▸ h.own_ne hjk hcrit hj
    · intro hj; exact hlq ▸ h.cc_ne hjk hcrit hj
    · intro hpj hq hm
      rcases List.mem_cons.1 hm with e | hm
      · exact h.popped_co_ne (Ne.symm hjk) ⟨rfl, hpj⟩ (Or.inl ⟨by omega, by omega⟩) e.symm
      · exact hq _ hm
    · intro hpj hq hm
      rcases List.mem_cons.1 hm with e | hm
      · exact h.co_ne hjk (Or.inl ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩) (by omega) e
      · exact hq _ hm
  case armedOn =>
    refine h.armedOn_of (fun x hx => Or.inl (by simpa [Store.set_def] using hx))
      (fun x _ => by simp [Store.set_def]) (fun x _ hk => ?_) (fun x _ hq => ?_)
    · simp [offWin, hp] at hk; subst hk; right; rw [hccpu, setQ_same]; simp
    · by_cases e : s.g "ccpu" x = (s.cpu k).id
      · left; rw [e, setQ_same]; exact List.mem_cons_of_mem _ (e ▸ hq)
      · left; rw [setQ_ne Q _ e]; exact hq

theorem st_152 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 152) :
    ∃ Q', Inv (step prog s k v) Q' := by
  have hc := h.cpu k
  have hcrit : inCrit (s.cpu k) := Or.inr (Or.inr ⟨by omega, by omega⟩)
  have hlq : lq (s.cpu k) = (s.cpu k).l "cc" := lq_cc (by omega) (by omega)
  have hon := hc.cOn (by omega)
  have hpk := h.prev_ok k hcrit (by unfold prevWin; omega)
  rw [hlq] at hpk
  obtain ⟨A, B, hQ, hpvA, hnxB, hcutAB⟩ := h.at_gap hon hpk
  have hpv : (s.cpu k).l "pv" = last0 A := (hc.cPv (by omega)).trans hpvA
  have hnx : (s.cpu k).l "nx" = head0 B := (hc.cNx (by omega)).trans hnxB
  have hsne := hc.cScNe (by omega)
  have hAnz : ∀ a ∈ A, a ≠ 0 := fun a ha =>
    (h.chain _).mem_ne_zero (hQ ▸ List.mem_append_left _ ha)
  have hA : A = [] := last0_nil hAnz (hpv ▸ hc.cPvH hp)
  subst hA
  obtain ⟨l1, l2, l4, l5⟩ := h.unlink_lists
    (g' := s.g.set "chead" ((s.cpu k).l "cc") ((s.cpu k).l "nx")) hQ
    (fun x => by simp [Store.set_def]) (fun x => by simp [Store.set_def])
    (by simp [Store.set_def, hnx]) (fun q hq => by simp [Store.set_def, hq])
    (fun a _ _ => by simp [Store.set_def]) (fun hA => absurd rfl hA)
  refine ⟨setQ Q ((s.cpu k).l "cc") ([] ++ B), ?_⟩
  cl_store hp
  cl_quiet hp
  case chain => exact l1
  case nodup => exact l2
  case mem => exact l4
  case minLe => intro q; simp only [Store.set_def, String.reduceEq, false_and, ite_false]; exact h.minLe q
  case prev =>
    exact h.prev_setQ (k := k) (fun x => by simp [Store.set_def])
      (Or.inr ⟨by simp [prevWin], by first | (simp [lq]; done) | (simp [lq]; exact hme)⟩) (by simp [prevWin, hp])
  case scanG =>
    exact h.scan_unlink (k := k) hQ rfl (fun q => by simp [Store.set_def]) (fun q => by simp [Store.set_def])
      (fun a => by simp [Store.set_def]) hsne (by simp [scanAt, hp])
      (fun y hy hl => by simp [leaving, hp] at hl; exact absurd hl.symm hy)
  case cpu =>
    cl_cpu0 hp
    case cGap => rw [setQ_same]; exact ⟨[], B, rfl, hpv, hnx, PrevCut.congr (g := s.g) (fun x => by simp [Store.set_def]) hcutAB⟩
    all_goals exact l5
  case oth =>
    intro j hjk
    refine Same.of_setQ_set ?_ ?_ ?_ ?_ ?_
    · cl_reads
      exact fun e hj => h.own_ne hjk hcrit hj (by rw [hlq]; first | exact e.symm | rw [e])
    · intro hj; exact hlq ▸ h.own_ne hjk hcrit hj
    · intro hj; exact hlq ▸ h.cc_ne hjk hcrit hj
    · intro _ hq hm; exact hq _ (by rw [hQ]; exact mem_mid hm)
    · intro _ hq hm; exact hq _ (by rw [hQ]; exact mem_mid hm)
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

theorem st_154 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 154) :
    ∃ Q', Inv (step prog s k v) Q' := by
  have hc := h.cpu k
  have hcrit : inCrit (s.cpu k) := Or.inr (Or.inr ⟨by omega, by omega⟩)
  have hlq : lq (s.cpu k) = (s.cpu k).l "cc" := lq_cc (by omega) (by omega)
  have hon := hc.cOn (by omega)
  have hpk := h.prev_ok k hcrit (by unfold prevWin; omega)
  rw [hlq] at hpk
  obtain ⟨A, B, hQ, hpvA, hnxB, hcutAB⟩ := h.at_gap hon hpk
  have hpv : (s.cpu k).l "pv" = last0 A := (hc.cPv (by omega)).trans hpvA
  have hnx : (s.cpu k).l "nx" = head0 B := (hc.cNx (by omega)).trans hnxB
  have hsne := hc.cScNe (by omega)
  have hAnz : ∀ a ∈ A, a ≠ 0 := fun a ha =>
    (h.chain _).mem_ne_zero (hQ ▸ List.mem_append_left _ ha)
  have hA : A ≠ [] := fun e => hc.cPvM hp (by rw [hpv, e]; rfl)
  have hpvm : (s.cpu k).l "pv" ∈ Q ((s.cpu k).l "cc") := by
    rw [hQ, hpv]; exact List.mem_append_left _ (last0_mem hA)
  obtain ⟨l1, l2, l4, l5⟩ := h.unlink_lists
    (g' := s.g.set "cnext" ((s.cpu k).l "pv") ((s.cpu k).l "nx")) hQ
    (fun x => by simp [Store.set_def]) (fun x => by simp [Store.set_def])
    (by simp [Store.set_def, hA]) (fun q hq => by simp [Store.set_def])
    (fun a _ hne => by simp [Store.set_def, hpv, hne]) (fun _ => by simp [Store.set_def, hpv, hnx])
  refine ⟨setQ Q ((s.cpu k).l "cc") (A ++ B), ?_⟩
  cl_store hp
  cl_quiet hp
  case chain => exact l1
  case nodup => exact l2
  case mem => exact l4
  case minLe => intro q; simp only [Store.set_def, String.reduceEq, false_and, ite_false]; exact h.minLe q
  case prev =>
    exact h.prev_setQ (k := k) (fun x => by simp [Store.set_def])
      (Or.inr ⟨by simp [prevWin], by first | (simp [lq]; done) | (simp [lq]; exact hme)⟩) (by simp [prevWin, hp])
  case scanG =>
    exact h.scan_unlink (k := k) hQ rfl (fun q => by simp [Store.set_def]) (fun q => by simp [Store.set_def])
      (fun a => by simp [Store.set_def]) hsne (by simp [scanAt, hp])
      (fun y hy hl => by simp [leaving, hp] at hl; exact absurd hl.symm hy)
  case cpu =>
    cl_cpu0 hp
    case cGap => rw [setQ_same]; exact ⟨A, B, rfl, hpv, hnx, PrevCut.congr (g := s.g) (fun x => by simp [Store.set_def]) hcutAB⟩
    all_goals exact l5
  case oth =>
    intro j hjk
    refine Same.of_setQ_set ?_ ?_ ?_ ?_ ?_
    · cl_reads
      exact h.listed_reads_nx hjk hcrit (by rw [hlq]; exact hpvm)
    · intro hj; exact hlq ▸ h.own_ne hjk hcrit hj
    · intro hj; exact hlq ▸ h.cc_ne hjk hcrit hj
    · intro _ hq hm; exact hq _ (by rw [hQ]; exact mem_mid hm)
    · intro _ hq hm; exact hq _ (by rw [hQ]; exact mem_mid hm)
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

end Time.Callout
