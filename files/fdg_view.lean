-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fdg_inv

/-!
# files/fdg_view.lean

The physical program seen through its tables (PLAN.md, c26).
files/fdg.lean gives two programs from one text: `progA`, whose
slots, flags and marks are the table's own words, and which the
invariant is over (files/fdg_inv.lean); and `progP`, whose slots are
the words of the table's storage, which is the C. Here: the relation
between a memory of the second and a state of the first, and the
lemmas that carry it over one instruction of each kind.

* `Inv2`: what the invariant leaves out and the relation needs of
  the logical program: a close-on-exec flag from a table's size up,
  and of a table with no storage, is clear. Kept by every step
  (`Inv2.step_keeps` and the three stores' lemmas).
* `viewAt`: slot `j` of table `t`, read off the physical memory: the
  word of `t`'s storage, below `t`'s size.
* `RG gp s`: `gp`, the physical memory, against `s`, a state of the
  logical program. Every word that is not a table's or a storage's is
  the same (`oth`); a table's word is its storage's seen through the
  table (`view`); and the words of a storage a CPU is zeroing or
  copying into agree as far as it has gone (`agree`), which is what
  makes the table's words right at the store that publishes it.
* The lemmas: `RG.rd` (a section's load reads the same value in
  both), `RG.wr` (its store), `RG.pstore` (a store to a storage in
  hand, the same in both), `RG.set_stor` and `RG.set_cap` (a table's
  storage and size), `RG.cpu_upd` (a step that writes nothing).
-/

set_option warningAsError true

namespace Files.Fdg
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat}

theorem ifp {p : Prop} [Decidable p] {α : Type} {a b : α} (h : p) : (if p then a else b) = a := by simp [h]
theorem ifn {p : Prop} [Decidable p] {α : Type} {a b : α} (h : ¬ p) : (if p then a else b) = b := by simp [h]

theorem addr_inj {t t' j j' : Nat} (hj : j < 1024) (hj' : j' < 1024)
    (e : t * 1024 + j = t' * 1024 + j') : t = t' ∧ j = j' := by omega

/-! ## The flags the invariant leaves out -/

/-- A close-on-exec flag from the table's size up is clear, and every
flag of a table that has no storage. (The invariant says as much of
the slots and the marks, which it counts; the flags it does not read.) -/
structure Inv2 (s : Sys n) : Prop where
  capZc : ∀ t j, s.g "cap" t ≤ j → j < 1024 → s.g "cloex" (t * 1024 + j) = 0
  storZc : ∀ t j, s.g "stor" t = 0 → j < 1024 → s.g "cloex" (t * 1024 + j) = 0

theorem inv2_init : Inv2 (init n) := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- A flag stored: clear, or below the size of a table with a storage. -/
theorem Inv2.set_clx {s : Sys n} (h : Inv2 s) (t j v : Nat) (hj : j < 1024)
    (hv : v = 0 ∨ (s.g "stor" t ≠ 0 ∧ j < s.g "cap" t)) {cpu' : Fin n → Cpu} {ctx' : Nat → Ctxt} :
    Inv2 ({ g := s.g.set "cloex" (t * 1024 + j) v, cpu := cpu', ctx := ctx' } : Sys n) := by
  refine ⟨fun t' j' h1 h2 => ?_, fun t' j' h1 h2 => ?_⟩
  · have h1' : s.g "cap" t' ≤ j' := by simpa [Store.set_def] using h1
    show (s.g.set "cloex" (t * 1024 + j) v) "cloex" (t' * 1024 + j') = 0
    simp only [Store.set_def, true_and]
    split
    · rename_i e
      obtain ⟨e1, e2⟩ := addr_inj h2 hj e
      rcases hv with hv | hv
      · exact hv
      · rw [e1] at h1'; omega
    · exact h.capZc t' j' h1' h2
  · have h1' : s.g "stor" t' = 0 := by simpa [Store.set_def] using h1
    show (s.g.set "cloex" (t * 1024 + j) v) "cloex" (t' * 1024 + j') = 0
    simp only [Store.set_def, true_and]
    split
    · rename_i e
      obtain ⟨e1, e2⟩ := addr_inj h2 hj e
      rcases hv with hv | hv
      · exact hv
      · rw [e1] at h1'; exact absurd h1' hv.1
    · exact h.storZc t' j' h1' h2

/-- A table's storage stored: none only over flags all clear. -/
theorem Inv2.set_stor {s : Sys n} (h : Inv2 s) (t v : Nat)
    (hv : v = 0 → ∀ j, j < 1024 → s.g "cloex" (t * 1024 + j) = 0) {cpu' : Fin n → Cpu} {ctx' : Nat → Ctxt} :
    Inv2 ({ g := s.g.set "stor" t v, cpu := cpu', ctx := ctx' } : Sys n) := by
  refine ⟨fun t' j' h1 h2 => ?_, fun t' j' h1 h2 => ?_⟩
  · have h1' : s.g "cap" t' ≤ j' := by simpa [Store.set_def] using h1
    show (s.g.set "stor" t v) "cloex" (t' * 1024 + j') = 0
    simp only [Store.set_def, String.reduceEq, false_and, ite_false]
    exact h.capZc t' j' h1' h2
  · show (s.g.set "stor" t v) "cloex" (t' * 1024 + j') = 0
    simp only [Store.set_def, String.reduceEq, false_and, ite_false]
    by_cases e : t' = t
    · have h1' : v = 0 := by simpa [Store.set_def, e] using h1
      rw [e]; exact hv h1' j' h2
    · have h1' : s.g "stor" t' = 0 := by simpa [Store.set_def, e] using h1
      exact h.storZc t' j' h1' h2

/-- A table's size stored: over flags clear from it up. -/
theorem Inv2.set_cap {s : Sys n} (h : Inv2 s) (t v : Nat)
    (hv : ∀ j, v ≤ j → j < 1024 → s.g "cloex" (t * 1024 + j) = 0) {cpu' : Fin n → Cpu} {ctx' : Nat → Ctxt} :
    Inv2 ({ g := s.g.set "cap" t v, cpu := cpu', ctx := ctx' } : Sys n) := by
  refine ⟨fun t' j' h1 h2 => ?_, fun t' j' h1 h2 => ?_⟩
  · show (s.g.set "cap" t v) "cloex" (t' * 1024 + j') = 0
    simp only [Store.set_def, String.reduceEq, false_and, ite_false]
    by_cases e : t' = t
    · have h1' : v ≤ j' := by simpa [Store.set_def, e] using h1
      rw [e]; exact hv j' h1' h2
    · have h1' : s.g "cap" t' ≤ j' := by simpa [Store.set_def, e] using h1
      exact h.capZc t' j' h1' h2
  · have h1' : s.g "stor" t' = 0 := by simpa [Store.set_def] using h1
    show (s.g.set "cap" t v) "cloex" (t' * 1024 + j') = 0
    simp only [Store.set_def, String.reduceEq, false_and, ite_false]
    exact h.storZc t' j' h1' h2

/-- An instruction that writes no flag, size or storage. -/
def keepsC (ins : Instr) : Bool :=
  match ins.wref? with
  | none => true
  | some r => r.name != "cloex" && r.name != "cap" && r.name != "stor"

theorem Inv2.step_keeps {s : Sys n} (h : Inv2 s) (k : Fin n) (v : Nat) {ins : Instr}
    (hi : progA[(s.cpu k).pc]? = some ins) (hk : keepsC ins = true) : Inv2 (step progA s k v) := by
  have fr : ∀ w, (w = "cloex" ∨ w = "cap" ∨ w = "stor") → ∀ x, (step progA s k v).g w x = s.g w x :=
    fun w hw x => step_g_frame progA s k v hi (fun r hr hc => by
      simp only [keepsC, hr, Bool.and_eq_true, bne_iff_ne] at hk
      obtain ⟨e, -⟩ := hc
      rcases hw with e' | e' | e' <;> (rw [e'] at e; simp [← e] at hk))
  refine ⟨fun t j h1 h2 => ?_, fun t j h1 h2 => ?_⟩
  · rw [fr "cloex" (Or.inl rfl)]; rw [fr "cap" (Or.inr (Or.inl rfl))] at h1; exact h.capZc t j h1 h2
  · rw [fr "cloex" (Or.inl rfl)]; rw [fr "stor" (Or.inr (Or.inr rfl))] at h1; exact h.storZc t j h1 h2

/-! ## The relation -/

/-- A table's word and its storage's. -/
def chan (lw pw : String) : Prop :=
  (lw = "slot" ∧ pw = "pslot") ∨ (lw = "cloex" ∧ pw = "pclx") ∨ (lw = "resv" ∧ pw = "prsv")
def isL (w : String) : Prop := w = "slot" ∨ w = "cloex" ∨ w = "resv"
def isP (w : String) : Prop := w = "pslot" ∨ w = "pclx" ∨ w = "prsv"

theorem chan.isL {lw pw : String} (h : chan lw pw) : isL lw := by
  rcases h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> simp [Files.Fdg.isL, e]
theorem chan.isP {lw pw : String} (h : chan lw pw) : isP pw := by
  rcases h with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> simp [Files.Fdg.isP, e]
theorem isL_ne_isP {a b : String} (ha : isL a) (hb : isP b) : a ≠ b := by
  rcases ha with e | e | e <;> rcases hb with e' | e' | e' <;> (rw [e, e']; decide)
theorem chan_fun {lw pw lw' pw' : String} (h : chan lw pw) (h' : chan lw' pw') : lw' = lw ↔ pw' = pw := by
  rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases h' with ⟨e3, e4⟩ | ⟨e3, e4⟩ | ⟨e3, e4⟩ <;>
    (rw [e1, e2, e3, e4]; decide)
theorem not_isL_stor : ¬ isL "stor" := by simp [isL]
theorem not_isP_stor : ¬ isP "stor" := by simp [isP]
theorem not_isL_cap : ¬ isL "cap" := by simp [isL]
theorem not_isP_cap : ¬ isP "cap" := by simp [isP]

/-- Slot `j` of table `t` off the physical memory: its storage's
word below its size, and nothing from there up or with no storage. -/
def viewAt (gp : Store) (pw : String) (t j : Nat) : Nat :=
  if gp "stor" t ≠ 0 ∧ j < gp "cap" t then gp pw (gp "stor" t * 1024 + j) else 0

/-- The allocator's scan has stored this word of the slot at `j`. -/
def zPw (c : Cpu) (pw : String) : Prop :=
  (pw = "pslot" ∧ zP1 c) ∨ (pw = "pclx" ∧ zP2 c) ∨ (pw = "prsv" ∧ zP3 c)

/-- The words of the storage in `ns` that both programs have written
alike since it was claimed: below the scan, with the scan's slot as
far as its three stores have gone; all of it once the scan is done,
and through the growth's copy to the store of the new size. -/
def agr (c : Cpu) (pw : String) (j : Nat) : Prop :=
  c.l "ns" ≠ 0 ∧ (zFull c ∨ cpyWin c ∨ (zLoop c ∧ (j < c.l "j" ∨ (j = c.l "j" ∧ zPw c pw))))

/-- The physical memory `gp` against a state of the logical program. -/
structure RG (gp : Store) (s : Sys n) : Prop where
  oth : ∀ w, ¬ isL w → ¬ isP w → ∀ i, gp w i = s.g w i
  view : ∀ lw pw, chan lw pw → ∀ t j, j < 1024 → s.g lw (t * 1024 + j) = viewAt gp pw t j
  agree : ∀ lw pw, chan lw pw → ∀ c j, j < 1024 → agr (s.cpu c) pw j →
    gp pw ((s.cpu c).l "ns" * 1024 + j) = s.g pw ((s.cpu c).l "ns" * 1024 + j)

theorem RG.stor {gp : Store} {s : Sys n} (r : RG gp s) (t : Nat) : gp "stor" t = s.g "stor" t :=
  r.oth "stor" not_isL_stor not_isP_stor t
theorem RG.cap {gp : Store} {s : Sys n} (r : RG gp s) (t : Nat) : gp "cap" t = s.g "cap" t :=
  r.oth "cap" not_isL_cap not_isP_cap t

/-- A storage whose words agree is one the CPU's clauses read: in its
hand, or just published by its growth. -/
theorem agr_sreads {c : Cpu} (hl : LocOK c) {pw : String} {j : Nat} (h : agr c pw j) : sreads c (c.l "ns") := by
  obtain ⟨hnz, h | h | ⟨h, -⟩⟩ := h
  · exact sreads_zf h hnz
  · exact sreads_cpy hl h
  · exact sreads_z hl h

/-- The storage of a table is not one whose words another CPU's scan
or copy agrees on, when this CPU has the table's stake. -/
theorem Inv.agr_ne {s : Sys n} (h : Inv s) {k c : Fin n} (hck : c ≠ k) {t : Nat} (hst : stake (s.cpu k) t)
    {pw : String} {j : Nat} (ha : agr (s.cpu c) pw j) (h0 : s.g "stor" t ≠ 0) :
    (s.cpu c).l "ns" ≠ s.g "stor" t := by
  intro e
  rcases agr_sreads (h.loc c) ha with hs | ⟨hp, -⟩
  · exact h.spriv c _ t hs e.symm
  · have e2 := (h.glob c).pbNs hp
    have e3 : (s.cpu c).l "fdt" = t := Classical.byContradiction fun hne =>
      h.sinj _ _ hne (by rw [e2, e]; exact h0) (by rw [e2, e])
    have hs : stake (s.cpu c) ((s.cpu c).l "fdt") :=
      st_grow (h.loc c) (by unfold pubWin at hp; omega)
    rw [e3] at hs
    exact h.excl c k t hck hs hst

/-- A section's load reads in the storage what the table has. -/
theorem RG.rd {gp : Store} {s : Sys n} (r : RG gp s) {lw pw : String} (hc : chan lw pw) {t j x : Nat}
    (hj : j < 1024) (hst : s.g "stor" t = x) (hx : x ≠ 0) (hcap : j < s.g "cap" t) :
    gp pw (x * 1024 + j) = s.g lw (t * 1024 + j) := by
  rw [r.view lw pw hc t j hj, viewAt, r.stor, r.cap, hst, ifp ⟨hx, hcap⟩]

/-- A step that writes no word: the CPU's scan and copy have not gone
further than they had. -/
theorem RG.cpu_upd {gp : Store} {s : Sys n} (r : RG gp s) (k : Fin n) (c' : Cpu) {ctx' : Nat → Ctxt}
    (hm : ∀ pw j, isP pw → j < 1024 → agr c' pw j → agr (s.cpu k) pw j ∧ c'.l "ns" = (s.cpu k).l "ns") :
    RG gp ({ g := s.g, cpu := upd s.cpu k c', ctx := ctx' } : Sys n) := by
  refine ⟨r.oth, r.view, fun lw pw hc c j hj ha => ?_⟩
  show gp pw ((upd s.cpu k c' c).l "ns" * 1024 + j) = s.g pw ((upd s.cpu k c' c).l "ns" * 1024 + j)
  have ha' : agr (upd s.cpu k c' c) pw j := ha
  by_cases e : c = k
  · rw [e, upd_same] at ha' ⊢
    obtain ⟨h1, h2⟩ := hm pw j hc.isP hj ha'
    rw [h2]; exact r.agree lw pw hc k j hj h1
  · rw [upd_ne _ _ _ _ e] at ha' ⊢
    exact r.agree lw pw hc c j hj ha'

/-- A section's store: the table's word in the logical program, its
storage's in the physical. Below the size; or clear over clear, from
the size up, where the table has nothing and the storage's word is
not seen. The CPU is in no scan or copy after it. -/
theorem RG.wr {gp : Store} {s : Sys n} (h : Inv s) (r : RG gp s) (k : Fin n) (c' : Cpu) {ctx' : Nat → Ctxt}
    {lw pw : String} (hc : chan lw pw) {t j x v : Nat} (hj : j < 1024) (hst : s.g "stor" t = x) (hx : x ≠ 0)
    (hcap : j < s.g "cap" t ∨ (v = 0 ∧ s.g lw (t * 1024 + j) = 0))
    (hstake : stake (s.cpu k) t) (hz : ∀ pw j, ¬ agr c' pw j) :
    RG (gp.set pw (x * 1024 + j) v)
      ({ g := s.g.set lw (t * 1024 + j) v, cpu := upd s.cpu k c', ctx := ctx' } : Sys n) := by
  have hLP := isL_ne_isP hc.isL hc.isP
  refine ⟨fun w h1 h2 i => ?_, fun lw' pw' hc' t' j' hj' => ?_, fun lw' pw' hc' c j' hj' ha => ?_⟩
  · have e1 : w ≠ pw := fun e => h2 (e ▸ hc.isP)
    have e2 : w ≠ lw := fun e => h1 (e ▸ hc.isL)
    show (gp.set pw (x * 1024 + j) v) w i = (s.g.set lw (t * 1024 + j) v) w i
    simp only [Store.set_def, e1, e2, false_and, ite_false]
    exact r.oth w h1 h2 i
  · show (s.g.set lw (t * 1024 + j) v) lw' (t' * 1024 + j') = viewAt (gp.set pw (x * 1024 + j) v) pw' t' j'
    have hs' : ∀ u, (gp.set pw (x * 1024 + j) v) "stor" u = s.g "stor" u := fun u => by
      have : "stor" ≠ pw := fun e => not_isP_stor (e ▸ hc.isP)
      simp only [Store.set_def, this, false_and, ite_false]; exact r.stor u
    have hc'' : ∀ u, (gp.set pw (x * 1024 + j) v) "cap" u = s.g "cap" u := fun u => by
      have : "cap" ≠ pw := fun e => not_isP_cap (e ▸ hc.isP)
      simp only [Store.set_def, this, false_and, ite_false]; exact r.cap u
    have hold := r.view lw' pw' hc' t' j' hj'
    unfold viewAt at hold ⊢
    rw [hs', hc'']; rw [r.stor, r.cap] at hold
    by_cases el : lw' = lw
    · have ep : pw' = pw := (chan_fun hc hc').1 el
      rw [el, ep] at hold ⊢
      by_cases ea : t' * 1024 + j' = t * 1024 + j
      · obtain ⟨e1, e2⟩ := addr_inj hj' hj ea
        rw [e1, e2] at hold ⊢
        simp only [Store.set_def, true_and, ite_true, hst]
        rcases hcap with hcap | ⟨hv, h0⟩
        · rw [ifp ⟨hx, hcap⟩]
        · rw [hv]; split <;> simp
      · have hne : ¬ (s.g "stor" t' ≠ 0 ∧ j' < s.g "cap" t' ∧ s.g "stor" t' * 1024 + j' = x * 1024 + j) := by
          rintro ⟨h0, -, e⟩
          obtain ⟨e1, e2⟩ := addr_inj hj' hj e
          have : t' = t := Classical.byContradiction fun hne => h.sinj _ _ hne h0 (by rw [e1, hst])
          exact ea (by rw [this, e2])
        simp only [Store.set_def, true_and, ea, ite_false]
        rw [hold]
        by_cases hq : s.g "stor" t' ≠ 0 ∧ j' < s.g "cap" t'
        · rw [ifp hq, ifp hq]
          have : ¬ (s.g "stor" t' * 1024 + j' = x * 1024 + j) := fun e => hne ⟨hq.1, hq.2, e⟩
          simp [this]
        · rw [ifn hq, ifn hq]
    · have ep : pw' ≠ pw := fun e => el ((chan_fun hc hc').2 e)
      simp only [Store.set_def, el, ep, false_and, ite_false]
      exact hold
  · show (gp.set pw (x * 1024 + j) v) pw' ((upd s.cpu k c' c).l "ns" * 1024 + j') =
      (s.g.set lw (t * 1024 + j) v) pw' ((upd s.cpu k c' c).l "ns" * 1024 + j')
    have ha' : agr (upd s.cpu k c' c) pw' j' := ha
    by_cases e : c = k
    · rw [e, upd_same] at ha'; exact absurd ha' (hz pw' j')
    · rw [upd_ne _ _ _ _ e] at ha' ⊢
      have e1 : pw' ≠ lw := fun e => isL_ne_isP hc.isL hc'.isP e.symm
      have hne := h.agr_ne e hstake ha' (by rw [hst]; exact hx)
      have e2 : ¬ ((s.cpu c).l "ns" * 1024 + j' = x * 1024 + j) := fun e3 => by
        obtain ⟨e4, -⟩ := addr_inj hj' hj e3
        exact hne (by rw [hst]; exact e4)
      simp only [Store.set_def, e1, e2, false_and, and_false, ite_false]
      exact r.agree lw' pw' hc' c j' hj' ha'

/-- A store to a word of a storage in the CPU's hand, the same in
both programs: the zeroing, the growth's copy. The storage is no
table's, so no table's word moves; the two memories agree at the word
stored. -/
theorem RG.pstore {gp : Store} {s : Sys n} (h : Inv s) (r : RG gp s) (k : Fin n) (c' : Cpu)
    {ctx' : Nat → Ctxt} {pw : String} (hp : isP pw) {j v : Nat} (hj : j < 1024)
    (hso : sown (s.cpu k) ((s.cpu k).l "ns"))
    (hm : ∀ pw' j', isP pw' → j' < 1024 → agr c' pw' j' →
      c'.l "ns" = (s.cpu k).l "ns" ∧ (agr (s.cpu k) pw' j' ∨ (pw' = pw ∧ j' = j))) :
    RG (gp.set pw ((s.cpu k).l "ns" * 1024 + j) v)
      ({ g := s.g.set pw ((s.cpu k).l "ns" * 1024 + j) v, cpu := upd s.cpu k c', ctx := ctx' } : Sys n) := by
  refine ⟨fun w h1 h2 i => ?_, fun lw' pw' hc' t' j' hj' => ?_, fun lw' pw' hc' c j' hj' ha => ?_⟩
  · have e1 : w ≠ pw := fun e => h2 (e ▸ hp)
    show (gp.set pw _ v) w i = (s.g.set pw _ v) w i
    simp only [Store.set_def, e1, false_and, ite_false]
    exact r.oth w h1 h2 i
  · show (s.g.set pw _ v) lw' (t' * 1024 + j') = viewAt (gp.set pw _ v) pw' t' j'
    have e1 : lw' ≠ pw := isL_ne_isP hc'.isL hp
    have hs' : ∀ u, (gp.set pw ((s.cpu k).l "ns" * 1024 + j) v) "stor" u = s.g "stor" u := fun u => by
      have : "stor" ≠ pw := fun e => not_isP_stor (e ▸ hp)
      simp only [Store.set_def, this, false_and, ite_false]; exact r.stor u
    have hc'' : ∀ u, (gp.set pw ((s.cpu k).l "ns" * 1024 + j) v) "cap" u = s.g "cap" u := fun u => by
      have : "cap" ≠ pw := fun e => not_isP_cap (e ▸ hp)
      simp only [Store.set_def, this, false_and, ite_false]; exact r.cap u
    have hold := r.view lw' pw' hc' t' j' hj'
    unfold viewAt at hold ⊢
    rw [hs', hc'']; rw [r.stor, r.cap] at hold
    simp only [Store.set_def, e1, false_and, ite_false]
    rw [hold]
    have e2 : ¬ (s.g "stor" t' * 1024 + j' = (s.cpu k).l "ns" * 1024 + j) := fun e3 => by
      obtain ⟨e4, -⟩ := addr_inj hj' hj e3
      exact h.spriv k _ t' hso e4
    simp [e2]
  · show (gp.set pw _ v) pw' ((upd s.cpu k c' c).l "ns" * 1024 + j') =
      (s.g.set pw _ v) pw' ((upd s.cpu k c' c).l "ns" * 1024 + j')
    have ha' : agr (upd s.cpu k c' c) pw' j' := ha
    simp only [Store.set_def]
    split
    · rfl
    · rename_i hne
      by_cases e : c = k
      · rw [e, upd_same] at ha' hne ⊢
        obtain ⟨h1, h2⟩ := hm pw' j' hc'.isP hj' ha'
        rw [h1] at hne ⊢
        rcases h2 with h2 | ⟨h2, h3⟩
        · exact r.agree lw' pw' hc' k j' hj' h2
        · exact absurd ⟨h2, by rw [h3]⟩ hne
      · rw [upd_ne _ _ _ _ e] at ha' ⊢
        exact r.agree lw' pw' hc' c j' hj' ha'

/-- A table's storage stored, the same in both: `hT`, that the
table's words are already what the new storage shows below the size
(the allocator's fresh storage under a fresh table, the growth's copy
under the table copied, none under a table emptied). -/
theorem RG.set_stor {gp : Store} {s : Sys n} (r : RG gp s) (k : Fin n) (c' : Cpu) {ctx' : Nat → Ctxt}
    (t x : Nat)
    (hT : ∀ lw pw, chan lw pw → ∀ j, j < 1024 →
      s.g lw (t * 1024 + j) = if x ≠ 0 ∧ j < s.g "cap" t then gp pw (x * 1024 + j) else 0)
    (hm : ∀ pw j, isP pw → j < 1024 → agr c' pw j → agr (s.cpu k) pw j ∧ c'.l "ns" = (s.cpu k).l "ns") :
    RG (gp.set "stor" t x) ({ g := s.g.set "stor" t x, cpu := upd s.cpu k c', ctx := ctx' } : Sys n) := by
  refine ⟨fun w h1 h2 i => ?_, fun lw' pw' hc' t' j' hj' => ?_, fun lw' pw' hc' c j' hj' ha => ?_⟩
  · show (gp.set "stor" t x) w i = (s.g.set "stor" t x) w i
    simp only [Store.set_def]; rw [r.oth w h1 h2 i]
  · show (s.g.set "stor" t x) lw' (t' * 1024 + j') = viewAt (gp.set "stor" t x) pw' t' j'
    have e1 : lw' ≠ "stor" := fun e => not_isL_stor (e ▸ hc'.isL)
    have e2 : pw' ≠ "stor" := fun e => not_isP_stor (e ▸ hc'.isP)
    unfold viewAt
    simp only [Store.set_def, e1, e2, false_and, ite_false, String.reduceEq, true_and]
    by_cases e : t' = t
    · rw [e]; simp only [ite_true]; rw [r.cap]; exact hT lw' pw' hc' j' hj'
    · simp only [e, ite_false]
      have hold := r.view lw' pw' hc' t' j' hj'
      unfold viewAt at hold; exact hold
  · show (gp.set "stor" t x) pw' ((upd s.cpu k c' c).l "ns" * 1024 + j') =
      (s.g.set "stor" t x) pw' ((upd s.cpu k c' c).l "ns" * 1024 + j')
    have e2 : pw' ≠ "stor" := fun e => not_isP_stor (e ▸ hc'.isP)
    simp only [Store.set_def, e2, false_and, ite_false]
    have r' := r.cpu_upd k c' (ctx' := ctx') hm
    exact r'.agree lw' pw' hc' c j' hj' ha

/-- A table's size stored, the same in both: `hT`, that the table's
words are what its storage shows below the new size. -/
theorem RG.set_cap {gp : Store} {s : Sys n} (r : RG gp s) (k : Fin n) (c' : Cpu) {ctx' : Nat → Ctxt}
    (t x : Nat)
    (hT : ∀ lw pw, chan lw pw → ∀ j, j < 1024 →
      s.g lw (t * 1024 + j) = if s.g "stor" t ≠ 0 ∧ j < x then gp pw (s.g "stor" t * 1024 + j) else 0)
    (hm : ∀ pw j, isP pw → j < 1024 → agr c' pw j → agr (s.cpu k) pw j ∧ c'.l "ns" = (s.cpu k).l "ns") :
    RG (gp.set "cap" t x) ({ g := s.g.set "cap" t x, cpu := upd s.cpu k c', ctx := ctx' } : Sys n) := by
  refine ⟨fun w h1 h2 i => ?_, fun lw' pw' hc' t' j' hj' => ?_, fun lw' pw' hc' c j' hj' ha => ?_⟩
  · show (gp.set "cap" t x) w i = (s.g.set "cap" t x) w i
    simp only [Store.set_def]; rw [r.oth w h1 h2 i]
  · show (s.g.set "cap" t x) lw' (t' * 1024 + j') = viewAt (gp.set "cap" t x) pw' t' j'
    have e1 : lw' ≠ "cap" := fun e => not_isL_cap (e ▸ hc'.isL)
    have e2 : pw' ≠ "cap" := fun e => not_isP_cap (e ▸ hc'.isP)
    unfold viewAt
    simp only [Store.set_def, e1, e2, false_and, ite_false, String.reduceEq, true_and]
    by_cases e : t' = t
    · rw [e]; simp only [ite_true]; rw [r.stor]; exact hT lw' pw' hc' j' hj'
    · simp only [e, ite_false]
      have hold := r.view lw' pw' hc' t' j' hj'
      unfold viewAt at hold; exact hold
  · show (gp.set "cap" t x) pw' ((upd s.cpu k c' c).l "ns" * 1024 + j') =
      (s.g.set "cap" t x) pw' ((upd s.cpu k c' c).l "ns" * 1024 + j')
    have e2 : pw' ≠ "cap" := fun e => not_isP_cap (e ▸ hc'.isP)
    simp only [Store.set_def, e2, false_and, ite_false]
    have r' := r.cpu_upd k c' (ctx' := ctx') hm
    exact r'.agree lw' pw' hc' c j' hj' ha

end Files.Fdg
