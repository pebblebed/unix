-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.cow_step
import model.Lag

/-!
# vm/cow_thm.lean

What vm/cow.lean's program keeps, in every reachable state, for any
number of CPUs under every interleaving (vm/cow_step.lean,
`inv_reach`):

  `count_mappings`   a frame's count is its mappings, the boxes'
                     references and the references in hand;
  `writable_single`  a frame mapped writable is mapped by that entry
                     alone, is in no box and in no hand;
  `mapped_live`      no frame is freed while mapped;
  `ref_live`         nor while a box or a hand holds a reference;
  `section_excl`     two CPUs in sections of one space's lock are one;
  `fault_private`    the fault's last store, on the path that copies,
                     leaves the faulting space's entry writable on a
                     frame nothing else refers to, the old frame's
                     reference in hand to be dropped;
  `fault_widen`      the fault's store on the path of a sole holder
                     leaves the entry writable on the frame it had;
  `writable_kept`    an entry mapped writable stays mapped writable
                     on the same frame across every step of every CPU
                     but two, both by a CPU in a section of that
                     entry's own space: the write-protect of a share
                     (a fork's) and an unmap's clear. Another space's
                     fork, fault or exit never takes it away.

The lock is its specification here (one compare-and-swap, one
exchange), and these are theorems of SC; vm/cow_tso.lean carries them
to x86-TSO, vm/cow_ref.lean to the lock's real bodies, and
vm/cow_tlb.lean links the program to vm/tlb.lean's machine, where "no
CPU writes through a stale entry" is stated and proved. A frame's
bytes are not in this model.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Cow
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat} {s : Sys n}

/-- A frame's count is the number of its mappings, with the boxes'
references and those in hand: `shared`, and one while the frame is
live, is `dropped` and the references. -/
theorem count_mappings (h : Reach progA (init n) s) (x : Nat) (hx : x ≠ 0) :
    s.g "shared" x + s.g "live" x =
      s.g "dropped" x + countBelow s.g "pte" x NE + cpuSum s.cpu (H x) + B s.g x :=
  (inv_reach h).cnt x hx

/-- A frame mapped writable is mapped by exactly one entry, so by one
space, and nothing else refers to it. -/
theorem writable_single (h : Reach progA (init n) s) (e : Nat) (he : s.g "pte" e ≠ 0) (hw : s.g "prm" e = 1) :
    countBelow s.g "pte" (s.g "pte" e) NE = 1 ∧ cpuSum s.cpu (H (s.g "pte" e)) = 0 ∧ B s.g (s.g "pte" e) = 0 :=
  (inv_reach h).writable_single e he hw

/-- No frame is freed while mapped. -/
theorem mapped_live (h : Reach progA (init n) s) (e : Nat) (he : s.g "pte" e ≠ 0) :
    s.g "live" (s.g "pte" e) = 1 :=
  (inv_reach h).mapped_live e he

/-- Nor while a box or a CPU holds a reference to it. -/
theorem ref_live (h : Reach progA (init n) s) (x : Nat) (hx : x ≠ 0)
    (hr : 1 ≤ countBelow s.g "pte" x NE + cpuSum s.cpu (H x) + B s.g x) : s.g "live" x = 1 :=
  (inv_reach h).ref_live x hx hr

/-- Two CPUs in sections of one space's lock are one CPU. -/
theorem section_excl (h : Reach progA (init n) s) {c k : Fin n} (hc : holdsL (s.cpu c)) (hk : holdsL (s.cpu k))
    (hS : (s.cpu c).l "S" = (s.cpu k).l "S") : c = k :=
  (inv_reach h).lock_excl hc hk hS

set_option maxRecDepth 100000 in
/-- The fault's last store on the path that copies: the faulting
space's entry maps the fresh frame writable, nothing else refers to
that frame, and the old frame's reference is in the CPU's hand, to be
dropped after the section. (That the fresh frame has the old one's
bytes is not in this model: vm/cow_sim.py checks it on executions.) -/
theorem fault_private (h : Reach progA (init n) s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 152) :
    (step progA s k v).g "pte" ((s.cpu k).l "e") = (s.cpu k).l "n" ∧ (s.cpu k).l "n" ≠ 0 ∧
    (step progA s k v).g "prm" ((s.cpu k).l "e") = 1 ∧
    countBelow (step progA s k v).g "pte" ((s.cpu k).l "n") NE = 1 ∧
    cpuSum (step progA s k v).cpu (H ((s.cpu k).l "n")) = 0 ∧ B (step progA s k v).g ((s.cpu k).l "n") = 0 ∧
    1 ≤ H ((s.cpu k).l "f") ((step progA s k v).cpu k) := by
  have hi := inv_reach h
  have hk := hi.cpu k
  have hwd := hk.cwWord (by omega)
  have hpr := hk.cwPrm hp
  have hnn := hk.nNe (by omega)
  have hi' := inv_step hi k v
  have hpte : (step progA s k v).g "pte" ((s.cpu k).l "e") = (s.cpu k).l "n" := by
    step_simp hp progA_eq; simp [Store.set_def, hwd]
  have hprm : (step progA s k v).g "prm" ((s.cpu k).l "e") = 1 := by
    step_simp hp progA_eq; simp [Store.set_def, hpr]
  have hws := hi'.writable_single _ (by rw [hpte]; exact hnn) hprm
  rw [hpte] at hws
  refine ⟨hpte, hnn, hprm, hws.1, hws.2.1, hws.2.2, ?_⟩
  step_simp hp progA_eq
  simp [H, upd_apply]

set_option maxRecDepth 100000 in
/-- The fault's store on the path of a sole holder: the entry is
writable again, on the frame it had. -/
theorem fault_widen (h : Reach progA (init n) s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 136) :
    (step progA s k v).g "pte" ((s.cpu k).l "e") = s.g "pte" ((s.cpu k).l "e") ∧
    s.g "pte" ((s.cpu k).l "e") ≠ 0 ∧ (step progA s k v).g "prm" ((s.cpu k).l "e") = 1 := by
  have hk := (inv_reach h).cpu k
  have hcx := hk.cwX (by omega)
  have hw1 := hk.cwW1 hp
  refine ⟨?_, by rw [hcx.1]; exact hcx.2, ?_⟩
  · step_simp hp progA_eq; simp [Store.set_def]
  · step_simp hp progA_eq; simp [Store.set_def, hw1]

/-! ## A writable entry stays writable -/

/-- A step writes memory only at the word its instruction names. -/
theorem step_g_name (prog : List Instr) (s : Sys n) (k : Fin n) (v : Nat) (w : String)
    (hw : ∀ ins r, prog[(s.cpu k).pc]? = some ins → ins.wref? = some r → r.name ≠ w) (i : Nat) :
    (step prog s k v).g w i = s.g w i := by
  unfold step
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · rfl
  · have hw' := hw ins
    cases ins with
    | store r e => have := hw' r hins rfl; simp [execInstr, Store.set_def, Ne.symm this]
    | fetchAdd x r e => have := hw' r hins rfl; simp [execInstr, Store.set_def, Ne.symm this]
    | xchg x r e => have := hw' r hins rfl; simp [execInstr, Store.set_def, Ne.symm this]
    | cas x r a b =>
      have := hw' r hins rfl
      simp only [execInstr]
      split <;> simp [Store.set_def, Ne.symm this]
    | _ => simp [execInstr]

/-- The pcs of the stores to an entry or its permission. -/
def entryStores : List Nat := [29, 30, 65, 99, 100, 136, 147, 151, 152, 181]

def wCheck : Bool :=
  (List.range progA.length).all fun pc =>
    match progA[pc]? with
    | none => true
    | some ins =>
      match ins.wref? with
      | some r => !(r.name == "pte" || r.name == "prm") || entryStores.contains pc
      | none => true

set_option maxRecDepth 100000 in
theorem w_check : wCheck = true := by decide +kernel

/-- Every write of an entry or a permission is one of the ten stores. -/
theorem entry_write {pc : Nat} {ins : Instr} {r : Ref} (hins : progA[pc]? = some ins)
    (hr : ins.wref? = some r) (hn : r.name = "pte" ∨ r.name = "prm") : pc ∈ entryStores := by
  have hlt : pc < progA.length := (List.getElem?_eq_some_iff.1 hins).1
  have := List.all_eq_true.1 w_check pc (List.mem_range.2 hlt)
  simp only [hins, hr] at this
  rcases hn with e | e <;> simpa [e] using this

set_option maxRecDepth 100000 in
/-- An entry mapped writable stays mapped writable, on the same
frame, across a step of any CPU that is not, on this very entry, at
the write-protect of a share (pc 65, fork's narrowing) or at an
unmap's clear (pc 181); a CPU that is, is in a section of the
entry's own space's lock (`eE`, `holds`). -/
theorem writable_kept (h : Reach progA (init n) s) (e : Nat) (he : s.g "pte" e ≠ 0) (hw : s.g "prm" e = 1)
    (k : Fin n) (v : Nat)
    (hk : ¬ (((s.cpu k).pc = 65 ∨ (s.cpu k).pc = 181) ∧ (s.cpu k).l "e" = e)) :
    (step progA s k v).g "pte" e = s.g "pte" e ∧ (step progA s k v).g "prm" e = 1 := by
  have hc := (inv_reach h).cpu k
  by_cases hm : (s.cpu k).pc ∈ entryStores
  · have hem := hc.empty
    have hcw := hc.cwCow
    have hw1 := hc.cwW1
    have hne : ∀ x, s.g "pte" x = 0 → x ≠ e := fun x hx ee => he (ee ▸ hx)
    have hne8 : ∀ x, s.g "prm" x = 8 → x ≠ e := fun x hx ee => by rw [ee, hw] at hx; omega
    simp only [entryStores, List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · have := hne _ (hem (by omega)); step_simp hp progA_eq; simp [Store.set_def, Ne.symm this, hw]
    · have := hne _ (hem (by omega)); step_simp hp progA_eq; simp [Store.set_def, Ne.symm this, hw]
    · have : (s.cpu k).l "e" ≠ e := fun ee => hk ⟨Or.inl hp, ee⟩
      step_simp hp progA_eq; simp [Store.set_def, Ne.symm this, hw]
    · have := hne _ (hem (by omega)); step_simp hp progA_eq; simp [Store.set_def, Ne.symm this, hw]
    · have := hne _ (hem (by omega)); step_simp hp progA_eq; simp [Store.set_def, Ne.symm this, hw]
    · have h1 := hw1 hp
      step_simp hp progA_eq
      refine ⟨by simp [Store.set_def], ?_⟩
      simp only [Store.set_def]; split <;> simp_all
    · have := hne8 _ (hcw (by omega)); step_simp hp progA_eq; simp [Store.set_def, Ne.symm this, hw]
    · have := hne _ (hem (by omega)); step_simp hp progA_eq; simp [Store.set_def, Ne.symm this, hw]
    · have := hne _ (hem (by omega)); step_simp hp progA_eq; simp [Store.set_def, Ne.symm this, hw]
    · have : (s.cpu k).l "e" ≠ e := fun ee => hk ⟨Or.inr hp, ee⟩
      step_simp hp progA_eq; simp [Store.set_def, Ne.symm this, hw]
  · have key : ∀ w, w = "pte" ∨ w = "prm" → ∀ i, (step progA s k v).g w i = s.g w i := fun w hw' =>
      step_g_name progA s k v w (fun ins r hins hr hn => hm (entry_write hins hr (hn ▸ hw')))
    exact ⟨key _ (Or.inl rfl) e, by rw [key _ (Or.inr rfl) e]; exact hw⟩

end VM.Cow
