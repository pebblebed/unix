-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.runqueue3_qs
import model.Frame
import model.Refine

/-!
# scheduler/runqueue3_qstep.lean

WHAT ONE STEP OF scheduler/runqueue3.lean's PROGRAM DOES TO THE
LISTS (`q_step`): from a state with the program's invariant, the
lists after a step of one CPU are the lists before, but for the
list that CPU's `i` names, and that one

    39          loses its head, the CPU's `t` (the pop)
    118, 120    loses the CPU's `t`, from anywhere (the requeue's
                unlink)
    130, 134    gains the CPU's `t` at its tail (the requeue's
                link); `t` was on no list
    178, 182    the same (the enqueue's link)
    otherwise   is as it was

The lists are the chains from the head words by the link word; a
state has at most one family of them (`Lists.unique`).

scheduler/runqueue3_qs.lean proves that each of the seven stores
keeps the invariant and builds the new lists inside that proof.
This file states what they are. It is of the program ALONE and of
ONE STEP; nothing here is a statement about the kernel. The bound
by level with lenders (scheduler/whole4_jp.lean, Linear PEB-1181)
reads the joined system's lists through it.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 4000

namespace Scheduler.RunQueue3
open Model

variable {n : Nat}

/-- `Q` is the lists of state `s`: every list the chain from its head
word by the link word. -/
def Lists (s : Sys n) (Q : Nat → List Nat) : Prop :=
  ∀ i, Chain (Nxt s) (s.g "qhead" i) (Q i)

theorem Lists.unique {s : Sys n} {Q Q' : Nat → List Nat} (h : Lists s Q) (h' : Lists s Q')
    (i : Nat) : Q i = Q' i :=
  Chain.unique (R := Nxt s) (fun _ _ _ a b => Nxt_functional a b) (h i) (h' i)

/-- The list at `i` is any chain from its head word. -/
theorem Lists.at_unique {s : Sys n} {Q : Nat → List Nat} (h : Lists s Q) {i h0 : Nat}
    {L : List Nat} (e : s.g "qhead" i = h0) (hc : Chain (Nxt s) h0 L) : Q i = L :=
  Chain.unique (R := Nxt s) (fun _ _ _ a b => Nxt_functional a b) (h i) (e ▸ hc)

/-- What one step of a CPU does to the lists. `c` is the CPU
BEFORE the step: its pc and its locals `i` and `t` are read in the
state stepped from. At a pc outside the seven, `c.l "i"` may name
no list; the last clause is then true of whatever it names, and the
first says every other list is as it was. -/
def QStep (c : Cpu) (Q Q' : Nat → List Nat) : Prop :=
  (∀ j, j ≠ c.l "i" → Q' j = Q j) ∧
  (c.pc = 39 → Q (c.l "i") = c.l "t" :: Q' (c.l "i")) ∧
  ((c.pc = 118 ∨ c.pc = 120) →
    ∃ l1 l2, Q (c.l "i") = l1 ++ c.l "t" :: l2 ∧ Q' (c.l "i") = l1 ++ l2) ∧
  ((c.pc = 130 ∨ c.pc = 134 ∨ c.pc = 178 ∨ c.pc = 182) →
    Q' (c.l "i") = Q (c.l "i") ++ [c.l "t"] ∧ ∀ j, c.l "t" ∉ Q j) ∧
  ((c.pc ≠ 39 ∧ c.pc ≠ 118 ∧ c.pc ≠ 120 ∧ c.pc ≠ 130 ∧ c.pc ≠ 134 ∧ c.pc ≠ 178 ∧
      c.pc ≠ 182) → Q' (c.l "i") = Q (c.l "i"))

/-- A list whose head word and whose members' link words are as
they were is as it was. -/
theorem list_frame {s s' : Sys n} {Q Q' : Nat → List Nat} (hQ : QOK s Q) (hQ' : Lists s' Q')
    (j : Nat) (hh : s'.g "qhead" j = s.g "qhead" j)
    (hn : ∀ a, a ∈ Q j → s'.g "qnext" a = s.g "qnext" a) : Q' j = Q j := by
  refine Chain.unique (R := Nxt s') (fun _ _ _ a b => Nxt_functional a b) (hQ' j) ?_
  rw [hh]
  exact (hQ.chain j).congr_on (fun a ha b => by unfold Nxt; rw [hn a ha])

/-- The instructions that write no head word and no link word. -/
private def listPcs : List Nat := [39, 118, 120, 126, 130, 134, 174, 178, 182]

private theorem quiet_tbl : allPcs prog 191 listPcs.contains
    (fun _ i => i.keepsW "qhead" && i.keepsW "qnext") = true := by decide +kernel

/-- **What a step does to the lists.** `Q'` is the lists of the
state after: that state determines them (`Lists.unique`, the link
word being a function), and it has them, since the step keeps the
invariant (scheduler/runqueue3_st.lean's `inv_step`) and the
invariant's lists are chains (`QOK.chain`); so the hypothesis is
never vacuous.

Two more instructions store a link word and are not among the
seven: 126 and 174 clear the link word of the CPU's own thread,
which is then on no list (`QOK.movNQ` for the requeue's, moving;
`QOK.ownNQ` for the enqueue's, owned), so no chain reads it. -/
theorem q_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) {Q Q' : Nat → List Nat}
    (hQ : QOK s Q) (hQ' : Lists (step prog s k v) Q') : QStep (s.cpu k) Q Q' := by
  have hK := hQ.cpus k
  by_cases hm : (s.cpu k).pc ∈ listPcs
  · simp only [listPcs, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hp | hp | hp | hp | hp | hp | hp | hp | hp
    · -- 39: the pop
      have e : step prog s k v =
          { s with g := s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "nx"),
                   cpu := upd s.cpu k { s.cpu k with pc := 40 } } := by
        step_simp hp
      rw [e] at hQ'
      obtain ⟨⟨ht0, _, _, _, hhd, _⟩, hnxe⟩ := hK.s32 hp
      have hc := hQ.chain ((s.cpu k).l "i")
      rw [hhd] at hc
      obtain ⟨nx', L, eL, hr, hcL⟩ := hc.uncons ht0
      have enx : (s.cpu k).l "nx" = nx' := hnxe.trans hr
      have hi' : Q' ((s.cpu k).l "i") = L :=
        hQ'.at_unique (h0 := (s.cpu k).l "nx") (by simp [Store.set_def])
          ((show Chain (Nxt s) ((s.cpu k).l "nx") L by rw [enx]; exact hcL).congr_on
            (fun a _ b => by simp [Nxt, Store.set_def]))
      refine ⟨fun j hj => list_frame hQ hQ' j (by simp [Store.set_def, hj])
        (fun _ _ => by simp [Store.set_def]), fun _ => by rw [hi', eL], fun hu => ?_,
        fun hl => ?_, fun hne => ?_⟩ <;> omega
    · -- 118: the unlink of a head
      have e : step prog s k v =
          { s with g := s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "nx"),
                   cpu := upd s.cpu k { s.cpu k with pc := 119 } } := by
        step_simp hp
      rw [e] at hQ'
      obtain ⟨l1, l2, e0, hpv, _, _, _⟩ := h.rm_facts hQ (Or.inl hp)
      have hl1 : l1 = [] := nil_of_last_zero
        (fun a ha => hQ.ne_zero (i := (s.cpu k).l "i") (by
          rw [e0]; exact List.mem_append_left _ ha))
        (by rw [← hpv]; exact hK.pv118 hp)
      subst hl1
      have hc := hQ.chain ((s.cpu k).l "i")
      rw [e0] at hc
      obtain ⟨_, _, nx', hr, hcL⟩ := Chain.cons_inv hc
      have enx : (s.cpu k).l "nx" = nx' := (hK.nxRm (by omega)).trans hr
      have hi' : Q' ((s.cpu k).l "i") = l2 :=
        hQ'.at_unique (h0 := (s.cpu k).l "nx") (by simp [Store.set_def])
          ((show Chain (Nxt s) ((s.cpu k).l "nx") l2 by rw [enx]; exact hcL).congr_on
            (fun a _ b => by simp [Nxt, Store.set_def]))
      refine ⟨fun j hj => list_frame hQ hQ' j (by simp [Store.set_def, hj])
        (fun _ _ => by simp [Store.set_def]), fun h39 => ?_, fun _ => ⟨[], l2, e0, by simpa using hi'⟩,
        fun hl => ?_, fun hne => ?_⟩ <;> omega
    · -- 120: the unlink after a predecessor
      have e : step prog s k v =
          { s with g := s.g.set "qnext" ((s.cpu k).l "pv") ((s.cpu k).l "nx"),
                   cpu := upd s.cpu k { s.cpu k with pc := 121 } } := by
        step_simp hp
      rw [e] at hQ'
      obtain ⟨l1, l2, e0, hpv, _, _, _⟩ := h.rm_facts hQ (Or.inr hp)
      have hlast := last_of_getD hpv (hK.pv120 hp)
      have hpvin : (s.cpu k).l "pv" ∈ Q ((s.cpu k).l "i") := by
        rw [e0]; exact List.mem_append_left _ (mem_of_getLast? hlast)
      have hc := hQ.chain ((s.cpu k).l "i")
      rw [e0] at hc
      have hnd : (l1 ++ (s.cpu k).l "t" :: l2).Nodup := e0 ▸ hQ.nodup ((s.cpu k).l "i")
      have hi' : Q' ((s.cpu k).l "i") = l1 ++ l2 := by
        refine Chain.unique (R := Nxt _) (fun _ _ _ a b => Nxt_functional a b) (hQ' _) ?_
        exact hc.erase_mid hnd hlast (hK.nxRm (by omega)).symm (fun _ _ => Nxt_functional)
          (fun x _ hx b => by simp [Nxt, Store.set_def, hx]) (by simp [Nxt, Store.set_def])
      refine ⟨fun j hj => list_frame hQ hQ' j (by simp [Store.set_def]) (fun a ha => ?_),
        fun h39 => ?_, fun _ => ⟨l1, l2, e0, hi'⟩, fun hl => ?_, fun hne => ?_⟩
      · have : a ≠ (s.cpu k).l "pv" := fun ea => hj (hQ.disj _ _ _ (ea ▸ ha) hpvin)
        simp [Store.set_def, this]
      all_goals omega
    · -- 126: the moving thread's link word, cleared; it is on no list
      have e : step prog s k v =
          { s with g := s.g.set "qnext" ((s.cpu k).l "t") 0,
                   cpu := upd s.cpu k { s.cpu k with pc := 127 } } := by
        step_simp hp
      rw [e] at hQ'
      have hoff : ∀ j, (s.cpu k).l "t" ∉ Q j := fun j => hQ.movNQ k _ j ⟨rfl, by omega⟩
      have all : ∀ j, Q' j = Q j := fun j => list_frame hQ hQ' j (by simp [Store.set_def])
        (fun a ha => by
          have : a ≠ (s.cpu k).l "t" := fun ea => hoff j (ea ▸ ha)
          simp [Store.set_def, this])
      refine ⟨fun j _ => all j, fun h39 => ?_, fun hu => ?_, fun hl => ?_, fun _ => all _⟩ <;>
        omega
    · -- 130: the requeue's link onto an empty list
      have e : step prog s k v =
          { s with g := s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "t"),
                   cpu := upd s.cpu k { s.cpu k with pc := 131 } } := by
        step_simp hp
      rw [e] at hQ'
      have hn0 := hK.next0 (by omega)
      have ht0 : (s.cpu k).l "t" ≠ 0 := by have := hK.t5 (by omega); omega
      have hoff : ∀ j, (s.cpu k).l "t" ∉ Q j := fun j => hQ.movNQ k _ j ⟨rfl, by omega⟩
      have hnil : Q ((s.cpu k).l "i") = [] := by
        have := hQ.chain ((s.cpu k).l "i"); rw [hK.head0 (by omega)] at this; exact this.zero
      have hi' : Q' ((s.cpu k).l "i") = Q ((s.cpu k).l "i") ++ [(s.cpu k).l "t"] := by
        rw [hnil]
        exact hQ'.at_unique (h0 := (s.cpu k).l "t") (by simp [Store.set_def])
          (.cons ht0 (by simp [Nxt, Store.set_def]; exact hn0) .nil)
      refine ⟨fun j hj => list_frame hQ hQ' j (by simp [Store.set_def, hj])
        (fun _ _ => by simp [Store.set_def]), fun h39 => ?_, fun hu => ?_, fun _ => ⟨hi', hoff⟩,
        fun hne => ?_⟩ <;> omega
    · -- 134: the requeue's link after the last
      have e : step prog s k v =
          { s with g := s.g.set "qnext" ((s.cpu k).l "tl") ((s.cpu k).l "t"),
                   cpu := upd s.cpu k { s.cpu k with pc := 135 } } := by
        step_simp hp
      rw [e] at hQ'
      have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
      have hi := hK.iIns (by omega)
      have hlev := hK.pRq (by omega)
      have hn0 := hK.next0 (by omega)
      have ht0 : (s.cpu k).l "t" ≠ 0 := by have := hK.t5 (by omega); omega
      have hoff : ∀ j, (s.cpu k).l "t" ∉ Q j := fun j => hQ.movNQ k _ j ⟨rfl, by omega⟩
      have hne : Q ((s.cpu k).l "i") ≠ [] := fun en => by
        have := hQ.chain ((s.cpu k).l "i"); rw [en] at this
        cases hq : s.g "qhead" ((s.cpu k).l "i") with
        | zero => exact hK.headNe (by omega) hq
        | succ m => rw [hq] at this; cases this
      obtain ⟨a, hl⟩ := getLast?_of_ne_nil hne
      have htl : (s.cpu k).l "tl" = a :=
        (hK.tl (by omega)).trans (hQ.tail ((s.cpu k).l "i") a hl (fun c hc => by
          by_cases hck : c = k
          · subst hck; unfold stale at hc; omega
          · exact h.no_stale hQ hkc hlev c hck (hi ▸ hc)))
      have hain : a ∈ Q ((s.cpu k).l "i") := mem_of_getLast? hl
      have hta : (s.cpu k).l "t" ≠ a := fun ea => hoff _ (ea ▸ hain)
      rw [htl] at hQ'
      have hi' : Q' ((s.cpu k).l "i") = Q ((s.cpu k).l "i") ++ [(s.cpu k).l "t"] := by
        refine hQ'.at_unique (h0 := s.g "qhead" ((s.cpu k).l "i")) (by simp [Store.set_def]) ?_
        exact (hQ.chain ((s.cpu k).l "i")).append_last (hQ.nodup ((s.cpu k).l "i")) hl
          (fun x _ hx b => by simp [Nxt, Store.set_def, hx]) (by simp [Nxt, Store.set_def]) ht0
          (by simp [Nxt, Store.set_def, hta]; exact hn0)
      refine ⟨fun j hj => list_frame hQ hQ' j (by simp [Store.set_def]) (fun b hb => ?_),
        fun h39 => ?_, fun hu => ?_, fun _ => ⟨hi', hoff⟩, fun hne' => ?_⟩
      · have : b ≠ a := fun ea => hj (hQ.disj _ _ _ (ea ▸ hb) hain)
        simp [Store.set_def, this]
      all_goals omega
    · -- 174: the enqueue's thread's link word, cleared; it is on no list
      have e : step prog s k v =
          { s with g := s.g.set "qnext" ((s.cpu k).l "t") 0,
                   cpu := upd s.cpu k { s.cpu k with pc := 175 } } := by
        step_simp hp
      rw [e] at hQ'
      have hown : own (s.cpu k) ((s.cpu k).l "t") :=
        Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩)))
      have hoff : ∀ j, (s.cpu k).l "t" ∉ Q j :=
        fun j => hQ.ownNQ k _ j hown (by unfold insDone; omega)
      have all : ∀ j, Q' j = Q j := fun j => list_frame hQ hQ' j (by simp [Store.set_def])
        (fun a ha => by
          have : a ≠ (s.cpu k).l "t" := fun ea => hoff j (ea ▸ ha)
          simp [Store.set_def, this])
      refine ⟨fun j _ => all j, fun h39 => ?_, fun hu => ?_, fun hl => ?_, fun _ => all _⟩ <;>
        omega
    · -- 178: the enqueue's link onto an empty list
      have e : step prog s k v =
          { s with g := s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "t"),
                   cpu := upd s.cpu k { s.cpu k with pc := 179 } } := by
        step_simp hp
      rw [e] at hQ'
      have hn0 := hK.next0 (by omega)
      have ht0 := hK.tEnq (by omega)
      have hown : own (s.cpu k) ((s.cpu k).l "t") :=
        Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩)))
      have hoff : ∀ j, (s.cpu k).l "t" ∉ Q j :=
        fun j => hQ.ownNQ k _ j hown (by unfold insDone; omega)
      have hnil : Q ((s.cpu k).l "i") = [] := by
        have := hQ.chain ((s.cpu k).l "i"); rw [hK.head0 (by omega)] at this; exact this.zero
      have hi' : Q' ((s.cpu k).l "i") = Q ((s.cpu k).l "i") ++ [(s.cpu k).l "t"] := by
        rw [hnil]
        exact hQ'.at_unique (h0 := (s.cpu k).l "t") (by simp [Store.set_def])
          (.cons ht0 (by simp [Nxt, Store.set_def]; exact hn0) .nil)
      refine ⟨fun j hj => list_frame hQ hQ' j (by simp [Store.set_def, hj])
        (fun _ _ => by simp [Store.set_def]), fun h39 => ?_, fun hu => ?_, fun _ => ⟨hi', hoff⟩,
        fun hne => ?_⟩ <;> omega
    · -- 182: the enqueue's link after the last
      have e : step prog s k v =
          { s with g := s.g.set "qnext" ((s.cpu k).l "tl") ((s.cpu k).l "t"),
                   cpu := upd s.cpu k { s.cpu k with pc := 183 } } := by
        step_simp hp
      rw [e] at hQ'
      have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
      have hi := hK.iIns (by omega)
      have hlev := hK.pIns (by omega)
      have hn0 := hK.next0 (by omega)
      have ht0 := hK.tEnq (by omega)
      have hown : own (s.cpu k) ((s.cpu k).l "t") :=
        Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩)))
      have hoff : ∀ j, (s.cpu k).l "t" ∉ Q j :=
        fun j => hQ.ownNQ k _ j hown (by unfold insDone; omega)
      have hne : Q ((s.cpu k).l "i") ≠ [] := fun en => by
        have := hQ.chain ((s.cpu k).l "i"); rw [en] at this
        cases hq : s.g "qhead" ((s.cpu k).l "i") with
        | zero => exact hK.headNe (by omega) hq
        | succ m => rw [hq] at this; cases this
      obtain ⟨a, hl⟩ := getLast?_of_ne_nil hne
      have htl : (s.cpu k).l "tl" = a :=
        (hK.tl (by omega)).trans (hQ.tail ((s.cpu k).l "i") a hl (fun c hc => by
          by_cases hck : c = k
          · subst hck; unfold stale at hc; omega
          · exact h.no_stale hQ hkc hlev c hck (hi ▸ hc)))
      have hain : a ∈ Q ((s.cpu k).l "i") := mem_of_getLast? hl
      have hta : (s.cpu k).l "t" ≠ a := fun ea => hoff _ (ea ▸ hain)
      rw [htl] at hQ'
      have hi' : Q' ((s.cpu k).l "i") = Q ((s.cpu k).l "i") ++ [(s.cpu k).l "t"] := by
        refine hQ'.at_unique (h0 := s.g "qhead" ((s.cpu k).l "i")) (by simp [Store.set_def]) ?_
        exact (hQ.chain ((s.cpu k).l "i")).append_last (hQ.nodup ((s.cpu k).l "i")) hl
          (fun x _ hx b => by simp [Nxt, Store.set_def, hx]) (by simp [Nxt, Store.set_def]) ht0
          (by simp [Nxt, Store.set_def, hta]; exact hn0)
      refine ⟨fun j hj => list_frame hQ hQ' j (by simp [Store.set_def]) (fun b hb => ?_),
        fun h39 => ?_, fun hu => ?_, fun _ => ⟨hi', hoff⟩, fun hne' => ?_⟩
      · have : b ≠ a := fun ea => hj (hQ.disj _ _ _ (ea ▸ hb) hain)
        simp [Store.set_def, this]
      all_goals omega
  · have hm' := hm
    simp only [listPcs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hm'
    have all : ∀ j, Q' j = Q j := by
      by_cases bound : (s.cpu k).pc < 191
      · obtain ⟨i, hi, chk⟩ := allPcs_get quiet_tbl bound (by simpa using hm)
        simp only [Bool.and_eq_true] at chk
        exact fun j => list_frame hQ hQ' j
          (step_keepsW (fun ins h' => by rw [hi] at h'; cases h'; exact chk.1) j)
          (fun a _ => step_keepsW (fun ins h' => by rw [hi] at h'; cases h'; exact chk.2) a)
      · have endPC : prog[(s.cpu k).pc]? = none :=
          List.getElem?_eq_none (by rw [prog_length]; omega)
        rw [step_none endPC] at hQ'
        exact fun j => (Lists.unique hQ' hQ.chain j)
    refine ⟨fun j _ => all j, fun h39 => ?_, fun hu => ?_, fun hl => ?_, fun _ => all _⟩ <;> omega

/-- info: 'Scheduler.RunQueue3.q_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms q_step

end Scheduler.RunQueue3
