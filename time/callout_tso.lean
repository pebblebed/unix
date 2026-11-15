-- Copyright 2026 Pebblebed Management Company, LLC.
import time.callout_thm
import model.Lag

/-!
# time/callout_tso.lean

The callouts under x86-TSO (model/TSO.lean), by the lag theorem
(model/Lag.lean; PLAN.md, "Memory model").

The program's plain stores are the tick's count, the list stores (a
head, a link, a back link, the cursor, the hint) and the fields of a
callout; a CPU reads with its own stores pending: the tick's count
again (3, 9), and inside the section of its own list's lock the pass
(its loads of a deadline, a link and a back link of a callout on the
list, of the hint and of its tick count, 36 to 51, 68 and 69, after
its stores of the hint and the cursor) and the set (its loads of the
hint and the head, 110 and 114, after its stores of the callout's
fields). The pass's unlink and disarm are drained by the exchange
into `crun` that follows them (61), so its loads of the function and
the argument, the release, and the function's call outside the lock
are made with nothing pending; the cancel reads everything it reads
before its first store, and its load of `crun` (161) is outside every
window. The windows `Wb` are those stretches. What is loaded there is
a word no other CPU writes: the CPU's own tick count; or, inside its
own list's lock section, that list's head and hint and the links,
back links and deadlines of the callouts on it (`Stab`). That no
other CPU writes them is the SC invariant's: the lock excludes the
other writers of that list (`write_apart`), and a callout a set is
filling is on no list.

The tick stub's unlocked peek at the hint is a read of any value in
the program (time/callout.lean), so it is not a load here and
nothing is asked of it.

`callout_tso`: every state the machine reaches has an SC-reachable
drained view, so time/callout_thm.lean's theorems hold of it
(`fn_due_tso`, `cancel_sync_tso`, `run_due_clean_tso` and the rest
by `lag_view_transfer`); `callout_buffers_tso`: outside the windows a
CPU has nothing pending, in particular at every lock acquire and
after every release.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Time.Callout
open Model

variable {n : Nat}

/-! ## The windows and the per-instruction check -/

/-- The windows: from a plain store to the next locked instruction. -/
def Wb (pc : Nat) : Bool :=
  decide (pc ≤ 21 ∨ (29 ≤ pc ∧ pc ≤ 31) ∨ (33 ≤ pc ∧ pc ≤ 61) ∨ (66 ≤ pc ∧ pc ≤ 75) ∨ (84 ≤ pc ∧ pc ≤ 88) ∨
          (106 ≤ pc ∧ pc ≤ 122) ∨ pc = 128 ∨ (149 ≤ pc ∧ pc ≤ 160) ∨ pc = 165 ∨ 171 ≤ pc)

/-- The pass with a load of one of its list's callouts still ahead. -/
def passB (pc : Nat) : Bool := decide (29 ≤ pc ∧ pc ≤ 51)
/-- A CPU with a load of its own list's head or hint still ahead. -/
def ownB (pc : Nat) : Bool :=
  decide ((29 ≤ pc ∧ pc ≤ 51) ∨ (66 ≤ pc ∧ pc ≤ 69) ∨ (106 ≤ pc ∧ pc ≤ 114))

def stabW (w : String) : Bool :=
  w == "ticks" || w == "chead" || w == "cmin" || w == "dl" || w == "cnext" || w == "cprev"

/-- A plain load in a window. -/
def chkLoad (pc : Nat) : Instr → Bool
  | .load _ r => !Wb pc || r == Ref.at "ticks" .cpu ||
      ((pc == 37 || pc == 69) && r == Ref.at "ticks" (.var "me")) ||
      ((pc == 39 || pc == 68 || pc == 110) && r == Ref.at "cmin" (.var "me")) ||
      (pc == 114 && r == Ref.at "chead" (.var "me")) ||
      (pc == 36 && r == Ref.at "dl" (.var "cu")) || (pc == 43 && r == Ref.at "cnext" (.var "cu")) ||
      (pc == 50 && r == Ref.at "cprev" (.var "rc")) || (pc == 51 && r == Ref.at "cnext" (.var "rc"))
  | _ => true

/-- A write of a tick count or of a list word. -/
def chkWrite (pc : Nat) (ins : Instr) : Bool :=
  match ins.wref? with
  | some r => !stabW r.name ||
      (pc == 4 && r == Ref.at "ticks" .cpu) ||
      (pc == 29 && r == Ref.at "cmin" (.var "me")) ||
      (pc == 41 && r == Ref.at "cmin" (.var "me")) ||
      (pc == 54 && r == Ref.at "chead" (.var "me")) ||
      (pc == 56 && r == Ref.at "cnext" (.var "pv")) ||
      (pc == 58 && r == Ref.at "cprev" (.var "nx")) ||
      (pc == 106 && r == Ref.at "dl" (.var "co")) ||
      (pc == 112 && r == Ref.at "cmin" (.var "me")) ||
      (pc == 115 && r == Ref.at "cnext" (.var "co")) ||
      (pc == 116 && r == Ref.at "cprev" (.var "co")) ||
      (pc == 119 && r == Ref.at "cprev" (.var "cu")) ||
      (pc == 121 && r == Ref.at "chead" (.var "me")) ||
      (pc == 152 && r == Ref.at "chead" (.var "cc")) ||
      (pc == 154 && r == Ref.at "cnext" (.var "pv")) ||
      (pc == 156 && r == Ref.at "cprev" (.var "nx"))
  | none => true

/-- A non-draining instruction of a window that steps to where a load
of the list is still ahead comes from such a place, and if the load
is of a callout on the list it writes no head and no link. -/
def chkOwn (pc : Nat) (ins : Instr) : Bool :=
  !Wb pc || ins.drains || (ins.nextPcs pc).all fun q =>
    (!ownB q || ownB pc) &&
    (!passB q || (passB pc &&
      (match ins.wref? with | some r => !(r.name == "chead" || r.name == "cnext") | none => true)))

def insCheck (pc : Nat) (ins : Instr) : Bool :=
  chkLoad pc ins && chkWrite pc ins && chkOwn pc ins

def progCheck : Bool :=
  (List.range progL.length).all fun pc =>
    match progL[pc]? with
    | none => true
    | some ins => insCheck pc ins

set_option maxRecDepth 100000 in
theorem prog_check : progCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem windows_check : windowsCheck progL Wb = true := by decide +kernel

theorem windows : Windows prog (fun pc => Wb pc = true) := by
  rw [prog_eq]; exact Windows.of_check windows_check

theorem key (pc : Nat) (ins : Instr) (hins : prog[pc]? = some ins) :
    chkLoad pc ins = true ∧ chkWrite pc ins = true ∧ chkOwn pc ins = true := by
  rw [prog_eq] at hins
  have hlt : pc < progL.length := (List.getElem?_eq_some_iff.1 hins).1
  have := List.all_eq_true.1 prog_check pc (List.mem_range.2 hlt)
  simpa [hins, insCheck, and_assoc] using this

/-- A written tick count or list word, by pc. -/
theorem write_where {pc : Nat} {ins : Instr} {r : Ref} (hins : prog[pc]? = some ins)
    (hr : ins.wref? = some r) (hn : stabW r.name = true) :
    (pc = 4 ∧ r = Ref.at "ticks" .cpu) ∨
    (pc = 29 ∧ r = Ref.at "cmin" (.var "me")) ∨
    (pc = 41 ∧ r = Ref.at "cmin" (.var "me")) ∨
    (pc = 54 ∧ r = Ref.at "chead" (.var "me")) ∨
    (pc = 56 ∧ r = Ref.at "cnext" (.var "pv")) ∨
    (pc = 58 ∧ r = Ref.at "cprev" (.var "nx")) ∨
    (pc = 106 ∧ r = Ref.at "dl" (.var "co")) ∨
    (pc = 112 ∧ r = Ref.at "cmin" (.var "me")) ∨
    (pc = 115 ∧ r = Ref.at "cnext" (.var "co")) ∨
    (pc = 116 ∧ r = Ref.at "cprev" (.var "co")) ∨
    (pc = 119 ∧ r = Ref.at "cprev" (.var "cu")) ∨
    (pc = 121 ∧ r = Ref.at "chead" (.var "me")) ∨
    (pc = 152 ∧ r = Ref.at "chead" (.var "cc")) ∨
    (pc = 154 ∧ r = Ref.at "cnext" (.var "pv")) ∨
    (pc = 156 ∧ r = Ref.at "cprev" (.var "nx")) := by
  have h := (key pc ins hins).2.1
  simp only [chkWrite, hr, hn, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, or_assoc] at h
  exact h

/-! ## What the SC invariant gives -/

section sc
variable {s : Sys n}

/-- The callout behind an unlink that is not at the head is on the
list. -/
theorem Inv.pv_mem {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (hc : inCrit (s.cpu k))
    (hw : ¬ prevWin (s.cpu k)) {x pv : Nat} (hx : x ∈ Q (lq (s.cpu k))) (hpv : pv = s.g "cprev" x)
    (hnz : pv ≠ 0) : pv ∈ Q (lq (s.cpu k)) := by
  obtain ⟨A, B, hQ, hp, -, -⟩ := h.at_gap hx (h.prev_ok k hc hw)
  have hA : A ≠ [] := by rintro rfl; exact hnz (hpv.trans hp)
  rw [hQ, hpv, hp]; exact List.mem_append_left _ (last0_mem hA)

/-- Inside its own list's lock section no other CPU writes the list's
head or hint, or a link, a back link or a deadline of a callout on
it. -/
theorem write_apart {Q : Nat → List Nat} (h : Inv s Q) {i j : Fin n} (hij : i ≠ j)
    (hj : ownSec (s.cpu j)) {ins : Instr} {r : Ref} (hins : prog[(s.cpu i).pc]? = some ins)
    (hr : ins.wref? = some r) :
    ¬ ((r.name = "chead" ∨ r.name = "cmin") ∧ r.eval (s.cpu i) = (s.cpu j).id) ∧
    ∀ m ∈ Q (s.cpu j).id,
      ¬ ((r.name = "dl" ∨ r.name = "cnext" ∨ r.name = "cprev") ∧ r.eval (s.cpu i) = m) := by
  have hc := h.cpu i
  -- a write to list `lq i`'s own word, or to a callout on it, by `i` inside its section
  have own : inCrit (s.cpu i) → ∀ x, x = lq (s.cpu i) → x ≠ (s.cpu j).id := fun hi x e e' =>
    h.own_ne (Ne.symm hij) hi hj (e'.symm.trans e)
  have onl : inCrit (s.cpu i) → ∀ x, x ∈ Q (lq (s.cpu i)) → ∀ m ∈ Q (s.cpu j).id, x ≠ m :=
    fun hi x hx m hm e => h.own_ne (Ne.symm hij) hi hj (h.list_of hm (e ▸ hx))
  by_cases hn : stabW r.name = true
  · rcases write_where hins hr hn with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩
    · -- 4
      simp only [Ref.at, Ref.eval, Expr.eval, reduceCtorEq, String.reduceEq, false_or, or_false,
        true_and, false_and, not_false_eq_true, implies_true, and_true, true_or, or_true, and_self]
    · -- 29
      simp only [Ref.at, Ref.eval, Expr.eval, reduceCtorEq, String.reduceEq, false_or, or_false,
        true_and, false_and, not_false_eq_true, implies_true, and_true, true_or, or_true, and_self]
      exact fun e => own (Or.inl ⟨by omega, by omega⟩) _ (lq_me (Or.inl (by omega))).symm e
    · -- 41
      simp only [Ref.at, Ref.eval, Expr.eval, reduceCtorEq, String.reduceEq, false_or, or_false,
        true_and, false_and, not_false_eq_true, implies_true, and_true, true_or, or_true, and_self]
      exact fun e => own (Or.inl ⟨by omega, by omega⟩) _ (lq_me (Or.inl (by omega))).symm e
    · -- 54
      simp only [Ref.at, Ref.eval, Expr.eval, reduceCtorEq, String.reduceEq, false_or, or_false,
        true_and, false_and, not_false_eq_true, implies_true, and_true, true_or, or_true, and_self]
      exact fun e => own (Or.inl ⟨by omega, by omega⟩) _ (lq_me (Or.inl (by omega))).symm e
    · -- 56
      simp only [Ref.at, Ref.eval, Expr.eval, reduceCtorEq, String.reduceEq, false_or, or_false,
        true_and, false_and, not_false_eq_true, implies_true, and_true, true_or, or_true, and_self]
      have hlq : lq (s.cpu i) = (s.cpu i).id := (lq_me (Or.inl (by omega))).trans (hc.me (by omega))
      have hm := h.pv_mem i (Or.inl ⟨by omega, by omega⟩) (by unfold prevWin; omega) (hlq ▸ hc.rcOn (by omega))
        (hc.pPv (by omega)) (hc.pMid hp)
      exact fun m hm' e => onl (Or.inl ⟨by omega, by omega⟩) _ hm m hm' e
    · -- 58
      simp only [Ref.at, Ref.eval, Expr.eval, reduceCtorEq, String.reduceEq, false_or, or_false,
        true_and, false_and, not_false_eq_true, implies_true, and_true, true_or, or_true, and_self]
      have hlq : lq (s.cpu i) = (s.cpu i).id := (lq_me (Or.inl (by omega))).trans (hc.me (by omega))
      have hm := (hc.pGap (by omega)).nx_mem (hc.pNxNZ hp)
      exact fun m hm' e => onl (Or.inl ⟨by omega, by omega⟩) _ (hlq ▸ hm) m hm' e
    · -- 106
      simp only [Ref.at, Ref.eval, Expr.eval, reduceCtorEq, String.reduceEq, false_or, or_false,
        true_and, false_and, not_false_eq_true, implies_true, and_true, true_or, or_true, and_self]
      exact fun m hm e => h.unlisted (h.setFresh i _ ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩ (by omega)).1 _ (e ▸ hm)
    · -- 112
      simp only [Ref.at, Ref.eval, Expr.eval, reduceCtorEq, String.reduceEq, false_or, or_false,
        true_and, false_and, not_false_eq_true, implies_true, and_true, true_or, or_true, and_self]
      exact fun e => own (Or.inr (Or.inl ⟨by omega, by omega⟩)) _ (lq_me (Or.inl (by omega))).symm e
    · -- 115
      simp only [Ref.at, Ref.eval, Expr.eval, reduceCtorEq, String.reduceEq, false_or, or_false,
        true_and, false_and, not_false_eq_true, implies_true, and_true, true_or, or_true, and_self]
      exact fun m hm e => h.unlisted (h.setFresh i _ ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩ (by omega)).1 _ (e ▸ hm)
    · -- 116
      simp only [Ref.at, Ref.eval, Expr.eval, reduceCtorEq, String.reduceEq, false_or, or_false,
        true_and, false_and, not_false_eq_true, implies_true, and_true, true_or, or_true, and_self]
      exact fun m hm e => h.unlisted (h.setFresh i _ ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩ (by omega)).1 _ (e ▸ hm)
    · -- 119
      simp only [Ref.at, Ref.eval, Expr.eval, reduceCtorEq, String.reduceEq, false_or, or_false,
        true_and, false_and, not_false_eq_true, implies_true, and_true, true_or, or_true, and_self]
      have hlq : lq (s.cpu i) = (s.cpu i).id := (lq_me (Or.inl (by omega))).trans (hc.me (by omega))
      have hm : (s.cpu i).l "cu" ∈ Q (s.cpu i).id := by
        rw [hc.sCu (by omega)]; exact (h.chain _).head_mem (hc.sCu (by omega) ▸ hc.sCuNZ hp)
      exact fun m hm' e => onl (Or.inr (Or.inl ⟨by omega, by omega⟩)) _ (hlq ▸ hm) m hm' e
    · -- 121
      simp only [Ref.at, Ref.eval, Expr.eval, reduceCtorEq, String.reduceEq, false_or, or_false,
        true_and, false_and, not_false_eq_true, implies_true, and_true, true_or, or_true, and_self]
      exact fun e => own (Or.inr (Or.inl ⟨by omega, by omega⟩)) _ (lq_me (Or.inl (by omega))).symm e
    · -- 152
      simp only [Ref.at, Ref.eval, Expr.eval, reduceCtorEq, String.reduceEq, false_or, or_false,
        true_and, false_and, not_false_eq_true, implies_true, and_true, true_or, or_true, and_self]
      exact fun e => own (Or.inr (Or.inr ⟨by omega, by omega⟩)) _ (lq_cc (by omega) (by omega)).symm e
    · -- 154
      simp only [Ref.at, Ref.eval, Expr.eval, reduceCtorEq, String.reduceEq, false_or, or_false,
        true_and, false_and, not_false_eq_true, implies_true, and_true, true_or, or_true, and_self]
      have hlq : lq (s.cpu i) = (s.cpu i).l "cc" := lq_cc (by omega) (by omega)
      have hm := h.pv_mem i (Or.inr (Or.inr ⟨by omega, by omega⟩)) (by unfold prevWin; omega) (hlq ▸ hc.cOn (by omega))
        (hc.cPv (by omega)) (hc.cPvM hp)
      exact fun m hm' e => onl (Or.inr (Or.inr ⟨by omega, by omega⟩)) _ hm m hm' e
    · -- 156
      simp only [Ref.at, Ref.eval, Expr.eval, reduceCtorEq, String.reduceEq, false_or, or_false,
        true_and, false_and, not_false_eq_true, implies_true, and_true, true_or, or_true, and_self]
      have hlq : lq (s.cpu i) = (s.cpu i).l "cc" := lq_cc (by omega) (by omega)
      have hm := (hc.cGap (by omega)).nx_mem (hc.cNxNZ hp)
      exact fun m hm' e => onl (Or.inr (Or.inr ⟨by omega, by omega⟩)) _ (hlq ▸ hm) m hm' e
  · refine ⟨fun ⟨e, _⟩ => hn ?_, fun m _ ⟨e, _⟩ => hn ?_⟩
    · rcases e with e | e <;> simp [stabW, e]
    · rcases e with e | e | e <;> simp [stabW, e]

end sc

/-! ## The stable set -/

/-- What a CPU may plainly load before it drains: its own tick count;
with such a load ahead inside its own list's section, the list's head
and hint; and in the pass, the links, back links and deadlines of the
callouts on the list. -/
def Stab (s : Sys n) (j : Fin n) (w : String) (x : Nat) : Prop :=
  (w = "ticks" ∧ x = (s.cpu j).id) ∨
  (ownB (s.cpu j).pc = true ∧ (w = "chead" ∨ w = "cmin") ∧ x = (s.cpu j).id) ∨
  (passB (s.cpu j).pc = true ∧ (w = "dl" ∨ w = "cnext" ∨ w = "cprev") ∧
    ∃ M, Chain (Nxt s.g) (s.g "chead" (s.cpu j).id) M ∧ x ∈ M)

theorem ownB_sec {c : Cpu} (h : ownB c.pc = true) : ownSec c := by
  simp only [ownB, decide_eq_true_eq] at h; unfold ownSec; omega
theorem passB_sec {c : Cpu} (h : passB c.pc = true) : ownSec c := by
  simp only [passB, decide_eq_true_eq] at h; unfold ownSec; omega

theorem stable : Stable (n := n) prog (fun pc => Wb pc = true) Stab where
  load := by
    intro s hr k x r hins hW
    obtain ⟨Q, h⟩ := inv_reach hr
    have hc := h.cpu k
    have hl := (key _ _ hins).1
    simp only [chkLoad, hW, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, or_assoc] at hl
    have hcu : scanAt (s.cpu k) → (s.cpu k).l "cu" ≠ 0 → (s.cpu k).l "cu" ∈ Q (s.cpu k).id := by
      intro hsc hnz
      obtain ⟨A, B, hcut, -⟩ := hc.scan hsc
      exact hcut.cu_mem hnz
    rcases hl with rfl | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, hc.me (by omega)⟩
    · exact Or.inr (Or.inl ⟨by simp only [ownB, decide_eq_true_eq]; omega, Or.inr rfl, hc.me (by omega)⟩)
    · exact Or.inr (Or.inl ⟨by simp [ownB, hp], Or.inl rfl, hc.me (by omega)⟩)
    · exact Or.inr (Or.inr ⟨by simp [passB, hp], Or.inl rfl, _, h.chain _,
        hcu (by unfold scanAt; omega) (hc.cuNZ (by omega))⟩)
    · exact Or.inr (Or.inr ⟨by simp [passB, hp], Or.inr (Or.inl rfl), _, h.chain _,
        hcu (by unfold scanAt; omega) (hc.cuNZ (by omega))⟩)
    · exact Or.inr (Or.inr ⟨by simp [passB, hp], Or.inr (Or.inr rfl), _, h.chain _, hc.rcOn (by omega)⟩)
    · exact Or.inr (Or.inr ⟨by simp [passB, hp], Or.inr (Or.inl rfl), _, h.chain _, hc.rcOn (by omega)⟩)
  own := by
    intro s hr k v ins hins hW hdr w x hst
    obtain ⟨Q, h⟩ := inv_reach hr
    obtain ⟨Q', h'⟩ := inv_reach (Reach.next k v hr)
    have hid : ((step prog s k v).cpu k).id = (s.cpu k).id := by rw [h'.ids k, h.ids k]
    have hns := (windows.noCtx _ _ hins hW).1
    have hmem := step_pc_mem s k v hins hns
    have hko := (key _ _ hins).2.2
    simp only [chkOwn, hW, hdr, Bool.not_true, Bool.false_or] at hko
    have hq := List.all_eq_true.1 hko _ hmem
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hq
    rcases hst with ⟨hw, hx⟩ | ⟨ho, hw, hx⟩ | ⟨hpb, hw, M, hM, hx⟩
    · exact Or.inl ⟨hw, hx.trans hid⟩
    · have ho0 : ownB (s.cpu k).pc = true := by
        rcases hq.1 with h1 | h1
        · rw [ho] at h1; cases h1
        · exact h1
      exact Or.inr (Or.inl ⟨ho0, hw, hx.trans hid⟩)
    · obtain ⟨hpb0, hwr⟩ : passB (s.cpu k).pc = true ∧ _ := by
        rcases hq.2 with h1 | h1
        · rw [hpb] at h1; cases h1
        · exact h1
      have hg : ∀ w, (w = "chead" ∨ w = "cnext") → ∀ y, (step prog s k v).g w y = s.g w y := by
        intro w hw y
        refine step_g_frame prog s k v hins (fun r hr ⟨e, _⟩ => ?_)
        rw [hr] at hwr
        rcases hw with hw | hw <;> simp [← e, hw] at hwr
      refine Or.inr (Or.inr ⟨hpb0, hw, M, ?_, hx⟩)
      rw [hid, hg "chead" (Or.inl rfl)] at hM
      exact hM.mono_on (fun a _ b hr => by
        unfold Nxt at *; rw [← hg "cnext" (Or.inr rfl) a]; exact hr)
  other := by
    intro s hr k j v hjk w x hst
    unfold Stab at hst ⊢
    rw [step_cpu_ne (prog := prog) s k j v hjk]
    rcases hst with h1 | h1 | ⟨hpb, hw, M, hM, hx⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · obtain ⟨Q, h⟩ := inv_reach hr
      rcases hprog : prog[(s.cpu k).pc]? with _ | ins
      · have : step prog s k v = s := by unfold step; rw [hprog]
        rw [this]; exact Or.inr (Or.inr ⟨hpb, hw, M, hM, hx⟩)
      · have hap := fun r hr => write_apart h (Ne.symm hjk) (passB_sec hpb) hprog (r := r) hr
        have hch : (step prog s k v).g "chead" (s.cpu j).id = s.g "chead" (s.cpu j).id :=
          step_g_frame prog s k v hprog (fun r hr ⟨e1, e2⟩ => (hap r hr).1 ⟨Or.inl e1.symm, e2.symm⟩)
        have hnx : ∀ m ∈ Q (s.cpu j).id, (step prog s k v).g "cnext" m = s.g "cnext" m :=
          fun m hm => step_g_frame prog s k v hprog
            (fun r hr ⟨e1, e2⟩ => (hap r hr).2 m hm ⟨Or.inr (Or.inl e1.symm), e2.symm⟩)
        have hMQ : M = Q (s.cpu j).id := list_is h hM
        refine Or.inr (Or.inr ⟨hpb, hw, M, ?_, hx⟩)
        rw [hch]
        exact hM.mono_on (fun a ha b hr => by
          unfold Nxt at *; rw [hnx a (hMQ ▸ ha)]; exact hr)
  apart := by
    intro s hr i j hij ins r hins hrf hst
    obtain ⟨Q, h⟩ := inv_reach hr
    rcases hst with ⟨hw, hx⟩ | ⟨ho, hw, hx⟩ | ⟨hpb, hw, M, hM, hx⟩
    · have hn : stabW r.name = true := by simp [stabW, hw]
      rcases write_where hins hrf hn with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
        ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
        ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> first
        | exact h.id_ne hij hx
        | simp [Ref.at] at hw
    · exact (write_apart h hij (ownB_sec ho) hins hrf).1 ⟨hw, hx⟩
    · exact (write_apart h hij (passB_sec hpb) hins hrf).2 _ (list_is h hM ▸ hx) ⟨hw, rfl⟩

/-! ## The theorems under TSO -/

section tso
variable {T : SysT n}

/-- Every state the machine reaches has an SC-reachable drained view. -/
theorem callout_tso (h : ReachT prog (initT n) T) : Reach prog (init n) T.view :=
  lag_view windows stable h

/-- A CPU outside the windows has nothing pending: at every lock
acquire, and after every release until its next plain store. -/
theorem callout_buffers_tso (h : ReachT prog (initT n) T) (j : Fin n)
    (hj : Wb (T.cpu j).pc = false) : T.buf j = [] :=
  lag_tso_empty windows stable h j (by simp [hj])

/-- Memory itself, with the buffers as they are, is the memory of an
SC-reachable state in which every CPU with nothing pending is as it
is here. -/
theorem callout_mem_tso (h : ReachT prog (initT n) T) :
    ∃ s : Sys n, Reach prog (init n) s ∧ s.g = T.g ∧ ∀ j, T.buf j = [] → s.cpu j = T.cpu j := by
  obtain ⟨s, hr, hg, -, hc⟩ := lag_tso_mem windows stable h
  exact ⟨s, hr, hg, hc⟩

/-- A function runs only past its deadline, on a callout disarmed and
off every list, named by its CPU's `crun`, outside every lock section,
in the drained view. -/
theorem fn_due_tso (h : ReachT prog (initT n) T) (k : Fin n) (hp : (T.cpu k).pc = 79) :
    T.view.g "dl" ((T.cpu k).l "rc") ≤ T.view.g "ticks" k.val ∧
    T.view.g "armed" ((T.cpu k).l "rc") = 0 ∧ T.view.g "ccpu" ((T.cpu k).l "rc") = k.val ∧
    (∀ c M, Chain (Nxt T.view.g) (T.view.g "chead" c) M → (T.cpu k).l "rc" ∉ M) ∧
    T.view.g "crun" k.val = (T.cpu k).l "rc" ∧ ¬ holding (T.cpu k) :=
  fn_due (callout_tso h) k hp

/-- No two CPUs have one callout popped at once. -/
theorem fn_alone_tso (h : ReachT prog (initT n) T) (k k' : Fin n) (x : Nat)
    (hp : popped (T.cpu k) x) (hp' : popped (T.cpu k') x) : k = k' :=
  fn_alone (callout_tso h) k k' x hp hp'

/-- At the test that sends a cancel round the callout is disarmed, and
if the word read does not name it no CPU has it popped, in the
drained view. -/
theorem cancel_round_tso (h : ReachT prog (initT n) T) (k : Fin n) (hp : (T.cpu k).pc = 162) :
    T.view.g "armed" ((T.cpu k).l "co") = 0 ∧
    ((T.cpu k).l "rn" ≠ (T.cpu k).l "co" → ∀ j, ¬ popped (T.cpu j) ((T.cpu k).l "co")) :=
  cancel_round (callout_tso h) k hp

/-- Where `callout_set` stores into its callout it is disarmed and no
CPU has it popped, in the drained view. -/
theorem set_fresh_tso (h : ReachT prog (initT n) T) (k : Fin n) (hlo : 90 ≤ (T.cpu k).pc)
    (hhi : (T.cpu k).pc ≤ 117) :
    T.view.g "armed" ((T.cpu k).l "co") = 0 ∧ ∀ j, ¬ popped (T.cpu j) ((T.cpu k).l "co") :=
  set_fresh (callout_tso h) k hlo hhi

/-- Where `callout_cancel` returns the callout is disarmed, on no
list, and popped by no CPU, in the drained view. -/
theorem cancel_sync_tso (h : ReachT prog (initT n) T) (k : Fin n) (hp : (T.cpu k).pc = 169) :
    T.view.g "armed" ((T.cpu k).l "co") = 0 ∧
    (∀ c M, Chain (Nxt T.view.g) (T.view.g "chead" c) M → (T.cpu k).l "co" ∉ M) ∧
    ∀ j, ¬ popped (T.cpu j) ((T.cpu k).l "co") :=
  cancel_sync (callout_tso h) k hp

/-- Where `callout_run_due` decides to return no listed callout was
due at the tick count it read, in the drained view. -/
theorem run_due_clean_tso (h : ReachT prog (initT n) T) (k : Fin n) (hp : (T.cpu k).pc = 71)
    (M : List Nat) (hM : Chain (Nxt T.view.g) (T.view.g "chead" k.val) M) :
    ∀ x ∈ M, (T.cpu k).l "now" < T.view.g "dl" x :=
  run_due_clean (callout_tso h) k hp M hM

/-- `callout_set` never finds its callout armed. -/
theorem set_unarmed_tso (h : ReachT prog (initT n) T) (k : Fin n) : (T.cpu k).pc ≠ 102 :=
  set_unarmed (callout_tso h) k

/-- Two CPUs inside one list's lock section are one CPU. -/
theorem lock_exclusive_tso (h : ReachT prog (initT n) T) (k k' : Fin n)
    (hk : inCrit (T.cpu k)) (hk' : inCrit (T.cpu k')) (hq : lq (T.cpu k) = lq (T.cpu k')) :
    k = k' :=
  lock_exclusive (callout_tso h) k k' hk hk' hq

end tso

/-- info: 'Time.Callout.callout_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms callout_tso

/-- info: 'Time.Callout.cancel_sync_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cancel_sync_tso

end Time.Callout
