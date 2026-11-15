-- Copyright 2026 Pebblebed Management Company, LLC.
import time.callout_thm
import model.Lag

/-!
# time/callout_tso.lean

The callouts under x86-TSO (model/TSO.lean), by the lag theorem
(model/Lag.lean; PLAN.md, "Memory model").

The program's plain stores are the tick's count, the list stores and
the fields of a callout; none is followed by a locked instruction
before the next instruction that reads memory, so a CPU reads with
its own stores pending: the tick's count again (11), and inside a
lock section the set's walk (85, 88, 93) after its five stores of the
callout's fields, and, by the text though never in an execution, the
cancel's walk (128, 138) after its unlink. The pass's two stores (40,
41) are drained by the exchange into `crun` that follows them (42),
so its loads of the function and the argument, the release, and the
function's call outside the lock are made with nothing pending; the
cancel's load of `crun` (141) is outside every window, and `crun` is
written by exchanges only. The windows `Wb` are those
stretches. What is loaded there is a word no other CPU writes: the
CPU's own tick count; or, inside a list's lock section, that list's
head and the links and deadlines of the callouts on it (`Stab`). That
no other CPU writes them is the SC invariant's: the lock excludes the
other writers of that list (`write_apart`), and a callout a set is
filling is on no list.

The tick stub's two unlocked peeks are reads of any value in the
program (time/callout.lean), so they are not loads here and nothing
is asked of them.

`callout_tso`: every state the machine reaches has an SC-reachable
drained view, so time/callout_thm.lean's theorems hold of it
(`fn_due_tso`, `cancel_sync_tso`, and the rest by
`lag_view_transfer`); `callout_buffers_tso`: outside the windows a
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
  decide (pc ≤ 23 ∨ (40 ≤ pc ∧ pc ≤ 42) ∨ (57 ≤ pc ∧ pc ≤ 61) ∨ (79 ≤ pc ∧ pc ≤ 100) ∨
          pc = 106 ∨ (126 ≤ pc ∧ pc ≤ 140) ∨ pc = 145 ∨ 151 ≤ pc)

/-- The set's walk, from its first store. -/
def setB (pc : Nat) : Bool := decide (79 ≤ pc ∧ pc ≤ 94)
/-- The cancel's walk where it reads a link, and on the way there. -/
def canB (pc : Nat) : Bool := decide (pc = 127 ∨ pc = 128 ∨ pc = 137 ∨ pc = 138)
/-- The cancel's loop head and its jump back: on the way while `go`. -/
def canG (pc : Nat) : Bool := decide (pc = 126 ∨ pc = 139)

def listW (w : String) : Bool := w == "chead" || w == "cnext" || w == "dl"

/-- A plain load in a window. -/
def chkLoad (pc : Nat) : Instr → Bool
  | .load _ r => !Wb pc || r == Ref.at "ticks" .cpu ||
      (pc == 85 && r == Ref.at "chead" (.var "me")) || (pc == 88 && r == Ref.at "dl" (.var "cu")) ||
      (pc == 93 && r == Ref.at "cnext" (.var "cu")) || (pc == 128 && r == Ref.at "cnext" (.var "co")) ||
      (pc == 138 && r == Ref.at "cnext" (.var "cu"))
  | _ => true

/-- A write of a tick count or of a list word. -/
def chkWrite (pc : Nat) (ins : Instr) : Bool :=
  match ins.wref? with
  | some r => !(r.name == "ticks" || listW r.name) ||
      (pc == 4 && r == Ref.at "ticks" .cpu) || (pc == 40 && r == Ref.at "chead" (.var "me")) ||
      (pc == 79 && r == Ref.at "dl" (.var "co")) || (pc == 95 && r == Ref.at "cnext" (.var "co")) ||
      (pc == 97 && r == Ref.at "chead" (.var "me")) || (pc == 99 && r == Ref.at "cnext" (.var "pv")) ||
      (pc == 130 && r == Ref.at "chead" (.var "cc")) || (pc == 132 && r == Ref.at "cnext" (.var "pv"))
  | none => true

/-- A non-draining instruction of a window that steps into the set's
walk is in it, keeps `me`, and writes no head and no link. -/
def chkSet (pc : Nat) (ins : Instr) : Bool :=
  !Wb pc || ins.drains || !((ins.nextPcs pc).any setB) ||
    (setB pc && ins.def? != some "me" &&
      (match ins.wref? with | some r => !(r.name == "chead" || r.name == "cnext") | none => true))

/-- One that steps into the cancel's walk is in it or at the jump out
of the unlink, keeps `cc` and `go`, and writes nothing. -/
def chkCan (pc : Nat) (ins : Instr) : Bool :=
  !Wb pc || ins.drains || !((ins.nextPcs pc).any (fun p => canB p || canG p)) ||
    ((canB pc || canG pc || pc == 136) && ins.def? != some "cc" && ins.def? != some "go" &&
      ins.wref?.isNone)

def insCheck (pc : Nat) (ins : Instr) : Bool :=
  chkLoad pc ins && chkWrite pc ins && chkSet pc ins && chkCan pc ins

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
    chkLoad pc ins = true ∧ chkWrite pc ins = true ∧ chkSet pc ins = true ∧ chkCan pc ins = true := by
  rw [prog_eq] at hins
  have hlt : pc < progL.length := (List.getElem?_eq_some_iff.1 hins).1
  have := List.all_eq_true.1 prog_check pc (List.mem_range.2 hlt)
  simpa [hins, insCheck, and_assoc] using this

/-- A written tick count or list word, by pc. -/
theorem write_where {pc : Nat} {ins : Instr} {r : Ref} (hins : prog[pc]? = some ins)
    (hr : ins.wref? = some r) (hn : r.name = "ticks" ∨ r.name = "chead" ∨ r.name = "cnext" ∨ r.name = "dl") :
    (pc = 4 ∧ r = Ref.at "ticks" .cpu) ∨ (pc = 40 ∧ r = Ref.at "chead" (.var "me")) ∨
    (pc = 79 ∧ r = Ref.at "dl" (.var "co")) ∨ (pc = 95 ∧ r = Ref.at "cnext" (.var "co")) ∨
    (pc = 97 ∧ r = Ref.at "chead" (.var "me")) ∨ (pc = 99 ∧ r = Ref.at "cnext" (.var "pv")) ∨
    (pc = 130 ∧ r = Ref.at "chead" (.var "cc")) ∨ (pc = 132 ∧ r = Ref.at "cnext" (.var "pv")) := by
  have h := (key pc ins hins).2.1
  have hq : (r.name == "ticks" || listW r.name) = true := by
    rcases hn with hn | hn | hn | hn <;> simp [hn, listW]
  simp only [chkWrite, hr, hq, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, or_assoc] at h
  exact h

/-! ## What the SC invariant gives -/

section sc
variable {s : Sys n}

/-- Inside a list's lock section no other CPU writes the list's head,
or a link or a deadline of a callout on it. -/
theorem write_apart {Q : Nat → List Nat} (h : Inv s Q) {i j : Fin n} (hij : i ≠ j)
    (hj : inCrit (s.cpu j)) {ins : Instr} {r : Ref} (hins : prog[(s.cpu i).pc]? = some ins)
    (hr : ins.wref? = some r) :
    ¬ (r.name = "chead" ∧ r.eval (s.cpu i) = lq (s.cpu j)) ∧
    ∀ m ∈ Q (lq (s.cpu j)), ¬ ((r.name = "dl" ∨ r.name = "cnext") ∧ r.eval (s.cpu i) = m) := by
  have hc := h.cpu i
  by_cases hn : r.name = "ticks" ∨ r.name = "chead" ∨ r.name = "cnext" ∨ r.name = "dl"
  · rcases write_where hins hr hn with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ |
      ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩
    · exact ⟨by simp [Ref.at], fun m _ => by simp [Ref.at]⟩
    · refine ⟨fun ⟨_, e⟩ => ?_, fun m _ => by simp [Ref.at]⟩
      exact h.lock_ne hij (Or.inl ⟨by omega, by omega⟩) hj ((lq_me (Or.inl (by omega))).trans e)
    · refine ⟨by simp [Ref.at], fun m hm ⟨_, e⟩ => ?_⟩
      have hsf := h.setFresh i _ ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩ (by omega)
      have e' : (s.cpu i).l "co" = m := e
      exact h.unlisted hsf.1 _ (e' ▸ hm)
    · refine ⟨by simp [Ref.at], fun m hm ⟨_, e⟩ => ?_⟩
      have e' : (s.cpu i).l "co" = m := e
      exact (hc.sOff (by omega)).2.2 _ (e' ▸ hm)
    · refine ⟨fun ⟨_, e⟩ => ?_, fun m _ => by simp [Ref.at]⟩
      exact h.lock_ne hij (Or.inr (Or.inl ⟨by omega, by omega⟩)) hj
        ((lq_me (Or.inl (by omega))).trans e)
    · refine ⟨by simp [Ref.at], fun m hm ⟨_, e⟩ => ?_⟩
      have e' : (s.cpu i).l "pv" = m := e
      obtain ⟨A, B, hw, -⟩ := hc.sWalk (by omega)
      have hA := hw.ne_nil (hc.sPvM hp)
      have hpv : (s.cpu i).l "pv" ∈ Q (s.cpu i).id := by
        rw [hw.1, hw.2.1]; exact List.mem_append_left _ (last0_mem hA)
      refine h.lock_ne hij (Or.inr (Or.inl ⟨by omega, by omega⟩)) hj ?_
      rw [lq_me (Or.inl (by omega)), hc.me (by omega)]
      exact h.list_of hpv (e' ▸ hm)
    · refine ⟨fun ⟨_, e⟩ => ?_, fun m _ => by simp [Ref.at]⟩
      exact h.lock_ne hij (Or.inr (Or.inr ⟨by omega, by omega⟩)) hj
        ((lq_cc (by omega) (by omega)).trans e)
    · refine ⟨by simp [Ref.at], fun m hm ⟨_, e⟩ => ?_⟩
      have e' : (s.cpu i).l "pv" = m := e
      obtain ⟨A, B, hw, -⟩ := hc.cWalk (by omega) (by unfold cancelDone; omega)
      have hA := hw.ne_nil (hc.cPvM hp)
      have hpv : (s.cpu i).l "pv" ∈ Q ((s.cpu i).l "cc") := by
        rw [hw.1, hw.2.1]; exact List.mem_append_left _ (last0_mem hA)
      refine h.lock_ne hij (Or.inr (Or.inr ⟨by omega, by omega⟩)) hj ?_
      rw [lq_cc (by omega) (by omega)]
      exact h.list_of hpv (e' ▸ hm)
  · refine ⟨fun ⟨e, _⟩ => hn (Or.inr (Or.inl e)), fun m _ ⟨e, _⟩ => ?_⟩
    rcases e with e | e
    · exact hn (Or.inr (Or.inr (Or.inr e)))
    · exact hn (Or.inr (Or.inr (Or.inl e)))

end sc

/-! ## The stable set -/

/-- Walking a list under its lock, with stores of its own possibly
pending. -/
def walking (c : Cpu) : Prop :=
  setB c.pc = true ∨ canB c.pc = true ∨ (canG c.pc = true ∧ c.l "go" = 1)

/-- What a CPU may plainly load before it drains: its own tick count;
and, walking a list, the list's head and the links and deadlines of
the callouts on it. -/
def Stab (s : Sys n) (j : Fin n) (w : String) (x : Nat) : Prop :=
  (w = "ticks" ∧ x = (s.cpu j).id) ∨
  (walking (s.cpu j) ∧
    ((w = "chead" ∧ x = lq (s.cpu j)) ∨
     ((w = "dl" ∨ w = "cnext") ∧
       ∃ M, Chain (Nxt s.g) (s.g "chead" (lq (s.cpu j))) M ∧ x ∈ M)))

theorem walking_crit {c : Cpu} (h : walking c) : inCrit c := by
  simp only [walking, setB, canB, canG, decide_eq_true_eq] at h
  unfold inCrit; omega

theorem stable : Stable (n := n) prog (fun pc => Wb pc = true) Stab where
  load := by
    intro s hr k x r hins hW
    obtain ⟨Q, h⟩ := inv_reach hr
    have hc := h.cpu k
    have hl := (key _ _ hins).1
    simp only [chkLoad, hW, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, or_assoc] at hl
    rcases hl with rfl | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · refine Or.inr ⟨Or.inl (by simp [setB, hp]), Or.inl ⟨rfl, ?_⟩⟩
      exact (lq_me (Or.inl (by omega))).symm
    · obtain ⟨A, B, hw, -⟩ := hc.sWalk (by omega)
      have hm := hw.cu_mem (hc.sCuNZ (by omega))
      have hlq : lq (s.cpu k) = (s.cpu k).id := (lq_me (Or.inl (by omega))).trans (hc.me (by omega))
      exact Or.inr ⟨Or.inl (by simp [setB, hp]),
        Or.inr ⟨Or.inl rfl, Q (s.cpu k).id, by rw [hlq]; exact h.chain _, hm⟩⟩
    · obtain ⟨hcp, A, B, hq, hne, hpv, -⟩ := hc.sWalk93 hp
      have hm : (s.cpu k).l "cu" ∈ Q (s.cpu k).id := by
        rw [hcp, hq, hpv]; exact List.mem_append_left _ (last0_mem hne)
      have hlq : lq (s.cpu k) = (s.cpu k).id := (lq_me (Or.inl (by omega))).trans (hc.me (by omega))
      exact Or.inr ⟨Or.inl (by simp [setB, hp]),
        Or.inr ⟨Or.inr rfl, Q (s.cpu k).id, by rw [hlq]; exact h.chain _, hm⟩⟩
    · obtain ⟨A, B, hw, -⟩ := hc.cWalk (by omega) (by unfold cancelDone; omega)
      have hm := hw.cu_mem (hc.cCuNZ (by omega)).1
      rw [hc.cFound (by omega)] at hm
      have hlq : lq (s.cpu k) = (s.cpu k).l "cc" := lq_cc (by omega) (by omega)
      exact Or.inr ⟨Or.inr (Or.inl (by simp [canB, hp])),
        Or.inr ⟨Or.inr rfl, Q ((s.cpu k).l "cc"), by rw [hlq]; exact h.chain _, hm⟩⟩
    · obtain ⟨hcp, -, A, B, hq, hne, hpv, -⟩ := hc.cWalk138 hp
      have hm : (s.cpu k).l "cu" ∈ Q ((s.cpu k).l "cc") := by
        rw [hcp, hq, hpv]; exact List.mem_append_left _ (last0_mem hne)
      have hlq : lq (s.cpu k) = (s.cpu k).l "cc" := lq_cc (by omega) (by omega)
      exact Or.inr ⟨Or.inr (Or.inl (by simp [canB, hp])),
        Or.inr ⟨Or.inr rfl, Q ((s.cpu k).l "cc"), by rw [hlq]; exact h.chain _, hm⟩⟩
  own := by
    intro s hr k v ins hins hW hdr w x hst
    obtain ⟨Q, h⟩ := inv_reach hr
    obtain ⟨Q', h'⟩ := inv_reach (Reach.next k v hr)
    have hid : ((step prog s k v).cpu k).id = (s.cpu k).id := by rw [h'.ids k, h.ids k]
    have hns := (windows.noCtx _ _ hins hW).1
    have hmem := step_pc_mem s k v hins hns
    rcases hst with ⟨hw, hx⟩ | ⟨hwalk, hst⟩
    · exact Or.inl ⟨hw, hx.trans hid⟩
    · rcases hwalk with hsb | hcb
      · have hks := (key _ _ hins).2.2.1
        have hany : (ins.nextPcs (s.cpu k).pc).any setB = true := List.any_eq_true.2 ⟨_, hmem, hsb⟩
        simp only [chkSet, hW, hdr, hany, Bool.not_true, Bool.false_or, Bool.and_eq_true,
          bne_iff_ne, ne_eq] at hks
        obtain ⟨⟨hsb0, hme⟩, hwr⟩ := hks
        have hp0 : 79 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 94 := by simpa [setB] using hsb0
        have hp1 : 79 ≤ ((step prog s k v).cpu k).pc ∧ ((step prog s k v).cpu k).pc ≤ 94 := by
          simpa [setB] using hsb
        have hlq : lq ((step prog s k v).cpu k) = lq (s.cpu k) := by
          rw [lq_me (Or.inl (by omega)), lq_me (Or.inl (by omega)),
            step_keeps_local prog s k v hins hns hme]
        have hg : ∀ w, (w = "chead" ∨ w = "cnext") → ∀ y, (step prog s k v).g w y = s.g w y := by
          intro w hw y
          refine step_g_frame prog s k v hins (fun r hr ⟨e, _⟩ => ?_)
          rw [hr] at hwr
          rcases hw with hw | hw <;> simp [← e, hw] at hwr
        refine Or.inr ⟨Or.inl hsb0, ?_⟩
        rcases hst with ⟨hw, hx⟩ | ⟨hw, M, hM, hx⟩
        · exact Or.inl ⟨hw, hx.trans hlq⟩
        · refine Or.inr ⟨hw, M, ?_, hx⟩
          rw [hlq, hg "chead" (Or.inl rfl)] at hM
          exact hM.mono_on (fun a _ b hr => by
            unfold Nxt at *; rw [← hg "cnext" (Or.inr rfl) a]; exact hr)
      · have hkc := (key _ _ hins).2.2.2
        have hcbg : (canB ((step prog s k v).cpu k).pc || canG ((step prog s k v).cpu k).pc) = true := by
          rcases hcb with hcb | hcb
          · simp [hcb]
          · simp [hcb.1]
        have hany : (ins.nextPcs (s.cpu k).pc).any (fun p => canB p || canG p) = true :=
          List.any_eq_true.2 ⟨_, hmem, hcbg⟩
        simp only [chkCan, hW, hdr, hany, Bool.not_true, Bool.false_or, Bool.and_eq_true,
          Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Option.isNone_iff_eq_none] at hkc
        obtain ⟨⟨⟨hpc, hcc⟩, hgo⟩, hwn⟩ := hkc
        have hp1 : 126 ≤ ((step prog s k v).cpu k).pc ∧ ((step prog s k v).cpu k).pc ≤ 139 := by
          simp only [canB, canG, Bool.or_eq_true, decide_eq_true_eq] at hcbg; omega
        have hp0 : 126 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 139 := by
          simp only [canB, canG, decide_eq_true_eq] at hpc; omega
        have hgo' : ((step prog s k v).cpu k).l "go" = 1 := by
          rcases hcb with hcb | hcb
          · simp only [canB, decide_eq_true_eq] at hcb
            by_cases h138 : ((step prog s k v).cpu k).pc = 138
            · exact (h'.cpu k).cGo1 h138
            · exact ((h'.cpu k).cCuNZ (by omega)).2
          · exact hcb.2
        have hgo0 : (s.cpu k).l "go" = 1 := by
          rw [← step_keeps_local prog s k v hins hns hgo]; exact hgo'
        have hlq : lq ((step prog s k v).cpu k) = lq (s.cpu k) := by
          rw [lq_cc (by omega) (by omega), lq_cc (by omega) (by omega),
            step_keeps_local prog s k v hins hns hcc]
        have hg : ∀ w y, (step prog s k v).g w y = s.g w y := fun w y =>
          step_g_frame prog s k v hins (fun r hr => by rw [hwn] at hr; cases hr)
        have hwalk0 : walking (s.cpu k) := by
          rcases hpc with (hpc | hpc) | hpc
          · exact Or.inr (Or.inl hpc)
          · exact Or.inr (Or.inr ⟨hpc, hgo0⟩)
          · have := (h.cpu k).cGo0 hpc; omega
        refine Or.inr ⟨hwalk0, ?_⟩
        rcases hst with ⟨hw, hx⟩ | ⟨hw, M, hM, hx⟩
        · exact Or.inl ⟨hw, hx.trans hlq⟩
        · refine Or.inr ⟨hw, M, ?_, hx⟩
          rw [hlq, hg "chead"] at hM
          exact hM.mono_on (fun a _ b hr => by unfold Nxt at *; rw [← hg "cnext" a]; exact hr)
  other := by
    intro s hr k j v hjk w x hst
    unfold Stab at hst ⊢
    rw [step_cpu_ne (prog := prog) s k j v hjk]
    rcases hst with h1 | ⟨hwalk, hst⟩
    · exact Or.inl h1
    · obtain ⟨Q, h⟩ := inv_reach hr
      have hcrit := walking_crit hwalk
      rcases hprog : prog[(s.cpu k).pc]? with _ | ins
      · have : step prog s k v = s := by unfold step; rw [hprog]
        rw [this]; exact Or.inr ⟨hwalk, hst⟩
      · have hap := fun r hr => write_apart h (Ne.symm hjk) hcrit hprog (r := r) hr
        have hch : (step prog s k v).g "chead" (lq (s.cpu j)) = s.g "chead" (lq (s.cpu j)) :=
          step_g_frame prog s k v hprog (fun r hr ⟨e1, e2⟩ => (hap r hr).1 ⟨e1.symm, e2.symm⟩)
        have hnx : ∀ m ∈ Q (lq (s.cpu j)), (step prog s k v).g "cnext" m = s.g "cnext" m :=
          fun m hm => step_g_frame prog s k v hprog
            (fun r hr ⟨e1, e2⟩ => (hap r hr).2 m hm ⟨Or.inr e1.symm, e2.symm⟩)
        refine Or.inr ⟨hwalk, ?_⟩
        rcases hst with hh | ⟨hw, M, hM, hx⟩
        · exact Or.inl hh
        · have hMQ : M = Q (lq (s.cpu j)) := list_is h hM
          refine Or.inr ⟨hw, M, ?_, hx⟩
          rw [hch]
          exact hM.mono_on (fun a ha b hr => by
            unfold Nxt at *; rw [hnx a (hMQ ▸ ha)]; exact hr)
  apart := by
    intro s hr i j hij ins r hins hrf hst
    obtain ⟨Q, h⟩ := inv_reach hr
    rcases hst with ⟨hw, hx⟩ | ⟨hwalk, hst⟩
    · rcases write_where hins hrf (Or.inl hw) with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
        ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> first
        | exact h.id_ne hij hx
        | simp [Ref.at] at hw
    · have hap := write_apart h hij (walking_crit hwalk) hins hrf
      rcases hst with ⟨hw, hx⟩ | ⟨hw, M, hM, hx⟩
      · exact hap.1 ⟨hw, hx⟩
      · exact hap.2 _ (list_is h hM ▸ hx) ⟨hw, rfl⟩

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
theorem fn_due_tso (h : ReachT prog (initT n) T) (k : Fin n) (hp : (T.cpu k).pc = 52) :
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
theorem cancel_round_tso (h : ReachT prog (initT n) T) (k : Fin n) (hp : (T.cpu k).pc = 142) :
    T.view.g "armed" ((T.cpu k).l "co") = 0 ∧
    ((T.cpu k).l "rn" ≠ (T.cpu k).l "co" → ∀ j, ¬ popped (T.cpu j) ((T.cpu k).l "co")) :=
  cancel_round (callout_tso h) k hp

/-- Where `callout_set` stores into its callout it is disarmed and no
CPU has it popped, in the drained view. -/
theorem set_fresh_tso (h : ReachT prog (initT n) T) (k : Fin n) (hlo : 63 ≤ (T.cpu k).pc)
    (hhi : (T.cpu k).pc ≤ 83) :
    T.view.g "armed" ((T.cpu k).l "co") = 0 ∧ ∀ j, ¬ popped (T.cpu j) ((T.cpu k).l "co") :=
  set_fresh (callout_tso h) k hlo hhi

/-- Where `callout_cancel` returns the callout is disarmed, on no
list, and popped by no CPU, in the drained view. -/
theorem cancel_sync_tso (h : ReachT prog (initT n) T) (k : Fin n) (hp : (T.cpu k).pc = 149) :
    T.view.g "armed" ((T.cpu k).l "co") = 0 ∧
    (∀ c M, Chain (Nxt T.view.g) (T.view.g "chead" c) M → (T.cpu k).l "co" ∉ M) ∧
    ∀ j, ¬ popped (T.cpu j) ((T.cpu k).l "co") :=
  cancel_sync (callout_tso h) k hp

/-- `callout_set` never finds its callout armed. -/
theorem set_unarmed_tso (h : ReachT prog (initT n) T) (k : Fin n) : (T.cpu k).pc ≠ 75 :=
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
