-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.cow_thm
import model.DRF
import model.Lag

/-!
# vm/cow_tso.lean

vm/cow_thm.lean's theorems under x86-TSO. The program's plain stores
are to an entry and its permission (`pte`, `prm`), each inside a
section of the entry's space's lock; the frames' two words, `live`,
the boxes and the lock's word are moved by locked instructions, which
drain. So the footprint form of the data-race-freedom theorem
(model/DRF.lean, `drf_tso_foot`) applies with a CPU's footprint the
entries of its space while it is in a section: every state the
program reaches under TSO has, with its buffers drained, a state
reached under SC, and every buffered store is to an entry of the
buffering CPU's own space, inside its section.

The discipline is checked of the program's text by evaluation
(`foot_check`): an access to an entry or a permission names the local
`e` at a pc where the invariant has `e` an entry of the CPU's space;
a plain store is to one of the two; a section is left only by a
draining instruction (the release's exchange) and assigns no `S`.
What keeps two footprints apart is the lock (`Inv.lock_excl`).

Assumed, as everywhere under this theorem: one thread per CPU, no
preemption inside a section, and the C compiler (model/DRF.lean). The
lock is still its specification here.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Cow
open Model

variable {n : Nat}

/-! ## The sections, the words and the check -/

/-- The sections proper: from the entry's address to the release. -/
def SecB (pc : Nat) : Bool :=
  decide ((26 ≤ pc ∧ pc ≤ 33) ∨ (55 ≤ pc ∧ pc ≤ 70) ∨ (96 ≤ pc ∧ pc ≤ 103) ∨ (126 ≤ pc ∧ pc ≤ 157) ∨
          (177 ≤ pc ∧ pc ≤ 186))

/-- The pcs at which the CPU has an entry (`inE`). -/
def inEB (pc : Nat) : Bool :=
  decide ((27 ≤ pc ∧ pc ≤ 30) ∨ (56 ≤ pc ∧ pc ≤ 69) ∨ (97 ≤ pc ∧ pc ≤ 100) ∨ (127 ≤ pc ∧ pc ≤ 152) ∨
          (178 ≤ pc ∧ pc ≤ 184))

/-- The words stored plainly. -/
def protW (x : String) : Bool := x == "pte" || x == "prm"

/-- The per-instruction discipline. -/
def insCheck (pc : Nat) (ins : Instr) : Bool :=
  (match ins.ref? with
   | some r => !protW r.name ||
       (inEB pc && (r == Ref.at "pte" (.var "e") || r == Ref.at "prm" (.var "e")))
   | none => true) &&
  (match ins with | .store r _ => protW r.name | _ => true) &&
  (match ins with | .switch .. => false | _ => true) &&
  (!SecB pc || ins.drains || ((ins.nextPcs pc).all SecB && ins.def? != some "S"))

def footCheck : Bool :=
  (List.range progA.length).all fun pc =>
    match progA[pc]? with
    | none => true
    | some ins => insCheck pc ins

set_option maxRecDepth 100000 in
theorem foot_check : footCheck = true := by decide +kernel

theorem key (pc : Nat) (ins : Instr) (hins : progA[pc]? = some ins) : insCheck pc ins = true := by
  have hlt : pc < progA.length := (List.getElem?_eq_some_iff.1 hins).1
  have := List.all_eq_true.1 foot_check pc (List.mem_range.2 hlt)
  simpa [hins] using this

theorem acc_entry {pc : Nat} {ins : Instr} {r : Ref} (hins : progA[pc]? = some ins)
    (hrf : ins.ref? = some r) (hp : protW r.name = true) :
    inEB pc = true ∧ (r = Ref.at "pte" (.var "e") ∨ r = Ref.at "prm" (.var "e")) := by
  have := key pc ins hins
  simp only [insCheck, hrf, hp, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq] at this
  exact this.1.1.1

theorem store_prot {pc : Nat} {r : Ref} {e : Expr} (hins : progA[pc]? = some (Instr.store r e)) :
    protW r.name = true := by
  have := key pc _ hins
  simp only [insCheck, Bool.and_eq_true] at this
  exact this.1.1.2

theorem no_switch {pc : Nat} {a b : Expr} (hins : progA[pc]? = some (Instr.switch a b)) : False := by
  have := key pc _ hins
  simp [insCheck] at this

theorem exit_ok {pc : Nat} {ins : Instr} (hins : progA[pc]? = some ins) (hH : SecB pc = true)
    (hdr : ins.drains = false) : (∀ pc' ∈ ins.nextPcs pc, SecB pc' = true) ∧ ins.def? ≠ some "S" := by
  have := key pc ins hins
  simp only [insCheck, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at this
  rcases this.2 with (h | h) | h
  · simp [hH] at h
  · simp [hdr] at h
  · exact ⟨List.all_eq_true.1 h.1, h.2⟩

theorem inEB_inE {c : Cpu} (h : inEB c.pc = true) : inE c := by
  unfold inEB at h; unfold inE; simpa using h

theorem SecB_holds {c : Cpu} (h : SecB c.pc = true) : holdsL c := by
  unfold SecB at h
  have h' := of_decide_eq_true h
  unfold holdsL; omega

theorem inEB_SecB {pc : Nat} (h : inEB pc = true) : SecB pc = true := by
  unfold inEB at h
  have h' := of_decide_eq_true h
  unfold SecB; exact decide_eq_true (by omega)

/-! ## The footprint -/

/-- An entry of space `S`. -/
def ownE (S x : Nat) : Prop := ∃ va, va < 2 ∧ x = S * 2 + va

/-- The words CPU `j`'s buffer may hold in state `s`: inside a
section, the entries and permissions of its space. -/
def Pend (s : Sys n) (j : Fin n) (w : String) (x : Nat) : Prop :=
  SecB (s.cpu j).pc = true ∧ (w = "pte" ∨ w = "prm") ∧ ownE ((s.cpu j).l "S") x

theorem ownE_inj {S S' x : Nat} (h : ownE S x) (h' : ownE S' x) : S = S' := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, e⟩ := h'
  omega

/-- An access to an entry or a permission is to an entry of the
accessing CPU's space, inside its section. -/
theorem acc_own {s : Sys n} (hr : Reach progA (init n) s) (i : Fin n) {ins : Instr} {r : Ref}
    (hins : progA[(s.cpu i).pc]? = some ins) (hrf : ins.ref? = some r) (hp : protW r.name = true) :
    SecB (s.cpu i).pc = true ∧ (r.name = "pte" ∨ r.name = "prm") ∧
      ownE ((s.cpu i).l "S") (r.eval (s.cpu i)) := by
  obtain ⟨hE, hr2⟩ := acc_entry hins hrf hp
  have hI := inv_reach hr
  have hk := hI.cpu i
  have hin := inEB_inE hE
  have he := hk.eE hin
  have hva := hk.vaR (by unfold inE at hin; omega)
  refine ⟨inEB_SecB hE, ?_, (s.cpu i).l "va", hva, ?_⟩
  · rcases hr2 with rfl | rfl <;> simp [Ref.at_name]
  · rcases hr2 with rfl | rfl <;> simp only [Ref.eval_at, Expr.eval] <;> exact he

/-- A step keeps its CPU's id. -/
theorem step_id (prog : List Instr) (s : Sys n) (k : Fin n) (v : Nat) :
    ((step prog s k v).cpu k).id = (s.cpu k).id := by
  unfold step
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · rfl
  · cases ins <;> simp [execInstr]

theorem footprint : Footprint (n := n) progA (fun x => protW x = true) Pend where
  plain := fun pc r e h => store_prot h
  pendProt := fun s j w k hp => by
    rcases hp.2.1 with rfl | rfl <;> rfl
  noSwitch := fun s _ k a b h w x _ => no_switch h
  keepOwn := by
    intro s hr k v ins hins hdr w x hp
    obtain ⟨hS, hw, ho⟩ := hp
    have hs : ∀ a b, ins ≠ Instr.switch a b := fun a b hh => no_switch (hh ▸ hins)
    obtain ⟨hnext, hdef⟩ := exit_ok hins hS hdr
    refine ⟨hnext _ (step_pc_mem s k v hins hs), hw, ?_⟩
    rw [step_keeps_local progA s k v hins hs hdef]; exact ho
  keepOther := by
    intro s hr k j v hjk w x hp
    unfold Pend at hp ⊢
    rw [step_cpu_ne (prog := progA) s k j v hjk]
    exact hp
  stored := by
    intro s hr k v r e hins
    obtain ⟨hS, hw, ho⟩ := acc_own hr k hins rfl (store_prot hins)
    have hs : ∀ a b, Instr.store r e ≠ Instr.switch a b := fun a b hh => nomatch hh
    obtain ⟨hnext, hdef⟩ := exit_ok hins hS rfl
    refine ⟨hnext _ (step_pc_mem s k v hins hs), hw, ?_⟩
    rw [step_keeps_local progA s k v hins hs hdef]; exact ho
  apartPend := by
    intro s hr i j hij w x hi hj
    exact hij ((inv_reach hr).lock_excl (SecB_holds hi.1) (SecB_holds hj.1) (ownE_inj hi.2.2 hj.2.2))
  apartAcc := by
    intro s hr i j hij ins r hins hrf hp hj
    obtain ⟨hS, -, ho⟩ := acc_own hr i hins hrf hp
    exact hij ((inv_reach hr).lock_excl (SecB_holds hS) (SecB_holds hj.1) (ownE_inj ho hj.2.2))

/-! ## The theorems under TSO -/

section tso
variable {T : SysT n}

/-- Every TSO-reachable state has an SC-reachable view, and every
buffered store is to an entry of its CPU's space, inside a section. -/
theorem cow_tso (h : ReachT progA (initT n) T) :
    Reach progA (init n) T.view ∧ BufIn Pend T :=
  drf_tso_foot footprint h

/-- A CPU outside the sections has nothing buffered: after the
release every store to an entry is in memory. -/
theorem cow_buffers_tso (h : ReachT progA (initT n) T) (j : Fin n) (hj : SecB (T.cpu j).pc = false) :
    ∀ e ∈ T.buf j, False := by
  intro e he
  have hp := (cow_tso h).2 j e he
  unfold Pend at hp
  simp only [SysT.view_cpu] at hp
  simp [hj] at hp

/-- A buffered store is to an entry of a space whose lock the
buffering CPU holds. -/
theorem cow_buffered_own_tso (h : ReachT progA (initT n) T) (j : Fin n) :
    ∀ e ∈ T.buf j, (e.1 = "pte" ∨ e.1 = "prm") ∧ ownE ((T.cpu j).l "S") e.2.1 ∧
      T.view.g "owner" ((T.cpu j).l "S") = (T.cpu j).id + 1 := by
  intro e he
  have hp := (cow_tso h).2 j e he
  unfold Pend at hp
  simp only [SysT.view_cpu] at hp
  have hI := inv_reach (cow_tso h).1
  have hh := (hI.cpu j).holds (by simpa [SysT.view_cpu] using SecB_holds hp.1)
  simp only [SysT.view_cpu] at hh
  exact ⟨hp.2.1, hp.2.2, hh⟩

theorem count_mappings_tso (h : ReachT progA (initT n) T) (x : Nat) (hx : x ≠ 0) :
    T.view.g "shared" x + T.view.g "live" x =
      T.view.g "dropped" x + countBelow T.view.g "pte" x NE + cpuSum T.view.cpu (H x) + B T.view.g x :=
  count_mappings (cow_tso h).1 x hx

theorem writable_single_tso (h : ReachT progA (initT n) T) (e : Nat) (he : T.view.g "pte" e ≠ 0)
    (hw : T.view.g "prm" e = 1) :
    countBelow T.view.g "pte" (T.view.g "pte" e) NE = 1 ∧ cpuSum T.view.cpu (H (T.view.g "pte" e)) = 0 ∧
      B T.view.g (T.view.g "pte" e) = 0 :=
  writable_single (cow_tso h).1 e he hw

theorem mapped_live_tso (h : ReachT progA (initT n) T) (e : Nat) (he : T.view.g "pte" e ≠ 0) :
    T.view.g "live" (T.view.g "pte" e) = 1 :=
  mapped_live (cow_tso h).1 e he

theorem section_excl_tso (h : ReachT progA (initT n) T) {c k : Fin n} (hc : holdsL (T.cpu c))
    (hk : holdsL (T.cpu k)) (hS : (T.cpu c).l "S" = (T.cpu k).l "S") : c = k :=
  section_excl (cow_tso h).1 (by simpa [SysT.view_cpu] using hc) (by simpa [SysT.view_cpu] using hk)
    (by simpa [SysT.view_cpu] using hS)

end tso

end VM.Cow
