-- Copyright 2026 Pebblebed Management Company, LLC.
import model.DRFStart
import arch.x86_64.hal.fpu_entry

/-!
# arch/x86_64/hal/fpu_tso.lean

hal/fpu_entry.lean's program under x86-TSO (model/TSO.lean). Proof
only. PLAN.md, item 12: the data-race argument for the words of the
save areas, which fpu_entry.lean's theorems, proved under SC, owed.

## What is proved

`fpu_tso`: every state `T` the program reaches under TSO from its
start with empty buffers has a drained view that is reachable under
SC, and every buffered store is in its CPU's footprint. Hence
fpu_entry.lean's theorems hold of the view (`user_registers_tso`,
`area_is_state_tso`): a worker in ring 3 has its own registers, a
worker in the kernel after its save has them in its area.

What the view of a word is, for the two kinds of word here. `reg[c]`
is not memory: it is CPU `c`'s register file, which the model writes
with `store` so that ring 3's write and FXRSTOR64 are steps. Only
CPU `c` reads or writes it, and a CPU's own loads read its own
buffer, so the view of `reg[c]` is what `c` itself sees: the
registers. `area[t]` is memory, and the view of it is what the one
CPU that may touch it sees. The statement about memory itself is
`parked_area_in_memory`: when `st[t]` says PARKED, no buffer of any
CPU holds a store to `area[t]`, and the area in memory is the
thread's registers. That is the property a claim relies on: whichever
CPU next takes the thread loads from memory what the thread saved,
though the save was a plain store on another CPU.

## How

model/DRFStart.lean's footprint theorem (model/DRF.lean's, from this
program's start). The plain stores are to `reg`, `area` and the ghost
`val`, and to nothing else: the stand-in scheduler's words, `st` and
`prev`, are written by compare-and-swap and exchange, which drain. A
CPU's footprint (`Pend`), the words its buffer may hold, is its own
`reg`, and the area and ghost of every thread whose `st` names it
(`ON + c`: its running worker, or a thread it has claimed or not yet
published) or that it is making (`st` MAKING, and it the creator);
empty at the three pcs before a switch that follow a drain (8, 9,
24). Two CPUs' footprints share no word and no CPU touches a word of
another's, by fpu_entry.lean's `Inv`: `st` names one holder
(`ownS`), a thread being made has one creator (`crU`), `me` is the
CPU. The footprint is stated on `st` in memory, which no plain store
writes, so a step that does not drain keeps it, and another CPU's
step keeps it because its compare-and-swaps expect PARKED or FREE and
its exchanges are on threads it holds or is making (`st_other`).

## What is assumed

* The exchanges. The stand-in scheduler publishes a thread parked
  (pc 11), a new thread (pc 48) and its `prev` slot before the switch
  (pc 23) by exchanges, so a CPU's buffer is empty when it switches
  and a thread's stores are in memory before `st` lets another CPU
  claim it. The real scheduler (scheduler/loop.lean) stores before
  its switch and publishes after it, and x86's buffer is first in
  first out, so the save reaches memory before the publication a
  claimer must see; that argument, for the loop's own words, is the
  loop's TSO form (PLAN.md, proof backlog), and until it lands the
  FPU's theorems under TSO are of this stand-in.
* As in model/DRF.lean: one thread of control per CPU between
  switches, and the C compiler.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Arch.FpuEntry
open Model

variable {n : Nat} {s : Sys n}

/-! ## The program's text, checked -/

/-- The words stored plainly. -/
def protW (x : String) : Bool := x == "reg" || x == "area" || x == "val"

/-- The pcs at which a CPU has nothing buffered: after the claim's
compare-and-swap to its switch, and after the exchange of `prev` at
the worker's switch. -/
def quiet (pc : Nat) : Bool := pc == 8 || pc == 9 || pc == 24

/-- Every access to a plainly stored word, by pc. -/
def accTable : List (Nat × Ref) :=
  [(15, regOf (.var "me")), (16, valOf (.var "self")), (18, regOf (.var "me")),
   (19, areaOf (.var "self")), (34, areaOf (.var "self")), (35, valOf (.var "self")),
   (42, areaOf (.var "self")), (43, areaOf (.var "u")), (44, valOf (.var "u")),
   (52, areaOf (.var "self")), (53, regOf (.var "me"))]

/-- The pcs that write `st`: the claim, the publish, the claim of a
free thread, the publish of a new one, the reap. -/
def stWrites : List Nat := [7, 11, 40, 48, 57]

def writesSt : Instr → Bool
  | .store r _ | .fetchAdd _ r _ | .cas _ r _ _ | .xchg _ r _ => r.name == "st"
  | _ => false

/-- The per-instruction facts: an access to a plain word is the
table's; a plain store is to a plain word and not at a quiet pc; a
switch is at a quiet pc; a non-draining instruction outside the quiet
pcs does not lead into them; `st` is written where `stWrites` says. -/
def insCheck (pc : Nat) (ins : Instr) : Bool :=
  (match ins.ref? with
   | some r => !protW r.name || accTable.any (fun p => p.1 == pc && p.2 == r)
   | none => true) &&
  (match ins with | .store r _ => protW r.name && !quiet pc | _ => true) &&
  (match ins with | .switch .. => quiet pc | _ => true) &&
  (quiet pc || ins.drains || (ins.nextPcs pc).all (fun p => !quiet p)) &&
  (!writesSt ins || stWrites.contains pc)

def progCheck : Bool :=
  (List.range prog.length).all fun pc =>
    match prog[pc]? with
    | none => true
    | some ins => insCheck pc ins

theorem prog_check : progCheck = true := by decide +kernel

theorem key (pc : Nat) (ins : Instr) (hins : prog[pc]? = some ins) : insCheck pc ins = true := by
  have hlt : pc < prog.length := (List.getElem?_eq_some_iff.1 hins).1
  have := List.all_eq_true.1 prog_check pc (List.mem_range.2 hlt)
  simpa [hins] using this

theorem acc_table {pc : Nat} {ins : Instr} {r : Ref} (hins : prog[pc]? = some ins)
    (hrf : ins.ref? = some r) (hp : protW r.name = true) :
    ∃ p ∈ accTable, p.1 = pc ∧ p.2 = r := by
  have := key pc ins hins
  simp only [insCheck, hrf, hp, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
  obtain ⟨p, hmem, hp⟩ := List.any_eq_true.1 this.1.1.1.1
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨p, hmem, hp.1, hp.2⟩

theorem store_prot {pc : Nat} {r : Ref} {e : Expr} (hins : prog[pc]? = some (Instr.store r e)) :
    protW r.name = true ∧ quiet pc = false := by
  have := key pc _ hins
  simp only [insCheck, Bool.and_eq_true, Bool.not_eq_true'] at this
  exact this.1.1.1.2

theorem switch_quiet {pc : Nat} {a b : Expr} (hins : prog[pc]? = some (Instr.switch a b)) :
    quiet pc = true := by
  have := key pc _ hins
  simp only [insCheck, Bool.and_eq_true] at this
  exact this.1.1.2

theorem next_loud {pc : Nat} {ins : Instr} (hins : prog[pc]? = some ins) (hq : quiet pc = false)
    (hdr : ins.drains = false) : ∀ pc' ∈ ins.nextPcs pc, quiet pc' = false := by
  have := key pc ins hins
  simp only [insCheck, Bool.and_eq_true, Bool.or_eq_true] at this
  rcases this.1.2 with (h | h) | h
  · simp [hq] at h
  · simp [hdr] at h
  · intro pc' hpc'; simpa using List.all_eq_true.1 h pc' hpc'

theorem st_writes {pc : Nat} {ins : Instr} (hins : prog[pc]? = some ins) (hw : writesSt ins = true) :
    pc = 7 ∨ pc = 11 ∨ pc = 40 ∨ pc = 48 ∨ pc = 57 := by
  have := key pc ins hins
  simp only [insCheck, Bool.and_eq_true, Bool.or_eq_true, hw, Bool.not_true, Bool.false_eq_true,
    false_or] at this
  simpa [stWrites] using this.2

theorem protW_ne_st {x : String} (h : protW x = true) : (x == "st") = false := by
  simp only [protW, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | h <;> simp [h]

/-- An instruction that does not drain does not write `st`. -/
theorem nodrain_noSt {pc : Nat} {ins : Instr} (hins : prog[pc]? = some ins)
    (hdr : ins.drains = false) : writesSt ins = false := by
  cases ins with
  | store r e => exact protW_ne_st (store_prot hins).1
  | fetchAdd _ _ _ => simp [Instr.drains] at hdr
  | cas _ _ _ _ => simp [Instr.drains] at hdr
  | xchg _ _ _ => simp [Instr.drains] at hdr
  | _ => rfl

/-! ## Steps and `st` -/

/-- A step keeps its CPU's id. -/
theorem step_id (s : Sys n) (k : Fin n) (v : Nat) :
    ((step prog s k v).cpu k).id = (s.cpu k).id := by
  unfold step
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · rfl
  · cases ins <;> simp [execInstr]

/-- An instruction that does not write `st` leaves it alone. -/
theorem step_st (s : Sys n) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : prog[(s.cpu k).pc]? = some ins) (hw : writesSt ins = false) (x : Nat) :
    (step prog s k v).g "st" x = s.g "st" x := by
  unfold step
  rw [hins]
  cases ins with
  | store r e =>
    have hne : ¬ ("st" = r.name) := fun e => by simp [writesSt, ← e] at hw
    simp [execInstr, Store.set_def, hne]
  | fetchAdd y r e =>
    have hne : ¬ ("st" = r.name) := fun e => by simp [writesSt, ← e] at hw
    simp [execInstr, Store.set_def, hne]
  | cas y r a b =>
    have hne : ¬ ("st" = r.name) := fun e => by simp [writesSt, ← e] at hw
    simp only [execInstr]
    split <;> simp [Store.set_def, hne]
  | xchg y r e =>
    have hne : ¬ ("st" = r.name) := fun e => by simp [writesSt, ← e] at hw
    simp [execInstr, Store.set_def, hne]
  | _ => simp [execInstr]

/-- A step from a pc that is not quiet, by an instruction that does
not drain, does not land on a quiet pc. -/
theorem step_loud (s : Sys n) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : prog[(s.cpu k).pc]? = some ins) (hq : quiet (s.cpu k).pc = false)
    (hdr : ins.drains = false) : quiet ((step prog s k v).cpu k).pc = false := by
  have hs : ∀ a b, ins ≠ Instr.switch a b := fun a b hh => by
    have := switch_quiet (hh ▸ hins); rw [hq] at this; cases this
  exact next_loud hins hq hdr _ (step_pc_mem s k v hins hs)

/-- What a CPU holds of a thread, as `st` and the creator's locals say
it: the thread is on it, or it is making the thread. -/
def holds (s : Sys n) (j : Fin n) (x : Nat) : Prop :=
  s.g "st" x = ON + j.val ∨ (s.g "st" x = MAKING ∧ creating (s.cpu j) x)

/-- Another CPU's step does not write the `st` of a thread this CPU
holds: its compare-and-swaps expect PARKED or FREE, and its exchanges
are on a thread it holds or is making itself. -/
theorem st_other (h : Inv s) (k j : Fin n) (v : Nat) (hjk : j ≠ k) {x : Nat}
    (hx : holds s j x) : (step prog s k v).g "st" x = s.g "st" x := by
  have hjv : j.val ≠ k.val := fun e => hjk (Fin.ext e)
  have hval : s.g "st" x ≠ PARKED ∧ s.g "st" x ≠ FREE ∧ s.g "st" x ≠ ON + k.val := by
    have e1 : PARKED = 1 := rfl
    have e2 : FREE = 0 := rfl
    have e3 : ON = 3 := rfl
    have e4 : MAKING = 2 := rfl
    rcases hx with hx | ⟨hx, _⟩ <;> rw [hx] <;> omega
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · simp [step, hins]
  · by_cases hw : writesSt ins = true
    · rcases st_writes hins hw with hp | hp | hp | hp | hp
      · step_simp hp prog_eq                       -- 7: the claim
        by_cases h1 : s.g "st" ((s.cpu k).l "t") = 1
        · have hne : x ≠ (s.cpu k).l "t" := fun e => hval.1 (by rw [e, h1]; rfl)
          simp [h1, Store.set_def, hne]
        · simp [h1]
      · step_simp hp prog_eq                       -- 11: the publish
        have hst := h.ownS k _ (Or.inr (Or.inr (Or.inr ⟨hp, rfl⟩)))
        have hne : x ≠ (s.cpu k).l "p" := fun e => hval.2.2 (by rw [e, hst])
        simp [Store.set_def, hne]
      · step_simp hp prog_eq                       -- 40: the claim of a free thread
        by_cases h0 : s.g "st" ((s.cpu k).l "u") = 0
        · have hne : x ≠ (s.cpu k).l "u" := fun e => hval.2.1 (by rw [e, h0]; rfl)
          simp [h0, Store.set_def, hne]
        · simp [h0]
      · step_simp hp prog_eq                       -- 48: the publish of a new thread
        have hcr : creating (s.cpu k) ((s.cpu k).l "u") := ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
        have hst := h.crS k _ hcr
        have hne : x ≠ (s.cpu k).l "u" := fun e => by
          rcases hx with hx | ⟨_, hx⟩
          · rw [e, hst] at hx; unfold MAKING ON at hx; omega
          · exact hjk (h.crU j k _ (e ▸ hx) hcr)
        simp [Store.set_def, hne]
      · step_simp hp prog_eq                       -- 57: the reap
        by_cases h1 : s.g "st" ((s.cpu k).l "t") = 1
        · have hne : x ≠ (s.cpu k).l "t" := fun e => hval.1 (by rw [e, h1]; rfl)
          simp [h1, Store.set_def, hne]
        · simp [h1]
    · exact step_st s k v hins (by simpa using hw) x

/-- A creator stays one across its own steps that do not drain: from
the branch after its compare-and-swap to the exchange that publishes. -/
theorem creating_step (k : Fin n) (v : Nat) {ins : Instr} {x : Nat}
    (hins : prog[(s.cpu k).pc]? = some ins) (hdr : ins.drains = false)
    (hcr : creating (s.cpu k) x) : creating ((step prog s k v).cpu k) x := by
  obtain ⟨hu, hpc⟩ := hcr
  have hcases : ((s.cpu k).pc = 41 ∧ (s.cpu k).l "old" = FREE) ∨ (s.cpu k).pc = 42 ∨
      (s.cpu k).pc = 43 ∨ (s.cpu k).pc = 44 ∨ (s.cpu k).pc = 45 ∨ (s.cpu k).pc = 46 ∨
      (s.cpu k).pc = 47 ∨ (s.cpu k).pc = 48 := by omega
  rcases hcases with ⟨hp, hold⟩ | hp | hp | hp | hp | hp | hp | hp
  · unfold FREE at hold
    step_simp hp prog_eq; simp [creating, hold, hu]
  · step_simp hp prog_eq; simp [creating, upd_apply, hu]
  · step_simp hp prog_eq; simp [creating, hu]
  · step_simp hp prog_eq; simp [creating, hu]
  · step_simp hp prog_eq; simp [creating, upd_apply, hu]
  · step_simp hp prog_eq; simp [creating, hu]
  · step_simp hp prog_eq; simp [creating, upd_apply, hu]
  · exfalso
    simp only [prog_eq, hp, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hins
    subst hins; simp [Instr.drains] at hdr

/-! ## The footprint -/

/-- The words CPU `j`'s buffer may hold: its own registers, and the
area and ghost of each thread it holds or is making; nothing at a
quiet pc. -/
def Pend (s : Sys n) (j : Fin n) (w : String) (x : Nat) : Prop :=
  quiet (s.cpu j).pc = false ∧
    ((w = "reg" ∧ x = j.val) ∨ ((w = "area" ∨ w = "val") ∧ holds s j x))

theorem pend_prot {j : Fin n} {w : String} {x : Nat} (h : Pend s j w x) : protW w = true := by
  rcases h.2 with ⟨h, _⟩ | ⟨h | h, _⟩ <;> simp [protW, h]

/-- What a CPU's access to a plain word is to: its own registers, or
the area or ghost of a thread it holds or is making. -/
theorem acc_own (h : Inv s) (i : Fin n) {ins : Instr} {r : Ref}
    (hins : prog[(s.cpu i).pc]? = some ins) (hrf : ins.ref? = some r) (hp : protW r.name = true) :
    (r.name = "reg" ∧ r.eval (s.cpu i) = i.val) ∨
      ((r.name = "area" ∨ r.name = "val") ∧ holds s i (r.eval (s.cpu i))) := by
  obtain ⟨p, hmem, hp1, hp2⟩ := acc_table hins hrf hp
  have hk := h.cpu i
  have hid := h.ids i
  have hself : ∀ pc, (s.cpu i).pc = pc → 14 ≤ pc → pc ≤ 54 → pc ≠ 25 → pc ≠ 26 →
      holds s i ((s.cpu i).l "self") := fun pc hpc h1 h2 h3 h4 => by
    have hw := hk.workPc ⟨by omega, by omega⟩
    have hr : run (s.cpu i) = (s.cpu i).l "self" := by
      unfold run; rw [hpc]; simp [h3, h4]
    exact Or.inl (hr ▸ h.run_st i hw)
  have hme : ∀ pc, (s.cpu i).pc = pc → ((1 ≤ pc ∧ pc ≤ 24) ∨ 31 ≤ pc) → (s.cpu i).l "me" = i.val :=
    fun pc hpc hh => by rw [← hid]; exact hk.me (by omega)
  have hu : ∀ pc, (s.cpu i).pc = pc → 42 ≤ pc → pc ≤ 48 → holds s i ((s.cpu i).l "u") :=
    fun pc hpc h1 h2 => by
      have hcr : creating (s.cpu i) ((s.cpu i).l "u") := ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
      exact Or.inr ⟨h.crS i _ hcr, hcr⟩
  simp only [accTable, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    subst hp2 <;> simp only at hp1 <;>
    simp only [regOf, areaOf, valOf, Ref.eval_at, Ref.at_name, Expr.eval]
  · exact Or.inl ⟨trivial, hme _ hp1.symm (by omega)⟩
  · exact Or.inr ⟨Or.inr trivial, hself _ hp1.symm (by omega) (by omega) (by omega) (by omega)⟩
  · exact Or.inl ⟨trivial, hme _ hp1.symm (by omega)⟩
  · exact Or.inr ⟨Or.inl trivial, hself _ hp1.symm (by omega) (by omega) (by omega) (by omega)⟩
  · exact Or.inr ⟨Or.inl trivial, hself _ hp1.symm (by omega) (by omega) (by omega) (by omega)⟩
  · exact Or.inr ⟨Or.inr trivial, hself _ hp1.symm (by omega) (by omega) (by omega) (by omega)⟩
  · exact Or.inr ⟨Or.inl trivial, hself _ hp1.symm (by omega) (by omega) (by omega) (by omega)⟩
  · exact Or.inr ⟨Or.inl trivial, hu _ hp1.symm (by omega) (by omega)⟩
  · exact Or.inr ⟨Or.inr trivial, hu _ hp1.symm (by omega) (by omega)⟩
  · exact Or.inr ⟨Or.inl trivial, hself _ hp1.symm (by omega) (by omega) (by omega) (by omega)⟩
  · exact Or.inl ⟨trivial, hme _ hp1.symm (by omega)⟩

/-- Two CPUs hold no thread in common. -/
theorem holds_apart (h : Inv s) {i j : Fin n} (hij : i ≠ j) {x : Nat} (hi : holds s i x)
    (hj : holds s j x) : False := by
  rcases hi with hi | ⟨hi, hci⟩ <;> rcases hj with hj | ⟨hj, hcj⟩
  · rw [hi] at hj; exact hij (Fin.ext (by omega))
  · rw [hi] at hj; unfold ON MAKING at hj; omega
  · rw [hi] at hj; unfold ON MAKING at hj; omega
  · exact hij (h.crU i j x hci hcj)

/-- A CPU keeps what it holds across its own step that does not
drain. -/
theorem holds_own (k : Fin n) (v : Nat) {ins : Instr} {x : Nat}
    (hins : prog[(s.cpu k).pc]? = some ins) (hdr : ins.drains = false) (hx : holds s k x) :
    holds (step prog s k v) k x := by
  have hst := step_st s k v hins (nodrain_noSt hins hdr) x
  rcases hx with hx | ⟨hx, hcr⟩
  · exact Or.inl (hst.trans hx)
  · exact Or.inr ⟨hst.trans hx, creating_step k v hins hdr hcr⟩

theorem footprint (hn : n ≤ NCPU) :
    Start.Footprint (init0 n) prog (fun x => protW x = true) Pend where
  plain := fun pc r e h => (store_prot h).1
  pendProt := fun s j w k hp => pend_prot hp
  noSwitch := fun s _ k a b h w x hp => by
    have := switch_quiet h; rw [hp.1] at this; cases this
  keepOwn := by
    intro s _ k v ins hins hdr w x ⟨hq, hp⟩
    refine ⟨step_loud s k v hins hq hdr, ?_⟩
    rcases hp with hp | ⟨hw, hx⟩
    · exact Or.inl hp
    · exact Or.inr ⟨hw, holds_own k v hins hdr hx⟩
  keepOther := by
    intro s hr k j v hjk w x ⟨hq, hp⟩
    have h := (abs_reach hn hr).1
    refine ⟨by rw [step_cpu_ne (prog := prog) s k j v hjk]; exact hq, ?_⟩
    rcases hp with hp | ⟨hw, hx⟩
    · exact Or.inl hp
    · refine Or.inr ⟨hw, ?_⟩
      have hst := st_other h k j v hjk hx
      unfold holds at hx ⊢
      rw [hst, step_cpu_ne (prog := prog) s k j v hjk]; exact hx
  stored := by
    intro s hr k v r e hins
    have h := (abs_reach hn hr).1
    obtain ⟨hp, hq⟩ := store_prot hins
    refine ⟨step_loud s k v hins hq rfl, ?_⟩
    rcases acc_own h k hins rfl hp with ho | ⟨hw, hx⟩
    · exact Or.inl ho
    · exact Or.inr ⟨hw, holds_own k v hins rfl hx⟩
  apartPend := by
    intro s hr i j hij w x ⟨_, hi⟩ ⟨_, hj⟩
    have h := (abs_reach hn hr).1
    rcases hi with ⟨hw, hi⟩ | ⟨hw, hi⟩ <;> rcases hj with ⟨hw', hj⟩ | ⟨hw', hj⟩
    · exact hij (Fin.ext (hi.symm.trans hj))
    · rw [hw] at hw'; simp at hw'
    · rw [hw'] at hw; simp at hw
    · exact holds_apart h hij hi hj
  apartAcc := by
    intro s hr i j hij ins r hins hrf hp ⟨_, hj⟩
    have h := (abs_reach hn hr).1
    rcases acc_own h i hins hrf hp with ⟨hw, hi⟩ | ⟨hw, hi⟩ <;>
      rcases hj with ⟨hw', hj⟩ | ⟨hw', hj⟩
    · exact hij (Fin.ext (hi.symm.trans hj))
    · rw [hw] at hw'; simp at hw'
    · rw [hw'] at hw; simp at hw
    · exact holds_apart h hij hi hj

/-! ## The theorems under TSO -/

/-- The program's start under TSO: fpu_entry.lean's, with nothing
buffered. -/
def init0T (n : Nat) : SysT n :=
  { g := (init0 n).g, cpu := (init0 n).cpu, buf := fun _ => [], ctx := (init0 n).ctx }

theorem init0T_view (n : Nat) : (init0T n).view = init0 n := by
  simp only [SysT.view, init0T]
  rw [drainAll_nil _ _ (fun _ => rfl)]

section tso
variable {T : SysT n}

/-- Every TSO-reachable state has an SC-reachable view, and every
buffered store is in its CPU's footprint. -/
theorem fpu_tso (hn : n ≤ NCPU) (h : ReachT prog (init0T n) T) :
    Reach prog (init0 n) T.view ∧ Start.BufIn Pend T :=
  Start.drf_tso_foot (footprint hn) (init0T_view n) (fun _ => rfl) h

/-- `user_registers_prog` under TSO: a worker in ring 3, or loaded and
about to leave, has its own registers, on whichever CPU, whatever ran
in between. -/
theorem user_registers_tso (hn : n ≤ NCPU) (h : ReachT prog (init0T n) T) (c : Fin n)
    (hpc : ring3 (T.cpu c).pc) (hw : isWorker (run (T.cpu c))) :
    T.view.g "reg" c.val = T.view.g "val" (run (T.cpu c)) :=
  user_registers_prog hn (fpu_tso hn h).1 c hpc hw

/-- `area_is_state_prog` under TSO: a worker in the kernel after its
save has its registers in its area, as its own CPU reads it. -/
theorem area_is_state_tso (hn : n ≤ NCPU) (h : ReachT prog (init0T n) T) (c : Fin n)
    (hpc : 20 ≤ (T.cpu c).pc ∧ (T.cpu c).pc ≤ 53 ∧ (T.cpu c).pc ≠ 35) :
    T.view.g "area" (run (T.cpu c)) = T.view.g "val" (run (T.cpu c)) :=
  area_is_state_prog hn (fpu_tso hn h).1 c hpc

/-- `st` is never buffered: memory and the view agree on it. -/
theorem st_in_memory (hn : n ≤ NCPU) (h : ReachT prog (init0T n) T) (τ : Nat) :
    T.view.g "st" τ = T.g "st" τ := by
  obtain ⟨_, hb⟩ := fpu_tso hn h
  simp only [SysT.view_g]
  apply drainAll_at
  intro j e he ⟨h1, _⟩
  have := pend_prot (hb j e he)
  rw [h1] at this; simp [protW] at this

/-- A parked thread's area is in memory: no CPU has a store to it
buffered, and what memory holds is the thread's registers. Whichever
CPU claims the thread next loads what the thread saved. -/
theorem parked_area_in_memory (hn : n ≤ NCPU) (h : ReachT prog (init0T n) T) (τ : Nat)
    (hτ : T.g "st" τ = PARKED) :
    (∀ j, ∀ e ∈ T.buf j, ¬ (e.1 = "area" ∧ e.2.1 = τ)) ∧ T.g "area" τ = T.view.g "val" τ := by
  obtain ⟨hr, hb⟩ := fpu_tso hn h
  have hst : T.view.g "st" τ = PARKED := (st_in_memory hn h τ).trans hτ
  have hfree : ∀ j, ∀ e ∈ T.buf j, ¬ (e.1 = "area" ∧ e.2.1 = τ) := by
    intro j e he ⟨h1, h2⟩
    have hp := hb j e he
    rw [h1, h2] at hp
    rcases hp.2 with ⟨hw, _⟩ | ⟨_, hx | ⟨hx, _⟩⟩
    · simp at hw
    · rw [hst] at hx; unfold PARKED ON at hx; omega
    · rw [hst] at hx; unfold PARKED MAKING at hx; omega
  refine ⟨hfree, ?_⟩
  have hv : T.view.g "area" τ = T.g "area" τ := by
    simp only [SysT.view_g]; exact drainAll_at _ _ _ _ hfree
  rw [← hv]; exact parked_area_is_state hn hr τ hst

end tso

/-- info: 'Arch.FpuEntry.fpu_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fpu_tso

/-- info: 'Arch.FpuEntry.parked_area_in_memory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms parked_area_in_memory

end Arch.FpuEntry
