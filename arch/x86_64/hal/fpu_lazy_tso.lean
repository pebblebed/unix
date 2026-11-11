-- Copyright 2026 Pebblebed Management Company, LLC.
import arch.x86_64.hal.fpu_lazy

/-!
# arch/x86_64/hal/fpu_lazy_tso.lean

hal/fpu_lazy.lean's program under x86-TSO (model/TSO.lean). Proof
only: the data-race argument for the owner word and the mark, with
the areas'.

## What is proved

`fpu_lazy_tso`: every state `T` the lazy program reaches under TSO
from its start with empty buffers has a drained view that is
reachable under SC, and every buffered store is in its CPU's
footprint. Hence fpu_lazy.lean's theorems hold of the view
(`user_registers_lazy_tso`). And of memory itself
(`parked_in_memory`): when `st[t]` says PARKED no CPU has a store to
`area[t]` or to `fcpu[t]` buffered, so the CPU that next claims the
thread reads from memory the mark its last CPU left, which is what
makes its test of the mark the test fpu_lazy.lean's `V` is about.

## How

As hal/fpu_tso.lean, by model/DRFStart.lean's footprint theorem. The
plain stores are to `reg`, `area`, `val`, `owner` and `fcpu`. A CPU's
footprint (`PendL`) is its own `reg` and `owner`, and the area, ghost
and mark of every thread it holds or is making. `owner[c]` is read
and written by CPU `c` alone (the index is `.cpu` in the text);
`fcpu[t]` by the CPU that holds `t`, or is making it. Apartness is
the eager program's (`holds_apart`), through the refinement: a lazy
state's holder of a thread is its eager state's (`holds_iff`).
Nothing here is argued instruction by instruction but the table of
accesses: that a step keeps what its CPU holds, and leaves alone
what another holds, is read off the eager program's step through
fpu_lazy.lean's simulation (`sim_stutter`, `sim_right`), `st` being
a word both programs have.

## What is assumed

hal/fpu_tso.lean's: the stand-in scheduler's exchanges, one thread of
control per CPU between switches, the C compiler.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Arch.FpuLazy
open Model Arch.FpuEntry

variable {n : Nat}

/-! ## The program's text, checked -/

/-- The words stored plainly. -/
def protL (x : String) : Bool :=
  x == "reg" || x == "area" || x == "val" || x == "owner" || x == "fcpu"

/-- Every access to a plainly stored word, by pc. -/
def accTableL : List (Nat × Ref) :=
  [(15, regOf (.var "me")), (16, valOf (.var "self")), (18, regOf (.var "me")),
   (19, areaOf (.var "self")), (34, fcpuOf (.var "self")), (35, areaOf (.var "self")),
   (36, valOf (.var "self")), (43, fcpuOf (.var "self")), (44, areaOf (.var "self")),
   (45, areaOf (.var "u")), (46, valOf (.var "u")), (47, fcpuOf (.var "u")),
   (55, ownerOf .cpu), (56, fcpuOf (.var "self")), (59, areaOf (.var "self")),
   (61, ownerOf .cpu), (62, areaOf (.var "self")), (63, regOf (.var "me")),
   (64, fcpuOf (.var "self"))]

def insCheckL (pc : Nat) (ins : Instr) : Bool :=
  (match ins.ref? with
   | some r => !protL r.name || accTableL.any (fun p => p.1 == pc && p.2 == r)
   | none => true) &&
  (match ins with | .store r _ => protL r.name && !quiet pc | _ => true) &&
  (match ins with | .switch .. => quiet pc | _ => true) &&
  (quiet pc || ins.drains || (ins.nextPcs pc).all (fun p => !quiet p))

def progCheckL : Bool :=
  (List.range prog.length).all fun pc =>
    match prog[pc]? with
    | none => true
    | some ins => insCheckL pc ins

theorem prog_checkL : progCheckL = true := by decide +kernel

theorem keyL (pc : Nat) (ins : Instr) (hins : prog[pc]? = some ins) : insCheckL pc ins = true := by
  have hlt : pc < prog.length := (List.getElem?_eq_some_iff.1 hins).1
  have := List.all_eq_true.1 prog_checkL pc (List.mem_range.2 hlt)
  simpa [hins] using this

theorem acc_tableL {pc : Nat} {ins : Instr} {r : Ref} (hins : prog[pc]? = some ins)
    (hrf : ins.ref? = some r) (hp : protL r.name = true) :
    ∃ p ∈ accTableL, p.1 = pc ∧ p.2 = r := by
  have := keyL pc ins hins
  simp only [insCheckL, hrf, hp, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
  obtain ⟨p, hmem, hp⟩ := List.any_eq_true.1 this.1.1.1
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨p, hmem, hp.1, hp.2⟩

theorem store_protL {pc : Nat} {r : Ref} {e : Expr} (hins : prog[pc]? = some (Instr.store r e)) :
    protL r.name = true ∧ quiet pc = false := by
  have := keyL pc _ hins
  simp only [insCheckL, Bool.and_eq_true, Bool.not_eq_true'] at this
  exact this.1.1.2

theorem switch_quietL {pc : Nat} {a b : Expr} (hins : prog[pc]? = some (Instr.switch a b)) :
    quiet pc = true := by
  have := keyL pc _ hins
  simp only [insCheckL, Bool.and_eq_true] at this
  exact this.1.2

theorem next_loudL {pc : Nat} {ins : Instr} (hins : prog[pc]? = some ins) (hq : quiet pc = false)
    (hdr : ins.drains = false) : ∀ pc' ∈ ins.nextPcs pc, quiet pc' = false := by
  have := keyL pc ins hins
  simp only [insCheckL, Bool.and_eq_true, Bool.or_eq_true] at this
  rcases this.2 with (h | h) | h
  · simp [hq] at h
  · simp [hdr] at h
  · intro pc' hpc'; simpa using List.all_eq_true.1 h pc' hpc'

theorem step_loudL (s : Sys n) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : prog[(s.cpu k).pc]? = some ins) (hq : quiet (s.cpu k).pc = false)
    (hdr : ins.drains = false) : quiet ((step prog s k v).cpu k).pc = false := by
  have hs : ∀ a b, ins ≠ Instr.switch a b := fun a b hh => by
    have := switch_quietL (hh ▸ hins); rw [hq] at this; cases this
  exact next_loudL hins hq hdr _ (step_pc_mem s k v hins hs)

/-- The eager instruction a lazy one that does not drain stands for,
where it is not a stutter, does not drain. -/
theorem drain_abs {p : Nat} {ins : Instr} (hins : prog[p]? = some ins) (hdr : ins.drains = false)
    (hns : chkS p = false) :
    ∃ insA, FpuEntry.prog[phi p]? = some insA ∧ insA.drains = false := by
  have hlt : p < 70 := by
    have := (List.getElem?_eq_some_iff.1 hins).1; rw [prog_length] at this; exact this
  have := drain_tbl p hlt
  rw [hins] at this
  cases hA : FpuEntry.prog[phi p]? with
  | none => rw [hA] at this; cases this
  | some insA =>
    rw [hA] at this
    refine ⟨insA, rfl, ?_⟩
    simpa [hdr, hns] using this

/-! ## The footprint -/

/-- What a CPU holds of a thread in a lazy state: fpu_tso.lean's
`holds`, the creator read through the pc map. -/
def holdsL (s : Sys n) (j : Fin n) (x : Nat) : Prop :=
  s.g "st" x = ON + j.val ∨ (s.g "st" x = MAKING ∧ creating (rm.abs (s.cpu j)) x)

theorem creating_proj (c : Cpu) (x : Nat) : creating (rm.proj c) x ↔ creating c x := by
  unfold creating
  simp [RMap.proj, RMap.locals, rm]

/-- A lazy state's holder is its eager state's. -/
theorem holds_iff {c a : Sys n} (he : rm.absS c = rm.projS a) (j : Fin n) (x : Nat) :
    holdsL c j x ↔ holds a j x := by
  unfold holdsL holds
  rw [rel_word rm he (w := "st") (by decide) x, rel_cpu rm he j, creating_proj]

/-- The words CPU `j`'s buffer may hold: its own registers and owner
word, and the area, ghost and mark of each thread it holds or is
making; nothing at a quiet pc. -/
def PendL (s : Sys n) (j : Fin n) (w : String) (x : Nat) : Prop :=
  quiet (s.cpu j).pc = false ∧
    (((w = "reg" ∨ w = "owner") ∧ x = j.val) ∨
      ((w = "area" ∨ w = "val" ∨ w = "fcpu") ∧ holdsL s j x))

theorem pend_protL {s : Sys n} {j : Fin n} {w : String} {x : Nat} (h : PendL s j w x) :
    protL w = true := by
  rcases h.2 with ⟨h | h, _⟩ | ⟨h | h | h, _⟩ <;> simp [protL, h]

section reach
variable {s : Sys n} (hn : n ≤ NCPU) (hr : Reach prog (init0 n) s)
include hn hr

/-- What a CPU's access to a plain word is to. -/
theorem acc_ownL (i : Fin n) {ins : Instr} {r : Ref}
    (hins : prog[(s.cpu i).pc]? = some ins) (hrf : ins.ref? = some r) (hp : protL r.name = true) :
    ((r.name = "reg" ∨ r.name = "owner") ∧ r.eval (s.cpu i) = i.val) ∨
      ((r.name = "area" ∨ r.name = "val" ∨ r.name = "fcpu") ∧ holdsL s i (r.eval (s.cpu i))) := by
  obtain ⟨a, ha, he, _⟩ := lazy_refines hn hr
  have hI := (abs_reach hn ha).1
  obtain ⟨p, hmem, hp1, hp2⟩ := acc_tableL hins hrf hp
  have hid := cid he hI i
  have hself : ∀ pc, (s.cpu i).pc = pc → 14 ≤ pc → pc ≤ 65 → pc ≠ 25 → pc ≠ 26 →
      holdsL s i ((s.cpu i).l "self") := fun pc hpc h1 h2 h3 h4 => by
    have hw := worker_self he hI i ⟨by omega, by omega⟩ (by omega) (by omega)
    exact (holds_iff he i _).2 (self_holds he hI i hw (by omega) (by omega))
  have hme : ∀ pc, (s.cpu i).pc = pc → ((1 ≤ pc ∧ pc ≤ 24) ∨ 31 ≤ pc) → (s.cpu i).l "me" = i.val :=
    fun pc hpc hh => me_id he hI i (by omega)
  have hu : ∀ pc, (s.cpu i).pc = pc → 43 ≤ pc → pc ≤ 51 → holdsL s i ((s.cpu i).l "u") :=
    fun pc hpc h1 h2 => (holds_iff he i _).2 (u_holds he hI i ⟨by omega, by omega⟩)
  simp only [accTableL, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    subst hp2 <;> simp only at hp1 <;>
    simp only [regOf, areaOf, valOf, ownerOf, fcpuOf, Ref.eval_at, Ref.at_name, Expr.eval]
  · exact Or.inl ⟨Or.inl trivial, hme _ hp1.symm (by omega)⟩                       -- 15
  · exact Or.inr ⟨by simp, hself _ hp1.symm (by omega) (by omega) (by omega) (by omega)⟩  -- 16
  · exact Or.inl ⟨Or.inl trivial, hme _ hp1.symm (by omega)⟩                       -- 18
  · exact Or.inr ⟨by simp, hself _ hp1.symm (by omega) (by omega) (by omega) (by omega)⟩  -- 19
  · exact Or.inr ⟨by simp, hself _ hp1.symm (by omega) (by omega) (by omega) (by omega)⟩  -- 34
  · exact Or.inr ⟨by simp, hself _ hp1.symm (by omega) (by omega) (by omega) (by omega)⟩  -- 35
  · exact Or.inr ⟨by simp, hself _ hp1.symm (by omega) (by omega) (by omega) (by omega)⟩  -- 36
  · exact Or.inr ⟨by simp, hself _ hp1.symm (by omega) (by omega) (by omega) (by omega)⟩  -- 43
  · exact Or.inr ⟨by simp, hself _ hp1.symm (by omega) (by omega) (by omega) (by omega)⟩  -- 44
  · exact Or.inr ⟨by simp, hu _ hp1.symm (by omega) (by omega)⟩                    -- 45
  · exact Or.inr ⟨by simp, hu _ hp1.symm (by omega) (by omega)⟩                    -- 46
  · exact Or.inr ⟨by simp, hu _ hp1.symm (by omega) (by omega)⟩                    -- 47
  · exact Or.inl ⟨Or.inr trivial, hid⟩                                             -- 55
  · exact Or.inr ⟨by simp, hself _ hp1.symm (by omega) (by omega) (by omega) (by omega)⟩  -- 56
  · exact Or.inr ⟨by simp, hself _ hp1.symm (by omega) (by omega) (by omega) (by omega)⟩  -- 59
  · exact Or.inl ⟨Or.inr trivial, hid⟩                                             -- 61
  · exact Or.inr ⟨by simp, hself _ hp1.symm (by omega) (by omega) (by omega) (by omega)⟩  -- 62
  · exact Or.inl ⟨Or.inl trivial, hme _ hp1.symm (by omega)⟩                       -- 63
  · exact Or.inr ⟨by simp, hself _ hp1.symm (by omega) (by omega) (by omega) (by omega)⟩  -- 64

/-- Two CPUs hold no thread in common. -/
theorem holdsL_apart {i j : Fin n} (hij : i ≠ j) {x : Nat} (hi : holdsL s i x)
    (hj : holdsL s j x) : False := by
  obtain ⟨a, ha, he, _⟩ := lazy_refines hn hr
  exact holds_apart (abs_reach hn ha).1 hij ((holds_iff he i x).1 hi) ((holds_iff he j x).1 hj)

/-- A CPU keeps what it holds across its own step that does not
drain. -/
theorem holdsL_own (k : Fin n) (v : Nat) {ins : Instr} {x : Nat}
    (hins : prog[(s.cpu k).pc]? = some ins) (hdr : ins.drains = false) (hx : holdsL s k x) :
    holdsL (step prog s k v) k x := by
  obtain ⟨a, ha, he, hV⟩ := lazy_refines hn hr
  have hI := (abs_reach hn ha).1
  have hxa := (holds_iff he k x).1 hx
  by_cases hs : chkS (s.cpu k).pc = true
  · exact (holds_iff (sim_stutter (v := v) he hs) k x).2 hxa
  · have hns : chkS (s.cpu k).pc = false := by simpa using hs
    have he' := sim_right k v he (skip_reg he hI hV k) (cpc_lt he hI k) hns
    obtain ⟨insA, hA, hdA⟩ := drain_abs hins hdr hns
    have hA' : FpuEntry.prog[(a.cpu k).pc]? = some insA := by rw [rel_pc rm he k]; exact hA
    exact (holds_iff he' k x).2 (holds_own k v hA' hdA hxa)

/-- A CPU keeps what it holds across another CPU's step. -/
theorem holdsL_other (k j : Fin n) (v : Nat) (hjk : j ≠ k) {x : Nat} (hx : holdsL s j x) :
    holdsL (step prog s k v) j x := by
  obtain ⟨a, ha, he, hV⟩ := lazy_refines hn hr
  have hI := (abs_reach hn ha).1
  have hxa := (holds_iff he j x).1 hx
  rcases sim k v he (skip_reg he hI hV k) with he' | he'
  · exact (holds_iff he' j x).2 hxa
  · refine (holds_iff he' j x).2 ?_
    have hst := st_other hI k j v hjk hxa
    unfold holds at hxa ⊢
    rw [hst, step_cpu_ne (prog := FpuEntry.prog) a k j v hjk]; exact hxa

end reach

theorem footprintL (hn : n ≤ NCPU) :
    Start.Footprint (init0 n) prog (fun x => protL x = true) PendL where
  plain := fun pc r e h => (store_protL h).1
  pendProt := fun s j w k hp => pend_protL hp
  noSwitch := fun s _ k a b h w x hp => by
    have := switch_quietL h; rw [hp.1] at this; cases this
  keepOwn := by
    intro s hr k v ins hins hdr w x ⟨hq, hp⟩
    refine ⟨step_loudL s k v hins hq hdr, ?_⟩
    rcases hp with hp | ⟨hw, hx⟩
    · exact Or.inl hp
    · exact Or.inr ⟨hw, holdsL_own hn hr k v hins hdr hx⟩
  keepOther := by
    intro s hr k j v hjk w x ⟨hq, hp⟩
    refine ⟨by rw [step_cpu_ne (prog := prog) s k j v hjk]; exact hq, ?_⟩
    rcases hp with hp | ⟨hw, hx⟩
    · exact Or.inl hp
    · exact Or.inr ⟨hw, holdsL_other hn hr k j v hjk hx⟩
  stored := by
    intro s hr k v r e hins
    obtain ⟨hp, hq⟩ := store_protL hins
    refine ⟨step_loudL s k v hins hq rfl, ?_⟩
    rcases acc_ownL hn hr k hins rfl hp with ho | ⟨hw, hx⟩
    · exact Or.inl ho
    · exact Or.inr ⟨hw, holdsL_own hn hr k v hins rfl hx⟩
  apartPend := by
    intro s hr i j hij w x ⟨_, hi⟩ ⟨_, hj⟩
    rcases hi with ⟨hw, hi⟩ | ⟨hw, hi⟩ <;> rcases hj with ⟨hw', hj⟩ | ⟨hw', hj⟩
    · exact hij (Fin.ext (hi.symm.trans hj))
    · rcases hw with hw | hw <;> rw [hw] at hw' <;> simp at hw'
    · rcases hw' with hw' | hw' <;> rw [hw'] at hw <;> simp at hw
    · exact holdsL_apart hn hr hij hi hj
  apartAcc := by
    intro s hr i j hij ins r hins hrf hp ⟨_, hj⟩
    rcases acc_ownL hn hr i hins hrf hp with ⟨hw, hi⟩ | ⟨hw, hi⟩ <;>
      rcases hj with ⟨hw', hj⟩ | ⟨hw', hj⟩
    · exact hij (Fin.ext (hi.symm.trans hj))
    · rcases hw with hw | hw <;> rw [hw] at hw' <;> simp at hw'
    · rcases hw' with hw' | hw' <;> rw [hw'] at hw <;> simp at hw
    · exact holdsL_apart hn hr hij hi hj

/-! ## The theorems under TSO -/

section tso
variable {T : SysT n}

/-- Every TSO-reachable state has an SC-reachable view, and every
buffered store is in its CPU's footprint. -/
theorem fpu_lazy_tso (hn : n ≤ NCPU) (h : ReachT prog (init0T n) T) :
    Reach prog (init0 n) T.view ∧ Start.BufIn PendL T :=
  Start.drf_tso_foot (footprintL hn) (init0T_view n) (fun _ => rfl) h

/-- `user_registers_lazy` under TSO. -/
theorem user_registers_lazy_tso (hn : n ≤ NCPU) (h : ReachT prog (init0T n) T) (k : Fin n)
    (hpc : ring3 (T.cpu k).pc) (hw : isWorker ((T.cpu k).l "self")) :
    T.view.g "reg" k.val = T.view.g "val" ((T.cpu k).l "self") :=
  user_registers_lazy hn (fpu_lazy_tso hn h).1 k hpc hw

/-- `st` is never buffered: memory and the view agree on it. -/
theorem st_in_memoryL (hn : n ≤ NCPU) (h : ReachT prog (init0T n) T) (τ : Nat) :
    T.view.g "st" τ = T.g "st" τ := by
  obtain ⟨_, hb⟩ := fpu_lazy_tso hn h
  simp only [SysT.view_g]
  apply drainAll_at
  intro j e he ⟨h1, _⟩
  have := pend_protL (hb j e he)
  rw [h1] at this; simp [protL] at this

/-- A parked thread's area and mark are in memory: no CPU has a store
to either buffered. The CPU that claims the thread next reads the
mark its last CPU left and, if it loads, what the thread saved. -/
theorem parked_in_memory (hn : n ≤ NCPU) (h : ReachT prog (init0T n) T) (τ : Nat)
    (hτ : T.g "st" τ = PARKED) :
    (∀ j, ∀ e ∈ T.buf j, ¬ ((e.1 = "area" ∨ e.1 = "fcpu") ∧ e.2.1 = τ)) ∧
      T.view.g "area" τ = T.g "area" τ ∧ T.view.g "fcpu" τ = T.g "fcpu" τ := by
  obtain ⟨_, hb⟩ := fpu_lazy_tso hn h
  have hst : T.view.g "st" τ = PARKED := (st_in_memoryL hn h τ).trans hτ
  have hfree : ∀ j, ∀ e ∈ T.buf j, ¬ ((e.1 = "area" ∨ e.1 = "fcpu") ∧ e.2.1 = τ) := by
    intro j e he ⟨h1, h2⟩
    have hp := hb j e he
    rw [h2] at hp
    rcases hp.2 with ⟨hw, _⟩ | ⟨_, hx | ⟨hx, _⟩⟩
    · rcases h1 with h1 | h1 <;> rw [h1] at hw <;> simp at hw
    · rw [hst] at hx; unfold PARKED ON at hx; omega
    · rw [hst] at hx; unfold PARKED MAKING at hx; omega
  refine ⟨hfree, ?_, ?_⟩
  · simp only [SysT.view_g]
    exact drainAll_at _ _ _ _ (fun j e he hh => hfree j e he ⟨Or.inl hh.1, hh.2⟩)
  · simp only [SysT.view_g]
    exact drainAll_at _ _ _ _ (fun j e he hh => hfree j e he ⟨Or.inr hh.1, hh.2⟩)

end tso

/-- info: 'Arch.FpuLazy.fpu_lazy_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fpu_lazy_tso

/-- info: 'Arch.FpuLazy.parked_in_memory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms parked_in_memory

end Arch.FpuLazy
