-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.space_sim
import model.DRF

/-!
# vm/space_tso.lean

The address-space program under x86-TSO (PLAN.md, "Memory model";
model/DRF.lean). vm/space.lean and vm/space_sim.lean prove their
theorems under the sequentially consistent semantics; the entries, the
permission words, the records and the links are plain stores under
the space's lock, and the switch's ghost words are plain stores under
no lock at all. This module carries the theorems to TSO by the
footprint form of the data-race-freedom theorem (`drf_tso_foot`),
applied to the concrete program `progC`, the one the C has (the
adaptive lock's real bodies inlined), as concurrency/turnstile_tso.lean
does for the turnstile and vm/kva_tso.lean, by the one-lock form, for
the kernel virtual area.

Why the footprint form. The one-lock theorem `drf_tso` asks that at
most one CPU be in the section at a time; here every space has its own
lock, named by the local `l`, and the test program's CPUs each work on
their own space, so several are in sections at once. What keeps their
buffers apart is that every word a CPU stores plainly is keyed by its
own id: CPU `id` owns space `id + 1`, its pages `pg id j` and the
record slots `(id + 1) * 16 + j`, and its switch words `cr3[id]` and
`joined[id]`. The footprint `Pend s j` is therefore: inside a section
(`Hc`, the pcs of `progC` whose image under the refinement map runs
from the first instruction after the acquire to the release's
exchange, inclusive, in the map, the batch, the destroy and the
protection), the CPU's own entry, permission, link, record and count
words (`ownW`); and at every pc its own two switch words (`swW`).
Apartness of two footprints, and of an access and another CPU's
footprint, is that two CPUs have two ids (`ownW_inj`, `swW_inj`): the
lock does not enter the argument, which is what "a lock per space
over pages the space alone owns" comes to in the test program. The
lock's mutual exclusion is still a theorem of the TSO state
(`space_mutex_tso`, `space_owner_tso`): two CPUs in sections hold
different locks, and the owner word, read from memory and not from
the view since it is written by exchanges only, names the holder.

The discipline is a computation over the text of `progC`
(`footCheck`, by `decide`): every plain store is to a protected word,
and to a lock word only at a pc of `Hc`; every access to a protected
word is, at its abstract pc, the reference the table `accTable` names
(so the SC invariant of vm/space.lean says which word it is:
`acc_own`); no `switch`; and a non-draining instruction at a pc of
`Hc` falls or jumps only to a pc of `Hc`, so a section is left only
by the release's exchange or the batch's fence, which drain the
buffer. The facts about locals the table needs (`e = pg id i`, `S =
id + 1`, `i < 4`, `f = pg id i`) are read off the SC invariant through
the refinement of model/Refine.lean, as space_sim.lean reads its
headlines.

What is proved, for every TSO-reachable state `T` of any number of
CPUs:

* `space_tso`: `T.view`, the state with every store buffer drained, is
  reachable under SC, so every theorem of vm/space.lean and
  vm/space_sim.lean about pcs, locals and memory transfers to it; the
  pcs and locals are `T`'s own. Every buffered store is in its CPU's
  footprint.
* `space_buffers_tso`: a CPU outside the sections has nothing buffered
  but its own switch words. `space_mutex_tso`, `space_owner_tso`: no
  two CPUs are in a section of one lock, and a CPU in a section is
  named by its lock's owner word in memory.
* `unmap_clean_tso`, `destroy_clean_tso`, `narrow_clean_tso`: the
  three headlines hold of `T.view`: a CPU about to return from
  `space_unmap_run` finds each frame of its run in no TLB and in no
  table of the machine of vm/tlb.lean that `T.view` abstracts to, and
  the chain is the run; a CPU that has freed its space's half finds
  the root, the table and the frames likewise, with no flush done;
  and a CPU whose narrowing is done finds the table read-only and no
  owner of a path through the space holding more.

What it does not cover, and why it stays owed.

* The page walker, as for the area (vm/kva_tso.lean): the hardware
  reads `pte` and `prm` from memory, `T.g`, and the `Abs` of
  vm/space_sim.lean reads `T.view`; the two differ by the stores a CPU
  in a section has not drained, and the theorem says nothing of what
  a fill from `T.g` sees in that window. The one order the protocol
  needs of it, every clear or narrowing store before the cross-call's
  flush, is the `fence` of the program, which `drf_tso_foot` sees as a
  draining instruction and the machine models as `snapshot`. To make
  the walker a participant of the TSO machine, filling from `T.g`, is
  the TLB-side TSO form PLAN.md owes.
* The switch's ghost words. The model writes `joined[c]` and `cr3[c]`
  as plain stores outside any lock, so the theorem lets them sit in
  the buffer until the CPU's next exchange or fence, and the footprint
  carries them at every pc. The HAL writes the membership with a
  locked instruction and loads the root with MOV CR3, both of which
  drain the buffer (arch/x86_64/INVARIANTS.md, space_switch), so the
  machine buffers neither; and no instruction of the program reads
  either word, only the abstraction does. The order the join needs,
  membership visible before the root load, is the HAL's, as before.
* The frame allocator's own use of `vnext` is outside this program;
  the test program's pages are keyed by CPU, so the apartness proved
  is the test program's, as the SC proof's is.
* One thread per CPU, no preemption inside a section, and the C
  compiler, as in model/DRF.lean.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Space
open Model

variable {n : Nat}

/-! ## The sections, the words and the access table -/

/-- The sections of `progC`: the pcs whose abstract image is between
the acquire's success and the release's exchange, in the map path
(abstract 22 to 30), the batch (52 to 71), the destroy (94 to 96) and
the protection (113 to 132). -/
def Hc (pc : Nat) : Bool :=
  decide ((22 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 30) ∨ (52 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 71) ∨
          (94 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 96) ∨ (113 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 132))

/-- The words stored plainly under a space's lock. -/
def lockW (x : String) : Bool :=
  x == "pte" || x == "prm" || x == "opframe" || x == "opn" || x == "next"

/-- The switch's ghost words, stored plainly under no lock. -/
def switchW (x : String) : Bool := x == "cr3" || x == "joined"

/-- The protected words: both. -/
def protW (x : String) : Bool := lockW x || switchW x

/-- The accesses of protected words, by abstract pc: the reference the
instruction names. The entry loads and stores name the entry `e`, the
record slot is `S * SPACE_RUN_MAX + i`, the count is `S`'s, the link
is `f`'s, the switch words are this CPU's. -/
def accTable : List (Nat × Ref) :=
  [(23, pteOf (.var "e")), (28, prmOf (.var "e")), (29, pteOf (.var "e")),
   (56, pteOf (.var "e")), (61, opAt (.var "S") (.var "i")), (62, opnOf (.var "S")),
   (63, pteOf (.var "e")), (64, nextOf (.var "f")), (70, opnOf (.var "S")),
   (80, joinedOf .cpu), (81, cr3Of .cpu), (82, joinedOf .cpu),
   (114, pteOf (.var "e")), (119, prmOf (.var "e")), (122, prmOf (.var "e")),
   (130, prmOf (.var "e"))]

/-- The per-instruction discipline: an access to a protected word is
the table's at its abstract pc; a plain store is to a protected word,
and to a lock word only inside a section; no `switch`; a section is
left only by a draining instruction. -/
def insCheck (pc : Nat) (ins : Instr) : Bool :=
  (match ins.ref? with
   | some r => !protW r.name || accTable.any (fun p => p.1 == rmap.φ pc && p.2 == r)
   | none => true) &&
  (match ins with | .store r _ => protW r.name && (switchW r.name || Hc pc) | _ => true) &&
  (match ins with | .switch .. => false | _ => true) &&
  (!Hc pc || ins.drains || (ins.nextPcs pc).all Hc)

def footCheck : Bool :=
  (List.range progC.length).all fun pc =>
    match progC[pc]? with
    | none => true
    | some ins => insCheck pc ins

set_option maxRecDepth 100000 in
theorem foot_check : footCheck = true := by decide +kernel

theorem key (pc : Nat) (ins : Instr) (hins : progC[pc]? = some ins) : insCheck pc ins = true := by
  have hlt : pc < progC.length := (List.getElem?_eq_some_iff.1 hins).1
  have := List.all_eq_true.1 foot_check pc (List.mem_range.2 hlt)
  simpa [hins] using this

theorem acc_table {pc : Nat} {ins : Instr} {r : Ref} (hins : progC[pc]? = some ins)
    (hrf : ins.ref? = some r) (hp : protW r.name = true) :
    ∃ p ∈ accTable, p.1 = rmap.φ pc ∧ p.2 = r := by
  have := key pc ins hins
  simp only [insCheck, hrf, hp, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
  obtain ⟨p, hmem, hp⟩ := List.any_eq_true.1 this.1.1.1
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨p, hmem, hp.1, hp.2⟩

theorem store_prot {pc : Nat} {r : Ref} {e : Expr} (hins : progC[pc]? = some (Instr.store r e)) :
    protW r.name = true ∧ (switchW r.name = true ∨ Hc pc = true) := by
  have := key pc _ hins
  simp only [insCheck, Bool.and_eq_true, Bool.or_eq_true] at this
  exact this.1.1.2

theorem no_switch {pc : Nat} {a b : Expr} (hins : progC[pc]? = some (Instr.switch a b)) : False := by
  have := key pc _ hins
  simp [insCheck] at this

theorem exit_ok {pc : Nat} {ins : Instr} (hins : progC[pc]? = some ins) (hH : Hc pc = true)
    (hdr : ins.drains = false) : ∀ pc' ∈ ins.nextPcs pc, Hc pc' = true := by
  have := key pc ins hins
  simp only [insCheck, Bool.and_eq_true, Bool.or_eq_true] at this
  rcases this.2 with (h | h) | h
  · simp [hH] at h
  · simp [hdr] at h
  · exact List.all_eq_true.1 h

/-! ## The footprint -/

/-- CPU `id`'s own words under its space's lock: the entries,
permissions and links of its pages, its space's record slots and its
count. -/
def ownW (id : Nat) (w : String) (x : Nat) : Prop :=
  ((w = "pte" ∨ w = "prm" ∨ w = "next") ∧ ∃ j, j < 4 ∧ x = pg id j) ∨
  (w = "opframe" ∧ ∃ j, j < 16 ∧ x = (id + 1) * 16 + j) ∨
  (w = "opn" ∧ x = id + 1)

/-- CPU `id`'s own switch words. -/
def swW (id : Nat) (w : String) (x : Nat) : Prop := (w = "cr3" ∨ w = "joined") ∧ x = id

/-- The words CPU `j`'s buffer may hold in state `s`: inside a section
its own lock words, and at every pc its own switch words. -/
def Pend (s : Sys n) (j : Fin n) (w : String) (x : Nat) : Prop :=
  (Hc (s.cpu j).pc = true ∧ ownW (s.cpu j).id w x) ∨ swW (s.cpu j).id w x

theorem ownW_inj {id id' : Nat} {w : String} {x : Nat} (h : ownW id w x) (h' : ownW id' w x) : id = id' := by
  unfold ownW at h h'
  rcases h with ⟨hw, j, hj, rfl⟩ | ⟨hw, j, hj, rfl⟩ | ⟨hw, rfl⟩ <;>
    rcases h' with ⟨hw', j', hj', e⟩ | ⟨hw', j', hj', e⟩ | ⟨hw', e⟩
  · exact (pg_inj hj hj' e).1
  · subst hw'; simp at hw
  · subst hw'; simp at hw
  · subst hw; simp at hw'
  · omega
  · subst hw; simp at hw'
  · subst hw; simp at hw'
  · subst hw; simp at hw'
  · omega

theorem swW_inj {id id' : Nat} {w : String} {x : Nat} (h : swW id w x) (h' : swW id' w x) : id = id' := by
  unfold swW at h h'; omega

theorem ownW_swW {id id' : Nat} {w : String} {x : Nat} (h : ownW id w x) (h' : swW id' w x) : False := by
  unfold ownW at h; unfold swW at h'
  rcases h' with ⟨rfl | rfl, -⟩ <;>
    rcases h with ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩ <;> simp at hw

theorem ownW_lock {id : Nat} {w : String} {x : Nat} (h : ownW id w x) : lockW w = true := by
  unfold ownW at h
  rcases h with ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩
  · rcases hw with rfl | rfl | rfl <;> rfl
  · subst hw; rfl
  · subst hw; rfl

theorem swW_switch {id : Nat} {w : String} {x : Nat} (h : swW id w x) : switchW w = true := by
  unfold swW at h
  rcases h with ⟨rfl | rfl, -⟩ <;> rfl

theorem pend_prot {s : Sys n} {j : Fin n} {w : String} {x : Nat} (h : Pend s j w x) : protW w = true := by
  unfold Pend at h; unfold protW
  rcases h with ⟨-, h⟩ | h
  · simp [ownW_lock h]
  · simp [swW_switch h]

/-! ## Facts of the concrete program, through the refinement -/

/-- A concrete CPU's id is its abstraction's. -/
theorem refines_id {s s' : Sys n} (he : rmap.absS s = rmap.projS s') (c : Fin n) :
    (s.cpu c).id = (s'.cpu c).id := by
  have := congrArg (fun t => (t.cpu c).id) he
  simpa [RMap.absS, RMap.projS, RMap.abs, RMap.proj] using this

/-- Two CPUs have two ids. -/
theorem ids_ne {s : Sys n} (hr : Model.Reach progC (init n) s) {i j : Fin n} (hij : i ≠ j) :
    (s.cpu i).id ≠ (s.cpu j).id := by
  obtain ⟨s', hr', he⟩ := Reach_refines rmap respects_ok sim_ok phi_zero hr
  have hI := inv_reach hr'
  rw [refines_id he i, refines_id he j, hI.ids i, hI.ids j]
  exact fun e => hij (Fin.ext e)

/-- A CPU in a section holds its space's lock, in the abstraction. -/
theorem holds_of_Hc {s s' : Sys n} (he : rmap.absS s = rmap.projS s') (c : Fin n)
    (hc : Hc (s.cpu c).pc = true) : holdsL (s'.cpu c) := by
  have hpc := refines_pc rmap he c
  simp only [Hc, decide_eq_true_eq] at hc
  unfold holdsL
  rw [← hpc]
  omega

/-- The protected word an instruction of the concrete program reads or
writes is, in every reachable state, one of its CPU's own: the table
names the reference, and the SC invariant says what its index is. -/
theorem acc_own {s : Sys n} (hr : Model.Reach progC (init n) s) (i : Fin n) {ins : Instr} {r : Ref}
    (hins : progC[(s.cpu i).pc]? = some ins) (hrf : ins.ref? = some r) (hp : protW r.name = true) :
    ownW (s.cpu i).id r.name (r.eval (s.cpu i)) ∨ swW (s.cpu i).id r.name (r.eval (s.cpu i)) := by
  obtain ⟨p, hmem, hpc1, hpr⟩ := acc_table hins hrf hp
  obtain ⟨s', hr', he⟩ := Reach_refines rmap respects_ok sim_ok phi_zero hr
  have hI := inv_reach hr'
  have hk := hI.cpu i
  have hpc := refines_pc rmap he i
  have hid := refines_id he i
  have he' : (s.cpu i).l "e" = (s'.cpu i).l "e" := refines_local rmap he i (by decide)
  have hS : (s.cpu i).l "S" = (s'.cpu i).l "S" := refines_local rmap he i (by decide)
  have hi : (s.cpu i).l "i" = (s'.cpu i).l "i" := refines_local rmap he i (by decide)
  have hf : (s.cpu i).l "f" = (s'.cpu i).l "f" := refines_local rmap he i (by decide)
  subst hpr
  simp only [accTable, List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, prmOf, runMax, Ref.at_name, Ref.eval_at,
      Expr.eval] at hpc1 ⊢
  · -- 23: the map's load
    have hp' : (s'.cpu i).pc = 23 := by rw [← hpc, ← hpc1]
    left; left
    refine ⟨by simp, (s'.cpu i).l "i", hk.mapI (by omega), ?_⟩
    rw [he', hid]; exact hk.mapE (by omega)
  · -- 28: the map's permission half
    have hp' : (s'.cpu i).pc = 28 := by rw [← hpc, ← hpc1]
    left; left
    refine ⟨by simp, (s'.cpu i).l "i", hk.mapI (by omega), ?_⟩
    rw [he', hid]; exact hk.mapE (by omega)
  · -- 29: the map's store
    have hp' : (s'.cpu i).pc = 29 := by rw [← hpc, ← hpc1]
    left; left
    refine ⟨by simp, (s'.cpu i).l "i", hk.mapI (by omega), ?_⟩
    rw [he', hid]; exact hk.mapE (by omega)
  · -- 56: the batch's load
    have hp' : (s'.cpu i).pc = 56 := by rw [← hpc, ← hpc1]
    left; left
    refine ⟨by simp, (s'.cpu i).l "i", hk.unI (by omega), ?_⟩
    rw [he', hid]; exact hk.unE (by omega)
  · -- 61: the record slot
    have hp' : (s'.cpu i).pc = 61 := by rw [← hpc, ← hpc1]
    left; right; left
    refine ⟨rfl, (s'.cpu i).l "i", by have := hk.unI (by omega); omega, ?_⟩
    rw [hS, hi, hid, hk.sp (by omega)]
  · -- 62: the count
    have hp' : (s'.cpu i).pc = 62 := by rw [← hpc, ← hpc1]
    left; right; right
    refine ⟨rfl, ?_⟩
    rw [hS, hid, hk.sp (by omega)]
  · -- 63: the clear
    have hp' : (s'.cpu i).pc = 63 := by rw [← hpc, ← hpc1]
    left; left
    refine ⟨by simp, (s'.cpu i).l "i", hk.unI (by omega), ?_⟩
    rw [he', hid]; exact hk.unE (by omega)
  · -- 64: the link
    have hp' : (s'.cpu i).pc = 64 := by rw [← hpc, ← hpc1]
    left; left
    refine ⟨by simp, (s'.cpu i).l "i", hk.unI (by omega), ?_⟩
    rw [hf, hid]; exact hk.unF (by omega)
  · -- 70: the record's clear
    have hp' : (s'.cpu i).pc = 70 := by rw [← hpc, ← hpc1]
    left; right; right
    refine ⟨rfl, ?_⟩
    rw [hS, hid, hk.sp (by omega)]
  · -- 80: the join
    right; exact ⟨by simp, rfl⟩
  · -- 81: the load
    right; exact ⟨by simp, rfl⟩
  · -- 82: the join's clear
    right; exact ⟨by simp, rfl⟩
  · -- 114: the protection's load
    have hp' : (s'.cpu i).pc = 114 := by rw [← hpc, ← hpc1]
    left; left
    refine ⟨by simp, 0, by omega, ?_⟩
    rw [he', hid]; exact hk.pE (by omega)
  · -- 119: the permission's load
    have hp' : (s'.cpu i).pc = 119 := by rw [← hpc, ← hpc1]
    left; left
    refine ⟨by simp, 0, by omega, ?_⟩
    rw [he', hid]; exact hk.pE (by omega)
  · -- 122: the narrowing's store
    have hp' : (s'.cpu i).pc = 122 := by rw [← hpc, ← hpc1]
    left; left
    refine ⟨by simp, 0, by omega, ?_⟩
    rw [he', hid]; exact hk.pE (by omega)
  · -- 130: the widening's store
    have hp' : (s'.cpu i).pc = 130 := by rw [← hpc, ← hpc1]
    left; left
    refine ⟨by simp, 0, by omega, ?_⟩
    rw [he', hid]; exact hk.pE (by omega)

/-- A step keeps its CPU's id. -/
theorem step_id (prog : List Instr) (s : Sys n) (k : Fin n) (v : Nat) :
    ((step prog s k v).cpu k).id = (s.cpu k).id := by
  unfold step
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · rfl
  · cases ins <;> simp [execInstr]

/-- A non-draining step from a section stays in it. -/
theorem step_Hc (s : Sys n) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : progC[(s.cpu k).pc]? = some ins) (hH : Hc (s.cpu k).pc = true) (hdr : ins.drains = false) :
    Hc ((step progC s k v).cpu k).pc = true := by
  have hs : ∀ a b, ins ≠ Instr.switch a b := fun a b hh => no_switch (hh ▸ hins)
  exact exit_ok hins hH hdr _ (step_pc_mem s k v hins hs)

theorem footprint : Footprint (n := n) progC (fun x => protW x = true) Pend where
  plain := fun pc r e h => (store_prot h).1
  pendProt := fun s j w k hp => pend_prot hp
  noSwitch := fun s _ k a b h w x _ => no_switch h
  keepOwn := by
    intro s hr k v ins hins hdr w x hp
    unfold Pend at hp ⊢
    rw [step_id]
    rcases hp with ⟨hH, ho⟩ | hs
    · exact Or.inl ⟨step_Hc s k v hins hH hdr, ho⟩
    · exact Or.inr hs
  keepOther := by
    intro s hr k j v hjk w x hp
    unfold Pend at hp ⊢
    rw [step_cpu_ne (prog := progC) s k j v hjk]
    exact hp
  stored := by
    intro s hr k v r e hins
    obtain ⟨hp, hsw⟩ := store_prot hins
    unfold Pend
    rw [step_id]
    rcases acc_own hr k hins rfl hp with ho | hs
    · left
      refine ⟨?_, ho⟩
      rcases hsw with hsw | hH
      · exfalso
        have hl := ownW_lock ho
        simp only [lockW, switchW, Bool.or_eq_true, beq_iff_eq] at hl hsw
        rcases hsw with h1 | h1 <;> rw [h1] at hl <;> simp at hl
      · exact step_Hc s k v hins hH rfl
    · exact Or.inr hs
  apartPend := by
    intro s hr i j hij w x hi hj
    have hne := ids_ne hr hij
    unfold Pend at hi hj
    rcases hi with ⟨-, hi⟩ | hi <;> rcases hj with ⟨-, hj⟩ | hj
    · exact hne (ownW_inj hi hj)
    · exact ownW_swW hi hj
    · exact ownW_swW hj hi
    · exact hne (swW_inj hi hj)
  apartAcc := by
    intro s hr i j hij ins r hins hrf hp hj
    have hne := ids_ne hr hij
    unfold Pend at hj
    rcases acc_own hr i hins hrf hp with hi | hi <;> rcases hj with ⟨-, hj⟩ | hj
    · exact hne (ownW_inj hi hj)
    · exact ownW_swW hi hj
    · exact ownW_swW hj hi
    · exact hne (swW_inj hi hj)

/-! ## The theorems under TSO -/

section tso
variable {T : SysT n}

/-- Every TSO-reachable state has an SC-reachable view, and every
buffered store is in its CPU's footprint. -/
theorem space_tso (h : ReachT progC (initT n) T) :
    Model.Reach progC (init n) T.view ∧ BufIn Pend T :=
  drf_tso_foot footprint h

/-- A CPU outside the sections has nothing buffered but its own switch
words: after the release, and before the next acquire, every store to
an entry, a permission, a record or a link is in memory. -/
theorem space_buffers_tso (h : ReachT progC (initT n) T) (j : Fin n) (hj : Hc (T.cpu j).pc = false) :
    ∀ e ∈ T.buf j, switchW e.1 = true ∧ e.2.1 = (T.cpu j).id := by
  intro e he
  have hp := (space_tso h).2 j e he
  unfold Pend at hp
  simp only [SysT.view_cpu] at hp
  rcases hp with ⟨hH, -⟩ | hs
  · simp [hj] at hH
  · exact ⟨swW_switch hs, hs.2⟩

/-- No two CPUs are in a section of one lock, under TSO. -/
theorem space_mutex_tso (h : ReachT progC (initT n) T) (i j : Fin n)
    (hi : Hc (T.cpu i).pc = true) (hj : Hc (T.cpu j).pc = true) (hl : (T.cpu i).l "l" = (T.cpu j).l "l") :
    i = j := by
  obtain ⟨s', hr', he⟩ := Reach_refines rmap respects_ok sim_ok phi_zero (space_tso h).1
  have hI := inv_reach hr'
  have hli : (T.cpu i).l "l" = (s'.cpu i).l "l" := refines_local rmap he i (by decide)
  have hlj : (T.cpu j).l "l" = (s'.cpu j).l "l" := refines_local rmap he j (by decide)
  have hpi := refines_pc rmap he i
  have hpj := refines_pc rmap he j
  simp only [SysT.view_cpu] at hli hlj hpi hpj
  have hui : (s'.cpu i).l "l" = (s'.cpu i).id + 1 := by
    apply (hI.cpu i).lS
    simp only [Hc, decide_eq_true_eq] at hi; rw [← hpi]; omega
  have huj : (s'.cpu j).l "l" = (s'.cpu j).id + 1 := by
    apply (hI.cpu j).lS
    simp only [Hc, decide_eq_true_eq] at hj; rw [← hpj]; omega
  apply Fin.ext
  rw [← hI.ids i, ← hI.ids j]
  rw [hli, hlj, hui, huj] at hl
  omega

/-- A CPU in a section is named by its lock's owner word, in memory:
the owner word is written by exchanges and compare-and-swaps only, so
no buffer holds it and `T.g` and the drained view agree on it. -/
theorem space_owner_tso (h : ReachT progC (initT n) T) (i : Fin n) (hi : Hc (T.cpu i).pc = true) :
    T.g "owner" ((T.cpu i).l "l") = (T.cpu i).id + 1 := by
  obtain ⟨hr, hb⟩ := space_tso h
  obtain ⟨s', hr', he⟩ := Reach_refines rmap respects_ok sim_ok phi_zero hr
  have hI := inv_reach hr'
  have hk := hI.cpu i
  have hl : (T.cpu i).l "l" = (s'.cpu i).l "l" := refines_local rmap he i (by decide)
  have hid : (T.cpu i).id = (s'.cpu i).id := refines_id he i
  have hagree : T.view.g "owner" ((T.cpu i).l "l") = T.g "owner" ((T.cpu i).l "l") := by
    simp only [SysT.view_g]
    apply drainAll_at
    intro j e he' ⟨h1, _⟩
    have := pend_prot (hb j e he')
    rw [h1] at this
    simp [protW, lockW, switchW] at this
  rw [← hagree, VM.Space.refines_word he (w := "owner") (by decide), hl, hid]
  have hh := holds_of_Hc he i (by simpa using hi)
  rw [hk.lS (by unfold holdsL at hh; omega)]
  exact hk.holds hh

/-- Every SC-reachable state of `progC` has a trace of the TLB machine
alongside. -/
theorem reach_creachC {s : Sys n} (h : Model.Reach progC (init n) s) : ∃ st, CReachC s st := by
  induction h with
  | refl => exact ⟨_, CReachC.start⟩
  | next k v _ ih =>
    obtain ⟨st, hst⟩ := ih
    exact creachC_sim hst k v

/-- `unmap_clean_c` under TSO, of the drained state: a CPU about to
return from `space_unmap_run` (concrete pc 194) finds each frame of its
run in no TLB and in no table of the machine the drained memory
abstracts to, and the chain from `head` through the links is the run. -/
theorem unmap_clean_tso (h : ReachT progC (initT n) T) (k : Fin n) (hp : (T.cpu k).pc = 194) :
    ∃ st : St KPage Nat (Fin n), CReachC T.view st ∧
      (∀ j, j < (T.cpu k).l "n" →
        (∀ c p, ¬ st.tlb c p (.frame ((T.cpu k).l "va" + j))) ∧
        (∀ P i, st.mem P i ≠ some (.frame ((T.cpu k).l "va" + j)))) ∧
      chainOf T.view.g ((T.cpu k).l "head") ((T.cpu k).l "n") = runDown (T.cpu k).id ((T.cpu k).l "n") := by
  obtain ⟨st, hst⟩ := reach_creachC (space_tso h).1
  exact ⟨st, hst, unmap_clean_c hst k hp⟩

/-- `destroy_clean_c` under TSO: a CPU that has freed its space's user
half (concrete pc 248) finds the root, the table and every frame of
its run in no TLB and in no table, no flush having been done. -/
theorem destroy_clean_tso (h : ReachT progC (initT n) T) (k : Fin n) (hp : (T.cpu k).pc = 248) :
    ∃ st : St KPage Nat (Fin n), CReachC T.view st ∧
      ((∀ c p, ¬ st.tlb c p (.uroot ((T.cpu k).id + 1))) ∧ (∀ P i, st.mem P i ≠ some (.uroot ((T.cpu k).id + 1)))) ∧
      ((∀ c p, ¬ st.tlb c p (.utab ((T.cpu k).id + 1))) ∧ (∀ P i, st.mem P i ≠ some (.utab ((T.cpu k).id + 1)))) ∧
      ∀ j, j < 4 →
        (∀ c p, ¬ st.tlb c p (.frame (pg (T.cpu k).id j))) ∧ (∀ P i, st.mem P i ≠ some (.frame (pg (T.cpu k).id j))) := by
  obtain ⟨st, hst⟩ := reach_creachC (space_tso h).1
  exact ⟨st, hst, destroy_clean_c hst k hp⟩

/-- `narrow_clean_c` under TSO: a CPU whose narrowing is done (concrete
pc 339) finds the table holding the page's frame with the narrowed
permission, read-only or none, and no CPU that owns a path through the
space's user half holds a pair for the page with a right that
permission lacks (for none, no pair at all). -/
theorem narrow_clean_tso (h : ReachT progC (initT n) T) (k : Fin n) (hp : (T.cpu k).pc = 339) :
    ∃ st : St KPage Nat (Fin n), CReachC T.view st ∧
      st.mem (.utab ((T.cpu k).id + 1)) (pg (T.cpu k).id 0) = some (.frame (pg (T.cpu k).id 0)) ∧
      (st.perm (.utab ((T.cpu k).id + 1)) (pg (T.cpu k).id 0) = Perm.ro ∨
       st.perm (.utab ((T.cpu k).id + 1)) (pg (T.cpu k).id 0) = Perm.none) ∧
      (∀ c p, st.ownerOf (st.cr3 c) p = .user ((T.cpu k).id + 1) →
        ∀ w, ¬ Perm.le w (st.perm (.utab ((T.cpu k).id + 1)) (pg (T.cpu k).id 0)) →
          ¬ st.cache c p (.frame (pg (T.cpu k).id 0)) w) ∧
      (st.perm (.utab ((T.cpu k).id + 1)) (pg (T.cpu k).id 0) = Perm.none →
        ∀ c p, st.ownerOf (st.cr3 c) p = .user ((T.cpu k).id + 1) →
          ∀ w, ¬ st.cache c p (.frame (pg (T.cpu k).id 0)) w) := by
  obtain ⟨st, hst⟩ := reach_creachC (space_tso h).1
  exact ⟨st, hst, narrow_clean_c hst k hp⟩

end tso

/-- info: 'VM.Space.space_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms space_tso

/-- info: 'VM.Space.unmap_clean_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unmap_clean_tso

/-- info: 'VM.Space.destroy_clean_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms destroy_clean_tso

/-- info: 'VM.Space.narrow_clean_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms narrow_clean_tso

end VM.Space
