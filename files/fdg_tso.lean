-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fdg_tso_key
import files.fdg_foot

/-!
# files/fdg_tso.lean

The growing descriptor table's program under x86-TSO (PLAN.md, c26b):
files/fdg_foot.lean's argument, of `progC`, the program the C had
until the lending switch (PEB-1099: the previous adaptive lock's real
bodies inlined, a slot the word of its table's storage). What that module asks of a program is given here
(`setup`): the kernel's check of the 3134 instructions
(files/fdg_tso_key.lean) and, of every state `progC` reaches, the
state of the logical program it stands beside (`ci`: the refinement of
files/fdg_cinv.lean and the simulation of files/fdg_vinv.lean, with
the pc, the locals, the shares and the words each read across).

What is proved, for every TSO-reachable state `T` of any number of
CPUs (fdg_foot.lean's header says what each part of the argument is,
and what the lock and the publication's order each give):

* `fdg_tso`: `T.view`, the state with every store buffer drained, is
  reachable under SC, so every theorem of fdg_cinv.lean transfers to
  it (`view_tso`, and `storage_out_tso`, `storage_one_table_tso`,
  `sized_tso`, `reserved_empty_tso` by name); the pcs and locals are
  `T`'s own.
* `storage_pending_tso`: a store pending to a storage's word is to a
  storage that is out in memory, and no other CPU has it in its
  footprint; `table_pending_tso`: one pending to a table's storage or
  size is to a table no other CPU has in its footprint;
  `count_pending_tso`: one pending to a count is to a table whose only
  share is its CPU's.
* `unprot_tso`: a word of any other name is in memory as the view has
  it: the files' counts, the box, the allocators' words, the lock.
* `access_out` (SC) and `access_out_tso`: every load and every store
  of a storage's word, by any instruction of the program, is to a
  storage that is out (in memory, under TSO): the old storage is not
  read or written after its free, as a statement of the program's own
  instructions (PLAN.md, c26, (b)).
* `c_table_count`, `table_count_tso`, `c_open_file_count`,
  `open_file_count_tso`: the two counts, the table's of the view and
  the file's in memory, the slots those of the logical state the
  program stands beside.
-/

set_option warningAsError true

namespace Files.Fdg
open Model

variable {n : Nat}

theorem heldT_proj (c : Cpu) : heldT (rmap.proj c) = heldT c := rfl
theorem heldF_proj (c : Cpu) : heldF (rmap.proj c) = heldF c := rfl

theorem klocs_kept {x : String} (h : Foot.klocs x = true) : rmap.keepL x = true := by
  simp only [Foot.klocs, Bool.or_eq_true, beq_iff_eq, or_assoc] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Every state the concrete program reaches stands beside a state
of the logical program. -/
theorem ci {s : Sys n} (h : Reach progC (init n) s) : ∃ a : Sys n, Foot.CI rmap s a := by
  obtain ⟨sP, hr, hw, hc⟩ := refines h
  obtain ⟨sA, ra, -, hcpu, -, r⟩ := sim hr
  have hc' : ∀ c, rmap.abs (s.cpu c) = rmap.proj (sA.cpu c) := fun c => by rw [hc c, hcpu]
  have oth : ∀ w, rmap.keepW w = true → ¬ isP w → ∀ i, s.g w i = sA.g w i := by
    intro w hk hp i
    rw [hw w i hk]
    refine r.oth w (fun hl => ?_) hp i
    rcases hl with e | e | e <;> (rw [e] at hk; exact absurd hk (by decide))
  refine ⟨sA, ra, fun c => ?_, fun c x hx => ?_, fun c => ?_, fun c => ?_,
    oth "stor" (by decide) not_isP_stor, oth "cap" (by decide) not_isP_cap,
    oth "refs" (by decide) (by simp [isP]), oth "box" (by decide) (by simp [isP]),
    oth "slive" (by decide) (by simp [isP]), oth "fcnt" (by decide) (by simp [isP]),
    fun lw pw hch t j hj => ?_⟩
  · have := congrArg (fun q => q.pc) (hc' c)
    simpa [RMap.abs, RMap.proj] using this.symm
  · have := congrArg (fun q => q.l x) (hc' c)
    simpa [RMap.abs, RMap.proj, RMap.locals, klocs_kept hx] using this
  · rw [hc' c]; exact heldT_proj _
  · rw [hc' c]; exact heldF_proj _
  · rw [r.view lw pw hch t j hj]
    have e1 : rmap.keepW pw = true := by
      rcases hch with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> (rw [e]; decide)
    unfold viewAt
    rw [hw "stor" _ (by decide), hw "cap" _ (by decide), hw pw _ e1]

/-- `progC` with its map is a program fdg_foot.lean's argument is of. -/
theorem setup : Foot.Setup progC rmap := ⟨key, fun _ h => ci h⟩

/-! ## The theorems -/

/-- The footprint discipline of model/DRF.lean holds of the program. -/
theorem footprint : Footprint (n := n) progC Foot.protW (Foot.Pend rmap) := Foot.footprint setup

/-- Every state the program reaches under TSO has, with its store
buffers drained, a state the program reaches under SC. -/
theorem fdg_tso {T : SysT n} (h : ReachT progC (initT n) T) : Reach progC (init n) T.view :=
  Foot.tso setup h

/-- A word the module does not store plainly is in memory as the view
has it. -/
theorem unprot_tso {T : SysT n} (h : ReachT progC (initT n) T) {w : String} (hw : ¬ Foot.protW w)
    (x : Nat) : T.view.g w x = T.g w x := Foot.unprot_tso setup h hw x

/-- A store pending to a storage's word is to a storage that is out,
in memory, and that no other CPU has in its footprint: no other CPU
has a store pending to it or reads or writes a word of it. -/
theorem storage_pending_tso {T : SysT n} (h : ReachT progC (initT n) T) (j : Fin n)
    (e : String × Nat × Nat) (he : e ∈ T.buf j) (hn : isP e.1) :
    ∃ x, x ≠ 0 ∧ x * 1024 ≤ e.2.1 ∧ e.2.1 < x * 1024 + 1024 ∧ T.g "slive" x = 1 ∧
      ∀ j', j' ≠ j → ¬ Foot.sfoot rmap T.view j' x := Foot.storage_pending_tso setup h j e he hn

/-- A store pending to a table's storage or size is to a table its
CPU has in its footprint, and no other CPU has. -/
theorem table_pending_tso {T : SysT n} (h : ReachT progC (initT n) T) (j : Fin n)
    (e : String × Nat × Nat) (he : e ∈ T.buf j) (hn : e.1 = "stor" ∨ e.1 = "cap") :
    Foot.tfoot rmap T.view j e.2.1 ∧ ∀ j', j' ≠ j → ¬ Foot.tfoot rmap T.view j' e.2.1 :=
  Foot.table_pending_tso setup h j e he hn

/-- A store pending to a table's count is to a table whose count is
one and of which its CPU holds a share; no other CPU does. -/
theorem count_pending_tso {T : SysT n} (h : ReachT progC (initT n) T) (j : Fin n)
    (e : String × Nat × Nat) (he : e ∈ T.buf j) (hn : e.1 = "refs") :
    T.view.g "refs" e.2.1 = 1 ∧
    ∀ c, c ≠ j → (heldT (rmap.abs (T.cpu c))).count e.2.1 = 0 :=
  Foot.count_pending_tso setup h j e he hn

/-- **No storage is read or written after its free** (SC). Every load
and every store of a storage's word, by any instruction of the
program, is to a storage that is out, at an index below FD_MAX. -/
theorem access_out {s : Sys n} (hr : Reach progC (init n) s) (k : Fin n) {ins : Instr} {r : Ref}
    (hins : progC[(s.cpu k).pc]? = some ins) (hrf : ins.ref? = some r) (hn : isP r.name) :
    ∃ x i, i < 1024 ∧ r.eval (s.cpu k) = x * 1024 + i ∧ x ≠ 0 ∧ s.g "slive" x = 1 :=
  Foot.access_out setup hr k hins hrf hn

/-- The same under TSO, of memory itself: the storage is out in
memory when the instruction is about to run. -/
theorem access_out_tso {T : SysT n} (h : ReachT progC (initT n) T) (k : Fin n) {ins : Instr}
    {r : Ref} (hins : progC[(T.cpu k).pc]? = some ins) (hrf : ins.ref? = some r)
    (hn : isP r.name) :
    ∃ x i, i < 1024 ∧ r.eval (T.cpu k) = x * 1024 + i ∧ x ≠ 0 ∧ T.g "slive" x = 1 :=
  Foot.access_out_tso setup h k hins hrf hn

/-- The view beside the logical program: fdg_cinv.lean's `c_view` of
the drained state, with the CPUs. -/
theorem view_tso {T : SysT n} (h : ReachT progC (initT n) T) : ∃ a : Sys n, Foot.CI rmap T.view a :=
  Foot.view_tso setup h

/-- A table's storage is out, in memory, the table's word read with
pending stores applied. -/
theorem storage_out_tso {T : SysT n} (h : ReachT progC (initT n) T) (t : Nat)
    (h0 : T.view.g "stor" t ≠ 0) : T.g "slive" (T.view.g "stor" t) = 1 := by
  rw [← unprot_tso h (by simp [Foot.protW, isP]) _]
  exact c_storage_out (fdg_tso h) t h0

/-- No two tables have one storage, of the view. -/
theorem storage_one_table_tso {T : SysT n} (h : ReachT progC (initT n) T) {t t' : Nat}
    (hne : t ≠ t') (h0 : T.view.g "stor" t ≠ 0) : T.view.g "stor" t ≠ T.view.g "stor" t' :=
  c_storage_one_table (fdg_tso h) hne h0

/-- A table with a share has one of the two sizes and a storage, of
the view. -/
theorem sized_tso {T : SysT n} (h : ReachT progC (initT n) T) (t : Nat) (ht : 1 ≤ t)
    (hr : 1 ≤ T.view.g "refs" t) :
    (T.view.g "cap" t = 64 ∨ T.view.g "cap" t = 1024) ∧ T.view.g "stor" t ≠ 0 :=
  c_sized (fdg_tso h) t ht hr

/-- A reserved slot of a table's storage names no file, of the view. -/
theorem reserved_empty_tso {T : SysT n} (h : ReachT progC (initT n) T) (t j : Nat)
    (h0 : T.view.g "stor" t ≠ 0) (hj : j < T.view.g "cap" t) (hj' : j < 1024)
    (hr : T.view.g "prsv" (T.view.g "stor" t * 1024 + j) ≠ 0) :
    T.view.g "pslot" (T.view.g "stor" t * 1024 + j) = 0 :=
  c_reserved_empty (fdg_tso h) t j h0 hj hj' hr

/-- The share count, of the concrete program: a table's count is the
shares held and the one in the box. -/
theorem c_table_count {s : Sys n} (h : Reach progC (init n) s) (t : Nat) (ht : 1 ≤ t) :
    s.g "refs" t = (if s.g "box" 0 = t then 1 else 0) +
      cpuSum s.cpu (fun c => (heldT (rmap.abs c)).count t) := Foot.table_count setup h t ht

/-- The share count under TSO, of the view (the box is in memory as
it is). -/
theorem table_count_tso {T : SysT n} (h : ReachT progC (initT n) T) (t : Nat) (ht : 1 ≤ t) :
    T.view.g "refs" t = (if T.g "box" 0 = t then 1 else 0) +
      cpuSum T.cpu (fun c => (heldT (rmap.abs c)).count t) := Foot.table_count_tso setup h t ht

/-- The open-file count, of the concrete program, over the logical
state it stands beside: a file's count is the slots naming it there
(each a storage's word here, through its table) plus the references
the CPUs hold. -/
theorem c_open_file_count {s : Sys n} (h : Reach progC (init n) s) :
    ∃ a : Sys n, Foot.CI rmap s a ∧ ∀ x, 1 ≤ x →
      s.g "fcnt" x = countBelow a.g "slot" x SB +
        cpuSum s.cpu (fun c => (heldF (rmap.abs c)).count x) := Foot.open_file_count setup h

/-- The open-file count under TSO: the count in memory. -/
theorem open_file_count_tso {T : SysT n} (h : ReachT progC (initT n) T) :
    ∃ a : Sys n, Foot.CI rmap T.view a ∧ ∀ x, 1 ≤ x →
      T.g "fcnt" x = countBelow a.g "slot" x SB +
        cpuSum T.cpu (fun c => (heldF (rmap.abs c)).count x) := Foot.open_file_count_tso setup h

/-! No `sorry` beneath the theorems. -/

/-- info: 'Files.Fdg.fdg_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fdg_tso
/-- info: 'Files.Fdg.storage_pending_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms storage_pending_tso
/-- info: 'Files.Fdg.table_pending_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table_pending_tso
/-- info: 'Files.Fdg.access_out_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms access_out_tso
/-- info: 'Files.Fdg.open_file_count_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms open_file_count_tso

end Files.Fdg
