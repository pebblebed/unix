-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.cow_ref
import vm.cow_tso

/-!
# vm/cow_ref_tso.lean

The copy-on-write program with the adaptive lock's real bodies,
vm/cow_ref.lean's `progC`, under x86-TSO (PLAN.md, "Memory model";
model/DRF.lean). vm/cow_tso.lean carries vm/cow_thm.lean's theorems to
TSO for `progA`, where the lock is its specification; this module does
the same for the program the C has, in vm/space_tso.lean's shape: the
footprint form of the data-race-freedom theorem (`drf_tso_foot`)
applied to `progC`, with the facts the footprint needs read off the
abstract invariant through the refinement of model/Refine.lean.

The sections are `progC`'s pcs whose abstract image under `rmap.φ` is
in vm/cow_tso.lean's `SecB`: from the entry's address to the release's
exchange. The real acquire's instructions map to abstract pcs before
the section and the real release's after its exchange to the pc after
it, so a CPU inside a lock body is outside every section. The plain
stores are to an entry and its permission (`pte`, `prm`), and each
access to one is, at its abstract pc, the reference the table
`accTable` names (loads at 27, 56, 61, 97, 127, 129, 178; stores at
29, 30, 65, 99, 100, 136, 147, 151, 152, 181; each `Ref.at w (.var
"e")`), at a pc where the abstract invariant has `e` an entry of the
CPU's space (`eE`, `vaR`; `inEB`). A CPU's footprint inside a section
is the entries and permissions of its space; two CPUs' footprints are
apart because the space's lock is held by one of them
(`Inv.lock_excl`, of the abstract state).

The lock's own words, done as vm/space_tso.lean does them: the check
(`footCheck`, by `decide`) admits no plain store but to `pte` and
`prm`, so the owner word, the waiters, the chain locks, the
turnstile's and the thread states' words (concurrency/adaptive.lean's
bodies) are moved by exchanges and compare-and-swaps only and are
never buffered. So the lock's mutual exclusion is a theorem of the
TSO state (`cow_mutex_c_tso`) and its owner word, read from memory
`T.g`, names the holder (`cow_owner_c_tso`).

What is proved, for every TSO-reachable state `T` of `progC` on any
number of CPUs:

* `cow_c_tso`: `T.view`, every buffer drained, is reachable under SC,
  and every buffered store is in its CPU's footprint.
* `cow_buffers_c_tso`: a CPU outside the sections, inside a lock body
  included, has nothing buffered.
* `count_mappings_c_tso`, `writable_single_c_tso`, `mapped_live_c_tso`:
  vm/cow_ref.lean's `count_mappings_c`, `writable_single_c` and
  `mapped_live_c` of `T.view`.

Assumed, as for every theorem of model/DRF.lean: one thread per CPU,
no preemption inside a section, the C compiler. The page walker reads
`T.g`, not `T.view`, as in vm/space_tso.lean: what a fill sees of an
entry a CPU in a section has not drained is not covered here; the
order the protocol needs of it is the cross-call's, which drains.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Cow.RefT
open Model

variable {n : Nat}

/-! ## The sections, the access table and the check -/

/-- The sections of `progC`: the pcs whose abstract image is in a
section proper (`SecB`). -/
def SecC (pc : Nat) : Bool := SecB (rmap.φ pc)

/-- The accesses of an entry or a permission, by abstract pc: each
names the entry `e`. -/
def accTable : List (Nat × Ref) :=
  [(27, Ref.at "pte" (.var "e")), (56, Ref.at "pte" (.var "e")), (61, Ref.at "prm" (.var "e")),
   (97, Ref.at "pte" (.var "e")), (127, Ref.at "pte" (.var "e")), (129, Ref.at "prm" (.var "e")),
   (178, Ref.at "pte" (.var "e")),
   (29, Ref.at "prm" (.var "e")), (30, Ref.at "pte" (.var "e")), (65, Ref.at "prm" (.var "e")),
   (99, Ref.at "prm" (.var "e")), (100, Ref.at "pte" (.var "e")), (136, Ref.at "prm" (.var "e")),
   (147, Ref.at "pte" (.var "e")), (151, Ref.at "prm" (.var "e")), (152, Ref.at "pte" (.var "e")),
   (181, Ref.at "pte" (.var "e"))]

/-- Every pc of the table is one where the CPU has an entry, and every
reference of it is the entry's word or its permission. -/
theorem table_ok : accTable.all (fun p => inEB p.1 &&
    (p.2 == Ref.at "pte" (.var "e") || p.2 == Ref.at "prm" (.var "e"))) = true := by decide

/-- The per-instruction discipline: an access to `pte` or `prm` is the
table's at its abstract pc; a plain store is to one of them; no
`switch`; a section is left only by a draining instruction and
assigns no `S`. -/
def insCheck (pc : Nat) (ins : Instr) : Bool :=
  (match ins.ref? with
   | some r => !protW r.name || accTable.any (fun p => p.1 == rmap.φ pc && p.2 == r)
   | none => true) &&
  (match ins with | .store r _ => protW r.name | _ => true) &&
  (match ins with | .switch .. => false | _ => true) &&
  (!SecC pc || ins.drains || ((ins.nextPcs pc).all SecC && ins.def? != some "S"))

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
    inEB (rmap.φ pc) = true ∧ (r = Ref.at "pte" (.var "e") ∨ r = Ref.at "prm" (.var "e")) := by
  have := key pc ins hins
  simp only [insCheck, hrf, hp, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
  obtain ⟨p, hmem, hp⟩ := List.any_eq_true.1 this.1.1.1
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  have ht := List.all_eq_true.1 table_ok p hmem
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
  rw [← hp.1, ← hp.2]
  exact ht

theorem store_prot {pc : Nat} {r : Ref} {e : Expr} (hins : progC[pc]? = some (Instr.store r e)) :
    protW r.name = true := by
  have := key pc _ hins
  simp only [insCheck, Bool.and_eq_true] at this
  exact this.1.1.2

theorem no_switch {pc : Nat} {a b : Expr} (hins : progC[pc]? = some (Instr.switch a b)) : False := by
  have := key pc _ hins
  simp [insCheck] at this

theorem exit_ok {pc : Nat} {ins : Instr} (hins : progC[pc]? = some ins) (hH : SecC pc = true)
    (hdr : ins.drains = false) : (∀ pc' ∈ ins.nextPcs pc, SecC pc' = true) ∧ ins.def? ≠ some "S" := by
  have := key pc ins hins
  simp only [insCheck, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at this
  rcases this.2 with (h | h) | h
  · simp [hH] at h
  · simp [hdr] at h
  · exact ⟨List.all_eq_true.1 h.1, h.2⟩

/-! ## The footprint -/

/-- The words CPU `j`'s buffer may hold in state `s`: inside a
section, the entries and permissions of its space. -/
def Pend (s : Sys n) (j : Fin n) (w : String) (x : Nat) : Prop :=
  SecC (s.cpu j).pc = true ∧ (w = "pte" ∨ w = "prm") ∧ ownE ((s.cpu j).l "S") x

/-! ## Facts of the concrete program, through the refinement -/

/-- A concrete CPU in a section holds its space's lock, in the
abstraction. -/
theorem holds_of_SecC {s s' : Sys n} (he : rmap.absS s = rmap.projS s') (c : Fin n)
    (h : SecC (s.cpu c).pc = true) : holdsL (s'.cpu c) := by
  have hpc := refines_pc rmap he c
  apply SecB_holds
  unfold SecC at h
  rw [← hpc]; exact h

theorem S_eq {s s' : Sys n} (he : rmap.absS s = rmap.projS s') (c : Fin n) :
    (s.cpu c).l "S" = (s'.cpu c).l "S" := refines_local rmap he c (by decide)

/-- An access to an entry or a permission is to an entry of the
accessing CPU's space, inside its section. -/
theorem acc_own {s : Sys n} (hr : Reach progC (init n) s) (i : Fin n) {ins : Instr} {r : Ref}
    (hins : progC[(s.cpu i).pc]? = some ins) (hrf : ins.ref? = some r) (hp : protW r.name = true) :
    SecC (s.cpu i).pc = true ∧ (r.name = "pte" ∨ r.name = "prm") ∧
      ownE ((s.cpu i).l "S") (r.eval (s.cpu i)) := by
  obtain ⟨hE, hr2⟩ := acc_table hins hrf hp
  obtain ⟨s', hr', he⟩ := refines hr
  have hk := (inv_reach hr').cpu i
  have hpc := refines_pc rmap he i
  rw [hpc] at hE
  have hin := inEB_inE hE
  have hee := hk.eE hin
  have hva := hk.vaR (by unfold inE at hin; omega)
  have he' : (s.cpu i).l "e" = (s'.cpu i).l "e" := refines_local rmap he i (by decide)
  have hv' : (s.cpu i).l "va" = (s'.cpu i).l "va" := refines_local rmap he i (by decide)
  refine ⟨?_, ?_, (s.cpu i).l "va", by rw [hv']; exact hva, ?_⟩
  · unfold SecC; rw [hpc]; exact inEB_SecB hE
  · rcases hr2 with rfl | rfl <;> simp [Ref.at_name]
  · rcases hr2 with rfl | rfl <;> simp only [Ref.eval_at, Expr.eval] <;> rw [he', hee, S_eq he, hv']

theorem footprint : Footprint (n := n) progC (fun x => protW x = true) Pend where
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
    rw [step_keeps_local progC s k v hins hs hdef]; exact ho
  keepOther := by
    intro s hr k j v hjk w x hp
    unfold Pend at hp ⊢
    rw [step_cpu_ne (prog := progC) s k j v hjk]
    exact hp
  stored := by
    intro s hr k v r e hins
    obtain ⟨hS, hw, ho⟩ := acc_own hr k hins rfl (store_prot hins)
    have hs : ∀ a b, Instr.store r e ≠ Instr.switch a b := fun a b hh => nomatch hh
    obtain ⟨hnext, hdef⟩ := exit_ok hins hS rfl
    refine ⟨hnext _ (step_pc_mem s k v hins hs), hw, ?_⟩
    rw [step_keeps_local progC s k v hins hs hdef]; exact ho
  apartPend := by
    intro s hr i j hij w x hi hj
    obtain ⟨s', hr', he⟩ := refines hr
    apply hij
    refine (inv_reach hr').lock_excl (holds_of_SecC he i hi.1) (holds_of_SecC he j hj.1) ?_
    rw [← S_eq he i, ← S_eq he j]
    exact ownE_inj hi.2.2 hj.2.2
  apartAcc := by
    intro s hr i j hij ins r hins hrf hp hj
    obtain ⟨hS, -, ho⟩ := acc_own hr i hins hrf hp
    obtain ⟨s', hr', he⟩ := refines hr
    apply hij
    refine (inv_reach hr').lock_excl (holds_of_SecC he i hS) (holds_of_SecC he j hj.1) ?_
    rw [← S_eq he i, ← S_eq he j]
    exact ownE_inj ho hj.2.2

/-! ## The theorems under TSO -/

section tso
variable {T : SysT n}

/-- Every TSO-reachable state of the concrete program has an
SC-reachable view, and every buffered store is to an entry of its
CPU's space, inside a section. -/
theorem cow_c_tso (h : ReachT progC (initT n) T) :
    Reach progC (init n) T.view ∧ BufIn Pend T :=
  drf_tso_foot footprint h

/-- A CPU outside the sections, a lock body included, has nothing
buffered. -/
theorem cow_buffers_c_tso (h : ReachT progC (initT n) T) (j : Fin n) (hj : SecC (T.cpu j).pc = false) :
    ∀ e ∈ T.buf j, False := by
  intro e he
  have hp := (cow_c_tso h).2 j e he
  unfold Pend at hp
  simp only [SysT.view_cpu] at hp
  simp [hj] at hp

/-- No two CPUs are in sections of one space's lock, under TSO. -/
theorem cow_mutex_c_tso (h : ReachT progC (initT n) T) (i j : Fin n)
    (hi : SecC (T.cpu i).pc = true) (hj : SecC (T.cpu j).pc = true) (hS : (T.cpu i).l "S" = (T.cpu j).l "S") :
    i = j := by
  obtain ⟨s', hr', he⟩ := refines (cow_c_tso h).1
  refine (inv_reach hr').lock_excl (holds_of_SecC he i (by simpa using hi))
    (holds_of_SecC he j (by simpa using hj)) ?_
  have hi' := S_eq he i
  have hj' := S_eq he j
  simp only [SysT.view_cpu] at hi' hj'
  rw [← hi', ← hj']; exact hS

/-- A CPU in a section is named by its lock's owner word, in memory:
the owner word is written by exchanges and compare-and-swaps only, so
no buffer holds it and `T.g` and the drained view agree on it. -/
theorem cow_owner_c_tso (h : ReachT progC (initT n) T) (i : Fin n) (hi : SecC (T.cpu i).pc = true) :
    T.g "owner" ((T.cpu i).l "S") = (T.cpu i).id + 1 := by
  obtain ⟨hr, hb⟩ := cow_c_tso h
  obtain ⟨s', hr', he⟩ := refines hr
  have hk := (inv_reach hr').cpu i
  have hS := S_eq he i
  have hid : (T.cpu i).id = (s'.cpu i).id := by
    have := congrArg (fun t => (t.cpu i).id) he
    simpa [RMap.absS, RMap.projS, RMap.abs, RMap.proj] using this
  simp only [SysT.view_cpu] at hS
  have hagree : T.view.g "owner" ((T.cpu i).l "S") = T.g "owner" ((T.cpu i).l "S") := by
    simp only [SysT.view_g]
    apply drainAll_at
    intro j e he' ⟨h1, _⟩
    have := (hb j e he').2.1
    rw [h1] at this
    simp at this
  rw [← hagree, refines_word rmap he (w := "owner") (by decide), hS, hid]
  exact hk.holds (holds_of_SecC he i (by simpa using hi))

theorem count_mappings_c_tso (h : ReachT progC (initT n) T) (x : Nat) (hx : x ≠ 0) :
    T.view.g "shared" x + T.view.g "live" x =
      T.view.g "dropped" x + countBelow T.view.g "pte" x NE + cpuSum T.view.cpu (Hc x) + B T.view.g x :=
  count_mappings_c (cow_c_tso h).1 x hx

theorem writable_single_c_tso (h : ReachT progC (initT n) T) (e : Nat) (he : T.view.g "pte" e ≠ 0)
    (hw : T.view.g "prm" e = 1) :
    countBelow T.view.g "pte" (T.view.g "pte" e) NE = 1 ∧ cpuSum T.view.cpu (Hc (T.view.g "pte" e)) = 0 ∧
      B T.view.g (T.view.g "pte" e) = 0 :=
  writable_single_c (cow_c_tso h).1 e he hw

theorem mapped_live_c_tso (h : ReachT progC (initT n) T) (e : Nat) (he : T.view.g "pte" e ≠ 0) :
    T.view.g "live" (T.view.g "pte" e) = 1 :=
  mapped_live_c (cow_c_tso h).1 e he

end tso

/-- info: 'VM.Cow.RefT.cow_c_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cow_c_tso

/-- info: 'VM.Cow.RefT.cow_owner_c_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cow_owner_c_tso

/-- info: 'VM.Cow.RefT.count_mappings_c_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count_mappings_c_tso

end VM.Cow.RefT
