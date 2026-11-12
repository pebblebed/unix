-- Copyright 2026 Pebblebed Management Company, LLC.
import memory_management.slab_alloc.slab_thm
import model.DRF

/-!
# memory_management/slab_alloc/slab_tso.lean

The slab's program under x86-TSO (PLAN.md, "Memory model";
model/DRF.lean). slab_thm.lean proves its theorems under the
sequentially consistent semantics; the lists' heads, a free object's
link, a frame's class and the counts are plain stores under the
slab's lock. This module applies the data-race-freedom theorem to the
concrete program `progC`, the one the C has (the adaptive lock's real
bodies inlined), so that what is proved under SC of the program holds
of every state the program reaches under TSO, up to the store
buffers.

The pc set `Hc` is the lock's section as slab_thm.lean's pc map sees
it: the concrete pcs that map to abstract 25 to 34 and 37 to 53
(`slab_alloc`, through either release) and 73 to 81 (`slab_free`).
The protected words are the four the module stores plainly: `fl`,
`taken`, `faux` and `onext`. The frame's owner word is not one: the
slab loads it and the frame allocator's step is a compare-and-swap.

One store is outside the section, so the one-lock theorem `drf_tso`
does not apply and the footprint form `drf_tso_foot` does: a holder
writes its object, a plain store to the object's first word at
abstract 57, which is the word the slab links free objects through.
It can still be in its CPU's buffer when that CPU calls `slab_free`;
it is drained by the lock's compare-and-swap before the section, and
that is the only way out of the stretch that follows it (`Scrib`,
concrete 150 to 160, the dead jump aside). So the footprint of a CPU
is: inside the section, every protected word but the first word of
an object in another's hand; from its store until it drains, the
first word of the object it holds (`Pend`). Two footprints are apart
because no two CPUs are in the section (`exclusive`), no object is in
two hands (`two_holders`: `objects_disjoint`), and a section's own
accesses to first words, at abstract 43, 51 and 79, are to objects in
no other hand: what the run of slab_inv.lean proves of each of its
steps (`body_safe`). That last is the SC proof's `Others` earning its
keep a second time: under TSO a holder's pending store to its object
cannot be to a word the section reads.

What is proved, for every TSO-reachable state `T` of any number of
CPUs (`slab_tso`, `slab_mutex_tso`, `slab_buffers_tso`,
`slab_pending_tso`, `objects_disjoint_tso`, `object_placed_tso`,
`lists_ok_tso`, `bad_dead_tso`):

* `T.view`, the state with every store buffer drained, is reachable
  under SC, so every theorem of slab_thm.lean about pcs, locals and
  memory transfers to it; the pcs and locals are `T`'s own.
* No two CPUs of `T` are at pcs of `Hc`; a CPU outside `Hc` and
  outside the stretch after a holder's store has an empty buffer.
* A pending store to an object's first word is the section's, to an
  object in no other hand, or its holder's.

What it does not cover.

* An object's other words: they are its holder's, and a holder that
  hands an object to another thread publishes it by that hand-over's
  own protocol.
* The frame allocator's step, one compare-and-swap here; its program
  under x86-TSO is page_alloc/frame_tso.lean's, and the two are not
  joined (slab.lean).
* One thread per CPU, no preemption inside a section, and the C
  compiler, as in model/DRF.lean.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

namespace MemoryManagement.Slab
open Model

variable {n : Nat}

/-! ## The section, the words and the per-instruction check -/

/-- The section of `progC`: the pcs whose abstract image is between
an acquire's success and a release's exchange, the exchange
included. -/
def Hc (pc : Nat) : Bool :=
  decide ((25 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 34) ∨ (37 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 53) ∨
          (73 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 81))

/-- From a holder's store to its object to the first draining
instruction of `slab_free`'s acquire: concrete 150 to 160. -/
def Scrib (pc : Nat) : Bool := decide (150 ≤ pc ∧ pc ≤ 160)

/-- Where an object is outstanding: abstract 53 to 76. -/
def HeldPc (pc : Nat) : Bool := decide (53 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 76)

/-- The words the module stores plainly. -/
def protW (x : String) : Bool := x == "fl" || x == "taken" || x == "faux" || x == "onext"

/-- The local an instruction assigns. -/
def dst? : Instr → Option String
  | .assign x _ | .load x _ | .fetchAdd x _ _ | .cas x _ _ _ | .xchg x _ _ | .choose x _ => some x
  | _ => none

/-- The per-instruction discipline. An access to a protected word is
inside the section or is the holder's store at abstract 57; inside
the section a first word is touched at abstract 43, 51 (the object in
`o`) and 79 (the object in `p`) only; a plain store is to a protected
word; no `switch`; a section is left only by a draining instruction;
from the holder's store a CPU drains, or goes on inside that stretch
or into the section, but for the dead jump at abstract 60; `o` is not
assigned where an object can be in a hand outside the section, and
that stretch is entered from outside the section only by the two
jumps at abstract 8 and 35. -/
def insCheck (pc : Nat) (ins : Instr) : Bool :=
  (match ins.ref? with
   | some r => !protW r.name ||
       (Hc pc && (r.name != "onext" ||
          ((rmap.φ pc == 43 || rmap.φ pc == 51) && r == onextOf (.var "o")) ||
          (rmap.φ pc == 79 && r == onextOf (.var "p")))) ||
       (pc == 149 && ins == .store (onextOf (.var "o")) (.var "x"))
   | none => true) &&
  (match ins with | .store r _ => protW r.name | _ => true) &&
  (match ins with | .switch .. => false | _ => true) &&
  (!Hc pc || ins.drains || (ins.nextPcs pc).all Hc) &&
  (!Scrib pc || ins.drains || rmap.φ pc == 60 ||
    ((ins.nextPcs pc).all (fun p => Scrib p || Hc p) && dst? ins != some "o")) &&
  (Hc pc || !HeldPc pc || dst? ins != some "o") &&
  (Hc pc || HeldPc pc || (ins.nextPcs pc).all (fun p => !HeldPc p) ||
    ((rmap.φ pc == 8 || rmap.φ pc == 35) && dst? ins == none))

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

/-- An access to a protected word is in the section, where a first
word is the object's in `o` (abstract 43, 51) or in `p` (79), or is
the holder's store. -/
theorem acc_where {pc : Nat} {ins : Instr} {r : Ref} (hins : progC[pc]? = some ins)
    (hrf : ins.ref? = some r) (hp : protW r.name = true) :
    (Hc pc = true ∧ (r.name = "onext" →
        ((rmap.φ pc = 43 ∨ rmap.φ pc = 51) ∧ r = onextOf (.var "o")) ∨
        (rmap.φ pc = 79 ∧ r = onextOf (.var "p")))) ∨
    (pc = 149 ∧ ins = .store (onextOf (.var "o")) (.var "x")) := by
  have := key pc ins hins
  simp only [insCheck, hrf, hp, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at this
  rcases this.1.1.1.1.1.1 with ⟨hH, h⟩ | h
  · refine Or.inl ⟨hH, fun hn => ?_⟩
    rcases h with (h | h) | h
    · exact absurd hn h
    · exact Or.inl h
    · exact Or.inr h
  · exact Or.inr h

theorem store_prot {pc : Nat} {r : Ref} {e : Expr} (hins : progC[pc]? = some (Instr.store r e)) :
    protW r.name = true := by
  have := key pc _ hins
  simp only [insCheck, Bool.and_eq_true] at this
  exact this.1.1.1.1.1.2

theorem no_switch {pc : Nat} {a b : Expr} (hins : progC[pc]? = some (Instr.switch a b)) : False := by
  have := key pc _ hins
  simp [insCheck] at this

theorem exit_ok {pc : Nat} {ins : Instr} (hins : progC[pc]? = some ins) (hH : Hc pc = true)
    (hdr : ins.drains = false) : ∀ pc' ∈ ins.nextPcs pc, Hc pc' = true := by
  have := key pc ins hins
  simp only [insCheck, Bool.and_eq_true, Bool.or_eq_true] at this
  rcases this.1.1.1.2 with (h | h) | h
  · simp [hH] at h
  · simp [hdr] at h
  · exact List.all_eq_true.1 h

/-- From the holder's store, a step that does not drain goes on in
that stretch or into the section and leaves `o` alone. -/
theorem scrib_next {pc : Nat} {ins : Instr} (hins : progC[pc]? = some ins) (hS : Scrib pc = true)
    (hdr : ins.drains = false) (h60 : rmap.φ pc ≠ 60) :
    (∀ pc' ∈ ins.nextPcs pc, Scrib pc' = true ∨ Hc pc' = true) ∧ dst? ins ≠ some "o" := by
  have := key pc ins hins
  simp only [insCheck, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at this
  rcases this.1.1.2 with ((h | h) | h) | h
  · simp [hS] at h
  · simp [hdr] at h
  · exact absurd h h60
  · refine ⟨fun pc' hm => ?_, h.2⟩
    have := List.all_eq_true.1 h.1 pc' hm
    simpa using this

/-- Outside the section, where an object is outstanding, `o` is not
assigned. -/
theorem held_keep {pc : Nat} {ins : Instr} (hins : progC[pc]? = some ins) (hH : Hc pc = false)
    (hP : HeldPc pc = true) : dst? ins ≠ some "o" := by
  have := key pc ins hins
  simp only [insCheck, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at this
  rcases this.1.2 with (h | h) | h
  · simp [hH] at h
  · simp [hP] at h
  · exact h

/-- Outside the section, that stretch is entered only by the jumps at
abstract 8 and 35. -/
theorem held_enter {pc : Nat} {ins : Instr} (hins : progC[pc]? = some ins) (hH : Hc pc = false)
    (hP : HeldPc pc = false) :
    (∀ pc' ∈ ins.nextPcs pc, HeldPc pc' = false) ∨
      ((rmap.φ pc = 8 ∨ rmap.φ pc = 35) ∧ dst? ins = none) := by
  have := key pc ins hins
  simp only [insCheck, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at this
  rcases this.2 with ((h | h) | h) | h
  · simp [hH] at h
  · simp [hP] at h
  · refine Or.inl fun pc' hm => ?_
    have := List.all_eq_true.1 h pc' hm
    simpa using this
  · exact Or.inr h

/-- A step leaves alone every local its instruction does not assign. -/
theorem step_local (s : Sys n) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : progC[(s.cpu k).pc]? = some ins) {y : String} (hd : dst? ins ≠ some y) :
    ((step progC s k v).cpu k).l y = (s.cpu k).l y := by
  unfold step
  rw [hins]
  cases ins <;> simp [execInstr, upd_apply, dst?] at hd ⊢ <;>
    first | exact fun e => absurd e.symm hd | exact (no_switch hins).elim

/-- A non-draining step from the section stays in it. -/
theorem step_Hc (s : Sys n) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : progC[(s.cpu k).pc]? = some ins) (hH : Hc (s.cpu k).pc = true)
    (hdr : ins.drains = false) : Hc ((step progC s k v).cpu k).pc = true := by
  have hs : ∀ a b, ins ≠ Instr.switch a b := fun a b hh => no_switch (hh ▸ hins)
  exact exit_ok hins hH hdr _ (step_pc_mem s k v hins hs)

theorem Scrib_held {pc : Nat} (h : Scrib pc = true) :
    HeldPc pc = true ∧ 55 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 76 := by
  simp only [Scrib, decide_eq_true_eq] at h
  have : pc = 150 ∨ pc = 151 ∨ pc = 152 ∨ pc = 153 ∨ pc = 154 ∨ pc = 155 ∨ pc = 156 ∨ pc = 157 ∨
      pc = 158 ∨ pc = 159 ∨ pc = 160 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem onextOf_eval (c : Cpu) (x : String) : (onextOf (.var x)).eval c = c.l x := rfl
theorem onextOf_name (e : Expr) : (onextOf e).name = "onext" := rfl

/-! ## The footprint -/

/-- CPU `i` holds the object `x`. -/
def HeldBy (s : Sys n) (i : Fin n) (x : Nat) : Prop :=
  HeldPc (s.cpu i).pc = true ∧ (s.cpu i).l "o" = x ∧ x ≠ 0

/-- The words CPU `j`'s buffer may hold in state `s`: inside the
section, every protected word but the first word of an object in
another's hand; from a holder's store to its object until it drains,
that object's first word. -/
def Pend (s : Sys n) (j : Fin n) (w : String) (x : Nat) : Prop :=
  protW w = true ∧
  ((Hc (s.cpu j).pc = true ∧ (w = "onext" → ∀ i, i ≠ j → ¬ HeldBy s i x)) ∨
   (w = "onext" ∧ Scrib (s.cpu j).pc = true ∧ x = (s.cpu j).l "o"))

/-! ## Facts of the concrete program, through the refinement -/

theorem abs_pc (c : Cpu) : (absCpu c).pc = rmap.φ c.pc := rfl
theorem abs_o (c : Cpu) : (absCpu c).l "o" = c.l "o" := by simp [RMap.abs, RMap.locals, rmap]

/-- A CPU in the section owns the lock. -/
theorem holds_of_Hc {c : Cpu} (hc : Hc c.pc = true) : holdsL (absCpu c) := by
  simp only [Hc, decide_eq_true_eq] at hc
  unfold holdsL
  rw [abs_pc]
  omega

/-- No two CPUs of a reachable state are in the section. -/
theorem exclusive {s : Sys n} (hr : Model.Reach progC (init n) s) {i j : Fin n} (hij : i ≠ j)
    (hi : Hc (s.cpu i).pc = true) (hj : Hc (s.cpu j).pc = true) : False :=
  lock_exclusive hr hij ⟨holds_of_Hc hi, holds_of_Hc hj⟩

/-- No object is in two hands. -/
theorem two_holders {s : Sys n} (hr : Model.Reach progC (init n) s) {i j : Fin n} (hij : i ≠ j)
    {x : Nat} (hi : HeldBy s i x) (hj : HeldBy s j x) : False := by
  have hpi := hi.1; have hpj := hj.1
  simp only [HeldPc, decide_eq_true_eq] at hpi hpj
  have oi : Outstanding (absCpu (s.cpu i)) x ((absCpu (s.cpu i)).l "c") :=
    ⟨hpi.1, hpi.2, by rw [abs_o]; exact hi.2.1, hi.2.2, rfl⟩
  have oj : Outstanding (absCpu (s.cpu j)) x ((absCpu (s.cpu j)).l "c") :=
    ⟨hpj.1, hpj.2, by rw [abs_o]; exact hj.2.1, hj.2.2, rfl⟩
  have h1 := SZ_le (object_placed hr oi).2.1
  have h2 := SZ_le (object_placed hr oj).2.1
  have := objects_disjoint hr hij oi oj
  omega

/-- What the SC invariant says of a concrete CPU's `o` and `p` by its
place. -/
theorem cpu_facts {s : Sys n} (hr : Model.Reach progC (init n) s) (k : Fin n) :
    ((rmap.φ (s.cpu k).pc = 8 ∨ rmap.φ (s.cpu k).pc = 35) → (s.cpu k).l "o" = 0) ∧
    ((55 ≤ rmap.φ (s.cpu k).pc ∧ rmap.φ (s.cpu k).pc ≤ 76) → (s.cpu k).l "o" ≠ 0) ∧
    rmap.φ (s.cpu k).pc ≠ 60 := by
  obtain ⟨s', hr', he⟩ := Reach_refines rmap respects_ok sim_ok rfl hr
  have hi := inv_reach hr'
  have hpc := refines_pc rmap he k
  have ho : (s.cpu k).l "o" = (s'.cpu k).l "o" := refines_local rmap he k (by decide)
  rw [hpc, ho]
  exact ⟨fun h => (hi.cpus k).2.2.2.1 (by omega), fun h => (hi.cpus k).onz h, (bad_deadA hr' k).1⟩

/-- A body's access to an object's first word is to an object in no
other hand: what the run of slab_inv.lean carries. -/
theorem body_safe {s : Sys n} (hr : Model.Reach progC (init n) s) (k j : Fin n) (hjk : j ≠ k) :
    ((rmap.φ (s.cpu k).pc = 43 ∨ rmap.φ (s.cpu k).pc = 51) → ¬ HeldBy s j ((s.cpu k).l "o")) ∧
    (rmap.φ (s.cpu k).pc = 79 → ¬ HeldBy s j ((s.cpu k).l "p")) := by
  obtain ⟨s', hr', he⟩ := Reach_refines rmap respects_ok sim_ok rfl hr
  have hi := inv_reach hr'
  have hpk := refines_pc rmap he k
  have hpj := refines_pc rmap he j
  have hok : (s.cpu k).l "o" = (s'.cpu k).l "o" := refines_local rmap he k (by decide)
  have hpp : (s.cpu k).l "p" = (s'.cpu k).l "p" := refines_local rmap he k (by decide)
  have hoj : (s.cpu j).l "o" = (s'.cpu j).l "o" := refines_local rmap he j (by decide)
  -- an object the run's next step touches is not another's
  have hsafe : ∀ x, critBody (s'.cpu k).pc → touched (s'.cpu k) = some x → ¬ HeldBy s j x := by
    intro x hb ht ⟨h1, h2, h3⟩
    obtain ⟨m, -, hw⟩ := hi.run k hb
    cases m with
    | zero => exact relPc_not_body hw.1 hb
    | succ m =>
      obtain ⟨r, -, hs, -⟩ := hw.succ
      refine hs x ht ⟨j, hjk, ?_, h3⟩
      simp only [HeldPc, decide_eq_true_eq] at h1
      have : 53 ≤ (s'.cpu j).pc ∧ (s'.cpu j).pc ≤ 80 := by rw [← hpj]; omega
      simp [views, view, this, ← hoj, h2]
  rw [hpk, hok, hpp]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h | h
    · exact hsafe _ (by unfold critBody; omega) (by simp [touched, h, touch, Ref.eval, Ref.at, Expr.eval])
    · exact hsafe _ (by unfold critBody; omega) (by simp [touched, h, touch, Ref.eval, Ref.at, Expr.eval])
  · exact hsafe _ (by unfold critBody; omega) (by simp [touched, h, touch, Ref.eval, Ref.at, Expr.eval])

/-- A CPU outside the section that holds an object after its step
held it before. -/
theorem held_back {s : Sys n} (hr : Model.Reach progC (init n) s) (k : Fin n) (v : Nat) {x : Nat}
    (hH : Hc (s.cpu k).pc = false) (hh : HeldBy (step progC s k v) k x) : HeldBy s k x := by
  rcases hins : progC[(s.cpu k).pc]? with _ | ins
  · have : step progC s k v = s := by unfold step; rw [hins]
    rw [this] at hh; exact hh
  · have hs : ∀ a b, ins ≠ Instr.switch a b := fun a b e => no_switch (e ▸ hins)
    have hmem := step_pc_mem s k v hins hs
    cases hP : HeldPc (s.cpu k).pc with
    | true =>
      refine ⟨hP, ?_, hh.2.2⟩
      rw [← step_local s k v hins (held_keep hins hH hP)]; exact hh.2.1
    | false =>
      rcases held_enter hins hH hP with h | ⟨h, hd⟩
      · have := h _ hmem; rw [hh.1] at this; cases this
      · have h0 := (cpu_facts hr k).1 h
        have hl := step_local s k v hins (y := "o") (by rw [hd]; simp)
        exact absurd (hh.2.1.symm.trans (hl.trans h0)) hh.2.2

theorem footprint : Footprint (n := n) progC (fun x => protW x = true) Pend where
  plain := fun pc r e h => store_prot h
  pendProt := fun s j w k hp => hp.1
  noSwitch := fun s _ k a b h w x _ => no_switch h
  keepOwn := by
    intro s hr k v ins hins hdr w x hp
    have hs : ∀ a b, ins ≠ Instr.switch a b := fun a b e => no_switch (e ▸ hins)
    obtain ⟨hw, hcase⟩ := hp
    rcases hcase with ⟨hH, hon⟩ | ⟨hwn, hsc, hx⟩
    · refine ⟨hw, Or.inl ⟨step_Hc s k v hins hH hdr, fun hwn i hik hheld => hon hwn i hik ?_⟩⟩
      simpa [HeldBy, step_cpu_ne (prog := progC) s k i v hik] using hheld
    · obtain ⟨hnext, hd⟩ := scrib_next hins hsc hdr (cpu_facts hr k).2.2
      have hk : HeldBy s k x := by
        obtain ⟨h1, h2⟩ := Scrib_held hsc
        exact ⟨h1, hx.symm, by rw [hx]; exact (cpu_facts hr k).2.1 h2⟩
      rcases hnext _ (step_pc_mem s k v hins hs) with h | h
      · exact ⟨hw, Or.inr ⟨hwn, h, by rw [step_local s k v hins hd]; exact hx⟩⟩
      · refine ⟨hw, Or.inl ⟨h, fun _ i hik hheld => two_holders hr hik ?_ hk⟩⟩
        simpa [HeldBy, step_cpu_ne (prog := progC) s k i v hik] using hheld
  keepOther := by
    intro s hr k j v hjk w x hp
    obtain ⟨hw, hcase⟩ := hp
    have hcj := step_cpu_ne (prog := progC) s k j v hjk
    rcases hcase with ⟨hH, hon⟩ | ⟨hwn, hsc, hx⟩
    · refine ⟨hw, Or.inl ⟨by rw [hcj]; exact hH, fun hwn i hij hheld => hon hwn i hij ?_⟩⟩
      by_cases hik : i = k
      · subst hik
        have hHk : Hc (s.cpu i).pc = false := by
          cases h : Hc (s.cpu i).pc with
          | false => rfl
          | true => exact (exclusive hr hij h hH).elim
        exact held_back hr i v hHk hheld
      · simpa [HeldBy, step_cpu_ne (prog := progC) s k i v hik] using hheld
    · exact ⟨hw, Or.inr ⟨hwn, by rw [hcj]; exact hsc, by rw [hcj]; exact hx⟩⟩
  stored := by
    intro s hr k v r e hins
    have hp := store_prot hins
    have hs : ∀ a b, Instr.store r e ≠ Instr.switch a b := fun a b e => by cases e
    rcases acc_where hins rfl hp with ⟨hH, hon⟩ | ⟨h149, heq⟩
    · refine ⟨hp, Or.inl ⟨step_Hc s k v hins hH rfl, fun hwn i hik hheld => ?_⟩⟩
      have hheld' : HeldBy s i (r.eval (s.cpu k)) := by
        simpa [HeldBy, step_cpu_ne (prog := progC) s k i v hik] using hheld
      rcases hon hwn with ⟨hφ, rfl⟩ | ⟨hφ, rfl⟩
      · exact (body_safe hr k i hik).1 hφ (by simpa [onextOf_eval] using hheld')
      · exact (body_safe hr k i hik).2 hφ (by simpa [onextOf_eval] using hheld')
    · injection heq with hr1 he1
      subst hr1
      have hmem := step_pc_mem s k v hins hs
      simp only [Instr.nextPcs, List.mem_singleton] at hmem
      refine ⟨hp, Or.inr ⟨rfl, by rw [hmem, h149]; decide, ?_⟩⟩
      rw [step_local s k v hins (by simp [dst?])]
      simp [onextOf_eval]
  apartPend := by
    intro s hr i j hij w x hi hj
    rcases hi.2 with ⟨hHi, honi⟩ | ⟨hwi, hsi, hxi⟩ <;> rcases hj.2 with ⟨hHj, honj⟩ | ⟨hwj, hsj, hxj⟩
    · exact exclusive hr hij hHi hHj
    · obtain ⟨h1, h2⟩ := Scrib_held hsj
      exact honi hwj j (fun e => hij e.symm)
        ⟨h1, hxj.symm, by rw [hxj]; exact (cpu_facts hr j).2.1 h2⟩
    · obtain ⟨h1, h2⟩ := Scrib_held hsi
      exact honj hwi i hij ⟨h1, hxi.symm, by rw [hxi]; exact (cpu_facts hr i).2.1 h2⟩
    · obtain ⟨h1, h2⟩ := Scrib_held hsi
      obtain ⟨h3, h4⟩ := Scrib_held hsj
      exact two_holders hr hij ⟨h1, hxi.symm, by rw [hxi]; exact (cpu_facts hr i).2.1 h2⟩
        ⟨h3, hxj.symm, by rw [hxj]; exact (cpu_facts hr j).2.1 h4⟩
  apartAcc := by
    intro s hr i j hij ins r hins hrf hp hj
    rcases acc_where hins hrf hp with ⟨hH, hon⟩ | ⟨h149, heq⟩ <;>
      rcases hj.2 with ⟨hHj, honj⟩ | ⟨hwj, hsj, hxj⟩
    · exact exclusive hr hij hH hHj
    · obtain ⟨h1, h2⟩ := Scrib_held hsj
      have hjh : HeldBy s j (r.eval (s.cpu i)) :=
        ⟨h1, hxj.symm, by rw [hxj]; exact (cpu_facts hr j).2.1 h2⟩
      rcases hon hwj with ⟨hφ, rfl⟩ | ⟨hφ, rfl⟩
      · exact (body_safe hr i j (fun e => hij e.symm)).1 hφ
          (by simpa [onextOf_eval] using hjh)
      · exact (body_safe hr i j (fun e => hij e.symm)).2 hφ
          (by simpa [onextOf_eval] using hjh)
    · subst heq
      injection hrf with hr1
      subst hr1
      have hpi : HeldPc (s.cpu i).pc = true := by rw [h149]; decide
      have hφ : 55 ≤ rmap.φ (s.cpu i).pc ∧ rmap.φ (s.cpu i).pc ≤ 76 := by rw [h149]; decide
      exact honj rfl i hij ⟨hpi, by simp [onextOf_eval],
        by simpa [onextOf_eval] using (cpu_facts hr i).2.1 hφ⟩
    · subst heq
      injection hrf with hr1
      subst hr1
      have hpi : HeldPc (s.cpu i).pc = true := by rw [h149]; decide
      have hφ : 55 ≤ rmap.φ (s.cpu i).pc ∧ rmap.φ (s.cpu i).pc ≤ 76 := by rw [h149]; decide
      obtain ⟨h1, h2⟩ := Scrib_held hsj
      have hx : (s.cpu j).l "o" = (s.cpu i).l "o" := by
        simpa [onextOf_eval] using hxj.symm
      exact two_holders hr hij ⟨hpi, rfl, (cpu_facts hr i).2.1 hφ⟩
        ⟨h1, hx, (cpu_facts hr i).2.1 hφ⟩

/-! ## The theorems under TSO -/

section tso
variable {T : SysT n}

/-- Every TSO-reachable state has an SC-reachable view, and every
buffered store is in its CPU's footprint. -/
theorem slab_tso (h : ReachT progC (initT n) T) :
    Model.Reach progC (init n) T.view ∧ BufIn Pend T :=
  drf_tso_foot footprint h

/-- The slab lock's mutual exclusion under TSO. -/
theorem slab_mutex_tso (h : ReachT progC (initT n) T) (i j : Fin n) (hij : i ≠ j) :
    ¬ (Hc (T.cpu i).pc = true ∧ Hc (T.cpu j).pc = true) :=
  fun ⟨h1, h2⟩ => exclusive (slab_tso h).1 hij h1 h2

/-- A CPU outside the section and past the stretch after a holder's
store has nothing pending: after the release a CPU's stores to the
lists are in memory, and a freed object's last contents are in memory
before `slab_free` owns the lock. -/
theorem slab_buffers_tso (h : ReachT progC (initT n) T) (j : Fin n)
    (hj : Hc (T.cpu j).pc = false) (hs : Scrib (T.cpu j).pc = false) : T.buf j = [] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro e he
  have hp := (slab_tso h).2 j e he
  simp only [Pend, SysT.view_cpu] at hp
  rcases hp.2 with ⟨h1, -⟩ | ⟨-, h1, -⟩
  · rw [hj] at h1; cases h1
  · rw [hs] at h1; cases h1

/-- A store pending to a first word is its CPU's to make: inside the
section, to an object in no other hand; outside it, to the object
the CPU holds. -/
theorem slab_pending_tso (h : ReachT progC (initT n) T) (j : Fin n) (e : String × Nat × Nat)
    (he : e ∈ T.buf j) (hw : e.1 = "onext") :
    (Hc (T.cpu j).pc = true ∧ ∀ i, i ≠ j → ¬ HeldBy T.view i e.2.1) ∨
    (Scrib (T.cpu j).pc = true ∧ e.2.1 = (T.cpu j).l "o") := by
  have hp := (slab_tso h).2 j e he
  simp only [Pend, SysT.view_cpu] at hp
  rcases hp.2 with ⟨h1, h2⟩ | ⟨-, h1, h2⟩
  · exact Or.inl ⟨h1, h2 hw⟩
  · exact Or.inr ⟨h1, h2⟩

/-- No two outstanding objects overlap, under TSO. -/
theorem objects_disjoint_tso (h : ReachT progC (initT n) T) {c c' : Fin n} (hcc : c ≠ c')
    {o cl o' cl' : Nat} (ho : Outstanding (absCpu (T.cpu c)) o cl)
    (ho' : Outstanding (absCpu (T.cpu c')) o' cl') : o + SZ cl ≤ o' ∨ o' + SZ cl' ≤ o :=
  objects_disjoint (slab_tso h).1 hcc ho ho'

/-- An outstanding object's place, under TSO, of the drained state. -/
theorem object_placed_tso (h : ReachT progC (initT n) T) {c : Fin n} {o cl : Nat}
    (ho : Outstanding (absCpu (T.cpu c)) o cl) :
    (T.cpu c).l "size" ≤ SZ cl ∧ cl < 8 ∧ IsFrame (frameOf o) ∧
      T.view.g "fown" (frameOf o) = 2 ∧ (o % 4096) % SZ cl = 0 ∧ o % 4096 + SZ cl ≤ 4096 :=
  object_placed (slab_tso h).1 ho

/-- The lists in order, under TSO, of the drained state. -/
theorem lists_ok_tso (h : ReachT progC (initT n) T)
    (hq : ∀ k, ¬ critBody (absCpu (T.cpu k)).pc) :
    Stable T.view.g (fun c => view (absCpu (T.cpu c))) :=
  lists_ok (slab_tso h).1 hq

/-- The count agrees with the lists, under TSO, of the drained
state. -/
theorem count_ok_tso (h : ReachT progC (initT n) T)
    (hq : ∀ k, ¬ critBody (absCpu (T.cpu k)).pc) :
    ∃ Lf, Lists T.view.g (fun c => view (absCpu (T.cpu c))) Lf ∧ ∀ c, c < 8 →
      T.view.g "taken" c * 4096 =
        SZ c * ((Lf c).length + vsum (fun c => view (absCpu (T.cpu c))) (heldOf c)) :=
  count_ok (slab_tso h).1 hq

/-- The bad path is dead under TSO. -/
theorem bad_dead_tso (h : ReachT progC (initT n) T) (k : Fin n) : (T.cpu k).pc ≠ 197 :=
  bad_dead (slab_tso h).1 k

end tso

/-- info: 'MemoryManagement.Slab.slab_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slab_tso

/-- info: 'MemoryManagement.Slab.objects_disjoint_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms objects_disjoint_tso

/-- info: 'MemoryManagement.Slab.lists_ok_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lists_ok_tso

end MemoryManagement.Slab
