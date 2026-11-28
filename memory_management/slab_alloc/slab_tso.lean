-- Copyright 2026 Pebblebed Management Company, LLC.
import memory_management.slab_alloc.slab_thm
import model.CallAt
import model.DRFStep

/-!
# memory_management/slab_alloc/slab_tso.lean

The slab with per-frame state under x86-TSO (PLAN.md, "Memory
model"; model/DRF.lean, model/DRFStep.lean). slab_thm.lean proves
its theorems under the sequentially consistent semantics, of the
states reached by allowed steps (`AllowedC`, `DReachC`: a step does
not enter `slab_free`'s body with a pointer that is not the caller's
own and is in another CPU's hand). The class lists' heads, a free
object's link and a frame's four side-table words and class are
plain stores under the slab's lock. This module applies the
data-race-freedom theorem, in its form for runs under a discipline,
to the concrete program `progC` (the adaptive lock's real bodies
inlined), so that what is proved under SC holds of every state the
program reaches under TSO by allowed steps, up to the store buffers.

The pc set `Hc` is the lock's section as the pc map sees it: the
concrete pcs whose abstract image is 24, 27 to 36, 39 to 68
(`slab_alloc`, through either release), 98 and 101 to 152
(`slab_free`). The protected words are the seven the module stores
plainly: `pl`, `onext`, `faux`, `mhead`, `minuse`, `mprev`, `mnext`.
A frame's owner word is not one: the slab loads it under the lock,
and both the frame allocator's step and the frame's return are
read-modify-writes (slab.lean, `frameFree`), as are the steps of the
test's other users of frames, outside the lock.

One store is outside the section, so the footprint form applies: a
holder writes its object, a plain store to the object's first word
at abstract 72, the word the slab links free objects through. It can
still be in its CPU's buffer when that CPU calls `slab_free`; it is
drained by the lock's compare-and-swap before the section (`Scrib`:
abstract 73 to 76 and 87 to 100, the section's 98 aside). So the
footprint of a CPU is: inside the section, every protected word but
the first word of an object in another's hand; from its store until
it drains, the first word of the object in its own hand (`Pend`).
Two footprints are apart because no two CPUs are in the section
(`exclusive`), no object is in two hands (`two_holders`:
`objects_disjoint`), and a section's own accesses to first words, at
abstract 46, 56, 118 and 124, are to objects in no other hand: what
the run of slab_inv.lean proves of each of its steps (`body_safe`).
The walk at 118 is where the discipline is used: without it a body
entered with a pointer into an object in another hand would read
that object's first word under its holder's pending store.

What is proved, for every state `T` reached under TSO by allowed
steps, of any number of CPUs (`slab_tso`, `slab_mutex_tso`,
`slab_buffers_tso`, `slab_pending_tso`, `objects_disjoint_tso`,
`object_placed_tso`, `lists_ok_tso`, `own_never_bad_tso`,
`wild_never_pushes_tso`, `frame_return_empty_tso`):

* `T.view`, the state with every store buffer drained, is reached
  under SC by allowed steps, so every theorem of slab_thm.lean
  transfers to it; the pcs and locals are `T`'s own.
* No two CPUs of `T` are at pcs of `Hc`; a CPU outside `Hc` and
  outside the stretch after a holder's store has an empty buffer.
* A pending store to an object's first word is the section's, to an
  object in no other hand, or its holder's.

What it does not cover.

* An object's other words: they are its holder's.
* The frame allocator's two steps, one read-modify-write each here;
  its program under x86-TSO is page_alloc/frame_tso.lean's, and the
  two are not joined (slab.lean).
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

/-- The section, by abstract pc. -/
def HcA (a : Nat) : Bool :=
  decide (a = 24 ∨ (27 ≤ a ∧ a ≤ 36) ∨ (39 ≤ a ∧ a ≤ 68) ∨ a = 98 ∨ (101 ≤ a ∧ a ≤ 152))

/-- The section of `progC`: the pcs whose abstract image is between
an acquire's success and a release's exchange, the exchange
included. -/
def Hc (pc : Nat) : Bool := HcA (rmap.φ pc)

/-- From a holder's store to its object to the lock's draining
instruction in `slab_free`. -/
def Scrib (pc : Nat) : Bool :=
  decide ((73 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 76) ∨ (87 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 97) ∨
          rmap.φ pc = 99 ∨ rmap.φ pc = 100)

/-- Where the hand is the local `o`. -/
def clsA (pc : Nat) : Bool := decide (68 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 74)
/-- Where the hand is the local `p`, if `hd` says it is the CPU's
own. -/
def clsB (pc : Nat) : Bool :=
  decide (rmap.φ pc = 75 ∨ rmap.φ pc = 76 ∨ (87 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 104))
/-- Where the invariant has `hd = 0`. -/
def hd0 (pc : Nat) : Bool :=
  decide ((5 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 38) ∨ (68 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 73) ∨
          (77 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 86) ∨ rmap.φ pc = 103 ∨ rmap.φ pc = 104)
/-- Where the invariant has `o = 0`. -/
def o0 (pc : Nat) : Bool := decide (9 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 37)

/-- Two of the slab's own instructions in `progC`, each the abstract
pc sent forward (model/CallAt.lean, `Contract.psi`) and named by no
number: the holder's store of an object's first word outside the
section (abstract 72), and the branch on `p` (abstract 87). -/
def pStore : Nat := Concurrency.Adaptive.Spec.lockContract.psi
  (test Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease) 72
def pBr : Nat := Concurrency.Adaptive.Spec.lockContract.psi
  (test Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease) 87

/-- Where that branch goes when `p` is 0: abstract 154, sent forward. -/
def pBrTo : Nat := Concurrency.Adaptive.Spec.lockContract.psi
  (test Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease) 154

set_option maxRecDepth 100000 in
/-- Each is the pc of that instruction: its image is the abstract pc
it was sent forward from (HACKING.md, recipe 9: every `psi a` has
its `phi (psi a) = a` beside it). -/
theorem phi_pStore : rmap.φ pStore = 72 ∧ rmap.φ pBr = 87 ∧ rmap.φ pBrTo = 154 := by decide +kernel

/-- The words the module stores plainly. -/
def protW (x : String) : Bool := regName x

/-- The local an instruction assigns. -/
def dst? : Instr → Option String
  | .assign x _ | .load x _ | .fetchAdd x _ _ | .cas x _ _ _ | .xchg x _ _ | .choose x _ => some x
  | _ => none

/-- A step outside the section keeps the hand or empties it, by its
instruction: where the hand is `o`, `o` is not assigned, and the step
goes on there, or is the `hd = 1` that makes `p` the hand, or leaves
with `hd = 0`; where the hand is `p`, neither `p` nor `hd` is
assigned; elsewhere a step into either stretch is with `o = 0` or
`hd = 0`. -/
def backCheck (pc : Nat) (ins : Instr) : Bool :=
  if clsA pc then
    dst? ins != some "o" && (ins.nextPcs pc).all (fun p' => clsA p' ||
      (rmap.φ pc == 74 && ins == .assign "hd" (.lit 1) && clsB p') ||
      (hd0 pc && dst? ins != some "hd" && !clsA p'))
  else if clsB pc then
    dst? ins != some "p" && dst? ins != some "hd" && (ins.nextPcs pc).all (fun p' => !clsA p')
  else
    (ins.nextPcs pc).all (fun p' => (!clsA p' || (o0 pc && dst? ins != some "o")) &&
      (!clsB p' || (hd0 pc && dst? ins != some "hd")))

/-- From a holder's store, a step that does not drain goes on in that
stretch or into the section with the hand kept. -/
def fwdCheck (pc : Nat) (ins : Instr) : Bool :=
  (rmap.φ pc == 73 && dst? ins != some "o" && (ins.nextPcs pc).all (fun p' => Scrib p' && clsA p')) ||
  (rmap.φ pc == 74 && ins == .assign "hd" (.lit 1) &&
    (ins.nextPcs pc).all (fun p' => Scrib p' && clsB p')) ||
  (pc == pBr && ins == .br (.ne (.var "p") (.lit 0)) pBrTo && Scrib (pBr + 1) && clsB (pBr + 1)) ||
  (clsB pc && dst? ins != some "p" && dst? ins != some "hd" &&
    (ins.nextPcs pc).all (fun p' => (Scrib p' && clsB p') || Hc p'))

/-- The per-instruction discipline. An access to a protected word is
inside the section or is the holder's store at abstract 72; inside
the section a first word is touched at abstract 46, 56 (the object
in `o`), 118 (in `x`) and 124 (in `p`) only; a plain store is to a
protected word; no `switch`; a section is left only by a draining
instruction; and the two checks of the hand. -/
def insCheck (pc : Nat) (ins : Instr) : Bool :=
  (match ins.ref? with
   | some r => !protW r.name ||
       (Hc pc && (r.name != "onext" ||
          ((rmap.φ pc == 46 || rmap.φ pc == 56) && r == onextOf (.var "o")) ||
          (rmap.φ pc == 118 && r == onextOf (.var "x")) ||
          (rmap.φ pc == 124 && r == onextOf (.var "p")))) ||
       (pc == pStore && ins == .store (onextOf (.var "o")) (.var "x"))
   | none => true) &&
  (match ins with | .store r _ => protW r.name | _ => true) &&
  (match ins with | .switch .. => false | _ => true) &&
  (!Hc pc || ins.drains || (ins.nextPcs pc).all Hc) &&
  (Hc pc || backCheck pc ins) &&
  (!Scrib pc || ins.drains || fwdCheck pc ins)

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
word is the object's in `o` (abstract 46, 56), in `x` (118) or in `p`
(124), or is the holder's store. -/
theorem acc_where {pc : Nat} {ins : Instr} {r : Ref} (hins : progC[pc]? = some ins)
    (hrf : ins.ref? = some r) (hp : protW r.name = true) :
    (Hc pc = true ∧ (r.name = "onext" →
        ((rmap.φ pc = 46 ∨ rmap.φ pc = 56) ∧ r = onextOf (.var "o")) ∨
        (rmap.φ pc = 118 ∧ r = onextOf (.var "x")) ∨
        (rmap.φ pc = 124 ∧ r = onextOf (.var "p")))) ∨
    (pc = pStore ∧ ins = .store (onextOf (.var "o")) (.var "x")) := by
  have := key pc ins hins
  simp only [insCheck, hrf, hp, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at this
  rcases this.1.1.1.1.1 with ⟨hH, h⟩ | h
  · refine Or.inl ⟨hH, fun hn => ?_⟩
    rcases h with ((h | h) | h) | h
    · exact absurd hn h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · exact Or.inr h

theorem store_prot {pc : Nat} {r : Ref} {e : Expr} (hins : progC[pc]? = some (Instr.store r e)) :
    protW r.name = true := by
  have := key pc _ hins
  simp only [insCheck, Bool.and_eq_true] at this
  exact this.1.1.1.1.2

theorem no_switch {pc : Nat} {a b : Expr} (hins : progC[pc]? = some (Instr.switch a b)) : False := by
  have := key pc _ hins
  simp [insCheck] at this

theorem exit_ok {pc : Nat} {ins : Instr} (hins : progC[pc]? = some ins) (hH : Hc pc = true)
    (hdr : ins.drains = false) : ∀ pc' ∈ ins.nextPcs pc, Hc pc' = true := by
  have := key pc ins hins
  simp only [insCheck, Bool.and_eq_true, Bool.or_eq_true] at this
  rcases this.1.1.2 with (h | h) | h
  · simp [hH] at h
  · simp [hdr] at h
  · exact List.all_eq_true.1 h

theorem back_ok {pc : Nat} {ins : Instr} (hins : progC[pc]? = some ins) (hH : Hc pc = false) :
    backCheck pc ins = true := by
  have := key pc ins hins
  simp only [insCheck, Bool.and_eq_true, Bool.or_eq_true] at this
  rcases this.1.2 with h | h
  · simp [hH] at h
  · exact h

theorem fwd_ok {pc : Nat} {ins : Instr} (hins : progC[pc]? = some ins) (hS : Scrib pc = true)
    (hdr : ins.drains = false) : fwdCheck pc ins = true := by
  have := key pc ins hins
  simp only [insCheck, Bool.and_eq_true, Bool.or_eq_true] at this
  rcases this.2 with (h | h) | h
  · simp [hS] at h
  · simp [hdr] at h
  · exact h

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

theorem onextOf_eval (c : Cpu) (x : String) : (onextOf (.var x)).eval c = c.l x := rfl
theorem onextOf_name (e : Expr) : (onextOf e).name = "onext" := rfl

/-! ## The hand, of a concrete CPU -/

theorem abs_pc (c : Cpu) : (absCpu c).pc = rmap.φ c.pc := rfl
theorem abs_o (c : Cpu) : (absCpu c).l "o" = c.l "o" := by simp [RMap.abs, RMap.locals, rmap]
theorem abs_p (c : Cpu) : (absCpu c).l "p" = c.l "p" := by simp [RMap.abs, RMap.locals, rmap]
theorem abs_hd (c : Cpu) : (absCpu c).l "hd" = c.l "hd" := by simp [RMap.abs, RMap.locals, rmap]

/-- The object in a concrete CPU's hand. -/
def hvC (c : Cpu) : Nat := hv (absCpu c)

theorem hvC_eq (c : Cpu) : hvC c =
    if clsA c.pc = true then c.l "o"
    else if clsB c.pc = true ∧ c.l "hd" ≠ 0 then c.l "p" else 0 := by
  unfold hvC hv
  rw [abs_pc, abs_o, abs_p, abs_hd]
  simp only [clsA, clsB, decide_eq_true_eq]

theorem ifp {c : Prop} [Decidable c] {α : Sort _} {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]
theorem ifn {c : Prop} [Decidable c] {α : Sort _} {a b : α} (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

theorem clsB_notA {pc : Nat} (h : clsB pc = true) : clsA pc = false := by
  simp only [clsA, clsB, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
  omega

/-- CPU `i` holds the object `x`. -/
def HeldBy (s : Sys n) (i : Fin n) (x : Nat) : Prop := hvC (s.cpu i) = x ∧ x ≠ 0

/-- The words CPU `j`'s buffer may hold in state `s`: inside the
section, every protected word but the first word of an object in
another's hand; from a holder's store to its object until it drains,
that object's first word. -/
def Pend (s : Sys n) (j : Fin n) (w : String) (x : Nat) : Prop :=
  protW w = true ∧
  ((Hc (s.cpu j).pc = true ∧ (w = "onext" → ∀ i, i ≠ j → ¬ HeldBy s i x)) ∨
   (w = "onext" ∧ Scrib (s.cpu j).pc = true ∧ HeldBy s j x))

/-! ## Facts of the concrete program, through the refinement -/

/-- A CPU in the section owns the lock. -/
theorem holds_of_Hc {c : Cpu} (hc : Hc c.pc = true) : holdsL (absCpu c) := by
  simp only [Hc, HcA, decide_eq_true_eq] at hc
  unfold holdsL
  rw [abs_pc]
  omega

/-- No two CPUs of a state reached by allowed steps are in the
section. -/
theorem exclusive {s : Sys n} (hr : DReachC s) {i j : Fin n} (hij : i ≠ j)
    (hi : Hc (s.cpu i).pc = true) (hj : Hc (s.cpu j).pc = true) : False :=
  lock_exclusive hr hij ⟨holds_of_Hc hi, holds_of_Hc hj⟩

/-- No object is in two hands. -/
theorem two_holders {s : Sys n} (hr : DReachC s) {i j : Fin n} (hij : i ≠ j)
    {x : Nat} (hi : HeldBy s i x) (hj : HeldBy s j x) : False := by
  have oi : HoldsC s i x (viewsC s i).hc := ⟨hi.1, hi.2, rfl⟩
  have oj : HoldsC s j x (viewsC s j).hc := ⟨hj.1, hj.2, rfl⟩
  have h1 := SZ_cases (object_placed hr oi).1
  have h2 := SZ_cases (object_placed hr oj).1
  have := objects_disjoint hr hij oi oj
  omega

/-- What the SC invariant says of a concrete CPU's locals by its
place. -/
theorem cpu_facts {s : Sys n} (hr : DReachC s) (k : Fin n) :
    ((70 ≤ rmap.φ (s.cpu k).pc ∧ rmap.φ (s.cpu k).pc ≤ 74) → (s.cpu k).l "o" ≠ 0) ∧
    (rmap.φ (s.cpu k).pc = 74 → (s.cpu k).l "p" = (s.cpu k).l "o") ∧
    (hd0 (s.cpu k).pc = true → (s.cpu k).l "hd" = 0) ∧
    (o0 (s.cpu k).pc = true → (s.cpu k).l "o" = 0) := by
  obtain ⟨s', hr', he⟩ := DReach_refines hr
  have hi := inv_reach hr'
  have hpc := refines_pc rmap he k
  have ho : (s.cpu k).l "o" = (s'.cpu k).l "o" := refines_local rmap he k (by decide)
  have hp : (s.cpu k).l "p" = (s'.cpu k).l "p" := refines_local rmap he k (by decide)
  have hh : (s.cpu k).l "hd" = (s'.cpu k).l "hd" := refines_local rmap he k (by decide)
  simp only [hd0, o0, decide_eq_true_eq]
  rw [hpc, ho, hp, hh]
  exact ⟨(hi.cpus k).onz, (hi.cpus k).po, (hi.cpus k).hd0, (hi.cpus k).o0⟩

/-- A body's access to an object's first word is to an object in no
other hand: what the run of slab_inv.lean carries. -/
theorem body_safe {s : Sys n} (hr : DReachC s) (k j : Fin n) (hjk : j ≠ k) :
    ((rmap.φ (s.cpu k).pc = 46 ∨ rmap.φ (s.cpu k).pc = 56) → ¬ HeldBy s j ((s.cpu k).l "o")) ∧
    (rmap.φ (s.cpu k).pc = 118 → ¬ HeldBy s j ((s.cpu k).l "x")) ∧
    (rmap.φ (s.cpu k).pc = 124 → ¬ HeldBy s j ((s.cpu k).l "p")) := by
  obtain ⟨s', hr', he⟩ := DReach_refines hr
  have hi := inv_reach hr'
  have hpk := refines_pc rmap he k
  have hok : (s.cpu k).l "o" = (s'.cpu k).l "o" := refines_local rmap he k (by decide)
  have hxk : (s.cpu k).l "x" = (s'.cpu k).l "x" := refines_local rmap he k (by decide)
  have hpp : (s.cpu k).l "p" = (s'.cpu k).l "p" := refines_local rmap he k (by decide)
  have hV := viewsC_eq he
  -- an object the run's next step touches is not another's
  have hsafe : ∀ x, critBody (s'.cpu k).pc → touched (s'.cpu k) = some x → ¬ HeldBy s j x := by
    intro x hb ht ⟨h1, h2⟩
    obtain ⟨m, -, hw⟩ := hi.run k hb
    cases m with
    | zero => exact relPc_not_body hw.1 hb
    | succ m =>
      obtain ⟨r, -, hs, -⟩ := hw.succ
      refine hs.1 x ht ⟨j, hjk, ?_, h2⟩
      rw [← hV]; exact h1
  rw [hpk, hok, hxk, hpp]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases h with h | h
    · exact hsafe _ (by unfold critBody; omega) (by simp [touched, h, touch, Ref.eval, Ref.at, Expr.eval])
    · exact hsafe _ (by unfold critBody; omega) (by simp [touched, h, touch, Ref.eval, Ref.at, Expr.eval])
  · exact hsafe _ (by unfold critBody; omega) (by simp [touched, h, touch, Ref.eval, Ref.at, Expr.eval])
  · exact hsafe _ (by unfold critBody; omega) (by simp [touched, h, touch, Ref.eval, Ref.at, Expr.eval])

/-- A CPU outside the section that holds an object after its step
held it before. -/
theorem held_back {s : Sys n} (hr : DReachC s) (k : Fin n) (v : Nat) {x : Nat}
    (hH : Hc (s.cpu k).pc = false) (hh : HeldBy (step progC s k v) k x) : HeldBy s k x := by
  rcases hins : progC[(s.cpu k).pc]? with _ | ins
  · have : step progC s k v = s := by unfold step; rw [hins]
    rw [this] at hh; exact hh
  · have hs : ∀ a b, ins ≠ Instr.switch a b := fun a b e => no_switch (e ▸ hins)
    have hmem := step_pc_mem s k v hins hs
    have hb := back_ok hins hH
    obtain ⟨-, hpo, hhd0, ho0⟩ := cpu_facts hr k
    obtain ⟨h1, h2⟩ := hh
    refine ⟨?_, h2⟩
    rw [hvC_eq] at h1 ⊢
    unfold backCheck at hb
    by_cases hA : clsA (s.cpu k).pc = true
    · simp only [hA, ite_true, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, Bool.or_eq_true,
        beq_iff_eq, Bool.not_eq_true'] at hb ⊢
      obtain ⟨hdo, hall⟩ := hb
      rcases hall _ hmem with (hA' | ⟨⟨h74, rfl⟩, hB'⟩) | ⟨⟨hz, hdh⟩, hA'⟩
      · rw [ifp hA', step_local s k v hins hdo] at h1; exact h1
      · rw [ifn (by rw [clsB_notA hB']; decide)] at h1
        have hlp := step_local s k v hins (y := "p") (by simp [dst?])
        by_cases hd : ((step progC s k v).cpu k).l "hd" ≠ 0
        · rw [ifp ⟨hB', hd⟩, hlp, hpo h74] at h1; exact h1
        · rw [ifn (fun h => hd h.2)] at h1; exact absurd h1.symm h2
      · rw [ifn (by rw [hA']; decide), step_local s k v hins hdh, hhd0 hz] at h1
        simp at h1; exact absurd h1.symm h2
    · have hA0 : clsA (s.cpu k).pc = false := by simpa using hA
      by_cases hB : clsB (s.cpu k).pc = true
      · simp only [hA0, hB, ite_true, Bool.false_eq_true, ite_false, Bool.and_eq_true, bne_iff_ne,
          List.all_eq_true, Bool.not_eq_true'] at hb
        obtain ⟨⟨hdp, hdh⟩, hall⟩ := hb
        rw [ifn (by rw [hA0]; decide)]
        rw [ifn (by rw [hall _ hmem]; decide), step_local s k v hins hdp,
          step_local s k v hins hdh] at h1
        by_cases hd : (s.cpu k).l "hd" ≠ 0
        · rw [ifp ⟨hB, hd⟩]
          by_cases hB' : clsB ((step progC s k v).cpu k).pc = true
          · rw [ifp ⟨hB', hd⟩] at h1; exact h1
          · rw [ifn (fun h => hB' h.1)] at h1; exact absurd h1.symm h2
        · rw [ifn (fun h => hd h.2)] at h1; exact absurd h1.symm h2
      · have hB0 : clsB (s.cpu k).pc = false := by simpa using hB
        simp only [hA0, hB0, Bool.false_eq_true, ite_false, Bool.and_eq_true, bne_iff_ne,
          List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hb
        obtain ⟨hca, hcb⟩ := hb _ hmem
        exfalso
        by_cases hA' : clsA ((step progC s k v).cpu k).pc = true
        · rcases hca with h | ⟨hz, hdo⟩
          · rw [hA'] at h; cases h
          · rw [ifp hA', step_local s k v hins hdo, ho0 hz] at h1; exact h2 h1.symm
        · rw [ifn hA'] at h1
          by_cases hB' : clsB ((step progC s k v).cpu k).pc = true
          · rcases hcb with h | ⟨hz, hdh⟩
            · rw [hB'] at h; cases h
            · rw [step_local s k v hins hdh, hhd0 hz] at h1
              simp at h1; exact h2 h1.symm
          · rw [ifn (fun h => hB' h.1)] at h1; exact h2 h1.symm

/-- From a holder's store, a step that does not drain goes on in that
stretch with the hand kept, or into the section. -/
theorem scrib_fwd {s : Sys n} (hr : DReachC s) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : progC[(s.cpu k).pc]? = some ins) (hS : Scrib (s.cpu k).pc = true)
    (hdr : ins.drains = false) {x : Nat} (hh : HeldBy s k x) :
    (Scrib ((step progC s k v).cpu k).pc = true ∧ HeldBy (step progC s k v) k x) ∨
      Hc ((step progC s k v).cpu k).pc = true := by
  have hs : ∀ a b, ins ≠ Instr.switch a b := fun a b e => no_switch (e ▸ hins)
  have hmem := step_pc_mem s k v hins hs
  have hf := fwd_ok hins hS hdr
  obtain ⟨-, hpo, -, -⟩ := cpu_facts hr k
  obtain ⟨h1, h2⟩ := hh
  rw [hvC_eq] at h1
  simp only [fwdCheck, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    List.all_eq_true] at hf
  rcases hf with ((⟨⟨h73, hdo⟩, hall⟩ | ⟨⟨h74, rfl⟩, hall⟩) | ⟨⟨⟨hpc, rfl⟩, hS'⟩, hB'⟩) |
    ⟨⟨⟨hB, hdp⟩, hdh⟩, hall⟩
  · obtain ⟨hS', hA'⟩ := hall _ hmem
    have hA : clsA (s.cpu k).pc = true := by simp [clsA, h73]
    rw [ifp hA] at h1
    refine Or.inl ⟨hS', ?_, h2⟩
    rw [hvC_eq, ifp hA', step_local s k v hins hdo]; exact h1
  · obtain ⟨hS', hB'⟩ := hall _ hmem
    have hA : clsA (s.cpu k).pc = true := by simp [clsA, h74]
    rw [ifp hA] at h1
    refine Or.inl ⟨hS', ?_, h2⟩
    have hlp := step_local s k v hins (y := "p") (by simp [dst?])
    have hlh : ((step progC s k v).cpu k).l "hd" = 1 := by
      simp [step, hins, execInstr, upd_apply, Expr.eval]
    rw [hvC_eq, ifn (by rw [clsB_notA hB']; decide), ifp ⟨hB', by rw [hlh]; decide⟩, hlp,
      hpo h74]
    exact h1
  · have hB : clsB (s.cpu k).pc = true := by rw [hpc]; decide
    rw [ifn (by rw [clsB_notA hB]; decide)] at h1
    by_cases hd : (s.cpu k).l "hd" ≠ 0
    · rw [ifp ⟨hB, hd⟩] at h1
      have hp0 : (s.cpu k).l "p" ≠ 0 := by rw [h1]; exact h2
      have hst : (step progC s k v).cpu k = { s.cpu k with pc := pBr + 1 } := by
        unfold step; rw [hins]
        simp [execInstr, upd_apply, Cond.eval, Expr.eval, hp0, hpc]
      refine Or.inl ⟨by rw [hst]; exact hS', ?_, h2⟩
      rw [hvC_eq, hst]
      simp only [clsB_notA hB', hB', Bool.false_eq_true, ite_false, true_and, hd, ne_eq,
        not_false_eq_true, ite_true]
      exact h1
    · rw [ifn (fun h => hd h.2)] at h1; exact absurd h1.symm h2
  · rw [ifn (by rw [clsB_notA hB]; decide)] at h1
    by_cases hd : (s.cpu k).l "hd" ≠ 0
    · rw [ifp ⟨hB, hd⟩] at h1
      rcases hall _ hmem with ⟨hS', hB'⟩ | hH'
      · refine Or.inl ⟨hS', ?_, h2⟩
        rw [hvC_eq, ifn (by rw [clsB_notA hB']; decide), step_local s k v hins hdp,
          step_local s k v hins hdh, ifp ⟨hB', hd⟩]
        exact h1
      · exact Or.inr hH'
    · rw [ifn (fun h => hd h.2)] at h1; exact absurd h1.symm h2

theorem HeldBy_other (s : Sys n) (k i : Fin n) (v : Nat) (hik : i ≠ k) (x : Nat) :
    HeldBy (step progC s k v) i x ↔ HeldBy s i x := by
  simp [HeldBy, step_cpu_ne (prog := progC) s k i v hik]

/-! ## The footprint -/

theorem footprint :
    Step.Footprint (n := n) DReachC AllowedC progC (fun x => protW x = true) Pend where
  plain := fun pc r e h => store_prot h
  pendProt := fun s j w k hp => hp.1
  noSwitch := fun s _ k a b h w x _ => no_switch h
  keepOwn := by
    intro s hr k v ins _ hins hdr w x hp
    obtain ⟨hw, hcase⟩ := hp
    rcases hcase with ⟨hH, hon⟩ | ⟨hwn, hsc, hx⟩
    · exact ⟨hw, Or.inl ⟨step_Hc s k v hins hH hdr, fun hwn i hik hheld =>
        hon hwn i hik ((HeldBy_other s k i v hik x).1 hheld)⟩⟩
    · rcases scrib_fwd hr k v hins hsc hdr hx with ⟨h1, h2⟩ | h
      · exact ⟨hw, Or.inr ⟨hwn, h1, h2⟩⟩
      · exact ⟨hw, Or.inl ⟨h, fun _ i hik hheld =>
          two_holders hr hik ((HeldBy_other s k i v hik x).1 hheld) hx⟩⟩
  keepOther := by
    intro s hr k j v _ hjk w x hp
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
      · exact (HeldBy_other s k i v hik x).1 hheld
    · exact ⟨hw, Or.inr ⟨hwn, by rw [hcj]; exact hsc, (HeldBy_other s k j v hjk x).2 hx⟩⟩
  stored := by
    intro s hr k v r e _ hins
    have hp := store_prot hins
    have hs : ∀ a b, Instr.store r e ≠ Instr.switch a b := fun a b e => by cases e
    rcases acc_where hins rfl hp with ⟨hH, hon⟩ | ⟨h164, heq⟩
    · refine ⟨hp, Or.inl ⟨step_Hc s k v hins hH rfl, fun hwn i hik hheld => ?_⟩⟩
      have hheld' : HeldBy s i (r.eval (s.cpu k)) := (HeldBy_other s k i v hik _).1 hheld
      rcases hon hwn with ⟨hφ, rfl⟩ | ⟨hφ, rfl⟩ | ⟨hφ, rfl⟩
      · exact (body_safe hr k i hik).1 hφ (by simpa [onextOf_eval] using hheld')
      · exact (body_safe hr k i hik).2.1 hφ (by simpa [onextOf_eval] using hheld')
      · exact (body_safe hr k i hik).2.2 hφ (by simpa [onextOf_eval] using hheld')
    · injection heq with hr1 he1
      subst hr1
      have hmem := step_pc_mem s k v hins hs
      simp only [Instr.nextPcs, List.mem_singleton] at hmem
      have hφ : 70 ≤ rmap.φ (s.cpu k).pc ∧ rmap.φ (s.cpu k).pc ≤ 74 := by rw [h164]; decide +kernel
      refine ⟨hp, Or.inr ⟨rfl, by rw [hmem, h164]; decide +kernel, ?_, ?_⟩⟩
      · rw [hvC_eq, ifp (by rw [hmem, h164]; decide +kernel), step_local s k v hins (by simp [dst?])]
        simp [onextOf_eval]
      · simpa [onextOf_eval] using (cpu_facts hr k).1 hφ
  apartPend := by
    intro s hr i j hij w x hi hj
    rcases hi.2 with ⟨hHi, honi⟩ | ⟨hwi, hsi, hxi⟩ <;> rcases hj.2 with ⟨hHj, honj⟩ | ⟨hwj, hsj, hxj⟩
    · exact exclusive hr hij hHi hHj
    · exact honi hwj j (fun e => hij e.symm) hxj
    · exact honj hwi i hij hxi
    · exact two_holders hr hij hxi hxj
  apartAcc := by
    intro s hr i j hij ins r hins hrf hp hj
    have hheldi : ins = .store (onextOf (.var "o")) (.var "x") → (s.cpu i).pc = pStore →
        HeldBy s i ((s.cpu i).l "o") := fun _ h164 => by
      have hφ : 70 ≤ rmap.φ (s.cpu i).pc ∧ rmap.φ (s.cpu i).pc ≤ 74 := by rw [h164]; decide +kernel
      exact ⟨by rw [hvC_eq, ifp (by rw [h164]; decide +kernel)], (cpu_facts hr i).1 hφ⟩
    rcases acc_where hins hrf hp with ⟨hH, hon⟩ | ⟨h164, heq⟩ <;>
      rcases hj.2 with ⟨hHj, honj⟩ | ⟨hwj, hsj, hxj⟩
    · exact exclusive hr hij hH hHj
    · rcases hon hwj with ⟨hφ, rfl⟩ | ⟨hφ, rfl⟩ | ⟨hφ, rfl⟩
      · exact (body_safe hr i j (fun e => hij e.symm)).1 hφ (by simpa [onextOf_eval] using hxj)
      · exact (body_safe hr i j (fun e => hij e.symm)).2.1 hφ (by simpa [onextOf_eval] using hxj)
      · exact (body_safe hr i j (fun e => hij e.symm)).2.2 hφ (by simpa [onextOf_eval] using hxj)
    · subst heq
      injection hrf with hr1
      subst hr1
      exact honj rfl i hij (by simpa [onextOf_eval] using hheldi rfl h164)
    · subst heq
      injection hrf with hr1
      subst hr1
      exact two_holders hr hij (hheldi rfl h164) (by simpa [onextOf_eval] using hxj)

/-! ## The theorems under TSO -/

section tso
variable {T : SysT n}

/-- Reached under TSO by allowed steps: an instruction step is taken
only where the discipline allows it in the drained state, whose CPUs
are the TSO state's own. -/
abbrev ReachD (T : SysT n) : Prop := Step.ReachTA (n := n) AllowedC progC (initT n) T

/-- Every state reached under TSO by allowed steps has a view reached
under SC by allowed steps, and every buffered store is in its CPU's
footprint. -/
theorem slab_tso (h : ReachD T) : DReachC T.view ∧ BufIn Pend T :=
  Step.drf_tso_foot footprint DReachC.refl (fun _ k v hr ha => DReachC.next k v hr ha) h

/-- The slab lock's mutual exclusion under TSO. -/
theorem slab_mutex_tso (h : ReachD T) (i j : Fin n) (hij : i ≠ j) :
    ¬ (Hc (T.cpu i).pc = true ∧ Hc (T.cpu j).pc = true) :=
  fun ⟨h1, h2⟩ => exclusive (slab_tso h).1 hij h1 h2

/-- A CPU outside the section and past the stretch after a holder's
store has nothing pending: after the release a CPU's stores to the
lists are in memory, and a freed object's last contents are in memory
before `slab_free` owns the lock. -/
theorem slab_buffers_tso (h : ReachD T) (j : Fin n)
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
in the CPU's own hand. -/
theorem slab_pending_tso (h : ReachD T) (j : Fin n) (e : String × Nat × Nat)
    (he : e ∈ T.buf j) (hw : e.1 = "onext") :
    (Hc (T.cpu j).pc = true ∧ ∀ i, i ≠ j → ¬ HeldBy T.view i e.2.1) ∨
    (Scrib (T.cpu j).pc = true ∧ HeldBy T.view j e.2.1) := by
  have hp := (slab_tso h).2 j e he
  simp only [Pend, SysT.view_cpu] at hp
  rcases hp.2 with ⟨h1, h2⟩ | ⟨-, h1, h2⟩
  · exact Or.inl ⟨h1, h2 hw⟩
  · exact Or.inr ⟨h1, h2⟩

/-- No two objects in hands overlap, under TSO. -/
theorem objects_disjoint_tso (h : ReachD T) {c c' : Fin n} (hcc : c ≠ c')
    {o cl o' cl' : Nat} (ho : HoldsC T.view c o cl) (ho' : HoldsC T.view c' o' cl') :
    o + SZ cl ≤ o' ∨ o' + SZ cl' ≤ o :=
  objects_disjoint (slab_tso h).1 hcc ho ho'

/-- An object in a hand is placed as under SC, under TSO. -/
theorem object_placed_tso (h : ReachD T) {c : Fin n} {o cl : Nat} (ho : HoldsC T.view c o cl) :
    cl < 8 ∧ IsFrame (frameOf o) ∧ frameOf o ≤ o ∧ o + SZ cl ≤ frameOf o + 4096 ∧
      (o - frameOf o) % SZ cl = 0 :=
  object_placed (slab_tso h).1 ho

/-- The lists in order, under TSO, of the drained state. -/
theorem lists_ok_tso (h : ReachD T) (hq : ∀ k, ¬ critBody (absCpu (T.cpu k)).pc) :
    Stable T.view.g (viewsC T.view) :=
  lists_ok (slab_tso h).1 hq

/-- A bad path is taken only with a pointer that is not the caller's
own, under TSO. -/
theorem own_never_bad_tso (h : ReachD T) (k : Fin n)
    (hp : (absCpu (T.cpu k)).pc = 103 ∨ (absCpu (T.cpu k)).pc = 114 ∨
      (absCpu (T.cpu k)).pc = 121) : (T.cpu k).l "hd" = 0 :=
  own_never_bad (slab_tso h).1 k hp

/-- The push is begun only with the caller's own object, under TSO. -/
theorem wild_never_pushes_tso (h : ReachD T) (k : Fin n)
    (hp : (absCpu (T.cpu k)).pc = 124) : (T.cpu k).l "hd" ≠ 0 :=
  wild_never_pushes (slab_tso h).1 k hp

/-- At the step that gives a frame back no hand holds an object of
it, under TSO. -/
theorem frame_return_empty_tso (h : ReachD T) (k : Fin n)
    (hp : (absCpu (T.cpu k)).pc = 149) (j : Fin n) (hj : (viewsC T.view j).hold ≠ 0) :
    frameOf (viewsC T.view j).hold ≠ (T.cpu k).l "f" :=
  frame_return_empty (slab_tso h).1 k hp j hj

end tso

/-- info: 'MemoryManagement.Slab.slab_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slab_tso

/-- info: 'MemoryManagement.Slab.objects_disjoint_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms objects_disjoint_tso

/-- info: 'MemoryManagement.Slab.lists_ok_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lists_ok_tso

/-- info: 'MemoryManagement.Slab.frame_return_empty_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frame_return_empty_tso

end MemoryManagement.Slab
