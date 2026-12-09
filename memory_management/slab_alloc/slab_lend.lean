-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.adaptive_gate2
import memory_management.slab_alloc.slab_thm

/-!
# memory_management/slab_alloc/slab_lend.lean

The slab's theorems of the program with the HAND-OFF acquire and
release inlined (`progLend`; PEB-1099, S4b; at the hand-off bodies since PEB-1144): slab_thm.lean's eight
of the previous bodies' program (`progC`), stated of the hand-off
one in the same statements, with the hand-off contract's map (`lmap`)
for the previous one and by the same route: the discipline read
through the map (`AllowedL`, `DReachL`, `DReach_refines_lend`), and
`section_bounded_lend` by a run matched step for step
(`run_refines_lend`), the stutters dropped. As there, the bound
SLAB_MAX counts the steps whose image under the map moves, the
slab's own instructions; the hand-off lock's own steps are not
bounded here. One pass over the abstract program (`respects_lend`);
no instruction of the program with the hand-off bodies is examined
and no pc of it is named by its number.

This module reaches both pairs of bodies, and is named for it in
tools/sealcheck.allow (kind carry). The hand-off ones it reaches
through concurrency/adaptive_gate2.lean. The previous ones it
reaches only because the slab's theorems over the lock's
SPECIFICATION (`objects_disjointA` and the nine beside it) are in
slab_thm.lean, which also has their carry to the previous bodies.
Of that carry three lemmas are used, `holdsL_proj`, `view_proj` and
through them the kept names of its map (`proj_lend`): what the
slab's roles read. Its pc map, its program and `acquire` and
`release` are not named here, and no theorem here is new of them.

`test_inline_lend`: `progLend` is the test written with the hand-off
bodies as they enter the contract (`gate2Acquire`, `gate2Release`:
concurrency/gatelock2.lean's with their names made the lock's own
(concurrency/adaptive_gate2.lean): the hand-off lock, which
concurrency/gatelock2.c, the kernel's lock since the switch of
PEB-1144, is printed from; the renaming is read, not tied step for
step to that program as lendlock2's was).
Sequential consistency only: the
x86-TSO form (slab_tso.lean) is of the previous bodies (PEB-1125,
part 2).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

namespace MemoryManagement.Slab
open Model Concurrency.Adaptive.Spec

variable {n : Nat}

/-- The program with the hand-off lock's bodies inlined. -/
def progLend : List Instr := compile (gate2Contract.inline (test absAcquire absRelease)) 0

set_option maxRecDepth 100000 in
/-- The program with the hand-off bodies is the abstract one with
each call of the lock made the call of its hand-off body. -/
theorem test_inline_lend : gate2Contract.inline (test absAcquire absRelease) = test gate2Acquire gate2Release := by
  decide +kernel

/-- The hand-off contract's map for this program: every word and local
but the lock's own kept, the pc map constructed from the statement. -/
abbrev lmap : RMap := gate2Contract.rmap (test absAcquire absRelease)

set_option maxRecDepth 100000 in
/-- The test's instructions read nothing that is the lock's own, the
hand-off bodies' names among them: the one pass the hand-off contract
asks (concurrency/adaptive_gate2.lean, `gate2_client`). -/
theorem respects_lend : respects gate2Keep progA = true := by decide +kernel

/-- The same pass, said of the contract's map. -/
theorem respects_lmap : respects lmap progA = true :=
  (respects_gate2Keep (test absAcquire absRelease) _).trans respects_lend

/-- The program with the hand-off bodies refines the one over the
specification, by the contract. -/
theorem sim_lend : simOK lmap progLend progA = true :=
  gate2_client (test absAcquire absRelease) respects_lend

theorem phi_zero_lend : lmap.φ 0 = 0 := gate2Contract.phi_zero gate2Contract_ok _

/-- A CPU's roles in the program with the hand-off bodies, read
through the pc map. -/
abbrev absCpuL (c : Cpu) : Cpu := lmap.abs c

/-- The views of the CPUs of the program with the hand-off lock. -/
def viewsL (s : Sys n) : Fin n → View := fun c => view (absCpuL (s.cpu c))

/-- No local the slab's previous map keeps is the lock's own, the
hand-off bodies' among them. -/
theorem lendLocals_out : ∀ x ∈ gate2Locals, rmap.keepL x = false := by decide

/-- The locals slab_thm.lean's map keeps, the hand-off contract's map
keeps. -/
theorem keepL_sub_lend {x : String} (h : rmap.keepL x = true) : lmap.keepL x = true := by
  cases hx : lmap.keepL x
  · have hc : gate2Locals.contains x = true := by
      have : (!gate2Locals.contains x) = false := hx
      simpa using this
    have := lendLocals_out x (by simpa using hc)
    rw [h] at this; cases this
  · rfl

/-- So slab_thm.lean's projection of a CPU is its projection of the
hand-off map's. Used for the kept names only: `rmap`'s pc map, which
is of the previous bodies, is not read. -/
theorem proj_lend (c : Cpu) : rmap.proj (lmap.proj c) = rmap.proj c := by
  refine Cpu.ext' rfl rfl (funext fun x => ?_)
  by_cases h : rmap.keepL x = true
  · simp [RMap.proj, RMap.locals, h, keepL_sub_lend h]
  · simp [RMap.proj, RMap.locals, h]

theorem holdsL_proj_lend (c : Cpu) : holdsL (lmap.proj c) ↔ holdsL c := by
  rw [← holdsL_proj (lmap.proj c), proj_lend, holdsL_proj]
theorem view_proj_lend (c : Cpu) : view (lmap.proj c) = view c := by
  rw [← view_proj (lmap.proj c), proj_lend, view_proj]

theorem views_projS_lend (s : Sys n) : views (lmap.projS s) = views s := by
  funext c; exact view_proj_lend (s.cpu c)

/-- The discipline reads kept state only. -/
theorem allowed_proj_lend (s : Sys n) (k : Fin n) : Allowed (lmap.projS s) k ↔ Allowed s k := by
  unfold Allowed
  rw [views_projS_lend]
  simp [RMap.projS, RMap.proj, RMap.locals, show lmap.keepL "ow" = true by decide,
    show lmap.keepL "hd" = true by decide, show lmap.keepL "p" = true by decide]

/-- The discipline, of the program with the hand-off lock: read through
the map. -/
def AllowedL (s : Sys n) (k : Fin n) : Prop := Allowed (lmap.absS s) k

/-- Reachable by allowed steps of the program with the hand-off lock. -/
inductive DReachL : Sys n → Prop
  | refl : DReachL (init n)
  | next {s : Sys n} (k : Fin n) (v : Nat) : DReachL s → AllowedL s k → DReachL (step progLend s k v)

/-- Every state the program with the hand-off lock reaches by allowed
steps projects to one the abstract program reaches by allowed steps. -/
theorem DReach_refines_lend {s : Sys n} (h : DReachL s) :
    ∃ s', DReach s' ∧ lmap.absS s = lmap.projS s' := by
  induction h with
  | refl =>
    refine ⟨init n, DReach.refl, Sys.ext' rfl ?_ ?_⟩
    · funext i; simp [RMap.absS, RMap.projS, RMap.abs, RMap.proj, init, phi_zero_lend]
    · funext t; simp [RMap.absS, RMap.projS, RMap.absT, RMap.projT, init, phi_zero_lend]
  | next k v _ ha ih =>
    obtain ⟨s', hd', he⟩ := ih
    rcases sim_step lmap sim_lend _ k v with hs | hm
    · exact ⟨s', hd', hs.trans he⟩
    · refine ⟨step progA s' k v, DReach.next k v hd' ?_, by
        rw [hm, he]; exact (projS_step lmap respects_lmap s' k v).symm⟩
      have : Allowed (lmap.projS s') k := by rw [← he]; exact ha
      exact (allowed_proj_lend s' k).1 this

/-- Running CPU `k` of the program with the hand-off lock alone for the
choices `vs`. -/
def runKL (k : Fin n) : Sys n → List Nat → Sys n
  | s, [] => s
  | s, v :: vs => runKL k (step progLend s k v) vs

/-- `k` owns the lock, read through the map, at every state the run of
`progLend` passes through, the start included and the end
excluded, and each of its steps is allowed. -/
def allInL (k : Fin n) : Sys n → List Nat → Prop
  | _, [] => True
  | s, v :: vs => holdsL (absCpuL (s.cpu k)) ∧ AllowedL s k ∧ allInL k (step progLend s k v) vs

/-- The steps of the run whose image under the pc map moves: those
that are a step of the abstract program. The others are stutters, the
hand-off lock's own instructions inside the specification's one. -/
def movesL (k : Fin n) : Sys n → List Nat → Nat
  | _, [] => 0
  | s, v :: vs => (if lmap.φ ((step progLend s k v).cpu k).pc = lmap.φ (s.cpu k).pc then 0 else 1) +
      movesL k (step progLend s k v) vs

/-- A run of `progLend`, beside a state of the abstract one
it projects to, is matched by a run of the abstract program at least
as long as its moving steps, through which the abstract CPU owns the
lock by allowed steps, to a state the run's end projects to. -/
theorem run_refines_lend {k : Fin n} : ∀ (vs : List Nat) (s s' : Sys n), DReach s' →
    lmap.absS s = lmap.projS s' → allInL k s vs →
    ∃ ws, allIn k s' ws ∧ lmap.absS (runKL k s vs) = lmap.projS (runK k s' ws) ∧
      movesL k s vs ≤ ws.length
  | [], s, s', _, he, _ => ⟨[], trivial, he, Nat.zero_le _⟩
  | v :: vs, s, s', hd, he, hin => by
    by_cases hs : lmap.absS (step progLend s k v) = lmap.absS s
    · obtain ⟨ws, hw, he', hm⟩ := run_refines_lend vs (step progLend s k v) s' hd (hs.trans he) hin.2.2
      refine ⟨ws, hw, by simpa [runKL] using he', ?_⟩
      have hpc : lmap.φ ((step progLend s k v).cpu k).pc = lmap.φ (s.cpu k).pc :=
        congrArg (fun t => (t.cpu k).pc) hs
      simp only [movesL, hpc, ite_true, Nat.zero_add]; exact hm
    · have hm : lmap.absS (step progLend s k v) = lmap.projS (step progA s' k v) := by
        rcases sim_step lmap sim_lend s k v with h1 | h1
        · exact absurd h1 hs
        · rw [h1, he]; exact (projS_step lmap respects_lmap s' k v).symm
      have hA : Allowed s' k := (allowed_proj_lend s' k).1 (by rw [← he]; exact hin.2.1)
      have hL : holdsL (s'.cpu k) := by
        have hc : lmap.abs (s.cpu k) = lmap.proj (s'.cpu k) := congrArg (fun t => t.cpu k) he
        exact (holdsL_proj_lend _).1 (hc ▸ hin.1)
      obtain ⟨ws, hw, he', hmv⟩ :=
        run_refines_lend vs (step progLend s k v) (step progA s' k v) (DReach.next k v hd hA) hm hin.2.2
      refine ⟨v :: ws, ⟨hL, hA, hw⟩, by simpa [runKL, runK] using he', ?_⟩
      simp only [movesL, List.length_cons]; split <;> omega

/-- The section's bound, of the program with the hand-off lock: a run of
one CPU by allowed steps, through which it owns the lock, has at most
`SLAB_MAX` steps whose image under the pc map moves. The steps that do
not move are the hand-off lock's own, run inside one of the
specification's instructions (concurrency/adaptive_gate2.lean,
`gate2AcquireMap`); this theorem does not count them. -/
theorem section_bounded_lend {s : Sys n} (h : DReachL s) (k : Fin n) (vs : List Nat)
    (hin : allInL k s vs) (hend : holdsL (absCpuL ((runKL k s vs).cpu k))) :
    movesL k s vs ≤ SLAB_MAX := by
  obtain ⟨s', hd, he⟩ := DReach_refines_lend h
  obtain ⟨ws, hw, he', hm⟩ := run_refines_lend vs s s' hd he hin
  have hc : lmap.abs ((runKL k s vs).cpu k) = lmap.proj ((runK k s' ws).cpu k) :=
    congrArg (fun t => t.cpu k) he'
  have := section_boundedA hd k ws hw ((holdsL_proj_lend _).1 (hc ▸ hend))
  omega

theorem viewsL_eq {s s' : Sys n} (he : lmap.absS s = lmap.projS s') : viewsL s = views s' := by
  funext c
  have hcpu : lmap.abs (s.cpu c) = lmap.proj (s'.cpu c) := congrArg (fun t => t.cpu c) he
  show view (lmap.abs (s.cpu c)) = view (s'.cpu c)
  rw [hcpu, view_proj_lend]

/-- CPU `c` of the program with the hand-off lock holds the object `o`
of class `cl`. -/
def HoldsL (s : Sys n) (c : Fin n) (o cl : Nat) : Prop :=
  (viewsL s c).hold = o ∧ o ≠ 0 ∧ (viewsL s c).hc = cl

/-- No object is handed out twice: two objects in hands do not
overlap. -/
theorem objects_disjoint_lend {s : Sys n} (h : DReachL s) {c c' : Fin n} (hcc : c ≠ c')
    {o cl o' cl' : Nat} (ho : HoldsL s c o cl) (ho' : HoldsL s c' o' cl') :
    o + SZ cl ≤ o' ∨ o' + SZ cl' ≤ o := by
  obtain ⟨s', hr, he⟩ := DReach_refines_lend h
  have hV := viewsL_eq he
  unfold HoldsL at ho ho'
  rw [hV] at ho ho'
  exact objects_disjointA hr hcc ho ho'

/-- An object in a hand is of one of the eight classes, at a multiple
of its class's size from the start of a frame (so aligned to it) and
whole inside the frame. -/
theorem object_placed_lend {s : Sys n} (h : DReachL s) {c : Fin n} {o cl : Nat} (ho : HoldsL s c o cl) :
    cl < 8 ∧ IsFrame (frameOf o) ∧ frameOf o ≤ o ∧ o + SZ cl ≤ frameOf o + 4096 ∧
      (o - frameOf o) % SZ cl = 0 := by
  obtain ⟨s', hr, he⟩ := DReach_refines_lend h
  unfold HoldsL at ho
  rw [viewsL_eq he] at ho
  exact object_placedA hr ho

/-- With no CPU inside a body, the lists are in order (`Stable`). -/
theorem lists_ok_lend {s : Sys n} (h : DReachL s) (hq : ∀ k, ¬ critBody (absCpuL (s.cpu k)).pc) :
    Stable s.g (viewsL s) := by
  obtain ⟨s', hr, he⟩ := DReach_refines_lend h
  have hcpu : ∀ c, lmap.abs (s.cpu c) = lmap.proj (s'.cpu c) := fun c =>
    congrArg (fun t => t.cpu c) he
  have hS := lists_okA hr (fun k => by
    have := hq k; rw [show absCpuL (s.cpu k) = lmap.proj (s'.cpu k) from hcpu k] at this
    simpa [RMap.proj] using this)
  rw [viewsL_eq he]
  obtain ⟨L, P, hL⟩ := hS
  exact ⟨L, P, hL.congr
    (fun f => by rw [refines_word lmap he (w := "fown") (by decide) f])
    (fun f _ => ⟨(refines_word lmap he (w := "faux") (by decide) f),
      (refines_word lmap he (w := "mhead") (by decide) f),
      (refines_word lmap he (w := "minuse") (by decide) f),
      (refines_word lmap he (w := "mnext") (by decide) f),
      (refines_word lmap he (w := "mprev") (by decide) f)⟩)
    (fun c => refines_word lmap he (w := "pl") (by decide) c)
    (fun f o _ _ => refines_word lmap he (w := "onext") (by decide) o)⟩

/-- No two CPUs own the slab's lock at once. -/
theorem lock_exclusive_lend {s : Sys n} (h : DReachL s) {i j : Fin n} (hij : i ≠ j) :
    ¬ (holdsL (absCpuL (s.cpu i)) ∧ holdsL (absCpuL (s.cpu j))) := by
  obtain ⟨s', hr, he⟩ := DReach_refines_lend h
  have hcpu : ∀ c, lmap.abs (s.cpu c) = lmap.proj (s'.cpu c) := fun c =>
    congrArg (fun t => t.cpu c) he
  intro hh
  refine lock_exclusiveA hr hij ⟨(holdsL_proj_lend _).1 ?_, (holdsL_proj_lend _).1 ?_⟩
  · rw [← hcpu]; exact hh.1
  · rw [← hcpu]; exact hh.2

/-- A bad path (the three calls of `slab_bad_free`) is taken only
with a pointer that is not the caller's own. -/
theorem own_never_bad_lend {s : Sys n} (h : DReachL s) (k : Fin n)
    (hp : (absCpuL (s.cpu k)).pc = 103 ∨ (absCpuL (s.cpu k)).pc = 114 ∨
      (absCpuL (s.cpu k)).pc = 121) : (s.cpu k).l "hd" = 0 := by
  obtain ⟨s', hr, he⟩ := DReach_refines_lend h
  have hpc := refines_pc lmap he k
  have := own_never_badA hr k (by rw [← hpc]; exact hp)
  rw [refines_local lmap he k (x := "hd") (by decide)]
  exact this

/-- The push is begun only with the caller's own object. -/
theorem wild_never_pushes_lend {s : Sys n} (h : DReachL s) (k : Fin n)
    (hp : (absCpuL (s.cpu k)).pc = 124) : (s.cpu k).l "hd" ≠ 0 := by
  obtain ⟨s', hr, he⟩ := DReach_refines_lend h
  have hpc := refines_pc lmap he k
  have := wild_never_pushesA hr k (by rw [← hpc]; exact hp)
  rw [refines_local lmap he k (x := "hd") (by decide)]
  exact this

/-- At the step that gives a frame back to the frame allocator no
hand holds an object of it. -/
theorem frame_return_empty_lend {s : Sys n} (h : DReachL s) (k : Fin n)
    (hp : (absCpuL (s.cpu k)).pc = 149) (j : Fin n) (hj : (viewsL s j).hold ≠ 0) :
    frameOf (viewsL s j).hold ≠ (s.cpu k).l "f" := by
  obtain ⟨s', hr, he⟩ := DReach_refines_lend h
  have hpc := refines_pc lmap he k
  rw [viewsL_eq he] at hj ⊢
  rw [refines_local lmap he k (x := "f") (by decide)]
  exact frame_return_emptyA hr k (by rw [← hpc]; exact hp) j hj

/-- The program with the hand-off lock has the three bad paths, the
push and the return of a frame that `own_never_bad_lend`,
`wild_never_pushes_lend` and `frame_return_empty_lend` speak of: each
of the abstract pcs 103, 114, 121, 124 and 149 is the image of a pc of
`progLend`. (Which pc is not said: it moves with the lock's bodies.)
-/
theorem bad_pcs_lend : ∀ a ∈ [103, 114, 121, 124, 149], a ∈ gate2Contract.phiTab (test absAcquire absRelease) := by
  decide

/-! No `sorry` beneath the theorems. -/

/-- info: 'MemoryManagement.Slab.section_bounded_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms section_bounded_lend
/-- info: 'MemoryManagement.Slab.objects_disjoint_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms objects_disjoint_lend
/-- info: 'MemoryManagement.Slab.object_placed_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms object_placed_lend
/-- info: 'MemoryManagement.Slab.lists_ok_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lists_ok_lend
/-- info: 'MemoryManagement.Slab.lock_exclusive_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lock_exclusive_lend
/-- info: 'MemoryManagement.Slab.own_never_bad_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms own_never_bad_lend
/-- info: 'MemoryManagement.Slab.wild_never_pushes_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wild_never_pushes_lend
/-- info: 'MemoryManagement.Slab.frame_return_empty_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frame_return_empty_lend

end MemoryManagement.Slab
