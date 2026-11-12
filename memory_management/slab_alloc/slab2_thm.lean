-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import memory_management.slab_alloc.slab2_step

/-!
# memory_management/slab_alloc/slab2_thm.lean

The redesigned slab's theorems, read off `Inv` (slab2_step.lean) at
every state reached by allowed steps (`DReach`: no CPU enters
slab_free's body with a pointer in another CPU's hand that is not
its own), for any number of CPUs, of the program with the lock's
specification.

* `objects_disjointA`: two objects in hands do not overlap.
* `object_placedA`, `object_fitsA`: an object in a hand is of a class
  the slab has, at a multiple of its class's size in a frame, whole
  inside it, and at least the size asked.
* `lists_okA`: with no CPU inside a body the lists are in order
  (`Stable`): each frame's free objects a chain of its slots, its
  count the rest, every slot free or in a hand, each class's frames
  with a free object doubly linked.
* `lock_exclusiveA`.
* `own_never_badA`: a bad path is taken only with a pointer that is
  not the caller's own. A caller that frees what it was handed, once,
  never reaches one.
* `wild_never_pushesA`: the push is begun only with the caller's own
  object. A second free, a pointer into the middle of an object and a
  pointer into a frame that is not the slab's each end at a bad path
  with no word written.
* `frame_return_emptyA`: at the step that gives a frame back to the
  frame allocator no hand holds an object of it.
* `body_boundedA`: a CPU inside a body is at most BODY_MAX of its own
  steps from its release.

The same are then read off the program with the lock's real bodies
(`progC`), by model/Refine.lean and a discipline read through the
pc map (`AllowedC`, `DReachC`, `DReach_refines`).

Not proved here: the x86-TSO form, the bound of a whole section with
its head, and that a returned frame is not returned again, which is the frame
allocator's (frame.lean: a frame is freed once) and the owed
simulation's.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

namespace MemoryManagement.Slab2
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat}

/-- A run ends somewhere. -/
theorem Wp.exists {F : Nat → Prop} {post : Store → Cpu → Prop} :
    ∀ {m : Nat} {g : Store} {c : Cpu}, Wp F m g c post → ∃ g' c', post g' c'
  | 0, g, c, h => ⟨g, c, h⟩
  | m + 1, _, _, h => by
    obtain ⟨r, -, -, hw⟩ := h.succ
    exact Wp.exists hw

/-- A CPU inside a body has nothing in hand, to the lists. -/
theorem view_body {c : Cpu} (h : critBody c.pc) : (view c).hold = 0 := by
  unfold critBody at h
  simp only [view, hv]
  (repeat' split) <;> first | rfl | omega

/-- CPU `c` holds the object `o` of class `cl`. -/
def Holds (s : Sys n) (c : Fin n) (o cl : Nat) : Prop :=
  (views s c).hold = o ∧ o ≠ 0 ∧ (views s c).hc = cl

/-- A state the lists are in order in, whoever is inside a body: the
state itself, or the one the CPU inside a body reaches alone; the
hands are the same in both. -/
theorem Inv.settled {s : Sys n} (h : Inv s) :
    ∃ g' V', Stable g' V' ∧ ∀ c, (views s c).hold ≠ 0 → V' c = views s c := by
  by_cases hq : ∀ j, ¬ critBody (s.cpu j).pc
  · exact ⟨s.g, views s, h.quiet hq, fun _ _ => rfl⟩
  · obtain ⟨j, hj⟩ := Classical.not_forall.1 hq
    have hj' : critBody (s.cpu j).pc := Classical.not_not.1 hj
    obtain ⟨m, -, hw⟩ := h.run j hj'
    obtain ⟨g', cj, -, -, hS⟩ := hw.exists
    refine ⟨g', _, hS, fun c hc => ?_⟩
    have hcj : c ≠ j := fun e => hc (by rw [e]; exact view_body hj')
    simp [upd_apply, hcj]

/-! ## The theorems, of the program with the lock's specification -/

/-- Two objects in hands do not overlap. -/
theorem objects_disjointA {s : Sys n} (h : DReach s) {c c' : Fin n} (hcc : c ≠ c')
    {o cl o' cl' : Nat} (ho : Holds s c o cl) (ho' : Holds s c' o' cl') :
    o + SZ cl ≤ o' ∨ o' + SZ cl' ≤ o := by
  obtain ⟨g', V', ⟨L, P, hL⟩, hV⟩ := (inv_reach h).settled
  obtain ⟨h1, h2, h3⟩ := ho
  obtain ⟨h1', h2', h3'⟩ := ho'
  have e := hV c (by rw [h1]; exact h2)
  have e' := hV c' (by rw [h1']; exact h2')
  have ha := hL.hands_apart hcc (by rw [e, h1]; exact h2) (by rw [e', h1']; exact h2')
  have hc1 := (hL.held c (by rw [e, h1]; exact h2)).2.2.2
  have hc2 := (hL.held c' (by rw [e', h1']; exact h2')).2.2.2
  rw [hc1, hc2, e, e', h1, h1', h3, h3'] at ha
  exact ha

/-- An object in a hand is of a class the slab has, at a multiple of
its class's size from the start of a frame and whole inside it. -/
theorem object_placedA {s : Sys n} (h : DReach s) {c : Fin n} {o cl : Nat} (ho : Holds s c o cl) :
    cl < 8 ∧ IsFrame (frameOf o) ∧ frameOf o ≤ o ∧ o + SZ cl ≤ frameOf o + 4096 ∧
      (o - frameOf o) % SZ cl = 0 := by
  obtain ⟨g', V', ⟨L, P, hL⟩, hV⟩ := (inv_reach h).settled
  obtain ⟨h1, h2, h3⟩ := ho
  have e := hV c (by rw [h1]; exact h2)
  obtain ⟨a, b, -, d⟩ := hL.held c (by rw [e, h1]; exact h2)
  rw [e, h1] at a b d
  rw [h3] at d
  rw [d] at b
  have hc8 : cl < 8 := d ▸ a.2.2.1
  exact ⟨hc8, a.1, b.bounds hc8⟩

/-- The object slab_alloc returned is at least the size asked. -/
theorem object_fitsA {s : Sys n} (h : DReach s) (c : Fin n)
    (hp : 68 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 74) (ho : (s.cpu c).l "o" ≠ 0) :
    Holds s c ((s.cpu c).l "o") ((s.cpu c).l "c") ∧ (s.cpu c).l "size" ≤ SZ ((s.cpu c).l "c") :=
  ⟨⟨by simp [views, view, hv, hp], ho, by simp [views, view, hv, hp, ho]⟩,
   ((inv_reach h).cpus c).ofit hp ho⟩

/-- With no CPU inside a body, the lists are in order. -/
theorem lists_okA {s : Sys n} (h : DReach s) (hq : ∀ k, ¬ critBody (s.cpu k).pc) :
    Stable s.g (views s) :=
  (inv_reach h).quiet hq

/-- No two CPUs own the lock at once. -/
theorem lock_exclusiveA {s : Sys n} (h : DReach s) {i j : Fin n} (hij : i ≠ j) :
    ¬ (holdsL (s.cpu i) ∧ holdsL (s.cpu j)) :=
  fun hh => (inv_reach h).lock.mutex (inv_reach h).ids hij hh.1 hh.2

/-- What a CPU inside a body is about to do is allowed by `bodyOK`. -/
theorem Inv.body_ok {s : Sys n} (h : Inv s) (k : Fin n) (hb : critBody (s.cpu k).pc) :
    bodyOK (s.cpu k) := by
  obtain ⟨m, -, hw⟩ := h.run k hb
  cases m with
  | zero => exact absurd hb (relPc_not_body hw.1)
  | succ m => obtain ⟨r, -, hs, -⟩ := hw.succ; exact hs.2

/-- A bad path is taken only with a pointer that is not the caller's
own: a caller that frees what it was handed, once, reaches none. -/
theorem own_never_badA {s : Sys n} (h : DReach s) (k : Fin n)
    (hp : (s.cpu k).pc = 103 ∨ (s.cpu k).pc = 114 ∨ (s.cpu k).pc = 121) :
    (s.cpu k).l "hd" = 0 := by
  have hi := inv_reach h
  rcases hp with hp | hp | hp
  · exact (hi.cpus k).hd0 (by omega)
  · exact (hi.body_ok k (by unfold critBody; omega)).1 (Or.inl hp)
  · exact (hi.body_ok k (by unfold critBody; omega)).1 (Or.inr hp)

/-- The push is begun only with the caller's own object: a second
free, a pointer into the middle of an object and a pointer into a
frame that is not the slab's write no word. -/
theorem wild_never_pushesA {s : Sys n} (h : DReach s) (k : Fin n) (hp : (s.cpu k).pc = 124) :
    (s.cpu k).l "hd" ≠ 0 :=
  ((inv_reach h).body_ok k (by unfold critBody; omega)).2 hp

/-- At the step that gives a frame back to the frame allocator no
hand holds an object of it. -/
theorem frame_return_emptyA {s : Sys n} (h : DReach s) (k : Fin n) (hp : (s.cpu k).pc = 149)
    (j : Fin n) (hj : (views s j).hold ≠ 0) :
    frameOf (views s j).hold ≠ (s.cpu k).l "f" := by
  have hi := inv_reach h
  have hb : critBody (s.cpu k).pc := by unfold critBody; omega
  have hjk : j ≠ k := fun e => hj (by rw [e]; exact view_body hb)
  obtain ⟨m, -, hw⟩ := hi.run k hb
  -- the run from here: the store, two jumps, the release
  have key : Stable (s.g.set "fown" ((s.cpu k).l "f") 0)
      (upd (views s) k View.idle) := by
    rcases m with _ | _ | _ | _ | m
    · exact absurd hw.1 (by simp [relPc, hp])
    · simp [Wp, exec1, touched, touch, bodyOK, critBody, seqOK, regName, execInstr, Expr.eval,
        Ref.eval, Ref.at, hp, Post, relPc] at hw
    · simp [Wp, exec1, touched, touch, bodyOK, critBody, seqOK, regName, execInstr, Expr.eval,
        Ref.eval, Ref.at, hp, Post, relPc] at hw
    · simp [Wp, exec1, touched, touch, bodyOK, critBody, seqOK, regName, execInstr, Expr.eval,
        Ref.eval, Ref.at, hp, Post, relPc] at hw
      have hvv : view { pc := 152, id := (s.cpu k).id, l := (s.cpu k).l } = View.idle := by
        simp [view, hv, View.idle]
      rw [hvv] at hw
      exact hw.2
    · simp [Wp, exec1, touched, touch, bodyOK, critBody, seqOK, regName, execInstr, Expr.eval,
        Ref.eval, Ref.at, hp, Post, relPc] at hw
  obtain ⟨L, P, hL⟩ := key
  have hh : (upd (views s) k View.idle j).hold = (views s j).hold := by simp [upd_apply, hjk]
  obtain ⟨a, -, -, -⟩ := hL.held j (by rw [hh]; exact hj)
  rw [hh] at a
  intro e
  have := a.2.1
  rw [e] at this
  simp [Store.set_def] at this

/-- A CPU inside a body is at most BODY_MAX of its own steps from its
release, touching no object in another hand, with the lists in order
there. -/
theorem body_boundedA {s : Sys n} (h : DReach s) (k : Fin n) (hb : critBody (s.cpu k).pc) :
    ∃ m, m ≤ BODY_MAX ∧ Wp (Others (views s) k) m s.g (s.cpu k) (Post (views s) k) :=
  (inv_reach h).run k hb

/-! ## The theorems, read off the program with the real lock -/

/-- The pc map of the whole concrete program: the slab's own
instructions shift by the bodies' sizes, the bodies by their maps
(concurrency/adaptive_spec.lean). -/
def phiTable : List Nat :=
  (List.range 19) ++ acquireMap.map (· + 19) ++ (List.range 9).map (· + 27) ++
  releaseMap.map (· + 36) ++ (List.range 31).map (· + 37) ++ releaseMap.map (· + 68) ++
  (List.range 24).map (· + 69) ++ acquireMap.map (· + 93) ++ (List.range 51).map (· + 101) ++
  releaseMap.map (· + 152) ++ (List.range 2).map (· + 153)

def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "owner" || w == "pl" || w == "onext" ||
                      w == "fown" || w == "faux" || w == "mhead" || w == "minuse" ||
                      w == "mprev" || w == "mnext"
    keepL := fun x => x == "l" || x == "me" || x == "self" || x == "old" || x == "op" ||
                      x == "size" || x == "o" || x == "c" || x == "sz" || x == "f" || x == "ow" ||
                      x == "base" || x == "off" || x == "h" || x == "n" || x == "nx" ||
                      x == "pv" || x == "x" || x == "p" || x == "hd" || x == "i" || x == "r" ||
                      x == "ef" || x == "eo"
    φ := fun p => phiTable.getD p 155 }

theorem respects_ok : respects rmap progA = true := by decide
set_option maxRecDepth 100000 in
theorem sim_ok : simOK rmap progC progA = true := by decide

/-- A concrete CPU's roles, read through the pc map. -/
abbrev absCpu (c : Cpu) : Cpu := rmap.abs c

/-- The views of the concrete program's CPUs. -/
def viewsC (s : Sys n) : Fin n → View := fun c => view (absCpu (s.cpu c))

theorem holdsL_proj (c : Cpu) : holdsL (rmap.proj c) ↔ holdsL c := by
  simp [holdsL, RMap.proj, RMap.locals, rmap]
theorem view_proj (c : Cpu) : view (rmap.proj c) = view c := by
  simp [view, hv, RMap.proj, RMap.locals, rmap]

theorem views_projS (s : Sys n) : views (rmap.projS s) = views s := by
  funext c; exact view_proj (s.cpu c)

/-- The discipline reads kept state only. -/
theorem allowed_proj (s : Sys n) (k : Fin n) : Allowed (rmap.projS s) k ↔ Allowed s k := by
  unfold Allowed
  rw [views_projS]
  simp [RMap.projS, RMap.proj, RMap.locals, rmap]

/-- The discipline, of the concrete program: read through the map. -/
def AllowedC (s : Sys n) (k : Fin n) : Prop := Allowed (rmap.absS s) k

/-- Reachable by allowed steps of the program with the real lock. -/
inductive DReachC : Sys n → Prop
  | refl : DReachC (init n)
  | next {s : Sys n} (k : Fin n) (v : Nat) : DReachC s → AllowedC s k → DReachC (step progC s k v)

/-- Every state the concrete program reaches by allowed steps
projects to one the abstract program reaches by allowed steps. -/
theorem DReach_refines {s : Sys n} (h : DReachC s) :
    ∃ s', DReach s' ∧ rmap.absS s = rmap.projS s' := by
  induction h with
  | refl =>
    refine ⟨init n, DReach.refl, Sys.ext' rfl ?_ ?_⟩
    · funext i; simp [RMap.absS, RMap.projS, RMap.abs, RMap.proj, init]; decide
    · funext t; simp [RMap.absS, RMap.projS, RMap.absT, RMap.projT, init]; decide
  | next k v _ ha ih =>
    obtain ⟨s', hd', he⟩ := ih
    rcases sim_step rmap sim_ok _ k v with hs | hm
    · exact ⟨s', hd', hs.trans he⟩
    · refine ⟨step progA s' k v, DReach.next k v hd' ?_, by
        rw [hm, he]; exact (projS_step rmap respects_ok s' k v).symm⟩
      have : Allowed (rmap.projS s') k := by rw [← he]; exact ha
      exact (allowed_proj s' k).1 this

theorem viewsC_eq {s s' : Sys n} (he : rmap.absS s = rmap.projS s') : viewsC s = views s' := by
  funext c
  have hcpu : rmap.abs (s.cpu c) = rmap.proj (s'.cpu c) := congrArg (fun t => t.cpu c) he
  show view (rmap.abs (s.cpu c)) = view (s'.cpu c)
  rw [hcpu, view_proj]

/-- CPU `c` of the concrete program holds the object `o` of class `cl`. -/
def HoldsC (s : Sys n) (c : Fin n) (o cl : Nat) : Prop :=
  (viewsC s c).hold = o ∧ o ≠ 0 ∧ (viewsC s c).hc = cl

/-- No object is handed out twice: two objects in hands do not
overlap. -/
theorem objects_disjoint {s : Sys n} (h : DReachC s) {c c' : Fin n} (hcc : c ≠ c')
    {o cl o' cl' : Nat} (ho : HoldsC s c o cl) (ho' : HoldsC s c' o' cl') :
    o + SZ cl ≤ o' ∨ o' + SZ cl' ≤ o := by
  obtain ⟨s', hr, he⟩ := DReach_refines h
  have hV := viewsC_eq he
  unfold HoldsC at ho ho'
  rw [hV] at ho ho'
  exact objects_disjointA hr hcc ho ho'

/-- An object in a hand is of one of the eight classes, at a multiple
of its class's size from the start of a frame (so aligned to it) and
whole inside the frame. -/
theorem object_placed {s : Sys n} (h : DReachC s) {c : Fin n} {o cl : Nat} (ho : HoldsC s c o cl) :
    cl < 8 ∧ IsFrame (frameOf o) ∧ frameOf o ≤ o ∧ o + SZ cl ≤ frameOf o + 4096 ∧
      (o - frameOf o) % SZ cl = 0 := by
  obtain ⟨s', hr, he⟩ := DReach_refines h
  unfold HoldsC at ho
  rw [viewsC_eq he] at ho
  exact object_placedA hr ho

/-- With no CPU inside a body, the lists are in order (`Stable`). -/
theorem lists_ok {s : Sys n} (h : DReachC s) (hq : ∀ k, ¬ critBody (absCpu (s.cpu k)).pc) :
    Stable s.g (viewsC s) := by
  obtain ⟨s', hr, he⟩ := DReach_refines h
  have hcpu : ∀ c, rmap.abs (s.cpu c) = rmap.proj (s'.cpu c) := fun c =>
    congrArg (fun t => t.cpu c) he
  have hS := lists_okA hr (fun k => by
    have := hq k; rw [show absCpu (s.cpu k) = rmap.proj (s'.cpu k) from hcpu k] at this
    simpa [RMap.proj] using this)
  rw [viewsC_eq he]
  obtain ⟨L, P, hL⟩ := hS
  exact ⟨L, P, hL.congr
    (fun f => by rw [refines_word rmap he (w := "fown") (by decide) f])
    (fun f _ => ⟨(refines_word rmap he (w := "faux") (by decide) f),
      (refines_word rmap he (w := "mhead") (by decide) f),
      (refines_word rmap he (w := "minuse") (by decide) f),
      (refines_word rmap he (w := "mnext") (by decide) f),
      (refines_word rmap he (w := "mprev") (by decide) f)⟩)
    (fun c => refines_word rmap he (w := "pl") (by decide) c)
    (fun f o _ _ => refines_word rmap he (w := "onext") (by decide) o)⟩

/-- No two CPUs own the slab's lock at once. -/
theorem lock_exclusive {s : Sys n} (h : DReachC s) {i j : Fin n} (hij : i ≠ j) :
    ¬ (holdsL (absCpu (s.cpu i)) ∧ holdsL (absCpu (s.cpu j))) := by
  obtain ⟨s', hr, he⟩ := DReach_refines h
  have hcpu : ∀ c, rmap.abs (s.cpu c) = rmap.proj (s'.cpu c) := fun c =>
    congrArg (fun t => t.cpu c) he
  intro hh
  refine lock_exclusiveA hr hij ⟨(holdsL_proj _).1 ?_, (holdsL_proj _).1 ?_⟩
  · rw [← hcpu]; exact hh.1
  · rw [← hcpu]; exact hh.2

/-- A bad path (the three calls of `slab_bad_free`) is taken only
with a pointer that is not the caller's own. -/
theorem own_never_bad {s : Sys n} (h : DReachC s) (k : Fin n)
    (hp : (absCpu (s.cpu k)).pc = 103 ∨ (absCpu (s.cpu k)).pc = 114 ∨
      (absCpu (s.cpu k)).pc = 121) : (s.cpu k).l "hd" = 0 := by
  obtain ⟨s', hr, he⟩ := DReach_refines h
  have hpc := refines_pc rmap he k
  have := own_never_badA hr k (by rw [← hpc]; exact hp)
  rw [refines_local rmap he k (x := "hd") (by decide)]
  exact this

/-- The push is begun only with the caller's own object. -/
theorem wild_never_pushes {s : Sys n} (h : DReachC s) (k : Fin n)
    (hp : (absCpu (s.cpu k)).pc = 124) : (s.cpu k).l "hd" ≠ 0 := by
  obtain ⟨s', hr, he⟩ := DReach_refines h
  have hpc := refines_pc rmap he k
  have := wild_never_pushesA hr k (by rw [← hpc]; exact hp)
  rw [refines_local rmap he k (x := "hd") (by decide)]
  exact this

/-- At the step that gives a frame back to the frame allocator no
hand holds an object of it. -/
theorem frame_return_empty {s : Sys n} (h : DReachC s) (k : Fin n)
    (hp : (absCpu (s.cpu k)).pc = 149) (j : Fin n) (hj : (viewsC s j).hold ≠ 0) :
    frameOf (viewsC s j).hold ≠ (s.cpu k).l "f" := by
  obtain ⟨s', hr, he⟩ := DReach_refines h
  have hpc := refines_pc rmap he k
  rw [viewsC_eq he] at hj ⊢
  rw [refines_local rmap he k (x := "f") (by decide)]
  exact frame_return_emptyA hr k (by rw [← hpc]; exact hp) j hj

/-- The concrete program's three bad paths and its return of a frame,
by pc. -/
theorem bad_pcs : rmap.φ 225 = 103 ∧ rmap.φ 236 = 114 ∧ rmap.φ 243 = 121 ∧ rmap.φ 246 = 124 ∧
    rmap.φ 271 = 149 := by decide

/-! No `sorry` beneath the theorems. -/

/-- info: 'MemoryManagement.Slab2.objects_disjointA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms objects_disjointA

/-- info: 'MemoryManagement.Slab2.object_placedA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms object_placedA

/-- info: 'MemoryManagement.Slab2.object_fitsA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms object_fitsA

/-- info: 'MemoryManagement.Slab2.lists_okA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lists_okA

/-- info: 'MemoryManagement.Slab2.lock_exclusiveA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lock_exclusiveA

/-- info: 'MemoryManagement.Slab2.own_never_badA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms own_never_badA

/-- info: 'MemoryManagement.Slab2.wild_never_pushesA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wild_never_pushesA

/-- info: 'MemoryManagement.Slab2.frame_return_emptyA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frame_return_emptyA

/-- info: 'MemoryManagement.Slab2.body_boundedA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms body_boundedA

/-- info: 'MemoryManagement.Slab2.objects_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms objects_disjoint

/-- info: 'MemoryManagement.Slab2.object_placed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms object_placed

/-- info: 'MemoryManagement.Slab2.lists_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lists_ok

/-- info: 'MemoryManagement.Slab2.lock_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lock_exclusive

/-- info: 'MemoryManagement.Slab2.own_never_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms own_never_bad

/-- info: 'MemoryManagement.Slab2.wild_never_pushes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wild_never_pushes

/-- info: 'MemoryManagement.Slab2.frame_return_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frame_return_empty

end MemoryManagement.Slab2
