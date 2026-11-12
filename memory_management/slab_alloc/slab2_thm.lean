-- Copyright 2026 Pebblebed Management Company, LLC.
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

Not proved here: the same of the program with the lock's real bodies
(the refinement, as slab_thm.lean's `sim_ok`), the x86-TSO form, and
that a returned frame is not returned again, which is the frame
allocator's (frame.lean: a frame is freed once) and the owed
simulation's.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

namespace MemoryManagement.Slab2
open Model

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

end MemoryManagement.Slab2
