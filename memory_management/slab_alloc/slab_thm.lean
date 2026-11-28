-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import concurrency.adaptive_call
import memory_management.slab_alloc.slab_step

/-!
# memory_management/slab_alloc/slab_thm.lean

The slab's theorems, read off `Inv` (slab_step.lean) at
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
* `section_boundedA`: a CPU that owns the lock gives it up within
  `SLAB_MAX = 36 + 7 * (FRAME_SIZE / SLAB_MIN)` of its own steps.

The same are then read off the program with the lock's real bodies
(`progC`), by model/Refine.lean and a discipline read through the
pc map (`AllowedC`, `DReachC`, `DReach_refines`).
`section_bounded` is `section_boundedA` read the same way: a run of
one CPU of `progC` by allowed steps through which it owns the lock
(read through the map) has at most SLAB_MAX steps whose image under
`rmap.φ` moves (`movesC`); the run is matched step for step by a run
of `progA` (`run_refines`), the stutters dropped. The stutters, the
real lock's own steps, are not bounded here.

The x86-TSO form is slab_tso.lean. Not proved: that a returned
frame is not returned again, which is the frame
allocator's (frame.lean: a frame is freed once) and the owed
simulation's.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

namespace MemoryManagement.Slab
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-- The program as the C has it, the real lock inlined. -/
def progC : List Instr := compile (test acquire release) 0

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
  -- the run from here: the exchange, two jumps, the release
  have key : Stable (s.g.set "fown" ((s.cpu k).l "f") 0)
      (upd (views s) k View.idle) := by
    by_cases hrd : s.g "fown" ((s.cpu k).l "f") = 2
    · rcases m with _ | _ | _ | _ | m
      · exact absurd hw.1 (by simp [relPc, hp])
      · simp [Wp, exec1, touched, touch, bodyOK, critBody, seqOK, rdOK, regName, execInstr,
          Expr.eval, Ref.eval, Ref.at, hp, hrd, Post, relPc] at hw
      · simp [Wp, exec1, touched, touch, bodyOK, critBody, seqOK, rdOK, regName, execInstr,
          Expr.eval, Ref.eval, Ref.at, hp, hrd, Post, relPc] at hw
      · simp [Wp, exec1, touched, touch, bodyOK, critBody, seqOK, rdOK, regName, execInstr,
          Expr.eval, Ref.eval, Ref.at, hp, hrd, Post, relPc] at hw
        have hvv : view { pc := 152, id := (s.cpu k).id, l := upd (s.cpu k).l "_" 2 } =
            View.idle := by
          simp [view, hv, View.idle]
        rw [hvv] at hw
        exact hw.2
      · simp [Wp, exec1, touched, touch, bodyOK, critBody, seqOK, rdOK, regName, execInstr,
          Expr.eval, Ref.eval, Ref.at, hp, hrd, Post, relPc] at hw
    · cases m with
      | zero => exact absurd hw.1 (by simp [relPc, hp])
      | succ m =>
        simp [Wp, exec1, critBody, seqOK, rdOK, Ref.eval, Ref.at, Expr.eval, hp, hrd] at hw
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

/-- The bound on a section, in model steps: the slab lock class's
(concurrency/LOCKORDER). The body's BODY_MAX, twelve before it (the
lock's last two, the list's head, the frame allocator's one-step
call and its test) and the release. -/
def SLAB_MAX : Nat := 36 + 7 * 256

/-- Running CPU `k` alone for the choices `vs`. -/
def runK (k : Fin n) : Sys n → List Nat → Sys n
  | s, [] => s
  | s, v :: vs => runK k (step progA s k v) vs

/-- `k` owns the lock at every state the run passes through, the
start included and the end excluded, and each of its steps is
allowed. -/
def allIn (k : Fin n) : Sys n → List Nat → Prop
  | _, [] => True
  | s, v :: vs => holdsL (s.cpu k) ∧ Allowed s k ∧ allIn k (step progA s k v) vs

/-- The release leaves the section. -/
theorem rel_leaves {s : Sys n} {k : Fin n} (v : Nat) (h : Inv s) (hr : relPc (s.cpu k).pc) :
    ¬ holdsL ((step progA s k v).cpu k) := by
  have hl1 := (h.cpus k).l1 (by unfold relPc at hr; omega)
  rcases hr with hp | hp <;>
    simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hl1, holdsL]

/-- A run that needs `m` steps to its release owns the lock for no
more than `m + 1`. -/
theorem run_len {k : Fin n} : ∀ (vs : List Nat) (s : Sys n) (m : Nat), Inv s →
    Wp (Others (views s) k) m s.g (s.cpu k) (fun _ c' => relPc c'.pc) → allIn k s vs →
    holdsL ((runK k s vs).cpu k) → vs.length ≤ m
  | [], _, _, _, _, _, _ => Nat.zero_le _
  | v :: vs, s, m, hi, hw, hin, hend => by
    have hnext : holdsL ((step progA s k v).cpu k) := by
      cases vs with
      | nil => simpa [runK] using hend
      | cons v' vs' => exact hin.2.2.1
    cases m with
    | zero => exact absurd hnext (rel_leaves v hi hw)
    | succ m =>
      obtain ⟨r, he, -, hw'⟩ := hw.succ
      have hb := exec1_body he
      have hi' := hi.bodyStep k v hb
      have hw2 : Wp (Others (views (step progA s k v)) k) m (step progA s k v).g
          ((step progA s k v).cpu k) (fun _ c' => relPc c'.pc) := by
        rw [exec1_step he v, views_upd, Others_upd]; simpa using hw'
      have := run_len vs (step progA s k v) m hi' hw2 hin.2.2 (by simpa [runK] using hend)
      simp only [List.length_cons]; omega

/-- The instructions of a section before its body, ranked by how many
are left. -/
def headRank (pc : Nat) : Nat :=
  if pc = 23 then 12 else if pc = 24 then 11 else if 27 ≤ pc ∧ pc ≤ 36 then 37 - pc
  else if pc = 97 then 6 else if pc = 98 then 5 else if 101 ≤ pc ∧ pc ≤ 104 then 105 - pc else 0

/-- A step of the lock's owner before a body: on through the head,
into a body, to the release after a bad path, or out by the release
that gives up. -/
theorem head_step {s : Sys n} {k : Fin n} (v : Nat) (hL : holdsL (s.cpu k))
    (hb : ¬ critBody (s.cpu k).pc) (hr : ¬ relPc (s.cpu k).pc) :
    ¬ holdsL ((step progA s k v).cpu k) ∨ critBody ((step progA s k v).cpu k).pc ∨
      relPc ((step progA s k v).cpu k).pc ∨
      (¬ critBody ((step progA s k v).cpu k).pc ∧ ¬ relPc ((step progA s k v).cpu k).pc ∧
        headRank ((step progA s k v).cpu k).pc < headRank (s.cpu k).pc) := by
  unfold holdsL critBody relPc at *
  have hpc : ((s.cpu k).pc = 23 ∧ (s.cpu k).l "old" = 0) ∨ (s.cpu k).pc = 24 ∨
      (s.cpu k).pc = 27 ∨ (s.cpu k).pc = 28 ∨ (s.cpu k).pc = 29 ∨ (s.cpu k).pc = 30 ∨
      (s.cpu k).pc = 31 ∨ (s.cpu k).pc = 32 ∨ (s.cpu k).pc = 33 ∨ (s.cpu k).pc = 34 ∨
      (s.cpu k).pc = 35 ∨ (s.cpu k).pc = 36 ∨ ((s.cpu k).pc = 97 ∧ (s.cpu k).l "old" = 0) ∨
      (s.cpu k).pc = 98 ∨ (s.cpu k).pc = 101 ∨ (s.cpu k).pc = 102 ∨ (s.cpu k).pc = 103 ∨
      (s.cpu k).pc = 104 := by
    omega
  rcases hpc with ⟨hp, ho⟩ | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | ⟨hp, ho⟩ | hp |
    hp | hp | hp | hp
  · simp [step, hp, execInstr, headRank, Cond.eval, Expr.eval, ho]
  · simp [step, hp, execInstr, headRank]
  · simp [step, hp, execInstr, headRank]
  · simp [step, hp, execInstr, headRank]; split <;> simp
  · simp [step, hp, execInstr, headRank]
  · simp [step, hp, execInstr, headRank]
  · simp [step, hp, execInstr, headRank]
  · simp [step, hp, execInstr, headRank]; split <;> simp
  · simp [step, hp, execInstr, headRank]
  · simp [step, hp, execInstr, headRank]
  · simp [step, hp, execInstr, headRank]; split <;> simp
  · simp [step, hp, execInstr, headRank]
  · simp [step, hp, execInstr, headRank, Cond.eval, Expr.eval, ho]
  · simp [step, hp, execInstr, headRank]
  · simp [step, hp, execInstr, headRank]
  · simp [step, hp, execInstr, headRank]; split <;> simp
  · simp [step, hp, execInstr, headRank]
  · simp [step, hp, execInstr, headRank]

/-- The run from a head of rank at most `r`. -/
theorem head_len {k : Fin n} : ∀ (r : Nat) (vs : List Nat) (s : Sys n), Inv s →
    ¬ critBody (s.cpu k).pc → ¬ relPc (s.cpu k).pc → headRank (s.cpu k).pc ≤ r → allIn k s vs →
    holdsL ((runK k s vs).cpu k) → vs.length ≤ r + BODY_MAX + 1
  | _, [], _, _, _, _, _, _, _ => Nat.zero_le _
  | r, v :: vs, s, hi, hb, hr, hrk, hin, hend => by
    have hnext : holdsL ((step progA s k v).cpu k) := by
      cases vs with
      | nil => simpa [runK] using hend
      | cons v' vs' => exact hin.2.2.1
    have hi' := inv_step s k v hi hin.2.1
    rcases head_step v hin.1 hb hr with h1 | h1 | h1 | ⟨h1, h2, h3⟩
    · exact absurd hnext h1
    · obtain ⟨m, hm, hw⟩ := hi'.run k h1
      have := run_len vs (step progA s k v) m hi' (Wp.mono (fun _ _ hp => hp.1) hw) hin.2.2
        (by simpa [runK] using hend)
      simp only [List.length_cons]; omega
    · have := run_len vs (step progA s k v) 0 hi' h1 hin.2.2 (by simpa [runK] using hend)
      simp only [List.length_cons]; omega
    · cases r with
      | zero => omega
      | succ r =>
        have := head_len r vs (step progA s k v) hi' h1 h2 (by omega) hin.2.2
          (by simpa [runK] using hend)
        simp only [List.length_cons]; omega

/-- A CPU that owns the lock gives it up within `SLAB_MAX` of its own
steps: a run of `k` alone, by allowed steps, through which it owns
the lock is that short. -/
theorem section_boundedA {s : Sys n} (h : DReach s) (k : Fin n) (vs : List Nat)
    (hin : allIn k s vs) (hend : holdsL ((runK k s vs).cpu k)) : vs.length ≤ SLAB_MAX := by
  have hi := inv_reach h
  cases vs with
  | nil => exact Nat.zero_le _
  | cons v vs =>
    by_cases hb : critBody (s.cpu k).pc
    · obtain ⟨m, hm, hw⟩ := hi.run k hb
      have := run_len (v :: vs) s m hi (Wp.mono (fun _ _ hp => hp.1) hw) hin hend
      unfold SLAB_MAX; unfold BODY_MAX at hm; omega
    · by_cases hr : relPc (s.cpu k).pc
      · have := run_len (v :: vs) s 0 hi hr hin hend
        unfold SLAB_MAX; omega
      · have hrk : headRank (s.cpu k).pc ≤ 12 := by unfold headRank; (repeat' split) <;> omega
        have := head_len 12 (v :: vs) s hi hb hr hrk hin hend
        unfold SLAB_MAX; unfold BODY_MAX at this; omega

/-! ## The theorems, read off the program with the real lock -/

/-- The map: the slab's words and locals, the owner word and
`current` kept, and the pc map constructed from the test's statement
(model/Call.lean, `Contract.phiT`): the slab's own instructions go to
themselves, moved by the bodies' sizes, and the lock's bodies by their
maps (concurrency/adaptive_call.lean). -/
def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "owner" || w == "pl" || w == "onext" ||
                      w == "fown" || w == "faux" || w == "mhead" || w == "minuse" ||
                      w == "mprev" || w == "mnext"
    keepL := fun x => x == "l" || x == "me" || x == "self" || x == "old" || x == "op" ||
                      x == "size" || x == "o" || x == "c" || x == "sz" || x == "f" || x == "ow" ||
                      x == "base" || x == "off" || x == "h" || x == "n" || x == "nx" ||
                      x == "pv" || x == "x" || x == "p" || x == "hd" || x == "i" || x == "r" ||
                      x == "ef" || x == "eo"
    φ := lockContract.phiT (test absAcquire absRelease) }

theorem respects_ok : respects rmap progA = true := by decide
/-- The test's instructions read nothing that is the lock's own:
the pass over the abstract program that the lock's contract asks
(concurrency/adaptive_call.lean, `lockContract`). -/
theorem respects_lock : respects (lockContract.rmap (test absAcquire absRelease)) progA = true := by
  decide
/-- The program with the real bodies is the abstract one with each
call of the lock made the call of its real body. -/
theorem test_inline : lockContract.inline (test absAcquire absRelease) = test acquire release := by
  decide
/-- The program with the real lock refines the one over its
specification: by the lock's contract (model/Call.lean,
`Contract.simOK_inline_of`), with no check of the 308 instructions
that inline the real bodies. -/
theorem sim_ok : simOK rmap progC progA = true := by
  have h := lockContract.simOK_inline_of lockContract_ok (test absAcquire absRelease) rmap
    (lockContract.phiT_eq lockContract_ok _ (by decide)) (by decide) respects_lock respects_ok
  rwa [test_inline] at h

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

/-- Running CPU `k` of the concrete program alone for the choices `vs`. -/
def runKC (k : Fin n) : Sys n → List Nat → Sys n
  | s, [] => s
  | s, v :: vs => runKC k (step progC s k v) vs

/-- `k` owns the lock, read through the map, at every state the run of
the concrete program passes through, the start included and the end
excluded, and each of its steps is allowed. -/
def allInC (k : Fin n) : Sys n → List Nat → Prop
  | _, [] => True
  | s, v :: vs => holdsL (absCpu (s.cpu k)) ∧ AllowedC s k ∧ allInC k (step progC s k v) vs

/-- The steps of the run whose image under the pc map moves: those
that are a step of the abstract program. The others are stutters, the
real lock's own instructions inside the specification's one. -/
def movesC (k : Fin n) : Sys n → List Nat → Nat
  | _, [] => 0
  | s, v :: vs => (if rmap.φ ((step progC s k v).cpu k).pc = rmap.φ (s.cpu k).pc then 0 else 1) +
      movesC k (step progC s k v) vs

/-- A run of the concrete program, beside a state of the abstract one
it projects to, is matched by a run of the abstract program at least
as long as its moving steps, through which the abstract CPU owns the
lock by allowed steps, to a state the concrete end projects to. -/
theorem run_refines {k : Fin n} : ∀ (vs : List Nat) (s s' : Sys n), DReach s' →
    rmap.absS s = rmap.projS s' → allInC k s vs →
    ∃ ws, allIn k s' ws ∧ rmap.absS (runKC k s vs) = rmap.projS (runK k s' ws) ∧
      movesC k s vs ≤ ws.length
  | [], s, s', _, he, _ => ⟨[], trivial, he, Nat.zero_le _⟩
  | v :: vs, s, s', hd, he, hin => by
    by_cases hs : rmap.absS (step progC s k v) = rmap.absS s
    · obtain ⟨ws, hw, he', hm⟩ := run_refines vs (step progC s k v) s' hd (hs.trans he) hin.2.2
      refine ⟨ws, hw, by simpa [runKC] using he', ?_⟩
      have hpc : rmap.φ ((step progC s k v).cpu k).pc = rmap.φ (s.cpu k).pc :=
        congrArg (fun t => (t.cpu k).pc) hs
      simp only [movesC, hpc, ite_true, Nat.zero_add]; exact hm
    · have hm : rmap.absS (step progC s k v) = rmap.projS (step progA s' k v) := by
        rcases sim_step rmap sim_ok s k v with h1 | h1
        · exact absurd h1 hs
        · rw [h1, he]; exact (projS_step rmap respects_ok s' k v).symm
      have hA : Allowed s' k := (allowed_proj s' k).1 (by rw [← he]; exact hin.2.1)
      have hL : holdsL (s'.cpu k) := by
        have hc : rmap.abs (s.cpu k) = rmap.proj (s'.cpu k) := congrArg (fun t => t.cpu k) he
        exact (holdsL_proj _).1 (hc ▸ hin.1)
      obtain ⟨ws, hw, he', hmv⟩ :=
        run_refines vs (step progC s k v) (step progA s' k v) (DReach.next k v hd hA) hm hin.2.2
      refine ⟨v :: ws, ⟨hL, hA, hw⟩, by simpa [runKC, runK] using he', ?_⟩
      simp only [movesC, List.length_cons]; split <;> omega

/-- The section's bound, of the program with the real lock: a run of
one CPU by allowed steps, through which it owns the lock, has at most
`SLAB_MAX` steps whose image under the pc map moves. The steps that do
not move are the real lock's own, run inside one of the
specification's instructions (concurrency/adaptive_spec.lean,
`acquireMap`); this theorem does not count them. -/
theorem section_bounded {s : Sys n} (h : DReachC s) (k : Fin n) (vs : List Nat)
    (hin : allInC k s vs) (hend : holdsL (absCpu ((runKC k s vs).cpu k))) :
    movesC k s vs ≤ SLAB_MAX := by
  obtain ⟨s', hd, he⟩ := DReach_refines h
  obtain ⟨ws, hw, he', hm⟩ := run_refines vs s s' hd he hin
  have hc : rmap.abs ((runKC k s vs).cpu k) = rmap.proj ((runK k s' ws).cpu k) :=
    congrArg (fun t => t.cpu k) he'
  have := section_boundedA hd k ws hw ((holdsL_proj _).1 (hc ▸ hend))
  omega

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

/-- The concrete program has the three bad paths, the push and the
return of a frame that `own_never_bad`, `wild_never_pushes` and
`frame_return_empty` speak of: each of the abstract pcs 103, 114,
121, 124 and 149 is the image of a pc of `progC`. (Which pc is not
said: it moves with the lock's bodies; PLAN.md, "x-seal-lock-2".) -/
theorem bad_pcs : ∀ a ∈ [103, 114, 121, 124, 149], a ∈ lockContract.phiTab (test absAcquire absRelease) := by
  decide

/-! No `sorry` beneath the theorems. -/

/-- info: 'MemoryManagement.Slab.objects_disjointA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms objects_disjointA

/-- info: 'MemoryManagement.Slab.object_placedA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms object_placedA

/-- info: 'MemoryManagement.Slab.object_fitsA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms object_fitsA

/-- info: 'MemoryManagement.Slab.lists_okA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lists_okA

/-- info: 'MemoryManagement.Slab.lock_exclusiveA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lock_exclusiveA

/-- info: 'MemoryManagement.Slab.own_never_badA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms own_never_badA

/-- info: 'MemoryManagement.Slab.wild_never_pushesA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wild_never_pushesA

/-- info: 'MemoryManagement.Slab.frame_return_emptyA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frame_return_emptyA

/-- info: 'MemoryManagement.Slab.body_boundedA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms body_boundedA

/-- info: 'MemoryManagement.Slab.section_boundedA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms section_boundedA

/-- info: 'MemoryManagement.Slab.objects_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms objects_disjoint

/-- info: 'MemoryManagement.Slab.object_placed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms object_placed

/-- info: 'MemoryManagement.Slab.lists_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lists_ok

/-- info: 'MemoryManagement.Slab.lock_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lock_exclusive

/-- info: 'MemoryManagement.Slab.own_never_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms own_never_bad

/-- info: 'MemoryManagement.Slab.wild_never_pushes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wild_never_pushes

/-- info: 'MemoryManagement.Slab.frame_return_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frame_return_empty

/-- info: 'MemoryManagement.Slab.section_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms section_bounded

end MemoryManagement.Slab
