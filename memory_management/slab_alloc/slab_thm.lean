-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import memory_management.slab_alloc.slab_step

/-!
# memory_management/slab_alloc/slab_thm.lean

The slab's theorems.

Of every state `progC`, the program the C is (the adaptive lock's
real bodies inlined), reaches from `init n` (zeroed memory, every CPU
at pc 0) for any `n`, under every interleaving; a concrete CPU's
place is read through the pc map (`absCpu`):

* `objects_disjoint`: no two outstanding objects overlap, so no
  object is handed out twice without a free between. An object is
  outstanding from the release that ends the `slab_alloc` that
  returned it to the last instruction before the `slab_free` that
  returns it writes the lists.
* `object_placed`: an outstanding object is at least the size asked,
  of one of the eight classes, in a frame whose owner word is the
  slab's, at a multiple of its class's size from the frame's start
  and whole inside the frame.
* `lists_ok`: with no CPU inside a body the lists are `Stable`: each
  class's free objects are a chain from its head with no repeats,
  each an object of the class, none in a hand; and a free object
  overlaps no outstanding one (`free_apartA`), so a holder cannot
  reach the slab's own bookkeeping, which is the free objects' first
  words and nothing else.
* `count_ok`: with no CPU inside a body, `frames_taken[c]` times
  FRAME_SIZE is the class's size times its objects, free and held.
  Inside a body the invariant counts the frame being carved up to
  its mark (slab_list.lean, `Lists.cnt`).
* `lock_exclusive`: no two CPUs own the lock.
* `bad_dead`: no CPU is ever at the call of `slab_bad_free`.

Of the program with the lock's specification, `progA`, where a
section's own instructions are (the lock's two procedures are the
lock's, and bounded by its theorems):

* `free_returnsA`: a freed object returns to the class it came from,
  in four steps of its CPU.
* `section_boundedA`: a CPU that owns the lock gives it up within
  `SLAB_MAX = 25 + 7 * (FRAME_SIZE / SLAB_MIN)` of its own steps.
  The lock's holder also waits for the frame allocator's lock inside
  `frame_alloc`, which is one step here and FRAME_MAX and a wait
  there (concurrency/LOCKORDER).

What is not proved. That a frame goes back to the frame allocator:
the slab never returns one, so "only when every object in it is
free, exactly once" holds of no step. Anything of a caller that
frees what it does not hold: the model's callers do not (slab.lean).
The simulation onto the real `frame_alloc`. The x86-TSO form is
slab_tso.lean.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

namespace MemoryManagement.Slab
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat}

/-! ## What a run leaves alone -/

/-- A run ends somewhere, with every word that is not the slab's as
it was. -/
theorem Wp.exists {F : Nat → Prop} {post : Store → Cpu → Prop} :
    ∀ {m : Nat} {g : Store} {c : Cpu}, Wp F m g c post →
      ∃ g' c', post g' c' ∧ ∀ x i, regName x = false → g' x i = g x i
  | 0, g, c, h => ⟨g, c, h, fun _ _ _ => rfl⟩
  | m + 1, _, _, h => by
    obtain ⟨r, he, -, hw⟩ := h.succ
    obtain ⟨g', c', hp, hfr⟩ := Wp.exists hw
    exact ⟨g', c', hp, fun x i hx => (hfr x i hx).trans ((exec1_frame he).1 x i hx)⟩

/-- CPU `c` holds the object `o` of class `cl`: `slab_alloc` returned
it (its release is behind) and the `slab_free` that returns it has
not begun to write the lists. -/
def Outstanding (c : Cpu) (o cl : Nat) : Prop :=
  53 ≤ c.pc ∧ c.pc ≤ 76 ∧ c.l "o" = o ∧ o ≠ 0 ∧ c.l "c" = cl

theorem Outstanding.seen {c : Cpu} {o cl : Nat} (h : Outstanding c o cl) :
    ¬ critBody c.pc ∧ (view c).hold = o ∧ (view c).hc = cl ∧ o ≠ 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨by unfold critBody; omega, ?_, ?_, h4⟩
  · simp [view, h3]; omega
  · simp [view, h3, h4, h5]; omega

/-- A state the lists are in order in, whoever is inside a body: the
state itself, or the one the CPU inside a body reaches alone; the
views of the CPUs outside bodies and the frames' owners are the same
in both. -/
theorem Inv.settled {s : Sys n} (h : Inv s) :
    ∃ g' V', Stable g' V' ∧ (∀ c, ¬ critBody (s.cpu c).pc → V' c = view (s.cpu c)) ∧
      ∀ f, g' "fown" f = s.g "fown" f := by
  by_cases hq : ∀ j, ¬ critBody (s.cpu j).pc
  · exact ⟨s.g, views s, h.quiet hq, fun _ _ => rfl, fun _ => rfl⟩
  · obtain ⟨j, hj⟩ := Classical.not_forall.1 hq
    have hj' : critBody (s.cpu j).pc := Classical.not_not.1 hj
    obtain ⟨m, -, hw⟩ := h.run j hj'
    obtain ⟨g', cj, ⟨-, -, hS⟩, hfr⟩ := hw.exists
    refine ⟨g', _, hS, fun c hc => ?_, fun f => hfr _ _ (by decide)⟩
    have hcj : c ≠ j := fun e => hc (e ▸ hj')
    simp [upd_apply, hcj, views]

/-- An outstanding object is an object of its class, in a frame the
slab owns. -/
theorem Inv.held_obj {s : Sys n} (h : Inv s) {c : Fin n} {o cl : Nat}
    (ho : Outstanding (s.cpu c) o cl) :
    cl < 8 ∧ IsFrame (frameOf o) ∧ s.g "fown" (frameOf o) = 2 ∧ (o % 4096) % SZ cl = 0 ∧
      o % 4096 + SZ cl ≤ 4096 := by
  obtain ⟨hb, hh, hhc, h0⟩ := ho.seen
  obtain ⟨g', V', hS, hV, hown⟩ := h.settled
  have hobj := hS.held_obj c (by rw [hV c hb, hh]; exact h0)
  rw [hV c hb, hh, hhc] at hobj
  exact ⟨hobj.1, hobj.2.1, by rw [← hown]; exact hobj.2.2.1, hobj.2.2.2.2.1, hobj.2.2.2.2.2.1⟩

/-- Two outstanding objects do not overlap, whoever is inside a
section. -/
theorem Inv.apart {s : Sys n} (h : Inv s) {c c' : Fin n} (hcc : c ≠ c') {o cl o' cl' : Nat}
    (ho : Outstanding (s.cpu c) o cl) (ho' : Outstanding (s.cpu c') o' cl') :
    o + SZ cl ≤ o' ∨ o' + SZ cl' ≤ o := by
  obtain ⟨hb, hh, hhc, h0⟩ := ho.seen
  obtain ⟨hb', hh', hhc', h0'⟩ := ho'.seen
  obtain ⟨g', V', hS, hV, -⟩ := h.settled
  have hobj := hS.held_obj c (by rw [hV c hb, hh]; exact h0)
  have hobj' := hS.held_obj c' (by rw [hV c' hb', hh']; exact h0')
  have hne := hS.held_apart hcc (by rw [hV c hb, hh]; exact h0)
  rw [hV c hb, hh, hhc] at hobj
  rw [hV c' hb', hh', hhc'] at hobj'
  rw [hV c hb, hh, hV c' hb', hh'] at hne
  exact hobj.apart hobj' hne

/-! ## The theorems, of the program with the lock's specification -/

/-- No two outstanding objects overlap. -/
theorem objects_disjointA {s : Sys n} (h : Reach progA (init n) s) {c c' : Fin n} (hcc : c ≠ c')
    {o cl o' cl' : Nat} (ho : Outstanding (s.cpu c) o cl) (ho' : Outstanding (s.cpu c') o' cl') :
    o + SZ cl ≤ o' ∨ o' + SZ cl' ≤ o :=
  (inv_reach h).apart hcc ho ho'

/-- An outstanding object is storage of at least the size asked, of a
class the slab has, in a frame the slab owns, at a multiple of its
class's size and whole inside the frame. -/
theorem object_placedA {s : Sys n} (h : Reach progA (init n) s) {c : Fin n} {o cl : Nat}
    (ho : Outstanding (s.cpu c) o cl) :
    (s.cpu c).l "size" ≤ SZ cl ∧ cl < 8 ∧ IsFrame (frameOf o) ∧ s.g "fown" (frameOf o) = 2 ∧
      (o % 4096) % SZ cl = 0 ∧ o % 4096 + SZ cl ≤ 4096 := by
  have hi := inv_reach h
  obtain ⟨h1, h2, h3, h4, h5⟩ := ho
  have hfit := (hi.cpus c).2.2.2.2.2.2.2.2.2.1 ⟨h1, h2⟩ (by rw [h3]; exact h4)
  rw [h5] at hfit
  exact ⟨hfit, hi.held_obj ⟨h1, h2, h3, h4, h5⟩⟩

/-- With no CPU inside a body, the lists are in order: `Stable`. In
particular each class's free objects are a chain from its head with
no repeats, each an object of the class, none in a hand. -/
theorem lists_okA {s : Sys n} (h : Reach progA (init n) s) (hq : ∀ k, ¬ critBody (s.cpu k).pc) :
    Stable s.g (views s) :=
  (inv_reach h).quiet hq

/-- A free object and an outstanding one do not overlap: no client
can reach the slab's links. -/
theorem free_apartA {s : Sys n} {Lf : Nat → List Nat} (hL : Lists s.g (views s) Lf) {c : Fin n}
    {o cl a cl' : Nat}
    (ho : Outstanding (s.cpu c) o cl) (hcl' : cl' < 8) (ha : a ∈ Lf cl') :
    o + SZ cl ≤ a ∨ a + SZ cl' ≤ o := by
  obtain ⟨-, hh, hhc, h0⟩ := ho.seen
  have hobj := hL.held c (by show (view (s.cpu c)).hold ≠ 0; rw [hh]; exact h0)
  have hnl := hL.heldNL c cl' hcl' (by show (view (s.cpu c)).hold ≠ 0; rw [hh]; exact h0)
  have e1 : (views s c).hold = o := hh
  have e2 : (views s c).hc = cl := hhc
  rw [e1, e2] at hobj
  rw [e1] at hnl
  exact hobj.apart (hL.obj cl' hcl' a ha) (fun e => hnl (e ▸ ha))

/-- No two CPUs own the lock at once. -/
theorem lock_exclusiveA {s : Sys n} (h : Reach progA (init n) s) {i j : Fin n} (hij : i ≠ j) :
    ¬ (holdsL (s.cpu i) ∧ holdsL (s.cpu j)) :=
  fun hh => (inv_reach h).lock.mutex (inv_reach h).ids hij hh.1 hh.2

/-- No CPU is ever at a bad path: the free of a pointer outside a slab
frame (75, 76), nor the test's free of a null pointer (60, 61). -/
theorem bad_deadA {s : Sys n} (h : Reach progA (init n) s) (k : Fin n) :
    (s.cpu k).pc ≠ 60 ∧ (s.cpu k).pc ≠ 61 ∧ (s.cpu k).pc ≠ 75 ∧ (s.cpu k).pc ≠ 76 := by
  have hd := (inv_reach h).cpus k
  unfold CpuOK at hd
  have := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨fun e => this (by omega), fun e => this (by omega), fun e => this (by omega),
    fun e => this (by omega)⟩

/-- A freed object returns to the class it was allocated from: a CPU
past `slab_free`'s check of the frame's owner reaches its release by
four steps of its own, touching no object in another's hand, with the
object the head of the list of the class `slab_alloc` computed for
it, and the lists in order. -/
theorem free_returnsA {s : Sys n} (h : Reach progA (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 74) :
    Wp (Others (views s) k) 4 s.g { s.cpu k with pc := 77 }
      (fun g' c' => Post (views s) k g' c' ∧ g' "fl" ((s.cpu k).l "c") = (s.cpu k).l "p") := by
  have hi := inv_reach h
  have ho := (hi.cpus k).onz (by omega)
  have hpo := (hi.cpus k).po (by omega)
  have hfp := (hi.cpus k).fp (by omega)
  have hl1 := (hi.cpus k).l1 (by omega)
  have hL : holdsL (s.cpu k) := by simp [holdsL, hp]
  have hS : Stable s.g (views s) := hi.quiet fun j => by
    by_cases hj : j = k
    · subst hj; simp [critBody, hp]
    · exact fun hbj => hi.lock.mutex hi.ids hj (critBody_holds hbj) hL
  have e : views s k = ⟨(s.cpu k).l "p", (s.cpu k).l "c", 0, 0, none⟩ := by
    simp [views, view, hp, hpo, ho]
  exact free_run k (c := { s.cpu k with pc := 77 }) (cl := (s.cpu k).l "c") rfl
    (by rw [← e, upd_self']; exact hS) (by rw [hpo]; exact ho) hfp
    (fun j hj => (hi.alone hL j hj).1) hl1

/-! ## The section bound -/

/-- The bound on a section, in model steps: the slab lock class's
(concurrency/LOCKORDER). Seven steps for each object carved from a
frame, FRAME_SIZE / SLAB_MIN of them at most, ten around the carve,
fourteen before it and the release. -/
def SLAB_MAX : Nat := 25 + 7 * 256

/-- Running CPU `k` alone for the choices `vs`. -/
def runK (k : Fin n) : Sys n → List Nat → Sys n
  | s, [] => s
  | s, v :: vs => runK k (step progA s k v) vs

/-- `k` owns the lock at every state the run passes through, the
start included and the end excluded. -/
def allIn (k : Fin n) : Sys n → List Nat → Prop
  | _, [] => True
  | s, v :: vs => holdsL (s.cpu k) ∧ allIn k (step progA s k v) vs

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
      | cons v' vs' => exact hin.2.1
    cases m with
    | zero => exact absurd hnext (rel_leaves v hi hw)
    | succ m =>
      obtain ⟨r, he, -, hw'⟩ := hw.succ
      have hb := exec1_body he
      have hi' := hi.bodyStep k v hb
      have hw2 : Wp (Others (views (step progA s k v)) k) m (step progA s k v).g
          ((step progA s k v).cpu k) (fun _ c' => relPc c'.pc) := by
        rw [exec1_step he v, views_upd, Others_upd]; simpa using hw'
      have := run_len vs (step progA s k v) m hi' hw2 hin.2 (by simpa [runK] using hend)
      simp only [List.length_cons]; omega

/-- The instructions of a section before its body, ranked by how many
are left. -/
def headRank (pc : Nat) : Nat :=
  if 21 ≤ pc ∧ pc ≤ 34 then 35 - pc else if 69 ≤ pc ∧ pc ≤ 74 then 75 - pc else 0

/-- A step of the lock's owner before a body: on through the head,
into a body, or out by the release that gives up. -/
theorem head_step {s : Sys n} {k : Fin n} (v : Nat) (h : Inv s) (hL : holdsL (s.cpu k))
    (hb : ¬ critBody (s.cpu k).pc) (hr : ¬ relPc (s.cpu k).pc) :
    ¬ holdsL ((step progA s k v).cpu k) ∨ critBody ((step progA s k v).cpu k).pc ∨
      (¬ critBody ((step progA s k v).cpu k).pc ∧ ¬ relPc ((step progA s k v).cpu k).pc ∧
        headRank ((step progA s k v).cpu k).pc < headRank (s.cpu k).pc) := by
  have hd := (h.cpus k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hd75 : (s.cpu k).pc ≠ 75 := fun e => hd (by omega)
  have hd76 : (s.cpu k).pc ≠ 76 := fun e => hd (by omega)
  have hd71 : (s.cpu k).pc ≠ 71 := fun e => hd (by omega)
  have hd23 : (s.cpu k).pc ≠ 23 := fun e => hd (by omega)
  have hl1 : (s.cpu k).pc = 34 → (s.cpu k).l "l" = 1 := fun e => (h.cpus k).l1 (by omega)
  unfold holdsL critBody relPc at *
  have hpc : (s.cpu k).pc = 21 ∨ (s.cpu k).pc = 22 ∨ (s.cpu k).pc = 25 ∨ (s.cpu k).pc = 26 ∨
      (s.cpu k).pc = 27 ∨ (s.cpu k).pc = 28 ∨ (s.cpu k).pc = 29 ∨ (s.cpu k).pc = 30 ∨
      (s.cpu k).pc = 31 ∨ (s.cpu k).pc = 32 ∨ (s.cpu k).pc = 33 ∨ (s.cpu k).pc = 34 ∨
      (s.cpu k).pc = 69 ∨ (s.cpu k).pc = 70 ∨ (s.cpu k).pc = 73 ∨ (s.cpu k).pc = 74 := by
    omega
  rcases hpc with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · simp [step, hp, execInstr, headRank]; split <;> simp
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
  · simp [step, hp, execInstr, headRank, Expr.eval, Ref.eval, Ref.at, hl1 hp]
  · simp [step, hp, execInstr, headRank]; split <;> simp
  · simp [step, hp, execInstr, headRank]
  · simp [step, hp, execInstr, headRank]
  · simp [step, hp, execInstr, headRank]; split <;> simp

/-- The run from a head of rank at most `r`. -/
theorem head_len {k : Fin n} : ∀ (r : Nat) (vs : List Nat) (s : Sys n), Inv s →
    ¬ critBody (s.cpu k).pc → ¬ relPc (s.cpu k).pc → headRank (s.cpu k).pc ≤ r → allIn k s vs →
    holdsL ((runK k s vs).cpu k) → vs.length ≤ r + BODY_MAX + 1
  | _, [], _, _, _, _, _, _, _ => Nat.zero_le _
  | r, v :: vs, s, hi, hb, hr, hrk, hin, hend => by
    have hnext : holdsL ((step progA s k v).cpu k) := by
      cases vs with
      | nil => simpa [runK] using hend
      | cons v' vs' => exact hin.2.1
    have hi' := inv_step s k v hi
    rcases head_step v hi hin.1 hb hr with h1 | h1 | ⟨h1, h2, h3⟩
    · exact absurd hnext h1
    · obtain ⟨m, hm, hw⟩ := hi'.run k h1
      have := run_len vs (step progA s k v) m hi' (Wp.mono (fun _ _ hp => hp.1) hw) hin.2
        (by simpa [runK] using hend)
      simp only [List.length_cons]; omega
    · cases r with
      | zero => omega
      | succ r =>
        have := head_len r vs (step progA s k v) hi' h1 h2 (by omega) hin.2
          (by simpa [runK] using hend)
        simp only [List.length_cons]; omega

/-- A CPU that owns the lock gives it up within `SLAB_MAX` of its own
steps: a run of `k` alone through which it owns the lock is that
short. -/
theorem section_boundedA {s : Sys n} (h : Reach progA (init n) s) (k : Fin n) (vs : List Nat)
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
      · have hrk : headRank (s.cpu k).pc ≤ 14 := by unfold headRank; split <;> (try split) <;> omega
        have := head_len 14 (v :: vs) s hi hb hr hrk hin hend
        unfold SLAB_MAX; unfold BODY_MAX at this; omega

/-! ## The theorems, read off the program with the real lock -/

/-- The pc map of the whole concrete program: the slab's own
instructions shift by the bodies' sizes, the bodies by their maps
(concurrency/adaptive_spec.lean). Concrete 17..54 and 157..194 are
`acquire`, 64..95, 114..145 and 203..234 are `release`. -/
def phiTable : List Nat :=
  (List.range 17) ++ acquireMap.map (· + 17) ++ (List.range 9).map (· + 25) ++
  releaseMap.map (· + 34) ++ (List.range 18).map (· + 35) ++ releaseMap.map (· + 53) ++
  (List.range 11).map (· + 54) ++ acquireMap.map (· + 65) ++ (List.range 8).map (· + 73) ++
  releaseMap.map (· + 81) ++ (List.range 9).map (· + 82)

def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "owner" || w == "fl" || w == "taken" ||
                      w == "onext" || w == "fown" || w == "faux"
    keepL := fun x => x == "l" || x == "me" || x == "self" || x == "old" || x == "op" ||
                      x == "size" || x == "o" || x == "c" || x == "sz" || x == "f" || x == "ow" ||
                      x == "base" || x == "off" || x == "h" || x == "nt" || x == "x" || x == "p" ||
                      x == "ef" || x == "eo"
    φ := fun p => phiTable.getD p 91 }

theorem respects_ok : respects rmap progA = true := by decide
set_option maxRecDepth 100000 in
theorem sim_ok : simOK rmap progC progA = true := by decide

/-- A concrete CPU's roles, read through the pc map. -/
abbrev absCpu (c : Cpu) : Cpu := rmap.abs c

theorem outstanding_proj (c : Cpu) (o cl : Nat) :
    Outstanding (rmap.proj c) o cl ↔ Outstanding c o cl := by
  simp [Outstanding, RMap.proj, RMap.locals, rmap]
theorem holdsL_proj (c : Cpu) : holdsL (rmap.proj c) ↔ holdsL c := by
  simp [holdsL, RMap.proj, RMap.locals, rmap]
theorem view_proj (c : Cpu) : view (rmap.proj c) = view c := by
  simp [view, RMap.proj, RMap.locals, rmap]

/-- No object is handed out twice: no two outstanding objects
overlap. An object is outstanding from the release that ends the
`slab_alloc` that returned it to the last instruction before the
`slab_free` that returns it writes the lists. -/
theorem objects_disjoint {s : Sys n} (h : Reach progC (init n) s) {c c' : Fin n} (hcc : c ≠ c')
    {o cl o' cl' : Nat} (ho : Outstanding (absCpu (s.cpu c)) o cl)
    (ho' : Outstanding (absCpu (s.cpu c')) o' cl') : o + SZ cl ≤ o' ∨ o' + SZ cl' ≤ o := by
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok rfl h
  have hcpu : ∀ c, rmap.abs (s.cpu c) = rmap.proj (s'.cpu c) := fun c =>
    congrArg (fun t => t.cpu c) he
  refine objects_disjointA hr hcc ((outstanding_proj _ _ _).1 ?_) ((outstanding_proj _ _ _).1 ?_)
  · rw [← hcpu]; exact ho
  · rw [← hcpu]; exact ho'

/-- An outstanding object is storage of at least the size asked, of
one of the eight classes, in a frame whose owner word is the slab's,
at a multiple of its class's size from the frame's start (so aligned
to it) and whole inside the frame. -/
theorem object_placed {s : Sys n} (h : Reach progC (init n) s) {c : Fin n} {o cl : Nat}
    (ho : Outstanding (absCpu (s.cpu c)) o cl) :
    (s.cpu c).l "size" ≤ SZ cl ∧ cl < 8 ∧ IsFrame (frameOf o) ∧ s.g "fown" (frameOf o) = 2 ∧
      (o % 4096) % SZ cl = 0 ∧ o % 4096 + SZ cl ≤ 4096 := by
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok rfl h
  have hcpu : rmap.abs (s.cpu c) = rmap.proj (s'.cpu c) := congrArg (fun t => t.cpu c) he
  have := object_placedA hr (c := c) ((outstanding_proj _ _ _).1 (by rw [← hcpu]; exact ho))
  rw [refines_local rmap he c (x := "size") (by decide), refines_word rmap he (w := "fown") (by decide)]
  exact this

/-- With no CPU inside a body, the lists are in order (`Stable`): each
class's free objects are a chain from its head with no repeats, each
an object of the class in a frame the slab owns, none in a hand; and
no free object overlaps an outstanding one (`free_apartA`). -/
theorem lists_ok {s : Sys n} (h : Reach progC (init n) s)
    (hq : ∀ k, ¬ critBody (absCpu (s.cpu k)).pc) :
    Stable s.g (fun c => view (absCpu (s.cpu c))) := by
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok rfl h
  have hcpu : ∀ c, rmap.abs (s.cpu c) = rmap.proj (s'.cpu c) := fun c =>
    congrArg (fun t => t.cpu c) he
  have hV : (fun c => view (absCpu (s.cpu c))) = views s' := by
    funext c; show view (rmap.abs (s.cpu c)) = view (s'.cpu c); rw [hcpu c, view_proj]
  have hS := lists_okA hr (fun k => by
    have := hq k; rw [show absCpu (s.cpu k) = rmap.proj (s'.cpu k) from hcpu k] at this
    simpa [RMap.proj] using this)
  rw [hV]
  exact hS.congr (fun c => refines_word rmap he (w := "fl") (by decide) c)
    (fun o _ => refines_word rmap he (w := "onext") (by decide) o)
    (fun f hf => by rw [refines_word rmap he (w := "fown") (by decide) f]; exact hf)
    (fun f _ => refines_word rmap he (w := "faux") (by decide) f)
    (fun c => refines_word rmap he (w := "taken") (by decide) c)

/-- The count agrees with the lists: with no CPU inside a body, the
bytes of the frames taken for a class are exactly its objects, the
free ones on its list and the ones in hands. `frames_taken[c] *
FRAME_SIZE = SZ c * (free + held)`. -/
theorem count_ok {s : Sys n} (h : Reach progC (init n) s)
    (hq : ∀ k, ¬ critBody (absCpu (s.cpu k)).pc) :
    ∃ Lf, Lists s.g (fun c => view (absCpu (s.cpu c))) Lf ∧ ∀ c, c < 8 →
      s.g "taken" c * 4096 =
        SZ c * ((Lf c).length + vsum (fun c => view (absCpu (s.cpu c))) (heldOf c)) := by
  obtain ⟨Lf, hL⟩ := lists_ok h hq
  exact ⟨Lf, hL, fun c hc => hL.count (fun _ => rfl) hc⟩

/-- No two CPUs own the slab's lock at once. -/
theorem lock_exclusive {s : Sys n} (h : Reach progC (init n) s) {i j : Fin n} (hij : i ≠ j) :
    ¬ (holdsL (absCpu (s.cpu i)) ∧ holdsL (absCpu (s.cpu j))) := by
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok rfl h
  have hcpu : ∀ c, rmap.abs (s.cpu c) = rmap.proj (s'.cpu c) := fun c =>
    congrArg (fun t => t.cpu c) he
  intro hh
  refine lock_exclusiveA hr hij ⟨(holdsL_proj _).1 ?_, (holdsL_proj _).1 ?_⟩
  · rw [← hcpu]; exact hh.1
  · rw [← hcpu]; exact hh.2

/-- The bad path is dead: no CPU is ever at the call of
`slab_bad_free` (197 of the concrete program), the free of a pointer
outside a slab frame. -/
theorem bad_dead {s : Sys n} (h : Reach progC (init n) s) (k : Fin n) : (s.cpu k).pc ≠ 197 := by
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok rfl h
  intro e
  have hpc := refines_pc rmap he k
  rw [e] at hpc
  have h75 : rmap.φ 197 = 75 := by decide
  exact (bad_deadA hr k).2.2.1 (by rw [← hpc, h75])

theorem bad_is_prim : progC[197]? = some (.prim "slab_bad_free") := by decide

/-- info: 'MemoryManagement.Slab.objects_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms objects_disjoint

/-- info: 'MemoryManagement.Slab.object_placed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms object_placed

/-- info: 'MemoryManagement.Slab.lists_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lists_ok

/-- info: 'MemoryManagement.Slab.count_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count_ok

/-- info: 'MemoryManagement.Slab.lock_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lock_exclusive

/-- info: 'MemoryManagement.Slab.bad_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bad_dead

/-- info: 'MemoryManagement.Slab.free_returnsA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms free_returnsA

/-- info: 'MemoryManagement.Slab.section_boundedA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms section_boundedA

end MemoryManagement.Slab
