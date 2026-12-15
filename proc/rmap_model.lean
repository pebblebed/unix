-- Copyright 2026 Pebblebed Management Company, LLC.
import Std

set_option warningAsError true
namespace Rmap

/- One object page and one cache allocation lifetime. Each occurrence
   stands for a distinct (mm, VA) reverse link covering this page.
   The list can be permuted for selection. A PTE includes its TLB
   debt until shootdown returns. Copies count private PTE references,
   including shares between relatives. A building link owns
   provisional child references through publication or rollback.
   Project away reservations before the first reference. -/
inductive Entry where
  | absent | cached | copy
  deriving DecidableEq

structure Link where
  mm : Nat
  entry : Entry
  seen : Bool := false

inductive Phase where
  | live | sweep | retired
  deriving DecidableEq

structure State where
  phase : Phase := .live
  links : List Link := []
  building : List Link := []
  pins : Nat := 0
  frames : Nat := 1
  copies : Nat := 0
  nodes : Nat := 0

open Entry Phase

def count (e x : Entry) : Nat := if e = x then 1 else 0

def owners (e : Entry) (xs : List Link) :=
  (xs.map fun x => count e x.entry).sum

def Balanced (s : State) : Prop :=
  s.frames = (if s.phase = retired then 0 else 1) +
    s.pins + owners cached s.links + owners cached s.building ∧
  s.copies = owners copy s.links + owners copy s.building ∧
  s.nodes = s.links.length + s.building.length + s.pins +
    (if s.phase = sweep then 1 else 0)

def Safe (s : State) : Prop :=
  ∀ x ∈ s.links, (x.seen = true ∨ s.phase = retired) →
    x.entry = absent

/- A pin bundles the fault's frame and snapshot vnode. Finish releases
   the detached cache reference even if stale attempts still have pins.
   After retirement project later mappings away from this lifetime. -/
inductive Step : State → State → Prop where
  | select (s : State) (ys) (h : s.links.Perm ys) :
      Step s { s with links := ys }
  | register (s : State) (m) :
      Step s { s with links := ⟨m, absent, false⟩ :: s.links,
                      nodes := s.nodes + 1 }
  | splitLink (s : State) (x : Link) (xs) (l : s.links = x :: xs) :
      Step s { s with links := {x with seen := false} :: xs }
  | pin (s : State) (h : s.phase = live) :
      Step s { s with pins := s.pins + 1, frames := s.frames + 1,
                      nodes := s.nodes + 1 }
  | lose (s : State) (h : 0 < s.pins) :
      Step s { s with pins := s.pins - 1, frames := s.frames - 1,
                      nodes := s.nodes - 1 }
  | install (s : State) (m xs) (h : s.phase = live)
      (p : 0 < s.pins) (l : s.links = ⟨m, absent, false⟩ :: xs) :
      Step s { s with links := ⟨m, cached, false⟩ :: xs,
                      pins := s.pins - 1, nodes := s.nodes - 1 }
  | fork (s : State) (x child) (h : s.phase = live)
      (l : x ∈ s.links) :
      Step s { s with building := ⟨child, x.entry, false⟩ :: s.building,
                      frames := s.frames + count cached x.entry,
                      copies := s.copies + count copy x.entry,
                      nodes := s.nodes + 1 }
  | publish (s : State) (x : Link) (xs) (l : s.building = x :: xs) :
      Step s { s with building := xs, links := x :: s.links }
  | abort (s : State) (x : Link) (xs) (l : s.building = x :: xs) :
      Step s { s with building := xs, nodes := s.nodes - 1,
                      frames := s.frames - count cached x.entry,
                      copies := s.copies - count copy x.entry }
  | cow (s : State) (m xs) (l : s.links = ⟨m, cached, false⟩ :: xs) :
      Step s { s with links := ⟨m, copy, false⟩ :: xs,
                      frames := s.frames - 1, copies := s.copies + 1 }
  | detach (s : State) (h : s.phase = live) (idle : s.building = []) :
      Step s { s with phase := sweep, nodes := s.nodes + 1 }
  | revoke (s : State) (x : Link) (xs) (h : s.phase = sweep)
      (l : s.links = x :: xs) :
      Step s { s with links := ⟨x.mm, absent, true⟩ :: xs,
                      frames := s.frames - count cached x.entry,
                      copies := s.copies - count copy x.entry }
  | unlink (s : State) (x : Link) (xs) (l : s.links = x :: xs) :
      Step s { s with links := xs, nodes := s.nodes - 1,
                      frames := s.frames - count cached x.entry,
                      copies := s.copies - count copy x.entry }
  | finish (s : State) (h : s.phase = sweep)
      (done : ∀ x ∈ s.links, x.seen = true) :
      Step s { s with phase := retired, frames := s.frames - 1,
                      nodes := s.nodes - 1 }

inductive Reach : State → Prop where
  | init : Reach {}
  | next {s t : State} : Reach s → Step s t → Reach t

private theorem perm_sum {xs ys : List Nat} (h : xs.Perm ys) :
    xs.sum = ys.sum := by
  induction h <;> simp_all <;> omega

theorem conservation {s : State} (r : Reach s) : Balanced s := by
  induction r with
  | init => simp [Balanced, owners]
  | next _ step ih =>
    unfold Balanced at *
    cases step with
    | select ys h =>
      rename_i s _
      have eq (e) : owners e s.links = owners e ys :=
        perm_sum (h.map (fun x => count e x.entry))
      simpa only [eq, h.length_eq] using ih
    | _ =>
      simp_all [owners, count] <;> omega

theorem fork_gate {s : State} (r : Reach s) :
    (s.phase ≠ live → s.building = []) ∧
    (∀ x ∈ s.building, x.seen = false) := by
  induction r with
  | init => simp
  | next _ step ih => cases step <;> simp_all <;> grind

theorem coverage {s : State} (r : Reach s) : Safe s := by
  induction r with
  | init => simp [Safe]
  | next prev step ih =>
    have gate := fork_gate prev
    unfold Safe at *
    cases step with
    | select ys h => simpa only [h.mem_iff] using ih
    | finish h done => exact fun x hx _ => ih x hx (.inl (done x hx))
    | _ => simp_all <;> grind

theorem swept {s : State} (r : Reach s) (h : s.phase = retired) :
    (∀ x ∈ s.links, x.entry = absent) ∧
    s.frames = s.pins ∧ s.copies = 0 := by
  have empty := fun x hx => coverage r x hx (.inr h)
  have zero (e : Entry) (ne : e ≠ absent) : owners e s.links = 0 := by
    unfold owners
    have eq : (s.links.map fun x => count e x.entry) =
        s.links.map (fun _ => (0 : Nat)) :=
      List.map_congr_left fun x hx => by simp [empty x hx, count, ne]
    rw [eq]
    induction s.links <;> simp_all
  have idle := (fork_gate r).1 (by simp [h])
  have none (e) : owners e s.building = 0 := by simp [idle, owners]
  refine ⟨empty, ?_⟩
  simpa [h, none, zero cached (by decide), zero copy (by decide)] using
    And.intro (conservation r).1 (conservation r).2.1

theorem no_new_alias {s t : State} (r : Reach s) (st : Step s t) (h : s.phase ≠ live) :
    owners cached t.links ≤ owners cached s.links := by
  have idle := (fork_gate r).1 h
  cases st with
  | select ys perm =>
    exact Nat.le_of_eq (perm_sum (perm.map (fun (x : Link) => count cached x.entry))).symm
  | _ => simp_all [owners, count] <;> omega

theorem last_drop {s : State} (r : Reach s) (h : s.frames = 0) :
    s.phase = retired ∧ s.pins = 0 ∧ ∀ x ∈ s.links, x.entry = absent := by
  have eq := (conservation r).1
  have done : s.phase = retired := by
    cases hp : s.phase <;> simp [hp, h] at eq ⊢ <;> omega
  exact ⟨done, (swept r done).2.1.symm.trans h, (swept r done).1⟩

theorem closed {s t : State} (st : Step s t) (h : s.phase ≠ live) :
    t.phase ≠ live ∧ t.pins ≤ s.pins ∧
    (s.phase = retired → t.phase = retired) := by
  cases st <;> simp_all

/- Same apparent mapping after shrink and regrowth. A snapshot
   must still belong to the current cache generation. -/
def accepts (saved current : Nat) (invalidating : Bool) : Bool :=
  !invalidating && saved == current

theorem stale_fill (saved current : Nat) (busy : Bool)
    (stale : busy = true ∨ saved < current) :
    accepts saved current busy = false := by
  unfold accepts
  grind

/- Project one mm allocation. Weak lookups under the object lock
   see a link or nothing. A successful CAS transfers protection
   from the lock to a walker reference before unlock. -/
structure Mm where
  refs : Nat
  walkers : Nat
  links : Nat
  freed : Bool

def tryGet (m : Mm) : Option Mm :=
  if m.refs = 0 then none else
    some {m with refs := m.refs + 1, walkers := m.walkers + 1}

inductive Life : Mm → Prop where
  | alloc : Life ⟨1, 0, 0, false⟩
  | link {m : Mm} (r : Life m) (h : m.refs > 0) :
      Life {m with links := m.links + 1}
  | unlink {m : Mm} (r : Life m) (h : m.links > 0) :
      Life {m with links := m.links - 1}
  | get {m n : Mm} (r : Life m) (h : m.links > 0) (ok : tryGet m = some n) :
      Life n
  | put {m : Mm} (r : Life m) (h : m.refs > m.walkers) :
      Life {m with refs := m.refs - 1}
  | release {m : Mm} (r : Life m) (h : m.walkers > 0) :
      Life {m with refs := m.refs - 1, walkers := m.walkers - 1}
  | free {m : Mm} (r : Life m) (h : m.refs = 0) (u : m.links = 0)
      (a : m.freed = false) : Life {m with freed := true}

theorem no_resurrection (m : Mm) (h : m.refs = 0) : tryGet m = none := by
  simp [tryGet, h]

theorem lifetime {m : Mm} (r : Life m) :
    m.walkers ≤ m.refs ∧
    (m.freed = true → m.refs = 0 ∧ m.links = 0) := by
  induction r with
  | get _ _ ok ih =>
    simp [tryGet] at ok
    grind
  | _ => simp_all <;> grind

theorem walk_safe {m : Mm} (r : Life m) (h : m.links > 0 ∨ m.walkers > 0) :
    m.freed = false := by
  have := lifetime r
  grind

/- Each list is the stack at an acquisition, outermost first.
   Pop to empty between disjoint critical sections. -/
inductive Lock where
  | mm | node | space | frame | sleepq
  deriving DecidableEq
open Lock

def rank : Lock → Nat
  | mm => 0
  | node => 1
  | space => 2
  | frame => 3
  | sleepq => 4

def truncate : List (List Lock) :=
  [[node, frame], [node], [mm, space, frame], [mm, node], [node]]
def fault : List (List Lock) :=
  [[mm, space, frame], [node, frame], [mm, node, space, frame]]
def futex (priv : Bool) : List (List Lock) :=
  if priv then [[sleepq]] else [[mm], [sleepq]]

def Ordered (xs : List (List Lock)) :=
  xs.all fun stack => decide (stack.Pairwise (fun a b => rank a < rank b))

theorem lock_order :
    Ordered truncate = true ∧ Ordered fault = true ∧
    (∀ p, Ordered (futex p) = true ∧
      ∀ stack ∈ futex p, sleepq ∈ stack → mm ∉ stack) := by
  refine ⟨by decide, by decide, ?_⟩
  intro p
  cases p <;> constructor <;> first | decide | simp [futex]

theorem no_inversion :
    (∀ stack ∈ truncate, ¬∃ a b c, stack =
      a ++ [node] ++ b ++ [mm] ++ c) ∧
    (∀ stack ∈ fault, ¬∃ a b c, stack =
      a ++ [space] ++ b ++ [node] ++ c) := by
  have check (xs : List (List Lock)) (h : Ordered xs = true)
      (x y : Lock) (bad : rank y ≤ rank x) :
      ∀ stack ∈ xs, ¬∃ a b c, stack =
        a ++ [x] ++ b ++ [y] ++ c := by
    intro stack mem witness
    obtain ⟨a,b,c,rfl⟩ := witness
    have pair := List.all_eq_true.mp h _ mem
    simp [List.pairwise_append] at pair
    grind
  exact ⟨check _ lock_order.1 _ _ (by decide),
    check _ lock_order.2.1 _ _ (by decide)⟩

/- Object numbers use the odd namespace. Space pointers are even.
   va is the start of the run, off is in bytes. -/
structure Mapping where
  spaceId : Nat
  obj : Nat
  va : Nat
  off : Nat
  shared : Bool

def key (v : Mapping) (priv : Bool) (addr : Nat) : Nat × Nat :=
  if priv || !v.shared then (v.spaceId, addr)
  else (2 * v.obj + 1, v.off + (addr - v.va))

theorem shared_key (a b : Mapping) (x y : Nat)
    (ha : a.shared = true) (hb : b.shared = true)
    (obj : a.obj = b.obj)
    (off : a.off + (x - a.va) = b.off + (y - b.va)) :
    key a false x = key b false y := by
  simp [key, ha, hb, obj, off]

theorem private_key (a b : Mapping) (x y : Nat) (p : Bool)
    (mode : p = true ∨ (a.shared = false ∧ b.shared = false))
    (diff : a.spaceId ≠ b.spaceId) : key a p x ≠ key b p y := by
  rcases mode with h | ⟨h, k⟩ <;> simp_all [key]

theorem no_aba (a b : Mapping) (x y : Nat)
    (ha : a.shared = true) (hb : b.shared = true)
    (fresh : a.obj ≠ b.obj) : key a false x ≠ key b false y := by
  simp [key, ha, hb]
  omega


theorem namespaces (a b : Mapping) (x y : Nat)
    (ha : a.shared = true) (aligned : b.spaceId % 2 = 0) :
    key a false x ≠ key b true y := by
  simp [key, ha]
  omega

end Rmap
/-- info: 'Rmap.conservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rmap.conservation
/-- info: 'Rmap.fork_gate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rmap.fork_gate
/-- info: 'Rmap.coverage' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rmap.coverage
/-- info: 'Rmap.swept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rmap.swept
/-- info: 'Rmap.no_new_alias' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rmap.no_new_alias
/-- info: 'Rmap.last_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rmap.last_drop
/-- info: 'Rmap.closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rmap.closed
/-- info: 'Rmap.stale_fill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rmap.stale_fill
/-- info: 'Rmap.no_resurrection' depends on axioms: [propext] -/
#guard_msgs in #print axioms Rmap.no_resurrection
/-- info: 'Rmap.lifetime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rmap.lifetime
/-- info: 'Rmap.walk_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rmap.walk_safe
/-- info: 'Rmap.lock_order' depends on axioms: [propext] -/
#guard_msgs in #print axioms Rmap.lock_order
/-- info: 'Rmap.no_inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rmap.no_inversion
/-- info: 'Rmap.shared_key' depends on axioms: [propext] -/
#guard_msgs in #print axioms Rmap.shared_key
/-- info: 'Rmap.private_key' depends on axioms: [propext] -/
#guard_msgs in #print axioms Rmap.private_key
/-- info: 'Rmap.no_aba' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rmap.no_aba
/-- info: 'Rmap.namespaces' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rmap.namespaces
