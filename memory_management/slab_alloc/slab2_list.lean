-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Sem
import model.Chain

/-!
# memory_management/slab_alloc/slab2_list.lean

The lists of the slab with per-frame state (slab2.lean), and one
lemma for each thing a section does to them. No program here: memory,
a view of each CPU, and what `Stable` says of the two.

A frame is its address, a nonzero multiple of FRAME_SIZE; an object
of class `c` in frame `f` is `f + i * SZ c` for an `i` below the
frame's `NO c` objects (`Slot`). A frame the slab holds (`SF`: its
owner word the slab's, its class below 8, no CPU still carving it)
has its free objects on a chain from `mhead` without repeats, each a
slot of the frame, and `minuse` is the rest of its slots (`FrOK`).
A class's list is the frames of the class that have a free object,
doubly linked from `pl` (`DLs`).

A view is what the lists read of a CPU: the object in its hand and
its class (`hold`, `hc`), the frame it has taken from the frame allocator and not yet
carved (`grow`), the head of a class's list it has just read (`top`)
and the frame whose owner word it has just read as the slab's
(`own`).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

namespace MemoryManagement.Slab2
open Model

/-- What the lists read of a CPU. -/
structure View where
  hold : Nat
  hc : Nat
  grow : Nat
  top : Option (Nat × Nat)
  own : Nat

/-- A CPU that holds nothing. -/
def View.idle : View := ⟨0, 0, 0, none, 0⟩

/-! ## Sizes and slots -/

/-- The size of class `c`'s objects: 16, 32, ..., 2048. -/
def SZ (c : Nat) : Nat := 16 * 2 ^ c
/-- The objects of a frame of class `c`: 256, 128, ..., 2. -/
def NO (c : Nat) : Nat := 256 / 2 ^ c

theorem SZ_zero : SZ 0 = 16 := rfl
theorem SZ_succ (c : Nat) : SZ (c + 1) = SZ c + SZ c := by
  simp only [SZ, Nat.pow_succ]; omega

theorem SZ_cases {c : Nat} (h : c < 8) :
    (c = 0 ∧ SZ c = 16 ∧ NO c = 256) ∨ (c = 1 ∧ SZ c = 32 ∧ NO c = 128) ∨
    (c = 2 ∧ SZ c = 64 ∧ NO c = 64) ∨ (c = 3 ∧ SZ c = 128 ∧ NO c = 32) ∨
    (c = 4 ∧ SZ c = 256 ∧ NO c = 16) ∨ (c = 5 ∧ SZ c = 512 ∧ NO c = 8) ∨
    (c = 6 ∧ SZ c = 1024 ∧ NO c = 4) ∨ (c = 7 ∧ SZ c = 2048 ∧ NO c = 2) := by
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [SZ, NO]

/-- A frame, by its address: a nonzero multiple of FRAME_SIZE. -/
def IsFrame (f : Nat) : Prop := f ≠ 0 ∧ f % 4096 = 0
/-- The frame an address lies in. -/
def frameOf (o : Nat) : Nat := o - o % 4096

/-- `o` is an object of a frame `f` of class `c`. -/
def Slot (c f o : Nat) : Prop := ∃ i, i < NO c ∧ o = f + i * SZ c

theorem Slot.bounds {c f o : Nat} (hc : c < 8) (h : Slot c f o) :
    f ≤ o ∧ o + SZ c ≤ f + 4096 ∧ (o - f) % SZ c = 0 := by
  obtain ⟨i, hi, rfl⟩ := h
  rcases SZ_cases hc with ⟨-, e, e'⟩ | ⟨-, e, e'⟩ | ⟨-, e, e'⟩ | ⟨-, e, e'⟩ | ⟨-, e, e'⟩ |
    ⟨-, e, e'⟩ | ⟨-, e, e'⟩ | ⟨-, e, e'⟩ <;> rw [e] <;> rw [e'] at hi <;> omega

theorem Slot.frame {c f o : Nat} (hc : c < 8) (hf : IsFrame f) (h : Slot c f o) :
    frameOf o = f := by
  have := h.bounds hc
  have := SZ_cases hc
  unfold frameOf; unfold IsFrame at hf; omega

theorem Slot.ne_zero {c f o : Nat} (hc : c < 8) (hf : IsFrame f) (h : Slot c f o) : o ≠ 0 := by
  have := h.bounds hc; unfold IsFrame at hf; omega

/-- An address inside a frame at a multiple of the class's size is a
slot: what slab_free's test of the remainder finds. -/
theorem Slot.of_mod {c f p : Nat} (hc : c < 8) (h1 : f ≤ p) (h2 : p < f + 4096)
    (h3 : (p - f) % SZ c = 0) : Slot c f p := by
  rcases SZ_cases hc with ⟨-, e, e'⟩ | ⟨-, e, e'⟩ | ⟨-, e, e'⟩ | ⟨-, e, e'⟩ | ⟨-, e, e'⟩ |
    ⟨-, e, e'⟩ | ⟨-, e, e'⟩ | ⟨-, e, e'⟩ <;> rw [e] at h3 <;>
    refine ⟨(p - f) / SZ c, ?_, ?_⟩ <;> rw [e] <;> (try rw [e']) <;> omega

/-- Two objects of one frame and class are apart. -/
theorem Slot.apart {c f o o' : Nat} (hc : c < 8) (h : Slot c f o) (h' : Slot c f o')
    (hne : o ≠ o') : o + SZ c ≤ o' ∨ o' + SZ c ≤ o := by
  obtain ⟨i, -, rfl⟩ := h
  obtain ⟨j, -, rfl⟩ := h'
  rcases SZ_cases hc with ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩ |
    ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> rw [e] at hne ⊢ <;> omega

/-- Distinct slots of a frame are at most its objects. -/
theorem slots_le {c f : Nat} : ∀ (N : Nat) (L : List Nat), L.Nodup →
    (∀ o, o ∈ L → ∃ i, i < N ∧ o = f + i * SZ c) → L.length ≤ N
  | 0, L, _, h => by
    cases L with
    | nil => simp
    | cons a _ => obtain ⟨i, hi, -⟩ := h a List.mem_cons_self; omega
  | N + 1, L, hnd, h => by
    have ih := slots_le N (L.erase (f + N * SZ c)) (hnd.erase _) (fun o ho => by
      have hne : o ≠ f + N * SZ c := fun e => by
        rw [e] at ho; exact (List.Nodup.not_mem_erase hnd) ho
      obtain ⟨i, hi, e⟩ := h o (List.mem_of_mem_erase ho)
      refine ⟨i, ?_, e⟩
      by_cases hiN : i = N
      · subst hiN; exact absurd e hne
      · omega)
    have := List.length_erase_le (a := f + N * SZ c) (l := L)
    by_cases hm : f + N * SZ c ∈ L
    · have := List.length_erase_of_mem hm; omega
    · rw [List.erase_of_not_mem hm] at ih; omega

/-- A frame whose free objects are all its objects has none out. -/
theorem slots_full {c f o : Nat} {L : List Nat} (hnd : L.Nodup) (hs : ∀ x, x ∈ L → Slot c f x)
    (hlen : NO c ≤ L.length) (ho : Slot c f o) : o ∈ L := by
  apply Classical.byContradiction
  intro hno
  have := slots_le (c := c) (f := f) (NO c) (o :: L) (List.nodup_cons.2 ⟨hno, hnd⟩) (fun x hx => by
    rcases List.mem_cons.1 hx with e | hx
    · exact e ▸ ho
    · exact hs x hx)
  simp at this; omega

/-! ## A frame's free objects -/

/-- The link of a free object. -/
def Nxt (g : Store) (a b : Nat) : Prop := g "onext" a = b

/-- One frame's free objects: a chain from its head without repeats,
each a slot of the frame, the count the rest of its slots. -/
structure FrOK (g : Store) (f : Nat) (L : List Nat) : Prop where
  ch : Chain (Nxt g) (g "mhead" f) L
  nd : L.Nodup
  slot : ∀ o, o ∈ L → Slot (g "faux" f) f o
  cnt : g "minuse" f + L.length = NO (g "faux" f)

theorem FrOK.congr {g g' : Store} {f : Nat} {L : List Nat} (h : FrOK g f L)
    (h1 : g' "mhead" f = g "mhead" f) (h2 : g' "faux" f = g "faux" f)
    (h3 : g' "minuse" f = g "minuse" f) (h4 : ∀ o, o ∈ L → g' "onext" o = g "onext" o) :
    FrOK g' f L where
  ch := by
    rw [h1]
    exact h.ch.congr_on (fun a ha b => by unfold Nxt; rw [h4 a ha])
  nd := h.nd
  slot := by rw [h2]; exact h.slot
  cnt := by rw [h2, h3]; exact h.cnt

/-! ## A class's frames, doubly linked -/

/-- From `h`, with `prev` behind it, the frames `P` and then 0. -/
def DLs (g : Store) : Nat → Nat → List Nat → Prop
  | _, h, [] => h = 0
  | prev, h, f :: rest => h = f ∧ f ≠ 0 ∧ g "mprev" f = prev ∧ DLs g f (g "mnext" f) rest

theorem DLs.congr {g g' : Store} : ∀ {P : List Nat} {prev h : Nat}, DLs g prev h P →
    (∀ f, f ∈ P → g' "mprev" f = g "mprev" f ∧ g' "mnext" f = g "mnext" f) → DLs g' prev h P
  | [], _, _, hd, _ => hd
  | f :: rest, _, _, hd, he => by
    obtain ⟨e1, e2, e3, e4⟩ := hd
    have := he f List.mem_cons_self
    refine ⟨e1, e2, by rw [this.1]; exact e3, ?_⟩
    rw [this.2]
    exact DLs.congr e4 (fun x hx => he x (List.mem_cons_of_mem _ hx))

/-- The first frame's back link is the only word that says what is
behind the list. -/
theorem DLs.reprev {g g' : Store} {prev' : Nat} : ∀ {P : List Nat} {prev h : Nat}, DLs g prev h P →
    (∀ f, f ∈ P → g' "mnext" f = g "mnext" f) →
    (∀ f, f ∈ P → f ≠ h → g' "mprev" f = g "mprev" f) → (h ≠ 0 → g' "mprev" h = prev') →
    P.Nodup → DLs g' prev' h P
  | [], _, _, hd, _, _, _, _ => hd
  | f :: rest, _, _, hd, hn, hp, hh, hnd => by
    obtain ⟨e1, e2, e3, e4⟩ := hd
    subst e1
    have hnd' := List.nodup_cons.1 hnd
    refine ⟨rfl, e2, hh e2, ?_⟩
    rw [hn _ List.mem_cons_self]
    exact DLs.congr e4 (fun x hx =>
      ⟨hp x (List.mem_cons_of_mem _ hx) (fun e => hnd'.1 (e ▸ hx)), hn x (List.mem_cons_of_mem _ hx)⟩)

theorem DLs.head {g : Store} {prev h : Nat} {P : List Nat} (hd : DLs g prev h P) :
    (h = 0 ∧ P = []) ∨ (h ≠ 0 ∧ ∃ rest, P = h :: rest) := by
  cases P with
  | nil => exact Or.inl ⟨hd, rfl⟩
  | cons f rest => obtain ⟨e1, e2, -, -⟩ := hd; subst e1; exact Or.inr ⟨e2, rest, rfl⟩

theorem DLs.ne_zero {g : Store} : ∀ {P : List Nat} {prev h : Nat}, DLs g prev h P →
    ∀ f, f ∈ P → f ≠ 0
  | [], _, _, _, f, hf => by simp at hf
  | a :: rest, _, _, hd, f, hf => by
    obtain ⟨-, e2, -, e4⟩ := hd
    rcases List.mem_cons.1 hf with e | hf
    · exact e ▸ e2
    · exact DLs.ne_zero e4 f hf

/-- What is behind a frame of the list and ahead of it: 0, or frames
of the list. -/
theorem DLs.links {g : Store} : ∀ {P : List Nat} {prev h : Nat}, DLs g prev h P →
    ∀ f, f ∈ P → (g "mprev" f = prev ∨ g "mprev" f ∈ P) ∧ (g "mnext" f = 0 ∨ g "mnext" f ∈ P)
  | [], _, _, _, f, hf => by simp at hf
  | a :: rest, _, _, hd, f, hf => by
    obtain ⟨e1, e2, e3, e4⟩ := hd
    rcases List.mem_cons.1 hf with e | hf
    · subst e
      refine ⟨Or.inl e3, ?_⟩
      rcases e4.head with ⟨h0, -⟩ | ⟨-, r, hr⟩
      · exact Or.inl h0
      · exact Or.inr (by rw [hr]; simp)
    · have := DLs.links e4 f hf
      refine ⟨?_, this.2.imp id (List.mem_cons_of_mem _)⟩
      rcases this.1 with e | e
      · exact Or.inr (by rw [e]; exact List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem _ e)

/-- A frame taken out of the list: its neighbours linked to each
other, and the head moved on if it was the head. -/
theorem DLs.remove {g g' : Store} {f : Nat} : ∀ {P : List Nat} {prev h : Nat}, DLs g prev h P →
    P.Nodup → f ∈ P → prev ∉ P →
    (∀ x, x ∈ P → x ≠ f → g' "mnext" x = if x = g "mprev" f then g "mnext" f else g "mnext" x) →
    (∀ x, x ∈ P → x ≠ f → g' "mprev" x = if x = g "mnext" f then g "mprev" f else g "mprev" x) →
    DLs g' prev (if h = f then g "mnext" f else h) (P.erase f)
  | [], _, _, _, _, hf, _, _, _ => by simp at hf
  | a :: rest, prev, h, hd, hnd, hf, hpv, hn, hp => by
    obtain ⟨e1, e2, e3, e4⟩ := hd
    subst e1
    have hnd' := List.nodup_cons.1 hnd
    by_cases haf : h = f
    · subst haf
      simp only [ite_true, List.erase_cons_head]
      -- the rest, its first frame's back link now `prev`
      refine DLs.reprev e4 (fun x hx => ?_) (fun x hx hxh => ?_) (fun h0 => ?_) hnd'.2
      · have hxf : x ≠ h := fun e => hnd'.1 (e ▸ hx)
        rw [hn x (List.mem_cons_of_mem _ hx) hxf, e3]
        have : x ≠ prev := fun e => hpv (e ▸ List.mem_cons_of_mem _ hx)
        simp [this]
      · have hxf : x ≠ h := fun e => hnd'.1 (e ▸ hx)
        rw [hp x (List.mem_cons_of_mem _ hx) hxf]
        simp [hxh]
      · rcases e4.head with ⟨h0', -⟩ | ⟨-, r, hr⟩
        · exact absurd h0' h0
        · have hm : g "mnext" h ∈ rest := by rw [hr]; exact List.mem_cons_self
          have hxf : g "mnext" h ≠ h := fun e => hnd'.1 (e ▸ hm)
          rw [hp _ (List.mem_cons_of_mem _ hm) hxf]
          simp [e3]
    · have hfr : f ∈ rest := (List.mem_cons.1 hf).resolve_left (fun e => haf e.symm)
      simp only [haf, ite_false]
      rw [List.erase_cons_tail (by simpa using haf)]
      have hlf := DLs.links e4 f hfr
      -- `h` is not ahead of `f`
      have hne1 : h ≠ g "mnext" f := fun e => by
        rcases hlf.2 with e0 | hm
        · exact e2 (e.trans e0)
        · exact hnd'.1 (e ▸ hm)
      refine ⟨rfl, e2, ?_, ?_⟩
      · rw [hp h List.mem_cons_self haf]; simp [hne1, e3]
      · rw [hn h List.mem_cons_self haf]
        have ih := DLs.remove (g' := g') (f := f) e4 hnd'.2 hfr hnd'.1
          (fun x hx hxf => hn x (List.mem_cons_of_mem _ hx) hxf)
          (fun x hx hxf => hp x (List.mem_cons_of_mem _ hx) hxf)
        by_cases hpf : h = g "mprev" f
        · -- `f` is next after `h`
          have hnf : g "mnext" h = f := by
            cases rest with
            | nil => simp at hfr
            | cons b r =>
              obtain ⟨b1, -, b3, b4⟩ := e4
              rcases List.mem_cons.1 hfr with e | hfr'
              · rw [b1, e]
              · have := (DLs.links b4 f hfr').1
                have hnd'' := List.nodup_cons.1 hnd'.2
                rcases this with e | hm
                · exact absurd (hpf.trans e) (fun e' => hnd'.1 (e' ▸ List.mem_cons_self))
                · exact absurd (List.mem_cons_of_mem _ hm) (hpf ▸ hnd'.1)
          simp only [hpf, ite_true]
          rw [← hpf]
          simpa [hnf] using ih
        · simp only [hpf, ite_false]
          have hnf : g "mnext" h ≠ f := fun e => by
            cases rest with
            | nil => simp at hfr
            | cons b r =>
              obtain ⟨b1, -, b3, -⟩ := e4
              rw [e] at b1; subst b1
              exact hpf b3.symm
          simpa [hnf] using ih

/-! ## The slab's frames and `Stable` -/

/-- A frame the slab holds: its owner word the slab's, a class, and
no CPU still carving it. -/
def SF {n : Nat} (g : Store) (V : Fin n → View) (f : Nat) : Prop :=
  IsFrame f ∧ g "fown" f = 2 ∧ g "faux" f < 8 ∧ ∀ j, (V j).grow ≠ f

theorem SF.congr {n : Nat} {g g' : Store} {V V' : Fin n → View} {f : Nat} (h : SF g V f)
    (h1 : g' "fown" f = g "fown" f) (h2 : g' "faux" f = g "faux" f)
    (h3 : ∀ j, (V' j).grow ≠ f) : SF g' V' f :=
  ⟨h.1, by rw [h1]; exact h.2.1, by rw [h2]; exact h.2.2.1, h3⟩

/-- The lists, with each frame's free objects `L` and each class's
frames `P` named. -/
structure Lists {n : Nat} (g : Store) (V : Fin n → View) (L P : Nat → List Nat) : Prop where
  /-- every frame the slab holds has its free objects in order -/
  fr : ∀ f, SF g V f → FrOK g f (L f)
  /-- an object in a hand is a slot of a frame the slab holds, and not free -/
  held : ∀ k, (V k).hold ≠ 0 → SF g V (frameOf (V k).hold) ∧
    Slot (g "faux" (frameOf (V k).hold)) (frameOf (V k).hold) (V k).hold ∧
    (V k).hold ∉ L (frameOf (V k).hold) ∧ g "faux" (frameOf (V k).hold) = (V k).hc
  /-- every object of a frame the slab holds is free or in a hand -/
  cover : ∀ f, SF g V f → ∀ o, Slot (g "faux" f) f o → o ∈ L f ∨ ∃ j, (V j).hold = o
  /-- no object is in two hands -/
  apart : ∀ j k, j ≠ k → (V j).hold ≠ 0 → (V j).hold ≠ (V k).hold
  /-- each class's list is doubly linked, without repeats -/
  dl : ∀ c, c < 8 → DLs g 0 (g "pl" c) (P c) ∧ (P c).Nodup
  /-- and is the class's frames that have a free object -/
  mem : ∀ c f, c < 8 → (f ∈ P c ↔ SF g V f ∧ g "faux" f = c ∧ g "mhead" f ≠ 0)
  /-- a frame taken and not yet carved is the slab's, and one CPU's -/
  grow : ∀ k, (V k).grow ≠ 0 → IsFrame (V k).grow ∧ g "fown" (V k).grow = 2 ∧
    ∀ j, j ≠ k → (V j).grow = 0
  /-- a head just read is the head -/
  top : ∀ k c f, (V k).top = some (c, f) → c < 8 ∧ g "pl" c = f
  /-- a frame just read as the slab's is one the slab holds -/
  own : ∀ k, (V k).own ≠ 0 → SF g V (V k).own
  /-- every frame whose owner word is the slab's is held or being carved -/
  all : ∀ f, g "fown" f = 2 → SF g V f ∨ (f ≠ 0 ∧ ∃ k, (V k).grow = f)

/-- The lists are in order. -/
def Stable {n : Nat} (g : Store) (V : Fin n → View) : Prop := ∃ L P, Lists g V L P

variable {n : Nat} {g g' : Store} {V : Fin n → View} {L P : Nat → List Nat}

theorem Lists.cls (h : Lists g V L P) {c f : Nat} (hc : c < 8) (hf : f ∈ P c) :
    SF g V f ∧ g "faux" f = c ∧ g "mhead" f ≠ 0 := (h.mem c f hc).1 hf

/-- A free object's frame. -/
theorem Lists.free_frame (h : Lists g V L P) {f o : Nat} (hf : SF g V f) (ho : o ∈ L f) :
    frameOf o = f := ((h.fr f hf).slot o ho).frame hf.2.2.1 hf.1

/-- A memory that agrees on the slab's words, but for the first words
of objects that are not free, and on which frames are the slab's. -/
theorem Lists.congr (h : Lists g V L P)
    (hown : ∀ f, g' "fown" f = 2 ↔ g "fown" f = 2)
    (hfr : ∀ f, g "fown" f = 2 → g' "faux" f = g "faux" f ∧ g' "mhead" f = g "mhead" f ∧
      g' "minuse" f = g "minuse" f ∧ g' "mnext" f = g "mnext" f ∧ g' "mprev" f = g "mprev" f)
    (hpl : ∀ c, g' "pl" c = g "pl" c)
    (hon : ∀ f o, SF g V f → o ∈ L f → g' "onext" o = g "onext" o) : Lists g' V L P := by
  have sf : ∀ f, SF g' V f ↔ SF g V f := fun f =>
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, (hown f).1 b, by rw [← (hfr f ((hown f).1 b)).1]; exact c, d⟩,
     fun ⟨a, b, c, d⟩ => ⟨a, (hown f).2 b, by rw [(hfr f b).1]; exact c, d⟩⟩
  exact
  { fr := fun f hf => by
      have hf' := (sf f).1 hf
      have := hfr f hf'.2.1
      exact (h.fr f hf').congr this.2.1 this.1 this.2.2.1 (fun o ho => hon f o hf' ho)
    held := fun k hk => by
      obtain ⟨a, b, c, d⟩ := h.held k hk
      exact ⟨(sf _).2 a, by rw [(hfr _ a.2.1).1]; exact b, c, by rw [(hfr _ a.2.1).1]; exact d⟩
    cover := fun f hf o ho => by
      have hf' := (sf f).1 hf
      rw [(hfr f hf'.2.1).1] at ho
      exact h.cover f hf' o ho
    apart := h.apart
    dl := fun c hc => by
      obtain ⟨a, b⟩ := h.dl c hc
      refine ⟨?_, b⟩
      rw [hpl]
      exact a.congr (fun f hf => by
        have := hfr f (h.cls hc hf).1.2.1
        exact ⟨this.2.2.2.2, this.2.2.2.1⟩)
    mem := fun c f hc => by
      rw [h.mem c f hc, sf]
      constructor
      · rintro ⟨a, b, d⟩
        have := hfr f a.2.1
        exact ⟨a, by rw [this.1]; exact b, by rw [this.2.1]; exact d⟩
      · rintro ⟨a, b, d⟩
        have := hfr f a.2.1
        exact ⟨a, by rw [← this.1]; exact b, by rw [← this.2.1]; exact d⟩
    grow := fun k hk => by
      obtain ⟨a, b, c⟩ := h.grow k hk
      exact ⟨a, (hown _).2 b, c⟩
    top := fun k c f hk => by
      obtain ⟨a, b⟩ := h.top k c f hk
      exact ⟨a, by rw [hpl]; exact b⟩
    own := fun k hk => (sf _).2 (h.own k hk)
    all := fun f hf => (h.all f ((hown f).1 hf)).imp (sf f).2 id }

/-- One CPU's view changing in what it has read, not in what it
holds or carves. -/
theorem Lists.setRead (h : Lists g V L P) (k : Fin n) (v' : View) (hh : v'.hold = (V k).hold)
    (hhc : v'.hc = (V k).hc) (hg : v'.grow = (V k).grow) (ht : ∀ c f, v'.top = some (c, f) → c < 8 ∧ g "pl" c = f)
    (ho : v'.own ≠ 0 → SF g V v'.own) : Lists g (upd V k v') L P := by
  have gr : ∀ j, (upd V k v' j).grow = (V j).grow := fun j => by
    by_cases e : j = k
    · subst e; simp [hg]
    · simp [e]
  have hd : ∀ j, (upd V k v' j).hold = (V j).hold := fun j => by
    by_cases e : j = k
    · subst e; simp [hh]
    · simp [e]
  have sf : ∀ f, SF g (upd V k v') f ↔ SF g V f := fun f => by
    unfold SF; simp only [gr]
  have hcl : ∀ j, (upd V k v' j).hc = (V j).hc := fun j => by
    by_cases e : j = k
    · subst e; simp [hhc]
    · simp [e]
  exact
  { fr := fun f hf => h.fr f ((sf f).1 hf)
    held := fun j hj => by
      rw [hd] at hj ⊢
      obtain ⟨a, b, c, d⟩ := h.held j hj
      exact ⟨(sf _).2 a, b, c, by rw [hcl]; exact d⟩
    cover := fun f hf o ho =>
      (h.cover f ((sf f).1 hf) o ho).imp id (fun ⟨j, hj⟩ => ⟨j, by rw [hd]; exact hj⟩)
    apart := fun i j hij hi => by rw [hd] at hi ⊢; rw [hd]; exact h.apart i j hij hi
    dl := h.dl
    mem := fun c f hc => by rw [sf]; exact h.mem c f hc
    grow := fun j hj => by
      rw [gr] at hj ⊢
      obtain ⟨a, b, c⟩ := h.grow j hj
      exact ⟨a, b, fun i hi => by rw [gr]; exact c i hi⟩
    top := fun j c f hj => by
      by_cases e : j = k
      · subst e; simp at hj; exact ht c f hj
      · simp [e] at hj; exact h.top j c f hj
    own := fun j hj => by
      by_cases e : j = k
      · subst e; simp at hj ⊢; exact (sf _).2 (ho hj)
      · simp [e] at hj ⊢; exact (sf _).2 (h.own j hj)
    all := fun f hf => (h.all f hf).imp (sf f).2 (fun ⟨f0, i, hi⟩ => ⟨f0, i, by rw [gr]; exact hi⟩) }

/-- A frame taken from the frame allocator: its owner word turned
from another value to the slab's, and it is the taker's to carve. -/
theorem Lists.claim (h : Lists g V L P) (k : Fin n) {f : Nat} (hf : IsFrame f)
    (h0 : g "fown" f ≠ 2) (hq : ∀ j, (V j).grow = 0)
    (hw : ∀ x i, g' x i = if x = "fown" ∧ i = f then 2 else g x i) (v' : View)
    (hh : v'.hold = (V k).hold) (hhc : v'.hc = (V k).hc) (hg : v'.grow = f)
    (ht : v'.top = (V k).top) (ho : v'.own = 0) :
    Lists g' (upd V k v') L P := by
  have hf0 : f ≠ 0 := hf.1
  have gr : ∀ j, (upd V k v' j).grow = if j = k then f else 0 := fun j => by
    by_cases e : j = k
    · subst e; simp [hg]
    · simp [e, hq j]
  have hd : ∀ j, (upd V k v' j).hold = (V j).hold := fun j => by
    by_cases e : j = k
    · subst e; simp [hh]
    · simp [e]
  have sfne : ∀ x, SF g V x → x ≠ f := fun x hx e => h0 (e ▸ hx.2.1)
  have sf : ∀ x, SF g' (upd V k v') x ↔ SF g V x := fun x => by
    unfold SF
    simp only [gr, hw, hq]
    constructor
    · rintro ⟨a, b, c, d⟩
      have hxf : x ≠ f := fun e => by have := d k; simp [e] at this
      simp [hxf] at b c
      exact ⟨a, b, c, fun _ e => a.1 e.symm⟩
    · rintro ⟨a, b, c, -⟩
      have hxf : x ≠ f := fun e => h0 (e ▸ b)
      simp [hxf]
      exact ⟨a, b, c, fun j => by by_cases e : j = k <;> simp [e, Ne.symm hxf, Ne.symm a.1]⟩
  have same : ∀ w x, w ≠ "fown" → g' w x = g w x := fun w x hne => by rw [hw]; simp [hne]
  have hcl : ∀ j, (upd V k v' j).hc = (V j).hc := fun j => by
    by_cases e : j = k
    · subst e; simp [hhc]
    · simp [e]
  exact
  { fr := fun x hx => by
      have hx' := (sf x).1 hx
      exact (h.fr x hx').congr (same _ _ (by decide)) (same _ _ (by decide)) (same _ _ (by decide))
        (fun o _ => same _ _ (by decide))
    held := fun j hj => by
      rw [hd] at hj ⊢
      obtain ⟨a, b, c, d⟩ := h.held j hj
      exact ⟨(sf _).2 a, by rw [same _ _ (by decide)]; exact b, c,
        by rw [same _ _ (by decide), hcl]; exact d⟩
    cover := fun x hx o ho => by
      rw [same _ _ (by decide)] at ho
      exact (h.cover x ((sf x).1 hx) o ho).imp id (fun ⟨j, hj⟩ => ⟨j, by rw [hd]; exact hj⟩)
    apart := fun i j hij hi => by rw [hd] at hi ⊢; rw [hd]; exact h.apart i j hij hi
    dl := fun c hc => by
      obtain ⟨a, b⟩ := h.dl c hc
      refine ⟨?_, b⟩
      rw [same _ _ (by decide)]
      exact a.congr (fun x _ => ⟨same _ _ (by decide), same _ _ (by decide)⟩)
    mem := fun c x hc => by
      rw [sf, same _ _ (by decide), same _ _ (by decide)]; exact h.mem c x hc
    grow := fun j hj => by
      rw [gr] at hj ⊢
      by_cases e : j = k
      · simp only [e, ite_true]
        exact ⟨hf, by rw [hw]; simp, fun i hi => by rw [gr]; simp [hi]⟩
      · simp [e] at hj
    top := fun j c x hj => by
      have hj' : (V j).top = some (c, x) := by
        by_cases e : j = k
        · subst e; simpa [ht] using hj
        · simpa [e] using hj
      obtain ⟨a, b⟩ := h.top j c x hj'
      exact ⟨a, by rw [same _ _ (by decide)]; exact b⟩
    own := fun j hj => by
      by_cases e : j = k
      · subst e; simp [ho] at hj
      · simp [e] at hj ⊢; exact (sf _).2 (h.own j hj)
    all := fun x hx => by
      rw [hw] at hx
      by_cases e : x = f
      · exact Or.inr ⟨e ▸ hf0, k, by rw [gr]; simp [e]⟩
      · simp [e] at hx
        rcases h.all x hx with a | ⟨x0, i, hi⟩
        · exact Or.inl ((sf x).2 a)
        · rw [hq i] at hi; exact absurd hi.symm x0 }

/-! ## With no frame being carved -/

/-- A frame the slab holds, when no CPU is carving one. -/
def SF0 (g : Store) (f : Nat) : Prop := IsFrame f ∧ g "fown" f = 2 ∧ g "faux" f < 8

theorem SF.sf0 {f : Nat} (h : SF g V f) : SF0 g f := ⟨h.1, h.2.1, h.2.2.1⟩

theorem SF0.sf {f : Nat} (h : SF0 g f) (hq : ∀ j, (V j).grow ≠ f) : SF g V f :=
  ⟨h.1, h.2.1, h.2.2, hq⟩

theorem SF0.sfq {f : Nat} (h : SF0 g f) (hq : ∀ j, (V j).grow = 0) : SF g V f :=
  h.sf (fun j e => h.1.1 (by rw [← e, hq j]))

/-- `Lists` from its parts when no CPU carves, has read a head or has
read an owner word. -/
theorem Lists.ofQuiet {V' : Fin n → View} {L' P' : Nat → List Nat}
    (hq : ∀ j, (V' j).grow = 0 ∧ (V' j).top = none ∧ (V' j).own = 0)
    (fr : ∀ x, SF0 g' x → FrOK g' x (L' x))
    (held : ∀ j, (V' j).hold ≠ 0 → SF0 g' (frameOf (V' j).hold) ∧
      Slot (g' "faux" (frameOf (V' j).hold)) (frameOf (V' j).hold) (V' j).hold ∧
      (V' j).hold ∉ L' (frameOf (V' j).hold) ∧ g' "faux" (frameOf (V' j).hold) = (V' j).hc)
    (cover : ∀ f, SF0 g' f → ∀ o, Slot (g' "faux" f) f o → o ∈ L' f ∨ ∃ j, (V' j).hold = o)
    (apart : ∀ i j, i ≠ j → (V' i).hold ≠ 0 → (V' i).hold ≠ (V' j).hold)
    (dl : ∀ c, c < 8 → DLs g' 0 (g' "pl" c) (P' c) ∧ (P' c).Nodup)
    (mem : ∀ c x, c < 8 → (x ∈ P' c ↔ SF0 g' x ∧ g' "faux" x = c ∧ g' "mhead" x ≠ 0))
    (all : ∀ x, g' "fown" x = 2 → SF0 g' x) : Lists g' V' L' P' :=
  have gq : ∀ j, (V' j).grow = 0 := fun j => (hq j).1
  { fr := fun x hx => fr x hx.sf0
    held := fun j hj => by
      obtain ⟨a, b, c, d⟩ := held j hj
      exact ⟨a.sfq gq, b, c, d⟩
    cover := fun f hf => cover f hf.sf0
    apart := apart
    dl := dl
    mem := fun c x hc => by
      rw [mem c x hc]
      exact ⟨fun ⟨a, b, d⟩ => ⟨a.sfq gq, b, d⟩, fun ⟨a, b, d⟩ => ⟨a.sf0, b, d⟩⟩
    grow := fun j hj => absurd (gq j) hj
    top := fun j c f hj => by rw [(hq j).2.1] at hj; cases hj
    own := fun j hj => absurd (hq j).2.2 hj
    all := fun x hx => Or.inl ((all x hx).sfq gq) }

/-- A class's list, when its words did not move. -/
theorem Lists.dl_other (h : Lists g V L P) {c : Nat} (hc : c < 8) (hpl : g' "pl" c = g "pl" c)
    (hw : ∀ x, x ∈ P c → g' "mprev" x = g "mprev" x ∧ g' "mnext" x = g "mnext" x) :
    DLs g' 0 (g' "pl" c) (P c) ∧ (P c).Nodup := by
  obtain ⟨a, b⟩ := h.dl c hc
  exact ⟨by rw [hpl]; exact a.congr hw, b⟩

/-- A frame of a list is the head exactly when nothing is behind it. -/
theorem DLs.head_of_prev {g : Store} {f : Nat} : ∀ {P : List Nat} {prev h : Nat}, DLs g prev h P →
    f ∈ P → g "mprev" f = prev → prev ∉ P → h = f
  | [], _, _, _, hf, _, _ => by simp at hf
  | a :: rest, prev, h, hd, hf, hp, hnp => by
    obtain ⟨e1, -, -, e4⟩ := hd
    rcases List.mem_cons.1 hf with e | hf'
    · rw [e1, e]
    · rcases (DLs.links e4 f hf').1 with e | e
      · exact absurd (by rw [← hp, e]; exact List.mem_cons_self) hnp
      · exact absurd (by rw [← hp]; exact List.mem_cons_of_mem _ e) hnp

/-- The head of a non-empty list has nothing behind it. -/
theorem DLs.head_prev {g : Store} {prev h : Nat} {P : List Nat} (hd : DLs g prev h P)
    (hh : h ∈ P) : g "mprev" h = prev := by
  cases P with
  | nil => simp at hh
  | cons a rest => obtain ⟨e1, -, e3, -⟩ := hd; rw [e1]; exact e3

/-! ## What the sections do

`k` is the CPU in the section; no other CPU carves a frame or has
read a head or an owner word (they are outside the lock). -/

/-- The pop, but for the class's list: the first free object of a
frame goes to `k`'s hand. -/
theorem Lists.pop_core (h : Lists g V L P) (k : Fin n)
    (hq : ∀ j, j ≠ k → (V j).grow = 0 ∧ (V j).top = none ∧ (V j).own = 0) (hk : (V k).grow = 0)
    (hk0 : (V k).hold = 0) {f : Nat} (hsf : SF g V f) (hmh : g "mhead" f ≠ 0)
    (w1 : ∀ x, g' "fown" x = g "fown" x) (w2 : ∀ x, g' "faux" x = g "faux" x)
    (w3 : ∀ x, g' "onext" x = g "onext" x)
    (w4 : ∀ x, g' "mhead" x = if x = f then g "onext" (g "mhead" f) else g "mhead" x)
    (w5 : ∀ x, g' "minuse" x = if x = f then g "minuse" f + 1 else g "minuse" x)
    {P' : Nat → List Nat} (dl' : ∀ c, c < 8 → DLs g' 0 (g' "pl" c) (P' c) ∧ (P' c).Nodup)
    (mem' : ∀ c x, c < 8 → (x ∈ P' c ↔ SF0 g x ∧ g "faux" x = c ∧ g' "mhead" x ≠ 0)) :
    Stable g' (upd V k ⟨g "mhead" f, g "faux" f, 0, none, 0⟩) := by
  have gq : ∀ j, (V j).grow = 0 := fun j => by
    by_cases e : j = k
    · exact e ▸ hk
    · exact (hq j e).1
  have hfr := h.fr f hsf
  obtain ⟨h', T, hL, hr, hch⟩ := hfr.ch.uncons hmh
  have hr' : g "onext" (g "mhead" f) = h' := hr
  have hnd' := hfr.nd; rw [hL] at hnd'
  have hnd'' := List.nodup_cons.1 hnd'
  have hoL : g "mhead" f ∈ L f := by rw [hL]; exact List.mem_cons_self
  have hslot := hfr.slot _ hoL
  have hfo : frameOf (g "mhead" f) = f := hslot.frame hsf.2.2.1 hsf.1
  have sf0 : ∀ x, SF0 g' x ↔ SF0 g x := fun x => by unfold SF0; rw [w1, w2]
  have hd : ∀ j, (upd V k ⟨g "mhead" f, g "faux" f, 0, none, 0⟩ j).hold =
      if j = k then g "mhead" f else (V j).hold := fun j => by
    by_cases e : j = k <;> simp [e]
  have hcl : ∀ j, (upd V k ⟨g "mhead" f, g "faux" f, 0, none, 0⟩ j).hc =
      if j = k then g "faux" f else (V j).hc := fun j => by
    by_cases e : j = k <;> simp [e]
  refine ⟨upd L f T, P', Lists.ofQuiet (fun j => ?_) (fun x hx => ?_) (fun j hj => ?_)
    (fun x hx o ho => ?_) (fun i j hij hi => ?_) dl' (fun c' x hc' => ?_) (fun x hx => ?_)⟩
  · by_cases e : j = k
    · subst e; simp
    · simp only [upd_ne _ _ _ _ e]; exact hq j e
  · have hx' := ((sf0 x).1 hx).sfq gq
    by_cases e : x = f
    · subst e
      simp only [upd_same]
      exact
        { ch := by
            rw [w4]; simp only [↓reduceIte]; rw [hr']
            exact hch.congr_on (fun a _ b => by unfold Nxt; rw [w3])
          nd := hnd''.2
          slot := fun o ho => by
            rw [w2]; exact hfr.slot o (by rw [hL]; exact List.mem_cons_of_mem _ ho)
          cnt := by
            rw [w5, w2]; simp only [↓reduceIte]
            have := hfr.cnt; rw [hL] at this; simp at this; omega }
    · simp only [upd_ne _ _ _ _ e]
      exact (h.fr x hx').congr (by rw [w4]; simp [e]) (w2 x) (by rw [w5]; simp [e]) (fun o _ => w3 o)
  · rw [hd] at hj ⊢; rw [hcl]
    by_cases e : j = k
    · simp only [e, ↓reduceIte]
      rw [hfo]
      exact ⟨(sf0 f).2 hsf.sf0, by rw [w2]; exact hslot, by simp only [upd_same]; exact hnd''.1,
        w2 f⟩
    · simp only [e, ↓reduceIte] at hj ⊢
      obtain ⟨a, b, d, d4⟩ := h.held j hj
      refine ⟨(sf0 _).2 a.sf0, by rw [w2]; exact b, ?_, by rw [w2]; exact d4⟩
      by_cases e2 : frameOf (V j).hold = f
      · rw [e2] at d ⊢; simp only [upd_same]; rw [hL] at d
        exact fun hm => d (List.mem_cons_of_mem _ hm)
      · simp only [upd_ne _ _ _ _ e2]; exact d
  · rw [w2] at ho
    have hx' := ((sf0 x).1 hx).sfq gq
    rcases h.cover x hx' o ho with hm | ⟨j, hj⟩
    · by_cases e : x = f
      · subst e
        rw [hL] at hm
        rcases List.mem_cons.1 hm with e1 | hm
        · exact Or.inr ⟨k, by rw [hd]; simp [e1]⟩
        · exact Or.inl (by simp only [upd_same]; exact hm)
      · exact Or.inl (by simp only [upd_ne _ _ _ _ e]; exact hm)
    · have hjk : j ≠ k := fun e => by
        rw [e, hk0] at hj
        exact ho.ne_zero hx'.2.2.1 hx'.1 hj.symm
      exact Or.inr ⟨j, by rw [hd]; simp [hjk]; exact hj⟩
  · rw [hd] at hi ⊢; rw [hd]
    by_cases ei : i = k
    · have ej : j ≠ k := fun e => hij (ei.trans e.symm)
      simp only [ei, ↓reduceIte, ej]
      intro e
      have hjh : (V j).hold ≠ 0 := e ▸ hmh
      obtain ⟨-, -, d, -⟩ := h.held j hjh
      rw [← e, hfo] at d; exact d hoL
    · simp only [ei, ↓reduceIte] at hi ⊢
      by_cases ej : j = k
      · simp only [ej, ↓reduceIte]
        intro e
        obtain ⟨-, -, d, -⟩ := h.held i hi
        rw [e, hfo] at d; exact d hoL
      · simp only [ej, ↓reduceIte]; exact h.apart i j hij hi
  · rw [sf0, w2]; exact mem' c' x hc'
  · rw [w1] at hx
    rcases h.all x hx with a | ⟨x0, i, hi⟩
    · exact (sf0 x).2 a.sf0
    · exact absurd ((gq i).symm.trans hi).symm x0

/-- An object taken from the first frame of its class's list, which
keeps a free object. -/
theorem Lists.pop_keep (h : Lists g V L P) (k : Fin n)
    (hq : ∀ j, j ≠ k → (V j).grow = 0 ∧ (V j).top = none ∧ (V j).own = 0) (hk : (V k).grow = 0)
    (hk0 : (V k).hold = 0) {c f : Nat} (hc : c < 8) (hpl : g "pl" c = f) (hf0 : f ≠ 0)
    (hh : g "onext" (g "mhead" f) ≠ 0)
    (w1 : ∀ x, g' "fown" x = g "fown" x) (w2 : ∀ x, g' "faux" x = g "faux" x)
    (w3 : ∀ x, g' "onext" x = g "onext" x)
    (w4 : ∀ x, g' "mhead" x = if x = f then g "onext" (g "mhead" f) else g "mhead" x)
    (w5 : ∀ x, g' "minuse" x = if x = f then g "minuse" f + 1 else g "minuse" x)
    (w6 : ∀ x, g' "pl" x = g "pl" x) (w7 : ∀ x, g' "mnext" x = g "mnext" x)
    (w8 : ∀ x, g' "mprev" x = g "mprev" x) :
    Stable g' (upd V k ⟨g "mhead" f, g "faux" f, 0, none, 0⟩) := by
  have gq : ∀ j, (V j).grow = 0 := fun j => by
    by_cases e : j = k
    · exact e ▸ hk
    · exact (hq j e).1
  obtain ⟨hdl, -⟩ := h.dl c hc
  have hfP : f ∈ P c := by
    rcases hdl.head with ⟨e, -⟩ | ⟨-, r, hr⟩
    · exact absurd (hpl ▸ e) hf0
    · rw [hr, hpl]; exact List.mem_cons_self
  obtain ⟨hsf, hfc, hmh⟩ := h.cls hc hfP
  refine h.pop_core k hq hk hk0 hsf hmh w1 w2 w3 w4 w5 (P' := P)
    (fun c' hc' => h.dl_other hc' (w6 c') (fun x _ => ⟨w8 x, w7 x⟩)) (fun c' x hc' => ?_)
  rw [w4, h.mem c' x hc']
  by_cases e : x = f
  · subst e
    simp only [↓reduceIte]
    exact ⟨fun ⟨a, b, _⟩ => ⟨a.sf0, b, hh⟩, fun ⟨a, b, _⟩ => ⟨a.sfq gq, b, hmh⟩⟩
  · simp only [e, ↓reduceIte]
    exact ⟨fun ⟨a, b, d⟩ => ⟨a.sf0, b, d⟩, fun ⟨a, b, d⟩ => ⟨a.sfq gq, b, d⟩⟩

/-- An object taken from the first frame of its class's list, the
frame's last free one: the frame leaves the list. -/
theorem Lists.pop_last (h : Lists g V L P) (k : Fin n)
    (hq : ∀ j, j ≠ k → (V j).grow = 0 ∧ (V j).top = none ∧ (V j).own = 0) (hk : (V k).grow = 0)
    (hk0 : (V k).hold = 0) {c f : Nat} (hc : c < 8) (hpl : g "pl" c = f) (hf0 : f ≠ 0)
    (hh : g "onext" (g "mhead" f) = 0)
    (w1 : ∀ x, g' "fown" x = g "fown" x) (w2 : ∀ x, g' "faux" x = g "faux" x)
    (w3 : ∀ x, g' "onext" x = g "onext" x)
    (w4 : ∀ x, g' "mhead" x = if x = f then g "onext" (g "mhead" f) else g "mhead" x)
    (w5 : ∀ x, g' "minuse" x = if x = f then g "minuse" f + 1 else g "minuse" x)
    (w6 : ∀ x, g' "pl" x = if x = c then g "mnext" f else g "pl" x)
    (w7 : ∀ x, g' "mnext" x = if x = f then 0 else g "mnext" x)
    (w8 : ∀ x, g' "mprev" x =
      if x = g "mnext" f ∧ g "mnext" f ≠ 0 then 0 else g "mprev" x) :
    Stable g' (upd V k ⟨g "mhead" f, g "faux" f, 0, none, 0⟩) := by
  have gq : ∀ j, (V j).grow = 0 := fun j => by
    by_cases e : j = k
    · exact e ▸ hk
    · exact (hq j e).1
  obtain ⟨hdl, hnd⟩ := h.dl c hc
  obtain ⟨rest, hP⟩ : ∃ rest, P c = f :: rest := by
    rcases hdl.head with ⟨e, -⟩ | ⟨-, r, hr⟩
    · exact absurd (hpl ▸ e) hf0
    · exact ⟨r, by rw [hr, hpl]⟩
  have hfP : f ∈ P c := by rw [hP]; exact List.mem_cons_self
  obtain ⟨hsf, hfc, hmh⟩ := h.cls hc hfP
  rw [hP, hpl] at hdl
  obtain ⟨-, -, -, e4⟩ := hdl
  rw [hP] at hnd
  have hnd' := List.nodup_cons.1 hnd
  have hrP : ∀ x, x ∈ rest → x ∈ P c := fun x hx => by rw [hP]; exact List.mem_cons_of_mem _ hx
  -- the frame ahead is of the rest, or there is none
  have hnx : g "mnext" f = 0 ∨ g "mnext" f ∈ rest := by
    rcases e4.head with ⟨e, -⟩ | ⟨-, r, hr⟩
    · exact Or.inl e
    · exact Or.inr (by rw [hr]; exact List.mem_cons_self)
  refine h.pop_core k hq hk hk0 hsf hmh w1 w2 w3 w4 w5 (P' := upd P c rest)
    (fun c' hc' => ?_) (fun c' x hc' => ?_)
  · by_cases e : c' = c
    · subst e
      simp only [upd_same]
      rw [w6]; simp only [↓reduceIte]
      refine ⟨e4.reprev (fun x hx => ?_) (fun x hx hxh => ?_) (fun h0 => ?_) hnd'.2, hnd'.2⟩
      · rw [w7]; simp [show x ≠ f from fun e => hnd'.1 (e ▸ hx)]
      · rw [w8]; simp [hxh]
      · rw [w8]; simp [h0]
    · simp only [upd_ne _ _ _ _ e]
      refine h.dl_other hc' (by rw [w6]; simp [e]) (fun x hx => ?_)
      have hxc := h.cls hc' hx
      have hxf : x ≠ f := fun e' => e (by rw [← hxc.2.1, e', hfc])
      have hxn : ¬ (x = g "mnext" f ∧ g "mnext" f ≠ 0) := fun ⟨e1, e2⟩ => by
        rcases hnx with e0 | hm
        · exact e2 e0
        · exact e (by rw [← hxc.2.1, e1, (h.cls hc (hrP _ hm)).2.1])
      rw [w7, w8]; simp [hxf, hxn]
  · rw [w4]
    by_cases e : c' = c
    · subst e
      simp only [upd_same]
      constructor
      · intro hx
        have hxf : x ≠ f := fun e => hnd'.1 (e ▸ hx)
        obtain ⟨a, b, d⟩ := h.cls hc' (hrP x hx)
        exact ⟨a.sf0, b, by simp [hxf]; exact d⟩
      · rintro ⟨a, b, d⟩
        have hxf : x ≠ f := fun e => by simp [e, hh] at d
        simp [hxf] at d
        have := (h.mem c' x hc').2 ⟨a.sfq gq, b, d⟩
        rw [hP] at this
        exact (List.mem_cons.1 this).resolve_left hxf
    · simp only [upd_ne _ _ _ _ e]
      rw [h.mem c' x hc']
      constructor
      · rintro ⟨a, b, d⟩
        have hxf : x ≠ f := fun e' => e (by rw [← b, e', hfc])
        exact ⟨a.sf0, b, by simp [hxf]; exact d⟩
      · rintro ⟨a, b, d⟩
        have hxf : x ≠ f := fun e' => e (by rw [← b, e', hfc])
        simp [hxf] at d
        exact ⟨a.sfq gq, b, d⟩

/-- A frame taken from the frame allocator, carved and put on its
class's list, which was empty. -/
theorem Lists.grown (h : Lists g V L P) (k : Fin n)
    (hq : ∀ j, j ≠ k → (V j).grow = 0 ∧ (V j).top = none ∧ (V j).own = 0)
    {c f hd : Nat} {Lf : List Nat} (hg : (V k).grow = f) (hf0 : f ≠ 0) (hc : c < 8)
    (hpl : g "pl" c = 0)
    (w1 : ∀ x, g' "fown" x = g "fown" x)
    (w2 : ∀ x, g' "faux" x = if x = f then c else g "faux" x)
    (w3 : ∀ x, ¬ Slot c f x → g' "onext" x = g "onext" x)
    (w4 : ∀ x, g' "mhead" x = if x = f then hd else g "mhead" x)
    (w5 : ∀ x, g' "minuse" x = if x = f then 0 else g "minuse" x)
    (w6 : ∀ x, g' "pl" x = if x = c then f else g "pl" x)
    (w7 : ∀ x, g' "mnext" x = if x = f then 0 else g "mnext" x)
    (w8 : ∀ x, g' "mprev" x = if x = f then 0 else g "mprev" x)
    (hch : Chain (Nxt g') hd Lf) (hnd : Lf.Nodup) (hsl : ∀ o, o ∈ Lf → Slot c f o)
    (hlen : Lf.length = NO c) :
    Lists g' (upd V k ⟨(V k).hold, (V k).hc, 0, none, 0⟩) (upd L f Lf) (upd P c [f]) := by
  obtain ⟨hfr, hfown, -⟩ := h.grow k (hg ▸ hf0)
  rw [hg] at hfr hfown
  have sfold : ∀ x, SF g V x ↔ SF0 g x ∧ x ≠ f := fun x =>
    ⟨fun hx => ⟨hx.sf0, fun e => hx.2.2.2 k (hg.trans e.symm)⟩,
     fun ⟨a, b⟩ => a.sf (fun j e => by
       by_cases ej : j = k
       · exact b (by rw [← e, ej, hg])
       · exact a.1.1 (by rw [← e, (hq j ej).1]))⟩
  have sf0' : ∀ x, SF0 g' x ↔ (SF0 g x ∧ x ≠ f) ∨ x = f := fun x => by
    unfold SF0; rw [w1, w2]
    by_cases e : x = f
    · subst e; simp [hfr, hfown, hc]
    · simp [e]
  have hPc : P c = [] := by
    rcases (h.dl c hc).1.head with ⟨-, e⟩ | ⟨e, -⟩
    · exact e
    · exact absurd hpl e
  have hno := SZ_cases hc
  have hhd : hd ≠ 0 := fun e => by
    rw [e] at hch; have := hch.zero; rw [this] at hlen; simp at hlen; omega
  have hd' : ∀ j, (upd V k ⟨(V k).hold, (V k).hc, 0, none, 0⟩ j).hold = (V j).hold := fun j => by
    by_cases e : j = k
    · subst e; simp
    · simp [e]
  have hcl : ∀ j, (upd V k ⟨(V k).hold, (V k).hc, 0, none, 0⟩ j).hc = (V j).hc := fun j => by
    by_cases e : j = k
    · subst e; simp
    · simp [e]
  refine Lists.ofQuiet (fun j => ?_) (fun x hx => ?_) (fun j hj => ?_) (fun x hx o ho => ?_)
    (fun i j hij hi => ?_) (fun c' hc' => ?_) (fun c' x hc' => ?_) (fun x hx => ?_)
  · by_cases e : j = k
    · subst e; simp
    · simp only [upd_ne _ _ _ _ e]; exact hq j e
  · by_cases e : x = f
    · subst e
      simp only [upd_same]
      exact
        { ch := by rw [w4]; simp only [↓reduceIte]; exact hch
          nd := hnd
          slot := by rw [w2]; simp only [↓reduceIte]; exact hsl
          cnt := by rw [w5, w2]; simp only [↓reduceIte]; omega }
    · simp only [upd_ne _ _ _ _ e]
      have hx' : SF g V x := (sfold x).2 (((sf0' x).1 hx).resolve_right e)
      exact (h.fr x hx').congr (by rw [w4]; simp [e]) (by rw [w2]; simp [e]) (by rw [w5]; simp [e])
        (fun o ho => w3 o (fun hs => e ((h.free_frame hx' ho).symm.trans (hs.frame hc hfr))))
  · rw [hd'] at hj ⊢; rw [hcl]
    obtain ⟨a, b, d, d4⟩ := h.held j hj
    have hne := ((sfold _).1 a).2
    refine ⟨(sf0' _).2 (Or.inl ((sfold _).1 a)), by rw [w2]; simp [hne]; exact b, ?_,
      by rw [w2]; simp [hne]; exact d4⟩
    simp only [upd_ne _ _ _ _ hne]; exact d
  · by_cases e : x = f
    · subst e
      rw [w2] at ho; simp only [↓reduceIte] at ho
      exact Or.inl (by simp only [upd_same]; exact slots_full hnd hsl (by omega) ho)
    · rw [w2] at ho; simp only [e, ↓reduceIte] at ho
      have hx' : SF g V x := (sfold x).2 (((sf0' x).1 hx).resolve_right e)
      refine (h.cover x hx' o ho).imp (fun hm => by simp only [upd_ne _ _ _ _ e]; exact hm)
        (fun ⟨j, hj⟩ => ⟨j, by rw [hd']; exact hj⟩)
  · rw [hd'] at hi ⊢; rw [hd']; exact h.apart i j hij hi
  · by_cases e : c' = c
    · subst e
      simp only [upd_same]
      exact ⟨⟨by rw [w6]; simp, hf0, by rw [w8]; simp, by show g' "mnext" f = 0; rw [w7]; simp⟩,
        by simp⟩
    · simp only [upd_ne _ _ _ _ e]
      refine h.dl_other hc' (by rw [w6]; simp [e]) (fun x hx => ?_)
      have hxf := ((sfold x).1 (h.cls hc' hx).1).2
      rw [w7, w8]; simp [hxf]
  · rw [w2, w4]
    by_cases e : c' = c
    · subst e
      simp only [upd_same, List.mem_singleton]
      constructor
      · intro ex; subst ex
        exact ⟨(sf0' x).2 (Or.inr rfl), by simp, by simp; exact hhd⟩
      · rintro ⟨a, b, d⟩
        apply Classical.byContradiction
        intro ex
        simp [ex] at b d
        have := (h.mem c' x hc').2 ⟨(sfold x).2 (((sf0' x).1 a).resolve_right ex), b, d⟩
        rw [hPc] at this; simp at this
    · simp only [upd_ne _ _ _ _ e]
      constructor
      · intro hx
        obtain ⟨a, b, d⟩ := h.cls hc' hx
        have hxf := ((sfold x).1 a).2
        exact ⟨(sf0' x).2 (Or.inl ((sfold x).1 a)), by simp [hxf]; exact b, by simp [hxf]; exact d⟩
      · rintro ⟨a, b, d⟩
        have hxf : x ≠ f := fun ex => by simp [ex] at b; exact e b.symm
        simp [hxf] at b d
        exact (h.mem c' x hc').2 ⟨(sfold x).2 (((sf0' x).1 a).resolve_right hxf), b, d⟩
  · rw [w1] at hx
    rcases h.all x hx with a | ⟨x0, i, hi⟩
    · exact (sf0' x).2 (Or.inl ((sfold x).1 a))
    · by_cases ei : i = k
      · exact (sf0' x).2 (Or.inr (by rw [← hi, ei, hg]))
      · exact absurd ((hq i ei).1.symm.trans hi).symm x0

/-- The push, but for the class's list: `k`'s object goes back on
its frame's free objects. -/
theorem Lists.push_core (h : Lists g V L P) (k : Fin n)
    (hq : ∀ j, j ≠ k → (V j).grow = 0 ∧ (V j).top = none ∧ (V j).own = 0) (hk : (V k).grow = 0)
    {p : Nat} (hp : (V k).hold = p) (hp0 : p ≠ 0)
    (w1 : ∀ x, g' "fown" x = g "fown" x) (w2 : ∀ x, g' "faux" x = g "faux" x)
    (w3 : ∀ x, g' "onext" x = if x = p then g "mhead" (frameOf p) else g "onext" x)
    (w4 : ∀ x, g' "mhead" x = if x = frameOf p then p else g "mhead" x)
    (w5 : ∀ x, g' "minuse" x =
      if x = frameOf p then g "minuse" (frameOf p) - 1 else g "minuse" x)
    {P' : Nat → List Nat} (dl' : ∀ c, c < 8 → DLs g' 0 (g' "pl" c) (P' c) ∧ (P' c).Nodup)
    (mem' : ∀ c x, c < 8 → (x ∈ P' c ↔ SF0 g x ∧ g "faux" x = c ∧ g' "mhead" x ≠ 0)) :
    Stable g' (upd V k View.idle) := by
  have gq : ∀ j, (V j).grow = 0 := fun j => by
    by_cases e : j = k
    · exact e ▸ hk
    · exact (hq j e).1
  obtain ⟨hsf, hslot, hnl, -⟩ := h.held k (hp ▸ hp0)
  rw [hp] at hsf hslot hnl
  have hfr := h.fr _ hsf
  have hcnt : (L (frameOf p)).length + 1 ≤ NO (g "faux" (frameOf p)) := by
    have := slots_le (c := g "faux" (frameOf p)) (f := frameOf p) (NO (g "faux" (frameOf p)))
      (p :: L (frameOf p)) (List.nodup_cons.2 ⟨hnl, hfr.nd⟩) (fun x hx => by
        rcases List.mem_cons.1 hx with e | hx
        · exact e ▸ hslot
        · exact hfr.slot x hx)
    simpa using this
  have sf0 : ∀ x, SF0 g' x ↔ SF0 g x := fun x => by unfold SF0; rw [w1, w2]
  have hd : ∀ j, (upd V k View.idle j).hold = if j = k then 0 else (V j).hold := fun j => by
    by_cases e : j = k <;> simp [e, View.idle]
  refine ⟨upd L (frameOf p) (p :: L (frameOf p)), P', Lists.ofQuiet (fun j => ?_) (fun x hx => ?_)
    (fun j hj => ?_) (fun x hx o ho => ?_) (fun i j hij hi => ?_) dl' (fun c' x hc' => ?_)
    (fun x hx => ?_)⟩
  · by_cases e : j = k
    · subst e; simp [View.idle]
    · simp only [upd_ne _ _ _ _ e]; exact hq j e
  · have hx' := ((sf0 x).1 hx).sfq gq
    by_cases e : x = frameOf p
    · subst e
      simp only [upd_same]
      exact
        { ch := by
            rw [w4]; simp only [↓reduceIte]
            refine Chain.cons (h' := g "mhead" (frameOf p)) hp0
              (by show g' "onext" p = g "mhead" (frameOf p); simp [w3]) ?_
            exact hfr.ch.congr_on (R' := Nxt g') (fun a ha b => by
              show g "onext" a = b ↔ g' "onext" a = b
              rw [w3]; simp [show a ≠ p from fun e => hnl (e ▸ ha)])
          nd := List.nodup_cons.2 ⟨hnl, hfr.nd⟩
          slot := fun o ho => by
            rw [w2]
            rcases List.mem_cons.1 ho with e | ho
            · exact e ▸ hslot
            · exact hfr.slot o ho
          cnt := by
            rw [w5, w2]; simp only [↓reduceIte, List.length_cons]
            have := hfr.cnt; omega }
    · simp only [upd_ne _ _ _ _ e]
      exact (h.fr x hx').congr (by rw [w4]; simp [e]) (w2 x) (by rw [w5]; simp [e])
        (fun o ho => by
          rw [w3]; simp [show o ≠ p from fun eo => e (by rw [← h.free_frame hx' ho, eo])])
  · rw [hd] at hj ⊢
    by_cases e : j = k
    · simp [e] at hj
    · simp only [e, ↓reduceIte] at hj ⊢
      obtain ⟨a, b, d, d4⟩ := h.held j hj
      refine ⟨(sf0 _).2 a.sf0, by rw [w2]; exact b, ?_, by rw [w2]; simp [e]; exact d4⟩
      by_cases e2 : frameOf (V j).hold = frameOf p
      · rw [e2] at d ⊢; simp only [upd_same]
        intro hm
        rcases List.mem_cons.1 hm with e3 | hm
        · exact h.apart j k e hj (e3.trans hp.symm)
        · exact d hm
      · simp only [upd_ne _ _ _ _ e2]; exact d
  · rw [w2] at ho
    have hx' := ((sf0 x).1 hx).sfq gq
    by_cases e : x = frameOf p
    · subst e
      simp only [upd_same]
      rcases h.cover _ hx' o ho with hm | ⟨j, hj⟩
      · exact Or.inl (List.mem_cons_of_mem _ hm)
      · by_cases ej : j = k
        · exact Or.inl (by rw [← hj, ej, hp]; exact List.mem_cons_self)
        · exact Or.inr ⟨j, by rw [hd]; simp [ej]; exact hj⟩
    · simp only [upd_ne _ _ _ _ e]
      rcases h.cover _ hx' o ho with hm | ⟨j, hj⟩
      · exact Or.inl hm
      · have ej : j ≠ k := fun ej => e (by
          rw [← ho.frame hx'.2.2.1 hx'.1, ← hj, ej, hp])
        exact Or.inr ⟨j, by rw [hd]; simp [ej]; exact hj⟩
  · rw [hd] at hi ⊢; rw [hd]
    by_cases ei : i = k
    · simp [ei] at hi
    · simp only [ei, ↓reduceIte] at hi ⊢
      by_cases ej : j = k
      · simp only [ej, ↓reduceIte]; exact hi
      · simp only [ej, ↓reduceIte]; exact h.apart i j hij hi
  · rw [sf0, w2]; exact mem' c' x hc'
  · rw [w1] at hx
    rcases h.all x hx with a | ⟨x0, i, hi⟩
    · exact (sf0 x).2 a.sf0
    · exact absurd ((gq i).symm.trans hi).symm x0

/-- An object back in a frame that had a free one already and keeps
one out, or is its class's only listed frame. -/
theorem Lists.push_keep (h : Lists g V L P) (k : Fin n)
    (hq : ∀ j, j ≠ k → (V j).grow = 0 ∧ (V j).top = none ∧ (V j).own = 0) (hk : (V k).grow = 0)
    {p : Nat} (hp : (V k).hold = p) (hp0 : p ≠ 0) (hm : g "mhead" (frameOf p) ≠ 0)
    (w1 : ∀ x, g' "fown" x = g "fown" x) (w2 : ∀ x, g' "faux" x = g "faux" x)
    (w3 : ∀ x, g' "onext" x = if x = p then g "mhead" (frameOf p) else g "onext" x)
    (w4 : ∀ x, g' "mhead" x = if x = frameOf p then p else g "mhead" x)
    (w5 : ∀ x, g' "minuse" x =
      if x = frameOf p then g "minuse" (frameOf p) - 1 else g "minuse" x)
    (w6 : ∀ x, g' "pl" x = g "pl" x) (w7 : ∀ x, g' "mnext" x = g "mnext" x)
    (w8 : ∀ x, g' "mprev" x = g "mprev" x) : Stable g' (upd V k View.idle) := by
  have gq : ∀ j, (V j).grow = 0 := fun j => by
    by_cases e : j = k
    · exact e ▸ hk
    · exact (hq j e).1
  refine h.push_core k hq hk hp hp0 w1 w2 w3 w4 w5 (P' := P)
    (fun c' hc' => h.dl_other hc' (w6 c') (fun x _ => ⟨w8 x, w7 x⟩)) (fun c' x hc' => ?_)
  rw [w4, h.mem c' x hc']
  by_cases e : x = frameOf p
  · subst e
    simp only [↓reduceIte]
    exact ⟨fun ⟨a, b, _⟩ => ⟨a.sf0, b, hp0⟩, fun ⟨a, b, _⟩ => ⟨a.sfq gq, b, hm⟩⟩
  · simp only [e, ↓reduceIte]
    exact ⟨fun ⟨a, b, d⟩ => ⟨a.sf0, b, d⟩, fun ⟨a, b, d⟩ => ⟨a.sfq gq, b, d⟩⟩

/-- An object back in a frame that had none free: the frame joins
its class's list at the head. -/
theorem Lists.push_join (h : Lists g V L P) (k : Fin n)
    (hq : ∀ j, j ≠ k → (V j).grow = 0 ∧ (V j).top = none ∧ (V j).own = 0) (hk : (V k).grow = 0)
    {p : Nat} (hp : (V k).hold = p) (hp0 : p ≠ 0) (hm : g "mhead" (frameOf p) = 0)
    (w1 : ∀ x, g' "fown" x = g "fown" x) (w2 : ∀ x, g' "faux" x = g "faux" x)
    (w3 : ∀ x, g' "onext" x = if x = p then g "mhead" (frameOf p) else g "onext" x)
    (w4 : ∀ x, g' "mhead" x = if x = frameOf p then p else g "mhead" x)
    (w5 : ∀ x, g' "minuse" x =
      if x = frameOf p then g "minuse" (frameOf p) - 1 else g "minuse" x)
    (w6 : ∀ x, g' "pl" x = if x = g "faux" (frameOf p) then frameOf p else g "pl" x)
    (w7 : ∀ x, g' "mnext" x =
      if x = frameOf p then g "pl" (g "faux" (frameOf p)) else g "mnext" x)
    (w8 : ∀ x, g' "mprev" x = if x = frameOf p then 0
      else if x = g "pl" (g "faux" (frameOf p)) ∧ g "pl" (g "faux" (frameOf p)) ≠ 0 then frameOf p
      else g "mprev" x) : Stable g' (upd V k View.idle) := by
  have gq : ∀ j, (V j).grow = 0 := fun j => by
    by_cases e : j = k
    · exact e ▸ hk
    · exact (hq j e).1
  obtain ⟨hsf, -, -⟩ := h.held k (hp ▸ hp0)
  rw [hp] at hsf
  have hc := hsf.2.2.1
  obtain ⟨hdl, hnd⟩ := h.dl _ hc
  have hfn : frameOf p ∉ P (g "faux" (frameOf p)) := fun hx => (h.cls hc hx).2.2 hm
  have hf0 : frameOf p ≠ 0 := hsf.1.1
  have hnx : g "pl" (g "faux" (frameOf p)) = 0 ∨
      g "pl" (g "faux" (frameOf p)) ∈ P (g "faux" (frameOf p)) := by
    rcases hdl.head with ⟨e, -⟩ | ⟨-, r, hr⟩
    · exact Or.inl e
    · exact Or.inr (by rw [hr]; exact List.mem_cons_self)
  refine h.push_core k hq hk hp hp0 w1 w2 w3 w4 w5
    (P' := upd P (g "faux" (frameOf p)) (frameOf p :: P (g "faux" (frameOf p))))
    (fun c' hc' => ?_) (fun c' x hc' => ?_)
  · by_cases e : c' = g "faux" (frameOf p)
    · subst e
      simp only [upd_same]
      refine ⟨⟨by rw [w6]; simp, hf0, by rw [w8]; simp, ?_⟩, List.nodup_cons.2 ⟨hfn, hnd⟩⟩
      rw [w7]; simp only [↓reduceIte]
      refine hdl.reprev (fun x hx => ?_) (fun x hx hxh => ?_) (fun h0 => ?_) hnd
      · rw [w7]; simp [show x ≠ frameOf p from fun e => hfn (e ▸ hx)]
      · rw [w8]; simp [show x ≠ frameOf p from fun e => hfn (e ▸ hx), hxh]
      · have hne : g "pl" (g "faux" (frameOf p)) ≠ frameOf p := fun e => by
          have := hnx.resolve_left h0
          rw [e] at this; exact hfn this
        rw [w8]; simp [hne, h0]
    · simp only [upd_ne _ _ _ _ e]
      refine h.dl_other hc' (by rw [w6]; simp [e]) (fun x hx => ?_)
      have hxc := h.cls hc' hx
      have hxf : x ≠ frameOf p := fun e' => e (by rw [← hxc.2.1, e'])
      have hxn : ¬ (x = g "pl" (g "faux" (frameOf p)) ∧ g "pl" (g "faux" (frameOf p)) ≠ 0) :=
        fun ⟨e1, e2⟩ => e (by rw [← hxc.2.1, e1, (h.cls hc (hnx.resolve_left e2)).2.1])
      rw [w7, w8]; simp [hxf, hxn]
  · rw [w4]
    by_cases e : c' = g "faux" (frameOf p)
    · subst e
      simp only [upd_same, List.mem_cons]
      constructor
      · rintro (ex | hx)
        · subst ex; exact ⟨hsf.sf0, rfl, by simp; exact hp0⟩
        · obtain ⟨a, b, d⟩ := h.cls hc' hx
          have hxf : x ≠ frameOf p := fun e => hfn (e ▸ hx)
          exact ⟨a.sf0, b, by simp [hxf]; exact d⟩
      · rintro ⟨a, b, d⟩
        by_cases ex : x = frameOf p
        · exact Or.inl ex
        · simp [ex] at d
          exact Or.inr ((h.mem _ x hc').2 ⟨a.sfq gq, b, d⟩)
    · simp only [upd_ne _ _ _ _ e]
      rw [h.mem c' x hc']
      constructor
      · rintro ⟨a, b, d⟩
        have hxf : x ≠ frameOf p := fun e' => e (by rw [← b, e'])
        exact ⟨a.sf0, b, by simp [hxf]; exact d⟩
      · rintro ⟨a, b, d⟩
        have hxf : x ≠ frameOf p := fun e' => e (by rw [← b, e'])
        simp [hxf] at d
        exact ⟨a.sfq gq, b, d⟩

/-- The last object of a frame comes back and the frame goes to the
frame allocator: it leaves its class's list, its neighbours linked
to each other, and its owner word is cleared. No hand holds an
object of it: its free objects are all its objects. -/
theorem Lists.push_ret (h : Lists g V L P) (k : Fin n)
    (hq : ∀ j, j ≠ k → (V j).grow = 0 ∧ (V j).top = none ∧ (V j).own = 0) (hk : (V k).grow = 0)
    {p : Nat} (hp : (V k).hold = p) (hp0 : p ≠ 0) (hm : g "mhead" (frameOf p) ≠ 0)
    (hn : g "minuse" (frameOf p) - 1 = 0)
    (w1 : ∀ x, g' "fown" x = if x = frameOf p then 0 else g "fown" x)
    (w2 : ∀ x, g' "faux" x = g "faux" x)
    (w3 : ∀ x, x ≠ p → g' "onext" x = g "onext" x)
    (w4 : ∀ x, x ≠ frameOf p → g' "mhead" x = g "mhead" x)
    (w5 : ∀ x, x ≠ frameOf p → g' "minuse" x = g "minuse" x)
    (w6 : ∀ x, g' "pl" x = if x = g "faux" (frameOf p) ∧ g "mprev" (frameOf p) = 0
      then g "mnext" (frameOf p) else g "pl" x)
    (w7 : ∀ x, g' "mnext" x = if x = g "mprev" (frameOf p) ∧ g "mprev" (frameOf p) ≠ 0
      then g "mnext" (frameOf p) else g "mnext" x)
    (w8 : ∀ x, g' "mprev" x = if x = g "mnext" (frameOf p) ∧ g "mnext" (frameOf p) ≠ 0
      then g "mprev" (frameOf p) else g "mprev" x) : Stable g' (upd V k View.idle) := by
  have gq : ∀ j, (V j).grow = 0 := fun j => by
    by_cases e : j = k
    · exact e ▸ hk
    · exact (hq j e).1
  obtain ⟨hsf, hslot, hnl, -⟩ := h.held k (hp ▸ hp0)
  rw [hp] at hsf hslot hnl
  have hc := hsf.2.2.1
  have hfr := h.fr _ hsf
  obtain ⟨hdl, hnd⟩ := h.dl _ hc
  have hfP : frameOf p ∈ P (g "faux" (frameOf p)) := (h.mem _ _ hc).2 ⟨hsf, rfl, hm⟩
  have hnd1 : (p :: L (frameOf p)).Nodup := List.nodup_cons.2 ⟨hnl, hfr.nd⟩
  have hsl1 : ∀ x, x ∈ p :: L (frameOf p) → Slot (g "faux" (frameOf p)) (frameOf p) x :=
    fun x hx => by
      rcases List.mem_cons.1 hx with e | hx
      · exact e ▸ hslot
      · exact hfr.slot x hx
  have hfull : NO (g "faux" (frameOf p)) ≤ (p :: L (frameOf p)).length := by
    have h1 := slots_le (c := g "faux" (frameOf p)) (f := frameOf p) _ _ hnd1 hsl1
    have h2 := hfr.cnt
    simp only [List.length_cons] at h1 ⊢; omega
  -- no other hand in the frame
  have hnone : ∀ j, j ≠ k → (V j).hold ≠ 0 → frameOf (V j).hold ≠ frameOf p := fun j hj hj0 e => by
    obtain ⟨-, b, d, -⟩ := h.held j hj0
    rw [e] at b d
    rcases List.mem_cons.1 (slots_full hnd1 hsl1 hfull b) with e3 | hm'
    · exact h.apart j k hj hj0 (e3.trans hp.symm)
    · exact d hm'
  have sf0' : ∀ x, SF0 g' x ↔ SF0 g x ∧ x ≠ frameOf p := fun x => by
    unfold SF0; rw [w1, w2]
    by_cases e : x = frameOf p <;> simp [e]
  have hd : ∀ j, (upd V k View.idle j).hold = if j = k then 0 else (V j).hold := fun j => by
    by_cases e : j = k <;> simp [e, View.idle]
  have h0P : (0 : Nat) ∉ P (g "faux" (frameOf p)) := fun h0 => hdl.ne_zero 0 h0 rfl
  have hlinks := hdl.links _ hfP
  have hhead : g "pl" (g "faux" (frameOf p)) = frameOf p ↔ g "mprev" (frameOf p) = 0 :=
    ⟨fun e => by
       have hm' : g "pl" (g "faux" (frameOf p)) ∈ P (g "faux" (frameOf p)) := by
         rw [e]; exact hfP
       have := hdl.head_prev hm'
       rw [e] at this; exact this,
     fun e => hdl.head_of_prev hfP e h0P⟩
  refine ⟨L, upd P (g "faux" (frameOf p)) ((P (g "faux" (frameOf p))).erase (frameOf p)),
    Lists.ofQuiet (fun j => ?_) (fun x hx => ?_) (fun j hj => ?_) (fun x hx o ho => ?_)
    (fun i j hij hi => ?_) (fun c' hc' => ?_) (fun c' x hc' => ?_) (fun x hx => ?_)⟩
  · by_cases e : j = k
    · subst e; simp [View.idle]
    · simp only [upd_ne _ _ _ _ e]; exact hq j e
  · obtain ⟨a, e⟩ := (sf0' x).1 hx
    have hx' := a.sfq gq
    exact (h.fr x hx').congr (w4 x e) (w2 x) (w5 x e) (fun o ho =>
      w3 o (fun eo => e (by rw [← h.free_frame hx' ho, eo])))
  · rw [hd] at hj ⊢
    by_cases e : j = k
    · simp [e] at hj
    · simp only [e, ↓reduceIte] at hj ⊢
      obtain ⟨a, b, d, d4⟩ := h.held j hj
      exact ⟨(sf0' _).2 ⟨a.sf0, hnone j e hj⟩, by rw [w2]; exact b, d,
        by rw [w2]; simp [e]; exact d4⟩
  · rw [w2] at ho
    obtain ⟨a, e⟩ := (sf0' x).1 hx
    have hx' := a.sfq gq
    rcases h.cover _ hx' o ho with hm | ⟨j, hj⟩
    · exact Or.inl hm
    · have ej : j ≠ k := fun ej => e (by
        rw [← ho.frame hx'.2.2.1 hx'.1, ← hj, ej, hp])
      exact Or.inr ⟨j, by rw [hd]; simp [ej]; exact hj⟩
  · rw [hd] at hi ⊢; rw [hd]
    by_cases ei : i = k
    · simp [ei] at hi
    · simp only [ei, ↓reduceIte] at hi ⊢
      by_cases ej : j = k
      · simp only [ej, ↓reduceIte]; exact hi
      · simp only [ej, ↓reduceIte]; exact h.apart i j hij hi
  · by_cases e : c' = g "faux" (frameOf p)
    · subst e
      simp only [upd_same]
      refine ⟨?_, hnd.erase _⟩
      have := hdl.remove (g' := g') hnd hfP h0P (fun x hx hxf => ?_) (fun x hx hxf => ?_)
      · rw [w6]; simp only [true_and]
        by_cases e0 : g "mprev" (frameOf p) = 0
        · simp only [e0, ↓reduceIte]; simpa [hhead.2 e0] using this
        · simp only [e0, ↓reduceIte]
          simpa [show g "pl" (g "faux" (frameOf p)) ≠ frameOf p from fun e => e0 (hhead.1 e)]
            using this
      · have hx0 := hdl.ne_zero x hx
        rw [w7]
        by_cases e1 : x = g "mprev" (frameOf p)
        · simp [e1, show g "mprev" (frameOf p) ≠ 0 from e1 ▸ hx0]
        · simp [e1]
      · have hx0 := hdl.ne_zero x hx
        rw [w8]
        by_cases e1 : x = g "mnext" (frameOf p)
        · simp [e1, show g "mnext" (frameOf p) ≠ 0 from e1 ▸ hx0]
        · simp [e1]
    · simp only [upd_ne _ _ _ _ e]
      refine h.dl_other hc' (by rw [w6]; simp [e]) (fun x hx => ?_)
      have hxc := h.cls hc' hx
      have hcls : ∀ y, y ∈ P (g "faux" (frameOf p)) → x ≠ y := fun y hy exy =>
        e (by rw [← hxc.2.1, exy, (h.cls hc hy).2.1])
      have hx0 := (h.dl c' hc').1.ne_zero x hx
      have h7 : ¬ (x = g "mprev" (frameOf p) ∧ g "mprev" (frameOf p) ≠ 0) := fun ⟨e1, e2⟩ =>
        hcls _ (hlinks.1.resolve_left e2) e1
      have h8 : ¬ (x = g "mnext" (frameOf p) ∧ g "mnext" (frameOf p) ≠ 0) := fun ⟨e1, e2⟩ =>
        hcls _ (hlinks.2.resolve_left e2) e1
      rw [w7, w8]; simp [h7, h8]
  · rw [sf0', w2]
    by_cases e : c' = g "faux" (frameOf p)
    · subst e
      simp only [upd_same]
      rw [hnd.mem_erase_iff]
      constructor
      · rintro ⟨hxf, hx⟩
        obtain ⟨a, b, d⟩ := h.cls hc' hx
        exact ⟨⟨a.sf0, hxf⟩, b, by rw [w4 x hxf]; exact d⟩
      · rintro ⟨⟨a, hxf⟩, b, d⟩
        rw [w4 x hxf] at d
        exact ⟨hxf, (h.mem _ x hc').2 ⟨a.sfq gq, b, d⟩⟩
    · simp only [upd_ne _ _ _ _ e]
      rw [h.mem c' x hc']
      constructor
      · rintro ⟨a, b, d⟩
        have hxf : x ≠ frameOf p := fun e' => e (by rw [← b, e'])
        exact ⟨⟨a.sf0, hxf⟩, b, by rw [w4 x hxf]; exact d⟩
      · rintro ⟨⟨a, hxf⟩, b, d⟩
        rw [w4 x hxf] at d
        exact ⟨a.sfq gq, b, d⟩
  · rw [w1] at hx
    by_cases e : x = frameOf p
    · simp [e] at hx
    · simp only [e, ↓reduceIte] at hx
      rcases h.all x hx with a | ⟨x0, i, hi⟩
      · exact (sf0' x).2 ⟨a.sf0, e⟩
      · exact absurd ((gq i).symm.trans hi).symm x0

/-! ## What the theorems read -/

/-- Two objects in hands do not overlap. -/
theorem Lists.hands_apart (h : Lists g V L P) {i j : Fin n} (hij : i ≠ j)
    (hi : (V i).hold ≠ 0) (hj : (V j).hold ≠ 0) :
    (V i).hold + SZ (g "faux" (frameOf (V i).hold)) ≤ (V j).hold ∨
    (V j).hold + SZ (g "faux" (frameOf (V j).hold)) ≤ (V i).hold := by
  obtain ⟨a, b, -, -⟩ := h.held i hi
  obtain ⟨a', b', -, -⟩ := h.held j hj
  have hne := h.apart i j hij hi
  by_cases e : frameOf (V i).hold = frameOf (V j).hold
  · rw [e] at b ⊢
    exact b.apart a'.2.2.1 b' hne
  · have b1 := b.bounds a.2.2.1
    have b2 := b'.bounds a'.2.2.1
    have f1 := a.1.2
    have f2 := a'.1.2
    omega

end MemoryManagement.Slab2
