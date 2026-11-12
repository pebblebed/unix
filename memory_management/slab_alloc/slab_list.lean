-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Sem
import model.Chain

/-!
# memory_management/slab_alloc/slab_list.lean

The slab's lists as chains of objects in frames, and one lemma for
each thing a section does to them. No program here: memory, a view
of each CPU, and what `Stable` says of the two.

An object is its address. Its frame is the address rounded down to
FRAME_SIZE (`frameOf`); the frame's two words the slab reads are
`fown`, the owner tag the frame allocator keeps, and `faux`, the size
class the slab carved it into. An object of class `c` is `SZ c` bytes
at a multiple of `SZ c` inside its frame (`Obj`), so two objects of
one frame are apart by arithmetic and two of different frames by the
frames (`Obj.apart`).

A view is what the lists read of a CPU: the object it holds and the
class it was asked for (`hold`, `hc`), the frame it has claimed and
is carving and the mark below which the frame's objects are on a
list (`grow`, `goff`), and the head it has just read (`top`).

`Stable`: each class's free objects are a chain from its head with
no repeats, every free and every held object is an `Obj` of its
class below every carve mark, no held object is free or held twice,
a claimed frame is the slab's, a head just read is the head, and the
count: the bytes of the frames taken for a class, with the frame
being carved counted up to its mark, are the class's objects, free
and held.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

namespace MemoryManagement.Slab
open Model

/-- What the lists read of a CPU. -/
structure View where
  hold : Nat
  hc : Nat
  grow : Nat
  goff : Nat
  top : Option (Nat × Nat)

/-- A CPU that holds nothing. -/
def View.idle : View := ⟨0, 0, 0, 0, none⟩

/-- The size of class `c`'s objects: 16, 32, ..., 2048. -/
def SZ (c : Nat) : Nat := 16 * 2 ^ c

theorem SZ_zero : SZ 0 = 16 := rfl
theorem SZ_succ (c : Nat) : SZ (c + 1) = SZ c + SZ c := by
  simp only [SZ, Nat.pow_succ]; omega

theorem SZ_cases {c : Nat} (h : c < 8) :
    (c = 0 ∧ SZ c = 16) ∨ (c = 1 ∧ SZ c = 32) ∨ (c = 2 ∧ SZ c = 64) ∨ (c = 3 ∧ SZ c = 128) ∨
    (c = 4 ∧ SZ c = 256) ∨ (c = 5 ∧ SZ c = 512) ∨ (c = 6 ∧ SZ c = 1024) ∨
    (c = 7 ∧ SZ c = 2048) := by
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [SZ]

theorem SZ_le {c : Nat} (h : c < 8) : 16 ≤ SZ c ∧ SZ c ≤ 2048 := by
  have := SZ_cases h; omega

/-- A frame, by its address: a nonzero multiple of FRAME_SIZE. -/
def IsFrame (f : Nat) : Prop := f ≠ 0 ∧ f % 4096 = 0
/-- The frame an address lies in. -/
def frameOf (o : Nat) : Nat := o - o % 4096

/-- `o` is an object of class `c`: in a frame the slab owns and carved
for that class, at a multiple of the class's size, whole inside the
frame, and below the mark of whoever is carving the frame. -/
def Obj {n : Nat} (g : Store) (V : Fin n → View) (c o : Nat) : Prop :=
  c < 8 ∧ IsFrame (frameOf o) ∧ g "fown" (frameOf o) = 2 ∧ g "faux" (frameOf o) = c ∧
  (o % 4096) % SZ c = 0 ∧ o % 4096 + SZ c ≤ 4096 ∧
  ∀ j, (V j).grow = frameOf o → o % 4096 < (V j).goff

/-- The sum over the CPUs of `h` of each one's view. -/
def vsum {n : Nat} (V : Fin n → View) (h : View → Nat) : Nat :=
  ((List.finRange n).map (fun j => h (V j))).sum

theorem vsum_congr {n : Nat} {V V' : Fin n → View} {h h' : View → Nat}
    (e : ∀ j, h' (V' j) = h (V j)) : vsum V' h' = vsum V h := by
  unfold vsum; congr 1; exact List.map_congr_left (fun j _ => e j)

theorem sum_map_upd {n : Nat} (V : Fin n → View) (k : Fin n) (v' : View) (h : View → Nat) :
    ∀ (L : List (Fin n)), L.Nodup →
      (L.map (fun j => h (upd V k v' j))).sum + (if k ∈ L then h (V k) else 0) =
      (L.map (fun j => h (V j))).sum + (if k ∈ L then h v' else 0)
  | [], _ => by simp
  | a :: L, hnd => by
    have ih := sum_map_upd V k v' h L (List.nodup_cons.1 hnd).2
    have hna := (List.nodup_cons.1 hnd).1
    by_cases hak : a = k
    · subst hak
      have hk : ¬ a ∈ L := hna
      simp only [hk, ite_false, Nat.add_zero] at ih
      simp only [List.map_cons, List.sum_cons, List.mem_cons, true_or, ite_true, upd_same]
      omega
    · have hu : upd V k v' a = V a := upd_ne _ _ _ _ hak
      have hmem : (k ∈ a :: L) ↔ (k ∈ L) := by
        simp only [List.mem_cons]; exact ⟨fun h => h.resolve_left (fun e => hak e.symm), Or.inr⟩
      simp only [List.map_cons, List.sum_cons, hu]
      by_cases hk : k ∈ L
      · simp only [hmem, hk, ite_true] at ih ⊢; omega
      · simp only [hmem, hk, ite_false, Nat.add_zero] at ih ⊢; omega

/-- One CPU's view changing moves the sum by the difference. -/
theorem vsum_upd {n : Nat} (V : Fin n → View) (k : Fin n) (v' : View) (h : View → Nat) :
    vsum (upd V k v') h + h (V k) = vsum V h + h v' := by
  have := sum_map_upd V k v' h (List.finRange n) (List.nodup_finRange n)
  simp only [List.mem_finRange, ite_true] at this
  exact this

theorem vsum_zero {n : Nat} {V : Fin n → View} {h : View → Nat} (hz : ∀ j, h (V j) = 0) :
    vsum V h = 0 := by
  unfold vsum
  have : ∀ (L : List (Fin n)), (L.map (fun j => h (V j))).sum = 0 := by
    intro L
    induction L with
    | nil => rfl
    | cons a L ih => simp [hz a, ih]
  exact this _

theorem vsum_upd_eq {n : Nat} (V : Fin n → View) (k : Fin n) (v' : View) (h : View → Nat)
    (e : h v' = h (V k)) : vsum (upd V k v') h = vsum V h := by
  have := vsum_upd V k v' h; omega

/-- What a view counts as carved of a frame of class `c`: its mark,
while it carves one. -/
def carvedOf (g : Store) (c : Nat) (v : View) : Nat :=
  if v.grow ≠ 0 ∧ g "faux" v.grow = c then v.goff else 0

/-- What a view counts as held of class `c`. -/
def heldOf (c : Nat) (v : View) : Nat := if v.hold ≠ 0 ∧ v.hc = c then 1 else 0

/-- The link of a free object: its first word. -/
def Nxt (g : Store) (a b : Nat) : Prop := g "onext" a = b

theorem Nxt_functional {g : Store} {a b b' : Nat} (h1 : Nxt g a b) (h2 : Nxt g a b') : b = b' :=
  h1.symm.trans h2

structure Lists {n : Nat} (g : Store) (V : Fin n → View) (Lf : Nat → List Nat) : Prop where
  ch : ∀ c, c < 8 → Chain (Nxt g) (g "fl" c) (Lf c)
  nd : ∀ c, c < 8 → (Lf c).Nodup
  obj : ∀ c, c < 8 → ∀ o, o ∈ Lf c → Obj g V c o
  held : ∀ j, (V j).hold ≠ 0 → Obj g V (V j).hc (V j).hold
  heldNL : ∀ j c, c < 8 → (V j).hold ≠ 0 → (V j).hold ∉ Lf c
  apart : ∀ i j, i ≠ j → (V i).hold ≠ 0 → (V i).hold ≠ (V j).hold
  grow : ∀ j, (V j).grow ≠ 0 → IsFrame (V j).grow ∧ g "fown" (V j).grow = 2
  top : ∀ j c o, (V j).top = some (c, o) → g "fl" c = o
  /-- The count: the bytes of the frames taken for a class, and of
  the one being carved up to its mark, are the class's objects, free
  and held. -/
  cnt : ∀ c, c < 8 → g "taken" c * 4096 + vsum V (carvedOf g c) =
    SZ c * ((Lf c).length + vsum V (heldOf c))

/-- The slab's words outside every section's body. -/
def Stable {n : Nat} (g : Store) (V : Fin n → View) : Prop := ∃ Lf, Lists g V Lf

/-! ## Objects apart -/

/-- Two objects that are not one do not overlap. -/
theorem Obj.apart {n : Nat} {g : Store} {V : Fin n → View} {c c' o o' : Nat}
    (h : Obj g V c o) (h' : Obj g V c' o') (hne : o ≠ o') :
    o + SZ c ≤ o' ∨ o' + SZ c' ≤ o := by
  obtain ⟨hc, -, -, ha, hal, hfit, -⟩ := h
  obtain ⟨hc', -, -, ha', hal', hfit', -⟩ := h'
  by_cases hf : frameOf o = frameOf o'
  · have hcc : c = c' := by rw [← ha, ← ha', hf]
    subst hcc
    unfold frameOf at hf
    rcases SZ_cases hc with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;>
      rw [e] at hal hal' hfit hfit' ⊢ <;> omega
  · unfold frameOf at hf
    omega

/-- An object's class is its frame's. -/
theorem Obj.cls {n : Nat} {g : Store} {V : Fin n → View} {c c' o : Nat}
    (h : Obj g V c o) (h' : Obj g V c' o) : c = c' := by
  rw [← h.2.2.2.1, ← h'.2.2.2.1]

theorem Obj.ne_zero {n : Nat} {g : Store} {V : Fin n → View} {c o : Nat} (h : Obj g V c o) :
    o ≠ 0 := by
  have := h.2.1.1; unfold frameOf at this; omega

/-- An object under another memory and other views that agree on what
it reads. -/
theorem Obj.congr {n : Nat} {g g' : Store} {V V' : Fin n → View} {c o : Nat} (h : Obj g V c o)
    (hown : g' "fown" (frameOf o) = 2) (haux : g' "faux" (frameOf o) = g "faux" (frameOf o))
    (hV : ∀ j, (V' j).grow = frameOf o → o % 4096 < (V' j).goff) : Obj g' V' c o :=
  ⟨h.1, h.2.1, hown, haux.trans h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, hV⟩

/-! ## Steps that keep the lists as they are -/

/-- Memory changed off the lists: the heads are the same, the links of
the free objects are the same, and a frame the slab owns is still the
slab's with its class. -/
theorem Lists.congr {n : Nat} {g g' : Store} {V : Fin n → View} {Lf : Nat → List Nat}
    (h : Lists g V Lf) (hfl : ∀ c, g' "fl" c = g "fl" c)
    (hnx : ∀ c, c < 8 → ∀ o, o ∈ Lf c → g' "onext" o = g "onext" o)
    (hown : ∀ f, g "fown" f = 2 → g' "fown" f = 2)
    (haux : ∀ f, g "fown" f = 2 → g' "faux" f = g "faux" f)
    (htk : ∀ c, g' "taken" c = g "taken" c) : Lists g' V Lf where
  ch := fun c hc => by
    rw [hfl]
    exact (h.ch c hc).congr_on fun a ha b => by simp only [Nxt, hnx c hc a ha]
  nd := h.nd
  obj := fun c hc o ho =>
    (h.obj c hc o ho).congr (hown _ (h.obj c hc o ho).2.2.1) (haux _ (h.obj c hc o ho).2.2.1)
      (h.obj c hc o ho).2.2.2.2.2.2
  held := fun j hj =>
    (h.held j hj).congr (hown _ (h.held j hj).2.2.1) (haux _ (h.held j hj).2.2.1)
      (h.held j hj).2.2.2.2.2.2
  heldNL := h.heldNL
  apart := h.apart
  grow := fun j hj => ⟨(h.grow j hj).1, hown _ (h.grow j hj).2⟩
  top := fun j c o ht => by rw [hfl]; exact h.top j c o ht
  cnt := fun c hc => by
    rw [htk, ← h.cnt c hc]
    congr 1
    refine vsum_congr fun j => ?_
    by_cases hg : (V j).grow = 0
    · simp [carvedOf, hg]
    · simp only [carvedOf, haux _ (h.grow j hg).2]

/-- One CPU's view changed in its `top` alone. -/
theorem Lists.setTop {n : Nat} {g : Store} {V : Fin n → View} {Lf : Nat → List Nat}
    (h : Lists g V Lf) (k : Fin n) (v' : View) (h1 : v'.hold = (V k).hold)
    (h2 : v'.hc = (V k).hc) (h3 : v'.grow = (V k).grow) (h4 : v'.goff = (V k).goff)
    (ht : ∀ c o, v'.top = some (c, o) → g "fl" c = o) : Lists g (upd V k v') Lf := by
  have hV : ∀ c o, Obj g V c o → Obj g (upd V k v') c o := fun c o ho =>
    ho.congr ho.2.2.1 rfl fun j hj => by
      by_cases hjk : j = k
      · subst hjk; simp only [upd_same] at hj ⊢; rw [h4]; exact ho.2.2.2.2.2.2 j (h3 ▸ hj)
      · simp only [upd_apply, hjk, ite_false] at hj ⊢; exact ho.2.2.2.2.2.2 j hj
  have hh : ∀ j, (upd V k v' j).hold = (V j).hold := fun j => by
    by_cases hjk : j = k
    · subst hjk; simp [h1]
    · simp [upd_apply, hjk]
  have hhc : ∀ j, (upd V k v' j).hc = (V j).hc := fun j => by
    by_cases hjk : j = k
    · subst hjk; simp [h2]
    · simp [upd_apply, hjk]
  have hcnt : ∀ (f : View → Nat), f v' = f (V k) → vsum (upd V k v') f = vsum V f := fun f e => by
    have := vsum_upd V k v' f; omega
  refine ⟨h.ch, h.nd, fun c hc o ho => hV c o (h.obj c hc o ho), fun j hj => ?_, fun j c hc hj => ?_,
    fun i j hij hi => ?_, fun j hj => ?_, fun j c o ht' => ?_, fun c hc => ?_⟩
  rotate_right
  · rw [hcnt _ (by simp [carvedOf, h3, h4]), hcnt _ (by simp [heldOf, h1, h2])]; exact h.cnt c hc
  · rw [hh] at hj ⊢; rw [hhc]; exact hV _ _ (h.held j hj)
  · rw [hh] at hj ⊢; exact h.heldNL j c hc hj
  · rw [hh] at hi ⊢; rw [hh]; exact h.apart i j hij hi
  · by_cases hjk : j = k
    · subst hjk; simp only [upd_same] at hj ⊢; rw [h3] at hj ⊢; exact h.grow j hj
    · simp only [upd_apply, hjk, ite_false] at hj ⊢; exact h.grow j hj
  · by_cases hjk : j = k
    · subst hjk; simp only [upd_same] at ht'; exact ht c o ht'
    · simp only [upd_apply, hjk, ite_false] at ht'; exact h.top j c o ht'

theorem carvedOf_congr {g g' : Store} (c : Nat) (e : ∀ f, g' "faux" f = g "faux" f) :
    carvedOf g' c = carvedOf g c := by
  funext v; simp only [carvedOf, e]

theorem Nxt_set {g : Store} {x : String} {i v : Nat} (hx : x ≠ "onext") :
    Nxt (g.set x i v) = Nxt g := by
  funext a b; simp [Nxt, Store.set_def, Ne.symm hx]

theorem frameOf_add {f off : Nat} (hf : IsFrame f) (ho : off < 4096) :
    frameOf (f + off) = f ∧ (f + off) % 4096 = off := by
  obtain ⟨-, h2⟩ := hf
  unfold frameOf
  omega

/-- The step that claims a frame: its owner word was 0 and is the
slab's, and the claimer's view names it with nothing carved. -/
theorem Stable.claim {n : Nat} {g : Store} {V : Fin n → View} (h : Stable g V) (k : Fin n)
    {f : Nat} (hf : IsFrame f) (h0 : g "fown" f = 0) (hk : V k = View.idle) :
    Stable (g.set "fown" f 2) (upd V k ⟨0, 0, f, 0, none⟩) := by
  obtain ⟨Lf, h⟩ := h
  have hO : ∀ c o, Obj g V c o → Obj (g.set "fown" f 2) (upd V k ⟨0, 0, f, 0, none⟩) c o := by
    intro c o ho
    have hne : frameOf o ≠ f := fun e => by have := ho.2.2.1; rw [e, h0] at this; cases this
    refine ho.congr (by simp [Store.set_def, hne, ho.2.2.1]) (by simp [Store.set_def]) fun j hj => ?_
    by_cases hjk : j = k
    · subst hjk; simp only [upd_same] at hj; exact absurd hj.symm hne
    · simp only [upd_apply, hjk, ite_false] at hj ⊢; exact ho.2.2.2.2.2.2 j hj
  have hV : ∀ j, j ≠ k → upd V k ⟨0, 0, f, 0, none⟩ j = V j := fun j hjk => by simp [upd_apply, hjk]
  have hk0 : (V k).hold = 0 := by rw [hk]; rfl
  refine ⟨Lf, fun c hc => ?_, h.nd, fun c hc o ho => hO c o (h.obj c hc o ho), fun j hj => ?_,
    fun j c hc hj => ?_, fun i j hij hi => ?_, fun j hj => ?_, fun j c o ht => ?_, fun c hc => ?_⟩
  rotate_right
  · have hcar : carvedOf (g.set "fown" f 2) c = carvedOf g c :=
      carvedOf_congr c (fun _ => by simp [Store.set_def])
    rw [hcar, vsum_upd_eq _ _ _ (carvedOf g c) (by simp [carvedOf, hk, View.idle]),
      vsum_upd_eq _ _ _ (heldOf c) (by simp [heldOf, hk, View.idle])]
    simpa [Store.set_def] using h.cnt c hc
  · rw [Nxt_set (by decide)]; simpa [Store.set_def] using h.ch c hc
  · by_cases hjk : j = k
    · subst hjk; simp at hj
    · rw [hV j hjk] at hj ⊢; exact hO _ _ (h.held j hj)
  · by_cases hjk : j = k
    · subst hjk; simp at hj
    · rw [hV j hjk] at hj ⊢; exact h.heldNL j c hc hj
  · by_cases hik : i = k
    · subst hik; simp at hi
    · rw [hV i hik] at hi ⊢
      by_cases hjk : j = k
      · subst hjk; simpa using hi
      · rw [hV j hjk]; exact h.apart i j hij hi
  · by_cases hjk : j = k
    · subst hjk; simp [Store.set_def, hf]
    · rw [hV j hjk] at hj ⊢
      have := h.grow j hj
      refine ⟨this.1, ?_⟩
      simp only [Store.set_def]; split
      · rfl
      · exact this.2
  · by_cases hjk : j = k
    · subst hjk; simp at ht
    · rw [hV j hjk] at ht; simpa [Store.set_def] using h.top j c o ht

/-- The store of a claimed frame's class, before any of it is carved. -/
theorem Stable.setAux {n : Nat} {g : Store} {V : Fin n → View} (h : Stable g V) (k : Fin n)
    {f c : Nat} (hk : (V k).grow = f) (hg : (V k).goff = 0)
    (hT : ∀ j, j ≠ k → (V j).grow = 0) : Stable (g.set "faux" f c) V := by
  obtain ⟨Lf, h⟩ := h
  have hO : ∀ c' o, Obj g V c' o → Obj (g.set "faux" f c) V c' o := by
    intro c' o ho
    have hne : frameOf o ≠ f := fun e => by
      have := ho.2.2.2.2.2.2 k (hk.trans e.symm); omega
    exact ho.congr (by simp [Store.set_def, ho.2.2.1]) (by simp [Store.set_def, hne])
      ho.2.2.2.2.2.2
  refine ⟨Lf, fun c' hc => ?_, h.nd, fun c' hc o ho => hO c' o (h.obj c' hc o ho),
    fun j hj => hO _ _ (h.held j hj), h.heldNL, h.apart, fun j hj => ?_, fun j c' o ht => ?_,
    fun c' hc' => ?_⟩
  rotate_right
  · have e : vsum V (carvedOf (g.set "faux" f c) c') = vsum V (carvedOf g c') := by
      refine vsum_congr fun j => ?_
      by_cases hjk : j = k
      · subst hjk; simp [carvedOf, hg]
      · simp [carvedOf, hT j hjk]
    rw [e]; simpa [Store.set_def] using h.cnt c' hc'
  · rw [Nxt_set (by decide)]; simpa [Store.set_def] using h.ch c' hc
  · simpa [Store.set_def] using h.grow j hj
  · simpa [Store.set_def] using h.top j c' o ht

/-- One more object of a frame being carved: pushed on its class's
list, the carve mark past it. -/
theorem Stable.carve {n : Nat} {g : Store} {V : Fin n → View} (h : Stable g V) (k : Fin n)
    {f c off : Nat} (hk : V k = ⟨0, 0, f, off, none⟩) (hf0 : f ≠ 0)
    (hT : ∀ j, j ≠ k → (V j).top = none ∧ (V j).grow = 0)
    (hc : c < 8) (haux : g "faux" f = c) (hal : off % SZ c = 0) (hfit : off + SZ c ≤ 4096) :
    Stable ((g.set "onext" (f + off) (g "fl" c)).set "fl" c (f + off))
      (upd V k ⟨0, 0, f, off + SZ c, none⟩) := by
  obtain ⟨Lf, h⟩ := h
  have hsz := SZ_le hc
  have hgk : (V k).grow = f := by rw [hk]
  have hgo : (V k).goff = off := by rw [hk]
  obtain ⟨hfr, hown⟩ := h.grow k (by rw [hgk]; exact hf0)
  rw [hgk] at hfr hown
  obtain ⟨hfo, hmod⟩ := frameOf_add hfr (show off < 4096 by omega)
  -- the new object is on no list and in no hand
  have hfresh : ∀ c', ¬ Obj g V c' (f + off) := fun c' ho => by
    have := ho.2.2.2.2.2.2 k (hgk.trans hfo.symm); rw [hgo, hmod] at this; omega
  have hV : ∀ j, j ≠ k → upd V k ⟨0, 0, f, off + SZ c, none⟩ j = V j := fun j hjk => by
    simp [upd_apply, hjk]
  have hO : ∀ c' o, Obj g V c' o →
      Obj ((g.set "onext" (f + off) (g "fl" c)).set "fl" c (f + off))
        (upd V k ⟨0, 0, f, off + SZ c, none⟩) c' o := by
    intro c' o ho
    refine ho.congr (by simp [Store.set_def, ho.2.2.1]) (by simp [Store.set_def]) fun j hj => ?_
    by_cases hjk : j = k
    · subst hjk; simp only [upd_same] at hj ⊢
      have := ho.2.2.2.2.2.2 j (hgk.trans hj); rw [hgo] at this; omega
    · rw [hV j hjk] at hj ⊢; exact ho.2.2.2.2.2.2 j hj
  have hnx : ∀ c', c' < 8 → ∀ a, a ∈ Lf c' → ∀ b,
      Nxt g a b ↔ Nxt ((g.set "onext" (f + off) (g "fl" c)).set "fl" c (f + off)) a b := by
    intro c' hc' a ha b
    have hne : a ≠ f + off := fun e => hfresh c' (e ▸ h.obj c' hc' a ha)
    simp [Nxt, Store.set_def, hne]
  refine ⟨fun c' => if c' = c then (f + off) :: Lf c else Lf c', fun c' hc' => ?_, fun c' hc' => ?_,
    fun c' hc' o ho => ?_, fun j hj => ?_, fun j c' hc' hj => ?_, fun i j hij hi => ?_,
    fun j hj => ?_, fun j c' o ht => ?_, fun c' hc' => ?_⟩
  rotate_right
  · have hold := h.cnt c' hc'
    have e1 := vsum_upd V k ⟨0, 0, f, off + SZ c, none⟩ (carvedOf g c')
    have hcar : carvedOf ((g.set "onext" (f + off) (g "fl" c)).set "fl" c (f + off)) c'
        = carvedOf g c' := carvedOf_congr c' (fun _ => by simp [Store.set_def])
    rw [hcar, vsum_upd_eq _ _ _ (heldOf c') (by simp [heldOf, hk])]
    have ht : ((g.set "onext" (f + off) (g "fl" c)).set "fl" c (f + off)) "taken" c'
        = g "taken" c' := by simp [Store.set_def]
    rw [ht]
    by_cases hcc : c' = c
    · subst hcc
      simp only [carvedOf, hk, ne_eq, hf0, not_false_eq_true, haux, and_self, ite_true] at e1
      simp only [ite_true, List.length_cons]
      have e3 : SZ c' * ((Lf c').length + 1 + vsum V (heldOf c'))
          = SZ c' * ((Lf c').length + vsum V (heldOf c')) + SZ c' := by
        rw [show (Lf c').length + 1 + vsum V (heldOf c')
          = ((Lf c').length + vsum V (heldOf c')) + 1 by omega, Nat.mul_succ]
      rw [e3]; omega
    · have hne : ¬ (g "faux" f = c') := fun e => hcc (e.symm.trans haux)
      simp only [carvedOf, hk, hne, and_false, ite_false] at e1
      simp only [hcc, ite_false]
      omega
  · by_cases hcc : c' = c
    · subst hcc
      simp only [ite_true]
      have e : ((g.set "onext" (f + off) (g "fl" c')).set "fl" c' (f + off)) "fl" c' = f + off := by
        simp [Store.set_def]
      rw [e]
      refine .cons (by omega) (by simp [Nxt, Store.set_def]) ((h.ch c' hc').congr_on (hnx c' hc'))
    · simp only [hcc, ite_false]
      have e : ((g.set "onext" (f + off) (g "fl" c)).set "fl" c (f + off)) "fl" c' = g "fl" c' := by
        simp [Store.set_def, hcc]
      rw [e]; exact (h.ch c' hc').congr_on (hnx c' hc')
  · by_cases hcc : c' = c
    · subst hcc
      simp only [ite_true]
      exact List.nodup_cons.2 ⟨fun hm => hfresh c' (h.obj c' hc' _ hm), h.nd c' hc'⟩
    · simp only [hcc, ite_false]; exact h.nd c' hc'
  · by_cases hcc : c' = c
    · subst hcc
      simp only [ite_true] at ho
      rcases List.mem_cons.1 ho with rfl | ho
      · refine ⟨hc, by rw [hfo]; exact hfr, by rw [hfo]; simp [Store.set_def, hown],
          by rw [hfo]; simp [Store.set_def, haux], by rw [hmod]; exact hal, by rw [hmod]; exact hfit,
          fun j hj => ?_⟩
        by_cases hjk : j = k
        · subst hjk; simp only [upd_same]; rw [hmod]; omega
        · rw [hV j hjk] at hj; rw [(hT j hjk).2, hfo] at hj; exact absurd hj.symm hf0
      · exact hO _ _ (h.obj c' hc' o ho)
    · simp only [hcc, ite_false] at ho; exact hO _ _ (h.obj c' hc' o ho)
  · by_cases hjk : j = k
    · subst hjk; simp at hj
    · rw [hV j hjk] at hj ⊢; exact hO _ _ (h.held j hj)
  · by_cases hjk : j = k
    · subst hjk; simp at hj
    · rw [hV j hjk] at hj ⊢
      by_cases hcc : c' = c
      · subst hcc
        simp only [ite_true]
        intro hm
        rcases List.mem_cons.1 hm with e | hm
        · exact hfresh _ (e ▸ h.held j hj)
        · exact h.heldNL j c' hc' hj hm
      · simp only [hcc, ite_false]; exact h.heldNL j c' hc' hj
  · by_cases hik : i = k
    · subst hik; simp at hi
    · rw [hV i hik] at hi ⊢
      by_cases hjk : j = k
      · subst hjk; simpa using hi
      · rw [hV j hjk]; exact h.apart i j hij hi
  · by_cases hjk : j = k
    · subst hjk; simp only [upd_same]; exact ⟨hfr, by simp [Store.set_def, hown]⟩
    · rw [hV j hjk] at hj; exact absurd (hT j hjk).2 hj
  · by_cases hjk : j = k
    · subst hjk; simp at ht
    · rw [hV j hjk, (hT j hjk).1] at ht; cases ht

/-- The carve's end: the frame is counted, and its carver's view
drops it. -/
theorem Stable.carved {n : Nat} {g : Store} {V : Fin n → View} (h : Stable g V) (k : Fin n)
    {f c : Nat} (hk : V k = ⟨0, 0, f, 4096, none⟩) (hf0 : f ≠ 0) (haux : g "faux" f = c) :
    Stable (g.set "taken" c (g "taken" c + 1)) (upd V k View.idle) := by
  obtain ⟨Lf, h⟩ := h
  have hV : ∀ j, j ≠ k → upd V k View.idle j = V j := fun j hjk => by simp [upd_apply, hjk]
  have hkh : (V k).hold = 0 := by rw [hk]
  have hO : ∀ c' o, Obj g V c' o →
      Obj (g.set "taken" c (g "taken" c + 1)) (upd V k View.idle) c' o := fun c' o ho =>
    ho.congr (by simp [Store.set_def, ho.2.2.1]) (by simp [Store.set_def]) fun j hj => by
      by_cases hjk : j = k
      · subst hjk; simp only [upd_same, View.idle] at hj
        have := ho.2.1.1; omega
      · rw [hV j hjk] at hj ⊢; exact ho.2.2.2.2.2.2 j hj
  refine ⟨Lf, fun c' hc' => ?_, h.nd, fun c' hc' o ho => hO c' o (h.obj c' hc' o ho),
    fun j hj => ?_, fun j c' hc' hj => ?_, fun i j hij hi => ?_, fun j hj => ?_,
    fun j c' o ht => ?_, fun c' hc' => ?_⟩
  · rw [Nxt_set (by decide)]; simpa [Store.set_def] using h.ch c' hc'
  · by_cases hjk : j = k
    · subst hjk; simp [View.idle] at hj
    · rw [hV j hjk] at hj ⊢; exact hO _ _ (h.held j hj)
  · by_cases hjk : j = k
    · subst hjk; simp [View.idle] at hj
    · rw [hV j hjk] at hj ⊢; exact h.heldNL j c' hc' hj
  · by_cases hik : i = k
    · subst hik; simp [View.idle] at hi
    · rw [hV i hik] at hi ⊢
      by_cases hjk : j = k
      · subst hjk; simpa [View.idle, hkh] using hi
      · rw [hV j hjk]; exact h.apart i j hij hi
  · by_cases hjk : j = k
    · subst hjk; simp [View.idle] at hj
    · rw [hV j hjk] at hj ⊢; simpa [Store.set_def] using h.grow j hj
  · by_cases hjk : j = k
    · subst hjk; simp [View.idle] at ht
    · rw [hV j hjk] at ht; simpa [Store.set_def] using h.top j c' o ht
  · have hold := h.cnt c' hc'
    have e1 := vsum_upd V k View.idle (carvedOf g c')
    have hcar : carvedOf (g.set "taken" c (g "taken" c + 1)) c' = carvedOf g c' :=
      carvedOf_congr c' (fun _ => by simp [Store.set_def])
    rw [hcar, vsum_upd_eq _ _ _ (heldOf c') (by simp [heldOf, hk, View.idle])]
    by_cases hcc : c' = c
    · subst hcc
      have c1 : carvedOf g c' (V k) = 4096 := by simp [carvedOf, hk, hf0, haux]
      have c2 : carvedOf g c' View.idle = 0 := by simp [carvedOf, View.idle]
      rw [c1, c2] at e1
      simp only [Store.set_def, and_self, ite_true]
      rw [Nat.add_mul]; omega
    · have hne : ¬ (g "faux" f = c') := fun e => hcc (e.symm.trans haux)
      have c1 : carvedOf g c' (V k) = 0 := by simp [carvedOf, hk, hne]
      have c2 : carvedOf g c' View.idle = 0 := by simp [carvedOf, View.idle]
      rw [c1, c2] at e1
      have ht : (g.set "taken" c (g "taken" c + 1)) "taken" c' = g "taken" c' := by
        simp [Store.set_def, hcc]
      rw [ht]; omega

/-- The pop: the head of class `c`'s list leaves it for `k`'s hand. -/
theorem Stable.pop {n : Nat} {g : Store} {V : Fin n → View} (h : Stable g V) (k : Fin n)
    {c o : Nat} (hk : (V k).hold = 0) (hkg : (V k).grow = 0) (hT : ∀ j, j ≠ k → (V j).top = none)
    (hc : c < 8) (hfl : g "fl" c = o) (ho : o ≠ 0) :
    Stable (g.set "fl" c (g "onext" o)) (upd V k ⟨o, c, 0, 0, none⟩) := by
  obtain ⟨Lf, h⟩ := h
  obtain ⟨h', L', hL, hr, hch⟩ := (h.ch c hc).uncons (by rw [hfl]; exact ho)
  rw [hfl] at hL hr
  have hr' : g "onext" o = h' := hr
  have hobj : Obj g V c o := h.obj c hc o (by rw [hL]; exact List.mem_cons_self)
  have hnd := h.nd c hc
  rw [hL] at hnd
  obtain ⟨hnotin, hnd'⟩ := List.nodup_cons.1 hnd
  have hV : ∀ j, j ≠ k → upd V k ⟨o, c, 0, 0, none⟩ j = V j := fun j hjk => by
    simp [upd_apply, hjk]
  have hO : ∀ c' o', Obj g V c' o' →
      Obj (g.set "fl" c (g "onext" o)) (upd V k ⟨o, c, 0, 0, none⟩) c' o' := fun c' o' ho' =>
    ho'.congr (by simp [Store.set_def, ho'.2.2.1]) (by simp [Store.set_def]) fun j hj => by
      by_cases hjk : j = k
      · subst hjk; simp only [upd_same] at hj
        have := ho'.2.1.1; omega
      · rw [hV j hjk] at hj ⊢; exact ho'.2.2.2.2.2.2 j hj
  have hsub : ∀ c', c' < 8 → ∀ a, a ∈ (if c' = c then L' else Lf c') → a ∈ Lf c' := by
    intro c' _ a ha
    by_cases hcc : c' = c
    · subst hcc; simp only [ite_true] at ha; rw [hL]; exact List.mem_cons_of_mem _ ha
    · simpa [hcc] using ha
  refine ⟨fun c' => if c' = c then L' else Lf c', fun c' hc' => ?_, fun c' hc' => ?_,
    fun c' hc' a ha => hO _ _ (h.obj c' hc' a (hsub c' hc' a ha)), fun j hj => ?_,
    fun j c' hc' hj => ?_, fun i j hij hi => ?_, fun j hj => ?_, fun j c' o' ht => ?_,
    fun c' hc' => ?_⟩
  rotate_right
  · have hold := h.cnt c' hc'
    have e2 := vsum_upd V k ⟨o, c, 0, 0, none⟩ (heldOf c')
    have hcar : carvedOf (g.set "fl" c (g "onext" o)) c' = carvedOf g c' :=
      carvedOf_congr c' (fun _ => by simp [Store.set_def])
    rw [hcar, vsum_upd_eq _ _ _ (carvedOf g c') (by simp [carvedOf, hkg])]
    have ht : (g.set "fl" c (g "onext" o)) "taken" c' = g "taken" c' := by simp [Store.set_def]
    rw [ht]
    by_cases hcc : c' = c
    · subst hcc
      simp only [heldOf, hk, ne_eq, not_true_eq_false, false_and, ite_false, ho, not_false_eq_true,
        and_self, ite_true] at e2
      simp only [ite_true]
      rw [hL, List.length_cons] at hold
      rw [show L'.length + vsum (upd V k ⟨o, c', 0, 0, none⟩) (heldOf c')
        = L'.length + 1 + vsum V (heldOf c') by omega]
      exact hold
    · have hne : ¬ (c = c') := fun e => hcc e.symm
      simp only [heldOf, hk, ne_eq, not_true_eq_false, false_and, ite_false, hne, and_false] at e2
      simp only [hcc, ite_false]
      rw [show vsum (upd V k ⟨o, c, 0, 0, none⟩) (heldOf c') = vsum V (heldOf c') by omega]
      exact hold
  · rw [Nxt_set (by decide)]
    by_cases hcc : c' = c
    · subst hcc; simp only [ite_true, Store.set_def, and_self]; rw [hr']; exact hch
    · simp only [hcc, ite_false, Store.set_def, false_and]; exact h.ch c' hc'
  · by_cases hcc : c' = c
    · subst hcc; simpa using hnd'
    · simpa [hcc] using h.nd c' hc'
  · by_cases hjk : j = k
    · subst hjk; simp only [upd_same]; exact hO _ _ hobj
    · rw [hV j hjk] at hj ⊢; exact hO _ _ (h.held j hj)
  · by_cases hjk : j = k
    · subst hjk; simp only [upd_same]
      by_cases hcc : c' = c
      · subst hcc; simpa using hnotin
      · simp only [hcc, ite_false]
        exact fun hm => hcc ((h.obj c' hc' o hm).cls hobj)
    · rw [hV j hjk] at hj ⊢
      exact fun hm => h.heldNL j c' hc' hj (hsub c' hc' _ hm)
  · have hin : o ∈ Lf c := by rw [hL]; exact List.mem_cons_self
    by_cases hik : i = k
    · subst hik
      have hjk : j ≠ i := fun e => hij e.symm
      rw [hV j hjk]; simp only [upd_same]
      intro e
      by_cases hj0 : (V j).hold = 0
      · exact ho (e.trans hj0)
      · exact h.heldNL j c hc hj0 (e ▸ hin)
    · rw [hV i hik] at hi ⊢
      by_cases hjk : j = k
      · subst hjk; simp only [upd_same]
        exact fun e => h.heldNL i c hc hi (e ▸ hin)
      · rw [hV j hjk]; exact h.apart i j hij hi
  · by_cases hjk : j = k
    · subst hjk; simp at hj
    · rw [hV j hjk] at hj ⊢; simpa [Store.set_def] using h.grow j hj
  · by_cases hjk : j = k
    · subst hjk; simp at ht
    · rw [hV j hjk, hT j hjk] at ht; cases ht

/-- The free: `k`'s object goes back on its class's list. -/
theorem Stable.free {n : Nat} {g : Store} {V : Fin n → View} (h : Stable g V) (k : Fin n)
    {p c : Nat} (hk : V k = ⟨p, c, 0, 0, none⟩) (hp : p ≠ 0)
    (hT : ∀ j, j ≠ k → (V j).top = none) :
    Stable ((g.set "onext" p (g "fl" c)).set "fl" c p) (upd V k View.idle) := by
  obtain ⟨Lf, h⟩ := h
  have hkh : (V k).hold = p := by rw [hk]
  have hkc : (V k).hc = c := by rw [hk]
  have hobj : Obj g V c p := by have := h.held k (by rw [hkh]; exact hp); rwa [hkh, hkc] at this
  have hc := hobj.1
  have hnl : ∀ c', c' < 8 → p ∉ Lf c' := fun c' hc' => by
    have := h.heldNL k c' hc' (by rw [hkh]; exact hp); rwa [hkh] at this
  have hV : ∀ j, j ≠ k → upd V k View.idle j = V j := fun j hjk => by simp [upd_apply, hjk]
  have hO : ∀ c' o', Obj g V c' o' →
      Obj ((g.set "onext" p (g "fl" c)).set "fl" c p) (upd V k View.idle) c' o' := fun c' o' ho' =>
    ho'.congr (by simp [Store.set_def, ho'.2.2.1]) (by simp [Store.set_def]) fun j hj => by
      by_cases hjk : j = k
      · subst hjk; simp only [upd_same, View.idle] at hj
        have := ho'.2.1.1; omega
      · rw [hV j hjk] at hj ⊢; exact ho'.2.2.2.2.2.2 j hj
  have hnx : ∀ c', c' < 8 → ∀ a, a ∈ Lf c' → ∀ b,
      Nxt g a b ↔ Nxt ((g.set "onext" p (g "fl" c)).set "fl" c p) a b := by
    intro c' hc' a ha b
    have hne : a ≠ p := fun e => hnl c' hc' (e ▸ ha)
    simp [Nxt, Store.set_def, hne]
  refine ⟨fun c' => if c' = c then p :: Lf c else Lf c', fun c' hc' => ?_, fun c' hc' => ?_,
    fun c' hc' o ho => ?_, fun j hj => ?_, fun j c' hc' hj => ?_, fun i j hij hi => ?_,
    fun j hj => ?_, fun j c' o ht => ?_, fun c' hc' => ?_⟩
  rotate_right
  · have hold := h.cnt c' hc'
    have e2 := vsum_upd V k View.idle (heldOf c')
    have hcar : carvedOf ((g.set "onext" p (g "fl" c)).set "fl" c p) c' = carvedOf g c' :=
      carvedOf_congr c' (fun _ => by simp [Store.set_def])
    rw [hcar, vsum_upd_eq _ _ _ (carvedOf g c') (by simp [carvedOf, hk, View.idle])]
    have ht : ((g.set "onext" p (g "fl" c)).set "fl" c p) "taken" c' = g "taken" c' := by
      simp [Store.set_def]
    rw [ht]
    by_cases hcc : c' = c
    · subst hcc
      have d1 : heldOf c' (V k) = 1 := by simp [heldOf, hk, hp]
      have d2 : heldOf c' View.idle = 0 := by simp [heldOf, View.idle]
      rw [d1, d2] at e2
      simp only [ite_true, List.length_cons]
      rw [show (Lf c').length + 1 + vsum (upd V k View.idle) (heldOf c')
        = (Lf c').length + vsum V (heldOf c') by omega]
      exact hold
    · have hne : ¬ (c = c') := fun e => hcc e.symm
      have d1 : heldOf c' (V k) = 0 := by simp [heldOf, hk, hne]
      have d2 : heldOf c' View.idle = 0 := by simp [heldOf, View.idle]
      rw [d1, d2] at e2
      simp only [hcc, ite_false]
      rw [show vsum (upd V k View.idle) (heldOf c') = vsum V (heldOf c') by omega]
      exact hold
  · by_cases hcc : c' = c
    · subst hcc
      simp only [ite_true]
      have e : ((g.set "onext" p (g "fl" c')).set "fl" c' p) "fl" c' = p := by simp [Store.set_def]
      rw [e]
      exact .cons hp (by simp [Nxt, Store.set_def]) ((h.ch c' hc').congr_on (hnx c' hc'))
    · simp only [hcc, ite_false]
      have e : ((g.set "onext" p (g "fl" c)).set "fl" c p) "fl" c' = g "fl" c' := by
        simp [Store.set_def, hcc]
      rw [e]; exact (h.ch c' hc').congr_on (hnx c' hc')
  · by_cases hcc : c' = c
    · subst hcc; simp only [ite_true]; exact List.nodup_cons.2 ⟨hnl c' hc', h.nd c' hc'⟩
    · simp only [hcc, ite_false]; exact h.nd c' hc'
  · by_cases hcc : c' = c
    · subst hcc
      simp only [ite_true] at ho
      rcases List.mem_cons.1 ho with rfl | ho
      · exact hO _ _ hobj
      · exact hO _ _ (h.obj c' hc' o ho)
    · simp only [hcc, ite_false] at ho; exact hO _ _ (h.obj c' hc' o ho)
  · by_cases hjk : j = k
    · subst hjk; simp [View.idle] at hj
    · rw [hV j hjk] at hj ⊢; exact hO _ _ (h.held j hj)
  · by_cases hjk : j = k
    · subst hjk; simp [View.idle] at hj
    · rw [hV j hjk] at hj ⊢
      have hne : (V j).hold ≠ p := fun e => by
        have := h.apart j k hjk hj; rw [hkh] at this; exact this e
      by_cases hcc : c' = c
      · subst hcc
        simp only [ite_true]
        intro hm
        rcases List.mem_cons.1 hm with e | hm
        · exact hne e
        · exact h.heldNL j c' hc' hj hm
      · simp only [hcc, ite_false]; exact h.heldNL j c' hc' hj
  · by_cases hik : i = k
    · subst hik; simp [View.idle] at hi
    · rw [hV i hik] at hi ⊢
      by_cases hjk : j = k
      · subst hjk; simpa [View.idle] using hi
      · rw [hV j hjk]; exact h.apart i j hij hi
  · by_cases hjk : j = k
    · subst hjk; simp [View.idle] at hj
    · rw [hV j hjk] at hj ⊢; simpa [Store.set_def] using h.grow j hj
  · by_cases hjk : j = k
    · subst hjk; simp [View.idle] at ht
    · rw [hV j hjk, hT j hjk] at ht; cases ht

theorem Stable.congr {n : Nat} {g g' : Store} {V : Fin n → View} (h : Stable g V)
    (hfl : ∀ c, g' "fl" c = g "fl" c)
    (hnx : ∀ o, (∀ j, (V j).hold ≠ o) → g' "onext" o = g "onext" o)
    (hown : ∀ f, g "fown" f = 2 → g' "fown" f = 2)
    (haux : ∀ f, g "fown" f = 2 → g' "faux" f = g "faux" f)
    (htk : ∀ c, g' "taken" c = g "taken" c) : Stable g' V := by
  obtain ⟨Lf, h⟩ := h
  refine ⟨Lf, h.congr hfl (fun c hc o ho => hnx o fun j e => ?_) hown haux htk⟩
  have ho0 : o ≠ 0 := (h.obj c hc o ho).ne_zero
  exact h.heldNL j c hc (by rw [e]; exact ho0) (e ▸ ho)

theorem Stable.setTop {n : Nat} {g : Store} {V : Fin n → View} (h : Stable g V) (k : Fin n)
    (v' : View) (h1 : v'.hold = (V k).hold) (h2 : v'.hc = (V k).hc) (h3 : v'.grow = (V k).grow)
    (h4 : v'.goff = (V k).goff) (ht : ∀ c o, v'.top = some (c, o) → g "fl" c = o) :
    Stable g (upd V k v') := by
  obtain ⟨Lf, h⟩ := h
  exact ⟨Lf, h.setTop k v' h1 h2 h3 h4 ht⟩

theorem upd_upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b b' : β) :
    upd (upd f a b) a b' = upd f a b' := by
  funext x; by_cases h : x = a <;> simp [upd_apply, h]

theorem upd_self' {α β : Type} [DecidableEq α] (f : α → β) (a : α) : upd f a (f a) = f := by
  funext x; by_cases h : x = a <;> simp [upd_apply, h]

/-- A class's head is in nobody's hand. -/
theorem Stable.head_free {n : Nat} {g : Store} {V : Fin n → View} (h : Stable g V) {c : Nat}
    (hc : c < 8) (h0 : g "fl" c ≠ 0) (j : Fin n) : (V j).hold ≠ g "fl" c := by
  obtain ⟨Lf, h⟩ := h
  intro e
  exact h.heldNL j c hc (by rw [e]; exact h0) (e ▸ (h.ch c hc).head_mem h0)

/-- The next object of a frame being carved is in nobody's hand. -/
theorem Stable.fresh {n : Nat} {g : Store} {V : Fin n → View} (h : Stable g V) {k : Fin n}
    {f off : Nat} (hk : V k = ⟨0, 0, f, off, none⟩) (hf0 : f ≠ 0) (ho : off < 4096) (j : Fin n) :
    (V j).hold ≠ f + off := by
  obtain ⟨Lf, h⟩ := h
  have hgk : (V k).grow = f := by rw [hk]
  have hgo : (V k).goff = off := by rw [hk]
  obtain ⟨hfr, -⟩ := h.grow k (by rw [hgk]; exact hf0)
  rw [hgk] at hfr
  obtain ⟨hfo, hmod⟩ := frameOf_add hfr ho
  intro e
  have hobj := h.held j (by rw [e]; omega)
  rw [e] at hobj
  have := hobj.2.2.2.2.2.2 k (hgk.trans hfo.symm)
  rw [hgo, hmod] at this; omega

/-- A held object is an object of the class it was asked for. -/
theorem Stable.held_obj {n : Nat} {g : Store} {V : Fin n → View} (h : Stable g V) (j : Fin n)
    (hj : (V j).hold ≠ 0) : Obj g V (V j).hc (V j).hold := by
  obtain ⟨Lf, h⟩ := h
  exact h.held j hj

/-- The count, with no frame being carved: the frames taken for a
class hold exactly its free and held objects. -/
theorem Lists.count {n : Nat} {g : Store} {V : Fin n → View} {Lf : Nat → List Nat}
    (h : Lists g V Lf) (hz : ∀ j, (V j).goff = 0) {c : Nat} (hc : c < 8) :
    g "taken" c * 4096 = SZ c * ((Lf c).length + vsum V (heldOf c)) := by
  have := h.cnt c hc
  rw [vsum_zero (h := carvedOf g c) (fun j => by simp [carvedOf, hz j])] at this
  simpa using this

theorem Stable.held_apart {n : Nat} {g : Store} {V : Fin n → View} (h : Stable g V) {i j : Fin n}
    (hij : i ≠ j) (hi : (V i).hold ≠ 0) : (V i).hold ≠ (V j).hold := by
  obtain ⟨Lf, h⟩ := h
  exact h.apart i j hij hi

/-- A frame of class `c` holds a whole number of objects, from 2 to 256. -/
theorem SZ_per {c : Nat} (h : c < 8) : ∃ r, r * SZ c = 4096 ∧ 2 ≤ r ∧ r ≤ 256 := by
  rcases SZ_cases h with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;>
    rw [e]
  · exact ⟨256, by omega, by omega, by omega⟩
  · exact ⟨128, by omega, by omega, by omega⟩
  · exact ⟨64, by omega, by omega, by omega⟩
  · exact ⟨32, by omega, by omega, by omega⟩
  · exact ⟨16, by omega, by omega, by omega⟩
  · exact ⟨8, by omega, by omega, by omega⟩
  · exact ⟨4, by omega, by omega, by omega⟩
  · exact ⟨2, by omega, by omega, by omega⟩

end MemoryManagement.Slab
