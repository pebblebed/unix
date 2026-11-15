-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Tactics
import vm.slot_arena

/-!
# vm/slot_arena_inv.lean

The slot arena's list, its invariant outside the sections, and its
two sections as sequential runs (HACKING.md, the module recipe, 13;
threads/thread_alloc_list.lean and thread_alloc_inv.lean are what
this follows).

A slot is a number, 0 no slot. `sa_head` is the first free slot,
`sa_next[i]` slot `i`'s link while it is free, `sa_in[i]` its mark
and `given[i]` a ghost: 1 once the fill has given slot `i`. A CPU's
view is the slot in its hand, 0 for none.

`Stable`: the free slots are a chain from the head with no repeats,
each a slot of the arena (1 to the count) that was given; a slot of
the arena is marked 1 if it is on the list and 0 if not; a slot in a
hand is a slot of the arena that was given, is not on the list and
is in no other hand; and a slot that was given and is not on the
list is in a hand. So the list holds exactly the slots given and not
out, and a slot is out in at most one hand.

Every word of the list is written inside the lock's sections, by
code with no choice in it, and nothing else writes it: of a CPU
inside a section's body the invariant says that run alone from here
it reaches its release within `m` steps, `m` at most `BODY_MAX`, and
`Stable` holds there with its view the one it has at the release
(`Wp`, `Post`). The fill's claim of a slot, outside the lock, writes
`given` alone, which no run reads (`Wp.claim`).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

namespace VM.SlotArena
open Model

/-! ## The list -/

/-- A free slot's link. -/
def Nxt (g : Store) (a b : Nat) : Prop := g "sa_next" a = b

structure Lists {n : Nat} (N : Nat) (g : Store) (V : Fin n → Nat) (L : List Nat) : Prop where
  ch : Chain (Nxt g) (g "sa_head" 0) L
  nd : L.Nodup
  inA : ∀ i, i ∈ L → 1 ≤ i ∧ i ≤ N ∧ g "given" i = 1
  mark : ∀ i, 1 ≤ i → i ≤ N → g "sa_in" i = if i ∈ L then 1 else 0
  heldA : ∀ j, V j ≠ 0 → 1 ≤ V j ∧ V j ≤ N ∧ g "given" (V j) = 1
  heldNL : ∀ j, V j ≠ 0 → V j ∉ L
  apart : ∀ i j, i ≠ j → V i ≠ 0 → V i ≠ V j
  cover : ∀ i, 1 ≤ i → i ≤ N → g "given" i = 1 → i ∉ L → ∃ j, V j = i

/-- The arena outside every section's body. -/
def Stable {n : Nat} (N : Nat) (g : Store) (V : Fin n → Nat) : Prop := ∃ L, Lists N g V L

theorem upd_upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b b' : β) :
    upd (upd f a b) a b' = upd f a b' := by
  funext x; by_cases h : x = a <;> simp [upd_apply, h]

theorem upd_self' {α β : Type} [DecidableEq α] (f : α → β) (a : α) : upd f a (f a) = f := by
  funext x; by_cases h : x = a <;> simp [upd_apply, h]

/-- The words `Stable` reads. -/
def stName (x : String) : Prop :=
  x = "sa_head" ∨ x = "sa_next" ∨ x = "sa_in" ∨ x = "given"

/-- Two memories the same on every word `Stable` reads. -/
def Agree (g g2 : Store) : Prop := ∀ x, stName x → g2 x = g x

theorem Agree.refl (g : Store) : Agree g g := fun _ _ => rfl

theorem Agree.trans {g g2 g3 : Store} (h1 : Agree g g2) (h2 : Agree g2 g3) : Agree g g3 :=
  fun x hx => (h2 x hx).trans (h1 x hx)

/-- A store to a word `Stable` does not read. -/
theorem Agree.set {g : Store} {x : String} (hx : ¬ stName x) (i v : Nat) : Agree g (g.set x i v) := by
  intro y hy
  have : y ≠ x := fun e => hx (e ▸ hy)
  funext j; simp [Store.set_def, this]

theorem Stable.agree {n N : Nat} {g g2 : Store} {V : Fin n → Nat} (h : Stable N g V)
    (ha : Agree g g2) : Stable N g2 V := by
  obtain ⟨L, h⟩ := h
  have e1 := ha "sa_head" (by simp [stName]); have e2 := ha "sa_next" (by simp [stName])
  have e3 := ha "sa_in" (by simp [stName]); have e4 := ha "given" (by simp [stName])
  have hN : Nxt g2 = Nxt g := by funext a b; simp [Nxt, e2]
  exact ⟨L, by rw [hN, e1]; exact h.ch, h.nd, by rw [e4]; exact h.inA, by rw [e3]; exact h.mark,
    by rw [e4]; exact h.heldA, h.heldNL, h.apart, by rw [e4]; exact h.cover⟩

theorem Stable.held_apart {n N : Nat} {g : Store} {V : Fin n → Nat} (h : Stable N g V)
    {i j : Fin n} (hij : i ≠ j) (hi : V i ≠ 0) : V i ≠ V j := by
  obtain ⟨L, h⟩ := h
  exact h.apart i j hij hi

theorem Stable.held_in {n N : Nat} {g : Store} {V : Fin n → Nat} (h : Stable N g V) (j : Fin n)
    (hj : V j ≠ 0) : 1 ≤ V j ∧ V j ≤ N ∧ g "given" (V j) = 1 := by
  obtain ⟨L, h⟩ := h
  exact h.heldA j hj

/-- The fill's claim: a slot of the arena that was not given is, and
is in its claimer's hand. -/
theorem Stable.claim {n N : Nat} {g : Store} {V : Fin n → Nat} (h : Stable N g V) (k : Fin n)
    {u : Nat} (h0 : g "given" u = 0) (hu1 : 1 ≤ u) (hu2 : u ≤ N) (hk : V k = 0) :
    Stable N (g.set "given" u 1) (upd V k u) := by
  obtain ⟨L, h⟩ := h
  have hV : ∀ j, j ≠ k → upd V k u j = V j := fun j hjk => by simp [upd_apply, hjk]
  have hne : ∀ t, g "given" t = 1 → t ≠ u := fun t ht e => by rw [e, h0] at ht; cases ht
  have hG : ∀ t, (g.set "given" u 1) "given" t = if t = u then 1 else g "given" t := by
    intro t; simp only [Store.set_def]; by_cases e : t = u <;> simp [e]
  have hN : Nxt (g.set "given" u 1) = Nxt g := by funext a b; simp [Nxt, Store.set_def]
  refine ⟨L, ?_, h.nd, fun i hi => ?_, fun i h1 h2 => ?_, fun j hj => ?_, fun j hj => ?_,
    fun i j hij hi => ?_, fun i h1 h2 hg hnl => ?_⟩
  · rw [hN]; simpa [Store.set_def] using h.ch
  · obtain ⟨a, b, c⟩ := h.inA i hi
    exact ⟨a, b, by rw [hG]; simp [c]⟩
  · simpa [Store.set_def] using h.mark i h1 h2
  · by_cases hjk : j = k
    · subst hjk; simp only [upd_same]; exact ⟨hu1, hu2, by rw [hG]; simp⟩
    · rw [hV j hjk] at hj ⊢
      obtain ⟨a, b, c⟩ := h.heldA j hj
      exact ⟨a, b, by rw [hG]; simp [c]⟩
  · by_cases hjk : j = k
    · subst hjk; simp only [upd_same]
      exact fun hm => hne u (h.inA u hm).2.2 rfl
    · rw [hV j hjk] at hj ⊢; exact h.heldNL j hj
  · by_cases hik : i = k
    · subst hik
      have hjk : j ≠ i := fun e => hij e.symm
      rw [hV j hjk]; simp only [upd_same] at hi ⊢
      intro e
      by_cases hj0 : V j = 0
      · exact hi (e.trans hj0)
      · exact hne (V j) (h.heldA j hj0).2.2 e.symm
    · rw [hV i hik] at hi ⊢
      by_cases hjk : j = k
      · subst hjk; simp only [upd_same]
        exact fun e => hne _ (h.heldA i hi).2.2 e
      · rw [hV j hjk]; exact h.apart i j hij hi
  · by_cases hiu : i = u
    · exact ⟨k, by simp [hiu]⟩
    · rw [hG] at hg; simp only [hiu, ite_false] at hg
      obtain ⟨j, hj⟩ := h.cover i h1 h2 hg hnl
      have hjk : j ≠ k := fun e => by rw [e, hk] at hj; omega
      exact ⟨j, by rw [hV j hjk]; exact hj⟩

/-- The free: the slot in `k`'s hand joins the list's front, marked. -/
theorem Stable.push {n N : Nat} {g : Store} {V : Fin n → Nat} (h : Stable N g V) (k : Fin n)
    {t : Nat} (hk : V k = t) (ht : t ≠ 0) :
    Stable N (((g.set "sa_next" t (g "sa_head" 0)).set "sa_head" 0 t).set "sa_in" t 1)
      (upd V k 0) := by
  obtain ⟨L, h⟩ := h
  have hV : ∀ j, j ≠ k → upd V k 0 j = V j := fun j hjk => by simp [upd_apply, hjk]
  have hnl : t ∉ L := by have := h.heldNL k (by rw [hk]; exact ht); rwa [hk] at this
  have htA := h.heldA k (by rw [hk]; exact ht)
  rw [hk] at htA
  refine ⟨t :: L, ?_, List.nodup_cons.2 ⟨hnl, h.nd⟩, fun i hi => ?_, fun i h1 h2 => ?_,
    fun j hj => ?_, fun j hj => ?_, fun i j hij hi => ?_, fun i h1 h2 hg hnl' => ?_⟩
  · have e : (((g.set "sa_next" t (g "sa_head" 0)).set "sa_head" 0 t).set "sa_in" t 1)
        "sa_head" 0 = t := by simp [Store.set_def]
    rw [e]
    refine .cons ht (by simp [Nxt, Store.set_def]) (h.ch.congr_on fun a ha b => ?_)
    have : a ≠ t := fun e => hnl (e ▸ ha)
    simp [Nxt, Store.set_def, this]
  · rcases List.mem_cons.1 hi with rfl | hi
    · exact ⟨htA.1, htA.2.1, by simpa [Store.set_def] using htA.2.2⟩
    · obtain ⟨a, b, c⟩ := h.inA i hi
      exact ⟨a, b, by simpa [Store.set_def] using c⟩
  · by_cases e : i = t
    · subst e; simp [Store.set_def]
    · have := h.mark i h1 h2
      simp [Store.set_def, e, this]
  · by_cases hjk : j = k
    · subst hjk; simp at hj
    · rw [hV j hjk] at hj ⊢
      obtain ⟨a, b, c⟩ := h.heldA j hj
      exact ⟨a, b, by simpa [Store.set_def] using c⟩
  · by_cases hjk : j = k
    · subst hjk; simp at hj
    · rw [hV j hjk] at hj ⊢
      intro hm
      rcases List.mem_cons.1 hm with e | hm
      · have := h.apart j k hjk hj; rw [hk] at this; exact this e
      · exact h.heldNL j hj hm
  · by_cases hik : i = k
    · subst hik; simp at hi
    · rw [hV i hik] at hi ⊢
      by_cases hjk : j = k
      · subst hjk; simpa using hi
      · rw [hV j hjk]; exact h.apart i j hij hi
  · have hg' : g "given" i = 1 := by simpa [Store.set_def] using hg
    have hit : i ≠ t := fun e => hnl' (e ▸ List.mem_cons_self)
    have hil : i ∉ L := fun hm => hnl' (List.mem_cons_of_mem _ hm)
    obtain ⟨j, hj⟩ := h.cover i h1 h2 hg' hil
    have hjk : j ≠ k := fun e => by rw [e, hk] at hj; exact hit hj.symm
    exact ⟨j, by rw [hV j hjk]; exact hj⟩

/-- The alloc: the list's first slot leaves it for `k`'s hand,
marked out. -/
theorem Stable.pop {n N : Nat} {g : Store} {V : Fin n → Nat} (h : Stable N g V) (k : Fin n)
    {t : Nat} (hk : V k = 0) (hhd : g "sa_head" 0 = t) (ht : t ≠ 0) :
    Stable N ((g.set "sa_head" 0 (g "sa_next" t)).set "sa_in" t 0) (upd V k t) := by
  obtain ⟨L, h⟩ := h
  obtain ⟨h', L', hL, hr, hch⟩ := h.ch.uncons (by rw [hhd]; exact ht)
  rw [hhd] at hL hr
  have hr' : g "sa_next" t = h' := hr
  have hnd := h.nd
  rw [hL] at hnd
  obtain ⟨hnotin, hnd'⟩ := List.nodup_cons.1 hnd
  have hin : t ∈ L := by rw [hL]; exact List.mem_cons_self
  have hV : ∀ j, j ≠ k → upd V k t j = V j := fun j hjk => by simp [upd_apply, hjk]
  refine ⟨L', ?_, hnd', fun i hi => ?_, fun i h1 h2 => ?_, fun j hj => ?_, fun j hj => ?_,
    fun i j hij hi => ?_, fun i h1 h2 hg hnl => ?_⟩
  · have e : ((g.set "sa_head" 0 (g "sa_next" t)).set "sa_in" t 0) "sa_head" 0 = h' := by
      simp [Store.set_def, hr']
    rw [e]
    refine hch.congr_on fun a _ b => ?_
    simp [Nxt, Store.set_def]
  · obtain ⟨a, b, c⟩ := h.inA i (by rw [hL]; exact List.mem_cons_of_mem _ hi)
    exact ⟨a, b, by simpa [Store.set_def] using c⟩
  · by_cases e : i = t
    · subst e; simp [Store.set_def, hnotin]
    · have := h.mark i h1 h2
      rw [hL] at this
      simp [Store.set_def, e, this]
  · by_cases hjk : j = k
    · subst hjk; simp only [upd_same]
      obtain ⟨a, b, c⟩ := h.inA t hin
      exact ⟨a, b, by simpa [Store.set_def] using c⟩
    · rw [hV j hjk] at hj ⊢
      obtain ⟨a, b, c⟩ := h.heldA j hj
      exact ⟨a, b, by simpa [Store.set_def] using c⟩
  · by_cases hjk : j = k
    · subst hjk; simpa using hnotin
    · rw [hV j hjk] at hj ⊢
      exact fun hm => h.heldNL j hj (by rw [hL]; exact List.mem_cons_of_mem _ hm)
  · by_cases hik : i = k
    · subst hik
      have hjk : j ≠ i := fun e => hij e.symm
      rw [hV j hjk]; simp only [upd_same]
      intro e
      by_cases hj0 : V j = 0
      · exact ht (e.trans hj0)
      · exact h.heldNL j hj0 (e ▸ hin)
    · rw [hV i hik] at hi ⊢
      by_cases hjk : j = k
      · subst hjk; simp only [upd_same]
        exact fun e => h.heldNL i hi (e ▸ hin)
      · rw [hV j hjk]; exact h.apart i j hij hi
  · have hg' : g "given" i = 1 := by simpa [Store.set_def] using hg
    by_cases hit : i = t
    · exact ⟨k, by simp [hit]⟩
    · have hil : i ∉ L := by
        rw [hL]; intro hm
        rcases List.mem_cons.1 hm with e | hm
        · exact hit e
        · exact hnl hm
      obtain ⟨j, hj⟩ := h.cover i h1 h2 hg' hil
      have hjk : j ≠ k := fun e => by rw [e, hk] at hj; omega
      exact ⟨j, by rw [hV j hjk]; exact hj⟩

/-- The list's head, when there is one, is a free slot of the arena:
in no hand, marked in. -/
theorem Stable.head_free {n N : Nat} {g : Store} {V : Fin n → Nat} (h : Stable N g V)
    (h0 : g "sa_head" 0 ≠ 0) (j : Fin n) : V j ≠ g "sa_head" 0 := by
  obtain ⟨L, h⟩ := h
  intro e
  exact h.heldNL j (by rw [e]; exact h0) (e ▸ h.ch.head_mem h0)

/-- A held slot is marked out. -/
theorem Stable.held_out {n N : Nat} {g : Store} {V : Fin n → Nat} (h : Stable N g V) (j : Fin n)
    (hj : V j ≠ 0) : g "sa_in" (V j) = 0 := by
  obtain ⟨L, h⟩ := h
  obtain ⟨a, b, -⟩ := h.heldA j hj
  rw [h.mark _ a b]; simp [h.heldNL j hj]

/-! ## Roles by pc -/

/-- Inside a section, its release included: the fill's free, the
alloc, the user's free. -/
def inCrit (pc : Nat) : Prop := (20 ≤ pc ∧ pc ≤ 31) ∨ (42 ≤ pc ∧ pc ≤ 48) ∨ (61 ≤ pc ∧ pc ≤ 72)
/-- Inside a section's body: before its release. -/
def critBody (pc : Nat) : Prop := (20 ≤ pc ∧ pc ≤ 30) ∨ (42 ≤ pc ∧ pc ≤ 47) ∨ (61 ≤ pc ∧ pc ≤ 71)
/-- At a release. -/
def relPc (pc : Nat) : Prop := pc = 31 ∨ pc = 48 ∨ pc = 72
/-- Holds a ticket: from the fetch-add to the release. -/
def holding (pc : Nat) : Prop := (15 ≤ pc ∧ pc ≤ 31) ∨ (37 ≤ pc ∧ pc ≤ 48) ∨ (56 ≤ pc ∧ pc ≤ 72)
/-- `sv` was just read from `lk_owner`. -/
def freshSv (pc : Nat) : Prop := pc = 16 ∨ pc = 19 ∨ pc = 38 ∨ pc = 41 ∨ pc = 57 ∨ pc = 60
/-- Where `i` is the slot in the CPU's hand, or SLOT_NONE. -/
def heldPc (pc : Nat) : Prop := (10 ≤ pc ∧ pc ≤ 30) ∨ (48 ≤ pc ∧ pc ≤ 71)
/-- The bad path: slot_arena_bad_free. -/
def badPc (pc : Nat) : Prop := pc = 28 ∨ pc = 30 ∨ pc = 69 ∨ pc = 71

instance : DecidablePred critBody := fun pc => by unfold critBody; infer_instance
instance : DecidablePred heldPc := fun pc => by unfold heldPc; infer_instance

/-- The slot in a CPU's hand: the one the fill just claimed, in `u`
until it is assigned; else `i` where it is one. -/
def view (c : Cpu) : Nat :=
  if (c.pc = 8 ∧ c.l "ub" = 0) ∨ c.pc = 9 then c.l "u"
  else if heldPc c.pc then c.l "i" else 0

/-- What one CPU's locals satisfy outside the sections' bodies. The
last clause is the address: slot `i`'s. -/
def CpuOK (A : Arena) (c : Cpu) : Prop :=
  ((4 ≤ c.pc ∧ c.pc ≤ 9) → c.l "i" = 0) ∧
  (c.pc = 6 → c.l "u" < A.count) ∧
  ((7 ≤ c.pc ∧ c.pc ≤ 9) → 1 ≤ c.l "u" ∧ c.l "u" ≤ A.count) ∧
  ((13 ≤ c.pc ∧ c.pc ≤ 19 ∨ 51 ≤ c.pc ∧ c.pc ≤ 60) → c.l "i" ≠ 0) ∧
  (c.pc = 52 → c.l "i0" = c.l "i" - 1) ∧
  ((53 ≤ c.pc ∧ c.pc ≤ 60) → c.l "va" = A.base + (c.l "i" - 1) * A.size)

/-! ## The program by pc

One lemma per instruction, so a run or a step looks its instruction up
without walking `prog_eq` (generated from it). -/

section at_pc
variable (A : Arena)
@[simp] theorem at_0 : (prog A)[0]? = some (.br .tt 76) := by
  rw [prog_eq]; rfl
@[simp] theorem at_1 : (prog A)[1]? = some (.choose "op" (.lit 2)) := by
  rw [prog_eq]; rfl
@[simp] theorem at_2 : (prog A)[2]? = some (.br (.eq (.var "op") (.lit 0)) 35) := by
  rw [prog_eq]; rfl
@[simp] theorem at_3 : (prog A)[3]? = some (.assign "i" (.sym "SLOT_NONE" 0)) := by
  rw [prog_eq]; rfl
@[simp] theorem at_4 : (prog A)[4]? = some (.choose "u" (.sym "a->count" A.count)) := by
  rw [prog_eq]; rfl
@[simp] theorem at_5 : (prog A)[5]? = some (.br (.lt (.var "u") (.sym "a->count" A.count)) 12) := by
  rw [prog_eq]; rfl
@[simp] theorem at_6 : (prog A)[6]? = some (.assign "u" (.add (.var "u") (.lit 1))) := by
  rw [prog_eq]; rfl
@[simp] theorem at_7 : (prog A)[7]? = some (.cas "ub" (Ref.at "given" (.var "u")) (.lit 0) (.lit 1)) := by
  rw [prog_eq]; rfl
@[simp] theorem at_8 : (prog A)[8]? = some (.br (.eq (.var "ub") (.lit 0)) 11) := by
  rw [prog_eq]; rfl
@[simp] theorem at_9 : (prog A)[9]? = some (.assign "i" (.var "u")) := by
  rw [prog_eq]; rfl
@[simp] theorem at_10 : (prog A)[10]? = some (.jmp 11) := by
  rw [prog_eq]; rfl
@[simp] theorem at_11 : (prog A)[11]? = some (.jmp 12) := by
  rw [prog_eq]; rfl
@[simp] theorem at_12 : (prog A)[12]? = some (.br (.ne (.var "i") (.sym "SLOT_NONE" 0)) 34) := by
  rw [prog_eq]; rfl
@[simp] theorem at_13 : (prog A)[13]? = some (.prim "preempt_disable") := by
  rw [prog_eq]; rfl
@[simp] theorem at_14 : (prog A)[14]? = some (.fetchAdd "tk" (Ref.scalar "lk_next") (.lit 1)) := by
  rw [prog_eq]; rfl
@[simp] theorem at_15 : (prog A)[15]? = some (.load "sv" (Ref.scalar "lk_owner")) := by
  rw [prog_eq]; rfl
@[simp] theorem at_16 : (prog A)[16]? = some (.br (.ne (.var "sv") (.var "tk")) 20) := by
  rw [prog_eq]; rfl
@[simp] theorem at_17 : (prog A)[17]? = some (.prim "pause") := by
  rw [prog_eq]; rfl
@[simp] theorem at_18 : (prog A)[18]? = some (.load "sv" (Ref.scalar "lk_owner")) := by
  rw [prog_eq]; rfl
@[simp] theorem at_19 : (prog A)[19]? = some (.jmp 16) := by
  rw [prog_eq]; rfl
@[simp] theorem at_20 : (prog A)[20]? = some (.br (.and (.ne (.var "i") (.sym "SLOT_NONE" 0)) (.lt (.var "i") (.add (.sym "a->count" A.count) (.lit 1)))) 30) := by
  rw [prog_eq]; rfl
@[simp] theorem at_21 : (prog A)[21]? = some (.load "b" (Ref.at "sa_in" (.var "i"))) := by
  rw [prog_eq]; rfl
@[simp] theorem at_22 : (prog A)[22]? = some (.br (.eq (.var "b") (.lit 0)) 28) := by
  rw [prog_eq]; rfl
@[simp] theorem at_23 : (prog A)[23]? = some (.load "h" (Ref.scalar "sa_head")) := by
  rw [prog_eq]; rfl
@[simp] theorem at_24 : (prog A)[24]? = some (.store (Ref.at "sa_next" (.var "i")) (.var "h")) := by
  rw [prog_eq]; rfl
@[simp] theorem at_25 : (prog A)[25]? = some (.store (Ref.scalar "sa_head") (.var "i")) := by
  rw [prog_eq]; rfl
@[simp] theorem at_26 : (prog A)[26]? = some (.store (Ref.at "sa_in" (.var "i")) (.lit 1)) := by
  rw [prog_eq]; rfl
@[simp] theorem at_27 : (prog A)[27]? = some (.jmp 29) := by
  rw [prog_eq]; rfl
@[simp] theorem at_28 : (prog A)[28]? = some (.prim "slot_arena_bad_free") := by
  rw [prog_eq]; rfl
@[simp] theorem at_29 : (prog A)[29]? = some (.jmp 31) := by
  rw [prog_eq]; rfl
@[simp] theorem at_30 : (prog A)[30]? = some (.prim "slot_arena_bad_free") := by
  rw [prog_eq]; rfl
@[simp] theorem at_31 : (prog A)[31]? = some (.fetchAdd "_" (Ref.scalar "lk_owner") (.lit 1)) := by
  rw [prog_eq]; rfl
@[simp] theorem at_32 : (prog A)[32]? = some (.prim "preempt_enable") := by
  rw [prog_eq]; rfl
@[simp] theorem at_33 : (prog A)[33]? = some (.jmp 34) := by
  rw [prog_eq]; rfl
@[simp] theorem at_34 : (prog A)[34]? = some (.jmp 75) := by
  rw [prog_eq]; rfl
@[simp] theorem at_35 : (prog A)[35]? = some (.prim "preempt_disable") := by
  rw [prog_eq]; rfl
@[simp] theorem at_36 : (prog A)[36]? = some (.fetchAdd "tk" (Ref.scalar "lk_next") (.lit 1)) := by
  rw [prog_eq]; rfl
@[simp] theorem at_37 : (prog A)[37]? = some (.load "sv" (Ref.scalar "lk_owner")) := by
  rw [prog_eq]; rfl
@[simp] theorem at_38 : (prog A)[38]? = some (.br (.ne (.var "sv") (.var "tk")) 42) := by
  rw [prog_eq]; rfl
@[simp] theorem at_39 : (prog A)[39]? = some (.prim "pause") := by
  rw [prog_eq]; rfl
@[simp] theorem at_40 : (prog A)[40]? = some (.load "sv" (Ref.scalar "lk_owner")) := by
  rw [prog_eq]; rfl
@[simp] theorem at_41 : (prog A)[41]? = some (.jmp 38) := by
  rw [prog_eq]; rfl
@[simp] theorem at_42 : (prog A)[42]? = some (.load "i" (Ref.scalar "sa_head")) := by
  rw [prog_eq]; rfl
@[simp] theorem at_43 : (prog A)[43]? = some (.br (.ne (.var "i") (.sym "SLOT_NONE" 0)) 48) := by
  rw [prog_eq]; rfl
@[simp] theorem at_44 : (prog A)[44]? = some (.load "h" (Ref.at "sa_next" (.var "i"))) := by
  rw [prog_eq]; rfl
@[simp] theorem at_45 : (prog A)[45]? = some (.store (Ref.scalar "sa_head") (.var "h")) := by
  rw [prog_eq]; rfl
@[simp] theorem at_46 : (prog A)[46]? = some (.store (Ref.at "sa_in" (.var "i")) (.lit 0)) := by
  rw [prog_eq]; rfl
@[simp] theorem at_47 : (prog A)[47]? = some (.jmp 48) := by
  rw [prog_eq]; rfl
@[simp] theorem at_48 : (prog A)[48]? = some (.fetchAdd "_" (Ref.scalar "lk_owner") (.lit 1)) := by
  rw [prog_eq]; rfl
@[simp] theorem at_49 : (prog A)[49]? = some (.prim "preempt_enable") := by
  rw [prog_eq]; rfl
@[simp] theorem at_50 : (prog A)[50]? = some (.br (.ne (.var "i") (.sym "SLOT_NONE" 0)) 75) := by
  rw [prog_eq]; rfl
@[simp] theorem at_51 : (prog A)[51]? = some (.assign "i0" (.sub (.var "i") (.lit 1))) := by
  rw [prog_eq]; rfl
@[simp] theorem at_52 : (prog A)[52]? = some (.assign "va" (.add (.sym "a->base" A.base) (.mul (.var "i0") (.sym "a->size" A.size)))) := by
  rw [prog_eq]; rfl
@[simp] theorem at_53 : (prog A)[53]? = some (.label "held") := by
  rw [prog_eq]; rfl
@[simp] theorem at_54 : (prog A)[54]? = some (.prim "preempt_disable") := by
  rw [prog_eq]; rfl
@[simp] theorem at_55 : (prog A)[55]? = some (.fetchAdd "tk" (Ref.scalar "lk_next") (.lit 1)) := by
  rw [prog_eq]; rfl
@[simp] theorem at_56 : (prog A)[56]? = some (.load "sv" (Ref.scalar "lk_owner")) := by
  rw [prog_eq]; rfl
@[simp] theorem at_57 : (prog A)[57]? = some (.br (.ne (.var "sv") (.var "tk")) 61) := by
  rw [prog_eq]; rfl
@[simp] theorem at_58 : (prog A)[58]? = some (.prim "pause") := by
  rw [prog_eq]; rfl
@[simp] theorem at_59 : (prog A)[59]? = some (.load "sv" (Ref.scalar "lk_owner")) := by
  rw [prog_eq]; rfl
@[simp] theorem at_60 : (prog A)[60]? = some (.jmp 57) := by
  rw [prog_eq]; rfl
@[simp] theorem at_61 : (prog A)[61]? = some (.br (.and (.ne (.var "i") (.sym "SLOT_NONE" 0)) (.lt (.var "i") (.add (.sym "a->count" A.count) (.lit 1)))) 71) := by
  rw [prog_eq]; rfl
@[simp] theorem at_62 : (prog A)[62]? = some (.load "b" (Ref.at "sa_in" (.var "i"))) := by
  rw [prog_eq]; rfl
@[simp] theorem at_63 : (prog A)[63]? = some (.br (.eq (.var "b") (.lit 0)) 69) := by
  rw [prog_eq]; rfl
@[simp] theorem at_64 : (prog A)[64]? = some (.load "h" (Ref.scalar "sa_head")) := by
  rw [prog_eq]; rfl
@[simp] theorem at_65 : (prog A)[65]? = some (.store (Ref.at "sa_next" (.var "i")) (.var "h")) := by
  rw [prog_eq]; rfl
@[simp] theorem at_66 : (prog A)[66]? = some (.store (Ref.scalar "sa_head") (.var "i")) := by
  rw [prog_eq]; rfl
@[simp] theorem at_67 : (prog A)[67]? = some (.store (Ref.at "sa_in" (.var "i")) (.lit 1)) := by
  rw [prog_eq]; rfl
@[simp] theorem at_68 : (prog A)[68]? = some (.jmp 70) := by
  rw [prog_eq]; rfl
@[simp] theorem at_69 : (prog A)[69]? = some (.prim "slot_arena_bad_free") := by
  rw [prog_eq]; rfl
@[simp] theorem at_70 : (prog A)[70]? = some (.jmp 72) := by
  rw [prog_eq]; rfl
@[simp] theorem at_71 : (prog A)[71]? = some (.prim "slot_arena_bad_free") := by
  rw [prog_eq]; rfl
@[simp] theorem at_72 : (prog A)[72]? = some (.fetchAdd "_" (Ref.scalar "lk_owner") (.lit 1)) := by
  rw [prog_eq]; rfl
@[simp] theorem at_73 : (prog A)[73]? = some (.prim "preempt_enable") := by
  rw [prog_eq]; rfl
@[simp] theorem at_74 : (prog A)[74]? = some (.jmp 75) := by
  rw [prog_eq]; rfl
@[simp] theorem at_75 : (prog A)[75]? = some (.jmp 0) := by
  rw [prog_eq]; rfl
end at_pc

/-! ## A section's body as a sequential program -/

/-- The words the bodies read and write. -/
def regName (x : String) : Bool := x == "sa_head" || x == "sa_next" || x == "sa_in"

/-- An instruction a body may hold: no choice, no switch, no
read-modify-write, memory only at the list's words, and the lock's
locals left alone. -/
def seqOK : Instr → Bool
  | .assign x _ => x != "tk" && x != "sv"
  | .load x r => x != "tk" && x != "sv" && regName r.name
  | .store r _ => regName r.name
  | .br _ _ | .jmp _ => true
  | _ => false

/-- One step of a CPU inside a body, on memory and the CPU alone. -/
def exec1 (A : Arena) (g : Store) (c : Cpu) : Option (Store × Cpu) :=
  if critBody c.pc then
    match (prog A)[c.pc]? with
    | some ins => if seqOK ins then some (execInstr g c 0 ins) else none
    | none => none
  else none

/-- After exactly `m` steps of the body, `post`. -/
def Wp (A : Arena) : Nat → Store → Cpu → (Store → Cpu → Prop) → Prop
  | 0, g, c, post => post g c
  | m + 1, g, c, post =>
    match exec1 A g c with
    | some r => Wp A m r.1 r.2 post
    | none => False

variable {A : Arena}

theorem Wp.succ {m : Nat} {g : Store} {c : Cpu} {post : Store → Cpu → Prop}
    (h : Wp A (m + 1) g c post) : ∃ r, exec1 A g c = some r ∧ Wp A m r.1 r.2 post := by
  unfold Wp at h
  cases he : exec1 A g c with
  | none => simp [he] at h
  | some r => exact ⟨r, rfl, by simpa [he] using h⟩

theorem Wp.mono {post post' : Store → Cpu → Prop} (hpp : ∀ g c, post g c → post' g c) :
    ∀ {m : Nat} {g : Store} {c : Cpu}, Wp A m g c post → Wp A m g c post'
  | 0, _, _, h => hpp _ _ h
  | m + 1, g, c, h => by
    obtain ⟨r, he, hw⟩ := h.succ
    unfold Wp; simp only [he]; exact Wp.mono hpp hw

/-- Run the next steps of a body by computation. -/
macro "run_simp" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [Wp, exec1, critBody, seqOK, regName, execInstr, Expr.eval,
      Cond.eval, Ref.eval, Ref.scalar, Ref.at, upd_apply, Store.set_def, $ls,*])

theorem exec1_body {g : Store} {c : Cpu} {r : Store × Cpu} (h : exec1 A g c = some r) :
    critBody c.pc := by
  unfold exec1 at h
  split at h
  · assumption
  · cases h

/-- A step of the body is the system's step. -/
theorem exec1_step {n : Nat} {s : Sys n} {k : Fin n} {r : Store × Cpu}
    (h : exec1 A s.g (s.cpu k) = some r) (v : Nat) :
    step (prog A) s k v = { s with g := r.1, cpu := upd s.cpu k r.2 } := by
  unfold exec1 at h
  split at h
  · cases hi : (prog A)[(s.cpu k).pc]? with
    | none => simp [hi] at h
    | some ins =>
      simp only [hi] at h
      by_cases hs : seqOK ins = true
      · simp only [hs, ite_true, Option.some.injEq] at h
        subst h
        cases ins <;> simp [seqOK] at hs <;> simp [step, hi, execInstr]
      · simp [hs] at h
  · cases h

/-- A step of the body leaves every word that is not the list's, the
lock's locals and the CPU's index alone. -/
theorem exec1_frame {g : Store} {c : Cpu} {r : Store × Cpu} (h : exec1 A g c = some r) :
    (∀ x i, regName x = false → r.1 x i = g x i) ∧ r.2.l "tk" = c.l "tk" ∧
    r.2.l "sv" = c.l "sv" ∧ r.2.id = c.id := by
  unfold exec1 at h
  split at h
  · cases hi : (prog A)[c.pc]? with
    | none => simp [hi] at h
    | some ins =>
      simp only [hi] at h
      by_cases hs : seqOK ins = true
      · simp only [hs, ite_true, Option.some.injEq] at h
        subst h
        cases ins <;> simp [seqOK] at hs <;> simp [execInstr, upd_apply, hs]
        case assign x e => exact ⟨fun h => absurd h.symm hs.1, fun h => absurd h.symm hs.2⟩
        case load x r =>
          exact ⟨fun h => absurd h.symm hs.1.1, fun h => absurd h.symm hs.1.2⟩
        case store r e =>
          intro x i hx
          have : x ≠ r.name := fun e => by rw [e, hs] at hx; cases hx
          simp [Store.set_def, this]
      · simp [hs] at h
  · cases h

theorem regName_cases {x : String} (h : regName x = true) :
    x = "sa_head" ∨ x = "sa_next" ∨ x = "sa_in" := by
  have h' : (x = "sa_head" ∨ x = "sa_next") ∨ x = "sa_in" := by simpa [regName] using h
  rcases h' with (e | e) | e <;> simp [e]

theorem regName_st {x : String} (h : regName x = true) : stName x := by
  rcases regName_cases h with e | e | e <;> simp [e, stName]

/-- The body reads only the list's words. -/
theorem exec1_congr {g g2 : Store} {c : Cpu} {r : Store × Cpu} (ha : Agree g g2)
    (h : exec1 A g c = some r) : ∃ r2, exec1 A g2 c = some r2 ∧ r2.2 = r.2 ∧ Agree r.1 r2.1 := by
  unfold exec1 at h ⊢
  split at h
  · rename_i hb
    simp only [hb, ite_true]
    cases hi : (prog A)[c.pc]? with
    | none => simp [hi] at h
    | some ins =>
      simp only [hi] at h ⊢
      by_cases hs : seqOK ins = true
      · simp only [hs, ite_true, Option.some.injEq] at h ⊢
        subst h
        refine ⟨_, rfl, ?_, ?_⟩
        · cases ins <;> simp [seqOK] at hs <;> simp [execInstr]
          case load x r => rw [ha _ (regName_st hs.2)]
        · cases ins <;> simp [seqOK] at hs <;> simp only [execInstr] <;> try exact ha
          case store r e =>
            intro x hx
            funext i
            simp only [Store.set_def]
            rw [ha x hx]
      · simp [hs] at h
  · cases h

theorem Wp.congr {post : Store → Cpu → Prop}
    (hpost : ∀ g g2 c, Agree g g2 → post g c → post g2 c) :
    ∀ {m : Nat} {g g2 : Store} {c : Cpu}, Agree g g2 → Wp A m g c post → Wp A m g2 c post
  | 0, _, _, _, ha, h => hpost _ _ _ ha h
  | m + 1, g, g2, c, ha, h => by
    obtain ⟨r, he, hw⟩ := h.succ
    obtain ⟨r2, he2, hc, ha2⟩ := exec1_congr ha he
    unfold Wp; simp only [he2]; rw [hc]
    exact Wp.congr hpost ha2 hw

theorem set_given_comm (g : Store) {x : String} (hx : x ≠ "given") (u i v : Nat) :
    (g.set "given" u 1).set x i v = (g.set x i v).set "given" u 1 := by
  funext a b
  simp only [Store.set_def]
  by_cases h1 : a = x ∧ b = i
  · obtain ⟨rfl, rfl⟩ := h1; simp [hx]
  · simp [h1]

/-- A body's step does not read or write `given`. -/
theorem exec1_given {g : Store} {c : Cpu} {r : Store × Cpu} (u : Nat) (h : exec1 A g c = some r) :
    exec1 A (g.set "given" u 1) c = some (r.1.set "given" u 1, r.2) := by
  unfold exec1 at h ⊢
  split at h
  · rename_i hb
    simp only [hb, ite_true]
    cases hi : (prog A)[c.pc]? with
    | none => simp [hi] at h
    | some ins =>
      simp only [hi] at h ⊢
      by_cases hs : seqOK ins = true
      · simp only [hs, ite_true, Option.some.injEq] at h ⊢
        subst h
        cases ins <;> simp [seqOK] at hs <;> simp [execInstr]
        case load x r =>
          have hne : r.name ≠ "given" := fun e => by
            rcases regName_cases hs.2 with e' | e' | e' <;> rw [e'] at e <;> simp at e
          simp [Store.set_def, hne]
        case store r e =>
          have hne : r.name ≠ "given" := fun e => by
            rcases regName_cases hs with e' | e' | e' <;> rw [e'] at e <;> simp at e
          exact set_given_comm g hne _ _ _
      · simp [hs] at h
  · cases h

/-- The run of a CPU inside a section when another claims a slot: the
same run, the slot given at its end too. -/
theorem Wp.claim {post : Store → Cpu → Prop} {u : Nat} :
    ∀ {m : Nat} {g : Store} {c : Cpu}, g "given" u = 0 → Wp A m g c post →
      Wp A m (g.set "given" u 1) c
        (fun g' c' => ∃ g0, g' = g0.set "given" u 1 ∧ g0 "given" u = 0 ∧ post g0 c')
  | 0, g, _, h0, h => ⟨g, rfl, h0, h⟩
  | m + 1, g, c, h0, h => by
    obtain ⟨r, he, hw⟩ := h.succ
    have hr0 : r.1 "given" u = 0 := by rw [(exec1_frame he).1 _ _ (by decide)]; exact h0
    unfold Wp; simp only [exec1_given u he]
    exact Wp.claim hr0 hw

/-! ## The invariant's clause for a CPU in a section -/

/-- The bound on a section's body, in model steps: the free's nine.
SLOTARENA_MAX (concurrency/LOCKORDER) is one more, the release. -/
def BODY_MAX : Nat := 9

/-- Where a run from inside a section ends: at a release, with the
CPU's facts for that pc and `Stable` under its view there. -/
def Post {n : Nat} (A : Arena) (V : Fin n → Nat) (k : Fin n) (g' : Store) (c' : Cpu) : Prop :=
  relPc c'.pc ∧ CpuOK A c' ∧ Stable A.count g' (upd V k (view c'))

/-- The fill's free: nine steps. -/
theorem push_run20 {n : Nat} {g : Store} {c : Cpu} {V : Fin n → Nat} (k : Fin n)
    (hp : c.pc = 20) (hS : Stable A.count g (upd V k (c.l "i"))) (hi : c.l "i" ≠ 0) :
    Wp A 9 g c (Post A V k) := by
  obtain ⟨h1, h2, -⟩ := hS.held_in k (by simpa using hi)
  have hb := hS.held_out k (by simpa using hi)
  simp only [upd_same] at h1 h2 hb
  have hlt : c.l "i" < A.count + 1 := by omega
  run_simp [hp, hi, hlt, hb]
  refine ⟨by simp [relPc], by simp [CpuOK], ?_⟩
  have hv : ∀ l1, view { pc := 31, id := c.id, l := l1 } = 0 := by intro l1; simp [view, heldPc]
  rw [hv]
  have := hS.push (t := c.l "i") k (by simp) hi
  rwa [upd_upd] at this

/-- The user's free: nine steps. -/
theorem push_run61 {n : Nat} {g : Store} {c : Cpu} {V : Fin n → Nat} (k : Fin n)
    (hp : c.pc = 61) (hS : Stable A.count g (upd V k (c.l "i"))) (hi : c.l "i" ≠ 0) :
    Wp A 9 g c (Post A V k) := by
  obtain ⟨h1, h2, -⟩ := hS.held_in k (by simpa using hi)
  have hb := hS.held_out k (by simpa using hi)
  simp only [upd_same] at h1 h2 hb
  have hlt : c.l "i" < A.count + 1 := by omega
  run_simp [hp, hi, hlt, hb]
  refine ⟨by simp [relPc], by simp [CpuOK], ?_⟩
  have hv : ∀ l1, view { pc := 72, id := c.id, l := l1 } = 0 := by intro l1; simp [view, heldPc]
  rw [hv]
  have := hS.push (t := c.l "i") k (by simp) hi
  rwa [upd_upd] at this

/-- The alloc: two steps when the list is empty, six when not. -/
theorem pop_run {n : Nat} {g : Store} {c : Cpu} {V : Fin n → Nat} (k : Fin n)
    (hp : c.pc = 42) (hS : Stable A.count g (upd V k 0)) :
    ∃ m, m ≤ BODY_MAX ∧ Wp A m g c (Post A V k) := by
  have hv : ∀ l1 : String → Nat, view { pc := 48, id := c.id, l := l1 } = l1 "i" := by
    intro l1; simp [view, heldPc]
  by_cases h0 : g "sa_head" 0 = 0
  · refine ⟨2, by decide, ?_⟩
    run_simp [hp, h0]
    refine ⟨by simp [relPc], by simp [CpuOK], ?_⟩
    rw [hv]; simpa [upd_apply, h0] using hS
  · refine ⟨6, by decide, ?_⟩
    run_simp [hp, h0]
    refine ⟨by simp [relPc], by simp [CpuOK], ?_⟩
    rw [hv]
    have := hS.pop (t := g "sa_head" 0) k (by simp) rfl h0
    rw [upd_upd] at this
    simpa [upd_apply] using this

end VM.SlotArena
