-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.mremap
import vm.tlb

/-!
# vm/mremap_sim.lean

Concurrent n-CPU safety invariant and forward simulation to the generalized
TLB machine (`vm/tlb.lean`) for `space_move_run` (`vm/mremap.lean`, `progA`).

## What is proved
1. **Concurrent invariant (`Inv`, `inv_reach`)**: across any interleaving of
   `n` CPUs running `testRun absAcquire absRelease` (`progA`), each moving
   arbitrary valid PTE words (empty, lazy, R, W, X, NONE, or COW):
   - `bad_paths_dead`: neither `space_bad_move_run` (pc 56) nor
     `space_bad_move_dst` (pc 100) is ever reached.
   - `word_conserved`: at return (pc 106), `[new_va, new_va + 2)` holds the
     exact initial PTE words `(w0, w1)` (preserving frame, W^X, COW, and
     untouched-lazy tags), `[old_va, old_va + 2)` is empty, and `move_saved`
     is zeroed.
2. **TLB machine simulation (`Abs`, `sim`, `CReach`, `creach_sim`)**: every
   step of `progA` simulates `VM.Reach` of `vm/tlb.lean`, interleaved with
   arbitrary hardware `fill` / `evict` and arbitrary multi-CPU `join` / `load`
   (including multiple CPUs sharing the same address space `S`).
3. **SMP TLB shootdown headlines**:
   - `move_run_pre_publish_clean`: at loop-2 entry (pc 92, after the fence
     and cross-call, before publishing any destination PTE), every frame of
     the space's run is `.free` — in no CPU's TLB at any path and in no table.
   - `move_run_shootdown_clean`: at return (pc 106, `adaptive_release`),
     for every `j < 2`, no CPU holds any TLB entry for the old path
     `[0, old_va + j]`, and every present page is mapped at `[0, new_va + j]`
     with its exact preserved frame and permission.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Mremap
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat} {s : Sys n}

/-! ## Per-CPU slots, frames, and valid PTE words -/

/-- Virtual page index `j` (`j < 2`) in the active (`dir = 0` or `1`) half. -/
def slotOf (id dir j : Nat) : Nat :=
  if dir = 0 then 4 * id + 2 + j else 4 * id + 4 + j

/-- Unique frame number belonging to CPU `id`'s slot `j` (`j < 2`). -/
def frameOf (id j : Nat) : Nat :=
  if j = 0 then 2 * id + 1 else 2 * id + 2

/-- Chosen PTE word of CPU `c` for slot `j` (`j < 2`). -/
abbrev wordOf (c : Cpu) (j : Nat) : Nat :=
  if j = 0 then c.l "w0" else c.l "w1"

/-- Which space owns virtual page `v` (`0` if outside all CPU arenas). -/
def spaceOf (v : Nat) : Nat :=
  if v < 2 then 0 else (v - 2) / 4 + 1

/-- A valid PTE word whose mapped frame (if any) is `f ≥ 1`. -/
def ValidSlot (f w : Nat) : Prop :=
  w = 0 ∨ w = 1 ∨ (1 ≤ f ∧ w / 16 = f ∧ VM.Prot.Code (w % 16))

theorem ValidSlot.validWord {f w : Nat} (h : ValidSlot f w) : ValidWord w := by
  rcases h with rfl | rfl | ⟨hf, hd, hc⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨by omega, hc⟩)

theorem ValidSlot.frame_eq {f w : Nat} (h : ValidSlot f w) (hp : isPresent w) : w / 16 = f := by
  rcases h with rfl | rfl | ⟨_, hd, _⟩
  · simp [isPresent] at hp
  · simp [isPresent] at hp
  · exact hd

theorem validSlot_mul (f : Nat) (hf : 1 ≤ f) (p : Nat) (hp : VM.Prot.Code p) (hlt : p < 16) :
    ValidSlot f (f * 16 + p) :=
  Or.inr (Or.inr ⟨hf, by omega, by rwa [show (f * 16 + p) % 16 = p by omega]⟩)

theorem slotOf_space (id dir j : Nat) (hj : j < 2) :
    spaceOf (slotOf id dir j) = id + 1 := by
  unfold slotOf spaceOf; split <;> split <;> omega

theorem slotOf_ge2 (id dir j : Nat) : 2 ≤ slotOf id dir j := by
  unfold slotOf; split <;> omega

theorem slotOf_in_arena (id dir j : Nat) (hj : j < 2) :
    4 * id + 2 ≤ slotOf id dir j ∧ slotOf id dir j < 4 * id + 6 := by
  unfold slotOf; split <;> omega

theorem slotOf_ne_other (id dir j j' : Nat) (hdir : dir ≤ 1) (hj : j < 2) (hj' : j' < 2) :
    slotOf id dir j ≠ slotOf id (1 - dir) j' := by
  unfold slotOf
  rcases (by omega : dir = 0 ∨ dir = 1) with rfl | rfl <;> simp <;> omega

theorem slotOf_inj (id dir j1 j2 : Nat) (h : slotOf id dir j1 = slotOf id dir j2) : j1 = j2 := by
  unfold slotOf at h; split at h <;> omega

theorem slotOf_add (id dir j : Nat) : slotOf id dir 0 + j = slotOf id dir j := by
  unfold slotOf; split <;> omega

theorem frameOf_ge1 (id j : Nat) : 1 ≤ frameOf id j := by
  unfold frameOf; split <;> omega

theorem frameOf_inj {id1 id2 j1 j2 : Nat} (hj1 : j1 < 2) (hj2 : j2 < 2)
    (h : frameOf id1 j1 = frameOf id2 j2) : id1 = id2 ∧ j1 = j2 := by
  unfold frameOf at h
  rcases (by omega : j1 = 0 ∨ j1 = 1) with rfl | rfl <;>
  rcases (by omega : j2 = 0 ∨ j2 = 1) with rfl | rfl <;> simp at h <;> omega

/-! ## Per-CPU invariant -/

/-- Table and `move_saved` state of CPU `c` across every pc `0..108`. -/
structure PteState (g : Store) (c : Cpu) : Prop where
  le46 : c.pc ≤ 46 →
    (∀ m, m < 4 → g "pte" (4 * c.id + 2 + m) = 0) ∧
    (∀ j, j < 2 → g "move_saved" ((c.id + 1) * 16 + j) = 0)
  at47 : c.pc = 47 →
    g "pte" (4 * c.id + 2) = wordOf c 0 ∧
    g "pte" (4 * c.id + 3) = 0 ∧
    g "pte" (4 * c.id + 4) = 0 ∧
    g "pte" (4 * c.id + 5) = 0 ∧
    (∀ j, j < 2 → g "move_saved" ((c.id + 1) * 16 + j) = 0)
  idle : (48 ≤ c.pc ∧ c.pc ≤ 68) ∨ c.pc = 108 →
    ∀ j, j < 2 →
      g "pte" (slotOf c.id (c.l "dir") j) = wordOf c j ∧
      g "move_saved" ((c.id + 1) * 16 + j) = 0 ∧
      g "pte" (slotOf c.id (1 - c.l "dir") j) = 0
  loop1_i : 69 ≤ c.pc ∧ c.pc ≤ 87 → c.l "i" ≤ 2 ∧ (70 ≤ c.pc ∧ c.pc ≤ 86 → c.l "i" < 2)
  loop1_lt : 69 ≤ c.pc ∧ c.pc ≤ 87 → ∀ j, j < 2 → j < c.l "i" →
    g "pte" (slotOf c.id (c.l "dir") j) = 0 ∧
    g "move_saved" ((c.id + 1) * 16 + j) = wordOf c j ∧
    g "pte" (slotOf c.id (1 - c.l "dir") j) = 0
  loop1_eq_pre : (69 ≤ c.pc ∧ c.pc ≤ 75) ∨ c.pc = 87 → ∀ j, j < 2 → j = c.l "i" →
    g "pte" (slotOf c.id (c.l "dir") j) = wordOf c j ∧
    g "move_saved" ((c.id + 1) * 16 + j) = 0 ∧
    g "pte" (slotOf c.id (1 - c.l "dir") j) = 0
  loop1_eq_sav : c.pc = 76 ∨ c.pc = 77 → ∀ j, j < 2 → j = c.l "i" →
    g "pte" (slotOf c.id (c.l "dir") j) = wordOf c j ∧
    g "move_saved" ((c.id + 1) * 16 + j) = wordOf c j ∧
    g "pte" (slotOf c.id (1 - c.l "dir") j) = 0
  loop1_eq_clr : 78 ≤ c.pc ∧ c.pc ≤ 86 → ∀ j, j < 2 → j = c.l "i" →
    g "pte" (slotOf c.id (c.l "dir") j) = 0 ∧
    g "move_saved" ((c.id + 1) * 16 + j) = wordOf c j ∧
    g "pte" (slotOf c.id (1 - c.l "dir") j) = 0
  loop1_gt : 69 ≤ c.pc ∧ c.pc ≤ 87 → ∀ j, j < 2 → c.l "i" < j →
    g "pte" (slotOf c.id (c.l "dir") j) = wordOf c j ∧
    g "move_saved" ((c.id + 1) * 16 + j) = 0 ∧
    g "pte" (slotOf c.id (1 - c.l "dir") j) = 0
  mid : 88 ≤ c.pc ∧ c.pc ≤ 92 →
    ∀ j, j < 2 →
      g "pte" (slotOf c.id (c.l "dir") j) = 0 ∧
      g "move_saved" ((c.id + 1) * 16 + j) = wordOf c j ∧
      g "pte" (slotOf c.id (1 - c.l "dir") j) = 0
  loop2_i : 93 ≤ c.pc ∧ c.pc ≤ 105 → c.l "i" ≤ 2 ∧ (94 ≤ c.pc ∧ c.pc ≤ 104 → c.l "i" < 2)
  loop2_lt : 93 ≤ c.pc ∧ c.pc ≤ 105 → ∀ j, j < 2 → j < c.l "i" →
    g "pte" (slotOf c.id (c.l "dir") j) = 0 ∧
    g "move_saved" ((c.id + 1) * 16 + j) = 0 ∧
    g "pte" (slotOf c.id (1 - c.l "dir") j) = wordOf c j
  loop2_eq_pre : (93 ≤ c.pc ∧ c.pc ≤ 95) ∨ c.pc = 105 → ∀ j, j < 2 → j = c.l "i" →
    g "pte" (slotOf c.id (c.l "dir") j) = 0 ∧
    g "move_saved" ((c.id + 1) * 16 + j) = wordOf c j ∧
    g "pte" (slotOf c.id (1 - c.l "dir") j) = 0
  loop2_eq_mid : 96 ≤ c.pc ∧ c.pc ≤ 102 → ∀ j, j < 2 → j = c.l "i" →
    g "pte" (slotOf c.id (c.l "dir") j) = 0 ∧
    g "move_saved" ((c.id + 1) * 16 + j) = 0 ∧
    g "pte" (slotOf c.id (1 - c.l "dir") j) = 0
  loop2_eq_pub : 103 ≤ c.pc ∧ c.pc ≤ 104 → ∀ j, j < 2 → j = c.l "i" →
    g "pte" (slotOf c.id (c.l "dir") j) = 0 ∧
    g "move_saved" ((c.id + 1) * 16 + j) = 0 ∧
    g "pte" (slotOf c.id (1 - c.l "dir") j) = wordOf c j
  loop2_gt : 93 ≤ c.pc ∧ c.pc ≤ 105 → ∀ j, j < 2 → c.l "i" < j →
    g "pte" (slotOf c.id (c.l "dir") j) = 0 ∧
    g "move_saved" ((c.id + 1) * 16 + j) = wordOf c j ∧
    g "pte" (slotOf c.id (1 - c.l "dir") j) = 0
  done : 106 ≤ c.pc ∧ c.pc ≤ 107 →
    ∀ j, j < 2 →
      g "pte" (slotOf c.id (c.l "dir") j) = 0 ∧
      g "move_saved" ((c.id + 1) * 16 + j) = 0 ∧
      g "pte" (slotOf c.id (1 - c.l "dir") j) = wordOf c j

/-- Local variable and dead-PC invariant of CPU `c`. -/
structure LocState (g : Store) (c : Cpu) : Prop where
  pcMax : c.pc ≤ 108
  ne56 : c.pc ≠ 56
  ne57 : c.pc ≠ 57
  ne74 : c.pc ≠ 74
  ne100 : c.pc ≠ 100
  ne101 : c.pc ≠ 101
  cur : 1 ≤ c.pc → g "current" c.id = c.id + 1
  S : 3 ≤ c.pc → c.l "S" = c.id + 1
  base : 4 ≤ c.pc → c.l "base" = 4 * c.id + 2
  dirLe : 5 ≤ c.pc → c.l "dir" ≤ 1
  dir0Init : 5 ≤ c.pc ∧ c.pc ≤ 47 → c.l "dir" = 0
  n2 : 6 ≤ c.pc → c.l "n" = 2
  w0ok : (c.pc = 9 ∨ c.pc = 12 ∨ c.pc = 15 ∨ c.pc = 18 ∨ c.pc = 21 ∨ c.pc = 24 ∨ 26 ≤ c.pc) →
    ValidSlot (2 * c.id + 1) (c.l "w0")
  w1ok : (c.pc = 29 ∨ c.pc = 32 ∨ c.pc = 35 ∨ c.pc = 38 ∨ c.pc = 41 ∨ c.pc = 44 ∨ 46 ≤ c.pc) →
    ValidSlot (2 * c.id + 2) (c.l "w1")
  dir0Br : (c.pc = 50 ∨ c.pc = 51 ∨ c.pc = 52) → c.l "dir" = 0
  old51 : (c.pc = 51 ∨ c.pc = 52) → c.l "old_va" = 4 * c.id + 2
  new52 : c.pc = 52 → c.l "new_va" = 4 * c.id + 4
  dir1Br : (c.pc = 53 ∨ c.pc = 54) → c.l "dir" = 1
  old54 : c.pc = 54 → c.l "old_va" = 4 * c.id + 4
  vas : 55 ≤ c.pc ∧ c.pc ≤ 107 →
    c.l "old_va" = slotOf c.id (c.l "dir") 0 ∧ c.l "new_va" = slotOf c.id (1 - c.l "dir") 0
  lVal : 59 ≤ c.pc ∧ c.pc ≤ 106 → c.l "l" = c.id + 1
  meVal : 60 ≤ c.pc ∧ c.pc ≤ 66 → c.l "me" = c.id
  selfVal : 61 ≤ c.pc ∧ c.pc ≤ 66 → c.l "self" = c.id + 1
  fl68 : c.pc = 68 → c.l "flush" = 0
  eVal : 71 ≤ c.pc ∧ c.pc ≤ 77 → c.l "e" = slotOf c.id (c.l "dir") (c.l "i")
  xL1 : 73 ≤ c.pc ∧ c.pc ≤ 78 → c.l "x" = wordOf c (c.l "i")
  nzL1 : 77 ≤ c.pc ∧ c.pc ≤ 85 → wordOf c (c.l "i") ≠ 0
  pres79 : (c.pc = 79 ∨ c.pc = 80) → isPresent (wordOf c (c.l "i"))
  p80 : c.pc = 80 → c.l "p" = 1
  npres81 : c.pc = 81 → ¬ isPresent (wordOf c (c.l "i"))
  p82 : c.pc = 82 → (c.l "p" ≠ 0 ↔ isPresent (wordOf c (c.l "i")))
  pres83 : c.pc = 83 → isPresent (wordOf c (c.l "i"))
  flPre : (69 ≤ c.pc ∧ c.pc ≤ 83) ∨ c.pc = 87 →
    (c.l "flush" ≠ 0 ↔ ∃ j, j < c.l "i" ∧ isPresent (wordOf c j))
  flPost : 84 ≤ c.pc ∧ c.pc ≤ 86 →
    (c.l "flush" ≠ 0 ↔ ∃ j, j ≤ c.l "i" ∧ isPresent (wordOf c j))
  fl88 : c.pc = 88 → (c.l "flush" ≠ 0 ↔ ∃ j, j < 2 ∧ isPresent (wordOf c j))
  fl89 : (c.pc = 89 ∨ c.pc = 90) → ∃ j, j < 2 ∧ isPresent (wordOf c j)
  xL2 : 95 ≤ c.pc ∧ c.pc ≤ 102 → c.l "x" = wordOf c (c.l "i")
  nzL2 : 97 ≤ c.pc ∧ c.pc ≤ 102 → wordOf c (c.l "i") ≠ 0
  dVal : 98 ≤ c.pc ∧ c.pc ≤ 102 → c.l "d" = slotOf c.id (1 - c.l "dir") (c.l "i")
  y99 : c.pc = 99 → c.l "y" = 0

structure CpuInv (g : Store) (c : Cpu) : Prop where
  pte : PteState g c
  loc : LocState g c

structure Inv (s : Sys n) : Prop where
  ids : ∀ c : Fin n, (s.cpu c).id = c.val
  cpu : ∀ c : Fin n, CpuInv s.g (s.cpu c)
  out : ∀ a, (∀ c : Fin n, ¬ (4 * c.val + 2 ≤ a ∧ a < 4 * c.val + 6)) → s.g "pte" a = 0

/-- Frame lemma: writes outside CPU `c`'s disjoint arena preserve `CpuInv`. -/
theorem CpuInv.frame {g g' : Store} {c : Cpu} (h : CpuInv g c)
    (hcur : g' "current" c.id = g "current" c.id)
    (hpte : ∀ m, m < 4 → g' "pte" (4 * c.id + 2 + m) = g "pte" (4 * c.id + 2 + m))
    (hsav : ∀ j, j < 2 → g' "move_saved" ((c.id + 1) * 16 + j) = g "move_saved" ((c.id + 1) * 16 + j)) :
    CpuInv g' c := by
  have hslot : ∀ d j, j < 2 → g' "pte" (slotOf c.id d j) = g "pte" (slotOf c.id d j) := by
    intro d j hj; unfold slotOf; split
    · exact hpte j (by omega)
    · have heq : 4 * c.id + 2 + (2 + j) = 4 * c.id + 4 + j := by omega
      rw [← heq]; exact hpte (2 + j) (by omega)
  refine ⟨{
    le46 := fun hp => ⟨fun m hm => by rw [hpte m hm]; exact (h.pte.le46 hp).1 m hm,
                       fun j hj => by rw [hsav j hj]; exact (h.pte.le46 hp).2 j hj⟩
    at47 := fun hp => ⟨by rw [hpte 0 (by omega)]; exact (h.pte.at47 hp).1,
                       by rw [hpte 1 (by omega)]; exact (h.pte.at47 hp).2.1,
                       by rw [hpte 2 (by omega)]; exact (h.pte.at47 hp).2.2.1,
                       by rw [hpte 3 (by omega)]; exact (h.pte.at47 hp).2.2.2.1,
                       fun j hj => by rw [hsav j hj]; exact (h.pte.at47 hp).2.2.2.2 j hj⟩
    idle := fun hp j hj => by rw [hslot _ j hj, hsav j hj, hslot _ j hj]; exact h.pte.idle hp j hj
    loop1_i := h.pte.loop1_i
    loop1_lt := fun hp j hj hlt => by rw [hslot _ j hj, hsav j hj, hslot _ j hj]; exact h.pte.loop1_lt hp j hj hlt
    loop1_eq_pre := fun hp j hj heq => by rw [hslot _ j hj, hsav j hj, hslot _ j hj]; exact h.pte.loop1_eq_pre hp j hj heq
    loop1_eq_sav := fun hp j hj heq => by rw [hslot _ j hj, hsav j hj, hslot _ j hj]; exact h.pte.loop1_eq_sav hp j hj heq
    loop1_eq_clr := fun hp j hj heq => by rw [hslot _ j hj, hsav j hj, hslot _ j hj]; exact h.pte.loop1_eq_clr hp j hj heq
    loop1_gt := fun hp j hj hgt => by rw [hslot _ j hj, hsav j hj, hslot _ j hj]; exact h.pte.loop1_gt hp j hj hgt
    mid := fun hp j hj => by rw [hslot _ j hj, hsav j hj, hslot _ j hj]; exact h.pte.mid hp j hj
    loop2_i := h.pte.loop2_i
    loop2_lt := fun hp j hj hlt => by rw [hslot _ j hj, hsav j hj, hslot _ j hj]; exact h.pte.loop2_lt hp j hj hlt
    loop2_eq_pre := fun hp j hj heq => by rw [hslot _ j hj, hsav j hj, hslot _ j hj]; exact h.pte.loop2_eq_pre hp j hj heq
    loop2_eq_mid := fun hp j hj heq => by rw [hslot _ j hj, hsav j hj, hslot _ j hj]; exact h.pte.loop2_eq_mid hp j hj heq
    loop2_eq_pub := fun hp j hj heq => by rw [hslot _ j hj, hsav j hj, hslot _ j hj]; exact h.pte.loop2_eq_pub hp j hj heq
    loop2_gt := fun hp j hj hgt => by rw [hslot _ j hj, hsav j hj, hslot _ j hj]; exact h.pte.loop2_gt hp j hj hgt
    done := fun hp j hj => by rw [hslot _ j hj, hsav j hj, hslot _ j hj]; exact h.pte.done hp j hj
  }, { h.loc with cur := fun hp => by rw [hcur]; exact h.loc.cur hp }⟩

theorem inv_init : Inv (init n) := by
  refine ⟨fun c => rfl, fun c => ⟨?_, ?_⟩, fun _ _ => rfl⟩
  · exact {
      le46 := fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      at47 := by simp [init]
      idle := by simp [init]
      loop1_i := by simp [init]
      loop1_lt := by simp [init]
      loop1_eq_pre := by simp [init]
      loop1_eq_sav := by simp [init]
      loop1_eq_clr := by simp [init]
      loop1_gt := by simp [init]
      mid := by simp [init]
      loop2_i := by simp [init]
      loop2_lt := by simp [init]
      loop2_eq_pre := by simp [init]
      loop2_eq_mid := by simp [init]
      loop2_eq_pub := by simp [init]
      loop2_gt := by simp [init]
      done := by simp [init]
    }
  · exact {
      pcMax := by simp [init]
      ne56 := by simp [init]
      ne57 := by simp [init]
      ne74 := by simp [init]
      ne100 := by simp [init]
      ne101 := by simp [init]
      cur := by simp [init]
      S := by simp [init]
      base := by simp [init]
      dirLe := by simp [init]
      dir0Init := by simp [init]
      n2 := by simp [init]
      w0ok := by simp [init]
      w1ok := by simp [init]
      dir0Br := by simp [init]
      old51 := by simp [init]
      new52 := by simp [init]
      dir1Br := by simp [init]
      old54 := by simp [init]
      vas := by simp [init]
      lVal := by simp [init]
      meVal := by simp [init]
      selfVal := by simp [init]
      fl68 := by simp [init]
      eVal := by simp [init]
      xL1 := by simp [init]
      nzL1 := by simp [init]
      pres79 := by simp [init]
      p80 := by simp [init]
      npres81 := by simp [init]
      p82 := by simp [init]
      pres83 := by simp [init]
      flPre := by simp [init]
      flPost := by simp [init]
      fl88 := by simp [init]
      fl89 := by simp [init]
      xL2 := by simp [init]
      nzL2 := by simp [init]
      dVal := by simp [init]
      y99 := by simp [init]
    }

/-! ## Step preservation helpers -/

private theorem inv_of_cpu {s : Sys n} {k : Fin n} {g' : Store} {c' : Cpu}
    (h : Inv s) (hid : c'.id = (s.cpu k).id) (hk : CpuInv g' c')
    (hother : ∀ c : Fin n, c ≠ k →
      g' "current" c.val = s.g "current" c.val ∧
      (∀ m, m < 4 → g' "pte" (4 * c.val + 2 + m) = s.g "pte" (4 * c.val + 2 + m)) ∧
      (∀ j, j < 2 → g' "move_saved" ((c.val + 1) * 16 + j) = s.g "move_saved" ((c.val + 1) * 16 + j)))
    (hout : ∀ a, (∀ c : Fin n, ¬ (4 * c.val + 2 ≤ a ∧ a < 4 * c.val + 6)) → g' "pte" a = 0) :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  refine ⟨fun c => ?_, fun c => ?_, hout⟩
  · by_cases hck : c = k
    · subst hck; simp [upd_same, hid, h.ids]
    · simp [upd_ne _ _ _ _ hck, h.ids]
  · by_cases hck : c = k
    · subst hck; simpa [upd_same] using hk
    · simp only [upd_ne _ _ _ _ hck]
      obtain ⟨hc1, hc2, hc3⟩ := hother c hck
      have hcid := h.ids c
      exact (h.cpu c).frame (by rw [hcid]; exact hc1) (by rw [hcid]; exact hc2) (by rw [hcid]; exact hc3)

private theorem inv_of_plain {s : Sys n} {k : Fin n} {c' : Cpu}
    (h : Inv s) (hid : c'.id = (s.cpu k).id) (hk : CpuInv s.g c') :
    Inv { s with cpu := upd s.cpu k c' } :=
  inv_of_cpu h hid hk (fun _ _ => ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩) h.out

private theorem inv_of_nonpte {s : Sys n} {k : Fin n} {w : String} {idx val : Nat} {c' : Cpu}
    (h : Inv s) (hid : c'.id = (s.cpu k).id)
    (hw1 : w ≠ "pte") (hw2 : w ≠ "move_saved")
    (hwcur : w = "current" → idx = k.val)
    (hk : CpuInv (s.g.set w idx val) c') :
    Inv { s with g := s.g.set w idx val, cpu := upd s.cpu k c' } := by
  refine inv_of_cpu h hid hk (fun c hck => ⟨?_, fun m _ => ?_, fun j _ => ?_⟩) (fun a ha => ?_)
  · simp only [Store.set_def]
    split
    · rename_i hEq; exfalso; exact hck (Fin.ext (by have := hwcur hEq.1.symm; omega))
    · rfl
  · simp [Store.set_def, hw1.symm]
  · simp [Store.set_def, hw2.symm]
  · simp [Store.set_def, hw1.symm, h.out a ha]

private theorem inv_of_pte {s : Sys n} {k : Fin n} {idx val : Nat} {c' : Cpu}
    (h : Inv s) (hid : c'.id = (s.cpu k).id)
    (hidx : 4 * k.val + 2 ≤ idx ∧ idx < 4 * k.val + 6)
    (hk : CpuInv (s.g.set "pte" idx val) c') :
    Inv { s with g := s.g.set "pte" idx val, cpu := upd s.cpu k c' } := by
  refine inv_of_cpu h hid hk (fun c hck => ⟨?_, fun m hm => ?_, fun j _ => ?_⟩) (fun a ha => ?_)
  · simp [Store.set_def]
  · simp only [Store.set_def]
    split
    · rename_i hEq; exfalso; exact hck (Fin.ext (by omega))
    · rfl
  · simp [Store.set_def]
  · simp only [Store.set_def]
    split
    · rename_i hEq; exfalso; exact ha k (by omega)
    · exact h.out a ha

private theorem inv_of_saved {s : Sys n} {k : Fin n} {idx val : Nat} {c' : Cpu}
    (h : Inv s) (hid : c'.id = (s.cpu k).id)
    (hidx : (k.val + 1) * 16 ≤ idx ∧ idx < (k.val + 1) * 16 + 2)
    (hk : CpuInv (s.g.set "move_saved" idx val) c') :
    Inv { s with g := s.g.set "move_saved" idx val, cpu := upd s.cpu k c' } := by
  refine inv_of_cpu h hid hk (fun c hck => ⟨?_, fun m _ => ?_, fun j hj => ?_⟩) (fun a ha => ?_)
  · simp [Store.set_def]
  · simp [Store.set_def]
  · simp only [Store.set_def]
    split
    · rename_i hEq; exfalso; exact hck (Fin.ext (by omega))
    · rfl
  · simp [Store.set_def, h.out a ha]

/-- Helper: `step progA s k v` when `progA[(s.cpu k).pc]? = some ins` for non-switch instructions. -/
private theorem step_at {s : Sys n} {k : Fin n} {v p : Nat} {ins : Instr}
    (hpc : (s.cpu k).pc = p) (hins : progA[p]? = some ins)
    (hns : ∀ a b, ins ≠ .switch a b) (hnc : ∀ a b, ins ≠ .ctxinit a b) :
    step progA s k v =
      let r := execInstr s.g (s.cpu k) v ins
      { s with g := r.1, cpu := upd s.cpu k r.2 } := by
  unfold step
  rw [hpc, hins]
  cases ins with
  | switch a b => exact absurd rfl (hns a b)
  | ctxinit a b => exact absurd rfl (hnc a b)
  | _ => rfl

/-- Generic `PteState` when `pc ≤ 46` and `g` unchanged. -/
private theorem pteState_le46 {g : Store} {pc id : Nat} {l : String → Nat} (hpc : pc ≤ 46)
    (h1 : ∀ m, m < 4 → g "pte" (4 * id + 2 + m) = 0)
    (h2 : ∀ j, j < 2 → g "move_saved" ((id + 1) * 16 + j) = 0) :
    PteState g ⟨pc, id, l⟩ :=
  { le46 := fun _ => ⟨h1, h2⟩
    at47 := by dsimp only; omega
    idle := by dsimp only; omega
    loop1_i := by dsimp only; omega
    loop1_lt := by dsimp only; omega
    loop1_eq_pre := by dsimp only; omega
    loop1_eq_sav := by dsimp only; omega
    loop1_eq_clr := by dsimp only; omega
    loop1_gt := by dsimp only; omega
    mid := by dsimp only; omega
    loop2_i := by dsimp only; omega
    loop2_lt := by dsimp only; omega
    loop2_eq_pre := by dsimp only; omega
    loop2_eq_mid := by dsimp only; omega
    loop2_eq_pub := by dsimp only; omega
    loop2_gt := by dsimp only; omega
    done := by dsimp only; omega }

/-- Generic `PteState` when `48 ≤ pc ≤ 68 ∨ pc = 108`. -/
private theorem pteState_idle {g : Store} {pc id : Nat} {l : String → Nat}
    (hpc : (48 ≤ pc ∧ pc ≤ 68) ∨ pc = 108)
    (h : ∀ j, j < 2 →
      g "pte" (slotOf id (l "dir") j) = wordOf ⟨pc, id, l⟩ j ∧
      g "move_saved" ((id + 1) * 16 + j) = 0 ∧
      g "pte" (slotOf id (1 - l "dir") j) = 0) :
    PteState g ⟨pc, id, l⟩ :=
  { le46 := by dsimp only; omega
    at47 := by dsimp only; omega
    idle := fun _ => h
    loop1_i := by dsimp only; omega
    loop1_lt := by dsimp only; omega
    loop1_eq_pre := by dsimp only; omega
    loop1_eq_sav := by dsimp only; omega
    loop1_eq_clr := by dsimp only; omega
    loop1_gt := by dsimp only; omega
    mid := by dsimp only; omega
    loop2_i := by dsimp only; omega
    loop2_lt := by dsimp only; omega
    loop2_eq_pre := by dsimp only; omega
    loop2_eq_mid := by dsimp only; omega
    loop2_eq_pub := by dsimp only; omega
    loop2_gt := by dsimp only; omega
    done := by dsimp only; omega }

/-- Generic `PteState` when `88 ≤ pc ≤ 92`. -/
private theorem pteState_mid {g : Store} {pc id : Nat} {l : String → Nat}
    (hpc : 88 ≤ pc ∧ pc ≤ 92)
    (h : ∀ j, j < 2 →
      g "pte" (slotOf id (l "dir") j) = 0 ∧
      g "move_saved" ((id + 1) * 16 + j) = wordOf ⟨pc, id, l⟩ j ∧
      g "pte" (slotOf id (1 - l "dir") j) = 0) :
    PteState g ⟨pc, id, l⟩ :=
  { le46 := by dsimp only; omega
    at47 := by dsimp only; omega
    idle := by dsimp only; omega
    loop1_i := by dsimp only; omega
    loop1_lt := by dsimp only; omega
    loop1_eq_pre := by dsimp only; omega
    loop1_eq_sav := by dsimp only; omega
    loop1_eq_clr := by dsimp only; omega
    loop1_gt := by dsimp only; omega
    mid := fun _ => h
    loop2_i := by dsimp only; omega
    loop2_lt := by dsimp only; omega
    loop2_eq_pre := by dsimp only; omega
    loop2_eq_mid := by dsimp only; omega
    loop2_eq_pub := by dsimp only; omega
    loop2_gt := by dsimp only; omega
    done := by dsimp only; omega }

/-- Generic `PteState` when `106 ≤ pc ≤ 107`. -/
private theorem pteState_done {g : Store} {pc id : Nat} {l : String → Nat}
    (hpc : 106 ≤ pc ∧ pc ≤ 107)
    (h : ∀ j, j < 2 →
      g "pte" (slotOf id (l "dir") j) = 0 ∧
      g "move_saved" ((id + 1) * 16 + j) = 0 ∧
      g "pte" (slotOf id (1 - l "dir") j) = wordOf ⟨pc, id, l⟩ j) :
    PteState g ⟨pc, id, l⟩ :=
  { le46 := by dsimp only; omega
    at47 := by dsimp only; omega
    idle := by dsimp only; omega
    loop1_i := by dsimp only; omega
    loop1_lt := by dsimp only; omega
    loop1_eq_pre := by dsimp only; omega
    loop1_eq_sav := by dsimp only; omega
    loop1_eq_clr := by dsimp only; omega
    loop1_gt := by dsimp only; omega
    mid := by dsimp only; omega
    loop2_i := by dsimp only; omega
    loop2_lt := by dsimp only; omega
    loop2_eq_pre := by dsimp only; omega
    loop2_eq_mid := by dsimp only; omega
    loop2_eq_pub := by dsimp only; omega
    loop2_gt := by dsimp only; omega
    done := fun _ => h }

/-- Helper: `LocState` for any pc `p' ≤ 48` (all fields for `pc ≥ 49` are vacuous!). -/
private theorem locState_le48 {g : Store} {pc id : Nat} {l : String → Nat}
    (hle : pc ≤ 48)
    (hcur : 1 ≤ pc → g "current" id = id + 1)
    (hS : 3 ≤ pc → l "S" = id + 1)
    (hbase : 4 ≤ pc → l "base" = 4 * id + 2)
    (hdir0 : 5 ≤ pc → l "dir" = 0)
    (hn : 6 ≤ pc → l "n" = 2)
    (hw0 : (pc = 9 ∨ pc = 12 ∨ pc = 15 ∨ pc = 18 ∨ pc = 21 ∨ pc = 24 ∨ 26 ≤ pc) →
      ValidSlot (2 * id + 1) (l "w0"))
    (hw1 : (pc = 29 ∨ pc = 32 ∨ pc = 35 ∨ pc = 38 ∨ pc = 41 ∨ pc = 44 ∨ 46 ≤ pc) →
      ValidSlot (2 * id + 2) (l "w1")) :
    LocState g ⟨pc, id, l⟩ :=
  { pcMax := by dsimp only; omega, ne56 := by dsimp only; omega, ne57 := by dsimp only; omega, ne74 := by dsimp only; omega,
    ne100 := by dsimp only; omega, ne101 := by dsimp only; omega, cur := hcur, S := hS, base := hbase,
    dirLe := fun hp => by dsimp only at hp ⊢; rw [hdir0 hp]; omega, dir0Init := fun hp => hdir0 hp.1,
    n2 := hn, w0ok := hw0, w1ok := hw1,
    dir0Br := by dsimp only; omega, old51 := by dsimp only; omega, new52 := by dsimp only; omega, dir1Br := by dsimp only; omega, old54 := by dsimp only; omega,
    vas := by dsimp only; omega, lVal := by dsimp only; omega, meVal := by dsimp only; omega, selfVal := by dsimp only; omega, fl68 := by dsimp only; omega,
    eVal := by dsimp only; omega, xL1 := by dsimp only; omega, nzL1 := by dsimp only; omega, pres79 := by dsimp only; omega, p80 := by dsimp only; omega,
    npres81 := by dsimp only; omega, p82 := by dsimp only; omega, pres83 := by dsimp only; omega, flPre := by dsimp only; omega, flPost := by dsimp only; omega,
    fl88 := by dsimp only; omega, fl89 := by dsimp only; omega, xL2 := by dsimp only; omega, nzL2 := by dsimp only; omega, dVal := by dsimp only; omega, y99 := by dsimp only; omega }

/-- Helper for `br` in `chooseWord` (`pc ∈ {7,10,13,16,19,22,27,30,33,36,39,42}`). -/
private theorem step_choose_br {s : Sys n} {k : Fin n} {v p t : Nat} {cond : Cond}
    (h : Inv s) (hpc : (s.cpu k).pc = p) (hins : progA[p]? = some (.br cond t))
    (hp1 : 6 ≤ p) (hp2 : p + 1 ≤ 46) (ht : t ≤ 46)
    (hw0 : (p + 1 = 9 ∨ p + 1 = 12 ∨ p + 1 = 15 ∨ p + 1 = 18 ∨ p + 1 = 21 ∨ p + 1 = 24 ∨ 26 ≤ p + 1 ∨
            t = 9 ∨ t = 12 ∨ t = 15 ∨ t = 18 ∨ t = 21 ∨ t = 24 ∨ 26 ≤ t) → 26 ≤ p)
    (hw1 : (p + 1 = 29 ∨ p + 1 = 32 ∨ p + 1 = 35 ∨ p + 1 = 38 ∨ p + 1 = 41 ∨ p + 1 = 44 ∨ 46 ≤ p + 1 ∨
            t = 29 ∨ t = 32 ∨ t = 35 ∨ t = 38 ∨ t = 41 ∨ t = 44 ∨ 46 ≤ t) → 46 ≤ p) :
    Inv (step progA s k v) := by
  have ⟨hpte, hloc⟩ := h.cpu k
  rw [step_at hpc hins (by simp) (by simp)]
  dsimp only [execInstr]; rw [hpc]
  cases Cond.eval (s.cpu k) cond <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine inv_of_plain h rfl ⟨pteState_le46 ht (hpte.le46 (by omega)).1 (hpte.le46 (by omega)).2, ?_⟩
    exact locState_le48 (by omega) (fun _ => hloc.cur (by omega)) (fun _ => hloc.S (by omega))
      (fun _ => hloc.base (by omega)) (fun _ => hloc.dir0Init ⟨by omega, by omega⟩) (fun _ => hloc.n2 (by omega))
      (fun hp => hloc.w0ok (by have := hw0 (by omega); omega))
      (fun hp => hloc.w1ok (by have := hw1 (by omega); omega))
  · refine inv_of_plain h rfl ⟨pteState_le46 hp2 (hpte.le46 (by omega)).1 (hpte.le46 (by omega)).2, ?_⟩
    exact locState_le48 (by omega) (fun _ => hloc.cur (by omega)) (fun _ => hloc.S (by omega))
      (fun _ => hloc.base (by omega)) (fun _ => hloc.dir0Init ⟨by omega, by omega⟩) (fun _ => hloc.n2 (by omega))
      (fun hp => hloc.w0ok (by have := hw0 (by omega); omega))
      (fun hp => hloc.w1ok (by have := hw1 (by omega); omega))

/-- Helper for `jmp` in `chooseWord` (`pc ∈ {9,12,15,18,21,24,29,32,35,38,41,44}`). -/
private theorem step_choose_jmp {s : Sys n} {k : Fin n} {v p t : Nat}
    (h : Inv s) (hpc : (s.cpu k).pc = p) (hins : progA[p]? = some (.jmp t))
    (hp1 : 6 ≤ p) (hp2 : p ≤ 46) (ht : t ≤ 46)
    (hw0 : (t = 9 ∨ t = 12 ∨ t = 15 ∨ t = 18 ∨ t = 21 ∨ t = 24 ∨ 26 ≤ t) →
      (p = 9 ∨ p = 12 ∨ p = 15 ∨ p = 18 ∨ p = 21 ∨ p = 24 ∨ 26 ≤ p))
    (hw1 : (t = 29 ∨ t = 32 ∨ t = 35 ∨ t = 38 ∨ t = 41 ∨ t = 44 ∨ 46 ≤ t) →
      (p = 29 ∨ p = 32 ∨ p = 35 ∨ p = 38 ∨ p = 41 ∨ p = 44 ∨ 46 ≤ p)) :
    Inv (step progA s k v) := by
  have ⟨hpte, hloc⟩ := h.cpu k
  rw [step_at hpc hins (by simp) (by simp)]
  dsimp only [execInstr]
  refine inv_of_plain h rfl ⟨pteState_le46 ht (hpte.le46 (by omega)).1 (hpte.le46 (by omega)).2, ?_⟩
  exact locState_le48 (by omega) (fun _ => hloc.cur (by omega)) (fun _ => hloc.S (by omega))
    (fun _ => hloc.base (by omega)) (fun _ => hloc.dir0Init ⟨by omega, by omega⟩) (fun _ => hloc.n2 (by omega))
    (fun hp => hloc.w0ok (by rw [hpc]; exact hw0 hp))
    (fun hp => hloc.w1ok (by rw [hpc]; exact hw1 hp))

/-- Helper for `assign "w0"` (`pc ∈ {8,11,14,17,20,23,25}`). -/
private theorem step_assign_w0 {s : Sys n} {k : Fin n} {v p : Nat} {e : Expr}
    (h : Inv s) (hpc : (s.cpu k).pc = p) (hins : progA[p]? = some (.assign "w0" e))
    (hp1 : 6 ≤ p) (hp2 : p ≤ 25) (hval : ValidSlot (2 * (s.cpu k).id + 1) (e.eval (s.cpu k))) :
    Inv (step progA s k v) := by
  have ⟨hpte, hloc⟩ := h.cpu k
  rw [step_at hpc hins (by simp) (by simp)]
  dsimp only [execInstr]; rw [hpc]
  refine inv_of_plain h rfl ⟨pteState_le46 (by omega) (hpte.le46 (by omega)).1 (hpte.le46 (by omega)).2, ?_⟩
  exact locState_le48 (by omega) (fun _ => hloc.cur (by omega))
    (fun _ => by simp [upd_apply]; exact hloc.S (by omega))
    (fun _ => by simp [upd_apply]; exact hloc.base (by omega))
    (fun _ => by simp [upd_apply]; exact hloc.dir0Init ⟨by omega, by omega⟩)
    (fun _ => by simp [upd_apply]; exact hloc.n2 (by omega))
    (fun _ => by simpa [upd_apply] using hval) (by omega)

/-- Helper for `assign "w1"` (`pc ∈ {28,31,34,37,40,43,45}`). -/
private theorem step_assign_w1 {s : Sys n} {k : Fin n} {v p : Nat} {e : Expr}
    (h : Inv s) (hpc : (s.cpu k).pc = p) (hins : progA[p]? = some (.assign "w1" e))
    (hp1 : 26 ≤ p) (hp2 : p ≤ 45) (hval : ValidSlot (2 * (s.cpu k).id + 2) (e.eval (s.cpu k))) :
    Inv (step progA s k v) := by
  have ⟨hpte, hloc⟩ := h.cpu k
  rw [step_at hpc hins (by simp) (by simp)]
  dsimp only [execInstr]; rw [hpc]
  refine inv_of_plain h rfl ⟨pteState_le46 (by omega) (hpte.le46 (by omega)).1 (hpte.le46 (by omega)).2, ?_⟩
  exact locState_le48 (by omega) (fun _ => hloc.cur (by omega))
    (fun _ => by simp [upd_apply]; exact hloc.S (by omega))
    (fun _ => by simp [upd_apply]; exact hloc.base (by omega))
    (fun _ => by simp [upd_apply]; exact hloc.dir0Init ⟨by omega, by omega⟩)
    (fun _ => by simp [upd_apply]; exact hloc.n2 (by omega))
    (fun _ => by simp [upd_apply]; exact hloc.w0ok (by omega))
    (fun _ => by simpa [upd_apply] using hval)

/-- Step preservation for setup PCs `0..25`. -/
private theorem inv_step_setup_a (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : (s.cpu k).pc < 26) : Inv (step progA s k v) := by
  have ⟨hpte, hloc⟩ := h.cpu k
  have hid := h.ids k
  generalize hpc : (s.cpu k).pc = p at hlo
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨
      p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨
      p = 16 ∨ p = 17 ∨ p = 18 ∨ p = 19 ∨ p = 20 ∨ p = 21 ∨ p = 22 ∨ p = 23 ∨ p = 24 ∨ p = 25)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Ref.at_name, Ref.eval_at, Ref.eval, Expr.eval]; rw [hpc]
    refine inv_of_nonpte h rfl (by decide) (by decide) (fun _ => hid) ⟨?_, ?_⟩
    · exact pteState_le46 (by omega)
        (fun m hm => by simp [Store.set_def]; exact (hpte.le46 (by omega)).1 m hm)
        (fun j hj => by simp [Store.set_def]; exact (hpte.le46 (by omega)).2 j hj)
    · exact locState_le48 (by omega) (fun _ => by simp [Store.set_def]) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
  · rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Ref.at_name, Ref.eval_at, Ref.eval, Expr.eval]; rw [hpc]
    refine inv_of_nonpte h rfl (by decide) (by decide) (fun h => by simp at h) ⟨?_, ?_⟩
    · exact pteState_le46 (by omega)
        (fun m hm => by simp [Store.set_def]; exact (hpte.le46 (by omega)).1 m hm)
        (fun j hj => by simp [Store.set_def]; exact (hpte.le46 (by omega)).2 j hj)
    · exact locState_le48 (by omega) (fun _ => by simp [Store.set_def]; exact hloc.cur (by omega))
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Expr.eval]; rw [hpc]
    refine inv_of_plain h rfl ⟨pteState_le46 (by omega) (hpte.le46 (by omega)).1 (hpte.le46 (by omega)).2, ?_⟩
    exact locState_le48 (by omega) (fun _ => hloc.cur (by omega)) (fun _ => by simp [upd_apply])
      (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Expr.eval]; rw [hpc]
    refine inv_of_plain h rfl ⟨pteState_le46 (by omega) (hpte.le46 (by omega)).1 (hpte.le46 (by omega)).2, ?_⟩
    exact locState_le48 (by omega) (fun _ => hloc.cur (by omega))
      (fun _ => by simp [upd_apply]; exact hloc.S (by omega)) (fun _ => by simp [upd_apply]; omega)
      (by omega) (by omega) (by omega) (by omega)
  · rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Expr.eval]; rw [hpc]
    refine inv_of_plain h rfl ⟨pteState_le46 (by omega) (hpte.le46 (by omega)).1 (hpte.le46 (by omega)).2, ?_⟩
    exact locState_le48 (by omega) (fun _ => hloc.cur (by omega))
      (fun _ => by simp [upd_apply]; exact hloc.S (by omega))
      (fun _ => by simp [upd_apply]; exact hloc.base (by omega))
      (fun _ => by simp [upd_apply]) (by omega) (by omega) (by omega)
  · rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Expr.eval]; rw [hpc]
    refine inv_of_plain h rfl ⟨pteState_le46 (by omega) (hpte.le46 (by omega)).1 (hpte.le46 (by omega)).2, ?_⟩
    exact locState_le48 (by omega) (fun _ => hloc.cur (by omega))
      (fun _ => by simp [upd_apply]; exact hloc.S (by omega))
      (fun _ => by simp [upd_apply]; exact hloc.base (by omega))
      (fun _ => by simp [upd_apply]; exact hloc.dir0Init ⟨by omega, by omega⟩)
      (fun _ => by simp [upd_apply]) (by omega) (by omega)
  · rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr]; rw [hpc]
    refine inv_of_plain h rfl ⟨pteState_le46 (by omega) (hpte.le46 (by omega)).1 (hpte.le46 (by omega)).2, ?_⟩
    exact locState_le48 (by omega) (fun _ => hloc.cur (by omega))
      (fun _ => by simp [upd_apply]; exact hloc.S (by omega))
      (fun _ => by simp [upd_apply]; exact hloc.base (by omega))
      (fun _ => by simp [upd_apply]; exact hloc.dir0Init ⟨by omega, by omega⟩)
      (fun _ => by simp [upd_apply]; exact hloc.n2 (by omega)) (by omega) (by omega)
  · exact step_choose_br h hpc (by rw [progA_eq]; rfl) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact step_assign_w0 h hpc (by rw [progA_eq]; rfl) (by omega) (by omega) (Or.inl rfl)
  · exact step_choose_jmp h hpc (by rw [progA_eq]; rfl) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact step_choose_br h hpc (by rw [progA_eq]; rfl) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact step_assign_w0 h hpc (by rw [progA_eq]; rfl) (by omega) (by omega) (Or.inr (Or.inl rfl))
  · exact step_choose_jmp h hpc (by rw [progA_eq]; rfl) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact step_choose_br h hpc (by rw [progA_eq]; rfl) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact step_assign_w0 h hpc (by rw [progA_eq]; rfl) (by omega) (by omega)
      (by dsimp only [Expr.eval]; simpa [Nat.mul_comm] using validSlot_mul (2 * (s.cpu k).id + 1) (by omega) 0 (by unfold VM.Prot.Code; omega) (by omega))
  · exact step_choose_jmp h hpc (by rw [progA_eq]; rfl) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact step_choose_br h hpc (by rw [progA_eq]; rfl) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact step_assign_w0 h hpc (by rw [progA_eq]; rfl) (by omega) (by omega)
      (by dsimp only [Expr.eval]; rw [Nat.mul_comm (s.cpu k).id 2]; exact validSlot_mul (2 * (s.cpu k).id + 1) (by omega) 1 (by unfold VM.Prot.Code; omega) (by omega))
  · exact step_choose_jmp h hpc (by rw [progA_eq]; rfl) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact step_choose_br h hpc (by rw [progA_eq]; rfl) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact step_assign_w0 h hpc (by rw [progA_eq]; rfl) (by omega) (by omega)
      (by dsimp only [Expr.eval]; rw [Nat.mul_comm (s.cpu k).id 2]; exact validSlot_mul (2 * (s.cpu k).id + 1) (by omega) 2 (by unfold VM.Prot.Code; omega) (by omega))
  · exact step_choose_jmp h hpc (by rw [progA_eq]; rfl) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact step_choose_br h hpc (by rw [progA_eq]; rfl) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact step_assign_w0 h hpc (by rw [progA_eq]; rfl) (by omega) (by omega)
      (by dsimp only [Expr.eval]; rw [Nat.mul_comm (s.cpu k).id 2]; exact validSlot_mul (2 * (s.cpu k).id + 1) (by omega) 4 (by unfold VM.Prot.Code; omega) (by omega))
  · exact step_choose_jmp h hpc (by rw [progA_eq]; rfl) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact step_assign_w0 h hpc (by rw [progA_eq]; rfl) (by omega) (by omega)
      (by dsimp only [Expr.eval]; rw [Nat.mul_comm (s.cpu k).id 2]; exact validSlot_mul (2 * (s.cpu k).id + 1) (by omega) 8 (by unfold VM.Prot.Code; omega) (by omega))

/-- Step preservation for setup PCs `26..47`. -/
private theorem inv_step_setup_b (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 26 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 48) : Inv (step progA s k v) := by
  have ⟨hpte, hloc⟩ := h.cpu k
  have hid := h.ids k
  generalize hpc : (s.cpu k).pc = p at hlo hhi
  rcases (by omega : p = 26 ∨ p = 27 ∨ p = 28 ∨ p = 29 ∨ p = 30 ∨ p = 31 ∨ p = 32 ∨ p = 33 ∨
      p = 34 ∨ p = 35 ∨ p = 36 ∨ p = 37 ∨ p = 38 ∨ p = 39 ∨ p = 40 ∨ p = 41 ∨ p = 42 ∨ p = 43 ∨
      p = 44 ∨ p = 45 ∨ p = 46 ∨ p = 47)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr]; rw [hpc]
    refine inv_of_plain h rfl ⟨pteState_le46 (by omega) (hpte.le46 (by omega)).1 (hpte.le46 (by omega)).2, ?_⟩
    exact locState_le48 (by omega) (fun _ => hloc.cur (by omega))
      (fun _ => by simp [upd_apply]; exact hloc.S (by omega))
      (fun _ => by simp [upd_apply]; exact hloc.base (by omega))
      (fun _ => by simp [upd_apply]; exact hloc.dir0Init ⟨by omega, by omega⟩)
      (fun _ => by simp [upd_apply]; exact hloc.n2 (by omega))
      (fun _ => by simp [upd_apply]; exact hloc.w0ok (by omega)) (by omega)
  · exact step_choose_br h hpc (by rw [progA_eq]; rfl) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact step_assign_w1 h hpc (by rw [progA_eq]; rfl) (by omega) (by omega) (Or.inl rfl)
  · exact step_choose_jmp h hpc (by rw [progA_eq]; rfl) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact step_choose_br h hpc (by rw [progA_eq]; rfl) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact step_assign_w1 h hpc (by rw [progA_eq]; rfl) (by omega) (by omega) (Or.inr (Or.inl rfl))
  · exact step_choose_jmp h hpc (by rw [progA_eq]; rfl) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact step_choose_br h hpc (by rw [progA_eq]; rfl) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact step_assign_w1 h hpc (by rw [progA_eq]; rfl) (by omega) (by omega)
      (by dsimp only [Expr.eval]; simpa [Nat.mul_comm] using validSlot_mul (2 * (s.cpu k).id + 2) (by omega) 0 (by unfold VM.Prot.Code; omega) (by omega))
  · exact step_choose_jmp h hpc (by rw [progA_eq]; rfl) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact step_choose_br h hpc (by rw [progA_eq]; rfl) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact step_assign_w1 h hpc (by rw [progA_eq]; rfl) (by omega) (by omega)
      (by dsimp only [Expr.eval]; rw [Nat.mul_comm (s.cpu k).id 2]; exact validSlot_mul (2 * (s.cpu k).id + 2) (by omega) 1 (by unfold VM.Prot.Code; omega) (by omega))
  · exact step_choose_jmp h hpc (by rw [progA_eq]; rfl) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact step_choose_br h hpc (by rw [progA_eq]; rfl) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact step_assign_w1 h hpc (by rw [progA_eq]; rfl) (by omega) (by omega)
      (by dsimp only [Expr.eval]; rw [Nat.mul_comm (s.cpu k).id 2]; exact validSlot_mul (2 * (s.cpu k).id + 2) (by omega) 2 (by unfold VM.Prot.Code; omega) (by omega))
  · exact step_choose_jmp h hpc (by rw [progA_eq]; rfl) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact step_choose_br h hpc (by rw [progA_eq]; rfl) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact step_assign_w1 h hpc (by rw [progA_eq]; rfl) (by omega) (by omega)
      (by dsimp only [Expr.eval]; rw [Nat.mul_comm (s.cpu k).id 2]; exact validSlot_mul (2 * (s.cpu k).id + 2) (by omega) 4 (by unfold VM.Prot.Code; omega) (by omega))
  · exact step_choose_jmp h hpc (by rw [progA_eq]; rfl) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact step_assign_w1 h hpc (by rw [progA_eq]; rfl) (by omega) (by omega)
      (by dsimp only [Expr.eval]; rw [Nat.mul_comm (s.cpu k).id 2]; exact validSlot_mul (2 * (s.cpu k).id + 2) (by omega) 8 (by unfold VM.Prot.Code; omega) (by omega))
  · -- pc 46: store pte[base] := w0
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Ref.at_name, Ref.eval_at, Ref.eval, Expr.eval]; rw [hpc]
    have hb := hloc.base (by omega)
    refine inv_of_pte h rfl (by rw [hb, hid]; omega) ⟨?_, ?_⟩
    · exact {
        le46 := by dsimp only; omega
        at47 := fun _ => ⟨by simp [Store.set_def, hb, wordOf],
                          by simp [Store.set_def, hb]; exact (hpte.le46 (by omega)).1 1 (by omega),
                          by simp [Store.set_def, hb]; exact (hpte.le46 (by omega)).1 2 (by omega),
                          by simp [Store.set_def, hb]; exact (hpte.le46 (by omega)).1 3 (by omega),
                          fun j hj => by simp [Store.set_def]; exact (hpte.le46 (by omega)).2 j hj⟩
        idle := by dsimp only; omega, loop1_i := by dsimp only; omega, loop1_lt := by dsimp only; omega,
        loop1_eq_pre := by dsimp only; omega, loop1_eq_sav := by dsimp only; omega, loop1_eq_clr := by dsimp only; omega,
        loop1_gt := by dsimp only; omega, mid := by dsimp only; omega, loop2_i := by dsimp only; omega,
        loop2_lt := by dsimp only; omega, loop2_eq_pre := by dsimp only; omega, loop2_eq_mid := by dsimp only; omega,
        loop2_eq_pub := by dsimp only; omega, loop2_gt := by dsimp only; omega, done := by dsimp only; omega }
    · exact locState_le48 (by omega)
        (fun _ => by simp [Store.set_def]; exact hloc.cur (by omega))
        (fun _ => hloc.S (by omega)) (fun _ => hb)
        (fun _ => hloc.dir0Init ⟨by omega, by omega⟩)
        (fun _ => hloc.n2 (by omega)) (fun _ => hloc.w0ok (by omega)) (fun _ => hloc.w1ok (by omega))
  · -- pc 47: store pte[base + 1] := w1 -> pc 48 with dir = 0
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Ref.at_name, Ref.eval_at, Ref.eval, Expr.eval]; rw [hpc]
    have hb := hloc.base (by omega)
    have hd0 := hloc.dir0Init ⟨by omega, by omega⟩
    have h47 := hpte.at47 hpc
    refine inv_of_pte h rfl (by rw [hb, hid]; omega) ⟨?_, ?_⟩
    · refine pteState_idle (by omega) (fun j hj => ?_)
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · simp [slotOf, hd0, hb, Store.set_def, wordOf]
        exact ⟨by simpa [wordOf] using h47.1, h47.2.2.2.2 0 (by omega), h47.2.2.1⟩
      · simp [slotOf, hd0, hb, Store.set_def, wordOf]
        exact ⟨h47.2.2.2.2 1 (by omega), h47.2.2.2.1⟩
    · exact locState_le48 (by omega)
        (fun _ => by simp [Store.set_def]; exact hloc.cur (by omega))
        (fun _ => hloc.S (by omega)) (fun _ => hb)
        (fun _ => hd0) (fun _ => hloc.n2 (by omega))
        (fun _ => hloc.w0ok (by omega)) (fun _ => hloc.w1ok (by omega))

/-- Step preservation for PCs `48..68`. -/
private theorem inv_step_enter (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 48 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 69) : Inv (step progA s k v) := by
  have ⟨hpte, hloc⟩ := h.cpu k
  generalize hpc : (s.cpu k).pc = p at hlo hhi
  have hidle := hpte.idle (Or.inl ⟨by omega, by omega⟩)
  have hcur := hloc.cur (by omega)
  have hS := hloc.S (by omega)
  have hbase := hloc.base (by omega)
  have hdirLe := hloc.dirLe (by omega)
  have hn2 := hloc.n2 (by omega)
  have hw0 := hloc.w0ok (by omega)
  have hw1 := hloc.w1ok (by omega)
  have mkLoc : ∀ {g' : Store} {pc' id' : Nat} {l' : String → Nat},
      49 ≤ pc' ∧ pc' ≤ 69 → pc' ≠ 56 ∧ pc' ≠ 57 →
      g' "current" id' = id' + 1 →
      l' "S" = id' + 1 → l' "base" = 4 * id' + 2 → l' "dir" ≤ 1 → l' "n" = 2 →
      ValidSlot (2 * id' + 1) (l' "w0") → ValidSlot (2 * id' + 2) (l' "w1") →
      ((pc' = 50 ∨ pc' = 51 ∨ pc' = 52) → l' "dir" = 0) →
      ((pc' = 51 ∨ pc' = 52) → l' "old_va" = 4 * id' + 2) →
      (pc' = 52 → l' "new_va" = 4 * id' + 4) →
      ((pc' = 53 ∨ pc' = 54) → l' "dir" = 1) →
      (pc' = 54 → l' "old_va" = 4 * id' + 4) →
      (55 ≤ pc' → l' "old_va" = slotOf id' (l' "dir") 0 ∧ l' "new_va" = slotOf id' (1 - l' "dir") 0) →
      (59 ≤ pc' → l' "l" = id' + 1) →
      (60 ≤ pc' ∧ pc' ≤ 66 → l' "me" = id') →
      (61 ≤ pc' ∧ pc' ≤ 66 → l' "self" = id' + 1) →
      (pc' = 68 → l' "flush" = 0) →
      (pc' = 69 → l' "flush" = 0 ∧ l' "i" = 0) →
      LocState g' ⟨pc', id', l'⟩ := by
    intro g' pc' id' l' hpc' hne h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
    exact {
      pcMax := by dsimp only; omega, ne56 := hne.1, ne57 := hne.2, ne74 := by dsimp only; omega,
      ne100 := by dsimp only; omega, ne101 := by dsimp only; omega
      cur := fun _ => h1, S := fun _ => h2, base := fun _ => h3, dirLe := fun _ => h4
      dir0Init := by dsimp only; omega, n2 := fun _ => h5, w0ok := fun _ => h6, w1ok := fun _ => h7
      dir0Br := h8, old51 := h9, new52 := h10, dir1Br := h11, old54 := h12
      vas := fun hp => h13 hp.1, lVal := fun hp => h14 hp.1, meVal := h15, selfVal := h16
      fl68 := h17, eVal := by dsimp only; omega, xL1 := by dsimp only; omega, nzL1 := by dsimp only; omega,
      pres79 := by dsimp only; omega, p80 := by dsimp only; omega, npres81 := by dsimp only; omega,
      p82 := by dsimp only; omega, pres83 := by dsimp only; omega,
      flPre := fun hp => by
        dsimp only at hp ⊢; have hp69 : pc' = 69 := by omega
        obtain ⟨hfl, hi0⟩ := h18 hp69; simp [hfl, hi0]
      flPost := by dsimp only; omega, fl88 := by dsimp only; omega, fl89 := by dsimp only; omega,
      xL2 := by dsimp only; omega, nzL2 := by dsimp only; omega, dVal := by dsimp only; omega, y99 := by dsimp only; omega }
  rcases (by omega : p = 48 ∨ p = 49 ∨ p = 50 ∨ p = 51 ∨ p = 52 ∨ p = 53 ∨ p = 54 ∨
      p = 55 ∨ p = 56 ∨ p = 57 ∨ p = 58 ∨ p = 59 ∨ p = 60 ∨ p = 61 ∨ p = 62 ∨ p = 63 ∨
      p = 64 ∨ p = 65 ∨ p = 66 ∨ p = 67 ∨ p = 68)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 48
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr]; rw [hpc]; simp only [Cond.eval, ↓reduceIte]
    exact inv_of_plain h rfl ⟨pteState_idle (by omega) hidle,
      mkLoc (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · -- 49
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr]; rw [hpc]
    cases hb : Cond.eval (s.cpu k) (.eq (.var "dir") (.lit 0)) <;> simp only [↓reduceIte, Bool.false_eq_true]
    · have hd1 : (s.cpu k).l "dir" = 1 := by simp [Cond.eval, Expr.eval] at hb; omega
      exact inv_of_plain h rfl ⟨pteState_idle (by omega) hidle,
        mkLoc (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1
          (by omega) (by omega) (by omega) (fun _ => hd1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    · have hd0 : (s.cpu k).l "dir" = 0 := by simpa [Cond.eval, Expr.eval] using hb
      exact inv_of_plain h rfl ⟨pteState_idle (by omega) hidle,
        mkLoc (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1
          (fun _ => hd0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · -- 50
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Expr.eval]; rw [hpc]
    have hd0 := hloc.dir0Br (by omega)
    exact inv_of_plain h rfl ⟨pteState_idle (by omega) (fun j hj => by simpa [wordOf, upd_apply] using hidle j hj),
      mkLoc (by omega) (by omega) hcur (by simp [upd_apply, hS]) (by simp [upd_apply, hbase])
        (by simp [upd_apply, hdirLe]) (by simp [upd_apply, hn2]) (by simpa [upd_apply] using hw0) (by simpa [upd_apply] using hw1)
        (fun _ => by simp [upd_apply, hd0]) (fun _ => by simp [upd_apply, hbase]) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · -- 51
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Expr.eval]; rw [hpc]
    have hd0 := hloc.dir0Br (by omega); have ho := hloc.old51 (by omega)
    exact inv_of_plain h rfl ⟨pteState_idle (by omega) (fun j hj => by simpa [wordOf, upd_apply] using hidle j hj),
      mkLoc (by omega) (by omega) hcur (by simp [upd_apply, hS]) (by simp [upd_apply, hbase])
        (by simp [upd_apply, hdirLe]) (by simp [upd_apply, hn2]) (by simpa [upd_apply] using hw0) (by simpa [upd_apply] using hw1)
        (fun _ => by simp [upd_apply, hd0]) (fun _ => by simp [upd_apply, ho]) (fun _ => by simp [upd_apply, hbase])
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · -- 52
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr]
    have hd0 := hloc.dir0Br (by omega); have ho := hloc.old51 (by omega); have hn_ := hloc.new52 hpc
    exact inv_of_plain h rfl ⟨pteState_idle (by omega) hidle,
      mkLoc (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun _ => by simp [slotOf, hd0, ho, hn_]) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · -- 53
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Expr.eval]; rw [hpc]
    have hd1 := hloc.dir1Br (by omega)
    exact inv_of_plain h rfl ⟨pteState_idle (by omega) (fun j hj => by simpa [wordOf, upd_apply] using hidle j hj),
      mkLoc (by omega) (by omega) hcur (by simp [upd_apply, hS]) (by simp [upd_apply, hbase])
        (by simp [upd_apply, hdirLe]) (by simp [upd_apply, hn2]) (by simpa [upd_apply] using hw0) (by simpa [upd_apply] using hw1)
        (by omega) (by omega) (by omega) (fun _ => by simp [upd_apply, hd1]) (fun _ => by simp [upd_apply, hbase])
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · -- 54
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Expr.eval]; rw [hpc]
    have hd1 := hloc.dir1Br (by omega); have ho := hloc.old54 hpc
    exact inv_of_plain h rfl ⟨pteState_idle (by omega) (fun j hj => by simpa [wordOf, upd_apply] using hidle j hj),
      mkLoc (by omega) (by omega) hcur (by simp [upd_apply, hS]) (by simp [upd_apply, hbase])
        (by simp [upd_apply, hdirLe]) (by simp [upd_apply, hn2]) (by simpa [upd_apply] using hw0) (by simpa [upd_apply] using hw1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun _ => by simp [upd_apply, slotOf, hd1, ho, hbase]) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · -- 55: br (16 < n) 58 -> always jumps to 58
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr]; rw [hpc]
    have hcond : Cond.eval (s.cpu k) (.lt (.sym "SPACE_RUN_MAX" 16) (.var "n")) = false := by
      simp [Cond.eval, Expr.eval, hn2]
    rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hvas := hloc.vas ⟨by omega, by omega⟩
    exact inv_of_plain h rfl ⟨pteState_idle (by omega) hidle,
      mkLoc (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1
        (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => hvas)
        (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · exact absurd hpc hloc.ne56
  · exact absurd hpc hloc.ne57
  · -- 58
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Expr.eval]; rw [hpc]
    have hvas := hloc.vas ⟨by omega, by omega⟩
    exact inv_of_plain h rfl ⟨pteState_idle (by omega) (fun j hj => by simpa [wordOf, upd_apply] using hidle j hj),
      mkLoc (by omega) (by omega) hcur (by simp [upd_apply, hS]) (by simp [upd_apply, hbase])
        (by simp [upd_apply, hdirLe]) (by simp [upd_apply, hn2]) (by simpa [upd_apply] using hw0) (by simpa [upd_apply] using hw1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by simpa [upd_apply] using hvas)
        (fun _ => by simp [upd_apply, hS]) (by omega) (by omega) (by omega) (by omega)⟩
  · -- 59
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Expr.eval]; rw [hpc]
    have hvas := hloc.vas ⟨by omega, by omega⟩; have hl := hloc.lVal ⟨by omega, by omega⟩
    exact inv_of_plain h rfl ⟨pteState_idle (by omega) (fun j hj => by simpa [wordOf, upd_apply] using hidle j hj),
      mkLoc (by omega) (by omega) hcur (by simp [upd_apply, hS]) (by simp [upd_apply, hbase])
        (by simp [upd_apply, hdirLe]) (by simp [upd_apply, hn2]) (by simpa [upd_apply] using hw0) (by simpa [upd_apply] using hw1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by simpa [upd_apply] using hvas)
        (fun _ => by simp [upd_apply, hl]) (fun _ => by simp [upd_apply]) (by omega) (by omega) (by omega)⟩
  · -- 60
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Ref.at_name, Ref.eval_at, Ref.eval, Expr.eval]; rw [hpc]
    have hvas := hloc.vas ⟨by omega, by omega⟩; have hl := hloc.lVal ⟨by omega, by omega⟩
    have hme := hloc.meVal ⟨by omega, by omega⟩
    exact inv_of_plain h rfl ⟨pteState_idle (by omega) (fun j hj => by simpa [wordOf, upd_apply] using hidle j hj),
      mkLoc (by omega) (by omega) hcur (by simp [upd_apply, hS]) (by simp [upd_apply, hbase])
        (by simp [upd_apply, hdirLe]) (by simp [upd_apply, hn2]) (by simpa [upd_apply] using hw0) (by simpa [upd_apply] using hw1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by simpa [upd_apply] using hvas)
        (fun _ => by simp [upd_apply, hl]) (fun _ => by simp [upd_apply, hme])
        (fun _ => by simp [upd_apply, hme, hcur]) (by omega) (by omega)⟩
  · -- 61
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr]; rw [hpc]; simp only [Cond.eval, ↓reduceIte]
    have hvas := hloc.vas ⟨by omega, by omega⟩; have hl := hloc.lVal ⟨by omega, by omega⟩
    have hme := hloc.meVal ⟨by omega, by omega⟩; have hself := hloc.selfVal ⟨by omega, by omega⟩
    exact inv_of_plain h rfl ⟨pteState_idle (by omega) hidle,
      mkLoc (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun _ => hvas) (fun _ => hl) (fun _ => hme) (fun _ => hself) (by omega) (by omega)⟩
  · -- 62: cas "old" owner[l] 0 self
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Ref.at_name, Ref.eval_at, Ref.eval, Expr.eval]; rw [hpc]
    have hvas := hloc.vas ⟨by omega, by omega⟩; have hl := hloc.lVal ⟨by omega, by omega⟩
    have hme := hloc.meVal ⟨by omega, by omega⟩; have hself := hloc.selfVal ⟨by omega, by omega⟩
    by_cases ho0 : s.g "owner" ((s.cpu k).l "l") = 0
    · simp only [ho0, ↓reduceIte]
      refine inv_of_nonpte h rfl (by decide) (by decide) (fun h => by simp at h) ⟨?_, ?_⟩
      · exact pteState_idle (by omega) (fun j hj => by simpa [Store.set_def, wordOf, upd_apply] using hidle j hj)
      · exact mkLoc (by omega) (by omega) (by simp [Store.set_def, hcur])
          (by simp [upd_apply, hS]) (by simp [upd_apply, hbase]) (by simp [upd_apply, hdirLe])
          (by simp [upd_apply, hn2]) (by simpa [upd_apply] using hw0) (by simpa [upd_apply] using hw1)
          (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by simpa [upd_apply] using hvas)
          (fun _ => by simp [upd_apply, hl]) (fun _ => by simp [upd_apply, hme])
          (fun _ => by simp [upd_apply, hself]) (by omega) (by omega)
    · simp only [ho0, ↓reduceIte]
      exact inv_of_plain h rfl ⟨pteState_idle (by omega) (fun j hj => by simpa [wordOf, upd_apply] using hidle j hj),
        mkLoc (by omega) (by omega) hcur (by simp [upd_apply, hS]) (by simp [upd_apply, hbase]) (by simp [upd_apply, hdirLe])
          (by simp [upd_apply, hn2]) (by simpa [upd_apply] using hw0) (by simpa [upd_apply] using hw1)
          (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by simpa [upd_apply] using hvas)
          (fun _ => by simp [upd_apply, hl]) (fun _ => by simp [upd_apply, hme])
          (fun _ => by simp [upd_apply, hself]) (by omega) (by omega)⟩
  · -- 63
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr]; rw [hpc]
    have hvas := hloc.vas ⟨by omega, by omega⟩; have hl := hloc.lVal ⟨by omega, by omega⟩
    have hme := hloc.meVal ⟨by omega, by omega⟩; have hself := hloc.selfVal ⟨by omega, by omega⟩
    cases Cond.eval (s.cpu k) _ <;> simp only [↓reduceIte, Bool.false_eq_true]
    all_goals
      exact inv_of_plain h rfl ⟨pteState_idle (by omega) hidle,
        mkLoc (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1
          (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun _ => hvas) (fun _ => hl) (fun _ => hme) (fun _ => hself) (by omega) (by omega)⟩
  · -- 64
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]; dsimp only [execInstr]
    have hvas := hloc.vas ⟨by omega, by omega⟩; have hl := hloc.lVal ⟨by omega, by omega⟩
    exact inv_of_plain h rfl ⟨pteState_idle (by omega) hidle,
      mkLoc (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun _ => hvas) (fun _ => hl) (by omega) (by omega) (by omega) (by omega)⟩
  · -- 65
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]; dsimp only [execInstr]
    have hvas := hloc.vas ⟨by omega, by omega⟩; have hl := hloc.lVal ⟨by omega, by omega⟩
    have hme := hloc.meVal ⟨by omega, by omega⟩; have hself := hloc.selfVal ⟨by omega, by omega⟩
    exact inv_of_plain h rfl ⟨pteState_idle (by omega) hidle,
      mkLoc (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun _ => hvas) (fun _ => hl) (fun _ => hme) (fun _ => hself) (by omega) (by omega)⟩
  · -- 66
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]; dsimp only [execInstr]
    have hvas := hloc.vas ⟨by omega, by omega⟩; have hl := hloc.lVal ⟨by omega, by omega⟩
    have hme := hloc.meVal ⟨by omega, by omega⟩; have hself := hloc.selfVal ⟨by omega, by omega⟩
    exact inv_of_plain h rfl ⟨pteState_idle (by omega) hidle,
      mkLoc (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun _ => hvas) (fun _ => hl) (fun _ => hme) (fun _ => hself) (by omega) (by omega)⟩
  · -- 67
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Expr.eval]; rw [hpc]
    have hvas := hloc.vas ⟨by omega, by omega⟩; have hl := hloc.lVal ⟨by omega, by omega⟩
    exact inv_of_plain h rfl ⟨pteState_idle (by omega) (fun j hj => by simpa [wordOf, upd_apply] using hidle j hj),
      mkLoc (by omega) (by omega) hcur (by simp [upd_apply, hS]) (by simp [upd_apply, hbase])
        (by simp [upd_apply, hdirLe]) (by simp [upd_apply, hn2]) (by simpa [upd_apply] using hw0) (by simpa [upd_apply] using hw1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by simpa [upd_apply] using hvas)
        (fun _ => by simp [upd_apply, hl]) (by omega) (by omega) (fun _ => by simp [upd_apply]) (by omega)⟩
  · -- 68
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Expr.eval]; rw [hpc]
    have hvas := hloc.vas ⟨by omega, by omega⟩; have hl := hloc.lVal ⟨by omega, by omega⟩
    have hfl := hloc.fl68 hpc
    refine inv_of_plain h rfl ⟨?_, ?_⟩
    · exact {
        le46 := by dsimp only; omega, at47 := by dsimp only; omega, idle := by dsimp only; omega,
        loop1_i := fun _ => ⟨by simp [upd_apply], by dsimp only; omega⟩
        loop1_lt := fun _ j _ hlt => by simp [upd_apply] at hlt
        loop1_eq_pre := fun _ j hj _ => by simpa [wordOf, upd_apply] using hidle j hj
        loop1_eq_sav := by dsimp only; omega, loop1_eq_clr := by dsimp only; omega
        loop1_gt := fun _ j hj _ => by simpa [wordOf, upd_apply] using hidle j hj
        mid := by dsimp only; omega, loop2_i := by dsimp only; omega, loop2_lt := by dsimp only; omega,
        loop2_eq_pre := by dsimp only; omega, loop2_eq_mid := by dsimp only; omega,
        loop2_eq_pub := by dsimp only; omega, loop2_gt := by dsimp only; omega, done := by dsimp only; omega }
    · exact mkLoc (by omega) (by omega) hcur (by simp [upd_apply, hS]) (by simp [upd_apply, hbase])
        (by simp [upd_apply, hdirLe]) (by simp [upd_apply, hn2]) (by simpa [upd_apply] using hw0) (by simpa [upd_apply] using hw1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by simpa [upd_apply] using hvas)
        (fun _ => by simp [upd_apply, hl]) (by omega) (by omega) (by omega) (fun _ => by simp [upd_apply, hfl])

/-- Step preservation for loop 1 (`69..87`). -/
private theorem inv_step_loop1 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 69 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 88) : Inv (step progA s k v) := by
  have ⟨hpte, hloc⟩ := h.cpu k
  have hid := h.ids k
  generalize hpc : (s.cpu k).pc = p at hlo hhi
  have hcur := hloc.cur (by omega); have hS := hloc.S (by omega); have hbase := hloc.base (by omega)
  have hdirLe := hloc.dirLe (by omega); have hn2 := hloc.n2 (by omega)
  have hw0 := hloc.w0ok (by omega); have hw1 := hloc.w1ok (by omega)
  have hvas := hloc.vas ⟨by omega, by omega⟩; have hl := hloc.lVal ⟨by omega, by omega⟩
  have ⟨hiLe, hiLt⟩ := hpte.loop1_i ⟨by omega, by omega⟩
  have mkLoc : ∀ {g' : Store} {pc' id' : Nat} {l' : String → Nat},
      69 ≤ pc' ∧ pc' ≤ 88 → pc' ≠ 74 →
      g' "current" id' = id' + 1 →
      l' "S" = id' + 1 → l' "base" = 4 * id' + 2 → l' "dir" ≤ 1 → l' "n" = 2 →
      ValidSlot (2 * id' + 1) (l' "w0") → ValidSlot (2 * id' + 2) (l' "w1") →
      (l' "old_va" = slotOf id' (l' "dir") 0 ∧ l' "new_va" = slotOf id' (1 - l' "dir") 0) →
      l' "l" = id' + 1 →
      (71 ≤ pc' ∧ pc' ≤ 77 → l' "e" = slotOf id' (l' "dir") (l' "i")) →
      (73 ≤ pc' ∧ pc' ≤ 78 → l' "x" = wordOf ⟨pc', id', l'⟩ (l' "i")) →
      (77 ≤ pc' ∧ pc' ≤ 85 → wordOf ⟨pc', id', l'⟩ (l' "i") ≠ 0) →
      ((pc' = 79 ∨ pc' = 80) → isPresent (wordOf ⟨pc', id', l'⟩ (l' "i"))) →
      (pc' = 80 → l' "p" = 1) →
      (pc' = 81 → ¬ isPresent (wordOf ⟨pc', id', l'⟩ (l' "i"))) →
      (pc' = 82 → (l' "p" ≠ 0 ↔ isPresent (wordOf ⟨pc', id', l'⟩ (l' "i")))) →
      (pc' = 83 → isPresent (wordOf ⟨pc', id', l'⟩ (l' "i"))) →
      ((69 ≤ pc' ∧ pc' ≤ 83) ∨ pc' = 87 → (l' "flush" ≠ 0 ↔ ∃ j, j < l' "i" ∧ isPresent (wordOf ⟨pc', id', l'⟩ j))) →
      (84 ≤ pc' ∧ pc' ≤ 86 → (l' "flush" ≠ 0 ↔ ∃ j, j ≤ l' "i" ∧ isPresent (wordOf ⟨pc', id', l'⟩ j))) →
      (pc' = 88 → (l' "flush" ≠ 0 ↔ ∃ j, j < 2 ∧ isPresent (wordOf ⟨pc', id', l'⟩ j))) →
      LocState g' ⟨pc', id', l'⟩ := by
    intro g' pc' id' l' hpc' hne h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
    exact {
      pcMax := by dsimp only; omega, ne56 := by dsimp only; omega, ne57 := by dsimp only; omega,
      ne74 := hne, ne100 := by dsimp only; omega, ne101 := by dsimp only; omega
      cur := fun _ => h1, S := fun _ => h2, base := fun _ => h3, dirLe := fun _ => h4
      dir0Init := by dsimp only; omega, n2 := fun _ => h5, w0ok := fun _ => h6, w1ok := fun _ => h7
      dir0Br := by dsimp only; omega, old51 := by dsimp only; omega, new52 := by dsimp only; omega,
      dir1Br := by dsimp only; omega, old54 := by dsimp only; omega
      vas := fun _ => h8, lVal := fun _ => h9, meVal := by dsimp only; omega, selfVal := by dsimp only; omega, fl68 := by dsimp only; omega
      eVal := h10, xL1 := h11, nzL1 := h12, pres79 := h13, p80 := h14, npres81 := h15,
      p82 := h16, pres83 := h17, flPre := h18, flPost := h19, fl88 := h20, fl89 := by dsimp only; omega,
      xL2 := by dsimp only; omega, nzL2 := by dsimp only; omega, dVal := by dsimp only; omega, y99 := by dsimp only; omega }
  have mkPteL1 : ∀ {g' : Store} {pc' id' : Nat} {l' : String → Nat},
      69 ≤ pc' ∧ pc' ≤ 87 →
      l' "i" ≤ 2 ∧ (70 ≤ pc' ∧ pc' ≤ 86 → l' "i" < 2) →
      (∀ j, j < 2 → j < l' "i" →
        g' "pte" (slotOf id' (l' "dir") j) = 0 ∧
        g' "move_saved" ((id' + 1) * 16 + j) = wordOf ⟨pc', id', l'⟩ j ∧
        g' "pte" (slotOf id' (1 - l' "dir") j) = 0) →
      ((69 ≤ pc' ∧ pc' ≤ 75) ∨ pc' = 87 → ∀ j, j < 2 → j = l' "i" →
        g' "pte" (slotOf id' (l' "dir") j) = wordOf ⟨pc', id', l'⟩ j ∧
        g' "move_saved" ((id' + 1) * 16 + j) = 0 ∧
        g' "pte" (slotOf id' (1 - l' "dir") j) = 0) →
      (pc' = 76 ∨ pc' = 77 → ∀ j, j < 2 → j = l' "i" →
        g' "pte" (slotOf id' (l' "dir") j) = wordOf ⟨pc', id', l'⟩ j ∧
        g' "move_saved" ((id' + 1) * 16 + j) = wordOf ⟨pc', id', l'⟩ j ∧
        g' "pte" (slotOf id' (1 - l' "dir") j) = 0) →
      (78 ≤ pc' ∧ pc' ≤ 86 → ∀ j, j < 2 → j = l' "i" →
        g' "pte" (slotOf id' (l' "dir") j) = 0 ∧
        g' "move_saved" ((id' + 1) * 16 + j) = wordOf ⟨pc', id', l'⟩ j ∧
        g' "pte" (slotOf id' (1 - l' "dir") j) = 0) →
      (∀ j, j < 2 → l' "i" < j →
        g' "pte" (slotOf id' (l' "dir") j) = wordOf ⟨pc', id', l'⟩ j ∧
        g' "move_saved" ((id' + 1) * 16 + j) = 0 ∧
        g' "pte" (slotOf id' (1 - l' "dir") j) = 0) →
      PteState g' ⟨pc', id', l'⟩ := by
    intro g' pc' id' l' hpc' hi hlt hpre hsav hclr hgt
    exact {
      le46 := by dsimp only; omega, at47 := by dsimp only; omega, idle := by dsimp only; omega,
      loop1_i := fun _ => hi, loop1_lt := fun _ => hlt, loop1_eq_pre := hpre,
      loop1_eq_sav := hsav, loop1_eq_clr := hclr, loop1_gt := fun _ => hgt,
      mid := by dsimp only; omega, loop2_i := by dsimp only; omega, loop2_lt := by dsimp only; omega,
      loop2_eq_pre := by dsimp only; omega, loop2_eq_mid := by dsimp only; omega,
      loop2_eq_pub := by dsimp only; omega, loop2_gt := by dsimp only; omega, done := by dsimp only; omega }
  rcases (by omega : p = 69 ∨ p = 70 ∨ p = 71 ∨ p = 72 ∨ p = 73 ∨ p = 74 ∨ p = 75 ∨ p = 76 ∨
      p = 77 ∨ p = 78 ∨ p = 79 ∨ p = 80 ∨ p = 81 ∨ p = 82 ∨ p = 83 ∨ p = 84 ∨ p = 85 ∨ p = 86 ∨ p = 87)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 69
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr]; rw [hpc]
    cases hb : Cond.eval (s.cpu k) (.lt (.var "i") (.var "n")) <;> simp only [↓reduceIte, Bool.false_eq_true]
    · have hi2 : (s.cpu k).l "i" = 2 := by simp [Cond.eval, Expr.eval, hn2] at hb; omega
      exact inv_of_plain h rfl ⟨pteState_mid (by omega) (fun j hj => hpte.loop1_lt ⟨by omega, by omega⟩ j hj (by omega)),
        mkLoc (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1 hvas hl
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (fun _ => by simpa [wordOf, hi2] using hloc.flPre (Or.inl ⟨by omega, by omega⟩))⟩
    · have hlt : (s.cpu k).l "i" < 2 := by simpa [Cond.eval, Expr.eval, hn2] using hb
      exact inv_of_plain h rfl ⟨mkPteL1 (by omega) ⟨hiLe, fun _ => hlt⟩ (hpte.loop1_lt ⟨by omega, by omega⟩)
          (fun _ => hpte.loop1_eq_pre (Or.inl ⟨by omega, by omega⟩)) (by omega) (by omega) (hpte.loop1_gt ⟨by omega, by omega⟩),
        mkLoc (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1 hvas hl
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun _ => hloc.flPre (Or.inl ⟨by omega, by omega⟩)) (by omega) (by omega)⟩
  · -- 70
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Expr.eval]; rw [hpc]
    have hilt := hiLt ⟨by omega, by omega⟩
    exact inv_of_plain h rfl ⟨
      mkPteL1 (by omega) ⟨by simp [upd_apply, hiLe], fun _ => by simp [upd_apply, hilt]⟩
        (fun j hj hlt => by simpa [wordOf, upd_apply] using hpte.loop1_lt ⟨by omega, by omega⟩ j hj (by simpa [upd_apply] using hlt))
        (fun _ j hj heq => by simpa [wordOf, upd_apply] using hpte.loop1_eq_pre (Or.inl ⟨by omega, by omega⟩) j hj (by simpa [upd_apply] using heq))
        (by omega) (by omega)
        (fun j hj hgt => by simpa [wordOf, upd_apply] using hpte.loop1_gt ⟨by omega, by omega⟩ j hj (by simpa [upd_apply] using hgt)),
      mkLoc (by omega) (by omega) hcur (by simp [upd_apply, hS]) (by simp [upd_apply, hbase])
        (by simp [upd_apply, hdirLe]) (by simp [upd_apply, hn2]) (by simpa [upd_apply] using hw0) (by simpa [upd_apply] using hw1)
        (by simpa [upd_apply] using hvas) (by simp [upd_apply, hl])
        (fun _ => by simp [upd_apply, hvas.1, slotOf_add])
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun _ => by simpa [wordOf, upd_apply] using hloc.flPre (Or.inl ⟨by omega, by omega⟩)) (by omega) (by omega)⟩
  · -- 71: br (e != 0) 74 -> always 72
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr]; rw [hpc]
    have he := hloc.eVal ⟨by omega, by omega⟩
    have hcond : Cond.eval (s.cpu k) (.ne (.var "e") (.sym "NULL" 0)) = true := by
      simp [Cond.eval, Expr.eval, he]; have := slotOf_ge2 (s.cpu k).id ((s.cpu k).l "dir") ((s.cpu k).l "i"); omega
    rw [hcond]; simp only [↓reduceIte]
    have hilt := hiLt ⟨by omega, by omega⟩
    exact inv_of_plain h rfl ⟨
      mkPteL1 (by omega) ⟨hiLe, fun _ => hilt⟩ (hpte.loop1_lt ⟨by omega, by omega⟩)
        (fun _ => hpte.loop1_eq_pre (Or.inl ⟨by omega, by omega⟩)) (by omega) (by omega) (hpte.loop1_gt ⟨by omega, by omega⟩),
      mkLoc (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1 hvas hl
        (fun _ => he) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun _ => hloc.flPre (Or.inl ⟨by omega, by omega⟩)) (by omega) (by omega)⟩
  · -- 72: load "x" pte[e]
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Ref.at_name, Ref.eval_at, Ref.eval, Expr.eval]; rw [hpc]
    have hilt := hiLt ⟨by omega, by omega⟩
    have he := hloc.eVal ⟨by omega, by omega⟩
    have hpe := (hpte.loop1_eq_pre (Or.inl ⟨by omega, by omega⟩) ((s.cpu k).l "i") hilt rfl).1
    exact inv_of_plain h rfl ⟨
      mkPteL1 (by omega) ⟨by simp [upd_apply, hiLe], fun _ => by simp [upd_apply, hilt]⟩
        (fun j hj hlt => by simpa [wordOf, upd_apply] using hpte.loop1_lt ⟨by omega, by omega⟩ j hj (by simpa [upd_apply] using hlt))
        (fun _ j hj heq => by simpa [wordOf, upd_apply] using hpte.loop1_eq_pre (Or.inl ⟨by omega, by omega⟩) j hj (by simpa [upd_apply] using heq))
        (by omega) (by omega)
        (fun j hj hgt => by simpa [wordOf, upd_apply] using hpte.loop1_gt ⟨by omega, by omega⟩ j hj (by simpa [upd_apply] using hgt)),
      mkLoc (by omega) (by omega) hcur (by simp [upd_apply, hS]) (by simp [upd_apply, hbase])
        (by simp [upd_apply, hdirLe]) (by simp [upd_apply, hn2]) (by simpa [upd_apply] using hw0) (by simpa [upd_apply] using hw1)
        (by simpa [upd_apply] using hvas) (by simp [upd_apply, hl])
        (fun _ => by simp [upd_apply, he]) (fun _ => by simp [upd_apply, wordOf, he, hpe])
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun _ => by simpa [wordOf, upd_apply] using hloc.flPre (Or.inl ⟨by omega, by omega⟩)) (by omega) (by omega)⟩
  · -- 73
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]; dsimp only [execInstr]
    have hilt := hiLt ⟨by omega, by omega⟩
    exact inv_of_plain h rfl ⟨
      mkPteL1 (by omega) ⟨hiLe, fun _ => hilt⟩ (hpte.loop1_lt ⟨by omega, by omega⟩)
        (fun _ => hpte.loop1_eq_pre (Or.inl ⟨by omega, by omega⟩)) (by omega) (by omega) (hpte.loop1_gt ⟨by omega, by omega⟩),
      mkLoc (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1 hvas hl
        (fun _ => hloc.eVal ⟨by omega, by omega⟩) (fun _ => hloc.xL1 ⟨by omega, by omega⟩)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun _ => hloc.flPre (Or.inl ⟨by omega, by omega⟩)) (by omega) (by omega)⟩
  · exact absurd hpc hloc.ne74
  · -- 75: store move_saved[S*16 + i] := x
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Ref.at_name, Ref.eval_at, Ref.eval, Expr.eval]; rw [hpc]
    have hilt := hiLt ⟨by omega, by omega⟩; have hx := hloc.xL1 ⟨by omega, by omega⟩
    refine inv_of_saved h rfl (by rw [hS, hid]; omega) ⟨?_, ?_⟩
    · exact mkPteL1 (by omega) ⟨hiLe, fun _ => hilt⟩
        (fun j hj hlt => by
          have := hpte.loop1_lt ⟨by omega, by omega⟩ j hj hlt
          refine ⟨by simp [Store.set_def, this.1], ?_, by simp [Store.set_def, this.2.2]⟩
          simp only [Store.set_def, hS, show ((s.cpu k).id + 1) * 16 + j ≠ ((s.cpu k).id + 1) * 16 + (s.cpu k).l "i" by omega,
                     and_false, ↓reduceIte]; exact this.2.1)
        (by omega)
        (fun _ j hj heq => by
          have := hpte.loop1_eq_pre (Or.inl ⟨by omega, by omega⟩) j hj heq
          exact ⟨by simp [Store.set_def, this.1], by simp [Store.set_def, hS, heq, hx, wordOf], by simp [Store.set_def, this.2.2]⟩)
        (by omega)
        (fun j hj hgt => by
          have := hpte.loop1_gt ⟨by omega, by omega⟩ j hj hgt
          refine ⟨by simp [Store.set_def, this.1], ?_, by simp [Store.set_def, this.2.2]⟩
          simp only [Store.set_def, hS, show ((s.cpu k).id + 1) * 16 + j ≠ ((s.cpu k).id + 1) * 16 + (s.cpu k).l "i" by omega,
                     and_false, ↓reduceIte]; exact this.2.1)
    · exact mkLoc (by omega) (by omega) (by simp [Store.set_def, hcur]) hS hbase hdirLe hn2 hw0 hw1 hvas hl
        (fun _ => hloc.eVal ⟨by omega, by omega⟩) (fun _ => hx)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun _ => hloc.flPre (Or.inl ⟨by omega, by omega⟩)) (by omega) (by omega)
  · -- 76: br (x != 0) 86
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr]; rw [hpc]
    have hilt := hiLt ⟨by omega, by omega⟩; have hx := hloc.xL1 ⟨by omega, by omega⟩
    have hfl := hloc.flPre (Or.inl ⟨by omega, by omega⟩)
    cases hb : Cond.eval (s.cpu k) (.ne (.var "x") (.lit 0)) <;> simp only [↓reduceIte, Bool.false_eq_true]
    · have hx0 : wordOf (s.cpu k) ((s.cpu k).l "i") = 0 := by
        simp [Cond.eval, Expr.eval, hx] at hb; exact hb
      exact inv_of_plain h rfl ⟨
        mkPteL1 (by omega) ⟨hiLe, fun _ => hilt⟩ (hpte.loop1_lt ⟨by omega, by omega⟩) (by omega) (by omega)
          (fun _ j hj heq => by have := hpte.loop1_eq_sav (by omega) j hj heq; rw [heq, hx0] at this ⊢; exact this)
          (hpte.loop1_gt ⟨by omega, by omega⟩),
        mkLoc (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1 hvas hl
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun _ => by
            rw [hfl]; constructor
            · rintro ⟨j, hj, hp⟩; exact ⟨j, by omega, hp⟩
            · rintro ⟨j, hj, hp⟩; by_cases hje : j = (s.cpu k).l "i"
              · subst hje; simp [hx0, isPresent] at hp
              · exact ⟨j, by omega, hp⟩) (by omega)⟩
    · have hnz : wordOf (s.cpu k) ((s.cpu k).l "i") ≠ 0 := by simpa [Cond.eval, Expr.eval, hx] using hb
      exact inv_of_plain h rfl ⟨
        mkPteL1 (by omega) ⟨hiLe, fun _ => hilt⟩ (hpte.loop1_lt ⟨by omega, by omega⟩)
          (by omega) (fun _ => hpte.loop1_eq_sav (by omega)) (by omega) (hpte.loop1_gt ⟨by omega, by omega⟩),
        mkLoc (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1 hvas hl
          (fun _ => hloc.eVal ⟨by omega, by omega⟩) (fun _ => hx) (fun _ => hnz)
          (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => hfl) (by omega) (by omega)⟩
  · -- 77: store pte[e] := 0
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Ref.at_name, Ref.eval_at, Ref.eval, Expr.eval]; rw [hpc]
    have hilt := hiLt ⟨by omega, by omega⟩; have he := hloc.eVal ⟨by omega, by omega⟩
    have hx := hloc.xL1 ⟨by omega, by omega⟩; have hnz := hloc.nzL1 ⟨by omega, by omega⟩
    have hfl := hloc.flPre (Or.inl ⟨by omega, by omega⟩)
    refine inv_of_pte h rfl (by rw [he, hid]; exact slotOf_in_arena _ _ _ hilt) ⟨?_, ?_⟩
    · exact mkPteL1 (by omega) ⟨hiLe, fun _ => hilt⟩
        (fun j hj hlt => by
          have := hpte.loop1_lt ⟨by omega, by omega⟩ j hj hlt
          refine ⟨?_, by simp [Store.set_def, this.2.1], ?_⟩
          · simp [Store.set_def, he, show slotOf (s.cpu k).id ((s.cpu k).l "dir") j ≠
              slotOf (s.cpu k).id ((s.cpu k).l "dir") ((s.cpu k).l "i") from fun eq => by have := slotOf_inj _ _ _ _ eq; omega, this.1]
          · simp [Store.set_def, he, slotOf_ne_other _ _ j ((s.cpu k).l "i") (by omega) hj hilt |>.symm, this.2.2])
        (by omega) (by omega)
        (fun _ j hj heq => by
          have := hpte.loop1_eq_sav (by omega) j hj heq
          refine ⟨by simp [Store.set_def, he, heq], by simp [Store.set_def, this.2.1], ?_⟩
          simp [Store.set_def, he, slotOf_ne_other _ _ j ((s.cpu k).l "i") (by omega) hj hilt |>.symm, this.2.2])
        (fun j hj hgt => by
          have := hpte.loop1_gt ⟨by omega, by omega⟩ j hj hgt
          refine ⟨?_, by simp [Store.set_def, this.2.1], ?_⟩
          · simp [Store.set_def, he, show slotOf (s.cpu k).id ((s.cpu k).l "dir") j ≠
              slotOf (s.cpu k).id ((s.cpu k).l "dir") ((s.cpu k).l "i") from fun eq => by have := slotOf_inj _ _ _ _ eq; omega, this.1]
          · simp [Store.set_def, he, slotOf_ne_other _ _ j ((s.cpu k).l "i") (by omega) hj hilt |>.symm, this.2.2])
    · exact mkLoc (by omega) (by omega) (by simp [Store.set_def, hcur]) hS hbase hdirLe hn2 hw0 hw1 hvas hl
        (by omega) (fun _ => hx) (fun _ => hnz) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun _ => hfl) (by omega) (by omega)
  · -- 78: br (15 < x && x % 16 != 4) 81
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr]; rw [hpc]
    have hilt := hiLt ⟨by omega, by omega⟩; have hx := hloc.xL1 ⟨by omega, by omega⟩
    have hnz := hloc.nzL1 ⟨by omega, by omega⟩; have hfl := hloc.flPre (Or.inl ⟨by omega, by omega⟩)
    cases hb : Cond.eval (s.cpu k) (.and (.lt (.lit 15) (.var "x")) (.ne (.mod (.var "x") (.lit 16)) (.lit 4)))
      <;> simp only [↓reduceIte, Bool.false_eq_true]
    · have hnp : ¬ isPresent (wordOf (s.cpu k) ((s.cpu k).l "i")) := by
        simp [Cond.eval, Expr.eval, hx] at hb
        intro ⟨h16, hm4⟩; exact hm4 (hb (by omega))
      exact inv_of_plain h rfl ⟨
        mkPteL1 (by omega) ⟨hiLe, fun _ => hilt⟩ (hpte.loop1_lt ⟨by omega, by omega⟩)
          (by omega) (by omega) (fun _ => hpte.loop1_eq_clr ⟨by omega, by omega⟩) (hpte.loop1_gt ⟨by omega, by omega⟩),
        mkLoc (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1 hvas hl
          (by omega) (by omega) (fun _ => hnz) (by omega) (by omega) (fun _ => hnp) (by omega) (by omega)
          (fun _ => hfl) (by omega) (by omega)⟩
    · have hp : isPresent (wordOf (s.cpu k) ((s.cpu k).l "i")) := by
        simp [Cond.eval, Expr.eval, hx] at hb; exact ⟨by omega, hb.2⟩
      exact inv_of_plain h rfl ⟨
        mkPteL1 (by omega) ⟨hiLe, fun _ => hilt⟩ (hpte.loop1_lt ⟨by omega, by omega⟩)
          (by omega) (by omega) (fun _ => hpte.loop1_eq_clr ⟨by omega, by omega⟩) (hpte.loop1_gt ⟨by omega, by omega⟩),
        mkLoc (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1 hvas hl
          (by omega) (by omega) (fun _ => hnz) (fun _ => hp) (by omega) (by omega) (by omega) (by omega)
          (fun _ => hfl) (by omega) (by omega)⟩
  · -- 79
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Expr.eval]; rw [hpc]
    have hilt := hiLt ⟨by omega, by omega⟩
    exact inv_of_plain h rfl ⟨
      mkPteL1 (by omega) ⟨by simp [upd_apply, hiLe], fun _ => by simp [upd_apply, hilt]⟩
        (fun j hj hlt => by simpa [wordOf, upd_apply] using hpte.loop1_lt ⟨by omega, by omega⟩ j hj (by simpa [upd_apply] using hlt))
        (by omega) (by omega)
        (fun _ j hj heq => by simpa [wordOf, upd_apply] using hpte.loop1_eq_clr ⟨by omega, by omega⟩ j hj (by simpa [upd_apply] using heq))
        (fun j hj hgt => by simpa [wordOf, upd_apply] using hpte.loop1_gt ⟨by omega, by omega⟩ j hj (by simpa [upd_apply] using hgt)),
      mkLoc (by omega) (by omega) hcur (by simp [upd_apply, hS]) (by simp [upd_apply, hbase])
        (by simp [upd_apply, hdirLe]) (by simp [upd_apply, hn2]) (by simpa [upd_apply] using hw0) (by simpa [upd_apply] using hw1)
        (by simpa [upd_apply] using hvas) (by simp [upd_apply, hl])
        (by omega) (by omega) (fun _ => by simpa [wordOf, upd_apply] using hloc.nzL1 ⟨by omega, by omega⟩)
        (fun _ => by simpa [wordOf, upd_apply] using hloc.pres79 (by omega))
        (fun _ => by simp [upd_apply]) (by omega) (by omega) (by omega)
        (fun _ => by simpa [wordOf, upd_apply] using hloc.flPre (Or.inl ⟨by omega, by omega⟩)) (by omega) (by omega)⟩
  · -- 80
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]; dsimp only [execInstr]
    have hilt := hiLt ⟨by omega, by omega⟩; have hp79 := hloc.pres79 (by omega); have hp80 := hloc.p80 hpc
    exact inv_of_plain h rfl ⟨
      mkPteL1 (by omega) ⟨hiLe, fun _ => hilt⟩ (hpte.loop1_lt ⟨by omega, by omega⟩)
        (by omega) (by omega) (fun _ => hpte.loop1_eq_clr ⟨by omega, by omega⟩) (hpte.loop1_gt ⟨by omega, by omega⟩),
      mkLoc (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1 hvas hl
        (by omega) (by omega) (fun _ => hloc.nzL1 ⟨by omega, by omega⟩)
        (by omega) (by omega) (by omega) (fun _ => by simp [hp80, hp79]) (by omega)
        (fun _ => hloc.flPre (Or.inl ⟨by omega, by omega⟩)) (by omega) (by omega)⟩
  · -- 81
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Expr.eval]; rw [hpc]
    have hilt := hiLt ⟨by omega, by omega⟩; have hnp := hloc.npres81 hpc
    exact inv_of_plain h rfl ⟨
      mkPteL1 (by omega) ⟨by simp [upd_apply, hiLe], fun _ => by simp [upd_apply, hilt]⟩
        (fun j hj hlt => by simpa [wordOf, upd_apply] using hpte.loop1_lt ⟨by omega, by omega⟩ j hj (by simpa [upd_apply] using hlt))
        (by omega) (by omega)
        (fun _ j hj heq => by simpa [wordOf, upd_apply] using hpte.loop1_eq_clr ⟨by omega, by omega⟩ j hj (by simpa [upd_apply] using heq))
        (fun j hj hgt => by simpa [wordOf, upd_apply] using hpte.loop1_gt ⟨by omega, by omega⟩ j hj (by simpa [upd_apply] using hgt)),
      mkLoc (by omega) (by omega) hcur (by simp [upd_apply, hS]) (by simp [upd_apply, hbase])
        (by simp [upd_apply, hdirLe]) (by simp [upd_apply, hn2]) (by simpa [upd_apply] using hw0) (by simpa [upd_apply] using hw1)
        (by simpa [upd_apply] using hvas) (by simp [upd_apply, hl])
        (by omega) (by omega) (fun _ => by simpa [wordOf, upd_apply] using hloc.nzL1 ⟨by omega, by omega⟩)
        (by omega) (by omega) (by omega) (fun _ => by simp [upd_apply, wordOf, hnp]) (by omega)
        (fun _ => by simpa [wordOf, upd_apply] using hloc.flPre (Or.inl ⟨by omega, by omega⟩)) (by omega) (by omega)⟩
  · -- 82: br (p != 0) 85
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr]; rw [hpc]
    have hilt := hiLt ⟨by omega, by omega⟩; have hp82 := hloc.p82 hpc
    have hfl := hloc.flPre (Or.inl ⟨by omega, by omega⟩)
    cases hb : Cond.eval (s.cpu k) (.ne (.var "p") (.lit 0)) <;> simp only [↓reduceIte, Bool.false_eq_true]
    · have hp0 : (s.cpu k).l "p" = 0 := by simpa [Cond.eval, Expr.eval] using hb
      have hnp : ¬ isPresent (wordOf (s.cpu k) ((s.cpu k).l "i")) := fun h1 => by have := hp82.2 h1; omega
      exact inv_of_plain h rfl ⟨
        mkPteL1 (by omega) ⟨hiLe, fun _ => hilt⟩ (hpte.loop1_lt ⟨by omega, by omega⟩)
          (by omega) (by omega) (fun _ => hpte.loop1_eq_clr ⟨by omega, by omega⟩) (hpte.loop1_gt ⟨by omega, by omega⟩),
        mkLoc (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1 hvas hl
          (by omega) (by omega) (fun _ => hloc.nzL1 ⟨by omega, by omega⟩)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun _ => by
            rw [hfl]; constructor
            · rintro ⟨j, hj, hp⟩; exact ⟨j, by omega, hp⟩
            · rintro ⟨j, hj, hp⟩; by_cases hje : j = (s.cpu k).l "i"
              · subst hje; exact absurd hp hnp
              · exact ⟨j, by omega, hp⟩) (by omega)⟩
    · have hpnz : (s.cpu k).l "p" ≠ 0 := by simpa [Cond.eval, Expr.eval] using hb
      exact inv_of_plain h rfl ⟨
        mkPteL1 (by omega) ⟨hiLe, fun _ => hilt⟩ (hpte.loop1_lt ⟨by omega, by omega⟩)
          (by omega) (by omega) (fun _ => hpte.loop1_eq_clr ⟨by omega, by omega⟩) (hpte.loop1_gt ⟨by omega, by omega⟩),
        mkLoc (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1 hvas hl
          (by omega) (by omega) (fun _ => hloc.nzL1 ⟨by omega, by omega⟩)
          (by omega) (by omega) (by omega) (by omega) (fun _ => hp82.1 hpnz)
          (fun _ => hfl) (by omega) (by omega)⟩
  · -- 83
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Expr.eval]; rw [hpc]
    have hilt := hiLt ⟨by omega, by omega⟩; have hp83 := hloc.pres83 hpc
    exact inv_of_plain h rfl ⟨
      mkPteL1 (by omega) ⟨by simp [upd_apply, hiLe], fun _ => by simp [upd_apply, hilt]⟩
        (fun j hj hlt => by simpa [wordOf, upd_apply] using hpte.loop1_lt ⟨by omega, by omega⟩ j hj (by simpa [upd_apply] using hlt))
        (by omega) (by omega)
        (fun _ j hj heq => by simpa [wordOf, upd_apply] using hpte.loop1_eq_clr ⟨by omega, by omega⟩ j hj (by simpa [upd_apply] using heq))
        (fun j hj hgt => by simpa [wordOf, upd_apply] using hpte.loop1_gt ⟨by omega, by omega⟩ j hj (by simpa [upd_apply] using hgt)),
      mkLoc (by omega) (by omega) hcur (by simp [upd_apply, hS]) (by simp [upd_apply, hbase])
        (by simp [upd_apply, hdirLe]) (by simp [upd_apply, hn2]) (by simpa [upd_apply] using hw0) (by simpa [upd_apply] using hw1)
        (by simpa [upd_apply] using hvas) (by simp [upd_apply, hl])
        (by omega) (by omega) (fun _ => by simpa [wordOf, upd_apply] using hloc.nzL1 ⟨by omega, by omega⟩)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun _ => by
          simp only [upd_apply, wordOf, show ("flush" = "flush") by rfl, ↓reduceIte,
                     show ("i" ≠ "flush") by decide, show ("w0" ≠ "flush") by decide, show ("w1" ≠ "flush") by decide]
          exact ⟨fun _ => ⟨(s.cpu k).l "i", Nat.le_refl _, hp83⟩, fun _ => by omega⟩) (by omega)⟩
  · -- 84
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]; dsimp only [execInstr]
    have hilt := hiLt ⟨by omega, by omega⟩
    exact inv_of_plain h rfl ⟨
      mkPteL1 (by omega) ⟨hiLe, fun _ => hilt⟩ (hpte.loop1_lt ⟨by omega, by omega⟩)
        (by omega) (by omega) (fun _ => hpte.loop1_eq_clr ⟨by omega, by omega⟩) (hpte.loop1_gt ⟨by omega, by omega⟩),
      mkLoc (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1 hvas hl
        (by omega) (by omega) (fun _ => hloc.nzL1 ⟨by omega, by omega⟩)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun _ => hloc.flPost ⟨by omega, by omega⟩) (by omega)⟩
  · -- 85
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]; dsimp only [execInstr]
    have hilt := hiLt ⟨by omega, by omega⟩
    exact inv_of_plain h rfl ⟨
      mkPteL1 (by omega) ⟨hiLe, fun _ => hilt⟩ (hpte.loop1_lt ⟨by omega, by omega⟩)
        (by omega) (by omega) (fun _ => hpte.loop1_eq_clr ⟨by omega, by omega⟩) (hpte.loop1_gt ⟨by omega, by omega⟩),
      mkLoc (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1 hvas hl
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun _ => hloc.flPost ⟨by omega, by omega⟩) (by omega)⟩
  · -- 86: i := i + 1 -> pc 87
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Expr.eval]; rw [hpc]
    have hilt := hiLt ⟨by omega, by omega⟩; have hfl := hloc.flPost ⟨by omega, by omega⟩
    exact inv_of_plain h rfl ⟨
      mkPteL1 (by omega) ⟨by simp [upd_apply]; omega, by omega⟩
        (fun j hj hlt => by
          simp only [upd_apply, show ("i" = "i") by rfl, ↓reduceIte] at hlt
          simp only [wordOf, upd_apply, show ("dir" ≠ "i") by decide, show ("w0" ≠ "i") by decide, show ("w1" ≠ "i") by decide, ↓reduceIte]
          by_cases hje : j = (s.cpu k).l "i"
          · exact hpte.loop1_eq_clr ⟨by omega, by omega⟩ j hj hje
          · exact hpte.loop1_lt ⟨by omega, by omega⟩ j hj (by omega))
        (fun _ j hj heq => by
          simp only [upd_apply, show ("i" = "i") by rfl, ↓reduceIte] at heq
          simp only [wordOf, upd_apply, show ("dir" ≠ "i") by decide, show ("w0" ≠ "i") by decide, show ("w1" ≠ "i") by decide, ↓reduceIte]
          exact hpte.loop1_gt ⟨by omega, by omega⟩ j hj (by omega))
        (by omega) (by omega)
        (fun j hj hgt => by
          simp only [upd_apply, show ("i" = "i") by rfl, ↓reduceIte] at hgt
          simp only [wordOf, upd_apply, show ("dir" ≠ "i") by decide, show ("w0" ≠ "i") by decide, show ("w1" ≠ "i") by decide, ↓reduceIte]
          exact hpte.loop1_gt ⟨by omega, by omega⟩ j hj (by omega)),
      mkLoc (by omega) (by omega) hcur (by simp [upd_apply, hS]) (by simp [upd_apply, hbase])
        (by simp [upd_apply, hdirLe]) (by simp [upd_apply, hn2]) (by simpa [upd_apply] using hw0) (by simpa [upd_apply] using hw1)
        (by simpa [upd_apply] using hvas) (by simp [upd_apply, hl])
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun _ => by
          simp only [wordOf, upd_apply, show ("flush" ≠ "i") by decide, show ("i" = "i") by rfl,
                     show ("w0" ≠ "i") by decide, show ("w1" ≠ "i") by decide, ↓reduceIte]
          rw [hfl]; exact ⟨fun ⟨j, hj, hp⟩ => ⟨j, by omega, hp⟩, fun ⟨j, hj, hp⟩ => ⟨j, by omega, hp⟩⟩)
        (by omega) (by omega)⟩
  · -- 87: jmp 69
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]; dsimp only [execInstr]
    exact inv_of_plain h rfl ⟨
      mkPteL1 (by omega) ⟨hiLe, by omega⟩ (hpte.loop1_lt ⟨by omega, by omega⟩)
        (fun _ => hpte.loop1_eq_pre (Or.inr hpc)) (by omega) (by omega) (hpte.loop1_gt ⟨by omega, by omega⟩),
      mkLoc (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1 hvas hl
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun _ => hloc.flPre (Or.inr hpc)) (by omega) (by omega)⟩

private theorem locState_ge89 {g' : Store} {pc' id' : Nat} {l' : String → Nat}
    (hpc' : 89 ≤ pc' ∧ pc' ≤ 108) (hne : pc' ≠ 100 ∧ pc' ≠ 101)
    (h1 : g' "current" id' = id' + 1)
    (h2 : l' "S" = id' + 1) (h3 : l' "base" = 4 * id' + 2) (h4 : l' "dir" ≤ 1) (h5 : l' "n" = 2)
    (h6 : ValidSlot (2 * id' + 1) (l' "w0")) (h7 : ValidSlot (2 * id' + 2) (l' "w1"))
    (h8 : pc' ≤ 107 → l' "old_va" = slotOf id' (l' "dir") 0 ∧ l' "new_va" = slotOf id' (1 - l' "dir") 0)
    (h9 : pc' ≤ 106 → l' "l" = id' + 1)
    (h10 : (pc' = 89 ∨ pc' = 90) → ∃ j, j < 2 ∧ isPresent (wordOf ⟨pc', id', l'⟩ j))
    (h11 : 95 ≤ pc' ∧ pc' ≤ 102 → l' "x" = wordOf ⟨pc', id', l'⟩ (l' "i"))
    (h12 : 97 ≤ pc' ∧ pc' ≤ 102 → wordOf ⟨pc', id', l'⟩ (l' "i") ≠ 0)
    (h13 : 98 ≤ pc' ∧ pc' ≤ 102 → l' "d" = slotOf id' (1 - l' "dir") (l' "i"))
    (h14 : pc' = 99 → l' "y" = 0) :
    LocState g' ⟨pc', id', l'⟩ :=
  { pcMax := by dsimp only; omega, ne56 := by dsimp only; omega, ne57 := by dsimp only; omega,
    ne74 := by dsimp only; omega, ne100 := hne.1, ne101 := hne.2,
    cur := fun _ => h1, S := fun _ => h2, base := fun _ => h3, dirLe := fun _ => h4,
    dir0Init := by dsimp only; omega, n2 := fun _ => h5, w0ok := fun _ => h6, w1ok := fun _ => h7,
    dir0Br := by dsimp only; omega, old51 := by dsimp only; omega, new52 := by dsimp only; omega,
    dir1Br := by dsimp only; omega, old54 := by dsimp only; omega,
    vas := fun hp => h8 hp.2, lVal := fun hp => h9 hp.2,
    meVal := by dsimp only; omega, selfVal := by dsimp only; omega, fl68 := by dsimp only; omega,
    eVal := by dsimp only; omega, xL1 := by dsimp only; omega, nzL1 := by dsimp only; omega,
    pres79 := by dsimp only; omega, p80 := by dsimp only; omega, npres81 := by dsimp only; omega,
    p82 := by dsimp only; omega, pres83 := by dsimp only; omega, flPre := by dsimp only; omega,
    flPost := by dsimp only; omega, fl88 := by dsimp only; omega, fl89 := h10,
    xL2 := h11, nzL2 := h12, dVal := h13, y99 := h14 }

private theorem pteState_loop2 {g' : Store} {pc' id' : Nat} {l' : String → Nat}
    (hpc' : 93 ≤ pc' ∧ pc' ≤ 105)
    (hi : l' "i" ≤ 2 ∧ (94 ≤ pc' ∧ pc' ≤ 104 → l' "i" < 2))
    (hlt : ∀ j, j < 2 → j < l' "i" →
      g' "pte" (slotOf id' (l' "dir") j) = 0 ∧
      g' "move_saved" ((id' + 1) * 16 + j) = 0 ∧
      g' "pte" (slotOf id' (1 - l' "dir") j) = wordOf ⟨pc', id', l'⟩ j)
    (hpre : (93 ≤ pc' ∧ pc' ≤ 95) ∨ pc' = 105 → ∀ j, j < 2 → j = l' "i" →
      g' "pte" (slotOf id' (l' "dir") j) = 0 ∧
      g' "move_saved" ((id' + 1) * 16 + j) = wordOf ⟨pc', id', l'⟩ j ∧
      g' "pte" (slotOf id' (1 - l' "dir") j) = 0)
    (hmid : 96 ≤ pc' ∧ pc' ≤ 102 → ∀ j, j < 2 → j = l' "i" →
      g' "pte" (slotOf id' (l' "dir") j) = 0 ∧
      g' "move_saved" ((id' + 1) * 16 + j) = 0 ∧
      g' "pte" (slotOf id' (1 - l' "dir") j) = 0)
    (hpub : 103 ≤ pc' ∧ pc' ≤ 104 → ∀ j, j < 2 → j = l' "i" →
      g' "pte" (slotOf id' (l' "dir") j) = 0 ∧
      g' "move_saved" ((id' + 1) * 16 + j) = 0 ∧
      g' "pte" (slotOf id' (1 - l' "dir") j) = wordOf ⟨pc', id', l'⟩ j)
    (hgt : ∀ j, j < 2 → l' "i" < j →
      g' "pte" (slotOf id' (l' "dir") j) = 0 ∧
      g' "move_saved" ((id' + 1) * 16 + j) = wordOf ⟨pc', id', l'⟩ j ∧
      g' "pte" (slotOf id' (1 - l' "dir") j) = 0) :
    PteState g' ⟨pc', id', l'⟩ :=
  { le46 := by dsimp only; omega, at47 := by dsimp only; omega, idle := by dsimp only; omega,
    loop1_i := by dsimp only; omega, loop1_lt := by dsimp only; omega, loop1_eq_pre := by dsimp only; omega,
    loop1_eq_sav := by dsimp only; omega, loop1_eq_clr := by dsimp only; omega, loop1_gt := by dsimp only; omega,
    mid := by dsimp only; omega, loop2_i := fun _ => hi, loop2_lt := fun _ => hlt, loop2_eq_pre := hpre,
    loop2_eq_mid := hmid, loop2_eq_pub := hpub, loop2_gt := fun _ => hgt, done := by dsimp only; omega }

/-- Step preservation for fence, shootdown, loop 2, release, and outer-loop wrap (`88..108`). -/
private theorem inv_step_loop2 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 88 ≤ (s.cpu k).pc) : Inv (step progA s k v) := by
  have ⟨hpte, hloc⟩ := h.cpu k
  have hid := h.ids k
  have hmax := hloc.pcMax
  generalize hpc : (s.cpu k).pc = p at hlo hmax
  have hcur := hloc.cur (by omega); have hS := hloc.S (by omega); have hbase := hloc.base (by omega)
  have hdirLe := hloc.dirLe (by omega); have hn2 := hloc.n2 (by omega)
  have hw0 := hloc.w0ok (by omega); have hw1 := hloc.w1ok (by omega)
  rcases (by omega : p = 88 ∨ p = 89 ∨ p = 90 ∨ p = 91 ∨ p = 92 ∨ p = 93 ∨ p = 94 ∨ p = 95 ∨
      p = 96 ∨ p = 97 ∨ p = 98 ∨ p = 99 ∨ p = 100 ∨ p = 101 ∨ p = 102 ∨ p = 103 ∨ p = 104 ∨
      p = 105 ∨ p = 106 ∨ p = 107 ∨ p = 108)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 88: br (flush != 0) 92
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr]; rw [hpc]
    have hvas := hloc.vas ⟨by omega, by omega⟩; have hl := hloc.lVal ⟨by omega, by omega⟩
    have hfl88 := hloc.fl88 hpc
    cases hb : Cond.eval (s.cpu k) (.ne (.var "flush") (.lit 0)) <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact inv_of_plain h rfl ⟨pteState_mid (by omega) (hpte.mid ⟨by omega, by omega⟩),
        locState_ge89 (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1 (fun _ => hvas) (fun _ => hl)
          (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    · have hex : ∃ j, j < 2 ∧ isPresent (wordOf (s.cpu k) j) := hfl88.1 (by simpa [Cond.eval, Expr.eval] using hb)
      exact inv_of_plain h rfl ⟨pteState_mid (by omega) (hpte.mid ⟨by omega, by omega⟩),
        locState_ge89 (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1 (fun _ => hvas) (fun _ => hl)
          (fun _ => hex) (by omega) (by omega) (by omega) (by omega)⟩
  · -- 89: prim "tlb_unmap_fence"
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr]; rw [hpc]
    have hvas := hloc.vas ⟨by omega, by omega⟩; have hl := hloc.lVal ⟨by omega, by omega⟩
    exact inv_of_plain h rfl ⟨pteState_mid (by omega) (hpte.mid ⟨by omega, by omega⟩),
      locState_ge89 (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1 (fun _ => hvas) (fun _ => hl)
        (fun _ => hloc.fl89 (by omega)) (by omega) (by omega) (by omega) (by omega)⟩
  · -- 90: prim "space_move_flush"
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr]; rw [hpc]
    have hvas := hloc.vas ⟨by omega, by omega⟩; have hl := hloc.lVal ⟨by omega, by omega⟩
    exact inv_of_plain h rfl ⟨pteState_mid (by omega) (hpte.mid ⟨by omega, by omega⟩),
      locState_ge89 (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1 (fun _ => hvas) (fun _ => hl)
        (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · -- 91: jmp 92
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]; dsimp only [execInstr]
    have hvas := hloc.vas ⟨by omega, by omega⟩; have hl := hloc.lVal ⟨by omega, by omega⟩
    exact inv_of_plain h rfl ⟨pteState_mid (by omega) (hpte.mid ⟨by omega, by omega⟩),
      locState_ge89 (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1 (fun _ => hvas) (fun _ => hl)
        (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · -- 92: i := 0 -> enters loop 2 at pc 93
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Expr.eval]; rw [hpc]
    have hvas := hloc.vas ⟨by omega, by omega⟩; have hl := hloc.lVal ⟨by omega, by omega⟩
    have hmid := hpte.mid ⟨by omega, by omega⟩
    exact inv_of_plain h rfl ⟨
      pteState_loop2 (by omega) ⟨by simp [upd_apply], by omega⟩
        (fun j _ hlt => by simp [upd_apply] at hlt)
        (fun _ j hj _ => by simpa [wordOf, upd_apply] using hmid j hj)
        (by omega) (by omega) (fun j hj _ => by simpa [wordOf, upd_apply] using hmid j hj),
      locState_ge89 (by omega) (by omega) hcur (by simp [upd_apply, hS]) (by simp [upd_apply, hbase])
        (by simp [upd_apply, hdirLe]) (by simp [upd_apply, hn2]) (by simpa [upd_apply] using hw0) (by simpa [upd_apply] using hw1)
        (fun _ => by simpa [upd_apply] using hvas) (fun _ => by simp [upd_apply, hl])
        (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · -- 93: br (i < n) 106
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr]; rw [hpc]
    have hvas := hloc.vas ⟨by omega, by omega⟩; have hl := hloc.lVal ⟨by omega, by omega⟩
    have ⟨hiLe, _⟩ := hpte.loop2_i ⟨by omega, by omega⟩
    cases hb : Cond.eval (s.cpu k) (.lt (.var "i") (.var "n")) <;> simp only [↓reduceIte, Bool.false_eq_true]
    · have hi2 : (s.cpu k).l "i" = 2 := by simp [Cond.eval, Expr.eval, hn2] at hb; omega
      exact inv_of_plain h rfl ⟨pteState_done (by omega) (fun j hj => hpte.loop2_lt ⟨by omega, by omega⟩ j hj (by omega)),
        locState_ge89 (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1 (fun _ => hvas) (fun _ => hl)
          (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    · have hlt : (s.cpu k).l "i" < 2 := by simpa [Cond.eval, Expr.eval, hn2] using hb
      exact inv_of_plain h rfl ⟨
        pteState_loop2 (by omega) ⟨hiLe, fun _ => hlt⟩ (hpte.loop2_lt ⟨by omega, by omega⟩)
          (fun _ => hpte.loop2_eq_pre (Or.inl ⟨by omega, by omega⟩)) (by omega) (by omega) (hpte.loop2_gt ⟨by omega, by omega⟩),
        locState_ge89 (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1 (fun _ => hvas) (fun _ => hl)
          (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · -- 94: load "x" move_saved[S*16 + i]
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Ref.at_name, Ref.eval_at, Ref.eval, Expr.eval]; rw [hpc]
    have hvas := hloc.vas ⟨by omega, by omega⟩; have hl := hloc.lVal ⟨by omega, by omega⟩
    have ⟨hiLe, hiLt⟩ := hpte.loop2_i ⟨by omega, by omega⟩; have hilt := hiLt ⟨by omega, by omega⟩
    have hsav := (hpte.loop2_eq_pre (Or.inl ⟨by omega, by omega⟩) ((s.cpu k).l "i") hilt rfl).2.1
    exact inv_of_plain h rfl ⟨
      pteState_loop2 (by omega) ⟨by simp [upd_apply, hiLe], fun _ => by simp [upd_apply, hilt]⟩
        (fun j hj hlt => by simpa [wordOf, upd_apply] using hpte.loop2_lt ⟨by omega, by omega⟩ j hj (by simpa [upd_apply] using hlt))
        (fun _ j hj heq => by simpa [wordOf, upd_apply] using hpte.loop2_eq_pre (Or.inl ⟨by omega, by omega⟩) j hj (by simpa [upd_apply] using heq))
        (by omega) (by omega)
        (fun j hj hgt => by simpa [wordOf, upd_apply] using hpte.loop2_gt ⟨by omega, by omega⟩ j hj (by simpa [upd_apply] using hgt)),
      locState_ge89 (by omega) (by omega) hcur (by simp [upd_apply, hS]) (by simp [upd_apply, hbase])
        (by simp [upd_apply, hdirLe]) (by simp [upd_apply, hn2]) (by simpa [upd_apply] using hw0) (by simpa [upd_apply] using hw1)
        (fun _ => by simpa [upd_apply] using hvas) (fun _ => by simp [upd_apply, hl])
        (by omega) (fun _ => by simp [upd_apply, wordOf, hS, hsav]) (by omega) (by omega) (by omega)⟩
  · -- 95: store move_saved[S*16 + i] := 0
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Ref.at_name, Ref.eval_at, Ref.eval, Expr.eval]; rw [hpc]
    have hvas := hloc.vas ⟨by omega, by omega⟩; have hl := hloc.lVal ⟨by omega, by omega⟩
    have ⟨hiLe, hiLt⟩ := hpte.loop2_i ⟨by omega, by omega⟩; have hilt := hiLt ⟨by omega, by omega⟩
    refine inv_of_saved h rfl (by rw [hS, hid]; omega) ⟨?_, ?_⟩
    · exact pteState_loop2 (by omega) ⟨hiLe, fun _ => hilt⟩
        (fun j hj hlt => by
          have := hpte.loop2_lt ⟨by omega, by omega⟩ j hj hlt
          refine ⟨by simp [Store.set_def, this.1], ?_, by simp [Store.set_def, this.2.2]⟩
          simp [Store.set_def, hS, show ((s.cpu k).id + 1) * 16 + j ≠ ((s.cpu k).id + 1) * 16 + (s.cpu k).l "i" by omega, this.2.1])
        (by omega)
        (fun _ j hj heq => by
          have := hpte.loop2_eq_pre (Or.inl ⟨by omega, by omega⟩) j hj heq
          exact ⟨by simp [Store.set_def, this.1], by simp [Store.set_def, hS, heq], by simp [Store.set_def, this.2.2]⟩)
        (by omega)
        (fun j hj hgt => by
          have := hpte.loop2_gt ⟨by omega, by omega⟩ j hj hgt
          refine ⟨by simp [Store.set_def, this.1], ?_, by simp [Store.set_def, this.2.2]⟩
          simp only [Store.set_def, hS, show ((s.cpu k).id + 1) * 16 + j ≠ ((s.cpu k).id + 1) * 16 + (s.cpu k).l "i" by omega,
                     and_false, ↓reduceIte]; exact this.2.1)
    · exact locState_ge89 (by omega) (by omega) (by simp [Store.set_def, hcur]) hS hbase hdirLe hn2 hw0 hw1
        (fun _ => hvas) (fun _ => hl) (by omega) (fun _ => hloc.xL2 ⟨by omega, by omega⟩) (by omega) (by omega) (by omega)
  · -- 96: br (x != 0) 104
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr]; rw [hpc]
    have hvas := hloc.vas ⟨by omega, by omega⟩; have hl := hloc.lVal ⟨by omega, by omega⟩
    have ⟨hiLe, hiLt⟩ := hpte.loop2_i ⟨by omega, by omega⟩; have hilt := hiLt ⟨by omega, by omega⟩
    have hx := hloc.xL2 ⟨by omega, by omega⟩
    cases hb : Cond.eval (s.cpu k) (.ne (.var "x") (.lit 0)) <;> simp only [↓reduceIte, Bool.false_eq_true]
    · have hx0 : wordOf (s.cpu k) ((s.cpu k).l "i") = 0 := by simp [Cond.eval, Expr.eval, hx] at hb; exact hb
      exact inv_of_plain h rfl ⟨
        pteState_loop2 (by omega) ⟨hiLe, fun _ => hilt⟩ (hpte.loop2_lt ⟨by omega, by omega⟩) (by omega) (by omega)
          (fun _ j hj heq => by have := hpte.loop2_eq_mid ⟨by omega, by omega⟩ j hj heq; rw [heq] at this ⊢; rw [hx0]; exact this)
          (hpte.loop2_gt ⟨by omega, by omega⟩),
        locState_ge89 (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1 (fun _ => hvas) (fun _ => hl)
          (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    · have hnz : wordOf (s.cpu k) ((s.cpu k).l "i") ≠ 0 := by simpa [Cond.eval, Expr.eval, hx] using hb
      exact inv_of_plain h rfl ⟨
        pteState_loop2 (by omega) ⟨hiLe, fun _ => hilt⟩ (hpte.loop2_lt ⟨by omega, by omega⟩)
          (by omega) (fun _ => hpte.loop2_eq_mid ⟨by omega, by omega⟩) (by omega) (hpte.loop2_gt ⟨by omega, by omega⟩),
        locState_ge89 (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1 (fun _ => hvas) (fun _ => hl)
          (by omega) (fun _ => hx) (fun _ => hnz) (by omega) (by omega)⟩
  · -- 97: d := new_va + i
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Expr.eval]; rw [hpc]
    have hvas := hloc.vas ⟨by omega, by omega⟩; have hl := hloc.lVal ⟨by omega, by omega⟩
    have ⟨hiLe, hiLt⟩ := hpte.loop2_i ⟨by omega, by omega⟩; have hilt := hiLt ⟨by omega, by omega⟩
    exact inv_of_plain h rfl ⟨
      pteState_loop2 (by omega) ⟨by simp [upd_apply, hiLe], fun _ => by simp [upd_apply, hilt]⟩
        (fun j hj hlt => by simpa [wordOf, upd_apply] using hpte.loop2_lt ⟨by omega, by omega⟩ j hj (by simpa [upd_apply] using hlt))
        (by omega)
        (fun _ j hj heq => by simpa [wordOf, upd_apply] using hpte.loop2_eq_mid ⟨by omega, by omega⟩ j hj (by simpa [upd_apply] using heq))
        (by omega)
        (fun j hj hgt => by simpa [wordOf, upd_apply] using hpte.loop2_gt ⟨by omega, by omega⟩ j hj (by simpa [upd_apply] using hgt)),
      locState_ge89 (by omega) (by omega) hcur (by simp [upd_apply, hS]) (by simp [upd_apply, hbase])
        (by simp [upd_apply, hdirLe]) (by simp [upd_apply, hn2]) (by simpa [upd_apply] using hw0) (by simpa [upd_apply] using hw1)
        (fun _ => by simpa [upd_apply] using hvas) (fun _ => by simp [upd_apply, hl])
        (by omega) (fun _ => by simpa [wordOf, upd_apply] using hloc.xL2 ⟨by omega, by omega⟩)
        (fun _ => by simpa [wordOf, upd_apply] using hloc.nzL2 ⟨by omega, by omega⟩)
        (fun _ => by simp [upd_apply, hvas.2, slotOf_add]) (by omega)⟩
  · -- 98: load "y" pte[d] -> y = 0!
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Ref.at_name, Ref.eval_at, Ref.eval, Expr.eval]; rw [hpc]
    have hvas := hloc.vas ⟨by omega, by omega⟩; have hl := hloc.lVal ⟨by omega, by omega⟩
    have ⟨hiLe, hiLt⟩ := hpte.loop2_i ⟨by omega, by omega⟩; have hilt := hiLt ⟨by omega, by omega⟩
    have hd := hloc.dVal ⟨by omega, by omega⟩
    have hpd := (hpte.loop2_eq_mid ⟨by omega, by omega⟩ ((s.cpu k).l "i") hilt rfl).2.2
    exact inv_of_plain h rfl ⟨
      pteState_loop2 (by omega) ⟨by simp [upd_apply, hiLe], fun _ => by simp [upd_apply, hilt]⟩
        (fun j hj hlt => by simpa [wordOf, upd_apply] using hpte.loop2_lt ⟨by omega, by omega⟩ j hj (by simpa [upd_apply] using hlt))
        (by omega)
        (fun _ j hj heq => by simpa [wordOf, upd_apply] using hpte.loop2_eq_mid ⟨by omega, by omega⟩ j hj (by simpa [upd_apply] using heq))
        (by omega)
        (fun j hj hgt => by simpa [wordOf, upd_apply] using hpte.loop2_gt ⟨by omega, by omega⟩ j hj (by simpa [upd_apply] using hgt)),
      locState_ge89 (by omega) (by omega) hcur (by simp [upd_apply, hS]) (by simp [upd_apply, hbase])
        (by simp [upd_apply, hdirLe]) (by simp [upd_apply, hn2]) (by simpa [upd_apply] using hw0) (by simpa [upd_apply] using hw1)
        (fun _ => by simpa [upd_apply] using hvas) (fun _ => by simp [upd_apply, hl])
        (by omega) (fun _ => by simpa [wordOf, upd_apply] using hloc.xL2 ⟨by omega, by omega⟩)
        (fun _ => by simpa [wordOf, upd_apply] using hloc.nzL2 ⟨by omega, by omega⟩)
        (fun _ => by simp [upd_apply, hd]) (fun _ => by simp [upd_apply, hd, hpd])⟩
  · -- 99: br (y != 0) 102 -> y = 0, always jumps to 102 (100 is dead!)
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr]; rw [hpc]
    have hvas := hloc.vas ⟨by omega, by omega⟩; have hl := hloc.lVal ⟨by omega, by omega⟩
    have ⟨hiLe, hiLt⟩ := hpte.loop2_i ⟨by omega, by omega⟩; have hilt := hiLt ⟨by omega, by omega⟩
    have hy := hloc.y99 hpc
    have hcond : Cond.eval (s.cpu k) (.ne (.var "y") (.lit 0)) = false := by simp [Cond.eval, Expr.eval, hy]
    rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact inv_of_plain h rfl ⟨
      pteState_loop2 (by omega) ⟨hiLe, fun _ => hilt⟩ (hpte.loop2_lt ⟨by omega, by omega⟩)
        (by omega) (fun _ => hpte.loop2_eq_mid ⟨by omega, by omega⟩) (by omega) (hpte.loop2_gt ⟨by omega, by omega⟩),
      locState_ge89 (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1 (fun _ => hvas) (fun _ => hl)
        (by omega) (fun _ => hloc.xL2 ⟨by omega, by omega⟩) (fun _ => hloc.nzL2 ⟨by omega, by omega⟩)
        (fun _ => hloc.dVal ⟨by omega, by omega⟩) (by omega)⟩
  · exact absurd hpc hloc.ne100
  · exact absurd hpc hloc.ne101
  · -- 102: store pte[d] := x
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Ref.at_name, Ref.eval_at, Ref.eval, Expr.eval]; rw [hpc]
    have hvas := hloc.vas ⟨by omega, by omega⟩; have hl := hloc.lVal ⟨by omega, by omega⟩
    have ⟨hiLe, hiLt⟩ := hpte.loop2_i ⟨by omega, by omega⟩; have hilt := hiLt ⟨by omega, by omega⟩
    have hd := hloc.dVal ⟨by omega, by omega⟩; have hx := hloc.xL2 ⟨by omega, by omega⟩
    refine inv_of_pte h rfl (by rw [hd, hid]; exact slotOf_in_arena _ _ _ hilt) ⟨?_, ?_⟩
    · exact pteState_loop2 (by omega) ⟨hiLe, fun _ => hilt⟩
        (fun j hj hlt => by
          have := hpte.loop2_lt ⟨by omega, by omega⟩ j hj hlt
          refine ⟨?_, by simp [Store.set_def, this.2.1], ?_⟩
          · simp [Store.set_def, hd, slotOf_ne_other _ _ j ((s.cpu k).l "i") (by omega) hj hilt, this.1]
          · simp [Store.set_def, hd, show slotOf (s.cpu k).id (1 - (s.cpu k).l "dir") j ≠
              slotOf (s.cpu k).id (1 - (s.cpu k).l "dir") ((s.cpu k).l "i") from fun eq => by have := slotOf_inj _ _ _ _ eq; omega, this.2.2])
        (by omega) (by omega)
        (fun _ j hj heq => by
          have := hpte.loop2_eq_mid ⟨by omega, by omega⟩ j hj heq
          refine ⟨?_, by simp [Store.set_def, this.2.1], by simp [Store.set_def, hd, heq, hx]⟩
          simp [Store.set_def, hd, slotOf_ne_other _ _ j ((s.cpu k).l "i") (by omega) hj hilt, this.1])
        (fun j hj hgt => by
          have := hpte.loop2_gt ⟨by omega, by omega⟩ j hj hgt
          refine ⟨?_, by simp [Store.set_def, this.2.1], ?_⟩
          · simp [Store.set_def, hd, slotOf_ne_other _ _ j ((s.cpu k).l "i") (by omega) hj hilt, this.1]
          · simp [Store.set_def, hd, show slotOf (s.cpu k).id (1 - (s.cpu k).l "dir") j ≠
              slotOf (s.cpu k).id (1 - (s.cpu k).l "dir") ((s.cpu k).l "i") from fun eq => by have := slotOf_inj _ _ _ _ eq; omega, this.2.2])
    · exact locState_ge89 (by omega) (by omega) (by simp [Store.set_def, hcur]) hS hbase hdirLe hn2 hw0 hw1
        (fun _ => hvas) (fun _ => hl) (by omega) (by omega) (by omega) (by omega) (by omega)
  · -- 103: jmp 104
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]; dsimp only [execInstr]
    have hvas := hloc.vas ⟨by omega, by omega⟩; have hl := hloc.lVal ⟨by omega, by omega⟩
    have ⟨hiLe, hiLt⟩ := hpte.loop2_i ⟨by omega, by omega⟩; have hilt := hiLt ⟨by omega, by omega⟩
    exact inv_of_plain h rfl ⟨
      pteState_loop2 (by omega) ⟨hiLe, fun _ => hilt⟩ (hpte.loop2_lt ⟨by omega, by omega⟩)
        (by omega) (by omega) (fun _ => hpte.loop2_eq_pub ⟨by omega, by omega⟩) (hpte.loop2_gt ⟨by omega, by omega⟩),
      locState_ge89 (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1 (fun _ => hvas) (fun _ => hl)
        (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · -- 104: i := i + 1 -> pc 105
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Expr.eval]; rw [hpc]
    have hvas := hloc.vas ⟨by omega, by omega⟩; have hl := hloc.lVal ⟨by omega, by omega⟩
    have ⟨hiLe, hiLt⟩ := hpte.loop2_i ⟨by omega, by omega⟩; have hilt := hiLt ⟨by omega, by omega⟩
    exact inv_of_plain h rfl ⟨
      pteState_loop2 (by omega) ⟨by simp [upd_apply]; omega, by omega⟩
        (fun j hj hlt => by
          simp only [upd_apply, show ("i" = "i") by rfl, ↓reduceIte] at hlt
          simp only [wordOf, upd_apply, show ("dir" ≠ "i") by decide, show ("w0" ≠ "i") by decide, show ("w1" ≠ "i") by decide, ↓reduceIte]
          by_cases hje : j = (s.cpu k).l "i"
          · exact hpte.loop2_eq_pub ⟨by omega, by omega⟩ j hj hje
          · exact hpte.loop2_lt ⟨by omega, by omega⟩ j hj (by omega))
        (fun _ j hj heq => by
          simp only [upd_apply, show ("i" = "i") by rfl, ↓reduceIte] at heq
          simp only [wordOf, upd_apply, show ("dir" ≠ "i") by decide, show ("w0" ≠ "i") by decide, show ("w1" ≠ "i") by decide, ↓reduceIte]
          exact hpte.loop2_gt ⟨by omega, by omega⟩ j hj (by omega))
        (by omega) (by omega)
        (fun j hj hgt => by
          simp only [upd_apply, show ("i" = "i") by rfl, ↓reduceIte] at hgt
          simp only [wordOf, upd_apply, show ("dir" ≠ "i") by decide, show ("w0" ≠ "i") by decide, show ("w1" ≠ "i") by decide, ↓reduceIte]
          exact hpte.loop2_gt ⟨by omega, by omega⟩ j hj (by omega)),
      locState_ge89 (by omega) (by omega) hcur (by simp [upd_apply, hS]) (by simp [upd_apply, hbase])
        (by simp [upd_apply, hdirLe]) (by simp [upd_apply, hn2]) (by simpa [upd_apply] using hw0) (by simpa [upd_apply] using hw1)
        (fun _ => by simpa [upd_apply] using hvas) (fun _ => by simp [upd_apply, hl])
        (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · -- 105: jmp 93
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]; dsimp only [execInstr]
    have hvas := hloc.vas ⟨by omega, by omega⟩; have hl := hloc.lVal ⟨by omega, by omega⟩
    have ⟨hiLe, _⟩ := hpte.loop2_i ⟨by omega, by omega⟩
    exact inv_of_plain h rfl ⟨
      pteState_loop2 (by omega) ⟨hiLe, by omega⟩ (hpte.loop2_lt ⟨by omega, by omega⟩)
        (fun _ => hpte.loop2_eq_pre (Or.inr hpc)) (by omega) (by omega) (hpte.loop2_gt ⟨by omega, by omega⟩),
      locState_ge89 (by omega) (by omega) hcur hS hbase hdirLe hn2 hw0 hw1 (fun _ => hvas) (fun _ => hl)
        (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · -- 106: xchg "_" owner[l] 0 (adaptive_release)
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Ref.at_name, Ref.eval_at, Ref.eval, Expr.eval]; rw [hpc]
    have hvas := hloc.vas ⟨by omega, by omega⟩
    refine inv_of_nonpte h rfl (by decide) (by decide) (fun h => by simp at h) ⟨?_, ?_⟩
    · exact pteState_done (by omega) (fun j hj => by simpa [Store.set_def, wordOf, upd_apply] using hpte.done ⟨by omega, by omega⟩ j hj)
    · exact locState_ge89 (by omega) (by omega) (by simp [Store.set_def, hcur])
        (by simp [upd_apply, hS]) (by simp [upd_apply, hbase]) (by simp [upd_apply, hdirLe])
        (by simp [upd_apply, hn2]) (by simpa [upd_apply] using hw0) (by simpa [upd_apply] using hw1)
        (fun _ => by simpa [upd_apply] using hvas) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · -- 107: dir := 1 - dir -> pc 108 (now idle!)
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Expr.eval]; rw [hpc]
    have hdone := hpte.done ⟨by omega, by omega⟩
    refine inv_of_plain h rfl ⟨?_, ?_⟩
    · refine pteState_idle (by omega) (fun j hj => ?_)
      have hd := hdone j hj
      have hflip : 1 - (1 - (s.cpu k).l "dir") = (s.cpu k).l "dir" := by omega
      simp only [wordOf, upd_apply, show ("dir" = "dir") by rfl, show ("w0" ≠ "dir") by decide,
                 show ("w1" ≠ "dir") by decide, ↓reduceIte, hflip]
      exact ⟨hd.2.2, hd.2.1, hd.1⟩
    · exact locState_ge89 (by omega) (by omega) hcur (by simp [upd_apply, hS]) (by simp [upd_apply, hbase])
        (by simp [upd_apply]) (by simp [upd_apply, hn2])
        (by simpa [upd_apply] using hw0) (by simpa [upd_apply] using hw1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · -- 108: jmp 48
    rw [step_at hpc (by rw [progA_eq]; rfl) (by simp) (by simp)]; dsimp only [execInstr]
    exact inv_of_plain h rfl ⟨pteState_idle (by omega) (hpte.idle (Or.inr hpc)),
      { pcMax := by dsimp only; omega, ne56 := by dsimp only; omega, ne57 := by dsimp only; omega,
        ne74 := by dsimp only; omega, ne100 := by dsimp only; omega, ne101 := by dsimp only; omega,
        cur := fun _ => hcur, S := fun _ => hS, base := fun _ => hbase, dirLe := fun _ => hdirLe,
        dir0Init := by dsimp only; omega,
        n2 := fun _ => hn2, w0ok := fun _ => hw0, w1ok := fun _ => hw1,
        dir0Br := by dsimp only; omega, old51 := by dsimp only; omega, new52 := by dsimp only; omega,
        dir1Br := by dsimp only; omega, old54 := by dsimp only; omega, vas := by dsimp only; omega,
        lVal := by dsimp only; omega, meVal := by dsimp only; omega, selfVal := by dsimp only; omega,
        fl68 := by dsimp only; omega, eVal := by dsimp only; omega, xL1 := by dsimp only; omega,
        nzL1 := by dsimp only; omega, pres79 := by dsimp only; omega, p80 := by dsimp only; omega,
        npres81 := by dsimp only; omega, p82 := by dsimp only; omega, pres83 := by dsimp only; omega,
        flPre := by dsimp only; omega, flPost := by dsimp only; omega, fl88 := by dsimp only; omega,
        fl89 := by dsimp only; omega, xL2 := by dsimp only; omega, nzL2 := by dsimp only; omega,
        dVal := by dsimp only; omega, y99 := by dsimp only; omega }⟩

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step progA s k v) := by
  by_cases h1 : (s.cpu k).pc < 26
  · exact inv_step_setup_a s k v h h1
  by_cases h2 : (s.cpu k).pc < 48
  · exact inv_step_setup_b s k v h (by omega) h2
  by_cases h3 : (s.cpu k).pc < 69
  · exact inv_step_enter s k v h (by omega) h3
  by_cases h4 : (s.cpu k).pc < 88
  · exact inv_step_loop1 s k v h (by omega) h4
  exact inv_step_loop2 s k v h (by omega)

theorem inv_reach {s : Sys n} (h : Model.Reach progA (init n) s) : Inv s :=
  Model.Reach.inv inv_init (fun s k v hs => inv_step s k v hs) h

/-! ## Safety headlines from `Inv` -/

/-- Neither `space_bad_move_run` (pc 56) nor `space_bad_move_dst` (pc 100) is ever reached. -/
theorem bad_paths_dead {s : Sys n} (h : Model.Reach progA (init n) s) (c : Fin n) :
    (s.cpu c).pc ≠ 56 ∧ (s.cpu c).pc ≠ 100 :=
  ⟨(inv_reach h).cpu c |>.loc.ne56, (inv_reach h).cpu c |>.loc.ne100⟩

/-- Exact PTE word conservation at return of `space_move_run` (pc 106):
`[new_va, new_va + 2)` holds the exact initial valid words `(w0, w1)` (conserving
frame ownership, W^X, COW, and untouched-lazy tags), `[old_va, old_va + 2)` is
empty, and `move_saved` is zeroed. -/
theorem word_conserved {s : Sys n} (h : Inv s) (c : Fin n) (hp : (s.cpu c).pc = 106) :
    ∀ j, j < 2 →
      s.g "pte" ((s.cpu c).l "old_va" + j) = 0 ∧
      s.g "move_saved" (((s.cpu c).id + 1) * 16 + j) = 0 ∧
      s.g "pte" ((s.cpu c).l "new_va" + j) = wordOf (s.cpu c) j ∧
      ValidWord (wordOf (s.cpu c) j) := by
  intro j hj
  have hc := h.cpu c
  have hvas := hc.loc.vas ⟨by omega, by omega⟩
  have hd := hc.pte.done ⟨by omega, by omega⟩ j hj
  rw [hvas.1, hvas.2, slotOf_add, slotOf_add]
  refine ⟨hd.1, hd.2.1, hd.2.2, ?_⟩
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · exact (hc.loc.w0ok (by omega)).validWord
  · exact (hc.loc.w1ok (by omega)).validWord


/-! ## Decidable `progA` structural checks (outside `open Classical`) -/

private def instrNoSwitch : Instr → Bool
  | .switch _ _ | .ctxinit _ _ => false
  | _ => true

private def instrNoPteWrite : Instr → Bool
  | .store r _ | .xchg _ r _ | .cas _ r _ _ | .fetchAdd _ r _ => r.name != "pte"
  | .switch _ _ | .ctxinit _ _ => false
  | _ => true

private def instrKeepL1Locals : Instr → Bool
  | .assign y _ | .load y _ | .fetchAdd y _ _ | .cas y _ _ _ | .xchg y _ _ | .choose y _ =>
      y != "dir" && y != "i" && y != "w0" && y != "w1"
  | .switch _ _ | .ctxinit _ _ => false
  | _ => true

private def instrNextIn (lo hi p : Nat) : Instr → Bool
  | .jmp t => decide (lo ≤ t ∧ t ≤ hi)
  | .br _ t => decide (lo ≤ p + 1 ∧ p + 1 ≤ hi ∧ lo ≤ t ∧ t ≤ hi)
  | .switch _ _ | .ctxinit _ _ => false
  | _ => decide (lo ≤ p + 1 ∧ p + 1 ≤ hi)

private def instrNextOut (p : Nat) : Instr → Bool
  | .jmp t => decide (t < 69 ∨ 91 ≤ t)
  | .br _ t => decide ((p + 1 < 69 ∨ 91 ≤ p + 1) ∧ (t < 69 ∨ 91 ≤ t))
  | .switch _ _ | .ctxinit _ _ => false
  | _ => decide (p + 1 < 69 ∨ 91 ≤ p + 1)

private theorem progA_no_switch :
    ∀ p < 109, match progA[p]? with | some ins => instrNoSwitch ins = true | none => True := by
  have hall : (List.range 109).all (fun p => match progA[p]? with | some ins => instrNoSwitch ins | none => true) = true := by
    decide +kernel
  intro p hp
  have hmem := List.all_eq_true.mp hall p (List.mem_range.mpr hp)
  cases h : progA[p]? with
  | none => trivial
  | some ins => simpa [h] using hmem

private theorem progA_no_pte_other :
    ∀ p < 109, p ≠ 46 → p ≠ 47 → p ≠ 77 → p ≠ 102 →
      match progA[p]? with | some ins => instrNoPteWrite ins = true | none => True := by
  have hall : (List.range 109).all (fun p =>
      if p == 46 || p == 47 || p == 77 || p == 102 then true
      else match progA[p]? with | some ins => instrNoPteWrite ins | none => true) = true := by
    decide +kernel
  intro p hp h46 h47 h77 h102
  have hmem := List.all_eq_true.mp hall p (List.mem_range.mpr hp)
  have hcond : (p == 46 || p == 47 || p == 77 || p == 102) = false := by simp [h46, h47, h77, h102]
  rw [hcond] at hmem
  cases h : progA[p]? with
  | none => trivial
  | some ins => simpa [h] using hmem

private theorem progA_next_lt69 :
    ∀ p < 68, p ≠ 48 →
      match progA[p]? with | some ins => instrNextIn 0 68 p ins = true | none => True := by
  have hall : (List.range 68).all (fun p =>
      if p == 48 then true
      else match progA[p]? with | some ins => instrNextIn 0 68 p ins | none => true) = true := by
    decide +kernel
  intro p hp h48
  have hmem := List.all_eq_true.mp hall p (List.mem_range.mpr hp)
  have hcond : (p == 48) = false := by simp [h48]
  rw [hcond] at hmem
  cases h : progA[p]? with
  | none => trivial
  | some ins => simpa [h] using hmem

private theorem progA_next_ge91 :
    ∀ p < 109, 91 ≤ p →
      match progA[p]? with | some ins => instrNextOut p ins = true | none => True := by
  have hall : (List.range 109).all (fun p =>
      if p < 91 then true
      else match progA[p]? with | some ins => instrNextOut p ins | none => true) = true := by
    decide +kernel
  intro p hp h91
  have hmem := List.all_eq_true.mp hall p (List.mem_range.mpr hp)
  have hcond : ¬ (p < 91) := by omega
  simp only [hcond, ↓reduceIte] at hmem
  cases h : progA[p]? with
  | none => trivial
  | some ins => simpa [h] using hmem

private theorem progA_l1_keep :
    ∀ p < 88, 69 ≤ p → p ≠ 76 → p ≠ 77 → p ≠ 86 →
      match progA[p]? with | some ins => instrKeepL1Locals ins = true | none => True := by
  have hall : (List.range 88).all (fun p =>
      if p < 69 || p == 76 || p == 77 || p == 86 then true
      else match progA[p]? with | some ins => instrKeepL1Locals ins | none => true) = true := by
    decide +kernel
  intro p hp h69 h76 h77 h86
  have hmem := List.all_eq_true.mp hall p (List.mem_range.mpr hp)
  have hcond : (decide (p < 69) || (p == 76) || (p == 77) || (p == 86)) = false := by
    simp [show ¬ (p < 69) by omega, h76, h77, h86]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hmem
  cases h : progA[p]? with
  | none => trivial
  | some ins => simpa [h] using hmem

private theorem progA_l1_stay_pre :
    ∀ p < 76, 70 ≤ p →
      match progA[p]? with | some ins => instrNextIn 69 77 p ins = true | none => True := by
  have hall : (List.range 76).all (fun p =>
      if p < 70 then true
      else match progA[p]? with | some ins => instrNextIn 69 77 p ins | none => true) = true := by
    decide +kernel
  intro p hp h70
  have hmem := List.all_eq_true.mp hall p (List.mem_range.mpr hp)
  have hcond : ¬ (p < 70) := by omega
  simp only [hcond, ↓reduceIte] at hmem
  cases h : progA[p]? with
  | none => trivial
  | some ins => simpa [h] using hmem

private theorem progA_l1_stay_post :
    ∀ p < 86, 78 ≤ p →
      match progA[p]? with | some ins => instrNextIn 78 86 p ins = true | none => True := by
  have hall : (List.range 86).all (fun p =>
      if p < 78 then true
      else match progA[p]? with | some ins => instrNextIn 78 86 p ins | none => true) = true := by
    decide +kernel
  intro p hp h78
  have hmem := List.all_eq_true.mp hall p (List.mem_range.mpr hp)
  have hcond : ¬ (p < 78) := by omega
  simp only [hcond, ↓reduceIte] at hmem
  cases h : progA[p]? with
  | none => trivial
  | some ins => simpa [h] using hmem

/-! ## Forward simulation to the generalized TLB machine (`vm/tlb.lean`) -/

section TLBSim
open Classical

/-- Pages of the TLB machine for `space_move_run`.
No `DecidableEq` instance: `vm/tlb.lean` decides page equality classically. -/
inductive MPage where
  | kroot
  | uroot (S : Nat)
  | utab (S : Nat)
  | frame (f : Nat)

/-- Number of entries in `[old_va, old_va + 2)` that CPU `c` has already
cleared in loop 1 while a shootdown batch is still pending. -/
def clearedCount (c : Cpu) : Nat :=
  if 69 ≤ c.pc ∧ c.pc ≤ 77 then c.l "i"
  else if 78 ≤ c.pc ∧ c.pc ≤ 86 then c.l "i" + 1
  else if c.pc = 87 then c.l "i"
  else if 88 ≤ c.pc ∧ c.pc ≤ 90 then 2
  else 0

theorem clearedCount_zero {c : Cpu} (h : c.pc < 69 ∨ 91 ≤ c.pc) : clearedCount c = 0 := by
  unfold clearedCount
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split
        · omega
        · rfl

/-- Single-entry path list if slot `j` is hardware-present. -/
noncomputable def optPath (c : Cpu) (j : Nat) : List VM.Path :=
  if isPresent (wordOf c j) then [[0, slotOf c.id (c.l "dir") j]] else []

/-- Paths of the in-flight unmap batch on CPU `c`'s space. -/
noncomputable def detachedPaths (c : Cpu) : List VM.Path :=
  (if 1 ≤ clearedCount c then optPath c 0 else []) ++
  (if 2 ≤ clearedCount c then optPath c 1 else [])

theorem detachedPaths_of_cc0 {c : Cpu} (h : clearedCount c = 0) : detachedPaths c = [] := by
  unfold detachedPaths; rw [h]; simp

/-- Frame `f` is currently detached by CPU `c`'s in-flight unmap batch. -/
def frameDetached (c : Cpu) (f : Nat) : Prop :=
  (1 ≤ clearedCount c ∧ isPresent (wordOf c 0) ∧ f = frameOf c.id 0) ∨
  (2 ≤ clearedCount c ∧ isPresent (wordOf c 1) ∧ f = frameOf c.id 1)

theorem frameDetached_of_cc0 {c : Cpu} (h : clearedCount c = 0) (f : Nat) : ¬ frameDetached c f := by
  unfold frameDetached; rw [h]; omega

/-- Space owning frame `f ≥ 1` (`frameOf id 0 = 2*id+1`, `frameOf id 1 = 2*id+2`). -/
def frameOwner (f : Nat) : Nat := (f - 1) / 2 + 1

theorem frameOwner_frameOf (id j : Nat) (hj : j < 2) : frameOwner (frameOf id j) = id + 1 := by
  unfold frameOwner frameOf; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp <;> omega

/-- Hardware table entries extracted from program state `s`. -/
noncomputable def memOf (s : Sys n) : MPage → Nat → Option MPage
  | .uroot S, i => if i = 0 ∧ 1 ≤ S ∧ S ≤ n then some (.utab S) else none
  | .utab S, v => if 1 ≤ S ∧ S ≤ n ∧ spaceOf v = S ∧ isPresent (s.g "pte" v)
                  then some (.frame (s.g "pte" v / 16)) else none
  | _, _ => none

/-- Ghost page status extracted from program state `s`. -/
noncomputable def statusOf (s : Sys n) : MPage → VM.Status Nat
  | .kroot => .reachable
  | .uroot S => if S ≤ n then .reachable else .free
  | .utab S => if 1 ≤ S ∧ S ≤ n then .reachable else .free
  | .frame f =>
    if ∃ S v, 1 ≤ S ∧ S ≤ n ∧ spaceOf v = S ∧ isPresent (s.g "pte" v) ∧ s.g "pte" v / 16 = f
    then .reachable
    else if ∃ c : Fin n, frameDetached (s.cpu c) f
    then .detached (.user (frameOwner f))
    else .free

/-- Agreement between CPU `c` and `st.ops (.user (c.val + 1))`. -/
def OpsOK (c : Cpu) (o : Option (VM.Op (Fin n))) : Prop :=
  (detachedPaths c = [] ∧ o = none) ∨
  (detachedPaths c ≠ [] ∧ 69 ≤ c.pc ∧ c.pc ≤ 89 ∧ o = some { paths := detachedPaths c, phase := .written }) ∨
  (detachedPaths c ≠ [] ∧ c.pc = 90 ∧ ∃ r, o = some { paths := detachedPaths c, phase := .flushing r })

/-- Abstraction relation between program state `s` and TLB machine state `st`. -/
structure Abs (s : Sys n) (st : VM.St MPage Nat (Fin n)) : Prop where
  split : st.split = 1
  root : ∀ S, st.root S = .uroot S
  kroot : st.kroot = .kroot
  mem : st.mem = memOf s
  permRoot : ∀ S, 1 ≤ S → S ≤ n → st.perm (.uroot S) 0 = VM.Perm.rw
  permTab : ∀ S v, 1 ≤ S → S ≤ n → spaceOf v = S → isPresent (s.g "pte" v) →
    st.perm (.utab S) v = wordPerm (s.g "pte" v)
  status : st.status = statusOf s
  opsKern : st.ops .kern = none
  opsUser : ∀ c : Fin n, OpsOK (s.cpu c) (st.ops (.user (c.val + 1)))
  opsOther : ∀ S, (S = 0 ∨ n < S) → st.ops (.user S) = none
  live : ∀ S, st.live S ↔ S ≤ n

/-- `Abs` depends only on `pte` and per-CPU kept locals (`pc`, `id`, `dir`, `i`, `w0`, `w1`). -/
theorem Abs.congr {s s' : Sys n} {st : VM.St MPage Nat (Fin n)}
    (hpte : ∀ v, s'.g "pte" v = s.g "pte" v)
    (hpc : ∀ c, (s'.cpu c).pc = (s.cpu c).pc)
    (hid : ∀ c, (s'.cpu c).id = (s.cpu c).id)
    (hdir : ∀ c, (s'.cpu c).l "dir" = (s.cpu c).l "dir")
    (hi : ∀ c, (s'.cpu c).l "i" = (s.cpu c).l "i")
    (hw0 : ∀ c, (s'.cpu c).l "w0" = (s.cpu c).l "w0")
    (hw1 : ∀ c, (s'.cpu c).l "w1" = (s.cpu c).l "w1") :
    Abs s' st ↔ Abs s st := by
  have hcc : ∀ c, clearedCount (s'.cpu c) = clearedCount (s.cpu c) := fun c => by
    simp [clearedCount, hpc c, hi c]
  have hop : ∀ c j, optPath (s'.cpu c) j = optPath (s.cpu c) j := fun c j => by
    unfold optPath wordOf; simp [hid c, hdir c, hw0 c, hw1 c]
  have hdp : ∀ c, detachedPaths (s'.cpu c) = detachedPaths (s.cpu c) := fun c => by
    simp [detachedPaths, hcc c, hop c]
  have hfd : ∀ c f, frameDetached (s'.cpu c) f ↔ frameDetached (s.cpu c) f := fun c f => by
    unfold frameDetached wordOf; simp [hcc c, hid c, hw0 c, hw1 c]
  have hmem : memOf s' = memOf s := by
    funext P v; cases P <;> simp [memOf, hpte]
  have hst : statusOf s' = statusOf s := by
    funext P; cases P <;> simp [statusOf, hpte, hfd]
  have hops : ∀ (c : Fin n) (o : Option (VM.Op (Fin n))), OpsOK (s'.cpu c) o ↔ OpsOK (s.cpu c) o := fun c o => by
    simp [OpsOK, hdp c, hpc c]
  constructor <;> intro hA
  · exact { hA with
      mem := hA.mem.trans hmem
      permTab := fun S v h1 h2 h3 hp => by rw [← hpte v]; exact hA.permTab S v h1 h2 h3 (by rwa [hpte v])
      status := hA.status.trans hst
      opsUser := fun c => (hops c _).1 (hA.opsUser c) }
  · exact { hA with
      mem := hA.mem.trans hmem.symm
      permTab := fun S v h1 h2 h3 hp => by rw [hpte v]; exact hA.permTab S v h1 h2 h3 (by rwa [← hpte v])
      status := hA.status.trans hst.symm
      opsUser := fun c => (hops c _).2 (hA.opsUser c) }

/-- Hardware `fill`, `evict`, `join`, and `load` preserve `Abs`. -/
theorem Abs.step_hw {s : Sys n} {st st' : VM.St MPage Nat (Fin n)} (hA : Abs s st)
    (h1 : st'.split = st.split) (h2 : st'.root = st.root) (h3 : st'.kroot = st.kroot)
    (h4 : st'.mem = st.mem) (h5 : st'.perm = st.perm) (h6 : st'.status = st.status)
    (h7 : st'.ops = st.ops) (h8 : st'.live = st.live) : Abs s st' :=
  { split := h1.trans hA.split
    root := fun S => by rw [h2]; exact hA.root S
    kroot := h3.trans hA.kroot
    mem := h4.trans hA.mem
    permRoot := fun S a b => by rw [h5]; exact hA.permRoot S a b
    permTab := fun S v a b c d => by rw [h5]; exact hA.permTab S v a b c d
    status := h6.trans hA.status
    opsKern := by rw [h7]; exact hA.opsKern
    opsUser := fun c => by rw [h7]; exact hA.opsUser c
    opsOther := fun S hS => by rw [h7]; exact hA.opsOther S hS
    live := fun S => by rw [h8]; exact hA.live S }

/-- Initial TLB machine state matching `init n`. -/
noncomputable def initSt (n : Nat) : VM.St MPage Nat (Fin n) where
  split := 1
  root := fun S => .uroot S
  kroot := .kroot
  mem := memOf (init n)
  perm := fun P i => match P, i with | .uroot _, 0 => VM.Perm.rw | _, _ => VM.Perm.none
  cr3 := fun _ => 0
  joined := fun _ => none
  cache := fun _ _ _ _ => False
  cpuset := fun S _ => S = 0
  status := statusOf (init n)
  ops := fun _ => none
  live := fun S => S ≤ n

theorem initSt_abs : Abs (init n) (initSt n) := by
  refine ⟨rfl, fun _ => rfl, rfl, rfl, fun _ _ _ => rfl, ?_, rfl, rfl, ?_, fun _ _ => rfl, fun _ => Iff.rfl⟩
  · intro S v _ _ _ hp; simp [init, isPresent] at hp
  · intro c; left; exact ⟨by simp [detachedPaths, clearedCount, init], rfl⟩

theorem initSt_inv : VM.Inv (initSt n) := by
  have hmem_init : ∀ P i x, (initSt n).mem P i = some x →
      ∃ S, 1 ≤ S ∧ S ≤ n ∧ P = .uroot S ∧ i = 0 ∧ x = .utab S := by
    intro P i x hm
    cases P with
    | kroot => simp [initSt, memOf] at hm
    | uroot S =>
      simp only [initSt, memOf] at hm
      split at hm
      · rename_i h; cases hm; exact ⟨S, h.2.1, h.2.2, rfl, h.1, rfl⟩
      · cases hm
    | utab S => simp [initSt, memOf, init, isPresent] at hm
    | frame f => simp [initSt, memOf] at hm
  exact {
    tlbOK := fun _ _ _ ⟨_, h⟩ => False.elim h
    member := fun _ => rfl
    joinedOK := fun _ _ h => by cases h
    setLive := fun S _ h => by subst h; exact Nat.zero_le n
    rootReach := fun S hS => by simp [initSt, statusOf]; exact hS
    krootReach := rfl
    childReach := fun P i x _ hm => by
      obtain ⟨S, h1, h2, _, _, rfl⟩ := hmem_init P i x hm
      simp [initSt, statusOf, h1, h2]
    childDet := fun P _ _ _ hP _ => by
      cases P <;> simp [initSt, statusOf] at hP
      · split at hP <;> cases hP
      · split at hP <;> cases hP
      · simp [init, isPresent, frameDetached, clearedCount] at hP
    parentDet := fun P i x _ hm hx => by
      obtain ⟨S, h1, h2, _, _, rfl⟩ := hmem_init P i x hm
      simp [initSt, statusOf, h1, h2] at hx
    freeNoParent := fun x hx P i hm => by
      obtain ⟨S, h1, h2, _, _, rfl⟩ := hmem_init P i x hm
      simp [initSt, statusOf, h1, h2] at hx
    freeEmpty := fun x hx i => by
      cases x with
      | kroot => simp [initSt, statusOf] at hx
      | uroot S =>
        simp only [initSt, statusOf] at hx
        split at hx
        · cases hx
        · rename_i hgt; simp [initSt, memOf]; omega
      | utab S => simp [initSt, memOf, init, isPresent]
      | frame f => rfl
    uniqParent := fun P i P' i' x h1 h2 => by
      obtain ⟨S1, _, _, rfl, rfl, rfl⟩ := hmem_init P i x h1
      obtain ⟨S2, _, _, rfl, rfl, heq⟩ := hmem_init P' i' (.utab S1) h2
      cases heq; exact ⟨rfl, rfl⟩
    rootNoParent := fun S _ P i hm => by
      obtain ⟨_, _, _, _, _, heq⟩ := hmem_init P i (.uroot S) hm; cases heq
    krootNoParent := fun P i hm => by
      obtain ⟨_, _, _, _, _, heq⟩ := hmem_init P i .kroot hm; cases heq
    rootInj := fun _ _ _ _ h => by cases h; rfl
    rootNeKroot := fun _ _ h => by cases h
    opKern := fun _ h => by cases h
    opUser := fun _ _ h => by cases h
    opLive := fun _ _ h => by cases h
    permOK := fun _ _ _ _ h => False.elim h
    cacheR := fun _ _ _ _ h => False.elim h }

/-! ## Consequences of `Inv` used by `sim` -/

/-- Every hardware-present PTE in `s` lives inside some CPU's 4-page arena
and maps that CPU's unique frame `frameOf c.val j`. -/
theorem Inv.present_slot (h : Inv s) {v : Nat} (hp : isPresent (s.g "pte" v)) :
    ∃ c : Fin n, ∃ j < 2,
      spaceOf v = c.val + 1 ∧
      (v = slotOf c.val ((s.cpu c).l "dir") j ∨ v = slotOf c.val (1 - (s.cpu c).l "dir") j) ∧
      s.g "pte" v = wordOf (s.cpu c) j ∧
      s.g "pte" v / 16 = frameOf c.val j ∧
      ValidSlot (frameOf c.val j) (s.g "pte" v) := by
  have hnz : s.g "pte" v ≠ 0 := by unfold isPresent at hp; omega
  have hex : ∃ c : Fin n, 4 * c.val + 2 ≤ v ∧ v < 4 * c.val + 6 :=
    Classical.byContradiction fun hno =>
      hnz (h.out v (fun c hc => hno ⟨c, hc⟩))
  obtain ⟨c, hv1, hv2⟩ := hex
  have hc := h.cpu c
  have hid := h.ids c
  have hpcmax := hc.loc.pcMax
  have hle46_contra : ¬ ((s.cpu c).pc ≤ 46) := by
    intro hle
    have h0 := (hc.pte.le46 hle).1 (v - (4 * c.val + 2)) (by omega)
    rw [hid] at h0
    have heq : 4 * c.val + 2 + (v - (4 * c.val + 2)) = v := by omega
    rw [heq] at h0; exact hnz h0
  by_cases h47 : (s.cpu c).pc = 47
  · have ha := hc.pte.at47 h47; rw [hid] at ha
    have hdir0 := hc.loc.dir0Init ⟨by omega, by omega⟩
    have hv0 : v = 4 * c.val + 2 := by
      rcases (by omega : v = 4 * c.val + 2 ∨ v = 4 * c.val + 3 ∨ v = 4 * c.val + 4 ∨ v = 4 * c.val + 5)
        with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd ha.2.1 hnz
      · exact absurd ha.2.2.1 hnz
      · exact absurd ha.2.2.2.1 hnz
    subst hv0
    have hw0 := hc.loc.w0ok (by omega); rw [hid] at hw0
    refine ⟨c, 0, by omega, by simpa [slotOf, hdir0] using slotOf_space c.val 0 0 (by omega),
            Or.inl (by simp [slotOf, hdir0]), ha.1, ?_, ?_⟩
    · rw [ha.1] at hp ⊢; exact hw0.frame_eq hp
    · rw [ha.1]; exact hw0
  · have hge48 : 48 ≤ (s.cpu c).pc := by omega
    have hdirLe := hc.loc.dirLe (by omega)
    have hw0 := hc.loc.w0ok (by omega); rw [hid] at hw0
    have hw1 := hc.loc.w1ok (by omega); rw [hid] at hw1
    have hslot_cases : ∃ j < 2, v = slotOf c.val ((s.cpu c).l "dir") j ∨ v = slotOf c.val (1 - (s.cpu c).l "dir") j := by
      rcases (by omega : (s.cpu c).l "dir" = 0 ∨ (s.cpu c).l "dir" = 1) with hd | hd <;>
      rcases (by omega : v = 4 * c.val + 2 ∨ v = 4 * c.val + 3 ∨ v = 4 * c.val + 4 ∨ v = 4 * c.val + 5)
        with rfl | rfl | rfl | rfl
      · exact ⟨0, by omega, Or.inl (by simp [slotOf, hd])⟩
      · exact ⟨1, by omega, Or.inl (by simp [slotOf, hd])⟩
      · exact ⟨0, by omega, Or.inr (by simp [slotOf, hd])⟩
      · exact ⟨1, by omega, Or.inr (by simp [slotOf, hd])⟩
      · exact ⟨0, by omega, Or.inr (by simp [slotOf, hd])⟩
      · exact ⟨1, by omega, Or.inr (by simp [slotOf, hd])⟩
      · exact ⟨0, by omega, Or.inl (by simp [slotOf, hd])⟩
      · exact ⟨1, by omega, Or.inl (by simp [slotOf, hd])⟩
    obtain ⟨j, hj, hveq⟩ := hslot_cases
    have hwj : ValidSlot (frameOf c.val j) (wordOf (s.cpu c) j) := by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · simpa [frameOf, wordOf] using hw0
      · simpa [frameOf, wordOf] using hw1
    have hval : s.g "pte" v = wordOf (s.cpu c) j := by
      by_cases hidle : (48 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 68) ∨ (s.cpu c).pc = 108
      · have hi := hc.pte.idle hidle j hj; rw [hid] at hi
        rcases hveq with rfl | rfl
        · exact hi.1
        · exact absurd hi.2.2 hnz
      by_cases hl1 : 69 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 87
      · by_cases hjlt : j < (s.cpu c).l "i"
        · have hi := hc.pte.loop1_lt hl1 j hj hjlt; rw [hid] at hi
          rcases hveq with rfl | rfl
          · exact absurd hi.1 hnz
          · exact absurd hi.2.2 hnz
        by_cases hjeq : j = (s.cpu c).l "i"
        · by_cases hp1 : (69 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 75) ∨ (s.cpu c).pc = 87
          · have hi := hc.pte.loop1_eq_pre hp1 j hj hjeq; rw [hid] at hi
            rcases hveq with rfl | rfl
            · exact hi.1
            · exact absurd hi.2.2 hnz
          by_cases hp2 : (s.cpu c).pc = 76 ∨ (s.cpu c).pc = 77
          · have hi := hc.pte.loop1_eq_sav hp2 j hj hjeq; rw [hid] at hi
            rcases hveq with rfl | rfl
            · exact hi.1
            · exact absurd hi.2.2 hnz
          · have hi := hc.pte.loop1_eq_clr ⟨by omega, by omega⟩ j hj hjeq; rw [hid] at hi
            rcases hveq with rfl | rfl
            · exact absurd hi.1 hnz
            · exact absurd hi.2.2 hnz
        · have hi := hc.pte.loop1_gt hl1 j hj (by omega); rw [hid] at hi
          rcases hveq with rfl | rfl
          · exact hi.1
          · exact absurd hi.2.2 hnz
      by_cases hmid : 88 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 92
      · have hi := hc.pte.mid hmid j hj; rw [hid] at hi
        rcases hveq with rfl | rfl
        · exact absurd hi.1 hnz
        · exact absurd hi.2.2 hnz
      by_cases hl2 : 93 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 105
      · by_cases hjlt : j < (s.cpu c).l "i"
        · have hi := hc.pte.loop2_lt hl2 j hj hjlt; rw [hid] at hi
          rcases hveq with rfl | rfl
          · exact absurd hi.1 hnz
          · exact hi.2.2
        by_cases hjeq : j = (s.cpu c).l "i"
        · by_cases hp1 : (93 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 95) ∨ (s.cpu c).pc = 105
          · have hi := hc.pte.loop2_eq_pre hp1 j hj hjeq; rw [hid] at hi
            rcases hveq with rfl | rfl
            · exact absurd hi.1 hnz
            · exact absurd hi.2.2 hnz
          by_cases hp2 : 96 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 102
          · have hi := hc.pte.loop2_eq_mid hp2 j hj hjeq; rw [hid] at hi
            rcases hveq with rfl | rfl
            · exact absurd hi.1 hnz
            · exact absurd hi.2.2 hnz
          · have hi := hc.pte.loop2_eq_pub ⟨by omega, by omega⟩ j hj hjeq; rw [hid] at hi
            rcases hveq with rfl | rfl
            · exact absurd hi.1 hnz
            · exact hi.2.2
        · have hi := hc.pte.loop2_gt hl2 j hj (by omega); rw [hid] at hi
          rcases hveq with rfl | rfl
          · exact absurd hi.1 hnz
          · exact absurd hi.2.2 hnz
      · have hi := hc.pte.done ⟨by omega, by omega⟩ j hj; rw [hid] at hi
        rcases hveq with rfl | rfl
        · exact absurd hi.1 hnz
        · exact hi.2.2
    refine ⟨c, j, hj, ?_, hveq, hval, ?_, by rwa [hval]⟩
    · rcases hveq with rfl | rfl <;> exact slotOf_space _ _ _ hj
    · rw [hval] at hp ⊢; exact hwj.frame_eq hp

theorem Inv.frame_not_mapped_when_slot_empty (h : Inv s) (c : Fin n) (j : Nat) (hj : j < 2)
    (h1 : s.g "pte" (slotOf c.val ((s.cpu c).l "dir") j) = 0)
    (h2 : s.g "pte" (slotOf c.val (1 - (s.cpu c).l "dir") j) = 0) :
    ¬ ∃ S v, 1 ≤ S ∧ S ≤ n ∧ spaceOf v = S ∧ isPresent (s.g "pte" v) ∧ s.g "pte" v / 16 = frameOf c.val j := by
  rintro ⟨S, v, _, _, _, hp, hf⟩
  obtain ⟨c', j', hj', _, hveq, _, hf', _⟩ := h.present_slot hp
  obtain ⟨hcc, hjj⟩ := frameOf_inj hj' hj (hf'.symm.trans hf)
  have hcEq : c' = c := Fin.ext hcc
  subst hcEq hjj
  rcases hveq with rfl | rfl
  · rw [h1] at hp; simp [isPresent] at hp
  · rw [h2] at hp; simp [isPresent] at hp

theorem Inv.frame_not_detached_other (h : Inv s) (k : Fin n) (j : Nat) (hj : j < 2)
    (hcc : clearedCount (s.cpu k) = 0) :
    ¬ ∃ c : Fin n, frameDetached (s.cpu c) (frameOf k.val j) := by
  rintro ⟨c, hc⟩
  rcases hc with ⟨h1, _, hf⟩ | ⟨h1, _, hf⟩
  · rw [h.ids c] at hf
    have ⟨hck, _⟩ := frameOf_inj hj (by omega) hf
    have : c = k := Fin.ext hck.symm; subst this; omega
  · rw [h.ids c] at hf
    have ⟨hck, _⟩ := frameOf_inj hj (by omega) hf
    have : c = k := Fin.ext hck.symm; subst this; omega

private theorem reach_trans {st1 st2 st3 : VM.St MPage Nat (Fin n)}
    (h1 : VM.Reach st1 st2) (h2 : VM.Reach st2 st3) : VM.Reach st1 st3 := by
  induction h2 with
  | refl => exact h1
  | step _ hs ih => exact VM.Reach.step ih hs

/-- Helper: `ack` every CPU in list `L` that is still pending in `r`. -/
private theorem ack_list {st : VM.St MPage Nat (Fin n)} {o : VM.Owner Nat} {op : VM.Op (Fin n)}
    (L : List (Fin n)) (r : Fin n → Prop)
    (h : st.ops o = some op) (hp : op.phase = .flushing r) :
    ∃ st' : VM.St MPage Nat (Fin n),
      VM.Reach st st' ∧
      st'.split = st.split ∧ st'.root = st.root ∧ st'.kroot = st.kroot ∧
      st'.mem = st.mem ∧ st'.perm = st.perm ∧ st'.status = st.status ∧ st'.live = st.live ∧
      st'.ops = (fun o' => if o' = o then some { op with phase := .flushing (fun c => r c ∧ c ∉ L) } else st.ops o') := by
  induction L generalizing st op r with
  | nil =>
    refine ⟨st, VM.Reach.refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    funext o'
    by_cases hoo : o' = o
    · subst hoo; simp only [↓reduceIte, h, Option.some.injEq]
      cases op; simp only [VM.Op.mk.injEq, true_and] at hp ⊢
      rw [hp]; congr 1; funext c; simp
    · simp only [hoo, ↓reduceIte]
  | cons c rest ih =>
    by_cases hrc : r c
    · let st1 : VM.St MPage Nat (Fin n) :=
        { st with
          cache := fun c' p x w => st.cache c' p x w ∧ ¬ (c' = c ∧ op.touches p),
          ops := fun o' => if o' = o
            then some { op with phase := .flushing (fun c' => r c' ∧ c' ≠ c) } else st.ops o' }
      have hstep : VM.Step st st1 := VM.Step.ack o op r c h hp hrc
      obtain ⟨st2, hre, h1, h2, h3, h4, h5, h6, h7, hops⟩ :=
        ih (st := st1) (op := { op with phase := .flushing (fun c' => r c' ∧ c' ≠ c) })
           (r := fun c' => r c' ∧ c' ≠ c) (by simp [st1]) rfl
      refine ⟨st2, reach_trans (VM.Reach.step VM.Reach.refl hstep) hre, h1, h2, h3, h4, h5, h6, h7, ?_⟩
      rw [hops]; funext o'
      by_cases hoo : o' = o
      · subst hoo; simp only [↓reduceIte, Option.some.injEq]
        congr 2; funext c'
        exact propext ⟨fun ⟨⟨a, b⟩, d⟩ => ⟨a, by simp [b, d]⟩, fun ⟨a, b⟩ => by simp at b; exact ⟨⟨a, b.1⟩, b.2⟩⟩
      · simp [st1, hoo]
    · obtain ⟨st2, hre, h1, h2, h3, h4, h5, h6, h7, hops⟩ := ih r h hp
      refine ⟨st2, hre, h1, h2, h3, h4, h5, h6, h7, ?_⟩
      rw [hops]; funext o'
      by_cases hoo : o' = o
      · subst hoo; simp only [↓reduceIte, Option.some.injEq]
        congr 2; funext c'
        exact propext ⟨fun ⟨a, b⟩ => ⟨a, by simp [b]; intro heq; subst heq; exact hrc a⟩,
                       fun ⟨a, b⟩ => by simp at b; exact ⟨a, b.2⟩⟩
      · simp [hoo]

/-- Helper: `inSub` for a leaf `.frame f` is equality. -/
private theorem inSub_frame {s : Sys n} (f : Nat) (y : MPage) :
    VM.inSub (memOf s) (.frame f) y ↔ y = .frame f := by
  constructor
  · rintro ⟨p, hw⟩
    cases p with
    | nil => simp [VM.walkFrom] at hw; exact hw.symm
    | cons i r => simp [VM.walkFrom, memOf] at hw
  · rintro rfl; exact ⟨[], rfl⟩

/-- Helper: `VM.Step.map` when `pte[v] := w` with `isPresent w`. -/
private theorem sim_map_step {s s' : Sys n} {st : VM.St MPage Nat (Fin n)}
    (hA : Abs s st) (k : Fin n) (j : Nat)
    (v w : Nat) (hvSpace : spaceOf v = k.val + 1)
    (hwPres : isPresent w) (hwFrame : w / 16 = frameOf k.val j)
    (hmem0 : s.g "pte" v = 0)
    (hfree : statusOf s (.frame (frameOf k.val j)) = .free)
    (hg' : s'.g = s.g.set "pte" v w)
    (hcpu_other : ∀ c : Fin n, c ≠ k → s'.cpu c = s.cpu c)
    (hcc_k : clearedCount (s'.cpu k) = 0 ∧ clearedCount (s.cpu k) = 0) :
    ∃ st', VM.Reach st st' ∧ Abs s' st' := by
  let S := k.val + 1
  have hS1 : 1 ≤ S := by omega
  have hSn : S ≤ n := k.isLt
  have hP : st.parent S [0] v = some (.utab S) := by
    simp [VM.St.parent, VM.St.walk, VM.St.base, VM.hd, hA.split, hA.root, VM.walkFrom, hA.mem, memOf, hS1, hSn]
  have he : st.mem (.utab S) v = none := by
    rw [hA.mem]; simp [memOf, hmem0, isPresent]
  have hx : st.status (.frame (frameOf k.val j)) = .free := by
    rw [hA.status]; exact hfree
  let st' : VM.St MPage Nat (Fin n) :=
    { st with
      mem := fun pg i => if pg = .utab S ∧ i = v then some (.frame (frameOf k.val j)) else st.mem pg i,
      perm := fun pg i => if pg = .utab S ∧ i = v then wordPerm w else st.perm pg i,
      status := fun y => if y = .frame (frameOf k.val j) then .reachable else st.status y }
  have hstep : VM.Step st st' :=
    VM.Step.map S [0] v (.utab S) (.frame (frameOf k.val j)) (wordPerm w) hP he hx (by simp) (hA.live S |>.2 hSn)
  refine ⟨st', VM.Reach.step VM.Reach.refl hstep, {
    split := hA.split, root := hA.root, kroot := hA.kroot
    mem := by
      funext P i
      cases P with
      | kroot => simp [st', hA.mem, memOf]
      | uroot S' => simp [st', hA.mem, memOf]
      | frame f => simp [st', hA.mem, memOf]
      | utab S' =>
        simp only [st', hA.mem, memOf, hg', Store.set_def]
        by_cases hEq : S' = S ∧ i = v
        · obtain ⟨rfl, rfl⟩ := hEq; simp [S, hS1, hSn, hvSpace, hwPres, hwFrame]
        · have hneP : ¬ (MPage.utab S' = MPage.utab S ∧ i = v) := by rintro ⟨h1, h2⟩; cases h1; exact hEq ⟨rfl, h2⟩
          simp only [hneP, ↓reduceIte]
          by_cases hiv : i = v
          · subst hiv; have hneS : S' ≠ S := fun h1 => hEq ⟨h1, rfl⟩
            simp [S, hvSpace, hneS.symm, hmem0, isPresent]
          · simp [hiv]
    permRoot := fun S' a b => by simp [st', hA.permRoot S' a b]
    permTab := fun S' i a b hsp hp => by
      simp only [st']
      by_cases hiv : i = v
      · subst hiv; have hSS : S' = S := hsp.symm.trans hvSpace; subst hSS; simp [hg', Store.set_def]
      · have hneP : ¬ (MPage.utab S' = MPage.utab S ∧ i = v) := fun ⟨_, h2⟩ => hiv h2
        simp only [hneP, ↓reduceIte]
        simp only [hg', Store.set_def, hiv, and_false, ↓reduceIte] at hp ⊢
        exact hA.permTab S' i a b hsp hp
    status := by
      funext P
      cases P with
      | kroot => simp [st', hA.status, statusOf]
      | uroot S' => simp [st', hA.status, statusOf]
      | utab S' => simp [st', hA.status, statusOf]
      | frame f =>
        simp only [st', hA.status, statusOf, hg', Store.set_def, true_and]
        by_cases hf : f = frameOf k.val j
        · subst hf
          have hex : ∃ S' i, 1 ≤ S' ∧ S' ≤ n ∧ spaceOf i = S' ∧
              isPresent (if i = v then w else s.g "pte" i) ∧
              (if i = v then w else s.g "pte" i) / 16 = frameOf k.val j :=
            ⟨S, v, hS1, hSn, hvSpace, by simp [hwPres], by simp [hwFrame]⟩
          simp only [↓reduceIte, hex]
        · have hneF : MPage.frame f ≠ MPage.frame (frameOf k.val j) := fun h1 => hf (by cases h1; rfl)
          simp only [hneF, ↓reduceIte]
          have hmap_iff : (∃ S' i, 1 ≤ S' ∧ S' ≤ n ∧ spaceOf i = S' ∧
              isPresent (if i = v then w else s.g "pte" i) ∧
              (if i = v then w else s.g "pte" i) / 16 = f) ↔
            (∃ S' i, 1 ≤ S' ∧ S' ≤ n ∧ spaceOf i = S' ∧ isPresent (s.g "pte" i) ∧ s.g "pte" i / 16 = f) := by
            constructor
            · rintro ⟨S', i, a, b, c, d, e⟩
              by_cases hiv : i = v
              · subst hiv; simp [hwFrame] at e; exact absurd e.symm hf
              · simp [hiv] at d e; exact ⟨S', i, a, b, c, d, e⟩
            · rintro ⟨S', i, a, b, c, d, e⟩
              by_cases hiv : i = v
              · subst hiv; simp [hmem0, isPresent] at d
              · exact ⟨S', i, a, b, c, by simpa [hiv] using d, by simpa [hiv] using e⟩
          have hdet_iff : (∃ c : Fin n, frameDetached (s'.cpu c) f) ↔ (∃ c : Fin n, frameDetached (s.cpu c) f) := by
            constructor <;> rintro ⟨c, hc⟩ <;> by_cases hck : c = k
            · subst hck; exact absurd hc (frameDetached_of_cc0 hcc_k.1 f)
            · exact ⟨c, by rwa [← hcpu_other c hck]⟩
            · subst hck; exact absurd hc (frameDetached_of_cc0 hcc_k.2 f)
            · exact ⟨c, by rwa [hcpu_other c hck]⟩
          simp only [hmap_iff, hdet_iff]
    opsKern := hA.opsKern
    opsUser := fun c => by
      by_cases hck : c = k
      · cases hck
        have h0 := hA.opsUser k
        have hdp0 : detachedPaths (s.cpu k) = [] := detachedPaths_of_cc0 hcc_k.2
        have hdp1 : detachedPaths (s'.cpu k) = [] := detachedPaths_of_cc0 hcc_k.1
        have ho : st.ops (.user (k.val + 1)) = none := by
          rcases h0 with ⟨_, ho⟩ | ⟨hne, _⟩ | ⟨hne, _⟩
          · exact ho
          · exact absurd hdp0 hne
          · exact absurd hdp0 hne
        exact Or.inl ⟨hdp1, ho⟩
      · rw [hcpu_other c hck]; exact hA.opsUser c
    opsOther := hA.opsOther
    live := hA.live }⟩

/-- Helper: stutter step (`VM.Reach.refl`) when hardware-present PTEs, detached frames,
and `OpsOK` are unchanged. -/
private theorem sim_stutter {s s' : Sys n} {st : VM.St MPage Nat (Fin n)}
    (hA : Abs s st) (k : Fin n)
    (hpte_pres : ∀ v, isPresent (s'.g "pte" v) ↔ isPresent (s.g "pte" v))
    (hpte_eq : ∀ v, isPresent (s.g "pte" v) → s'.g "pte" v = s.g "pte" v)
    (hcpu_other : ∀ c : Fin n, c ≠ k → s'.cpu c = s.cpu c)
    (hfd_k : ∀ f, frameDetached (s'.cpu k) f ↔ frameDetached (s.cpu k) f)
    (hops_k : OpsOK (s'.cpu k) (st.ops (.user (k.val + 1)))) :
    ∃ st', VM.Reach st st' ∧ Abs s' st' := by
  have hmem : memOf s' = memOf s := by
    funext P i
    cases P with
    | kroot | uroot _ | frame _ => rfl
    | utab S =>
      simp only [memOf]
      by_cases hp : isPresent (s.g "pte" i)
      · simp [hpte_pres i, hp, hpte_eq i hp]
      · have hp' : ¬ isPresent (s'.g "pte" i) := fun h1 => hp ((hpte_pres i).1 h1)
        simp [hp, hp']
  have hst : statusOf s' = statusOf s := by
    funext P
    cases P with
    | kroot | uroot _ | utab _ => rfl
    | frame f =>
      simp only [statusOf]
      have hmap : (∃ S i, 1 ≤ S ∧ S ≤ n ∧ spaceOf i = S ∧ isPresent (s'.g "pte" i) ∧ s'.g "pte" i / 16 = f) ↔
          (∃ S i, 1 ≤ S ∧ S ≤ n ∧ spaceOf i = S ∧ isPresent (s.g "pte" i) ∧ s.g "pte" i / 16 = f) := by
        constructor <;> rintro ⟨S, i, a, b, c, hp, hf⟩
        · have hp0 := (hpte_pres i).1 hp; exact ⟨S, i, a, b, c, hp0, by rwa [← hpte_eq i hp0]⟩
        · exact ⟨S, i, a, b, c, (hpte_pres i).2 hp, by rwa [hpte_eq i hp]⟩
      have hdet : (∃ c : Fin n, frameDetached (s'.cpu c) f) ↔ (∃ c : Fin n, frameDetached (s.cpu c) f) := by
        constructor <;> rintro ⟨c, hc⟩ <;> by_cases hck : c = k
        · cases hck; exact ⟨k, (hfd_k f).1 hc⟩
        · exact ⟨c, by rwa [← hcpu_other c hck]⟩
        · cases hck; exact ⟨k, (hfd_k f).2 hc⟩
        · exact ⟨c, by rwa [hcpu_other c hck]⟩
      simp only [hmap, hdet]
  exact ⟨st, VM.Reach.refl, { hA with
    mem := hA.mem.trans hmem.symm
    permTab := fun S i a b hsp hp => by
      have hp0 := (hpte_pres i).1 hp
      rw [hpte_eq i hp0]; exact hA.permTab S i a b hsp hp0
    status := hA.status.trans hst.symm
    opsUser := fun c => by
      by_cases hck : c = k
      · subst hck; exact hops_k
      · rw [hcpu_other c hck]; exact hA.opsUser c }⟩

/-- **Simulation theorem**: every step of `progA` by any CPU `k` simulates a
`VM.Reach` sequence of `vm/tlb.lean` steps preserving `Abs`. -/
theorem sim (k : Fin n) (v : Nat) (h : Inv s) {st : VM.St MPage Nat (Fin n)} (hA : Abs s st) :
    ∃ st', VM.Reach st st' ∧ Abs (step progA s k v) st' := by
  have ⟨hpte, hloc⟩ := h.cpu k
  have hid := h.ids k
  have hpcmax := hloc.pcMax
  -- Case 1: pc = 46 (pte[base] := w0)
  by_cases h46 : (s.cpu k).pc = 46
  · have hb := hloc.base (by omega); have hw0 := hloc.w0ok (by omega); rw [hid] at hw0
    have hdir0 := hloc.dir0Init ⟨by omega, by omega⟩
    have hmem0 := (hpte.le46 (by omega)).1 0 (by omega); rw [hid] at hmem0
    rw [step_at h46 (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Ref.at_name, Ref.eval_at, Ref.eval, Expr.eval]; rw [h46, hb, hid]
    by_cases hp : isPresent ((s.cpu k).l "w0")
    · have hfree : statusOf s (.frame (frameOf k.val 0)) = .free := by
        have hnm := h.frame_not_mapped_when_slot_empty k 0 (by omega)
          (by simp [slotOf, hdir0]; simpa [hid] using (hpte.le46 (by omega)).1 0 (by omega))
          (by simp [slotOf, hdir0]; simpa [hid] using (hpte.le46 (by omega)).1 2 (by omega))
        have hnd := h.frame_not_detached_other k 0 (by omega) (by simp [clearedCount, h46])
        simp only [statusOf, hnm, hnd, ↓reduceIte]
      exact sim_map_step hA k 0 (4 * k.val + 2) ((s.cpu k).l "w0")
        (by simpa [slotOf] using slotOf_space k.val 0 0 (by omega)) hp
        (by simpa [frameOf] using hw0.frame_eq hp) (by simpa using hmem0) hfree rfl
        (fun c hck => by simp [upd_ne _ _ _ _ hck])
        ⟨by simp [clearedCount, upd_same], by simp [clearedCount, h46]⟩
    · refine sim_stutter hA k (fun a => ?_) (fun a hpa => ?_) (fun c hck => by simp [upd_ne _ _ _ _ hck])
        (fun f => by
          have h1 : clearedCount { pc := 46 + 1, id := k.val, l := (s.cpu k).l } = 0 := clearedCount_zero (by dsimp only; omega)
          have h2 : clearedCount (s.cpu k) = 0 := clearedCount_zero (by omega)
          simp [upd_same, frameDetached_of_cc0 h1, frameDetached_of_cc0 h2]) ?_
      · simp only [Store.set_def, true_and]
        by_cases ha : a = 4 * k.val + 2
        · subst ha
          have h0 : ¬ isPresent (s.g "pte" (4 * k.val + 2)) := by rw [show s.g "pte" (4 * k.val + 2) = 0 by simpa using hmem0]; simp [isPresent]
          simp [hp, h0]
        · simp [ha]
      · simp only [Store.set_def, true_and]
        by_cases ha : a = 4 * k.val + 2
        · subst ha; exfalso; rw [show s.g "pte" (4 * k.val + 2) = 0 by simpa using hmem0] at hpa; simp [isPresent] at hpa
        · simp [ha]
      · rcases hA.opsUser k with ⟨_, ho⟩ | ⟨hne, _⟩ | ⟨hne, _⟩
        · exact Or.inl ⟨detachedPaths_of_cc0 (clearedCount_zero (by simp [upd_same])), ho⟩
        · exfalso; exact hne (detachedPaths_of_cc0 (clearedCount_zero (by omega)))
        · exfalso; exact hne (detachedPaths_of_cc0 (clearedCount_zero (by omega)))
  -- Case 2: pc = 47 (pte[base + 1] := w1)
  by_cases h47 : (s.cpu k).pc = 47
  · have hb := hloc.base (by omega); have hw1 := hloc.w1ok (by omega); rw [hid] at hw1
    have hdir0 := hloc.dir0Init ⟨by omega, by omega⟩
    have ha := hpte.at47 h47; rw [hid] at ha
    rw [step_at h47 (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Ref.at_name, Ref.eval_at, Ref.eval, Expr.eval]; rw [h47, hb, hid]
    by_cases hp : isPresent ((s.cpu k).l "w1")
    · have hfree : statusOf s (.frame (frameOf k.val 1)) = .free := by
        have hnm := h.frame_not_mapped_when_slot_empty k 1 (by omega)
          (by simp [slotOf, hdir0]; exact ha.2.1) (by simp [slotOf, hdir0]; exact ha.2.2.2.1)
        have hnd := h.frame_not_detached_other k 1 (by omega) (by simp [clearedCount, h47])
        simp only [statusOf, hnm, hnd, ↓reduceIte]
      exact sim_map_step hA k 1 (4 * k.val + 2 + 1) ((s.cpu k).l "w1")
        (by simpa [slotOf] using slotOf_space k.val 0 1 (by omega)) hp
        (by simpa [frameOf] using hw1.frame_eq hp) ha.2.1 hfree rfl
        (fun c hck => by simp [upd_ne _ _ _ _ hck])
        ⟨by simp [clearedCount, upd_same], by simp [clearedCount, h47]⟩
    · refine sim_stutter hA k (fun a => ?_) (fun a hpa => ?_) (fun c hck => by simp [upd_ne _ _ _ _ hck])
        (fun f => by
          have h1 : clearedCount { pc := 47 + 1, id := k.val, l := (s.cpu k).l } = 0 := clearedCount_zero (by dsimp only; omega)
          have h2 : clearedCount (s.cpu k) = 0 := clearedCount_zero (by omega)
          simp [upd_same, frameDetached_of_cc0 h1, frameDetached_of_cc0 h2]) ?_
      · simp only [Store.set_def, true_and]
        by_cases hae : a = 4 * k.val + 2 + 1
        · subst hae
          have h0 : ¬ isPresent (s.g "pte" (4 * k.val + 2 + 1)) := by rw [ha.2.1]; simp [isPresent]
          simp [hp, h0]
        · simp [hae]
      · simp only [Store.set_def, true_and]
        by_cases hae : a = 4 * k.val + 2 + 1
        · subst hae; exfalso; rw [ha.2.1] at hpa; simp [isPresent] at hpa
        · simp [hae]
      · rcases hA.opsUser k with ⟨_, ho⟩ | ⟨hne, _⟩ | ⟨hne, _⟩
        · exact Or.inl ⟨detachedPaths_of_cc0 (clearedCount_zero (by simp [upd_same])), ho⟩
        · exfalso; exact hne (detachedPaths_of_cc0 (clearedCount_zero (by omega)))
        · exfalso; exact hne (detachedPaths_of_cc0 (clearedCount_zero (by omega)))
  -- Case 3: pc = 77 (pte[e] := 0 -> VM.Step.unmap when present!)
  by_cases h77 : (s.cpu k).pc = 77
  · have hilt := (hpte.loop1_i ⟨by omega, by omega⟩).2 ⟨by omega, by omega⟩
    have he := hloc.eVal ⟨by omega, by omega⟩; rw [hid] at he
    have hdirLe := hloc.dirLe (by omega)
    have hsav := hpte.loop1_eq_sav (Or.inr h77) ((s.cpu k).l "i") hilt rfl; rw [hid] at hsav
    have hw0 := hloc.w0ok (by omega); have hw1 := hloc.w1ok (by omega); rw [hid] at hw0 hw1
    let idx := (s.cpu k).l "i"
    let v0 := slotOf k.val ((s.cpu k).l "dir") idx
    have hv0sp : spaceOf v0 = k.val + 1 := slotOf_space _ _ _ hilt
    have hw_slot : ValidSlot (frameOf k.val idx) (wordOf (s.cpu k) idx) := by
      rcases (by omega : idx = 0 ∨ idx = 1) with hi0 | hi1
      · simp [idx, hi0, frameOf]; exact hw0
      · simp [idx, hi1, frameOf]; exact hw1
    rw [step_at h77 (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Ref.at_name, Ref.eval_at, Ref.eval, Expr.eval]; rw [h77, he]
    by_cases hp : isPresent (wordOf (s.cpu k) idx)
    · -- Hardware-present PTE cleared -> VM.Step.unmap!
      let S := k.val + 1
      have hS1 : 1 ≤ S := by omega
      have hSn : S ≤ n := k.isLt
      have hfEq : wordOf (s.cpu k) idx / 16 = frameOf k.val idx := hw_slot.frame_eq hp
      have hP : st.parent S [0] v0 = some (.utab S) := by
        simp [VM.St.parent, VM.St.walk, VM.St.base, VM.hd, hA.split, hA.root, VM.walkFrom, hA.mem, memOf, hS1, hSn]
      have hmem_v0 : st.mem (.utab S) v0 = some (.frame (frameOf k.val idx)) := by
        rw [hA.mem]; simp [memOf, S, hS1, hSn, hv0sp, hsav.1, hp, hfEq, idx, v0]
      have hown : st.ownerOf S ([0] ++ [v0]) = .user S := by
        simp [VM.St.ownerOf, hA.split]
      let prev := detachedPaths (s.cpu k)
      have ho : (st.ops (.user S) = none ∧ prev = []) ∨
          st.ops (.user S) = some { paths := prev, phase := .written } := by
        rcases hA.opsUser k with ⟨hdp, ho0⟩ | ⟨_, _, _, ho1⟩ | ⟨_, h90, _⟩
        · exact Or.inl ⟨ho0, hdp⟩
        · exact Or.inr ho1
        · omega
      have hdp_new : detachedPaths { pc := 77 + 1, id := (s.cpu k).id, l := (s.cpu k).l } = prev ++ [[0, v0]] := by
        rcases (by omega : idx = 0 ∨ idx = 1) with hi0 | hi1
        · have hp0 : isPresent (wordOf (s.cpu k) 0) := by simpa [idx, hi0] using hp
          have hi0' : (s.cpu k).l "i" = 0 := hi0
          unfold detachedPaths optPath
          simp [prev, detachedPaths, optPath, clearedCount, h77, hi0', hp0, v0, idx, hid]
        · have hp1 : isPresent (wordOf (s.cpu k) 1) := by simpa [idx, hi1] using hp
          have hi1' : (s.cpu k).l "i" = 1 := hi1
          unfold detachedPaths optPath
          simp [prev, detachedPaths, optPath, clearedCount, h77, hi1', hp1, v0, idx, hid]
      have hstep0 := VM.Step.unmap S [0] v0 (.utab S) (.frame (frameOf k.val idx)) prev hP hmem_v0
        (by rwa [hown]) (by simp) (hA.live S |>.2 hSn)
      refine ⟨_, VM.Reach.step VM.Reach.refl hstep0, {
        split := hA.split, root := hA.root, kroot := hA.kroot
        mem := by
          funext P i
          cases P with
          | kroot | uroot _ | frame _ => simp [hA.mem, memOf]
          | utab S' =>
            simp only [hA.mem, memOf, Store.set_def, true_and]
            by_cases hEq : S' = S ∧ i = v0
            · obtain ⟨rfl, rfl⟩ := hEq; simp [v0, idx, isPresent]
            · have hneP : ¬ (MPage.utab S' = MPage.utab S ∧ i = v0) := by rintro ⟨h1, h2⟩; cases h1; exact hEq ⟨rfl, h2⟩
              simp only [hneP, ↓reduceIte]
              by_cases hiv : i = v0
              · subst hiv; have hneS : S' ≠ S := fun h1 => hEq ⟨h1, rfl⟩
                simp [S, v0, idx, hv0sp, hneS.symm, isPresent]
              · have hiv' : i ≠ slotOf k.val ((s.cpu k).l "dir") ((s.cpu k).l "i") := hiv
                simp [hiv']
        permRoot := fun S' a b => hA.permRoot S' a b
        permTab := fun S' i a b hsp hpi => by
          by_cases hiv : i = v0
          · subst hiv; simp [v0, idx, Store.set_def, isPresent] at hpi
          · have hiv' : i ≠ slotOf k.val ((s.cpu k).l "dir") ((s.cpu k).l "i") := hiv
            simp only [Store.set_def, true_and, hiv', ↓reduceIte] at hpi ⊢
            exact hA.permTab S' i a b hsp hpi
        status := by
          funext P
          have hsub : ∀ y, VM.inSub st.mem (.frame (frameOf k.val idx)) y ↔ y = .frame (frameOf k.val idx) := by
            intro y; rw [hA.mem]; exact inSub_frame _ y
          cases P with
          | kroot => simp [hsub, hA.status, statusOf]
          | uroot S' => simp [hsub, hA.status, statusOf]
          | utab S' => simp [hsub, hA.status, statusOf]
          | frame f =>
            simp only [hsub, hown, hA.status, statusOf]
            by_cases hf : f = frameOf k.val idx
            · subst hf
              have hnotmap : ¬ ∃ S' i, 1 ≤ S' ∧ S' ≤ n ∧ spaceOf i = S' ∧
                  isPresent ((s.g.set "pte" (slotOf k.val ((s.cpu k).l "dir") ((s.cpu k).l "i")) 0) "pte" i) ∧
                  (s.g.set "pte" (slotOf k.val ((s.cpu k).l "dir") ((s.cpu k).l "i")) 0) "pte" i / 16 = frameOf k.val idx := by
                rintro ⟨S', i, _, _, _, hpi, hfi⟩
                by_cases hiv : i = slotOf k.val ((s.cpu k).l "dir") ((s.cpu k).l "i")
                · subst hiv; simp [Store.set_def, isPresent] at hpi
                · simp only [Store.set_def, true_and, hiv, ↓reduceIte] at hpi hfi
                  obtain ⟨c', j', hj', _, hveq, _, hf', _⟩ := h.present_slot hpi
                  obtain ⟨hcc, hjj⟩ := frameOf_inj hj' hilt (hf'.symm.trans hfi)
                  have hcEq : c' = k := Fin.ext hcc; subst hcEq hjj
                  rcases hveq with rfl | rfl
                  · exact hiv rfl
                  · rw [hsav.2.2] at hpi; simp [isPresent] at hpi
              have hdetk : ∃ c : Fin n, frameDetached (upd s.cpu k { pc := 77 + 1, id := (s.cpu k).id, l := (s.cpu k).l } c) (frameOf k.val idx) := by
                refine ⟨k, ?_⟩
                rcases (by omega : idx = 0 ∨ idx = 1) with hi0 | hi1
                · left; simp [frameDetached, clearedCount, upd_same, show (s.cpu k).l "i" = 0 from hi0,
                              show isPresent (wordOf (s.cpu k) 0) by simpa [idx, hi0] using hp, idx, hi0, hid]
                · right; simp [frameDetached, clearedCount, upd_same, show (s.cpu k).l "i" = 1 from hi1,
                               show isPresent (wordOf (s.cpu k) 1) by simpa [idx, hi1] using hp, idx, hi1, hid]
              simp only [↓reduceIte, hnotmap, hdetk, frameOwner_frameOf k.val idx hilt, S]
            · have hneF : MPage.frame f ≠ MPage.frame (frameOf k.val idx) := fun h1 => hf (by cases h1; rfl)
              simp only [hneF, ↓reduceIte]
              have hmap_iff : (∃ S' i, 1 ≤ S' ∧ S' ≤ n ∧ spaceOf i = S' ∧
                  isPresent ((s.g.set "pte" (slotOf k.val ((s.cpu k).l "dir") ((s.cpu k).l "i")) 0) "pte" i) ∧
                  (s.g.set "pte" (slotOf k.val ((s.cpu k).l "dir") ((s.cpu k).l "i")) 0) "pte" i / 16 = f) ↔
                (∃ S' i, 1 ≤ S' ∧ S' ≤ n ∧ spaceOf i = S' ∧ isPresent (s.g "pte" i) ∧ s.g "pte" i / 16 = f) := by
                constructor
                · rintro ⟨S', i, a, b, c, hpi, hfi⟩
                  by_cases hiv : i = slotOf k.val ((s.cpu k).l "dir") ((s.cpu k).l "i")
                  · subst hiv; simp [Store.set_def, isPresent] at hpi
                  · simp only [Store.set_def, true_and, hiv, ↓reduceIte] at hpi hfi
                    exact ⟨S', i, a, b, c, hpi, hfi⟩
                · rintro ⟨S', i, a, b, c, hpi, hfi⟩
                  by_cases hiv : i = slotOf k.val ((s.cpu k).l "dir") ((s.cpu k).l "i")
                  · subst hiv; rw [hsav.1, hfEq] at hfi; exact absurd hfi.symm hf
                  · exact ⟨S', i, a, b, c, by simpa [Store.set_def, hiv] using hpi, by simpa [Store.set_def, hiv] using hfi⟩
              have hdet_iff : (∃ c : Fin n, frameDetached (upd s.cpu k { pc := 77 + 1, id := (s.cpu k).id, l := (s.cpu k).l } c) f) ↔
                  (∃ c : Fin n, frameDetached (s.cpu c) f) := by
                constructor <;> rintro ⟨c, hc⟩ <;> by_cases hck : c = k
                · cases hck; simp only [upd_same] at hc
                  refine ⟨k, ?_⟩
                  rcases (by omega : idx = 0 ∨ idx = 1) with hi0 | hi1
                  · rcases hc with ⟨_, _, heq⟩ | ⟨h2, _, _⟩
                    · exfalso; rw [hid] at heq; exact hf (by simp [idx, hi0, heq])
                    · simp [clearedCount, show (s.cpu k).l "i" = 0 from hi0] at h2
                  · rcases hc with ⟨h1, hp0, heq⟩ | ⟨_, _, heq⟩
                    · left; exact ⟨by simp [clearedCount, h77, show (s.cpu k).l "i" = 1 from hi1], hp0, heq⟩
                    · exfalso; rw [hid] at heq; exact hf (by simp [idx, hi1, heq])
                · simp only [upd_ne _ _ _ _ hck] at hc; exact ⟨c, hc⟩
                · cases hck
                  refine ⟨k, ?_⟩; simp only [upd_same]
                  rcases hc with ⟨h1, hp0, heq⟩ | ⟨h2, hp1, heq⟩
                  · left; exact ⟨by simp [clearedCount, h77] at h1 ⊢; try omega, hp0, heq⟩
                  · right; exact ⟨by simp [clearedCount, h77] at h2 ⊢; try omega, hp1, heq⟩
                · exact ⟨c, by simpa [upd_ne _ _ _ _ hck] using hc⟩
              simp only [hmap_iff, hdet_iff]
        opsKern := by
          have hne : VM.Owner.kern ≠ st.ownerOf S ([0] ++ [v0]) := by rw [hown]; intro eq; cases eq
          simp only [hne, ↓reduceIte]; exact hA.opsKern
        opsUser := fun c => by
          by_cases hck : c = k
          · cases hck; simp only [upd_same, hown, S, ↓reduceIte]
            right; left
            refine ⟨by rw [hdp_new]; simp, by dsimp only; omega, by dsimp only; omega, by rw [hdp_new]; rfl⟩
          · simp only [upd_ne _ _ _ _ hck, hown, S]
            have hne : VM.Owner.user (c.val + 1) ≠ VM.Owner.user (k.val + 1) := by
              intro eq; injection eq with hv; exact hck (Fin.ext (by omega))
            simp only [hne, ↓reduceIte]; exact hA.opsUser c
        opsOther := fun S' hS' => by
          simp only [hown, S]
          have hne : VM.Owner.user S' ≠ VM.Owner.user (k.val + 1) := by intro eq; cases eq; have := k.isLt; omega
          simp only [hne, ↓reduceIte]; exact hA.opsOther S' hS'
        live := hA.live }⟩
    · -- Clearing a non-present entry (lazy or PROT_NONE): hardware mem, detachedPaths, status unchanged!
      refine sim_stutter hA k (fun a => ?_) (fun a hpa => ?_) (fun c hck => by simp [upd_ne _ _ _ _ hck])
        (fun f => ?_) ?_
      · simp only [Store.set_def, true_and]
        by_cases ha : a = slotOf k.val ((s.cpu k).l "dir") ((s.cpu k).l "i")
        · subst ha
          have h0 : ¬ isPresent (s.g "pte" (slotOf k.val ((s.cpu k).l "dir") ((s.cpu k).l "i"))) := by rw [hsav.1]; exact hp
          simp only [↓reduceIte, h0, show ¬ isPresent 0 by simp [isPresent]]
        · simp [ha]
      · simp only [Store.set_def, true_and]
        by_cases ha : a = slotOf k.val ((s.cpu k).l "dir") ((s.cpu k).l "i")
        · subst ha; rw [hsav.1] at hpa; exact absurd hpa hp
        · simp [ha]
      · simp only [upd_same, frameDetached]
        rcases (by omega : idx = 0 ∨ idx = 1) with hi0 | hi1
        · have hnp0 : ¬ isPresent (wordOf (s.cpu k) 0) := by simpa [idx, hi0] using hp
          simp [clearedCount, h77, show (s.cpu k).l "i" = 0 from hi0, hnp0]
        · have hnp1 : ¬ isPresent (wordOf (s.cpu k) 1) := by simpa [idx, hi1] using hp
          simp [clearedCount, h77, show (s.cpu k).l "i" = 1 from hi1, hnp1]
      · have hdp_eq : detachedPaths (upd s.cpu k { pc := 77 + 1, id := (s.cpu k).id, l := (s.cpu k).l } k) =
            detachedPaths (s.cpu k) := by
          simp only [upd_same, detachedPaths]
          rcases (by omega : idx = 0 ∨ idx = 1) with hi0 | hi1
          · have hnp0 : ¬ isPresent (wordOf (s.cpu k) 0) := by simpa [idx, hi0] using hp
            simp [clearedCount, h77, show (s.cpu k).l "i" = 0 from hi0, optPath, hnp0]
          · have hnp1 : ¬ isPresent (wordOf (s.cpu k) 1) := by simpa [idx, hi1] using hp
            simp [clearedCount, h77, show (s.cpu k).l "i" = 1 from hi1, optPath, hnp1]
        rcases hA.opsUser k with ⟨hdp0, ho0⟩ | ⟨hdp1, _, _, ho1⟩ | ⟨_, h90, _⟩
        · exact Or.inl ⟨hdp_eq.trans hdp0, ho0⟩
        · exact Or.inr (Or.inl ⟨by rwa [hdp_eq], by simp [upd_same], by simp [upd_same], by rwa [hdp_eq]⟩)
        · omega
  -- Case 4: pc = 89 (tlb_unmap_fence -> VM.Step.snapshot!)
  by_cases h89 : (s.cpu k).pc = 89
  · have ⟨j, hj, hpj⟩ := hloc.fl89 (Or.inl h89)
    have hdp_ne : detachedPaths (s.cpu k) ≠ [] := by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · simp [detachedPaths, clearedCount, h89, optPath, hpj]
      · simp [detachedPaths, clearedCount, h89, optPath, hpj]
    have hops_k : st.ops (.user (k.val + 1)) = some { paths := detachedPaths (s.cpu k), phase := .written } := by
      rcases hA.opsUser k with ⟨h0, _⟩ | ⟨_, _, _, ho1⟩ | ⟨_, h90, _⟩
      · exact absurd h0 hdp_ne
      · exact ho1
      · omega
    rw [step_at h89 (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr]; rw [h89]
    let st' : VM.St MPage Nat (Fin n) :=
      { st with ops := fun o' => if o' = .user (k.val + 1)
          then some { paths := detachedPaths (s.cpu k), phase := .flushing (st.members (.user (k.val + 1))) }
          else st.ops o' }
    have hstep : VM.Step st st' := VM.Step.snapshot (.user (k.val + 1)) _ hops_k rfl
    have hcc_eq : clearedCount { pc := 89 + 1, id := (s.cpu k).id, l := (s.cpu k).l } = clearedCount (s.cpu k) := by
      simp [clearedCount, h89]
    have hdp_eq : detachedPaths { pc := 89 + 1, id := (s.cpu k).id, l := (s.cpu k).l } = detachedPaths (s.cpu k) := by
      simp [detachedPaths, hcc_eq, optPath]
    have hfd_eq : ∀ f, frameDetached { pc := 89 + 1, id := (s.cpu k).id, l := (s.cpu k).l } f ↔ frameDetached (s.cpu k) f := fun f => by
      simp [frameDetached, hcc_eq]
    refine ⟨st', VM.Reach.step VM.Reach.refl hstep, {
      split := hA.split, root := hA.root, kroot := hA.kroot
      mem := hA.mem, permRoot := hA.permRoot, permTab := hA.permTab
      status := by
        rw [hA.status]; funext P
        cases P with
        | kroot => rfl
        | uroot _ => rfl
        | utab _ => rfl
        | frame f =>
          simp only [statusOf]
          have hiff : (∃ c : Fin n, frameDetached (s.cpu c) f) ↔
              (∃ c : Fin n, frameDetached (upd s.cpu k { pc := 89 + 1, id := (s.cpu k).id, l := (s.cpu k).l } c) f) := by
            constructor <;> rintro ⟨c, hc⟩ <;> by_cases hck : c = k
            · cases hck; exact ⟨k, by simpa [upd_same] using (hfd_eq f).2 hc⟩
            · exact ⟨c, by simpa [upd_ne _ _ _ _ hck] using hc⟩
            · cases hck; simp only [upd_same] at hc; exact ⟨k, (hfd_eq f).1 hc⟩
            · simp only [upd_ne _ _ _ _ hck] at hc; exact ⟨c, hc⟩
          simp only [hiff]
      opsKern := by simp [st', hA.opsKern]
      opsUser := fun c => by
        by_cases hck : c = k
        · cases hck; simp only [upd_same, st', ↓reduceIte]
          right; right; exact ⟨by rwa [hdp_eq], rfl, st.members (.user (k.val + 1)), by rw [hdp_eq]⟩
        · simp only [upd_ne _ _ _ _ hck, st']
          have hne : VM.Owner.user (c.val + 1) ≠ VM.Owner.user (k.val + 1) := by
            intro eq; injection eq with hv; exact hck (Fin.ext (by omega))
          simp only [hne, ↓reduceIte]; exact hA.opsUser c
      opsOther := fun S' hS' => by
        simp only [st']
        have hne : VM.Owner.user S' ≠ VM.Owner.user (k.val + 1) := by intro eq; cases eq; have := k.isLt; omega
        simp only [hne, ↓reduceIte]; exact hA.opsOther S' hS'
      live := hA.live }⟩
  -- Case 5: pc = 90 (space_move_flush -> ack_list + VM.Step.done!)
  by_cases h90 : (s.cpu k).pc = 90
  · have ⟨j, hj, hpj⟩ := hloc.fl89 (Or.inr h90)
    have hdp_ne : detachedPaths (s.cpu k) ≠ [] := by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · simp [detachedPaths, clearedCount, h90, optPath, hpj]
      · simp [detachedPaths, clearedCount, h90, optPath, hpj]
    obtain ⟨r, hops_k⟩ : ∃ r, st.ops (.user (k.val + 1)) = some { paths := detachedPaths (s.cpu k), phase := .flushing r } := by
      rcases hA.opsUser k with ⟨h0, _⟩ | ⟨_, _, h89', _⟩ | ⟨_, _, r, ho2⟩
      · exact absurd h0 hdp_ne
      · omega
      · exact ⟨r, ho2⟩
    obtain ⟨st1, hre1, h1, h2, h3, h4, h5, h6, h7, hops1⟩ :=
      ack_list (List.finRange n) r hops_k rfl
    let op1 : VM.Op (Fin n) := { paths := detachedPaths (s.cpu k), phase := .flushing (fun c => r c ∧ c ∉ List.finRange n) }
    let st2 : VM.St MPage Nat (Fin n) :=
      { st1 with
        ops := fun o' => if o' = .user (k.val + 1) then none else st1.ops o',
        status := fun y => if st1.status y = .detached (.user (k.val + 1)) then .free else st1.status y,
        mem := fun pg i => if st1.status pg = .detached (.user (k.val + 1)) then none else st1.mem pg i }
    have hdone : VM.Step st1 st2 :=
      VM.Step.done (.user (k.val + 1)) op1 (fun c => r c ∧ c ∉ List.finRange n)
        (by rw [hops1]; simp [op1]) rfl (fun c ⟨_, hnm⟩ => hnm (List.mem_finRange c))
    rw [step_at h90 (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr]; rw [h90]
    refine ⟨st2, VM.Reach.step hre1 hdone, {
      split := h1.trans hA.split
      root := fun S => by rw [h2]; exact hA.root S
      kroot := h3.trans hA.kroot
      mem := by
        funext P i
        simp only [st2, h6, hA.status, h4, hA.mem]
        cases P with
        | kroot => simp [statusOf, memOf]
        | uroot S => simp only [statusOf]; split <;> simp [memOf]
        | utab S => simp only [statusOf]; split <;> simp [memOf]
        | frame f => simp [memOf]
      permRoot := fun S a b => by rw [h5]; exact hA.permRoot S a b
      permTab := fun S i a b hsp hpi => by rw [h5]; exact hA.permTab S i a b hsp hpi
      status := by
        funext P
        simp only [st2, h6, hA.status]
        cases P with
        | kroot => simp [statusOf]
        | uroot S => simp only [statusOf]; split <;> simp
        | utab S => simp only [statusOf]; split <;> simp
        | frame f =>
          simp only [statusOf]
          by_cases hm : ∃ S i, 1 ≤ S ∧ S ≤ n ∧ spaceOf i = S ∧ isPresent (s.g "pte" i) ∧ s.g "pte" i / 16 = f
          · simp only [hm, ↓reduceIte]; simp
          · simp only [hm, ↓reduceIte]
            by_cases hdet : ∃ c : Fin n, frameDetached (s.cpu c) f
            · obtain ⟨c, hc⟩ := hdet
              have hfown : frameOwner f = c.val + 1 := by
                rcases hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
                · rw [h.ids c]; exact frameOwner_frameOf c.val 0 (by omega)
                · rw [h.ids c]; exact frameOwner_frameOf c.val 1 (by omega)
              by_cases hck : c = k
              · cases hck
                have hnd' : ¬ ∃ c' : Fin n, frameDetached (upd s.cpu k { pc := 90 + 1, id := (s.cpu k).id, l := (s.cpu k).l } c') f := by
                  rintro ⟨c', hc'⟩
                  by_cases hcc : c' = k
                  · cases hcc; simp only [upd_same] at hc'
                    exact frameDetached_of_cc0 (clearedCount_zero (by dsimp only; omega)) f hc'
                  · simp only [upd_ne _ _ _ _ hcc] at hc'
                    have hfown' : frameOwner f = c'.val + 1 := by
                      rcases hc' with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
                      · rw [h.ids c']; exact frameOwner_frameOf c'.val 0 (by omega)
                      · rw [h.ids c']; exact frameOwner_frameOf c'.val 1 (by omega)
                    exact hcc (Fin.ext (by omega))
                have hexk : ∃ c : Fin n, frameDetached (s.cpu c) f := ⟨k, hc⟩
                simp only [hexk, hfown, hnd', ↓reduceIte]
              · have hne : VM.Status.detached (VM.Owner.user (frameOwner f)) ≠ VM.Status.detached (VM.Owner.user (k.val + 1)) := by
                  rw [hfown]; intro eq; injection eq with h1; injection h1 with hv; exact hck (Fin.ext (by omega))
                have hexc : ∃ c : Fin n, frameDetached (s.cpu c) f := ⟨c, hc⟩
                have hexc' : ∃ c' : Fin n, frameDetached (upd s.cpu k { pc := 90 + 1, id := (s.cpu k).id, l := (s.cpu k).l } c') f :=
                  ⟨c, by simpa [upd_ne _ _ _ _ hck] using hc⟩
                simp only [hexc, hne, hexc', ↓reduceIte]
            · have hnd' : ¬ ∃ c : Fin n, frameDetached (upd s.cpu k { pc := 90 + 1, id := (s.cpu k).id, l := (s.cpu k).l } c) f := by
                rintro ⟨c, hc⟩
                by_cases hck : c = k
                · cases hck; simp only [upd_same] at hc
                  exact frameDetached_of_cc0 (clearedCount_zero (by dsimp only; omega)) f hc
                · exact hdet ⟨c, by simpa [upd_ne _ _ _ _ hck] using hc⟩
              simp only [hdet, hnd', ↓reduceIte]; simp
      opsKern := by simp [st2, hops1, hA.opsKern]
      opsUser := fun c => by
        by_cases hck : c = k
        · cases hck; simp only [upd_same, st2, ↓reduceIte]
          exact Or.inl ⟨detachedPaths_of_cc0 (clearedCount_zero (by dsimp only; omega)), rfl⟩
        · simp only [upd_ne _ _ _ _ hck, st2, hops1]
          have hne : VM.Owner.user (c.val + 1) ≠ VM.Owner.user (k.val + 1) := by
            intro eq; injection eq with hv; exact hck (Fin.ext (by omega))
          simp only [hne, ↓reduceIte]; exact hA.opsUser c
      opsOther := fun S' hS' => by
        simp only [st2, hops1]
        have hne : VM.Owner.user S' ≠ VM.Owner.user (k.val + 1) := by intro eq; cases eq; have := k.isLt; omega
        simp only [hne, ↓reduceIte]; exact hA.opsOther S' hS'
      live := fun S => by rw [h7]; exact hA.live S }⟩
  -- Case 6: pc = 102 (pte[d] := x -> VM.Step.map when present!)
  by_cases h102 : (s.cpu k).pc = 102
  · have hilt := (hpte.loop2_i ⟨by omega, by omega⟩).2 ⟨by omega, by omega⟩
    have hd := hloc.dVal ⟨by omega, by omega⟩; rw [hid] at hd
    have hx := hloc.xL2 ⟨by omega, by omega⟩
    have hmid := hpte.loop2_eq_mid ⟨by omega, by omega⟩ ((s.cpu k).l "i") hilt rfl; rw [hid] at hmid
    have hw0 := hloc.w0ok (by omega); have hw1 := hloc.w1ok (by omega); rw [hid] at hw0 hw1
    let idx := (s.cpu k).l "i"
    let v0 := slotOf k.val (1 - (s.cpu k).l "dir") idx
    have hv0sp : spaceOf v0 = k.val + 1 := slotOf_space _ _ _ hilt
    have hw_slot : ValidSlot (frameOf k.val idx) (wordOf (s.cpu k) idx) := by
      rcases (by omega : idx = 0 ∨ idx = 1) with hi0 | hi1
      · simp [idx, hi0, frameOf]; exact hw0
      · simp [idx, hi1, frameOf]; exact hw1
    rw [step_at h102 (by rw [progA_eq]; rfl) (by simp) (by simp)]
    dsimp only [execInstr, Ref.at_name, Ref.eval_at, Ref.eval, Expr.eval]; rw [h102, hd, hx]
    by_cases hp : isPresent (wordOf (s.cpu k) idx)
    · have hfree : statusOf s (.frame (frameOf k.val idx)) = .free := by
        have hnm := h.frame_not_mapped_when_slot_empty k idx hilt hmid.1 hmid.2.2
        have hnd := h.frame_not_detached_other k idx hilt (by simp [clearedCount, h102])
        simp only [statusOf, hnm, hnd, ↓reduceIte]
      exact sim_map_step hA k idx v0 (wordOf (s.cpu k) idx) hv0sp hp (hw_slot.frame_eq hp) hmid.2.2 hfree rfl
        (fun c hck => by simp [upd_ne _ _ _ _ hck])
        ⟨by simp [clearedCount, upd_same], by simp [clearedCount, h102]⟩
    · refine sim_stutter hA k (fun a => ?_) (fun a hpa => ?_) (fun c hck => by simp [upd_ne _ _ _ _ hck])
        (fun f => by
          have h1 : clearedCount { pc := 102 + 1, id := (s.cpu k).id, l := (s.cpu k).l } = 0 := clearedCount_zero (by dsimp only; omega)
          have h2 : clearedCount (s.cpu k) = 0 := clearedCount_zero (by omega)
          simp [upd_same, frameDetached_of_cc0 h1, frameDetached_of_cc0 h2]) ?_
      · simp only [Store.set_def, true_and]
        by_cases ha : a = slotOf k.val (1 - (s.cpu k).l "dir") ((s.cpu k).l "i")
        · subst ha
          have h0 : ¬ isPresent (s.g "pte" (slotOf k.val (1 - (s.cpu k).l "dir") ((s.cpu k).l "i"))) := by rw [hmid.2.2]; simp [isPresent]
          have hp' : ¬ isPresent (wordOf (s.cpu k) ((s.cpu k).l "i")) := hp
          simp only [↓reduceIte, hp', h0]
        · simp [ha]
      · simp only [Store.set_def, true_and]
        by_cases ha : a = slotOf k.val (1 - (s.cpu k).l "dir") ((s.cpu k).l "i")
        · subst ha; exfalso; rw [hmid.2.2] at hpa; simp [isPresent] at hpa
        · simp [ha]
      · rcases hA.opsUser k with ⟨_, ho⟩ | ⟨hne, _⟩ | ⟨hne, _⟩
        · exact Or.inl ⟨detachedPaths_of_cc0 (clearedCount_zero (by simp [upd_same])), ho⟩
        · exfalso; exact hne (detachedPaths_of_cc0 (clearedCount_zero (by omega)))
        · exfalso; exact hne (detachedPaths_of_cc0 (clearedCount_zero (by omega)))
  -- Case 7: ALL other 103 PCs — stutter!
  -- None of them writes "pte", and none of them changes detachedPaths or frameDetached!
  · have hstep_props : (∀ a, (step progA s k v).g "pte" a = s.g "pte" a) ∧
        (∀ c : Fin n, c ≠ k → (step progA s k v).cpu c = s.cpu c) ∧
        (∀ f, frameDetached ((step progA s k v).cpu k) f ↔ frameDetached (s.cpu k) f) ∧
        detachedPaths ((step progA s k v).cpu k) = detachedPaths (s.cpu k) ∧
        ((69 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 89 ∧ detachedPaths (s.cpu k) ≠ []) →
          69 ≤ ((step progA s k v).cpu k).pc ∧ ((step progA s k v).cpu k).pc ≤ 89) := by
      -- Split on the 3 special stutter PCs (76, 86, 88) vs everything else
      by_cases h76 : (s.cpu k).pc = 76
      · have hilt := (hpte.loop1_i ⟨by omega, by omega⟩).2 ⟨by omega, by omega⟩
        have hx := hloc.xL1 ⟨by omega, by omega⟩
        rw [step_at h76 (by rw [progA_eq]; rfl) (by simp) (by simp)]
        dsimp only [execInstr]; rw [h76]
        cases hb : Cond.eval (s.cpu k) (.ne (.var "x") (.lit 0))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hx0 : wordOf (s.cpu k) ((s.cpu k).l "i") = 0 := by simp [Cond.eval, Expr.eval, hx] at hb; exact hb
          have hnp : ¬ isPresent (wordOf (s.cpu k) ((s.cpu k).l "i")) := by rw [hx0]; simp [isPresent]
          refine ⟨fun _ => trivial, fun c hck => by simp [upd_ne _ _ _ _ hck], fun f => ?_, ?_, fun _ => by simp [upd_same]⟩
          · simp only [upd_same, frameDetached]
            rcases (by omega : (s.cpu k).l "i" = 0 ∨ (s.cpu k).l "i" = 1) with hi0 | hi1
            · have hnp0 : ¬ isPresent (wordOf (s.cpu k) 0) := by simpa [hi0] using hnp
              simp [clearedCount, h76, hi0, hnp0]
            · have hnp1 : ¬ isPresent (wordOf (s.cpu k) 1) := by simpa [hi1] using hnp
              simp [clearedCount, h76, hi1, hnp1]
          · simp only [upd_same, detachedPaths]
            rcases (by omega : (s.cpu k).l "i" = 0 ∨ (s.cpu k).l "i" = 1) with hi0 | hi1
            · have hnp0 : ¬ isPresent (wordOf (s.cpu k) 0) := by simpa [hi0] using hnp
              simp [clearedCount, h76, hi0, optPath, hnp0]
            · have hnp1 : ¬ isPresent (wordOf (s.cpu k) 1) := by simpa [hi1] using hnp
              simp [clearedCount, h76, hi1, optPath, hnp1]
        · simp only [↓reduceIte]
          refine ⟨fun _ => trivial, fun c hck => by simp [upd_ne _ _ _ _ hck],
                  fun f => by simp [upd_same, frameDetached, clearedCount, h76],
                  by simp [upd_same, detachedPaths, clearedCount, h76, optPath], fun _ => by simp [upd_same]⟩
      by_cases h86 : (s.cpu k).pc = 86
      · rw [step_at h86 (by rw [progA_eq]; rfl) (by simp) (by simp)]
        dsimp only [execInstr, Expr.eval]; rw [h86]
        have hcc : clearedCount { pc := 86 + 1, id := (s.cpu k).id, l := upd (s.cpu k).l "i" ((s.cpu k).l "i" + 1) } =
            clearedCount (s.cpu k) := by simp [clearedCount, h86, upd_apply]
        refine ⟨fun _ => rfl, fun c hck => by simp [upd_ne _ _ _ _ hck], fun f => ?_, ?_, fun _ => by simp [upd_same]⟩
        · simp [upd_same, frameDetached, hcc, wordOf, upd_apply]
        · simp [upd_same, detachedPaths, hcc, optPath, wordOf, upd_apply]
      by_cases h88 : (s.cpu k).pc = 88
      · have hfl88 := hloc.fl88 h88
        rw [step_at h88 (by rw [progA_eq]; rfl) (by simp) (by simp)]
        dsimp only [execInstr]; rw [h88]
        cases hb : Cond.eval (s.cpu k) (.ne (.var "flush") (.lit 0))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hfl0 : (s.cpu k).l "flush" = 0 := by simpa [Cond.eval, Expr.eval] using hb
          have hno : ∀ j < 2, ¬ isPresent (wordOf (s.cpu k) j) := fun j hj hp => by
            have := hfl88.2 ⟨j, hj, hp⟩; omega
          have hnp0 := hno 0 (by omega); have hnp1 := hno 1 (by omega)
          refine ⟨fun _ => trivial, fun c hck => by simp [upd_ne _ _ _ _ hck],
                  fun f => by simp [upd_same, frameDetached, clearedCount, h88, hnp0, hnp1],
                  by simp [upd_same, detachedPaths, clearedCount, h88, optPath, hnp0, hnp1],
                  fun ⟨_, _, hne⟩ => absurd (by simp [detachedPaths, clearedCount, h88, optPath, hnp0, hnp1]) hne⟩
        · simp only [↓reduceIte]
          refine ⟨fun _ => trivial, fun c hck => by simp [upd_ne _ _ _ _ hck],
                  fun f => by simp [upd_same, frameDetached, clearedCount, h88],
                  by simp [upd_same, detachedPaths, clearedCount, h88, optPath], fun _ => by simp [upd_same]⟩
      -- All remaining 100 PCs: prove via the decidable `progA_*` structural lemmas!
      · have hne_pte : ∀ a, (step progA s k v).g "pte" a = s.g "pte" a := by
          have hg := progA_no_pte_other (s.cpu k).pc (by omega) h46 h47 h77 h102
          unfold step
          cases hins : progA[(s.cpu k).pc]? with
          | none => intro a; rfl
          | some ins =>
            rw [hins] at hg
            cases ins <;> simp only [instrNoPteWrite, execInstr, Store.set_def, bne_iff_ne] at hg ⊢
            all_goals first | (intro _; rfl) | (intro _; trivial) | (intro a; simp [Ne.symm hg]) | (intro a; split <;> simp [Ne.symm hg]) | cases hg
        have hcpu_ne : ∀ c : Fin n, c ≠ k → (step progA s k v).cpu c = s.cpu c := by
          have hns' := progA_no_switch (s.cpu k).pc (by omega)
          unfold step
          cases hins : progA[(s.cpu k).pc]? with
          | none => intro c _; rfl
          | some ins =>
            rw [hins] at hns'
            cases ins <;> simp only [instrNoSwitch, execInstr] at hns' ⊢
            all_goals first | exact absurd hns' Bool.false_ne_true | (intro c hck; rw [upd_ne _ _ _ _ hck])
        by_cases hlt69 : (s.cpu k).pc < 69
        · have hcc_post : clearedCount ((step progA s k v).cpu k) = 0 := by
            by_cases h68 : (s.cpu k).pc = 68
            · rw [step_at h68 (by rw [progA_eq]; rfl) (by simp) (by simp)]
              simp [execInstr, Expr.eval, upd_same, clearedCount, h68, upd_apply]
            by_cases h48 : (s.cpu k).pc = 48
            · rw [step_at h48 (by rw [progA_eq]; rfl) (by simp) (by simp)]
              exact clearedCount_zero (by simp [execInstr, Cond.eval, upd_same, h48])
            · have hpc_lt69 : ((step progA s k v).cpu k).pc < 69 := by
                have hn := progA_next_lt69 (s.cpu k).pc (by omega) h48
                unfold step
                cases hins : progA[(s.cpu k).pc]? with
                | none => simp; omega
                | some ins =>
                  rw [hins] at hn
                  cases ins <;> simp only [instrNextIn, execInstr, upd_same, decide_eq_true_eq] at hn ⊢
                  all_goals first | exact absurd hn Bool.false_ne_true | omega | (split <;> omega)
              exact clearedCount_zero (Or.inl hpc_lt69)
          have hcc_pre : clearedCount (s.cpu k) = 0 := clearedCount_zero (Or.inl hlt69)
          exact ⟨hne_pte, hcpu_ne, fun f => by simp [frameDetached_of_cc0 hcc_post, frameDetached_of_cc0 hcc_pre],
                 by rw [detachedPaths_of_cc0 hcc_post, detachedPaths_of_cc0 hcc_pre], fun ⟨hge, _, _⟩ => by omega⟩
        by_cases hge91 : 91 ≤ (s.cpu k).pc
        · have hcc_post : clearedCount ((step progA s k v).cpu k) = 0 := by
            have hpc_out : ((step progA s k v).cpu k).pc < 69 ∨ 91 ≤ ((step progA s k v).cpu k).pc := by
              have hn := progA_next_ge91 (s.cpu k).pc (by omega) hge91
              unfold step
              cases hins : progA[(s.cpu k).pc]? with
              | none => exact Or.inr hge91
              | some ins =>
                rw [hins] at hn
                cases ins <;> simp only [instrNextOut, execInstr, upd_same, decide_eq_true_eq] at hn ⊢
                all_goals first | exact absurd hn Bool.false_ne_true | exact hn | (split; exact hn.1; exact hn.2)
            exact clearedCount_zero hpc_out
          have hcc_pre : clearedCount (s.cpu k) = 0 := clearedCount_zero (Or.inr hge91)
          exact ⟨hne_pte, hcpu_ne, fun f => by simp [frameDetached_of_cc0 hcc_post, frameDetached_of_cc0 hcc_pre],
                 by rw [detachedPaths_of_cc0 hcc_post, detachedPaths_of_cc0 hcc_pre], fun ⟨_, hle, _⟩ => by omega⟩
        · -- Remaining range: 69 ≤ pc < 88, pc ∉ {76, 77, 86}
          have hloc_keep : ∀ x, (x = "dir" ∨ x = "i" ∨ x = "w0" ∨ x = "w1") →
              ((step progA s k v).cpu k).l x = (s.cpu k).l x := by
            intro x hx
            have hn := progA_l1_keep (s.cpu k).pc (by omega) (by omega) h76 h77 h86
            unfold step
            cases hins : progA[(s.cpu k).pc]? with
            | none => rfl
            | some ins =>
              rw [hins] at hn
              cases ins <;> simp only [instrKeepL1Locals, execInstr, upd_same, upd_apply, Bool.and_eq_true, bne_iff_ne] at hn ⊢
              all_goals first | rfl | exact absurd hn Bool.false_ne_true | (split; (exfalso; rcases hx with rfl | rfl | rfl | rfl <;> simp_all); rfl)
          have hid_keep : ((step progA s k v).cpu k).id = (s.cpu k).id := by
            have hns' := progA_no_switch (s.cpu k).pc (by omega)
            unfold step
            cases hins : progA[(s.cpu k).pc]? with
            | none => rfl
            | some ins =>
              rw [hins] at hns'; cases ins <;> simp only [instrNoSwitch, execInstr, upd_same] at hns' ⊢
              all_goals first | rfl | exact absurd hns' Bool.false_ne_true
          have hcc_and_pc : clearedCount ((step progA s k v).cpu k) = clearedCount (s.cpu k) ∧
              69 ≤ ((step progA s k v).cpu k).pc ∧ ((step progA s k v).cpu k).pc ≤ 89 := by
            have hi_eq := hloc_keep "i" (Or.inr (Or.inl rfl))
            by_cases h69 : (s.cpu k).pc = 69
            · have hn2 := hloc.n2 (by omega)
              have hiLe := (hpte.loop1_i ⟨by omega, by omega⟩).1
              rw [step_at h69 (by rw [progA_eq]; rfl) (by simp) (by simp)]
              dsimp only [execInstr]; rw [h69]
              cases hb : Cond.eval (s.cpu k) (.lt (.var "i") (.var "n")) <;> simp only [↓reduceIte, Bool.false_eq_true]
              · have hi2 : (s.cpu k).l "i" = 2 := by simp [Cond.eval, Expr.eval, hn2] at hb; omega
                simp [upd_same, clearedCount, h69, hi2]
              · simp [upd_same, clearedCount, h69]
            by_cases h87 : (s.cpu k).pc = 87
            · rw [step_at h87 (by rw [progA_eq]; rfl) (by simp) (by simp)]
              simp [execInstr, upd_same, clearedCount, h87]
            by_cases hle75 : (s.cpu k).pc ≤ 75
            · have hpc' : 69 ≤ ((step progA s k v).cpu k).pc ∧ ((step progA s k v).cpu k).pc ≤ 77 := by
                have hn := progA_l1_stay_pre (s.cpu k).pc (by omega) (by omega)
                unfold step
                cases hins : progA[(s.cpu k).pc]? with
                | none => simp; omega
                | some ins =>
                  rw [hins] at hn
                  cases ins <;> simp only [instrNextIn, execInstr, upd_same, decide_eq_true_eq] at hn ⊢
                  all_goals first | exact absurd hn Bool.false_ne_true | omega | (split <;> omega)
              refine ⟨?_, by omega, by omega⟩
              simp [clearedCount, show 69 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 77 by omega, hpc', hi_eq]
            · have hpc' : 78 ≤ ((step progA s k v).cpu k).pc ∧ ((step progA s k v).cpu k).pc ≤ 86 := by
                have hn := progA_l1_stay_post (s.cpu k).pc (by omega) (by omega)
                unfold step
                cases hins : progA[(s.cpu k).pc]? with
                | none => simp; omega
                | some ins =>
                  rw [hins] at hn
                  cases ins <;> simp only [instrNextIn, execInstr, upd_same, decide_eq_true_eq] at hn ⊢
                  all_goals first | exact absurd hn Bool.false_ne_true | omega | (split <;> omega)
              refine ⟨?_, by omega, by omega⟩
              simp [clearedCount, show ¬ (69 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 77) by omega,
                    show 78 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 86 by omega,
                    show ¬ (69 ≤ ((step progA s k v).cpu k).pc ∧ ((step progA s k v).cpu k).pc ≤ 77) by omega,
                    hpc', hi_eq]
          have hw0_eq := hloc_keep "w0" (Or.inr (Or.inr (Or.inl rfl)))
          have hw1_eq := hloc_keep "w1" (Or.inr (Or.inr (Or.inr rfl)))
          have hdir_eq := hloc_keep "dir" (Or.inl rfl)
          exact ⟨hne_pte, hcpu_ne,
                 fun f => by unfold frameDetached wordOf; simp [hcc_and_pc.1, hid_keep, hw0_eq, hw1_eq],
                 by unfold detachedPaths optPath wordOf; simp [hcc_and_pc.1, hid_keep, hdir_eq, hw0_eq, hw1_eq],
                 fun _ => hcc_and_pc.2⟩
    obtain ⟨hpte_eq, hcpu_ne, hfd_k, hdp_k, hpc_k⟩ := hstep_props
    refine sim_stutter hA k (fun a => by rw [hpte_eq a]) (fun a _ => hpte_eq a) hcpu_ne hfd_k ?_
    rcases hA.opsUser k with ⟨hdp0, ho0⟩ | ⟨hdp1, hge, hle, ho1⟩ | ⟨_, h90', _⟩
    · exact Or.inl ⟨hdp_k.trans hdp0, ho0⟩
    · have ⟨h1, h2⟩ := hpc_k ⟨hge, hle, hdp1⟩
      exact Or.inr (Or.inl ⟨by rwa [hdp_k], h1, h2, by rwa [hdp_k]⟩)
    · exact absurd h90' h90

/-! ## Combined trace `CReach` and SMP TLB shootdown headlines -/

inductive CReach : Sys n → VM.St MPage Nat (Fin n) → Prop
  | start : CReach (init n) (initSt n)
  | soft {s : Sys n} {st st' : VM.St MPage Nat (Fin n)} (k : Fin n) (v : Nat) :
      CReach s st → VM.Reach st st' → Abs (step progA s k v) st' → CReach (step progA s k v) st'
  | fill {s : Sys n} {st : VM.St MPage Nat (Fin n)} (c : Fin n) (p : VM.Path) (x : MPage) (w : VM.Perm)
      (hd : st.derivable c p x) (hw : st.mapsAt x w) (hr : w.r = true) :
      CReach s st → CReach s { st with cache := fun c' p' x' w' => st.cache c' p' x' w' ∨ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) }
  | evict {s : Sys n} {st : VM.St MPage Nat (Fin n)} (c : Fin n) (p : VM.Path) (x : MPage) (w : VM.Perm) :
      CReach s st → CReach s { st with cache := fun c' p' x' w' => st.cache c' p' x' w' ∧ ¬ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) }
  | join {s : Sys n} {st : VM.St MPage Nat (Fin n)} (c : Fin n) (S' : Nat)
      (hj : st.joined c = none) (hl : st.live S') :
      CReach s st → CReach s { st with joined := fun c' => @ite _ (c' = c) (Classical.propDecidable _) (some S') (st.joined c'),
                                       cpuset := fun S c' => st.cpuset S c' ∨ (S = S' ∧ c' = c) }
  | load {s : Sys n} {st : VM.St MPage Nat (Fin n)} (c : Fin n) (S' : Nat)
      (hj : st.joined c = some S') :
      CReach s st → CReach s { st with cr3 := fun c' => @ite _ (c' = c) (Classical.propDecidable _) S' (st.cr3 c'),
                                       joined := fun c' => @ite _ (c' = c) (Classical.propDecidable _) none (st.joined c'),
                                       cache := fun c' p x w => st.cache c' p x w ∧ (c' = c → st.isGlobal p),
                                       cpuset := fun S c' => st.cpuset S c' ∧ ¬ (c' = c ∧ S = st.cr3 c ∧ S ≠ S') }

theorem creach_inv {s : Sys n} {st : VM.St MPage Nat (Fin n)} (h : CReach s st) :
    Model.Reach progA (init n) s ∧ Abs s st ∧ VM.Inv st := by
  induction h with
  | start => exact ⟨Model.Reach.refl, initSt_abs, initSt_inv⟩
  | soft k v _ hre hA ih => exact ⟨Model.Reach.next k v ih.1, hA, VM.inv_reach hre ih.2.2⟩
  | fill c p x w hd hw hr _ ih =>
    exact ⟨ih.1, ih.2.1.step_hw rfl rfl rfl rfl rfl rfl rfl rfl, VM.inv_step (VM.Step.fill c p x w hd hw hr) ih.2.2⟩
  | evict c p x w _ ih =>
    exact ⟨ih.1, ih.2.1.step_hw rfl rfl rfl rfl rfl rfl rfl rfl, VM.inv_step (VM.Step.evict c p x w) ih.2.2⟩
  | join c S' hj hl _ ih =>
    exact ⟨ih.1, ih.2.1.step_hw rfl rfl rfl rfl rfl rfl rfl rfl, VM.inv_step (VM.Step.join c S' hj hl) ih.2.2⟩
  | load c S' hj _ ih =>
    exact ⟨ih.1, ih.2.1.step_hw rfl rfl rfl rfl rfl rfl rfl rfl, VM.inv_step (VM.Step.load c S' hj) ih.2.2⟩

/-- Every step of `progA` has its run of the generalized TLB machine. -/
theorem creach_sim {s : Sys n} {st : VM.St MPage Nat (Fin n)} (h : CReach s st) (k : Fin n) (v : Nat) :
    ∃ st', CReach (step progA s k v) st' := by
  obtain ⟨hr, hA, _⟩ := creach_inv h
  obtain ⟨st', hre, hA'⟩ := sim k v (inv_reach hr) hA
  exact ⟨st', CReach.soft k v h hre hA'⟩

/-- **Pre-publish cleanliness**: at loop-2 entry (pc 92, after the fence and
SMP TLB shootdown, before publishing any destination PTE), every frame of CPU
`k`'s run is `.free` — in no CPU's TLB at any path and in no page table. -/
theorem pre_publish_clean_of_abs {s : Sys n} {st : VM.St MPage Nat (Fin n)}
    (h : Inv s) (hA : Abs s st) (hI : VM.Inv st) (k : Fin n) (hp : (s.cpu k).pc = 92) :
    ∀ j, j < 2 →
      (∀ c p, ¬ st.tlb c p (.frame (frameOf k.val j))) ∧
      (∀ P i, st.mem P i ≠ some (.frame (frameOf k.val j))) := by
  intro j hj
  have hc := h.cpu k; have hid := h.ids k
  have hmid := hc.pte.mid ⟨by omega, by omega⟩ j hj; rw [hid] at hmid
  have hfree : st.status (.frame (frameOf k.val j)) = .free := by
    rw [hA.status]
    have hnm := h.frame_not_mapped_when_slot_empty k j hj hmid.1 hmid.2.2
    have hnd := h.frame_not_detached_other k j hj (by simp [clearedCount, hp])
    simp only [statusOf, hnm, hnd, ↓reduceIte]
  exact ⟨fun c p => VM.free_uncached hI _ hfree c p, fun P i => VM.free_unreferenced hI _ hfree P i⟩

/-- **Return shootdown cleanliness & W^X/COW conservation**: at return of
`space_move_run` (pc 106, `adaptive_release`):
1. Every old-VA slot `[old_va, old_va + 2)` is empty in software and in the
   page table, and **NO CPU** holds ANY TLB entry at the old path `[0, old_va + j]`
   (whether on space `S` or any other space!).
2. Every new-VA slot `[new_va, new_va + 2)` holds the exact initial valid PTE
   word `wordOf (s.cpu k) j` (preserving W^X, COW, and untouched-lazy tags),
   and every hardware-present entry maps `.frame (frameOf k.val j)` at
   `[0, new_va + j]` with `wordPerm (wordOf (s.cpu k) j)`. -/
theorem move_run_clean_of_abs {s : Sys n} {st : VM.St MPage Nat (Fin n)}
    (h : Inv s) (hA : Abs s st) (hI : VM.Inv st) (k : Fin n) (hp : (s.cpu k).pc = 106) :
    ∀ j, j < 2 →
      s.g "pte" ((s.cpu k).l "old_va" + j) = 0 ∧
      s.g "move_saved" (((s.cpu k).id + 1) * 16 + j) = 0 ∧
      s.g "pte" ((s.cpu k).l "new_va" + j) = wordOf (s.cpu k) j ∧
      ValidWord (wordOf (s.cpu k) j) ∧
      (∀ c x, ¬ st.tlb c [0, (s.cpu k).l "old_va" + j] x) ∧
      (isPresent (wordOf (s.cpu k) j) →
        st.mem (.utab (k.val + 1)) ((s.cpu k).l "new_va" + j) = some (.frame (frameOf k.val j)) ∧
        st.perm (.utab (k.val + 1)) ((s.cpu k).l "new_va" + j) = wordPerm (wordOf (s.cpu k) j)) := by
  intro j hj
  have hwc := word_conserved h k hp j hj
  have hc := h.cpu k; have hid := h.ids k
  have hvas := hc.loc.vas ⟨by omega, by omega⟩; rw [hid] at hvas
  have hsp_old : spaceOf ((s.cpu k).l "old_va" + j) = k.val + 1 := by
    rw [hvas.1, slotOf_add]; exact slotOf_space _ _ _ hj
  have hsp_new : spaceOf ((s.cpu k).l "new_va" + j) = k.val + 1 := by
    rw [hvas.2, slotOf_add]; exact slotOf_space _ _ _ hj
  refine ⟨hwc.1, hwc.2.1, hwc.2.2.1, hwc.2.2.2, ?_, ?_⟩
  · -- No CPU holds ANY TLB entry for the old path `[0, old_va + j]`!
    intro c x htlb
    rcases hI.tlbOK c [0, (s.cpu k).l "old_va" + j] x htlb with hwalk | ⟨o, op, hop, hcov, _, _⟩
    · -- Walk of [0, old_va + j] in st.cr3 c is none!
      simp only [VM.St.walk, VM.St.base, hA.split, show ¬ (1 ≤ 0) by omega, ↓reduceIte,
                 hA.root, VM.walkFrom, hA.mem, memOf] at hwalk
      by_cases hcr : 1 ≤ st.cr3 c ∧ st.cr3 c ≤ n
      · simp only [true_and, hcr, and_self, ↓reduceIte, memOf] at hwalk
        by_cases hEq : spaceOf ((s.cpu k).l "old_va" + j) = st.cr3 c
        · simp [hwc.1, isPresent] at hwalk
        · simp [hEq] at hwalk
      · simp [hcr] at hwalk
    · -- No in-flight op covers `[0, old_va + j]`!
      cases o with
      | kern => rw [hA.opsKern] at hop; cases hop
      | user S =>
        by_cases hS : S = 0 ∨ n < S
        · rw [hA.opsOther S hS] at hop; cases hop
        · let c' : Fin n := ⟨S - 1, by omega⟩
          have hSc : S = c'.val + 1 := by simp [c']; omega
          rw [hSc] at hop
          have hops' := hA.opsUser c'
          have hpaths : op.paths = detachedPaths (s.cpu c') := by
            rcases hops' with ⟨_, hnone⟩ | ⟨_, _, _, hsome⟩ | ⟨_, _, _, hsome⟩
            · rw [hnone] at hop; cases hop
            · rw [hsome] at hop; cases hop; rfl
            · rw [hsome] at hop; cases hop; rfl
          obtain ⟨q, hqmem, hqpre⟩ := hcov
          rw [hpaths] at hqmem
          -- Every path in `detachedPaths (s.cpu c')` is `[0, slotOf c'.id dir j']`
          have hq_form : ∃ j' < 2, q = [0, slotOf (s.cpu c').id ((s.cpu c').l "dir") j'] := by
            simp only [detachedPaths, List.mem_append] at hqmem
            rcases hqmem with h0 | h1
            · split at h0
              · unfold optPath at h0; split at h0
                · simp at h0; exact ⟨0, by omega, h0⟩
                · simp at h0
              · simp at h0
            · split at h1
              · unfold optPath at h1; split at h1
                · simp at h1; exact ⟨1, by omega, h1⟩
                · simp at h1
              · simp at h1
          obtain ⟨j', hj', rfl⟩ := hq_form
          -- Since `[0, slotOf c'.id dir j']` is a prefix of `[0, old_va + j]`, they are equal!
          obtain ⟨t, ht⟩ := hqpre
          simp only [List.cons_append, List.cons.injEq] at ht
          have heq_va : slotOf (s.cpu c').id ((s.cpu c').l "dir") j' = (s.cpu k).l "old_va" + j := ht.2.1
          have hc'eq : c' = k := by
            have hsp1 := slotOf_space (s.cpu c').id ((s.cpu c').l "dir") j' hj'
            rw [heq_va, hsp_old, h.ids c'] at hsp1
            exact Fin.ext (by omega)
          rw [hc'eq] at hqmem
          -- Contradiction: at pc 106, `detachedPaths (s.cpu k) = []`!
          have hdp0 : detachedPaths (s.cpu k) = [] := detachedPaths_of_cc0 (clearedCount_zero (by omega))
          rw [hdp0] at hqmem; cases hqmem
  · -- Present entry is mapped at `[0, new_va + j]` with exact frame and permission!
    intro hpres
    have hw_slot : ValidSlot (frameOf k.val j) (wordOf (s.cpu k) j) := by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · simpa [frameOf, wordOf, hid] using hc.loc.w0ok (by omega)
      · simpa [frameOf, wordOf, hid] using hc.loc.w1ok (by omega)
    refine ⟨?_, ?_⟩
    · rw [hA.mem]; simp [memOf, Nat.succ_le_of_lt k.isLt, hsp_new, hwc.2.2.1, hpres, hw_slot.frame_eq hpres]
    · rw [← hwc.2.2.1]
      exact hA.permTab (k.val + 1) ((s.cpu k).l "new_va" + j) (by omega) (Nat.succ_le_of_lt k.isLt) hsp_new (by rwa [hwc.2.2.1])

theorem move_run_shootdown_clean {s : Sys n} {st : VM.St MPage Nat (Fin n)}
    (h : CReach s st) (k : Fin n) (hp : (s.cpu k).pc = 106) :
    ∀ j, j < 2 →
      s.g "pte" ((s.cpu k).l "old_va" + j) = 0 ∧
      s.g "move_saved" (((s.cpu k).id + 1) * 16 + j) = 0 ∧
      s.g "pte" ((s.cpu k).l "new_va" + j) = wordOf (s.cpu k) j ∧
      ValidWord (wordOf (s.cpu k) j) ∧
      (∀ c x, ¬ st.tlb c [0, (s.cpu k).l "old_va" + j] x) ∧
      (isPresent (wordOf (s.cpu k) j) →
        st.mem (.utab (k.val + 1)) ((s.cpu k).l "new_va" + j) = some (.frame (frameOf k.val j)) ∧
        st.perm (.utab (k.val + 1)) ((s.cpu k).l "new_va" + j) = wordPerm (wordOf (s.cpu k) j)) := by
  obtain ⟨hr, hA, hI⟩ := creach_inv h
  exact move_run_clean_of_abs (inv_reach hr) hA hI k hp

/-- info: 'VM.Mremap.bad_paths_dead' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms bad_paths_dead

/-- info: 'VM.Mremap.creach_sim' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms creach_sim

/-- info: 'VM.Mremap.move_run_shootdown_clean' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms move_run_shootdown_clean

end TLBSim

end VM.Mremap
