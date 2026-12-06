-- Copyright 2026 Pebblebed Management Company, LLC.
import devices.virtio.virtq_inv

/-!
# devices/virtio/virtq_step.lean

The virtqueue against a device within its contract (`Dev`,
virtq.lean): the ghost state, the invariant of the three areas
(`CG`), and what each store of the driver and each move of the
device does to it. virtq_thm.lean has the per-pc part, the step
theorem and the theorems.

The ghost state (`G`). `ta` and `tl` are the totals offered and
reaped, of which the 16-bit indexes are the remainders; `own d` says
whose descriptor `d` is: 0 the driver's (free, held, or between the
mark and the index's store of an offer or a reap), 1 in the
available ring and not yet taken, 2 taken by the device, 3 in the
used ring and not yet reaped; `at d` is its total index in the ring
it is in. The driver's ghost moves beside two of its stores: the
index's (pc 30: the descriptor becomes the ring's) and `l_used`'s
(pc 48: it becomes the driver's again). The device's are beside
`take` and `fill`. `erase` says the ghosts constrain nothing: every
run of the machine without them is a run with them.

`CG`, the invariant of the areas:

* the counts: the device has taken as many entries as it has in
  hand and has written (`k1`); reaped ≤ published ≤ written, taken ≤
  offered (`k2`); offered less reaped is the number of descriptors
  not the driver's (`k3`), so at most `N`;
* the 16-bit indexes are the totals modulo 65536 (`x1`, `x2`, `x4`);
* **the available ring** (`av`): for each total index `k` from the
  device's count to `ta`, slot `k % N` holds a descriptor below `N`,
  the ring's (`own` 1) at `k`, whose address field is its buffer's;
* **in the device's hands** (`inf`, `nd`): each entry's head is
  below `N`, the device's (`own` 2), the address it read is that
  buffer's, and no head is there twice;
* **the used ring** (`us`): for each total index `j` from `tl` to
  the device's count of entries written, slot `j % N` holds a
  descriptor below `N`, the used ring's (`own` 3) at `j`;
* a descriptor that is not the driver's is marked offered (`ow`);
* the buffers' addresses are distinct (`ba`): assumed of the start
  (each is a frame of its own, the frame allocator's "one owner per
  frame", memory_management/INVARIANTS.md) and nothing writes them.

Since `own` and `at` are functions, a descriptor is in one place:
the three rings' parts are disjoint and each without repeats, with
no clause saying so.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Devices.Virtq
open Model

/-! ## Arithmetic of the rings -/

/-- Two totals less than `N` apart are in different slots. -/
theorem slot_ne {N k t : Nat} (hk : k < t) (ht : t - k < N) : k % N ≠ t % N := by
  intro e
  have h0 := Nat.sub_mod_eq_zero_of_mod_eq e.symm
  rw [Nat.mod_eq_of_lt ht] at h0
  omega

/-- A 16-bit index's slot is the total's. -/
theorem slot_wrap {N : Nat} (hdv : N ∣ 65536) (x : Nat) : x % 65536 % N = x % N :=
  Nat.mod_mod_of_dvd x hdv

theorem nodup_mid {l1 l2 : List Nat} {x : Nat} (h : (l1 ++ x :: l2).Nodup) :
    (l1 ++ l2).Nodup ∧ x ∉ l1 ++ l2 := by
  induction l1 with
  | nil => simpa [List.nodup_cons, and_comm] using h
  | cons a l1 ih =>
    rw [List.cons_append, List.nodup_cons] at h
    obtain ⟨ha, hn⟩ := h
    obtain ⟨i1, i2⟩ := ih hn
    refine ⟨?_, ?_⟩
    · rw [List.cons_append, List.nodup_cons]
      refine ⟨fun hm => ha ?_, i1⟩
      rcases List.mem_append.1 hm with h1 | h2
      · exact List.mem_append.2 (Or.inl h1)
      · exact List.mem_append.2 (Or.inr (List.mem_cons.2 (Or.inr h2)))
    · intro hm
      rw [List.cons_append] at hm
      rcases List.mem_cons.1 hm with h1 | h2
      · exact ha (h1 ▸ List.mem_append.2 (Or.inr (List.mem_cons.2 (Or.inl rfl))))
      · exact i2 h2

/-! ## The ghost state -/

structure G where
  m : M
  ta : Nat
  tl : Nat
  gh : Store

/-- The driver's instruction, with the ghosts' moves beside the two
stores that hand a descriptor over. -/
def gdrv (N : Nat) (s : G) (val : Nat) : G :=
  if s.m.c.pc = 30 then
    { m := drv N s.m val, ta := s.ta + 1, tl := s.tl,
      gh := (s.gh.set "own" (s.m.c.l "d") 1).set "at" (s.m.c.l "d") s.ta }
  else if s.m.c.pc = 48 then
    { m := drv N s.m val, ta := s.ta, tl := s.tl + 1, gh := s.gh.set "own" (s.m.c.l "d") 0 }
  else { s with m := drv N s.m val }

theorem gdrv_m (N : Nat) (s : G) (val : Nat) : (gdrv N s val).m = drv N s.m val := by
  unfold gdrv; split
  · rfl
  · split <;> rfl

/-- The device's moves, with the ghosts'. -/
inductive GDev (N : Nat) : G → G → Prop
  | take (s : G) (hne : s.m.dl % 65536 ≠ s.m.g "a_idx" 0) :
      GDev N s { s with
        m := { s.m with
          dl := s.m.dl + 1,
          infl := ⟨s.m.g "a_ring" (s.m.dl % N), s.m.g "d_addr" (s.m.g "a_ring" (s.m.dl % N)),
                   s.m.g "d_len" (s.m.g "a_ring" (s.m.dl % N)),
                   s.m.g "d_flags" (s.m.g "a_ring" (s.m.dl % N))⟩ :: s.m.infl },
        gh := s.gh.set "own" (s.m.g "a_ring" (s.m.dl % N)) 2 }
  | write (s : G) (pre post : List Ent) (e : Ent) (x : Nat)
      (hi : s.m.infl = pre ++ e :: post) (hw : e.fl = 2) :
      GDev N s { s with m := { s.m with g := s.m.g.set "mem" e.a x } }
  | fill (s : G) (pre post : List Ent) (e : Ent) (w : Nat)
      (hi : s.m.infl = pre ++ e :: post) (hw : w ≤ e.len) :
      GDev N s { s with
        m := { s.m with
          g := (s.m.g.set "u_id" (s.m.dw % N) e.h).set "u_len" (s.m.dw % N) w,
          infl := pre ++ post, dw := s.m.dw + 1 },
        gh := (s.gh.set "own" e.h 3).set "at" e.h s.m.dw }
  | publish (s : G) (k : Nat) (hlo : s.m.du < k) (hhi : k ≤ s.m.dw) :
      GDev N s { s with m := { s.m with g := s.m.g.set "u_idx" 0 (k % 65536), du := k } }
  | flags (s : G) (f : Nat) :
      GDev N s { s with m := { s.m with g := s.m.g.set "u_flags" 0 f } }

inductive GStep (N : Nat) : G → G → Prop
  | drv (s : G) (val : Nat) : GStep N s (gdrv N s val)
  | dev {s s' : G} : GDev N s s' → GStep N s s'

inductive GReach (N : Nat) (s0 : G) : G → Prop
  | refl : GReach N s0 s0
  | next {s s' : G} : GReach N s0 s → GStep N s s' → GReach N s0 s'

theorem GDev.dev {N : Nat} {s s' : G} (h : GDev N s s') : Dev N s.m s'.m := by
  cases h with
  | take hne => exact Dev.take _ hne
  | write pre post e x hi hw => exact Dev.write _ pre post e x hi hw
  | fill pre post e w hi hw => exact Dev.fill _ pre post e w hi hw
  | publish k hlo hhi => exact Dev.publish _ k hlo hhi
  | flags f => exact Dev.flags _ f

theorem Dev.lift {N : Nat} {m m' : M} (h : Dev N m m') (s : G) (hs : s.m = m) :
    ∃ s', GDev N s s' ∧ s'.m = m' := by
  subst hs
  cases h with
  | take hne => exact ⟨_, GDev.take s hne, rfl⟩
  | write pre post e x hi hw => exact ⟨_, GDev.write s pre post e x hi hw, rfl⟩
  | fill pre post e w hi hw => exact ⟨_, GDev.fill s pre post e w hi hw, rfl⟩
  | publish k hlo hhi => exact ⟨_, GDev.publish s k hlo hhi, rfl⟩
  | flags f => exact ⟨_, GDev.flags s f, rfl⟩

/-- **The ghosts constrain nothing**: a run of the machine is the
run of the machine with ghosts, from any ghosts, with the ghosts
dropped. -/
theorem erase {N : Nat} {m0 m : M} (h : Reach N m0 m) (s0 : G) (h0 : s0.m = m0) :
    ∃ s, GReach N s0 s ∧ s.m = m := by
  induction h with
  | refl => exact ⟨s0, .refl, h0⟩
  | next _ hs ih =>
    obtain ⟨s, hr, hm⟩ := ih
    cases hs with
    | drv val => exact ⟨_, .next hr (.drv s val), by rw [gdrv_m, hm]⟩
    | dev hd =>
      obtain ⟨s', hd', hm'⟩ := hd.lift s hm
      exact ⟨s', .next hr (.dev hd'), hm'⟩

/-! ## The invariant of the areas -/

structure CG (N : Nat) (g gh : Store) (ta tl dl : Nat) (infl : List Ent) (dw du : Nat) : Prop where
  k1 : infl.length + dw = dl
  k2 : tl ≤ du ∧ du ≤ dw ∧ dl ≤ ta
  k3 : countBelow gh "own" 0 N + ta = N + tl
  x1 : g "u_idx" 0 = du % 65536
  x2 : g "a_idx" 0 = ta % 65536
  x4 : g "l_used" 0 = tl % 65536
  av : ∀ k, dl ≤ k → k < ta → g "a_ring" (k % N) < N ∧ gh "own" (g "a_ring" (k % N)) = 1 ∧
        gh "at" (g "a_ring" (k % N)) = k ∧
        g "d_addr" (g "a_ring" (k % N)) = g "baddr" (g "a_ring" (k % N))
  inf : ∀ e, e ∈ infl → e.h < N ∧ gh "own" e.h = 2 ∧ e.a = g "baddr" e.h
  nd : (infl.map Ent.h).Nodup
  us : ∀ j, tl ≤ j → j < dw → g "u_id" (j % N) < N ∧ gh "own" (g "u_id" (j % N)) = 3 ∧
        gh "at" (g "u_id" (j % N)) = j
  ow : ∀ d, d < N → gh "own" d ≠ 0 → g "st" d = 2
  ba : ∀ d d', d < N → d' < N → g "baddr" d = g "baddr" d' → d = d'

section
variable {N : Nat} {g gh : Store} {ta tl dl : Nat} {infl : List Ent} {dw du : Nat}

/-- A descriptor that is the driver's: fewer than `N` are out. -/
theorem CG.out_lt (h : CG N g gh ta tl dl infl dw du) {d : Nat} (hd : d < N)
    (h0 : gh "own" d = 0) : ta < N + tl := by
  have := countBelow_pos gh "own" 0 N d hd h0
  have := h.k3; omega

theorem CG.out_le (h : CG N g gh ta tl dl infl dw du) : ta ≤ N + tl := by
  have := h.k3; omega

/-- A descriptor not marked offered is the driver's. -/
theorem CG.mine (h : CG N g gh ta tl dl infl dw du) {d : Nat} (hd : d < N)
    (hs : g "st" d ≠ 2) : gh "own" d = 0 :=
  Classical.byContradiction fun hne => hs (h.ow d hd hne)

/-- A store to a word the areas' invariant does not read. -/
theorem CG.other (h : CG N g gh ta tl dl infl dw du) (w : String) (i x : Nat)
    (h1 : w ≠ "u_idx") (h2 : w ≠ "a_idx") (h3 : w ≠ "l_used") (h4 : w ≠ "a_ring")
    (h5 : w ≠ "d_addr") (h6 : w ≠ "baddr") (h7 : w ≠ "u_id") (h8 : w ≠ "st") :
    CG N (g.set w i x) gh ta tl dl infl dw du := by
  obtain ⟨k1, k2, k3, x1, x2, x4, av, inf, nd, us, ow, ba⟩ := h
  have e : ∀ w' i', w' ≠ w → (g.set w i x) w' i' = g w' i' := by
    intro w' i' hw; simp [Store.set_def, hw]
  refine ⟨k1, k2, k3, ?_, ?_, ?_, ?_, ?_, nd, ?_, ?_, ?_⟩
  · rw [e _ _ (Ne.symm h1)]; exact x1
  · rw [e _ _ (Ne.symm h2)]; exact x2
  · rw [e _ _ (Ne.symm h3)]; exact x4
  · intro k a b
    simp only [e _ _ (Ne.symm h4), e _ _ (Ne.symm h5), e _ _ (Ne.symm h6)]; exact av k a b
  · intro e' he; simp only [e _ _ (Ne.symm h6)]; exact inf e' he
  · intro j a b; simp only [e _ _ (Ne.symm h7)]; exact us j a b
  · intro d a b; simp only [e _ _ (Ne.symm h8)]; exact ow d a b
  · intro d d' a b; simp only [e _ _ (Ne.symm h6)]; exact ba d d' a b

/-- The mark of a descriptor that is the driver's. -/
theorem CG.st (h : CG N g gh ta tl dl infl dw du) {x : Nat} (y : Nat) (hx : gh "own" x = 0) :
    CG N (g.set "st" x y) gh ta tl dl infl dw du := by
  obtain ⟨k1, k2, k3, x1, x2, x4, av, inf, nd, us, ow, ba⟩ := h
  refine ⟨k1, k2, k3, by simpa [Store.set_def] using x1, by simpa [Store.set_def] using x2,
    by simpa [Store.set_def] using x4, by simpa [Store.set_def] using av,
    by simpa [Store.set_def] using inf, nd, by simpa [Store.set_def] using us, ?_,
    by simpa [Store.set_def] using ba⟩
  intro d hd h0
  have hne : d ≠ x := by rintro rfl; exact h0 hx
  simpa [Store.set_def, hne] using ow d hd h0

/-- The address field of a descriptor that is the driver's. -/
theorem CG.daddr (h : CG N g gh ta tl dl infl dw du) {x : Nat} (y : Nat) (hx : gh "own" x = 0) :
    CG N (g.set "d_addr" x y) gh ta tl dl infl dw du := by
  obtain ⟨k1, k2, k3, x1, x2, x4, av, inf, nd, us, ow, ba⟩ := h
  refine ⟨k1, k2, k3, by simpa [Store.set_def] using x1, by simpa [Store.set_def] using x2,
    by simpa [Store.set_def] using x4, ?_,
    by simpa [Store.set_def] using inf, nd, by simpa [Store.set_def] using us,
    by simpa [Store.set_def] using ow, by simpa [Store.set_def] using ba⟩
  intro k a b
  obtain ⟨c1, c2, c3, c4⟩ := av k a b
  have hne : g "a_ring" (k % N) ≠ x := by intro e; rw [e] at c2; omega
  simp [Store.set_def, hne, c1, c2, c3, c4]

/-- The available ring's next slot, while fewer than `N` are out. -/
theorem CG.ring (h : CG N g gh ta tl dl infl dw du) (x : Nat) (hw : ta < N + tl) :
    CG N (g.set "a_ring" (ta % N) x) gh ta tl dl infl dw du := by
  obtain ⟨k1, k2, k3, x1, x2, x4, av, inf, nd, us, ow, ba⟩ := h
  refine ⟨k1, k2, k3, by simpa [Store.set_def] using x1, by simpa [Store.set_def] using x2,
    by simpa [Store.set_def] using x4, ?_,
    by simpa [Store.set_def] using inf, nd, by simpa [Store.set_def] using us,
    by simpa [Store.set_def] using ow, by simpa [Store.set_def] using ba⟩
  intro k a b
  obtain ⟨c1, c2, c3, c4⟩ := av k a b
  have hne : k % N ≠ ta % N := slot_ne b (by omega)
  simp [Store.set_def, hne, c1, c2, c3, c4]

/-- The index's store: the descriptor becomes the ring's. -/
theorem CG.publish (h : CG N g gh ta tl dl infl dw du) {d : Nat} (hd : d < N)
    (h0 : gh "own" d = 0) (hs : g "st" d = 2) (hr : g "a_ring" (ta % N) = d)
    (ha : g "d_addr" d = g "baddr" d) :
    CG N (g.set "a_idx" 0 ((ta + 1) % 65536)) ((gh.set "own" d 1).set "at" d ta) (ta + 1) tl dl
      infl dw du := by
  obtain ⟨k1, k2, k3, x1, x2, x4, av, inf, nd, us, ow, ba⟩ := h
  refine ⟨k1, by omega, ?_, by simpa [Store.set_def] using x1, by simp [Store.set_def],
    by simpa [Store.set_def] using x4, ?_, ?_, nd, ?_, ?_, by simpa [Store.set_def] using ba⟩
  · rw [countBelow_set_other _ "own" "at" (by decide)]
    have := countBelow_set gh "own" 0 d 1 N hd
    simp only [h0, ite_true] at this
    simp at this; omega
  · intro k a b
    by_cases hk : k = ta
    · subst hk; simp [Store.set_def, hr, hd, ha]
    · obtain ⟨c1, c2, c3, c4⟩ := av k a (by omega)
      have hne : g "a_ring" (k % N) ≠ d := by intro e; rw [e] at c2; omega
      simp [Store.set_def, hne, c1, c2, c3, c4]
  · intro e he
    obtain ⟨c1, c2, c3⟩ := inf e he
    have hne : e.h ≠ d := by intro e'; rw [e'] at c2; omega
    simp [Store.set_def, hne, c1, c2, c3]
  · intro j a b
    obtain ⟨c1, c2, c3⟩ := us j a b
    have hne : g "u_id" (j % N) ≠ d := by intro e; rw [e] at c2; omega
    simp [Store.set_def, hne, c1, c2, c3]
  · intro d' hd' h0'
    by_cases hdd : d' = d
    · subst hdd; simpa [Store.set_def] using hs
    · have : gh "own" d' ≠ 0 := by simpa [Store.set_def, hdd] using h0'
      simpa [Store.set_def] using ow d' hd' this

/-- `l_used`'s store: the descriptor becomes the driver's. -/
theorem CG.reap (h : CG N g gh ta tl dl infl dw du) {d : Nat} (hlt : tl < du) (hd : d < N)
    (h3 : gh "own" d = 3) (hat : gh "at" d = tl) :
    CG N (g.set "l_used" 0 ((tl + 1) % 65536)) (gh.set "own" d 0) ta (tl + 1) dl infl dw du := by
  obtain ⟨k1, k2, k3, x1, x2, x4, av, inf, nd, us, ow, ba⟩ := h
  refine ⟨k1, by omega, ?_, by simpa [Store.set_def] using x1, by simpa [Store.set_def] using x2,
    by simp [Store.set_def], ?_, ?_, nd, ?_, ?_, by simpa [Store.set_def] using ba⟩
  · have := countBelow_set gh "own" 0 d 0 N hd
    simp only [h3, ite_true] at this
    simp at this; omega
  · intro k a b
    obtain ⟨c1, c2, c3, c4⟩ := av k a b
    have hne : g "a_ring" (k % N) ≠ d := by intro e; rw [e] at c2; omega
    simp [Store.set_def, hne, c1, c2, c3, c4]
  · intro e he
    obtain ⟨c1, c2, c3⟩ := inf e he
    have hne : e.h ≠ d := by intro e'; rw [e'] at c2; omega
    simp [Store.set_def, hne, c1, c2, c3]
  · intro j a b
    obtain ⟨c1, c2, c3⟩ := us j (by omega) b
    have hne : g "u_id" (j % N) ≠ d := by intro e; rw [e] at c3; omega
    simp [Store.set_def, hne, c1, c2, c3]
  · intro d' hd' h0'
    have hdd : d' ≠ d := by rintro rfl; simp [Store.set_def] at h0'
    have : gh "own" d' ≠ 0 := by simpa [Store.set_def, hdd] using h0'
    simpa [Store.set_def] using ow d' hd' this

/-- The device takes the next available entry. -/
theorem CG.take (h : CG N g gh ta tl dl infl dw du) (hne : dl % 65536 ≠ g "a_idx" 0) :
    CG N g (gh.set "own" (g "a_ring" (dl % N)) 2) ta tl (dl + 1)
      (⟨g "a_ring" (dl % N), g "d_addr" (g "a_ring" (dl % N)), g "d_len" (g "a_ring" (dl % N)),
        g "d_flags" (g "a_ring" (dl % N))⟩ :: infl) dw du := by
  have hlt : dl < ta := by
    have := h.k2; have := h.x2
    refine Nat.lt_of_le_of_ne (by omega) ?_
    rintro rfl; omega
  obtain ⟨k1, k2, k3, x1, x2, x4, av, inf, nd, us, ow, ba⟩ := h
  obtain ⟨r1, r2, r3, r4⟩ := av dl (Nat.le_refl _) hlt
  refine ⟨by simp; omega, by omega, ?_, x1, x2, x4, ?_, ?_, ?_, ?_, ?_, ba⟩
  · have := countBelow_set gh "own" 0 (g "a_ring" (dl % N)) 2 N r1
    simp only [r2] at this
    simp at this; omega
  · intro k a b
    obtain ⟨c1, c2, c3, c4⟩ := av k (by omega) b
    have hne' : g "a_ring" (k % N) ≠ g "a_ring" (dl % N) := by
      intro e; rw [e] at c3; omega
    simp [Store.set_def, hne', c1, c2, c3, c4]
  · intro e he
    rcases List.mem_cons.1 he with rfl | he
    · simp [Store.set_def, r1, r4]
    · obtain ⟨c1, c2, c3⟩ := inf e he
      refine ⟨c1, ?_, c3⟩
      simp only [Store.set_def]; split <;> simp [c2]
  · rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nd⟩
    intro hm
    obtain ⟨e, he, heq⟩ := List.mem_map.1 hm
    have := (inf e he).2.1
    simp only at heq; rw [heq] at this; omega
  · intro j a b
    obtain ⟨c1, c2, c3⟩ := us j a b
    have hne' : g "u_id" (j % N) ≠ g "a_ring" (dl % N) := by intro e; rw [e] at c2; omega
    simp [Store.set_def, hne', c1, c2, c3]
  · intro d hd h0
    by_cases hdd : d = g "a_ring" (dl % N)
    · rw [hdd]; exact ow _ r1 (by omega)
    · exact ow d hd (by simpa [Store.set_def, hdd] using h0)

/-- The device writes a used entry for an entry it has in hand. -/
theorem CG.fill {pre : List Ent} {e : Ent} {post : List Ent}
    (h : CG N g gh ta tl dl (pre ++ e :: post) dw du) (w : Nat) :
    CG N ((g.set "u_id" (dw % N) e.h).set "u_len" (dw % N) w)
      ((gh.set "own" e.h 3).set "at" e.h dw) ta tl dl (pre ++ post) (dw + 1) du := by
  have hle := h.out_le
  obtain ⟨k1, k2, k3, x1, x2, x4, av, inf, nd, us, ow, ba⟩ := h
  have hmem : e ∈ pre ++ e :: post := List.mem_append.2 (Or.inr (List.mem_cons.2 (Or.inl rfl)))
  obtain ⟨e1, e2, e3⟩ := inf e hmem
  rw [List.map_append, List.map_cons] at nd
  obtain ⟨nd', hnot⟩ := nodup_mid nd
  have hlen : (pre ++ e :: post).length = (pre ++ post).length + 1 := by simp; omega
  have hoth : ∀ e', e' ∈ pre ++ post → e'.h ≠ e.h := by
    intro e' he' heq
    apply hnot
    rw [← List.map_append, ← heq]
    exact List.mem_map.2 ⟨e', he', rfl⟩
  have hsub : ∀ e', e' ∈ pre ++ post → e' ∈ pre ++ e :: post := by
    intro e' he'
    rcases List.mem_append.1 he' with h1 | h2
    · exact List.mem_append.2 (Or.inl h1)
    · exact List.mem_append.2 (Or.inr (List.mem_cons.2 (Or.inr h2)))
  refine ⟨by omega, by omega, ?_, by simpa [Store.set_def] using x1,
    by simpa [Store.set_def] using x2, by simpa [Store.set_def] using x4, ?_, ?_, ?_, ?_, ?_,
    by simpa [Store.set_def] using ba⟩
  · rw [countBelow_set_other _ "own" "at" (by decide)]
    have := countBelow_set gh "own" 0 e.h 3 N e1
    simp only [e2] at this
    simp at this; omega
  · intro k a b
    obtain ⟨c1, c2, c3, c4⟩ := av k a b
    have hne : g "a_ring" (k % N) ≠ e.h := by intro e'; rw [e'] at c2; omega
    simp [Store.set_def, hne, c1, c2, c3, c4]
  · intro e' he'
    obtain ⟨c1, c2, c3⟩ := inf e' (hsub e' he')
    simp [Store.set_def, hoth e' he', c1, c2, c3]
  · rw [List.map_append]; exact nd'
  · intro j a b
    by_cases hj : j = dw
    · subst hj; simp [Store.set_def, e1]
    · obtain ⟨c1, c2, c3⟩ := us j a (by omega)
      have hs : j % N ≠ dw % N := slot_ne (by omega) (by omega)
      have hne : g "u_id" (j % N) ≠ e.h := by intro e'; rw [e'] at c2; omega
      simp [Store.set_def, hs, hne, c1, c2, c3]
  · intro d hd h0
    by_cases hdd : d = e.h
    · rw [hdd]; simpa [Store.set_def] using ow _ e1 (by omega)
    · have : gh "own" d ≠ 0 := by simpa [Store.set_def, hdd] using h0
      simpa [Store.set_def] using ow d hd this

/-- The device raises the used index over entries it has written. -/
theorem CG.pub (h : CG N g gh ta tl dl infl dw du) {k : Nat} (hlo : du < k) (hhi : k ≤ dw) :
    CG N (g.set "u_idx" 0 (k % 65536)) gh ta tl dl infl dw k := by
  obtain ⟨k1, k2, k3, x1, x2, x4, av, inf, nd, us, ow, ba⟩ := h
  exact ⟨k1, by omega, k3, by simp [Store.set_def], by simpa [Store.set_def] using x2,
    by simpa [Store.set_def] using x4, by simpa [Store.set_def] using av,
    by simpa [Store.set_def] using inf, nd, by simpa [Store.set_def] using us,
    by simpa [Store.set_def] using ow, by simpa [Store.set_def] using ba⟩

end

end Devices.Virtq
