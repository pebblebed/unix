# Copyright 2026 Pebblebed Management Company, LLC.
# The cases of files/mtabd_step.lean written by hand, by pc: read by
# files/mtabd_mkstep.py (`custom(pcs...)(text)`; `@P` is the pc).

custom(0)("mboot hp")

# A put's compare-and-swap: the count is not zero, the CPU holding one.
def put(pcs, x, nz):
    custom(*pcs)(f'''
step_simp hp prog_eq
have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "{x}") :=
  h.held_pos k (by have := (h.cpu k).{nz} (by simp [hp]); omega)
    (count_pos_of_mem (by simp [heldV, heldA, heldB, hp]))
by_cases hc : s.g "vcnt" ((s.cpu k).l "{x}") = (s.cpu k).l "ov"
· simp only [hc, ite_true]
  rw [hc] at hpos
  mq hp
· simp only [hc, ite_false]
  mq hp''')

put((39, 42), "x", "xnz")
put((74, 77), "w", "wnz")
put((110, 113), "dir", "dnz")
put((168, 171), "root", "rnz")
put((216, 219), "c", "cnz")
put((225, 228), "root", "rv")

# mount_alloc's claim.
custom(125)('''
step_simp hp prog_eq
by_cases hc : s.g "mstate" ((s.cpu k).l "m") = 0
· simp only [hc, ite_true]
  have hd := h.tab.dead _ hc
  refine Inv.msw h k _ _ _ rfl (Or.inl hc) ?_ (fun e => absurd e (by decide)) ?_ ?_ ?_
  · ecl hp
  · heq0 hp
  · intro c _ _ ho e
    have := ((h.cpu c).ownW ho).1
    rw [← e] at this
    simp only [upd_apply, String.reduceEq, ite_false] at this
    exact this hc
  · intro m' hm hr
    by_cases e : m' = (s.cpu k).l "m"
    · exact .inl ⟨by simp [own, hc], by simp [upd_apply, e]⟩
    · obtain ⟨c, hc', e'⟩ := h.leak m' (by simpa [Store.set_def, e] using hm) hr
      refine .inr ⟨c, fun e2 => ?_, hc', e'⟩
      rw [e2] at hc'
      simp [own, hp] at hc'
· simp only [hc, ite_false]
  mq hp''')

# mount_free: the CPU's own record.
custom(176, 179, 181, 235)('''
step_simp hp prog_eq
have ho : own (s.cpu k) := by simp [own, hp]
obtain ⟨o1, o2, o3⟩ := (h.cpu k).ownW ho
refine Inv.msw h k _ _ _ rfl (Or.inr ⟨ho, rfl⟩) ?_ (fun _ => ⟨o2, o3⟩) ?_ ?_ ?_
· ecl hp
· heq0 hp
· intro c _ ho'
  simp [own] at ho'
· intro m' hm hr
  have hne : m' ≠ (s.cpu k).l "m" := by
    intro e; subst e; simp [Store.set_def] at hm
  obtain ⟨c, hc, e⟩ := h.leak m' (by simpa [Store.set_def, hne] using hm) hr
  exact .inr ⟨c, fun e2 => hne (by rw [← e, e2]), hc, e⟩''')

# mount_add: is `at` a record's root? r0 is its mount's root word.
custom(143)('''mbrw hp (have hz := h.tab.z)''')
custom(146)('''
have key : (s.cpu k).l "r0" ≠ (s.cpu k).l "at" → ∀ m2, s.g "mroot" m2 ≠ (s.cpu k).l "at" := fun hne m2 e => by
  have h1 := (h.cpu k).aR (by omega)
  have h2 := h.tab.rm m2 (by rw [e]; exact (h.cpu k).atnz (by omega))
  rw [e] at h2
  rw [h2] at h1
  exact hne (by rw [h1, e])
mbrw hp (first | (have a1' := key hc) | skip)''')

# mount_add's flag: set, and what it was.
custom(157)('''
step_simp hp prog_eq
have hk0 := h.cpu k
have a2 := hk0.a2 (by omega)
have a3 := hk0.a3 (by omega)
have anz := hk0.atnz (by omega)
have hfl : s.g "vcovd" ((s.cpu k).l "at") = 0 → ∀ m2, s.g "mcov" m2 ≠ (s.cpu k).l "at" := fun hz m2 e =>
  h.tab.fl m2 (by rw [e]; exact anz) (by rw [e]; exact hz)
have hs : ∀ w', w' ≠ "vcovd" → ∀ j, (s.g.set "vcovd" ((s.cpu k).l "at") 1) w' j = s.g w' j :=
  fun w' hw' j => by simp [Store.set_def, hw']
refine Inv.tabw h k _ "vcovd" _ _ (Or.inr (Or.inr rfl)) rfl (by simp [heldP, hp]) (Or.inl rfl) ?_ ?_ ?_
  (h.ox_mono k _ ?_) (fun m hm hr => h.leak_mono k _ (g' := s.g) (fun _ => rfl) (fun _ => rfl) ?_ m hm
    (by rw [← hs "mroot" (by decide) m]; exact hr))
· ecl hp
· exact
    { z := by rw [hs "mroot" (by decide)]; exact h.tab.z
      dead := fun m => by rw [hs "mstate" (by decide), hs "mroot" (by decide), hs "mcov" (by decide)]; exact h.tab.dead m
      cr := fun m => by rw [hs "mcov" (by decide), hs "mroot" (by decide)]; exact h.tab.cr m
      rm := fun m => by rw [hs "mroot" (by decide), hs "vmnt" (by decide)]; exact h.tab.rm m
      fl := fun m hm => by
        rw [hs "mcov" (by decide)] at hm ⊢
        by_cases e : s.g "mcov" m = (s.cpu k).l "at"
        · simp [Store.set_def, e]
        · simpa [Store.set_def, e] using h.tab.fl m hm
      uq := fun m1 m2 => by rw [hs "mcov" (by decide)]; exact h.tab.uq m1 m2
      flat := fun m m2 => by rw [hs "mroot" (by decide), hs "mcov" (by decide)]; exact h.tab.flat m m2 }
· intro x hx
  rw [countBelow_set_other s.g "mroot" "vcovd" (by decide), countBelow_set_other s.g "mcov" "vcovd" (by decide)]
  have e : ∀ x, 1 ≤ x → (heldV (s.cpu k)).count x =
      (heldV { pc := 157 + 1, id := (s.cpu k).id,
               l := upd (s.cpu k).l "f" (s.g "vcovd" ((s.cpu k).l "at")) }).count x := by
    heq0 hp
  have := e x hx
  omega
· eown hp
· eown hp''')

# mount_add's publication: the root, then the covered vnode.
custom(162)('''
step_simp hp prog_eq
have hk0 := h.cpu k
have ho : own (s.cpu k) := by simp [own, hp]
obtain ⟨o1, o2, o3⟩ := hk0.ownW ho
have a1 := hk0.a1 (by omega)
have a2 := hk0.a2 (by omega)
have a3 := hk0.a3 (by omega)
have rnz := hk0.rnz (by omega)
have m6 := hk0.m6 (by omega)
have hs : ∀ w', w' ≠ "mroot" → ∀ j,
    (s.g.set "mroot" ((s.cpu k).l "m") ((s.cpu k).l "root")) w' j = s.g w' j :=
  fun w' hw' j => by simp [Store.set_def, hw']
have hr : ∀ j, (s.g.set "mroot" ((s.cpu k).l "m") ((s.cpu k).l "root")) "mroot" j =
    if j = (s.cpu k).l "m" then (s.cpu k).l "root" else s.g "mroot" j := fun j => by simp [Store.set_def]
refine Inv.tabw h k _ "mroot" _ _ (Or.inl rfl) rfl (by simp [heldP, hp]) (Or.inr (Or.inl ⟨ho, rfl⟩)) ?_ ?_ ?_ ?_ ?_
· kfacts
  cut_clauses [hp, upd_apply, Store.set_def, heldP, testP, meP, selfP, lpP, own, Nat.reduceAdd, Nat.reduceMul,
    String.reduceEq] <;>
    (first | assumption | omega | (simp_all; done) | skip)
  · intro m2
    by_cases e : m2 = (s.cpu k).l "m"
    · simp only [e, ite_true]; exact fun e2 => a2.2 e2.symm
    · simp only [e, ite_false]; exact a1 m2
· exact
    { z := by
        rw [hr]
        have : ¬ (0 = (s.cpu k).l "m") := by omega
        simp only [this, ite_false]; exact h.tab.z
      dead := fun m hm => by
        rw [hs "mstate" (by decide)] at hm
        rw [hr, hs "mcov" (by decide)]
        have e : m ≠ (s.cpu k).l "m" := fun e => o1 (e ▸ hm)
        simp only [e, ite_false]; exact h.tab.dead m hm
      cr := fun m hm => by
        rw [hs "mcov" (by decide)] at hm
        rw [hr]
        have e : m ≠ (s.cpu k).l "m" := fun e => hm (e ▸ o3)
        simp only [e, ite_false]; exact h.tab.cr m hm
      rm := fun m hm => by
        rw [hr] at hm ⊢
        rw [hs "vmnt" (by decide)]
        by_cases e : m = (s.cpu k).l "m"
        · simp only [e, ite_true]; exact a2.1
        · simp only [e, ite_false] at hm ⊢; exact h.tab.rm m hm
      fl := fun m => by rw [hs "mcov" (by decide), hs "vcovd" (by decide)]; exact h.tab.fl m
      uq := fun m1 m2 => by rw [hs "mcov" (by decide)]; exact h.tab.uq m1 m2
      flat := fun m m2 hm => by
        rw [hs "mcov" (by decide)] at hm ⊢
        rw [hr]
        by_cases e : m2 = (s.cpu k).l "m"
        · simp only [e, ite_true]
          intro e2
          exact h.tab.fl m hm (by rw [← e2]; exact a3)
        · simp only [e, ite_false]; exact h.tab.flat m m2 hm }
· intro x hx
  have e1 := countBelow_set s.g "mroot" x ((s.cpu k).l "m") ((s.cpu k).l "root") 3 (by omega)
  rw [o2] at e1
  rw [countBelow_set_other s.g "mcov" "mroot" (by decide)]
  have z : ¬ (0 = x) := by omega
  simp only [z, ite_false, Nat.add_zero] at e1
  have e : ∀ x, 1 ≤ x → (heldV (s.cpu k)).count x =
      (heldV { pc := 162 + 1, id := (s.cpu k).id,
               l := upd (s.cpu k).l "_" (s.g "mroot" ((s.cpu k).l "m")) }).count x +
      (if (s.cpu k).l "root" = x then 1 else 0) := by
    heq0 hp
  have := e x hx
  omega
· intro c _ ho'
  simp [own] at ho'
· intro m' hm hr'
  rw [hr] at hr'
  by_cases e : m' = (s.cpu k).l "m"
  · simp only [e, ite_true] at hr'; exact absurd hr' rnz
  · simp only [e, ite_false] at hr'
    obtain ⟨c, hc, e'⟩ := h.leak m' hm hr'
    exact .inr ⟨c, fun e2 => e (by rw [← e', e2]), hc, e'⟩''')

custom(163)('''
step_simp hp prog_eq
have hk0 := h.cpu k
have a1 := hk0.a1 (by omega)
have a4 := hk0.a4 (by omega)
have a4f := hk0.a4f (by omega)
have a5 := hk0.a5 hp
have rnz := hk0.rnz (by omega)
have anz := hk0.atnz (by omega)
have m6 := hk0.m6 (by omega)
have hnown : ¬ own (s.cpu k) := by simp [own, hp]
have hs : ∀ w', w' ≠ "mcov" → ∀ j,
    (s.g.set "mcov" ((s.cpu k).l "m") ((s.cpu k).l "at")) w' j = s.g w' j :=
  fun w' hw' j => by simp [Store.set_def, hw']
have hr : ∀ j, (s.g.set "mcov" ((s.cpu k).l "m") ((s.cpu k).l "at")) "mcov" j =
    if j = (s.cpu k).l "m" then (s.cpu k).l "at" else s.g "mcov" j := fun j => by simp [Store.set_def]
refine Inv.tabw h k _ "mcov" _ _ (Or.inr (Or.inl rfl)) rfl (by simp [heldP, hp])
  (Or.inr (Or.inr (by rw [a5.1]; exact rnz))) ?_ ?_ ?_ ?_ ?_
· ecl hp
· exact
    { z := by rw [hs "mroot" (by decide)]; exact h.tab.z
      dead := fun m hm => by
        rw [hs "mstate" (by decide)] at hm
        rw [hr, hs "mroot" (by decide)]
        have e : m ≠ (s.cpu k).l "m" := fun e => rnz (by rw [← a5.1, ← e]; exact (h.tab.dead m hm).1)
        simp only [e, ite_false]; exact h.tab.dead m hm
      cr := fun m hm => by
        rw [hr] at hm
        rw [hs "mroot" (by decide)]
        by_cases e : m = (s.cpu k).l "m"
        · rw [e, a5.1]; exact rnz
        · simp only [e, ite_false] at hm; exact h.tab.cr m hm
      rm := fun m => by rw [hs "mroot" (by decide), hs "vmnt" (by decide)]; exact h.tab.rm m
      fl := fun m hm => by
        rw [hr] at hm ⊢
        rw [hs "vcovd" (by decide)]
        by_cases e : m = (s.cpu k).l "m"
        · simp only [e, ite_true]; exact a4f
        · simp only [e, ite_false] at hm ⊢; exact h.tab.fl m hm
      uq := fun m1 m2 he hm => by
        rw [hr] at hm
        rw [hr, hr] at he
        by_cases e1 : m1 = (s.cpu k).l "m"
        · by_cases e2 : m2 = (s.cpu k).l "m"
          · rw [e1, e2]
          · simp only [e1, e2, ite_true, ite_false] at he; exact absurd he.symm (a4 m2)
        · by_cases e2 : m2 = (s.cpu k).l "m"
          · simp only [e1, e2, ite_true, ite_false] at he; exact absurd he (a4 m1)
          · simp only [e1, e2, ite_false] at he hm; exact h.tab.uq m1 m2 he hm
      flat := fun m m2 hm => by
        rw [hr] at hm ⊢
        rw [hs "mroot" (by decide)]
        by_cases e : m = (s.cpu k).l "m"
        · simp only [e, ite_true]; exact a1 m2
        · simp only [e, ite_false] at hm ⊢; exact h.tab.flat m m2 hm }
· intro x hx
  have e1 := countBelow_set s.g "mcov" x ((s.cpu k).l "m") ((s.cpu k).l "at") 3 (by omega)
  rw [a5.2] at e1
  rw [countBelow_set_other s.g "mroot" "mcov" (by decide)]
  have z : ¬ (0 = x) := by omega
  simp only [z, ite_false, Nat.add_zero] at e1
  have e : ∀ x, 1 ≤ x → (heldV (s.cpu k)).count x =
      (heldV { pc := 163 + 1, id := (s.cpu k).id,
               l := upd (s.cpu k).l "_" (s.g "mcov" ((s.cpu k).l "m")) }).count x +
      (if (s.cpu k).l "at" = x then 1 else 0) := by
    heq0 hp
  have := e x hx
  omega
· intro c _ ho'
  simp [own] at ho'
· intro m' hm hr'
  rw [hs "mroot" (by decide)] at hr'
  obtain ⟨c, hc, e'⟩ := h.leak m' hm hr'
  exact .inr ⟨c, fun e2 => hnown (e2 ▸ hc), hc, e'⟩''')

# mount_remove's unpublication: covered, the flag, the root.
custom(209)('''
step_simp hp prog_eq
have hk0 := h.cpu k
have r2 := hk0.r2 (by omega)
have r4 := hk0.r4 (by omega)
have cnz := hk0.cnz (by simp [hp])
have rv := hk0.rv (by omega)
have mb := hk0.mb (by omega)
have hnown : ¬ own (s.cpu k) := by simp [own, hp]
have hs : ∀ w', w' ≠ "mcov" → ∀ j, (s.g.set "mcov" ((s.cpu k).l "m") 0) w' j = s.g w' j :=
  fun w' hw' j => by simp [Store.set_def, hw']
have hr : ∀ j, (s.g.set "mcov" ((s.cpu k).l "m") 0) "mcov" j =
    if j = (s.cpu k).l "m" then 0 else s.g "mcov" j := fun j => by simp [Store.set_def]
refine Inv.tabw h k _ "mcov" _ _ (Or.inr (Or.inl rfl)) rfl (by simp [heldP, hp])
  (Or.inr (Or.inr (by rw [r2]; exact rv))) ?_ ?_ ?_ ?_ ?_
· kfacts
  cut_clauses [hp, upd_apply, Store.set_def, heldP, testP, meP, selfP, lpP, own, Nat.reduceAdd, Nat.reduceMul,
    String.reduceEq] <;>
    (first | assumption | omega | (simp_all; done) | skip)
  · intro m2
    by_cases e : m2 = (s.cpu k).l "m"
    · simp only [e, ite_true]; exact fun e2 => cnz e2.symm
    · simp only [e, ite_false]
      intro e2
      exact e (h.tab.uq m2 _ (by rw [e2, r4]) (by rw [e2]; exact cnz))
· exact
    { z := by rw [hs "mroot" (by decide)]; exact h.tab.z
      dead := fun m hm => by
        rw [hs "mstate" (by decide)] at hm
        rw [hr, hs "mroot" (by decide)]
        by_cases e : m = (s.cpu k).l "m"
        · simp only [e, ite_true, and_true]; exact e ▸ (h.tab.dead m hm).1
        · simp only [e, ite_false]; exact h.tab.dead m hm
      cr := fun m hm => by
        rw [hr] at hm
        rw [hs "mroot" (by decide)]
        by_cases e : m = (s.cpu k).l "m"
        · simp only [e, ite_true] at hm; exact absurd rfl hm
        · simp only [e, ite_false] at hm; exact h.tab.cr m hm
      rm := fun m => by rw [hs "mroot" (by decide), hs "vmnt" (by decide)]; exact h.tab.rm m
      fl := fun m hm => by
        rw [hr] at hm ⊢
        rw [hs "vcovd" (by decide)]
        by_cases e : m = (s.cpu k).l "m"
        · simp only [e, ite_true] at hm; exact absurd rfl hm
        · simp only [e, ite_false] at hm ⊢; exact h.tab.fl m hm
      uq := fun m1 m2 he hm => by
        rw [hr] at hm
        rw [hr, hr] at he
        by_cases e1 : m1 = (s.cpu k).l "m"
        · simp only [e1, ite_true] at hm; exact absurd rfl hm
        · by_cases e2 : m2 = (s.cpu k).l "m"
          · simp only [e1, e2, ite_true, ite_false] at he hm; exact absurd he hm
          · simp only [e1, e2, ite_false] at he hm; exact h.tab.uq m1 m2 he hm
      flat := fun m m2 hm => by
        rw [hr] at hm ⊢
        rw [hs "mroot" (by decide)]
        by_cases e : m = (s.cpu k).l "m"
        · simp only [e, ite_true] at hm; exact absurd rfl hm
        · simp only [e, ite_false] at hm ⊢; exact h.tab.flat m m2 hm }
· intro x hx
  have e1 := countBelow_set s.g "mcov" x ((s.cpu k).l "m") 0 3 mb
  rw [r4] at e1
  rw [countBelow_set_other s.g "mroot" "mcov" (by decide)]
  have z : ¬ (0 = x) := by omega
  simp only [z, ite_false, Nat.add_zero] at e1
  have e : ∀ x, 1 ≤ x → (heldV (s.cpu k)).count x + (if (s.cpu k).l "c" = x then 1 else 0) =
      (heldV { pc := 209 + 1, id := (s.cpu k).id,
               l := upd (s.cpu k).l "_" (s.g "mcov" ((s.cpu k).l "m")) }).count x := by
    heq0 hp
  have := e x hx
  omega
· intro c _ ho'
  simp [own] at ho'
· intro m' hm hr'
  rw [hs "mroot" (by decide)] at hr'
  obtain ⟨c, hc, e'⟩ := h.leak m' hm hr'
  exact .inr ⟨c, fun e2 => hnown (e2 ▸ hc), hc, e'⟩''')

custom(210)('''
step_simp hp prog_eq
have hk0 := h.cpu k
have r5 := hk0.r5 hp
have hnown : ¬ own (s.cpu k) := by simp [own, hp]
have hs : ∀ w', w' ≠ "vcovd" → ∀ j, (s.g.set "vcovd" ((s.cpu k).l "c") 0) w' j = s.g w' j :=
  fun w' hw' j => by simp [Store.set_def, hw']
refine Inv.tabw h k _ "vcovd" _ _ (Or.inr (Or.inr rfl)) rfl (by simp [heldP, hp]) (Or.inl rfl) ?_ ?_ ?_
  (h.ox_mono k _ ?_) (fun m hm hr => h.leak_mono k _ (g' := s.g) (fun _ => rfl) (fun _ => rfl) ?_ m hm
    (by rw [← hs "mroot" (by decide) m]; exact hr))
· ecl hp
· exact
    { z := by rw [hs "mroot" (by decide)]; exact h.tab.z
      dead := fun m => by rw [hs "mstate" (by decide), hs "mroot" (by decide), hs "mcov" (by decide)]; exact h.tab.dead m
      cr := fun m => by rw [hs "mcov" (by decide), hs "mroot" (by decide)]; exact h.tab.cr m
      rm := fun m => by rw [hs "mroot" (by decide), hs "vmnt" (by decide)]; exact h.tab.rm m
      fl := fun m hm => by
        rw [hs "mcov" (by decide)] at hm ⊢
        have e : s.g "mcov" m ≠ (s.cpu k).l "c" := r5 m
        simpa [Store.set_def, e] using h.tab.fl m hm
      uq := fun m1 m2 => by rw [hs "mcov" (by decide)]; exact h.tab.uq m1 m2
      flat := fun m m2 => by rw [hs "mroot" (by decide), hs "mcov" (by decide)]; exact h.tab.flat m m2 }
· intro x hx
  rw [countBelow_set_other s.g "mroot" "vcovd" (by decide), countBelow_set_other s.g "mcov" "vcovd" (by decide)]
  have e : ∀ x, 1 ≤ x → (heldV (s.cpu k)).count x =
      (heldV { pc := 210 + 1, id := (s.cpu k).id,
               l := upd (s.cpu k).l "_" (s.g "vcovd" ((s.cpu k).l "c")) }).count x := by
    heq0 hp
  have := e x hx
  omega
· eown hp
· eown hp''')

custom(211)('''
step_simp hp prog_eq
have hk0 := h.cpu k
have r2 := hk0.r2 (by omega)
have r7 := hk0.r7 (by omega)
have rv := hk0.rv (by omega)
have mb := hk0.mb (by omega)
have hnown : ¬ own (s.cpu k) := by simp [own, hp]
have hms : s.g "mstate" ((s.cpu k).l "m") ≠ 0 := fun e => rv (by rw [← r2]; exact (h.tab.dead _ e).1)
have hs : ∀ w', w' ≠ "mroot" → ∀ j, (s.g.set "mroot" ((s.cpu k).l "m") 0) w' j = s.g w' j :=
  fun w' hw' j => by simp [Store.set_def, hw']
have hr : ∀ j, (s.g.set "mroot" ((s.cpu k).l "m") 0) "mroot" j =
    if j = (s.cpu k).l "m" then 0 else s.g "mroot" j := fun j => by simp [Store.set_def]
refine Inv.tabw h k _ "mroot" _ _ (Or.inl rfl) rfl (by simp [heldP, hp])
  (Or.inr (Or.inr (by rw [r2]; exact rv))) ?_ ?_ ?_ ?_ ?_
· ecl hp
· exact
    { z := by
        rw [hr]
        by_cases e : 0 = (s.cpu k).l "m"
        · simp only [e, ite_true]
        · simp only [e, ite_false]; exact h.tab.z
      dead := fun m hm => by
        rw [hs "mstate" (by decide)] at hm
        rw [hr, hs "mcov" (by decide)]
        by_cases e : m = (s.cpu k).l "m"
        · simp only [e, ite_true, true_and]; exact e ▸ (h.tab.dead m hm).2
        · simp only [e, ite_false]; exact h.tab.dead m hm
      cr := fun m hm => by
        rw [hs "mcov" (by decide)] at hm
        rw [hr]
        have e : m ≠ (s.cpu k).l "m" := fun e => hm (e ▸ r7)
        simp only [e, ite_false]; exact h.tab.cr m hm
      rm := fun m hm => by
        rw [hr] at hm ⊢
        rw [hs "vmnt" (by decide)]
        by_cases e : m = (s.cpu k).l "m"
        · simp only [e, ite_true] at hm; exact absurd rfl hm
        · simp only [e, ite_false] at hm ⊢; exact h.tab.rm m hm
      fl := fun m => by rw [hs "mcov" (by decide), hs "vcovd" (by decide)]; exact h.tab.fl m
      uq := fun m1 m2 => by rw [hs "mcov" (by decide)]; exact h.tab.uq m1 m2
      flat := fun m m2 hm => by
        rw [hs "mcov" (by decide)] at hm ⊢
        rw [hr]
        by_cases e : m2 = (s.cpu k).l "m"
        · simp only [e, ite_true]; exact fun e2 => hm e2.symm
        · simp only [e, ite_false]; exact h.tab.flat m m2 hm }
· intro x hx
  have e1 := countBelow_set s.g "mroot" x ((s.cpu k).l "m") 0 3 mb
  rw [r2] at e1
  rw [countBelow_set_other s.g "mcov" "mroot" (by decide)]
  have z : ¬ (0 = x) := by omega
  simp only [z, ite_false, Nat.add_zero] at e1
  have e : ∀ x, 1 ≤ x → (heldV (s.cpu k)).count x + (if (s.cpu k).l "root" = x then 1 else 0) =
      (heldV { pc := 211 + 1, id := (s.cpu k).id,
               l := upd (s.cpu k).l "_" (s.g "mroot" ((s.cpu k).l "m")) }).count x := by
    heq0 hp
  have := e x hx
  omega
· intro c hck _ ho' e
  have := ((h.cpu c).ownW ho').2.1
  simp only [upd_apply, String.reduceEq, ite_false] at e
  rw [← e, r2] at this
  exact rv this
· intro m' hm hr'
  rw [hr] at hr'
  by_cases e : m' = (s.cpu k).l "m"
  · exact .inl ⟨by simp [own], by simp [upd_apply, e]⟩
  · simp only [e, ite_false] at hr'
    obtain ⟨c, hc, e'⟩ := h.leak m' hm hr'
    exact .inr ⟨c, fun e2 => hnown (e2 ▸ hc), hc, e'⟩''')
