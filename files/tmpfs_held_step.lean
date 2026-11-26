-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_held_inv
import model.Cut

/-!
# files/tmpfs_held_step.lean

How files/tmpfs_held_inv.lean's invariant crosses a step, once for
every instruction: the lemma and the tactics that the windows
(files/tmpfs_held_w1.lean to tmpfs_held_w4.lean) use at each pc
(PLAN.md, x-tmpfs-held-emit; HACKING.md, recipe 17).

`Inv.of_step` is the whole frame. The stepping CPU `k` becomes `c'`
and memory `g'`. Every clause over a node or the mount is an
equation over sums, and a sum moves by what `k` held and holds
(`cpuSum_upd`): the goal at a node `x` is its clauses of the new
memory with each sum a number that differs from the old sum by
`k`'s two values. A step that leaves a kind's words and `k`'s roles
of that kind alone leaves its clauses (`nd_keep`, `cnt_keep`,
`sole_keep`).

Of the other CPUs what is asked is what each keeps of words it
alone holds still (`GlobOK`). A step that writes none of those
words hands them back (`GlobOK.same`); one that writes one is one
of six kinds, and each kind has its lemma (`fr_owner`, `fr_names`,
`fr_vcnt`, `fr_held`, `fr_mst`, `fr_nlive`), which asks of the
writer `k` only its standing: that it holds the lock in question,
or has something of the mount that is counted (`standing`: a
reference to a vnode in a hand, a release in flight, a hand-out
midway, or the mount to itself). The other CPU's fact then stands
because the two cannot be so at once: two holders of one lock
(`excl_N`, `excl_M`); a CPU with the mount to itself and another
with anything counted (`alone_excl`: the sums say every reference
to the root and every use counted in `held` is the first one's);
busy's answer and another with anything counted (`quietA_excl`).
That is the whole of "quiet", and the only place two CPUs are
looked at together.
-/

set_option warningAsError true
-- The step closers carry one broad simp set for every pc (HACKING.md, "Rules that follow").
set_option linter.unusedSimpArgs false

namespace Files.TmpfsHeld
open Model

variable {n : Nat} {s : Sys n}

/-! ## A CPU's own facts across a change of memory -/

/-- A CPU's facts of its own words stand in a memory that has those
words as they were. -/
theorem GlobOK.frame {g g' : Store} {c : Cpu} (h : GlobOK g c)
    (hcur : g' "current" c.id = g "current" c.id)
    (hN : holdsN c → g' "owner" 0 = g "owner" 0)
    (hM : holdsM c → g' "owner" 1 = g "owner" 1)
    (hnm : c.pc = 78 ∨ c.pc = 79 ∨ c.pc = 103 ∨ c.pc = 104 → g' "names" (c.l "x") = g "names" (c.l "x"))
    (hzs : c.l "lk" ≠ 0 ∧ c.l "got" = 0 ∧ c.l "c" = 0 ∧ (c.pc = 194 ∨ c.pc = 195 ∨ c.pc = 201 ∨ (213 ≤ c.pc ∧ c.pc ≤ 216)) →
      g' "vcnt" (c.l "n") = g "vcnt" (c.l "n"))
    (hzs2 : c.l "lk" ≠ 0 ∧ c.l "sn" = 0 ∧ (c.pc = 197 ∨ c.pc = 200) → g' "vcnt" (c.l "n") = g "vcnt" (c.l "n"))
    (hms : ((c.pc = 58 ∨ c.pc = 59 ∨ c.pc = 142) ∧ c.l "ms" = 1) ∨ (143 ≤ c.pc ∧ c.pc ≤ 160) →
      g' "mst" 0 = g "mst" 0)
    (hqH : c.pc = 153 ∧ c.l "h" = 1 → g' "held" 0 = g "held" 0)
    (hqA : (154 ≤ c.pc ∧ c.pc ≤ 160) ∧ c.l "h" = 1 ∧ c.l "r" = 2 →
      g' "held" 0 = g "held" 0 ∧ g' "vcnt" 1 = g "vcnt" 1)
    (hal : spec c = 1 → g' "held" 0 = g "held" 0 ∧ g' "vcnt" 1 = g "vcnt" 1)
    (htd : (15 ≤ c.pc ∧ c.pc ≤ 26) ∨ (c.pc = 32 ∧ c.l "ok" = 0) ∨ c.pc = 33 → ∀ y, g' "nlive" y = g "nlive" y)
    (htn : (19 ≤ c.pc ∧ c.pc ≤ 22) → g' "names" (c.l "x") = g "names" (c.l "x")) : GlobOK g' c where
  cur := fun hp => by rw [hcur]; exact h.cur hp
  hN := fun hh => by rw [hN hh]; exact h.hN hh
  hM := fun hh => by rw [hM hh]; exact h.hM hh
  nmS := fun hh => by rw [hnm hh]; exact h.nmS hh
  zs := fun hh => by rw [hzs hh]; exact h.zs hh
  zs2 := fun hh => by rw [hzs2 hh]; exact h.zs2 hh
  msON := fun hh => by rw [hms hh]; exact h.msON hh
  qH := fun hh => by rw [hqH hh]; exact h.qH hh
  qA := fun hh => by rw [(hqA hh).1, (hqA hh).2]; exact h.qA hh
  alV := fun hh => by rw [(hal hh).2]; exact h.alV hh
  alH0 := fun hh => by rw [(hal hh).2, (hal hh).1]; exact h.alH0 hh
  alH1 := fun hh => by rw [(hal hh).2, (hal hh).1]; exact h.alH1 hh
  tdDone := fun hh y hy hy2 => by rw [htd (Or.inl hh) y]; exact h.tdDone hh y hy hy2
  tdCur := fun hh => by rw [htd (Or.inl (by omega))]; exact h.tdCur hh
  tdN := fun hh => by rw [htn hh]; exact h.tdN hh
  tdL := fun hh => by rw [htd (Or.inl (by omega))]; exact h.tdL hh
  mk0 := fun hh => by rw [htd (Or.inr hh)]; exact h.mk0 hh

/-- A memory that differs in none of the words a CPU keeps. -/
theorem GlobOK.same {g g' : Store} {c : Cpu} (h : GlobOK g c)
    (hw : ∀ i, g' "current" i = g "current" i ∧ g' "owner" i = g "owner" i ∧
      g' "names" i = g "names" i ∧ g' "vcnt" i = g "vcnt" i ∧ g' "mst" i = g "mst" i ∧
      g' "held" i = g "held" i ∧ g' "nlive" i = g "nlive" i) : GlobOK g' c :=
  h.frame (hw _).1 (fun _ => (hw _).2.1) (fun _ => (hw _).2.1) (fun _ => (hw _).2.2.1)
    (fun _ => (hw _).2.2.2.1) (fun _ => (hw _).2.2.2.1) (fun _ => (hw _).2.2.2.2.1)
    (fun _ => (hw _).2.2.2.2.2.1) (fun _ => ⟨(hw _).2.2.2.2.2.1, (hw _).2.2.2.1⟩)
    (fun _ => ⟨(hw _).2.2.2.2.2.1, (hw _).2.2.2.1⟩) (fun _ y => (hw y).2.2.2.2.2.2)
    (fun _ => (hw _).2.2.1)

/-! ## The frame -/

/-- The invariant across a step of CPU `k` to `c'` and `g'`. -/
theorem Inv.of_step (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hid : c'.id = (s.cpu k).id)
    (hloc : LocOK c') (hglob : GlobOK g' c')
    (hfr : ∀ c, c ≠ k → GlobOK g' (s.cpu c))
    (hnd : ∀ x, 1 ≤ x → ∀ V O W,
      V + heldV (s.cpu k) x = sumR s heldV x + heldV c' x →
      O + ownH (s.cpu k) x = sumR s ownH x + ownH c' x →
      W + win (s.cpu k) x = sumR s win x + win c' x →
      NodeOK g' x V O W)
    (hnl1 : ∀ x, g' "nlive" x ≤ 1)
    (hcount : ∀ R M, R + rel (s.cpu k) = cpuSum s.cpu rel + rel c' →
      M + mid (s.cpu k) = cpuSum s.cpu mid + mid c' → g' "held" 0 = inUse g' + R + M)
    (hsole : ∀ SP, SP + spec (s.cpu k) = cpuSum s.cpu spec + spec c' →
      (g' "mst" 0 = 0 ∨ g' "mst" 0 = 1 → SP = 0) ∧ (g' "mst" 0 = 2 ∨ g' "mst" 0 = 3 → SP = 1))
    (hmstB : g' "mst" 0 ≤ 3)
    (hnone : g' "mst" 0 = 0 → g' "held" 0 = 0 ∧ ∀ x, 1 ≤ x → x ≤ NV → g' "nlive" x = 0) :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } where
  ids := fun c => by
    by_cases e : c = k
    · subst e; simp [upd_same, hid, h.ids]
    · simp [upd_ne _ _ _ _ e, h.ids]
  loc := fun c => by
    by_cases e : c = k
    · subst e; simpa [upd_same] using hloc
    · simpa [upd_ne _ _ _ _ e] using h.loc c
  glob := fun c => by
    by_cases e : c = k
    · subst e; simpa [upd_same] using hglob
    · simpa [upd_ne _ _ _ _ e] using hfr c e
  nd := fun x hx => hnd x hx _ _ _
    (cpuSum_upd s.cpu k c' (fun c => heldV c x)) (cpuSum_upd s.cpu k c' (fun c => ownH c x))
    (cpuSum_upd s.cpu k c' (fun c => win c x))
  nl1 := hnl1
  count := hcount _ _ (cpuSum_upd s.cpu k c' rel) (cpuSum_upd s.cpu k c' mid)
  sole0 := (hsole _ (cpuSum_upd s.cpu k c' spec)).1
  sole1 := (hsole _ (cpuSum_upd s.cpu k c' spec)).2
  mstB := hmstB
  none := hnone

/-- A step that writes none of a node's words and changes none of
`k`'s roles of a node keeps every node's clauses. -/
theorem nd_keep (h : Inv s) {k : Fin n} {c' : Cpu} {g' : Store}
    (hw : ∀ i, g' "vcnt" i = s.g "vcnt" i ∧ g' "ocnt" i = s.g "ocnt" i ∧
      g' "nlive" i = s.g "nlive" i ∧ g' "names" i = s.g "names" i ∧ g' "mst" i = s.g "mst" i)
    (hr : ∀ x, 1 ≤ x → heldV c' x = heldV (s.cpu k) x ∧ ownH c' x = ownH (s.cpu k) x ∧
      win c' x = win (s.cpu k) x) :
    ∀ x, 1 ≤ x → ∀ V O W,
      V + heldV (s.cpu k) x = sumR s heldV x + heldV c' x →
      O + ownH (s.cpu k) x = sumR s ownH x + ownH c' x →
      W + win (s.cpu k) x = sumR s win x + win c' x →
      NodeOK g' x V O W := by
  intro x hx V O W e1 e2 e3
  obtain ⟨r1, r2, r3⟩ := hr x hx
  obtain rfl : V = sumR s heldV x := by omega
  obtain rfl : O = sumR s ownH x := by omega
  obtain rfl : W = sumR s win x := by omega
  have o := h.nd x hx
  constructor
  · rw [(hw x).1, (hw 0).2.2.2.2]; exact o.vref0
  · rw [(hw x).1, (hw 0).2.2.2.2]; exact o.vref1
  · rw [(hw x).1, (hw x).2.1, (hw x).2.2.2.1]; exact o.unit0
  · rw [(hw x).1, (hw x).2.1, (hw x).2.2.2.1]; exact o.unit1
  · rw [(hw x).2.1, (hw x).2.2.1]; exact o.live0
  · rw [(hw x).2.1, (hw x).2.2.1]; exact o.live1

/-- A store to another word leaves the count of nodes in use alone. -/
theorem inUse_set (g : Store) (w : String) (i u : Nat) (hw : w ≠ "vcnt") :
    inUse (g.set w i u) = inUse g := by
  have : ¬ ("vcnt" = w) := fun e => hw e.symm
  simp [inUse, Store.set_def, this]

/-- A store to a vnode's count moves it by the old and the new
value. -/
theorem inUse_upd (g : Store) (j u : Nat) (h1 : 1 ≤ j) (h2 : j ≤ NV) :
    inUse (g.set "vcnt" j u) + nz (g "vcnt" j) = inUse g + nz u := by
  have : j = 1 ∨ j = 2 ∨ j = 3 := by simp only [NV] at h2; omega
  rcases this with e | e | e <;> subst e <;> simp [inUse, Store.set_def] <;> omega

/-- A vnode with a count is in use. -/
theorem inUse_pos (g : Store) (j : Nat) (h1 : 1 ≤ j) (h2 : j ≤ NV) (hv : g "vcnt" j ≠ 0) :
    1 ≤ inUse g := by
  have : j = 1 ∨ j = 2 ∨ j = 3 := by simp only [NV] at h2; omega
  have a1 := nz_spec (g "vcnt" 1); have a2 := nz_spec (g "vcnt" 2); have a3 := nz_spec (g "vcnt" 3)
  unfold inUse
  rcases this with e | e | e <;> subst e <;> omega

/-- Two vnodes with a count are two in use. -/
theorem inUse_two (g : Store) (i j : Nat) (hij : i ≠ j) (h1 : 1 ≤ i) (h2 : i ≤ NV) (h3 : 1 ≤ j)
    (h4 : j ≤ NV) (hi : g "vcnt" i ≠ 0) (hj : g "vcnt" j ≠ 0) : 2 ≤ inUse g := by
  have ei : i = 1 ∨ i = 2 ∨ i = 3 := by simp only [NV] at h2; omega
  have ej : j = 1 ∨ j = 2 ∨ j = 3 := by simp only [NV] at h4; omega
  have a1 := nz_spec (g "vcnt" 1); have a2 := nz_spec (g "vcnt" 2); have a3 := nz_spec (g "vcnt" 3)
  unfold inUse
  rcases ei with e | e | e <;> rcases ej with e' | e' | e' <;> subst e <;> subst e' <;> omega

/-- The nodes in use are at least the root, if it is. -/
theorem inUse_root (g : Store) : nz (g "vcnt" 1) ≤ inUse g := by
  unfold inUse; omega

/-- A step that writes neither `held` nor a vnode's count and leaves
`k` neither in a release nor midway keeps the count. -/
theorem cnt_keep (h : Inv s) {k : Fin n} {c' : Cpu} {g' : Store}
    (hw : ∀ i, g' "vcnt" i = s.g "vcnt" i ∧ g' "held" i = s.g "held" i)
    (hr : rel c' = rel (s.cpu k) ∧ mid c' = mid (s.cpu k)) :
    ∀ R M, R + rel (s.cpu k) = cpuSum s.cpu rel + rel c' →
      M + mid (s.cpu k) = cpuSum s.cpu mid + mid c' → g' "held" 0 = inUse g' + R + M := by
  intro R M e1 e2
  obtain rfl : R = cpuSum s.cpu rel := by omega
  obtain rfl : M = cpuSum s.cpu mid := by omega
  have : inUse g' = inUse s.g := by unfold inUse; rw [(hw 1).1, (hw 2).1, (hw 3).1]
  rw [(hw 0).2, this]; exact h.count

/-- A step that leaves the mount's state and whether `k` has the
mount to itself keeps `sole`. -/
theorem sole_keep (h : Inv s) {k : Fin n} {c' : Cpu} {g' : Store}
    (hw : g' "mst" 0 = s.g "mst" 0) (hr : spec c' = spec (s.cpu k)) :
    ∀ SP, SP + spec (s.cpu k) = cpuSum s.cpu spec + spec c' →
      (g' "mst" 0 = 0 ∨ g' "mst" 0 = 1 → SP = 0) ∧ (g' "mst" 0 = 2 ∨ g' "mst" 0 = 3 → SP = 1) := by
  intro SP e
  obtain rfl : SP = cpuSum s.cpu spec := by omega
  rw [hw]; exact ⟨h.sole0, h.sole1⟩

/-- A step that writes none of the mount's state, `held` and the
allocator's words keeps `none`. -/
theorem none_keep (h : Inv s) {g' : Store}
    (hw : ∀ i, g' "mst" i = s.g "mst" i ∧ g' "held" i = s.g "held" i ∧ g' "nlive" i = s.g "nlive" i) :
    g' "mst" 0 = 0 → g' "held" 0 = 0 ∧ ∀ x, 1 ≤ x → x ≤ NV → g' "nlive" x = 0 := by
  intro hm
  rw [(hw 0).1] at hm
  refine ⟨by rw [(hw 0).2.1]; exact (h.none hm).1, fun x h1 h2 => by rw [(hw x).2.2]; exact (h.none hm).2 x h1 h2⟩

/-! ## Sums -/

/-- Two CPUs have two ids. -/
theorem id_ne (h : Inv s) {c k : Fin n} (hck : c ≠ k) : (s.cpu c).id ≠ (s.cpu k).id := by
  rw [h.ids, h.ids]; exact fun e => hck (Fin.ext e)

/-- What one CPU has of a role is at most the sum. -/
theorem sum_ge (s : Sys n) (k : Fin n) (r : Cpu → Nat → Nat) (x : Nat) : r (s.cpu k) x ≤ sumR s r x :=
  cpuSum_ge s.cpu (fun c => r c x) k

/-- And what two have. -/
theorem sum_ge2 (s : Sys n) {c k : Fin n} (hck : c ≠ k) (r : Cpu → Nat → Nat) (x : Nat) :
    r (s.cpu c) x + r (s.cpu k) x ≤ sumR s r x :=
  cpuSum_ge2 s.cpu (fun c => r c x) hck

/-! ## Two CPUs -/

/-- One holder to the name lock. -/
theorem excl_N (h : Inv s) {c k : Fin n} (hck : c ≠ k) (h1 : holdsN (s.cpu c)) (h2 : holdsN (s.cpu k)) :
    False := by
  have := (h.glob c).hN h1; have := (h.glob k).hN h2; have := id_ne h hck; omega

/-- One holder to the mount lock. -/
theorem excl_M (h : Inv s) {c k : Fin n} (hck : c ≠ k) (h1 : holdsM (s.cpu c)) (h2 : holdsM (s.cpu k)) :
    False := by
  have := (h.glob c).hM h1; have := (h.glob k).hM h2; have := id_ne h hck; omega

/-- A hand-out that has taken the name lock holds it. -/
theorem holdsN_lk {c : Cpu} (h1 : c.l "lk" ≠ 0)
    (h2 : (194 ≤ c.pc ∧ c.pc ≤ 201) ∨ (212 ≤ c.pc ∧ c.pc ≤ 219)) : holdsN c := by
  unfold holdsN
  repeat (first | exact ⟨h1, h2⟩ | apply Or.inr)

/-- What a CPU has of the mount that is counted: a reference to a
vnode in a hand, a release in flight, a hand-out midway, or the
mount to itself. -/
def standing (c : Cpu) : Prop :=
  (∃ y, 1 ≤ y ∧ y ≤ NV ∧ 1 ≤ heldV c y) ∨ 1 ≤ rel c ∨ 1 ≤ mid c ∨ spec c = 1

/-- A CPU that has the mount to itself: the mount is being made or
torn down. -/
theorem alone_mst (h : Inv s) {j : Fin n} (hs : spec (s.cpu j) = 1) :
    s.g "mst" 0 = 2 ∨ s.g "mst" 0 = 3 := by
  have := cpuSum_ge s.cpu spec j
  have := h.sole0; have := h.mstB
  omega

/-- A CPU has the mount to itself: no other has anything of it that
is counted. -/
theorem alone_excl (h : Inv s) {j k : Fin n} (hjk : k ≠ j) (hs : spec (s.cpu j) = 1)
    (hb : standing (s.cpu k)) : False := by
  have hm := alone_mst h hs
  obtain ⟨aV, aH0, aH1⟩ : _ ∧ _ ∧ _ := ⟨(h.glob j).alV hs, (h.glob j).alH0 hs, (h.glob j).alH1 hs⟩
  have hc := h.count
  have n1 := h.nd 1 (Nat.le_refl 1)
  have v1 := n1.vref0 (by omega)
  have r1 := inUse_root s.g
  have z1 := nz_spec (s.g "vcnt" 1)
  have g2r := cpuSum_ge s.cpu rel j
  have g2m := cpuSum_ge s.cpu mid j
  rcases hb with ⟨y, hy1, hy2, hv⟩ | hr | hmd | hsp
  · have g2 := sum_ge2 s hjk heldV y
    by_cases e : y = 1
    · subst e; omega
    · have vy := (h.nd y hy1).vref0 (by omega)
      have gy := sum_ge s k heldV y
      have hyz : s.g "vcnt" y ≠ 0 := by omega
      by_cases e1 : s.g "vcnt" 1 = 0
      · have := inUse_pos s.g y hy1 hy2 hyz
        have := aH0 e1; omega
      · have := inUse_two s.g y 1 e hy1 hy2 (Nat.le_refl 1) (by decide) hyz e1
        have := aH1 e1; omega
  · have g2 := cpuSum_ge2 s.cpu rel hjk
    by_cases e1 : s.g "vcnt" 1 = 0
    · have := aH0 e1; omega
    · have := aH1 e1; omega
  · have g2 := cpuSum_ge2 s.cpu mid hjk
    by_cases e1 : s.g "vcnt" 1 = 0
    · have := aH0 e1; omega
    · have := aH1 e1; omega
  · have g2 := cpuSum_ge2 s.cpu spec hjk
    have := h.sole1 hm; omega

/-- From a not-busy answer to the record's unpublishing: no other CPU
has anything of the mount that is counted. -/
theorem quietA_excl (h : Inv s) {j k : Fin n} (hjk : k ≠ j)
    (hq : (154 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 160) ∧ (s.cpu j).l "h" = 1 ∧ (s.cpu j).l "r" = 2)
    (hb : standing (s.cpu k)) : False := by
  obtain ⟨qh, qv⟩ := (h.glob j).qA hq
  have hm := (h.glob j).msON (Or.inr (by omega))
  have hd := (h.loc j).umHd (by omega)
  have hj : 1 ≤ heldV (s.cpu j) 1 := by
    have e1 : (s.cpu j).pc ≠ 11 := by omega
    have e2 : (s.cpu j).pc ≠ 86 := by omega
    simp only [heldV, hd, e1, e2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    omega
  have hc := h.count
  have n1 := h.nd 1 (Nat.le_refl 1)
  have v1 := n1.vref1 ⟨rfl, hm⟩
  have r1 := inUse_root s.g
  have z1 := nz_spec (s.g "vcnt" 1)
  rcases hb with ⟨y, hy1, hy2, hv⟩ | hr | hmd | hsp
  · by_cases e : y = 1
    · subst e; have g2 := sum_ge2 s hjk heldV 1; omega
    · have vy := (h.nd y hy1).vref0 (by omega)
      have gy := sum_ge s k heldV y
      have := inUse_two s.g y 1 e hy1 hy2 (Nat.le_refl 1) (by decide) (by omega) (by omega)
      omega
  · have := cpuSum_ge s.cpu rel k; omega
  · have := cpuSum_ge s.cpu mid k; omega
  · have := cpuSum_ge s.cpu spec k; have := h.sole0 (Or.inr hm); omega

/-- A vnode in the first hand is counted. -/
theorem st_hd {c : Cpu} (hl : LocOK c) (h0 : c.l "hd" ≠ 0) (h1 : c.pc ≠ 11) (h2 : c.pc ≠ 86) :
    standing c := by
  refine Or.inl ⟨c.l "hd", by omega, hl.hdLe, ?_⟩
  simp only [heldV, h1, h2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
  omega

/-- A CPU inside an operation of the mount, or naming a node, or
handing out, or putting a storage reference, has a vnode in its
first hand. -/
theorem st_in {c : Cpu} (hl : LocOK c)
    (hp : (65 ≤ c.pc ∧ c.pc ≤ 85) ∨ (89 ≤ c.pc ∧ c.pc ≤ 173) ∨ (175 ≤ c.pc ∧ c.pc ≤ 187) ∨
      (190 ≤ c.pc ∧ c.pc ≤ 234) ∨ (265 ≤ c.pc ∧ c.pc ≤ 276)) : standing c := by
  have h0 : c.l "hd" ≠ 0 := by
    rcases hp with hp | hp | hp | hp | hp
    · exact hl.hdIn (by omega)
    · exact hl.hdIn (by omega)
    · exact hl.insHd (hl.insNZ hp)
    · exact hl.hoHd (hl.hoNZ hp)
    · exact hl.poHd (hl.poNZ hp)
  exact st_hd hl h0 (by omega) (by omega)

/-- A CPU in a release is counted. -/
theorem st_rel {c : Cpu} (hr : 1 ≤ rel c) : standing c := Or.inr (Or.inl hr)

/-- The CPU that has the mount to itself is counted. -/
theorem st_spec {c : Cpu} (hr : spec c = 1) : standing c := Or.inr (Or.inr (Or.inr hr))

/-- A storage reference in a hand is in the hand of a CPU that has
something of the mount that is counted. -/
theorem own_standing {c : Cpu} (hl : LocOK c) {y : Nat} (hy : 1 ≤ y) (ho : 1 ≤ ownH c y) : standing c := by
  simp only [ownH] at ho
  iterate 8 (
    split at ho
    next =>
      first
      | exact st_in hl (by omega)
      | exact st_hd hl (hl.hoHd (by omega)) (by have := hl.hoZ; omega) (by have := hl.hoZ; omega)
      | exact st_hd hl (hl.poHd (by omega)) (by have := hl.poZ; omega) (by have := hl.poZ; omega)
      | (apply st_rel; unfold rel; split; omega; omega)
      | (apply st_spec; unfold spec; split; rfl; omega)
      | (apply st_spec; have := hl.umNZ; unfold spec; split; rfl; omega))
  exfalso; omega

/-- A storage node's window is a CPU's that has something of the
mount that is counted. -/
theorem win_standing {c : Cpu} (hl : LocOK c) {y : Nat} (ho : 1 ≤ win c y) : standing c := by
  simp only [win] at ho
  iterate 5 (
    split at ho
    next =>
      first
      | exact st_in hl (by omega)
      | (apply st_rel; unfold rel; split; omega; omega)
      | (apply st_spec; unfold spec; split; rfl; omega)
      | (by_cases e : c.pc = 22
         (apply st_spec; have := hl.umNZ; unfold spec; split; rfl; omega)
         exact st_in hl (by omega)))
  exfalso; omega

theorem sum_map_single {n : Nat} (f : Fin n → Nat) (k : Fin n) (hz : ∀ c, c ≠ k → f c = 0) :
    ∀ (L : List (Fin n)), L.Nodup → (L.map f).sum = if k ∈ L then f k else 0
  | [], _ => by simp
  | a :: L, hnd => by
    have ih := sum_map_single f k hz L (List.nodup_cons.1 hnd).2
    have hna := (List.nodup_cons.1 hnd).1
    by_cases hak : a = k
    · subst hak
      simp only [List.map_cons, List.sum_cons, List.mem_cons, true_or, ite_true, ih, hna, ite_false]
      omega
    · have hmem : (k ∈ a :: L) ↔ (k ∈ L) := by
        simp only [List.mem_cons]; exact ⟨fun h => h.resolve_left (fun e => hak e.symm), Or.inr⟩
      simp only [List.map_cons, List.sum_cons, hz a hak, ih, hmem, Nat.zero_add]

/-- A sum whose other terms are zero is the one term. -/
theorem cpuSum_single {n : Nat} (cpu : Fin n → Cpu) (r : Cpu → Nat) (k : Fin n)
    (hz : ∀ c, c ≠ k → r (cpu c) = 0) : cpuSum cpu r = r (cpu k) := by
  have := sum_map_single (fun c => r (cpu c)) k hz (List.finRange n) (List.nodup_finRange n)
  simpa [cpuSum] using this

/-- A CPU has the mount to itself: every storage reference in a hand
is in its own. -/
theorem alone_own (h : Inv s) {j : Fin n} (hs : spec (s.cpu j) = 1) {y : Nat} (hy : 1 ≤ y) :
    sumR s ownH y = ownH (s.cpu j) y :=
  cpuSum_single s.cpu (fun c => ownH c y) j (fun c hc => by
    by_cases e : ownH (s.cpu c) y = 0
    · exact e
    · exact (alone_excl h hc hs (own_standing (h.loc c) hy (by omega))).elim)

/-- And every window is its own. -/
theorem alone_win (h : Inv s) {j : Fin n} (hs : spec (s.cpu j) = 1) (y : Nat) :
    sumR s win y = win (s.cpu j) y :=
  cpuSum_single s.cpu (fun c => win c y) j (fun c hc => by
    by_cases e : win (s.cpu c) y = 0
    · exact e
    · exact (alone_excl h hc hs (win_standing (h.loc c) (y := y) (by omega))).elim)

/-- A CPU has the mount to itself and holds no reference to the
root's vnode, is in no release and not midway: no vnode is in use. -/
theorem alone_vz (h : Inv s) {j : Fin n} (hs : spec (s.cpu j) = 1) (hv : heldV (s.cpu j) 1 = 0)
    (hr : rel (s.cpu j) = 0) (hm : mid (s.cpu j) = 0) : ∀ y, 1 ≤ y → y ≤ NV → s.g "vcnt" y = 0 := by
  intro y hy1 hy2
  have a1 := (h.glob j).alV hs
  have a2 := (h.glob j).alH0 hs (by omega)
  have := h.count
  by_cases e : s.g "vcnt" y = 0
  · exact e
  · have := inUse_pos s.g y hy1 hy2 e; omega

/-- A CPU that has something of the mount that is counted: there is
a mount. -/
theorem mst_nz (h : Inv s) {k : Fin n} (hb : standing (s.cpu k)) : s.g "mst" 0 ≠ 0 := by
  intro hm
  have h0 := (h.none hm).1
  have hc := h.count
  rcases hb with ⟨y, hy1, hy2, hv⟩ | hr | hmd | hsp
  · have o := h.nd y hy1
    have := sum_ge s k heldV y
    have := o.vref0 (by omega)
    have := inUse_pos s.g y hy1 hy2 (by omega)
    omega
  · have := cpuSum_ge s.cpu rel k; omega
  · have := cpuSum_ge s.cpu mid k; omega
  · have := alone_mst h hsp; omega

/-- The CPU that has the mount to itself holds references to the
root's vnode only. -/
theorem alone_pv (h : Inv s) {j : Fin n} (hs : spec (s.cpu j) = 1) {y : Nat} (hy1 : 1 ≤ y) (hy2 : y ≤ NV)
    (hv : 1 ≤ heldV (s.cpu j) y) : y = 1 := by
  by_cases e : y = 1
  · exact e
  · exfalso
    have hm := alone_mst h hs
    have o := h.nd y hy1
    have := sum_ge s j heldV y
    have vy := o.vref0 (by omega)
    have hc := h.count
    have := cpuSum_ge s.cpu rel j
    have := cpuSum_ge s.cpu mid j
    by_cases e1 : s.g "vcnt" 1 = 0
    · have := inUse_pos s.g y hy1 hy2 (by omega)
      have := (h.glob j).alH0 hs e1; omega
    · have := inUse_two s.g y 1 e hy1 hy2 (Nat.le_refl 1) (by decide) (by omega) e1
      have := (h.glob j).alH1 hs e1; omega

/-- A vnode with a reference in a hand has a count. -/
theorem vn_pos (h : Inv s) (k : Fin n) {y : Nat} (hy : 1 ≤ y) (hv : 1 ≤ heldV (s.cpu k) y) :
    s.g "vcnt" y ≠ 0 := by
  have o := h.nd y hy
  have := sum_ge s k heldV y
  have := o.vref0; have := o.vref1
  omega

/-- A storage node whose vnode is in use has a count: the unit. -/
theorem unit_pos (h : Inv s) {y : Nat} (hy : 1 ≤ y) (hv : s.g "vcnt" y ≠ 0) : s.g "ocnt" y ≠ 0 := by
  have := (h.nd y hy).unit1 hv
  omega

/-- A storage node with a reference in a hand has a count. -/
theorem own_pos (h : Inv s) (k : Fin n) {y : Nat} (hy : 1 ≤ y) (ho : 1 ≤ ownH (s.cpu k) y) :
    s.g "ocnt" y ≠ 0 := by
  have o := h.nd y hy
  have := sum_ge s k ownH y
  have := o.unit0; have := o.unit1
  omega

/-- A storage node with a name has a count. -/
theorem name_pos (h : Inv s) {y : Nat} (hy : 1 ≤ y) (hn : s.g "names" y ≠ 0) : s.g "ocnt" y ≠ 0 := by
  have o := h.nd y hy
  have := o.unit0; have := o.unit1
  omega

/-- A storage node with a count is allocated, and in no window. -/
theorem live_of (h : Inv s) {y : Nat} (hy : 1 ≤ y) (ho : s.g "ocnt" y ≠ 0) :
    s.g "nlive" y = 1 ∧ sumR s win y = 0 :=
  (h.nd y hy).live1 ho

/-! ## The other CPUs' facts across a write -/

/-- A lock's word written: by a compare-and-swap that found it free,
or by its owner. -/
theorem fr_owner (h : Inv s) (k : Fin n) (i u : Nat)
    (hk : s.g "owner" i = 0 ∨ s.g "owner" i = (s.cpu k).id + 1) :
    ∀ c, c ≠ k → GlobOK (s.g.set "owner" i u) (s.cpu c) := by
  intro c hc
  have hid := id_ne h hc
  refine (h.glob c).frame (by simp [Store.set_def]) ?_ ?_ (fun _ => by simp [Store.set_def])
    (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    (fun _ _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
  · intro hh
    have := (h.glob c).hN hh
    by_cases e : i = 0
    · subst e; omega
    · have e' : ¬ (0 = i) := fun x => e x.symm
      simp [Store.set_def, e']
  · intro hh
    have := (h.glob c).hM hh
    by_cases e : i = 1
    · subst e; omega
    · have e' : ¬ (1 = i) := fun x => e x.symm
      simp [Store.set_def, e']

/-- A node's names written: under the name lock by a CPU that has
something of the mount that is counted, or by the CPU that has the
mount to itself. -/
theorem fr_names (h : Inv s) (k : Fin n) (i u : Nat)
    (hk : (holdsN (s.cpu k) ∧ standing (s.cpu k)) ∨ spec (s.cpu k) = 1) :
    ∀ c, c ≠ k → GlobOK (s.g.set "names" i u) (s.cpu c) := by
  intro c hc
  refine (h.glob c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    (fun _ => by simp [Store.set_def]) ?_
    (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    (fun _ _ => by simp [Store.set_def]) ?_
  · intro hh
    exfalso
    rcases hk with hk | hk
    · exact excl_N h hc (by unfold holdsN; omega) hk.1
    · exact alone_excl h hc hk (st_in (h.loc c) (by omega))
  · intro hh
    exfalso
    have hu := (h.loc c).umNZ (Or.inl (by omega))
    have hs : spec (s.cpu c) = 1 := by
      have e : (s.cpu c).pc ≠ 27 := by omega
      simp [spec, hu, e]
    rcases hk with hk | hk
    · exact alone_excl h (Ne.symm hc) hs hk.2
    · exact alone_excl h (Ne.symm hc) hs (st_spec hk)

/-- The mount's state written: under the mount lock, or by the CPU
that has the mount to itself, or where it is not published. -/
theorem fr_mst (h : Inv s) (k : Fin n) (u : Nat)
    (hk : holdsM (s.cpu k) ∨ spec (s.cpu k) = 1 ∨ s.g "mst" 0 ≠ 1) :
    ∀ c, c ≠ k → GlobOK (s.g.set "mst" 0 u) (s.cpu c) := by
  intro c hc
  refine (h.glob c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) ?_
    (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    (fun _ _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
  intro hh
  exfalso
  have hm := (h.glob c).msON hh
  rcases hk with hk | hk | hk
  · exact excl_M h hc (by unfold holdsM; omega) hk
  · have := alone_mst h hk
    omega
  · exact hk hm

/-- The allocator's word written, by a CPU that has something of the
mount that is counted. -/
theorem fr_nlive (h : Inv s) (k : Fin n) (i u : Nat) (hk : standing (s.cpu k)) :
    ∀ c, c ≠ k → GlobOK (s.g.set "nlive" i u) (s.cpu c) := by
  intro c hc
  refine (h.glob c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    ?_ (fun _ => by simp [Store.set_def])
  intro hh
  exfalso
  have hs : spec (s.cpu c) = 1 := by
    rcases hh with hh | hh | hh
    · have hu := (h.loc c).umNZ (Or.inl (by omega))
      have e : (s.cpu c).pc ≠ 27 := by omega
      simp [spec, hu, e]
    · simp [spec, hh.1, hh.2]
    · simp [spec, hh]
  exact alone_excl h (Ne.symm hc) hs hk

/-- `held` written, by a CPU that has something of the mount that is
counted and is in a release, or holds the name lock, or has the
mount to itself. -/
theorem fr_held (h : Inv s) (k : Fin n) (u : Nat) (hk : standing (s.cpu k))
    (hH : 1 ≤ rel (s.cpu k) ∨ holdsN (s.cpu k) ∨ spec (s.cpu k) = 1) :
    ∀ c, c ≠ k → GlobOK (s.g.set "held" 0 u) (s.cpu c) := by
  intro c hc
  refine (h.glob c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    ?_ ?_ ?_ (fun _ _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
  · intro hh
    exfalso
    have hm := (h.glob c).msON (Or.inr (by omega))
    rcases hH with hr | hn | hsp
    · have qh := (h.glob c).qH hh
      have v1 := (h.nd 1 (Nat.le_refl 1)).vref1 ⟨rfl, hm⟩
      have := inUse_pos s.g 1 (Nat.le_refl 1) (by decide) (by omega)
      have := h.count
      have := cpuSum_ge s.cpu rel k
      omega
    · exact excl_N h hc (by unfold holdsN; omega) hn
    · have := alone_mst h hsp; omega
  · intro hh; exact (quietA_excl h (Ne.symm hc) hh hk).elim
  · intro hh; exact (alone_excl h (Ne.symm hc) hh hk).elim

/-- A vnode's count written, by a CPU that has something of the
mount that is counted or crosses in under the mount lock; over a
count that is not zero, or under the name lock, or by the CPU that
has the mount to itself. -/
theorem fr_vcnt (h : Inv s) (k : Fin n) (i u : Nat)
    (hk : standing (s.cpu k) ∨ (holdsM (s.cpu k) ∧ s.g "mst" 0 = 1))
    (hz : s.g "vcnt" i ≠ 0 ∨ holdsN (s.cpu k) ∨ spec (s.cpu k) = 1) :
    ∀ c, c ≠ k → GlobOK (s.g.set "vcnt" i u) (s.cpu c) := by
  intro c hc
  have zcase : ∀ (hn : holdsN (s.cpu c)) (hi : 190 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 234)
      (hv : s.g "vcnt" ((s.cpu c).l "n") = 0),
      (s.g.set "vcnt" i u) "vcnt" ((s.cpu c).l "n") = s.g "vcnt" ((s.cpu c).l "n") := by
    intro hn hi hv
    by_cases e : (s.cpu c).l "n" = i
    · exfalso
      rcases hz with hz | hz | hz
      · rw [← e] at hz; exact hz hv
      · exact excl_N h hc hn hz
      · exact alone_excl h hc hz (st_in (h.loc c) (by omega))
    · simp [Store.set_def, e]
  refine (h.glob c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    ?_ ?_ (fun _ => by simp [Store.set_def])
    (fun _ => by simp [Store.set_def]) ?_ ?_ (fun _ _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
  · intro hh
    exact zcase (holdsN_lk hh.1 (by omega)) (by omega) ((h.glob c).zs hh)
  · intro hh
    exact zcase (holdsN_lk hh.1 (by omega)) (by omega) ((h.glob c).zs2 hh)
  · intro hh
    refine ⟨by simp [Store.set_def], ?_⟩
    by_cases e : i = 1
    · exfalso
      rcases hk with hk | ⟨hk, _⟩
      · exact quietA_excl h (Ne.symm hc) hh hk
      · exact excl_M h hc (by unfold holdsM; omega) hk
    · have e' : ¬ (1 = i) := fun x => e x.symm
      simp [Store.set_def, e']
  · intro hh
    refine ⟨by simp [Store.set_def], ?_⟩
    by_cases e : i = 1
    · exfalso
      rcases hk with hk | ⟨_, hm⟩
      · exact alone_excl h (Ne.symm hc) hh hk
      · have := alone_mst h hh; omega
    · have e' : ¬ (1 = i) := fun x => e x.symm
      simp [Store.set_def, e']

/-! ## A step that writes no shared word -/

/-- The alone clauses stand where the root's count and `held` are as
they were and the CPU's roles in them are. -/
theorem al_keep {g g' : Store} {c c' : Cpu} (h : AloneOK g c)
    (hw : g' "vcnt" 1 = g "vcnt" 1 ∧ g' "held" 0 = g "held" 0) (hs : spec c' = spec c)
    (hv : heldV c' 1 = heldV c 1) (hr : rel c' = rel c ∧ mid c' = mid c) : AloneOK g' c' where
  alV := fun hh => by rw [hw.1, hv]; exact h.alV (by rw [← hs]; exact hh)
  alH0 := fun hh => by rw [hw.1, hw.2, hr.1, hr.2]; exact h.alH0 (by rw [← hs]; exact hh)
  alH1 := fun hh => by rw [hw.1, hw.2, hr.1, hr.2]; exact h.alH1 (by rw [← hs]; exact hh)

/-- The invariant across a step of CPU `k` that writes no shared
word: its locals' clauses and its pc's, and each role what it was. -/
theorem Inv.local (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id)
    (hloc : LocPc c') (hlk : LinkOK c') (hpc : GlobPc s.g c')
    (hr : ∀ x, 1 ≤ x → heldV c' x = heldV (s.cpu k) x ∧ ownH c' x = ownH (s.cpu k) x ∧
      win c' x = win (s.cpu k) x)
    (hr2 : rel c' = rel (s.cpu k) ∧ mid c' = mid (s.cpu k) ∧ spec c' = spec (s.cpu k)) :
    Inv { g := s.g, cpu := upd s.cpu k c', ctx := s.ctx } :=
  Inv.of_step h k c' s.g hid ⟨hloc, hlk⟩
    ⟨hpc, al_keep (h.glob k).toAloneOK ⟨rfl, rfl⟩ hr2.2.2 (hr 1 (Nat.le_refl 1)).1 ⟨hr2.1, hr2.2.1⟩⟩
    (fun c _ => h.glob c) (nd_keep h (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) hr) h.nl1
    (cnt_keep h (fun _ => ⟨rfl, rfl⟩) ⟨hr2.1, hr2.2.1⟩) (sole_keep h rfl hr2.2.2) h.mstB h.none

/-! ## The tactics -/

set_option hygiene false in
/-- The old clauses of CPU `k`, each read at the pc: its locals' and
its own words'. -/
macro "th_facts " hp:ident : tactic =>
  `(tactic| (
    obtain ⟨⟨f_hdLe, f_hvLe, f_pvLe, f_hoLe, f_poLe, f_insLe, f_hdOut, f_hdIn, f_hvZ, f_hvNZ, f_umHd, f_umZ, f_umNZ,
      f_umTd, f_pvZ, f_pvNZ, f_hoZ, f_hoNZ, f_poZ, f_poNZ, f_insZ, f_insNZ, f_insX, f_nHo, f_nPv, f_nPo, f_xUn,
      f_xUnC, f_xLk, f_xLkC, f_xCr, f_xCrNZ, f_xTd, f_xTdB, f_xTdE, f_lN, f_lLk, f_lM, f_me, f_self, f_msOn, f_nmNZ,
      f_bzA, f_bzB, f_bzC, f_bzD, f_gotZ, f_gotNZ, f_lkZ, f_lkNZ, f_cNZ, f_inLoop, f_exitZ, f_cZ, f_snGot, f_snNe⟩,
      ⟨f_hvHd, f_hoHd, f_hoHv, f_hoPv, f_poHd, f_poPv, f_insHd, f_insOK, f_insPv, f_umHo, f_umPo, f_umIns⟩⟩ := h.loc k
    obtain ⟨f_cur, f_hN, f_hM, f_nmS, f_zs, f_zs2, f_msON, f_qH, f_qA, f_tdDone, f_tdCur, f_tdN, f_tdL, f_mk0⟩ := (h.glob k).toGlobPc
    cut_simp [$hp:ident, holdsN, holdsM, NV] at f_hdLe f_hvLe f_pvLe f_hoLe f_poLe f_insLe f_hdOut f_hdIn f_hvZ f_hvNZ f_umHd f_umZ f_umNZ f_umTd f_pvZ f_pvNZ f_hoZ f_hoNZ f_poZ f_poNZ f_insZ f_insNZ f_insX f_nHo f_nPv f_nPo f_xUn f_xUnC f_xLk f_xLkC f_xCr f_xCrNZ f_xTd f_xTdB f_xTdE f_lN f_lLk f_lM f_me f_self f_msOn f_nmNZ f_bzA f_bzB f_bzC f_bzD f_gotZ f_gotNZ f_lkZ f_lkNZ f_cNZ f_inLoop f_exitZ f_cZ f_snGot f_snNe f_hvHd f_hoHd f_hoHv f_hoPv f_poHd f_poPv f_insHd f_insOK f_insPv f_umHo f_umPo f_umIns f_cur f_hN f_hM f_nmS f_zs f_zs2 f_msON f_qH f_qA f_tdDone f_tdCur f_tdN f_tdL f_mk0))

set_option hygiene false in
/-- The same without the clauses that hold at every pc (`LinkOK`),
which stay folded in `hLk`: twelve implications that every `omega`
would split on. -/
macro "th_factsL " hp:ident : tactic =>
  `(tactic| (
    obtain ⟨⟨f_hdLe, f_hvLe, f_pvLe, f_hoLe, f_poLe, f_insLe, f_hdOut, f_hdIn, f_hvZ, f_hvNZ, f_umHd, f_umZ, f_umNZ,
      f_umTd, f_pvZ, f_pvNZ, f_hoZ, f_hoNZ, f_poZ, f_poNZ, f_insZ, f_insNZ, f_insX, f_nHo, f_nPv, f_nPo, f_xUn,
      f_xUnC, f_xLk, f_xLkC, f_xCr, f_xCrNZ, f_xTd, f_xTdB, f_xTdE, f_lN, f_lLk, f_lM, f_me, f_self, f_msOn, f_nmNZ,
      f_bzA, f_bzB, f_bzC, f_bzD, f_gotZ, f_gotNZ, f_lkZ, f_lkNZ, f_cNZ, f_inLoop, f_exitZ, f_cZ, f_snGot, f_snNe⟩, hLk⟩ := h.loc k
    obtain ⟨f_cur, f_hN, f_hM, f_nmS, f_zs, f_zs2, f_msON, f_qH, f_qA, f_tdDone, f_tdCur, f_tdN, f_tdL, f_mk0⟩ := (h.glob k).toGlobPc
    cut_simp [$hp:ident, holdsN, holdsM, NV] at f_hdLe f_hvLe f_pvLe f_hoLe f_poLe f_insLe f_hdOut f_hdIn f_hvZ f_hvNZ f_umHd f_umZ f_umNZ f_umTd f_pvZ f_pvNZ f_hoZ f_hoNZ f_poZ f_poNZ f_insZ f_insNZ f_insX f_nHo f_nPv f_nPo f_xUn f_xUnC f_xLk f_xLkC f_xCr f_xCrNZ f_xTd f_xTdB f_xTdE f_lN f_lLk f_lM f_me f_self f_msOn f_nmNZ f_bzA f_bzB f_bzC f_bzD f_gotZ f_gotNZ f_lkZ f_lkNZ f_cNZ f_inLoop f_exitZ f_cZ f_snGot f_snNe f_cur f_hN f_hM f_nmS f_zs f_zs2 f_msON f_qH f_qA f_tdDone f_tdCur f_tdN f_tdL f_mk0))

set_option hygiene false in
/-- The clauses that hold at every pc, unfolded (nothing to do where
`th_facts` has them out already). -/
macro "th_lkf " hp:ident : tactic =>
  `(tactic| (
    first
    | (obtain ⟨f_hvHd, f_hoHd, f_hoHv, f_hoPv, f_poHd, f_poPv, f_insHd, f_insOK, f_insPv, f_umHo, f_umPo, f_umIns⟩ := hLk
       cut_simp [$hp:ident, NV] at f_hvHd f_hoHd f_hoHv f_hoPv f_poHd f_poPv f_insHd f_insOK f_insPv f_umHo f_umPo f_umIns)
    | skip))

set_option hygiene false in
/-- The alone clauses of CPU `k`, read at the pc. -/
macro "th_al " hp:ident : tactic =>
  `(tactic| (
    obtain ⟨f_alV, f_alH0, f_alH1⟩ := (h.glob k).toAloneOK
    cut_simp [$hp:ident, spec, heldV, rel, mid] at f_alV f_alH0 f_alH1))

open Lean.Parser.Tactic in
/-- The simp set that reads a role or a clause at a CPU record. -/
syntax "th_rd " "[" simpLemma,* "]" (location)? : tactic

macro_rules
  | `(tactic| th_rd [$ls,*] $[$loc]?) =>
    `(tactic| simp only [heldV, ownH, win, rel, mid, spec, holdsN, holdsM, NV,
      upd_apply, Store.set_def, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true,
      false_and, and_false, true_or, or_true, false_or, or_false, true_implies, false_implies,
      implies_true, not_true_eq_false, not_false_eq_true, ↓reduceIte, ite_true, ite_false,
      Nat.add_zero, Nat.zero_add, ne_eq, and_self, or_self, $ls,*] $[$loc]?)

open Lean.Parser.Tactic in
/-- The simp set that reads the new memory's words as the old one's. -/
syntax "th_w " "[" simpLemma,* "]" (location)? : tactic

macro_rules
  | `(tactic| th_w [$ls,*] $[$loc]?) =>
    `(tactic| simp only [Store.set_def, String.reduceEq, ne_eq,
      not_false_eq_true, not_true_eq_false, and_self, and_true, true_and, false_and, and_false,
      ↓reduceIte, ite_true, ite_false, NV, true_implies, false_implies, implies_true,
      true_or, or_true, false_or, or_false,
      Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.add_zero, Nat.zero_add, $ls,*] $[$loc]?)

/-- What `choose` draws is below its bound. -/
theorem ch_lt (v b : Nat) (hb : 0 < b) : (if v < b then v else 0) < b := by
  split <;> omega

set_option hygiene false in
/-- The last step of a clause's goal. -/
macro "th_fin" : tactic =>
  `(tactic| (first | assumption | omega | (simp_all; done) | (simp_all <;> omega) | (intros; omega) |
      exact ch_lt _ _ (by decide) | exact Nat.le_of_lt_succ (ch_lt _ _ (by decide)) |
      exact Nat.le_of_lt (ch_lt _ _ (by decide))))

set_option hygiene false in
/-- One clause of `LocOK` or `GlobPc` at the new record. -/
macro "th_cl " hp:ident : tactic => `(tactic| (
  first
  | (intro hh
     (try th_rd [$hp:ident] at hh ⊢) <;> th_fin)
  | ((try th_rd [$hp:ident]) <;> th_fin)))

set_option hygiene false in
/-- `k`'s roles of a node are what they were. -/
macro "th_roles " hp:ident : tactic => `(tactic| (
  intro x hx
  have hx0 : x ≠ 0 := by omega
  have hx0' : (0 : Nat) ≠ x := by omega
  (try th_rd [$hp:ident, hx0, hx0']) <;> (try simp_all) <;> (try omega) <;>
    (try (split <;> (try split) <;> omega))))

set_option hygiene false in
/-- One clause of `LinkOK` at the new record: the old clause as it
stands where the step assigns none of its locals, else by the facts. -/
macro "th_lk " hp:ident : tactic => `(tactic| (
  first
  | ((try th_rd [$hp:ident]) <;> assumption)
  | th_cl $hp))

set_option hygiene false in
/-- A step that writes no shared word, after `step_simp`: the
clauses by the pc first without the twelve of `LinkOK` in the
context, and with them where one is needed. -/
macro "th_loc1 " hp:ident : tactic => `(tactic| (
  refine Inv.local h k _ rfl ?_ ?_ ?_ ?_ ?_
  · constructor <;> first | th_cl $hp | (th_lkf $hp; th_cl $hp)
  · th_lkf $hp
    constructor <;> th_lk $hp
  · constructor <;> first | th_cl $hp | (th_lkf $hp; th_cl $hp)
  · th_lkf $hp
    th_roles $hp
  · th_lkf $hp
    (try th_rd [$hp:ident]) <;> (try simp_all)))

set_option hygiene false in
/-- An instruction that writes no shared word and is no branch. -/
macro "th_loc " hp:ident : tactic => `(tactic| (
  th_factsL $hp
  step_simp $hp prog_eq
  th_loc1 $hp))

set_option hygiene false in
/-- A branch. -/
macro "th_br " hp:ident : tactic => `(tactic| (
  th_factsL $hp
  step_simp $hp prog_eq
  split <;> rename_i hc <;>
    (try have hcT := of_decide_eq_true hc) <;>
    (try have hcF := of_decide_eq_false (Bool.eq_false_iff.2 hc)) <;>
    (try simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Decidable.not_not,
      not_and, not_or] at hc) <;> th_loc1 $hp))

set_option hygiene false in
/-- `LocOK` of the new record, the full context in hand (an
instruction that writes a shared word). -/
macro "th_lo " hp:ident : tactic => `(tactic| (
  refine ⟨?_, ?_⟩ <;> constructor <;> th_cl $hp))

/-! ## An instruction that writes a shared word

The kinds it does not touch are kept (`ndK%` to `noneK%`, each a
term of `Inv.of_step`'s list); the node it writes is split off
(`th_nd`): the old clauses there and `k`'s two values of each role,
then `omega`. -/

set_option hygiene false in
macro "frK%" : term => `((fun c _ => (h.glob c).same (fun i => by simp [Store.set_def])))
set_option hygiene false in
macro "ndK% " hp:ident : term =>
  `((nd_keep h (fun i => by simp [Store.set_def]) (by th_roles $hp)))
set_option hygiene false in
macro "nl1K%" : term => `((fun x => by simpa [Store.set_def] using h.nl1 x))
set_option hygiene false in
macro "cntK% " hp:ident : term =>
  `((cnt_keep h (fun i => by simp [Store.set_def]) (by (try th_rd [$hp:ident]) <;> (try simp_all))))
set_option hygiene false in
macro "soleK% " hp:ident : term =>
  `((sole_keep h (by simp [Store.set_def]) (by (try th_rd [$hp:ident]) <;> (try simp_all))))
set_option hygiene false in
macro "mstBK%" : term => `((by simpa [Store.set_def] using h.mstB))
set_option hygiene false in
macro "noneK%" : term => `((none_keep h (fun i => by simp [Store.set_def])))
set_option hygiene false in
macro "alK% " hp:ident : term =>
  `((al_keep (h.glob k).toAloneOK ⟨by simp [Store.set_def], by simp [Store.set_def]⟩
      (by (try th_rd [$hp:ident]) <;> (try simp_all))
      (by (try th_rd [$hp:ident]) <;> (try simp_all) <;> (try omega))
      (by (try th_rd [$hp:ident]) <;> (try simp_all))))

open Lean.Parser.Tactic in
/-- The clauses of every node, the one written being `I`. -/
syntax "th_nd " ident term:max " [" simpLemma,* "]" : tactic

set_option hygiene false in
macro_rules
  | `(tactic| th_nd $hp:ident $I:term [$fs,*]) => `(tactic| (
    intro x hx V O W e1 e2 e3
    have hx0 : x ≠ 0 := by omega
    have hx0' : (0 : Nat) ≠ x := by omega
    obtain ⟨ov0, ov1, ou0, ou1, ol0, ol1⟩ := h.nd x hx
    have on1 := h.nl1 x
    by_cases hxi : $I = x
    · subst hxi
      (try th_rd [$hp:ident, hx0, hx0', $fs,*] at e1 e2 e3)
      constructor <;> (try th_w [hx0, $fs,*]) <;> omega
    · have hxi' : ¬ x = $I := fun e => hxi e.symm
      (try th_rd [$hp:ident, hx0, hx0', hxi, hxi', $fs,*] at e1 e2 e3)
      constructor <;> (try th_w [hxi, hxi', $fs,*]) <;> omega))

open Lean.Parser.Tactic in
/-- A lock's compare-and-swap: `fl` is the lock's index at the pc,
`i` the index. -/
syntax "th_acq " ident term:max num : tactic

set_option hygiene false in
macro_rules
  | `(tactic| th_acq $hp:ident $fl:term $i:num) => `(tactic| (
    th_facts $hp
    step_simp $hp prog_eq
    have hl := $fl
    simp only [hl]
    by_cases hc : s.g "owner" $i = 0
    · simp only [hc, ite_true]
      refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% $hp⟩ (fr_owner h k _ _ (Or.inl hc)) (ndK% $hp) nl1K%
        (cntK% $hp) (soleK% $hp) mstBK% noneK%
      · th_lo $hp
      · constructor <;> th_cl $hp
    · simp only [hc, ite_false]
      th_loc1 $hp))

open Lean.Parser.Tactic in
/-- A lock's release: `fl` is the lock's index at the pc, `fh` that
this CPU's thread owns it. -/
syntax "th_rel " ident term:max term:max : tactic

set_option hygiene false in
macro_rules
  | `(tactic| th_rel $hp:ident $fl:term $fh:term) => `(tactic| (
    th_facts $hp
    step_simp $hp prog_eq
    have hl := $fl
    simp only [hl]
    refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% $hp⟩ (fr_owner h k _ _ (Or.inr $fh)) (ndK% $hp) nl1K%
      (cntK% $hp) (soleK% $hp) mstBK% noneK%
    · th_lo $hp
    · constructor <;> th_cl $hp))

end Files.TmpfsHeld
