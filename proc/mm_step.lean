-- Copyright 2026 Pebblebed Management Company, LLC.
import proc.mm_inv
import model.Cut

/-!
# proc/mm_step.lean

How proc/mm_inv.lean's invariant crosses a step, once for every
instruction: the lemma and the tactics that the windows
(proc/mm_w1.lean to mm_w4.lean) use at each pc.

`Inv.of_step` is the whole frame. The stepping CPU `k` becomes `c'`
and memory `g'`. Of the other CPUs nothing is asked but the facts
each keeps of its own words (`GlobOK`: a step that writes none of
`current`, `owner`, `gmm`, `mexe`, `gnt` hands them back as they
were, `GlobOK.same`). Every other clause is an equation over sums,
and a sum moves by what `k` held and holds (`cpuSum_upd`): the goal
at an mm, a space, a vnode or a group `x` is its clauses of the new
memory with each sum a number that differs from the old sum by `k`'s
two values. A step that leaves a kind's words and `k`'s roles of
that kind alone leaves its clauses (`mm_keep`, `sp_keep`, `vn_keep`,
`gr_keep`, `box_keep`, `ex_keep`).

`mm_loc hp` is the case of an instruction that writes no shared
word: the locals' clauses by cut (model/Cut.lean), the roles equal
by `simp` at the two pcs. A branch is the same after `split`.
-/

set_option warningAsError true
-- The step closers carry one broad simp set for every pc (HACKING.md, "Rules that follow").
set_option linter.unusedSimpArgs false

namespace Proc.Mm
open Model

variable {n : Nat} {s : Sys n}

/-- A CPU's facts of its own words stand in a memory that has those
words as they were. -/
theorem GlobOK.frame {g g' : Store} {c : Cpu} (h : GlobOK g c)
    (hcur : g' "current" c.id = g "current" c.id)
    (hown : holdsL c → g' "owner" (c.l "l") = g "owner" (c.l "l"))
    (huse : usesP c.pc → g' "gmm" (c.l "g") = g "gmm" (c.l "g"))
    (huseE : forkUsesE c.pc → g' "mexe" (c.l "mm") = g "mexe" (c.l "mm"))
    (hexZ : exZeroP c → g' "mexe" (c.l "n") = g "mexe" (c.l "n"))
    (hputExZ : putAfterEx c.pc → g' "mexe" (c.l "mm") = g "mexe" (c.l "mm"))
    (hsole : (((c.pc = 128 ∨ c.pc = 130) ∧ c.l "nt" = 1) ∨ c.pc = 131 ∨ c.pc = 132) → g' "gnt" (c.l "g") = g "gnt" (c.l "g")) :
    GlobOK g' c where
  cur := fun hp => by rw [hcur]; exact h.cur hp
  holds := fun hh => by rw [hown hh]; exact h.holds hh
  uses := fun hh => by rw [huse hh]; exact h.uses hh
  usesE := fun hh => by rw [huseE hh]; exact h.usesE hh
  exZ := fun hh => by rw [hexZ hh]; exact h.exZ hh
  putExZ := fun hh => by rw [hputExZ hh]; exact h.putExZ hh
  sole := fun hh => by rw [hsole hh]; exact h.sole hh

/-- A memory that differs in none of the five words. -/
theorem GlobOK.same {g g' : Store} {c : Cpu} (h : GlobOK g c)
    (hw : ∀ i, g' "current" i = g "current" i ∧ g' "owner" i = g "owner" i ∧
      g' "gmm" i = g "gmm" i ∧ g' "mexe" i = g "mexe" i ∧ g' "gnt" i = g "gnt" i) : GlobOK g' c :=
  h.frame (hw _).1 (fun _ => (hw _).2.1) (fun _ => (hw _).2.2.1) (fun _ => (hw _).2.2.2.1)
    (fun _ => (hw _).2.2.2.1) (fun _ => (hw _).2.2.2.1) (fun _ => (hw _).2.2.2.2)

/-- The invariant across a step of CPU `k` to `c'` and `g'`. -/
theorem Inv.of_step (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hid : c'.id = (s.cpu k).id)
    (hloc : LocOK c') (hglob : GlobOK g' c')
    (hfr : ∀ c, c ≠ k → GlobOK g' (s.cpu c))
    (hmm : ∀ x, 1 ≤ x → ∀ H F A TA TB FF,
      H + heldM (s.cpu k) x = sumR s heldM x + heldM c' x →
      F + fillM (s.cpu k) x = sumR s fillM x + fillM c' x →
      A + alM (s.cpu k) x = sumR s alM x + alM c' x →
      TA + tdA (s.cpu k) x = sumR s tdA x + tdA c' x →
      TB + tdB (s.cpu k) x = sumR s tdB x + tdB c' x →
      FF + ffM (s.cpu k) x = sumR s ffM x + ffM c' x →
      MmOK g' x H F A TA TB FF)
    (hml1 : ∀ x, g' "mlive" x ≤ 1) (hmlB : ∀ x, NM < x → g' "mlive" x = 0)
    (hspace : ∀ x, 1 ≤ x → ∀ HS, HS + heldS (s.cpu k) x = sumR s heldS x + heldS c' x →
      g' "slive" x = mmOf g' x + HS)
    (hsl1 : ∀ x, g' "slive" x ≤ 1)
    (hvnode : ∀ x, 1 ≤ x → ∀ HV, HV + heldV (s.cpu k) x = sumR s heldV x + heldV c' x →
      g' "vcnt" x = exOf g' x + HV + g' "vext" x)
    (hgr : ∀ x, 1 ≤ x → x ≤ NG → ∀ T W,
      T + thrT (s.cpu k) x = sumR s thrT x + thrT c' x →
      W + gW (s.cpu k) x = sumR s gW x + gW c' x → GrOK g' x T W)
    (hbox : ∀ R, R + rsvW (s.cpu k) = cpuSum s.cpu rsvW + rsvW c' →
      (g' "tbox" 0 = NG + 1 → R = 1) ∧ (g' "tbox" 0 ≠ NG + 1 → R = 0))
    (hboxB : g' "tbox" 0 ≤ NG + 1)
    (hex : ∀ x, 1 ≤ x → ∀ X, X + exT (s.cpu k) x = sumR s exT x + exT c' x → g' "gex" x = X)
    (hex1 : ∀ x, g' "gex" x ≤ 1) :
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
  mm := fun x hx => hmm x hx _ _ _ _ _ _
    (cpuSum_upd s.cpu k c' (fun c => heldM c x)) (cpuSum_upd s.cpu k c' (fun c => fillM c x))
    (cpuSum_upd s.cpu k c' (fun c => alM c x)) (cpuSum_upd s.cpu k c' (fun c => tdA c x))
    (cpuSum_upd s.cpu k c' (fun c => tdB c x)) (cpuSum_upd s.cpu k c' (fun c => ffM c x))
  mlive1 := hml1
  mliveB := hmlB
  space := fun x hx => hspace x hx _ (cpuSum_upd s.cpu k c' (fun c => heldS c x))
  slive1 := hsl1
  vnode := fun x hx => hvnode x hx _ (cpuSum_upd s.cpu k c' (fun c => heldV c x))
  gr := fun x hx hx2 => hgr x hx hx2 _ _
    (cpuSum_upd s.cpu k c' (fun c => thrT c x)) (cpuSum_upd s.cpu k c' (fun c => gW c x))
  box := hbox _ (cpuSum_upd s.cpu k c' rsvW)
  boxB := hboxB
  ex := fun x hx => hex x hx _ (cpuSum_upd s.cpu k c' (fun c => exT c x))
  ex1 := hex1

/-- A step that writes none of an mm's words and changes none of
`k`'s roles of an mm keeps every mm's clauses. -/
theorem mm_keep (h : Inv s) {k : Fin n} {c' : Cpu} {g' : Store}
    (hw : ∀ i, g' "refs" i = s.g "refs" i ∧ g' "mlive" i = s.g "mlive" i ∧
      g' "mspace" i = s.g "mspace" i ∧ g' "mexe" i = s.g "mexe" i ∧ g' "gmm" i = s.g "gmm" i)
    (hr : ∀ x, 1 ≤ x → heldM c' x = heldM (s.cpu k) x ∧ fillM c' x = fillM (s.cpu k) x ∧
      alM c' x = alM (s.cpu k) x ∧ tdA c' x = tdA (s.cpu k) x ∧ tdB c' x = tdB (s.cpu k) x ∧
      ffM c' x = ffM (s.cpu k) x) :
    ∀ x, 1 ≤ x → ∀ H F A TA TB FF,
      H + heldM (s.cpu k) x = sumR s heldM x + heldM c' x →
      F + fillM (s.cpu k) x = sumR s fillM x + fillM c' x →
      A + alM (s.cpu k) x = sumR s alM x + alM c' x →
      TA + tdA (s.cpu k) x = sumR s tdA x + tdA c' x →
      TB + tdB (s.cpu k) x = sumR s tdB x + tdB c' x →
      FF + ffM (s.cpu k) x = sumR s ffM x + ffM c' x →
      MmOK g' x H F A TA TB FF := by
  intro x hx H F A TA TB FF e1 e2 e3 e4 e5 e6
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hr x hx
  obtain rfl : H = sumR s heldM x := by omega
  obtain rfl : F = sumR s fillM x := by omega
  obtain rfl : A = sumR s alM x := by omega
  obtain rfl : TA = sumR s tdA x := by omega
  obtain rfl : TB = sumR s tdB x := by omega
  obtain rfl : FF = sumR s ffM x := by omega
  have o := h.mm x hx
  have eg : grpOf g' x = grpOf s.g x := countBelow_congr _ (fun j _ => (hw j).2.2.2.2)
  constructor
  · rw [(hw x).1, eg]; exact o.count
  · rw [(hw x).1, (hw x).2.1]; exact o.alive0
  · rw [(hw x).1, (hw x).2.1]; exact o.alive1
  · rw [(hw x).2.2.1, eg]; exact o.nosp
  · rw [(hw x).2.2.1, (hw x).2.1]; exact o.sp
  · rw [(hw x).2.2.1]; exact o.td
  · rw [(hw x).2.2.2.1, (hw x).2.1]; exact o.exClean

/-- The same of a space. -/
theorem sp_keep (h : Inv s) {k : Fin n} {c' : Cpu} {g' : Store}
    (hw : ∀ i, g' "slive" i = s.g "slive" i ∧ g' "mspace" i = s.g "mspace" i)
    (hr : ∀ x, 1 ≤ x → heldS c' x = heldS (s.cpu k) x) :
    ∀ x, 1 ≤ x → ∀ HS, HS + heldS (s.cpu k) x = sumR s heldS x + heldS c' x →
      g' "slive" x = mmOf g' x + HS := by
  intro x hx HS e1
  have r1 := hr x hx
  obtain rfl : HS = sumR s heldS x := by omega
  have eg : mmOf g' x = mmOf s.g x := countBelow_congr _ (fun j _ => (hw j).2)
  rw [(hw x).1, eg]; exact h.space x hx

/-- The same of a vnode. -/
theorem vn_keep (h : Inv s) {k : Fin n} {c' : Cpu} {g' : Store}
    (hw : ∀ i, g' "vcnt" i = s.g "vcnt" i ∧ g' "mexe" i = s.g "mexe" i ∧ g' "vext" i = s.g "vext" i)
    (hr : ∀ x, 1 ≤ x → heldV c' x = heldV (s.cpu k) x) :
    ∀ x, 1 ≤ x → ∀ HV, HV + heldV (s.cpu k) x = sumR s heldV x + heldV c' x →
      g' "vcnt" x = exOf g' x + HV + g' "vext" x := by
  intro x hx HV e1
  have r1 := hr x hx
  obtain rfl : HV = sumR s heldV x := by omega
  have eg : exOf g' x = exOf s.g x := countBelow_congr _ (fun j _ => (hw j).2.1)
  rw [(hw x).1, eg, (hw x).2.2]; exact h.vnode x hx

/-- The same of a group. -/
theorem gr_keep (h : Inv s) {k : Fin n} {c' : Cpu} {g' : Store}
    (hw : ∀ i, g' "gnt" i = s.g "gnt" i ∧ g' "gmm" i = s.g "gmm" i)
    (hb : g' "tbox" 0 = s.g "tbox" 0)
    (hr : ∀ x, 1 ≤ x → thrT c' x = thrT (s.cpu k) x ∧ gW c' x = gW (s.cpu k) x) :
    ∀ x, 1 ≤ x → x ≤ NG → ∀ T W,
      T + thrT (s.cpu k) x = sumR s thrT x + thrT c' x →
      W + gW (s.cpu k) x = sumR s gW x + gW c' x → GrOK g' x T W := by
  intro x hx hx2 T W e1 e2
  obtain ⟨r1, r2⟩ := hr x hx
  obtain rfl : T = sumR s thrT x := by omega
  obtain rfl : W = sumR s gW x := by omega
  have o := h.gr x hx hx2
  constructor
  · rw [(hw x).1, hb]; exact o.thrB
  · rw [(hw x).1, hb]; exact o.thrN
  · rw [(hw x).1, (hw x).2]; exact o.grp0
  · rw [(hw x).1, (hw x).2]; exact o.grp1

/-- The same of the thread record. -/
theorem box_keep (h : Inv s) {k : Fin n} {c' : Cpu} {g' : Store}
    (hb : g' "tbox" 0 = s.g "tbox" 0) (hr : rsvW c' = rsvW (s.cpu k)) :
    ∀ R, R + rsvW (s.cpu k) = cpuSum s.cpu rsvW + rsvW c' →
      (g' "tbox" 0 = NG + 1 → R = 1) ∧ (g' "tbox" 0 ≠ NG + 1 → R = 0) := by
  intro R e
  obtain rfl : R = cpuSum s.cpu rsvW := by omega
  rw [hb]; exact h.box

/-- The same of a group's mark. -/
theorem ex_keep (h : Inv s) {k : Fin n} {c' : Cpu} {g' : Store}
    (hw : ∀ i, g' "gex" i = s.g "gex" i) (hr : ∀ x, 1 ≤ x → exT c' x = exT (s.cpu k) x) :
    ∀ x, 1 ≤ x → ∀ X, X + exT (s.cpu k) x = sumR s exT x + exT c' x → g' "gex" x = X := by
  intro x hx X e
  have r1 := hr x hx
  obtain rfl : X = sumR s exT x := by omega
  rw [hw x]; exact h.ex x hx

/-! ## Sums and counts -/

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

/-- A store to another word leaves the groups' count alone. -/
theorem grpOf_set (g : Store) (w : String) (i u x : Nat) (hw : w ≠ "gmm") :
    grpOf (g.set w i u) x = grpOf g x :=
  countBelow_set_other g "gmm" w hw x i u _

/-- A store to a group's mm word moves the counts of the old and the
new value. -/
theorem grpOf_upd (g : Store) (j u x : Nat) (hj : j ≤ NG) :
    grpOf (g.set "gmm" j u) x + eq1 (g "gmm" j) x = grpOf g x + eq1 u x :=
  countBelow_set g "gmm" x j u (NG + 1) (by omega)

/-- A group whose mm word is `x` is counted. -/
theorem grpOf_pos (g : Store) (j x : Nat) (hj : j ≤ NG) (e : g "gmm" j = x) : 1 ≤ grpOf g x :=
  countBelow_pos g "gmm" x (NG + 1) j (by omega) e

/-- The same of the mms that name a space. -/
theorem mmOf_set (g : Store) (w : String) (i u x : Nat) (hw : w ≠ "mspace") :
    mmOf (g.set w i u) x = mmOf g x :=
  countBelow_set_other g "mspace" w hw x i u _

theorem mmOf_upd (g : Store) (j u x : Nat) (hj : j ≤ NM) :
    mmOf (g.set "mspace" j u) x + eq1 (g "mspace" j) x = mmOf g x + eq1 u x :=
  countBelow_set g "mspace" x j u (NM + 1) (by omega)

theorem mmOf_pos (g : Store) (j x : Nat) (hj : j ≤ NM) (e : g "mspace" j = x) : 1 ≤ mmOf g x :=
  countBelow_pos g "mspace" x (NM + 1) j (by omega) e

/-- The same of the mms that name an executable vnode. -/
theorem exOf_set (g : Store) (w : String) (i u x : Nat) (hw : w ≠ "mexe") :
    exOf (g.set w i u) x = exOf g x :=
  countBelow_set_other g "mexe" w hw x i u _

theorem exOf_upd (g : Store) (j u x : Nat) (hj : j ≤ NM) :
    exOf (g.set "mexe" j u) x + eq1 (g "mexe" j) x = exOf g x + eq1 u x :=
  countBelow_set g "mexe" x j u (NM + 1) (by omega)

theorem exOf_pos (g : Store) (j x : Nat) (hj : j ≤ NM) (e : g "mexe" j = x) : 1 ≤ exOf g x :=
  countBelow_pos g "mexe" x (NM + 1) j (by omega) e

/-- A thread counted in a group: the group's count is not zero. -/
theorem thr_pos (h : Inv s) (c : Fin n) {x : Nat} (hx : 1 ≤ x) (hx2 : x ≤ NG)
    (ht : 1 ≤ thrT (s.cpu c) x) : 1 ≤ s.g "gnt" x := by
  have o := h.gr x hx hx2
  have := sum_ge s c thrT x
  have := o.thrB; have := o.thrN
  omega

/-- And its mm word is set. -/
theorem thr_gmm (h : Inv s) (c : Fin n) {x : Nat} (hx : 1 ≤ x) (hx2 : x ≤ NG)
    (ht : 1 ≤ thrT (s.cpu c) x) : s.g "gmm" x ≠ 0 := by
  have := thr_pos h c hx hx2 ht
  have := (h.gr x hx hx2).grp1
  omega

/-- Two threads counted in a group: its count is two at least. -/
theorem thr_two (h : Inv s) {c k : Fin n} (hck : c ≠ k) {x : Nat} (hx : 1 ≤ x) (hx2 : x ≤ NG)
    (h1 : 1 ≤ thrT (s.cpu c) x) (h2 : 1 ≤ thrT (s.cpu k) x) : 2 ≤ s.g "gnt" x := by
  have o := h.gr x hx hx2
  have := sum_ge2 s hck thrT x
  have := o.thrB; have := o.thrN
  omega

/-- A CPU inside a call on its group's mm, or at exec's test and
switch, is a thread counted in its group, and the group is one. -/
theorem thr_at (h : Inv s) (c : Fin n)
    (hu : usesP (s.cpu c).pc ∨ (125 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 132)) :
    1 ≤ (s.cpu c).l "g" ∧ (s.cpu c).l "g" ≤ NG ∧ 1 ≤ thrT (s.cpu c) ((s.cpu c).l "g") := by
  have h1 := (h.loc c).gNZ (by unfold usesP at hu; omega)
  have h2 := (h.loc c).gLe
  refine ⟨by omega, h2, ?_⟩
  have hr : (s.cpu c).pc ≤ 139 ∨ ((s.cpu c).pc = 140 ∧ (s.cpu c).l "sn" ≠ (s.cpu c).l "ov") ∨
      (s.cpu c).pc = 141 ∨ (s.cpu c).pc = 142 ∨
      ((s.cpu c).pc = 143 ∧ (s.cpu c).l "sn" ≠ (s.cpu c).l "ov") ∨ 148 ≤ (s.cpu c).pc := by
    unfold usesP at hu; omega
  unfold thrT
  simp only [eq_true hr, and_self, ↓reduceIte]
  omega

/-- A CPU satisfying `exZeroP` is filling its `n` (which is nonzero). -/
theorem exZero_fill (h : Inv s) (c : Fin n) (he : exZeroP (s.cpu c)) :
    1 ≤ (s.cpu c).l "n" ∧ 1 ≤ fillM (s.cpu c) ((s.cpu c).l "n") := by
  have hnz : (s.cpu c).l "n" ≠ 0 := by
    unfold exZeroP at he
    rcases he with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
    · exact (h.loc c).nNZ (by omega)
    · exact h1.2
    · exact (h.loc c).nNZ (by omega)
    · exact (h.loc c).nNZ (by omega)
    · exact h1.2
    · exact (h.loc c).nNZ (by omega)
    · exact (h.loc c).nNZ (by omega)
    · exact h1.2
    · exact (h.loc c).nNZ (by omega)
    · exact (h.loc c).nNZ (by omega)
  refine ⟨by omega, ?_⟩
  unfold exZeroP at he
  unfold fillM
  rcases he with h1 | ⟨h1, _⟩ | h1 | h1 | ⟨h1, _⟩ | h1 | h1 | ⟨h1, _⟩ | h1 | ⟨h1, hns⟩
  · simp [h1]
  · rcases h1 with h1 | h1 <;> simp [h1]
  · simp [h1]
  · simp [h1]
  · rcases h1 with h1 | h1 <;> simp [h1]
  · simp [h1]
  · simp [h1]
  · rcases h1 with h1 | h1 <;> simp [h1]
  · have hr : 194 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 218 := by omega
    simp only [eq_true hr, true_or, or_true, and_self, ↓reduceIte]; omega
  · have hr : 221 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 223 := by omega
    simp only [eq_true hr, hns, true_and, or_true, and_self, ↓reduceIte]; omega

/-- A CPU satisfying `putAfterEx` is in `tdA` for its `mm` (which is nonzero). -/
theorem putAfterEx_tdA (h : Inv s) (c : Fin n) (he : putAfterEx (s.cpu c).pc) :
    1 ≤ (s.cpu c).l "mm" ∧ 1 ≤ tdA (s.cpu c) ((s.cpu c).l "mm") := by
  have hm := (h.loc c).ptMm (by unfold putAfterEx at he; omega)
  have hz := (h.loc c).ptNZ (by unfold putAfterEx at he; omega)
  refine ⟨by omega, ?_⟩
  have hr : 255 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 264 := by unfold putAfterEx at he; omega
  unfold tdA
  simp only [eq_true hr, or_true, and_self, ↓reduceIte]; omega

/-- A write to `mexe[y]` by a CPU `k` in `fillM` for `y` leaves every
other CPU's `GlobOK` standing. -/
theorem glob_mexe_fill (h : Inv s) {k c : Fin n} (hck : c ≠ k) {y u : Nat}
    (hy : 1 ≤ y) (hf : 1 ≤ fillM (s.cpu k) y) :
    GlobOK (s.g.set "mexe" y u) (s.cpu c) := by
  obtain ⟨qc, qa0, qa1, qn, qs, qt, qex⟩ := h.mm y hy
  have gf := sum_ge s k fillM y
  refine (h.glob c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    (fun _ => by simp [Store.set_def]) (fun hu => ?_) (fun he => ?_) (fun hp => ?_)
    (fun _ => by simp [Store.set_def])
  · have ht := thr_at h c (Or.inl (by unfold forkUsesE at hu; unfold usesP; omega))
    have huse := (h.glob c).uses (by unfold forkUsesE at hu; unfold usesP; omega)
    have g2 := grpOf_pos s.g _ _ ht.2.1 huse
    have hne : (s.cpu c).l "mm" ≠ y := fun e => by rw [e] at g2; omega
    simp [Store.set_def, hne]
  · have ⟨_, hfc⟩ := exZero_fill h c he
    have hne : (s.cpu c).l "n" ≠ y := fun e => by
      have g2 := sum_ge2 s hck fillM y
      rw [e] at hfc; omega
    simp [Store.set_def, hne]
  · have ⟨_, htc⟩ := putAfterEx_tdA h c hp
    have hne : (s.cpu c).l "mm" ≠ y := fun e => by
      have gt := sum_ge s c tdA y
      rw [e] at htc; omega
    simp [Store.set_def, hne]

/-- A write to `mexe[y]` by a CPU `k` in `tdA` for `y` leaves every
other CPU's `GlobOK` standing. -/
theorem glob_mexe_td (h : Inv s) {k c : Fin n} (hck : c ≠ k) {y u : Nat}
    (hy : 1 ≤ y) (ht : 1 ≤ tdA (s.cpu k) y) :
    GlobOK (s.g.set "mexe" y u) (s.cpu c) := by
  obtain ⟨qc, qa0, qa1, qn, qs, qt, qex⟩ := h.mm y hy
  have om1 := h.mlive1 y
  have gt := sum_ge s k tdA y
  refine (h.glob c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    (fun _ => by simp [Store.set_def]) (fun hu => ?_) (fun he => ?_) (fun hp => ?_)
    (fun _ => by simp [Store.set_def])
  · have hth := thr_at h c (Or.inl (by unfold forkUsesE at hu; unfold usesP; omega))
    have huse := (h.glob c).uses (by unfold forkUsesE at hu; unfold usesP; omega)
    have g2 := grpOf_pos s.g _ _ hth.2.1 huse
    have hne : (s.cpu c).l "mm" ≠ y := fun e => by rw [e] at g2; omega
    simp [Store.set_def, hne]
  · have ⟨_, hfc⟩ := exZero_fill h c he
    have hne : (s.cpu c).l "n" ≠ y := fun e => by
      have gf := sum_ge s c fillM y
      rw [e] at hfc; omega
    simp [Store.set_def, hne]
  · have ⟨_, htc⟩ := putAfterEx_tdA h c hp
    have hne : (s.cpu c).l "mm" ≠ y := fun e => by
      have g2 := sum_ge2 s hck tdA y
      rw [e] at htc; omega
    simp [Store.set_def, hne]

/-! ## The tactics -/

set_option hygiene false in
/-- The old clauses of CPU `k`, each read at the pc: its locals'
(`f_gLe` to `f_eoNZ`) and its own words' (`f_cur` to `f_sole`), and
the thread record's bound. -/
macro "mm_facts " hp:ident : tactic =>
  `(tactic| (
    obtain ⟨f_gLe, f_gZ, f_gNZ, f_ptZ, f_ptMm, f_ptNZ, f_lMm, f_me, f_self, f_aLe, f_aB, f_cgC, f_cgB, f_cgLe,
      f_cgNZ, f_cgG, f_nC, f_nNZ, f_sNZ, f_nsNZ, f_sZ, f_nsZ, f_nZ, f_cgZ, f_dead, f_spNZ,
      f_eNZ, f_exNZ, f_evNZ, f_eoNZ⟩ := h.loc k
    obtain ⟨f_cur, f_holds, f_uses, f_usesE, f_exZ, f_putExZ, f_sole⟩ := h.glob k
    have f_boxB := h.boxB
    cut_simp [$hp:ident, holdsL, exZeroP, usesP, forkUsesE, putAfterEx, NG, NM] at f_gLe f_gZ f_gNZ f_ptZ f_ptMm f_ptNZ f_lMm f_me f_self f_aLe f_aB f_cgC f_cgB f_cgLe f_cgNZ f_cgG f_nC f_nNZ f_sNZ f_nsNZ f_sZ f_nsZ f_nZ f_cgZ f_dead f_spNZ f_eNZ f_exNZ f_evNZ f_eoNZ f_cur f_holds f_uses f_usesE f_exZ f_putExZ f_sole f_boxB))

open Lean.Parser.Tactic in
/-- The simp set that reads a role or a clause at a CPU record. -/
syntax "mm_rd " "[" simpLemma,* "]" (location)? : tactic

macro_rules
  | `(tactic| mm_rd [$ls,*] $[$loc]?) =>
    `(tactic| simp only [$ls,*, heldM, fillM, alM, tdA, tdB, ffM, heldS, heldV, thrT, gW, exT, rsvW,
      holdsL, exZeroP, usesP, forkUsesE, putAfterEx, NG, NM,
      upd_apply, Store.set_def, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true,
      false_and, and_false, true_or, or_true, false_or, or_false, true_implies, false_implies,
      implies_true, not_true_eq_false, not_false_eq_true, ↓reduceIte, ite_true, ite_false,
      Nat.add_zero, Nat.zero_add, ne_eq, and_self, or_self] $[$loc]?)

open Lean.Parser.Tactic in
/-- The simp set that reads the new memory's words as the old one's. -/
syntax "mm_w " "[" simpLemma,* "]" (location)? : tactic

macro_rules
  | `(tactic| mm_w [$ls,*] $[$loc]?) =>
    `(tactic| simp only [$ls,*, Store.set_def, grpOf_set, mmOf_set, exOf_set, String.reduceEq, ne_eq,
      not_false_eq_true, not_true_eq_false, and_self, and_true, true_and, false_and, and_false,
      ↓reduceIte, ite_true, ite_false, NM, NG, true_implies, false_implies, implies_true,
      Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.add_zero, Nat.zero_add] $[$loc]?)

/-- What `choose` draws is below its bound. -/
theorem ch_lt (v b : Nat) (hb : 0 < b) : (if v < b then v else 0) < b := by
  split <;> omega

set_option hygiene false in
/-- The last step of a clause's goal. -/
macro "mm_fin" : tactic =>
  `(tactic| (first | assumption | omega | (simp_all; done) | (simp_all <;> omega) |
      exact ch_lt _ _ (by decide) | exact Nat.le_of_lt_succ (ch_lt _ _ (by decide)) |
      exact Nat.le_of_lt (ch_lt _ _ (by decide))))

set_option hygiene false in
/-- One clause of `LocOK` or `GlobOK` at the new record. -/
macro "mm_cl " hp:ident : tactic => `(tactic| (
  first
  | (intro hh
     (try mm_rd [$hp:ident] at hh ⊢) <;> mm_fin)
  | ((try mm_rd [$hp:ident]) <;> mm_fin)))

set_option hygiene false in
/-- `k`'s roles of a kind are what they were. -/
macro "mm_roles " hp:ident : tactic => `(tactic| (
  intro x hx
  have hx0 : x ≠ 0 := by omega
  have hx0' : (0 : Nat) ≠ x := by omega
  (try mm_rd [$hp:ident, hx0, hx0']) <;> (try simp_all) <;> (try omega)))

set_option hygiene false in
/-- A step that writes no shared word, after `step_simp`. -/
macro "mm_loc1 " hp:ident : tactic => `(tactic| (
  refine Inv.of_step h k _ _ rfl ?_ ?_ (fun c _ => h.glob c)
    (mm_keep h (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) ?_) h.mlive1 h.mliveB
    (sp_keep h (fun _ => ⟨rfl, rfl⟩) ?_) h.slive1
    (vn_keep h (fun _ => ⟨rfl, rfl, rfl⟩) ?_)
    (gr_keep h (fun _ => ⟨rfl, rfl⟩) rfl ?_) (box_keep h rfl ?_) h.boxB
    (ex_keep h (fun _ => rfl) ?_) h.ex1
  · constructor <;> mm_cl $hp
  · constructor <;> mm_cl $hp
  · mm_roles $hp
  · mm_roles $hp
  · mm_roles $hp
  · mm_roles $hp
  · (try mm_rd [$hp:ident]) <;> (try simp_all)
  · mm_roles $hp))

set_option hygiene false in
/-- An instruction that writes no shared word and is no branch. -/
macro "mm_loc " hp:ident : tactic => `(tactic| (
  mm_facts $hp
  step_simp $hp prog_eq
  mm_loc1 $hp))

set_option hygiene false in
/-- A `choose`. -/
macro "mm_ch " hp:ident : tactic => `(tactic| mm_loc $hp)

set_option hygiene false in
/-- A pc no run reaches: the jump after a `ret`. -/
macro "mm_dead " hp:ident : tactic =>
  `(tactic| exact ((h.loc k).dead (by simp [$hp:ident])).elim)

set_option hygiene false in
/-- A branch. -/
macro "mm_br " hp:ident : tactic => `(tactic| (
  mm_facts $hp
  step_simp $hp prog_eq
  split <;> rename_i hc <;> mm_loc1 $hp))

/-! ## An instruction that writes a shared word

The kinds it does not touch are kept (`mmK%` to `boxBK%`, each a
term of `Inv.of_step`'s list); the kind it does is split at the mm,
the space, the vnode or the group written (`mm_mm`, `mm_spc`,
`mm_vn`, `mm_gr`): the old clauses there and `k`'s two values of
each role, then `omega`. -/

set_option hygiene false in
macro "frK%" : term => `((fun c _ => (h.glob c).same (fun i => by simp [Store.set_def])))
set_option hygiene false in
macro "mmK% " hp:ident : term =>
  `((mm_keep h (fun i => by simp [Store.set_def]) (by mm_roles $hp)))
set_option hygiene false in
macro "ml1K%" : term => `((fun x => by simpa [Store.set_def] using h.mlive1 x))
set_option hygiene false in
macro "mlBK%" : term => `((fun x hx => by simpa [Store.set_def] using h.mliveB x hx))
set_option hygiene false in
macro "spK% " hp:ident : term =>
  `((sp_keep h (fun i => by simp [Store.set_def]) (by mm_roles $hp)))
set_option hygiene false in
macro "sl1K%" : term => `((fun x => by simpa [Store.set_def] using h.slive1 x))
set_option hygiene false in
macro "vnK% " hp:ident : term =>
  `((vn_keep h (fun i => by simp [Store.set_def]) (by mm_roles $hp)))
set_option hygiene false in
macro "grK% " hp:ident : term =>
  `((gr_keep h (fun i => by simp [Store.set_def]) (by simp [Store.set_def]) (by mm_roles $hp)))
set_option hygiene false in
macro "boxK% " hp:ident : term =>
  `((box_keep h (by simp [Store.set_def]) (by mm_rd [$hp:ident])))
set_option hygiene false in
macro "boxBK%" : term => `((by simpa [Store.set_def] using h.boxB))
set_option hygiene false in
macro "exK% " hp:ident : term =>
  `((ex_keep h (fun i => by simp [Store.set_def]) (by mm_roles $hp)))
set_option hygiene false in
macro "ex1K%" : term => `((fun x => by simpa [Store.set_def] using h.ex1 x))

open Lean.Parser.Tactic in
/-- The clauses of every mm, the one written being `I`. -/
syntax "mm_mm " ident term:max " [" simpLemma,* "]" : tactic

set_option hygiene false in
macro_rules
  | `(tactic| mm_mm $hp:ident $I:term [$fs,*]) => `(tactic| (
    intro x hx H F A TA TB FF e1 e2 e3 e4 e5 e6
    have hx0 : x ≠ 0 := by omega
    have hx0' : (0 : Nat) ≠ x := by omega
    obtain ⟨oc, oa0, oa1, on, os, ot, oex⟩ := h.mm x hx
    have om1 := h.mlive1 x
    by_cases hxi : $I = x
    · subst hxi
      (try mm_rd [$hp:ident, hx0, hx0', $fs,*] at e1 e2 e3 e4 e5 e6)
      constructor <;> (try mm_w [hx0, $fs,*]) <;> omega
    · have hxi' : ¬ x = $I := fun e => hxi e.symm
      (try mm_rd [$hp:ident, hx0, hx0', hxi, hxi', $fs,*] at e1 e2 e3 e4 e5 e6)
      constructor <;> (try mm_w [hxi, hxi', $fs,*]) <;> omega))

open Lean.Parser.Tactic in
/-- The clause of every space, no space word of an mm written, the
space written being `I`. -/
syntax "mm_spc " ident term:max " [" simpLemma,* "]" : tactic

set_option hygiene false in
macro_rules
  | `(tactic| mm_spc $hp:ident $I:term [$fs,*]) => `(tactic| (
    intro x hx HS e1
    have hx0 : x ≠ 0 := by omega
    have hx0' : (0 : Nat) ≠ x := by omega
    have o := h.space x hx
    have o1 := h.slive1 x
    by_cases hxi : $I = x
    · subst hxi
      (try mm_rd [$hp:ident, hx0, hx0', $fs,*] at e1)
      (try mm_w [hx0, $fs,*]) <;> omega
    · have hxi' : ¬ x = $I := fun e => hxi e.symm
      (try mm_rd [$hp:ident, hx0, hx0', hxi, hxi', $fs,*] at e1)
      (try mm_w [hxi, hxi', $fs,*]) <;> omega))

open Lean.Parser.Tactic in
/-- The clause of every vnode, no exe word of an mm written, the
vnode written being `I`. -/
syntax "mm_vn " ident term:max " [" simpLemma,* "]" : tactic

set_option hygiene false in
macro_rules
  | `(tactic| mm_vn $hp:ident $I:term [$fs,*]) => `(tactic| (
    intro x hx HV e1
    have hx0 : x ≠ 0 := by omega
    have hx0' : (0 : Nat) ≠ x := by omega
    have o := h.vnode x hx
    by_cases hxi : $I = x
    · subst hxi
      (try mm_rd [$hp:ident, hx0, hx0', $fs,*] at e1)
      (try mm_w [hx0, $fs,*]) <;> omega
    · have hxi' : ¬ x = $I := fun e => hxi e.symm
      (try mm_rd [$hp:ident, hx0, hx0', hxi, hxi', $fs,*] at e1)
      (try mm_w [hxi, hxi', $fs,*]) <;> omega))

open Lean.Parser.Tactic in
/-- The clauses of every group, the one written being `I`. -/
syntax "mm_gr " ident term:max " [" simpLemma,* "]" : tactic

set_option hygiene false in
macro_rules
  | `(tactic| mm_gr $hp:ident $I:term [$fs,*]) => `(tactic| (
    intro x hx hx2 T W e1 e2
    have hx0 : x ≠ 0 := by omega
    have hx0' : (0 : Nat) ≠ x := by omega
    obtain ⟨otb, otn, og0, og1⟩ := h.gr x hx hx2
    have hx3 : x ≤ 3 := hx2
    by_cases hxi : $I = x
    · subst hxi
      (try mm_rd [$hp:ident, hx0, hx0', $fs,*] at e1 e2)
      constructor <;> (try mm_w [hx0, $fs,*]) <;> omega
    · have hxi' : ¬ x = $I := fun e => hxi e.symm
      (try mm_rd [$hp:ident, hx0, hx0', hxi, hxi', $fs,*] at e1 e2)
      constructor <;> (try mm_w [hxi, hxi', $fs,*]) <;> omega))

open Lean.Parser.Tactic in
/-- The clause of every group's mark, the group written being `I`:
what this CPU had and has of it, and that what one has is at most the
sum. -/
syntax "mm_ex " ident term:max " [" simpLemma,* "]" : tactic

set_option hygiene false in
macro_rules
  | `(tactic| mm_ex $hp:ident $I:term [$fs,*]) => `(tactic| (
    intro x hx X e1
    have hx0 : x ≠ 0 := by omega
    have hx0' : (0 : Nat) ≠ x := by omega
    have o := h.ex x hx
    have o1 := h.ex1 x
    have g1 := sum_ge s k exT x
    by_cases hxi : $I = x
    · subst hxi
      (try mm_rd [$hp:ident, hx0, hx0', $fs,*] at e1 g1)
      (try mm_w [hx0, $fs,*]) <;> omega
    · have hxi' : ¬ x = $I := fun e => hxi e.symm
      (try mm_rd [$hp:ident, hx0, hx0', hxi, hxi', $fs,*] at e1 g1)
      (try mm_w [hxi, hxi', $fs,*]) <;> omega))

end Proc.Mm
