-- Copyright 2026 Pebblebed Management Company, LLC.
import files.vnode_inv

/-!
# files/vnode_gauge.lean

What files/vnode.lean's invariant reads, as lemmas, for
files/vcount.lean, which sees that program as one half of a larger
one. The invariant says of a vnode's count and of the references kept
elsewhere (`ext`) one thing only, the equation `vcount`; no clause of
a CPU reads either word, and of the locals `ext` was loaded into it
reads only that `e` is not zero before the exchange and whether the
exchange succeeded (`ok = e`). So:

* `Eqv`: two CPU records the invariant cannot tell apart;
* `Inv.rebuild`, `Inv.regauge`: the invariant of one state carries to
  another whose CPUs are such, whose file and mount words agree, and
  in which the count's equation holds: the count and `ext` may differ;
* `Inv.park`: a CPU at the loop's top may change everything but its
  file, the hand included, the equation following.

Nothing here changes what vnode_inv.lean proves; these are its
invariant's own facts.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Vn
open Model

variable {n : Nat}

/-- Two CPU records the invariant cannot tell apart: the same but for
the scratch locals `_`, `e` and `ok`, of which it reads that `e` is not
zero at the exchange that takes a reference back (pcs 25, 121),
whether that exchange succeeded (pcs 26, 122) and whether an
allocation's or a make's compare-and-swap found zero (pcs 7, 53, 100,
172, 185). -/
structure Eqv (c c' : Cpu) : Prop where
  pc : c'.pc = c.pc
  id : c'.id = c.id
  at_ : c'.l "at" = c.l "at"
  c_ : c'.l "c" = c.l "c"
  cur : c'.l "cur" = c.l "cur"
  dir : c'.l "dir" = c.l "dir"
  f : c'.l "f" = c.l "f"
  hf : c'.l "hf" = c.l "hf"
  hv : c'.l "hv" = c.l "hv"
  lnk : c'.l "lnk" = c.l "lnk"
  ls : c'.l "ls" = c.l "ls"
  m : c'.l "m" = c.l "m"
  mf : c'.l "mf" = c.l "mf"
  mv : c'.l "mv" = c.l "mv"
  nf : c'.l "nf" = c.l "nf"
  nm : c'.l "nm" = c.l "nm"
  ov : c'.l "ov" = c.l "ov"
  r : c'.l "r" = c.l "r"
  root : c'.l "root" = c.l "root"
  sn : c'.l "sn" = c.l "sn"
  sq : c'.l "sq" = c.l "sq"
  start : c'.l "start" = c.l "start"
  stk : c'.l "stk" = c.l "stk"
  v : c'.l "v" = c.l "v"
  w : c'.l "w" = c.l "w"
  x : c'.l "x" = c.l "x"
  e25 : (c.pc = 25 ∨ c.pc = 121) → c.l "e" ≠ 0 → c'.l "e" ≠ 0
  oke : (c.pc = 26 ∨ c.pc = 122) → ((c'.l "ok" = c'.l "e") = (c.l "ok" = c.l "e"))
  ok0 : (c.pc = 7 ∨ c.pc = 53 ∨ c.pc = 100 ∨ c.pc = 172 ∨ c.pc = 185) → ((c'.l "ok" = 0) = (c.l "ok" = 0))

theorem Eqv.rfl' (c : Cpu) : Eqv c c :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, fun _ h => h, fun _ => rfl, fun _ => rfl⟩

/-- Records that agree on the pc, the index and every local but the
scratch ones are such, given the three facts about those. -/
theorem Eqv.of_locals {c c' : Cpu} (hpc : c'.pc = c.pc) (hid : c'.id = c.id)
    (hl : ∀ x, x ≠ "_" → x ≠ "e" → x ≠ "ok" → c'.l x = c.l x)
    (e25 : (c.pc = 25 ∨ c.pc = 121) → c.l "e" ≠ 0 → c'.l "e" ≠ 0)
    (oke : (c.pc = 26 ∨ c.pc = 122) → ((c'.l "ok" = c'.l "e") = (c.l "ok" = c.l "e")))
    (ok0 : (c.pc = 7 ∨ c.pc = 53 ∨ c.pc = 100 ∨ c.pc = 172 ∨ c.pc = 185) → ((c'.l "ok" = 0) = (c.l "ok" = 0))) :
    Eqv c c' :=
  ⟨hpc, hid, hl _ (by decide) (by decide) (by decide), hl _ (by decide) (by decide) (by decide),
   hl _ (by decide) (by decide) (by decide), hl _ (by decide) (by decide) (by decide),
   hl _ (by decide) (by decide) (by decide), hl _ (by decide) (by decide) (by decide),
   hl _ (by decide) (by decide) (by decide), hl _ (by decide) (by decide) (by decide),
   hl _ (by decide) (by decide) (by decide), hl _ (by decide) (by decide) (by decide),
   hl _ (by decide) (by decide) (by decide), hl _ (by decide) (by decide) (by decide),
   hl _ (by decide) (by decide) (by decide), hl _ (by decide) (by decide) (by decide),
   hl _ (by decide) (by decide) (by decide), hl _ (by decide) (by decide) (by decide),
   hl _ (by decide) (by decide) (by decide), hl _ (by decide) (by decide) (by decide),
   hl _ (by decide) (by decide) (by decide), hl _ (by decide) (by decide) (by decide),
   hl _ (by decide) (by decide) (by decide), hl _ (by decide) (by decide) (by decide),
   hl _ (by decide) (by decide) (by decide), hl _ (by decide) (by decide) (by decide), e25, oke, ok0⟩

section roles
variable {c c' : Cpu} (e : Eqv c c')
include e

theorem Eqv.okAt (p : Nat) (hp : p = 7 ∨ p = 53 ∨ p = 100 ∨ p = 172 ∨ p = 185) :
    (c.pc = p ∧ c'.l "ok" = 0) = (c.pc = p ∧ c.l "ok" = 0) := by
  by_cases h : c.pc = p
  · rw [e.ok0 (by omega)]
  · simp only [h, false_and]

theorem Eqv.okeAt (p : Nat) (hp : p = 26 ∨ p = 122) :
    (c.pc = p ∧ c'.l "ok" = c'.l "e") = (c.pc = p ∧ c.l "ok" = c.l "e") := by
  by_cases h : c.pc = p
  · rw [e.oke (by omega)]
  · simp only [h, false_and]

theorem Eqv.allocWin : allocWin c' = allocWin c := by
  by_cases hp : c.pc = 53 ∨ c.pc = 100
  · have := e.ok0 (by omega)
    simp only [Vn.allocWin, e.pc, this]
  · simp only [Vn.allocWin, e.pc, hp, false_and]

theorem Eqv.fillLive : fillLive c' = fillLive c := by
  simp only [Vn.fillLive, e.pc, e.nf]

theorem Eqv.tearA : tearA c' = tearA c := by
  simp only [Vn.tearA, e.pc, e.sn, e.ov]

theorem Eqv.tearB : tearB c' = tearB c := by
  simp only [Vn.tearB, e.pc, e.sn, e.ov]

theorem Eqv.fstake (t : Nat) : fstake c' t = fstake c t := by
  simp only [Vn.fstake, e.allocWin, e.fillLive, e.tearA, e.tearB, e.nf, e.f]

theorem Eqv.mfill : mfill c' = mfill c := by
  simp only [Vn.mfill, e.pc, e.nm, e.okAt 172 (by omega)]

theorem Eqv.rdRoot : rdRoot c' = rdRoot c := by simp only [Vn.rdRoot, e.pc]
theorem Eqv.rdCov : rdCov c' = rdCov c := by simp only [Vn.rdCov, e.pc]

theorem Eqv.putHeld (b : Nat) : putHeld c' b = putHeld c b := by
  simp only [Vn.putHeld, e.pc, e.sn, e.ov]

theorem Eqv.heldL : heldL c' = heldL c := by
  unfold Vn.heldL
  simp only [e.pc, e.root, e.start, e.x, e.putHeld]

theorem Eqv.heldW1 : heldW1 c' = heldW1 c := by
  unfold Vn.heldW1
  simp only [e.pc, e.root, e.cur, e.dir, e.putHeld]

theorem Eqv.heldW2 : heldW2 c' = heldW2 c := by
  unfold Vn.heldW2
  simp only [e.pc, e.x, e.c_, e.w, e.v, e.r, e.lnk, e.putHeld]

theorem Eqv.heldP : heldP c' = heldP c := by
  unfold Vn.heldP
  simp only [e.pc, e.root, e.cur, e.dir, e.x, e.c_, e.w, e.r, e.putHeld]

theorem Eqv.heldS : heldS c' = heldS c := by
  unfold Vn.heldS
  simp only [e.pc, e.stk]

theorem Eqv.heldV : heldV c' = heldV c := by
  unfold Vn.heldV
  simp only [e.pc, e.hv, e.mv, e.v, e.x, e.at_, e.root, e.putHeld, e.heldL, e.heldW1, e.heldW2, e.heldP, e.heldS,
    e.okAt 7 (by omega), e.okAt 185 (by omega), e.okeAt 26 (by omega)]

theorem Eqv.heldF : heldF c' = heldF c := by
  unfold Vn.heldF
  simp only [e.pc, e.hf, e.nf, e.f, e.mf, e.r, e.putHeld, e.okeAt 122 (by omega)]

theorem Eqv.readsAt (w : String) (i : Nat) : readsAt c' w i = readsAt c w i := by
  simp only [Vn.readsAt, e.pc, e.fstake, e.mfill, e.rdRoot, e.rdCov, e.f, e.nm, e.x, e.m]

end roles

theorem LocOK.congr {c c' : Cpu} (h : LocOK c) (e : Eqv c c') : LocOK c' := by
  have hE := h.eNZ
  cases h
  constructor <;>
    (simp only [e.pc, e.id, e.at_, e.c_, e.cur, e.dir, e.f, e.hf, e.hv, e.lnk, e.ls, e.m, e.mf, e.mv, e.nf, e.nm,
      e.ov, e.r, e.root, e.sn, e.sq, e.start, e.stk, e.v, e.w, e.x]
     first | assumption | exact fun hp => e.e25 hp (hE hp))

theorem GlobOK.congr {g : Store} {c c' : Cpu} (h : GlobOK g c) (e : Eqv c c') : GlobOK g c' := by
  cases h
  constructor <;>
    (simp only [e.pc, e.id, e.at_, e.c_, e.cur, e.dir, e.f, e.hf, e.hv, e.lnk, e.ls, e.m, e.mf, e.mv, e.nf, e.nm,
      e.ov, e.r, e.root, e.sn, e.sq, e.start, e.stk, e.v, e.w, e.x, e.allocWin, e.fillLive, e.tearA, e.tearB, e.mfill,
      e.rdRoot, e.rdCov]; assumption)

/-- The words the invariant reads beside a vnode's count and `ext`. -/
def vnWord (w : String) : Prop :=
  w = "flive" ∨ w = "frefs" ∨ w = "fv" ∨ w = "fext" ∨ w = "mlive" ∨ w = "mcov" ∨ w = "mroot"

theorem readsAt_word {c : Cpu} {w : String} {i : Nat} (h : readsAt c w i) : vnWord w := by
  unfold readsAt at h; unfold vnWord
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · rcases h with h | h | h <;> simp [h]
  · simp [h]
  · rcases h with h | h | h <;> simp [h]
  · simp [h]
  · simp [h]

/-- The invariant, of a state put together from another's: the CPUs'
own clauses given, their stakes and file references the same, the
file and mount words the same, and the count's equation. -/
theorem Inv.rebuild {s : Sys n} (h : Inv s) (g' : Store) (cv : Fin n → Cpu)
    (hloc : ∀ c, LocOK (cv c)) (hglob : ∀ c, GlobOK g' (cv c))
    (hst : ∀ c t, fstake (cv c) t = fstake (s.cpu c) t)
    (hmf : ∀ c, mfill (cv c) = mfill (s.cpu c))
    (hnm : ∀ c, mfill (s.cpu c) → (cv c).l "nm" = (s.cpu c).l "nm")
    (hF : ∀ c t, 1 ≤ t → (heldF (cv c)).count t = (heldF (s.cpu c)).count t)
    (hg : ∀ w i, vnWord w → g' w i = s.g w i)
    (hv : ∀ x, 1 ≤ x → g' "vcnt" x =
      g' "ext" x + countBelow g' "fv" x FB + countBelow g' "mroot" x MB + countBelow g' "mcov" x MB +
      cpuSum cv (fun c => (heldV c).count x)) :
    Inv { s with g := g', cpu := cv } where
  loc := hloc
  glob := hglob
  fexcl := fun c c₂ t hcc h1 h2 => by
    simp only [hst] at h1 h2; exact h.fexcl c c₂ t hcc h1 h2
  mexcl := fun c c₂ hcc h1 h2 e => by
    simp only [hmf] at h1 h2
    simp only [hnm c h1, hnm c₂ h2] at e
    exact h.mexcl c c₂ hcc h1 h2 e
  vcount := hv
  fcount := fun t ht => by
    simp only
    rw [hg "frefs" t (by simp [vnWord]), hg "fext" t (by simp [vnWord]), h.fcount t ht]
    congr 1
    unfold cpuSum; congr 1
    exact List.map_congr_left (fun c _ => (hF c t ht).symm)
  fdead := fun t ht e => by
    simp only at e ⊢
    rw [hg "flive" t (by simp [vnWord])] at e
    rw [hg "frefs" t (by simp [vnWord]), hg "fv" t (by simp [vnWord])]; exact h.fdead t ht e
  mdead := fun m hm e => by
    simp only at e ⊢
    rw [hg "mlive" m (by simp [vnWord])] at e
    rw [hg "mroot" m (by simp [vnWord]), hg "mcov" m (by simp [vnWord])]; exact h.mdead m hm e

/-- The invariant carries to a state whose CPUs it cannot tell from
this one's, whose file and mount words agree, and in which the count's
equation holds. -/
theorem Inv.regauge {s s' : Sys n} (h : Inv s) (hc : ∀ c, Eqv (s.cpu c) (s'.cpu c))
    (hg : ∀ w i, vnWord w → s'.g w i = s.g w i) (hx : s'.ctx = s.ctx)
    (hv : ∀ x, 1 ≤ x → s'.g "vcnt" x =
      s'.g "ext" x + countBelow s'.g "fv" x FB + countBelow s'.g "mroot" x MB + countBelow s'.g "mcov" x MB +
      cpuSum s'.cpu (fun c => (heldV c).count x)) :
    Inv s' := by
  have := h.rebuild s'.g s'.cpu
    (fun c => (h.loc c).congr (hc c))
    (fun c => ((h.glob c).frame (fun w i hr => hg w i (readsAt_word hr))).congr (hc c))
    (fun c t => (hc c).fstake t) (fun c => (hc c).mfill) (fun c _ => (hc c).nm)
    (fun c t _ => by rw [(hc c).heldF]) hg hv
  rw [← hx] at this
  exact this

/-! ## A CPU at the loop's top -/

/-- At the loop's top the CPU's clauses are the bounds on the files
and mounts it names. -/
theorem LocOK.top {c : Cpu} (hp : c.pc = 0) (hnf : c.l "nf" ≤ NF) (hf : c.l "f" ≤ NF) (hhf : c.l "hf" ≤ NF)
    (hnm : c.l "nm" ≤ NM) (hm : c.l "m" ≤ NM) : LocOK c := by
  constructor <;> first
    | exact hnf | exact hf | exact hhf | exact hnm | exact hm
    | omega
    | (intro hh; exfalso; omega)

theorem top_roles {c : Cpu} (hp : c.pc = 0) :
    ¬ allocWin c ∧ ¬ fillLive c ∧ ¬ tearA c ∧ ¬ tearB c ∧ ¬ mfill c ∧ ¬ rdRoot c ∧ ¬ rdCov c := by
  simp only [allocWin, fillLive, tearA, tearB, mfill, rdRoot, rdCov, hp]; omega

theorem top_fstake {c : Cpu} (hp : c.pc = 0) (t : Nat) : ¬ fstake c t := by
  have := top_roles hp
  simp only [fstake, this.1, this.2.1, this.2.2.1, this.2.2.2.1, false_and, or_self, not_false_eq_true]

theorem top_heldV {c : Cpu} (hp : c.pc = 0) : heldV c = [c.l "hv"] := by
  simp [heldV, heldL, heldW1, heldW2, heldP, heldS, putHeld, hp]

theorem top_heldF {c : Cpu} (hp : c.pc = 0) : heldF c = [c.l "hf"] := by
  simp [heldF, putHeld, hp]

theorem GlobOK.top {g : Store} {c : Cpu} (hp : c.pc = 0) : GlobOK g c := by
  have hr := top_roles hp
  constructor <;> first
    | (intro hh; exact absurd hh hr.1)
    | (intro hh; exact absurd hh hr.2.1)
    | (intro hh; exact absurd hh hr.2.2.1)
    | (intro hh; exact absurd hh hr.2.2.2.1)
    | (intro hh; exact absurd hh hr.2.2.2.2.1)
    | (intro hh; exact absurd hh hr.2.2.2.2.2.1)
    | (intro hh; exact absurd hh hr.2.2.2.2.2.2)
    | (intro hh; exfalso; omega)

/-- A CPU at the loop's top may become any other record there with
the same file in its hand: its vnode hand may change, the equation
following. -/
theorem Inv.park {s : Sys n} (h : Inv s) (k : Fin n) (hp : (s.cpu k).pc = 0) (c' : Cpu) (g' : Store)
    (hp' : c'.pc = 0) (hhf : c'.l "hf" = (s.cpu k).l "hf")
    (hnf : c'.l "nf" ≤ NF) (hf : c'.l "f" ≤ NF) (hnm : c'.l "nm" ≤ NM) (hm : c'.l "m" ≤ NM)
    (hg : ∀ w i, vnWord w → g' w i = s.g w i)
    (hv : ∀ x, 1 ≤ x → g' "vcnt" x =
      g' "ext" x + countBelow g' "fv" x FB + countBelow g' "mroot" x MB + countBelow g' "mcov" x MB +
      cpuSum (upd s.cpu k c') (fun c => (heldV c).count x)) :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  have hl := h.loc k
  have hloc' : LocOK c' := LocOK.top hp' hnf hf (hhf ▸ hl.bHf) hnm hm
  have hr := top_roles hp
  have hr' := top_roles hp'
  refine h.rebuild g' (upd s.cpu k c') (fun c => ?_) (fun c => ?_) (fun c t => ?_) (fun c => ?_)
    (fun c hm' => ?_) (fun c t ht => ?_) hg hv
  · by_cases hck : c = k
    · subst hck; simpa using hloc'
    · simpa [upd_ne _ _ _ _ hck] using h.loc c
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact GlobOK.top hp'
    · simp only [upd_ne _ _ _ _ hck]
      exact (h.glob c).frame (fun w i hr => hg w i (readsAt_word hr))
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]
      exact propext ⟨fun x => absurd x (top_fstake hp' t), fun x => absurd x (top_fstake hp t)⟩
    · simp [upd_ne _ _ _ _ hck]
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]
      exact propext ⟨fun x => absurd x hr'.2.2.2.2.1, fun x => absurd x hr.2.2.2.2.1⟩
    · simp [upd_ne _ _ _ _ hck]
  · by_cases hck : c = k
    · subst hck; exact absurd hm' hr.2.2.2.2.1
    · simp [upd_ne _ _ _ _ hck]
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]
      rw [top_heldF hp', top_heldF hp, hhf]
    · simp [upd_ne _ _ _ _ hck]

end Files.Vn
