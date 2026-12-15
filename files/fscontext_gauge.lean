-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fscontext_reach

/-!
# files/fscontext_gauge.lean

What files/fscontext.lean's invariant reads, as lemmas, for
files/vcount.lean, which sees that program as one half of a larger
one. The invariant says of a vnode's count one thing only, the
equation `vcount`; no clause of a CPU reads the count, and none reads
the locals a count was loaded into (`ov` and `sn` but as "the exchange
succeeded", `ok` but as "it was zero", `_` never). So:

* `Eqv`: two CPU records the invariant cannot tell apart;
* `Inv.rebuild`, `Inv.regauge`: the invariant of one state carries to
  another whose CPUs are such, whose context words agree, and in which
  the equation holds: the counts may differ throughout;
* `Inv.park`: a CPU at the loop's top may change everything but its
  share, the hand included, the equation following;
* `Inv.make_refused`: the test's own "make a vnode" finding the count
  not zero changes nothing;
* `put_holds`: at a vnode_put's exchange the CPU holds the vnode.

Nothing here changes what fscontext_inv.lean proves; these are its
invariant's own facts.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Fsc
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat}

/-- Two CPU records the invariant cannot tell apart: the same but for
the scratch locals `_`, `ov`, `sn` and `ok`, of which it reads whether
the last exchange succeeded (`sn = ov`), the context's count where a
put of a context tests it for the last (pcs 166, 169, 170), and
whether an allocation's or a make's compare-and-swap found zero (pcs
10, 32, 92). -/
structure Eqv (c c' : Cpu) : Prop where
  pc : c'.pc = c.pc
  id : c'.id = c.id
  bx : c'.l "bx" = c.l "bx"
  f : c'.l "f" = c.l "f"
  fc : c'.l "fc" = c.l "fc"
  hv : c'.l "hv" = c.l "hv"
  l : c'.l "l" = c.l "l"
  me : c'.l "me" = c.l "me"
  mv : c'.l "mv" = c.l "mv"
  nt : c'.l "nt" = c.l "nt"
  nv : c'.l "nv" = c.l "nv"
  old : c'.l "old" = c.l "old"
  pt : c'.l "pt" = c.l "pt"
  pv : c'.l "pv" = c.l "pv"
  root : c'.l "root" = c.l "root"
  self : c'.l "self" = c.l "self"
  src : c'.l "src" = c.l "src"
  tab : c'.l "tab" = c.l "tab"
  op : c'.l "op" = c.l "op"
  so : (c'.l "sn" = c'.l "ov") = (c.l "sn" = c.l "ov")
  ov1 : (c.pc = 166 ∨ c.pc = 169 ∨ c.pc = 170) → c'.l "ov" = c.l "ov"
  ok0 : (c.pc = 10 ∨ c.pc = 32 ∨ c.pc = 92) → ((c'.l "ok" = 0) = (c.l "ok" = 0))

theorem Eqv.rfl' (c : Cpu) : Eqv c c :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, fun _ => rfl, fun _ => rfl⟩

/-- Records that agree on the pc, the index and every local but the
scratch ones are such, given the three facts about those. -/
theorem Eqv.of_locals {c c' : Cpu} (hpc : c'.pc = c.pc) (hid : c'.id = c.id)
    (hl : ∀ x, x ≠ "_" → x ≠ "ov" → x ≠ "sn" → x ≠ "ok" → c'.l x = c.l x)
    (so : (c'.l "sn" = c'.l "ov") = (c.l "sn" = c.l "ov"))
    (ov1 : (c.pc = 166 ∨ c.pc = 169 ∨ c.pc = 170) → c'.l "ov" = c.l "ov")
    (ok0 : (c.pc = 10 ∨ c.pc = 32 ∨ c.pc = 92) → ((c'.l "ok" = 0) = (c.l "ok" = 0))) : Eqv c c' :=
  ⟨hpc, hid, hl _ (by decide) (by decide) (by decide) (by decide),
   hl _ (by decide) (by decide) (by decide) (by decide), hl _ (by decide) (by decide) (by decide) (by decide),
   hl _ (by decide) (by decide) (by decide) (by decide), hl _ (by decide) (by decide) (by decide) (by decide),
   hl _ (by decide) (by decide) (by decide) (by decide), hl _ (by decide) (by decide) (by decide) (by decide),
   hl _ (by decide) (by decide) (by decide) (by decide), hl _ (by decide) (by decide) (by decide) (by decide),
   hl _ (by decide) (by decide) (by decide) (by decide), hl _ (by decide) (by decide) (by decide) (by decide),
   hl _ (by decide) (by decide) (by decide) (by decide), hl _ (by decide) (by decide) (by decide) (by decide),
   hl _ (by decide) (by decide) (by decide) (by decide), hl _ (by decide) (by decide) (by decide) (by decide),
   hl _ (by decide) (by decide) (by decide) (by decide), hl _ (by decide) (by decide) (by decide) (by decide), so, ov1, ok0⟩

section roles
variable {c c' : Cpu} (e : Eqv c c')
include e

theorem Eqv.holdsL : holdsL c' = holdsL c := by
  simp only [Fsc.holdsL, hCp, hCw, hRt, hSc, e.pc, e.old]

theorem Eqv.fillLive : fillLive c' = fillLive c := by
  simp only [Fsc.fillLive, e.pc, e.nt]

theorem Eqv.allocWin : allocWin c' = allocWin c := by
  by_cases hp : c.pc = 10 ∨ c.pc = 32
  · have := e.ok0 (by omega)
    simp only [Fsc.allocWin, e.pc, this]
  · simp only [Fsc.allocWin, e.pc, hp, false_and]

theorem Eqv.tearing : tearing c' = tearing c := by
  by_cases hp : c.pc = 166 ∨ c.pc = 169 ∨ c.pc = 170
  · have a := e.ov1 hp
    have b := e.so
    rw [a] at b
    simp only [Fsc.tearing, e.pc, a, b]
  · have h1 : ¬ (c.pc = 166 ∨ c.pc = 169) := by omega
    have h2 : ¬ c.pc = 170 := by omega
    simp only [Fsc.tearing, e.pc, h1, h2, false_and]

theorem Eqv.stake (t : Nat) : stake c' t = stake c t := by
  simp only [Fsc.stake, e.holdsL, e.fillLive, e.allocWin, e.tearing, e.l, e.nt, e.fc]

theorem Eqv.fillStake (t : Nat) : fillStake c' t = fillStake c t := by
  simp only [Fsc.fillStake, e.fillLive, e.allocWin, e.tearing, e.nt, e.fc]

theorem Eqv.putHeld (b : Nat) : putHeld c' b = putHeld c b := by
  simp only [Fsc.putHeld, e.pc, ne_eq, e.so]

theorem Eqv.pvDropped : pvDropped c' = pvDropped c := by
  simp only [Fsc.pvDropped, e.pc, e.so]

theorem Eqv.ptDropped : ptDropped c' = ptDropped c := by
  simp only [Fsc.ptDropped, e.pc, e.so]

theorem Eqv.heldV : heldV c' = heldV c := by
  have h92 : (c.pc = 92 ∧ c'.l "ok" = 0) = (c.pc = 92 ∧ c.l "ok" = 0) := by
    by_cases hp : c.pc = 92
    · rw [e.ok0 (by omega)]
    · simp only [hp, false_and]
  unfold Fsc.heldV
  simp only [e.pc, e.hv, e.mv, e.f, e.root, e.pv, e.putHeld, e.pvDropped, h92]

theorem Eqv.heldC : heldC c' = heldC c := by
  unfold Fsc.heldC
  simp only [e.pc, e.tab, e.pt, e.nt, e.bx, e.ptDropped]

theorem Eqv.readsAt (w : String) (i : Nat) : readsAt c' w i = readsAt c w i := by
  simp only [Fsc.readsAt, e.pc, e.id, e.holdsL, e.l, e.stake, e.fillLive, e.allocWin, e.tearing, e.nt, e.fc]

end roles

theorem LocOK.congr {c c' : Cpu} (h : LocOK c) (e : Eqv c c') : LocOK c' := by
  cases h
  constructor <;>
    (simp only [e.pc, e.id, e.op, e.bx, e.f, e.fc, e.hv, e.l, e.me, e.mv, e.nt, e.nv, e.old, e.pt, e.pv, e.root,
      e.self, e.src, e.tab]; assumption)

theorem GlobOK.congr {g : Store} {c c' : Cpu} (h : GlobOK g c) (e : Eqv c c') : GlobOK g c' := by
  cases h
  constructor <;>
    (simp only [e.pc, e.id, e.op, e.bx, e.f, e.fc, e.hv, e.l, e.me, e.mv, e.nt, e.nv, e.old, e.pt, e.pv, e.root,
      e.self, e.src, e.tab, e.holdsL, e.fillLive, e.allocWin, e.tearing]; assumption)

/-- The words the invariant reads beside a vnode's count. -/
def ctxWord (w : String) : Prop :=
  w = "current" ∨ w = "owner" ∨ w = "slot" ∨ w = "refs" ∨ w = "clive" ∨ w = "box"

theorem readsAt_word {c : Cpu} {w : String} {i : Nat} (h : readsAt c w i) : ctxWord w := by
  unfold readsAt at h; unfold ctxWord
  rcases h with h | h | h | h | h <;> simp [h.1]

/-- The invariant, of a state put together from another's: the CPUs'
own clauses given, their stakes and shares the same, the context words
the same, and the count's equation. -/
theorem Inv.rebuild {s : Sys n} (h : Inv s) (g' : Store) (cv : Fin n → Cpu)
    (hid : ∀ c, (cv c).id = (s.cpu c).id)
    (hloc : ∀ c, LocOK (cv c)) (hglob : ∀ c, GlobOK g' (cv c))
    (hst : ∀ c t, stake (cv c) t = stake (s.cpu c) t)
    (hfs : ∀ c t, fillStake (cv c) t = fillStake (s.cpu c) t)
    (hC : ∀ c t, 1 ≤ t → (heldC (cv c)).count t = (heldC (s.cpu c)).count t)
    (hg : ∀ w i, ctxWord w → g' w i = s.g w i)
    (hv : ∀ x, 1 ≤ x → g' "vcnt" x = countBelow g' "slot" x SB + cpuSum cv (fun c => (heldV c).count x)) :
    Inv { s with g := g', cpu := cv } where
  ids := fun c => (hid c).trans (h.ids c)
  loc := hloc
  glob := hglob
  excl := fun c c₂ t hcc h1 h2 => by
    simp only [hst] at h1 h2; exact h.excl c c₂ t hcc h1 h2
  vcount := hv
  ccount := fun t ht => by
    have e1 := hg "refs" t (by simp [ctxWord])
    have e2 := hg "box" 0 (by simp [ctxWord])
    have e3 : cpuSum cv (fun c => (heldC c).count t) = cpuSum s.cpu (fun c => (heldC c).count t) :=
      cpuSum_congr (fun c => hC c t ht)
    simp only [e1, e2, e3]
    exact h.ccount t ht
  boxB := by simp only; rw [hg "box" 0 (by simp [ctxWord])]; exact h.boxB
  clive1 := fun t => by simp only; rw [hg "clive" t (by simp [ctxWord])]; exact h.clive1 t
  dead := fun t ht htn e => by
    simp only at e ⊢
    rw [hg "clive" t (by simp [ctxWord])] at e
    obtain ⟨a, b⟩ := h.dead t ht htn e
    refine ⟨by rw [hg "refs" t (by simp [ctxWord])]; exact a, fun j hj => ?_⟩
    rw [hg "slot" _ (by simp [ctxWord])]; exact b j hj
  nz := fun t ht htn e => by
    simp only at e ⊢
    rw [hg "clive" t (by simp [ctxWord])] at e
    rcases h.nz t ht htn e with ⟨c, hc⟩ | hf
    · exact Or.inl ⟨c, by rw [hfs]; exact hc⟩
    · refine Or.inr ?_
      unfold full at hf ⊢
      rw [hg "slot" _ (by simp [ctxWord]), hg "slot" _ (by simp [ctxWord])]; exact hf

/-- The invariant carries to a state whose CPUs it cannot tell from
this one's, whose context words agree, and in which the count's
equation holds. -/
theorem Inv.regauge {s s' : Sys n} (h : Inv s) (hc : ∀ c, Eqv (s.cpu c) (s'.cpu c))
    (hg : ∀ w i, ctxWord w → s'.g w i = s.g w i) (hx : s'.ctx = s.ctx)
    (hv : ∀ x, 1 ≤ x → s'.g "vcnt" x = countBelow s'.g "slot" x SB + cpuSum s'.cpu (fun c => (heldV c).count x)) :
    Inv s' := by
  have := h.rebuild s'.g s'.cpu (fun c => (hc c).id)
    (fun c => (h.loc c).congr (hc c))
    (fun c => (GlobOK.frame (h.loc c) (h.glob c) (fun w i hr => hg w i (readsAt_word hr))).congr (hc c))
    (fun c t => (hc c).stake t) (fun c t => (hc c).fillStake t)
    (fun c t _ => by rw [(hc c).heldC]) hg hv
  rw [← hx] at this
  exact this

/-! ## A CPU at the loop's top -/

/-- At the loop's top the CPU's clauses are the bounds on the contexts
it names and that the round's drops are empty. -/
theorem LocOK.top {c : Cpu} (hp : c.pc = 2) (htab : c.l "tab" ≤ NC) (hnt : c.l "nt" ≤ NC)
    (hfc : c.l "fc" ≤ NC) (hsrc : c.l "src" ≤ NC) (hpt : c.l "pt" = 0) (hpv : c.l "pv" = 0) : LocOK c := by
  constructor <;> first
    | exact htab | exact hnt | exact hfc | exact hsrc
    | (intro _; exact hpt) | (intro _; exact hpv) | (rw [hpt]; exact Nat.zero_le _)
    | omega
    | (intro hh; exfalso; omega)

theorem top_roles {c : Cpu} (hp : c.pc = 2) :
    ¬ holdsL c ∧ ¬ fillLive c ∧ ¬ allocWin c ∧ ¬ tearing c := by
  simp only [holdsL, hCp, hCw, hRt, hSc, fillLive, allocWin, tearing, hp]; omega

theorem top_stake {c : Cpu} (hp : c.pc = 2) (t : Nat) : ¬ stake c t := by
  have := top_roles hp
  simp only [stake, this.1, this.2.1, this.2.2.1, this.2.2.2, false_and, or_self, not_false_eq_true]

theorem top_fillStake {c : Cpu} (hp : c.pc = 2) (t : Nat) : ¬ fillStake c t := by
  have := top_roles hp
  simp only [fillStake, this.2.1, this.2.2.1, this.2.2.2, false_and, or_self, not_false_eq_true]

theorem top_heldV {c : Cpu} (hp : c.pc = 2) : heldV c = [c.l "hv", c.l "pv"] := by
  simp [heldV, putHeld, pvDropped, hp]

theorem top_heldC {c : Cpu} (hp : c.pc = 2) : heldC c = [c.l "tab", c.l "pt"] := by
  simp [heldC, ptDropped, hp]

theorem GlobOK.top {g : Store} {c : Cpu} (hp : c.pc = 2) (hcur : g "current" c.id = c.id + 1) : GlobOK g c := by
  have hr := top_roles hp
  constructor <;> first
    | (intro _; exact hcur)
    | (intro hh; exact absurd hh hr.1)
    | (intro hh; exact absurd hh hr.2.1)
    | (intro hh; exact absurd hh hr.2.2.1)
    | (intro hh; exact absurd hh hr.2.2.2)
    | (intro hh; exfalso; omega)

/-- A CPU at the loop's top may become any other record there with
the same share of its context: its hand may change, the equation
following. -/
theorem Inv.park {s : Sys n} (h : Inv s) (k : Fin n) (hp : (s.cpu k).pc = 2) (c' : Cpu) (g' : Store)
    (hp' : c'.pc = 2) (hid : c'.id = (s.cpu k).id) (htab : c'.l "tab" = (s.cpu k).l "tab")
    (hnt : c'.l "nt" ≤ NC) (hfc : c'.l "fc" ≤ NC) (hsrc : c'.l "src" ≤ NC)
    (hpt : c'.l "pt" = 0) (hpv : c'.l "pv" = 0)
    (hg : ∀ w i, ctxWord w → g' w i = s.g w i)
    (hv : ∀ x, 1 ≤ x → g' "vcnt" x = countBelow g' "slot" x SB +
      cpuSum (upd s.cpu k c') (fun c => (heldV c).count x)) :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  have hl := h.loc k
  have hloc' : LocOK c' := LocOK.top hp' (htab ▸ hl.bTab) hnt hfc hsrc hpt hpv
  refine h.rebuild g' (upd s.cpu k c') (fun c => ?_) (fun c => ?_) (fun c => ?_) (fun c t => ?_)
    (fun c t => ?_) (fun c t ht => ?_) hg hv
  · by_cases hck : c = k
    · subst hck; simpa using hid
    · simp [upd_ne _ _ _ _ hck]
  · by_cases hck : c = k
    · subst hck; simpa using hloc'
    · simpa [upd_ne _ _ _ _ hck] using h.loc c
  · by_cases hck : c = k
    · subst hck
      simp only [upd_same]
      refine GlobOK.top hp' ?_
      rw [hg "current" _ (by simp [ctxWord]), hid]; exact (h.glob c).cur (by omega)
    · simp only [upd_ne _ _ _ _ hck]
      exact GlobOK.frame (h.loc c) (h.glob c) (fun w i hr => hg w i (readsAt_word hr))
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]
      exact propext ⟨fun x => absurd x (top_stake hp' t), fun x => absurd x (top_stake hp t)⟩
    · simp [upd_ne _ _ _ _ hck]
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]
      exact propext ⟨fun x => absurd x (top_fillStake hp' t), fun x => absurd x (top_fillStake hp t)⟩
    · simp [upd_ne _ _ _ _ hck]
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]
      rw [top_heldC hp', top_heldC hp, htab, hpt, hl.ptZ (by omega)]
    · simp [upd_ne _ _ _ _ hck]

/-! ## The test's make, refused; a put's hold -/

/-- At a vnode_put's exchange the CPU holds the vnode it puts. -/
theorem put_holds {c : Cpu} (hl : LocOK c)
    (hp : c.pc = 150 ∨ c.pc = 153 ∨ c.pc = 176 ∨ c.pc = 179 ∨ c.pc = 184 ∨ c.pc = 187 ∨ c.pc = 195 ∨
      c.pc = 198) : 1 ≤ (heldV c).count (c.l "f") := by
  refine count_pos_of_mem ?_
  have hf := hl.fPv
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp <;>
    simp [heldV, putHeld, pvDropped, hp] <;> simp [hf (by omega)]

/-- The test's "make a vnode" whose compare-and-swap found the count
not zero: nothing but the CPU's `ok` and its pc changes. (The program
does this when the count is not zero; the lemma is that the invariant
does not ask why the exchange failed.) -/
theorem Inv.make_refused {s : Sys n} (h : Inv s) (k : Fin n) (hp : (s.cpu k).pc = 91) (a : Nat) (ha : a ≠ 0) :
    Inv { s with g := s.g,
                 cpu := upd s.cpu k { pc := 92, id := (s.cpu k).id, l := upd (s.cpu k).l "ok" a } } := by
  have hl := h.loc k
  have hg := h.glob k
  have hloc' : LocOK ({ pc := 92, id := (s.cpu k).id, l := upd (s.cpu k).l "ok" a } : Cpu) := by
    cases hl
    constructor <;> simp_all [upd_apply]
  have hroles : ∀ c : Cpu, (c.pc = 91 ∨ c.pc = 92) → ¬ holdsL c ∧ ¬ fillLive c ∧ ¬ allocWin c ∧ ¬ tearing c := by
    intro c hc
    simp only [holdsL, hCp, hCw, hRt, hSc, fillLive, allocWin, tearing]; omega
  have hr := hroles (s.cpu k) (Or.inl hp)
  have hr' := hroles ({ pc := 92, id := (s.cpu k).id, l := upd (s.cpu k).l "ok" a } : Cpu) (Or.inr rfl)
  have hglob' : GlobOK s.g ({ pc := 92, id := (s.cpu k).id, l := upd (s.cpu k).l "ok" a } : Cpu) := by
    have hcur := hg.cur (by omega)
    constructor <;> first
      | (intro _; exact hcur)
      | (intro hh; exact absurd hh hr'.1)
      | (intro hh; exact absurd hh hr'.2.1)
      | (intro hh; exact absurd hh hr'.2.2.1)
      | (intro hh; exact absurd hh hr'.2.2.2)
      | (intro hh; exfalso; simp only at hh; omega)
  have hV : heldV ({ pc := 92, id := (s.cpu k).id, l := upd (s.cpu k).l "ok" a } : Cpu) = heldV (s.cpu k) := by
    simp [heldV, putHeld, pvDropped, hp, upd_apply, ha]
  refine h.rebuild s.g _ (fun c => ?_) (fun c => ?_) (fun c => ?_) (fun c t => ?_) (fun c t => ?_)
    (fun c t _ => ?_) (fun _ _ _ => rfl) (fun x hx => ?_)
  · by_cases hck : c = k
    · subst hck; simp
    · simp [upd_ne _ _ _ _ hck]
  · by_cases hck : c = k
    · subst hck; simpa using hloc'
    · simpa [upd_ne _ _ _ _ hck] using h.loc c
  · by_cases hck : c = k
    · subst hck; simpa using hglob'
    · simpa [upd_ne _ _ _ _ hck] using h.glob c
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]
      refine propext ⟨fun x => ?_, fun x => ?_⟩
      · simp only [stake, hr'.1, hr'.2.1, hr'.2.2.1, hr'.2.2.2, false_and, or_self] at x
      · simp only [stake, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, false_and, or_self] at x
    · simp [upd_ne _ _ _ _ hck]
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]
      refine propext ⟨fun x => ?_, fun x => ?_⟩
      · simp only [fillStake, hr'.2.1, hr'.2.2.1, hr'.2.2.2, false_and, or_self] at x
      · simp only [fillStake, hr.2.1, hr.2.2.1, hr.2.2.2, false_and, or_self] at x
    · simp [upd_ne _ _ _ _ hck]
  · by_cases hck : c = k
    · subst hck; simp [heldC, ptDropped, hp, upd_apply]
    · simp [upd_ne _ _ _ _ hck]
  · have e := h.vcount x hx
    have e2 := cpuSum_upd s.cpu k ({ pc := 92, id := (s.cpu k).id, l := upd (s.cpu k).l "ok" a } : Cpu)
      (fun c => (heldV c).count x)
    simp only [hV] at e2
    omega

end Files.Fsc
