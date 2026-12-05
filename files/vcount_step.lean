-- Copyright 2026 Pebblebed Management Company, LLC.
import files.vcount

/-!
# files/vcount_step.lean

The step theorem of files/vcount.lean's joined invariant, by where
the stepping CPU is: at the loop's own instructions (`step_glue`),
entering a round (`step_enter`), inside vnode's round (`step_inV`,
`step_exitV`), inside fscontext's (`step_inF`). The header of
vcount.lean has the argument.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Vc
open Model Files.Join Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat}

/-! ## Bookkeeping -/

theorem upd_same_val {α : Type} (f : Fin n → α) (k : Fin n) (a : α) (h : a = f k) : upd f k a = f := by
  subst h; exact upd_eq_self f k

theorem cfOf_upd (s : Sys n) (k : Fin n) (c' : Cpu) (g : Store) (x : Nat → Ctxt) :
    cfOf ({ g := g, cpu := upd s.cpu k c', ctx := x } : Sys n) = upd (cfOf s) k (viewF c') := by
  funext c; by_cases h : c = k
  · subst h; simp [cfOf]
  · simp [cfOf, upd_ne _ _ _ _ h]

theorem cvOf_upd (s : Sys n) (k : Fin n) (c' : Cpu) (g : Store) (x : Nat → Ctxt) :
    cvOf ({ g := g, cpu := upd s.cpu k c', ctx := x } : Sys n) = upd (cvOf s) k (viewV c') := by
  funext c; by_cases h : c = k
  · subst h; simp [cvOf]
  · simp [cvOf, upd_ne _ _ _ _ h]

/-- What fscontext accounts for moves with one CPU's view. -/
theorem fside_upd (g : Store) (cf : Fin n → Cpu) (k : Fin n) (c' : Cpu) (x : Nat) :
    fside g (upd cf k c') x + (Fsc.heldV (cf k)).count x = fside g cf x + (Fsc.heldV c').count x := by
  have := cpuSum_upd cf k c' (fun c => (Fsc.heldV c).count x)
  simp only [fside] at this ⊢; omega

/-- And reads memory only at the contexts' words. -/
theorem fside_g {g g' : Store} (cf : Fin n → Cpu) (h : ∀ i, g' "slot" i = g "slot" i) (x : Nat) :
    fside g' cf x = fside g cf x := by
  simp only [fside, countBelow_congr Fsc.SB (fun j _ => h j)]

theorem ctxW_iff (w : String) : Fsc.ctxWord w ↔ ctxW w = true := by
  simp [Fsc.ctxWord, ctxW, or_assoc]

theorem vnW_iff (w : String) : Vn.vnWord w ↔ vnW w = true := by
  simp [Vn.vnWord, vnW, or_assoc]

/-! ## Parking a CPU in a view -/

/-- vnode's invariant when a CPU parked at the top of its view
changes hands: `Vn.Inv.park`, of a view. -/
theorem parkV {S : Sys n} (h : Vn.Inv S) (k : Fin n) (hp : (S.cpu k).pc = 0) (c' : Cpu) (g : Store)
    (fs : Nat → Nat) (hp' : c'.pc = 0) (hhf : c'.l "hf" = (S.cpu k).l "hf")
    (hnf : c'.l "nf" ≤ Vn.NF) (hf : c'.l "f" ≤ Vn.NF) (hnm : c'.l "nm" ≤ Vn.NM) (hm : c'.l "m" ≤ Vn.NM)
    (hg : ∀ w i, Vn.vnWord w → g w i = S.g w i)
    (hv : ∀ x, 1 ≤ x → g "vcnt" x =
      g "ext" x + fs x + countBelow g "fv" x Vn.FB + countBelow g "mroot" x Vn.MB +
      countBelow g "mcov" x Vn.MB + cpuSum (upd S.cpu k c') (fun c => (Vn.heldV c).count x)) :
    Vn.Inv (mkV g (upd S.cpu k c') fs S.ctx) :=
  h.park k hp c' (over (fun i a => a + fs i) "ext" g) hp' hhf hnf hf hnm hm
    (fun w i hw => by rw [over_ne _ _ _ (vnWord_ne hw).1]; exact hg w i hw)
    (fun x hx => by
      rw [over_same, over_ne _ _ _ (by decide), countBelow_over _ _ _ (by decide),
        countBelow_over _ _ _ (by decide), countBelow_over _ _ _ (by decide)]
      have := hv x hx; omega)

/-- fscontext's invariant when a CPU parked at the top of its view
changes hands: `Fsc.Inv.park`, of a view. -/
theorem parkF {S : Sys n} (h : Fsc.Inv S) (k : Fin n) (hp : (S.cpu k).pc = 2) (c' : Cpu) (g : Store)
    (hp' : c'.pc = 2) (hid : c'.id = (S.cpu k).id) (htab : c'.l "tab" = (S.cpu k).l "tab")
    (hnt : c'.l "nt" ≤ Fsc.NC) (hfc : c'.l "fc" ≤ Fsc.NC) (hsrc : c'.l "src" ≤ Fsc.NC)
    (hpt : c'.l "pt" = 0) (hpv : c'.l "pv" = 0)
    (hg : ∀ w i, Fsc.ctxWord w → g w i = S.g w i) :
    Fsc.Inv (mkF g (upd S.cpu k c') S.ctx) :=
  h.park k hp c' (over (fun i _ => fside g (upd S.cpu k c') i) "vcnt" g) hp' hid htab hnt hfc hsrc hpt hpv
    (fun w i hw => by rw [over_ne _ _ _ (ctxWord_ne hw)]; exact hg w i hw)
    (fun x _ => by rw [over_same, countBelow_over _ _ _ (by decide)]; rfl)

/-! ## The loop's own instructions -/

/-- A step that leaves memory and both views of the stepping CPU as
they were keeps the invariant. -/
theorem glue_finish {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (hv : viewV c' = viewV (s.cpu k)) (hf : viewF c' = viewF (s.cpu k)) (hpc : c'.pc ≤ 902)
    (hz : (c'.pc = 4 ∨ c'.pc = 5) → c'.l "f" = 0) :
    Inv { s with g := s.g, cpu := upd s.cpu k c' } := by
  have e1 : cvOf ({ s with g := s.g, cpu := upd s.cpu k c' } : Sys n) = cvOf s := by
    rw [cvOf_upd]; exact upd_same_val _ _ _ hv
  have e2 : cfOf ({ s with g := s.g, cpu := upd s.cpu k c' } : Sys n) = cfOf s := by
    rw [cfOf_upd]; exact upd_same_val _ _ _ hf
  refine ⟨fun c => ?_, fun c => ?_, ?_, ?_⟩
  · by_cases hc : c = k
    · subst hc; simpa using hpc
    · simpa [upd_ne _ _ _ _ hc] using h.pcB c
  · by_cases hc : c = k
    · subst hc; simpa using hz
    · simpa [upd_ne _ _ _ _ hc] using h.fZ c
  · have : piV ({ s with g := s.g, cpu := upd s.cpu k c' } : Sys n) = piV s := by
      simp only [piV, e1, e2]
    rw [this]; exact h.vn
  · have : piF ({ s with g := s.g, cpu := upd s.cpu k c' } : Sys n) = piF s := by
      simp only [piF, e2]
    rw [this]; exact h.fsc

theorem keepV_upd (b : Bool) (l : String → Nat) (x : String) (a : Nat)
    (hx : x ≠ "hf" ∧ x ≠ "nf" ∧ x ≠ "nm" ∧ x ≠ "m" ∧ x ≠ "hv") : keepV b (upd l x a) = keepV b l := by
  funext y; unfold keepV
  by_cases hy : y = x
  · subst hy; simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2]
  · simp [upd_ne _ _ _ _ hy]

theorem keepF_upd (l : String → Nat) (x : String) (a : Nat)
    (hx : x ≠ "tab" ∧ x ≠ "pt" ∧ x ≠ "pv" ∧ x ≠ "nt" ∧ x ≠ "fc" ∧ x ≠ "src") : keepF (upd l x a) = keepF l := by
  funext y; unfold keepF
  by_cases hy : y = x
  · subst hy; simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2]
  · simp [upd_ne _ _ _ _ hy]

set_option maxRecDepth 8000 in
theorem step_glue {s : Sys n} (h : Inv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 2 ∨ (s.cpu k).pc = 3 ∨ (s.cpu k).pc = 4 ∨ (s.cpu k).pc = 902) :
    Inv (step progA s k v) := by
  rcases hp with hp | hp | hp | hp
  · have hi : progA[(s.cpu k).pc]? = some (.br .tt 903) := by rw [hp, progA_eq]; rfl
    rw [step_plain hi rfl]
    exact glue_finish h k _ (by simp [execInstr, Cond.eval, viewV, inV, inF, hp])
      (by simp [execInstr, Cond.eval, viewF, hp]) (by simp [execInstr, Cond.eval, hp])
      (by simp [execInstr, Cond.eval, hp])
  · have hi : progA[(s.cpu k).pc]? = some (.assign "f" (.lit 0)) := by rw [hp, progA_eq]; rfl
    rw [step_plain hi rfl]
    exact glue_finish h k _
      (by simp [execInstr, viewV, inV, inF, hp, keepV_upd _ _ "f" _ (by decide)])
      (by simp [execInstr, viewF, hp, keepF_upd _ "f" _ (by decide)]) (by simp [execInstr, hp])
      (by simp [execInstr, Expr.eval, hp])
  · have hi : progA[(s.cpu k).pc]? = some (.choose "side" (.lit 2)) := by rw [hp, progA_eq]; rfl
    rw [step_plain hi rfl]
    have hz := h.fZ k (Or.inl hp)
    exact glue_finish h k _
      (by simp [execInstr, viewV, inV, inF, hp, keepV_upd _ _ "side" _ (by decide)])
      (by simp [execInstr, viewF, hp, keepF_upd _ "side" _ (by decide)]) (by simp [execInstr, hp])
      (by simp [execInstr, hp, upd_apply, hz])
  · have hi : progA[(s.cpu k).pc]? = some (.jmp 2) := by rw [hp, progA_eq]; rfl
    rw [step_plain hi rfl]
    exact glue_finish h k _ (by simp [execInstr, viewV, inV, inF, hp])
      (by simp [execInstr, viewF, hp]) (by simp [execInstr]) (by simp [execInstr])

/-! ## Assembling the invariant after a step -/

theorem piV_upd (s : Sys n) (k : Fin n) (c' : Cpu) (g' : Store) :
    piV ({ s with g := g', cpu := upd s.cpu k c' } : Sys n) =
      mkV g' (upd (cvOf s) k (viewV c')) (fside g' (upd (cfOf s) k (viewF c'))) s.ctx := by
  simp only [piV, cvOf_upd, cfOf_upd]

theorem piF_upd (s : Sys n) (k : Fin n) (c' : Cpu) (g' : Store) :
    piF ({ s with g := g', cpu := upd s.cpu k c' } : Sys n) = mkF g' (upd (cfOf s) k (viewF c')) s.ctx := by
  simp only [piF, cfOf_upd]

theorem Inv.after {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hpc : c'.pc ≤ 902) (hz : c'.pc ≠ 4 ∧ c'.pc ≠ 5)
    (hvn : Vn.Inv (mkV g' (upd (cvOf s) k (viewV c')) (fside g' (upd (cfOf s) k (viewF c'))) s.ctx))
    (hf : Fsc.Inv (mkF g' (upd (cfOf s) k (viewF c')) s.ctx)) :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  refine ⟨fun c => ?_, fun c => ?_, by rw [piV_upd]; exact hvn, by rw [piF_upd]; exact hf⟩
  · by_cases hc : c = k
    · subst hc; simpa using hpc
    · simpa [upd_ne _ _ _ _ hc] using h.pcB c
  · by_cases hc : c = k
    · subst hc; simp only [upd_same]; intro hh; omega
    · simpa [upd_ne _ _ _ _ hc] using h.fZ c

theorem cfOf_self (s : Sys n) (k : Fin n) : upd (cfOf s) k (viewF (s.cpu k)) = cfOf s :=
  upd_same_val _ _ _ rfl

theorem cvOf_self (s : Sys n) (k : Fin n) : upd (cvOf s) k (viewV (s.cpu k)) = cvOf s :=
  upd_same_val _ _ _ rfl

theorem count1 (a x : Nat) : ([a] : List Nat).count x = if a = x then 1 else 0 := by
  by_cases h : a = x <;> simp [h]

theorem count2 (a b x : Nat) : ([a, b] : List Nat).count x = (if a = x then 1 else 0) + (if b = x then 1 else 0) := by
  by_cases h : a = x <;> by_cases h' : b = x <;> simp [h, h']

theorem vheld_402 {c : Cpu} (hp : c.pc = 697) : Vn.heldV c = [c.l "hv"] := by
  simp [Vn.heldV, Vn.heldL, Vn.heldW1, Vn.heldW2, Vn.heldP, Vn.heldS, Vn.putHeld, hp]

theorem fheld_top {c : Cpu} (hp : c.pc = 2 ∨ c.pc = 3 ∨ c.pc = 202) : Fsc.heldV c = [c.l "hv", c.l "pv"] := by
  rcases hp with hp | hp | hp <;> simp [Fsc.heldV, Fsc.putHeld, Fsc.pvDropped, hp]

/-- vnode's view is at its loop's top with the CPU's hand, at the
loop's own pcs. -/
theorem viewV_glue {c : Cpu} (hp : (2 ≤ c.pc ∧ c.pc ≤ 5) ∨ c.pc = 902) :
    viewV c = { pc := 0, id := c.id, l := keepV true c.l } := by
  have h1 : ¬ inV c.pc := by unfold inV; omega
  have h2 : ¬ inF c.pc := by unfold inF; omega
  simp [viewV, h1, h2]

theorem viewV_inF {c : Cpu} (hp : inF c.pc) : viewV c = { pc := 0, id := c.id, l := keepV false c.l } := by
  have h1 : ¬ inV c.pc := by unfold inV; unfold inF at hp; omega
  simp [viewV, h1, hp]

theorem viewV_inV {c : Cpu} (hp : inV c.pc) : viewV c = { c with pc := c.pc - 5 } := by
  simp [viewV, hp]

theorem viewF_out {c : Cpu} (hp : 2 ≤ c.pc) (hp' : c.pc ≤ 702 ∨ c.pc = 902) :
    viewF c = { pc := 2, id := c.id, l := keepF c.l } := by
  have h1 : ¬ c.pc ≤ 1 := by omega
  have h2 : ¬ (703 ≤ c.pc ∧ c.pc ≤ 901) := by omega
  simp [viewF, h1, h2]

theorem viewF_in {c : Cpu} (hp : 703 ≤ c.pc ∧ c.pc ≤ 901) : viewF c = { c with pc := c.pc - 700 } := by
  have h1 : ¬ c.pc ≤ 1 := by omega
  simp [viewF, h1, hp]

theorem viewF_lo {c : Cpu} (h : c.pc ≤ 1) : viewF c = c := by simp [viewF, h]

theorem viewF_else {c : Cpu} (h : ¬ c.pc ≤ 1) (h' : ¬ (703 ≤ c.pc ∧ c.pc ≤ 901)) :
    viewF c = { pc := 2, id := c.id, l := keepF c.l } := by simp [viewF, h, h']

theorem keepV_hf (b : Bool) (l : String → Nat) : keepV b l "hf" = l "hf" := by simp [keepV]
theorem keepV_nf (b : Bool) (l : String → Nat) : keepV b l "nf" = l "nf" := by simp [keepV]
theorem keepV_nm (b : Bool) (l : String → Nat) : keepV b l "nm" = l "nm" := by simp [keepV]
theorem keepV_m (b : Bool) (l : String → Nat) : keepV b l "m" = l "m" := by simp [keepV]
theorem keepV_f (b : Bool) (l : String → Nat) : keepV b l "f" = 0 := by simp [keepV]
theorem keepV_hv_t (l : String → Nat) : keepV true l "hv" = l "hv" := by simp [keepV]
theorem keepV_hv_f (l : String → Nat) : keepV false l "hv" = 0 := by simp [keepV]
theorem keepF_tab (l : String → Nat) : keepF l "tab" = l "tab" := by simp [keepF]
theorem keepF_pt (l : String → Nat) : keepF l "pt" = l "pt" := by simp [keepF]
theorem keepF_pv (l : String → Nat) : keepF l "pv" = l "pv" := by simp [keepF]
theorem keepF_nt (l : String → Nat) : keepF l "nt" = l "nt" := by simp [keepF]
theorem keepF_fc (l : String → Nat) : keepF l "fc" = l "fc" := by simp [keepF]
theorem keepF_src (l : String → Nat) : keepF l "src" = l "src" := by simp [keepF]
theorem keepF_hv (l : String → Nat) : keepF l "hv" = 0 := by simp [keepF]

/-- vnode's invariant of a view, from a state of vnode's program that
has it: CPUs it cannot tell apart, every word but `ext` the same, and
`ext` there the view's. -/
theorem V_finish {S : Sys n} (hS : Vn.Inv S) (g : Store) (cv : Fin n → Cpu) (fs : Nat → Nat)
    (hc : ∀ c, Vn.Eqv (S.cpu c) (cv c)) (hw : ∀ w i, w ≠ "ext" → g w i = S.g w i)
    (he : ∀ i, S.g "ext" i = g "ext" i + fs i) : Vn.Inv (mkV g cv fs S.ctx) := by
  refine mkV_inv hS g cv fs hc (fun w i hw' => hw w i (vnWord_ne hw').1) (fun x hx => ?_)
  have e := hS.vcount x hx
  rw [he, ← hw "vcnt" x (by decide),
    ← countBelow_congr (g := S.g) (g' := g) Vn.FB (fun j _ => hw "fv" j (by decide)),
    ← countBelow_congr (g := S.g) (g' := g) Vn.MB (fun j _ => hw "mroot" j (by decide)),
    ← countBelow_congr (g := S.g) (g' := g) Vn.MB (fun j _ => hw "mcov" j (by decide)),
    ← cpuSum_congr (cpu := S.cpu) (cpu' := cv) (h := fun c => (Vn.heldV c).count x)
      (fun c => by rw [(hc c).heldV])] at e
  omega

/-! ## Leaving vnode's round, and entering a round -/

set_option maxRecDepth 8000 in
theorem step_exitV {s : Sys n} (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 702) :
    Inv (step progA s k v) := by
  have hi : progA[(s.cpu k).pc]? = some (.jmp 902) := by rw [hp, progA_eq]; rfl
  rw [step_plain hi rfl]
  simp only [execInstr]
  have hvw : viewV (s.cpu k) = { s.cpu k with pc := 697 } := by
    rw [viewV_inV (by unfold inV; omega), hp]
  have hfw : viewF ({ s.cpu k with pc := 902 } : Cpu) = viewF (s.cpu k) := by
    rw [viewF_out (by simp) (by simp), viewF_out (by omega) (by omega)]
  refine h.after k _ _ (by simp) (by simp) ?_ ?_
  · -- vnode: its own jump to the top, then the park
    have hk : ((piV s).cpu k).pc = 697 := by simp [piV, mkV, cvOf, hvw]
    have hiV : Vn.prog[((piV s).cpu k).pc]? = some (.jmp 0) := by rw [hk, Vn.prog_eq]; rfl
    have hA := Vn.inv_step (piV s) k v h.vn
    rw [step_plain hiV rfl] at hA
    simp only [execInstr] at hA
    have hl := hA.loc k
    simp only [upd_same, piV, mkV, cvOf, hvw] at hl
    rw [hfw, cfOf_self, viewV_glue (Or.inr rfl)]
    have := parkV hA k (by simp) ({ pc := 0, id := (s.cpu k).id, l := keepV true (s.cpu k).l } : Cpu) s.g
      (fside s.g (cfOf s)) rfl (by simp [piV, mkV, cvOf, hvw, keepV_hf])
      (by simpa [keepV_nf] using hl.bNf) (by simp [keepV_f]) (by simpa [keepV_nm] using hl.bNm)
      (by simpa [keepV_m] using hl.bM)
      (fun w i hw => by simp only [piV, mkV]; rw [over_ne _ _ _ (vnWord_ne hw).1])
      (fun x hx => by
        have e := h.count x hx
        have e2 := cpuSum_upd (cvOf s) k ({ pc := 0, id := (s.cpu k).id, l := keepV true (s.cpu k).l } : Cpu)
          (fun c => (Vn.heldV c).count x)
        simp only [piV, mkV, upd_twice]
        have a1 : Vn.heldV (cvOf s k) = [(s.cpu k).l "hv"] := by
          simp only [cvOf, hvw]; rw [vheld_402 rfl]
        have a2 : Vn.heldV ({ pc := 0, id := (s.cpu k).id, l := keepV true (s.cpu k).l } : Cpu) =
            [(s.cpu k).l "hv"] := by rw [Vn.top_heldV rfl]; simp [keepV_hv_t]
        simp only [a1, a2] at e2
        omega)
    simpa [piV, mkV, upd_twice] using this
  · rw [hfw, cfOf_self]; exact h.fsc

set_option maxRecDepth 8000 in
theorem step_enter {s : Sys n} (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 5) :
    Inv (step progA s k v) := by
  have hi : progA[(s.cpu k).pc]? = some (.br (.eq (.var "side") (.lit 0)) 703) := by rw [hp, progA_eq]; rfl
  rw [step_plain hi rfl]
  have hlV := h.vn.loc k
  have hlF := h.fsc.loc k
  have hvw : viewV (s.cpu k) = { pc := 0, id := (s.cpu k).id, l := keepV true (s.cpu k).l } :=
    viewV_glue (Or.inl (by omega))
  have hfw : viewF (s.cpu k) = { pc := 2, id := (s.cpu k).id, l := keepF (s.cpu k).l } :=
    viewF_out (by omega) (by omega)
  simp only [piV, mkV, cvOf, hvw] at hlV
  simp only [piF, mkF, cfOf, hfw] at hlF
  have hkV : (piV s).cpu k = { pc := 0, id := (s.cpu k).id, l := keepV true (s.cpu k).l } := by
    simp [piV, mkV, cvOf, hvw]
  have hkF : (piF s).cpu k = { pc := 2, id := (s.cpu k).id, l := keepF (s.cpu k).l } := by
    simp [piF, mkF, cfOf, hfw]
  have a3 : Vn.heldV (cvOf s k) = [(s.cpu k).l "hv"] := by
    simp only [cvOf, hvw]; rw [Vn.top_heldV rfl]; simp [keepV_hv_t]
  by_cases hs : (s.cpu k).l "side" = 0
  · -- into vnode's round: unpark, then vnode's own first instruction
    have e : (execInstr s.g (s.cpu k) v (.br (.eq (.var "side") (.lit 0)) 703)).2 = { s.cpu k with pc := 6 } := by
      simp [execInstr, Cond.eval, Expr.eval, hs, hp]
    rw [e]; simp only [execInstr]
    have hvw' : viewV ({ s.cpu k with pc := 6 } : Cpu) = { pc := 1, id := (s.cpu k).id, l := (s.cpu k).l } := by
      rw [viewV_inV (by unfold inV; simp)]; rfl
    have hfw' : viewF ({ s.cpu k with pc := 6 } : Cpu) = viewF (s.cpu k) := by
      rw [viewF_out (by simp) (by simp), hfw]
    refine h.after k _ _ (by simp) (by simp) ?_ ?_
    · rw [hfw', cfOf_self, hvw']
      have hA := parkV h.vn k (by rw [hkV]) ({ pc := 0, id := (s.cpu k).id, l := (s.cpu k).l } : Cpu) s.g
        (fside s.g (cfOf s)) rfl (by rw [hkV]; simp [keepV_hf])
        (by simpa [keepV_nf] using hlV.bNf) (by rw [h.fZ k (Or.inr hp)]; exact Nat.zero_le _)
        (by simpa [keepV_nm] using hlV.bNm) (by simpa [keepV_m] using hlV.bM)
        (fun w i hw => by simp only [piV, mkV]; rw [over_ne _ _ _ (vnWord_ne hw).1])
        (fun x hx => by
          have e := h.count x hx
          have e2 := cpuSum_upd (cvOf s) k ({ pc := 0, id := (s.cpu k).id, l := (s.cpu k).l } : Cpu)
            (fun c => (Vn.heldV c).count x)
          have a2 : Vn.heldV ({ pc := 0, id := (s.cpu k).id, l := (s.cpu k).l } : Cpu) = [(s.cpu k).l "hv"] :=
            Vn.top_heldV rfl
          simp only [a3, a2] at e2
          simp only [piV, mkV]
          omega)
      have hB := Vn.inv_step _ k v hA
      have hiV : Vn.prog[((mkV s.g (upd (piV s).cpu k ({ pc := 0, id := (s.cpu k).id, l := (s.cpu k).l } : Cpu))
          (fside s.g (cfOf s)) (piV s).ctx).cpu k).pc]? = some (.br .tt 698) := by
        simp only [mkV, upd_same]; rw [Vn.prog_eq]; rfl
      rw [step_plain hiV rfl] at hB
      simpa [execInstr, Cond.eval, mkV, piV, upd_twice] using hB
    · rw [hfw', cfOf_self]; exact h.fsc
  · -- into fscontext's round: the hand changes sides
    have e : (execInstr s.g (s.cpu k) v (.br (.eq (.var "side") (.lit 0)) 703)).2 = { s.cpu k with pc := 703 } := by
      simp [execInstr, Cond.eval, Expr.eval, hs, hp]
    rw [e]; simp only [execInstr]
    have hvw' : viewV ({ s.cpu k with pc := 703 } : Cpu) =
        { pc := 0, id := (s.cpu k).id, l := keepV false (s.cpu k).l } := by
      rw [viewV_inF (by unfold inF; simp)]
    have hfw' : viewF ({ s.cpu k with pc := 703 } : Cpu) = { pc := 3, id := (s.cpu k).id, l := (s.cpu k).l } := by
      rw [viewF_in (by simp)]; rfl
    have hpt : (s.cpu k).l "pt" = 0 := by simpa [keepF_pt] using hlF.ptZ (by simp)
    have hpv : (s.cpu k).l "pv" = 0 := by simpa [keepF_pv] using hlF.pvZ (by simp)
    refine h.after k _ _ (by simp) (by simp) ?_ ?_
    · rw [hfw', hvw']
      have := parkV h.vn k (by rw [hkV]) ({ pc := 0, id := (s.cpu k).id, l := keepV false (s.cpu k).l } : Cpu) s.g
        (fside s.g (upd (cfOf s) k ({ pc := 3, id := (s.cpu k).id, l := (s.cpu k).l } : Cpu))) rfl
        (by rw [hkV]; simp [keepV_hf])
        (by simpa [keepV_nf] using hlV.bNf) (by simp [keepV_f])
        (by simpa [keepV_nm] using hlV.bNm) (by simpa [keepV_m] using hlV.bM)
        (fun w i hw => by simp only [piV, mkV]; rw [over_ne _ _ _ (vnWord_ne hw).1])
        (fun x hx => by
          have e := h.count x hx
          have e1 := fside_upd s.g (cfOf s) k ({ pc := 3, id := (s.cpu k).id, l := (s.cpu k).l } : Cpu) x
          have e2 := cpuSum_upd (cvOf s) k ({ pc := 0, id := (s.cpu k).id, l := keepV false (s.cpu k).l } : Cpu)
            (fun c => (Vn.heldV c).count x)
          have a1 : Fsc.heldV (cfOf s k) = [0, 0] := by
            simp only [cfOf, hfw]; rw [fheld_top (Or.inl rfl)]; simp [keepF_hv, keepF_pv, hpv]
          have a2 : Fsc.heldV ({ pc := 3, id := (s.cpu k).id, l := (s.cpu k).l } : Cpu) =
              [(s.cpu k).l "hv", 0] := by rw [fheld_top (Or.inr (Or.inl rfl))]; simp [hpv]
          have a4 : Vn.heldV ({ pc := 0, id := (s.cpu k).id, l := keepV false (s.cpu k).l } : Cpu) = [0] := by
            rw [Vn.top_heldV rfl]; simp [keepV_hv_f]
          have hx0 : ¬ (0 = x) := by omega
          simp only [a1, a2, a3, a4, count1, count2, hx0, ite_false] at e1 e2
          simp only [piV, mkV]
          by_cases hh : (s.cpu k).l "hv" = x <;> simp only [hh, ite_true, ite_false] at e1 e2 <;> omega)
      simpa [piV, mkV] using this
    · rw [hfw']
      have hB := parkF h.fsc k (by rw [hkF]) ({ pc := 2, id := (s.cpu k).id, l := (s.cpu k).l } : Cpu) s.g rfl
        (by rw [hkF]) (by rw [hkF]; simp [keepF_tab]) (by simpa [keepF_nt] using hlF.bNt)
        (by simpa [keepF_fc] using hlF.bFc) (by simpa [keepF_src] using hlF.bSrc) hpt hpv
        (fun w i hw => by simp only [piF, mkF]; rw [over_ne _ _ _ (ctxWord_ne hw)])
      have hC := Fsc.inv_step _ k v hB
      have hiF : Fsc.progA[((mkF s.g (upd (piF s).cpu k ({ pc := 2, id := (s.cpu k).id, l := (s.cpu k).l } : Cpu))
          (piF s).ctx).cpu k).pc]? = some (.br .tt 203) := by
        simp only [mkF, upd_same]; rw [Fsc.progA_eq]; rfl
      rw [step_plain hiF rfl] at hC
      have hcpu : upd (upd (piF s).cpu k ({ pc := 2, id := (s.cpu k).id, l := (s.cpu k).l } : Cpu)) k
          ({ pc := 3, id := (s.cpu k).id, l := (s.cpu k).l } : Cpu) =
          upd (cfOf s) k ({ pc := 3, id := (s.cpu k).id, l := (s.cpu k).l } : Cpu) := by
        simp [upd_twice, piF, mkF]
      simp only [execInstr, Cond.eval, mkF, upd_same, ite_true] at hC
      have := mkF_inv hC s.g (upd (cfOf s) k ({ pc := 3, id := (s.cpu k).id, l := (s.cpu k).l } : Cpu))
        (fun c => by simp only [hcpu]; exact Fsc.Eqv.rfl' _)
        (fun w i hw => by simp only; rw [over_ne _ _ _ (ctxWord_ne hw)])
      simpa [piF, mkF] using this

/-! ## Inside vnode's round -/

theorem vOK_parts {q : Nat} {ins : Instr} (h : vOK q ins = true) :
    ins.plain = true ∧ (∀ w, wordOf ins = some w → ctxW w = false) ∧
    (∀ x, localOf ins = some x → x ≠ "tab" ∧ x ≠ "pt" ∧ x ≠ "pv" ∧ x ≠ "nt" ∧ x ≠ "fc" ∧ x ≠ "src") ∧
    (∀ t, t ∈ ins.succs q → 1 ≤ t ∧ t ≤ 697) ∧
    (wordOf ins ≠ some "ext" ∨ (q = 16 ∧ ins = extAdd) ∨ (q = 23 ∧ ins = extLoad) ∨ (q = 25 ∧ ins = extCas)) := by
  unfold vOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq,
    ne_eq] at h
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := h
  refine ⟨a, fun w hw => ?_, fun x hx => ?_, d, ?_⟩
  · rw [hw] at b; simpa using b
  · rw [hx] at c; simpa [and_assoc] using c
  · rcases e with ((e | e) | e) | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr e))

theorem keepF_exec (g : Store) (c : Cpu) (v : Nat) (ins : Instr)
    (h : ∀ x, localOf ins = some x → x ≠ "tab" ∧ x ≠ "pt" ∧ x ≠ "pv" ∧ x ≠ "nt" ∧ x ≠ "fc" ∧ x ≠ "src") :
    keepF (execInstr g c v ins).2.l = keepF c.l := by
  funext y; unfold keepF
  by_cases hy : y = "tab" ∨ y = "pt" ∨ y = "pv" ∨ y = "nt" ∨ y = "fc" ∨ y = "src"
  · simp only [hy, ite_true]
    refine exec_l_other g c v ins y (fun e => ?_)
    have := h y e
    rcases hy with r | r | r | r | r | r <;> simp [r] at this
  · simp only [hy, ite_false]

theorem exec_cas_hit (g : Store) (c : Cpu) (v : Nat) (x : String) (r : Ref) (a b : Expr)
    (h : g r.name (r.eval c) = a.eval c) :
    execInstr g c v (.cas x r a b) =
      (g.set r.name (r.eval c) (b.eval c), { c with pc := c.pc + 1, l := upd c.l x (g r.name (r.eval c)) }) := by
  simp [execInstr, h]

theorem exec_cas_miss (g : Store) (c : Cpu) (v : Nat) (x : String) (r : Ref) (a b : Expr)
    (h : g r.name (r.eval c) ≠ a.eval c) :
    execInstr g c v (.cas x r a b) = (g, { c with pc := c.pc + 1, l := upd c.l x (g r.name (r.eval c)) }) := by
  simp [execInstr, h]

set_option maxHeartbeats 1000000 in
theorem step_inV {s : Sys n} (h : Inv s) (k : Fin n) (v : Nat) (hp1 : 6 ≤ (s.cpu k).pc)
    (hp2 : (s.cpu k).pc ≤ 701) : Inv (step progA s k v) := by
  obtain ⟨ins, hV, hJ, hok⟩ := v_at hp1 hp2
  obtain ⟨hpl, hword, hloc, hsucc, hkind⟩ := vOK_parts hok
  have hin : inV (s.cpu k).pc := ⟨hp1, by omega⟩
  have hvw : viewV (s.cpu k) = { s.cpu k with pc := (s.cpu k).pc - 5 } := viewV_inV hin
  have hk0 : (piV s).cpu k = { s.cpu k with pc := (s.cpu k).pc - 5 } := by simp [piV, mkV, cvOf, hvw]
  have hcc : s.cpu k = { ({ s.cpu k with pc := (s.cpu k).pc - 5 } : Cpu) with
      pc := ({ s.cpu k with pc := (s.cpu k).pc - 5 } : Cpu).pc + 5 } :=
    Cpu.ext' (by simp; omega) rfl rfl
  generalize hc0 : ({ s.cpu k with pc := (s.cpu k).pc - 5 } : Cpu) = c0 at hvw hk0 hcc
  have hq : c0.pc = (s.cpu k).pc - 5 := by rw [← hc0]
  have hid0 : c0.id = (s.cpu k).id := by rw [← hc0]
  have hl0 : c0.l = (s.cpu k).l := by rw [← hc0]
  have hG : (execInstr s.g (s.cpu k) v (shiftI 5 ins)).1 = (execInstr s.g c0 v ins).1 := by
    rw [hcc]; exact exec_g_shift s.g c0 v 5 _ ins
  have hPC : (execInstr s.g (s.cpu k) v (shiftI 5 ins)).2.pc = (execInstr s.g c0 v ins).2.pc + 5 := by
    rw [hcc]; exact exec_pc_shift s.g c0 v 5 ins
  have hL : (execInstr s.g (s.cpu k) v (shiftI 5 ins)).2.l = (execInstr s.g c0 v ins).2.l := by
    rw [hcc]; exact exec_l_shift s.g c0 v 5 _ ins
  have hsu := hsucc _ (hq ▸ exec_pc_succs s.g c0 v hpl)
  rw [step_plain hJ (by rw [shiftI_plain]; exact hpl)]
  have hvw' : viewV (execInstr s.g (s.cpu k) v (shiftI 5 ins)).2 = (execInstr s.g c0 v ins).2 := by
    rw [viewV_inV (by unfold inV; omega)]
    exact Cpu.ext' (by simp only; omega) (by simp only [exec_id, hid0]) hL
  have hfw' : viewF (execInstr s.g (s.cpu k) v (shiftI 5 ins)).2 = viewF (s.cpu k) := by
    rw [viewF_out (by omega) (by omega), viewF_out (by omega) (by omega)]
    exact Cpu.ext' rfl (by simp only [exec_id])
      (by simp only [hL]; rw [keepF_exec s.g c0 v ins hloc, hl0])
  have hGw : ∀ w i, ctxW w = true → (execInstr s.g (s.cpu k) v (shiftI 5 ins)).1 w i = s.g w i := by
    intro w i hw
    refine exec_g_other s.g _ v _ w (fun e => ?_) i
    rw [wordOf_shift] at e
    have := hword w e; rw [hw] at this; exact absurd this (by simp)
  have hfs : ∀ x, fside (execInstr s.g (s.cpu k) v (shiftI 5 ins)).1 (cfOf s) x = fside s.g (cfOf s) x :=
    fun x => fside_g _ (fun i => hGw "slot" i (by decide)) x
  refine h.after k _ _ (by omega) (by omega) ?_ ?_
  · rw [hfw', cfOf_self, hvw']
    have hiV : Vn.prog[((piV s).cpu k).pc]? = some ins := by rw [hk0, hq]; exact hV
    have hS := Vn.inv_step (piV s) k v h.vn
    rcases hkind with hk | ⟨hq16, rfl⟩ | ⟨hq23, rfl⟩ | ⟨hq25, rfl⟩
    · -- the instruction does not touch `ext`: vnode's own step, exactly
      rw [step_plain hiV hpl, hk0] at hS
      simp only [piV, mkV] at hS
      rw [exec_over _ _ _ _ _ _ hk] at hS
      refine V_finish hS _ _ _ (fun c => Vn.Eqv.rfl' _) (fun w i hw => ?_) (fun i => ?_)
      · simp only [over_ne _ _ _ hw, hG]
      · have e := hfs i; rw [hG] at e; simp only [over_same, hG, e]
    · -- a reference handed to a filesystem: `ext` one more in the state and in the view
      rw [step_plain hiV hpl, hk0] at hS
      have hGe : (execInstr s.g (s.cpu k) v (shiftI 5 extAdd)).1 =
          s.g.set "ext" (c0.l "v") (s.g "ext" (c0.l "v") + 1) := by rw [hG]; rfl
      rw [hGe] at hfs ⊢
      refine V_finish hS _ _ _ (fun c => ?_) (fun w i hw => ?_) (fun i => ?_)
      · by_cases hc : c = k
        · subst hc; simp only [upd_same]
          exact Vn.Eqv.of_locals rfl rfl (fun x h1 _ _ => by simp [extAdd, execInstr, upd_apply, h1])
            (fun _ he => by simpa [extAdd, execInstr, upd_apply] using he)
            (fun _ => by simp [extAdd, execInstr, upd_apply])
            (fun _ => by simp [extAdd, execInstr, upd_apply])
        · simp only [upd_ne _ _ _ _ hc]; exact Vn.Eqv.rfl' _
      · simp [extAdd, execInstr, piV, mkV, Store.set_def, over_ne _ _ _ hw, hw]
      · have e := hfs i
        by_cases hi : i = c0.l "v"
        · subst hi; simp [extAdd, execInstr, Expr.eval, piV, mkV, Store.set_def, over_same, e] <;> omega
        · simp [extAdd, execInstr, Expr.eval, piV, mkV, Store.set_def, over_same, e, hi]
    · -- the test reads `ext`: the values differ, and nothing reads the local yet
      rw [step_plain hiV hpl, hk0] at hS
      have hGe : (execInstr s.g (s.cpu k) v (shiftI 5 extLoad)).1 = s.g := by rw [hG]; rfl
      rw [hGe] at hfs ⊢
      have hpc : c0.pc = 23 := by omega
      refine V_finish hS _ _ _ (fun c => ?_) (fun w i hw => ?_) (fun i => ?_)
      · by_cases hc : c = k
        · subst hc; simp only [upd_same]
          exact Vn.Eqv.of_locals rfl rfl (fun x _ h2 _ => by simp [extLoad, execInstr, upd_apply, h2])
            (fun hh _ => by simp [extLoad, execInstr, hpc] at hh)
            (fun hh => by simp [extLoad, execInstr, hpc] at hh)
            (fun _ => by simp [extLoad, execInstr, upd_apply])
        · simp only [upd_ne _ _ _ _ hc]; exact Vn.Eqv.rfl' _
      · simp [extLoad, execInstr, piV, mkV, over_ne _ _ _ hw]
      · simp [extLoad, execInstr, piV, mkV, over_same]
    · -- the test takes a reference back from a filesystem: the exchange succeeds in the view
      -- exactly when it does in the state, once the view's `e` is what was read there
      have hpc : c0.pc = 25 := by omega
      have hGe : (execInstr s.g (s.cpu k) v (shiftI 5 extCas)).1 = (execInstr s.g c0 v extCas).1 := hG
      rw [hGe] at hfs ⊢
      have heNZ : c0.l "e" ≠ 0 := by
        have := (h.vn.loc k).eNZ; rw [hk0] at this; exact this (Or.inl hpc)
      generalize hj : c0.l "mv" = j at *
      generalize hF : fside s.g (cfOf s) = F at *
      -- the view's CPU with `e` adjusted
      let eT : Nat := if s.g "ext" j = c0.l "e" then s.g "ext" j + F j else s.g "ext" j + F j + 1
      have heT : eT ≠ 0 := by
        show (if s.g "ext" j = c0.l "e" then s.g "ext" j + F j else s.g "ext" j + F j + 1) ≠ 0
        split <;> omega
      let cT : Cpu := { c0 with l := upd c0.l "e" eT }
      have hT : Vn.Inv ({ piV s with cpu := upd (cvOf s) k cT } : Sys n) := by
        refine h.vn.regauge (fun c => ?_) (fun _ _ _ => rfl) rfl (fun x hx => ?_)
        · by_cases hc : c = k
          · subst hc; simp only [upd_same]; rw [hk0]
            exact Vn.Eqv.of_locals rfl rfl (fun x _ h2 _ => by simp [cT, upd_apply, h2])
              (fun _ _ => by simpa [cT, upd_apply] using heT)
              (fun hh => by omega) (fun hh => by omega)
          · simp only [upd_ne _ _ _ _ hc]; exact Vn.Eqv.rfl' _
        · have e := h.vn.vcount x hx
          have e2 : cpuSum (upd (cvOf s) k cT) (fun c => (Vn.heldV c).count x) =
              cpuSum (piV s).cpu (fun c => (Vn.heldV c).count x) := by
            refine cpuSum_congr (fun c => ?_)
            by_cases hc : c = k
            · subst hc; simp only [upd_same]; rw [hk0]
              rw [(Vn.Eqv.of_locals (c := c0) (c' := cT) rfl rfl (fun x _ h2 _ => by simp [cT, upd_apply, h2])
                (fun _ _ => by simpa [cT, upd_apply] using heT) (fun hh => by omega) (fun hh => by omega)).heldV]
            · simp [upd_ne _ _ _ _ hc, piV, mkV]
          simp only [e2]; exact e
      have hS := Vn.inv_step _ k v hT
      have hiT : Vn.prog[(({ piV s with cpu := upd (cvOf s) k cT } : Sys n).cpu k).pc]? = some extCas := by
        simp only [upd_same]; rw [hk0] at hiV; exact hiV
      rw [step_plain hiT hpl] at hS
      simp only [upd_same, upd_twice] at hS
      have hTg : (piV s).g "ext" j = s.g "ext" j + F j := by simp [piV, mkV, over_same, hF]
      by_cases hE : s.g "ext" j = c0.l "e"
      · have eTv : eT = s.g "ext" j + F j := by simp [eT, hE]
        have h1 : (piV s).g (Ref.at "ext" (.var "mv")).name ((Ref.at "ext" (.var "mv")).eval cT) =
            Expr.eval cT (.var "e") := by
          simp [Expr.eval, cT, upd_apply, hj, hTg, eTv]
        have h2 : s.g (Ref.at "ext" (.var "mv")).name ((Ref.at "ext" (.var "mv")).eval c0) =
            Expr.eval c0 (.var "e") := by simp [Expr.eval, hj, hE]
        unfold extCas at hS ⊢ hfs
        rw [exec_cas_hit _ _ _ _ _ _ _ h1] at hS
        rw [exec_cas_hit _ _ _ _ _ _ _ h2] at hfs ⊢
        refine V_finish hS _ _ _ (fun c => ?_) (fun w i hw => ?_) (fun i => ?_)
        · by_cases hc : c = k
          · subst hc; simp only [upd_same]
            exact Vn.Eqv.of_locals rfl rfl
              (fun x _ h2 h3 => by simp [cT, upd_apply, h2, h3])
              (fun hh _ => by simp [cT, hpc] at hh)
              (fun _ => by simp [cT, upd_apply, Expr.eval, hj, hTg, eTv, hE])
              (fun hh => by simp [cT, hpc] at hh)
          · simp only [upd_ne _ _ _ _ hc]; exact Vn.Eqv.rfl' _
        · simp [piV, mkV, Store.set_def, over_ne _ _ _ hw, hw]
        · have e := hfs i
          have hpos : s.g "ext" j ≠ 0 := hE ▸ heNZ
          simp only [Ref.eval_at, Ref.at_name, Expr.eval, hj] at e
          by_cases hi : i = j
          · subst hi
            simp [piV, mkV, Store.set_def, over_same, e, Expr.eval, cT, upd_apply, hj, eTv, hF] <;> omega
          · simp [piV, mkV, Store.set_def, over_same, e, Expr.eval, cT, upd_apply, hj, hi, hF]
      · have eTv : eT = s.g "ext" j + F j + 1 := by simp [eT, hE]
        have h1 : (piV s).g (Ref.at "ext" (.var "mv")).name ((Ref.at "ext" (.var "mv")).eval cT) ≠
            Expr.eval cT (.var "e") := by
          simp [Expr.eval, cT, upd_apply, hj, hTg, eTv]
        have h2 : s.g (Ref.at "ext" (.var "mv")).name ((Ref.at "ext" (.var "mv")).eval c0) ≠
            Expr.eval c0 (.var "e") := by simp [Expr.eval, hj, hE]
        unfold extCas at hS ⊢ hfs
        rw [exec_cas_miss _ _ _ _ _ _ _ h1] at hS
        rw [exec_cas_miss _ _ _ _ _ _ _ h2] at hfs ⊢
        refine V_finish hS _ _ _ (fun c => ?_) (fun w i hw => ?_) (fun i => ?_)
        · by_cases hc : c = k
          · subst hc; simp only [upd_same]
            exact Vn.Eqv.of_locals rfl rfl
              (fun x _ h2 h3 => by simp [cT, upd_apply, h2, h3])
              (fun hh _ => by simp [cT, hpc] at hh)
              (fun _ => by simp [cT, upd_apply, Expr.eval, hj, hTg, eTv, hE])
              (fun hh => by simp [cT, hpc] at hh)
          · simp only [upd_ne _ _ _ _ hc]; exact Vn.Eqv.rfl' _
        · simp [piV, mkV, over_ne _ _ _ hw]
        · have e := hfs i
          simp [piV, mkV, over_same, e, hF]
  · rw [hfw', cfOf_self]
    exact mkF_inv h.fsc _ (cfOf s) (fun c => Fsc.Eqv.rfl' _)
      (fun w i hw => by
        simp only [piF, mkF]; rw [over_ne _ _ _ (ctxWord_ne hw)]
        exact hGw w i ((ctxW_iff w).1 hw))

/-! ## Inside fscontext's round: the instruction, in fscontext's view -/

theorem fOK_parts {q : Nat} {ins : Instr} (h : fOK q ins = true) :
    ins.plain = true ∧ (∀ w, wordOf ins = some w → vnW w = false ∧ w ≠ "ext") ∧
    (∀ x, localOf ins = some x → x ≠ "hf" ∧ x ≠ "nf" ∧ x ≠ "nm" ∧ x ≠ "m") ∧
    (∀ t, t ∈ ins.succs q → (q ≤ 1 ∧ t = q + 1) ∨ (3 ≤ q ∧ 3 ≤ t ∧ t ≤ 202)) ∧
    (wordOf ins ≠ some "vcnt" ∨ ins = cntGet "root" ∨ ins = cntGet "f" ∨
      (ins = cntLoad ∧ (q = 149 ∨ q = 175 ∨ q = 183 ∨ q = 194)) ∨
      (ins = cntCas ∧ (q = 150 ∨ q = 153 ∨ q = 176 ∨ q = 179 ∨ q = 184 ∨ q = 187 ∨ q = 195 ∨ q = 198)) ∨
      (ins = cntMake ∧ q = 91)) := by
  unfold fOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq,
    ne_eq] at h
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := h
  refine ⟨a, fun w hw => ?_, fun x hx => ?_, fun t ht => ?_, ?_⟩
  · rw [hw] at b; simpa [and_assoc] using b
  · rw [hx] at c; simpa [and_assoc] using c
  · simpa [and_assoc] using d t ht
  · simpa [or_assoc] using e

theorem keepV_exec (g : Store) (c : Cpu) (v : Nat) (ins : Instr)
    (h : ∀ x, localOf ins = some x → x ≠ "hf" ∧ x ≠ "nf" ∧ x ≠ "nm" ∧ x ≠ "m") :
    keepV false (execInstr g c v ins).2.l = keepV false c.l := by
  funext y; unfold keepV
  by_cases hy : y = "hf" ∨ y = "nf" ∨ y = "nm" ∨ y = "m"
  · simp only [hy, ite_true]
    refine exec_l_other g c v ins y (fun e => ?_)
    have := h y e
    rcases hy with r | r | r | r <;> simp [r] at this
  · simp [hy]

/-- fscontext's invariant of a view, from a state of fscontext's
program that has it: CPUs it cannot tell apart and every word but the
count the same; and what fscontext accounts for in the view is that
state's count. -/
theorem F_finish {S : Sys n} (hS : Fsc.Inv S) (g : Store) (cf : Fin n → Cpu)
    (hc : ∀ c, Fsc.Eqv (S.cpu c) (cf c)) (hw : ∀ w i, w ≠ "vcnt" → g w i = S.g w i) :
    Fsc.Inv (mkF g cf S.ctx) ∧ ∀ x, 1 ≤ x → fside g cf x = S.g "vcnt" x := by
  refine ⟨mkF_inv hS g cf hc (fun w i hw' => hw w i (ctxWord_ne hw')), fun x hx => ?_⟩
  have e := hS.vcount x hx
  rw [e]; unfold fside
  rw [countBelow_congr (g := S.g) (g' := g) Fsc.SB (fun j _ => hw "slot" j (by decide)),
    cpuSum_congr (cpu := S.cpu) (cpu' := cf) (h := fun c => (Fsc.heldV c).count x)
      (fun c => by rw [(hc c).heldV])]

/-- A CPU's record replaced by one the invariant cannot tell from it. -/
theorem F_adjust {S : Sys n} (hS : Fsc.Inv S) (k : Fin n) (cT : Cpu) (hE : Fsc.Eqv (S.cpu k) cT) :
    Fsc.Inv ({ S with cpu := upd S.cpu k cT } : Sys n) := by
  have hc : ∀ c, Fsc.Eqv (S.cpu c) (upd S.cpu k cT c) := fun c => by
    by_cases hck : c = k
    · subst hck; simpa using hE
    · simp only [upd_ne _ _ _ _ hck]; exact Fsc.Eqv.rfl' _
  refine hS.regauge hc (fun _ _ _ => rfl) rfl (fun x hx => ?_)
  have e := hS.vcount x hx
  rw [cpuSum_congr (cpu := S.cpu) (cpu' := upd S.cpu k cT) (h := fun c => (Fsc.heldV c).count x)
    (fun c => by rw [(hc c).heldV])]
  exact e

theorem piF_vcnt (s : Sys n) (x : Nat) : (piF s).g "vcnt" x = fside s.g (cfOf s) x := by
  simp [piF, mkF, over_same]

theorem piF_other (s : Sys n) {w : String} (hw : w ≠ "vcnt") (i : Nat) : (piF s).g w i = s.g w i := by
  simp [piF, mkF, over_ne _ _ _ hw]

/-- What `simF` proves of an instruction of fscontext's round: after
it, fscontext's invariant holds of its view with the stepping CPU
seen where it stands; and the count moved by what fscontext accounts
for did. -/
def SimF (s : Sys n) (k : Fin n) (v : Nat) (c0 : Cpu) (ins : Instr) : Prop :=
  Fsc.Inv (mkF (execInstr s.g c0 v ins).1 (upd (cfOf s) k (execInstr s.g c0 v ins).2) s.ctx) ∧
  ∀ x, 1 ≤ x → (execInstr s.g c0 v ins).1 "vcnt" x + fside s.g (cfOf s) x =
    s.g "vcnt" x + fside (execInstr s.g c0 v ins).1 (upd (cfOf s) k (execInstr s.g c0 v ins).2) x

theorem simF_plain {s : Sys n} (h : Inv s) (k : Fin n) (v : Nat) (c0 : Cpu) (ins : Instr)
    (hk0 : (piF s).cpu k = c0) (hF : Fsc.progA[c0.pc]? = some ins) (hpl : ins.plain = true)
    (hk : wordOf ins ≠ some "vcnt") : SimF s k v c0 ins := by
  have hiF : Fsc.progA[((piF s).cpu k).pc]? = some ins := by rw [hk0]; exact hF
  have hS := Fsc.inv_step (piF s) k v h.fsc
  rw [step_plain hiF hpl, hk0] at hS
  simp only [piF, mkF] at hS
  rw [exec_over _ _ _ _ _ _ hk] at hS
  have hfin := F_finish hS (execInstr s.g c0 v ins).1 (upd (cfOf s) k (execInstr s.g c0 v ins).2)
    (fun c => Fsc.Eqv.rfl' _) (fun w i hw => by simp only [over_ne _ _ _ hw])
  refine ⟨hfin.1, fun x hx => ?_⟩
  rw [hfin.2 x hx]; simp only [over_same]
  rw [exec_g_other s.g c0 v ins "vcnt" hk x]

theorem simF_get {s : Sys n} (h : Inv s) (k : Fin n) (v : Nat) (c0 : Cpu) (y : String)
    (hk0 : (piF s).cpu k = c0) (hF : Fsc.progA[c0.pc]? = some (cntGet y)) : SimF s k v c0 (cntGet y) := by
  have hiF : Fsc.progA[((piF s).cpu k).pc]? = some (cntGet y) := by rw [hk0]; exact hF
  have hS := Fsc.inv_step (piF s) k v h.fsc
  rw [step_plain hiF rfl, hk0] at hS
  have hfin := F_finish hS (execInstr s.g c0 v (cntGet y)).1 (upd (cfOf s) k (execInstr s.g c0 v (cntGet y)).2)
    (fun c => by
      by_cases hc : c = k
      · subst hc; simp only [upd_same]
        exact Fsc.Eqv.of_locals rfl rfl (fun x h1 _ _ _ => by simp [cntGet, execInstr, upd_apply, h1])
          (by simp [cntGet, execInstr, upd_apply]) (fun _ => by simp [cntGet, execInstr, upd_apply])
          (fun _ => by simp [cntGet, execInstr, upd_apply])
      · simp only [upd_ne _ _ _ _ hc]; exact Fsc.Eqv.rfl' _)
    (fun w i hw => by simp [cntGet, execInstr, Store.set_def, hw, piF_other s hw])
  refine ⟨hfin.1, fun x hx => ?_⟩
  rw [hfin.2 x hx]
  by_cases hi : x = c0.l y
  · subst hi; simp [cntGet, execInstr, Expr.eval, Store.set_def, piF_vcnt] <;> omega
  · simp [cntGet, execInstr, Expr.eval, Store.set_def, piF_vcnt, hi] <;> omega

theorem simF_load {s : Sys n} (h : Inv s) (k : Fin n) (v : Nat) (c0 : Cpu)
    (hk0 : (piF s).cpu k = c0) (hF : Fsc.progA[c0.pc]? = some cntLoad)
    (hq : c0.pc = 149 ∨ c0.pc = 175 ∨ c0.pc = 183 ∨ c0.pc = 194) : SimF s k v c0 cntLoad := by
  generalize hi : c0.l "f" = i
  let snT : Nat := if c0.l "sn" = s.g "vcnt" i then fside s.g (cfOf s) i else fside s.g (cfOf s) i + 1
  let ovT : Nat := if c0.l "sn" = c0.l "ov" then snT else snT + 1
  let cT : Cpu := { c0 with l := upd (upd c0.l "sn" snT) "ov" ovT }
  have hE : Fsc.Eqv c0 cT :=
    Fsc.Eqv.of_locals rfl rfl (fun x _ h2 h3 _ => by simp [cT, upd_apply, h2, h3])
      (by by_cases hh : c0.l "sn" = c0.l "ov" <;> simp [cT, upd_apply, ovT, hh])
      (fun hh => by omega) (fun _ => by simp [cT, upd_apply])
  have hT := F_adjust h.fsc k cT (hk0 ▸ hE)
  have hS := Fsc.inv_step _ k v hT
  have hiT : Fsc.progA[(({ piF s with cpu := upd (piF s).cpu k cT } : Sys n).cpu k).pc]? = some cntLoad := by
    simp only [upd_same]; exact hF
  rw [step_plain hiT rfl] at hS
  simp only [upd_same, upd_twice] at hS
  have hfin := F_finish hS (execInstr s.g c0 v cntLoad).1 (upd (cfOf s) k (execInstr s.g c0 v cntLoad).2)
    (fun c => by
      by_cases hc : c = k
      · subst hc; simp only [upd_same]
        exact Fsc.Eqv.of_locals rfl rfl
          (fun x _ h2 h3 _ => by simp [cntLoad, execInstr, cT, upd_apply, h2, h3])
          (by
            by_cases hh : c0.l "sn" = s.g "vcnt" i <;>
              simp [cntLoad, execInstr, Expr.eval, cT, upd_apply, piF_vcnt, hi, snT, hh])
          (fun hh => by simp [cntLoad, execInstr, cT] at hh <;> omega)
          (fun _ => by simp [cntLoad, execInstr, cT, upd_apply])
      · simp only [upd_ne _ _ _ _ hc]; exact Fsc.Eqv.rfl' _)
    (fun w i hw => by simp [cntLoad, execInstr, piF_other s hw])
  refine ⟨hfin.1, fun x hx => ?_⟩
  rw [hfin.2 x hx]
  simp [cntLoad, execInstr, piF_vcnt]

theorem simF_cas {s : Sys n} (h : Inv s) (k : Fin n) (v : Nat) (c0 : Cpu)
    (hk0 : (piF s).cpu k = c0) (hF : Fsc.progA[c0.pc]? = some cntCas)
    (hq : c0.pc = 150 ∨ c0.pc = 153 ∨ c0.pc = 176 ∨ c0.pc = 179 ∨ c0.pc = 184 ∨ c0.pc = 187 ∨ c0.pc = 195 ∨
      c0.pc = 198) : SimF s k v c0 cntCas := by
  generalize hi : c0.l "f" = i
  let ovT : Nat := if s.g "vcnt" i = c0.l "ov" then fside s.g (cfOf s) i else fside s.g (cfOf s) i + 1
  let snT : Nat := if c0.l "sn" = c0.l "ov" then ovT else ovT + 1
  let cT : Cpu := { c0 with l := upd (upd c0.l "sn" snT) "ov" ovT }
  have hE : Fsc.Eqv c0 cT :=
    Fsc.Eqv.of_locals rfl rfl (fun x _ h2 h3 _ => by simp [cT, upd_apply, h2, h3])
      (by by_cases hh : c0.l "sn" = c0.l "ov" <;> simp [cT, upd_apply, snT, hh])
      (fun hh => by omega) (fun _ => by simp [cT, upd_apply])
  have hT := F_adjust h.fsc k cT (hk0 ▸ hE)
  have hS := Fsc.inv_step _ k v hT
  have hiT : Fsc.progA[(({ piF s with cpu := upd (piF s).cpu k cT } : Sys n).cpu k).pc]? = some cntCas := by
    simp only [upd_same]; exact hF
  rw [step_plain hiT rfl] at hS
  simp only [upd_same, upd_twice] at hS
  have hTf : cT.l "f" = i := by simp [cT, upd_apply, hi]
  have hTov : cT.l "ov" = ovT := by simp [cT]
  -- at the exchange the CPU holds the vnode, so fscontext's view of the count is not zero
  have hpos : 1 ≤ i → 1 ≤ fside s.g (cfOf s) i := fun hi1 => by
    have a : (Fsc.heldV cT).count i ≤ (piF s).g "vcnt" i := by simpa using hT.vnodes_ge hi1 k
    have b : 1 ≤ (Fsc.heldV cT).count (cT.l "f") :=
      Fsc.put_holds (by simpa using hT.loc k) (by simpa [cT] using hq)
    rw [hTf] at b; rw [piF_vcnt] at a; omega
  unfold SimF
  by_cases hEq : s.g "vcnt" i = c0.l "ov"
  · have ovTv : ovT = fside s.g (cfOf s) i := by simp [ovT, hEq]
    have hrT : execInstr (piF s).g cT v cntCas =
        ((piF s).g.set "vcnt" i (ovT - 1),
         { cT with pc := cT.pc + 1, l := upd cT.l "sn" ((piF s).g "vcnt" i) }) := by
      unfold cntCas
      rw [exec_cas_hit _ _ _ _ _ _ _ (by simp [Expr.eval, hTf, hTov, piF_vcnt, ovTv])]
      simp [Expr.eval, hTf, hTov]
    have hr : execInstr s.g c0 v cntCas =
        (s.g.set "vcnt" i (c0.l "ov" - 1), { c0 with pc := c0.pc + 1, l := upd c0.l "sn" (s.g "vcnt" i) }) := by
      unfold cntCas
      rw [exec_cas_hit _ _ _ _ _ _ _ (by simp [Expr.eval, hi, hEq])]
      simp [Expr.eval, hi]
    rw [hrT] at hS; rw [hr]
    have hfin := F_finish hS (s.g.set "vcnt" i (c0.l "ov" - 1))
      (upd (cfOf s) k { c0 with pc := c0.pc + 1, l := upd c0.l "sn" (s.g "vcnt" i) })
      (fun c => by
        by_cases hc : c = k
        · subst hc; simp only [upd_same]
          exact Fsc.Eqv.of_locals rfl rfl
            (fun x _ h2 h3 _ => by simp [cT, upd_apply, h2, h3])
            (by simp [cT, upd_apply, piF_vcnt, ovTv, hEq])
            (fun hh => by simp [cT] at hh <;> omega)
            (fun _ => by simp [cT, upd_apply])
        · simp only [upd_ne _ _ _ _ hc]; exact Fsc.Eqv.rfl' _)
      (fun w j hw => by simp [Store.set_def, hw, piF_other s hw])
    refine ⟨hfin.1, fun x hx => ?_⟩
    rw [hfin.2 x hx]
    have e0 := h.count i
    by_cases hx' : x = i
    · subst hx'
      have := hpos hx; have := e0 hx
      simp [Store.set_def, piF_vcnt, ovTv, hEq.symm] <;> omega
    · simp [Store.set_def, piF_vcnt, hx']
  · have ovTv : ovT = fside s.g (cfOf s) i + 1 := by simp [ovT, hEq]
    have hrT : execInstr (piF s).g cT v cntCas =
        ((piF s).g, { cT with pc := cT.pc + 1, l := upd cT.l "sn" ((piF s).g "vcnt" i) }) := by
      unfold cntCas
      rw [exec_cas_miss _ _ _ _ _ _ _ (by simp [Expr.eval, hTf, hTov, piF_vcnt, ovTv])]
      simp [Expr.eval, hTf]
    have hr : execInstr s.g c0 v cntCas =
        (s.g, { c0 with pc := c0.pc + 1, l := upd c0.l "sn" (s.g "vcnt" i) }) := by
      unfold cntCas
      rw [exec_cas_miss _ _ _ _ _ _ _ (by simp [Expr.eval, hi, hEq])]
      simp [Expr.eval, hi]
    rw [hrT] at hS; rw [hr]
    have hfin := F_finish hS s.g
      (upd (cfOf s) k { c0 with pc := c0.pc + 1, l := upd c0.l "sn" (s.g "vcnt" i) })
      (fun c => by
        by_cases hc : c = k
        · subst hc; simp only [upd_same]
          exact Fsc.Eqv.of_locals rfl rfl
            (fun x _ h2 h3 _ => by simp [cT, upd_apply, h2, h3])
            (by simp [cT, upd_apply, piF_vcnt, ovTv, hEq])
            (fun hh => by simp [cT] at hh <;> omega)
            (fun _ => by simp [cT, upd_apply])
        · simp only [upd_ne _ _ _ _ hc]; exact Fsc.Eqv.rfl' _)
      (fun w j hw => by simp [piF_other s hw])
    refine ⟨hfin.1, fun x hx => ?_⟩
    rw [hfin.2 x hx]
    simp [piF_vcnt]

theorem simF_make {s : Sys n} (h : Inv s) (k : Fin n) (v : Nat) (c0 : Cpu)
    (hk0 : (piF s).cpu k = c0) (hF : Fsc.progA[c0.pc]? = some cntMake) (hq : c0.pc = 91) :
    SimF s k v c0 cntMake := by
  generalize hi : c0.l "mv" = i
  have hmv : 1 ≤ i := by
    have := (h.fsc.loc k).mvB; rw [hk0] at this; rw [← hi]; exact (this (by omega)).1
  have hiF : Fsc.progA[((piF s).cpu k).pc]? = some cntMake := by rw [hk0]; exact hF
  have hle : fside s.g (cfOf s) i ≤ s.g "vcnt" i := by have := h.count i hmv; omega
  unfold SimF
  by_cases hz : s.g "vcnt" i = 0
  · -- the count is zero: the make succeeds in both
    have hfz : fside s.g (cfOf s) i = 0 := by omega
    have hrT : execInstr (piF s).g c0 v cntMake =
        ((piF s).g.set "vcnt" i 1, { c0 with pc := c0.pc + 1, l := upd c0.l "ok" ((piF s).g "vcnt" i) }) := by
      unfold cntMake
      rw [exec_cas_hit _ _ _ _ _ _ _ (by simp [Expr.eval, hi, piF_vcnt, hfz])]
      simp [Expr.eval, hi]
    have hr : execInstr s.g c0 v cntMake =
        (s.g.set "vcnt" i 1, { c0 with pc := c0.pc + 1, l := upd c0.l "ok" (s.g "vcnt" i) }) := by
      unfold cntMake
      rw [exec_cas_hit _ _ _ _ _ _ _ (by simp [Expr.eval, hi, hz])]
      simp [Expr.eval, hi]
    have hS := Fsc.inv_step (piF s) k v h.fsc
    rw [step_plain hiF rfl, hk0, hrT] at hS
    rw [hr]
    have hfin := F_finish hS (s.g.set "vcnt" i 1)
      (upd (cfOf s) k { c0 with pc := c0.pc + 1, l := upd c0.l "ok" (s.g "vcnt" i) })
      (fun c => by
        by_cases hc : c = k
        · subst hc; simp only [upd_same]
          exact Fsc.Eqv.of_locals rfl rfl
            (fun x _ _ _ h4 => by simp [upd_apply, h4])
            (by simp [upd_apply]) (fun _ => by simp [upd_apply])
            (fun _ => by simp [upd_apply, piF_vcnt, hfz, hz])
        · simp only [upd_ne _ _ _ _ hc]; exact Fsc.Eqv.rfl' _)
      (fun w j hw => by simp [Store.set_def, hw, piF_other s hw])
    refine ⟨hfin.1, fun x hx => ?_⟩
    rw [hfin.2 x hx]
    by_cases hx' : x = i
    · subst hx'; simp [Store.set_def, piF_vcnt, hfz, hz]
    · simp [Store.set_def, piF_vcnt, hx']
  · have hr : execInstr s.g c0 v cntMake =
        (s.g, { c0 with pc := c0.pc + 1, l := upd c0.l "ok" (s.g "vcnt" i) }) := by
      unfold cntMake
      rw [exec_cas_miss _ _ _ _ _ _ _ (by simp [Expr.eval, hi, hz])]
      simp [Expr.eval, hi]
    rw [hr]
    by_cases hfz : fside s.g (cfOf s) i = 0
    · -- the count is not zero and none of it is fscontext's: the make is refused, whatever the view says
      have hS := h.fsc.make_refused k (by rw [hk0]; exact hq) (s.g "vcnt" i) hz
      rw [hk0] at hS
      have hfin := F_finish hS s.g (upd (cfOf s) k { c0 with pc := c0.pc + 1, l := upd c0.l "ok" (s.g "vcnt" i) })
        (fun c => by
          by_cases hc : c = k
          · subst hc; simp only [upd_same, hq]; exact Fsc.Eqv.rfl' _
          · simp only [upd_ne _ _ _ _ hc]; exact Fsc.Eqv.rfl' _)
        (fun w j hw => by simp [piF_other s hw])
      refine ⟨hfin.1, fun x hx => ?_⟩
      rw [hfin.2 x hx]; simp [piF_vcnt]
    · have hrT : execInstr (piF s).g c0 v cntMake =
          ((piF s).g, { c0 with pc := c0.pc + 1, l := upd c0.l "ok" ((piF s).g "vcnt" i) }) := by
        unfold cntMake
        rw [exec_cas_miss _ _ _ _ _ _ _ (by simp [Expr.eval, hi, piF_vcnt, hfz])]
        simp [Expr.eval, hi]
      have hS := Fsc.inv_step (piF s) k v h.fsc
      rw [step_plain hiF rfl, hk0, hrT] at hS
      have hfin := F_finish hS s.g (upd (cfOf s) k { c0 with pc := c0.pc + 1, l := upd c0.l "ok" (s.g "vcnt" i) })
        (fun c => by
          by_cases hc : c = k
          · subst hc; simp only [upd_same]
            exact Fsc.Eqv.of_locals rfl rfl
              (fun x _ _ _ h4 => by simp [upd_apply, h4])
              (by simp [upd_apply]) (fun _ => by simp [upd_apply])
              (fun _ => by simp [upd_apply, piF_vcnt, hfz, hz])
          · simp only [upd_ne _ _ _ _ hc]; exact Fsc.Eqv.rfl' _)
        (fun w j hw => by simp [piF_other s hw])
      refine ⟨hfin.1, fun x hx => ?_⟩
      rw [hfin.2 x hx]; simp [piF_vcnt]

/-- Every instruction of fscontext's round, in fscontext's view. -/
theorem simF {s : Sys n} (h : Inv s) (k : Fin n) (v : Nat) (c0 : Cpu) (ins : Instr)
    (hk0 : (piF s).cpu k = c0) (hF : Fsc.progA[c0.pc]? = some ins) (hok : fOK c0.pc ins = true) :
    SimF s k v c0 ins := by
  obtain ⟨hpl, -, -, -, hkind⟩ := fOK_parts hok
  rcases hkind with hk | rfl | rfl | ⟨rfl, hq⟩ | ⟨rfl, hq⟩ | ⟨rfl, hq⟩
  · exact simF_plain h k v c0 ins hk0 hF hpl hk
  · exact simF_get h k v c0 "root" hk0 hF
  · exact simF_get h k v c0 "f" hk0 hF
  · exact simF_load h k v c0 hk0 hF hq
  · exact simF_cas h k v c0 hk0 hF hq
  · exact simF_make h k v c0 hk0 hF hq

/-! ## Inside fscontext's round: the step -/

set_option maxHeartbeats 1000000 in
theorem step_inF {s : Sys n} (h : Inv s) (k : Fin n) (v : Nat) (d : Nat) (ins : Instr)
    (hinF : inF (s.cpu k).pc) (hd : ((s.cpu k).pc ≤ 1 ∧ d = 0) ∨ (703 ≤ (s.cpu k).pc ∧ d = 700))
    (hF : Fsc.progA[(s.cpu k).pc - d]? = some ins) (hJ : progA[(s.cpu k).pc]? = some (shiftI d ins))
    (hok : fOK ((s.cpu k).pc - d) ins = true) : Inv (step progA s k v) := by
  obtain ⟨hpl, hword, hloc, hsucc, -⟩ := fOK_parts hok
  have hdle : d ≤ (s.cpu k).pc := by omega
  have hvw : viewF (s.cpu k) = { s.cpu k with pc := (s.cpu k).pc - d } := by
    rcases hd with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · simp [viewF, h1]
    · unfold inF at hinF; rw [viewF_in (by omega)]
  have hk0 : (piF s).cpu k = { s.cpu k with pc := (s.cpu k).pc - d } := by simp [piF, mkF, cfOf, hvw]
  have hcc : s.cpu k = { ({ s.cpu k with pc := (s.cpu k).pc - d } : Cpu) with
      pc := ({ s.cpu k with pc := (s.cpu k).pc - d } : Cpu).pc + d } :=
    Cpu.ext' (by simp; omega) rfl rfl
  generalize hc0 : ({ s.cpu k with pc := (s.cpu k).pc - d } : Cpu) = c0 at hvw hk0 hcc
  have hq : c0.pc = (s.cpu k).pc - d := by rw [← hc0]
  have hid0 : c0.id = (s.cpu k).id := by rw [← hc0]
  have hl0 : c0.l = (s.cpu k).l := by rw [← hc0]
  have hG : (execInstr s.g (s.cpu k) v (shiftI d ins)).1 = (execInstr s.g c0 v ins).1 := by
    rw [hcc]; exact exec_g_shift s.g c0 v d _ ins
  have hPC : (execInstr s.g (s.cpu k) v (shiftI d ins)).2.pc = (execInstr s.g c0 v ins).2.pc + d := by
    rw [hcc]; exact exec_pc_shift s.g c0 v d ins
  have hL : (execInstr s.g (s.cpu k) v (shiftI d ins)).2.l = (execInstr s.g c0 v ins).2.l := by
    rw [hcc]; exact exec_l_shift s.g c0 v d _ ins
  have hsu := hsucc _ (hq ▸ exec_pc_succs s.g c0 v hpl)
  obtain ⟨hSim, hDelta⟩ := simF h k v c0 ins hk0 (hq ▸ hF) (hq ▸ hok)
  rw [step_plain hJ (by rw [shiftI_plain]; exact hpl)]
  have hvV : viewV (s.cpu k) = { pc := 0, id := (s.cpu k).id, l := keepV false (s.cpu k).l } := viewV_inF hinF
  have hkV : (piV s).cpu k = { pc := 0, id := (s.cpu k).id, l := keepV false (s.cpu k).l } := by
    simp [piV, mkV, cvOf, hvV]
  have hlV := h.vn.loc k
  rw [hkV] at hlV
  -- the instruction leaves vnode's words alone
  have hGv : ∀ w i, (vnW w = true ∨ w = "ext") → (execInstr s.g c0 v ins).1 w i = s.g w i := by
    intro w i hw
    refine exec_g_other s.g _ v _ w (fun e => ?_) i
    have := hword w e
    rcases hw with hw | hw
    · rw [hw] at this; exact absurd this.1 (by simp)
    · exact this.2 hw
  have hcb : ∀ (w : String) (x m : Nat), vnW w = true →
      countBelow (execInstr s.g c0 v ins).1 w x m = countBelow s.g w x m :=
    fun w x m hw => countBelow_congr m (fun j _ => hGv w j (Or.inl hw))
  rw [hG]
  have hid' : (execInstr s.g (s.cpu k) v (shiftI d ins)).2.id = (s.cpu k).id := exec_id _ _ _ _
  generalize hc' : (execInstr s.g (s.cpu k) v (shiftI d ins)).2 = c' at hPC hL hid'
  by_cases hstay : inF c'.pc
  · -- still inside the round
    have hfw' : viewF c' = (execInstr s.g c0 v ins).2 := by
      rcases hd with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      · have : c'.pc ≤ 1 := by unfold inF at hstay; omega
        simp only [viewF, this, ite_true]
        exact Cpu.ext' (by omega) (by rw [hid', exec_id, hid0]) hL
      · have : 703 ≤ c'.pc ∧ c'.pc ≤ 901 := by unfold inF at hstay; omega
        rw [viewF_in this]
        exact Cpu.ext' (by simp only; omega) (by simp only [hid', exec_id, hid0]) hL
    have hvw' : viewV c' = viewV (s.cpu k) := by
      rw [viewV_inF hstay, hvV]
      exact Cpu.ext' rfl hid' (by simp only [hL]; rw [keepV_exec s.g c0 v ins hloc, hl0])
    refine h.after k c' _ (by unfold inF at hstay; omega) (by unfold inF at hstay; omega) ?_ ?_
    · rw [hfw', hvw', cvOf_self]
      refine mkV_inv h.vn _ (cvOf s) _ (fun c => Vn.Eqv.rfl' _) (fun w i hw => ?_) (fun x hx => ?_)
      · simp only [piV, mkV]; rw [over_ne _ _ _ (vnWord_ne hw).1]
        exact hGv w i (Or.inl ((vnW_iff w).1 hw))
      · have e := h.count x hx
        have e1 := hDelta x hx
        rw [hGv "ext" x (Or.inr rfl), hcb "fv" x _ (by decide), hcb "mroot" x _ (by decide),
          hcb "mcov" x _ (by decide)]
        omega
    · rw [hfw']; exact hSim
  · -- the round ends: fscontext's own jump to the top if it is not there, then the hand changes sides
    have hkeep := keepV_exec s.g c0 v ins hloc
    have e_hf := congrFun hkeep "hf"
    have e_nf := congrFun hkeep "nf"
    have e_nm := congrFun hkeep "nm"
    have e_m := congrFun hkeep "m"
    simp only [keepV_hf, keepV_nf, keepV_nm, keepV_m, hl0] at e_hf e_nf e_nm e_m
    have hrid : (execInstr s.g c0 v ins).2.id = (s.cpu k).id := by rw [exec_id, hid0]
    generalize hrr : execInstr s.g c0 v ins = r at *
    have hr2 : r.2.pc = 2 ∨ r.2.pc = 202 := by unfold inF at hstay hinF; omega
    have hcpc : c'.pc = 2 ∨ c'.pc = 902 := by unfold inF at hstay hinF; omega
    have hSB : Fsc.Inv (mkF r.1 (upd (cfOf s) k ({ pc := 2, id := r.2.id, l := r.2.l } : Cpu)) s.ctx) := by
      rcases hr2 with hr2 | hr2
      · have : ({ pc := 2, id := r.2.id, l := r.2.l } : Cpu) = r.2 := Cpu.ext' hr2.symm rfl rfl
        rw [this]; exact hSim
      · have hB := Fsc.inv_step _ k v hSim
        have hi2 : Fsc.progA[((mkF r.1 (upd (cfOf s) k r.2) s.ctx).cpu k).pc]? = some (.jmp 2) := by
          simp only [mkF, upd_same, hr2]; rw [Fsc.progA_eq]; rfl
        rw [step_plain hi2 rfl] at hB
        simp only [execInstr, mkF, upd_same, upd_twice] at hB
        exact mkF_inv hB r.1 _ (fun c => Fsc.Eqv.rfl' _)
          (fun w i hw => by simp only; rw [over_ne _ _ _ (ctxWord_ne hw)])
    have hl2 := hSB.loc k
    simp only [mkF, upd_same] at hl2
    have pv0 : r.2.l "pv" = 0 := hl2.pvZ (by simp)
    have pt0 : r.2.l "pt" = 0 := hl2.ptZ (by simp)
    have hfw' : viewF c' = { pc := 2, id := c'.id, l := keepF c'.l } := viewF_out (by omega) (by omega)
    have hvw' : viewV c' = { pc := 0, id := c'.id, l := keepV true c'.l } :=
      viewV_glue (by omega)
    refine h.after k c' _ (by omega) (by omega) ?_ ?_
    · rw [hfw', hvw']
      have := parkV h.vn k (by rw [hkV]) ({ pc := 0, id := c'.id, l := keepV true c'.l } : Cpu) r.1
        (fside r.1 (upd (cfOf s) k ({ pc := 2, id := c'.id, l := keepF c'.l } : Cpu))) rfl
        (by rw [hkV]; simp only [keepV_hf, hL, e_hf])
        (by simpa [keepV_nf, hL, e_nf] using hlV.bNf) (by simp [keepV_f])
        (by simpa [keepV_nm, hL, e_nm] using hlV.bNm) (by simpa [keepV_m, hL, e_m] using hlV.bM)
        (fun w i hw => by
          simp only [piV, mkV]; rw [over_ne _ _ _ (vnWord_ne hw).1]
          exact hGv w i (Or.inl ((vnW_iff w).1 hw)))
        (fun x hx => by
          have e := h.count x hx
          have e1 := hDelta x hx
          have f1 := fside_upd r.1 (cfOf s) k r.2 x
          have f2 := fside_upd r.1 (cfOf s) k ({ pc := 2, id := c'.id, l := keepF c'.l } : Cpu) x
          have c1 := cpuSum_upd (cvOf s) k ({ pc := 0, id := c'.id, l := keepV true c'.l } : Cpu)
            (fun c => (Vn.heldV c).count x)
          have a1 : Fsc.heldV r.2 = [r.2.l "hv", 0] := by
            rw [fheld_top (by omega), pv0]
          have a2 : Fsc.heldV ({ pc := 2, id := c'.id, l := keepF c'.l } : Cpu) = [0, 0] := by
            rw [fheld_top (Or.inl rfl)]; simp [keepF_hv, keepF_pv, hL, pv0]
          have a3 : Vn.heldV (cvOf s k) = [0] := by
            simp only [cvOf, hvV]; rw [Vn.top_heldV rfl]; simp [keepV_hv_f]
          have a4 : Vn.heldV ({ pc := 0, id := c'.id, l := keepV true c'.l } : Cpu) = [r.2.l "hv"] := by
            rw [Vn.top_heldV rfl]; simp [keepV_hv_t, hL]
          have hx0 : ¬ (0 = x) := by omega
          simp only [a1, a2, a3, a4, count1, count2, hx0, ite_false] at f1 f2 c1
          simp only [piV, mkV]
          rw [hGv "ext" x (Or.inr rfl), hcb "fv" x _ (by decide), hcb "mroot" x _ (by decide),
            hcb "mcov" x _ (by decide)]
          by_cases hh : r.2.l "hv" = x <;> simp only [hh, ite_true, ite_false] at f1 f2 c1 <;> omega)
      simpa [piV, mkV] using this
    · rw [hfw']
      have := parkF hSB k (by simp [mkF]) ({ pc := 2, id := c'.id, l := keepF c'.l } : Cpu) r.1 rfl
        (by simp [mkF, hid', hrid]) (by simp [mkF, keepF_tab, hL])
        (by simpa [keepF_nt, hL] using hl2.bNt) (by simpa [keepF_fc, hL] using hl2.bFc)
        (by simpa [keepF_src, hL] using hl2.bSrc) (by simp [keepF_pt, hL, pt0]) (by simp [keepF_pv, hL, pv0])
        (fun w i hw => by simp only [mkF]; rw [over_ne _ _ _ (ctxWord_ne hw)])
      simpa [mkF, upd_twice] using this

end Files.Vc
