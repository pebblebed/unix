-- Copyright 2026 Pebblebed Management Company, LLC.
import files.vcount_step

/-!
# files/vcount_inv.lean

The joined invariant of files/vcount.lean on every reachable state
(`inv_init`, `inv_step`, `inv_reach`) and the theorems read off it,
for any number of CPUs:

* `vnode_count`: a vnode's count is the filesystems' own references
  (`ext`), the contexts' root and current-directory words naming it,
  the open files' words, the mounts' root and covered words, and the
  references the CPUs hold (`held`: what files/vnode.lean lists for a
  CPU inside its code and files/fscontext.lean for one inside its
  own, the vnode in a CPU's hand counted once, by whichever module's
  code the CPU is in).
* `freed_unnamed`: at count zero none of those is left, so
  vnode_put's release, which runs when its exchange took the count
  from one to zero, runs only when nothing names the vnode and no CPU
  holds it; `named_live`: a vnode that a context's word, a file's word
  or a mount's word names is not released; `held_live`: nor one a CPU
  holds, a walk's among them.
-/

set_option warningAsError true

namespace Files.Vc
open Model Files.Join Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat}

theorem keepV_zero (b : Bool) : keepV b (fun _ => 0) = fun _ => 0 := by
  funext x; unfold keepV; split <;> (try split) <;> rfl

theorem cvOf_init : cvOf (init n) = (init n).cpu := by
  funext c
  simp only [cvOf, init]
  rw [viewV_inF (Or.inl (Nat.zero_le _))]
  simp [keepV_zero]

theorem cfOf_init : cfOf (init n) = (init n).cpu := by
  funext c; simp [cfOf, init, viewF]

theorem fside_init (x : Nat) (hx : 1 ≤ x) : fside (init n).g (init n).cpu x = 0 := by
  unfold fside
  rw [Fsc.cpuSum_init_F x hx]
  simp only [init, Fsc.countBelow_zero _ x hx]

theorem inv_init : Inv (init n) where
  pcB := fun c => by simp [init]
  fZ := fun c hc => by simp [init] at hc
  vn := by
    have := mkV_inv (Vn.inv_init (n := n)) (init n).g (init n).cpu (fside (init n).g (init n).cpu)
      (fun c => Vn.Eqv.rfl' _) (fun _ _ _ => rfl) (fun x hx => by
        rw [fside_init x hx, Vn.cpuSum_init_V x hx]
        simp only [init, Vn.countBelow_zero _ _ x hx])
    simpa [piV, cvOf_init, cfOf_init] using this
  fsc := by
    have := mkF_inv (Fsc.inv_init (n := n)) (init n).g (init n).cpu (fun c => Fsc.Eqv.rfl' _)
      (fun _ _ _ => rfl)
    simpa [piF, cfOf_init] using this

/-- Every step of every CPU keeps the joined invariant. -/
theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step progA s k v) := by
  have hb := h.pcB k
  by_cases h0 : (s.cpu k).pc ≤ 1
  · obtain ⟨ins, hF, hJ, hok⟩ := f_at0 h0
    exact step_inF h k v 0 ins (Or.inl h0) (Or.inl ⟨h0, rfl⟩) hF hJ hok
  by_cases h1 : (s.cpu k).pc ≤ 4
  · exact step_glue h k v (by omega)
  by_cases h2 : (s.cpu k).pc = 5
  · exact step_enter h k v h2
  by_cases h3 : (s.cpu k).pc ≤ 701
  · exact step_inV h k v (by omega) h3
  by_cases h4 : (s.cpu k).pc = 702
  · exact step_exitV h k v h4
  by_cases h5 : (s.cpu k).pc ≤ 901
  · obtain ⟨ins, hF, hJ, hok⟩ := f_at (by omega) h5
    exact step_inF h k v 700 ins (Or.inr ⟨by omega, h5⟩) (Or.inr ⟨by omega, rfl⟩) hF hJ hok
  · exact step_glue h k v (by omega)

theorem inv_reach {s : Sys n} (h : Reach progA (init n) s) : Inv s :=
  Reach.inv inv_init inv_step h

/-! ## The count -/

/-- The vnode references a CPU holds: vnode.lean's list of its view
and fscontext.lean's of its view. A CPU inside one module's code is
parked in the other's view and holds nothing there but 0, which names
no vnode. -/
def held (c : Cpu) : List Nat := Vn.heldV (viewV c) ++ Fsc.heldV (viewF c)

theorem cpuSum_add (cpu : Fin n → Cpu) (f g : Cpu → Nat) :
    cpuSum cpu (fun c => f c + g c) = cpuSum cpu f + cpuSum cpu g := by
  unfold cpuSum
  induction List.finRange n with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem held_sum (s : Sys n) (x : Nat) :
    cpuSum s.cpu (fun c => (held c).count x) =
      cpuSum (cvOf s) (fun c => (Vn.heldV c).count x) + cpuSum (cfOf s) (fun c => (Fsc.heldV c).count x) := by
  have : (fun c : Cpu => (held c).count x) =
      fun c => (Vn.heldV (viewV c)).count x + (Fsc.heldV (viewF c)).count x := by
    funext c; simp [held, List.count_append]
  rw [this, cpuSum_add]
  rfl

/-- The joined count, of a state with the invariant. -/
theorem Inv.vnode_count {s : Sys n} (h : Inv s) (x : Nat) (hx : 1 ≤ x) :
    s.g "vcnt" x =
      s.g "ext" x + countBelow s.g "slot" x Fsc.SB + countBelow s.g "fv" x Vn.FB +
      countBelow s.g "mroot" x Vn.MB + countBelow s.g "mcov" x Vn.MB +
      cpuSum s.cpu (fun c => (held c).count x) := by
  have e := h.count x hx
  rw [held_sum]
  simp only [fside] at e
  omega

/-- A vnode's count is its references: the filesystems' own, the
contexts' root and current-directory words naming it, the open files'
words, the mounts' root and covered words, and what the CPUs hold. No
assumption about another module is left. -/
theorem vnode_count {s : Sys n} (h : Reach progA (init n) s) (x : Nat) (hx : 1 ≤ x) :
    s.g "vcnt" x =
      s.g "ext" x + countBelow s.g "slot" x Fsc.SB + countBelow s.g "fv" x Vn.FB +
      countBelow s.g "mroot" x Vn.MB + countBelow s.g "mcov" x Vn.MB +
      cpuSum s.cpu (fun c => (held c).count x) :=
  (inv_reach h).vnode_count x hx

theorem Inv.freed_unnamed {s : Sys n} (h : Inv s) (x : Nat) (hx : 1 ≤ x) (hz : s.g "vcnt" x = 0) :
    s.g "ext" x = 0 ∧ (∀ j, j < Fsc.SB → s.g "slot" j ≠ x) ∧ (∀ f, f < Vn.FB → s.g "fv" f ≠ x) ∧
    (∀ m, m < Vn.MB → s.g "mroot" m ≠ x ∧ s.g "mcov" m ≠ x) ∧ ∀ c, (held (s.cpu c)).count x = 0 := by
  have e := h.vnode_count x hx
  refine ⟨by omega, fun j hj ej => ?_, fun f hf ef => ?_, fun m hm => ⟨fun em => ?_, fun em => ?_⟩, fun c => ?_⟩
  · have := countBelow_pos s.g "slot" x Fsc.SB j hj ej; omega
  · have := countBelow_pos s.g "fv" x Vn.FB f hf ef; omega
  · have := countBelow_pos s.g "mroot" x Vn.MB m hm em; omega
  · have := countBelow_pos s.g "mcov" x Vn.MB m hm em; omega
  · exact cpuSum_zero (h := fun c => (held c).count x) (by omega) c

/-- A vnode is released only when nothing names it: with its count
zero no filesystem keeps a reference of its own, no context's word, no
file's word and no mount's word names it, and no CPU holds it. -/
theorem freed_unnamed {s : Sys n} (h : Reach progA (init n) s) (x : Nat) (hx : 1 ≤ x)
    (hz : s.g "vcnt" x = 0) :
    s.g "ext" x = 0 ∧ (∀ j, j < Fsc.SB → s.g "slot" j ≠ x) ∧ (∀ f, f < Vn.FB → s.g "fv" f ≠ x) ∧
    (∀ m, m < Vn.MB → s.g "mroot" m ≠ x ∧ s.g "mcov" m ≠ x) ∧ ∀ c, (held (s.cpu c)).count x = 0 :=
  (inv_reach h).freed_unnamed x hx hz

/-- While a context's root or current-directory word, an open file's
word or a mount's root or covered word names a vnode, the vnode is not
released. -/
theorem named_live {s : Sys n} (h : Reach progA (init n) s) (x : Nat) (hx : 1 ≤ x)
    (hn : (∃ j, j < Fsc.SB ∧ s.g "slot" j = x) ∨ (∃ f, f < Vn.FB ∧ s.g "fv" f = x) ∨
      (∃ m, m < Vn.MB ∧ (s.g "mroot" m = x ∨ s.g "mcov" m = x))) : 1 ≤ s.g "vcnt" x := by
  refine Nat.pos_of_ne_zero (fun hz => ?_)
  obtain ⟨-, h1, h2, h3, -⟩ := freed_unnamed h x hx hz
  rcases hn with ⟨j, hj, e⟩ | ⟨f, hf, e⟩ | ⟨m, hm, e | e⟩
  · exact h1 j hj e
  · exact h2 f hf e
  · exact (h3 m hm).1 e
  · exact (h3 m hm).2 e

/-- Nor while a CPU holds it: in its hand, in a walk, between a count
and a word. -/
theorem held_live {s : Sys n} (h : Reach progA (init n) s) (x : Nat) (hx : 1 ≤ x) (c : Fin n)
    (hc : x ∈ held (s.cpu c)) : 1 ≤ s.g "vcnt" x := by
  refine Nat.pos_of_ne_zero (fun hz => ?_)
  have := (freed_unnamed h x hx hz).2.2.2.2 c
  have := List.count_pos_iff.2 hc
  omega

/-! No `sorry` beneath the theorems. -/

/-- info: 'Files.Vc.vnode_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vnode_count

/-- info: 'Files.Vc.freed_unnamed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms freed_unnamed

/-! ## What the clients over the lock's real bodies share

`relink` and the renaming (`rn` to `rnS`) say nothing of any lock.
vcount_c.lean (the previous lock's bodies) and vcount_lend.lean (the
lending ones) both use them. -/

/-- The statement with vnode.c's `vnode_put` inlined at fscontext's
calls of it. -/
def relink : Stmt → Stmt
  | .seq a b => .seq (relink a) (relink b)
  | .ite c t e => .ite c (relink t) (relink e)
  | .«while» c b => .«while» c (relink b)
  | .call txt b => if txt = "vnode_put(f)" then .call txt (Vn.vnodePutS "f") else .call txt (relink b)
  | .ghost b => .ghost (relink b)
  | .block b => .block (relink b)
  | s => s

/-- A lock body's two private locals `w` and `m` renamed:
vnode.lean has locals of those names (a walk's result, a
mount), the C's are each function's own, and the model has one
namespace for a CPU. -/
def rn (x : String) : String := if x = "w" then "lw" else if x = "m" then "lm" else x
def rnE : Expr → Expr
  | .var x => .var (rn x)
  | .add a b => .add (rnE a) (rnE b)
  | .mul a b => .mul (rnE a) (rnE b)
  | .mod a b => .mod (rnE a) (rnE b)
  | .sub a b => .sub (rnE a) (rnE b)
  | e => e
def rnR (r : Ref) : Ref := { r with idx := r.idx.map rnE }
def rnC : Cond → Cond
  | .eq a b => .eq (rnE a) (rnE b)
  | .ne a b => .ne (rnE a) (rnE b)
  | .lt a b => .lt (rnE a) (rnE b)
  | .and a b => .and (rnC a) (rnC b)
  | .or a b => .or (rnC a) (rnC b)
  | .tt => .tt
def rnS : Stmt → Stmt
  | .seq a b => .seq (rnS a) (rnS b)
  | .assign x e => .assign (rn x) (rnE e)
  | .load x r => .load (rn x) (rnR r)
  | .store r e => .store (rnR r) (rnE e)
  | .fetchAdd x r e => .fetchAdd (rn x) (rnR r) (rnE e)
  | .cas x r a b => .cas (rn x) (rnR r) (rnE a) (rnE b)
  | .xchg x r e => .xchg (rn x) (rnR r) (rnE e)
  | .choose x b => .choose (rn x) (rnE b)
  | .ite c t e => .ite (rnC c) (rnS t) (rnS e)
  | .«while» c b => .«while» (rnC c) (rnS b)
  | .call t b => .call t (rnS b)
  | .ghost b => .ghost (rnS b)
  | .block b => .block (rnS b)
  | s => s

end Files.Vc
