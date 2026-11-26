-- Copyright 2026 Pebblebed Management Company, LLC.
import files.vcount_inv
import concurrency.adaptive_call

/-!
# files/vcount_c.lean

The joined count of files/vcount.lean, of the program as the C has
it: the adaptive lock's real bodies where vcount.lean has its
specification, and vnode.c's own `vnode_put` (the decrement, then the
filesystem's release where the exchange took the count from one to
zero) where fscontext.lean's model of that call has the decrement
alone. model/Refine.lean carries the invariant: every state this
program reaches projects, through the pc map, to a state vcount.lean's
program reaches (`refines`); `sim_ok` is by a contract of three calls
(model/Call.lean; `vcContract`: the lock's two and `vnode_put`), with
a check of the three bodies alone and no check of this program.

`relink` is the one change to fscontext.lean's statements: the body
inlined at each call whose text is `vnode_put(f)` is
files/vnode.lean's `vnodePutS`, the statement vnode.c's `vnode_put` is
printed from. The call texts are untouched, so fscontext.c is the
printer's output of either. `vnode_get`'s body is the same statement
in the two modules already (`get_same`). So this program inlines, at
every call, the body the C calls. One body is inlined up to the names
of two locals: adaptive_release's `w` and `m`, which vnode.lean also
uses (`rnS`); a C function's locals are its own, the model's are the
CPU's, and files/fscontext_inv.lean could inline the release as it
stands only because fscontext.lean has no local of either name.

The theorems are vcount_inv.lean's, of every state this program
reaches, for any number of CPUs: `vnode_count_c`, `freed_unnamed_c`,
`named_live_c`, `held_live_c`. A CPU is read through the pc map
(`rmap.abs`): what it holds is what vcount.lean's program holds at
the pc it stands for. The filesystem's release is in the text of
vnode.c's `vnode_put`, under the test that the exchange replaced a
one, wherever it is called from (fscontext's four calls now among
them); `freed_unnamed_c` is what holds then, and as long as the count
stays zero. Whether it stays zero until the release has run is the
filesystem's (a lookup may hand a vnode out again whatever its count,
files/INVARIANTS.md, vnode_ops), not the core's.
-/

set_option warningAsError true

namespace Files.Vc
open Model Files.Join Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat}

/-! ## The program as the C has it -/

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

/-- fscontext.lean's model of `vnode_get` is vnode.lean's statement. -/
theorem get_same (x : String) : Fsc.vnodeGet x = .call s!"vnode_get({x})" (Vn.vnodeGetS x) := rfl

/-- The lock's release with its two private locals `w` and `m`
renamed: vnode.lean has locals of those names (a walk's result, a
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

/-- vcount.lean's test over the real bodies. -/
def testC : Stmt :=
  .seq initCpu
  (.«while» .tt (.seq (.assign "f" (.lit 0)) (.seq (.choose "side" (.lit 2))
     (.ite (.eq (.var "side") (.lit 0)) (bodyOf Vn.test)
       (relink (bodyOf (Fsc.test acquire (rnS release))))))))

def progC : List Instr := compile testC 0

/-! ## The contract this program calls by

Three callees (model/Call.lean): the lock's two, the release with
its two locals renamed, and `vnode_put(f)`, whose abstract body is
fscontext.lean's decrement and whose real one is vnode.c's, the
release test after the decrement a stutter at the abstract body's
end. The lock's own locals are the renamed ones. -/

/-- fscontext.lean's model of `vnode_put(f)`: the decrement alone. -/
def putAbs : Stmt :=
  match Fsc.vnodePut "f" with
  | .call _ b => b
  | s => s

/-- The pc map of vnode.c's `vnode_put` onto the decrement: its own
instructions, then stutters at the end. -/
def putMap : List Nat :=
  List.range putAbs.size ++ List.replicate ((Vn.vnodePutS "f").size - putAbs.size) putAbs.size

/-- The contract: the lock's two calls, the release renamed, and
`vnode_put(f)`. -/
def vcContract : Call.Contract :=
  { privW := privateWords
    privL := privateLocals.map rn
    specs := [⟨absAcquire, acquire, acquireMap⟩, ⟨absRelease, rnS release, releaseMap⟩,
              ⟨putAbs, Vn.vnodePutS "f", putMap⟩] }

/-- The three real bodies refine their abstract ones, each as a
program of its own: the lock's (the release as renamed here) and
`vnode_put`'s. No instruction of this module's program is examined. -/
theorem vcContract_ok : vcContract.ok = true := by decide

/-- The words and locals vcount.lean's program has: the two modules',
and the lock's interface. -/
def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "owner" || w == "slot" || w == "umask" || w == "refs" ||
                      w == "vcnt" || w == "clive" || w == "box" || w == "ext" || w == "fext" ||
                      w == "fv" || w == "frefs" || w == "flive" || w == "mroot" || w == "mcov" ||
                      w == "mlive"
    keepL := fun x => x == "l" || x == "me" || x == "self" || x == "old" || x == "op" || x == "tab" ||
                      x == "nt" || x == "ok" || x == "src" || x == "f" || x == "e" || x == "bx" ||
                      x == "pt" || x == "fc" || x == "root" || x == "hv" || x == "mv" || x == "nv" ||
                      x == "pv" || x == "ov" || x == "sn" || x == "side" || x == "v" || x == "nf" ||
                      x == "r" || x == "x" || x == "mf" || x == "hf" || x == "at" || x == "nm" ||
                      x == "m" || x == "start" || x == "cur" || x == "wk" || x == "w" || x == "dir" ||
                      x == "sk" || x == "c" || x == "nd" || x == "ls" || x == "lk" || x == "nl" ||
                      x == "fol" || x == "lnk" || x == "sq" || x == "stk"
    φ := vcContract.phiT (test absAcquire absRelease) }

set_option maxRecDepth 100000 in
theorem respects_ok : respects rmap progA = true := by rw [progA_eq]; decide +kernel

set_option maxRecDepth 100000 in
/-- The joined program's instructions read nothing that is the lock's own:
the pass over the abstract program that the lock's contract asks
(`vcContract`). -/
theorem respects_lock : respects (vcContract.rmap (test absAcquire absRelease)) progA = true := by
  rw [progA_eq]; decide +kernel
set_option maxRecDepth 100000 in
/-- The program with the real bodies is the abstract one with each
call of a callee made the call of its real body. -/
theorem test_inline : vcContract.inline (test absAcquire absRelease) = testC := by
  decide +kernel
/-- The program with the real lock refines the one over its
specification: by the contract (model/Call.lean,
`Contract.simOK_inline_of`), with no check of the 1159 instructions
that inline the real bodies. -/
theorem sim_ok : simOK rmap progC progA = true := by
  have h := vcContract.simOK_inline_of vcContract_ok (test absAcquire absRelease) rmap
    (vcContract.phiT_eq vcContract_ok _ (by decide)) (by decide) respects_lock respects_ok
  rwa [test_inline] at h

/-! ## The theorems, of the program as the C has it -/

/-- Every state the C reaches is, through the map, one the proof covers. -/
theorem refines {s : Sys n} (h : Reach progC (init n) s) :
    ∃ s', Inv s' ∧ (∀ w i, rmap.keepW w = true → s.g w i = s'.g w i) ∧
      ∀ c, rmap.abs (s.cpu c) = rmap.proj (s'.cpu c) := by
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok (vcContract.phiT_zero vcContract_ok (test absAcquire absRelease) (by decide)) h
  exact ⟨s', inv_reach hr, fun w i hw => refines_word rmap he hw i,
    fun c => congrArg (fun t => t.cpu c) he⟩

theorem viewV_proj_pc (c : Cpu) : (viewV (rmap.proj c)).pc = (viewV c).pc := by
  by_cases h : inV c.pc <;> simp [viewV, RMap.proj, h]

theorem viewV_proj_id (c : Cpu) : (viewV (rmap.proj c)).id = (viewV c).id := by
  by_cases h : inV c.pc <;> simp [viewV, RMap.proj, h]

theorem keepV_locals (b : Bool) (l : String → Nat) (x : String) (hx : rmap.locals l x = l x) :
    keepV b (rmap.locals l) x = keepV b l x := by
  unfold keepV; rw [hx]

theorem keepF_locals (l : String → Nat) (x : String) (hx : rmap.locals l x = l x) :
    keepF (rmap.locals l) x = keepF l x := by
  unfold keepF; rw [hx]

theorem viewV_proj_l (c : Cpu) (x : String) (hx : rmap.keepL x = true) :
    (viewV (rmap.proj c)).l x = (viewV c).l x := by
  have e : rmap.locals c.l x = c.l x := by simp [RMap.locals, hx]
  by_cases h : inV c.pc
  · simp only [viewV, RMap.proj, h, ite_true]; exact e
  · simp only [viewV, RMap.proj, h, ite_false]; exact keepV_locals _ _ _ e

theorem viewF_proj_pc (c : Cpu) : (viewF (rmap.proj c)).pc = (viewF c).pc := by
  by_cases h : c.pc ≤ 1 <;> by_cases h' : 703 ≤ c.pc ∧ c.pc ≤ 901 <;> simp [viewF, RMap.proj, h, h']

theorem viewF_proj_id (c : Cpu) : (viewF (rmap.proj c)).id = (viewF c).id := by
  by_cases h : c.pc ≤ 1 <;> by_cases h' : 703 ≤ c.pc ∧ c.pc ≤ 901 <;> simp [viewF, RMap.proj, h, h']

theorem viewF_lo {c : Cpu} (h : c.pc ≤ 1) : viewF c = c := by simp [viewF, h]

theorem viewF_else {c : Cpu} (h : ¬ c.pc ≤ 1) (h' : ¬ (703 ≤ c.pc ∧ c.pc ≤ 901)) :
    viewF c = { pc := 2, id := c.id, l := keepF c.l } := by simp [viewF, h, h']

theorem viewF_proj_l (c : Cpu) (x : String) (hx : rmap.keepL x = true) :
    (viewF (rmap.proj c)).l x = (viewF c).l x := by
  have e : rmap.locals c.l x = c.l x := by simp [RMap.locals, hx]
  by_cases h : c.pc ≤ 1
  · rw [viewF_lo (c := rmap.proj c) h, viewF_lo h]; exact e
  · by_cases h' : 703 ≤ c.pc ∧ c.pc ≤ 901
    · rw [viewF_in (c := rmap.proj c) h', viewF_in h']; exact e
    · rw [viewF_else (c := rmap.proj c) h h', viewF_else h h']; exact keepF_locals _ _ e

/-- What a CPU holds is read from kept locals only, so the projection
does not move it. -/
theorem held_proj (c : Cpu) : held (rmap.proj c) = held c := by
  have hv : Vn.Eqv (viewV c) (viewV (rmap.proj c)) :=
    ⟨viewV_proj_pc c, viewV_proj_id c, viewV_proj_l c "at" (by simp [rmap]),
     viewV_proj_l c "c" (by simp [rmap]),
     viewV_proj_l c "cur" (by simp [rmap]),
     viewV_proj_l c "dir" (by simp [rmap]),
     viewV_proj_l c "f" (by simp [rmap]),
     viewV_proj_l c "hf" (by simp [rmap]),
     viewV_proj_l c "hv" (by simp [rmap]),
     viewV_proj_l c "lnk" (by simp [rmap]),
     viewV_proj_l c "ls" (by simp [rmap]),
     viewV_proj_l c "m" (by simp [rmap]),
     viewV_proj_l c "mf" (by simp [rmap]),
     viewV_proj_l c "mv" (by simp [rmap]),
     viewV_proj_l c "nf" (by simp [rmap]),
     viewV_proj_l c "nm" (by simp [rmap]),
     viewV_proj_l c "ov" (by simp [rmap]),
     viewV_proj_l c "r" (by simp [rmap]),
     viewV_proj_l c "root" (by simp [rmap]),
     viewV_proj_l c "sn" (by simp [rmap]),
     viewV_proj_l c "sq" (by simp [rmap]),
     viewV_proj_l c "start" (by simp [rmap]),
     viewV_proj_l c "stk" (by simp [rmap]),
     viewV_proj_l c "v" (by simp [rmap]),
     viewV_proj_l c "w" (by simp [rmap]),
     viewV_proj_l c "x" (by simp [rmap]),
     fun _ h => by rw [viewV_proj_l c "e" (by simp [rmap])]; exact h,
     fun _ => by rw [viewV_proj_l c "ok" (by simp [rmap]), viewV_proj_l c "e" (by simp [rmap])],
     fun _ => by rw [viewV_proj_l c "ok" (by simp [rmap])]⟩
  have hf : Fsc.Eqv (viewF c) (viewF (rmap.proj c)) :=
    ⟨viewF_proj_pc c, viewF_proj_id c, viewF_proj_l c "bx" (by simp [rmap]),
     viewF_proj_l c "f" (by simp [rmap]),
     viewF_proj_l c "fc" (by simp [rmap]),
     viewF_proj_l c "hv" (by simp [rmap]),
     viewF_proj_l c "l" (by simp [rmap]),
     viewF_proj_l c "me" (by simp [rmap]),
     viewF_proj_l c "mv" (by simp [rmap]),
     viewF_proj_l c "nt" (by simp [rmap]),
     viewF_proj_l c "nv" (by simp [rmap]),
     viewF_proj_l c "old" (by simp [rmap]),
     viewF_proj_l c "pt" (by simp [rmap]),
     viewF_proj_l c "pv" (by simp [rmap]),
     viewF_proj_l c "root" (by simp [rmap]),
     viewF_proj_l c "self" (by simp [rmap]),
     viewF_proj_l c "src" (by simp [rmap]),
     viewF_proj_l c "tab" (by simp [rmap]),
     by rw [viewF_proj_l c "sn" (by simp [rmap]), viewF_proj_l c "ov" (by simp [rmap])],
     fun _ => viewF_proj_l c "ov" (by simp [rmap]),
     fun _ => by rw [viewF_proj_l c "ok" (by simp [rmap])]⟩
  unfold held
  rw [hv.heldV, hf.heldV]

theorem cb_eq {s s' : Sys n} (hw : ∀ w i, rmap.keepW w = true → s.g w i = s'.g w i) (w : String)
    (hk : rmap.keepW w = true) (x m : Nat) : countBelow s.g w x m = countBelow s'.g w x m :=
  countBelow_congr m (fun j _ => hw w j hk)

/-- A vnode's count is its references, in the program as the C has
it: the filesystems' own, the contexts' root and current-directory
words naming it, the open files' words, the mounts' root and covered
words, and what the CPUs hold. -/
theorem vnode_count_c {s : Sys n} (h : Reach progC (init n) s) (x : Nat) (hx : 1 ≤ x) :
    s.g "vcnt" x =
      s.g "ext" x + countBelow s.g "slot" x Fsc.SB + countBelow s.g "fv" x Vn.FB +
      countBelow s.g "mroot" x Vn.MB + countBelow s.g "mcov" x Vn.MB +
      cpuSum s.cpu (fun c => (held (rmap.abs c)).count x) := by
  obtain ⟨s', hi, hw, hc⟩ := refines h
  rw [hw "vcnt" x (by simp [rmap]), hw "ext" x (by simp [rmap]), cb_eq hw "slot" (by simp [rmap]),
    cb_eq hw "fv" (by simp [rmap]), cb_eq hw "mroot" (by simp [rmap]), cb_eq hw "mcov" (by simp [rmap]),
    hi.vnode_count x hx]
  have e : cpuSum s'.cpu (fun c => (held c).count x) =
      cpuSum s.cpu (fun c => (held (rmap.abs c)).count x) := by
    unfold cpuSum
    exact congrArg List.sum (List.map_congr_left (fun c _ => by
      show (held (s'.cpu c)).count x = (held (rmap.abs (s.cpu c))).count x
      rw [hc c, held_proj]))
  rw [e]

/-- A vnode is released only when nothing names it: with its count
zero no filesystem keeps a reference of its own, no context's word, no
file's word and no mount's word names it, and no CPU holds it. -/
theorem freed_unnamed_c {s : Sys n} (h : Reach progC (init n) s) (x : Nat) (hx : 1 ≤ x)
    (hz : s.g "vcnt" x = 0) :
    s.g "ext" x = 0 ∧ (∀ j, j < Fsc.SB → s.g "slot" j ≠ x) ∧ (∀ f, f < Vn.FB → s.g "fv" f ≠ x) ∧
    (∀ m, m < Vn.MB → s.g "mroot" m ≠ x ∧ s.g "mcov" m ≠ x) ∧
    ∀ c, (held (rmap.abs (s.cpu c))).count x = 0 := by
  have e := vnode_count_c h x hx
  refine ⟨by omega, fun j hj ej => ?_, fun f hf ef => ?_, fun m hm => ⟨fun em => ?_, fun em => ?_⟩, fun c => ?_⟩
  · have := countBelow_pos s.g "slot" x Fsc.SB j hj ej; omega
  · have := countBelow_pos s.g "fv" x Vn.FB f hf ef; omega
  · have := countBelow_pos s.g "mroot" x Vn.MB m hm em; omega
  · have := countBelow_pos s.g "mcov" x Vn.MB m hm em; omega
  · exact cpuSum_zero (h := fun c => (held (rmap.abs c)).count x) (by omega) c

/-- While a context's root or current-directory word, an open file's
word or a mount's root or covered word names a vnode, the vnode is not
released. -/
theorem named_live_c {s : Sys n} (h : Reach progC (init n) s) (x : Nat) (hx : 1 ≤ x)
    (hn : (∃ j, j < Fsc.SB ∧ s.g "slot" j = x) ∨ (∃ f, f < Vn.FB ∧ s.g "fv" f = x) ∨
      (∃ m, m < Vn.MB ∧ (s.g "mroot" m = x ∨ s.g "mcov" m = x))) : 1 ≤ s.g "vcnt" x := by
  refine Nat.pos_of_ne_zero (fun hz => ?_)
  obtain ⟨-, h1, h2, h3, -⟩ := freed_unnamed_c h x hx hz
  rcases hn with ⟨j, hj, e⟩ | ⟨f, hf, e⟩ | ⟨m, hm, e | e⟩
  · exact h1 j hj e
  · exact h2 f hf e
  · exact (h3 m hm).1 e
  · exact (h3 m hm).2 e

/-- Nor while a CPU holds it: in its hand, in a walk, between a count
and a word. -/
theorem held_live_c {s : Sys n} (h : Reach progC (init n) s) (x : Nat) (hx : 1 ≤ x) (c : Fin n)
    (hc : x ∈ held (rmap.abs (s.cpu c))) : 1 ≤ s.g "vcnt" x := by
  refine Nat.pos_of_ne_zero (fun hz => ?_)
  have := (freed_unnamed_c h x hx hz).2.2.2.2 c
  have := List.count_pos_iff.2 hc
  omega

/-! No `sorry` beneath the theorems. -/

/-- info: 'Files.Vc.vnode_count_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vnode_count_c

/-- info: 'Files.Vc.freed_unnamed_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms freed_unnamed_c

end Files.Vc
