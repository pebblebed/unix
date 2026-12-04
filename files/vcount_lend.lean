-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.adaptive_lending
import files.vcount_inv

/-!
# files/vcount_lend.lean

The joined count of files/vcount.lean, of the program with the
LENDING acquire and release and vnode.c's own `vnode_put` inlined
(`progLend`; PEB-1099, S4b): files/vcount_c.lean's four theorems,
which are of the previous bodies, stated of the lending ones
(`vnode_count_lend`, `freed_unnamed_lend`, `named_live_lend`,
`held_live_lend`) in the same statements, with this module's map
for that one's.

vcount_c.lean does not call by the lock's contract but by one of its
own, of three calls: the lock's two and `vnode_put(f)`, whose
abstract body is fscontext.lean's decrement and whose real one is
vnode.c's. So the lending bodies' contract
(concurrency/adaptive_lending.lean, `lendContract`) does not carry
it, and this module has the three-call contract with the lending
bodies (`vcLend`) and its one check (`vcLend_ok`: each of the three
real bodies, as a program of its own, refines its abstract one; an
evaluation over the three bodies and over no client). The client's
refinement is then model/Call.lean's `Contract.simOK_inline`, with
one pass over the abstract program (`respects_lend`); no
instruction of `progLend` is examined and no pc of it is named.

As in vcount_c.lean the lock's bodies have two locals renamed, `w`
and `m`, which vnode.lean also uses: a C function's locals are its
own, the model's are the CPU's. Here both lending bodies are renamed
(`rnlS`), the acquire too, whether or not it has a local of either
name. The renaming's five functions are vcount_c.lean's `rn` to
`rnS`, written again here (`rnl` to `rnlS`) only because this module
does not import that one; they say nothing of either lock, and the
clean-up behind the switch (PEB-1099, S7) leaves one copy, with
`relinkL`, which is vcount_c.lean's `relink`: a module both import,
which builds the previous bodies' clients again and so is not the
switching piece's.

`test_inline_lend`: `progLend` is `testLend`, the test written with
the lending bodies as they enter the contract, renamed, and
vnode.c's `vnode_put` relinked (vcount_c.lean's `test_inline` and
`testC`, of the previous ones). The lending bodies are
concurrency/lendlock2.lean's with their names made the lock's own,
which concurrency/lendlock2_equiv.lean ties step for step to the
program concurrency/lendlock2.c, the kernel's lock since the switch
of PEB-1099, is printed from.

This module imports the lending leaf and files/vcount_inv.lean only:
it reaches nothing of the previous bodies (tools/sealcheck.py) and
changes no statement of vcount_c.lean. Sequential consistency only.
-/

set_option warningAsError true

namespace Files.Vc
open Model Files.Join
open Concurrency.Adaptive.Spec (absAcquire absRelease lendAcquire lendRelease lendAcquireMap lendReleaseMap
  lendWords lendLocals)

variable {n : Nat}

/-! ## The renaming -/

/-- The lock's two locals `w` and `m` renamed, as vcount_c.lean's
`rn`. -/
def rnl (x : String) : String := if x = "w" then "lw" else if x = "m" then "lm" else x
def rnlE : Expr → Expr
  | .var x => .var (rnl x)
  | .add a b => .add (rnlE a) (rnlE b)
  | .mul a b => .mul (rnlE a) (rnlE b)
  | .mod a b => .mod (rnlE a) (rnlE b)
  | .sub a b => .sub (rnlE a) (rnlE b)
  | e => e
def rnlR (r : Ref) : Ref := { r with idx := r.idx.map rnlE }
def rnlC : Cond → Cond
  | .eq a b => .eq (rnlE a) (rnlE b)
  | .ne a b => .ne (rnlE a) (rnlE b)
  | .lt a b => .lt (rnlE a) (rnlE b)
  | .and a b => .and (rnlC a) (rnlC b)
  | .or a b => .or (rnlC a) (rnlC b)
  | .tt => .tt
def rnlS : Stmt → Stmt
  | .seq a b => .seq (rnlS a) (rnlS b)
  | .assign x e => .assign (rnl x) (rnlE e)
  | .load x r => .load (rnl x) (rnlR r)
  | .store r e => .store (rnlR r) (rnlE e)
  | .fetchAdd x r e => .fetchAdd (rnl x) (rnlR r) (rnlE e)
  | .cas x r a b => .cas (rnl x) (rnlR r) (rnlE a) (rnlE b)
  | .xchg x r e => .xchg (rnl x) (rnlR r) (rnlE e)
  | .choose x b => .choose (rnl x) (rnlE b)
  | .ite c t e => .ite (rnlC c) (rnlS t) (rnlS e)
  | .«while» c b => .«while» (rnlC c) (rnlS b)
  | .call t b => .call t (rnlS b)
  | .ghost b => .ghost (rnlS b)
  | .block b => .block (rnlS b)
  | s => s

/-! ## The contract this program calls by -/

/-- fscontext.lean's model of `vnode_put(f)`: the decrement alone. -/
def putAbsL : Stmt :=
  match Fsc.vnodePut "f" with
  | .call _ b => b
  | s => s

/-- The pc map of vnode.c's `vnode_put` onto the decrement: its own
instructions, then stutters at the end. -/
def putMapL : List Nat :=
  List.range putAbsL.size ++ List.replicate ((Vn.vnodePutS "f").size - putAbsL.size) putAbsL.size

/-- The contract with the lending bodies: the lock's two calls, both
bodies renamed, and `vnode_put(f)`. -/
def vcLend : Call.Contract :=
  { privW := lendWords
    privL := lendLocals.map rnl
    specs := [⟨absAcquire, rnlS lendAcquire, lendAcquireMap⟩, ⟨absRelease, rnlS lendRelease, lendReleaseMap⟩,
              ⟨putAbsL, Vn.vnodePutS "f", putMapL⟩] }

set_option maxRecDepth 100000 in
/-- **The three real bodies refine their abstract ones**, each as a
program of its own: the lending acquire and release, as renamed
here, and `vnode_put`'s. No instruction of this module's program is
examined. -/
theorem vcLend_ok : vcLend.ok = true := by decide +kernel

/-- The program with the lending lock's bodies and vnode.c's
`vnode_put` inlined. -/
def progLend : List Instr := compile (vcLend.inline (test absAcquire absRelease)) 0

/-- The statement with vnode.c's `vnode_put` inlined at fscontext's
calls of it: vcount_c.lean's `relink`. -/
def relinkL : Stmt → Stmt
  | .seq a b => .seq (relinkL a) (relinkL b)
  | .ite c t e => .ite c (relinkL t) (relinkL e)
  | .«while» c b => .«while» c (relinkL b)
  | .call txt b => if txt = "vnode_put(f)" then .call txt (Vn.vnodePutS "f") else .call txt (relinkL b)
  | .ghost b => .ghost (relinkL b)
  | .block b => .block (relinkL b)
  | s => s

/-- vcount.lean's test over the lending bodies, as vcount_c.lean's
`testC` is over the previous ones. -/
def testLend : Stmt :=
  .seq Concurrency.Adaptive.initCpu
  (.«while» .tt (.seq (.assign "f" (.lit 0)) (.seq (.choose "side" (.lit 2))
     (.ite (.eq (.var "side") (.lit 0)) (bodyOf Vn.test)
       (relinkL (bodyOf (Fsc.test (rnlS lendAcquire) (rnlS lendRelease))))))))

set_option maxRecDepth 100000 in
/-- The program with the lending bodies is the abstract one with
each call of a callee made the call of its real body. -/
theorem test_inline_lend : vcLend.inline (test absAcquire absRelease) = testLend := by
  decide +kernel

/-- The contract's map for this program: every word and local but
the lock's own kept, the pc map constructed from the statement. -/
abbrev lmap : RMap := vcLend.rmap (test absAcquire absRelease)

set_option maxRecDepth 100000 in
/-- The joined program's instructions read nothing that is the
lock's own, the lending bodies' names among them: the one pass the
contract asks, which does not depend on the pc map. -/
theorem respects_keep : respects (vcLend.rmapOf id) progA = true := by rw [progA_eq]; decide +kernel

/-- The same pass, said of the contract's map. -/
theorem respects_lend : respects lmap progA = true := by
  rw [← respects_keep]
  unfold respects
  exact congrArg _ (funext fun ins => Call.readsKept_phi (vcLend.rmapOf id) (vcLend.phi _) ins)

/-- The program with the lending bodies refines the one over the
specification, by the contract. -/
theorem sim_lend : simOK lmap progLend progA = true :=
  vcLend.simOK_inline vcLend_ok (test absAcquire absRelease) respects_lend

/-! ## The theorems, of the program with the lending lock -/

/-- Every state it reaches is, through the map, one the proof
covers. -/
theorem refines_lend {s : Sys n} (h : Reach progLend (init n) s) :
    ∃ s', Inv s' ∧ (∀ w i, lmap.keepW w = true → s.g w i = s'.g w i) ∧
      ∀ c, lmap.abs (s.cpu c) = lmap.proj (s'.cpu c) := by
  obtain ⟨s', hr, he⟩ := vcLend.refines vcLend_ok (test absAcquire absRelease) respects_lend h
  exact ⟨s', inv_reach hr, fun w i hw => refines_word lmap he hw i,
    fun c => congrArg (fun t => t.cpu c) he⟩

theorem viewV_proj_pc_lend (c : Cpu) : (viewV (lmap.proj c)).pc = (viewV c).pc := by
  by_cases h : inV c.pc <;> simp [viewV, RMap.proj, h]

theorem viewV_proj_id_lend (c : Cpu) : (viewV (lmap.proj c)).id = (viewV c).id := by
  by_cases h : inV c.pc <;> simp [viewV, RMap.proj, h]

theorem keepV_locals_lend (b : Bool) (l : String → Nat) (x : String) (hx : lmap.locals l x = l x) :
    keepV b (lmap.locals l) x = keepV b l x := by
  unfold keepV; rw [hx]

theorem keepF_locals_lend (l : String → Nat) (x : String) (hx : lmap.locals l x = l x) :
    keepF (lmap.locals l) x = keepF l x := by
  unfold keepF; rw [hx]

theorem viewV_proj_l_lend (c : Cpu) (x : String) (hx : lmap.keepL x = true) :
    (viewV (lmap.proj c)).l x = (viewV c).l x := by
  have e : lmap.locals c.l x = c.l x := by simp [RMap.locals, hx]
  by_cases h : inV c.pc
  · simp only [viewV, RMap.proj, h, ite_true]; exact e
  · simp only [viewV, RMap.proj, h, ite_false]; exact keepV_locals_lend _ _ _ e

theorem viewF_proj_pc_lend (c : Cpu) : (viewF (lmap.proj c)).pc = (viewF c).pc := by
  by_cases h : c.pc ≤ 1 <;> by_cases h' : 703 ≤ c.pc ∧ c.pc ≤ 901 <;> simp [viewF, RMap.proj, h, h']

theorem viewF_proj_id_lend (c : Cpu) : (viewF (lmap.proj c)).id = (viewF c).id := by
  by_cases h : c.pc ≤ 1 <;> by_cases h' : 703 ≤ c.pc ∧ c.pc ≤ 901 <;> simp [viewF, RMap.proj, h, h']

theorem viewF_lo_lend {c : Cpu} (h : c.pc ≤ 1) : viewF c = c := by simp [viewF, h]

theorem viewF_else_lend {c : Cpu} (h : ¬ c.pc ≤ 1) (h' : ¬ (703 ≤ c.pc ∧ c.pc ≤ 901)) :
    viewF c = { pc := 2, id := c.id, l := keepF c.l } := by simp [viewF, h, h']

theorem viewF_proj_l_lend (c : Cpu) (x : String) (hx : lmap.keepL x = true) :
    (viewF (lmap.proj c)).l x = (viewF c).l x := by
  have e : lmap.locals c.l x = c.l x := by simp [RMap.locals, hx]
  by_cases h : c.pc ≤ 1
  · rw [viewF_lo_lend (c := lmap.proj c) h, viewF_lo_lend h]; exact e
  · by_cases h' : 703 ≤ c.pc ∧ c.pc ≤ 901
    · rw [viewF_in (c := lmap.proj c) h', viewF_in h']; exact e
    · rw [viewF_else_lend (c := lmap.proj c) h h', viewF_else_lend h h']; exact keepF_locals_lend _ _ e

/-- What a CPU holds is read from kept locals only, so the projection
does not move it. -/
theorem held_proj_lend (c : Cpu) : held (lmap.proj c) = held c := by
  have hv : Vn.Eqv (viewV c) (viewV (lmap.proj c)) :=
    ⟨viewV_proj_pc_lend c, viewV_proj_id_lend c, viewV_proj_l_lend c "at" (by decide),
     viewV_proj_l_lend c "c" (by decide),
     viewV_proj_l_lend c "cur" (by decide),
     viewV_proj_l_lend c "dir" (by decide),
     viewV_proj_l_lend c "f" (by decide),
     viewV_proj_l_lend c "hf" (by decide),
     viewV_proj_l_lend c "hv" (by decide),
     viewV_proj_l_lend c "lnk" (by decide),
     viewV_proj_l_lend c "ls" (by decide),
     viewV_proj_l_lend c "m" (by decide),
     viewV_proj_l_lend c "mf" (by decide),
     viewV_proj_l_lend c "mv" (by decide),
     viewV_proj_l_lend c "nf" (by decide),
     viewV_proj_l_lend c "nm" (by decide),
     viewV_proj_l_lend c "ov" (by decide),
     viewV_proj_l_lend c "r" (by decide),
     viewV_proj_l_lend c "root" (by decide),
     viewV_proj_l_lend c "sn" (by decide),
     viewV_proj_l_lend c "sq" (by decide),
     viewV_proj_l_lend c "start" (by decide),
     viewV_proj_l_lend c "stk" (by decide),
     viewV_proj_l_lend c "v" (by decide),
     viewV_proj_l_lend c "w" (by decide),
     viewV_proj_l_lend c "x" (by decide),
     fun _ h => by rw [viewV_proj_l_lend c "e" (by decide)]; exact h,
     fun _ => by rw [viewV_proj_l_lend c "ok" (by decide), viewV_proj_l_lend c "e" (by decide)],
     fun _ => by rw [viewV_proj_l_lend c "ok" (by decide)]⟩
  have hf : Fsc.Eqv (viewF c) (viewF (lmap.proj c)) :=
    ⟨viewF_proj_pc_lend c, viewF_proj_id_lend c, viewF_proj_l_lend c "bx" (by decide),
     viewF_proj_l_lend c "f" (by decide),
     viewF_proj_l_lend c "fc" (by decide),
     viewF_proj_l_lend c "hv" (by decide),
     viewF_proj_l_lend c "l" (by decide),
     viewF_proj_l_lend c "me" (by decide),
     viewF_proj_l_lend c "mv" (by decide),
     viewF_proj_l_lend c "nt" (by decide),
     viewF_proj_l_lend c "nv" (by decide),
     viewF_proj_l_lend c "old" (by decide),
     viewF_proj_l_lend c "pt" (by decide),
     viewF_proj_l_lend c "pv" (by decide),
     viewF_proj_l_lend c "root" (by decide),
     viewF_proj_l_lend c "self" (by decide),
     viewF_proj_l_lend c "src" (by decide),
     viewF_proj_l_lend c "tab" (by decide),
     by rw [viewF_proj_l_lend c "sn" (by decide), viewF_proj_l_lend c "ov" (by decide)],
     fun _ => viewF_proj_l_lend c "ov" (by decide),
     fun _ => by rw [viewF_proj_l_lend c "ok" (by decide)]⟩
  unfold held
  rw [hv.heldV, hf.heldV]

theorem cb_eq_lend {s s' : Sys n} (hw : ∀ w i, lmap.keepW w = true → s.g w i = s'.g w i) (w : String)
    (hk : lmap.keepW w = true) (x m : Nat) : countBelow s.g w x m = countBelow s'.g w x m :=
  countBelow_congr m (fun j _ => hw w j hk)

/-- A vnode's count is its references, in the program with the lending
lock: the filesystems' own, the contexts' root and current-directory
words naming it, the open files' words, the mounts' root and covered
words, and what the CPUs hold. -/
theorem vnode_count_lend {s : Sys n} (h : Reach progLend (init n) s) (x : Nat) (hx : 1 ≤ x) :
    s.g "vcnt" x =
      s.g "ext" x + countBelow s.g "slot" x Fsc.SB + countBelow s.g "fv" x Vn.FB +
      countBelow s.g "mroot" x Vn.MB + countBelow s.g "mcov" x Vn.MB +
      cpuSum s.cpu (fun c => (held (lmap.abs c)).count x) := by
  obtain ⟨s', hi, hw, hc⟩ := refines_lend h
  rw [hw "vcnt" x (by decide), hw "ext" x (by decide), cb_eq_lend hw "slot" (by decide),
    cb_eq_lend hw "fv" (by decide), cb_eq_lend hw "mroot" (by decide), cb_eq_lend hw "mcov" (by decide),
    hi.vnode_count x hx]
  have e : cpuSum s'.cpu (fun c => (held c).count x) =
      cpuSum s.cpu (fun c => (held (lmap.abs c)).count x) := by
    unfold cpuSum
    exact congrArg List.sum (List.map_congr_left (fun c _ => by
      show (held (s'.cpu c)).count x = (held (lmap.abs (s.cpu c))).count x
      rw [hc c, held_proj_lend]))
  rw [e]

/-- A vnode is released only when nothing names it: with its count
zero no filesystem keeps a reference of its own, no context's word, no
file's word and no mount's word names it, and no CPU holds it. -/
theorem freed_unnamed_lend {s : Sys n} (h : Reach progLend (init n) s) (x : Nat) (hx : 1 ≤ x)
    (hz : s.g "vcnt" x = 0) :
    s.g "ext" x = 0 ∧ (∀ j, j < Fsc.SB → s.g "slot" j ≠ x) ∧ (∀ f, f < Vn.FB → s.g "fv" f ≠ x) ∧
    (∀ m, m < Vn.MB → s.g "mroot" m ≠ x ∧ s.g "mcov" m ≠ x) ∧
    ∀ c, (held (lmap.abs (s.cpu c))).count x = 0 := by
  have e := vnode_count_lend h x hx
  refine ⟨by omega, fun j hj ej => ?_, fun f hf ef => ?_, fun m hm => ⟨fun em => ?_, fun em => ?_⟩, fun c => ?_⟩
  · have := countBelow_pos s.g "slot" x Fsc.SB j hj ej; omega
  · have := countBelow_pos s.g "fv" x Vn.FB f hf ef; omega
  · have := countBelow_pos s.g "mroot" x Vn.MB m hm em; omega
  · have := countBelow_pos s.g "mcov" x Vn.MB m hm em; omega
  · exact cpuSum_zero (h := fun c => (held (lmap.abs c)).count x) (by omega) c

/-- While a context's root or current-directory word, an open file's
word or a mount's root or covered word names a vnode, the vnode is not
released. -/
theorem named_live_lend {s : Sys n} (h : Reach progLend (init n) s) (x : Nat) (hx : 1 ≤ x)
    (hn : (∃ j, j < Fsc.SB ∧ s.g "slot" j = x) ∨ (∃ f, f < Vn.FB ∧ s.g "fv" f = x) ∨
      (∃ m, m < Vn.MB ∧ (s.g "mroot" m = x ∨ s.g "mcov" m = x))) : 1 ≤ s.g "vcnt" x := by
  refine Nat.pos_of_ne_zero (fun hz => ?_)
  obtain ⟨-, h1, h2, h3, -⟩ := freed_unnamed_lend h x hx hz
  rcases hn with ⟨j, hj, e⟩ | ⟨f, hf, e⟩ | ⟨m, hm, e | e⟩
  · exact h1 j hj e
  · exact h2 f hf e
  · exact (h3 m hm).1 e
  · exact (h3 m hm).2 e

/-- Nor while a CPU holds it: in its hand, in a walk, between a count
and a word. -/
theorem held_live_lend {s : Sys n} (h : Reach progLend (init n) s) (x : Nat) (hx : 1 ≤ x) (c : Fin n)
    (hc : x ∈ held (lmap.abs (s.cpu c))) : 1 ≤ s.g "vcnt" x := by
  refine Nat.pos_of_ne_zero (fun hz => ?_)
  have := (freed_unnamed_lend h x hx hz).2.2.2.2 c
  have := List.count_pos_iff.2 hc
  omega

/-! No `sorry` beneath the theorems. -/

/-- info: 'Files.Vc.vnode_count_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vnode_count_lend
/-- info: 'Files.Vc.freed_unnamed_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms freed_unnamed_lend
/-- info: 'Files.Vc.named_live_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms named_live_lend
/-- info: 'Files.Vc.held_live_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms held_live_lend

end Files.Vc
