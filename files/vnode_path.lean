-- Copyright 2026 Pebblebed Management Company, LLC.
import files.vnode_inv
import model.Clause
import model.Progress
import model.Sim

/-!
# files/vnode_path.lean

Three statements of files/vnode.lean's program that its invariant
does not make (PLAN.md, X17; tools/sim_mutate_report.md, gaps 7, 11
and 12): where vfs_path_of's loop stops and what it answers, that a
mount is made with a root, and that the walk up through the mounts
leaves its loop. The program is not changed and neither is its
invariant: the clauses here are a second record of a CPU's locals by
pc (`PathOK`), kept by every step beside `Inv` (`path_reach`).

* `path_stops`: at every instruction of vfs_path_of's loop body, the
  step it calls included, the vnode it stands on is not the caller's
  root: it asks for no parent of the root. `path_step_from`: the
  directory it hands the step is the vnode it stands on.
* `parent_reach`, `path_parent`: reverse lookup takes the NULL
  case of the count model's covering mount choice. It keeps the
  lookup result even when a mount covers that directory.
* `path_answer`: where vfs_path_of returns, with no context its
  answer is an error; with one, its answer is zero exactly where the
  loop ended standing on the root. `path_next`, `path_w_kept`: the
  vnode stood on after a pass is the one the step answered.
* `mount_rooted`: a mount record that is live has a root, or a CPU is
  filling it. `mount_root_stored`: the store of a mount's root word
  is of a vnode.
* `mount_up_record`, `mount_down_record`: the crossings are asked of
  a record, not of NULL.
* `up_step`, `up_ranked`, `up_bounded`: once `mount_up` or
  `mount_rooted_at` has answered NULL, the CPU is out of the walk up
  within `UP_TAIL` of its own steps, whatever the others do.

What the model has and has not. A vnode is a number and there is no
tree: `vfs_step` answers any vnode. So "not past the root" is that
no step is taken from the root, and "the answer" is which vnodes the
loop stood on, in what order, where it stopped and whether it said
zero; the bytes (`name_in`'s entry, `path_prepend`, `path_root`,
`path_out`) are vfs.c's, read. The walk up takes one more pass for
each crossing the table answers: how many it answers is the mount
table's (files/mtabd_thm.lean, `no_mount_on_root`, of a table at one
instant), no theorem of this program, which takes any answer.
-/

set_option warningAsError true

namespace Files.Vn
open Model

variable {n : Nat}

/-! ## The clauses -/

/-- More of a CPU's locals, by pc.

mount_make: its answer is not zero where the filesystem gave no root,
so the two words are stored with a root.

The crossings: `mount_up` and `mount_down` are asked of a record.

vfs_path_of: the step's directory is the vnode stood on; in the loop's
body that vnode is not the root; at the loop's test the answer is
zero, and it is not where a pass is left by a `break`; after a pass
the vnode stood on is the step's; after the loop the answer is zero
exactly where the loop ended on the root; with no context the answer
is an error. -/
structure PathOK (c : Cpu) : Prop where
  mkR : c.pc = 191 → c.l "r" ≠ 0
  mkRoot : (c.pc = 192 ∨ c.pc = 209 ∨ c.pc = 210) → c.l "root" ≠ 0
  mkAns : c.pc = 193 → c.l "r" = 0 → c.l "root" ≠ 0
  upM : (c.pc = 367 ∨ c.pc = 576) → c.l "m" ≠ 0
  downM : (c.pc = 408 ∨ c.pc = 617) → c.l "m" ≠ 0
  pDir : c.pc = 554 → c.l "dir" = c.l "cur"
  pNe : (552 ≤ c.pc ∧ c.pc ≤ 674) → c.l "cur" ≠ c.l "root"
  pRZ : (c.pc = 551 ∨ c.pc = 651 ∨ c.pc = 652 ∨ (665 ≤ c.pc ∧ c.pc ≤ 675)) → c.l "r" = 0
  pRN : (c.pc = 636 ∨ (640 ≤ c.pc ∧ c.pc ≤ 649) ∨ c.pc = 663) → c.l "r" ≠ 0
  pNext : c.pc = 675 → c.l "cur" = c.l "w"
  pAns : (676 ≤ c.pc ∧ c.pc ≤ 694) → (c.l "r" = 0 → c.l "cur" = c.l "root") ∧ (c.l "r" ≠ 0 → c.l "cur" ≠ c.l "root")
  pNoCtx : c.pc = 695 → c.l "root" = 0
  pEnd : c.pc = 696 → (c.l "root" = 0 → c.l "r" ≠ 0) ∧ (c.l "root" ≠ 0 → (c.l "r" = 0 → c.l "cur" = c.l "root") ∧ (c.l "r" ≠ 0 → c.l "cur" ≠ c.l "root"))

/-- What the CPU has left of the walk up through the mounts once a
reader has answered NULL: `mount_up` (the instruction after its
answer, `x` = 0) or `mount_rooted_at` (`m` = 0 after it, or at the
loop's test). Zero anywhere else. The walk's step and vfs_path_of's
are two copies of the text, 209 pcs apart. -/
def upRank (c : Cpu) : Nat :=
  if (c.pc = 366 ∨ c.pc = 575) ∧ c.l "m" = 0 then 1
  else if (c.pc = 386 ∨ c.pc = 595) ∧ c.l "m" = 0 then 2
  else if ((c.pc = 384 ∨ c.pc = 593) ∧ c.l "m" = 0) ∨ c.pc = 385 ∨ c.pc = 594 then 3
  else if (c.pc = 372 ∨ c.pc = 581) ∧ c.l "c" = 0 then 4
  else if (c.pc = 371 ∨ c.pc = 580) ∧ c.l "x" = 0 then 5
  else if (c.pc = 368 ∨ c.pc = 577) ∧ c.l "x" = 0 then 6
  else 0

/-- The most of its own steps a CPU takes in the walk up after a
reader's NULL. -/
def UP_TAIL : Nat := 6

/-! ## The clauses as data

The clauses again as a list of model/Clause.lean's `Cl`, so that
which of them a step cannot change is read off the instruction's
text by the kernel (`path_tab`): of 698 instructions, 25 are left to
argue. -/

/-- A clause of a CPU's locals alone. -/
def lcl (r : Nat → Prop) [d : DecidablePred r] (rd : List String) (f : (String → Nat) → Prop)
    (fr : ∀ l l' : String → Nat, (∀ y ∈ rd, l' y = l y) → f l → f l') : Cl where
  ante := .pc r d
  rd := rd
  rw := []
  fact := fun _ c => f c.l
  fr := fun _ _ c c' _ hl _ h => fr c.l c'.l hl h

theorem fr1 {rd : List String} {a : String} (ha : a ∈ rd) (P : Nat → Prop) :
    ∀ l l' : String → Nat, (∀ y ∈ rd, l' y = l y) → P (l a) → P (l' a) :=
  fun _ _ h hf => by rw [h a ha]; exact hf

theorem fr2 {rd : List String} {a b : String} (ha : a ∈ rd) (hb : b ∈ rd) (P : Nat → Nat → Prop) :
    ∀ l l' : String → Nat, (∀ y ∈ rd, l' y = l y) → P (l a) (l b) → P (l' a) (l' b) :=
  fun _ _ h hf => by rw [h a ha, h b hb]; exact hf

theorem fr3 {rd : List String} {a b d : String} (ha : a ∈ rd) (hb : b ∈ rd) (hd : d ∈ rd)
    (P : Nat → Nat → Nat → Prop) :
    ∀ l l' : String → Nat, (∀ y ∈ rd, l' y = l y) → P (l a) (l b) (l d) → P (l' a) (l' b) (l' d) :=
  fun _ _ h hf => by rw [h a ha, h b hb, h d hd]; exact hf

/-- `PathOK`'s clauses, in its order. -/
def pathCl : List Cl := [
  lcl (fun q => q = 191) ["r"] (fun l => l "r" ≠ 0) (fr1 (by simp) (fun x => x ≠ 0)),
  lcl (fun q => q = 192 ∨ q = 209 ∨ q = 210) ["root"] (fun l => l "root" ≠ 0)
    (fr1 (by simp) (fun x => x ≠ 0)),
  lcl (fun q => q = 193) ["r", "root"] (fun l => l "r" = 0 → l "root" ≠ 0)
    (fr2 (by simp) (by simp) (fun x y => x = 0 → y ≠ 0)),
  lcl (fun q => q = 367 ∨ q = 576) ["m"] (fun l => l "m" ≠ 0) (fr1 (by simp) (fun x => x ≠ 0)),
  lcl (fun q => q = 408 ∨ q = 617) ["m"] (fun l => l "m" ≠ 0) (fr1 (by simp) (fun x => x ≠ 0)),
  lcl (fun q => q = 554) ["dir", "cur"] (fun l => l "dir" = l "cur")
    (fr2 (by simp) (by simp) (fun x y => x = y)),
  lcl (fun q => 552 ≤ q ∧ q ≤ 674) ["cur", "root"] (fun l => l "cur" ≠ l "root")
    (fr2 (by simp) (by simp) (fun x y => x ≠ y)),
  lcl (fun q => q = 551 ∨ q = 651 ∨ q = 652 ∨ (665 ≤ q ∧ q ≤ 675)) ["r"] (fun l => l "r" = 0)
    (fr1 (by simp) (fun x => x = 0)),
  lcl (fun q => q = 636 ∨ (640 ≤ q ∧ q ≤ 649) ∨ q = 663) ["r"] (fun l => l "r" ≠ 0)
    (fr1 (by simp) (fun x => x ≠ 0)),
  lcl (fun q => q = 675) ["cur", "w"] (fun l => l "cur" = l "w")
    (fr2 (by simp) (by simp) (fun x y => x = y)),
  lcl (fun q => 676 ≤ q ∧ q ≤ 694) ["r", "cur", "root"]
    (fun l => (l "r" = 0 → l "cur" = l "root") ∧ (l "r" ≠ 0 → l "cur" ≠ l "root"))
    (fr3 (by simp) (by simp) (by simp) (fun x y z => (x = 0 → y = z) ∧ (x ≠ 0 → y ≠ z))),
  lcl (fun q => q = 695) ["root"] (fun l => l "root" = 0) (fr1 (by simp) (fun x => x = 0)),
  lcl (fun q => q = 696) ["root", "r", "cur"]
    (fun l => (l "root" = 0 → l "r" ≠ 0) ∧
      (l "root" ≠ 0 → (l "r" = 0 → l "cur" = l "root") ∧ (l "r" ≠ 0 → l "cur" ≠ l "root")))
    (fr3 (by simp) (by simp) (by simp)
      (fun z x y => (z = 0 → x ≠ 0) ∧ (z ≠ 0 → (x = 0 → y = z) ∧ (x ≠ 0 → y ≠ z))))]

theorem PathOK.toCl {c : Cpu} (h : PathOK c) (g : Store) : AllCl g c pathCl :=
  ⟨h.mkR, h.mkRoot, h.mkAns, h.upM, h.downM, h.pDir, h.pNe, h.pRZ, h.pRN, h.pNext, h.pAns,
    h.pNoCtx, h.pEnd, trivial⟩

theorem PathOK.ofCl {c : Cpu} {g : Store} (h : AllCl g c pathCl) : PathOK c :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-! ## A step keeps them -/

/-- The instructions argued one by one: where a clause comes into
force (a branch's answer, an assignment of what the clause reads),
and three the program never reaches (`LocOK.dead`). -/
def pathEx : List Nat :=
  [189, 190, 191, 192, 193, 208, 366, 407, 547, 550, 551, 553, 575, 616, 635, 636, 639, 649, 650,
   662, 663, 664, 674, 694, 695]

/-- The instruction at `p` changes no clause: each is out of force
where the step goes, or was in force and reads nothing assigned. -/
def pathChk (p : Nat) (ins : Instr) : Bool :=
  ins.plain && (ins.succs p).all fun q => carryOK p q ins.def? none [] 0 pathCl

set_option maxRecDepth 100000 in
theorem path_tab : allPcs progL 698 (fun p => pathEx.contains p) pathChk = true := by
  decide +kernel

set_option hygiene false in
/-- An instruction argued: the new record's clauses, each by the
old record's and the instruction's text. -/
macro "path_hand" : tactic =>
  `(tactic| (
    have a1 := h.mkR; have a2 := h.mkRoot; have a3 := h.mkAns; have a4 := h.upM
    have a5 := h.downM; have a6 := h.pDir; have a7 := h.pNe; have a8 := h.pRZ
    have a9 := h.pRN; have a10 := h.pNext; have a11 := h.pAns; have a12 := h.pNoCtx
    have a13 := h.pEnd; have b1 := hl.rootNZ; have b2 := hl.dirCur
    constructor <;>
      simp only [execInstr, Expr.eval, Cond.eval, hp, upd_apply, String.reduceEq, ite_true, ite_false] <;>
      (try split) <;> intro hh <;> (try omega) <;> simp_all))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **A step of the CPU keeps the clauses**, whatever the memory and
the environment's value: they are of its locals alone. -/
theorem PathOK.step {c : Cpu} (g : Store) (v : Nat) (hl : LocOK c) (h : PathOK c) {ins : Instr}
    (hi : progL[c.pc]? = some ins) : PathOK (execInstr g c v ins).2 := by
  by_cases hex : pathEx.contains c.pc = false
  · have hlt : c.pc < 698 := by have := hl.pcMax; omega
    obtain ⟨ins', hi', hc⟩ := allPcs_get path_tab hlt hex
    rw [hi] at hi'
    cases hi'
    simp only [pathChk, Bool.and_eq_true, List.all_eq_true] at hc
    have hq := hc.2 _ (exec_pc_succs g c v hc.1)
    exact PathOK.ofCl (AllCl.carry [] pathCl (h.toCl g) rfl rfl (fun _ _ => rfl)
      (exec_frame g c v ins) (exec_id g c v ins) hq trivial)
  replace hex : pathEx.contains c.pc = true := by simpa using hex
  simp only [pathEx, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq] at hex
  rcases hex with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp | hp | hp | hp | hp
  · obtain rfl : ins = .br (.eq (.var "root") (.lit 0)) 192 :=   -- 189
      Option.some.inj (hi.symm.trans (by rw [hp]; decide +kernel))
    path_hand
  · obtain rfl : ins = .assign "r" (.lit 1) :=   -- 190
      Option.some.inj (hi.symm.trans (by rw [hp]; decide +kernel))
    path_hand
  · obtain rfl : ins = .jmp 193 :=   -- 191
      Option.some.inj (hi.symm.trans (by rw [hp]; decide +kernel))
    path_hand
  · obtain rfl : ins = .assign "r" (.lit 0) :=   -- 192
      Option.some.inj (hi.symm.trans (by rw [hp]; decide +kernel))
    path_hand
  · obtain rfl : ins = .br (.ne (.var "r") (.lit 0)) 209 :=   -- 193
      Option.some.inj (hi.symm.trans (by rw [hp]; decide +kernel))
    path_hand
  · exact absurd hp (by have := hl.dead; omega)   -- 208
  · obtain rfl : ins = .br (.ne (.var "m") (.sym "NULL" 0)) 387 :=   -- 366
      Option.some.inj (hi.symm.trans (by rw [hp]; decide +kernel))
    path_hand
  · obtain rfl : ins = .br (.ne (.var "m") (.sym "NULL" 0)) 426 :=   -- 407
      Option.some.inj (hi.symm.trans (by rw [hp]; decide +kernel))
    path_hand
  · obtain rfl : ins = .br (.ne (.var "root") (.sym "NULL" 0)) 695 :=   -- 547
      Option.some.inj (hi.symm.trans (by rw [hp]; decide +kernel))
    path_hand
  · obtain rfl : ins = .assign "r" (.lit 0) :=   -- 550
      Option.some.inj (hi.symm.trans (by rw [hp]; decide +kernel))
    path_hand
  · obtain rfl : ins = .br (.ne (.var "cur") (.var "root")) 676 :=   -- 551
      Option.some.inj (hi.symm.trans (by rw [hp]; decide +kernel))
    path_hand
  · obtain rfl : ins = .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1) :=   -- 553
      Option.some.inj (hi.symm.trans (by rw [hp]; decide +kernel))
    path_hand
  · obtain rfl : ins = .br (.ne (.var "m") (.sym "NULL" 0)) 596 :=   -- 575
      Option.some.inj (hi.symm.trans (by rw [hp]; decide +kernel))
    path_hand
  · obtain rfl : ins = .br (.ne (.var "m") (.sym "NULL" 0)) 635 :=   -- 616
      Option.some.inj (hi.symm.trans (by rw [hp]; decide +kernel))
    path_hand
  · obtain rfl : ins = .br (.ne (.var "r") (.lit 0)) 638 :=   -- 635
      Option.some.inj (hi.symm.trans (by rw [hp]; decide +kernel))
    path_hand
  · obtain rfl : ins = .jmp 676 :=   -- 636
      Option.some.inj (hi.symm.trans (by rw [hp]; decide +kernel))
    path_hand
  · obtain rfl : ins = .br (.ne (.var "r") (.lit 0)) 651 :=   -- 639
      Option.some.inj (hi.symm.trans (by rw [hp]; decide +kernel))
    path_hand
  · obtain rfl : ins = .jmp 676 :=   -- 649
      Option.some.inj (hi.symm.trans (by rw [hp]; decide +kernel))
    path_hand
  · exact absurd hp (by have := hl.dead; omega)   -- 650
  · obtain rfl : ins = .assign "r" (.sym "ERR(ERANGE)" 1) :=   -- 662
      Option.some.inj (hi.symm.trans (by rw [hp]; decide +kernel))
    path_hand
  · obtain rfl : ins = .jmp 676 :=   -- 663
      Option.some.inj (hi.symm.trans (by rw [hp]; decide +kernel))
    path_hand
  · exact absurd hp (by have := hl.dead; omega)   -- 664
  · obtain rfl : ins = .assign "cur" (.var "w") :=   -- 674
      Option.some.inj (hi.symm.trans (by rw [hp]; decide +kernel))
    path_hand
  · obtain rfl : ins = .jmp 696 :=   -- 694
      Option.some.inj (hi.symm.trans (by rw [hp]; decide +kernel))
    path_hand
  · obtain rfl : ins = .assign "r" (.sym "ERR(EPERM)" 1) :=   -- 695
      Option.some.inj (hi.symm.trans (by rw [hp]; decide +kernel))
    path_hand

/-! ## Every reachable state -/

set_option maxRecDepth 100000 in
theorem prog_plain : allPcs progL 698 (fun _ => false) (fun _ ins => ins.plain) = true := by
  decide +kernel

/-- The stepping CPU keeps the clauses. -/
theorem path_step_cpu {s : Sys n} (k : Fin n) (v : Nat) (hi : Inv s) (h : PathOK (s.cpu k)) :
    PathOK ((step prog s k v).cpu k) := by
  rcases hins : progL[(s.cpu k).pc]? with _ | ins
  · rw [step_none (by rw [prog_eq]; exact hins)]; exact h
  · have hlt : (s.cpu k).pc < 698 := by have := (hi.loc k).pcMax; omega
    obtain ⟨ins', hi', hpl⟩ := allPcs_get prog_plain hlt rfl
    rw [hins] at hi'
    cases hi'
    rw [step_cpu (by rw [prog_eq]; exact hins) hpl]
    exact PathOK.step s.g v (hi.loc k) h hins

/-- **The clauses hold of every CPU in every state the program
reaches.** -/
theorem path_reach {s : Sys n} (h : Reach prog (init n) s) : ∀ c, PathOK (s.cpu c) := by
  induction h with
  | refl => intro c; constructor <;> simp [init]
  | @next s k v hr ih =>
    intro c
    by_cases hc : c = k
    · subst hc; exact path_step_cpu c v (inv_reach hr) (ih c)
    · rw [step_cpu_other prog s k c v hc]; exact ih c

/-! ## The parent of a child below a covering mount -/

set_option maxRecDepth 100000 in
/-- Specializing the count test to the actual `pathOf` changes just
the covering mount choice after the successful lookup. -/
theorem parent_prog : parentProg = progL.set 615 (.assign "m" NONE) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem parent_step (s : Sys n) (k : Fin n) (v : Nat) :
    step parentProg s k v = step prog s k (if (s.cpu k).pc = 615 then 0 else v) := by
  rw [parent_prog, prog_eq]
  by_cases hp : (s.cpu k).pc = 615
  · have hi : progL[615]? = some (.choose "m" (.lit 3)) := by decide +kernel
    have hl : 615 < progL.length := by decide +kernel
    simp only [step, hp, List.getElem?_set_self hl, hi, ite_true]
    rfl
  · simp only [step, List.getElem?_set_ne (Ne.symm hp), ite_eq_right hp]

/-- All count and path invariants of the general test apply to
the reverse step printed in vnode.c, on every interleaving. -/
theorem parent_reach {s : Sys n} (h : Reach parentProg (init n) s) :
    Reach prog (init n) s := by
  induction h with
  | refl => exact .refl
  | next k v _ ih => rw [parent_step]; exact .next k _ ih

set_option maxRecDepth 100000 in
/-- From a successful lookup the covering test goes straight to
the return, preserving the filesystem's reference in `w`. -/
theorem path_parent (s : Sys n) (k : Fin n) (v v' : Nat) (hp : (s.cpu k).pc = 615) :
    let t := step parentProg (step parentProg s k v) k v'
    (t.cpu k).pc = 635 ∧ (t.cpu k).l "w" = (s.cpu k).l "w" := by
  have h1 : progL[615]? = some (.choose "m" (.lit 3)) := by decide +kernel
  have h2 : progL[616]? = some (.br (.ne (.var "m") (.sym "NULL" 0)) 635) := by decide +kernel
  simp only [parent_step]
  simp [prog_eq, step, hp, h1, h2, execInstr, Expr.eval, Cond.eval]

/-! ## A mount is made with a root -/

/-- A live record has a root, or a CPU is filling it. -/
def Rooted (s : Sys n) : Prop :=
  ∀ M, s.g "mlive" M ≠ 0 →
    s.g "mroot" M ≠ 0 ∨ ∃ k, mfill (s.cpu k) ∧ (s.cpu k).l "nm" = M

theorem mlive_tab : ∀ p, p < 698 → p = 171 ∨ p = 205 ∨ wr "mlive" p = false := by decide +kernel

theorem mlive_kept {s : Sys n} {k : Fin n} (v : Nat) (h171 : (s.cpu k).pc ≠ 171)
    (h205 : (s.cpu k).pc ≠ 205) (i : Nat) : (step prog s k v).g "mlive" i = s.g "mlive" i := by
  by_cases hlt : (s.cpu k).pc < 698
  · exact wr_frame (by have := mlive_tab _ hlt; simp_all) i
  · exact wr_frame (wr_off (by omega)) i

theorem mroot_kept {s : Sys n} {k : Fin n} (v : Nat) (h210 : (s.cpu k).pc ≠ 210) (i : Nat) :
    (step prog s k v).g "mroot" i = s.g "mroot" i := by
  by_cases hlt : (s.cpu k).pc < 698
  · exact wr_frame (by have := mroot_tab _ hlt; simp_all) i
  · exact wr_frame (wr_off (by omega)) i

/-- `mfill`'s pcs past the allocator's test. -/
def inFill (p : Nat) : Bool :=
  p == 175 || p == 176 || (decide (179 ≤ p) && decide (p ≤ 205)) || p == 209 || p == 210

/-- The instruction keeps a CPU filling its record: it assigns no
`nm` and goes to a pc of `mfill`. -/
def fillChk (p : Nat) (ins : Instr) : Bool :=
  ins.plain && (ins.def? != some "nm") && (ins.succs p).all inFill

set_option maxRecDepth 100000 in
theorem fill_tab :
    allPcs progL 698 (fun p => !(inFill p) || p == 176 || p == 205 || p == 210) fillChk = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- A CPU filling a record goes on filling it, the same record, until
it frees it (205) or stores its root (210). -/
theorem mfill_kept {s : Sys n} {k : Fin n} (v : Nat) (hi : Inv s) (hm : mfill (s.cpu k))
    (h205 : (s.cpu k).pc ≠ 205) (h210 : (s.cpu k).pc ≠ 210) :
    mfill ((step prog s k v).cpu k) ∧ ((step prog s k v).cpu k).l "nm" = (s.cpu k).l "nm" := by
  have hnm := (hi.loc k).nmNZ
  rcases hm with ⟨hp, hok⟩ | ⟨hp, hn⟩
  · have := hnm (by omega)
    step_simp hp prog_eq with [progL]
    simp [mfill, hok, this]
  · by_cases h176 : (s.cpu k).pc = 176
    · step_simp h176 prog_eq with [progL]
      simp [mfill, hn]
    · have hlt : (s.cpu k).pc < 698 := by omega
      have hex : (fun p => !(inFill p) || p == 176 || p == 205 || p == 210) (s.cpu k).pc = false := by
        simp [inFill]; omega
      obtain ⟨ins, hins, hc⟩ := allPcs_get fill_tab hlt hex
      simp only [fillChk, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hc
      obtain ⟨⟨hpl, hdef⟩, hsucc⟩ := hc
      rw [step_cpu (by rw [prog_eq]; exact hins) hpl]
      have hq := hsucc _ (exec_pc_succs s.g (s.cpu k) v hpl)
      have hkeep := Wait.exec_keeps s.g (s.cpu k) v hdef
      refine ⟨Or.inr ⟨?_, by rw [hkeep]; exact hn⟩, hkeep⟩
      simp [inFill] at hq
      omega

set_option maxRecDepth 100000 in
/-- A step keeps `Rooted`: the record claimed at 171 is its
claimer's to fill, the one freed at 205 is live no more, and the root
stored at 210 is a vnode (`PathOK.mkRoot`). -/
theorem rooted_step {s : Sys n} (k : Fin n) (v : Nat) (hi : Inv s) (hp : PathOK (s.cpu k))
    (h : Rooted s) : Rooted (step prog s k v) := by
  intro M hl'
  have other : ∀ j, j ≠ k → mfill (s.cpu j) → (s.cpu j).l "nm" = M →
      ∃ j', mfill ((step prog s k v).cpu j') ∧ ((step prog s k v).cpu j').l "nm" = M :=
    fun j hj hm hn => ⟨j, by rw [step_cpu_other prog s k j v hj]; exact hm,
      by rw [step_cpu_other prog s k j v hj]; exact hn⟩
  by_cases h171 : (s.cpu k).pc = 171
  · rw [mroot_kept v (by omega)]
    have hnf : ¬ mfill (s.cpu k) := by simp [mfill, h171]
    by_cases hM : (s.cpu k).l "nm" = M
    · by_cases h0 : s.g "mlive" M = 0
      · refine Or.inr ⟨k, ?_⟩
        step_simp h171 prog_eq with [progL]
        simp [mfill, hM, h0]
      · have e : (step prog s k v).g "mlive" M = s.g "mlive" M := by
          step_simp h171 prog_eq with [progL]
          simp [hM, h0]
        rw [e] at hl'
        rcases h M hl' with hr | ⟨j, hj, hjn⟩
        · exact Or.inl hr
        · exact Or.inr (other j (fun e => hnf (e ▸ hj)) hj hjn)
    · have e : (step prog s k v).g "mlive" M = s.g "mlive" M := by
        step_simp h171 prog_eq with [progL]
        have hne : M ≠ (s.cpu k).l "nm" := fun e => hM e.symm
        by_cases h0 : s.g "mlive" ((s.cpu k).l "nm") = 0 <;> simp [h0, Store.set_def, hne]
      rw [e] at hl'
      rcases h M hl' with hr | ⟨j, hj, hjn⟩
      · exact Or.inl hr
      · exact Or.inr (other j (fun e => hnf (e ▸ hj)) hj hjn)
  by_cases h205 : (s.cpu k).pc = 205
  · rw [mroot_kept v (by omega)]
    by_cases hM : (s.cpu k).l "nm" = M
    · exfalso
      apply hl'
      step_simp h205 prog_eq with [progL]
      simp [Store.set_def, hM]
    · have e : (step prog s k v).g "mlive" M = s.g "mlive" M := by
        step_simp h205 prog_eq with [progL]
        have hne : M ≠ (s.cpu k).l "nm" := fun e => hM e.symm
        simp [Store.set_def, hne]
      rw [e] at hl'
      rcases h M hl' with hr | ⟨j, hj, hjn⟩
      · exact Or.inl hr
      · exact Or.inr (other j (fun e => hM (e ▸ hjn)) hj hjn)
  rw [mlive_kept v h171 h205] at hl'
  by_cases h210 : (s.cpu k).pc = 210
  · by_cases hM : (s.cpu k).l "nm" = M
    · refine Or.inl ?_
      have hroot := hp.mkRoot (Or.inr (Or.inr h210))
      step_simp h210 prog_eq with [progL]
      simp [Store.set_def, hM, hroot]
    · have e : (step prog s k v).g "mroot" M = s.g "mroot" M := by
        step_simp h210 prog_eq with [progL]
        have hne : M ≠ (s.cpu k).l "nm" := fun e => hM e.symm
        simp [Store.set_def, hne]
      rw [e]
      rcases h M hl' with hr | ⟨j, hj, hjn⟩
      · exact Or.inl hr
      · exact Or.inr (other j (fun e => hM (e ▸ hjn)) hj hjn)
  rw [mroot_kept v h210]
  rcases h M hl' with hr | ⟨j, hj, hjn⟩
  · exact Or.inl hr
  · by_cases hjk : j = k
    · subst hjk
      obtain ⟨hm', hn'⟩ := mfill_kept v hi hj h205 h210
      exact Or.inr ⟨j, hm', hn'.trans hjn⟩
    · exact Or.inr (other j hjk hj hjn)

theorem rooted_reach {s : Sys n} (h : Reach prog (init n) s) : Rooted s := by
  induction h with
  | refl => intro M hl; exact absurd rfl hl
  | @next s k v hr ih => exact rooted_step k v (inv_reach hr) (path_reach hr k) ih

/-! ## The theorems -/

/-- **A mount is never made with no root.** A record that is live has
a root, or is some CPU's to fill: between `mount_alloc`'s claim and
the store of its root, or its free where the filesystem refused. -/
theorem mount_rooted {s : Sys n} (h : Reach prog (init n) s) (M : Nat)
    (hl : s.g "mlive" M ≠ 0) :
    s.g "mroot" M ≠ 0 ∨ ∃ k, mfill (s.cpu k) ∧ (s.cpu k).l "nm" = M :=
  rooted_reach h M hl

/-- The store of a mount's root word (`mroot_tab`: the one
instruction that writes it) is of a vnode, into a record. -/
theorem mount_root_stored {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = 210) : (s.cpu c).l "root" ≠ 0 ∧ (s.cpu c).l "nm" ≠ 0 :=
  ⟨(path_reach h c).mkRoot (Or.inr (Or.inr hp)), ((inv_reach h).loc c).nmNZ (by omega)⟩

/-- `mount_up` is asked of a record, in the walk's step and in
vfs_path_of's. -/
theorem mount_up_record {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = 367 ∨ (s.cpu c).pc = 576) : (s.cpu c).l "m" ≠ 0 :=
  (path_reach h c).upM hp

/-- And so is `mount_down`. -/
theorem mount_down_record {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = 408 ∨ (s.cpu c).pc = 617) : (s.cpu c).l "m" ≠ 0 :=
  (path_reach h c).downM hp

/-- vfs_path_of begins standing on the vnode it was asked about, the
hand's. -/
theorem path_starts {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = 549) :
    (s.cpu c).l "cur" = (s.cpu c).l "v" ∧ (s.cpu c).l "v" = (s.cpu c).l "hv" :=
  ⟨((inv_reach h).loc c).curV hp, ((inv_reach h).loc c).vHv (by omega)⟩

/-- **vfs_path_of does not step past the caller's root.** At every
instruction of its loop's body, from the test that let it in to the
store of the parent, the step it calls among them (554 to 634), the
vnode it stands on is not the root: no parent of the root is asked
for. -/
theorem path_stops {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : 552 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 674) : (s.cpu c).l "cur" ≠ (s.cpu c).l "root" :=
  (path_reach h c).pNe hp

/-- The directory handed to the step is the vnode stood on, so not
the root. -/
theorem path_step_from {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = 554) :
    (s.cpu c).l "dir" = (s.cpu c).l "cur" ∧ (s.cpu c).l "dir" ≠ (s.cpu c).l "root" := by
  have e := (path_reach h c).pDir hp
  exact ⟨e, e ▸ (path_reach h c).pNe (by omega)⟩

/-- After a pass the vnode stood on is the one in `w`. -/
theorem path_next {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = 675) : (s.cpu c).l "cur" = (s.cpu c).l "w" :=
  (path_reach h c).pNext hp

/-- No instruction from the step's return to there assigns `w`. -/
def wChk (_ : Nat) (ins : Instr) : Bool := ins.plain && (ins.def? != some "w")

set_option maxRecDepth 100000 in
theorem w_tab :
    allPcs progL 698 (fun p => !(decide (635 ≤ p) && decide (p ≤ 673))) wChk = true := by
  decide +kernel

/-- And `w` is the step's answer: from the step's return (635) to the
store that stands on it (674) no step of the CPU changes it. -/
theorem path_w_kept (s : Sys n) (k : Fin n) (v : Nat)
    (hp : 635 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 673) :
    ((step prog s k v).cpu k).l "w" = (s.cpu k).l "w" := by
  have hex : (fun p => !(decide (635 ≤ p) && decide (p ≤ 673))) (s.cpu k).pc = false := by
    simp; omega
  obtain ⟨ins, hins, hc⟩ := allPcs_get w_tab (by omega) hex
  simp only [wChk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
  rw [step_cpu (by rw [prog_eq]; exact hins) hc.1]
  exact Wait.exec_keeps s.g (s.cpu k) v hc.2

/-- At the loop's test the answer so far is zero. -/
theorem path_loop_zero {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = 551) : (s.cpu c).l "r" = 0 :=
  (path_reach h c).pRZ (Or.inl hp)

/-- **vfs_path_of's answer.** Where it returns: with no context
(`root` NULL) the answer is an error; with one, the answer is zero
exactly where the loop ended standing on the root, by its test, and
an error exactly where a pass was left (the step's, the name's or
the buffer's) standing below it. -/
theorem path_answer {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = 696) :
    ((s.cpu c).l "root" = 0 → (s.cpu c).l "r" ≠ 0) ∧
    ((s.cpu c).l "root" ≠ 0 →
      ((s.cpu c).l "r" = 0 ↔ (s.cpu c).l "cur" = (s.cpu c).l "root")) := by
  have := (path_reach h c).pEnd hp
  refine ⟨this.1, fun hr => ⟨(this.2 hr).1, fun e => ?_⟩⟩
  exact Classical.byContradiction fun hne => (this.2 hr).2 hne e

/-! ## The walk up through the mounts leaves its loop

The loop goes round once more for each crossing `mount_up` answers
(a vnode with a reference: `x` not NULL), and each pass has a put,
whose compare-and-swap is tried again when another CPU moved the
count. Neither is bounded by this program, which takes any answer.
What is: the pass in which a reader answers NULL is the last, and
short. -/

theorem upRank_le (c : Cpu) : upRank c ≤ UP_TAIL := by
  unfold upRank UP_TAIL
  repeat' split
  all_goals omega

/-- Another CPU's step leaves it. -/
theorem up_other (s : Sys n) {j k : Fin n} (v : Nat) (hj : k ≠ j) :
    upRank ((step prog s j v).cpu k) = upRank (s.cpu k) := by
  rw [step_cpu_other prog s j k v hj]

set_option maxRecDepth 100000 in
/-- **A step of the CPU lowers `upRank` by one, and from one it is
out of the loop**, at the instruction after it (387 in the walk's
step, 596 in vfs_path_of's). Of every state, reachable or not, and
whatever the other CPUs do: the tail reads no shared word. -/
theorem up_step (s : Sys n) (k : Fin n) (v : Nat) {r : Nat} (hr : upRank (s.cpu k) = r + 1) :
    upRank ((step prog s k v).cpu k) = r ∧
      (r = 0 → ((step prog s k v).cpu k).pc = 387 ∨ ((step prog s k v).cpu k).pc = 596) := by
  have hf : ((s.cpu k).pc = 366 ∨ (s.cpu k).pc = 575 → (s.cpu k).l "m" = 0 ∧ r = 0) ∧
      ((s.cpu k).pc = 386 ∨ (s.cpu k).pc = 595 → (s.cpu k).l "m" = 0 ∧ r = 1) ∧
      ((s.cpu k).pc = 384 ∨ (s.cpu k).pc = 593 → (s.cpu k).l "m" = 0 ∧ r = 2) ∧
      ((s.cpu k).pc = 385 ∨ (s.cpu k).pc = 594 → r = 2) ∧
      ((s.cpu k).pc = 372 ∨ (s.cpu k).pc = 581 → (s.cpu k).l "c" = 0 ∧ r = 3) ∧
      ((s.cpu k).pc = 371 ∨ (s.cpu k).pc = 580 → (s.cpu k).l "x" = 0 ∧ r = 4) ∧
      ((s.cpu k).pc = 368 ∨ (s.cpu k).pc = 577 → (s.cpu k).l "x" = 0 ∧ r = 5) ∧
      ((s.cpu k).pc = 366 ∨ (s.cpu k).pc = 575 ∨ (s.cpu k).pc = 386 ∨ (s.cpu k).pc = 595 ∨
        (s.cpu k).pc = 384 ∨ (s.cpu k).pc = 593 ∨ (s.cpu k).pc = 385 ∨ (s.cpu k).pc = 594 ∨
        (s.cpu k).pc = 372 ∨ (s.cpu k).pc = 581 ∨ (s.cpu k).pc = 371 ∨ (s.cpu k).pc = 580 ∨
        (s.cpu k).pc = 368 ∨ (s.cpu k).pc = 577) := by
    unfold upRank at hr
    repeat' split at hr
    all_goals omega
  clear hr
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, hpc⟩ := hf
  rcases hpc with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  all_goals
    simp only [hp] at f1 f2 f3 f4 f5 f6 f7
    step_simp hp prog_eq with [progL]
    simp_all [upRank]

/-- The ranking of model/Progress.lean: pending while `upRank` is not
zero, the CPU itself awaited. -/
theorem up_ranked (s0 : Sys n) (k : Fin n) :
    Ranked prog s0 (fun s => 0 < upRank (s.cpu k)) (fun _ j => j = k)
      (fun s r => r = upRank (s.cpu k)) where
  pos := by
    intro s m _ hP hm
    subst hm
    exact hP
  step := by
    intro s m j v _ hP hm _
    subst hm
    refine ⟨_, rfl, ?_⟩
    by_cases hj : j = k
    · subst hj
      obtain ⟨r, hr⟩ : ∃ r, upRank (s.cpu j) = r + 1 := ⟨upRank (s.cpu j) - 1, by omega⟩
      have := (up_step s j v hr).1
      exact ⟨by omega, fun _ => by omega⟩
    · rw [up_other s v (Ne.symm hj)]
      exact ⟨Nat.le_refl _, fun e => absurd e hj⟩

/-- **After a reader's NULL the CPU is out of the walk up within
`UP_TAIL` of its own steps**, on every schedule. -/
theorem up_bounded {s0 s : Sys n} (k : Fin n) (hr : Reach prog s0 s) {σ : Trace n} {c : Nat}
    (ha : Awaited prog (fun s => 0 < upRank (s.cpu k)) (fun _ j => j = k) s σ c) :
    c ≤ UP_TAIL :=
  Nat.le_trans ((up_ranked s0 k).bound hr rfl ha) (upRank_le _)

/-! ## Under x86-TSO

The program has no plain store (`prog_storeFree`), so a state it
reaches under x86-TSO is one it reaches under SC (`vnode_tso`). -/

theorem path_reach_tso {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n) : PathOK (T.cpu c) :=
  path_reach (vnode_tso h).1 c

theorem mount_rooted_tso {T : SysT n} (h : ReachT prog (initT n) T) (M : Nat)
    (hl : T.g "mlive" M ≠ 0) :
    T.g "mroot" M ≠ 0 ∨ ∃ k, mfill (T.cpu k) ∧ (T.cpu k).l "nm" = M :=
  mount_rooted (vnode_tso h).1 M hl

theorem path_stops_tso {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n)
    (hp : 552 ≤ (T.cpu c).pc ∧ (T.cpu c).pc ≤ 674) : (T.cpu c).l "cur" ≠ (T.cpu c).l "root" :=
  path_stops (vnode_tso h).1 c hp

theorem path_answer_tso {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n)
    (hp : (T.cpu c).pc = 696) :
    ((T.cpu c).l "root" = 0 → (T.cpu c).l "r" ≠ 0) ∧
    ((T.cpu c).l "root" ≠ 0 →
      ((T.cpu c).l "r" = 0 ↔ (T.cpu c).l "cur" = (T.cpu c).l "root")) :=
  path_answer (vnode_tso h).1 c hp

end Files.Vn
