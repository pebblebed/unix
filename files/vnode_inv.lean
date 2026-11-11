-- Copyright 2026 Pebblebed Management Company, LLC.
import files.vnode_w1
import files.vnode_w2
import files.vnode_w3
import model.TSO

/-!
# files/vnode_inv.lean

The theorems of files/vnode.lean's program, from its invariant
(`inv_step`, the windows of vnode_w1..3.lean put together, and
`inv_reach`), for any number of CPUs, and their x86-TSO forms: the
program has no plain store (`prog_storeFree`), so every state it
reaches under TSO is one it reaches under SC with the store buffers
empty (`Model.ReachT_storeFree`).

* `vnode_count`: a vnode's count is the references the rest of the
  kernel keeps (the contexts' words, a filesystem's own), the open
  files whose word names it, the mounts naming it as root or covered,
  and the references the CPUs hold.
* `freed_unnamed`: at count zero none of those is left, so the
  release runs exactly when the last reference goes; `named_live`
  and `mount_live`: a vnode a file's or a mount's word names is not
  released.
* `get_live`: every vnode_get in the program (`gets_listed`) is of a
  vnode whose count is not zero: one in the caller's hand, or one a
  file the caller holds or a mount names. `put_live`: no count is
  decremented from zero.
* `file_count`, `teardown_alone`: a file's count is the references
  the descriptors keep and the CPUs hold; a file being made or closed
  is its maker's or closer's alone.
* `fv_by_stake`: a step that changes a file's vnode word is by the
  file's opener, before anyone else can hold the file, or by its
  closer, after the last reference went: the hold lasts from the open
  to the last put. `mroot_for_good`, `mcov_for_good`: a mount's word,
  once set, never changes: the hold is for the kernel's life.
-/

set_option warningAsError true

namespace Files.Vn
open Model

variable {n : Nat}

/-- Every step of every CPU keeps the invariant. -/
theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  by_cases h0 : (s.cpu k).pc < 30
  · exact inv_step_w0 s k v h h0
  by_cases h1 : (s.cpu k).pc < 60
  · exact inv_step_w1 s k v h (by omega) h1
  by_cases h2 : (s.cpu k).pc < 90
  · exact inv_step_w2 s k v h (by omega) h2
  by_cases h3 : (s.cpu k).pc < 120
  · exact inv_step_w3 s k v h (by omega) h3
  by_cases h4 : (s.cpu k).pc < 150
  · exact inv_step_w4 s k v h (by omega) h4
  by_cases h5 : (s.cpu k).pc < 180
  · exact inv_step_w5 s k v h (by omega) h5
  by_cases h6 : (s.cpu k).pc < 210
  · exact inv_step_w6 s k v h (by omega) h6
  exact inv_step_w7 s k v h (by omega)

theorem inv_reach {s : Sys n} (h : Reach prog (init n) s) : Inv s :=
  Reach.inv inv_init inv_step h

/-! ## The vnode count -/

/-- The vnode count: a vnode's count is the references kept elsewhere
in the kernel, the files' words and the mounts' words naming it, and
the references the CPUs hold. -/
theorem vnode_count {s : Sys n} (h : Reach prog (init n) s) (x : Nat) (hx : 1 ≤ x) :
    s.g "vcnt" x =
      s.g "ext" x + countBelow s.g "fv" x FB + countBelow s.g "mroot" x MB + countBelow s.g "mcov" x MB +
      cpuSum s.cpu (fun c => (heldV c).count x) :=
  (inv_reach h).vcount x hx

/-- A vnode is released exactly when the last reference goes: with its
count zero nothing else keeps one, no file's word and no mount's names
it, and no CPU holds it. -/
theorem freed_unnamed {s : Sys n} (h : Reach prog (init n) s) (x : Nat) (hx : 1 ≤ x)
    (hz : s.g "vcnt" x = 0) :
    s.g "ext" x = 0 ∧ (∀ f, f < FB → s.g "fv" f ≠ x) ∧
    (∀ m, m < MB → s.g "mroot" m ≠ x ∧ s.g "mcov" m ≠ x) ∧ ∀ c, (heldV (s.cpu c)).count x = 0 := by
  have e := vnode_count h x hx
  refine ⟨by omega, fun f hf ef => ?_, fun m hm => ⟨fun em => ?_, fun em => ?_⟩, fun c => ?_⟩
  · have := countBelow_pos s.g "fv" x FB f hf ef; omega
  · have := countBelow_pos s.g "mroot" x MB m hm em; omega
  · have := countBelow_pos s.g "mcov" x MB m hm em; omega
  · exact cpuSum_zero (h := fun c => (heldV c).count x) (by omega) c

/-- While an open file's word names a vnode, the vnode is not
released. -/
theorem named_live {s : Sys n} (h : Reach prog (init n) s) (x : Nat) (hx : 1 ≤ x) (f : Nat) (hf : f < FB)
    (ef : s.g "fv" f = x) : 1 ≤ s.g "vcnt" x := by
  have e := vnode_count h x hx
  have := countBelow_pos s.g "fv" x FB f hf ef; omega

/-- Nor while a mount names it, as its root or as the vnode it
covers. -/
theorem mount_live {s : Sys n} (h : Reach prog (init n) s) (x : Nat) (hx : 1 ≤ x) (m : Nat) (hm : m < MB)
    (em : s.g "mroot" m = x ∨ s.g "mcov" m = x) : 1 ≤ s.g "vcnt" x := by
  have e := vnode_count h x hx
  rcases em with em | em
  · have := countBelow_pos s.g "mroot" x MB m hm em; omega
  · have := countBelow_pos s.g "mcov" x MB m hm em; omega

/-- A CPU holds the vnode in its hand. -/
theorem count_hv (c : Cpu) : 1 ≤ (heldV c).count (c.l "hv") :=
  count_pos_of_mem (by simp [heldV])

/-- An instruction that is an atomic increment of a word of `w`. -/
def incrOf (w : String) : Instr → Bool
  | .fetchAdd _ r _ => r.name == w
  | _ => false

/-- The program's vnode_gets, by pc: the test's own of its hand, the
open's, file_vnode_get's, the mount's of the vnode it covers,
mount_root_get's, mount_covered_get's. -/
theorem gets_listed :
    (List.range prog.length).filter (fun p => ((prog[p]?).map (incrOf "vcnt")).getD false) =
      [15, 61, 162, 180, 217, 226] := by
  rw [prog_eq]; decide +kernel

/-- Every vnode_get is of a vnode not released: the caller's own (the
hand: the test's, the open's, the mount's), or the one a file the
caller holds names (file_vnode_get), or the one a mount names
(mount_root_get, mount_covered_get). -/
theorem get_live {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    (((s.cpu c).pc = 15 ∨ (s.cpu c).pc = 61) → 1 ≤ s.g "vcnt" ((s.cpu c).l "v")) ∧
    ((s.cpu c).pc = 180 → 1 ≤ s.g "vcnt" ((s.cpu c).l "at")) ∧
    (((s.cpu c).pc = 162 ∨ (s.cpu c).pc = 217 ∨ (s.cpu c).pc = 226) →
      (s.cpu c).l "x" ≠ 0 ∧ 1 ≤ s.g "vcnt" ((s.cpu c).l "x")) := by
  have hi := inv_reach h
  have hl := hi.loc c
  have hg := hi.glob c
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
  · rw [hl.vHv (by omega)]
    have hnz := hl.hvNZ (by omega)
    have := hi.vnodes_ge (x := (s.cpu c).l "hv") (by omega) c
    have := count_hv (s.cpu c); omega
  · rw [hl.atHv (by omega)]
    have hnz := hl.atNZ (by omega)
    rw [hl.atHv (by omega)] at hnz
    have := hi.vnodes_ge (x := (s.cpu c).l "hv") (by omega) c
    have := count_hv (s.cpu c); omega
  · have hx := hl.xNZ (by omega)
    refine ⟨hx, ?_⟩
    have e := hi.vcount ((s.cpu c).l "x") (by omega)
    rcases hp with hp | hp | hp
    · have := countBelow_pos s.g "fv" _ FB ((s.cpu c).l "f") (by have := hl.bF; unfold FB; omega)
        (hg.rdF (by omega))
      omega
    · have := countBelow_pos s.g "mroot" _ MB ((s.cpu c).l "m") (by have := hl.bM; unfold MB; omega)
        (hg.rdR (by omega) hx)
      omega
    · have := countBelow_pos s.g "mcov" _ MB ((s.cpu c).l "m") (by have := hl.bM; unfold MB; omega)
        (hg.rdC (by omega) hx)
      omega

/-- No vnode's count is decremented from zero: at every pc of a
vnode_put's loop before its exchange succeeds, the vnode is one the CPU
holds, so its count is not zero. -/
theorem put_live {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    (putHeld (s.cpu c) 36 → 1 ≤ s.g "vcnt" ((s.cpu c).l "v")) ∧
    ((putHeld (s.cpu c) 77 ∨ putHeld (s.cpu c) 144) → 1 ≤ s.g "vcnt" ((s.cpu c).l "x")) ∧
    (putHeld (s.cpu c) 195 → 1 ≤ s.g "vcnt" ((s.cpu c).l "at")) := by
  have hi := inv_reach h
  have hl := hi.loc c
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
  · have hnz := hl.vNZ (by unfold putHeld at hp; omega)
    have hm : 1 ≤ (heldV (s.cpu c)).count ((s.cpu c).l "v") := count_pos_of_mem (by simp [heldV, hp])
    have := hi.vnodes_ge (x := (s.cpu c).l "v") (by omega) c; omega
  · have hnz := hl.xNZ (by unfold putHeld at hp; omega)
    have hm : 1 ≤ (heldV (s.cpu c)).count ((s.cpu c).l "x") := by
      apply count_pos_of_mem
      rcases hp with hp | hp <;> simp [heldV, hp]
    have := hi.vnodes_ge (x := (s.cpu c).l "x") (by omega) c; omega
  · have hnz := hl.atNZ (by unfold putHeld at hp; omega)
    have hm : 1 ≤ (heldV (s.cpu c)).count ((s.cpu c).l "at") := count_pos_of_mem (by simp [heldV, hp])
    have := hi.vnodes_ge (x := (s.cpu c).l "at") (by omega) c; omega

/-! ## Files -/

/-- A file's count is the references the descriptors keep and the CPUs
hold. -/
theorem file_count {s : Sys n} (h : Reach prog (init n) s) (t : Nat) (ht : 1 ≤ t) :
    s.g "frefs" t = s.g "fext" t + cpuSum s.cpu (fun c => (heldF c).count t) :=
  (inv_reach h).fcount t ht

/-- A file being made, filled or closed is its maker's or closer's
alone: no descriptor names it, no other CPU holds a reference to it,
and no other CPU has a stake in it. So the open's store of the vnode
word and the last put's exchange of it race with nothing. -/
theorem teardown_alone {s : Sys n} (h : Reach prog (init n) s) (k : Fin n) (t : Nat)
    (hs : fstake (s.cpu k) t) :
    s.g "fext" t = 0 ∧ ∀ c, c ≠ k → (heldF (s.cpu c)).count t = 0 ∧ ¬ fstake (s.cpu c) t := by
  have hi := inv_reach h
  have ht := stake_pos (hi.loc k) hs
  refine ⟨?_, fun c hck => ⟨hi.stake_alone hck hs, fun hs' => hi.fexcl k c t (Ne.symm hck) hs hs'⟩⟩
  have e := hi.fcount t ht
  have hge := cpuSum_ge s.cpu (fun c => (heldF c).count t) k
  have key : s.g "frefs" t ≤ (heldF (s.cpu k)).count t := by
    rcases hs with ⟨ha, e1⟩ | ⟨hc, e1⟩ | ⟨ht', e1⟩ | ⟨ht', e1⟩
    · have r0 := ((hi.glob k).alT ha).2.1; rw [e1] at r0; omega
    · have r1 := (hi.glob k).flRefs hc; rw [e1] at r1
      have r2 := count_fill hc; rw [e1] at r2; omega
    · have r0 := ((hi.glob k).tdTopA ht').1; rw [e1] at r0; omega
    · have r0 := ((hi.glob k).tdTopB ht').1; rw [e1] at r0; omega
  omega

/-- No file's count is decremented from zero. -/
theorem file_put_live {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    (putHeld (s.cpu c) 65 → 1 ≤ s.g "frefs" ((s.cpu c).l "nf")) ∧
    (putHeld (s.cpu c) 132 → 1 ≤ s.g "frefs" ((s.cpu c).l "f")) := by
  have hi := inv_reach h
  have hl := hi.loc c
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · have hnz := hl.ntNZ (by unfold putHeld at hp; omega)
    have hm : 1 ≤ (heldF (s.cpu c)).count ((s.cpu c).l "nf") := count_pos_of_mem (by simp [heldF, hp])
    have := hi.refs_ge (t := (s.cpu c).l "nf") (by omega) c; omega
  · have hnz := hl.fNZ (by unfold putHeld at hp; omega)
    have hm : 1 ≤ (heldF (s.cpu c)).count ((s.cpu c).l "f") := count_pos_of_mem (by simp [heldF, hp])
    have := hi.refs_ge (t := (s.cpu c).l "f") (by omega) c; omega

/-! ## Who writes a word -/

/-- An instruction that writes a word of `w`. -/
def writesW (w : String) : Instr → Bool
  | .store r _ | .fetchAdd _ r _ | .cas _ r _ _ | .xchg _ r _ => r.name == w
  | _ => false

/-- A step whose instruction does not write `w` leaves `w`'s words. -/
theorem step_frame {p : List Instr} {s : Sys n} {k : Fin n} {v : Nat} {w : String}
    (hw : ∀ ins, p[(s.cpu k).pc]? = some ins → writesW w ins = false) (i : Nat) :
    (step p s k v).g w i = s.g w i := by
  cases hi : p[(s.cpu k).pc]? with
  | none => simp only [step, hi]
  | some ins =>
    have hf := hw ins hi
    cases ins with
    | store r e =>
      have hne : ¬ (w = r.name) := fun e => by simp [writesW, e] at hf
      simp [step, hi, execInstr, Store.set_def, hne]
    | fetchAdd x r e =>
      have hne : ¬ (w = r.name) := fun e => by simp [writesW, e] at hf
      simp [step, hi, execInstr, Store.set_def, hne]
    | xchg x r e =>
      have hne : ¬ (w = r.name) := fun e => by simp [writesW, e] at hf
      simp [step, hi, execInstr, Store.set_def, hne]
    | cas x r a b =>
      have hne : ¬ (w = r.name) := fun e => by simp [writesW, e] at hf
      simp only [step, hi, execInstr]
      split <;> simp [Store.set_def, hne]
    | _ => simp [step, hi, execInstr]

/-- Whether the instruction at `p` writes a word of `w`. -/
def wr (w : String) (p : Nat) : Bool := ((progL[p]?).map (writesW w)).getD false

theorem fv_tab : ∀ p, p < 231 → p = 62 ∨ p = 75 ∨ p = 142 ∨ wr "fv" p = false := by decide +kernel
theorem mroot_tab : ∀ p, p < 231 → p = 210 ∨ wr "mroot" p = false := by decide +kernel
theorem mcov_tab : ∀ p, p < 231 → p = 209 ∨ wr "mcov" p = false := by decide +kernel

theorem wr_frame {s : Sys n} {k : Fin n} {v : Nat} {w : String} (h : wr w (s.cpu k).pc = false) (i : Nat) :
    (step prog s k v).g w i = s.g w i := by
  refine step_frame (fun ins hins => ?_) i
  rw [prog_eq] at hins
  simpa [wr, hins] using h

theorem progL_length : (progL).length = 231 := by decide +kernel

theorem wr_off {w : String} {p : Nat} (hp : 231 ≤ p) : wr w p = false := by
  have : progL[p]? = none := List.getElem?_eq_none (by rw [progL_length]; exact hp)
  simp [wr, this]

set_option maxRecDepth 100000 in
/-- An open file's hold on its vnode lasts from the open to the last
put: a step that changes a file's vnode word is by a CPU with a stake
in the file, which is its opener, with the file's one reference and
before any descriptor names it, or its closer, after the count
reached zero (`teardown_alone` has that no one else holds the file
then). -/
theorem fv_by_stake {s : Sys n} (h : Reach prog (init n) s) (k : Fin n) (v f : Nat)
    (hne : (step prog s k v).g "fv" f ≠ s.g "fv" f) : fstake (s.cpu k) f := by
  have hi := inv_reach h
  have hl := hi.loc k
  by_cases h62 : (s.cpu k).pc = 62
  · have ef : f = (s.cpu k).l "nf" := Classical.byContradiction fun hf => hne (by
      step_simp h62 prog_eq with [progL]
      simp [Store.set_def, hf])
    rw [ef]; exact stake_fill ⟨by omega, hl.ntNZ (by omega)⟩
  by_cases h75 : (s.cpu k).pc = 75
  · have ef : f = (s.cpu k).l "nf" := Classical.byContradiction fun hf => hne (by
      step_simp h75 prog_eq with [progL]
      simp [Store.set_def, hf])
    rw [ef]; exact stake_tearA (Or.inr (Or.inr (by omega)))
  by_cases h142 : (s.cpu k).pc = 142
  · have ef : f = (s.cpu k).l "f" := Classical.byContradiction fun hf => hne (by
      step_simp h142 prog_eq with [progL]
      simp [Store.set_def, hf])
    rw [ef]; exact stake_tearB (Or.inr (Or.inr (by omega)))
  · exfalso; apply hne
    by_cases hlt : (s.cpu k).pc < 231
    · exact wr_frame (by have := fv_tab _ hlt; simp_all) f
    · exact wr_frame (wr_off (by omega)) f

set_option maxRecDepth 100000 in
/-- A mount's hold is for good: its root word, once set, never
changes. -/
theorem mroot_for_good {s : Sys n} (h : Reach prog (init n) s) (k : Fin n) (v m : Nat)
    (hnz : s.g "mroot" m ≠ 0) : (step prog s k v).g "mroot" m = s.g "mroot" m := by
  have hi := inv_reach h
  have hl := hi.loc k
  by_cases h210 : (s.cpu k).pc = 210
  · have hm : mfill (s.cpu k) := Or.inr ⟨by omega, hl.nmNZ (by omega)⟩
    have z := (hi.glob k).mR0 hm
    have hne : m ≠ (s.cpu k).l "nm" := fun e => hnz (e ▸ z)
    step_simp h210 prog_eq with [progL]
    simp [Store.set_def, hne]
  · by_cases hlt : (s.cpu k).pc < 231
    · exact wr_frame (by have := mroot_tab _ hlt; simp_all) m
    · exact wr_frame (wr_off (by omega)) m

set_option maxRecDepth 100000 in
/-- Nor does the word for the vnode it covers. -/
theorem mcov_for_good {s : Sys n} (h : Reach prog (init n) s) (k : Fin n) (v m : Nat)
    (hnz : s.g "mcov" m ≠ 0) : (step prog s k v).g "mcov" m = s.g "mcov" m := by
  have hi := inv_reach h
  have hl := hi.loc k
  by_cases h209 : (s.cpu k).pc = 209
  · have hm : mfill (s.cpu k) := Or.inr ⟨by omega, hl.nmNZ (by omega)⟩
    have z := (hi.glob k).mC0 hm (by omega)
    have hne : m ≠ (s.cpu k).l "nm" := fun e => hnz (e ▸ z)
    step_simp h209 prog_eq with [progL]
    simp [Store.set_def, hne]
  · by_cases hlt : (s.cpu k).pc < 231
    · exact wr_frame (by have := mcov_tab _ hlt; simp_all) m
    · exact wr_frame (wr_off (by omega)) m

/-! ## Under x86-TSO

Every write of the program is a read-modify-write: the counts by
increments and compare-and-swaps, a file's vnode word and a mount's
two by exchanges (the trusted allocators' last store likewise, which
files/vfs.c makes true of the C). So the store buffers are
empty in every state the program reaches under TSO, and that state is
one it reaches under SC. -/

set_option maxRecDepth 16000 in
theorem prog_storeFree : storeFree prog = true := by rw [prog_eq]; decide

theorem vnode_tso {T : SysT n} (h : ReachT prog (initT n) T) :
    Reach prog (init n) T.toSC ∧ ∀ j, T.buf j = [] :=
  ReachT_storeFree prog_storeFree h

theorem vnode_count_tso {T : SysT n} (h : ReachT prog (initT n) T) (x : Nat) (hx : 1 ≤ x) :
    T.g "vcnt" x =
      T.g "ext" x + countBelow T.g "fv" x FB + countBelow T.g "mroot" x MB + countBelow T.g "mcov" x MB +
      cpuSum T.cpu (fun c => (heldV c).count x) :=
  vnode_count (vnode_tso h).1 x hx

theorem freed_unnamed_tso {T : SysT n} (h : ReachT prog (initT n) T) (x : Nat) (hx : 1 ≤ x)
    (hz : T.g "vcnt" x = 0) :
    T.g "ext" x = 0 ∧ (∀ f, f < FB → T.g "fv" f ≠ x) ∧
    (∀ m, m < MB → T.g "mroot" m ≠ x ∧ T.g "mcov" m ≠ x) ∧ ∀ c, (heldV (T.cpu c)).count x = 0 :=
  freed_unnamed (vnode_tso h).1 x hx hz

theorem named_live_tso {T : SysT n} (h : ReachT prog (initT n) T) (x : Nat) (hx : 1 ≤ x) (f : Nat)
    (hf : f < FB) (ef : T.g "fv" f = x) : 1 ≤ T.g "vcnt" x :=
  named_live (vnode_tso h).1 x hx f hf ef

theorem mount_live_tso {T : SysT n} (h : ReachT prog (initT n) T) (x : Nat) (hx : 1 ≤ x) (m : Nat)
    (hm : m < MB) (em : T.g "mroot" m = x ∨ T.g "mcov" m = x) : 1 ≤ T.g "vcnt" x :=
  mount_live (vnode_tso h).1 x hx m hm em

theorem get_live_tso {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n) :
    (((T.cpu c).pc = 15 ∨ (T.cpu c).pc = 61) → 1 ≤ T.g "vcnt" ((T.cpu c).l "v")) ∧
    ((T.cpu c).pc = 180 → 1 ≤ T.g "vcnt" ((T.cpu c).l "at")) ∧
    (((T.cpu c).pc = 162 ∨ (T.cpu c).pc = 217 ∨ (T.cpu c).pc = 226) →
      (T.cpu c).l "x" ≠ 0 ∧ 1 ≤ T.g "vcnt" ((T.cpu c).l "x")) :=
  get_live (vnode_tso h).1 c

theorem put_live_tso {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n) :
    (putHeld (T.cpu c) 36 → 1 ≤ T.g "vcnt" ((T.cpu c).l "v")) ∧
    ((putHeld (T.cpu c) 77 ∨ putHeld (T.cpu c) 144) → 1 ≤ T.g "vcnt" ((T.cpu c).l "x")) ∧
    (putHeld (T.cpu c) 195 → 1 ≤ T.g "vcnt" ((T.cpu c).l "at")) :=
  put_live (vnode_tso h).1 c

theorem file_count_tso {T : SysT n} (h : ReachT prog (initT n) T) (t : Nat) (ht : 1 ≤ t) :
    T.g "frefs" t = T.g "fext" t + cpuSum T.cpu (fun c => (heldF c).count t) :=
  file_count (vnode_tso h).1 t ht

theorem teardown_alone_tso {T : SysT n} (h : ReachT prog (initT n) T) (k : Fin n) (t : Nat)
    (hs : fstake (T.cpu k) t) :
    T.g "fext" t = 0 ∧ ∀ c, c ≠ k → (heldF (T.cpu c)).count t = 0 ∧ ¬ fstake (T.cpu c) t :=
  teardown_alone (vnode_tso h).1 k t hs

/-- info: 'Files.Vn.vnode_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vnode_count
/-- info: 'Files.Vn.freed_unnamed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms freed_unnamed
/-- info: 'Files.Vn.get_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms get_live
/-- info: 'Files.Vn.put_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms put_live
/-- info: 'Files.Vn.teardown_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms teardown_alone
/-- info: 'Files.Vn.fv_by_stake' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fv_by_stake
/-- info: 'Files.Vn.mroot_for_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mroot_for_good
/-- info: 'Files.Vn.vnode_count_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vnode_count_tso

end Files.Vn
