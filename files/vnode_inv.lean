-- Copyright 2026 Pebblebed Management Company, LLC.
import files.vnode_w1
import files.vnode_w2
import files.vnode_w3
import files.vnode_w4
import files.vnode_w5
import files.vnode_w6
import files.vnode_w7
import files.vnode_w8
import model.TSO

/-!
# files/vnode_inv.lean

The theorems of files/vnode.lean's program, from its invariant
(`inv_step`, the windows of vnode_w1..8.lean put together, and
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
* `lookup_holds`, `step_result`, `walk_result`: the path walk
  against the tables' contracts: the core calls a filesystem's lookup
  holding the directory, and the walk ends holding exactly its result
  (one reference) or, on an error, nothing.
* `walk_dir_held`, `push_holds`, `frames_held`, `walk_restart_held`,
  `frames_unwound`: the walk follows symbolic links holding what it
  reads from: the directory it stands in across a step, a link from
  the step that found it to its frame, every open frame's link while
  its text is read, the directory the walk goes on from; and no frame
  is left open where the walk returns.
* `path_get_live`, `path_step_held`, `path_result`: vfs_path_of,
  the test's fifteenth operation: its gets are of vnodes not
  released, the step it calls is handed a directory it may consume
  under a root and a vnode its caller holds throughout, and where it
  returns the CPU holds its hand's vnode and nothing else.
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
  by_cases h7 : (s.cpu k).pc < 240
  · exact inv_step_w7 s k v h (by omega) h7
  by_cases h8 : (s.cpu k).pc < 270
  · exact inv_step_w8 s k v h (by omega) h8
  by_cases h9 : (s.cpu k).pc < 300
  · exact inv_step_w9 s k v h (by omega) h9
  by_cases h10 : (s.cpu k).pc < 330
  · exact inv_step_w10 s k v h (by omega) h10
  by_cases h11 : (s.cpu k).pc < 360
  · exact inv_step_w11 s k v h (by omega) h11
  by_cases h12 : (s.cpu k).pc < 390
  · exact inv_step_w12 s k v h (by omega) h12
  by_cases h13 : (s.cpu k).pc < 420
  · exact inv_step_w13 s k v h (by omega) h13
  by_cases h14 : (s.cpu k).pc < 450
  · exact inv_step_w14 s k v h (by omega) h14
  by_cases h15 : (s.cpu k).pc < 480
  · exact inv_step_w15 s k v h (by omega) h15
  by_cases h16 : (s.cpu k).pc < 510
  · exact inv_step_w16 s k v h (by omega) h16
  by_cases h17 : (s.cpu k).pc < 540
  · exact inv_step_w17 s k v h (by omega) h17
  by_cases h18 : (s.cpu k).pc < 570
  · exact inv_step_w18 s k v h (by omega) h18
  by_cases h19 : (s.cpu k).pc < 600
  · exact inv_step_w19 s k v h (by omega) h19
  by_cases h20 : (s.cpu k).pc < 630
  · exact inv_step_w20 s k v h (by omega) h20
  by_cases h21 : (s.cpu k).pc < 660
  · exact inv_step_w21 s k v h (by omega) h21
  by_cases h22 : (s.cpu k).pc < 690
  · exact inv_step_w22 s k v h (by omega) h22
  exact inv_step_w23 s k v h (by omega)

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

/-- The program's increments of a vnode's count, by pc: the test's
own vnode_get of its hand, the open's, file_vnode_get's, the mount's
of the vnode it covers, mount_root_get's, mount_covered_get's; a
lookup's of the start its caller holds (243), vfs_root's of the root
mount's root (253) and vfs_lookup_root's second of it (258); the
walk's of its root for an absolute path (275) and for a link's
absolute target (477), of the directory it stands in, for the step
to consume (344), and of the mount words it crosses (369, 410).
Three are not vnode.c's and not vfs.c's: at 390 the model of a
filesystem's lookup handing out its reference, whose liveness is the
filesystem's, and at 238 and 247 the model of fscontext_root and
fscontext_cwd handing out theirs, whose liveness is files/
fscontext.lean's `get_live`. And vfs_path_of's, with its copy of the
step: of the context's root (545, fscontext_root's again), of the
vnode its caller holds (549) and of the one it stands on for a step
up (553), and the step's own (578, 619; 599 the filesystem's
lookup). -/
theorem gets_listed :
    (List.range prog.length).filter (fun p => ((prog[p]?).map (incrOf "vcnt")).getD false) =
      [15, 61, 162, 180, 217, 227, 238, 243, 247, 253, 258, 275, 344, 369, 390, 410, 477, 545, 549,
       553, 578, 599, 619] := by
  rw [prog_eq]; decide +kernel

/-- Every vnode_get is of a vnode not released: the caller's own (the
hand: the test's, the open's, the mount's, a lookup's start), the
root a lookup holds (the walk's get of it for an absolute path or an
absolute target, and vfs_lookup_root's second reference), the
directory the walk stands in (its second reference, for the step),
or the one a file the caller holds names (file_vnode_get), or the
one a mount names (mount_root_get, mount_covered_get, in the test's
calls, in vfs_root and in the walk's). -/
theorem get_live {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    (((s.cpu c).pc = 15 ∨ (s.cpu c).pc = 61) → 1 ≤ s.g "vcnt" ((s.cpu c).l "v")) ∧
    ((s.cpu c).pc = 180 → 1 ≤ s.g "vcnt" ((s.cpu c).l "at")) ∧
    (((s.cpu c).pc = 275 ∨ (s.cpu c).pc = 477) → 1 ≤ s.g "vcnt" ((s.cpu c).l "root")) ∧
    (((s.cpu c).pc = 243 ∨ (s.cpu c).pc = 258) → 1 ≤ s.g "vcnt" ((s.cpu c).l "start")) ∧
    ((s.cpu c).pc = 344 → 1 ≤ s.g "vcnt" ((s.cpu c).l "dir")) ∧
    (((s.cpu c).pc = 162 ∨ (s.cpu c).pc = 217 ∨ (s.cpu c).pc = 227 ∨ (s.cpu c).pc = 253 ∨
        (s.cpu c).pc = 369 ∨ (s.cpu c).pc = 410 ∨ (s.cpu c).pc = 578 ∨ (s.cpu c).pc = 619) →
      (s.cpu c).l "x" ≠ 0 ∧ 1 ≤ s.g "vcnt" ((s.cpu c).l "x")) := by
  have hi := inv_reach h
  have hl := hi.loc c
  have hg := hi.glob c
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
  · rw [hl.vHv (by omega)]
    have hnz := hl.hvNZ (by omega)
    have := hi.vnodes_ge (x := (s.cpu c).l "hv") (by omega) c
    have := count_hv (s.cpu c); omega
  · rw [hl.atHv (by omega)]
    have hnz := hl.atNZ (by omega)
    rw [hl.atHv (by omega)] at hnz
    have := hi.vnodes_ge (x := (s.cpu c).l "hv") (by omega) c
    have := count_hv (s.cpu c); omega
  · have hnz := hl.rootNZ (by omega)
    have hr : 256 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 512 := by omega
    have := hi.vnodes_ge (x := (s.cpu c).l "root") (by omega) c
    have := count_pos_of_mem (a := (s.cpu c).l "root") (L := heldV (s.cpu c)) (by simp [heldV, heldL, hr])
    omega
  · rcases hp with hp | hp
    · rw [hl.startLs hp, hl.lsHv (by omega)]
      have hnz := hl.lsNZ (by omega)
      rw [hl.lsHv (by omega)] at hnz
      have := hi.vnodes_ge (x := (s.cpu c).l "hv") (by omega) c
      have := count_hv (s.cpu c); omega
    · rw [hl.startRt hp]
      have hnz := hl.startNZ (by omega)
      rw [hl.startRt hp] at hnz
      have hr : 256 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 512 := by omega
      have := hi.vnodes_ge (x := (s.cpu c).l "root") (by omega) c
      have := count_pos_of_mem (a := (s.cpu c).l "root") (L := heldV (s.cpu c)) (by simp [heldV, heldL, hr])
      omega
  · rw [hl.dirCur (by omega)]
    have hr : 343 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 426 := by omega
    have hnz := hl.curNZ (by omega)
    have := hi.vnodes_ge (x := (s.cpu c).l "cur") (by omega) c
    have := count_pos_of_mem (a := (s.cpu c).l "cur") (L := heldV (s.cpu c)) (by simp [heldV, heldW1, hr])
    omega
  · have hx := hl.xNZ (by omega)
    refine ⟨hx, ?_⟩
    have e := hi.vcount ((s.cpu c).l "x") (by omega)
    have hm : (s.cpu c).l "m" < MB := by have := hl.bM; unfold MB; omega
    rcases hp with hp | hp | hp | hp | hp | hp | hp | hp
    · have := countBelow_pos s.g "fv" _ FB ((s.cpu c).l "f") (by have := hl.bF; unfold FB; omega)
        (hg.rdF (by omega))
      omega
    · have := countBelow_pos s.g "mroot" _ MB _ hm (hg.rdR (by unfold rdRoot; omega) hx); omega
    · have := countBelow_pos s.g "mcov" _ MB _ hm (hg.rdC (by unfold rdCov; omega) hx); omega
    · have := countBelow_pos s.g "mroot" _ MB _ hm (hg.rdR (by unfold rdRoot; omega) hx); omega
    · have := countBelow_pos s.g "mcov" _ MB _ hm (hg.rdC (by unfold rdCov; omega) hx); omega
    · have := countBelow_pos s.g "mroot" _ MB _ hm (hg.rdR (by unfold rdRoot; omega) hx); omega
    · have := countBelow_pos s.g "mcov" _ MB _ hm (hg.rdC (by unfold rdCov; omega) hx); omega
    · have := countBelow_pos s.g "mroot" _ MB _ hm (hg.rdR (by unfold rdRoot; omega) hx); omega

/-- A reference a CPU holds to a vnode is counted. -/
theorem held_live {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) {y : Nat} (hy : y ≠ 0)
    (hm : y ∈ heldV (s.cpu c)) : 1 ≤ s.g "vcnt" y := by
  have := (inv_reach h).vnodes_ge (x := y) (by omega) c
  have := count_pos_of_mem hm; omega

/-- No vnode's count is decremented from zero: at every pc of a
vnode_put's loop before its exchange succeeds, the vnode is one the CPU
holds, so its count is not zero. The sites: the test's drop of its
hand, a lookup's caller's of the start it handed in and the lookup's
of its root, file_put's of the file's vnode (two), mount_make's of
the covered vnode on a refusal, and the walk's: of where it stood
(eight in vfs_walk_run: for an absolute path or target, at an error,
where a link is not followed and the walk stands on what the step
found; three in vfs_step), of a result a mount covers, of the
forty-first link, and of a frame's link, where its text is read out
and where an error left it open; and vfs_path_of's, of where it stood
(in its loop and after it), of its root, of a parent whose name is
not found or does not fit, and its copy of the step's four. -/
theorem put_live {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    ((putHeld (s.cpu c) 36 ∨ putHeld (s.cpu c) 527) → 1 ≤ s.g "vcnt" ((s.cpu c).l "v")) ∧
    ((putHeld (s.cpu c) 513 ∨ putHeld (s.cpu c) 685) → 1 ≤ s.g "vcnt" ((s.cpu c).l "root")) ∧
    ((putHeld (s.cpu c) 77 ∨ putHeld (s.cpu c) 144) → 1 ≤ s.g "vcnt" ((s.cpu c).l "x")) ∧
    (putHeld (s.cpu c) 195 → 1 ≤ s.g "vcnt" ((s.cpu c).l "at")) ∧
    ((putHeld (s.cpu c) 266 ∨ putHeld (s.cpu c) 291 ∨ putHeld (s.cpu c) 318 ∨ putHeld (s.cpu c) 331 ∨ putHeld (s.cpu c) 427 ∨
        putHeld (s.cpu c) 451 ∨ putHeld (s.cpu c) 468 ∨ putHeld (s.cpu c) 481 ∨ putHeld (s.cpu c) 665 ∨
        putHeld (s.cpu c) 676) → 1 ≤ s.g "vcnt" ((s.cpu c).l "cur")) ∧
    ((putHeld (s.cpu c) 347 ∨ putHeld (s.cpu c) 373 ∨ putHeld (s.cpu c) 394 ∨ putHeld (s.cpu c) 556 ∨
        putHeld (s.cpu c) 582 ∨ putHeld (s.cpu c) 603) → 1 ≤ s.g "vcnt" ((s.cpu c).l "dir")) ∧
    ((putHeld (s.cpu c) 414 ∨ putHeld (s.cpu c) 442 ∨ putHeld (s.cpu c) 623 ∨ putHeld (s.cpu c) 640 ∨
        putHeld (s.cpu c) 653) → 1 ≤ s.g "vcnt" ((s.cpu c).l "w")) ∧
    ((putHeld (s.cpu c) 307 ∨ putHeld (s.cpu c) 503) → 1 ≤ s.g "vcnt" ((s.cpu c).l "lnk")) := by
  have hi := inv_reach h
  have hl := hi.loc c
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_,
    fun hp => ?_⟩
  · refine held_live h c (hl.vNZ (by unfold putHeld at hp; omega)) ?_
    rcases hp with hp | hp <;> simp [heldV, heldL, heldW1, heldW2, heldP, hp]
  · refine held_live h c (hl.rootNZ (by unfold putHeld at hp; omega)) ?_
    rcases hp with hp | hp <;> simp [heldV, heldL, heldW1, heldW2, heldP, hp]
  · refine held_live h c (hl.xNZ (by unfold putHeld at hp; omega)) ?_
    rcases hp with hp | hp <;> simp [heldV, heldL, heldW1, heldW2, heldP, hp]
  · refine held_live h c (hl.atNZ (by unfold putHeld at hp; omega)) ?_
    simp [heldV, heldL, heldW1, heldW2, heldP, hp]
  · refine held_live h c (hl.curNZ (by unfold putHeld at hp; omega)) ?_
    rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp <;>
      simp [heldV, heldL, heldW1, heldW2, heldP, hp]
  · refine held_live h c (hl.dirNZ (by unfold putHeld at hp; omega)) ?_
    rcases hp with hp | hp | hp | hp | hp | hp <;> simp [heldV, heldL, heldW1, heldW2, heldP, hp]
  · refine held_live h c (hl.wNZ (by unfold putHeld at hp; omega)) ?_
    rcases hp with hp | hp | hp | hp | hp <;> simp [heldV, heldL, heldW1, heldW2, heldP, hp]
  · refine held_live h c (hl.lnkNZ (by unfold putHeld at hp; omega)) ?_
    rcases hp with hp | hp <;> simp [heldV, heldL, heldW1, heldW2, heldP, hp]

/-! ## The walk against the tables' contracts -/

/-- vnode_ops' side of the contract: the core calls `lookup` holding a
reference to the directory it passes, so the directory is not released
under the filesystem (the pcs are the model of the call:
vnode_prims.h's `vnode_lookup`). -/
theorem lookup_holds {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : 388 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 393) :
    (s.cpu c).l "dir" ≠ 0 ∧ (s.cpu c).l "dir" ∈ heldV (s.cpu c) ∧ 1 ≤ s.g "vcnt" ((s.cpu c).l "dir") := by
  have hl := (inv_reach h).loc c
  have hnz := hl.dirNZ (by omega)
  have hm : (s.cpu c).l "dir" ∈ heldV (s.cpu c) := by
    have hr : 383 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 393 := by omega
    simp [heldV, heldW1, hr]
  exact ⟨hnz, hm, held_live h c hnz hm⟩

/-- What a step gives its caller: where vfs_step returns (426), with
answer zero the result is a vnode the CPU holds a reference to, and
with an error it holds none of the step's: the directory's reference
was consumed either way. What the walk holds beside it there is its
own reference to the directory it stands in (`cur`), kept across the
step since the walk follows links: before, the walk handed the step
its only one and this list was empty here. -/
theorem step_result {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) (hp : (s.cpu c).pc = 426) :
    heldW1 (s.cpu c) = [(s.cpu c).l "cur"] ∧
    ((s.cpu c).l "r" = 0 → (s.cpu c).l "w" ≠ 0 ∧ heldW2 (s.cpu c) = [(s.cpu c).l "w"] ∧
      1 ≤ s.g "vcnt" ((s.cpu c).l "w")) ∧
    ((s.cpu c).l "r" ≠ 0 → heldW2 (s.cpu c) = []) := by
  have hl := (inv_reach h).loc c
  refine ⟨by simp [heldW1, putHeld, hp], fun hr => ?_, fun hr => by simp [heldW2, putHeld, hp, hr]⟩
  have hnz := hl.wR (by omega) hr
  have e2 : heldW2 (s.cpu c) = [(s.cpu c).l "w"] := by simp [heldW2, putHeld, hp, hr]
  exact ⟨hnz, e2, held_live h c hnz (by simp [heldV, e2])⟩

/-- The directory the walk stands in is its own across the step: at
every instruction of the step it calls (345 to 426), `cur` is a vnode
the walk holds a reference to, beside the one the step consumes. A
relative link the step finds is read from it. -/
theorem walk_dir_held {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : 345 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 426) :
    (s.cpu c).l "cur" ≠ 0 ∧ (s.cpu c).l "cur" ∈ heldW1 (s.cpu c) ∧ 1 ≤ s.g "vcnt" ((s.cpu c).l "cur") := by
  have hl := (inv_reach h).loc c
  have hnz := hl.curNZ (by omega)
  have hr : 343 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 426 := by omega
  have hm : (s.cpu c).l "cur" ∈ heldW1 (s.cpu c) := by simp [heldW1, hr]
  exact ⟨hnz, hm, held_live h c hnz (by simp [heldV, hm])⟩

/-- A link is pushed with a reference: at every instruction of
`walk_push` before the frame takes it (463 to 465), the link `w` is a
vnode the walk holds a reference to (the step's result), which
becomes the frame's; the push reads the link's text under it. -/
theorem push_holds {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : 463 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 465) :
    (s.cpu c).l "w" ≠ 0 ∧ (s.cpu c).l "w" ∈ heldW2 (s.cpu c) ∧ 1 ≤ s.g "vcnt" ((s.cpu c).l "w") := by
  have hl := (inv_reach h).loc c
  have hnz := hl.wNZ (by omega)
  have hm : (s.cpu c).l "w" ∈ heldW2 (s.cpu c) := by simp [heldW2, hp]
  exact ⟨hnz, hm, held_live h c hnz (by simp [heldV, hm])⟩

/-- **The frames hold their links**: the link of every frame a walk
has open is a vnode whose count is at least one, at every instruction,
from its push to the pop or the drop that hands it back. -/
theorem frames_held {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) {y : Nat} (hy : y ≠ 0)
    (hm : y ∈ heldS (s.cpu c)) : 1 ≤ s.g "vcnt" y :=
  held_live h c hy (by simp [heldV, hm])

/-- **Every frame is closed before the walk returns**: where the
last drop has answered NULL (501), no frame is open: each link an
error left in a frame has been put. Outside a walk there are no
frames by `heldS`'s definition. -/
theorem frames_unwound {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) (hp : (s.cpu c).pc = 501) :
    stackList ((s.cpu c).l "stk") = [] := by
  have hl := (inv_reach h).loc c
  rw [hl.stkZ hp, stackList_zero]

/-- The walk goes on from a directory it holds: after a push, where
the link's target is relative (467, and 480 for either kind), `cur`
is a vnode the walk holds a reference to: the directory the link was
found in, or the root where the target is absolute (its get, at 477,
is of the root the lookup holds: `get_live`, `walk_root_held`). -/
theorem walk_restart_held {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = 466 ∨ (s.cpu c).pc = 467 ∨ (s.cpu c).pc = 480) :
    (s.cpu c).l "cur" ≠ 0 ∧ (s.cpu c).l "cur" ∈ heldW1 (s.cpu c) ∧ 1 ≤ s.g "vcnt" ((s.cpu c).l "cur") := by
  have hl := (inv_reach h).loc c
  have hnz := hl.curNZ (by omega)
  have hm : (s.cpu c).l "cur" ∈ heldW1 (s.cpu c) := by
    rcases hp with hp | hp | hp <;> simp [heldW1, hp]
  exact ⟨hnz, hm, held_live h c hnz (by simp [heldV, hm])⟩

/-- What the walk gives the file layer: where vfs_walk returns (513:
its frames unwound), with answer zero its result is a vnode the CPU
holds one reference to, and with an error it holds nothing of the
walk's; no frame is open either way; the reference it was started
with is consumed, and the root's was only borrowed. -/
theorem walk_result {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) (hp : (s.cpu c).pc = 513) :
    heldW1 (s.cpu c) = [] ∧ heldS (s.cpu c) = [] ∧
    ((s.cpu c).l "r" = 0 → (s.cpu c).l "w" ≠ 0 ∧ heldW2 (s.cpu c) = [(s.cpu c).l "w"] ∧
      1 ≤ s.g "vcnt" ((s.cpu c).l "w")) ∧
    ((s.cpu c).l "r" ≠ 0 → heldW2 (s.cpu c) = []) := by
  have hl := (inv_reach h).loc c
  refine ⟨by simp [heldW1, putHeld, hp], by simp [heldS, hp], fun hr => ?_,
    fun hr => by simp [heldW2, putHeld, hp, hr]⟩
  have hnz := hl.wR (by omega) hr
  have e2 : heldW2 (s.cpu c) = [(s.cpu c).l "w"] := by simp [heldW2, putHeld, hp, hr]
  exact ⟨hnz, e2, held_live h c hnz (by simp [heldV, e2])⟩

/-! ## The walk's two callers (grain g7)

vfs.c's `vfs_lookup` and `vfs_lookup_root`, the callers every system
call's path goes through, are the test's thirteenth operation, so
what `walk_result` assumed of its caller is these lookups' own text
and what it gives is carried to where they return. -/

/-- The walk is started with a reference it may consume: at its first
instruction (262) the start is a vnode the CPU holds, in either
lookup (a second reference to the caller's start or to the root
mount's root, or the context's working directory). -/
theorem walk_start_held {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) (hp : (s.cpu c).pc = 262) :
    (s.cpu c).l "start" ≠ 0 ∧ (s.cpu c).l "start" ∈ heldL (s.cpu c) ∧
      1 ≤ s.g "vcnt" ((s.cpu c).l "start") := by
  have hl := (inv_reach h).loc c
  have hnz := hl.startNZ (by omega)
  have hm : (s.cpu c).l "start" ∈ heldL (s.cpu c) := by simp [heldL, hp]
  exact ⟨hnz, hm, held_live h c hnz (by simp [heldV, hm])⟩

/-- The walk's root is its caller's until it returns: at every
instruction of the walk (261 to 512: its frames made, the run with
every restart at the root for a link's absolute target, the frames
unwound) and of the put that follows it the root is a vnode the
lookup holds a reference to, so the walk's borrowed root is not
released under it. -/
theorem walk_root_held {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : (261 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 512) ∨ putHeld (s.cpu c) 513) :
    (s.cpu c).l "root" ≠ 0 ∧ (s.cpu c).l "root" ∈ heldL (s.cpu c) ∧
      1 ≤ s.g "vcnt" ((s.cpu c).l "root") := by
  have hl := (inv_reach h).loc c
  have hnz := hl.rootNZ (by unfold putHeld at hp; omega)
  have hm : (s.cpu c).l "root" ∈ heldL (s.cpu c) := by
    rcases hp with hp | hp
    · have hr : 256 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 512 := by omega
      simp [heldL, hr]
    · simp [heldL, hp]
  exact ⟨hnz, hm, held_live h c hnz (by simp [heldV, hm])⟩

/-- **What a lookup gives its caller**: where vfs_lookup and
vfs_lookup_root return (524: the root put, or no context), with
answer zero the CPU holds exactly the result, one reference to a
vnode that is not released, and with an error nothing of the
lookup's: the root's reference and the walk's start are gone either
way, no frame is open, and the start the caller handed in is still
in its hand. -/
theorem lookup_result {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) (hp : (s.cpu c).pc = 524) :
    heldL (s.cpu c) = [] ∧ heldW1 (s.cpu c) = [] ∧ heldS (s.cpu c) = [] ∧ (s.cpu c).l "ls" = (s.cpu c).l "hv" ∧
    ((s.cpu c).l "r" = 0 → (s.cpu c).l "w" ≠ 0 ∧ heldW2 (s.cpu c) = [(s.cpu c).l "w"] ∧
      1 ≤ s.g "vcnt" ((s.cpu c).l "w")) ∧
    ((s.cpu c).l "r" ≠ 0 → heldW2 (s.cpu c) = []) := by
  have hl := (inv_reach h).loc c
  refine ⟨by simp [heldL, putHeld, hp], by simp [heldW1, putHeld, hp], by simp [heldS, hp],
    hl.lsHv (by omega), fun hr => ?_, fun hr => by simp [heldW2, putHeld, hp, hr]⟩
  have hnz := hl.wR (by omega) hr
  have e2 : heldW2 (s.cpu c) = [(s.cpu c).l "w"] := by simp [heldW2, putHeld, hp, hr]
  exact ⟨hnz, e2, held_live h c hnz (by simp [heldV, e2])⟩

/-! ## vfs_path_of (grain c23)

vfs.c's `vfs_path_of`, sys_getcwd's use, is the test's fifteenth
operation, by its references: the root from the caller's context, a
reference of its own to the vnode it is asked about, and in its loop
one more to where it stands, handed to `vfs_step` for the step up.
So what vnode.lean's header assumed of the step's second caller is
this operation's own text. -/

/-- The vnode vfs_path_of first takes a reference to is its caller's
(549: the hand's), and the one it hands the step is where it stands,
which it holds (553): neither get is of a vnode released. -/
theorem path_get_live {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    ((s.cpu c).pc = 549 → 1 ≤ s.g "vcnt" ((s.cpu c).l "cur")) ∧
    ((s.cpu c).pc = 553 → 1 ≤ s.g "vcnt" ((s.cpu c).l "dir")) := by
  have hi := inv_reach h
  have hl := hi.loc c
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · rw [hl.curV hp, hl.vHv (by omega)]
    have hnz := hl.hvNZ (by omega)
    have := hi.vnodes_ge (x := (s.cpu c).l "hv") (by omega) c
    have := count_hv (s.cpu c); omega
  · rw [hl.dirCur (Or.inr hp)]
    have hr : 550 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 664 := by omega
    exact held_live h c (hl.curNZ (by omega)) (by simp [heldV, heldP, hr])

/-- **vfs_step's second caller**: at every instruction of the step
vfs_path_of calls (554 to 634), the root is a vnode that caller
holds a reference to, and so is the vnode it stands on, beside the
directory's reference the step consumes: the step's borrowed root is
not released under it, and at the step's first instruction the
directory is a vnode the CPU holds a reference to. -/
theorem path_step_held {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : 554 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 634) :
    ((s.cpu c).l "root" ≠ 0 ∧ (s.cpu c).l "root" ∈ heldP (s.cpu c) ∧
      1 ≤ s.g "vcnt" ((s.cpu c).l "root")) ∧
    ((s.cpu c).l "cur" ≠ 0 ∧ (s.cpu c).l "cur" ∈ heldP (s.cpu c) ∧
      1 ≤ s.g "vcnt" ((s.cpu c).l "cur")) ∧
    ((s.cpu c).pc = 554 → (s.cpu c).l "dir" ≠ 0 ∧ (s.cpu c).l "dir" ∈ heldP (s.cpu c) ∧
      1 ≤ s.g "vcnt" ((s.cpu c).l "dir")) := by
  have hl := (inv_reach h).loc c
  have hr1 : 546 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 684 := by omega
  have hr2 : 550 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 664 := by omega
  have m1 : (s.cpu c).l "root" ∈ heldP (s.cpu c) := by simp [heldP, hr1]
  have m2 : (s.cpu c).l "cur" ∈ heldP (s.cpu c) := by simp [heldP, hr2]
  refine ⟨⟨hl.rootNZ (by omega), m1, held_live h c (hl.rootNZ (by omega)) (by simp [heldV, m1])⟩,
    ⟨hl.curNZ (by omega), m2, held_live h c (hl.curNZ (by omega)) (by simp [heldV, m2])⟩, fun h454 => ?_⟩
  have m3 : (s.cpu c).l "dir" ∈ heldP (s.cpu c) := by simp [heldP, h454]
  exact ⟨hl.dirNZ (by omega), m3, held_live h c (hl.dirNZ (by omega)) (by simp [heldV, m3])⟩

/-- **What vfs_path_of leaves**: where it returns (696), the CPU
holds nothing of its: every reference it took, to the root, to the
vnode and up its loop, is put, on every path, and the caller's own
is still in its hand. -/
theorem path_result {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) (hp : (s.cpu c).pc = 696) :
    heldV (s.cpu c) = [(s.cpu c).l "hv"] ∧ (s.cpu c).l "hv" ≠ 0 ∧
      1 ≤ s.g "vcnt" ((s.cpu c).l "hv") := by
  have hl := (inv_reach h).loc c
  have e : heldV (s.cpu c) = [(s.cpu c).l "hv"] := by
    simp [heldV, heldL, heldW1, heldW2, heldP, heldS, putHeld, hp]
  exact ⟨e, hl.hvNZ (by omega), held_live h c (hl.hvNZ (by omega)) (by simp [e])⟩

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

theorem fv_tab : ∀ p, p < 698 → p = 62 ∨ p = 75 ∨ p = 142 ∨ wr "fv" p = false := by decide +kernel
theorem mroot_tab : ∀ p, p < 698 → p = 210 ∨ wr "mroot" p = false := by decide +kernel
theorem mcov_tab : ∀ p, p < 698 → p = 209 ∨ wr "mcov" p = false := by decide +kernel

theorem wr_frame {s : Sys n} {k : Fin n} {v : Nat} {w : String} (h : wr w (s.cpu k).pc = false) (i : Nat) :
    (step prog s k v).g w i = s.g w i := by
  refine step_frame (fun ins hins => ?_) i
  rw [prog_eq] at hins
  simpa [wr, hins] using h

theorem progL_length : (progL).length = 698 := by decide +kernel

theorem wr_off {w : String} {p : Nat} (hp : 698 ≤ p) : wr w p = false := by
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
    by_cases hlt : (s.cpu k).pc < 698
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
  · by_cases hlt : (s.cpu k).pc < 698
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
  · by_cases hlt : (s.cpu k).pc < 698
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
    (((T.cpu c).pc = 275 ∨ (T.cpu c).pc = 477) → 1 ≤ T.g "vcnt" ((T.cpu c).l "root")) ∧
    (((T.cpu c).pc = 243 ∨ (T.cpu c).pc = 258) → 1 ≤ T.g "vcnt" ((T.cpu c).l "start")) ∧
    ((T.cpu c).pc = 344 → 1 ≤ T.g "vcnt" ((T.cpu c).l "dir")) ∧
    (((T.cpu c).pc = 162 ∨ (T.cpu c).pc = 217 ∨ (T.cpu c).pc = 227 ∨ (T.cpu c).pc = 253 ∨
        (T.cpu c).pc = 369 ∨ (T.cpu c).pc = 410 ∨ (T.cpu c).pc = 578 ∨ (T.cpu c).pc = 619) →
      (T.cpu c).l "x" ≠ 0 ∧ 1 ≤ T.g "vcnt" ((T.cpu c).l "x")) :=
  get_live (vnode_tso h).1 c

theorem put_live_tso {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n) :
    ((putHeld (T.cpu c) 36 ∨ putHeld (T.cpu c) 527) → 1 ≤ T.g "vcnt" ((T.cpu c).l "v")) ∧
    ((putHeld (T.cpu c) 513 ∨ putHeld (T.cpu c) 685) → 1 ≤ T.g "vcnt" ((T.cpu c).l "root")) ∧
    ((putHeld (T.cpu c) 77 ∨ putHeld (T.cpu c) 144) → 1 ≤ T.g "vcnt" ((T.cpu c).l "x")) ∧
    (putHeld (T.cpu c) 195 → 1 ≤ T.g "vcnt" ((T.cpu c).l "at")) ∧
    ((putHeld (T.cpu c) 266 ∨ putHeld (T.cpu c) 291 ∨ putHeld (T.cpu c) 318 ∨ putHeld (T.cpu c) 331 ∨ putHeld (T.cpu c) 427 ∨
        putHeld (T.cpu c) 451 ∨ putHeld (T.cpu c) 468 ∨ putHeld (T.cpu c) 481 ∨ putHeld (T.cpu c) 665 ∨
        putHeld (T.cpu c) 676) → 1 ≤ T.g "vcnt" ((T.cpu c).l "cur")) ∧
    ((putHeld (T.cpu c) 347 ∨ putHeld (T.cpu c) 373 ∨ putHeld (T.cpu c) 394 ∨ putHeld (T.cpu c) 556 ∨
        putHeld (T.cpu c) 582 ∨ putHeld (T.cpu c) 603) → 1 ≤ T.g "vcnt" ((T.cpu c).l "dir")) ∧
    ((putHeld (T.cpu c) 414 ∨ putHeld (T.cpu c) 442 ∨ putHeld (T.cpu c) 623 ∨ putHeld (T.cpu c) 640 ∨
        putHeld (T.cpu c) 653) → 1 ≤ T.g "vcnt" ((T.cpu c).l "w")) ∧
    ((putHeld (T.cpu c) 307 ∨ putHeld (T.cpu c) 503) → 1 ≤ T.g "vcnt" ((T.cpu c).l "lnk")) :=
  put_live (vnode_tso h).1 c

theorem lookup_holds_tso {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n)
    (hp : 388 ≤ (T.cpu c).pc ∧ (T.cpu c).pc ≤ 393) :
    (T.cpu c).l "dir" ≠ 0 ∧ (T.cpu c).l "dir" ∈ heldV (T.cpu c) ∧ 1 ≤ T.g "vcnt" ((T.cpu c).l "dir") :=
  lookup_holds (vnode_tso h).1 c hp

theorem walk_result_tso {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n) (hp : (T.cpu c).pc = 513) :
    heldW1 (T.cpu c) = [] ∧ heldS (T.cpu c) = [] ∧
    ((T.cpu c).l "r" = 0 → (T.cpu c).l "w" ≠ 0 ∧ heldW2 (T.cpu c) = [(T.cpu c).l "w"] ∧
      1 ≤ T.g "vcnt" ((T.cpu c).l "w")) ∧
    ((T.cpu c).l "r" ≠ 0 → heldW2 (T.cpu c) = []) :=
  walk_result (vnode_tso h).1 c hp

theorem lookup_result_tso {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n) (hp : (T.cpu c).pc = 524) :
    heldL (T.cpu c) = [] ∧ heldW1 (T.cpu c) = [] ∧ heldS (T.cpu c) = [] ∧ (T.cpu c).l "ls" = (T.cpu c).l "hv" ∧
    ((T.cpu c).l "r" = 0 → (T.cpu c).l "w" ≠ 0 ∧ heldW2 (T.cpu c) = [(T.cpu c).l "w"] ∧
      1 ≤ T.g "vcnt" ((T.cpu c).l "w")) ∧
    ((T.cpu c).l "r" ≠ 0 → heldW2 (T.cpu c) = []) :=
  lookup_result (vnode_tso h).1 c hp

theorem frames_held_tso {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n) {y : Nat} (hy : y ≠ 0)
    (hm : y ∈ heldS (T.cpu c)) : 1 ≤ T.g "vcnt" y :=
  frames_held (vnode_tso h).1 c hy hm

theorem frames_unwound_tso {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n) (hp : (T.cpu c).pc = 501) :
    stackList ((T.cpu c).l "stk") = [] :=
  frames_unwound (vnode_tso h).1 c hp

theorem file_count_tso {T : SysT n} (h : ReachT prog (initT n) T) (t : Nat) (ht : 1 ≤ t) :
    T.g "frefs" t = T.g "fext" t + cpuSum T.cpu (fun c => (heldF c).count t) :=
  file_count (vnode_tso h).1 t ht

theorem teardown_alone_tso {T : SysT n} (h : ReachT prog (initT n) T) (k : Fin n) (t : Nat)
    (hs : fstake (T.cpu k) t) :
    T.g "fext" t = 0 ∧ ∀ c, c ≠ k → (heldF (T.cpu c)).count t = 0 ∧ ¬ fstake (T.cpu c) t :=
  teardown_alone (vnode_tso h).1 k t hs

theorem path_step_held_tso {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n)
    (hp : 554 ≤ (T.cpu c).pc ∧ (T.cpu c).pc ≤ 634) :
    ((T.cpu c).l "root" ≠ 0 ∧ (T.cpu c).l "root" ∈ heldP (T.cpu c) ∧
      1 ≤ T.g "vcnt" ((T.cpu c).l "root")) ∧
    ((T.cpu c).l "cur" ≠ 0 ∧ (T.cpu c).l "cur" ∈ heldP (T.cpu c) ∧
      1 ≤ T.g "vcnt" ((T.cpu c).l "cur")) ∧
    ((T.cpu c).pc = 554 → (T.cpu c).l "dir" ≠ 0 ∧ (T.cpu c).l "dir" ∈ heldP (T.cpu c) ∧
      1 ≤ T.g "vcnt" ((T.cpu c).l "dir")) :=
  path_step_held (vnode_tso h).1 c hp

theorem path_result_tso {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n) (hp : (T.cpu c).pc = 696) :
    heldV (T.cpu c) = [(T.cpu c).l "hv"] ∧ (T.cpu c).l "hv" ≠ 0 ∧
      1 ≤ T.g "vcnt" ((T.cpu c).l "hv") :=
  path_result (vnode_tso h).1 c hp

/-- info: 'Files.Vn.path_step_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms path_step_held
/-- info: 'Files.Vn.path_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms path_result
/-- info: 'Files.Vn.path_get_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms path_get_live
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
/-- info: 'Files.Vn.lookup_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lookup_holds
/-- info: 'Files.Vn.walk_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms walk_result
/-- info: 'Files.Vn.lookup_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lookup_result
/-- info: 'Files.Vn.walk_root_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms walk_root_held
/-- info: 'Files.Vn.frames_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frames_held
/-- info: 'Files.Vn.frames_unwound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frames_unwound
/-- info: 'Files.Vn.walk_restart_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms walk_restart_held
/-- info: 'Files.Vn.walk_dir_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms walk_dir_held
/-- info: 'Files.Vn.vnode_count_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vnode_count_tso

end Files.Vn
