-- Copyright 2026 Pebblebed Management Company, LLC.
import files.walk_inv

/-!
# files/mtab_boot.lean

The mount table this kernel has is one of files/naming.lean's `Boot`.

After boot the table is one record, the root mount: it covers nothing
and its root is the root of the namespace (arch/x86_64/boot/start.c
mounts the initramfs once; no system call mounts). `boot_one`: over
such a table, with files/mtab.lean's two readers as the walk's `ra`
and `cv`, `Boot` holds for any caller's root, whatever the links'
texts (`Boot` says nothing of them). `walk_arrives_boot` is
files/walk_inv.lean's theorem for this kernel: no hypothesis on the
mount table but that it is this one. `link_boot`: one `mount_link`
from the empty table leaves the table this one, boot_one's `hL`.

What is asked of memory besides the record: every vnode's `mnt` is
that record or NULL (a vnode belongs to a mount in the table: the
filesystem sets `mnt` when it makes a vnode); and that the root
inode has no parent (files/initramfs.c makes it so; its ".." is then
itself, by files/ifs.lean's lookup).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Walk
open Model Files.Naming Files.Mtab

theorem boot_one (g : Store) (lk : Nat → List Nat → Nat) (lt : Nat → List Nat) (M R root : Nat)
    (hL : Chain g (g "mounts" 0) [M]) (hcov : g "mcov" M = 0) (hroot : g "mroot" M = R) (hR : R ≠ 0)
    (hRm : g "vmnt" R = M) (hv : ∀ x, g "vmnt" x = 0 ∨ g "vmnt" x = M)
    (hr : root ≠ 0) (hdd : lk R Naming.DOTDOT = R) :
    Boot (Env.W ⟨g, lk, raOf g, cvOf g [M], lt⟩) root := by
  have hM : M ≠ 0 := hL.2.1
  have cv_eq : ∀ x, cvOf g [M] x = if 0 = x then M else 0 := fun x => by simp [cvOf, cvFind, hcov]
  have ra_cases : ∀ x, raOf g x = 0 ∨ (raOf g x = M ∧ x = R ∧ x ≠ 0) := fun x => by
    unfold raOf
    by_cases h : g "vmnt" x ≠ 0 ∧ g "mroot" (g "vmnt" x) = x
    · rcases hv x with e | e
      · exact absurd e h.1
      · have hx : x = R := by rw [← h.2, e, hroot]
        exact .inr ⟨by rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; exact e, hx, by rw [hx]; exact hR⟩
    · exact .inl (by simp [h])
  have down_none : ∀ x, x ≠ 0 → (Env.W ⟨g, lk, raOf g, cvOf g [M], lt⟩).down x = none := fun x hx => by
    have : ¬ (0 = x) := fun e => hx e.symm
    simp [Env.W, cv_eq, this]
  refine ⟨fun x hx => ?_, fun x r hx => ?_, fun x c hx => ?_, down_none root hr, fun x hx hu _ => ?_⟩
  · have hx' : raOf g x ≠ 0 := by simpa [Env.W] using hx
    rcases ra_cases x with e | ⟨_, _, e⟩
    · exact absurd e hx'
    · exact down_none x e
  · by_cases hx0 : x = 0
    · subst hx0
      have : r = R := by
        have : (Env.W ⟨g, lk, raOf g, cvOf g [M], lt⟩).down 0 = some R := by simp [Env.W, cv_eq, hM, hroot, hR]
        rw [this] at hx; exact (Option.some.inj hx).symm
      subst this
      have : raOf g r = M := by simp [raOf, hRm, hM, hroot]
      simp [Env.W, this, hM]
    · rw [down_none x hx0] at hx; cases hx
  · have : (Env.W ⟨g, lk, raOf g, cvOf g [M], lt⟩).up x = none := by
      rcases ra_cases x with e | ⟨e, _, _⟩ <;> simp [Env.W, e, hcov]
    rw [this] at hx; cases hx
  · have hx' : raOf g x ≠ 0 := by simpa [Env.W] using hx
    rcases ra_cases x with e | ⟨_, e, _⟩
    · exact absurd e hx'
    · subst e; simp [Env.W, hdd, hR]

/-- The boot table is the one record: one `mount_link` of a record `M`,
not NULL, from the empty table (`mounts` NULL, as vfs.c's `mounts`
starts) leaves the table the list `[M]`. This is `boot_one`'s `hL`;
start.c's one vfs_mount, with `at` NULL, is that one link (vfs.c's
vfs_mount refuses a second root and no system call mounts). -/
theorem link_boot {id : Nat} (g0 : Store) (l0 : Seq.Loc) (h0 : g0 "mounts" 0 = 0) (hm : l0 "m" ≠ 0) :
    Seq.Tr B id linkS.size (fun g l => g = g0 ∧ l = l0) linkS
      (fun g _ => Chain g (g "mounts" 0) [l0 "m"]) :=
  link_tr g0 l0 [] h0 hm (List.not_mem_nil)

/-- info: 'Files.Walk.link_boot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms link_boot

variable {n : Nat}

/-- The walk's theorem over the table this kernel has: whenever a
CPU's walk ends, `r` and `w` are what the path names, its symbolic
links followed by the reference kernel's rules. -/
theorem walk_arrives_boot (kids : Nat → List Nat) (lt : Nat → List Nat) (M R : Nat) (s0 : Sys n) (k : Fin n)
    (text : List Nat)
    (hpc : (s0.cpu k).pc = 0)
    (hwl : (s0.cpu k).l "want_last" ≠ 0)
    (hS : Str s0.g ((s0.cpu k).l "path") text)
    (hl0 : s0.g "islnk" 0 = 0)
    (hlt : ∀ v, s0.g "islnk" v ≠ 0 → Str s0.g (s0.g "vlink" v) (lt v))
    (hX : ∀ j, j ≠ k → (s0.cpu j).l "ws" ≠ (s0.cpu k).l "ws")
    (htree : ∀ d, Ifs.Sib s0.g (s0.g "ichild" d) (kids d))
    (htab : Chain s0.g (s0.g "mounts" 0) [M]) (hcov : s0.g "mcov" M = 0) (hroot : s0.g "mroot" M = R)
    (hR0 : R ≠ 0) (hRm : s0.g "vmnt" R = M) (hv : ∀ x, s0.g "vmnt" x = 0 ∨ s0.g "vmnt" x = M)
    (hr : (s0.cpu k).l "root" ≠ 0) (hpar : s0.g "iparent" R = 0)
    {s : Sys n} (h : Reach prog s0 s) (hend : (s.cpu k).pc = 464) :
    ∃ A, Names (envOf s0.g kids [M] lt).W ((s0.cpu k).l "root") ((s0.cpu k).l "start")
        (decide ((s0.cpu k).l "follow" ≠ 0)) text A ∧
      Arrived A (s.cpu k).l :=
  walk_arrives_names kids [M] lt s0 k text hpc hwl hS hl0 hlt hX htree htab
    (boot_one s0.g _ lt M R _ htab hcov hroot hR0 hRm hv hr (by simp [Ifs.lkOf, Naming.DOTDOT, hpar])) h hend

/-- info: 'Files.Walk.walk_arrives_boot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms walk_arrives_boot

end Files.Walk
