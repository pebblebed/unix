-- Copyright 2026 Pebblebed Management Company, LLC.
import files.walk_j
import files.mtab

/-!
# files/mtab_boot.lean

The mount table this kernel has is one of files/naming.lean's `Boot`.

After boot the table is one record, the root mount: it covers nothing
and its root is the root of the namespace (arch/x86_64/boot/start.c
mounts the initramfs once; no system call mounts). `boot_one`: over
such a table, with files/mtab.lean's two readers as the walk's `ra`
and `cv`, `Boot` holds for any caller's root. So files/walk_inv.lean's
theorem has, for this kernel, no hypothesis on the mount table but
that it is this one.

What is asked of memory besides the record: every vnode's `mnt` is
that record or NULL (a vnode belongs to a mount in the table: the
filesystem sets `mnt` when it makes a vnode); and of
the filesystem, that the root's ".." is the root (files/initramfs.c's
lookup, trusted).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Walk
open Model Files.Naming Files.Mtab

theorem boot_one (g : Store) (lk : Nat → List Nat → Nat) (M R root : Nat)
    (hL : Chain g (g "mounts" 0) [M]) (hcov : g "mcov" M = 0) (hroot : g "mroot" M = R) (hR : R ≠ 0)
    (hRm : g "vmnt" R = M) (hv : ∀ x, g "vmnt" x = 0 ∨ g "vmnt" x = M)
    (hr : root ≠ 0) (hdd : lk R Naming.DOTDOT = R) :
    Boot (Env.W ⟨g, lk, raOf g, cvOf g [M]⟩) root := by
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
  have down_none : ∀ x, x ≠ 0 → (Env.W ⟨g, lk, raOf g, cvOf g [M]⟩).down x = none := fun x hx => by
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
        have : (Env.W ⟨g, lk, raOf g, cvOf g [M]⟩).down 0 = some R := by simp [Env.W, cv_eq, hM, hroot, hR]
        rw [this] at hx; exact (Option.some.inj hx).symm
      subst this
      have : raOf g r = M := by simp [raOf, hRm, hM, hroot]
      simp [Env.W, this, hM]
    · rw [down_none x hx0] at hx; cases hx
  · have : (Env.W ⟨g, lk, raOf g, cvOf g [M]⟩).up x = none := by
      rcases ra_cases x with e | ⟨e, _, _⟩ <;> simp [Env.W, e, hcov]
    rw [this] at hx; cases hx
  · have hx' : raOf g x ≠ 0 := by simpa [Env.W] using hx
    rcases ra_cases x with e | ⟨_, e, _⟩
    · exact absurd e hx'
    · subst e; simp [Env.W, hdd, hR]

/-- info: 'Files.Walk.boot_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms boot_one

end Files.Walk
