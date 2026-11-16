-- Copyright 2026 Pebblebed Management Company, LLC.
import files.walk_inv
import files.mtabd_inv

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

/-! ## The table after boot

Any table files/mtabd.lean's program can make is one of `Boot`: its
invariant's `Tab` (files/mtabd_inv.lean), which holds at every
instant of every run, gives four of `Boot`'s five facts, with the
readers of files/mtab.lean as the walk's `ra` and `cv` over the pool's
list. So the walk's theorem holds of the table as it is at any
instant at which the walk reads it, for a walk during which it does
not change (`walk_arrives_tab`); `boot_one` is the table of one
record. -/

theorem cvFind_mem (g : Store) (w : Nat) : ∀ (L : List Nat) {m : Nat}, cvFind g L w = m → m ≠ 0 →
    m ∈ L ∧ g "mcov" m = w
  | [], m, h, hm => absurd h.symm hm
  | x :: L, m, h, hm => by
    simp only [cvFind] at h
    by_cases e : g "mcov" x = w
    · simp only [e, ite_true] at h
      subst h; exact ⟨List.mem_cons.2 (Or.inl rfl), e⟩
    · simp only [e, ite_false] at h
      obtain ⟨h1, h2⟩ := cvFind_mem g w L h hm
      exact ⟨List.mem_cons.2 (Or.inr h1), h2⟩

theorem cvFind_covers (g : Store) (w : Nat) : ∀ (L : List Nat) {m : Nat}, m ∈ L → g "mcov" m = w →
    g "mcov" (cvFind g L w) = w
  | [], _, h, _ => absurd h List.not_mem_nil
  | x :: L, m, h, hm => by
    simp only [cvFind]
    by_cases e : g "mcov" x = w
    · simp only [e, ite_true]
    · simp only [e, ite_false]
      rcases List.mem_cons.1 h with rfl | h'
      · exact absurd hm e
      · exact cvFind_covers g w L h' hm

/-- A table with files/mtabd_inv.lean's structure is one of `Boot`:
every record that covers is in the list the reader walks; NULL is of
no mount; nothing covers the caller's root; and a filesystem's root is
its own "..". -/
theorem boot_tab (g : Store) (lk : Nat → List Nat → Nat) (lt : Nat → List Nat) (L : List Nat) (root : Nat)
    (hT : Mtabd.Tab g) (hL : ∀ m, g "mcov" m ≠ 0 → m ∈ L) (hv0 : g "vmnt" 0 = 0)
    (hroot : ∀ m, g "mcov" m ≠ root)
    (hdd : ∀ m, g "mroot" m ≠ 0 → lk (g "mroot" m) Naming.DOTDOT = g "mroot" m) :
    Boot (Env.W ⟨g, lk, raOf g, cvOf g L, lt⟩) root := by
  have ra_root : ∀ x, raOf g x ≠ 0 → x ≠ 0 ∧ g "vmnt" x ≠ 0 ∧ g "mroot" (g "vmnt" x) = x := fun x hx => by
    unfold raOf at hx
    by_cases h : g "vmnt" x ≠ 0 ∧ g "mroot" (g "vmnt" x) = x
    · refine ⟨fun e => h.1 (by rw [e]; exact hv0), h.1, h.2⟩
    · simp [h] at hx
  have ra_eq : ∀ x, raOf g x ≠ 0 → raOf g x = g "vmnt" x := fun x hx => by
    obtain ⟨_, h1, h2⟩ := ra_root x hx
    unfold raOf; simp [h1, h2]
  have mcov0 : g "mcov" 0 = 0 := Classical.byContradiction fun h => hT.cr 0 h hT.z
  refine ⟨fun x hx => ?_, fun x r hx => ?_, fun x c hx => ?_, ?_, fun x hx hu _ => ?_⟩
  · have hx' : raOf g x ≠ 0 := by simpa [Env.W] using hx
    obtain ⟨x0, _, h2⟩ := ra_root x hx'
    have : cvOf g L x = 0 := Classical.byContradiction fun h => by
      obtain ⟨_, e⟩ := cvFind_mem g x L rfl h
      exact hT.flat _ (g "vmnt" x) (by rw [e]; exact x0) (by rw [h2, e])
    simp [Env.W, this]
  · have h1 : cvOf g L x ≠ 0 ∧ g "mroot" (cvOf g L x) ≠ 0 := by
      refine Classical.byContradiction fun h => ?_
      simp [Env.W, h] at hx
    have e : r = g "mroot" (cvOf g L x) := by
      simp only [Env.W, h1, ne_eq, not_false_eq_true, and_self, ite_true] at hx
      exact (Option.some.inj hx).symm
    have h2 := hT.rm _ h1.2
    have : raOf g r ≠ 0 := by
      rw [e]; unfold raOf; simp [h2, h1.1]
    simpa [Env.W] using this
  · have h1 : raOf g x ≠ 0 ∧ g "mcov" (raOf g x) ≠ 0 := by
      refine Classical.byContradiction fun h => ?_
      simp [Env.W, h] at hx
    have e : c = g "mcov" (raOf g x) := by
      simp only [Env.W, h1, ne_eq, not_false_eq_true, and_self, ite_true] at hx
      exact (Option.some.inj hx).symm
    have hc0 : c ≠ 0 := by rw [e]; exact h1.2
    have hcov := cvFind_covers g c L (hL _ h1.2) e.symm
    have hne : cvOf g L c ≠ 0 := fun h0 => hc0 (by rw [← hcov]; show g "mcov" (cvOf g L c) = 0; rw [h0]; exact mcov0)
    have hr' : g "mroot" (cvOf g L c) ≠ 0 := hT.cr _ (by show g "mcov" (cvFind g L c) ≠ 0; rw [hcov]; exact hc0)
    simp [Env.W, hne, hr']
  · have : cvOf g L root = 0 := Classical.byContradiction fun h => by
      obtain ⟨_, e⟩ := cvFind_mem g root L rfl h
      exact hroot _ e
    simp [Env.W, this]
  · have hx' : raOf g x ≠ 0 := by simpa [Env.W] using hx
    obtain ⟨x0, h1, h2⟩ := ra_root x hx'
    have := hdd (g "vmnt" x) (by rw [h2]; exact x0)
    rw [h2] at this
    simp [Env.W, this, x0]

/-- info: 'Files.Walk.boot_tab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms boot_tab

/-- The table as boot leaves it has files/mtabd_inv.lean's structure:
one record claimed and published, the root mount, which covers
nothing; every other record's words NULL. It is the state
files/mtabd.lean's program starts from in the kernel. -/
theorem tab_boot (g : Store) (M R : Nat) (hM : M ≠ 0) (hs : g "mstate" M ≠ 0) (hroot : g "mroot" M = R)
    (hRm : g "vmnt" R = M) (hz : ∀ m, m ≠ M → g "mroot" m = 0) (hc : ∀ m, g "mcov" m = 0) : Mtabd.Tab g where
  z := hz 0 (fun e => hM e.symm)
  dead := fun m hm => ⟨hz m (fun e => hs (e ▸ hm)), hc m⟩
  cr := fun m hm => absurd (hc m) hm
  rm := fun m hm => by
    have e : m = M := Classical.byContradiction fun h => hm (hz m h)
    rw [e, hroot]; exact hRm
  fl := fun m hm => absurd (hc m) hm
  uq := fun m1 _ _ hm => absurd (hc m1) hm
  flat := fun m _ hm => absurd (hc m) hm

variable {n : Nat}

/-- The walk's theorem over any table files/mtabd.lean's program can
make, for a walk during which the table does not change: whenever a
CPU's walk ends, `r` and `w` are what the path names in that table.
The table is the list `tab` of the pool's records with
files/mtabd_inv.lean's structure (`Mtabd.table`: of every state of
every run); nothing covers the caller's root; every root has no
parent in its filesystem. -/
theorem walk_arrives_tab (kids : Nat → List Nat) (tab : List Nat) (lt : Nat → List Nat) (s0 : Sys n) (k : Fin n)
    (text : List Nat)
    (hpc : (s0.cpu k).pc = 0)
    (hwl : (s0.cpu k).l "want_last" ≠ 0)
    (hS : Str s0.g ((s0.cpu k).l "path") text)
    (hl0 : s0.g "islnk" 0 = 0)
    (hlt : ∀ v, s0.g "islnk" v ≠ 0 → Str s0.g (s0.g "vlink" v) (lt v))
    (hX : ∀ j, j ≠ k → (s0.cpu j).l "ws" ≠ (s0.cpu k).l "ws")
    (htree : ∀ d, Ifs.Sib s0.g (s0.g "ichild" d) (kids d))
    (htab : Chain s0.g (s0.g "mounts" 0) tab) (hT : Mtabd.Tab s0.g)
    (hL : ∀ m, s0.g "mcov" m ≠ 0 → m ∈ tab) (hv0 : s0.g "vmnt" 0 = 0)
    (hroot : ∀ m, s0.g "mcov" m ≠ (s0.cpu k).l "root")
    (hpar : ∀ m, s0.g "mroot" m ≠ 0 → s0.g "iparent" (s0.g "mroot" m) = 0)
    {s : Sys n} (h : Reach prog s0 s) (hend : (s.cpu k).pc = 492) :
    ∃ A, Names (envOf s0.g kids tab lt).W ((s0.cpu k).l "root") ((s0.cpu k).l "start")
        (decide ((s0.cpu k).l "follow" ≠ 0)) text A ∧
      Arrived A (s.cpu k).l :=
  walk_arrives_names kids tab lt s0 k text hpc hwl hS hl0 hlt hX htree htab
    (boot_tab s0.g _ lt tab _ hT hL hv0 hroot (fun m hm => by simp [Ifs.lkOf, Naming.DOTDOT, hpar m hm])) h hend

/-- info: 'Files.Walk.walk_arrives_tab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms walk_arrives_tab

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
    {s : Sys n} (h : Reach prog s0 s) (hend : (s.cpu k).pc = 492) :
    ∃ A, Names (envOf s0.g kids [M] lt).W ((s0.cpu k).l "root") ((s0.cpu k).l "start")
        (decide ((s0.cpu k).l "follow" ≠ 0)) text A ∧
      Arrived A (s.cpu k).l :=
  walk_arrives_names kids [M] lt s0 k text hpc hwl hS hl0 hlt hX htree htab
    (boot_one s0.g _ lt M R _ htab hcov hroot hR0 hRm hv hr (by simp [Ifs.lkOf, Naming.DOTDOT, hpar])) h hend

/-- info: 'Files.Walk.walk_arrives_boot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms walk_arrives_boot

end Files.Walk
