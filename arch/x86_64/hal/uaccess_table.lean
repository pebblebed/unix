-- Copyright 2026 Pebblebed Management Company, LLC.
import arch.x86_64.hal.uaccess

/-!
# arch/x86_64/hal/uaccess_table.lean

The fix-up table is complete: a theorem over the list of sites.
uaccess_gen.lean imports this file, so hal/uaccess_site.S is printed
only from an image whose table is complete. hal/uaccess.lean proves
a copy safe given that its routine's site is landed (`Routine.fix`);
this file says where that comes from, of any image, and checks it
of `image`.

## The statement

A user-access site is an instruction that addresses memory through
a pointer register: of this machine's instructions, REP MOVSB alone
(`sitesOf` lists their pcs, in order). `Complete I` is the table
read against the code:

* `sites`: the table's first column is `sitesOf I.code`, entry for
  entry: every such instruction is listed, nothing else is, and
  none twice;
* `own`: each entry's landing is the instruction after its site.

## What follows from it

* `touch_is_site`: a step that reads or writes through a pointer,
  whether it moves a byte or faults, is at a listed site. So every
  instruction that can fault on a user address is listed (root
  INVARIANTS.md, "User-access site": no other kernel instruction
  touches user memory).
* `Complete.lands`: a page fault on a user address at a site
  continues at that site's own landing, `pc + 1`: the next
  instruction of the same routine, the one a completed copy falls
  through to, so the landing reads the registers its own site left
  and both ways out of the site take one path to the return
  (uaccess.lean's `copy_returns` is that path's theorem).
* `Complete.only`: nothing else is landed. If `fixup` answers, CR2
  was below USER_TOP, rip was a site, and the answer is `pc + 1`;
  `trap_fatal`: a fault of another kind, on a kernel address, or at
  an instruction that is not a site is a panic (root INVARIANTS.md,
  "Kernel-mode faults": fatal unless at a user-access site; a fault
  on the kernel half fatal everywhere).
* `fault_at_site`: so a step that landed a fault was at a site, on
  a user address, and went to `pc + 1`.
* `image_complete`: the table of `image`, which is the table
  hal/uaccess_site.S carries, is complete; `image_sites`: its sites
  are the two raw copies';
  `Complete.routine`: the eight instructions of a raw copy in a
  complete image are a `Routine`, which is how `routine_in` and
  `routine_out` hold of any complete image with that code, not of
  this table's two lines only (`image_routines`).

## What is read, not proved

The assembly is the model's program by construction: `image` is
what uaccess_gen.lean prints, code and table, and `make check` holds
the checked-in file to it. Read: the printer's seven mnemonics and
its labels; that boot/kernel.ld gathers `.uaccess_fixup` whole and
alone between `uaccess_fixup_start` and `uaccess_fixup_end` and no
other file adds to the section; and that `uaccess_fixup`
(hal/user.c) walks it as `fixup` does. That no
instruction elsewhere in the kernel addresses user memory: the
theorem is of this machine's instructions, and the kernel's other
code reaches user memory only by calling `uaccess_copy_in` and
`uaccess_copy_out` (the dispatcher's `calls_eq` and `prims_eq`,
syscall/dispatch.lean, for the emitted callers; inspection for the
trusted ones). A site added to `image` without its table entry
fails `image_complete`, and with it the generator's build.
-/

set_option warningAsError true

namespace Arch.Uaccess

/-! ## Sites -/

/-- The pcs of the instructions that address memory through a
pointer register, in order. -/
def sitesOf (code : List Instr) : List Nat :=
  (List.range code.length).filter fun pc => decide (code[pc]? = some .repMovsb)

theorem mem_sitesOf {code : List Instr} {pc : Nat} :
    pc ∈ sitesOf code ↔ code[pc]? = some .repMovsb := by
  simp only [sitesOf, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨(List.getElem?_eq_some_iff.1 h).1, h⟩

/-- The table read against the code. -/
structure Complete (I : Image) : Prop where
  sites : I.table.map (·.1) = sitesOf I.code
  own : ∀ e ∈ I.table, e.2 = e.1 + 1

/-! ## Every instruction that can fault on a user address is listed -/

/-- A step that tried memory through a pointer was at a listed site. -/
theorem touch_is_site {E : Env} {I : Image} {m m' : Machine} (C : Complete I)
    (hs : Step E I m m') (ht : m'.rd ≠ m.rd ∨ m'.wr ≠ m.wr) : m.pc ∈ I.table.map (·.1) := by
  cases hs with
  | byte _ hc _ _ _ | rfault _ hc _ _ _ | wfault _ hc _ _ _ =>
    rw [C.sites]
    exact mem_sitesOf.2 hc
  | mov | jn | stac | clac | rax | ret | done =>
    rcases ht with h | h <;> exact absurd rfl h

/-! ## A listed site's landing is its own -/

/-- A page fault on a user address at a site continues at the
instruction after the site. -/
theorem Complete.lands {I : Image} {pc cr2 : Nat} (C : Complete I)
    (hc : I.code[pc]? = some .repMovsb) (h : cr2 < USER_TOP) :
    fixup I.table cr2 pc = some (pc + 1) := by
  have hm : pc ∈ I.table.map (·.1) := by rw [C.sites]; exact mem_sitesOf.2 hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
  have hn : ¬ USER_TOP ≤ cr2 := by omega
  unfold fixup
  rw [ifN hn]
  cases hf : I.table.find? (fun e' => e'.1 == e.1) with
  | none =>
    have := List.find?_eq_none.1 hf e he
    simp at this
  | some e' =>
    have h1 : e'.1 = e.1 := by simpa using List.find?_some hf
    show some e'.2 = some (e.1 + 1)
    rw [C.own e' (List.mem_of_find?_eq_some hf), h1]

/-- `fixup` lands nothing else: an answer means a user address, a
site, and that site's own landing. -/
theorem Complete.only {I : Image} {pc cr2 l : Nat} (C : Complete I)
    (h : fixup I.table cr2 pc = some l) :
    cr2 < USER_TOP ∧ I.code[pc]? = some .repMovsb ∧ l = pc + 1 := by
  unfold fixup at h
  by_cases hn : USER_TOP ≤ cr2
  · rw [ifP hn] at h; cases h
  · rw [ifN hn] at h
    cases hf : I.table.find? (fun e => e.1 == pc) with
    | none => rw [hf] at h; cases h
    | some e =>
      rw [hf] at h
      have h1 : e.1 = pc := by simpa using List.find?_some hf
      have h2 := List.mem_of_find?_eq_some hf
      have h3 : e.2 = l := by simpa using h
      refine ⟨by omega, ?_, ?_⟩
      · apply mem_sitesOf.1
        rw [← C.sites, ← h1]
        exact List.mem_map.2 ⟨e, h2, rfl⟩
      · rw [← h3, C.own e h2, h1]

/-- Any other fault is the kernel's end: not a page fault, or on an
address at or above USER_TOP, or at an instruction that is no site. -/
theorem trap_fatal {I : Image} {o : Out} {cr2 : Nat} {m : Machine} (C : Complete I)
    (h : o ≠ .pf ∨ USER_TOP ≤ cr2 ∨ I.code[m.pc]? ≠ some .repMovsb) :
    (trap I o cr2 m).st = .panicked := by
  cases o with
  | ok => rfl
  | gp => rfl
  | pf =>
    simp only [trap]
    cases hf : fixup I.table cr2 m.pc with
    | none => rfl
    | some l =>
      obtain ⟨h1, h2, _⟩ := C.only hf
      rcases h with h | h | h
      · exact absurd rfl h
      · omega
      · exact absurd h2 h

/-- A trap that landed: a page fault the table answered. -/
theorem trap_landed {I : Image} {o : Out} {cr2 : Nat} {m : Machine}
    (h : (trap I o cr2 m).faults ≠ m.faults) :
    ∃ l, fixup I.table cr2 m.pc = some l ∧
      trap I o cr2 m = { m with pc := l, faults := cr2 :: m.faults } := by
  cases o with
  | ok => exact absurd rfl h
  | gp => exact absurd rfl h
  | pf =>
    simp only [trap] at h ⊢
    cases hf : fixup I.table cr2 m.pc with
    | none => rw [hf] at h; exact absurd rfl h
    | some l => exact ⟨l, rfl, rfl⟩

/-- A step that landed a fault was at a site, on a user address, and
continues at the instruction after the site with the fault recorded. -/
theorem fault_at_site {E : Env} {I : Image} {m m' : Machine} (C : Complete I)
    (hs : Step E I m m') (hf : m'.faults ≠ m.faults) :
    I.code[m.pc]? = some .repMovsb ∧ m'.pc = m.pc + 1 ∧
    ∃ a, a < USER_TOP ∧ m'.faults = a :: m.faults := by
  cases hs with
  | rfault _ hc _ _ _ =>
    obtain ⟨l, h1, h2⟩ := trap_landed hf
    obtain ⟨h3, _, h5⟩ := C.only h1
    rw [h2]
    exact ⟨hc, h5, _, h3, rfl⟩
  | wfault _ hc _ _ _ =>
    obtain ⟨l, h1, h2⟩ := trap_landed hf
    obtain ⟨h3, _, h5⟩ := C.only h1
    rw [h2]
    exact ⟨hc, h5, _, h3, rfl⟩
  | mov | jn | stac | clac | rax | ret | done | byte => exact absurd rfl hf

/-! ## The image's table -/

/-- The sites of the image: the two raw copies' REP MOVSBs. -/
theorem image_sites : sitesOf image.code = [copyIn + 3, copyOut + 3] := by decide

/-- The image's `.uaccess_fixup` is complete. -/
theorem image_complete : Complete image where
  sites := by decide
  own := by decide

/-- A raw copy's eight instructions in a complete image are a
routine: its site is landed because the table is complete. -/
theorem Complete.routine {I : Image} {b : Nat} (C : Complete I)
    (i0 : I.code[b]? = some .movRcxRdx) (i1 : I.code[b + 1]? = some (.jnsmap (b + 3)))
    (i2 : I.code[b + 2]? = some .stac) (i3 : I.code[b + 3]? = some .repMovsb)
    (i4 : I.code[b + 4]? = some (.jnsmap (b + 6))) (i5 : I.code[b + 5]? = some .clac)
    (i6 : I.code[b + 6]? = some .movRaxRcx) (i7 : I.code[b + 7]? = some .ret) : Routine I b :=
  ⟨i0, i1, i2, i3, i4, i5, i6, i7, fun _ h => C.lands i3 h⟩

/-- Every site of the image is the site of a routine: the two raw
copies, each landed by completeness. -/
theorem image_routines :
    ∀ s ∈ sitesOf image.code, ∃ b, s = b + 3 ∧ Routine image b := by
  intro s hs
  rw [image_sites] at hs
  rcases List.mem_cons.1 hs with rfl | hs
  · exact ⟨copyIn, rfl, image_complete.routine rfl rfl rfl rfl rfl rfl rfl rfl⟩
  · rcases List.mem_cons.1 hs with rfl | hs
    · exact ⟨copyOut, rfl, image_complete.routine rfl rfl rfl rfl rfl rfl rfl rfl⟩
    · cases hs

/-- info: 'Arch.Uaccess.image_complete' depends on axioms: [propext] -/
#guard_msgs in #print axioms image_complete
/-- info: 'Arch.Uaccess.fault_at_site' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fault_at_site
/-- info: 'Arch.Uaccess.image_routines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms image_routines

end Arch.Uaccess
