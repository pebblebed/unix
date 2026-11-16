-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fdg_w1
import files.fdg_w2
import files.fdg_w3
import files.fdg_w4
import files.fdg_w5
import files.fdg_w6
import files.fdg_w7
import files.fdg_w8
import files.fdg_w9
import files.fdg_w10
import files.fdg_w11
import files.fdg_w12
import files.fdg_w13
import files.fdg_w14

/-!
# files/fdg_inv.lean

The step theorem over files/fdg.lean's invariant, assembled from its
windows (files/fdg_w1.lean to fdg_w14.lean), lifted to every state
the logical program reaches (`inv_reach`), and the theorems read off
it. The logical program (`progA`) is the table that grows with its
slots as the table's own words and the specification's lock; what is
proved here is of it, and of the C's words only once the simulation
of the physical program onto it and the lock's real bodies are proved
(PLAN.md, c26: what is left).

The family's theorems, of this program: `open_file_count`,
`table_count`, `reserved_empty`, `reserved_count`, as in
files/fd_inv.lean but over `progA`. The table's size and its
storage: `beyond_size_empty`, `shared_sized`. The storages:
`hand_alone`, `hand_private`, `hand_out`, `storage_one_table`,
`storage_out`. The growth: `growth_keeps` (no step of a growth
writes a slot, a flag or a mark of any table) and `growth_copied`
(at the store that publishes it, the new storage holds the table's
slots, flags and marks below the old size and nothing above).
-/

set_option warningAsError true

namespace Files.Fdg
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat}

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step progA s k v) := by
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
  by_cases h23 : (s.cpu k).pc < 720
  · exact inv_step_w23 s k v h (by omega) h23
  by_cases h24 : (s.cpu k).pc < 750
  · exact inv_step_w24 s k v h (by omega) h24
  by_cases h25 : (s.cpu k).pc < 780
  · exact inv_step_w25 s k v h (by omega) h25
  by_cases h26 : (s.cpu k).pc < 810
  · exact inv_step_w26 s k v h (by omega) h26
  by_cases h27 : (s.cpu k).pc < 840
  · exact inv_step_w27 s k v h (by omega) h27
  by_cases h28 : (s.cpu k).pc < 870
  · exact inv_step_w28 s k v h (by omega) h28
  by_cases h29 : (s.cpu k).pc < 900
  · exact inv_step_w29 s k v h (by omega) h29
  by_cases h30 : (s.cpu k).pc < 930
  · exact inv_step_w30 s k v h (by omega) h30
  by_cases h31 : (s.cpu k).pc < 960
  · exact inv_step_w31 s k v h (by omega) h31
  by_cases h32 : (s.cpu k).pc < 990
  · exact inv_step_w32 s k v h (by omega) h32
  by_cases h33 : (s.cpu k).pc < 1020
  · exact inv_step_w33 s k v h (by omega) h33
  by_cases h34 : (s.cpu k).pc < 1050
  · exact inv_step_w34 s k v h (by omega) h34
  by_cases h35 : (s.cpu k).pc < 1080
  · exact inv_step_w35 s k v h (by omega) h35
  by_cases h36 : (s.cpu k).pc < 1110
  · exact inv_step_w36 s k v h (by omega) h36
  by_cases h37 : (s.cpu k).pc < 1140
  · exact inv_step_w37 s k v h (by omega) h37
  by_cases h38 : (s.cpu k).pc < 1170
  · exact inv_step_w38 s k v h (by omega) h38
  by_cases h39 : (s.cpu k).pc < 1200
  · exact inv_step_w39 s k v h (by omega) h39
  by_cases h40 : (s.cpu k).pc < 1230
  · exact inv_step_w40 s k v h (by omega) h40
  · exact inv_step_w41 s k v h (by omega)

theorem inv_reach {s : Sys n} (h : Reach progA (init n) s) : Inv s :=
  Reach.inv inv_init (fun s k v hs => inv_step s k v hs) h

/-! ## The counts and the reserved slots -/

/-- A file's count is the slots naming it and the references held. -/
theorem open_file_count {s : Sys n} (h : Reach progA (init n) s) (x : Nat) (hx : 1 ≤ x) :
    s.g "fcnt" x = countBelow s.g "slot" x SB + cpuSum s.cpu (fun c => (heldF c).count x) :=
  (inv_reach h).fcount x hx

/-- A table's count is the shares held, and the one in the mailbox. -/
theorem table_count {s : Sys n} (h : Reach progA (init n) s) (t : Nat) (ht : 1 ≤ t) :
    s.g "refs" t = (if s.g "box" 0 = t then 1 else 0) + cpuSum s.cpu (fun c => (heldT c).count t) :=
  (inv_reach h).tcount t ht

/-- A reserved slot names no file. -/
theorem reserved_empty {s : Sys n} (h : Reach progA (init n) s) (a : Nat) (hr : s.g "resv" a ≠ 0) :
    s.g "slot" a = 0 :=
  (inv_reach h).rempty a hr

/-- A slot's mark is the number of CPUs holding it reserved, at most
one. -/
theorem reserved_count {s : Sys n} (h : Reach progA (init n) s) (a : Nat) :
    s.g "resv" a = cpuSum s.cpu (fun c => (heldR c).count a) ∧ s.g "resv" a ≤ 1 :=
  ⟨(inv_reach h).rcount a, (inv_reach h).rone a⟩

/-! ## The size and the storage -/

/-- A slot from the table's size up names no file and is nobody's:
a descriptor at or beyond the size is not open, and a growth has only
the slots below the old size to carry. -/
theorem beyond_size_empty {s : Sys n} (h : Reach progA (init n) s) (t j : Nat) (hc : s.g "cap" t ≤ j)
    (hj : j < 1024) : s.g "slot" (t * 1024 + j) = 0 ∧ s.g "resv" (t * 1024 + j) = 0 :=
  (inv_reach h).capZ t j hc hj

/-- A table with a share has one of the two sizes and a storage. -/
theorem shared_sized {s : Sys n} (h : Reach progA (init n) s) (t : Nat) (ht : 1 ≤ t)
    (hr : 1 ≤ s.g "refs" t) : (s.g "cap" t = 64 ∨ s.g "cap" t = 1024) ∧ s.g "stor" t ≠ 0 :=
  (inv_reach h).tinit t ht hr

/-- A storage in a CPU's hand (fresh from the allocator, replaced by
its growth, or taken out of the table it is freeing) is in no other
CPU's hand: the free at the end of each is of a storage nobody else
frees. -/
theorem hand_alone {s : Sys n} (h : Reach progA (init n) s) {c c' : Fin n} (hne : c ≠ c') (x : Nat)
    (hc : sown (s.cpu c) x) : ¬ sown (s.cpu c') x :=
  fun hc' => (inv_reach h).sexcl c c' x hne hc hc'

/-- A storage in a CPU's hand is no table's: the old storage a growth
frees is not one a section can load. -/
theorem hand_private {s : Sys n} (h : Reach progA (init n) s) (c : Fin n) (x t : Nat)
    (hc : sown (s.cpu c) x) : s.g "stor" t ≠ x :=
  (inv_reach h).spriv c x t hc

/-- A storage in a CPU's hand is out: it is freed once. -/
theorem hand_out {s : Sys n} (h : Reach progA (init n) s) (c : Fin n) (x : Nat)
    (hc : sown (s.cpu c) x) : s.g "slive" x = 1 :=
  (inv_reach h).sown_live c hc

/-- No two tables have one storage. -/
theorem storage_one_table {s : Sys n} (h : Reach progA (init n) s) {t t' : Nat} (hne : t ≠ t')
    (h0 : s.g "stor" t ≠ 0) : s.g "stor" t ≠ s.g "stor" t' :=
  (inv_reach h).sinj t t' hne h0

/-- A table's storage is out: no table's slots are in a freed one. -/
theorem storage_out {s : Sys n} (h : Reach progA (init n) s) (t : Nat) (h0 : s.g "stor" t ≠ 0) :
    s.g "slive" (s.g "stor" t) = 1 :=
  (inv_reach h).storL t h0

/-! ## The growth -/

/-- The pcs of the seven growths (install's, dup2's, the two
reserves', and the three of the calls' joined rounds). -/
def growPc (p : Nat) : Bool :=
  (decide (198 ≤ p) && decide (p ≤ 234)) ||
  (decide (340 ≤ p) && decide (p ≤ 376)) ||
  (decide (492 ≤ p) && decide (p ≤ 528)) ||
  (decide (566 ≤ p) && decide (p ≤ 602)) ||
  (decide (812 ≤ p) && decide (p ≤ 848)) ||
  (decide (980 ≤ p) && decide (p ≤ 1016)) ||
  (decide (1052 ≤ p) && decide (p ≤ 1088))

/-- An instruction that writes no slot, flag or mark. -/
def keepsEntries (ins : Instr) : Bool :=
  match ins.wref? with
  | none => true
  | some r => r.name != "slot" && r.name != "cloex" && r.name != "resv"

theorem grow_text :
    (List.range 1235).all (fun p => !growPc p || (match progAL[p]? with
      | some ins => keepsEntries ins
      | none => true)) = true := by decide +kernel

/-- **A growth moves nothing.** No step of a CPU inside a growth
writes a slot, a close-on-exec flag or a reserved mark of any table:
every entry and every reservation is where it was, in the same slot
of the same table, before the growth, during it and after it. (In
the logical program a table's slots are its own words; that the C's
slots, which are its storage's, are these through the table's storage
and size is the simulation owed.) -/
theorem growth_keeps (s : Sys n) (k : Fin n) (v : Nat) (hg : growPc (s.cpu k).pc = true) {w : String}
    (hw : w = "slot" ∨ w = "cloex" ∨ w = "resv") (x : Nat) : (step progA s k v).g w x = s.g w x := by
  cases hi : progA[(s.cpu k).pc]? with
  | none => simp only [step, hi]
  | some ins =>
    refine step_g_frame progA s k v hi (fun r hr hc => ?_)
    have hlt : (s.cpu k).pc < 1235 := by
      simp only [growPc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg; omega
    have ht := List.all_eq_true.1 grow_text _ (List.mem_range.2 hlt)
    rw [progA_eq] at hi
    simp only [hg, hi, Bool.not_true, Bool.false_or, keepsEntries, hr, Bool.and_eq_true, bne_iff_ne] at ht
    obtain ⟨e, -⟩ := hc
    rcases hw with e' | e' | e' <;> (rw [e'] at e; simp [← e] at ht)

/-- **What a growth publishes.** At the store that makes the new
storage the table's, the new storage holds, slot for slot, every
file, flag and mark of the table below the old size, and nothing from
there up; the table is at the small size; the new storage is out and
in this CPU's hand alone, no table's yet. -/
theorem growth_copied {s : Sys n} (h : Reach progA (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = 225 ∨ (s.cpu c).pc = 367 ∨ (s.cpu c).pc = 519 ∨ (s.cpu c).pc = 593 ∨ (s.cpu c).pc = 839 ∨ (s.cpu c).pc = 1007 ∨ (s.cpu c).pc = 1079) :
    (∀ x, x < 64 →
      s.g "pslot" ((s.cpu c).l "ns" * 1024 + x) = s.g "slot" ((s.cpu c).l "fdt" * 1024 + x) ∧
      s.g "pclx" ((s.cpu c).l "ns" * 1024 + x) = s.g "cloex" ((s.cpu c).l "fdt" * 1024 + x) ∧
      s.g "prsv" ((s.cpu c).l "ns" * 1024 + x) = s.g "resv" ((s.cpu c).l "fdt" * 1024 + x)) ∧
    (∀ x, 64 ≤ x → x < 1024 →
      s.g "pslot" ((s.cpu c).l "ns" * 1024 + x) = 0 ∧ s.g "pclx" ((s.cpu c).l "ns" * 1024 + x) = 0 ∧
      s.g "prsv" ((s.cpu c).l "ns" * 1024 + x) = 0) ∧
    s.g "cap" ((s.cpu c).l "fdt") = 64 ∧ s.g "slive" ((s.cpu c).l "ns") = 1 ∧
    ∀ t, s.g "stor" t ≠ (s.cpu c).l "ns" := by
  have hi := inv_reach h
  rcases hp with hp | hp | hp | hp | hp | hp | hp <;>
  · have hj := (hi.loc c).gJ3 (by simp [hp])
    have hnz := (hi.loc c).nsNZ (by simp [hp])
    have hso : sown (s.cpu c) ((s.cpu c).l "ns") := ⟨hnz, Or.inl ⟨by simp [sownN, hp], rfl⟩⟩
    exact ⟨fun x hx => (hi.glob c).cAll (by simp [hp]) x (by omega), (hi.glob c).cHi (by simp [cpyWin, hp]),
      (hi.glob c).gCap (by simp [hp]), hi.sown_live c hso, fun t => hi.spriv c _ t hso⟩

/-- info: 'Files.Fdg.inv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inv_reach
/-- info: 'Files.Fdg.growth_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms growth_keeps
/-- info: 'Files.Fdg.growth_copied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms growth_copied
/-- info: 'Files.Fdg.hand_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hand_alone

end Files.Fdg
