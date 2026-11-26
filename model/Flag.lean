-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang

/-!
# model/Flag.lean

A program that never writes the interrupt flag never changes it: the
vocabulary of files/unmasked.lean's `*_unmasked` theorems (PLAN.md,
x-tmpfs-busy), here so that the adaptive lock's contract can ask it
of the bodies that stand behind it (concurrency/
adaptive_contract.lean, `Behind.unmasked`; PLAN.md, "x-seal-lock")
without importing the file layer. The names are in `Files.Unmasked`
as they were, so that no statement that cites them changed;
files/unmasked.lean has the page.

The interrupt flag is written by the primitives of `flagPrims`, the
names under which every module of the tree writes it. A program none
of whose instructions is one of them is `flagFree`, and along every
path of its own instructions the flag is what it was where the path
began (`never_masks`: `FlagRun` lets an instruction that does write
the flag leave it either way, so the theorem is not of a chosen
semantics of masking).
-/

set_option warningAsError true

namespace Files.Unmasked
open Model

/-- The primitives that write the interrupt flag, by every name a
module of the tree gives one. -/
def flagPrims : List String :=
  ["intr_off", "intr_on", "intr_disable", "intr_restore", "cli()", "sti()", "hlt()"]

/-- Whether an instruction writes the flag. -/
def writesFlag : Instr → Bool
  | .prim p => flagPrims.contains p
  | _ => false

/-- No instruction of the program writes the flag. -/
def flagFree (prog : List Instr) : Bool := prog.all fun i => !writesFlag i

/-- One instruction's effect on the flag (`true` is masked): one that
does not write it leaves it; one that does may leave it either way. -/
def FlagStep (prog : List Instr) (pc : Nat) (m m' : Bool) : Prop :=
  ∀ i, prog[pc]? = some i → writesFlag i = false → m' = m

/-- A path through the program's own instructions, by their pcs, and
the flag before and after it. -/
inductive FlagRun (prog : List Instr) : Bool → List Nat → Bool → Prop
  | done (m : Bool) : FlagRun prog m [] m
  | step {m m' m'' : Bool} {pc : Nat} {rest : List Nat} :
      pc < prog.length → FlagStep prog pc m m' → FlagRun prog m' rest m'' →
      FlagRun prog m (pc :: rest) m''

theorem flagFree_at {prog : List Instr} (h : flagFree prog = true) {pc : Nat} {i : Instr}
    (hi : prog[pc]? = some i) : writesFlag i = false := by
  have hall := List.all_eq_true.mp h i (List.mem_of_getElem? hi)
  simpa using hall

/-- **A program that never writes the flag never changes it**: along
every path of its instructions the flag ends as it began. From an
unmasked entry, unmasked at every instruction. -/
theorem never_masks {prog : List Instr} (h : flagFree prog = true) {m m' : Bool} {pcs : List Nat}
    (r : FlagRun prog m pcs m') : m' = m := by
  induction r with
  | done => rfl
  | step hlt hs _ ih =>
      obtain ⟨i, hi⟩ : ∃ i, _ = some i := List.getElem?_eq_some_iff.mpr ⟨hlt, rfl⟩ |> fun x => ⟨_, x⟩
      rw [ih, hs i hi (flagFree_at h hi)]

/-- The form the file side's theorems take: entered unmasked, the
program is unmasked after any path of its own instructions. -/
def Unmasked (prog : List Instr) : Prop :=
  ∀ (pcs : List Nat) (m' : Bool), FlagRun prog false pcs m' → m' = false

theorem unmasked_of_free {prog : List Instr} (h : flagFree prog = true) : Unmasked prog :=
  fun _ _ r => never_masks h r

end Files.Unmasked
