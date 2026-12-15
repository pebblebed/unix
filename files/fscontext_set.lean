-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fscontext

/-! The two emitted setters specialize the operation chosen at pc 133.
The selector is local to this CPU. The only instructions that read it
are the load and store under the context lock. At every instruction
of the body the specialized and indexed versions have identical
effects, for any store (including interference from other CPUs). -/

set_option warningAsError true
namespace Files.Fsc
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

def rootSetter := compile (setRoot absAcquire absRelease) 0
def cwdSetter := compile (setCwd absAcquire absRelease) 0

theorem setter_window :
    (progA.drop 137).take 18 = compile (setDir selected absAcquire absRelease) 137 := by
  rw [progA_eq]
  rfl

theorem setter_effect (g : Store) (c : Cpu) (choice base : Nat) (slot : Ref)
    (h : slot.name = "slot") (he : slot.eval c = selected.eval c) :
    (compile (setDir slot absAcquire absRelease) base).map (execInstr g c choice) =
    (compile (setDir selected absAcquire absRelease) base).map (execInstr g c choice) := by
  have hl : execInstr g c choice (.load "f" slot) = execInstr g c choice (.load "f" selected) := by
    simp only [execInstr, h, he]; rfl
  have hs : execInstr g c choice (.store slot (v "nv")) =
      execInstr g c choice (.store selected (v "nv")) := by
    simp only [execInstr, h, he]; rfl
  simp only [setDir, seqs, compile, compileAt, List.map_append, List.map_cons, List.map_nil, hl, hs]
  rfl

theorem rootSetter_effect (g : Store) (c : Cpu) (choice : Nat) (h : c.l "op" = 8) :
    rootSetter.map (execInstr g c choice) =
    (compile (setDir selected absAcquire absRelease) 0).map (execInstr g c choice) := by
  apply setter_effect g c choice 0 (slotOf (v "fc") 0) rfl
  change c.l "fc" * 2 + 0 = c.l "fc" * 2 + (c.l "op" - 8)
  rw [h]

theorem cwdSetter_effect (g : Store) (c : Cpu) (choice : Nat) (h : c.l "op" = 9) :
    cwdSetter.map (execInstr g c choice) =
    (compile (setDir selected absAcquire absRelease) 0).map (execInstr g c choice) := by
  apply setter_effect g c choice 0 (slotOf (v "fc") 1) rfl
  change c.l "fc" * 2 + 1 = c.l "fc" * 2 + (c.l "op" - 8)
  rw [h]

end Files.Fsc
