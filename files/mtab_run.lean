-- Copyright 2026 Pebblebed Management Company, LLC.
import files.mtab
import files.path_run

/-!
# files/mtab_run.lean

files/mtab.lean's two readers once more, as runs of one CPU alone
(files/path_run.lean's `run`): the form files/alone.lean carries into
a program many CPUs run, which is how files/walk_inv.lean has them in
the walk. `rooted_run` and `covering_run` say what files/mtab.lean's
triples say: the answer is `raOf`, `cvOf`; memory is as it was; no
local but the reader's own is changed.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Mtab
open Model Files.Path

def rootedP : List Instr := compile rootedS 0
def rootedL : List Instr :=
  [ .load "m" { name := "vmnt", idx := some (.var "dir") },
    .br (.ne (.var "m") (.sym "NULL" 0)) 7,
    .load "x" { name := "mroot", idx := some (.var "m") },
    .br (.ne (.var "x") (.var "dir")) 6,
    .assign "m" (.sym "NULL" 0),
    .jmp 6,
    .jmp 7 ]
theorem rootedP_eq : rootedP = rootedL := by decide

def coveringP : List Instr := compile coveringS 0
def coveringL : List Instr :=
  [ .assign "c" (.sym "NULL" 0),
    .load "m" { name := "mounts", idx := none },
    .br (.ne (.var "m") (.sym "NULL" 0)) 5,
    .load "c" { name := "mcov", idx := some (.var "m") },
    .jmp 5,
    .br (.and (.ne (.var "m") (.sym "NULL" 0)) (.ne (.var "c") (.var "v"))) 11,
    .load "m" { name := "mnext", idx := some (.var "m") },
    .br (.ne (.var "m") (.sym "NULL" 0)) 10,
    .load "c" { name := "mcov", idx := some (.var "m") },
    .jmp 10,
    .jmp 5 ]
theorem coveringP_eq : coveringP = coveringL := by decide

/-- `mount_rooted_at`, alone. -/
theorem rooted_run (g : Store) (c : Cpu) (hpc : c.pc = 0) :
    (run rootedL 7 (g, c, [])).1 = g ∧ (run rootedL 7 (g, c, [])).2.1.pc = 7 ∧
    (run rootedL 7 (g, c, [])).2.1.l "m" = raOf g (c.l "dir") ∧
    (∀ x, x ≠ "m" → x ≠ "x" → (run rootedL 7 (g, c, [])).2.1.l x = c.l x) := by
  by_cases h1 : g "vmnt" (c.l "dir") = 0
  · runs [rootedL, hpc, raOf, h1]
    intro x hx _; simp [hx]
  · by_cases h2 : g "mroot" (g "vmnt" (c.l "dir")) = c.l "dir"
    · runs [rootedL, hpc, raOf, h1, h2]
      intro x hx hx'; simp [hx, hx']
    · runs [rootedL, hpc, raOf, h1, h2]
      intro x hx hx'; simp [hx, hx']

/-- The search, from its test. -/
theorem search_run (g : Store) :
    ∀ (L : List Nat) (c : Cpu) (t : List Nat), c.pc = 5 → Chain g (c.l "m") L →
      (c.l "m" ≠ 0 → c.l "c" = g "mcov" (c.l "m")) →
      ∃ k c' t', run coveringL k (g, c, t) = (g, c', t') ∧ c'.pc = 11 ∧
        c'.l "m" = cvFind g L (c.l "v") ∧ (∀ x, x ≠ "m" → x ≠ "c" → c'.l x = c.l x)
  | [], c, t, hpc, hc, _ => by
    have hm : c.l "m" = 0 := hc
    refine ⟨1, { c with pc := 11 }, t, ?_, rfl, by simp [hm, cvFind], fun _ _ _ => rfl⟩
    runs [coveringL, hpc, hm]
  | x :: L, c, t, hpc, hc, hcv => by
    obtain ⟨hm, hx, hn⟩ := hc
    have hcx : c.l "c" = g "mcov" x := by rw [← hm]; exact hcv (by rw [hm]; exact hx)
    by_cases hw : g "mcov" x = c.l "v"
    · refine ⟨1, { c with pc := 11 }, t, ?_, rfl, by simp [hm, cvFind, hw], fun _ _ _ => rfl⟩
      runs [coveringL, hpc, hm, hx, hcx, hw]
    · by_cases h0 : g "mnext" x = 0
      · let c1 : Cpu := { pc := 5, id := c.id, l := upd c.l "m" 0 }
        have e : run coveringL 4 (g, c, t) = (g, c1, t) := by
          runs [coveringL, hpc, hm, hx, hcx, hw, h0, c1]
        obtain ⟨k, c', t', hr, h1, h2, h3⟩ := search_run g L c1 t rfl
          (by simpa [c1, upd_apply, h0] using hn) (by simp [c1, upd_apply])
        refine ⟨4 + k, c', t', by rw [run_add, e]; exact hr, h1, ?_, fun y hy hy' => ?_⟩
        · rw [h2]; simp [c1, upd_apply, cvFind, hw]
        · rw [h3 y hy hy']; simp [c1, upd_apply, hy]
      · let c1 : Cpu := { pc := 5, id := c.id,
                          l := upd (upd c.l "m" (g "mnext" x)) "c" (g "mcov" (g "mnext" x)) }
        have e : run coveringL 6 (g, c, t) = (g, c1, t) := by
          runs [coveringL, hpc, hm, hx, hcx, hw, h0, c1]
        obtain ⟨k, c', t', hr, h1, h2, h3⟩ := search_run g L c1 t rfl
          (by simpa [c1, upd_apply] using hn) (by simp [c1, upd_apply])
        refine ⟨6 + k, c', t', by rw [run_add, e]; exact hr, h1, ?_, fun y hy hy' => ?_⟩
        · rw [h2]; simp [c1, upd_apply, cvFind, hw]
        · rw [h3 y hy hy']; simp [c1, upd_apply, hy, hy']

/-- `mount_covering`, alone, over a table that is a list. -/
theorem covering_run (g : Store) (c : Cpu) (hpc : c.pc = 0) (L : List Nat)
    (hL : Chain g (g "mounts" 0) L) :
    ∃ k c' t', run coveringL k (g, c, []) = (g, c', t') ∧ c'.pc = 11 ∧
      c'.l "m" = cvOf g L (c.l "v") ∧ (∀ x, x ≠ "m" → x ≠ "c" → c'.l x = c.l x) := by
  by_cases h0 : g "mounts" 0 = 0
  · let c1 : Cpu := { pc := 5, id := c.id, l := upd (upd c.l "c" 0) "m" 0 }
    have e : run coveringL 3 (g, c, []) = (g, c1, []) := by
      runs [coveringL, hpc, h0, c1]
    obtain ⟨k, c', t', hr, h1, h2, h3⟩ := search_run g L c1 [] rfl
      (by simpa [c1, upd_apply, h0] using hL) (by simp [c1, upd_apply])
    refine ⟨3 + k, c', t', by rw [run_add, e]; exact hr, h1, ?_, fun y hy hy' => ?_⟩
    · rw [h2]; simp [c1, upd_apply, cvOf]
    · rw [h3 y hy hy']; simp [c1, upd_apply, hy, hy']
  · let c1 : Cpu := { pc := 5, id := c.id,
                      l := upd (upd c.l "c" (g "mcov" (g "mounts" 0))) "m" (g "mounts" 0) }
    have e : run coveringL 5 (g, c, []) = (g, c1, []) := by
      runs [coveringL, hpc, h0, c1]
      funext y; by_cases hy : y = "m" <;> by_cases hy' : y = "c" <;> simp [upd_apply, hy, hy']
    obtain ⟨k, c', t', hr, h1, h2, h3⟩ := search_run g L c1 [] rfl
      (by simpa [c1, upd_apply] using hL) (by simp [c1, upd_apply])
    refine ⟨5 + k, c', t', by rw [run_add, e]; exact hr, h1, ?_, fun y hy hy' => ?_⟩
    · rw [h2]; simp [c1, upd_apply, cvOf]
    · rw [h3 y hy hy']; simp [c1, upd_apply, hy, hy']

end Files.Mtab
