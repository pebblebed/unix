-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fdg

/-!
# files/fdg_lem.lean

The lemmas of files/fdg.lean's step theorem (PLAN.md, c26): what another
CPU's step leaves of a CPU's clauses (`GlobOK.frame`, with the stake in
a table and the storage in hand read off the pc), a step assembled
(`Inv.step_gen` and what a step must leave of the storages' clauses,
`SOK`), and the steps by the word they write. Those a table of one fixed
size has too, with the size and storage: a store to a slot or a mark is
below the size (`capZ`); and new, the storages' steps: a storage taken
from the allocator, a word of a storage in hand, a table's size, a
table's storage (made, replaced by a growth, taken out by the last put),
a storage freed.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Fdg
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec
variable {n : Nat}

/-! ## The frame: what another CPU's step leaves alone -/

theorem rd_slot {c : Cpu} {t j : Nat} (hs : stake c t) (hj : j < 1024) : readsAt c "slot" (t * 1024 + j) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, t, hs, by omega, by omega⟩))
theorem rd_resv {c : Cpu} {t j : Nat} (hs : stake c t) (hj : j < 1024) : readsAt c "resv" (t * 1024 + j) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, t, hs, by omega, by omega⟩)))))
theorem rd_clx {c : Cpu} {t j : Nat} (hs : stake c t) (hj : j < 1024) : readsAt c "cloex" (t * 1024 + j) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, t, hs, by omega, by omega⟩))))))
theorem rd_cap {c : Cpu} {t : Nat} (hs : stake c t) : readsAt c "cap" t :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hs⟩)))))))
theorem rd_stor {c : Cpu} {t : Nat} (hs : stake c t) : readsAt c "stor" t :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hs⟩))))))))
theorem rd_slive {c : Cpu} {x : Nat} (hs : sown c x) : readsAt c "slive" x :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hs⟩)))))))))
theorem rd_pslot {c : Cpu} {x j : Nat} (hs : sreads c x) (hj : j < 1024) : readsAt c "pslot" (x * 1024 + j) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨Or.inl rfl, x, hs, by omega, by omega⟩)))))))))
theorem rd_pclx {c : Cpu} {x j : Nat} (hs : sreads c x) (hj : j < 1024) : readsAt c "pclx" (x * 1024 + j) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨Or.inr (Or.inl rfl), x, hs, by omega, by omega⟩)))))))))
theorem rd_prsv {c : Cpu} {x j : Nat} (hs : sreads c x) (hj : j < 1024) : readsAt c "prsv" (x * 1024 + j) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨Or.inr (Or.inr rfl), x, hs, by omega, by omega⟩)))))))))

/-- A lock holder, by the site it holds at. -/
theorem hold_hCp {c : Cpu} (h : hCp c) : holdsL c := Or.inl h
theorem hold_hIn {c : Cpu} (h : hIn c) : holdsL c := Or.inr (Or.inl h)
theorem hold_hLu {c : Cpu} (h : hLu c) : holdsL c := Or.inr (Or.inr (Or.inl h))
theorem hold_hCl {c : Cpu} (h : hCl c) : holdsL c := Or.inr (Or.inr (Or.inr (Or.inl h)))
theorem hold_hDp {c : Cpu} (h : hDp c) : holdsL c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
theorem hold_hGc {c : Cpu} (h : hGc c) : holdsL c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
theorem hold_hSc {c : Cpu} (h : hSc c) : holdsL c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
theorem hold_hCe {c : Cpu} (h : hCe c) : holdsL c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
theorem hold_hR1 {c : Cpu} (h : hR1 c) : holdsL c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
theorem hold_hR2 {c : Cpu} (h : hR2 c) : holdsL c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
theorem hold_hCm {c : Cpu} (h : hCm c) : holdsL c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
theorem hold_hUr {c : Cpu} (h : hUr c) : holdsL c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
theorem hold_hSz {c : Cpu} (h : hSz c) : holdsL c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))))

/-- A lock holder's stake in the table an operation names. -/
theorem stake_at {c : Cpu} {x : String} (hh : holdsL c) (e : c.l "l" = c.l x) : stake c (c.l x) :=
  e ▸ Or.inl ⟨hh, rfl⟩

theorem stake_hold {c : Cpu} (hh : holdsL c) : stake c (c.l "l") := Or.inl ⟨hh, rfl⟩
theorem stake_hold' {c : Cpu} {x : String} (hh : holdsL c) (e : c.l "l" = c.l x) : stake c (c.l x) :=
  e ▸ stake_hold hh
theorem stake_copy {c : Cpu} (hc : copyLive c) : stake c (c.l "nt") := Or.inr (Or.inl ⟨hc, rfl⟩)
theorem stake_alloc {c : Cpu} (hc : allocWin c) : stake c (c.l "nt") := Or.inr (Or.inr (Or.inl ⟨hc, rfl⟩))
theorem stake_tear {c : Cpu} (hc : tearing c) : stake c (c.l "fdt") := Or.inr (Or.inr (Or.inr ⟨hc, rfl⟩))

/-- A commit's slot is one. -/
theorem cm_fd {c : Cpu} (hl : LocOK c) (hp : c.pc = 636 ∨ c.pc = 1212 ∨ c.pc = 1229) : c.l "fd" < 1024 := by
  rcases hp with h | h | h
  · have := hl.fdRa (by omega); have := hl.raB (by omega); omega
  · have := hl.fdRa (by omega); have := hl.raB (by omega); omega
  · have := hl.fdRb (by omega); have := hl.rbB (by omega); omega

/-! ## The storages: a stake and a hand from the pc -/

theorem zLoop_sownN {c : Cpu} (h : zLoop c) : sownN c := by
  unfold zLoop at h; unfold sownN
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))

theorem zFull_sownN {c : Cpu} (h : zFull c) : sownN c := by
  unfold zFull at h; unfold sownN
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))))))))))))))))))))))))))))))))))

theorem cpy_sownN {c : Cpu} (h : cpyWin c) (hp : ¬ pubWin c) : sownN c := by
  unfold cpyWin at h; unfold sownN
  unfold pubWin at hp
  rcases h with h | h | h | h | h | h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))))))))))))))))))))))))))))))))))

theorem st_slF {c : Cpu} (hl : LocOK c)
    (hp : ((183 ≤ c.pc ∧ c.pc ≤ 192) ∨ (196 ≤ c.pc ∧ c.pc ≤ 225) ∨ (236 ≤ c.pc ∧ c.pc ≤ 238) ∨
      (263 ≤ c.pc ∧ c.pc ≤ 270) ∨ (291 ≤ c.pc ∧ c.pc ≤ 298) ∨ (329 ≤ c.pc ∧ c.pc ≤ 335) ∨
      (338 ≤ c.pc ∧ c.pc ≤ 367) ∨ (378 ≤ c.pc ∧ c.pc ≤ 381) ∨ (385 ≤ c.pc ∧ c.pc ≤ 392) ∨
      (421 ≤ c.pc ∧ c.pc ≤ 428) ∨ (449 ≤ c.pc ∧ c.pc ≤ 457) ∨ (478 ≤ c.pc ∧ c.pc ≤ 486) ∨
      (490 ≤ c.pc ∧ c.pc ≤ 519) ∨ (530 ≤ c.pc ∧ c.pc ≤ 532) ∨ (552 ≤ c.pc ∧ c.pc ≤ 560) ∨
      (564 ≤ c.pc ∧ c.pc ≤ 593) ∨ (604 ≤ c.pc ∧ c.pc ≤ 606) ∨ (635 ≤ c.pc ∧ c.pc ≤ 638) ∨
      (650 ≤ c.pc ∧ c.pc ≤ 651) ∨ (672 ≤ c.pc ∧ c.pc ≤ 687) ∨ (710 ≤ c.pc ∧ c.pc ≤ 726) ∨
      (763 ≤ c.pc ∧ c.pc ≤ 770) ∨ (797 ≤ c.pc ∧ c.pc ≤ 806) ∨ (810 ≤ c.pc ∧ c.pc ≤ 839) ∨
      (850 ≤ c.pc ∧ c.pc ≤ 852) ∨ (877 ≤ c.pc ∧ c.pc ≤ 884) ∨ (900 ≤ c.pc ∧ c.pc ≤ 908) ∨
      (966 ≤ c.pc ∧ c.pc ≤ 974) ∨ (978 ≤ c.pc ∧ c.pc ≤ 1007) ∨ (1018 ≤ c.pc ∧ c.pc ≤ 1020) ∨
      (1038 ≤ c.pc ∧ c.pc ≤ 1046) ∨ (1050 ≤ c.pc ∧ c.pc ≤ 1079) ∨ (1090 ≤ c.pc ∧ c.pc ≤ 1092) ∨
      (1115 ≤ c.pc ∧ c.pc ≤ 1116) ∨ (1164 ≤ c.pc ∧ c.pc ≤ 1165) ∨ (1177 ≤ c.pc ∧ c.pc ≤ 1178) ∨
      (1211 ≤ c.pc ∧ c.pc ≤ 1214) ∨ (1228 ≤ c.pc ∧ c.pc ≤ 1231))) :
    stake c (c.l "fdt") := by
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact stake_hold' (hold_hIn (by unfold hIn; omega)) (hl.lIn (by omega))
  · exact stake_hold' (hold_hIn (by unfold hIn; omega)) (hl.lIn (by omega))
  · exact stake_hold' (hold_hIn (by unfold hIn; omega)) (hl.lIn (by omega))
  · exact stake_hold' (hold_hLu (by unfold hLu; omega)) (hl.lLu (by omega))
  · exact stake_hold' (hold_hCl (by unfold hCl; omega)) (hl.lCl (by omega))
  · exact stake_hold' (hold_hDp (by unfold hDp; omega)) (hl.lDp (by omega))
  · exact stake_hold' (hold_hDp (by unfold hDp; omega)) (hl.lDp (by omega))
  · exact stake_hold' (hold_hDp (by unfold hDp; omega)) (hl.lDp (by omega))
  · exact stake_hold' (hold_hDp (by unfold hDp; omega)) (hl.lDp (by omega))
  · exact stake_hold' (hold_hGc (by unfold hGc; omega)) (hl.lGc (by omega))
  · exact stake_hold' (hold_hSc (by unfold hSc; omega)) (hl.lSc (by omega))
  · exact stake_hold' (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))
  · exact stake_hold' (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))
  · exact stake_hold' (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))
  · exact stake_hold' (hold_hR2 (by unfold hR2; omega)) (hl.lR2 (by omega))
  · exact stake_hold' (hold_hR2 (by unfold hR2; omega)) (hl.lR2 (by omega))
  · exact stake_hold' (hold_hR2 (by unfold hR2; omega)) (hl.lR2 (by omega))
  · exact stake_hold' (hold_hCm (by unfold hCm; omega)) (hl.lCm (by omega))
  · exact stake_hold' (hold_hUr (by unfold hUr; omega)) (hl.lUr (by omega))
  · exact stake_hold' (hold_hCe (by unfold hCe; omega)) (hl.lCe (by omega))
  · exact stake_tear (by unfold tearing; omega)
  · exact stake_hold' (hold_hLu (by unfold hLu; omega)) (hl.lLu (by omega))
  · exact stake_hold' (hold_hIn (by unfold hIn; omega)) (hl.lIn (by omega))
  · exact stake_hold' (hold_hIn (by unfold hIn; omega)) (hl.lIn (by omega))
  · exact stake_hold' (hold_hIn (by unfold hIn; omega)) (hl.lIn (by omega))
  · exact stake_hold' (hold_hGc (by unfold hGc; omega)) (hl.lGc (by omega))
  · exact stake_hold' (hold_hSc (by unfold hSc; omega)) (hl.lSc (by omega))
  · exact stake_hold' (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))
  · exact stake_hold' (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))
  · exact stake_hold' (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))
  · exact stake_hold' (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))
  · exact stake_hold' (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))
  · exact stake_hold' (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))
  · exact stake_hold' (hold_hUr (by unfold hUr; omega)) (hl.lUr (by omega))
  · exact stake_hold' (hold_hUr (by unfold hUr; omega)) (hl.lUr (by omega))
  · exact stake_hold' (hold_hUr (by unfold hUr; omega)) (hl.lUr (by omega))
  · exact stake_hold' (hold_hCm (by unfold hCm; omega)) (hl.lCm (by omega))
  · exact stake_hold' (hold_hCm (by unfold hCm; omega)) (hl.lCm (by omega))

theorem st_capF {c : Cpu} (hl : LocOK c)
    (hp : ((184 ≤ c.pc ∧ c.pc ≤ 192) ∨ (196 ≤ c.pc ∧ c.pc ≤ 226) ∨ (237 ≤ c.pc ∧ c.pc ≤ 238) ∨
      (264 ≤ c.pc ∧ c.pc ≤ 270) ∨ (292 ≤ c.pc ∧ c.pc ≤ 298) ∨ (330 ≤ c.pc ∧ c.pc ≤ 335) ∨
      (338 ≤ c.pc ∧ c.pc ≤ 368) ∨ (379 ≤ c.pc ∧ c.pc ≤ 381) ∨ (385 ≤ c.pc ∧ c.pc ≤ 392) ∨
      (422 ≤ c.pc ∧ c.pc ≤ 428) ∨ (450 ≤ c.pc ∧ c.pc ≤ 457) ∨ (479 ≤ c.pc ∧ c.pc ≤ 486) ∨
      (490 ≤ c.pc ∧ c.pc ≤ 520) ∨ (531 ≤ c.pc ∧ c.pc ≤ 532) ∨ (553 ≤ c.pc ∧ c.pc ≤ 560) ∨
      (564 ≤ c.pc ∧ c.pc ≤ 594) ∨ (605 ≤ c.pc ∧ c.pc ≤ 606) ∨ (673 ≤ c.pc ∧ c.pc ≤ 687) ∨
      (711 ≤ c.pc ∧ c.pc ≤ 728) ∨ (764 ≤ c.pc ∧ c.pc ≤ 770) ∨ (798 ≤ c.pc ∧ c.pc ≤ 806) ∨
      (810 ≤ c.pc ∧ c.pc ≤ 840) ∨ (851 ≤ c.pc ∧ c.pc ≤ 852) ∨ (878 ≤ c.pc ∧ c.pc ≤ 884) ∨
      (901 ≤ c.pc ∧ c.pc ≤ 908) ∨ (967 ≤ c.pc ∧ c.pc ≤ 974) ∨ (978 ≤ c.pc ∧ c.pc ≤ 1008) ∨
      (1019 ≤ c.pc ∧ c.pc ≤ 1020) ∨ (1039 ≤ c.pc ∧ c.pc ≤ 1046) ∨ (1050 ≤ c.pc ∧ c.pc ≤ 1080) ∨
      (1091 ≤ c.pc ∧ c.pc ≤ 1092))) :
    stake c (c.l "fdt") := by
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact stake_hold' (hold_hIn (by unfold hIn; omega)) (hl.lIn (by omega))
  · exact stake_hold' (hold_hIn (by unfold hIn; omega)) (hl.lIn (by omega))
  · exact stake_hold' (hold_hIn (by unfold hIn; omega)) (hl.lIn (by omega))
  · exact stake_hold' (hold_hLu (by unfold hLu; omega)) (hl.lLu (by omega))
  · exact stake_hold' (hold_hCl (by unfold hCl; omega)) (hl.lCl (by omega))
  · exact stake_hold' (hold_hDp (by unfold hDp; omega)) (hl.lDp (by omega))
  · exact stake_hold' (hold_hDp (by unfold hDp; omega)) (hl.lDp (by omega))
  · exact stake_hold' (hold_hDp (by unfold hDp; omega)) (hl.lDp (by omega))
  · exact stake_hold' (hold_hDp (by unfold hDp; omega)) (hl.lDp (by omega))
  · exact stake_hold' (hold_hGc (by unfold hGc; omega)) (hl.lGc (by omega))
  · exact stake_hold' (hold_hSc (by unfold hSc; omega)) (hl.lSc (by omega))
  · exact stake_hold' (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))
  · exact stake_hold' (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))
  · exact stake_hold' (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))
  · exact stake_hold' (hold_hR2 (by unfold hR2; omega)) (hl.lR2 (by omega))
  · exact stake_hold' (hold_hR2 (by unfold hR2; omega)) (hl.lR2 (by omega))
  · exact stake_hold' (hold_hR2 (by unfold hR2; omega)) (hl.lR2 (by omega))
  · exact stake_hold' (hold_hCe (by unfold hCe; omega)) (hl.lCe (by omega))
  · exact stake_tear (by unfold tearing; omega)
  · exact stake_hold' (hold_hLu (by unfold hLu; omega)) (hl.lLu (by omega))
  · exact stake_hold' (hold_hIn (by unfold hIn; omega)) (hl.lIn (by omega))
  · exact stake_hold' (hold_hIn (by unfold hIn; omega)) (hl.lIn (by omega))
  · exact stake_hold' (hold_hIn (by unfold hIn; omega)) (hl.lIn (by omega))
  · exact stake_hold' (hold_hGc (by unfold hGc; omega)) (hl.lGc (by omega))
  · exact stake_hold' (hold_hSc (by unfold hSc; omega)) (hl.lSc (by omega))
  · exact stake_hold' (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))
  · exact stake_hold' (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))
  · exact stake_hold' (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))
  · exact stake_hold' (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))
  · exact stake_hold' (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))
  · exact stake_hold' (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))

theorem st_slS {c : Cpu} (hl : LocOK c)
    (hp : ((52 ≤ c.pc ∧ c.pc ≤ 116) ∨ (119 ≤ c.pc ∧ c.pc ≤ 131))) :
    stake c (c.l "src") := by
  rcases hp with h | h
  · exact stake_hold' (hold_hCp (by unfold hCp; omega)) (hl.lSrc (by omega))
  · exact stake_hold' (hold_hCp (by unfold hCp; omega)) (hl.lSrc (by omega))

theorem st_capS {c : Cpu} (hl : LocOK c)
    (hp : ((53 ≤ c.pc ∧ c.pc ≤ 116) ∨ (119 ≤ c.pc ∧ c.pc ≤ 131))) :
    stake c (c.l "src") := by
  rcases hp with h | h
  · exact stake_hold' (hold_hCp (by unfold hCp; omega)) (hl.lSrc (by omega))
  · exact stake_hold' (hold_hCp (by unfold hCp; omega)) (hl.lSrc (by omega))

theorem st_grow {c : Cpu} (hl : LocOK c)
    (hp : ((198 ≤ c.pc ∧ c.pc ≤ 230) ∨ (235 ≤ c.pc ∧ c.pc ≤ 236) ∨ (340 ≤ c.pc ∧ c.pc ≤ 372) ∨
      (377 ≤ c.pc ∧ c.pc ≤ 378) ∨ (492 ≤ c.pc ∧ c.pc ≤ 524) ∨ (529 ≤ c.pc ∧ c.pc ≤ 530) ∨
      (566 ≤ c.pc ∧ c.pc ≤ 598) ∨ (603 ≤ c.pc ∧ c.pc ≤ 604) ∨ (812 ≤ c.pc ∧ c.pc ≤ 844) ∨
      (849 ≤ c.pc ∧ c.pc ≤ 850) ∨ (980 ≤ c.pc ∧ c.pc ≤ 1012) ∨ (1017 ≤ c.pc ∧ c.pc ≤ 1018) ∨
      (1052 ≤ c.pc ∧ c.pc ≤ 1084) ∨ (1089 ≤ c.pc ∧ c.pc ≤ 1090))) :
    stake c (c.l "fdt") := by
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact stake_hold' (hold_hIn (by unfold hIn; omega)) (hl.lIn (by omega))
  · exact stake_hold' (hold_hIn (by unfold hIn; omega)) (hl.lIn (by omega))
  · exact stake_hold' (hold_hDp (by unfold hDp; omega)) (hl.lDp (by omega))
  · exact stake_hold' (hold_hDp (by unfold hDp; omega)) (hl.lDp (by omega))
  · exact stake_hold' (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))
  · exact stake_hold' (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))
  · exact stake_hold' (hold_hR2 (by unfold hR2; omega)) (hl.lR2 (by omega))
  · exact stake_hold' (hold_hR2 (by unfold hR2; omega)) (hl.lR2 (by omega))
  · exact stake_hold' (hold_hIn (by unfold hIn; omega)) (hl.lIn (by omega))
  · exact stake_hold' (hold_hIn (by unfold hIn; omega)) (hl.lIn (by omega))
  · exact stake_hold' (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))
  · exact stake_hold' (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))
  · exact stake_hold' (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))
  · exact stake_hold' (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))

theorem zP1_zLoop {c : Cpu} (h : zP1 c) : zLoop c := by unfold zP1 at h; unfold zLoop; omega
theorem zP2_zLoop {c : Cpu} (h : zP2 c) : zLoop c := by unfold zP2 at h; unfold zLoop; omega
theorem zP3_zLoop {c : Cpu} (h : zP3 c) : zLoop c := by unfold zP3 at h; unfold zLoop; omega
theorem zP1_zBody {c : Cpu} (h : zP1 c) : zBody c := by unfold zP1 at h; unfold zBody; omega
theorem zP2_zBody {c : Cpu} (h : zP2 c) : zBody c := by unfold zP2 at h; unfold zBody; omega
theorem zP3_zBody {c : Cpu} (h : zP3 c) : zBody c := by unfold zP3 at h; unfold zBody; omega
theorem zLoop_nz {c : Cpu} (hl : LocOK c) (h : zLoop c) : c.l "ns" ≠ 0 :=
  hl.nsNZ (by unfold zLoop at h; omega)

/-- The storage `ns` in the allocator's scan, and in the growth's
copy, is one whose words this CPU's clauses may read. -/
theorem sreads_z {c : Cpu} (hl : LocOK c) (h : zLoop c) : sreads c (c.l "ns") :=
  Or.inl ⟨zLoop_nz hl h, Or.inl ⟨zLoop_sownN h, rfl⟩⟩
theorem sreads_zf {c : Cpu} (h : zFull c) (hnz : c.l "ns" ≠ 0) : sreads c (c.l "ns") :=
  Or.inl ⟨hnz, Or.inl ⟨zFull_sownN h, rfl⟩⟩
theorem sreads_cpy {c : Cpu} (hl : LocOK c) (h : cpyWin c) : sreads c (c.l "ns") := by
  by_cases hp : pubWin c
  · exact Or.inr ⟨hp, rfl⟩
  · exact Or.inl ⟨hl.nsNZ (by unfold cpyWin at h; unfold pubWin at hp; omega), Or.inl ⟨cpy_sownN h hp, rfl⟩⟩

/-- `GlobOK` reads only the words `readsAt` names. -/
theorem GlobOK.frame {g g' : Store} {c : Cpu} (hl : LocOK c) (h : GlobOK g c)
    (hg : ∀ w i, readsAt c w i → g' w i = g w i) : GlobOK g' c where
  cur := fun hp => by rw [hg "current" _ (Or.inl ⟨rfl, hp, rfl⟩)]; exact h.cur hp
  holds := fun hh => by rw [hg "owner" _ (Or.inr (Or.inl ⟨rfl, hh, rfl⟩))]; exact h.holds hh
  cpRefs := fun hc => by
    rw [hg "refs" _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨hc, rfl⟩⟩))))]; exact h.cpRefs hc
  cpFresh0 := fun hp hnz j hj => by
    have hc : copyLive c := ⟨by omega, hnz⟩
    rw [hg "slot" _ (rd_slot (stake_copy hc) hj)]; exact h.cpFresh0 hp hnz j hj
  cpFreshA := fun hp j h1 hj => by
    have hc : copyLive c := ⟨by omega, hl.ntNZ (by omega)⟩
    rw [hg "slot" _ (rd_slot (stake_copy hc) hj)]; exact h.cpFreshA hp j h1 hj
  cpFreshB := fun hp j h1 hj => by
    have hc : copyLive c := ⟨by omega, hl.ntNZ (by omega)⟩
    rw [hg "slot" _ (rd_slot (stake_copy hc) hj)]; exact h.cpFreshB hp j h1 hj
  cpSrc := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_hold' (hold_hCp (by unfold hCp; omega)) (hl.lSrc (by omega))) (hl.iCp2 (by omega)))]
    exact h.cpSrc hp
  alT := fun ha => by
    obtain ⟨h1, h2, h3⟩ := h.alT ha
    refine ⟨?_, ?_, fun j hj => ?_⟩
    · rw [hg "tlive" _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨ha, rfl⟩⟩)))))]; exact h1
    · rw [hg "refs" _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨ha, rfl⟩)⟩))))]; exact h2
    · rw [hg "slot" _ (rd_slot (stake_alloc ha) hj)]; exact h3 j hj
  inS := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_hold' (hold_hIn (by unfold hIn; omega)) (hl.lIn (by omega))) (hl.iIn2 (by omega)))]
    exact h.inS hp
  inZ := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_hold' (hold_hIn (by unfold hIn; omega)) (hl.lIn (by omega))) (hl.iIn2 (by omega)))]
    exact h.inZ hp
  luF := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_hold' (hold_hLu (by unfold hLu; omega)) (hl.lLu (by omega))) (hl.fdLu (by omega)))]
    exact h.luF hp
  clF := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_hold' (hold_hCl (by unfold hCl; omega)) (hl.lCl (by omega))) (hl.fdCl (by omega)))]
    exact h.clF hp
  dpF := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_hold' (hold_hDp (by unfold hDp; omega)) (hl.lDp (by omega))) (hl.fdDp (by omega)).1)]
    exact h.dpF hp
  dpO := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_hold' (hold_hDp (by unfold hDp; omega)) (hl.lDp (by omega))) (hl.fdDp (by omega)).2)]
    exact h.dpO hp
  ceS := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_hold' (hold_hCe (by unfold hCe; omega)) (hl.lCe (by omega))) (hl.iCe2 (by omega)))]
    exact h.ceS hp
  tdTop := fun ht => by
    obtain ⟨h1, h2⟩ := h.tdTop ht
    refine ⟨?_, ?_⟩
    · rw [hg "refs" _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨ht, rfl⟩)⟩))))]; exact h1
    · rw [hg "tlive" _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr ⟨ht, rfl⟩⟩)))))]; exact h2
  tdZero := fun hp j hj => by
    have hi := hl.iTd1 (by omega)
    rw [hg "slot" _ (rd_slot (stake_tear (by unfold tearing; omega)) (by omega))]; exact h.tdZero hp j hj
  tdF := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_tear (by unfold tearing; omega)) (hl.iTd2 (by omega)))]; exact h.tdF hp
  tdCur := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_tear (by unfold tearing; omega)) (hl.iTd2 (by omega)))]; exact h.tdCur hp
  inRv := fun hp => by
    rw [hg "resv" _ (rd_resv (stake_at (hold_hIn (by unfold hIn; omega)) (hl.lIn (by omega))) (hl.iIn2 (by omega)))]
    exact h.inRv hp
  inRZ := fun hp => by
    rw [hg "resv" _ (rd_resv (stake_at (hold_hIn (by unfold hIn; omega)) (hl.lIn (by omega))) (hl.iIn2 (by omega)))]
    exact h.inRZ hp
  dpRv := fun hp => by
    rw [hg "resv" _ (rd_resv (stake_at (hold_hDp (by unfold hDp; omega)) (hl.lDp (by omega))) (hl.fdDp (by omega)).2)]
    exact h.dpRv hp
  dpRZ := fun hp => by
    rw [hg "resv" _ (rd_resv (stake_at (hold_hDp (by unfold hDp; omega)) (hl.lDp (by omega))) (hl.fdDp (by omega)).2)]
    exact h.dpRZ hp
  r1S := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_at (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))) (hl.iR1b (by omega)))]
    exact h.r1S hp
  r1Rv := fun hp => by
    rw [hg "resv" _ (rd_resv (stake_at (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))) (hl.iR1b (by omega)))]
    exact h.r1Rv hp
  r1SZ := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_at (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))) (hl.iR1b (by omega)))]
    exact h.r1SZ hp
  r1RZ := fun hp => by
    rw [hg "resv" _ (rd_resv (stake_at (hold_hR1 (by unfold hR1; omega)) (hl.lR1 (by omega))) (hl.iR1b (by omega)))]
    exact h.r1RZ hp
  r2S := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_at (hold_hR2 (by unfold hR2; omega)) (hl.lR2 (by omega))) (hl.iR2b (by omega)))]
    exact h.r2S hp
  r2Rv := fun hp => by
    rw [hg "resv" _ (rd_resv (stake_at (hold_hR2 (by unfold hR2; omega)) (hl.lR2 (by omega))) (hl.iR2b (by omega)))]
    exact h.r2Rv hp
  r2SZ := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_at (hold_hR2 (by unfold hR2; omega)) (hl.lR2 (by omega))) (hl.iR2b (by omega)))]
    exact h.r2SZ hp
  r2RZ := fun hp => by
    rw [hg "resv" _ (rd_resv (stake_at (hold_hR2 (by unfold hR2; omega)) (hl.lR2 (by omega))) (hl.iR2b (by omega)))]
    exact h.r2RZ hp
  cmSZ := fun hp => by
    rw [hg "slot" _ (rd_slot (stake_at (hold_hCm (by unfold hCm; omega)) (hl.lCm (by omega))) (cm_fd hl hp))]
    exact h.cmSZ hp
  cmRZ := fun hp => by
    rw [hg "resv" _ (rd_resv (stake_at (hold_hCm (by unfold hCm; omega)) (hl.lCm (by omega))) (cm_fd hl hp))]
    exact h.cmRZ hp
  slF := fun hp => by rw [hg "stor" _ (rd_stor (st_slF hl hp))]; exact h.slF hp
  slS := fun hp => by rw [hg "stor" _ (rd_stor (st_slS hl hp))]; exact h.slS hp
  capF := fun hp => by rw [hg "cap" _ (rd_cap (st_capF hl hp))]; exact h.capF hp
  capS := fun hp => by rw [hg "cap" _ (rd_cap (st_capS hl hp))]; exact h.capS hp
  szR := fun hp => by
    rw [hg "cap" _ (rd_cap (stake_at (hold_hSz (by unfold hSz; omega)) (hl.lSz (by omega))))]
    exact h.szR hp
  nsL := fun hs hnz => by
    rw [hg "slive" _ (rd_slive ⟨hnz, Or.inl ⟨hs, rfl⟩⟩)]; exact h.nsL hs hnz
  osL := fun hs => by
    have h0 := h.osL hs
    exact ⟨h0.1, by rw [hg "slive" _ (rd_slive ⟨h0.1, Or.inr (Or.inl ⟨hs, rfl⟩)⟩)]; exact h0.2⟩
  slL := fun hs => by
    have h0 := h.slL hs
    exact ⟨h0.1, by rw [hg "slive" _ (rd_slive ⟨h0.1, Or.inr (Or.inr ⟨hs, rfl⟩)⟩)]; exact h0.2⟩
  zAll := fun hz x hx => by
    have hs := sreads_z hl hz
    have hj := hl.zJ hz
    rw [hg "pslot" _ (rd_pslot hs (by omega)), hg "pclx" _ (rd_pclx hs (by omega)),
      hg "prsv" _ (rd_prsv hs (by omega))]
    exact h.zAll hz x hx
  z1 := fun hz => by
    have hs := sreads_z hl (zP1_zLoop hz)
    have hj := hl.zJ2 (zP1_zBody hz)
    rw [hg "pslot" _ (rd_pslot hs hj)]; exact h.z1 hz
  z2 := fun hz => by
    have hs := sreads_z hl (zP2_zLoop hz)
    have hj := hl.zJ2 (zP2_zBody hz)
    rw [hg "pclx" _ (rd_pclx hs hj)]; exact h.z2 hz
  z3 := fun hz => by
    have hs := sreads_z hl (zP3_zLoop hz)
    have hj := hl.zJ2 (zP3_zBody hz)
    rw [hg "prsv" _ (rd_prsv hs hj)]; exact h.z3 hz
  zDone := fun hz hnz x hx => by
    have hs := sreads_zf hz hnz
    rw [hg "pslot" _ (rd_pslot hs hx), hg "pclx" _ (rd_pclx hs hx), hg "prsv" _ (rd_prsv hs hx)]
    exact h.zDone hz hnz x hx
  alCap := fun hp => by
    rw [hg "cap" _ (rd_cap (stake_alloc (by unfold allocWin; omega)))]; exact h.alCap hp
  alCapB := fun hp => by
    rw [hg "cap" _ (rd_cap (stake_alloc (by unfold allocWin; omega)))]; exact h.alCapB hp
  alCapS := fun hp => by
    rw [hg "cap" _ (rd_cap (stake_alloc (by unfold allocWin; omega)))]; exact h.alCapS hp
  alStor := fun hp => by
    rw [hg "stor" _ (rd_stor (stake_alloc (by unfold allocWin; omega)))]; exact h.alStor hp
  alStor0 := fun hp => by
    rw [hg "stor" _ (rd_stor (stake_alloc (by unfold allocWin; omega)))]; exact h.alStor0 hp
  gOs := fun hp => by rw [hg "stor" _ (rd_stor (st_grow hl (by omega)))]; exact h.gOs hp
  gNs := fun hp => by rw [hg "stor" _ (rd_stor (st_grow hl (by omega)))]; exact h.gNs hp
  grCap := fun hp => by rw [hg "cap" _ (rd_cap (st_grow hl (by omega)))]; exact h.grCap hp
  gCap := fun hp => by rw [hg "cap" _ (rd_cap (st_grow hl (by omega)))]; exact h.gCap hp
  cAll := fun hp x hx => by
    have hs : sreads c (c.l "ns") := sreads_cpy hl (by unfold cpyWin; omega)
    have hj := hl.gJ hp
    have hst := st_grow hl (by omega)
    rw [hg "pslot" _ (rd_pslot hs (by omega)), hg "slot" _ (rd_slot hst (by omega)),
      hg "pclx" _ (rd_pclx hs (by omega)), hg "cloex" _ (rd_clx hst (by omega)),
      hg "prsv" _ (rd_prsv hs (by omega)), hg "resv" _ (rd_resv hst (by omega))]
    exact h.cAll hp x hx
  cHi := fun hc x h1 h2 => by
    have hs := sreads_cpy hl hc
    rw [hg "pslot" _ (rd_pslot hs h2), hg "pclx" _ (rd_pclx hs h2), hg "prsv" _ (rd_prsv hs h2)]
    exact h.cHi hc x h1 h2
  cGf := fun hp => by
    have hj := hl.gJ2 (by omega)
    rw [hg "slot" _ (rd_slot (st_grow hl (by omega)) (by omega))]; exact h.cGf hp
  c1 := fun hp => by
    have hs : sreads c (c.l "ns") := sreads_cpy hl (by unfold cpyWin; omega)
    have hj := hl.gJ2 (by omega)
    rw [hg "pslot" _ (rd_pslot hs (by omega)), hg "slot" _ (rd_slot (st_grow hl (by omega)) (by omega))]
    exact h.c1 hp
  cGe := fun hp => by
    have hj := hl.gJ2 (by omega)
    rw [hg "cloex" _ (rd_clx (st_grow hl (by omega)) (by omega))]; exact h.cGe hp
  c2 := fun hp => by
    have hs : sreads c (c.l "ns") := sreads_cpy hl (by unfold cpyWin; omega)
    have hj := hl.gJ2 (by omega)
    rw [hg "pclx" _ (rd_pclx hs (by omega)), hg "cloex" _ (rd_clx (st_grow hl (by omega)) (by omega))]
    exact h.c2 hp
  cGv := fun hp => by
    have hj := hl.gJ2 (by omega)
    rw [hg "resv" _ (rd_resv (st_grow hl (by omega)) (by omega))]; exact h.cGv hp
  c3 := fun hp => by
    have hs : sreads c (c.l "ns") := sreads_cpy hl (by unfold cpyWin; omega)
    have hj := hl.gJ2 (by omega)
    rw [hg "prsv" _ (rd_prsv hs (by omega)), hg "resv" _ (rd_resv (st_grow hl (by omega)) (by omega))]
    exact h.c3 hp
  cpNsl := fun hp => by
    have hc : copyLive c := ⟨by omega, hl.ntNZ (by omega)⟩
    rw [hg "stor" _ (rd_stor (stake_copy hc))]; exact h.cpNsl hp
  cpCap := fun hc => by
    rw [hg "cap" _ (rd_cap (stake_copy hc)), hg "stor" _ (rd_stor (stake_copy hc))]; exact h.cpCap hc
  tdInit := fun ht hp => by
    rw [hg "cap" _ (rd_cap (stake_tear ht)), hg "stor" _ (rd_stor (stake_tear ht))]; exact h.tdInit ht hp
  tdZeroC := fun hp x hx => by
    have hi := hl.iTd1 (by omega)
    rw [hg "cloex" _ (rd_clx (stake_tear (by unfold tearing; omega)) (by omega))]; exact h.tdZeroC hp x hx
  tdCurC := fun hp => by
    have hi := hl.iTd2 (by omega)
    rw [hg "cloex" _ (rd_clx (stake_tear (by unfold tearing; omega)) hi)]; exact h.tdCurC hp
  pbNs := fun hp => by
    rw [hg "stor" _ (rd_stor (st_grow hl (by unfold pubWin at hp; omega)))]; exact h.pbNs hp
  tdStor0 := fun hp => by
    rw [hg "stor" _ (rd_stor (stake_tear (by unfold tearing; omega)))]; exact h.tdStor0 hp
  cmCap := fun hp => by
    rw [hg "cap" _ (rd_cap (stake_at (hold_hCm (by unfold hCm; omega)) (hl.lCm (by omega))))]
    exact h.cmCap hp
  cmCap2 := fun hp => by
    have hh : hCm c := by unfold hCm; rcases hp with e | e | e <;> omega
    have hl' := hl.lCm (by rcases hp with e | e | e <;> omega)
    rw [hg "cap" _ (rd_cap (stake_at (hold_hCm hh) hl'))]
    exact h.cmCap2 hp

/-! ## A step, assembled -/

theorem ids_upd' {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id) :
    ∀ c, (upd s.cpu k c' c).id = c.val := by
  intro c; by_cases hck : c = k
  · subst hck; simp [upd_same, hid, h.ids]
  · simp [upd_ne _ _ _ _ hck, h.ids]

theorem Inv.id_ne {s : Sys n} (h : Inv s) {c k : Fin n} (hck : c ≠ k) : (s.cpu c).id ≠ (s.cpu k).id := by
  rw [h.ids, h.ids]; exact fun e => hck (Fin.ext e)

/-- What a step of CPU `k` to the record `c'` and the store `g'` must
leave of the size's and the storages' clauses. -/
structure SOK (s : Sys n) (k : Fin n) (c' : Cpu) (g' : Store) : Prop where
  cz : ∀ t j, g' "cap" t ≤ j → j < 1024 → g' "slot" (t * 1024 + j) = 0 ∧ g' "resv" (t * 1024 + j) = 0
  ti : ∀ t, 1 ≤ t → 1 ≤ g' "refs" t → Sz (g' "cap" t) ∧ g' "stor" t ≠ 0
  ds : ∀ t, 1 ≤ t → t ≤ NT → g' "tlive" t = 0 → g' "stor" t = 0
  sx : ∀ c x, c ≠ k → sown c' x → sown (s.cpu c) x → False
  spk : ∀ x t, sown c' x → g' "stor" t ≠ x
  spo : ∀ c x t, c ≠ k → sown (s.cpu c) x → g' "stor" t ≠ x
  si : ∀ t t', t ≠ t' → g' "stor" t ≠ 0 → g' "stor" t ≠ g' "stor" t'
  sl : ∀ t, g' "stor" t ≠ 0 → g' "slive" (g' "stor" t) = 1

/-- A step of CPU `k` to the record `c'` and the store `g'` keeps the
invariant when `k`'s own clauses hold after it, no other CPU's reads
moved, `k` took no stake another CPU has, the counts balance and the
table facts hold of `g'`. -/
theorem Inv.step_gen {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK g' c')
    (hframe : ∀ c, c ≠ k → ∀ w i, readsAt (s.cpu c) w i → g' w i = s.g w i)
    (hexcl : ∀ c t, c ≠ k → stake c' t → stake (s.cpu c) t → False)
    (hfc : ∀ x, 1 ≤ x → g' "fcnt" x + (heldF (s.cpu k)).count x + countBelow s.g "slot" x SB =
                        s.g "fcnt" x + (heldF c').count x + countBelow g' "slot" x SB)
    (htc : ∀ t, 1 ≤ t → g' "refs" t + (heldT (s.cpu k)).count t + (if s.g "box" 0 = t then 1 else 0) =
                        s.g "refs" t + (heldT c').count t + (if g' "box" 0 = t then 1 else 0))
    (hbox : g' "box" 0 ≤ NT) (htl : ∀ t, g' "tlive" t ≤ 1)
    (hdead : ∀ t, 1 ≤ t → t ≤ NT → g' "tlive" t = 0 →
      g' "refs" t = 0 ∧ ∀ j, j < 1024 → g' "slot" (t * 1024 + j) = 0)
    (hrc : ∀ a, g' "resv" a + (heldR (s.cpu k)).count a = s.g "resv" a + (heldR c').count a)
    (hr1 : ∀ a, g' "resv" a ≤ 1)
    (hre : ∀ a, g' "resv" a ≠ 0 → g' "slot" a = 0)
    (hso : SOK s k c' g') :
    Inv { s with g := g', cpu := upd s.cpu k c' } where
  ids := ids_upd' h k c' hid
  loc := fun c => by
    by_cases hck : c = k
    · subst hck; simpa [upd_same] using hloc
    · simpa [upd_ne _ _ _ _ hck] using h.loc c
  glob := fun c => by
    by_cases hck : c = k
    · subst hck; simpa [upd_same] using hglob
    · simp only [upd_ne _ _ _ _ hck]; exact (h.glob c).frame (h.loc c) (hframe c hck)
  excl := fun c c₂ t hcc h1 h2 => by
    by_cases hc : c = k
    · subst hc; simp only [upd_same, upd_ne _ _ _ _ (Ne.symm hcc)] at h1 h2
      exact hexcl c₂ t (Ne.symm hcc) h1 h2
    · by_cases hc2 : c₂ = k
      · subst hc2; simp only [upd_same, upd_ne _ _ _ _ hcc] at h1 h2
        exact hexcl c t hcc h2 h1
      · simp only [upd_ne _ _ _ _ hc, upd_ne _ _ _ _ hc2] at h1 h2
        exact h.excl c c₂ t hcc h1 h2
  fcount := fun x hx => by
    have e1 := h.fcount x hx
    have e2 := hfc x hx
    have e3 := cpuSum_upd s.cpu k c' (fun c => (heldF c).count x)
    simp only at e3 ⊢
    omega
  tcount := fun t ht => by
    have e1 := h.tcount t ht
    have e2 := htc t ht
    have e3 := cpuSum_upd s.cpu k c' (fun c => (heldT c).count t)
    simp only at e3 ⊢
    omega
  boxB := hbox
  tlive1 := htl
  dead := hdead
  rcount := fun a => by
    have e1 := h.rcount a
    have e2 := hrc a
    have e3 := cpuSum_upd s.cpu k c' (fun c => (heldR c).count a)
    simp only at e3 ⊢
    omega
  rone := hr1
  rempty := hre
  capZ := hso.cz
  tinit := hso.ti
  deadS := hso.ds
  sexcl := fun c c₂ x hcc h1 h2 => by
    by_cases hc : c = k
    · subst hc; simp only [upd_same, upd_ne _ _ _ _ (Ne.symm hcc)] at h1 h2
      exact hso.sx c₂ x (Ne.symm hcc) h1 h2
    · by_cases hc2 : c₂ = k
      · subst hc2; simp only [upd_same, upd_ne _ _ _ _ hcc] at h1 h2
        exact hso.sx c x hcc h2 h1
      · simp only [upd_ne _ _ _ _ hc, upd_ne _ _ _ _ hc2] at h1 h2
        exact h.sexcl c c₂ x hcc h1 h2
  spriv := fun c x t hs => by
    by_cases hc : c = k
    · subst hc; simp only [upd_same] at hs; exact hso.spk x t hs
    · simp only [upd_ne _ _ _ _ hc] at hs; exact hso.spo c x t hc hs
  sinj := hso.si
  storL := hso.sl

/-- A step that writes none of the size's and the storages' words,
gives no table its first share (or gives it to one with a size and a
storage) and takes no storage in hand leaves their clauses. -/
theorem Inv.sok_keep {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (ecap : ∀ t, g' "cap" t = s.g "cap" t) (estor : ∀ t, g' "stor" t = s.g "stor" t)
    (eslive : ∀ x, g' "slive" x = s.g "slive" x)
    (eslot : ∀ a, g' "slot" a = s.g "slot" a) (eresv : ∀ a, g' "resv" a = s.g "resv" a)
    (hrf : ∀ t, 1 ≤ t → 1 ≤ g' "refs" t → 1 ≤ s.g "refs" t ∨ (Sz (s.g "cap" t) ∧ s.g "stor" t ≠ 0))
    (htl : ∀ t, g' "tlive" t = 0 → s.g "tlive" t = 0 ∨ s.g "stor" t = 0)
    (hsown : ∀ x, sown c' x → sown (s.cpu k) x) : SOK s k c' g' where
  cz := fun t j h1 h2 => by rw [ecap] at h1; rw [eslot, eresv]; exact h.capZ t j h1 h2
  ti := fun t h1 h2 => by
    rw [ecap, estor]
    rcases hrf t h1 h2 with h3 | h3
    · exact h.tinit t h1 h3
    · exact h3
  ds := fun t h1 h2 h3 => by
    rw [estor]
    rcases htl t h3 with h4 | h4
    · exact h.deadS t h1 h2 h4
    · exact h4
  sx := fun c x hck h1 h2 => h.sexcl k c x (Ne.symm hck) (hsown x h1) h2
  spk := fun x t hs => by rw [estor]; exact h.spriv k x t (hsown x hs)
  spo := fun c x t _ hs => by rw [estor]; exact h.spriv c x t hs
  si := fun t t' hne h0 => by rw [estor] at h0; rw [estor, estor]; exact h.sinj t t' hne h0
  sl := fun t h0 => by rw [estor] at h0; rw [estor, eslive]; exact h.storL t h0

/-- The same of a store to a word that is none of them. -/
theorem Inv.sok_set {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (w : String) (i v : Nat)
    (hw : w ≠ "cap" ∧ w ≠ "stor" ∧ w ≠ "slive" ∧ w ≠ "slot" ∧ w ≠ "resv" ∧ w ≠ "refs" ∧ w ≠ "tlive")
    (hsown : ∀ x, sown c' x → sown (s.cpu k) x) : SOK s k c' (s.g.set w i v) := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := hw
  have hset : ∀ w' i', w' ≠ w → (s.g.set w i v) w' i' = s.g w' i' := fun w' i' hne => by
    simp [Store.set_def, hne]
  exact h.sok_keep k c' _ (fun _ => hset _ _ (Ne.symm w1)) (fun _ => hset _ _ (Ne.symm w2))
    (fun _ => hset _ _ (Ne.symm w3)) (fun _ => hset _ _ (Ne.symm w4)) (fun _ => hset _ _ (Ne.symm w5))
    (fun t _ h2 => Or.inl (by rw [hset _ _ (Ne.symm w6)] at h2; exact h2))
    (fun t h2 => Or.inl (by rw [hset _ _ (Ne.symm w7)] at h2; exact h2)) hsown

/-- The same for a step that writes neither a mark nor a slot and
moves no reservation. -/
theorem Inv.step_nr {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK g' c')
    (hframe : ∀ c, c ≠ k → ∀ w i, readsAt (s.cpu c) w i → g' w i = s.g w i)
    (hexcl : ∀ c t, c ≠ k → stake c' t → stake (s.cpu c) t → False)
    (hfc : ∀ x, 1 ≤ x → g' "fcnt" x + (heldF (s.cpu k)).count x + countBelow s.g "slot" x SB =
                        s.g "fcnt" x + (heldF c').count x + countBelow g' "slot" x SB)
    (htc : ∀ t, 1 ≤ t → g' "refs" t + (heldT (s.cpu k)).count t + (if s.g "box" 0 = t then 1 else 0) =
                        s.g "refs" t + (heldT c').count t + (if g' "box" 0 = t then 1 else 0))
    (hbox : g' "box" 0 ≤ NT) (htl : ∀ t, g' "tlive" t ≤ 1)
    (hdead : ∀ t, 1 ≤ t → t ≤ NT → g' "tlive" t = 0 →
      g' "refs" t = 0 ∧ ∀ j, j < 1024 → g' "slot" (t * 1024 + j) = 0)
    (e1 : ∀ a, g' "resv" a = s.g "resv" a) (e2 : ∀ a, g' "slot" a = s.g "slot" a)
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a)
    (hso : SOK s k c' g') :
    Inv { s with g := g', cpu := upd s.cpu k c' } :=
  h.step_gen k c' g' hid hloc hglob hframe hexcl hfc htc hbox htl hdead
    (fun a => by rw [e1 a, hR a]) (fun a => by rw [e1 a]; exact h.rone a)
    (fun a ha => by rw [e1 a] at ha; rw [e2 a]; exact h.rempty a ha) hso

/-- A step that writes no shared word. -/
theorem Inv.step_local {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK s.g c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hsown : ∀ x, sown c' x → sown (s.cpu k) x)
    (hF : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t)
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g, cpu := upd s.cpu k c' } :=
  h.step_gen k c' s.g hid hloc hglob (fun _ _ _ _ _ => rfl)
    (fun c t hck h1 h2 => h.excl k c t (Ne.symm hck) (hstake t h1) h2)
    (fun x hx => by rw [hF x hx]) (fun t ht => by rw [hT t ht])
    h.boxB h.tlive1 h.dead (fun a => by rw [hR a]) h.rone h.rempty
    (h.sok_keep k c' s.g (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ _ h2 => Or.inl h2) (fun _ h2 => Or.inl h2) hsown)

/-! ## Shares and stakes -/

/-- A lock holder's lock is its own table's, which is one. -/
theorem share_hold {c : Cpu} (hl : LocOK c) (hh : holdsL c) :
    c.l "l" = c.l "tab" ∧ c.l "tab" ≠ 0 ∧ c.pc ≠ 158 := by
  unfold holdsL hCp hIn hLu hCl hDp hGc hSc hCe hR1 hR2 hCm hUr hSz at hh
  rcases hh with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨(hl.lSrc (by omega)).trans (hl.srcTab (by omega)), hl.tabCp (by omega), by omega⟩
  · exact ⟨(hl.lIn (by omega)).trans (hl.fdtIn (by omega)), hl.tabIn (by omega), by omega⟩
  · exact ⟨(hl.lLu (by omega)).trans (hl.fdtLu (by omega)), hl.tabLu (by omega), by omega⟩
  · exact ⟨(hl.lCl (by omega)).trans (hl.fdtCl (by omega)), hl.tabCl (by omega), by omega⟩
  · exact ⟨(hl.lDp (by omega)).trans (hl.fdtDp (by omega)), hl.tabDp (by omega), by omega⟩
  · exact ⟨(hl.lGc (by omega)).trans (hl.fdtGc (by omega)), hl.tabGc (by omega), by omega⟩
  · exact ⟨(hl.lSc (by omega)).trans (hl.fdtSc (by omega)), hl.tabSc (by omega), by omega⟩
  · exact ⟨(hl.lCe (by omega)).trans (hl.fdtCe (by omega)), hl.tabCe (by omega), by omega⟩
  · exact ⟨(hl.lR1 (by omega)).trans (hl.fdtRs (by omega)), hl.tabRs (by omega), by omega⟩
  · exact ⟨(hl.lR2 (by omega)).trans (hl.fdtRs (by omega)), hl.tabRs (by omega), by omega⟩
  · exact ⟨(hl.lCm (by omega)).trans (hl.fdtRs (by omega)), hl.tabRs (by omega), by omega⟩
  · exact ⟨(hl.lUr (by omega)).trans (hl.fdtRs (by omega)), hl.tabRs (by omega), by omega⟩
  · exact ⟨(hl.lSz (by omega)).trans (hl.fdtSz (by omega)), hl.tabSz (by omega), by omega⟩

theorem count_pos_of_mem {a : Nat} {L : List Nat} (h : a ∈ L) : 1 ≤ L.count a :=
  List.count_pos_iff.2 h

/-- A CPU holds a share of its own table, except at the one pc where
the share is being moved to the round's drop. -/
theorem count_tab {c : Cpu} (h78 : c.pc ≠ 158) : 1 ≤ (heldT c).count (c.l "tab") :=
  count_pos_of_mem (by simp [heldT, h78])

/-- The copy's new table is a share of its copier. -/
theorem count_copy {c : Cpu} (hc : copyLive c) : 1 ≤ (heldT c).count (c.l "nt") := by
  have h4 : c.pc = 77 ∨ (79 ≤ c.pc ∧ c.pc ≤ 84) ∨ c.pc = 108 ∨ (110 ≤ c.pc ∧ c.pc ≤ 133) ∨
      ((c.pc = 134 ∨ c.pc = 135) ∧ c.l "bx" ≠ 0) := by
    unfold copyLive at hc; omega
  apply count_pos_of_mem
  simp [heldT, h4]

theorem Inv.refs_ge {s : Sys n} (h : Inv s) {t : Nat} (ht : 1 ≤ t) (k : Fin n) :
    (heldT (s.cpu k)).count t ≤ s.g "refs" t := by
  have e := h.tcount t ht
  have := cpuSum_ge s.cpu (fun c => (heldT c).count t) k
  omega

theorem Inv.refs_ge2 {s : Sys n} (h : Inv s) {t : Nat} (ht : 1 ≤ t) {j k : Fin n} (hjk : j ≠ k) :
    (heldT (s.cpu j)).count t + (heldT (s.cpu k)).count t ≤ s.g "refs" t := by
  have e := h.tcount t ht
  have := cpuSum_ge2 s.cpu (fun c => (heldT c).count t) hjk
  omega

theorem Inv.files_ge {s : Sys n} (h : Inv s) {x : Nat} (hx : 1 ≤ x) (k : Fin n) :
    (heldF (s.cpu k)).count x ≤ s.g "fcnt" x := by
  have e := h.fcount x hx
  have := cpuSum_ge s.cpu (fun c => (heldF c).count x) k
  omega

/-- A lock holder has a share of the table it locks. -/
theorem Inv.hold_share {s : Sys n} (h : Inv s) (c : Fin n) (hh : holdsL (s.cpu c)) :
    1 ≤ (s.cpu c).l "l" ∧ 1 ≤ (heldT (s.cpu c)).count ((s.cpu c).l "l") := by
  obtain ⟨e, hnz, h78⟩ := share_hold (h.loc c) hh
  rw [e]; exact ⟨by omega, count_tab h78⟩

/-- A table that one CPU shares is in no other CPU's copy, allocation
or teardown. -/
theorem Inv.shared_excl {s : Sys n} (h : Inv s) {k c : Fin n} (hck : c ≠ k) {t : Nat} (ht : 1 ≤ t)
    (hk : 1 ≤ (heldT (s.cpu k)).count t) :
    ¬ (copyLive (s.cpu c) ∧ (s.cpu c).l "nt" = t) ∧ ¬ (allocWin (s.cpu c) ∧ (s.cpu c).l "nt" = t) ∧
      ¬ (tearing (s.cpu c) ∧ (s.cpu c).l "fdt" = t) := by
  refine ⟨fun ⟨hc, e⟩ => ?_, fun ⟨hc, e⟩ => ?_, fun ⟨hc, e⟩ => ?_⟩
  · have h1 := (h.glob c).cpRefs hc; rw [e] at h1
    have h2 := count_copy hc; rw [e] at h2
    have h3 := h.refs_ge2 ht hck; omega
  · have h1 := ((h.glob c).alT hc).2.1; rw [e] at h1
    have := h.refs_ge ht k; omega
  · have h1 := ((h.glob c).tdTop hc).1; rw [e] at h1
    have := h.refs_ge ht k; omega

/-- A table that one CPU shares has no stake of another CPU's but its lock. -/
theorem Inv.shared_stake {s : Sys n} (h : Inv s) {k c : Fin n} (hck : c ≠ k) {t : Nat} (ht : 1 ≤ t)
    (hk : 1 ≤ (heldT (s.cpu k)).count t) (hs : stake (s.cpu c) t) :
    holdsL (s.cpu c) ∧ (s.cpu c).l "l" = t := by
  obtain ⟨h1, h2, h3⟩ := h.shared_excl hck ht hk
  rcases hs with hs | hs | hs | hs
  · exact hs
  · exact absurd hs h1
  · exact absurd hs h2
  · exact absurd hs h3

/-- A table with a share is allocated. -/
theorem Inv.live_of_share {s : Sys n} (h : Inv s) {t : Nat} (ht : 1 ≤ t) (htn : t ≤ NT) (k : Fin n)
    (hk : 1 ≤ (heldT (s.cpu k)).count t) : s.g "tlive" t = 1 := by
  have := h.refs_ge ht k
  have h1 := h.tlive1 t
  by_cases e : s.g "tlive" t = 0
  · have := (h.dead t ht htn e).1; omega
  · omega

/-! ## Steps by the word they write -/

/-- A store no other CPU's clauses read leaves their clauses. -/
theorem frame_set {s : Sys n} {k : Fin n} {w : String} {i v : Nat} (hfr : ∀ c, c ≠ k → ¬ readsAt (s.cpu c) w i) :
    ∀ c, c ≠ k → ∀ w' i', readsAt (s.cpu c) w' i' → (s.g.set w i v) w' i' = s.g w' i' := by
  intro c hck w' i' hr
  simp only [Store.set_def]
  split
  · rename_i he; obtain ⟨rfl, rfl⟩ := he; exact absurd hr (hfr c hck)
  · rfl

/-- A store to a word the counts and the table facts do not read
(the `current`, `state`, `owner` and flag words). -/
theorem Inv.step_irr {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (w : String) (i v : Nat)
    (hw : w ≠ "fcnt" ∧ w ≠ "slot" ∧ w ≠ "refs" ∧ w ≠ "box" ∧ w ≠ "tlive" ∧ w ≠ "resv" ∧ w ≠ "cap" ∧
      w ≠ "stor" ∧ w ≠ "slive")
    (hfr : ∀ c, c ≠ k → ¬ readsAt (s.cpu c) w i)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set w i v) c')
    (hexcl : ∀ c t, c ≠ k → stake c' t → stake (s.cpu c) t → False)
    (hsown : ∀ x, sown c' x → sown (s.cpu k) x)
    (hF : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t)
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g.set w i v, cpu := upd s.cpu k c' } := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9⟩ := hw
  have hset : ∀ w' i', w' ≠ w → (s.g.set w i v) w' i' = s.g w' i' := fun w' i' hne => by
    simp [Store.set_def, hne]
  refine h.step_nr k c' _ hid hloc hglob (frame_set hfr) hexcl (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (fun a => hset _ _ (Ne.symm w6)) (fun a => hset _ _ (Ne.symm w2)) hR
    (h.sok_set k c' w i v ⟨w7, w8, w9, w2, w6, w3, w5⟩ hsown)
  · rw [hset _ _ (Ne.symm w1), countBelow_set_other _ _ _ w2, hF x hx]
  · rw [hset _ _ (Ne.symm w3), hset _ _ (Ne.symm w4), hT t ht]
  · rw [hset _ _ (Ne.symm w4)]; exact h.boxB
  · intro t; rw [hset _ _ (Ne.symm w5)]; exact h.tlive1 t
  · intro t h1 h2 h3
    rw [hset _ _ (Ne.symm w5)] at h3
    obtain ⟨e1, e2⟩ := h.dead t h1 h2 h3
    exact ⟨by rw [hset _ _ (Ne.symm w3)]; exact e1, fun j hj => by rw [hset _ _ (Ne.symm w2)]; exact e2 j hj⟩

/-- A store to a file's count: the counts move as the CPU's references do. -/
theorem Inv.step_fcnt {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (y v : Nat)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "fcnt" y v) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hsown : ∀ x, sown c' x → sown (s.cpu k) x)
    (hF : ∀ x, 1 ≤ x → (if x = y then v else s.g "fcnt" x) + (heldF (s.cpu k)).count x =
                        s.g "fcnt" x + (heldF c').count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t)
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g.set "fcnt" y v, cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "fcnt" → (s.g.set "fcnt" y v) w' i' = s.g w' i' := fun w' i' hne => by
    simp [Store.set_def, hne]
  refine h.step_nr k c' _ hid hloc hglob (frame_set (fun c _ hr => by simp [readsAt] at hr))
    (fun c t hck h1 h2 => h.excl k c t (Ne.symm hck) (hstake t h1) h2) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (fun a => hset _ _ (by decide)) (fun a => hset _ _ (by decide)) hR
    (h.sok_set k c' "fcnt" y v (by decide) hsown)
  · have e := hF x hx
    rw [countBelow_set_other s.g "slot" "fcnt" (by decide)]
    simp only [Store.set_def, true_and]
    omega
  · rw [hset _ _ (by decide), hset _ _ (by decide), hT t ht]
  · rw [hset _ _ (by decide)]; exact h.boxB
  · intro t; rw [hset _ _ (by decide)]; exact h.tlive1 t
  · intro t h1 h2 h3
    rw [hset _ _ (by decide)] at h3
    obtain ⟨e1, e2⟩ := h.dead t h1 h2 h3
    exact ⟨by rw [hset _ _ (by decide)]; exact e1, fun j hj => by rw [hset _ _ (by decide)]; exact e2 j hj⟩

theorem rd_owner {c : Cpu} {i : Nat} (hr : readsAt c "owner" i) : holdsL c ∧ i = c.l "l" := by
  simp [readsAt] at hr; exact hr

theorem rd_refs {c : Cpu} {i : Nat} (hr : readsAt c "refs" i) :
    (copyLive c ∧ i = c.l "nt") ∨ (allocWin c ∧ i = c.l "nt") ∨ (tearing c ∧ i = c.l "fdt") := by
  simp [readsAt] at hr; exact hr

theorem rd_tlive {c : Cpu} {i : Nat} (hr : readsAt c "tlive" i) :
    (allocWin c ∧ i = c.l "nt") ∨ (tearing c ∧ i = c.l "fdt") := by
  simp [readsAt] at hr; exact hr

/-- A table a CPU has a stake in is one, and allocated. -/
theorem Inv.stake_live {s : Sys n} (h : Inv s) (k : Fin n) {t : Nat} (hs : stake (s.cpu k) t) :
    1 ≤ t ∧ t ≤ NT ∧ s.g "tlive" t = 1 := by
  have hl := h.loc k
  rcases hs with ⟨hh, e⟩ | ⟨hc, e⟩ | ⟨ha, e⟩ | ⟨ht, e⟩
  · obtain ⟨e1, hnz, h78⟩ := share_hold hl hh
    have h1 : 1 ≤ t := by rw [← e, e1]; omega
    have h2 : t ≤ NT := by rw [← e, e1]; exact hl.bTab
    refine ⟨h1, h2, h.live_of_share h1 h2 k ?_⟩
    rw [← e, e1]; exact count_tab h78
  · have h1 : 1 ≤ t := by rw [← e]; have := hc.2; omega
    have h2 : t ≤ NT := by rw [← e]; exact hl.bNt
    refine ⟨h1, h2, h.live_of_share h1 h2 k ?_⟩
    rw [← e]; exact count_copy hc
  · have hnz := hl.ntNZ (by unfold allocWin at ha; omega)
    refine ⟨by rw [← e]; omega, by rw [← e]; exact hl.bNt, ?_⟩
    rw [← e]; exact ((h.glob k).alT ha).1
  · have hp : 700 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 728 := by unfold tearing at ht; omega
    have e1 := hl.fdtPt hp
    have hnz := hl.ptNZ (by omega)
    refine ⟨by rw [← e, e1]; omega, by rw [← e]; exact hl.bFdt, ?_⟩
    rw [← e]; exact ((h.glob k).tdTop ht).2
theorem rd_slot_e {c : Cpu} {i : Nat} (hr : readsAt c "slot" i) :
    ∃ t, stake c t ∧ t * 1024 ≤ i ∧ i < t * 1024 + 1024 := by
  simp [readsAt] at hr; exact hr
theorem rd_resv_e {c : Cpu} {i : Nat} (hr : readsAt c "resv" i) :
    ∃ t, stake c t ∧ t * 1024 ≤ i ∧ i < t * 1024 + 1024 := by
  simp [readsAt] at hr; exact hr
theorem rd_clx_e {c : Cpu} {i : Nat} (hr : readsAt c "cloex" i) :
    ∃ t, stake c t ∧ t * 1024 ≤ i ∧ i < t * 1024 + 1024 := by
  simp [readsAt] at hr; exact hr
theorem rd_cap_e {c : Cpu} {i : Nat} (hr : readsAt c "cap" i) : stake c i := by
  simp [readsAt] at hr; exact hr
theorem rd_stor_e {c : Cpu} {i : Nat} (hr : readsAt c "stor" i) : stake c i := by
  simp [readsAt] at hr; exact hr
theorem rd_slive_e {c : Cpu} {i : Nat} (hr : readsAt c "slive" i) : sown c i := by
  simp [readsAt] at hr; exact hr
theorem rd_pw_e {c : Cpu} {w : String} {i : Nat} (hw : w = "pslot" ∨ w = "pclx" ∨ w = "prsv")
    (hr : readsAt c w i) : ∃ x, sreads c x ∧ x * 1024 ≤ i ∧ i < x * 1024 + 1024 := by
  rcases hw with rfl | rfl | rfl <;> (simp [readsAt] at hr; exact hr)

/-- A store to a slot or a mark of a table, below its size unless it
stores nothing, leaves the size's and the storages' clauses. -/
theorem Inv.sok_word {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (w : String) (t j v : Nat)
    (hw : w = "slot" ∨ w = "resv") (hj : j < 1024) (hcap : v ≠ 0 → j < s.g "cap" t)
    (hsown : ∀ x, sown c' x → sown (s.cpu k) x) : SOK s k c' (s.g.set w (t * 1024 + j) v) := by
  have hset : ∀ w' i', w' ≠ w → (s.g.set w (t * 1024 + j) v) w' i' = s.g w' i' := fun w' i' hne => by
    simp [Store.set_def, hne]
  have n1 : "cap" ≠ w := by rcases hw with rfl | rfl <;> decide
  have n2 : "stor" ≠ w := by rcases hw with rfl | rfl <;> decide
  have n3 : "slive" ≠ w := by rcases hw with rfl | rfl <;> decide
  have n4 : "refs" ≠ w := by rcases hw with rfl | rfl <;> decide
  have hk := h.sok_keep k c' s.g (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ h2 => Or.inl h2) (fun _ h2 => Or.inl h2) hsown
  have n5 : "tlive" ≠ w := by rcases hw with rfl | rfl <;> decide
  refine ⟨fun t' j' h1 h2 => ?_, fun t' h1 h2 => ?_, fun t' h1 h2 h3 => ?_, hk.sx, fun x t' hs => ?_,
    fun c x t' hc hs => ?_, fun t' t'' hne h0 => ?_, fun t' h0 => ?_⟩
  · rw [hset _ _ n1] at h1
    obtain ⟨z1, z2⟩ := h.capZ t' j' h1 h2
    have hv0 : t' * 1024 + j' = t * 1024 + j → v = 0 := fun e => by
      have e1 : t' = t := by omega
      have e2 : j' = j := by omega
      subst e1; subst e2
      exact Classical.byContradiction fun hv => by have := hcap hv; omega
    simp only [Store.set_def]
    constructor
    · split
      · rename_i e; exact hv0 e.2
      · exact z1
    · split
      · rename_i e; exact hv0 e.2
      · exact z2
  · rw [hset _ _ n4] at h2; rw [hset _ _ n1, hset _ _ n2]; exact h.tinit t' h1 h2
  · rw [hset _ _ n5] at h3; rw [hset _ _ n2]; exact h.deadS t' h1 h2 h3
  · rw [hset _ _ n2]; exact hk.spk x t' hs
  · rw [hset _ _ n2]; exact hk.spo c x t' hc hs
  · rw [hset _ _ n2] at h0; rw [hset _ _ n2, hset _ _ n2]; exact h.sinj t' t'' hne h0
  · rw [hset _ _ n2] at h0; rw [hset _ _ n2, hset _ _ n3]; exact h.storL t' h0

/-- A store to a slot of a table the CPU has the stake in, below the
bound: the count moves by the old and the new file, against the CPU's
references. -/
theorem Inv.step_slot {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t j v : Nat)
    (hj : j < 1024) (hst : stake (s.cpu k) t)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "slot" (t * 1024 + j) v) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hsown : ∀ x, sown c' x → sown (s.cpu k) x)
    (hF : ∀ x, 1 ≤ x → (heldF c').count x + (if v = x then 1 else 0) =
                        (heldF (s.cpu k)).count x + (if s.g "slot" (t * 1024 + j) = x then 1 else 0))
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t)
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a)
    (hv : v ≠ 0 → s.g "resv" (t * 1024 + j) = 0)
    (hcap : v ≠ 0 → j < s.g "cap" t) :
    Inv { s with g := s.g.set "slot" (t * 1024 + j) v, cpu := upd s.cpu k c' } := by
  obtain ⟨-, htn, hlive⟩ := h.stake_live k hst
  have hset : ∀ w' i', w' ≠ "slot" → (s.g.set "slot" (t * 1024 + j) v) w' i' = s.g w' i' := fun w' i' hne => by
    simp [Store.set_def, hne]
  refine h.step_gen k c' _ hid hloc hglob (frame_set (fun c hck hr => ?_))
    (fun c t hck h1 h2 => h.excl k c t (Ne.symm hck) (hstake t h1) h2) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (fun a => by rw [hset _ _ (by decide), hR a]) (fun a => by rw [hset _ _ (by decide)]; exact h.rone a)
    (fun a ha => ?_) (h.sok_word k c' "slot" t j v (Or.inl rfl) hj hcap hsown)
  · obtain ⟨t', ht', h1, h2⟩ := rd_slot_e hr
    have e : t' = t := by omega
    subst e
    exact h.excl k c t' (Ne.symm hck) hst ht'
  · have e := hF x hx
    have e2 := countBelow_set s.g "slot" x (t * 1024 + j) v SB (by simp only [SB, FDMAX, NT] at htn ⊢; omega)
    rw [hset _ _ (by decide)]
    omega
  · rw [hset _ _ (by decide), hset _ _ (by decide), hT t ht]
  · rw [hset _ _ (by decide)]; exact h.boxB
  · intro t; rw [hset _ _ (by decide)]; exact h.tlive1 t
  · intro t' h1 h2 h3
    rw [hset _ _ (by decide)] at h3
    obtain ⟨e1, e2⟩ := h.dead t' h1 h2 h3
    refine ⟨by rw [hset _ _ (by decide)]; exact e1, fun j' hj' => ?_⟩
    have hne : t' ≠ t := fun e => by rw [e, hlive] at h3; omega
    simp only [Store.set_def, true_and]
    split
    · omega
    · exact e2 j' hj'
  · rw [hset _ _ (by decide)] at ha
    simp only [Store.set_def, true_and]
    split
    · rename_i e; rw [e] at ha
      exact Classical.byContradiction fun hv' => ha (hv hv')
    · exact h.rempty a ha

/-- Where a CPU holds a slot reserved, the table is its own, and one. -/
theorem rs_tab {c : Cpu} (hl : LocOK c)
    (hp : (464 ≤ c.pc ∧ c.pc ≤ 656) ∨ (927 ≤ c.pc ∧ c.pc ≤ 1144) ∨ (1146 ≤ c.pc ∧ c.pc ≤ 1232) ∨
      ((c.pc = 1130 ∨ c.pc = 1144 ∨ c.pc = 1145) ∧ c.l "pr" < 18446744073709547521)) :
    c.l "fdt" = c.l "tab" ∧ c.l "tab" ≠ 0 := by
  rcases hp with h | h | h | ⟨h, hpr⟩
  · exact ⟨hl.fdtRs (by omega), hl.tabRs (by omega)⟩
  · exact ⟨hl.fdtRs (by omega), hl.tabRs (by omega)⟩
  · exact ⟨hl.fdtRs (by omega), hl.tabRs (by omega)⟩
  · have := hl.jB h; omega

/-- A reservation is of a slot of the CPU's own table. -/
theorem heldR_tab {c : Cpu} (hl : LocOK c) {a : Nat} (hm : a ∈ heldR c) :
    ∃ j, j < 1024 ∧ a = c.l "tab" * 1024 + j ∧ c.l "tab" ≠ 0 ∧ c.pc ≠ 158 := by
  unfold heldR at hm
  simp only [List.mem_append, or_assoc] at hm
  rcases hm with hm | hm | hm | hm | hm | hm
  · split at hm
    · rename_i hc; rw [List.mem_singleton] at hm
      obtain ⟨e1, e2⟩ := rs_tab hl (by omega)
      exact ⟨_, hl.iR1b (by omega), by rw [hm, e1], e2, by omega⟩
    · simp at hm
  · split at hm
    · rename_i hc; rw [List.mem_singleton] at hm
      obtain ⟨e1, e2⟩ := rs_tab hl (by omega)
      exact ⟨_, hc.2, by rw [hm, e1], e2, by omega⟩
    · simp at hm
  · split at hm
    · rename_i hc; rw [List.mem_singleton] at hm
      obtain ⟨e1, e2⟩ := rs_tab hl (by omega)
      exact ⟨_, hc.2, by rw [hm, e1], e2, by omega⟩
    · simp at hm
  · split at hm
    · rename_i hc; rw [List.mem_singleton] at hm
      obtain ⟨e1, e2⟩ := rs_tab hl (by omega)
      exact ⟨_, hl.iR2b (by omega), by rw [hm, e1], e2, by omega⟩
    · simp at hm
  · split at hm
    · rename_i hc; rw [List.mem_singleton] at hm
      obtain ⟨e1, e2⟩ := rs_tab hl (by omega)
      exact ⟨_, hc.2, by rw [hm, e1], e2, by omega⟩
    · simp at hm
  · split at hm
    · rename_i hc; rw [List.mem_singleton] at hm
      obtain ⟨e1, e2⟩ := rs_tab hl (by omega)
      exact ⟨_, hc.2, by rw [hm, e1], e2, by omega⟩
    · simp at hm

/-- Who holds a slot of a table reserved holds a share of the table. -/
theorem Inv.resv_share {s : Sys n} (h : Inv s) (c : Fin n) {t j : Nat} (hj : j < 1024)
    (hc : 1 ≤ (heldR (s.cpu c)).count (t * 1024 + j)) :
    1 ≤ t ∧ 1 ≤ (heldT (s.cpu c)).count t := by
  obtain ⟨j', hj', e, hnz, h78⟩ := heldR_tab (h.loc c) (List.count_pos_iff.1 hc)
  have et : t = (s.cpu c).l "tab" := by omega
  rw [et]
  exact ⟨by omega, count_tab h78⟩

/-- The test's first slot is held from its reserve to the store that
takes its mark away. -/
theorem held_ra {c : Cpu}
    (hp : (536 ≤ c.pc ∧ c.pc ≤ 635) ∨ (640 ≤ c.pc ∧ c.pc ≤ 650) ∨ (1024 ≤ c.pc ∧ c.pc ≤ 1115) ∨
      (1146 ≤ c.pc ∧ c.pc ≤ 1164) ∨ (1193 ≤ c.pc ∧ c.pc ≤ 1211))
    (hra : c.l "ra" < 1024) (e : c.l "fd" = c.l "ra") :
    1 ≤ (heldR c).count (c.l "fdt" * 1024 + c.l "fd") := by
  have h3 : ((536 ≤ c.pc ∧ c.pc ≤ 635) ∨ (640 ≤ c.pc ∧ c.pc ≤ 650) ∨ (653 ≤ c.pc ∧ c.pc ≤ 654) ∨
       (1024 ≤ c.pc ∧ c.pc ≤ 1115) ∨ ((c.pc = 1130 ∨ c.pc = 1144 ∨
         c.pc = 1145) ∧ c.l "pr" < 18446744073709547521) ∨
       (1146 ≤ c.pc ∧ c.pc ≤ 1164) ∨ (1193 ≤ c.pc ∧ c.pc ≤ 1211)) ∧
      c.l "ra" < 1024 := ⟨by omega, hra⟩
  apply count_pos_of_mem
  simp [heldR, h3, e]

/-- The fourteenth operation's second slot likewise. -/
theorem held_rb {c : Cpu} (hp : (1146 ≤ c.pc ∧ c.pc ≤ 1177) ∨ (1193 ≤ c.pc ∧ c.pc ≤ 1228))
    (hrb : c.l "rb" < 1024) (e : c.l "fd" = c.l "rb") :
    1 ≤ (heldR c).count (c.l "fdt" * 1024 + c.l "fd") := by
  have h3 : ((610 ≤ c.pc ∧ c.pc ≤ 652) ∨ (1096 ≤ c.pc ∧ c.pc ≤ 1103) ∨
       ((c.pc = 1130 ∨ c.pc = 1144 ∨ c.pc = 1145) ∧ c.l "pr" < 18446744073709547521) ∨
       (1146 ≤ c.pc ∧ c.pc ≤ 1177) ∨ (1193 ≤ c.pc ∧ c.pc ≤ 1228)) ∧
      c.l "rb" < 1024 := ⟨by omega, hrb⟩
  apply count_pos_of_mem
  simp [heldR, h3, e]

/-- A slot a CPU holds reserved is marked. -/
theorem Inv.resv_own {s : Sys n} (h : Inv s) (k : Fin n) {a : Nat} (hc : 1 ≤ (heldR (s.cpu k)).count a) :
    s.g "resv" a = 1 := by
  have e := h.rcount a
  have := cpuSum_ge s.cpu (fun c => (heldR c).count a) k
  have := h.rone a
  omega

/-- A table no other CPU shares has no slot reserved but this CPU's. -/
theorem Inv.resv_none {s : Sys n} (h : Inv s) (k : Fin n) {t j : Nat} (hj : j < 1024)
    (hk : (heldR (s.cpu k)).count (t * 1024 + j) = 0)
    (ho : ∀ c, c ≠ k → (heldT (s.cpu c)).count t = 0) : s.g "resv" (t * 1024 + j) = 0 := by
  rw [h.rcount]
  refine cpuSum_eq_zero fun c => ?_
  show (heldR (s.cpu c)).count (t * 1024 + j) = 0
  by_cases hck : c = k
  · rw [hck]; exact hk
  · have h0 := ho c hck
    apply Classical.byContradiction
    intro hne
    have := (h.resv_share c (t := t) hj (by omega)).2
    omega

/-- The copy's new table has no slot reserved: nobody else shares it. -/
theorem Inv.copy_resv {s : Sys n} (h : Inv s) (k : Fin n) (hc : copyLive (s.cpu k)) {j : Nat} (hj : j < 1024)
    (hk : heldR (s.cpu k) = []) : s.g "resv" ((s.cpu k).l "nt" * 1024 + j) = 0 := by
  have h1 : 1 ≤ (s.cpu k).l "nt" := by have := hc.2; omega
  refine h.resv_none k hj (by rw [hk]; rfl) (fun c hck => ?_)
  have r1 := (h.glob k).cpRefs hc
  have c1 := count_copy hc
  have := h.refs_ge2 h1 hck
  omega

/-- A store to a mark of a table the CPU has the stake in: `o` is the
mark before, `v` after; the CPU's reservations move with it, and a
mark set is of an empty slot. -/
theorem Inv.step_resv {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t j v o : Nat)
    (hj : j < 1024) (hst : stake (s.cpu k) t)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "resv" (t * 1024 + j) v) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hsown : ∀ x, sown c' x → sown (s.cpu k) x)
    (hF : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t)
    (hold : s.g "resv" (t * 1024 + j) = o) (hv1 : v ≤ 1)
    (hvz : v ≠ 0 → s.g "slot" (t * 1024 + j) = 0)
    (hR : ∀ a, (heldR c').count a + (if a = t * 1024 + j then o else 0) =
               (heldR (s.cpu k)).count a + (if a = t * 1024 + j then v else 0))
    (hcap : v ≠ 0 → j < s.g "cap" t) :
    Inv { s with g := s.g.set "resv" (t * 1024 + j) v, cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "resv" → (s.g.set "resv" (t * 1024 + j) v) w' i' = s.g w' i' := fun w' i' hne => by
    simp [Store.set_def, hne]
  refine h.step_gen k c' _ hid hloc hglob (frame_set (fun c hck hr => ?_))
    (fun c t hck h1 h2 => h.excl k c t (Ne.symm hck) (hstake t h1) h2) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (fun a => ?_) (fun a => ?_) (fun a ha => ?_) (h.sok_word k c' "resv" t j v (Or.inr rfl) hj hcap hsown)
  · obtain ⟨t', ht', h1, h2⟩ := rd_resv_e hr
    have e : t' = t := by omega
    subst e
    exact h.excl k c t' (Ne.symm hck) hst ht'
  · rw [hset _ _ (by decide), countBelow_set_other _ _ _ (by decide), hF x hx]
  · rw [hset _ _ (by decide), hset _ _ (by decide), hT t ht]
  · rw [hset _ _ (by decide)]; exact h.boxB
  · intro t; rw [hset _ _ (by decide)]; exact h.tlive1 t
  · intro t' h1 h2 h3
    rw [hset _ _ (by decide)] at h3
    obtain ⟨e1, e2⟩ := h.dead t' h1 h2 h3
    exact ⟨by rw [hset _ _ (by decide)]; exact e1, fun j hj => by rw [hset _ _ (by decide)]; exact e2 j hj⟩
  · have e := hR a
    simp only [Store.set_def, true_and]
    split
    · rename_i ea; subst ea; simp only [ite_true] at e; omega
    · rename_i ea; simp only [ea, ite_false] at e; omega
  · simp only [Store.set_def, true_and]
    split
    · exact hv1
    · exact h.rone a
  · rw [hset _ _ (by decide)]
    simp only [Store.set_def, true_and] at ha
    split at ha
    · rename_i ea; rw [ea]; exact hvz ha
    · exact h.rempty a ha

/-- No other CPU's clauses read a word: a store to it, or to an
irrelevant one, leaves theirs. -/
theorem Inv.excl_mono {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t) :
    ∀ c t, c ≠ k → stake c' t → stake (s.cpu c) t → False :=
  fun c t hck h1 h2 => h.excl k c t (Ne.symm hck) (hstake t h1) h2

/-- A box exchange that succeeds: the share moves from the CPU to the box. -/
theorem Inv.step_box {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (X : Nat) (hX : X ≤ NT)
    (hb : s.g "box" 0 = 0)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "box" 0 X) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hsown : ∀ x, sown c' x → sown (s.cpu k) x)
    (hF : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t + (if X = t then 1 else 0) = (heldT (s.cpu k)).count t)
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g.set "box" 0 X, cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "box" → (s.g.set "box" 0 X) w' i' = s.g w' i' := fun w' i' hne => by
    simp [Store.set_def, hne]
  refine h.step_nr k c' _ hid hloc hglob (frame_set (fun c _ hr => by simp [readsAt] at hr))
    (h.excl_mono k c' hstake) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (fun a => hset _ _ (by decide)) (fun a => hset _ _ (by decide)) hR
    (h.sok_set k c' "box" 0 X (by decide) hsown)
  · rw [hset _ _ (by decide), countBelow_set_other _ _ _ (by decide), hF x hx]
  · have e := hT t ht
    rw [hset _ _ (by decide)]
    simp only [Store.set_def, and_self, ite_true, hb]
    have : (0 = t) = False := by simp; omega
    simp only [this, ite_false]; omega
  · simp only [Store.set_def, and_self, ite_true]; exact hX
  · intro t; rw [hset _ _ (by decide)]; exact h.tlive1 t
  · intro t h1 h2 h3
    rw [hset _ _ (by decide)] at h3
    obtain ⟨e1, e2⟩ := h.dead t h1 h2 h3
    exact ⟨by rw [hset _ _ (by decide)]; exact e1, fun j hj => by rw [hset _ _ (by decide)]; exact e2 j hj⟩

/-- The take: the box's share becomes the CPU's table. -/
theorem Inv.step_take {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "box" 0 0) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hsown : ∀ x, sown c' x → sown (s.cpu k) x)
    (hF : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t + (if s.g "box" 0 = t then 1 else 0))
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g.set "box" 0 0, cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "box" → (s.g.set "box" 0 0) w' i' = s.g w' i' := fun w' i' hne => by
    simp [Store.set_def, hne]
  refine h.step_nr k c' _ hid hloc hglob (frame_set (fun c _ hr => by simp [readsAt] at hr))
    (h.excl_mono k c' hstake) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (fun a => hset _ _ (by decide)) (fun a => hset _ _ (by decide)) hR
    (h.sok_set k c' "box" 0 0 (by decide) hsown)
  · rw [hset _ _ (by decide), countBelow_set_other _ _ _ (by decide), hF x hx]
  · have e := hT t ht
    rw [hset _ _ (by decide)]
    simp only [Store.set_def, and_self, ite_true]
    have : (0 = t) = False := by simp; omega
    simp only [this, ite_false]; omega
  · simp only [Store.set_def, and_self, ite_true]; omega
  · intro t; rw [hset _ _ (by decide)]; exact h.tlive1 t
  · intro t h1 h2 h3
    rw [hset _ _ (by decide)] at h3
    obtain ⟨e1, e2⟩ := h.dead t h1 h2 h3
    exact ⟨by rw [hset _ _ (by decide)]; exact e1, fun j hj => by rw [hset _ _ (by decide)]; exact e2 j hj⟩

/-- fdtable_get: one more share of a table the CPU shares. -/
theorem Inv.step_get {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t0 : Nat)
    (h1 : 1 ≤ t0) (hb : t0 ≤ NT) (hsh : 1 ≤ (heldT (s.cpu k)).count t0)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "refs" t0 (s.g "refs" t0 + 1)) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hsown : ∀ x, sown c' x → sown (s.cpu k) x)
    (hF : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t + (if t = t0 then 1 else 0))
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g.set "refs" t0 (s.g "refs" t0 + 1), cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "refs" → (s.g.set "refs" t0 (s.g "refs" t0 + 1)) w' i' = s.g w' i' :=
    fun w' i' hne => by simp [Store.set_def, hne]
  refine h.step_nr k c' _ hid hloc hglob (frame_set (fun c hck hr => ?_))
    (h.excl_mono k c' hstake) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (fun a => hset _ _ (by decide)) (fun a => hset _ _ (by decide)) hR
    (h.sok_keep k c' _ (fun _ => hset _ _ (by decide)) (fun _ => hset _ _ (by decide))
      (fun _ => hset _ _ (by decide)) (fun _ => hset _ _ (by decide)) (fun _ => hset _ _ (by decide))
      (fun t _ h2 => Or.inl (by
        by_cases e2 : t = t0
        · rw [e2]; have := h.refs_ge h1 k; omega
        · simpa [Store.set_def, e2] using h2))
      (fun t h2 => Or.inl (by rw [hset _ _ (by decide)] at h2; exact h2)) hsown)
  · obtain ⟨n1, n2, n3⟩ := h.shared_excl hck h1 hsh
    rcases rd_refs hr with ⟨a, e⟩ | ⟨a, e⟩ | ⟨a, e⟩
    · exact n1 ⟨a, e.symm⟩
    · exact n2 ⟨a, e.symm⟩
    · exact n3 ⟨a, e.symm⟩
  · rw [hset _ _ (by decide), countBelow_set_other _ _ _ (by decide), hF x hx]
  · have e := hT t ht
    simp only [Store.set_def, true_and, String.reduceEq, false_and, ite_false]
    split
    · rename_i ht0; subst ht0; simp only [ite_true] at e; omega
    · rename_i ht0; simp only [ht0, ite_false] at e; omega
  · rw [hset _ _ (by decide)]; exact h.boxB
  · intro t; rw [hset _ _ (by decide)]; exact h.tlive1 t
  · intro t h2 h3 h4
    rw [hset _ _ (by decide)] at h4
    have hne : t ≠ t0 := fun e => by rw [e, h.live_of_share h1 hb k hsh] at h4; omega
    obtain ⟨e1, e2⟩ := h.dead t h2 h3 h4
    refine ⟨?_, fun j hj => by rw [hset _ _ (by decide)]; exact e2 j hj⟩
    simp only [Store.set_def, true_and, hne, ite_false]; exact e1

/-- fdtable_put's exchange that succeeds: one share fewer; the last
makes the CPU the table's closer. -/
theorem Inv.step_tput {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t0 ov : Nat)
    (e : s.g "refs" t0 = ov) (h1 : 1 ≤ t0) (hb : t0 ≤ NT) (hsh : 1 ≤ (heldT (s.cpu k)).count t0)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "refs" t0 (ov - 1)) c')
    (hnew : ∀ t, stake c' t → stake (s.cpu k) t ∨ (ov = 1 ∧ t = t0))
    (hsown : ∀ x, sown c' x → sown (s.cpu k) x)
    (hF : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t + (if t = t0 then 1 else 0) = (heldT (s.cpu k)).count t)
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g.set "refs" t0 (ov - 1), cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "refs" → (s.g.set "refs" t0 (ov - 1)) w' i' = s.g w' i' :=
    fun w' i' hne => by simp [Store.set_def, hne]
  have hge := h.refs_ge h1 k
  refine h.step_nr k c' _ hid hloc hglob (frame_set (fun c hck hr => ?_))
    (fun c t hck h2 h3 => ?_) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (fun a => hset _ _ (by decide)) (fun a => hset _ _ (by decide)) hR
    (h.sok_keep k c' _ (fun _ => hset _ _ (by decide)) (fun _ => hset _ _ (by decide))
      (fun _ => hset _ _ (by decide)) (fun _ => hset _ _ (by decide)) (fun _ => hset _ _ (by decide))
      (fun t _ h2 => Or.inl (by
        by_cases e2 : t = t0
        · rw [e2]; omega
        · simpa [Store.set_def, e2] using h2))
      (fun t h2 => Or.inl (by rw [hset _ _ (by decide)] at h2; exact h2)) hsown)
  · obtain ⟨n1, n2, n3⟩ := h.shared_excl hck h1 hsh
    rcases rd_refs hr with ⟨a, e'⟩ | ⟨a, e'⟩ | ⟨a, e'⟩
    · exact n1 ⟨a, e'.symm⟩
    · exact n2 ⟨a, e'.symm⟩
    · exact n3 ⟨a, e'.symm⟩
  · rcases hnew t h2 with h4 | ⟨h4, rfl⟩
    · exact h.excl k c t (Ne.symm hck) h4 h3
    · obtain ⟨hh, e2⟩ := h.shared_stake hck h1 hsh h3
      obtain ⟨-, hc⟩ := h.hold_share c hh
      rw [e2] at hc
      have := h.refs_ge2 h1 hck; omega
  · rw [hset _ _ (by decide), countBelow_set_other _ _ _ (by decide), hF x hx]
  · have e2 := hT t ht
    simp only [Store.set_def, true_and, String.reduceEq, false_and, ite_false]
    split
    · rename_i ht0; subst ht0; simp only [ite_true] at e2; omega
    · rename_i ht0; simp only [ht0, ite_false] at e2; omega
  · rw [hset _ _ (by decide)]; exact h.boxB
  · intro t; rw [hset _ _ (by decide)]; exact h.tlive1 t
  · intro t h2 h3 h4
    rw [hset _ _ (by decide)] at h4
    have hne : t ≠ t0 := fun e' => by rw [e', h.live_of_share h1 hb k hsh] at h4; omega
    obtain ⟨e1, e2⟩ := h.dead t h2 h3 h4
    refine ⟨?_, fun j hj => by rw [hset _ _ (by decide)]; exact e2 j hj⟩
    simp only [Store.set_def, true_and, hne, ite_false]; exact e1

/-- The allocator's claim of a table not allocated. -/
theorem Inv.step_tlive {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t0 : Nat)
    (e : s.g "tlive" t0 = 0) (h1 : 1 ≤ t0) (hb : t0 ≤ NT)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "tlive" t0 1) c')
    (hnew : ∀ t, stake c' t → stake (s.cpu k) t ∨ t = t0)
    (hsown : ∀ x, sown c' x → sown (s.cpu k) x)
    (hF : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t)
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g.set "tlive" t0 1, cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "tlive" → (s.g.set "tlive" t0 1) w' i' = s.g w' i' :=
    fun w' i' hne => by simp [Store.set_def, hne]
  obtain ⟨d1, d2⟩ := h.dead t0 h1 hb e
  refine h.step_nr k c' _ hid hloc hglob (frame_set (fun c hck hr => ?_))
    (fun c t hck h2 h3 => ?_) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (fun a => hset _ _ (by decide)) (fun a => hset _ _ (by decide)) hR
    (h.sok_keep k c' _ (fun _ => hset _ _ (by decide)) (fun _ => hset _ _ (by decide))
      (fun _ => hset _ _ (by decide)) (fun _ => hset _ _ (by decide)) (fun _ => hset _ _ (by decide))
      (fun t _ h2 => Or.inl (by rw [hset _ _ (by decide)] at h2; exact h2))
      (fun t h2 => Or.inl (by
        by_cases e2 : t = t0
        · rw [e2] at h2; simp [Store.set_def] at h2
        · simpa [Store.set_def, e2] using h2)) hsown)
  · rcases rd_tlive hr with ⟨a, e'⟩ | ⟨a, e'⟩
    · have := ((h.glob c).alT a).1; rw [← e', e] at this; omega
    · have := ((h.glob c).tdTop a).2; rw [← e', e] at this; omega
  · rcases hnew t h2 with h4 | rfl
    · exact h.excl k c t (Ne.symm hck) h4 h3
    · rcases h3 with ⟨hh, e2⟩ | ⟨a, e2⟩ | ⟨a, e2⟩ | ⟨a, e2⟩
      · obtain ⟨-, hc⟩ := h.hold_share c hh
        rw [e2] at hc
        have := h.refs_ge h1 c; omega
      · have := (h.glob c).cpRefs a; rw [e2, d1] at this; omega
      · have := ((h.glob c).alT a).1; rw [e2, e] at this; omega
      · have := ((h.glob c).tdTop a).2; rw [e2, e] at this; omega
  · rw [hset _ _ (by decide), countBelow_set_other _ _ _ (by decide), hF x hx]
  · rw [hset _ _ (by decide), hset _ _ (by decide), hT t ht]
  · rw [hset _ _ (by decide)]; exact h.boxB
  · intro t; simp only [Store.set_def, true_and]; split <;> (try exact h.tlive1 t); omega
  · intro t h2 h3 h4
    have hne : t ≠ t0 := fun e' => by subst e'; simp [Store.set_def] at h4
    simp only [Store.set_def, true_and, hne, ite_false] at h4
    obtain ⟨e1, e2⟩ := h.dead t h2 h3 h4
    exact ⟨by rw [hset _ _ (by decide)]; exact e1, fun j hj => by rw [hset _ _ (by decide)]; exact e2 j hj⟩

/-- The allocator's count store: the claimed table gets its share. -/
theorem Inv.step_refs1 {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t0 : Nat)
    (ha : allocWin (s.cpu k)) (et : (s.cpu k).l "nt" = t0)
    (hin : Sz (s.g "cap" t0) ∧ s.g "stor" t0 ≠ 0)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "refs" t0 1) c')
    (hnew : ∀ t, stake c' t → stake (s.cpu k) t)
    (hsown : ∀ x, sown c' x → sown (s.cpu k) x)
    (hF : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t + (if t = t0 then 1 else 0))
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g.set "refs" t0 1, cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "refs" → (s.g.set "refs" t0 1) w' i' = s.g w' i' :=
    fun w' i' hne => by simp [Store.set_def, hne]
  have hst : stake (s.cpu k) t0 := et ▸ stake_alloc ha
  obtain ⟨a1, a2, -⟩ := (h.glob k).alT ha
  rw [et] at a1 a2
  refine h.step_nr k c' _ hid hloc hglob (frame_set (fun c hck hr => ?_))
    (fun c t hck h2 h3 => ?_) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (fun a => hset _ _ (by decide)) (fun a => hset _ _ (by decide)) hR
    (h.sok_keep k c' _ (fun _ => hset _ _ (by decide)) (fun _ => hset _ _ (by decide))
      (fun _ => hset _ _ (by decide)) (fun _ => hset _ _ (by decide)) (fun _ => hset _ _ (by decide))
      (fun t _ h2 => by
        by_cases e2 : t = t0
        · rw [e2]; exact Or.inr hin
        · exact Or.inl (by simpa [Store.set_def, e2] using h2))
      (fun t h2 => Or.inl (by rw [hset _ _ (by decide)] at h2; exact h2)) hsown)
  · rcases rd_refs hr with ⟨a, e'⟩ | ⟨a, e'⟩ | ⟨a, e'⟩
    · exact h.excl k c t0 (Ne.symm hck) hst (e' ▸ stake_copy a)
    · exact h.excl k c t0 (Ne.symm hck) hst (e' ▸ stake_alloc a)
    · exact h.excl k c t0 (Ne.symm hck) hst (e' ▸ stake_tear a)
  · exact h.excl k c t (Ne.symm hck) (hnew t h2) h3
  · rw [hset _ _ (by decide), countBelow_set_other _ _ _ (by decide), hF x hx]
  · have e2 := hT t ht
    simp only [Store.set_def, true_and, String.reduceEq, false_and, ite_false]
    split
    · rename_i ht0; subst ht0; simp only [ite_true] at e2; omega
    · rename_i ht0; simp only [ht0, ite_false] at e2; omega
  · rw [hset _ _ (by decide)]; exact h.boxB
  · intro t; rw [hset _ _ (by decide)]; exact h.tlive1 t
  · intro t h2 h3 h4
    rw [hset _ _ (by decide)] at h4
    have hne : t ≠ t0 := fun e' => by rw [e', a1] at h4; omega
    obtain ⟨e1, e2⟩ := h.dead t h2 h3 h4
    refine ⟨?_, fun j hj => by rw [hset _ _ (by decide)]; exact e2 j hj⟩
    simp only [Store.set_def, true_and, hne, ite_false]; exact e1

/-- The free of a table its closer has emptied. -/
theorem Inv.step_free {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t0 : Nat)
    (ht : tearing (s.cpu k)) (et : (s.cpu k).l "fdt" = t0)
    (hs0 : s.g "stor" t0 = 0)
    (hz : ∀ j, j < 1024 → s.g "slot" (t0 * 1024 + j) = 0)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "tlive" t0 0) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hsown : ∀ x, sown c' x → sown (s.cpu k) x)
    (hF : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t)
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g.set "tlive" t0 0, cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "tlive" → (s.g.set "tlive" t0 0) w' i' = s.g w' i' :=
    fun w' i' hne => by simp [Store.set_def, hne]
  have hst : stake (s.cpu k) t0 := et ▸ stake_tear ht
  have r0 := ((h.glob k).tdTop ht).1
  rw [et] at r0
  refine h.step_nr k c' _ hid hloc hglob (frame_set (fun c hck hr => ?_))
    (h.excl_mono k c' hstake) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (fun a => hset _ _ (by decide)) (fun a => hset _ _ (by decide)) hR
    (h.sok_keep k c' _ (fun _ => hset _ _ (by decide)) (fun _ => hset _ _ (by decide))
      (fun _ => hset _ _ (by decide)) (fun _ => hset _ _ (by decide)) (fun _ => hset _ _ (by decide))
      (fun t _ h2 => Or.inl (by rw [hset _ _ (by decide)] at h2; exact h2))
      (fun t h2 => by
        by_cases e2 : t = t0
        · rw [e2]; exact Or.inr hs0
        · exact Or.inl (by simpa [Store.set_def, e2] using h2)) hsown)
  · rcases rd_tlive hr with ⟨a, e'⟩ | ⟨a, e'⟩
    · exact h.excl k c t0 (Ne.symm hck) hst (e' ▸ stake_alloc a)
    · exact h.excl k c t0 (Ne.symm hck) hst (e' ▸ stake_tear a)
  · rw [hset _ _ (by decide), countBelow_set_other _ _ _ (by decide), hF x hx]
  · rw [hset _ _ (by decide), hset _ _ (by decide), hT t ht]
  · rw [hset _ _ (by decide)]; exact h.boxB
  · intro t; simp only [Store.set_def, true_and]; split <;> (try exact h.tlive1 t); omega
  · intro t h2 h3 h4
    by_cases hne : t = t0
    · subst hne
      exact ⟨by rw [hset _ _ (by decide)]; exact r0, fun j hj => by rw [hset _ _ (by decide)]; exact hz j hj⟩
    · simp only [Store.set_def, true_and, hne, ite_false] at h4
      obtain ⟨e1, e2⟩ := h.dead t h2 h3 h4
      exact ⟨by rw [hset _ _ (by decide)]; exact e1, fun j hj => by rw [hset _ _ (by decide)]; exact e2 j hj⟩

/-- A file made: the allocator's claim of a file with no references. -/
theorem Inv.fresh_file {s : Sys n} (h : Inv s) {x : Nat} (hx : 1 ≤ x) (e : s.g "fcnt" x = 0) (k : Fin n) :
    (heldF (s.cpu k)).count x = 0 := by
  have := h.files_ge hx k; omega

/-- The acquire's exchange that succeeds: the new stake is the lock of
a table the CPU shares, which no other CPU has a stake in but by its
lock, which is free. -/
theorem Inv.acq_excl {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (e : s.g "owner" ((s.cpu k).l "l") = 0)
    (hsh : 1 ≤ (s.cpu k).l "l" ∧ 1 ≤ (heldT (s.cpu k)).count ((s.cpu k).l "l"))
    (hnew : ∀ t, stake c' t → stake (s.cpu k) t ∨ t = (s.cpu k).l "l") :
    ∀ c t, c ≠ k → stake c' t → stake (s.cpu c) t → False := by
  intro c t hck h1 h2
  rcases hnew t h1 with h3 | e3
  · exact h.excl k c t (Ne.symm hck) h3 h2
  · subst e3
    obtain ⟨hh, e4⟩ := h.shared_stake hck hsh.1 hsh.2 h2
    have := (h.glob c).holds hh; rw [e4, e] at this; omega

/-- file_get: one more reference, which the CPU now holds. -/
theorem Inv.step_fget {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (y : Nat)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "fcnt" y (s.g "fcnt" y + 1)) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hsown : ∀ x, sown c' x → sown (s.cpu k) x)
    (hD : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x + (if y = x then 1 else 0))
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t)
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g.set "fcnt" y (s.g "fcnt" y + 1), cpu := upd s.cpu k c' } :=
  h.step_fcnt k c' y _ hid hloc hglob hstake hsown (fun x hx => by
    rw [hD x hx]
    by_cases e : x = y
    · subst e; simp only [ite_true]; omega
    · have e' : (y = x) = False := by simp; omega
      simp only [e, e', ite_false]; omega) hT hR

/-- file_put's exchange that succeeds: one fewer, a reference the CPU held. -/
theorem Inv.step_fput {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (y ov : Nat)
    (e : s.g "fcnt" y = ov)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "fcnt" y (ov - 1)) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hsown : ∀ x, sown c' x → sown (s.cpu k) x)
    (hD : ∀ x, 1 ≤ x → (heldF c').count x + (if y = x then 1 else 0) = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t)
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g.set "fcnt" y (ov - 1), cpu := upd s.cpu k c' } :=
  h.step_fcnt k c' y _ hid hloc hglob hstake hsown (fun x hx => by
    have d := hD x hx
    by_cases ex : x = y
    · subst ex
      have := h.files_ge hx k
      simp only [ite_true] at d ⊢; omega
    · have e' : (y = x) = False := by simp; omega
      simp only [ex, e', ite_false] at d ⊢; omega) hT hR

/-- The test's file made: a file with no references gets one, the CPU's. -/
theorem Inv.step_falloc {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (y : Nat)
    (e : s.g "fcnt" y = 0)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "fcnt" y 1) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hsown : ∀ x, sown c' x → sown (s.cpu k) x)
    (hD : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x + (if y = x then 1 else 0))
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t)
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g.set "fcnt" y 1, cpu := upd s.cpu k c' } :=
  h.step_fcnt k c' y _ hid hloc hglob hstake hsown (fun x hx => by
    rw [hD x hx]
    by_cases ex : x = y
    · subst ex; simp only [ite_true]; omega
    · have e' : (y = x) = False := by simp; omega
      simp only [ex, e', ite_false]; omega) hT hR


/-! ## The storages' steps -/

/-- A storage in a CPU's hand is out. -/
theorem Inv.sown_live {s : Sys n} (h : Inv s) (c : Fin n) {x : Nat} (hs : sown (s.cpu c) x) :
    s.g "slive" x = 1 := by
  obtain ⟨hnz, hs⟩ := hs
  rcases hs with ⟨a, e⟩ | ⟨a, e⟩ | ⟨a, e⟩
  · rw [← e]; exact ((h.glob c).nsL a (by rw [e]; exact hnz)).1
  · rw [← e]; exact ((h.glob c).osL a).2
  · rw [← e]; exact ((h.glob c).slL a).2

/-- A storage in one CPU's hand is one no other CPU's clauses read. -/
theorem Inv.sown_unread {s : Sys n} (h : Inv s) {k c : Fin n} (hck : c ≠ k) {x : Nat}
    (hk : sown (s.cpu k) x) (hc : sreads (s.cpu c) x) : False := by
  rcases hc with hs | ⟨hp, e⟩
  · exact h.sexcl k c x (Ne.symm hck) hk hs
  · have e2 := (h.glob c).pbNs hp
    exact h.spriv k x ((s.cpu c).l "fdt") hk (by rw [e2, e])

/-- A store to a word of a storage in the CPU's hand: no other CPU's
clauses read it, and nothing counts it. -/
theorem Inv.step_pw {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (w : String) (x j v : Nat)
    (hw : w = "pslot" ∨ w = "pclx" ∨ w = "prsv") (hj : j < 1024) (hx : sown (s.cpu k) x)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set w (x * 1024 + j) v) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hsown : ∀ x, sown c' x → sown (s.cpu k) x)
    (hF : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t)
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g.set w (x * 1024 + j) v, cpu := upd s.cpu k c' } := by
  refine h.step_irr k c' w _ v (by rcases hw with rfl | rfl | rfl <;> decide) (fun c hck hr => ?_)
    hid hloc hglob (h.excl_mono k c' hstake) hsown hF hT hR
  obtain ⟨x', hs, h1, h2⟩ := rd_pw_e hw hr
  have e : x' = x := by omega
  subst e
  exact h.sown_unread hck hx hs

/-- The allocator's claim of a storage not out: it is in the CPU's
hand, and in no other hand and no table. -/
theorem Inv.step_salloc {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (x : Nat)
    (hx0 : s.g "slive" x = 0)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "slive" x 1) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hnew : ∀ y, sown c' y → sown (s.cpu k) y ∨ y = x)
    (hF : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t)
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g.set "slive" x 1, cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "slive" → (s.g.set "slive" x 1) w' i' = s.g w' i' := fun w' i' hne => by
    simp [Store.set_def, hne]
  have hno : ∀ c, ¬ sown (s.cpu c) x := fun c hs => by have := h.sown_live c hs; omega
  refine h.step_nr k c' _ hid hloc hglob (frame_set (fun c hck hr => hno c (rd_slive_e hr)))
    (h.excl_mono k c' hstake) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (fun a => hset _ _ (by decide)) (fun a => hset _ _ (by decide)) hR
    ⟨fun t j h1 h2 => ?_, fun t h1 h2 => ?_, fun t h1 h2 h3 => ?_, fun c y hck h1 h2 => ?_, fun y t hs => ?_,
     fun c y t _ hs => ?_, fun t t' hne h0 => ?_, fun t h0 => ?_⟩
  · rw [hset _ _ (by decide), countBelow_set_other _ _ _ (by decide), hF x hx]
  · rw [hset _ _ (by decide), hset _ _ (by decide), hT t ht]
  · rw [hset _ _ (by decide)]; exact h.boxB
  · intro t; rw [hset _ _ (by decide)]; exact h.tlive1 t
  · intro t h1 h2 h3
    rw [hset _ _ (by decide)] at h3
    obtain ⟨e1, e2⟩ := h.dead t h1 h2 h3
    exact ⟨by rw [hset _ _ (by decide)]; exact e1, fun j hj => by rw [hset _ _ (by decide)]; exact e2 j hj⟩
  · rw [hset _ _ (by decide)] at h1; rw [hset _ _ (by decide), hset _ _ (by decide)]; exact h.capZ t j h1 h2
  · rw [hset _ _ (by decide)] at h2; rw [hset _ _ (by decide), hset _ _ (by decide)]; exact h.tinit t h1 h2
  · rw [hset _ _ (by decide)] at h3; rw [hset _ _ (by decide)]; exact h.deadS t h1 h2 h3
  · rcases hnew y h1 with h3 | rfl
    · exact h.sexcl k c y (Ne.symm hck) h3 h2
    · exact hno c h2
  · rw [hset _ _ (by decide)]
    rcases hnew y hs with h3 | rfl
    · exact h.spriv k y t h3
    · intro e
      have := h.storL t (by rw [e]; exact hs.1)
      rw [e] at this; omega
  · rw [hset _ _ (by decide)]; exact h.spriv c y t hs
  · rw [hset _ _ (by decide)] at h0; rw [hset _ _ (by decide), hset _ _ (by decide)]; exact h.sinj t t' hne h0
  · have es := hset "stor" t (by decide)
    rw [es] at h0 ⊢
    have := h.storL t h0
    simp only [Store.set_def, true_and]
    split
    · rfl
    · exact this

/-- The free of a storage in the CPU's hand. -/
theorem Inv.step_sfree {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (x : Nat)
    (hx : sown (s.cpu k) x)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "slive" x 0) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hsown : ∀ y, sown c' y → sown (s.cpu k) y)
    (hF : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t)
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g.set "slive" x 0, cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "slive" → (s.g.set "slive" x 0) w' i' = s.g w' i' := fun w' i' hne => by
    simp [Store.set_def, hne]
  have hk := h.sok_keep k c' s.g (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ h2 => Or.inl h2) (fun _ h2 => Or.inl h2) hsown
  refine h.step_nr k c' _ hid hloc hglob
    (frame_set (fun c hck hr => h.sexcl k c x (Ne.symm hck) hx (rd_slive_e hr)))
    (h.excl_mono k c' hstake) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (fun a => hset _ _ (by decide)) (fun a => hset _ _ (by decide)) hR
    ⟨fun t j h1 h2 => ?_, fun t h1 h2 => ?_, fun t h1 h2 h3 => ?_, hk.sx, fun y t hs => ?_,
     fun c y t hc hs => ?_, fun t t' hne h0 => ?_, fun t h0 => ?_⟩
  · rw [hset _ _ (by decide), countBelow_set_other _ _ _ (by decide), hF x hx]
  · rw [hset _ _ (by decide), hset _ _ (by decide), hT t ht]
  · rw [hset _ _ (by decide)]; exact h.boxB
  · intro t; rw [hset _ _ (by decide)]; exact h.tlive1 t
  · intro t h1 h2 h3
    rw [hset _ _ (by decide)] at h3
    obtain ⟨e1, e2⟩ := h.dead t h1 h2 h3
    exact ⟨by rw [hset _ _ (by decide)]; exact e1, fun j hj => by rw [hset _ _ (by decide)]; exact e2 j hj⟩
  · rw [hset _ _ (by decide)] at h1; rw [hset _ _ (by decide), hset _ _ (by decide)]; exact h.capZ t j h1 h2
  · rw [hset _ _ (by decide)] at h2; rw [hset _ _ (by decide), hset _ _ (by decide)]; exact h.tinit t h1 h2
  · rw [hset _ _ (by decide)] at h3; rw [hset _ _ (by decide)]; exact h.deadS t h1 h2 h3
  · rw [hset _ _ (by decide)]; exact hk.spk y t hs
  · rw [hset _ _ (by decide)]; exact hk.spo c y t hc hs
  · rw [hset _ _ (by decide)] at h0; rw [hset _ _ (by decide), hset _ _ (by decide)]; exact h.sinj t t' hne h0
  · have es := hset "stor" t (by decide)
    rw [es] at h0 ⊢
    have h1 := h.storL t h0
    have h2 := h.spriv k x t hx
    simp only [Store.set_def, true_and]
    split
    · rename_i e; exact absurd e h2
    · exact h1

/-- A store of a table's size by a CPU with the stake in it: the
slots and marks from the new size up are empty, and a table with a
share gets a size. -/
theorem Inv.step_cap {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t0 v : Nat)
    (hst : stake (s.cpu k) t0)
    (hz : ∀ j, v ≤ j → j < 1024 → s.g "slot" (t0 * 1024 + j) = 0 ∧ s.g "resv" (t0 * 1024 + j) = 0)
    (hv : 1 ≤ s.g "refs" t0 → Sz v)
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "cap" t0 v) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hsown : ∀ y, sown c' y → sown (s.cpu k) y)
    (hF : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t)
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g.set "cap" t0 v, cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "cap" → (s.g.set "cap" t0 v) w' i' = s.g w' i' := fun w' i' hne => by
    simp [Store.set_def, hne]
  have hk := h.sok_keep k c' s.g (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ h2 => Or.inl h2) (fun _ h2 => Or.inl h2) hsown
  refine h.step_nr k c' _ hid hloc hglob
    (frame_set (fun c hck hr => h.excl k c t0 (Ne.symm hck) hst (rd_cap_e hr)))
    (h.excl_mono k c' hstake) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (fun a => hset _ _ (by decide)) (fun a => hset _ _ (by decide)) hR
    ⟨fun t j h1 h2 => ?_, fun t h1 h2 => ?_, fun t h1 h2 h3 => ?_, hk.sx, fun y t hs => ?_,
     fun c y t hc hs => ?_, fun t t' hne h0 => ?_, fun t h0 => ?_⟩
  · rw [hset _ _ (by decide), countBelow_set_other _ _ _ (by decide), hF x hx]
  · rw [hset _ _ (by decide), hset _ _ (by decide), hT t ht]
  · rw [hset _ _ (by decide)]; exact h.boxB
  · intro t; rw [hset _ _ (by decide)]; exact h.tlive1 t
  · intro t h1 h2 h3
    rw [hset _ _ (by decide)] at h3
    obtain ⟨e1, e2⟩ := h.dead t h1 h2 h3
    exact ⟨by rw [hset _ _ (by decide)]; exact e1, fun j hj => by rw [hset _ _ (by decide)]; exact e2 j hj⟩
  · rw [hset _ _ (by decide), hset _ _ (by decide)]
    simp only [Store.set_def, true_and] at h1
    split at h1
    · rename_i e; rw [e]; exact hz j h1 h2
    · exact h.capZ t j h1 h2
  · rw [hset "refs" t (by decide)] at h2
    rw [hset "stor" t (by decide)]
    simp only [Store.set_def, true_and]
    split
    · rename_i e; rw [e] at h2 ⊢; exact ⟨hv h2, (h.tinit t0 (by rw [← e]; exact h1) h2).2⟩
    · exact h.tinit t h1 h2
  · rw [hset _ _ (by decide)] at h3; rw [hset _ _ (by decide)]; exact h.deadS t h1 h2 h3
  · rw [hset _ _ (by decide)]; exact hk.spk y t hs
  · rw [hset _ _ (by decide)]; exact hk.spo c y t hc hs
  · rw [hset _ _ (by decide)] at h0; rw [hset _ _ (by decide), hset _ _ (by decide)]; exact h.sinj t t' hne h0
  · rw [hset _ _ (by decide)] at h0; rw [hset _ _ (by decide), hset _ _ (by decide)]; exact h.storL t h0

/-- A store of a table's storage by a CPU with the stake in it: a
storage from the CPU's hand (a table made; a growth), or none (the
last put). What the table had goes to the CPU's hand. -/
theorem Inv.step_stor {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t0 v : Nat)
    (hst : stake (s.cpu k) t0)
    (hv : v = 0 ∨ sown (s.cpu k) v)
    (hr0 : v = 0 → s.g "refs" t0 = 0)
    (hnew : ∀ y, sown c' y → (sown (s.cpu k) y ∧ y ≠ v) ∨ (y = s.g "stor" t0 ∧ y ≠ 0))
    (hid : c'.id = (s.cpu k).id) (hloc : LocOK c') (hglob : GlobOK (s.g.set "stor" t0 v) c')
    (hstake : ∀ t, stake c' t → stake (s.cpu k) t)
    (hF : ∀ x, 1 ≤ x → (heldF c').count x = (heldF (s.cpu k)).count x)
    (hT : ∀ t, 1 ≤ t → (heldT c').count t = (heldT (s.cpu k)).count t)
    (hR : ∀ a, (heldR c').count a = (heldR (s.cpu k)).count a) :
    Inv { s with g := s.g.set "stor" t0 v, cpu := upd s.cpu k c' } := by
  have hset : ∀ w' i', w' ≠ "stor" → (s.g.set "stor" t0 v) w' i' = s.g w' i' := fun w' i' hne => by
    simp [Store.set_def, hne]
  have hst' : ∀ t, (s.g.set "stor" t0 v) "stor" t = if t = t0 then v else s.g "stor" t := fun t => by
    simp [Store.set_def]
  have hvk : ∀ t, v ≠ 0 → s.g "stor" t ≠ v := fun t hnz => by
    rcases hv with e | hs
    · exact absurd e hnz
    · exact h.spriv k v t hs
  refine h.step_nr k c' _ hid hloc hglob
    (frame_set (fun c hck hr => h.excl k c t0 (Ne.symm hck) hst (rd_stor_e hr)))
    (h.excl_mono k c' hstake) (fun x hx => ?_) (fun t ht => ?_) ?_ ?_ ?_
    (fun a => hset _ _ (by decide)) (fun a => hset _ _ (by decide)) hR
    ⟨fun t j h1 h2 => ?_, fun t h1 h2 => ?_, fun t h1 h2 h3 => ?_, fun c y hck h1 h2 => ?_, fun y t hs => ?_,
     fun c y t hck hs => ?_, fun t t' hne h0 => ?_, fun t h0 => ?_⟩
  · rw [hset _ _ (by decide), countBelow_set_other _ _ _ (by decide), hF x hx]
  · rw [hset _ _ (by decide), hset _ _ (by decide), hT t ht]
  · rw [hset _ _ (by decide)]; exact h.boxB
  · intro t; rw [hset _ _ (by decide)]; exact h.tlive1 t
  · intro t h1 h2 h3
    rw [hset _ _ (by decide)] at h3
    obtain ⟨e1, e2⟩ := h.dead t h1 h2 h3
    exact ⟨by rw [hset _ _ (by decide)]; exact e1, fun j hj => by rw [hset _ _ (by decide)]; exact e2 j hj⟩
  · rw [hset _ _ (by decide)] at h1; rw [hset _ _ (by decide), hset _ _ (by decide)]; exact h.capZ t j h1 h2
  · rw [hset _ _ (by decide)] at h2
    rw [hset _ _ (by decide), hst']
    obtain ⟨z1, z2⟩ := h.tinit t h1 h2
    refine ⟨z1, ?_⟩
    split
    · rename_i e; rw [e] at h2
      intro e0; have := hr0 e0; omega
    · exact z2
  · rw [hset _ _ (by decide)] at h3
    rw [hst']
    split
    · rename_i e
      have := (h.stake_live k hst).2.2
      rw [e] at h3; omega
    · exact h.deadS t h1 h2 h3
  · rcases hnew y h1 with ⟨h3, -⟩ | ⟨e, hnz⟩
    · exact h.sexcl k c y (Ne.symm hck) h3 h2
    · exact h.spriv c y t0 h2 e.symm
  · rw [hst']
    split
    · rcases hnew y hs with ⟨-, h4⟩ | ⟨e, hnz⟩
      · exact fun e2 => h4 e2.symm
      · intro e2
        exact hvk t0 (by rw [e2]; exact hnz) (e2.trans e).symm
    · rename_i hne
      rcases hnew y hs with ⟨h3, -⟩ | ⟨e, hnz⟩
      · exact h.spriv k y t h3
      · rw [e]; exact fun e2 => h.sinj t0 t (Ne.symm hne) (by rw [← e]; exact hnz) e2.symm
  · rw [hst']
    split
    · intro e2
      rcases hv with e0 | hs2
      · rw [e0] at e2; exact hs.1 e2.symm
      · rw [e2] at hs2; exact h.sexcl k c y (Ne.symm hck) hs2 hs
    · exact h.spriv c y t hs
  · rw [hst'] at h0 ⊢
    rw [hst']
    by_cases e1 : t = t0
    · have e2 : t' ≠ t0 := fun e => hne (e1.trans e.symm)
      simp only [e1, ite_true, e2, ite_false] at h0 ⊢
      exact fun e => hvk t' h0 e.symm
    · by_cases e2 : t' = t0
      · simp only [e1, ite_false, e2, ite_true] at h0 ⊢
        intro e
        by_cases hvz : v = 0
        · rw [hvz] at e; exact h0 e
        · exact hvk t hvz e
      · simp only [e1, e2, ite_false] at h0 ⊢
        exact h.sinj t t' hne h0
  · rw [hst'] at h0 ⊢
    rw [hset _ _ (by decide)]
    split
    · rename_i e
      simp only [e, ite_true] at h0
      rcases hv with e0 | hs
      · exact absurd e0 h0
      · exact h.sown_live k hs
    · rename_i e
      simp only [e, ite_false] at h0
      exact h.storL t h0

/-! ## What the closers ask of the state before a step -/

/-- The table whose lock a CPU holds has a size and a storage. -/
theorem Inv.hold_init {s : Sys n} (h : Inv s) (k : Fin n) (hh : holdsL (s.cpu k)) {x : String}
    (e : (s.cpu k).l "l" = (s.cpu k).l x) :
    (s.g "cap" ((s.cpu k).l x) = 64 ∨ s.g "cap" ((s.cpu k).l x) = 1024) ∧ s.g "stor" ((s.cpu k).l x) ≠ 0 := by
  obtain ⟨e1, hnz, h78⟩ := share_hold (h.loc k) hh
  have h1 : 1 ≤ (s.cpu k).l "tab" := by omega
  have := h.refs_ge h1 k
  have := count_tab (c := s.cpu k) h78
  rw [← e, e1]
  exact h.tinit _ h1 (by omega)

/-- A table being made has no slot reserved: nobody shares it. -/
theorem Inv.alloc_resv {s : Sys n} (h : Inv s) (k : Fin n) (ha : allocWin (s.cpu k)) {j : Nat}
    (hj : j < 1024) (hk : heldR (s.cpu k) = []) : s.g "resv" ((s.cpu k).l "nt" * 1024 + j) = 0 := by
  have hnz := (h.loc k).ntNZ (by unfold allocWin at ha; omega)
  refine h.resv_none k hj (by rw [hk]; rfl) (fun c _ => ?_)
  have r0 := ((h.glob k).alT ha).2.1
  have := h.refs_ge (t := (s.cpu k).l "nt") (by omega) c
  omega

/-- A slot with a mark is below its table's size. -/
theorem Inv.resv_cap {s : Sys n} (h : Inv s) {t j : Nat} (hj : j < 1024)
    (hr : s.g "resv" (t * 1024 + j) ≠ 0) : j < s.g "cap" t :=
  Classical.byContradiction fun hn => hr (h.capZ t j (by omega) hj).2

/-- No other CPU's clauses read a flag of a table this CPU has the
stake in. -/
theorem Inv.clx_unread {s : Sys n} (h : Inv s) {k c : Fin n} (hck : c ≠ k) {t j : Nat} (hj : j < 1024)
    (hst : stake (s.cpu k) t) : ¬ readsAt (s.cpu c) "cloex" (t * 1024 + j) := fun hr => by
  obtain ⟨t', ht', h1, h2⟩ := rd_clx_e hr
  have e : t' = t := by omega
  subst e
  exact h.excl k c t' (Ne.symm hck) hst ht'

/-- A table a CPU has claimed and not yet given a share is not the
table whose lock it holds: that one has the CPU's own share. -/
theorem Inv.alloc_ne {s : Sys n} (h : Inv s) (k : Fin n) (ha : allocWin (s.cpu k)) (hh : holdsL (s.cpu k)) :
    (s.cpu k).l "l" ≠ (s.cpu k).l "nt" := fun e => by
  obtain ⟨h1, h2⟩ := h.hold_share k hh
  have h3 := h.refs_ge h1 k
  have h4 := ((h.glob k).alT ha).2.1
  rw [e] at h2 h3; omega

end Files.Fdg
