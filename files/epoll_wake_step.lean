-- Copyright 2026 Pebblebed Management Company, LLC.
import files.epoll_inv

/-!
# files/epoll_wake_step.lean

The invariant behind files/epoll_wake.lean's theorem (no lost wakeup
for an epoll waiter, level-triggered or armed), and its step theorem
over files/epoll.lean's listing as it is. The statement, what it
assumes and why it is not the simulator's whole `wakeup` are in
epoll_wake.lean's header; this file is the proof, apart so that an
edit to the statement's module re-checks that file alone.

The invariant `J`, beside files/epoll_inv.lean's `Inv` (taken as a
hypothesis of the step):

* `Dw g ow c j`, the waiter's knowledge of slot `j` of its epoll:
  the poll sequence has moved past the one it read, or some CPU owes
  a notify (`OW`), or the slot is not reportable (`Rep`: in use, its
  descriptor naming the registered file, that file ready, the slot
  level-triggered or armed). Every step keeps it (`Dw_step`): a step
  that can make a slot reportable leaves its CPU owing (`OweP`), and
  a CPU leaves owing only by counting the sequence.
* `Cov c j`, the slots the waiter's scan has covered: those below
  its index this pass (`cnt` and `ret` still 0), the slot in hand
  once its look has decided it is not to be reported, and in the
  wait every slot. `cov`: `Dw` of each.
* `fl`: between the scan's two looks at a slot, the slot is as the
  first look found it (in use, the same descriptor and events) or
  `Dw`; `mz`: a probe that found the file not ready, the file still
  not ready or `Dw`.
* `wk`, a CPU's facts at its pc (`WK`): the words it read under its
  lock are the slot's, the scan's index, the loop's counts; and the
  serials' (`idn` to `sidv`, with `s1`, `s2`, `s5`, `s6`): a serial
  being handed out by an open is in no descriptor and no slot in use
  (so an open makes no slot reportable).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Epoll
open Model

variable {n : Nat}

/-! ## The waiter's knowledge -/

/-- Slot `j` of epoll `ep` is reportable, level-triggered or armed:
in use, its descriptor naming the file it was registered with, that
file ready. -/
def Rep (g : Store) (ep j : Nat) : Prop :=
  g "used" (ep * 64 + j) ≠ 0 ∧ g "sid" (ep * 64 + j) ≠ 0 ∧
    g "ftab" (g "sfd" (ep * 64 + j)) = g "sid" (ep * 64 + j) ∧
    g "frdy" (g "sid" (ep * 64 + j)) ≠ 0 ∧
    (g "set" (ep * 64 + j) = 0 ∨ g "sarm" (ep * 64 + j) ≠ 0)

/-- The CPU has made a slot reportable, or may have, and has not yet
counted the poll sequence: an event between its store of the
readiness and its count (pcs 15, 16), an epoll_ctl that changed a
slot and will notify (from its first store to its count; the error
ways out, with `r` not 0, notify nothing and change nothing that
makes a slot reportable), a copy's fault between its re-arming and
its count (200, 201). -/
def OweP (c : Cpu) : Prop :=
  c.pc = 15 ∨ c.pc = 16 ∨ (86 ≤ c.pc ∧ c.pc ≤ 93) ∨ (100 ≤ c.pc ∧ c.pc ≤ 106) ∨
    ((c.pc = 94 ∨ (107 ≤ c.pc ∧ c.pc ≤ 109)) ∧ c.l "r" = 0) ∨ c.pc = 200 ∨ c.pc = 201

/-- Some CPU owes a notify. -/
def OW (s : Sys n) : Prop := ∃ c, OweP (s.cpu c)

/-- What a waiter knows of slot `j` of its epoll. -/
def Dw (g : Store) (ow : Prop) (c : Cpu) (j : Nat) : Prop :=
  c.l "sq" < g "pseq" 0 ∨ ow ∨ ¬ Rep g (c.l "ep") j

/-- The slots the scan has covered. -/
def Cov (c : Cpu) (j : Nat) : Prop :=
  (123 ≤ c.pc ∧ c.pc ≤ 207 ∧ c.l "cnt" = 0 ∧ c.l "ret" = 0 ∧
      ∃ i', i' < c.l "i" ∧ j = (c.l "st" + i') % 64) ∨
    (j = c.l "j" ∧ 138 ≤ c.pc ∧ c.pc ≤ 141 ∧ c.l "u" = 0) ∨
    (j = c.l "j" ∧ (c.pc = 164 ∨ (176 ≤ c.pc ∧ c.pc ≤ 181)) ∧ c.l "got" = 0) ∨
    (j = c.l "j" ∧ c.pc = 206 ∧ c.l "cnt" = 0 ∧ c.l "ret" = 0) ∨
    (208 ≤ c.pc ∧ c.pc ≤ 211 ∧ c.l "cnt" = 0 ∧ c.l "ret" = 0 ∧ j < 64) ∨
    (213 ≤ c.pc ∧ c.pc ≤ 225 ∧ j < 64)

/-- The slot in hand as the first look found it. -/
def FL (g : Store) (c : Cpu) : Prop :=
  g "used" (sa c (c.l "j")) ≠ 0 ∧ g "sfd" (sa c (c.l "j")) = c.l "fd" ∧
    g "sev" (sa c (c.l "j")) = c.l "ev"

def FLD (g : Store) (ow : Prop) (c : Cpu) : Prop :=
  (c.pc = 141 ∧ c.l "u" ≠ 0) ∨ (142 ≤ c.pc ∧ c.pc ≤ 161) → FL g c ∨ Dw g ow c (c.l "j")

def MZ (g : Store) (ow : Prop) (c : Cpu) : Prop :=
  146 ≤ c.pc ∧ c.pc ≤ 165 → c.l "pid" ≠ 0 → c.l "m" = 0 →
    g "frdy" (c.l "pid") = 0 ∨ Dw g ow c (c.l "j")

/-! ## A CPU's facts -/

structure WK (g : Store) (c : Cpu) : Prop where
  sqle  : 121 ≤ c.pc ∧ c.pc ≤ 233 → c.l "sq" ≤ g "pseq" 0
  maxp  : 119 ≤ c.pc ∧ c.pc ≤ 233 → 1 ≤ c.l "max"
  i0    : 123 ≤ c.pc ∧ c.pc ≤ 124 → c.l "i" = 0
  jv    : 127 ≤ c.pc ∧ c.pc ≤ 206 → c.l "j" = (c.l "st" + c.l "i") % 64
  p147  : c.pc = 147 → c.l "pid" = 0
  u138  : 138 ≤ c.pc ∧ c.pc ≤ 140 → c.l "u" = g "used" (sa c (c.l "j"))
  f139  : 139 ≤ c.pc ∧ c.pc ≤ 140 → c.l "fd" = g "sfd" (sa c (c.l "j"))
  e140  : c.pc = 140 → c.l "ev" = g "sev" (sa c (c.l "j"))
  u158  : 158 ≤ c.pc ∧ c.pc ≤ 161 → c.l "u" = g "used" (sa c (c.l "j"))
  f159  : 159 ≤ c.pc ∧ c.pc ≤ 161 → c.l "f" = g "sfd" (sa c (c.l "j"))
  e160  : 160 ≤ c.pc ∧ c.pc ≤ 161 → c.l "e2" = g "sev" (sa c (c.l "j"))
  i161  : c.pc = 161 → c.l "id" = g "sid" (sa c (c.l "j"))
  mt    : c.pc = 162 ∨ (165 ≤ c.pc ∧ c.pc ≤ 169) →
            g "used" (sa c (c.l "j")) ≠ 0 ∧ g "sfd" (sa c (c.l "j")) = c.l "fd" ∧
              g "sid" (sa c (c.l "j")) = c.l "id"
  et167 : 167 ≤ c.pc ∧ c.pc ≤ 169 → c.l "et" = g "set" (sa c (c.l "j"))
  a168  : 168 ≤ c.pc ∧ c.pc ≤ 169 → c.l "a" = g "sarm" (sa c (c.l "j"))
  dn    : c.pc = 184 ∨ (190 ≤ c.pc ∧ c.pc ≤ 202) ∨ (204 ≤ c.pc ∧ c.pc ≤ 205) →
            c.l "cnt" ≠ 0 ∨ c.l "ret" ≠ 0
  rc    : 210 ≤ c.pc ∧ c.pc ≤ 211 → c.l "cnt" ≠ 0 → c.l "ret" ≠ 0
  c209  : c.pc = 209 → c.l "cnt" ≠ 0
  idn   : 38 ≤ c.pc ∧ c.pc ≤ 92 → c.l "id" ≤ g "nser" 0
  tfn   : c.pc = 32 → c.l "tf" < g "nser" 0
  tff   : c.pc = 32 → ∀ x, g "ftab" x ≠ c.l "tf" + 1
  tfs   : c.pc = 32 → ∀ a, g "used" a ≠ 0 → g "sid" a ≠ c.l "tf" + 1
  sidv  : 88 ≤ c.pc ∧ c.pc ≤ 92 → g "sid" (sa c (c.l "j")) = c.l "id"

structure J (s : Sys n) : Prop where
  wk  : ∀ c, WK s.g (s.cpu c)
  cov : ∀ c j, Cov (s.cpu c) j → Dw s.g (OW s) (s.cpu c) j
  fl  : ∀ c, FLD s.g (OW s) (s.cpu c)
  mz  : ∀ c, MZ s.g (OW s) (s.cpu c)
  s1  : ∀ x, s.g "ftab" x ≤ s.g "nser" 0
  s2  : ∀ a, s.g "used" a ≠ 0 → s.g "sid" a ≤ s.g "nser" 0
  s5  : ∀ c c', c ≠ c' → (s.cpu c).pc = 32 → (s.cpu c').pc = 32 →
          (s.cpu c).l "tf" ≠ (s.cpu c').l "tf"
  s6  : ∀ c c', (s.cpu c).pc = 32 → 38 ≤ (s.cpu c').pc ∧ (s.cpu c').pc ≤ 92 →
          (s.cpu c').l "id" ≠ (s.cpu c).l "tf" + 1

theorem J_init : J (init n) := by
  refine ⟨fun c => ?_, fun c j hc => ?_, fun c => ?_, fun c => ?_, fun _ => ?_, fun _ h => ?_,
    fun _ _ _ h => ?_, fun _ _ h => ?_⟩
  · constructor <;> simp [init]
  · simp [Cov, init] at hc
  · simp [FLD, init]
  · simp [MZ, init]
  · simp [init]
  · simp [init] at h
  · simp [init] at h
  · simp [init] at h

/-! ## What one step keeps -/

theorem Dw_step {g g' : Store} {ow ow' : Prop} {c c' : Cpu} {j : Nat}
    (hps : g "pseq" 0 ≤ g' "pseq" 0) (how : ow → ow' ∨ g "pseq" 0 < g' "pseq" 0)
    (hrep : Rep g' (c.l "ep") j → Rep g (c.l "ep") j ∨ ow')
    (hsq : c'.l "sq" = c.l "sq") (hep : c'.l "ep" = c.l "ep") (hle : c.l "sq" ≤ g "pseq" 0)
    (h : Dw g ow c j) : Dw g' ow' c' j := by
  unfold Dw at *
  rw [hsq, hep]
  rcases h with h | h | h
  · left; omega
  · rcases how h with h' | h'
    · right; left; exact h'
    · left; omega
  · by_cases hr : Rep g' (c.l "ep") j
    · rcases hrep hr with h' | h'
      · exact absurd h' h
      · right; left; exact h'
    · right; right; exact hr

theorem Dw_congr {g : Store} {ow : Prop} {c c' : Cpu} {j : Nat} (hsq : c'.l "sq" = c.l "sq")
    (hep : c'.l "ep" = c.l "ep") (h : Dw g ow c j) : Dw g ow c' j := by
  unfold Dw at *; rw [hsq, hep]; exact h

theorem Dw_nused {g : Store} {ow : Prop} {c : Cpu} (h : g "used" (sa c (c.l "j")) = 0) :
    Dw g ow c (c.l "j") := Or.inr (Or.inr fun hr => hr.1 h)

theorem Dw_nsid {g : Store} {ow : Prop} {c : Cpu} (h : g "sid" (sa c (c.l "j")) = 0) :
    Dw g ow c (c.l "j") := Or.inr (Or.inr fun hr => hr.2.1 h)

theorem Dw_nfrdy {g : Store} {ow : Prop} {c : Cpu}
    (h : g "frdy" (g "sid" (sa c (c.l "j"))) = 0) : Dw g ow c (c.l "j") :=
  Or.inr (Or.inr fun hr => hr.2.2.2.1 h)

theorem Dw_nlt {g : Store} {ow : Prop} {c : Cpu} (h1 : g "set" (sa c (c.l "j")) ≠ 0)
    (h2 : g "sarm" (sa c (c.l "j")) = 0) : Dw g ow c (c.l "j") :=
  Or.inr (Or.inr fun hr => by rcases hr.2.2.2.2 with h | h <;> contradiction)

theorem OW_keep {s : Sys n} {k : Fin n} {c' : Cpu} {g' : Store}
    (h : OweP (s.cpu k) → OweP c') : OW s → OW { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  rintro ⟨c, hc⟩
  by_cases e : c = k
  · subst e; exact ⟨c, by simp only [upd_same]; exact h hc⟩
  · exact ⟨c, by simp only [upd_ne _ _ _ _ e]; exact hc⟩

theorem OW_new {s : Sys n} {k : Fin n} {c' : Cpu} {g' : Store} (h : OweP c') :
    OW { g := g', cpu := upd s.cpu k c', ctx := s.ctx } :=
  ⟨k, by simp only [upd_same]; exact h⟩

/-- The pcs of the clauses that read a slot's words under the lock. -/
abbrev frzP (p : Nat) : Prop := (138 ≤ p ∧ p ≤ 140) ∨ (158 ≤ p ∧ p ≤ 169) ∨ (88 ≤ p ∧ p ≤ 92)

/-- The words of a slot the invariant reads. -/
abbrev slotW (w : String) : Prop :=
  w = "used" ∨ w = "sfd" ∨ w = "sev" ∨ w = "sid" ∨ w = "set" ∨ w = "sarm"

theorem WK.frame {g g' : Store} {c : Cpu} (h : WK g c)
    (hps : g "pseq" 0 ≤ g' "pseq" 0) (hns : g "nser" 0 ≤ g' "nser" 0)
    (hfz : frzP c.pc → ∀ w, slotW w → g' w (sa c (c.l "j")) = g w (sa c (c.l "j")))
    (hft : c.pc = 32 → (∀ x, g' "ftab" x ≠ c.l "tf" + 1) ∧
      (∀ a, g' "used" a ≠ 0 → g' "sid" a ≠ c.l "tf" + 1)) : WK g' c where
  sqle := fun hp => Nat.le_trans (h.sqle hp) hps
  maxp := h.maxp
  i0 := h.i0
  jv := h.jv
  p147 := h.p147
  u138 := fun hp => by rw [hfz (by omega) "used" (by simp [slotW])]; exact h.u138 hp
  f139 := fun hp => by rw [hfz (by omega) "sfd" (by simp [slotW])]; exact h.f139 hp
  e140 := fun hp => by rw [hfz (by omega) "sev" (by simp [slotW])]; exact h.e140 hp
  u158 := fun hp => by rw [hfz (by omega) "used" (by simp [slotW])]; exact h.u158 hp
  f159 := fun hp => by rw [hfz (by omega) "sfd" (by simp [slotW])]; exact h.f159 hp
  e160 := fun hp => by rw [hfz (by omega) "sev" (by simp [slotW])]; exact h.e160 hp
  i161 := fun hp => by rw [hfz (by omega) "sid" (by simp [slotW])]; exact h.i161 hp
  mt := fun hp => by
    rw [hfz (by omega) "used" (by simp [slotW]), hfz (by omega) "sfd" (by simp [slotW]),
      hfz (by omega) "sid" (by simp [slotW])]
    exact h.mt hp
  et167 := fun hp => by rw [hfz (by omega) "set" (by simp [slotW])]; exact h.et167 hp
  a168 := fun hp => by rw [hfz (by omega) "sarm" (by simp [slotW])]; exact h.a168 hp
  dn := h.dn
  rc := h.rc
  c209 := h.c209
  idn := fun hp => Nat.le_trans (h.idn hp) hns
  tfn := fun hp => Nat.lt_of_lt_of_le (h.tfn hp) hns
  tff := fun hp => (hft hp).1
  tfs := fun hp => (hft hp).2
  sidv := fun hp => by rw [hfz (by omega) "sid" (by simp [slotW])]; exact h.sidv hp

/-- The general step: what the stepping CPU `k` must show of its own
new state and of what it wrote; the other CPUs' clauses follow. -/
theorem J.gen {s : Sys n} (hJ : J s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hps : s.g "pseq" 0 ≤ g' "pseq" 0) (hns : s.g "nser" 0 ≤ g' "nser" 0)
    (how : OW s → OW { g := g', cpu := upd s.cpu k c', ctx := s.ctx } ∨ s.g "pseq" 0 < g' "pseq" 0)
    (hrep : ∀ ep j, Rep g' ep j → Rep s.g ep j ∨ OW { g := g', cpu := upd s.cpu k c', ctx := s.ctx })
    (hfz : ∀ c, c ≠ k → frzP (s.cpu c).pc → ∀ w, slotW w →
      g' w (sa (s.cpu c) ((s.cpu c).l "j")) = s.g w (sa (s.cpu c) ((s.cpu c).l "j")))
    (hfl : ∀ c, c ≠ k → FL s.g (s.cpu c) → ¬ FL g' (s.cpu c) →
      Dw g' (OW { g := g', cpu := upd s.cpu k c', ctx := s.ctx }) (s.cpu c) ((s.cpu c).l "j"))
    (hmz : ∀ x, s.g "frdy" x = 0 → g' "frdy" x ≠ 0 → OW { g := g', cpu := upd s.cpu k c', ctx := s.ctx })
    (hft : ∀ c, c ≠ k → (s.cpu c).pc = 32 → (∀ x, g' "ftab" x ≠ (s.cpu c).l "tf" + 1) ∧
      (∀ a, g' "used" a ≠ 0 → g' "sid" a ≠ (s.cpu c).l "tf" + 1))
    (h1 : ∀ x, g' "ftab" x ≤ g' "nser" 0)
    (h2 : ∀ a, g' "used" a ≠ 0 → g' "sid" a ≤ g' "nser" 0)
    (h5 : ∀ c, c ≠ k → c'.pc = 32 → (s.cpu c).pc = 32 → c'.l "tf" ≠ (s.cpu c).l "tf")
    (h6a : ∀ c, c ≠ k → c'.pc = 32 → 38 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 92 →
      (s.cpu c).l "id" ≠ c'.l "tf" + 1)
    (h6b : ∀ c, c ≠ k → (s.cpu c).pc = 32 → 38 ≤ c'.pc ∧ c'.pc ≤ 92 →
      c'.l "id" ≠ (s.cpu c).l "tf" + 1)
    (hk : WK g' c')
    (hcov : ∀ j, Cov c' j → Dw g' (OW { g := g', cpu := upd s.cpu k c', ctx := s.ctx }) c' j)
    (hfk : FLD g' (OW { g := g', cpu := upd s.cpu k c', ctx := s.ctx }) c')
    (hmk : MZ g' (OW { g := g', cpu := upd s.cpu k c', ctx := s.ctx }) c') :
    J { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hD : ∀ c, c ≠ k → ∀ j, (s.cpu c).l "sq" ≤ s.g "pseq" 0 → Dw s.g (OW s) (s.cpu c) j →
      Dw g' (OW { g := g', cpu := upd s.cpu k c', ctx := s.ctx }) (s.cpu c) j :=
    fun c _ j hle h => Dw_step hps how (hrep _ j) rfl rfl hle h
  refine ⟨fun c => ?_, fun c j hc => ?_, fun c => ?_, fun c => ?_, h1, h2, fun c c2 hcc hp1 hp2 => ?_,
    fun c c2 hp1 hp2 => ?_⟩
  · by_cases e : c = k
    · subst e; simpa using hk
    · simp only [upd_ne _ _ _ _ e]
      exact (hJ.wk c).frame hps hns (hfz c e) (hft c e)
  · by_cases e : c = k
    · subst e; simp only [upd_same] at hc ⊢; exact hcov j hc
    · simp only [upd_ne _ _ _ _ e] at hc ⊢
      have hle : (s.cpu c).l "sq" ≤ s.g "pseq" 0 := by
        apply (hJ.wk c).sqle; unfold Cov at hc; omega
      exact hD c e j hle (hJ.cov c j hc)
  · by_cases e : c = k
    · subst e; simpa using hfk
    · simp only [upd_ne _ _ _ _ e]
      intro hr
      have hle : (s.cpu c).l "sq" ≤ s.g "pseq" 0 := (hJ.wk c).sqle (by omega)
      by_cases hf : FL g' (s.cpu c)
      · exact Or.inl hf
      · rcases hJ.fl c hr with h | h
        · exact Or.inr (hfl c e h hf)
        · exact Or.inr (hD c e _ hle h)
  · by_cases e : c = k
    · subst e; simpa using hmk
    · simp only [upd_ne _ _ _ _ e]
      intro hr hp hm
      have hle : (s.cpu c).l "sq" ≤ s.g "pseq" 0 := (hJ.wk c).sqle (by omega)
      by_cases hf : g' "frdy" ((s.cpu c).l "pid") = 0
      · exact Or.inl hf
      · rcases hJ.mz c hr hp hm with h | h
        · exact Or.inr (Or.inr (Or.inl (hmz _ h hf)))
        · exact Or.inr (hD c e _ hle h)
  · by_cases e1 : c = k
    · subst e1
      have e2 : c2 ≠ c := fun e => hcc e.symm
      simp only [upd_same, upd_ne _ _ _ _ e2] at hp1 hp2 ⊢
      exact h5 c2 e2 hp1 hp2
    · by_cases e2 : c2 = k
      · subst e2
        simp only [upd_same, upd_ne _ _ _ _ e1] at hp1 hp2 ⊢
        exact fun e => h5 c e1 hp2 hp1 e.symm
      · simp only [upd_ne _ _ _ _ e1, upd_ne _ _ _ _ e2] at hp1 hp2 ⊢
        exact hJ.s5 c c2 hcc hp1 hp2
  · by_cases e1 : c = k
    · subst e1
      by_cases e2 : c2 = c
      · subst e2; simp only [upd_same] at hp1 hp2; omega
      · simp only [upd_same, upd_ne _ _ _ _ e2] at hp1 hp2 ⊢
        exact h6a c2 e2 hp1 hp2
    · by_cases e2 : c2 = k
      · subst e2
        simp only [upd_same, upd_ne _ _ _ _ e1] at hp1 hp2 ⊢
        exact h6b c e1 hp1 hp2
      · simp only [upd_ne _ _ _ _ e1, upd_ne _ _ _ _ e2] at hp1 hp2 ⊢
        exact hJ.s6 c c2 hp1 hp2

/-- A step that writes none of the words the invariant reads and
leaves the stepping CPU owing if it owed. -/
theorem J.quiet {s : Sys n} (hJ : J s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hwu : ∀ x, g' "used" x = s.g "used" x) (hwf : ∀ x, g' "sfd" x = s.g "sfd" x)
    (hwe : ∀ x, g' "sev" x = s.g "sev" x) (hwi : ∀ x, g' "sid" x = s.g "sid" x)
    (hwt : ∀ x, g' "set" x = s.g "set" x) (hwa : ∀ x, g' "sarm" x = s.g "sarm" x)
    (hwb : ∀ x, g' "ftab" x = s.g "ftab" x) (hwr : ∀ x, g' "frdy" x = s.g "frdy" x)
    (hwn : ∀ x, g' "nser" x = s.g "nser" x) (hwp : ∀ x, g' "pseq" x = s.g "pseq" x)
    (how : OweP (s.cpu k) → OweP c')
    (h32 : c'.pc ≠ 32)
    (h6 : ∀ c, c ≠ k → (s.cpu c).pc = 32 → 38 ≤ c'.pc ∧ c'.pc ≤ 92 →
      c'.l "id" ≠ (s.cpu c).l "tf" + 1)
    (hk : WK g' c')
    (hcov : ∀ j, Cov c' j → (Cov (s.cpu k) j ∧ c'.l "sq" = (s.cpu k).l "sq" ∧
        c'.l "ep" = (s.cpu k).l "ep") ∨ Dw g' (OW s) c' j)
    (hfk : FLD g' (OW s) c') (hmk : MZ g' (OW s) c') :
    J { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hOW := OW_keep (g' := g') how
  have hrep : ∀ ep j, Rep g' ep j → Rep s.g ep j := by
    intro ep j h; unfold Rep at *; simp only [hwu, hwf, hwi, hwt, hwa, hwb, hwr] at h; exact h
  have hDm : ∀ {c : Cpu} {j : Nat}, Dw g' (OW s) c j →
      Dw g' (OW { g := g', cpu := upd s.cpu k c', ctx := s.ctx }) c j := by
    intro c j h; unfold Dw at *
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hOW h))
    · exact Or.inr (Or.inr h)
  refine J.gen hJ k c' g' (Nat.le_of_eq (hwp 0).symm) (Nat.le_of_eq (hwn 0).symm) (fun h => Or.inl (hOW h))
    (fun ep j h => Or.inl (hrep ep j h)) (fun _ _ _ w hw => by
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hwu _
      · exact hwf _
      · exact hwe _
      · exact hwi _
      · exact hwt _
      · exact hwa _)
    (fun c _ hf hf' => absurd (by unfold FL at *; simp only [hwu, hwf, hwe]; exact hf) hf')
    (fun x h h' => absurd (by rw [hwr]; exact h) h')
    (fun c _ hp => ⟨fun x => by rw [hwb]; exact (hJ.wk c).tff hp x,
      fun a ha => by rw [hwu] at ha; rw [hwi]; exact (hJ.wk c).tfs hp a ha⟩)
    (fun x => by rw [hwb, hwn]; exact hJ.s1 x)
    (fun a ha => by rw [hwu] at ha; rw [hwi, hwn]; exact hJ.s2 a ha)
    (fun _ _ hp => absurd hp h32) (fun _ _ hp => absurd hp h32) h6 hk ?_ ?_ ?_
  · intro j hc
    rcases hcov j hc with ⟨h, hsq, hep⟩ | h
    · have hle : (s.cpu k).l "sq" ≤ s.g "pseq" 0 := by
        apply (hJ.wk k).sqle; unfold Cov at h; omega
      exact Dw_step (Nat.le_of_eq (hwp 0).symm) (fun h => Or.inl (hOW h)) (fun h => Or.inl (hrep _ _ h))
        hsq hep hle (hJ.cov k j h)
    · exact hDm h
  · intro hr
    rcases hfk hr with h | h
    · exact Or.inl h
    · exact Or.inr (hDm h)
  · intro hr hp hm
    rcases hmk hr hp hm with h | h
    · exact Or.inl h
    · exact Or.inr (hDm h)

/-- A slot a clause reads under its CPU's lock is not the one another
holder writes. -/
theorem frz_ne {s : Sys n} (hI : Inv s) {c k : Fin n} (hck : c ≠ k) (hc : frzP (s.cpu c).pc)
    (hk : heldP (s.cpu k).pc) (hj : (s.cpu k).l "j" < 64) :
    (s.cpu c).l "ep" * 64 + (s.cpu c).l "j" ≠ (s.cpu k).l "ep" * 64 + (s.cpu k).l "j" := by
  intro e
  have hjc : (s.cpu c).l "j" < 64 := by
    rcases hc with hc | hc | hc
    · exact (hI.cpu c).jb (Or.inr (by omega))
    · exact (hI.cpu c).jb (Or.inr (by omega))
    · exact ((hI.cpu c).jf (by omega)).2
  have hep : (s.cpu c).l "ep" = (s.cpu k).l "ep" := by omega
  have hhc : heldP (s.cpu c).pc := by unfold heldP; omega
  have hlc := (hI.cpu c).lp (Or.inr hhc)
  have hlk := (hI.cpu k).lp (Or.inr hk)
  exact hck (mutex_l hI c k (Or.inl hhc) (Or.inl hk) (by rw [hlc, hlk, hep]))

/-- A store of 0 to a slot's `used` or `sarm`, a file's readiness or a
descriptor makes no slot reportable. -/
theorem Rep_used0 {g : Store} {b ep j : Nat} (h : Rep (g.set "used" b 0) ep j) : Rep g ep j := by
  unfold Rep at *
  by_cases e : ep * 64 + j = b <;> simp_all

theorem Rep_sarm0 {g : Store} {b ep j : Nat} (h : Rep (g.set "sarm" b 0) ep j) : Rep g ep j := by
  unfold Rep at *
  by_cases e : ep * 64 + j = b <;> simp_all

theorem Rep_frdy0 {g : Store} {b ep j : Nat} (h : Rep (g.set "frdy" b 0) ep j) : Rep g ep j := by
  unfold Rep at *
  by_cases e : g "sid" (ep * 64 + j) = b <;> simp_all

theorem Rep_ftab0 {g : Store} {b ep j : Nat} (h : Rep (g.set "ftab" b 0) ep j) : Rep g ep j := by
  unfold Rep at *
  by_cases e : g "sfd" (ep * 64 + j) = b <;> simp_all <;> omega

/-- A slot the first look found, cleared: not reportable now. -/
theorem FL_used0 {g : Store} {b : Nat} {c : Cpu} (h : FL g c) (h' : ¬ FL (g.set "used" b 0) c) :
    ¬ Rep (g.set "used" b 0) (c.l "ep") (c.l "j") := by
  intro hr; apply h'
  unfold FL Rep at *
  by_cases e : c.l "ep" * 64 + c.l "j" = b <;> simp_all

/-- The stepping CPU's covered slots, carried by `Dw_step`. -/
theorem J.covk {s : Sys n} (hJ : J s) (k : Fin n) {c' : Cpu} {g' : Store} {ow' : Prop}
    (hps : s.g "pseq" 0 ≤ g' "pseq" 0) (how : OW s → ow' ∨ s.g "pseq" 0 < g' "pseq" 0)
    (hrep : ∀ ep j, Rep g' ep j → Rep s.g ep j ∨ ow') (hsq : c'.l "sq" = (s.cpu k).l "sq")
    (hep : c'.l "ep" = (s.cpu k).l "ep") {j : Nat} (hc : Cov (s.cpu k) j) : Dw g' ow' c' j :=
  Dw_step hps how (hrep _ _) hsq hep ((hJ.wk k).sqle (by unfold Cov at hc; omega)) (hJ.cov k j hc)

/-- Every slot below EPOLL_WATCH_MAX is one of a pass's sixty-four. -/
theorem cover (st i j : Nat) (hi : 64 ≤ i) (hj : j < 64) :
    ∃ i', i' < i ∧ j = (st + i') % 64 :=
  ⟨(j + 64 - st % 64) % 64, by omega, by omega⟩

/-! ## The step theorem -/

set_option hygiene false in
/-- The stepping CPU's facts at its new pc. -/
macro "wwk " hp:ident : tactic =>
  `(tactic| (have hw := hJ.wk k
             obtain ⟨w_sqle, w_maxp, w_i0, w_jv, w_p147, w_u138, w_f139, w_e140, w_u158, w_f159,
               w_e160, w_i161, w_mt, w_et167, w_a168, w_dn, w_rc, w_c209, w_idn, w_tfn, w_tff, w_tfs,
               w_sidv⟩ := hw
             cut_clauses [$hp:ident, upd_apply, Store.set_def, sa, Nat.reduceAdd, Nat.reduceMul,
               String.reduceEq, eq_self_iff_true] <;>
               (first | assumption | omega | (simp_all; done) | (simp_all <;> omega) |
                 exact hJ.s1 _ | skip)))

set_option hygiene false in
macro "wow " hp:ident : tactic =>
  `(tactic| (intro ho
             cut_simp [OweP, $hp:ident, upd_apply, String.reduceEq, Nat.reduceAdd] at ho ⊢ <;>
               first | omega | simp_all))

set_option hygiene false in
macro "w32 " hp:ident : tactic =>
  `(tactic| (simp [$hp:ident]))

set_option hygiene false in
macro "w6 " hp:ident : tactic =>
  `(tactic| (intro c _ hp32 hr
             cut_simp [$hp:ident, upd_apply, String.reduceEq, Nat.reduceAdd] at hr ⊢ <;>
               first | exact hJ.s6 c k hp32 (by omega) | exact (hJ.wk c).tff hp32 _))

set_option hygiene false in
/-- The stepping CPU's covered slots where its step decides one. -/
macro "wcovx " hp:ident : tactic =>
  `(tactic| first
    | (guard_hyp $hp:ident : (s.cpu k).pc = 125
       left
       obtain ⟨h1, h2, h3⟩ := hj
       refine ⟨h1, h2, cover _ _ _ ?_ h3⟩
       have hm := w_maxp (by omega)
       exact Nat.le_of_not_lt fun hi => hc (decide_eq_true hi) (decide_eq_true (by omega)) h2)
    | (first | guard_hyp $hp:ident : (s.cpu k).pc = 141 | guard_hyp $hp:ident : (s.cpu k).pc = 181
       left; rcases hj with hj | hj
       · exact Or.inl hj
       · exact Or.inr ⟨hj.1, hc⟩)
    | (guard_hyp $hp:ident : (s.cpu k).pc = 137
       rcases hj with hj | hj
       · exact Or.inl hj
       · right; rw [hj.1]
         exact Dw_congr (by simp [upd_apply]) (by simp [upd_apply]) (Dw_nused (c := s.cpu k) hj.2))
    | (guard_hyp $hp:ident : (s.cpu k).pc = 161
       rcases hj with hj | hj
       · exact Or.inl hj
       · right; rw [hj.1]
         have hfo := hJ.fl k
         unfold FLD at hfo
         rcases hfo (Or.inr (by omega)) with h | h
         · exfalso
           obtain ⟨h1, h2, h3⟩ := h
           exact hc (by rw [w_u158 (by omega)]; exact h1) (by rw [w_f159 (by omega)]; exact h2)
             (by rw [w_e160 (by omega)]; exact h3)
         · exact h)
    | (guard_hyp $hp:ident : (s.cpu k).pc = 165
       rcases hj with hj | hj
       · exact Or.inl hj
       · right; rw [hj.1]
         have hmt := w_mt (by omega)
         have hidp := (hI.cpu k).idp (by omega)
         by_cases hpd : (s.cpu k).l "pid" = 0
         · exact Dw_nsid (by rw [hmt.2.2, hidp, hpd])
         · have hmo := hJ.mz k
           unfold MZ at hmo
           rcases hmo (by omega) hpd hc with h | h
           · exact Dw_nfrdy (by rw [hmt.2.2, hidp]; exact h)
           · exact h)
    | (guard_hyp $hp:ident : (s.cpu k).pc = 169
       rcases hj with hj | hj
       · exact Or.inl hj
       · right; rw [hj.1]
         exact Dw_nlt (by rw [← w_et167 (by omega)]; exact hc.1)
           (by rw [← w_a168 (by omega)]; exact hc.2.1))
    | (guard_hyp $hp:ident : (s.cpu k).pc = 206
       obtain ⟨h1, h2, i', hi', hj'⟩ := hj
       left
       by_cases e : i' < (s.cpu k).l "i"
       · exact Or.inl ⟨h1, h2, i', e, hj'⟩
       · have : i' = (s.cpu k).l "i" := by omega
         exact Or.inr ⟨by rw [w_jv (by omega), hj', this], h1, h2⟩)
    | (guard_hyp $hp:ident : (s.cpu k).pc = 209
       exfalso; have := w_c209 (by omega); simp_all))

set_option hygiene false in
macro "wcov " hp:ident : tactic =>
  `(tactic| (intro j hj
             have hw := hJ.wk k
             obtain ⟨w_sqle, w_maxp, w_i0, w_jv, w_p147, w_u138, w_f139, w_e140, w_u158, w_f159,
               w_e160, w_i161, w_mt, w_et167, w_a168, w_dn, w_rc, w_c209, w_idn, w_tfn, w_tff, w_tfs,
               w_sidv⟩ := hw
             cut_simp [Cov, $hp:ident, upd_apply, String.reduceEq, Nat.reduceAdd, Nat.add_one_ne_zero,
               eq_self_iff_true] at hj ⊢ <;>
               (first | (exact Or.inl hj) | (left; simp_all; done) | (left; omega) | wcovx $hp | skip)))



set_option hygiene false in
macro "wfl " hp:ident : tactic =>
  `(tactic| (have hfo := hJ.fl k
             have hw := hJ.wk k
             obtain ⟨w_sqle, w_maxp, w_i0, w_jv, w_p147, w_u138, w_f139, w_e140, w_u158, w_f159,
               w_e160, w_i161, w_mt, w_et167, w_a168, w_dn, w_rc, w_c209, w_idn, w_tfn, w_tff, w_tfs,
               w_sidv⟩ := hw
             unfold FLD at hfo ⊢
             intro hr
             cut_simp [$hp:ident, upd_apply, String.reduceEq, Nat.reduceAdd, Store.set_def, sa, FL,
               Dw, Rep, eq_self_iff_true] at * <;>
               first | assumption | (simp_all; done) | skip))

set_option hygiene false in
macro "wmz " hp:ident : tactic =>
  `(tactic| (have hmo := hJ.mz k
             have hw := hJ.wk k
             obtain ⟨w_sqle, w_maxp, w_i0, w_jv, w_p147, w_u138, w_f139, w_e140, w_u158, w_f159,
               w_e160, w_i161, w_mt, w_et167, w_a168, w_dn, w_rc, w_c209, w_idn, w_tfn, w_tff, w_tfs,
               w_sidv⟩ := hw
             unfold MZ at hmo ⊢
             intro hr hpd hm
             cut_simp [$hp:ident, upd_apply, String.reduceEq, Nat.reduceAdd, Store.set_def, sa,
               Dw, Rep, eq_self_iff_true] at * <;>
               first | assumption | (simp_all; done) | skip))

set_option hygiene false in
macro "wowk " hp:ident : tactic =>
  `(tactic| (cut_simp [OweP, $hp:ident, Nat.reduceAdd, upd_apply, String.reduceEq]))

set_option hygiene false in
/-- The stepping CPU's three scan clauses, at a pc outside them. -/
macro "wout " hp:ident : tactic =>
  `(tactic| first
    | (intro j hj; cut_simp [Cov, $hp:ident, Nat.reduceAdd] at hj; done)
    | (unfold FLD; intro hr; cut_simp [$hp:ident, Nat.reduceAdd] at hr; done)
    | (unfold MZ; intro hr; cut_simp [$hp:ident, Nat.reduceAdd] at hr; done))

set_option hygiene false in
/-- The serials' clauses of the other CPUs, a step that writes none of
`ftab`, `used`, `sid`, `nser`. -/
macro "wsr" : tactic =>
  `(tactic| first
    | (intro c _ hp32
       exact ⟨fun x => by simpa [Store.set_def] using (hJ.wk c).tff hp32 x,
         fun a ha => by
           simp only [Store.set_def, String.reduceEq, false_and, ite_false] at ha ⊢
           exact (hJ.wk c).tfs hp32 a ha⟩)
    | (intro x; simpa [Store.set_def] using hJ.s1 x)
    | (intro a ha
       simp only [Store.set_def, String.reduceEq, false_and, ite_false] at ha ⊢
       exact hJ.s2 a ha))

set_option hygiene false in
/-- A store to a slot word by the lock's holder, which owes a notify
after it; the serials' clauses of the other CPUs and the stepping
CPU's own clauses are left. -/
macro "wown2 " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             have hjk : (s.cpu k).l "j" < 64 := by
               first | (exact ((hI.cpu k).jf (by omega)).2) | (exact ((hI.cpu k).jh (by omega)).2) | (exact (hI.cpu k).jb (by omega))
             refine J.gen hJ k _ _ (by simp [Store.set_def]) (by simp [Store.set_def])
               (fun _ => Or.inl (OW_new (by wowk $hp)))
               (fun _ _ _ => Or.inr (OW_new (by wowk $hp)))
               (fun c hck hc w hw => by
                 have hne := frz_ne hI hck hc (by simp [heldP, $hp:ident]) hjk
                 rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Store.set_def, sa, hne])
               (fun _ _ _ _ => Or.inr (Or.inl (OW_new (by wowk $hp))))
               (fun _ _ _ => OW_new (by wowk $hp))
               ?_ (by wsr) ?_ (fun _ _ h => by cut_simp [$hp:ident, Nat.reduceAdd] at h)
               (fun _ _ h => by cut_simp [$hp:ident, Nat.reduceAdd] at h) (by w6 $hp) ?_
               (fun _ _ => Or.inr (Or.inl (OW_new (by wowk $hp))))
               (fun _ => Or.inr (Or.inr (Or.inl (OW_new (by wowk $hp)))))
               (fun _ _ _ => Or.inr (Or.inr (Or.inl (OW_new (by wowk $hp)))))))

set_option hygiene false in
/-- A store to a slot word (not `used`, not `sid`) by the lock's
holder, which owes a notify after it. -/
macro "wown " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             have hjk : (s.cpu k).l "j" < 64 := by
               first | (exact ((hI.cpu k).jf (by omega)).2) | (exact ((hI.cpu k).jh (by omega)).2) | (exact (hI.cpu k).jb (by omega))
             refine J.gen hJ k _ _ (by simp [Store.set_def]) (by simp [Store.set_def])
               (fun _ => Or.inl (OW_new (by wowk $hp)))
               (fun _ _ _ => Or.inr (OW_new (by wowk $hp)))
               (fun c hck hc w hw => by
                 have hne := frz_ne hI hck hc (by simp [heldP, $hp:ident]) hjk
                 rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Store.set_def, sa, hne])
               (fun _ _ _ _ => Or.inr (Or.inl (OW_new (by wowk $hp))))
               (fun _ _ _ => OW_new (by wowk $hp))
               (by wsr) (by wsr) (by wsr) (fun _ _ h => by cut_simp [$hp:ident, Nat.reduceAdd] at h)
               (fun _ _ h => by cut_simp [$hp:ident, Nat.reduceAdd] at h) (by w6 $hp) ?_
               (fun _ _ => Or.inr (Or.inl (OW_new (by wowk $hp))))
               (fun _ => Or.inr (Or.inr (Or.inl (OW_new (by wowk $hp)))))
               (fun _ _ _ => Or.inr (Or.inr (Or.inl (OW_new (by wowk $hp)))))
             wwk $hp))

set_option hygiene false in
/-- A count of the poll sequence: the debt paid. -/
macro "wpay " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine J.gen hJ k _ _ (by simp [Store.set_def]) (by simp [Store.set_def])
               (fun _ => Or.inr (by simp [Store.set_def]))
               (fun ep j h => Or.inl (by unfold Rep at *; simpa [Store.set_def] using h))
               (fun c _ _ w hw => by rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Store.set_def])
               (fun c _ hf hf' => absurd (by unfold FL at *; simpa [Store.set_def] using hf) hf')
               (fun x h h' => absurd (by simpa [Store.set_def] using h) h')
               (by wsr) (by wsr) (by wsr) (fun _ _ h => by cut_simp [$hp:ident, Nat.reduceAdd] at h)
               (fun _ _ h => by cut_simp [$hp:ident, Nat.reduceAdd] at h)
               (fun _ _ _ h => by cut_simp [$hp:ident, Nat.reduceAdd] at h) ?_ ?_ ?_ ?_
             · wwk $hp
             · first
                 | wout $hp
                 | (intro j _
                    left
                    have hle := (hJ.wk k).sqle (by omega)
                    simp only [Store.set_def, upd_apply, String.reduceEq, ite_false, ite_true, and_self]
                    omega)
             · wout $hp
             · wout $hp))

set_option hygiene false in
/-- A quiet step, its post-state explicit. -/
macro "wqr " hp:ident : tactic =>
  `(tactic| (refine J.quiet hJ k _ _ (by efr) (by efr) (by efr) (by efr) (by efr) (by efr) (by efr)
               (by efr) (by efr) (by efr) ?_ ?_ ?_ ?_ ?_ ?_ ?_
             · wow $hp
             · w32 $hp
             · w6 $hp
             · wwk $hp
             · wcov $hp
             · wfl $hp
             · wmz $hp))

set_option hygiene false in
macro "wq " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             wqr $hp))

set_option hygiene false in
macro "wqb " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             (try split) <;>
             (try (rename_i hc
                   first | (replace hc := of_decide_eq_true hc)
                         | (replace hc := fun hx => hc (decide_eq_true hx))
                         | (simp at hc) | skip)) <;>
             wqr $hp))

set_option hygiene false in
macro "wqa " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             by_cases hc : s.g "owner" ((s.cpu k).l "l") = 0
             · simp only [hc, ite_true]
               wqr $hp
             · simp only [hc, ite_false]
               wqr $hp))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem J_step_w0 (s : Sys n) (k : Fin n) (v : Nat) (_hI : Inv s) (hJ : J s)
    (hlo : 0 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 60) : J (step prog s k v) := by
  pc_cases (s.cpu k).pc : 0 .. 60 with hp
  · omega
  · wq hp      -- 0
  · wq hp      -- 1
  · wqb hp      -- 2
  · wq hp      -- 3
  · wq hp      -- 4
  · wq hp      -- 5
  · wqb hp      -- 6
  · wqb hp      -- 7
  · wq hp      -- 8
  · wqb hp      -- 9
  · wq hp      -- 10
  · wqb hp      -- 11
  · wq hp      -- 12
  · wq hp      -- 13
  · step_simp hp prog_eq
    refine J.gen hJ k _ _ (by simp [Store.set_def]) (by simp [Store.set_def])
      (fun _ => Or.inl (OW_new (by wowk hp))) (fun _ _ _ => Or.inr (OW_new (by wowk hp)))
      (fun c _ _ w hw => by rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Store.set_def])
      (fun _ _ _ _ => Or.inr (Or.inl (OW_new (by wowk hp)))) (fun _ _ _ => OW_new (by wowk hp))
      (by wsr) (by wsr) (by wsr) (fun _ _ h => by cut_simp [hp, Nat.reduceAdd] at h)
      (fun _ _ h => by cut_simp [hp, Nat.reduceAdd] at h)
      (fun _ _ _ h => by cut_simp [hp, Nat.reduceAdd] at h) ?_
      (fun _ _ => Or.inr (Or.inl (OW_new (by wowk hp))))
      (fun _ => Or.inr (Or.inr (Or.inl (OW_new (by wowk hp)))))
      (fun _ _ _ => Or.inr (Or.inr (Or.inl (OW_new (by wowk hp)))))
    wwk hp      -- 14
  · wq hp      -- 15
  · wpay hp      -- 16
  · wq hp      -- 17
  · wq hp      -- 18
  · wqb hp      -- 19
  · wq hp      -- 20
  · wqb hp      -- 21
  · step_simp hp prog_eq
    refine J.gen hJ k _ _ (by simp [Store.set_def]) (by simp [Store.set_def])
      (fun h => Or.inl (OW_keep (by wow hp) h)) (fun _ _ h => Or.inl (Rep_frdy0 h))
      (fun c _ _ w hw => by rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Store.set_def])
      (fun c _ hf hf' => absurd (by unfold FL at *; simpa [Store.set_def] using hf) hf')
      (fun x h h' => absurd (by simp only [Store.set_def]; split <;> simp_all) h')
      (by wsr) (by wsr) (by wsr) (fun _ _ h => by cut_simp [hp, Nat.reduceAdd] at h)
      (fun _ _ h => by cut_simp [hp, Nat.reduceAdd] at h)
      (fun _ _ _ h => by cut_simp [hp, Nat.reduceAdd] at h) ?_ ?_ ?_ ?_
    · wwk hp
    · wout hp
    · wout hp
    · wout hp      -- 22
  · wq hp      -- 23
  · wq hp      -- 24
  · wqb hp      -- 25
  · step_simp hp prog_eq
    refine J.gen hJ k _ _ (by simp [Store.set_def]) (by simp [Store.set_def])
      (fun h => Or.inl (OW_keep (by wow hp) h)) (fun _ _ h => Or.inl (Rep_ftab0 h))
      (fun c _ _ w hw => by rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Store.set_def])
      (fun c _ hf hf' => absurd (by unfold FL at *; simpa [Store.set_def] using hf) hf')
      (fun x h h' => absurd (by simpa [Store.set_def] using h) h')
      (fun c _ hp32 => ⟨fun x => by
          have := (hJ.wk c).tff hp32 x
          simp only [Store.set_def]; split <;> simp_all,
        fun a ha => by
          simp only [Store.set_def, String.reduceEq, false_and, ite_false] at ha ⊢
          exact (hJ.wk c).tfs hp32 a ha⟩)
      (fun x => by have := hJ.s1 x; simp only [Store.set_def]; split <;> simp_all)
      (by wsr) (fun _ _ h => by cut_simp [hp, Nat.reduceAdd] at h)
      (fun _ _ h => by cut_simp [hp, Nat.reduceAdd] at h)
      (fun _ _ _ h => by cut_simp [hp, Nat.reduceAdd] at h) ?_ ?_ ?_ ?_
    · wwk hp
    · wout hp
    · wout hp
    · wout hp      -- 26
  · wq hp      -- 27
  · wqb hp      -- 28
  · wq hp      -- 29
  · wqb hp      -- 30
  · step_simp hp prog_eq
    refine J.gen hJ k _ _ (by simp [Store.set_def]) (by simp [Store.set_def])
      (fun h => Or.inl (OW_keep (by wow hp) h))
      (fun ep j h => Or.inl (by unfold Rep at *; simpa [Store.set_def] using h))
      (fun c _ _ w hw => by rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Store.set_def])
      (fun c _ hf hf' => absurd (by unfold FL at *; simpa [Store.set_def] using hf) hf')
      (fun x h h' => absurd (by simpa [Store.set_def] using h) h')
      (by wsr) (fun x => by have := hJ.s1 x; simp [Store.set_def] <;> omega)
      (fun a ha => by
        have := hJ.s2 a
        simp only [Store.set_def, String.reduceEq, false_and, ite_false, true_and, and_self,
          ite_true] at ha ⊢
        have := this ha; omega)
      (fun c _ _ hp2 => by have := (hJ.wk c).tfn hp2; simp [upd_apply] <;> omega)
      (fun c _ _ hr => by have := (hJ.wk c).idn hr; simp [upd_apply] <;> omega)
      (fun _ _ _ h => by cut_simp [hp, Nat.reduceAdd] at h) ?_ ?_ ?_ ?_
    · constructor <;> (try (intro hh; cut_simp [hp, Nat.reduceAdd] at hh; done))
      · intro _; simp [Store.set_def, upd_apply]
      · intro _ x; have := hJ.s1 x; simp [Store.set_def, upd_apply] <;> omega
      · intro _ a ha
        have := hJ.s2 a
        simp only [Store.set_def, upd_apply, String.reduceEq, false_and, ite_false, true_and,
          and_self, ite_true] at ha ⊢
        have := this ha; omega
    · wout hp
    · wout hp
    · wout hp      -- 31
  · step_simp hp prog_eq
    by_cases hc : s.g "ftab" ((s.cpu k).l "tfd") = 0
    · simp only [hc, ite_true]
      have htf := (hJ.wk k).tfn hp
      have htfs := (hJ.wk k).tfs hp
      refine J.gen hJ k _ _ (by simp [Store.set_def]) (by simp [Store.set_def])
        (fun h => Or.inl (OW_keep (by wow hp) h)) ?_
        (fun c _ _ w hw => by rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Store.set_def])
        (fun c _ hf hf' => absurd (by unfold FL at *; simpa [Store.set_def] using hf) hf')
        (fun x h h' => absurd (by simpa [Store.set_def] using h) h')
        ?_ ?_ (by wsr) (fun _ _ h => by cut_simp [hp, Nat.reduceAdd] at h)
        (fun _ _ h => by cut_simp [hp, Nat.reduceAdd] at h)
        (fun _ _ _ h => by cut_simp [hp, Nat.reduceAdd] at h) ?_ ?_ ?_ ?_
      · intro ep j h
        left
        unfold Rep at *
        by_cases e : s.g "sfd" (ep * 64 + j) = (s.cpu k).l "tfd"
        · exfalso
          simp only [Store.set_def, String.reduceEq, false_and, ite_false, true_and, e,
            ite_true] at h
          obtain ⟨h1, _, h3, _⟩ := h
          exact htfs _ h1 (by omega)
        · simpa [Store.set_def, e] using h
      · intro c hck hp32
        refine ⟨fun x => ?_, fun a ha => ?_⟩
        · have h5 := hJ.s5 k c (Ne.symm hck) hp hp32
          have := (hJ.wk c).tff hp32 x
          simp only [Store.set_def]; split <;> simp_all <;> omega
        · simp only [Store.set_def, String.reduceEq, false_and, ite_false] at ha ⊢
          exact (hJ.wk c).tfs hp32 a ha
      · intro x
        have := hJ.s1 x
        simp only [Store.set_def]; split <;> simp_all <;> omega
      · wwk hp
      · wout hp
      · wout hp
      · wout hp
    · simp only [hc, ite_false]
      wqr hp      -- 32
  · wq hp      -- 33
  · wq hp      -- 34
  · wqb hp      -- 35
  · wq hp      -- 36
  · wq hp      -- 37
  · wqb hp      -- 38
  · wq hp      -- 39
  · wq hp      -- 40
  · wq hp      -- 41
  · wq hp      -- 42
  · wqb hp      -- 43
  · wq hp      -- 44
  · wq hp      -- 45
  · wq hp      -- 46
  · wqb hp      -- 47
  · wqa hp      -- 48
  · wqb hp      -- 49
  · wq hp      -- 50
  · wq hp      -- 51
  · wq hp      -- 52
  · wq hp      -- 53
  · wq hp      -- 54
  · wq hp      -- 55
  · wqb hp      -- 56
  · wq hp      -- 57
  · wqb hp      -- 58
  · wq hp      -- 59
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem J_step_w1 (s : Sys n) (k : Fin n) (v : Nat) (hI : Inv s) (hJ : J s)
    (hlo : 60 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 120) : J (step prog s k v) := by
  pc_cases (s.cpu k).pc : 60 .. 120 with hp
  · omega
  · wqb hp      -- 60
  · wq hp      -- 61
  · wq hp      -- 62
  · wq hp      -- 63
  · wqb hp      -- 64
  · wq hp      -- 65
  · wq hp      -- 66
  · wq hp      -- 67
  · wq hp      -- 68
  · wqb hp      -- 69
  · wq hp      -- 70
  · wq hp      -- 71
  · wqb hp      -- 72
  · step_simp hp prog_eq
    have hjk : (s.cpu k).l "j" < 64 := ((hI.cpu k).jh (by omega)).2
    refine J.gen hJ k _ _ (by simp [Store.set_def]) (by simp [Store.set_def])
      (fun h => Or.inl (OW_keep (by wow hp) h)) (fun _ _ h => Or.inl (Rep_used0 h))
      (fun c hck hc w hw => by
        have hne := frz_ne hI hck hc (by simp [heldP, hp]) hjk
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Store.set_def, sa, hne])
      (fun c _ hf hf' => Or.inr (Or.inr (FL_used0 hf hf')))
      (fun x h h' => absurd (by simpa [Store.set_def] using h) h')
      ?_ (by wsr) ?_ (fun _ _ h => by cut_simp [hp, Nat.reduceAdd] at h)
      (fun _ _ h => by cut_simp [hp, Nat.reduceAdd] at h) (by w6 hp) ?_ ?_ ?_ ?_
    · intro c _ hp32
      refine ⟨fun x => by simpa [Store.set_def] using (hJ.wk c).tff hp32 x, fun a ha => ?_⟩
      have := (hJ.wk c).tfs hp32 a
      simp only [Store.set_def, String.reduceEq, false_and, ite_false, true_and] at ha ⊢
      split at ha <;> simp_all
    · intro a ha
      have := hJ.s2 a
      simp only [Store.set_def, String.reduceEq, false_and, ite_false, true_and] at ha ⊢
      split at ha <;> simp_all
    · wwk hp
    · wout hp
    · wout hp
    · wout hp      -- 73
  · wq hp      -- 74
  · wq hp      -- 75
  · wq hp      -- 76
  · wq hp      -- 77
  · wqb hp      -- 78
  · wqb hp      -- 79
  · wq hp      -- 80
  · wq hp      -- 81
  · wqb hp      -- 82
  · wq hp      -- 83
  · wq hp      -- 84
  · wq hp      -- 85
  · wown hp      -- 86
  · wown2 hp
    · intro c _ hp32
      refine ⟨fun x => by simpa [Store.set_def] using (hJ.wk c).tff hp32 x, fun a ha => ?_⟩
      have hjf := (hI.cpu k).jf (by omega)
      have hfr := (hI.cpu k).frv (by omega) (by omega)
      have := (hJ.wk c).tfs hp32 a
      simp only [Store.set_def, String.reduceEq, false_and, ite_false, true_and] at ha ⊢
      split
      · rename_i e; subst e; exfalso; apply ha; rw [hjf.1]; exact hfr.2
      · exact this ha
    · intro a ha
      have hjf := (hI.cpu k).jf (by omega)
      have hfr := (hI.cpu k).frv (by omega) (by omega)
      have := hJ.s2 a
      simp only [Store.set_def, String.reduceEq, false_and, ite_false, true_and] at ha ⊢
      split
      · rename_i e; subst e; exfalso; apply ha; rw [hjf.1]; exact hfr.2
      · exact this ha
    · wwk hp      -- 87
  · wown hp      -- 88
  · wown hp      -- 89
  · wq hp      -- 90
  · wown hp      -- 91
  · wown2 hp
    · intro c _ hp32
      refine ⟨fun x => by simpa [Store.set_def] using (hJ.wk c).tff hp32 x, fun a ha => ?_⟩
      simp only [Store.set_def, String.reduceEq, false_and, ite_false, true_and] at ha ⊢
      split at ha
      · rename_i e; subst e
        rw [(hJ.wk k).sidv (by omega)]; exact hJ.s6 c k hp32 (by omega)
      · exact (hJ.wk c).tfs hp32 a ha
    · intro a ha
      simp only [Store.set_def, String.reduceEq, false_and, ite_false, true_and] at ha ⊢
      split at ha
      · rename_i e; subst e
        rw [(hJ.wk k).sidv (by omega)]; exact (hJ.wk k).idn (by omega)
      · exact hJ.s2 a ha
    · wwk hp      -- 92
  · wq hp      -- 93
  · wq hp      -- 94
  · wqb hp      -- 95
  · wq hp      -- 96
  · wq hp      -- 97
  · wq hp      -- 98
  · wqb hp      -- 99
  · wown hp      -- 100
  · wown hp      -- 101
  · wq hp      -- 102
  · wown hp      -- 103
  · wq hp      -- 104
  · wown2 hp
    · intro c _ hp32
      refine ⟨fun x => by simpa [Store.set_def] using (hJ.wk c).tff hp32 x, fun a ha => ?_⟩
      have := (hJ.wk c).tfs hp32 a
      simp only [Store.set_def, String.reduceEq, false_and, ite_false, true_and] at ha ⊢
      split at ha <;> simp_all
    · intro a ha
      have := hJ.s2 a
      simp only [Store.set_def, String.reduceEq, false_and, ite_false, true_and] at ha ⊢
      split at ha <;> simp_all
    · wwk hp      -- 105
  · wq hp      -- 106
  · wq hp      -- 107
  · wqb hp      -- 108
  · wpay hp      -- 109
  · wq hp      -- 110
  · wq hp      -- 111
  · wq hp      -- 112
  · wq hp      -- 113
  · wq hp      -- 114
  · wq hp      -- 115
  · wq hp      -- 116
  · wq hp      -- 117
  · wqb hp      -- 118
  · wqb hp      -- 119
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem J_step_w2 (s : Sys n) (k : Fin n) (v : Nat) (hI : Inv s) (hJ : J s)
    (hlo : 120 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 180) : J (step prog s k v) := by
  pc_cases (s.cpu k).pc : 120 .. 180 with hp
  · omega
  · wq hp      -- 120
  · wq hp      -- 121
  · wq hp      -- 122
  · wq hp      -- 123
  · wq hp      -- 124
  · wqb hp      -- 125
  · wq hp      -- 126
  · wq hp      -- 127
  · wq hp      -- 128
  · wq hp      -- 129
  · wq hp      -- 130
  · wqb hp      -- 131
  · wqa hp      -- 132
  · wqb hp      -- 133
  · wq hp      -- 134
  · wq hp      -- 135
  · wq hp      -- 136
  · wq hp      -- 137
  · wq hp      -- 138
  · wq hp      -- 139
  · wq hp      -- 140
  · wqb hp      -- 141
  · wq hp      -- 142
  · wqb hp      -- 143
  · wq hp      -- 144
  · wq hp      -- 145
  · wq hp      -- 146
  · wq hp      -- 147
  · wq hp      -- 148
  · wq hp      -- 149
  · wq hp      -- 150
  · wqb hp      -- 151
  · wqa hp      -- 152
  · wqb hp      -- 153
  · wq hp      -- 154
  · wq hp      -- 155
  · wq hp      -- 156
  · wq hp      -- 157
  · wq hp      -- 158
  · wq hp      -- 159
  · wq hp      -- 160
  · wqb hp      -- 161
  · wqb hp      -- 162
  · step_simp hp prog_eq
    have hjk : (s.cpu k).l "j" < 64 := (hI.cpu k).jb (by omega)
    refine J.gen hJ k _ _ (by simp [Store.set_def]) (by simp [Store.set_def])
      (fun h => Or.inl (OW_keep (by wow hp) h)) (fun _ _ h => Or.inl (Rep_used0 h))
      (fun c hck hc w hw => by
        have hne := frz_ne hI hck hc (by simp [heldP, hp]) hjk
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Store.set_def, sa, hne])
      (fun c _ hf hf' => Or.inr (Or.inr (FL_used0 hf hf')))
      (fun x h h' => absurd (by simpa [Store.set_def] using h) h')
      ?_ (by wsr) ?_ (fun _ _ h => by cut_simp [hp, Nat.reduceAdd] at h)
      (fun _ _ h => by cut_simp [hp, Nat.reduceAdd] at h) (by w6 hp) ?_ ?_ ?_ ?_
    · intro c _ hp32
      refine ⟨fun x => by simpa [Store.set_def] using (hJ.wk c).tff hp32 x, fun a ha => ?_⟩
      have := (hJ.wk c).tfs hp32 a
      simp only [Store.set_def, String.reduceEq, false_and, ite_false, true_and] at ha ⊢
      split at ha <;> simp_all
    · intro a ha
      have := hJ.s2 a
      simp only [Store.set_def, String.reduceEq, false_and, ite_false, true_and] at ha ⊢
      split at ha <;> simp_all
    · wwk hp
    · intro j hj
      cut_simp [Cov, hp, upd_apply, String.reduceEq, Nat.reduceAdd] at hj
      rcases hj with hj | hj
      · exact J.covk hJ k (by simp [Store.set_def]) (fun h => Or.inl (OW_keep (by wow hp) h))
          (fun _ _ h => Or.inl (Rep_used0 h)) (by simp [upd_apply]) (by simp [upd_apply])
          (by unfold Cov; cut_simp [hp]; first | exact hj | exact Or.inl hj)
      · right; right
        simp only [upd_apply, String.reduceEq, ite_false]
        rw [hj.1]; intro hr; unfold Rep at hr; simp [Store.set_def] at hr
    · wout hp
    · unfold MZ; intro hr hpd hm
      have hmo := hJ.mz k
      unfold MZ at hmo
      have hpd' : (s.cpu k).l "pid" ≠ 0 := by simpa [upd_apply] using hpd
      have hm' : (s.cpu k).l "m" = 0 := by simpa [upd_apply] using hm
      simp only [upd_apply, String.reduceEq, ite_false]
      rcases hmo (by omega) hpd' hm' with h | h
      · left; simpa [Store.set_def] using h
      · right
        exact Dw_step (by simp [Store.set_def]) (fun h => Or.inl (OW_keep (by wow hp) h))
          (fun h => Or.inl (Rep_used0 h)) (by simp [upd_apply]) (by simp [upd_apply])
          ((hJ.wk k).sqle (by omega)) h      -- 163
  · wq hp      -- 164
  · wqb hp      -- 165
  · wq hp      -- 166
  · wq hp      -- 167
  · wq hp      -- 168
  · wqb hp      -- 169
  · wqb hp      -- 170
  · step_simp hp prog_eq
    have hjk : (s.cpu k).l "j" < 64 := (hI.cpu k).jb (by omega)
    refine J.gen hJ k _ _ (by simp [Store.set_def]) (by simp [Store.set_def])
      (fun h => Or.inl (OW_keep (by wow hp) h)) (fun _ _ h => Or.inl (Rep_sarm0 h))
      (fun c hck hc w hw => by
        have hne := frz_ne hI hck hc (by simp [heldP, hp]) hjk
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Store.set_def, sa, hne])
      (fun c _ hf hf' => absurd (by unfold FL at *; simpa [Store.set_def] using hf) hf')
      (fun x h h' => absurd (by simpa [Store.set_def] using h) h')
      (by wsr) (by wsr) (by wsr) (fun _ _ h => by cut_simp [hp, Nat.reduceAdd] at h)
      (fun _ _ h => by cut_simp [hp, Nat.reduceAdd] at h)
      (fun _ _ _ h => by cut_simp [hp, Nat.reduceAdd] at h) ?_ ?_ ?_ ?_
    · wwk hp
    · intro j hj
      exact J.covk hJ k (by simp [Store.set_def]) (fun h => Or.inl (OW_keep (by wow hp) h))
        (fun _ _ h => Or.inl (Rep_sarm0 h)) (by simp [upd_apply]) (by simp [upd_apply])
        (by unfold Cov at hj ⊢; cut_simp [hp, Nat.reduceAdd, upd_apply, String.reduceEq] at hj ⊢
            first | exact hj | exact Or.inl hj)
    · wout hp
    · wout hp      -- 171
  · wq hp      -- 172
  · wq hp      -- 173
  · wq hp      -- 174
  · wq hp      -- 175
  · wq hp      -- 176
  · wq hp      -- 177
  · wq hp      -- 178
  · wq hp      -- 179
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem J_step_w3 (s : Sys n) (k : Fin n) (v : Nat) (hI : Inv s) (hJ : J s)
    (hlo : 180 ≤ (s.cpu k).pc) : J (step prog s k v) := by
  pc_cases (s.cpu k).pc : 180 .. 237 with hp
  · omega
  · wq hp      -- 180
  · wqb hp      -- 181
  · wqb hp      -- 182
  · wq hp      -- 183
  · wq hp      -- 184
  · wq hp      -- 185
  · wq hp      -- 186
  · wq hp      -- 187
  · wqb hp      -- 188
  · wq hp      -- 189
  · wq hp      -- 190
  · wq hp      -- 191
  · wq hp      -- 192
  · wqb hp      -- 193
  · wqa hp      -- 194
  · wqb hp      -- 195
  · wq hp      -- 196
  · wq hp      -- 197
  · wq hp      -- 198
  · wown hp      -- 199
  · wq hp      -- 200
  · wpay hp      -- 201
  · wq hp      -- 202
  · wq hp      -- 203
  · wq hp      -- 204
  · wq hp      -- 205
  · wq hp      -- 206
  · wq hp      -- 207
  · wqb hp      -- 208
  · wq hp      -- 209
  · wq hp      -- 210
  · wqb hp      -- 211
  · wq hp      -- 212
  · wq hp      -- 213
  · wq hp      -- 214
  · wq hp      -- 215
  · wqb hp      -- 216
  · wq hp      -- 217
  · wqb hp      -- 218
  · wq hp      -- 219
  · wq hp      -- 220
  · wqb hp      -- 221
  · wq hp      -- 222
  · wq hp      -- 223
  · wq hp      -- 224
  · wq hp      -- 225
  · wqb hp      -- 226
  · wq hp      -- 227
  · wq hp      -- 228
  · wq hp      -- 229
  · wqb hp      -- 230
  · wq hp      -- 231
  · wq hp      -- 232
  · wq hp      -- 233
  · wq hp      -- 234
  · wq hp      -- 235
  · wq hp      -- 236
  · step_halted prog prog_eq hJ (s.cpu k).pc

theorem J_step (s : Sys n) (k : Fin n) (v : Nat) (hI : Inv s) (hJ : J s) :
    J (step prog s k v) := by
  by_cases h0 : (s.cpu k).pc < 60
  · exact J_step_w0 s k v hI hJ (Nat.zero_le _) h0
  by_cases h1 : (s.cpu k).pc < 120
  · exact J_step_w1 s k v hI hJ (by omega) h1
  by_cases h2 : (s.cpu k).pc < 180
  · exact J_step_w2 s k v hI hJ (by omega) h2
  exact J_step_w3 s k v hI hJ (by omega)

theorem J_reach {s : Sys n} (hr : Reach prog (init n) s) : J s := by
  induction hr with
  | refl => exact J_init
  | next i v hr ih => exact J_step _ i v (Inv_reach hr) ih

/-- info: 'Files.Epoll.J_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms J_reach
end Files.Epoll
