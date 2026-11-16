-- Copyright 2026 Pebblebed Management Company, LLC.
import files.epoll_wake

/-!
# files/epoll_keep.lean

What removes a registration (PLAN.md, e3), of files/epoll.lean's
program: a registration an ADD made stays, its descriptor and its
file's serial as the ADD wrote them, until one of three steps clears
its slot, and no other step does (`reg_kept`, `clear_only`):

* a DEL of its descriptor on its epoll (pc 106);
* an epoll_ctl on its epoll and descriptor whose caller's serial (the
  file the caller's descriptor named when it was asked, before the
  lock) is not the registration's (pc 73: the caller's file and the
  registered one are two files the descriptor has named, and the
  registration is taken for the stale one);
* a scan's clear (pc 165), only when its descriptor names its file no
  more: closed, or closed and opened again on another file
  (`stale_clear`: the slot is the registration the scan's first look
  saw, and the descriptor no longer names its serial).

The registration is of a descriptor (files/INVARIANTS.md, epoll):
it leaves at the close of its descriptor whatever other descriptor
of the file is open, where Linux's leaves at the close of the file's
last one. The epoll's own end (its record freed with its open file,
files/epoll_alloc.c, trusted) is not in the model.

The second way is not always a stale registration's end: the
caller's serial may be the stale one. An epoll_ctl that asks for its
descriptor's file before a close, an open of the same number and an
ADD on another thread, and takes the lock after them, clears the new
registration though its descriptor names its file (files/epoll_sim.py,
`ctl_stale`; PLAN.md, e3's finding). The scan's own clear no longer
does that: before e3 a scan whose probe came before such a close,
open and ADD cleared the ADD's registration (e2's finding, the
simulator's `fresh_clear`); a scan now clears only the registration
its first look saw (its serial read at both looks).

The invariant `K`, beside files/epoll_inv.lean's `Inv` and
files/epoll_wake_step.lean's `J` (taken as hypotheses of the step):
a CPU's facts at its pc (`KC`): epoll_ctl's serial is not 0 (`idz`),
the serial its search read (`f72`, `f73`); a scan's first-look serial
is a serial handed out (`z0`) and, once its probe found the
descriptor naming another file or none, the descriptor names it no
more (`kz`); the slot at the scan's clear (`mt5`); a slot in use has a
serial (`sz`); and a scan's first-look serial is not one an open is
handing out (`x0`, J's `s6` for the scan), so an open never makes a
descriptor name it again.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Epoll
open Model

variable {n : Nat}

/-- A scan from its first look's decision that the slot is in use to
its clear. -/
abbrev scanR (c : Cpu) : Prop := (c.pc = 143 ∧ c.l "u" ≠ 0) ∨ (144 ≤ c.pc ∧ c.pc ≤ 165)

structure KC (g : Store) (c : Cpu) : Prop where
  idz : 39 ≤ c.pc ∧ c.pc ≤ 93 → c.l "id" ≠ 0
  f72 : 72 ≤ c.pc ∧ c.pc ≤ 73 → c.l "f" = g "sid" (sa c (c.l "j"))
  f73 : c.pc = 73 → c.l "f" ≠ c.l "id"
  z0  : scanR c → c.l "id0" ≠ 0 ∧ c.l "id0" ≤ g "nser" 0
  kz  : 145 ≤ c.pc ∧ c.pc ≤ 165 → c.l "id0" ≠ c.l "pid" → g "ftab" (c.l "fd") ≠ c.l "id0"
  mt5 : c.pc = 165 → g "used" (sa c (c.l "j")) ≠ 0 ∧ g "sfd" (sa c (c.l "j")) = c.l "fd" ∧
          g "sid" (sa c (c.l "j")) = c.l "id"

structure K (s : Sys n) : Prop where
  kc : ∀ c, KC s.g (s.cpu c)
  sz : ∀ a, s.g "used" a ≠ 0 → s.g "sid" a ≠ 0
  x0 : ∀ c c', (s.cpu c).pc = 32 → scanR (s.cpu c') →
         (s.cpu c').l "id0" ≠ (s.cpu c).l "tf" + 1

theorem K_init : K (init n) := by
  refine ⟨fun c => ?_, fun _ h => ?_, fun _ _ h => ?_⟩
  · constructor <;> simp [init, scanR]
  · simp [init] at h
  · simp [init] at h

/-- The pcs at which a clause reads a slot's words under its CPU's
lock. -/
abbrev frzK (p : Nat) : Prop := (72 ≤ p ∧ p ≤ 73) ∨ p = 165

theorem KC.frame {g g' : Store} {c : Cpu} (h : KC g c) (hns : g "nser" 0 ≤ g' "nser" 0)
    (hfz : frzK c.pc → ∀ w, (w = "used" ∨ w = "sfd" ∨ w = "sid") →
      g' w (sa c (c.l "j")) = g w (sa c (c.l "j")))
    (hft : 145 ≤ c.pc ∧ c.pc ≤ 165 → g "ftab" (c.l "fd") ≠ c.l "id0" →
      g' "ftab" (c.l "fd") ≠ c.l "id0") : KC g' c where
  idz := h.idz
  f72 := fun hp => by rw [hfz (Or.inl hp) "sid" (by simp)]; exact h.f72 hp
  f73 := h.f73
  z0 := fun hp => ⟨(h.z0 hp).1, Nat.le_trans (h.z0 hp).2 hns⟩
  kz := fun hp hne => hft hp (h.kz hp hne)
  mt5 := fun hp => by
    rw [hfz (Or.inr hp) "used" (by simp), hfz (Or.inr hp) "sfd" (by simp),
      hfz (Or.inr hp) "sid" (by simp)]
    exact h.mt5 hp

/-- The general step: what the stepping CPU `k` must show of its own
new state and of what it wrote; the other CPUs' clauses follow. -/
theorem K.gen {s : Sys n} (hK : K s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hns : s.g "nser" 0 ≤ g' "nser" 0)
    (hfz : ∀ c, c ≠ k → frzK (s.cpu c).pc → ∀ w, (w = "used" ∨ w = "sfd" ∨ w = "sid") →
      g' w (sa (s.cpu c) ((s.cpu c).l "j")) = s.g w (sa (s.cpu c) ((s.cpu c).l "j")))
    (hft : ∀ c, c ≠ k → 145 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 165 →
      s.g "ftab" ((s.cpu c).l "fd") ≠ (s.cpu c).l "id0" →
      g' "ftab" ((s.cpu c).l "fd") ≠ (s.cpu c).l "id0")
    (hsz : ∀ a, g' "used" a ≠ 0 → g' "sid" a ≠ 0)
    (hx1 : ∀ c, c ≠ k → c'.pc = 32 → scanR (s.cpu c) → (s.cpu c).l "id0" ≠ c'.l "tf" + 1)
    (hx2 : ∀ c, c ≠ k → (s.cpu c).pc = 32 → scanR c' → c'.l "id0" ≠ (s.cpu c).l "tf" + 1)
    (hk : KC g' c') :
    K { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine ⟨fun c => ?_, hsz, fun c c2 hp1 hp2 => ?_⟩
  · by_cases e : c = k
    · subst e; simpa using hk
    · simp only [upd_ne _ _ _ _ e]
      exact (hK.kc c).frame hns (hfz c e) (hft c e)
  · by_cases e1 : c = k
    · subst e1
      by_cases e2 : c2 = c
      · subst e2; simp only [upd_same, scanR] at hp1 hp2; omega
      · simp only [upd_same, upd_ne _ _ _ _ e2] at hp1 hp2 ⊢
        exact hx1 c2 e2 hp1 hp2
    · by_cases e2 : c2 = k
      · subst e2
        simp only [upd_same, upd_ne _ _ _ _ e1] at hp1 hp2 ⊢
        exact hx2 c e1 hp1 hp2
      · simp only [upd_ne _ _ _ _ e1, upd_ne _ _ _ _ e2] at hp1 hp2 ⊢
        exact hK.x0 c c2 hp1 hp2

/-- A step that writes none of the words `K` reads, and makes its CPU
neither an opener handing out a serial nor a scan past its first
look. -/
theorem K.quiet {s : Sys n} (hK : K s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hwu : ∀ x, g' "used" x = s.g "used" x) (hwf : ∀ x, g' "sfd" x = s.g "sfd" x)
    (hwi : ∀ x, g' "sid" x = s.g "sid" x) (hwb : ∀ x, g' "ftab" x = s.g "ftab" x)
    (hwn : ∀ x, g' "nser" x = s.g "nser" x)
    (h32 : c'.pc = 32 → (s.cpu k).pc = 32 ∧ c'.l "tf" = (s.cpu k).l "tf")
    (hsc : scanR c' → scanR (s.cpu k) ∧ c'.l "id0" = (s.cpu k).l "id0")
    (hk : KC g' c') : K { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine K.gen hK k c' g' (Nat.le_of_eq (hwn 0).symm) (fun _ _ _ w hw => ?_)
    (fun _ _ _ h => by rw [hwb]; exact h)
    (fun a ha => by rw [hwu] at ha; rw [hwi]; exact hK.sz a ha)
    (fun c _ hp hc => by obtain ⟨h1, h2⟩ := h32 hp; rw [h2]; exact hK.x0 k c h1 hc)
    (fun c _ hp hc => by obtain ⟨h1, h2⟩ := hsc hc; rw [h2]; exact hK.x0 c k hp h1) hk
  rcases hw with rfl | rfl | rfl
  · exact hwu _
  · exact hwf _
  · exact hwi _

/-- A slot a clause reads under its CPU's lock is not the one another
holder writes. -/
theorem frzK_ne {s : Sys n} (hI : Inv s) {c k : Fin n} (hck : c ≠ k) (hc : frzK (s.cpu c).pc)
    (hk : heldP (s.cpu k).pc) (hj : (s.cpu k).l "j" < 64) :
    (s.cpu c).l "ep" * 64 + (s.cpu c).l "j" ≠ (s.cpu k).l "ep" * 64 + (s.cpu k).l "j" := by
  intro e
  have hjc : (s.cpu c).l "j" < 64 := by
    rcases hc with hc | hc
    · exact ((hI.cpu c).jh (Or.inl (by omega))).2
    · exact (hI.cpu c).jb (Or.inr (by omega))
  have hep : (s.cpu c).l "ep" = (s.cpu k).l "ep" := by omega
  have hhc : heldP (s.cpu c).pc := by unfold heldP; omega
  have hlc := (hI.cpu c).lp (Or.inr hhc)
  have hlk := (hI.cpu k).lp (Or.inr hk)
  exact hck (mutex_l hI c k (Or.inl hhc) (Or.inl hk) (by rw [hlc, hlk, hep]))

/-! ## The step theorem -/

set_option hygiene false in
/-- The stepping CPU's facts at its new pc. -/
macro "kcl " hp:ident : tactic =>
  `(tactic| (have hk := hK.kc k
             have j_mt := (hJ.wk k).mt
             obtain ⟨k_idz, k_f72, k_f73, k_z0, k_kz, k_mt5⟩ := hk
             cut_clauses2 [$hp:ident, upd_apply, Store.set_def, sa, scanR, Nat.reduceAdd,
               Nat.reduceMul, String.reduceEq] <;>
               (first | assumption | omega | (simp_all; done) | (simp_all <;> omega))))

set_option hygiene false in
macro "kfr" : tactic =>
  `(tactic| first | (intro i; rfl) | (intro i; simp [Store.set_def]; done))

set_option hygiene false in
/-- The opener's and the scan's roles, a step that enters neither. -/
macro "kro " hp:ident : tactic =>
  `(tactic| first
    | (intro h; cut_simp [$hp:ident, upd_apply, String.reduceEq, Nat.reduceAdd] at h; done)
    | (intro h; cut_simp [$hp:ident, upd_apply, String.reduceEq, Nat.reduceAdd, scanR] at h ⊢ <;>
         first | omega | simp_all))

set_option hygiene false in
macro "kqr " hp:ident : tactic =>
  `(tactic| (refine K.quiet hK k _ _ (by kfr) (by kfr) (by kfr) (by kfr) (by kfr) ?_ ?_ ?_
             · kro $hp
             · kro $hp
             · kcl $hp))

set_option hygiene false in
macro "kq " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             kqr $hp))

set_option hygiene false in
macro "kqb " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             (try split) <;>
             (try (rename_i hc
                   first | (replace hc := of_decide_eq_true hc)
                         | (replace hc := fun hx => hc (decide_eq_true hx))
                         | (simp at hc) | skip)) <;>
             kqr $hp))

set_option hygiene false in
macro "kqa " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             by_cases hc : s.g "owner" ((s.cpu k).l "l") = 0
             · simp only [hc, ite_true]
               kqr $hp
             · simp only [hc, ite_false]
               kqr $hp))

set_option hygiene false in
/-- A holder's store of 0 to its slot's `used`. -/
macro "kclr " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             have hjk : (s.cpu k).l "j" < 64 := by
               first | (exact ((hI.cpu k).jh (by omega)).2) | (exact (hI.cpu k).jb (by omega))
             refine K.gen hK k _ _ (by simp [Store.set_def])
               (fun c hck hc w hw => by
                 have hne := frzK_ne hI hck hc (by simp [heldP, $hp:ident]) hjk
                 rcases hw with rfl | rfl | rfl <;> simp [Store.set_def, sa, hne])
               (fun _ _ _ h => by simpa [Store.set_def] using h)
               (fun a ha => by
                 have := hK.sz a
                 simp only [Store.set_def, String.reduceEq, false_and, ite_false, true_and] at ha ⊢
                 split at ha <;> simp_all)
               (fun _ _ h => by cut_simp [$hp:ident, upd_apply, String.reduceEq, Nat.reduceAdd] at h)
               (fun _ _ _ h => by cut_simp [$hp:ident, upd_apply, String.reduceEq, Nat.reduceAdd,
                 scanR] at h) ?_
             kcl $hp))

set_option hygiene false in
/-- A holder's store to its slot's `sfd` or `sid`, the slot not in
use, or of 1 to its `used`, the serial written not 0. -/
macro "kadd " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             have hjf := (hI.cpu k).jf (by omega)
             refine K.gen hK k _ _ (by simp [Store.set_def])
               (fun c hck hc w hw => by
                 have hne := frzK_ne hI hck hc (by simp [heldP, $hp:ident]) hjf.2
                 rcases hw with rfl | rfl | rfl <;> simp [Store.set_def, sa, hne])
               (fun _ _ _ h => by simpa [Store.set_def] using h) ?_
               (fun _ _ h => by cut_simp [$hp:ident, upd_apply, String.reduceEq, Nat.reduceAdd] at h)
               (fun _ _ _ h => by cut_simp [$hp:ident, upd_apply, String.reduceEq, Nat.reduceAdd,
                 scanR] at h) ?_
             · intro a ha
               have := hK.sz a
               simp only [Store.set_def, String.reduceEq, false_and, ite_false, true_and] at ha ⊢
               first
               | (exact this ha)
               | (split at ha
                  · rename_i e; subst e
                    have hs := (hJ.wk k).sidv (by omega)
                    simp only [sa] at hs
                    rw [hs]; exact (hK.kc k).idz (by omega)
                  · exact this ha)
               | (split
                  · rename_i e; subst e; exfalso; apply ha; rw [hjf.1]
                    exact ((hI.cpu k).frv (by omega) (by omega)).2
                  · exact this ha)
             · kcl $hp))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem K_step_w0 (s : Sys n) (k : Fin n) (v : Nat) (_hI : Inv s) (hJ : J s) (hK : K s)
    (hlo : 0 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 60) : K (step prog s k v) := by
  pc_cases (s.cpu k).pc : 0 .. 60 with hp
  · omega
  · kq hp      -- 0
  · kq hp      -- 1
  · kqb hp      -- 2
  · kq hp      -- 3
  · kq hp      -- 4
  · kq hp      -- 5
  · kqb hp      -- 6
  · kqb hp      -- 7
  · kq hp      -- 8
  · kqb hp      -- 9
  · kq hp      -- 10
  · kqb hp      -- 11
  · kq hp      -- 12
  · kq hp      -- 13
  · kq hp      -- 14
  · kq hp      -- 15
  · kq hp      -- 16
  · kq hp      -- 17
  · kq hp      -- 18
  · kqb hp      -- 19
  · kq hp      -- 20
  · kqb hp      -- 21
  · kq hp      -- 22
  · kq hp      -- 23
  · kq hp      -- 24
  · kqb hp      -- 25
  · step_simp hp prog_eq
    refine K.gen hK k _ _ (by simp [Store.set_def]) (fun c _ _ w hw => by
        rcases hw with rfl | rfl | rfl <;> simp [Store.set_def])
      (fun c _ hr h => by
        have hz := ((hK.kc c).z0 (Or.inr (by omega))).1
        simp only [Store.set_def, true_and]; split <;> simp_all <;> omega)
      (fun a ha => by
        simp only [Store.set_def, String.reduceEq, false_and, ite_false] at ha ⊢
        exact hK.sz a ha)
      (fun _ _ h => by cut_simp [hp, upd_apply, String.reduceEq, Nat.reduceAdd] at h)
      (fun _ _ _ h => by cut_simp [hp, upd_apply, String.reduceEq, Nat.reduceAdd, scanR] at h) ?_
    kcl hp      -- 26
  · kq hp      -- 27
  · kqb hp      -- 28
  · kq hp      -- 29
  · kqb hp      -- 30
  · step_simp hp prog_eq
    refine K.gen hK k _ _ (by simp [Store.set_def]) (fun c _ _ w hw => by
        rcases hw with rfl | rfl | rfl <;> simp [Store.set_def])
      (fun _ _ _ h => by simpa [Store.set_def] using h)
      (fun a ha => by
        simp only [Store.set_def, String.reduceEq, false_and, ite_false] at ha ⊢
        exact hK.sz a ha)
      (fun c _ _ hr => by have := ((hK.kc c).z0 hr).2; simp [upd_apply] <;> omega)
      (fun _ _ _ h => by cut_simp [hp, upd_apply, String.reduceEq, Nat.reduceAdd, scanR] at h) ?_
    kcl hp      -- 31
  · step_simp hp prog_eq
    by_cases hc : s.g "ftab" ((s.cpu k).l "tfd") = 0
    · simp only [hc, ite_true]
      refine K.gen hK k _ _ (by simp [Store.set_def]) (fun c _ _ w hw => by
          rcases hw with rfl | rfl | rfl <;> simp [Store.set_def])
        (fun c hck hr h => by
          have hx := hK.x0 k c hp (Or.inr (by omega))
          simp only [Store.set_def, true_and]; split <;> simp_all <;> omega)
        (fun a ha => by
          simp only [Store.set_def, String.reduceEq, false_and, ite_false] at ha ⊢
          exact hK.sz a ha)
        (fun _ _ h => by cut_simp [hp, upd_apply, String.reduceEq, Nat.reduceAdd] at h)
        (fun _ _ _ h => by cut_simp [hp, upd_apply, String.reduceEq, Nat.reduceAdd, scanR] at h) ?_
      kcl hp
    · simp only [hc, ite_false]
      kqr hp      -- 32
  · kq hp      -- 33
  · kq hp      -- 34
  · kqb hp      -- 35
  · kq hp      -- 36
  · kq hp      -- 37
  · kqb hp      -- 38
  · kq hp      -- 39
  · kq hp      -- 40
  · kq hp      -- 41
  · kq hp      -- 42
  · kqb hp      -- 43
  · kq hp      -- 44
  · kq hp      -- 45
  · kq hp      -- 46
  · kqb hp      -- 47
  · kqa hp      -- 48
  · kqb hp      -- 49
  · kq hp      -- 50
  · kq hp      -- 51
  · kq hp      -- 52
  · kq hp      -- 53
  · kq hp      -- 54
  · kq hp      -- 55
  · kqb hp      -- 56
  · kq hp      -- 57
  · kqb hp      -- 58
  · kq hp      -- 59
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem K_step_w1 (s : Sys n) (k : Fin n) (v : Nat) (hI : Inv s) (hJ : J s) (hK : K s)
    (hlo : 60 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 121) : K (step prog s k v) := by
  pc_cases (s.cpu k).pc : 60 .. 121 with hp
  · omega
  · kqb hp      -- 60
  · kq hp      -- 61
  · kq hp      -- 62
  · kq hp      -- 63
  · kqb hp      -- 64
  · kq hp      -- 65
  · kq hp      -- 66
  · kq hp      -- 67
  · kq hp      -- 68
  · kqb hp      -- 69
  · kq hp      -- 70
  · kq hp      -- 71
  · kqb hp      -- 72
  · kclr hp      -- 73
  · kq hp      -- 74
  · kq hp      -- 75
  · kq hp      -- 76
  · kq hp      -- 77
  · kqb hp      -- 78
  · kqb hp      -- 79
  · kq hp      -- 80
  · kq hp      -- 81
  · kqb hp      -- 82
  · kq hp      -- 83
  · kq hp      -- 84
  · kq hp      -- 85
  · kadd hp      -- 86
  · kadd hp      -- 87
  · kq hp      -- 88
  · kq hp      -- 89
  · kq hp      -- 90
  · kq hp      -- 91
  · kq hp      -- 92
  · kadd hp      -- 93
  · kq hp      -- 94
  · kq hp      -- 95
  · kqb hp      -- 96
  · kq hp      -- 97
  · kq hp      -- 98
  · kq hp      -- 99
  · kqb hp      -- 100
  · kq hp      -- 101
  · kq hp      -- 102
  · kq hp      -- 103
  · kq hp      -- 104
  · kq hp      -- 105
  · kclr hp      -- 106
  · kq hp      -- 107
  · kq hp      -- 108
  · kqb hp      -- 109
  · kq hp      -- 110
  · kq hp      -- 111
  · kq hp      -- 112
  · kq hp      -- 113
  · kq hp      -- 114
  · kq hp      -- 115
  · kq hp      -- 116
  · kq hp      -- 117
  · kq hp      -- 118
  · kqb hp      -- 119
  · kqb hp      -- 120
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem K_step_w2 (s : Sys n) (k : Fin n) (v : Nat) (hI : Inv s) (hJ : J s) (hK : K s)
    (hlo : 121 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 184) : K (step prog s k v) := by
  pc_cases (s.cpu k).pc : 121 .. 184 with hp
  · omega
  · kq hp      -- 121
  · kq hp      -- 122
  · kq hp      -- 123
  · kq hp      -- 124
  · kq hp      -- 125
  · kqb hp      -- 126
  · kq hp      -- 127
  · kq hp      -- 128
  · kq hp      -- 129
  · kq hp      -- 130
  · kq hp      -- 131
  · kqb hp      -- 132
  · kqa hp      -- 133
  · kqb hp      -- 134
  · kq hp      -- 135
  · kq hp      -- 136
  · kq hp      -- 137
  · kq hp      -- 138
  · kq hp      -- 139
  · kq hp      -- 140
  · kq hp      -- 141
  · step_simp hp prog_eq
    have hi := (hJ.wk k).i142 hp
    have hu := (hJ.wk k).u139 (by omega)
    have hz : (s.cpu k).l "u" ≠ 0 → (s.cpu k).l "id0" ≠ 0 ∧ (s.cpu k).l "id0" ≤ s.g "nser" 0 :=
      fun h => by
        rw [hu] at h
        rw [hi]; exact ⟨hK.sz _ h, hJ.s2 _ h⟩
    refine K.gen hK k _ _ (by simp [Store.set_def]) (fun c _ _ w hw => by
        rcases hw with rfl | rfl | rfl <;> simp [Store.set_def])
      (fun _ _ _ h => by simpa [Store.set_def] using h)
      (fun a ha => by
        simp only [Store.set_def, String.reduceEq, false_and, ite_false] at ha ⊢
        exact hK.sz a ha)
      (fun _ _ h => by cut_simp [hp, upd_apply, String.reduceEq, Nat.reduceAdd] at h)
      (fun c _ hp32 h => by
        cut_simp [hp, upd_apply, String.reduceEq, Nat.reduceAdd, scanR] at h ⊢
        rw [hu] at h
        rw [hi]; exact (hJ.wk c).tfs hp32 _ h) ?_
    kcl hp      -- 142
  · kqb hp      -- 143
  · kq hp      -- 144
  · kqb hp      -- 145
  · kq hp      -- 146
  · kq hp      -- 147
  · kq hp      -- 148
  · kq hp      -- 149
  · kq hp      -- 150
  · kq hp      -- 151
  · kq hp      -- 152
  · kqb hp      -- 153
  · kqa hp      -- 154
  · kqb hp      -- 155
  · kq hp      -- 156
  · kq hp      -- 157
  · kq hp      -- 158
  · kq hp      -- 159
  · kq hp      -- 160
  · kq hp      -- 161
  · kq hp      -- 162
  · kqb hp      -- 163
  · kqb hp      -- 164
  · kclr hp      -- 165
  · kq hp      -- 166
  · kqb hp      -- 167
  · kq hp      -- 168
  · kq hp      -- 169
  · kq hp      -- 170
  · kqb hp      -- 171
  · kqb hp      -- 172
  · kq hp      -- 173
  · kqb hp      -- 174
  · kq hp      -- 175
  · kq hp      -- 176
  · kq hp      -- 177
  · kq hp      -- 178
  · kq hp      -- 179
  · kq hp      -- 180
  · kq hp      -- 181
  · kq hp      -- 182
  · kq hp      -- 183
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem K_step_w3 (s : Sys n) (k : Fin n) (v : Nat) (_hI : Inv s) (hJ : J s) (hK : K s)
    (hlo : 184 ≤ (s.cpu k).pc) : K (step prog s k v) := by
  pc_cases (s.cpu k).pc : 184 .. 241 with hp
  · omega
  · kq hp      -- 184
  · kqb hp      -- 185
  · kqb hp      -- 186
  · kq hp      -- 187
  · kq hp      -- 188
  · kq hp      -- 189
  · kq hp      -- 190
  · kq hp      -- 191
  · kqb hp      -- 192
  · kq hp      -- 193
  · kq hp      -- 194
  · kq hp      -- 195
  · kq hp      -- 196
  · kqb hp      -- 197
  · kqa hp      -- 198
  · kqb hp      -- 199
  · kq hp      -- 200
  · kq hp      -- 201
  · kq hp      -- 202
  · kq hp      -- 203
  · kq hp      -- 204
  · kq hp      -- 205
  · kq hp      -- 206
  · kq hp      -- 207
  · kq hp      -- 208
  · kq hp      -- 209
  · kq hp      -- 210
  · kq hp      -- 211
  · kqb hp      -- 212
  · kq hp      -- 213
  · kq hp      -- 214
  · kqb hp      -- 215
  · kq hp      -- 216
  · kq hp      -- 217
  · kq hp      -- 218
  · kq hp      -- 219
  · kqb hp      -- 220
  · kq hp      -- 221
  · kqb hp      -- 222
  · kq hp      -- 223
  · kq hp      -- 224
  · kqb hp      -- 225
  · kq hp      -- 226
  · kq hp      -- 227
  · kq hp      -- 228
  · kq hp      -- 229
  · kqb hp      -- 230
  · kq hp      -- 231
  · kq hp      -- 232
  · kq hp      -- 233
  · kqb hp      -- 234
  · kq hp      -- 235
  · kq hp      -- 236
  · kq hp      -- 237
  · kq hp      -- 238
  · kq hp      -- 239
  · kq hp      -- 240
  · step_halted prog prog_eq hK (s.cpu k).pc
theorem K_step (s : Sys n) (k : Fin n) (v : Nat) (hI : Inv s) (hJ : J s) (hK : K s) :
    K (step prog s k v) := by
  by_cases h0 : (s.cpu k).pc < 60
  · exact K_step_w0 s k v hI hJ hK (Nat.zero_le _) h0
  by_cases h1 : (s.cpu k).pc < 121
  · exact K_step_w1 s k v hI hJ hK (by omega) h1
  by_cases h2 : (s.cpu k).pc < 184
  · exact K_step_w2 s k v hI hJ hK (by omega) h2
  exact K_step_w3 s k v hI hJ hK (by omega)

theorem K_reach {s : Sys n} (hr : Reach prog (init n) s) : K s := by
  induction hr with
  | refl => exact K_init
  | next i v hr ih => exact K_step _ i v (Inv_reach hr) (J_reach hr) ih

/-! ## What removes a registration -/

/-- A scan's clear takes the registration its first look saw (in use,
for the scan's descriptor, with the serial the first look read), and
only once that descriptor names its file no more. -/
theorem stale_clear {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 165) :
    s.g "used" (sa (s.cpu k) ((s.cpu k).l "j")) ≠ 0 ∧
      s.g "sfd" (sa (s.cpu k) ((s.cpu k).l "j")) = (s.cpu k).l "fd" ∧
      s.g "sid" (sa (s.cpu k) ((s.cpu k).l "j")) = (s.cpu k).l "id0" ∧
      s.g "ftab" (s.g "sfd" (sa (s.cpu k) ((s.cpu k).l "j"))) ≠
        s.g "sid" (sa (s.cpu k) ((s.cpu k).l "j")) := by
  have hI := Inv_reach hr
  have hK := K_reach hr
  obtain ⟨h1, h2, h3⟩ := (hK.kc k).mt5 hp
  have hii := (hI.cpu k).ii0 (by omega)
  have hst := (hI.cpu k).stl hp
  have hkz := (hK.kc k).kz (by omega) (by rw [← hii]; exact hst)
  refine ⟨h1, h2, by rw [h3, hii], ?_⟩
  rw [h2, h3, hii]; exact hkz

theorem prog_length' : prog.length = 241 := by rw [prog_eq]; rfl

set_option maxRecDepth 100000 in
/-- The instructions that write a slot's `used`: epoll_ctl's clear of
a stale slot (73), ADD's store of 1 (93), DEL's (106), the scan's
clear (165). -/
theorem used_writers' : ∀ pc, pc < 241 → (pc = 73 ∨ pc = 93 ∨ pc = 106 ∨ pc = 165) ∨
    ((prog[pc]?).bind Instr.wref?).map Ref.name ≠ some "used" := by
  rw [prog_eq]; decide

theorem used_writers (pc : Nat) (h : pc < 241) (h1 : pc ≠ 73) (h2 : pc ≠ 93) (h3 : pc ≠ 106)
    (h4 : pc ≠ 165) : ((prog[pc]?).bind Instr.wref?).map Ref.name ≠ some "used" := by
  rcases used_writers' pc h with h' | h'
  · omega
  · exact h'

set_option maxRecDepth 100000 in
/-- The instructions that write a slot's descriptor or serial: ADD's
(86, 87), to a slot not in use. -/
theorem ident_writers' : ∀ pc, pc < 241 → (pc = 86 ∨ pc = 87) ∨
    (((prog[pc]?).bind Instr.wref?).map Ref.name ≠ some "sfd" ∧
      ((prog[pc]?).bind Instr.wref?).map Ref.name ≠ some "sid") := by
  rw [prog_eq]; decide

theorem ident_writers (pc : Nat) (h : pc < 241) (h1 : pc ≠ 86) (h2 : pc ≠ 87) :
    ((prog[pc]?).bind Instr.wref?).map Ref.name ≠ some "sfd" ∧
      ((prog[pc]?).bind Instr.wref?).map Ref.name ≠ some "sid" := by
  rcases ident_writers' pc h with h' | h'
  · omega
  · exact h'

theorem step_keep_off (s : Sys n) (k : Fin n) (v : Nat) (w : String) (x : Nat)
    (h : 241 ≤ (s.cpu k).pc) : (step prog s k v).g w x = s.g w x :=
  step_g_keep s k v w x (by rw [List.getElem?_eq_none (by rw [prog_length']; omega)]; simp)

set_option maxRecDepth 100000 in
/-- What removes a registration: a step that takes a slot in use out
of use is one of three, at the stepping CPU's own slot. A DEL (pc
106) of the slot's descriptor; an epoll_ctl (pc 73) on the slot's
descriptor whose caller's serial is not the slot's; a scan's clear
(pc 165), the descriptor naming the slot's file no more. -/
theorem clear_only {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n) (v a : Nat)
    (hu : s.g "used" a ≠ 0) (hu' : (step prog s k v).g "used" a = 0) :
    a = sa (s.cpu k) ((s.cpu k).l "j") ∧
      (((s.cpu k).pc = 106 ∧ (s.cpu k).l "fd" = s.g "sfd" a) ∨
       ((s.cpu k).pc = 73 ∧ (s.cpu k).l "fd" = s.g "sfd" a ∧ (s.cpu k).l "id" ≠ s.g "sid" a) ∨
       ((s.cpu k).pc = 165 ∧ s.g "ftab" (s.g "sfd" a) ≠ s.g "sid" a)) := by
  have hI := Inv_reach hr
  have hK := K_reach hr
  have hat : ∀ (pc : Nat), (s.cpu k).pc = pc →
      (∀ x, (step prog s k v).g "used" x =
        if x = sa (s.cpu k) ((s.cpu k).l "j") then 0 else s.g "used" x) →
      a = sa (s.cpu k) ((s.cpu k).l "j") := by
    intro _ _ he
    rw [he] at hu'
    split at hu'
    · assumption
    · exact absurd hu' hu
  by_cases h73 : (s.cpu k).pc = 73
  · have ha := hat 73 h73 (fun x => by step_simp h73 prog_eq; simp [Store.set_def, sa])
    have hh := (hI.cpu k).jh (by omega)
    have hv := (hI.cpu k).hitv (by omega) (by omega)
    have hf := (hK.kc k).f72 (by omega)
    have hn := (hK.kc k).f73 h73
    rw [← hh.1] at hv
    subst ha
    exact ⟨rfl, Or.inr (Or.inl ⟨h73, hv.2.2.symm, by rw [← hf]; exact Ne.symm hn⟩)⟩
  by_cases h106 : (s.cpu k).pc = 106
  · have ha := hat 106 h106 (fun x => by step_simp h106 prog_eq; simp [Store.set_def, sa])
    have hh := (hI.cpu k).jh (by omega)
    have hv := (hI.cpu k).hitv (by omega) (by omega)
    rw [← hh.1] at hv
    subst ha
    exact ⟨rfl, Or.inl ⟨h106, hv.2.2.symm⟩⟩
  by_cases h165 : (s.cpu k).pc = 165
  · have ha := hat 165 h165 (fun x => by step_simp h165 prog_eq; simp [Store.set_def, sa])
    subst ha
    exact ⟨rfl, Or.inr (Or.inr ⟨h165, (stale_clear hr k h165).2.2.2⟩)⟩
  exfalso
  by_cases h93 : (s.cpu k).pc = 93
  · revert hu'
    step_simp h93 prog_eq
    simp only [Store.set_def, true_and]
    split
    · simp
    · exact hu
  by_cases hlt : (s.cpu k).pc < 241
  · rw [step_g_keep s k v "used" a (used_writers _ hlt h73 h93 h106 h165)] at hu'
    exact hu hu'
  · rw [step_keep_off s k v "used" a (by omega)] at hu'
    exact hu hu'

set_option maxRecDepth 100000 in
/-- A registration's descriptor and serial are the ADD's while it is
in use: no step changes them of a slot in use. -/
theorem ident_kept {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n) (v a : Nat)
    (hu : s.g "used" a ≠ 0) :
    (step prog s k v).g "sfd" a = s.g "sfd" a ∧ (step prog s k v).g "sid" a = s.g "sid" a := by
  have hI := Inv_reach hr
  have hfree : ((s.cpu k).pc = 86 ∨ (s.cpu k).pc = 87) → a ≠ sa (s.cpu k) ((s.cpu k).l "j") := by
    intro hp e
    have hjf := (hI.cpu k).jf (by omega)
    have hfr := (hI.cpu k).frv (by omega) (by omega)
    rw [e, hjf.1] at hu; exact hu hfr.2
  by_cases h86 : (s.cpu k).pc = 86
  · have hne := hfree (Or.inl h86)
    step_simp h86 prog_eq
    simp only [sa] at hne
    simp [Store.set_def, hne]
  by_cases h87 : (s.cpu k).pc = 87
  · have hne := hfree (Or.inr h87)
    step_simp h87 prog_eq
    simp only [sa] at hne
    simp [Store.set_def, hne]
  by_cases hlt : (s.cpu k).pc < 241
  · have hw := ident_writers _ hlt h86 h87
    exact ⟨step_g_keep s k v "sfd" a hw.1, step_g_keep s k v "sid" a hw.2⟩
  · exact ⟨step_keep_off s k v "sfd" a (by omega), step_keep_off s k v "sid" a (by omega)⟩

/-- A registration stays, with the descriptor and the serial its ADD
wrote, until a step that removes it (`clear_only`'s three). -/
theorem reg_kept {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n) (v a : Nat)
    (hu : s.g "used" a ≠ 0) :
    ((step prog s k v).g "used" a ≠ 0 ∧ (step prog s k v).g "sfd" a = s.g "sfd" a ∧
        (step prog s k v).g "sid" a = s.g "sid" a) ∨
      (a = sa (s.cpu k) ((s.cpu k).l "j") ∧
        (((s.cpu k).pc = 106 ∧ (s.cpu k).l "fd" = s.g "sfd" a) ∨
         ((s.cpu k).pc = 73 ∧ (s.cpu k).l "fd" = s.g "sfd" a ∧ (s.cpu k).l "id" ≠ s.g "sid" a) ∨
         ((s.cpu k).pc = 165 ∧ s.g "ftab" (s.g "sfd" a) ≠ s.g "sid" a))) := by
  by_cases h : (step prog s k v).g "used" a = 0
  · exact Or.inr (clear_only hr k v a hu h)
  · exact Or.inl ⟨h, ident_kept hr k v a hu⟩

/-! ## x86-TSO -/

/-- `stale_clear` of x86-TSO runs. -/
theorem stale_clear_tso {T : SysT n} (h : ReachT prog (initT n) T) (k : Fin n)
    (hp : (T.cpu k).pc = 165) :
    T.g "used" (sa (T.cpu k) ((T.cpu k).l "j")) ≠ 0 ∧
      T.g "sfd" (sa (T.cpu k) ((T.cpu k).l "j")) = (T.cpu k).l "fd" ∧
      T.g "sid" (sa (T.cpu k) ((T.cpu k).l "j")) = (T.cpu k).l "id0" ∧
      T.g "ftab" (T.g "sfd" (sa (T.cpu k) ((T.cpu k).l "j"))) ≠
        T.g "sid" (sa (T.cpu k) ((T.cpu k).l "j")) :=
  stale_clear (epoll_tso h).1 k hp

/-- `reg_kept` of x86-TSO runs: a step of the TSO machine from a state
it reaches is the sequentially consistent step (the program has no
plain store, so every buffer is empty and every instruction's effect
is at once in memory). -/
theorem reg_kept_tso {T : SysT n} (h : ReachT prog (initT n) T) (k : Fin n) (v a : Nat)
    (hu : T.g "used" a ≠ 0) :
    ((stepT prog T k v).g "used" a ≠ 0 ∧ (stepT prog T k v).g "sfd" a = T.g "sfd" a ∧
        (stepT prog T k v).g "sid" a = T.g "sid" a) ∨
      (a = sa (T.cpu k) ((T.cpu k).l "j") ∧
        (((T.cpu k).pc = 106 ∧ (T.cpu k).l "fd" = T.g "sfd" a) ∨
         ((T.cpu k).pc = 73 ∧ (T.cpu k).l "fd" = T.g "sfd" a ∧ (T.cpu k).l "id" ≠ T.g "sid" a) ∨
         ((T.cpu k).pc = 165 ∧ T.g "ftab" (T.g "sfd" a) ≠ T.g "sid" a))) := by
  obtain ⟨hr, hb⟩ := epoll_tso h
  have e := (stepT_nil prog_storeFree T k v hb).1
  have eg : (stepT prog T k v).g = (step prog T.toSC k v).g := by
    rw [← e]; rfl
  rw [eg]
  exact reg_kept hr k v a hu

/-- info: 'Files.Epoll.K_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms K_reach
/-- info: 'Files.Epoll.reg_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reg_kept
/-- info: 'Files.Epoll.reg_kept_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reg_kept_tso
/-- info: 'Files.Epoll.stale_clear_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stale_clear_tso

end Files.Epoll
