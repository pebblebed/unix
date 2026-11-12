-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Tactics
import model.Sim
import arch.x86_64.hal.fpu_defer_inv

/-!
# arch/x86_64/hal/fpu_defer_step.lean

The FPU save deferred to the switch: hal/fpu_defer_inv.lean's `FInv`
is kept by every step of hal/fpu_defer.lean's program (`FInv_step`),
so holds of every state it reaches (`finv`). The loop's instructions
are hal/fpu_defer_inv.lean's `step_gen`; here are the work's and the
hook's, one case each: the four `sync`s by one macro per instruction
of `sync` (the hook's with `cur` read as `self`, which the loop's
invariant says it is), the stores each through `FInv.store`. PLAN.md,
item 12 and row S4, grain (8).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 2000

namespace Arch.FpuDefer
open Model

variable {n : Nat}

/-- After `constructor` on `CpuF`: the clauses whose pcs exclude the
new pc. -/
macro "cf_vac" : tactic => `(tactic| all_goals try (intro hh; dsimp only at hh; omega))

/-! The macros name the theorems' variables, hence `hygiene false`.
`f_loc` is a step that writes nothing, `f_sto w` one store. -/

set_option hygiene false in
macro "f_loc" : tactic =>
  `(tactic| refine hF.local k _ _ (fun _ _ _ => rfl) ?_
      (fun _ => ⟨by simp, by rw [hrc]; simp [runC, upd_apply]⟩)
      (fun h => absurd h (by unfold bdirty; omega)) (fun h => absurd h (by unfold vdirty; omega)))

set_option hygiene false in
macro "f_sto_self " w:str : tactic =>
  `(tactic| refine FInv.store hS hF k _ $w _ _ h4 (Or.inr ⟨by simp, hrc.symm⟩)
      ⟨by simp, by rw [hrc]; simp [runC]⟩ ?_ ?_ ?_)

set_option hygiene false in
macro "f_sto_cpu " w:str : tactic =>
  `(tactic| refine FInv.store hS hF k _ $w _ _ h4 (Or.inl ⟨by simp, rfl⟩)
      ⟨by simp, by rw [hrc]; simp [runC]⟩ ?_ ?_ ?_)

set_option hygiene false in
/-- `sync`'s first instruction: the owner word is read. -/
macro "sync_so " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [progL]
             f_loc
             constructor
             cf_vac
             · intro _; simp [upd_apply]))

set_option hygiene false in
/-- Its second: the mark is read. -/
macro "sync_sf " hp:ident : tactic =>
  `(tactic| (have hso := hc.soLoc (by omega)
             step_simp $hp prog_eq with [progL]
             f_loc
             constructor
             cf_vac
             · intro _; simpa [upd_apply] using hso
             · intro _; simp [upd_apply]))

set_option hygiene false in
/-- The test: if it passes this CPU holds the thread; if it fails the
area is the state already. -/
macro "sync_br " hp:ident : tactic =>
  `(tactic| (have hso := hc.soLoc (by omega)
             have hsf := hc.sfLoc (by omega)
             by_cases hcnd : (c.cpu k).l "so" = (c.cpu k).l "self" ∧
                 (c.cpu k).l "sf" = (c.cpu k).id + 1
             · have hcb : ((c.cpu k).l "so" == (c.cpu k).l "self" &&
                   (c.cpu k).l "sf" == (c.cpu k).id + 1) = true := by simpa using hcnd
               step_simp $hp prog_eq with [progL]; simp only [hcb, ↓reduceIte]
               f_loc
               constructor
               cf_vac
               · intro _; exact ⟨hso.symm.trans hcnd.1, hsf.symm.trans hcnd.2⟩
             · have hcb : ((c.cpu k).l "so" == (c.cpu k).l "self" &&
                   (c.cpu k).l "sf" == (c.cpu k).id + 1) = false :=
                 Bool.eq_false_iff.2 (fun h => hcnd (by simpa using h))
               step_simp $hp prog_eq with [progL]; simp only [hcb, Bool.false_eq_true, ↓reduceIte]
               f_loc
               constructor
               cf_vac
               · intro _
                 rcases hA with h | ⟨h1, h2⟩ | h
                 · exact h
                 · exact absurd ⟨by rw [hso, hid]; exact h1, by rw [hsf, hid]; exact h2⟩ hcnd
                 · exact absurd h (by unfold bdirty; omega)))

set_option hygiene false in
/-- FXSAVE64's first half: the registers are read. -/
macro "sync_sr " hp:ident : tactic =>
  `(tactic| (have hsv := hc.sv (by omega)
             step_simp $hp prog_eq with [progL]
             f_loc
             constructor
             cf_vac
             · intro _; simpa [upd_apply] using hsv
             · intro _; simp [upd_apply]))

set_option hygiene false in
/-- Its second half, after the post-state is computed: the area is
written, with the registers of the CPU that holds the thread, so with
its state. -/
macro "sync_save_fin" : tactic =>
  `(tactic| (f_sto_self "area"
             · constructor
               cf_vac
               · intro _
                 show (c.g.set "area" ((c.cpu k).l "self") ((c.cpu k).l "sr")) "area"
                     ((c.cpu k).l "self") =
                   (c.g.set "area" ((c.cpu k).l "self") ((c.cpu k).l "sr")) "val"
                     ((c.cpu k).l "self")
                 rw [set_eq, set_off _ (by decide)]; exact hsr.trans hreg
             · left; rw [hrc, set_eq, set_off _ (by decide)]; exact hsr.trans hreg
             · intro j τ hτ h1 h2
               rw [hrc] at hτ
               rcases hτ with rfl | ⟨h, _⟩
               · rw [set_off _ (by decide)] at h1 h2
                 rw [set_off _ (by decide), set_off _ (by decide)]
                 rcases hVk j h1 h2 with h | ⟨_, hv⟩
                 · exact Or.inl h
                 · exact absurd hv (by unfold vdirty; omega)
               · exact absurd h (by decide)))

set_option hygiene false in
/-- What the save's instruction knows: this CPU holds the thread, so
its registers are the thread's state. -/
macro "sync_save_pre" : tactic =>
  `(tactic| (have hsv := hc.sv (by omega)
             have hsr := hc.srLoc (by omega)
             rw [hid] at hsv hsr
             have hreg : c.g "reg" k.val = c.g "val" ((c.cpu k).l "self") := by
               rcases hVk k hsv.1 hsv.2 with h | ⟨_, hv⟩
               · exact h
               · exact absurd hv (by unfold vdirty; omega)))

set_option hygiene false in
macro "sync_save " hp:ident : tactic =>
  `(tactic| (sync_save_pre
             step_simp $hp prog_eq with [progL]
             sync_save_fin))

set_option hygiene false in
/-- The jump past the save. -/
macro "sync_jmp " hp:ident : tactic =>
  `(tactic| (have hsyn := hc.syn (by omega)
             step_simp $hp prog_eq with [progL]
             f_loc
             constructor
             cf_vac))

set_option hygiene false in
/-- A whole write's first store, the area's: the mark is clear, so no
CPU holds the thread. -/
macro "wr_area " hp:ident : tactic =>
  `(tactic| (have hclr := hc.clr (by omega)
             step_simp $hp prog_eq with [progL]
             f_sto_self "area"
             · constructor
               cf_vac
               · intro _; rw [set_off _ (by decide)]; exact hclr
               · intro _; exact set_eq _ _ _ _
             · right; right; simp [bdirty]
             · intro j τ hτ h1 h2
               rw [hrc] at hτ
               rcases hτ with rfl | ⟨h, _⟩
               · rw [set_off _ (by decide)] at h2; omega
               · exact absurd h (by decide)))

set_option hygiene false in
/-- Its second, the ghost's. -/
macro "wr_val " hp:ident : tactic =>
  `(tactic| (have hclr := hc.clr (by omega)
             have ha := hc.a21 (by omega)
             step_simp $hp prog_eq with [progL]
             f_sto_self "val"
             · constructor
               cf_vac
             · left; rw [hrc, set_off _ (by decide), set_eq]; exact ha
             · intro j τ hτ h1 h2
               rw [hrc] at hτ
               rcases hτ with rfl | ⟨h, _⟩
               · rw [set_off _ (by decide)] at h2; omega
               · exact absurd h (by decide)))

set_option hygiene false in
/-- The common facts of a hand case. -/
macro "f_pre" : tactic =>
  `(tactic| (have hid := hS.ids k
             have hc := hF.cpu k
             have hA : c.g "area" ((c.cpu k).l "self") = c.g "val" ((c.cpu k).l "self") ∨
                 (c.g "owner" k.val = (c.cpu k).l "self" ∧
                   c.g "fcpu" ((c.cpu k).l "self") = k.val + 1) ∨ bdirty (c.cpu k).pc := by
               have := hF.area_self hS k; rwa [hrc] at this
             have hVk : ∀ j : Fin n, c.g "owner" j.val = (c.cpu k).l "self" →
                 c.g "fcpu" ((c.cpu k).l "self") = j.val + 1 →
                 c.g "reg" j.val = c.g "val" ((c.cpu k).l "self") ∨
                   (j = k ∧ vdirty (c.cpu k).pc) := by
               intro j; have := hF.V_self hS k j; rwa [hrc] at this))

/-! ## The work -/

/-- 13 to 21: fpu_area_init. -/
theorem step_w1 {c : Sys n} (hS : Sched c) (hF : FInv c) (k : Fin n) (v : Nat)
    (hh : 13 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 21) : FInv (step prog c k v) := by
  have h4 : 4 ≤ (c.cpu k).pc := by omega
  have hrc : runC (c.cpu k) = (c.cpu k).l "self" := runC_self (by omega)
  f_pre
  pc_cases (c.cpu k).pc : 13 .. 22 with hp
  · omega
  · sync_so hp                                                -- 13
  · sync_sf hp                                                -- 14
  · sync_br hp                                                -- 15
  · sync_sr hp                                                -- 16
  · sync_save hp                                              -- 17
  · sync_jmp hp                                               -- 18
  · have hsyn := hc.syn (by omega)                            -- 19 the mark cleared
    step_simp hp prog_eq with [progL]
    f_sto_self "fcpu"
    · constructor
      cf_vac
      · intro _; exact set_eq _ _ _ _
    · left; rw [hrc, set_off _ (by decide), set_off _ (by decide)]; exact hsyn
    · intro j τ hτ h1 h2
      rw [hrc] at hτ
      rcases hτ with rfl | ⟨h, _⟩
      · rw [set_eq] at h2; omega
      · exact absurd h (by decide)
  · wr_area hp                                                -- 20
  · wr_val hp                                                 -- 21
  · omega

/-- 25 to 33: fpu_area_copy, an image into the thread's own area. -/
theorem step_w2 {c : Sys n} (hS : Sched c) (hF : FInv c) (k : Fin n) (v : Nat)
    (hh : 25 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 33) : FInv (step prog c k v) := by
  have h4 : 4 ≤ (c.cpu k).pc := by omega
  have hrc : runC (c.cpu k) = (c.cpu k).l "self" := runC_self (by omega)
  f_pre
  pc_cases (c.cpu k).pc : 25 .. 34 with hp
  · omega
  · sync_so hp                                                -- 25
  · sync_sf hp                                                -- 26
  · sync_br hp                                                -- 27
  · sync_sr hp                                                -- 28
  · sync_save hp                                              -- 29
  · sync_jmp hp                                               -- 30
  · have hsyn := hc.syn (by omega)                            -- 31 the mark cleared
    step_simp hp prog_eq with [progL]
    f_sto_self "fcpu"
    · constructor
      cf_vac
      · intro _; exact set_eq _ _ _ _
    · left; rw [hrc, set_off _ (by decide), set_off _ (by decide)]; exact hsyn
    · intro j τ hτ h1 h2
      rw [hrc] at hτ
      rcases hτ with rfl | ⟨h, _⟩
      · rw [set_eq] at h2; omega
      · exact absurd h (by decide)
  · wr_area hp                                                -- 32
  · wr_val hp                                                 -- 33
  · omega

/-- 36 to 44: fpu_area_copy, the thread's area read out. -/
theorem step_w3 {c : Sys n} (hS : Sched c) (hF : FInv c) (k : Fin n) (v : Nat)
    (hh : 36 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 44) : FInv (step prog c k v) := by
  have h4 : 4 ≤ (c.cpu k).pc := by omega
  have hrc : runC (c.cpu k) = (c.cpu k).l "self" := runC_self (by omega)
  f_pre
  pc_cases (c.cpu k).pc : 36 .. 45 with hp
  · omega
  · sync_so hp                                                -- 36
  · sync_sf hp                                                -- 37
  · sync_br hp                                                -- 38
  · sync_sr hp                                                -- 39
  · sync_save hp                                              -- 40
  · sync_jmp hp                                               -- 41
  · have hsyn := hc.syn (by omega)                            -- 42 the mark cleared
    step_simp hp prog_eq with [progL]
    f_sto_self "fcpu"
    · constructor
      cf_vac
      · intro _; rw [set_off _ (by decide), set_off _ (by decide)]; exact hsyn
    · left; rw [hrc, set_off _ (by decide), set_off _ (by decide)]; exact hsyn
    · intro j τ hτ h1 h2
      rw [hrc] at hτ
      rcases hτ with rfl | ⟨h, _⟩
      · rw [set_eq] at h2; omega
      · exact absurd h (by decide)
  · have hsyn := hc.syn (by omega)                            -- 43 the area read: the state
    step_simp hp prog_eq with [progL]
    f_loc
    constructor
    cf_vac
    · intro _; simpa [upd_apply] using hsyn
  · step_simp hp prog_eq with [progL]                         -- 44 into the image
    refine hF.local k _ _ (fun w hw i => set_off _ (by
        rcases five_cases hw with rfl | rfl | rfl | rfl | rfl <;> decide) _ _ _) ?_
      (fun _ => ⟨by simp, by rw [hrc]; simp [runC, upd_apply]⟩)
      (fun h => absurd h (by unfold bdirty; omega)) (fun h => absurd h (by unfold vdirty; omega))
    constructor
    cf_vac
  · omega

/-- 48 to 57: the return to ring 3, fpu_user_return. -/
theorem step_w4 {c : Sys n} (hS : Sched c) (hF : FInv c) (k : Fin n) (v : Nat)
    (hh : 48 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 57) : FInv (step prog c k v) := by
  have h4 : 4 ≤ (c.cpu k).pc := by omega
  have hrc : runC (c.cpu k) = (c.cpu k).l "self" := runC_self (by omega)
  have hme := hS.me k (by unfold inWork; omega)
  f_pre
  pc_cases (c.cpu k).pc : 48 .. 58 with hp
  · omega
  · step_simp hp prog_eq with [progL]                         -- 48 the owner read
    f_loc
    constructor
    cf_vac
    · intro _; simp [upd_apply]
  · have ho := hc.oLoc (Or.inl hp)                            -- 49 the mark read
    step_simp hp prog_eq with [progL]
    f_loc
    constructor
    cf_vac
    · intro _; simpa [upd_apply] using ho
    · intro _; simp [upd_apply]
  · have ho := hc.oLoc (Or.inr hp)                            -- 50 the test
    have hf := hc.fLoc hp
    by_cases hcnd : (c.cpu k).l "o" = (c.cpu k).l "self" ∧ (c.cpu k).l "f" = (c.cpu k).id + 1
    · have hcb : ((c.cpu k).l "o" == (c.cpu k).l "self" &&
          (c.cpu k).l "f" == (c.cpu k).id + 1) = true := by simpa using hcnd
      step_simp hp prog_eq with [progL]; simp only [hcb, ↓reduceIte]
      f_loc
      constructor
      cf_vac
      · intro _; exact ⟨ho.symm.trans hcnd.1, hf.symm.trans hcnd.2⟩
    · have hcb : ((c.cpu k).l "o" == (c.cpu k).l "self" &&
          (c.cpu k).l "f" == (c.cpu k).id + 1) = false :=
        Bool.eq_false_iff.2 (fun h => hcnd (by simpa using h))
      step_simp hp prog_eq with [progL]; simp only [hcb, Bool.false_eq_true, ↓reduceIte]
      f_loc
      constructor
      cf_vac
      · intro _                                               -- not held: the area is the state
        rcases hA with h | ⟨h1, h2⟩ | h
        · exact h
        · exact absurd ⟨by rw [ho, hid]; exact h1, by rw [hf, hid]; exact h2⟩ hcnd
        · exact absurd h (by unfold bdirty; omega)
  · have hm := hc.marked (Or.inl ⟨by omega, by omega⟩)        -- 51 the skip
    step_simp hp prog_eq with [progL]
    f_loc
    constructor
    cf_vac
  · have hm := hc.marked (Or.inl ⟨by omega, by omega⟩)        -- 52
    step_simp hp prog_eq with [progL]
    f_loc
    constructor
    cf_vac
    · intro _; simpa [upd_apply] using hm
  · have hm := hc.marked (Or.inl ⟨by omega, by omega⟩)        -- 53 skipped: held, so the state
    have hreg : c.g "reg" (c.cpu k).id = c.g "val" ((c.cpu k).l "self") := by
      have h1 := hm.1; have h2 := hm.2
      rw [hid] at h1 h2 ⊢
      rcases hVk k h1 h2 with h | ⟨_, hv⟩
      · exact h
      · exact absurd hv (by unfold vdirty; omega)
    step_simp hp prog_eq with [progL]
    f_loc
    constructor
    cf_vac
  · have hfr := hc.fresh (by omega)                           -- 54 the owner set
    step_simp hp prog_eq with [progL]
    simp only [hid]
    f_sto_cpu "owner"
    · constructor
      cf_vac
      · intro _; rw [set_off _ (by decide), set_off _ (by decide)]; exact hfr
      · intro _; exact set_eq _ _ _ _
    · left; rw [hrc, set_off _ (by decide), set_off _ (by decide)]; exact hfr
    · intro j τ hτ h1 h2
      rw [hrc] at hτ ⊢
      rw [set_off _ (by decide)] at h2
      rw [set_off _ (by decide), set_off _ (by decide)]
      by_cases hjk : j = k
      · rw [hjk, set_eq] at h1
        exact Or.inr ⟨hjk, by simp [vdirty], h1.symm⟩
      · have e' : j.val ≠ k.val := fun h => hjk (Fin.ext h)
        rw [set_ne _ _ e'] at h1
        rcases hτ with rfl | ⟨_, h⟩
        · rcases hVk j h1 h2 with h | ⟨h, _⟩
          · exact Or.inl h
          · exact absurd h hjk
        · exact absurd h hjk
  · have hfr := hc.fresh (by omega)                           -- 55 the area read
    have hown := hc.own (by omega)
    step_simp hp prog_eq with [progL]
    refine hF.local k _ _ (fun _ _ _ => rfl) ?_
      (fun _ => ⟨by simp, by rw [hrc]; simp [runC, upd_apply]⟩)
      (fun h => absurd h (by unfold bdirty; omega)) (fun _ => by simp [vdirty])
    constructor
    cf_vac
    · intro _; simpa [upd_apply] using hfr
    · intro _; simpa [upd_apply] using hown
    · intro _; simpa [upd_apply] using hfr
  · have hfr := hc.fresh (by omega)                           -- 56 the registers loaded
    have hown := hc.own (by omega)
    have ha := hc.a56 hp
    rw [hid] at hown
    step_simp hp prog_eq with [progL]
    simp only [hme]
    f_sto_cpu "reg"
    · constructor
      cf_vac
      · intro _; rw [set_off _ (by decide), set_off _ (by decide)]; exact hfr
      · intro _
        show (c.g.set "reg" k.val ((c.cpu k).l "a")) "owner" (c.cpu k).id = (c.cpu k).l "self"
        rw [set_off _ (by decide), hid]; exact hown
      · intro _
        show (c.g.set "reg" k.val ((c.cpu k).l "a")) "reg" (c.cpu k).id =
          (c.g.set "reg" k.val ((c.cpu k).l "a")) "val" ((c.cpu k).l "self")
        rw [hid, set_eq, set_off _ (by decide)]; exact ha
    · left; rw [hrc, set_off _ (by decide), set_off _ (by decide)]; exact hfr
    · intro j τ hτ h1 h2
      rw [hrc] at hτ ⊢
      rw [set_off _ (by decide)] at h1 h2
      rw [set_off _ (w' := "val") (by decide)]
      by_cases hjk : j = k
      · left; rw [hjk] at h1 ⊢; rw [set_eq, ← h1, hown]; exact ha
      · have e' : j.val ≠ k.val := fun h => hjk (Fin.ext h)
        rw [set_ne _ _ e']
        rcases hτ with rfl | ⟨_, h⟩
        · rcases hVk j h1 h2 with h | ⟨h, _⟩
          · exact Or.inl h
          · exact absurd h hjk
        · exact absurd h hjk
  · have hfr := hc.fresh (by omega)                           -- 57 the mark set
    have hown := hc.own (by omega)
    have hr := hc.r57 hp
    step_simp hp prog_eq with [progL]
    f_sto_self "fcpu"
    · constructor
      cf_vac
      · intro _
        exact ⟨by rw [set_off _ (by decide)]; exact hown, set_eq _ _ _ _⟩
      · intro _; rw [set_off _ (by decide), set_off _ (by decide)]; exact hr
    · left; rw [hrc, set_off _ (by decide), set_off _ (by decide)]; exact hfr
    · intro j τ hτ h1 h2
      rw [hrc] at hτ
      rcases hτ with rfl | ⟨h, _⟩
      · rw [set_eq, hid] at h2
        have hjk : j = k := Fin.ext (by omega)
        left; rw [hjk, set_off _ (by decide), set_off _ (by decide), ← hid]; exact hr
      · exact absurd h (by decide)
  · omega

/-- 58 to 63: ring 3, and the crossing back with nothing saved. -/
theorem step_w5 {c : Sys n} (hS : Sched c) (hF : FInv c) (k : Fin n) (v : Nat)
    (hh : 58 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 63) : FInv (step prog c k v) := by
  have h4 : 4 ≤ (c.cpu k).pc := by omega
  have hrc : runC (c.cpu k) = (c.cpu k).l "self" := runC_self (by omega)
  have hme := hS.me k (by unfold inWork; omega)
  f_pre
  have hm := hc.marked (Or.inr ⟨by omega, by omega⟩)
  pc_cases (c.cpu k).pc : 58 .. 64 with hp
  · omega
  · have hr := hc.r3 (Or.inl ⟨by omega, by omega⟩)            -- 58 SYSRETQ, IRETQ
    step_simp hp prog_eq with [progL]
    f_loc
    constructor
    cf_vac
  · have hr := hc.r3 (Or.inl ⟨by omega, by omega⟩)            -- 59 ring 3 computes
    step_simp hp prog_eq with [progL]
    f_loc
    constructor
    cf_vac
    · intro _; simpa [upd_apply] using hm
    · intro _; simpa [upd_apply] using hr
  · rw [hid] at hm                                            -- 60 and writes its registers
    step_simp hp prog_eq with [progL]
    simp only [hme]
    f_sto_cpu "reg"
    · constructor
      cf_vac
      · intro _
        show (c.g.set "reg" k.val ((c.cpu k).l "v")) "owner" (c.cpu k).id = (c.cpu k).l "self" ∧
          (c.g.set "reg" k.val ((c.cpu k).l "v")) "fcpu" ((c.cpu k).l "self") = (c.cpu k).id + 1
        rw [set_off _ (by decide), set_off _ (by decide), hid]; exact hm
      · intro _
        show (c.g.set "reg" k.val ((c.cpu k).l "v")) "reg" (c.cpu k).id = (c.cpu k).l "v"
        rw [hid]; exact set_eq _ _ _ _
    · right; left; rw [hrc, set_off _ (by decide), set_off _ (by decide)]; exact hm
    · intro j τ hτ h1 h2
      rw [hrc] at hτ ⊢
      rw [set_off _ (by decide)] at h1 h2
      by_cases hjk : j = k
      · rw [hjk] at h1
        exact Or.inr ⟨hjk, by simp [vdirty], h1.symm.trans hm.1⟩
      · rcases hτ with rfl | ⟨_, h⟩
        · exact absurd (Fin.ext (by have := hm.2; omega)) hjk
        · exact absurd h hjk
  · have hr := hc.r61 hp                                      -- 61 the ghost follows
    rw [hid] at hm hr
    step_simp hp prog_eq with [progL]
    f_sto_self "val"
    · constructor
      cf_vac
      · intro _
        show (c.g.set "val" ((c.cpu k).l "self") ((c.cpu k).l "v")) "owner" (c.cpu k).id =
            (c.cpu k).l "self" ∧
          (c.g.set "val" ((c.cpu k).l "self") ((c.cpu k).l "v")) "fcpu" ((c.cpu k).l "self") =
            (c.cpu k).id + 1
        rw [set_off _ (by decide), set_off _ (by decide), hid]; exact hm
      · intro _
        show (c.g.set "val" ((c.cpu k).l "self") ((c.cpu k).l "v")) "reg" (c.cpu k).id =
          (c.g.set "val" ((c.cpu k).l "self") ((c.cpu k).l "v")) "val" ((c.cpu k).l "self")
        rw [set_off _ (by decide), set_eq, hid]; exact hr
    · right; left; rw [hrc, set_off _ (by decide), set_off _ (by decide)]; exact hm
    · intro j τ hτ h1 h2
      rw [hrc] at hτ
      rcases hτ with rfl | ⟨h, _⟩
      · rw [set_off _ (by decide)] at h2
        have hjk : j = k := Fin.ext (by have := hm.2; omega)
        left; rw [hjk, set_off _ (by decide), set_eq]; exact hr
      · exact absurd h (by decide)
  · have hr := hc.r3 (Or.inr ⟨by omega, by omega⟩)            -- 62 SYSCALL, an interrupt
    step_simp hp prog_eq with [progL]
    f_loc
    constructor
    cf_vac
  · step_simp hp prog_eq with [progL]                         -- 63 into the loop, nothing saved
    f_loc
    constructor
    cf_vac
  · omega

/-! ## The hook -/

/-- 239 to 244: `sync cur`, and `cur` is the thread the CPU runs. -/
theorem step_hook {c : Sys n} (hS : Sched c) (hF : FInv c) (k : Fin n) (v : Nat)
    (hh : 239 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 244) : FInv (step prog c k v) := by
  have h4 : 4 ≤ (c.cpu k).pc := by omega
  have hrc : runC (c.cpu k) = (c.cpu k).l "self" := runC_self (by omega)
  have hcur := hS.hook k (by unfold inHook; omega)
  f_pre
  pc_cases (c.cpu k).pc : 239 .. 245 with hp
  · omega
  · sync_so hp                                                -- 239
  · have hso := hc.soLoc (by omega)                           -- 240 the mark of `cur`
    step_simp hp prog_eq with [progL]
    f_loc
    constructor
    cf_vac
    · intro _; simpa [upd_apply] using hso
    · intro _; simp [upd_apply, hcur]
  · have hso := hc.soLoc (by omega)                           -- 241 the test
    have hsf := hc.sfLoc (by omega)
    by_cases hcnd : (c.cpu k).l "so" = (c.cpu k).l "cur" ∧ (c.cpu k).l "sf" = (c.cpu k).id + 1
    · have hcb : ((c.cpu k).l "so" == (c.cpu k).l "cur" &&
          (c.cpu k).l "sf" == (c.cpu k).id + 1) = true := by simpa using hcnd
      step_simp hp prog_eq with [progL]; simp only [hcb, ↓reduceIte]
      f_loc
      constructor
      cf_vac
      · intro _; exact ⟨hso.symm.trans (hcnd.1.trans hcur), hsf.symm.trans hcnd.2⟩
    · have hcb : ((c.cpu k).l "so" == (c.cpu k).l "cur" &&
          (c.cpu k).l "sf" == (c.cpu k).id + 1) = false :=
        Bool.eq_false_iff.2 (fun h => hcnd (by simpa using h))
      step_simp hp prog_eq with [progL]; simp only [hcb, Bool.false_eq_true, ↓reduceIte]
      f_loc
      constructor
      cf_vac
      · intro _                                               -- not held: saved already
        rcases hA with h | ⟨h1, h2⟩ | h
        · exact h
        · exact absurd ⟨by rw [hso, hid, hcur]; exact h1, by rw [hsf, hid]; exact h2⟩ hcnd
        · exact absurd h (by unfold bdirty; omega)
  · sync_sr hp                                                -- 242
  · sync_save_pre                                             -- 243 the outgoing thread saved
    step_simp hp prog_eq with [progL]
    simp only [hcur]
    sync_save_fin
  · sync_jmp hp                                               -- 244
  · omega

/-! ## The rest: the read of `current`, a context's first two -/

theorem step_misc {c : Sys n} (hS : Sched c) (hF : FInv c) (k : Fin n) (v : Nat)
    (hh : (c.cpu k).pc = 7 ∨ (c.cpu k).pc = 246 ∨ (c.cpu k).pc = 247) :
    FInv (step prog c k v) := by
  have hid := hS.ids k
  have hc := hF.cpu k
  rcases hh with hp | hp | hp
  · have hrc : runC (c.cpu k) = (c.cpu k).l "self" := runC_self (by omega)
    have hcur : c.g "current" (c.cpu k).id = (c.cpu k).l "self" := by
      rw [hid]; exact hS.cur k (by unfold inWork; omega)
    step_simp hp prog_eq with [progL]                         -- 7 `current` is `self` already
    rw [hcur, upd_eq_self]
    f_loc
    constructor
    cf_vac
  · by_cases hf : (c.cpu k).l "fresh" = 1                     -- 246 a fresh context, or not
    · step_simp hp prog_eq with [progL]
      simp only [hf, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false]
      refine hF.local k _ _ (fun _ _ _ => rfl) ?_ (fun _ => ⟨by simp, by simp [runC, hp, hf]⟩)
        (fun h => absurd h (by unfold bdirty; omega)) (fun h => absurd h (by unfold vdirty; omega))
      constructor
      cf_vac
    · step_simp hp prog_eq with [progL]
      simp only [hf, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false]
      refine hF.local k _ _ (fun _ _ _ => rfl) ?_ (fun _ => ⟨by simp, by simp [runC, hp, hf]⟩)
        (fun h => absurd h (by unfold bdirty; omega)) (fun h => absurd h (by unfold vdirty; omega))
      constructor
      cf_vac
  · have hf := hc.f247 hp                                     -- 247 it names itself
    step_simp hp prog_eq with [progL]
    refine hF.local k _ _ (fun _ _ _ => rfl) ?_
      (fun _ => ⟨by simp, by simp [runC, hp, hf, upd_apply]⟩)
      (fun h => absurd h (by unfold bdirty; omega)) (fun h => absurd h (by unfold vdirty; omega))
    constructor
    cf_vac

/-! ## Every step -/

/-- The invariant is kept by every step, given what the loop gives. -/
theorem FInv_step {c : Sys n} (hS : Sched c) (hF : FInv c) (k : Fin n) (v : Nat) :
    FInv (step prog c k v) := by
  by_cases hlt : (c.cpu k).pc < 302
  · have htbl := gen_tbl _ hlt
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at htbl
    rcases htbl with ((hgen | hhand) | hp) | hp
    · exact step_gen hF k v hgen
    · rcases hhand with h | h | h | h | h | h | h | h
      · exact step_misc hS hF k v (Or.inl h)
      · exact step_w1 hS hF k v h
      · exact step_w2 hS hF k v h
      · exact step_w3 hS hF k v h
      · by_cases h58 : (c.cpu k).pc ≤ 57
        · exact step_w4 hS hF k v ⟨h.1, h58⟩
        · exact step_w5 hS hF k v ⟨by omega, h.2⟩
      · exact step_hook hS hF k v h
      · exact step_misc hS hF k v (Or.inr (Or.inl h))
      · exact step_misc hS hF k v (Or.inr (Or.inr h))
    · exact step_ci hF k v hp
    · exact step_sw hF k v hp
  · have hnone := prog_none (p := (c.cpu k).pc) (by omega)
    simp only [step, hnone]; exact hF

theorem FInv_init (n : Nat) : FInv (init n) where
  cpu := fun _ => CpuF.quiet (Or.inl (Nat.zero_le _))
  area := fun _ => Or.inl rfl
  V := fun k τ _ h2 => by
    have : (0 : Nat) = k.val + 1 := h2
    omega
  ctx := fun _ => Or.inr rfl

/-- What the loop gives, and the invariant, of every state the
program reaches. -/
theorem finv (hn : n ≤ Scheduler.Loop.NCPU) {c : Sys n} (h : Reach prog (init n) c) :
    Sched c ∧ FInv c := by
  induction h with
  | refl => exact ⟨sched hn Reach.refl, FInv_init n⟩
  | next k v hr ih => exact ⟨sched hn (Reach.next k v hr), FInv_step ih.1 ih.2 k v⟩

/-- info: 'Arch.FpuDefer.finv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finv

end Arch.FpuDefer
