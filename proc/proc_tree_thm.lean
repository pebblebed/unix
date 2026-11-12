-- Copyright 2026 Pebblebed Management Company, LLC.
import proc.proc_tree_exit

/-!
# proc/proc_tree_thm.lean

The parentage tree's step theorem and its theorems: `Inv`
(proc/proc_tree_step.lean) is kept by every step of every CPU of the
program of proc/proc_tree.lean, and holds of zeroed memory.

A CPU inside a section is `Inv.secStep`'s, whatever its pc. The 177
pcs outside the sections are taken in windows, a pc at a time, each
an `Inv.out` with the way memory and the CPU's view change together
(`Env`): most change neither; the allocations, the frees, the take-up
of a runnable thread, the read of its group and the clearing of an
ended thread's mark are named. The nine jumps into a body are
`Inv.into` with the section's run (proc/proc_tree_sec.lean,
proc/proc_tree_exit.lean) from `Stable`.

The theorems, of every state reached from zeroed memory: `tree_ok`
(with no CPU inside a section the table, the tree, the groups'
threads and the records in hand are in order), `pids_unique`,
`parentage`, `group_threads`, `hand_exclusive`, `lock_exclusive`,
`run_ends` (a CPU inside a section reaches its release alone) and
`run_bounded` (in at most `BODY_MAX` of its own steps).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Proc.Tree
open Model Model.Run

variable {n : Nat}

theorem env_of {k : Fin n} {g g' : Store} {V : Fin n → View} {w v' : View}
    (he : Env k g V g' (Model.upd V k w)) (hv : v' = w) : Env k g V g' (Model.upd V k v') :=
  hv ▸ he

theorem enter_emb1 : Emb prog (compileAt enterS 32 32) 32 := Emb.of_eq (by decide +kernel)
theorem join_emb1 : Emb prog (compileAt joinS 67 67) 67 := Emb.of_eq (by decide +kernel)
theorem enter_emb2 : Emb prog (compileAt enterS 111 111) 111 := Emb.of_eq (by decide +kernel)
theorem join_emb2 : Emb prog (compileAt joinS 146 146) 146 := Emb.of_eq (by decide +kernel)
theorem threadIn_emb : Emb prog (compileAt threadInS 174 174) 174 := Emb.of_eq (by decide +kernel)
theorem join_emb3 : Emb prog (compileAt joinS 192 192) 192 := Emb.of_eq (by decide +kernel)
theorem wait_emb : Emb prog (compileAt waitSec 308 308) 308 := Emb.of_eq (by decide +kernel)
theorem find_emb : Emb prog (compileAt findSec 364 364) 364 := Emb.of_eq (by decide +kernel)

/-! ## The steps by kind -/

set_option hygiene false in
macro "qstep" hp:ident : tactic =>
  `(tactic| simp [step, $hp:ident, execInstr, Expr.eval, Cond.eval, Ref.eval, Ref.scalar, Ref.at])

set_option hygiene false in
/-- The lock's facts of the stepping CPU. -/
macro "lock_pc" hp:ident : tactic =>
  `(tactic| (
      have hl := h.lock k
      (simp [LockCpu, lOn, meOn, selfOn, holds, secPc, $hp:ident, upd_apply, Store.set_def] at hl ⊢) <;>
        first | omega | grind))

set_option hygiene false in
/-- Its facts about its own locals. -/
macro "ok_pc" hp:ident : tactic =>
  `(tactic| (
      have hk := h.cpus k
      (simp [CpuOK, secPc, Table.NPROC, NTHR, $hp:ident, upd_apply] at hk ⊢) <;> first | omega | grind))

set_option hygiene false in
/-- Its view, unchanged. -/
macro "view_pc" hp:ident : tactic =>
  `(tactic| (
      have hk := h.cpus k
      (simp [CpuOK, secPc, Table.NPROC, NTHR, $hp:ident] at hk)
      (simp [view, $hp:ident, upd_apply]) <;> first | omega | grind))

set_option hygiene false in
/-- A step outside the sections that writes no shared word and
changes no view. -/
macro "local_pc" hp:ident : tactic =>
  `(tactic| (
      refine Inv.out h k _ _ (by simp [secPc, $hp:ident]) (by simp [secPc]) rfl ?_
        (h.lock.frame k _ _ rfl (fun _ => rfl) ?_) (Env.same (Same.rfl' _) ?_)
      · ok_pc $hp
      · lock_pc $hp
      · view_pc $hp))

set_option hygiene false in
/-- A branch. -/
macro "br_pc" hp:ident cond:term : tactic =>
  `(tactic| (cases hcv : Cond.eval (s.cpu k) $cond <;>
      (simp [step, $hp:ident, execInstr, hcv]) <;>
      (simp [Cond.eval, Expr.eval] at hcv) <;> local_pc $hp))

set_option hygiene false in
/-- The load of the CPU's thread for the lock. -/
macro "self_pc" hp:ident : tactic =>
  `(tactic| (
      have hme : (s.cpu k).l "me" = (s.cpu k).id := (h.lock k).2.1 (by simp [meOn, $hp:ident])
      have hcur : s.g "current" (s.cpu k).id = (s.cpu k).id + 1 := (h.lock k).2.2.2.1 (by simp [$hp:ident])
      simp [step, $hp:ident, execInstr, Expr.eval, Ref.eval, Ref.at, hme, hcur]
      local_pc $hp))

set_option hygiene false in
/-- The lock's compare-and-swap. -/
macro "cas_pc" hp:ident : tactic =>
  `(tactic| (
      have hl1 : (s.cpu k).l "l" = 1 := (h.lock k).1 (by simp [lOn, $hp:ident])
      have hl2 : (s.cpu k).l "self" = (s.cpu k).id + 1 := (h.lock k).2.2.1 (by simp [selfOn, $hp:ident])
      have hl3 : s.g "current" (s.cpu k).id = (s.cpu k).id + 1 := (h.lock k).2.2.2.1 (by simp [$hp:ident])
      by_cases hc : s.g "owner" 1 = 0
      · simp [step, $hp:ident, execInstr, Expr.eval, Ref.eval, Ref.at, hl1, hl2, hc]
        refine Inv.out h k _ _ (by simp [secPc, $hp:ident]) (by simp [secPc]) rfl ?_
          (h.lock.setOwner k _ _ (fun j _ hh => ?_) ?_)
          (Env.same (Same.other _ (by decide) _ _) ?_)
        · ok_pc $hp
        · have := (h.lock j).2.2.2.2 hh; omega
        · simp [LockCpu, lOn, meOn, selfOn, holds, secPc, upd_apply, Store.set_def, hl1, hl2, hl3]
        · view_pc $hp
      · simp [step, $hp:ident, execInstr, Expr.eval, Ref.eval, Ref.at, hl1, hl2, hc]
        local_pc $hp))

set_option hygiene false in
/-- The jump into a section's body: everything but the run. -/
macro "into_pc" hp:ident : tactic =>
  `(tactic| (
      refine Inv.into h k _ (by simp [holds, $hp:ident]) (by simp [secPc, $hp:ident]) (by simp [secPc])
        rfl (h.lock.frame k _ _ rfl (fun _ => rfl) ?_) ?_
      · lock_pc $hp))

set_option hygiene false in
/-- An allocation's compare-and-swap of a thread record's mark. -/
macro "alloct_pc" hp:ident : tactic =>
  `(tactic| (
      by_cases hc : s.g "tused" ((s.cpu k).l "nth") = 0
      · simp [step, $hp:ident, execInstr, Expr.eval, Ref.eval, Ref.at, hc]
        refine Inv.out h k _ _ (by simp [secPc, $hp:ident]) (by simp [secPc]) rfl ?_
          (h.lock.frame k _ _ (by simp [Store.set_def]) (fun i => by simp [Store.set_def]) ?_)
          (env_of (Env.allocT _ hc) ?_)
        · ok_pc $hp
        · lock_pc $hp
        · simp [views, view, $hp:ident, upd_apply]
      · simp [step, $hp:ident, execInstr, Expr.eval, Ref.eval, Ref.at, hc]
        refine Inv.out h k _ _ (by simp [secPc, $hp:ident]) (by simp [secPc]) rfl ?_
          (h.lock.frame k _ _ rfl (fun _ => rfl) ?_) (Env.same (Same.rfl' _) ?_)
        · ok_pc $hp
        · lock_pc $hp
        · simp [view, $hp:ident, upd_apply, hc]))

set_option hygiene false in
/-- The same of a group record's. -/
macro "allocp_pc" hp:ident : tactic =>
  `(tactic| (
      by_cases hc : s.g "used" ((s.cpu k).l "np") = 0
      · simp [step, $hp:ident, execInstr, Expr.eval, Ref.eval, Ref.at, hc]
        refine Inv.out h k _ _ (by simp [secPc, $hp:ident]) (by simp [secPc]) rfl ?_
          (h.lock.frame k _ _ (by simp [Store.set_def]) (fun i => by simp [Store.set_def]) ?_)
          (env_of (Env.allocP _ hc) ?_)
        · ok_pc $hp
        · lock_pc $hp
        · simp [views, view, $hp:ident, upd_apply]
      · simp [step, $hp:ident, execInstr, Expr.eval, Ref.eval, Ref.at, hc]
        refine Inv.out h k _ _ (by simp [secPc, $hp:ident]) (by simp [secPc]) rfl ?_
          (h.lock.frame k _ _ rfl (fun _ => rfl) ?_) (Env.same (Same.rfl' _) ?_)
        · ok_pc $hp
        · lock_pc $hp
        · simp [view, $hp:ident, upd_apply, hc]))

set_option hygiene false in
/-- A branch out of the kernel's start of init: its false side gives
up booting. -/
macro "unboot_pc" hp:ident cond:term : tactic =>
  `(tactic| (
      have hk := h.cpus k
      (simp [CpuOK, secPc, Table.NPROC, NTHR, $hp:ident] at hk)
      cases hcv : Cond.eval (s.cpu k) $cond <;>
        (simp [step, $hp:ident, execInstr, hcv]) <;>
        (simp [Cond.eval, Expr.eval] at hcv)
      · refine Inv.out h k _ _ (by simp [secPc, $hp:ident]) (by simp [secPc]) rfl ?_
          (h.lock.frame k _ _ rfl (fun _ => rfl) ?_) (env_of Env.unboot ?_)
        · ok_pc $hp
        · lock_pc $hp
        · simp [views, view, $hp:ident, upd_apply, hk, hcv]
      · local_pc $hp))

set_option hygiene false in
/-- A fact of the stepping CPU's own locals at its pc. -/
macro "cfact" hp:ident : tactic =>
  `(tactic| (
      have hk := h.cpus k
      (simp [CpuOK, secPc, Table.NPROC, NTHR, $hp:ident] at hk)
      first | exact hk | omega | grind | (simp [hk]; done) | (simp only [Table.NPROC]; omega) |
        (unfold NTHR; omega)))

set_option hygiene false in
/-- The free of the thread record in hand, named by local `x`. -/
macro "freet_pc" hp:ident x:str : tactic =>
  `(tactic| (
      have e : (views s k).thand = (s.cpu k).l $x := by simp [views, view, $hp:ident]
      have hx0 : (s.cpu k).l $x ≠ 0 := by cfact $hp
      have he := Env.freeT (k := k) (g := s.g) (V := views s) (by rw [e]; exact hx0)
      rw [e] at he
      qstep $hp
      refine Inv.out h k _ _ (by simp [secPc, $hp:ident]) (by simp [secPc]) rfl ?_
        (h.lock.frame k _ _ (by simp [Store.set_def]) (fun i => by simp [Store.set_def]) ?_)
        (env_of he ?_)
      · ok_pc $hp
      · lock_pc $hp
      · simp [views, view, $hp:ident, upd_apply]))

set_option hygiene false in
/-- The free of the group record in hand, named by local `x`. -/
macro "freep_pc" hp:ident x:str : tactic =>
  `(tactic| (
      have hk := h.cpus k
      (simp [CpuOK, secPc, Table.NPROC, NTHR, $hp:ident] at hk)
      have e : (views s k).hand = (s.cpu k).l $x := by simp [views, view, $hp:ident, hk]
      have hx0 : (s.cpu k).l $x ≠ 0 := by first | exact hk | simp [hk] | grind
      have he := Env.freeP (k := k) (g := s.g) (V := views s) (by rw [e]; exact hx0)
      rw [e] at he
      qstep $hp
      refine Inv.out h k _ _ (by simp [secPc, $hp:ident]) (by simp [secPc]) rfl ?_
        (h.lock.frame k _ _ (by simp [Store.set_def]) (fun i => by simp [Store.set_def]) ?_)
        (env_of he ?_)
      · ok_pc $hp
      · lock_pc $hp
      · simp [views, view, $hp:ident, upd_apply, hk]))

set_option hygiene false in
/-- The jump into thread creation's section, at `b`. -/
macro "join_into" hp:ident b:num a1:ident a2:ident emb:ident rel:num : tactic =>
  `(tactic| (
      qstep $hp
      into_pc $hp
      intro hst
      have knth : (s.cpu k).l "nth" ≠ 0 := by cfact $hp
      have ktj : (s.cpu k).l "tj" = (s.cpu k).l "nth" := by cfact $hp
      have knthr : (s.cpu k).l "nth" ≤ NTHR := by cfact $hp
      have hl1 : (s.cpu k).l "l" = 1 := (h.lock k).1 (by simp [lOn, $hp:ident])
      have kp0 : (s.cpu k).l "p" ≠ 0 := by
        obtain ⟨⟨T, hT⟩, -⟩ := hst
        have ho : (views s k).owes = (s.cpu k).l "p" := by simp [views, view, $hp:ident]
        first
        | cfact $hp
        | (have kth : (s.cpu k).l "th" ≠ 0 := by cfact $hp
           have kpg : (s.cpu k).l "p" = (s.cpu k).l "grp" := by cfact $hp
           have := (hT.run_group k (by simpa [views, view, $hp:ident] using kth)
             (by simp [views, view, $hp:ident])).2.1
           simpa [views, view, $hp:ident, kpg] using this)
      rw [h.ids k]
      refine (join_run (V := views s) (k := k) (b := $b) $a1 $a2 $emb
        (by decide) hst hl1 ?_ kp0 ?_ ?_ ?_ ?_)
      · simp [views, view, $hp:ident]
      · simp [views, view, $hp:ident, ktj]
      · rw [ktj]; exact knth
      · rw [ktj]; exact knthr
      · intro l' w hfr
        show CpuOK (afterRel ⟨$rel, k, l'⟩ w) ∧ view (afterRel ⟨$rel, k, l'⟩ w) = _
        have f3 := hfr "th" (by decide) (by decide)
        have f4 := hfr "grp" (by decide) (by decide)
        have f5 := hfr "bt" (by decide) (by decide)
        refine ⟨?_, ?_⟩
        · first
          | (simp [CpuOK, afterRel, secPc, upd_apply]; done)
          | (have kth : (s.cpu k).l "th" ≠ 0 := by cfact $hp
             simp [CpuOK, afterRel, secPc, upd_apply, f3, kth])
        · simp [views, view, afterRel, $hp:ident, upd_apply, f3, f4, f5, h.ids k]))

/-! ## The windows outside the sections -/

theorem step_w0 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hhi : (s.cpu k).pc < 32) :
    Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 0 .. 32 with hp
  · omega
  · -- 0: the CPU names its thread
    qstep hp
    refine Inv.out h k _ _ (by simp [secPc, hp]) (by simp [secPc]) rfl ?_
      (h.lock.setCurrent h.ids k _ ?_) (Env.same (Same.other _ (by decide) _ _) ?_)
    · ok_pc hp
    · simp [LockCpu, lOn, meOn, selfOn, holds, secPc, upd_apply, Store.set_def]
    · view_pc hp
  · -- 1: and its state
    qstep hp
    refine Inv.out h k _ _ (by simp [secPc, hp]) (by simp [secPc]) rfl ?_
      (h.lock.frame k _ _ (by simp [Store.set_def]) (fun i => by simp [Store.set_def]) ?_)
      (Env.same (Same.other _ (by decide) _ _) ?_)
    · ok_pc hp
    · lock_pc hp
    · view_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · br_pc hp (.eq (.var "th") (.sym "THREAD_NONE" 0))
  · br_pc hp (.and (.eq .cpu (.lit 0)) (.eq (.var "bt") (.lit 0)))
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · alloct_pc hp
  · br_pc hp (.ne (.var "old") (.lit 0))
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · unboot_pc hp (.ne (.var "nth") (.sym "THREAD_NONE" 0))
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · allocp_pc hp
  · br_pc hp (.ne (.var "old") (.lit 0))
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · unboot_pc hp (.ne (.var "np") (.sym "NULL" 0))
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · self_pc hp
  · qstep hp; local_pc hp
  · cas_pc hp
  · br_pc hp (.eq (.var "old") (.sym "THREAD_NONE" 0))
  · -- 29: into init's entry
    qstep hp
    into_pc hp
    intro hst
    have hk := h.cpus k
    simp [CpuOK, secPc, hp] at hk
    obtain ⟨k0, kbt, kpar, knth, knp, knp0, kp, knthr⟩ := hk
    have hl1 : (s.cpu k).l "l" = 1 := (h.lock k).1 (by simp [lOn, hp])
    rw [h.ids k] at k0 ⊢
    refine (enter_run (V := views s) (k := k) (b := 32) enter_emb1
      (by decide) hst hl1 ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp [views, view, hp, kp]
    · rw [kp]; exact knp0
    · rw [kp]; exact knp
    · simp [views, view, hp]
    · intro hne; exact absurd kpar hne
    · intro _; simp [views, view, hp, h.ids k, k0]
    · intro l' w hfr
      show CpuOK (afterRel ⟨53, k, l'⟩ w) ∧ view (afterRel ⟨53, k, l'⟩ w) = _
      have f1 := hfr "p" (by decide) (by decide)
      have f2 := hfr "nth" (by decide) (by decide)
      have f3 := hfr "th" (by decide) (by decide)
      have f4 := hfr "grp" (by decide) (by decide)
      have f5 := hfr "bt" (by decide) (by decide)
      refine ⟨?_, ?_⟩
      · simp [CpuOK, afterRel, secPc, upd_apply, f1, f2, kp, knp0, knth, knthr]
      · simp [views, view, afterRel, hp, upd_apply, f1, f2, f3, f4, f5, kbt, h.ids k, k0]
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · omega

theorem step_w1 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 54 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 65) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 54 .. 65 with hp
  · omega
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · self_pc hp
  · qstep hp; local_pc hp
  · cas_pc hp
  · br_pc hp (.eq (.var "old") (.sym "THREAD_NONE" 0))
  · join_into hp 65 at_65 at_66 join_emb1 70
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · omega

theorem step_w2 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 71 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 90) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 71 .. 90 with hp
  · omega
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · freet_pc hp "nth"
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · -- 79: a runnable thread taken up
    by_cases hc : s.g "trun" ((s.cpu k).l "a") = 1
    · have ka : (s.cpu k).l "a" ≠ 0 := by cfact hp
      simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hc]
      refine Inv.out h k _ _ (by simp [secPc, hp]) (by simp [secPc]) rfl ?_
        (h.lock.frame k _ _ (by simp [Store.set_def]) (fun i => by simp [Store.set_def]) ?_)
        (env_of (Env.take _ ka hc) ?_)
      · ok_pc hp
      · lock_pc hp
      · simp [views, view, hp, upd_apply]
    · simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hc]
      refine Inv.out h k _ _ (by simp [secPc, hp]) (by simp [secPc]) rfl ?_
        (h.lock.frame k _ _ rfl (fun _ => rfl) ?_) (Env.same (Same.rfl' _) ?_)
      · ok_pc hp
      · lock_pc hp
      · simp [view, hp, upd_apply, hc]
  · br_pc hp (.eq (.var "old") (.lit 1))
  · -- 81: its group read
    qstep hp
    refine Inv.out h k _ _ (by simp [secPc, hp]) (by simp [secPc]) rfl ?_
      (h.lock.frame k _ _ rfl (fun _ => rfl) ?_) (env_of (Env.grp _ rfl) ?_)
    · ok_pc hp
    · lock_pc hp
    · simp [views, view, hp, upd_apply]
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · br_pc hp (.eq (.var "op") (.lit 0))
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · alloct_pc hp
  · omega

theorem step_w2b (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 90 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 111) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 90 .. 111 with hp
  · omega
  · br_pc hp (.ne (.var "old") (.lit 0))
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · br_pc hp (.ne (.var "nth") (.sym "THREAD_NONE" 0))
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · allocp_pc hp
  · br_pc hp (.ne (.var "old") (.lit 0))
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · br_pc hp (.ne (.var "np") (.sym "NULL" 0))
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · self_pc hp
  · qstep hp; local_pc hp
  · cas_pc hp
  · br_pc hp (.eq (.var "old") (.sym "THREAD_NONE" 0))
  · -- 108: into a fork's entry
    qstep hp
    into_pc hp
    intro hst
    have knth : (s.cpu k).l "nth" ≠ 0 := by cfact hp
    have knthr : (s.cpu k).l "nth" ≤ NTHR := by cfact hp
    have knp : (s.cpu k).l "np" ≤ Table.NPROC := by cfact hp
    have knp0 : (s.cpu k).l "np" ≠ 0 := by cfact hp
    have kp : (s.cpu k).l "p" = (s.cpu k).l "np" := by cfact hp
    have kth : (s.cpu k).l "th" ≠ 0 := by cfact hp
    have kpg : (s.cpu k).l "parent" = (s.cpu k).l "grp" := by cfact hp
    have hl1 : (s.cpu k).l "l" = 1 := (h.lock k).1 (by simp [lOn, hp])
    have hst' := hst
    obtain ⟨⟨T, hT⟩, hB⟩ := hst
    have hrg := hT.run_group k (by simpa [views, view, hp] using kth) (by simp [views, view, hp])
    have kg0 : (s.cpu k).l "grp" ≠ 0 := by simpa [views, view, hp] using hrg.2.1
    have hb : (views s k).boot = false := no_boot hB hT hrg.1 k
    simp [views, view, hp, h.ids k] at hb
    rw [h.ids k]
    refine (enter_run (V := views s) (k := k) (b := 111) enter_emb2
      (by decide) hst' hl1 ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp [views, view, hp, kp]
    · rw [kp]; exact knp0
    · rw [kp]; exact knp
    · simp [views, view, hp]
    · intro _
      exact ⟨by simpa [views, view, hp] using kth, by simp [views, view, hp],
        by simp [views, view, hp, kpg]⟩
    · intro h0; rw [kpg] at h0; exact absurd h0 kg0
    · intro l' w hfr
      show CpuOK (afterRel ⟨132, k, l'⟩ w) ∧ view (afterRel ⟨132, k, l'⟩ w) = _
      have f1 := hfr "p" (by decide) (by decide)
      have f2 := hfr "nth" (by decide) (by decide)
      have f3 := hfr "th" (by decide) (by decide)
      have f4 := hfr "grp" (by decide) (by decide)
      have f5 := hfr "bt" (by decide) (by decide)
      refine ⟨?_, ?_⟩
      · simp [CpuOK, afterRel, secPc, upd_apply, f1, f2, f3, kp, knp0, knth, knthr, kth]
      · simp [views, view, afterRel, hp, upd_apply, f1, f2, f3, f4, f5, h.ids k] <;> exact hb
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · omega

theorem step_w3 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 133 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 144) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 133 .. 144 with hp
  · omega
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · self_pc hp
  · qstep hp; local_pc hp
  · cas_pc hp
  · br_pc hp (.eq (.var "old") (.sym "THREAD_NONE" 0))
  · join_into hp 144 at_144 at_145 join_emb2 149
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · omega

theorem step_w4 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 150 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 174) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 150 .. 174 with hp
  · omega
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · freet_pc hp "nth"
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · br_pc hp (.eq (.var "op") (.lit 1))
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · alloct_pc hp
  · br_pc hp (.ne (.var "old") (.lit 0))
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · br_pc hp (.ne (.var "nth") (.sym "THREAD_NONE" 0))
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · self_pc hp
  · qstep hp; local_pc hp
  · cas_pc hp
  · br_pc hp (.eq (.var "old") (.sym "THREAD_NONE" 0))
  · -- 171: into proc_tree_thread_in
    qstep hp
    into_pc hp
    intro hst
    have knth : (s.cpu k).l "nth" ≠ 0 := by cfact hp
    have knthr : (s.cpu k).l "nth" ≤ NTHR := by cfact hp
    have kth : (s.cpu k).l "th" ≠ 0 := by cfact hp
    have kpg : (s.cpu k).l "p" = (s.cpu k).l "grp" := by cfact hp
    have hl1 : (s.cpu k).l "l" = 1 := (h.lock k).1 (by simp [lOn, hp])
    rw [h.ids k]
    refine (threadIn_run (V := views s) (k := k) (b := 174) threadIn_emb
      (by decide) hst hl1 ?_ ?_ ?_ ?_ ?_)
    · simpa [views, view, hp] using kth
    · simp [views, view, hp]
    · simp [views, view, hp, kpg]
    · simp [views, view, hp]
    · intro l' w hfr
      show CpuOK (afterRel ⟨179, k, l'⟩ w) ∧ view (afterRel ⟨179, k, l'⟩ w) = _
      have f1 := hfr "p" (by decide) (by decide)
      have f2 := hfr "nth" (by decide) (by decide)
      have f3 := hfr "th" (by decide) (by decide)
      have f4 := hfr "grp" (by decide) (by decide)
      have f5 := hfr "bt" (by decide) (by decide)
      refine ⟨?_, ?_⟩
      · simp [CpuOK, afterRel, secPc, upd_apply, f1, f2, f3, f4, kth, kpg, knth, knthr]
      · simp [views, view, afterRel, hp, upd_apply, f1, f2, f3, f4, f5, h.ids k]
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · omega

theorem step_w5 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 180 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 190) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 180 .. 190 with hp
  · omega
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · self_pc hp
  · qstep hp; local_pc hp
  · cas_pc hp
  · br_pc hp (.eq (.var "old") (.sym "THREAD_NONE" 0))
  · join_into hp 190 at_190 at_191 join_emb3 195
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · omega

theorem step_w6 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 196 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 212) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 196 .. 212 with hp
  · omega
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · br_pc hp (.eq (.var "op") (.lit 2))
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · self_pc hp
  · qstep hp; local_pc hp
  · cas_pc hp
  · br_pc hp (.eq (.var "old") (.sym "THREAD_NONE" 0))
  · -- 209: into the leave
    qstep hp
    into_pc hp
    intro hst
    have kth : (s.cpu k).l "th" ≠ 0 := by cfact hp
    have kpg : (s.cpu k).l "p" = (s.cpu k).l "grp" := by cfact hp
    have kpar : (s.cpu k).l "parent" = (s.cpu k).l "grp" := by cfact hp
    have ktj : (s.cpu k).l "tj" = (s.cpu k).l "th" := by cfact hp
    have hl1 : (s.cpu k).l "l" = 1 := (h.lock k).1 (by simp [lOn, hp])
    rw [h.ids k]
    refine leave_run (V := views s) (k := k) hst hl1 ?_ kth ?_ ?_ ?_ ?_ ktj ?_ ?_
    · simp [views, view, hp]
    · simp [views, view, hp]
    · simp [views, view, hp, kpg]
    · simp [views, view, hp]
    · simp [views, view, hp]
    · rw [kpar, kpg]
    · intro hp0 l' w hfr
      have f1 := hfr "p" (by decide)
      have f3 := hfr "th" (by decide)
      have f5 := hfr "bt" (by decide)
      refine ⟨?_, ?_⟩
      · simp [CpuOK, afterRel, secPc, upd_apply, f1, f3, kth, hp0]
      · simp [views, view, afterRel, hp, upd_apply, f1, f3, f5, h.ids k]
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · omega

theorem step_w7 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 288 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 308) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 288 .. 308 with hp
  · omega
  · -- 288: the ended thread's mark cleared
    have e : (views s k).tdead = (s.cpu k).l "th" := by simp [views, view, hp]
    have hx0 : (s.cpu k).l "th" ≠ 0 := by cfact hp
    have he := Env.dead (k := k) (g := s.g) (V := views s) (by rw [e]; exact hx0)
    rw [e] at he
    qstep hp
    refine Inv.out h k _ _ (by simp [secPc, hp]) (by simp [secPc]) rfl ?_
      (h.lock.frame k _ _ (by simp [Store.set_def]) (fun i => by simp [Store.set_def]) ?_)
      (env_of he ?_)
    · ok_pc hp
    · lock_pc hp
    · simp [views, view, hp, upd_apply]
  · freet_pc hp "th"
  · br_pc hp (.eq (.var "parent") (.sym "NULL" 0))
  · freep_pc hp "p"
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · br_pc hp (.eq (.var "op") (.lit 3))
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · self_pc hp
  · qstep hp; local_pc hp
  · cas_pc hp
  · br_pc hp (.eq (.var "old") (.sym "THREAD_NONE" 0))
  · -- 305: into the wait
    qstep hp
    into_pc hp
    intro hst
    have kth : (s.cpu k).l "th" ≠ 0 := by cfact hp
    have kpg : (s.cpu k).l "p" = (s.cpu k).l "grp" := by cfact hp
    have hl1 : (s.cpu k).l "l" = 1 := (h.lock k).1 (by simp [lOn, hp])
    rw [h.ids k]
    refine (wait_run (V := views s) (k := k) (b := 308) wait_emb
      (by decide) hst hl1 ?_ ?_ ?_ ?_ ?_)
    · simpa [views, view, hp] using kth
    · simp [views, view, hp]
    · simp [views, view, hp, kpg]
    · simp [views, view, hp]
    · intro l' w hfr
      show CpuOK (afterRel ⟨348, k, l'⟩ w) ∧ view (afterRel ⟨348, k, l'⟩ w) = _
      have f3 := hfr "th" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have f4 := hfr "grp" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have f5 := hfr "bt" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      refine ⟨?_, ?_⟩
      · simp [CpuOK, afterRel, secPc, upd_apply, f3, kth]
      · simp [views, view, afterRel, hp, upd_apply, f3, f4, f5, h.ids k]
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · omega

theorem step_w8 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 349 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 364) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 349 .. 364 with hp
  · omega
  · br_pc hp (.ne (.var "z") (.sym "NULL" 0))
  · freep_pc hp "z"
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · self_pc hp
  · qstep hp; local_pc hp
  · cas_pc hp
  · br_pc hp (.eq (.var "old") (.sym "THREAD_NONE" 0))
  · -- 361: into the lookup
    qstep hp
    into_pc hp
    intro hst
    have hl1 : (s.cpu k).l "l" = 1 := (h.lock k).1 (by simp [lOn, hp])
    rw [h.ids k]
    refine (find_run (V := views s) (k := k) (b := 364) find_emb
      (by decide) hst hl1 ?_)
    intro l' w hfr
    show CpuOK (afterRel ⟨374, k, l'⟩ w) ∧ view (afterRel ⟨374, k, l'⟩ w) = _
    have f3 := hfr "th" (by decide) (by decide) (by decide)
    have f4 := hfr "grp" (by decide) (by decide) (by decide)
    have f5 := hfr "bt" (by decide) (by decide) (by decide)
    refine ⟨?_, ?_⟩
    · simp [CpuOK, afterRel, secPc, upd_apply]
    · simp [views, view, afterRel, hp, upd_apply, f3, f4, f5, h.ids k]
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · omega

/-! ## The step theorem -/

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  by_cases hs : secPc (s.cpu k).pc
  · exact h.secStep k v hs
  · unfold secPc at hs
    by_cases h0 : (s.cpu k).pc < 32
    · exact step_w0 s k v h h0
    by_cases h1 : (s.cpu k).pc < 65
    · exact step_w1 s k v h (by omega) h1
    by_cases h2 : (s.cpu k).pc < 90
    · exact step_w2 s k v h (by omega) h2
    by_cases h2b : (s.cpu k).pc < 111
    · exact step_w2b s k v h (by omega) h2b
    by_cases h3 : (s.cpu k).pc < 144
    · exact step_w3 s k v h (by omega) h3
    by_cases h4 : (s.cpu k).pc < 174
    · exact step_w4 s k v h (by omega) h4
    by_cases h5 : (s.cpu k).pc < 190
    · exact step_w5 s k v h (by omega) h5
    by_cases h6 : (s.cpu k).pc < 212
    · exact step_w6 s k v h (by omega) h6
    by_cases h7 : (s.cpu k).pc < 308
    · exact step_w7 s k v h (by omega) h7
    by_cases h8 : (s.cpu k).pc < 364
    · exact step_w8 s k v h (by omega) h8
    by_cases h9 : (s.cpu k).pc = 375
    · have hp := h9
      qstep hp; local_pc hp
    · have hnone : prog[(s.cpu k).pc]? = none := List.getElem?_eq_none (by rw [prog_len]; omega)
      simp only [step, hnone]; exact h

theorem inv_init (n : Nat) : Inv (init n) where
  ids := fun _ => rfl
  lock := fun c => by simp [init, LockCpu, lOn, meOn, selfOn, holds, secPc]
  cpus := fun c => by simp [init, CpuOK, secPc]
  run := fun k hb => by simp [init, secPc] at hb
  quiet := fun _ => by
    refine ⟨⟨[], TreeOK.init _ fun c => by simp [views, view, init]⟩, fun c _ => rfl, fun c c' hc hc' => ?_⟩
    simp [views, view, init] at hc hc'
    exact Fin.ext (hc.trans hc'.symm)

theorem inv_reach {s : Sys n} (h : Reach prog (init n) s) : Inv s :=
  Reach.inv (inv_init n) (fun s k v hs => inv_step s k v hs) h

/-- info: 'Proc.Tree.inv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inv_reach

/-! ## The theorems

Of every state reached from zeroed memory by any number of CPUs
running the program of proc/proc_tree.lean, under sequential
consistency, the callers holding proc_lock around each function (the
program's shape), the kernel starting init once on CPU 0 before any
thread exists, and a thread leaving only the group it is in. -/

/-- No two CPUs are inside sections of proc_lock. -/
theorem lock_exclusive {s : Sys n} (h : Reach prog (init n) s) {i j : Fin n} (hij : i ≠ j)
    (hi : secPc (s.cpu i).pc) (hj : secPc (s.cpu j).pc) : False :=
  (inv_reach h).lock.mutex (inv_reach h).ids hij (sec_holds hi) (sec_holds hj)

/-- With no CPU inside a section, everything is in order: the table,
the tree, the groups' threads, the records in hand (`TreeOK`), and
the boot (`BootOK`). -/
theorem tree_ok {s : Sys n} (h : Reach prog (init n) s) (hq : ∀ k, ¬ secPc (s.cpu k).pc) :
    Stable s.g (views s) :=
  (inv_reach h).quiet hq

/-- A CPU inside a section reaches its release alone, by guarded
instructions, with everything in order there under the view it has
after it. -/
theorem run_ends {s : Sys n} (h : Reach prog (init n) s) (k : Fin n) (hk : secPc (s.cpu k).pc) :
    ∃ m, Wp prog (G (views s) k) m (s.g, s.cpu k) (Post (views s) k) :=
  Exists.imp (fun _ hm => hm.2) ((inv_reach h).run k hk)

/-- The section bound: a CPU inside a section is at most `BODY_MAX`
of its own steps from its release. -/
theorem run_bounded {s : Sys n} (h : Reach prog (init n) s) (k : Fin n)
    (hk : secPc (s.cpu k).pc) :
    ∃ m, m ≤ BODY_MAX ∧ Wp prog (G (views s) k) m (s.g, s.cpu k) (fun s' => relPc s'.2.pc) := by
  obtain ⟨m, hm, hw⟩ := (inv_reach h).run k hk
  exact ⟨m, hm, Wp.mono (fun _ hp => hp.1) hw⟩

/-- Pids are unique among the records on the table, live and zombie. -/
theorem pids_unique {s : Sys n} (h : Reach prog (init n) s) (hq : ∀ k, ¬ secPc (s.cpu k).pc) :
    ∃ T, Chain (Table.Nal s.g) (s.g "all" 0) T ∧ T.Nodup ∧
      ∀ p q, p ∈ T → q ∈ T → s.g "pid" p = s.g "pid" q → p = q := by
  obtain ⟨⟨T, hT⟩, -⟩ := tree_ok h hq
  exact ⟨T, hT.tab.ch, hT.tab.nd, hT.tab.pidinj⟩

/-- The parentage tree: a record with a parent has it on the table,
live and of a lower pid; a zombie has a parent to reap it; and a
record's list of children is exactly the records that name it. -/
theorem parentage {s : Sys n} (h : Reach prog (init n) s) (hq : ∀ k, ¬ secPc (s.cpu k).pc) :
    ∃ T, Chain (Table.Nal s.g) (s.g "all" 0) T ∧
      (∀ c, c ∈ T → s.g "par" c ≠ 0 → s.g "par" c ∈ T ∧ s.g "st" (s.g "par" c) = 1 ∧
        s.g "pid" (s.g "par" c) < s.g "pid" c) ∧
      (∀ z, z ∈ T → s.g "st" z = 2 → s.g "par" z ≠ 0) ∧
      (∀ p, p ∈ T → ∃ K, Chain (Lnk s.g "sib") (s.g "kids" p) K ∧ K.Nodup ∧
        ∀ c, c ∈ K ↔ (c ∈ T ∧ s.g "par" c = p)) := by
  obtain ⟨⟨T, hT⟩, -⟩ := tree_ok h hq
  exact ⟨T, hT.tab.ch, hT.fam.par, hT.fam.zpar, hT.fam.kids⟩

/-- A group's threads: its list is exactly the threads created in it
that are marked and that the CPU running them has not taken off; its
count is the list's length plus the creators that have counted a
thread and not yet listed it; and it is live exactly while the count
is not 0. -/
theorem group_threads {s : Sys n} (h : Reach prog (init n) s) (hq : ∀ k, ¬ secPc (s.cpu k).pc) :
    ∃ T, Chain (Table.Nal s.g) (s.g "all" 0) T ∧
      ∀ p, p ∈ T →
        (∃ L, Chain (Lnk s.g "gnext") (s.g "thr" p) L ∧ L.Nodup ∧
          (∀ m, m ∈ L ↔ (Alive s.g (views s) m ∧ s.g "tgrp" m = p)) ∧
          s.g "nthr" p = L.length + owing (views s) p) ∧
        (s.g "st" p = 1 ↔ s.g "nthr" p ≠ 0) := by
  obtain ⟨⟨T, hT⟩, -⟩ := tree_ok h hq
  exact ⟨T, hT.tab.ch, fun p hp => ⟨hT.thr.thr p hp, hT.thr.live p hp⟩⟩

/-- A group record in a CPU's hand, from the allocation to the entry
or from the removal to the free, is allocated, off the table, and no
other CPU's: a zombie is reaped once and a record freed once. -/
theorem hand_exclusive {s : Sys n} (h : Reach prog (init n) s) (hq : ∀ k, ¬ secPc (s.cpu k).pc) :
    ∃ T, Chain (Table.Nal s.g) (s.g "all" 0) T ∧
      (∀ c, (view (s.cpu c)).hand ≠ 0 →
        (view (s.cpu c)).hand ∉ T ∧ s.g "used" (view (s.cpu c)).hand = 1) ∧
      ∀ c c', (view (s.cpu c)).hand = (view (s.cpu c')).hand → (view (s.cpu c)).hand ≠ 0 → c = c' := by
  obtain ⟨⟨T, hT⟩, -⟩ := tree_ok h hq
  exact ⟨T, hT.tab.ch, fun c hc => ⟨hT.hand.off c hc, hT.hand.hused c hc⟩, hT.hand.hinj⟩

/-- info: 'Proc.Tree.tree_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tree_ok

/-- info: 'Proc.Tree.run_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_ends

/-- info: 'Proc.Tree.run_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_bounded

end Proc.Tree
