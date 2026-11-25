-- Copyright 2026 Pebblebed Management Company, LLC.
import files.calls_vn_tab
import model.Erase

/-!
# files/calls_vn_sim.lean

The simulation of files/calls_vn.lean's joined program onto
files/vnode.lean's, and what it gives (PLAN.md, grains c22 and c23;
files/calls_fdg_sim.lean is the descriptor side's, and this is its
construction): every state the joined program reaches, on any number
of CPUs, is related to a state vnode.lean's program reaches (`joined`:
the same counts, file words and mount words, each CPU at the mapped
place with the same values of vnode.lean's locals), so that module's
invariant holds of it (`joined_inv`) and its theorems are read of a
CPU inside a call.

## The steps

files/calls_vn_tab.lean's check says of each instruction of the
joined program that it is a stutter, a match, or a named place. A
stutter and a match are model/Sim.lean's `stutter_rel` and
`match_rel`. The named places, where vnode.lean's program takes steps
this text has not, each a run of that program's instructions that
leave memory alone (`lrun`):

* `glue_go`: at a call's ghost `op = j`, the choice of operation `j`
  and the walk down the chain of tests to it (`go_run`);
* `glue_pick`: at the ghost `lk = 0`, the choice of which lookup;
* `glue_noStart`: after a lookup from no start, the test for a start
  to put, which finds none: the start is the hand (vnode.lean's
  `lsHv`, read across the relation) and the hand is empty there
  (`hand_empty`, a fact of the joined text: those places are entered
  only by an arm's test that it is).

## What is proved

Of every state the joined program reaches, any number of CPUs,
sequentially consistent, and under x86-TSO as stated (`calls_tso`
and the `_tso` forms: the program's only plain stores are
sys_getcwd's two to the caller's word `len`, which no instruction
loads or exchanges, `prog_dead`, and model/Erase.lean's `ReachT_dead`
carries every theorem that does not read that word):

* `joined`, `joined_inv`;
* `vnode_count`: a vnode's count is the references kept elsewhere,
  the files' words and the mounts' words naming it, and the
  references the CPUs hold, a CPU inside a call holding what
  vnode.lean's program holds at the place it is mapped to;
  `file_count`, the same of a file's;
* `freed_unnamed`: at count zero nothing names the vnode and no CPU
  holds it, inside a call or out;
* `use_live`: at each use of a vnode by a call (vn_stat, vn_access,
  vn_readlink), the vnode used is not NULL, is the one reference the
  CPU's hand holds, and its count is at least one: it is not released
  under the call;
* `path_live`: at sys_getcwd's use (`vfs_path_of`), the vnode used
  is the hand's, the one reference the CPU holds, and where it is a
  vnode its count is at least one. The model's `fscontext_cwd` may
  answer none (`cwdL`: the test's choice finds none kept), where the
  C always finds one (files/fscontext.lean, `never_null`), so "not
  NULL" is not claimed here as it is of the other uses.

## What is assumed

What files/calls_vn.lean's header says of the bodies given to the
calls: vfs.c's vfs_lookup is `Vn.lkHead` (read, trusted C), fd_file
is a descriptor's reference seen as vnode.lean sees one, and the
tests and the uses touch no count (the prims headers' contracts).
-/

set_option warningAsError true

namespace Files.CallsVn
open Model Files.Vn

variable {n : Nat}

/-! ## Runs of vnode.lean's program that leave memory alone

(files/calls_fdg_sim.lean's `lrun`, written again so that this side
builds without the descriptor table's family.) -/

/-- An instruction that reads and writes its CPU's locals only. -/
def isLoc : Instr → Bool
  | .assign .. | .choose .. | .br .. | .jmp _ => true
  | _ => false

/-- The state with CPU `k` replaced. -/
def setCpu (s : Sys n) (k : Fin n) (c : Cpu) : Sys n := { s with cpu := upd s.cpu k c }

theorem setCpu_self (s : Sys n) (k : Fin n) : setCpu s k (s.cpu k) = s := by
  simp [setCpu, upd_eq_self]

/-- A CPU run alone through instructions that leave memory alone. -/
def lrun (P : List Instr) (g : Store) : Cpu → List Nat → Option Cpu
  | c, [] => some c
  | c, v :: vs =>
      match P[c.pc]? with
      | some ins => if isLoc ins then lrun P g (execInstr g c v ins).2 vs else none
      | none => none

theorem stepsK_lrun {P : List Instr} (s : Sys n) (k : Fin n) :
    ∀ (vs : List Nat) (c c' : Cpu), lrun P s.g c vs = some c' →
      stepsK P k (setCpu s k c) vs = setCpu s k c' := by
  intro vs
  induction vs with
  | nil => intro c c' h; simp only [lrun, Option.some.injEq] at h; subst h; rfl
  | cons v vs ih =>
    intro c c' h
    simp only [lrun] at h
    cases hins : P[c.pc]? with
    | none => simp [hins] at h
    | some ins =>
      simp only [hins] at h
      by_cases hl : isLoc ins = true
      · simp only [hl, ite_true] at h
        rw [stepsK_cons]
        have e : step P (setCpu s k c) k v = setCpu s k (execInstr s.g c v ins).2 := by
          have hins' : P[((setCpu s k c).cpu k).pc]? = some ins := by simpa [setCpu] using hins
          have hpl : ins.plain = true := by cases ins <;> simp_all [isLoc, Instr.plain]
          rw [step_plain hins' hpl]
          have hg : (execInstr s.g c v ins).1 = s.g := by
            cases ins <;> simp_all [isLoc, execInstr]
          refine Sys.ext' ?_ ?_ rfl
          · simpa [setCpu] using hg
          · simp [setCpu, upd_twice]
        rw [e]; exact ih _ _ h
      · simp [hl] at h

theorem stepsK_lrun' {P : List Instr} (a : Sys n) (k : Fin n) {vs : List Nat} {c' : Cpu}
    (h : lrun P a.g (a.cpu k) vs = some c') : stepsK P k a vs = setCpu a k c' := by
  have := stepsK_lrun a k vs _ _ h
  rwa [setCpu_self] at this

/-- The relation after a step of each program that changes its CPU
`k` alone among the CPUs. -/
theorem rel_set {c a : Sys n} {k : Fin n} (he : m.absS c = m.projS a) {cc ac : Cpu} {g' : Store}
    (hg : m.store g' = m.store c.g) (hcpu : m.abs cc = m.proj ac) :
    m.absS { c with g := g', cpu := upd c.cpu k cc } = m.projS (setCpu a k ac) := by
  refine Sys.ext' ?_ ?_ ?_
  · show m.store g' = m.store a.g
    rw [hg]; exact rel_g m he
  · funext j
    by_cases hj : j = k
    · subst hj; simp [RMap.absS, RMap.projS, setCpu, hcpu]
    · simpa [RMap.absS, RMap.projS, setCpu, hj] using rel_cpu m he j
  · funext t; exact rel_ctx m he t

/-! ## A fact of the joined text: the empty hand -/

theorem exec_keeps_local {x : String} {ins : Instr} (h : writesL x ins = false) (g : Store)
    (c : Cpu) (v : Nat) : (execInstr g c v ins).2.l x = c.l x := by
  cases ins <;> simp_all [writesL, execInstr, upd_apply] <;> (intro e; exact absurd e.symm h)

theorem inHandless0 : inHandless 0 = false := by decide +kernel

/-- At the places `handless` the CPU's vnode hand is empty: they are
entered only by an arm's test that it is, and no instruction among
them assigns it. Among them: every `*start = NULL` of start_dir,
every lookup from no start to its end. -/
theorem hand_empty {s : Sys n} (h : Reach progL (init n) s) (i : Fin n)
    (hp : inHandless (s.cpu i).pc = true) : (s.cpu i).l "hv" = 0 := by
  induction h with
  | refl => rw [show ((init n).cpu i).pc = 0 from rfl, inHandless0] at hp; cases hp
  | @next s0 k v _ ih =>
    by_cases hik : i = k
    · subst hik
      cases hins : progL[(s0.cpu i).pc]? with
      | none => rw [step_none hins] at hp ⊢; exact ih hp
      | some ins =>
        have hlt := (List.getElem?_eq_some_iff.1 hins).1
        rw [progL_length] at hlt
        have hok := hand_chunk_all _ hlt
        unfold handAt at hok
        simp only [hins, handOK, Bool.and_eq_true, List.all_eq_true] at hok
        obtain ⟨hpl, hsucc⟩ := hok
        rw [step_plain hins hpl] at hp ⊢
        simp only [upd_same] at hp ⊢
        have hq := hsucc _ (exec_pc_succs s0.g (s0.cpu i) v hpl)
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hq
        rcases hq with (hno | ⟨hin, hw⟩) | he
        · rw [hno] at hp; cases hp
        · rw [exec_keeps_local hw]; exact ih hin
        · cases ins with
          | br cd t =>
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at he
            obtain ⟨⟨rfl, hq1⟩, hne⟩ := he
            simp only [execInstr] at hq1 ⊢
            by_cases hcd : armTest.eval (s0.cpu i) = true
            · simp only [armTest, Cond.eval, Expr.eval, Bool.and_eq_true, beq_iff_eq] at hcd
              exact hcd.1
            · simp only [hcd] at hq1; exact absurd hq1 hne
          | _ => simp at he
    · rw [step_cpu_other _ _ _ _ _ hik] at hp ⊢; exact ih hp

/-! ## vnode.lean's instructions on the runs -/

theorem a1 : Vn.progL[1]? = some (.choose "op" (.lit 15)) := by decide +kernel
theorem a2 : Vn.progL[2]? = some (.br (.eq (.var "op") (.lit 0)) 12) := by decide +kernel
theorem a12 : Vn.progL[12]? = some (.br (.eq (.var "op") (.lit 1)) 19) := by decide +kernel
theorem a19 : Vn.progL[19]? = some (.br (.eq (.var "op") (.lit 2)) 32) := by decide +kernel
theorem a32 : Vn.progL[32]? = some (.br (.eq (.var "op") (.lit 3)) 47) := by decide +kernel
theorem a47 : Vn.progL[47]? = some (.br (.eq (.var "op") (.lit 4)) 95) := by decide +kernel
theorem a95 : Vn.progL[95]? = some (.br (.eq (.var "op") (.lit 5)) 108) := by decide +kernel
theorem a108 : Vn.progL[108]? = some (.br (.eq (.var "op") (.lit 6)) 115) := by decide +kernel
theorem a115 : Vn.progL[115]? = some (.br (.eq (.var "op") (.lit 7)) 128) := by decide +kernel
theorem a128 : Vn.progL[128]? = some (.br (.eq (.var "op") (.lit 8)) 157) := by decide +kernel
theorem a157 : Vn.progL[157]? = some (.br (.eq (.var "op") (.lit 9)) 167) := by decide +kernel
theorem a167 : Vn.progL[167]? = some (.br (.eq (.var "op") (.lit 10)) 212) := by decide +kernel
theorem a212 : Vn.progL[212]? = some (.br (.eq (.var "op") (.lit 11)) 222) := by decide +kernel
theorem a222 : Vn.progL[222]? = some (.br (.eq (.var "op") (.lit 12)) 232) := by decide +kernel
theorem a232 : Vn.progL[232]? = some (.br (.eq (.var "op") (.lit 13)) 541) := by decide +kernel
theorem a234 : Vn.progL[234]? = some (.choose "lk" (.lit 2)) := by decide +kernel
theorem a424 : Vn.progL[524]? = some (.br (.ne (.var "ls") (.sym "NULL" 0)) 537) := by
  decide +kernel

theorem keep_op : m.keepL "op" = true := by decide
theorem keep_lk : m.keepL "lk" = true := by decide
theorem keep_hv : m.keepL "hv" = true := by decide
theorem keep_hf : m.keepL "hf" = true := by decide
theorem keep_ls : m.keepL "ls" = true := by decide
theorem drop_t : m.keepL "t_" = false := by decide

/-- From its `choose` of the operation, vnode.lean's program chooses
`j` and walks its chain of tests to where that operation begins. -/
theorem go_run (g : Store) (c0 : Cpu) (hp : c0.pc = 1) (j : Nat) (hj : j < 15) :
    ∃ vs, lrun Vn.progL g c0 vs = some { pc := goPc.getD j 0, id := c0.id, l := upd c0.l "op" j } := by
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨
      j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[0, 0], by simp [lrun, hp, a1, a2, isLoc, execInstr, Expr.eval, Cond.eval, goPc]⟩
  · exact ⟨[1, 0, 0], by simp [lrun, hp, a1, a2, a12, isLoc, execInstr, Expr.eval, Cond.eval, goPc]⟩
  · exact ⟨[2, 0, 0, 0], by
      simp [lrun, hp, a1, a2, a12, a19, isLoc, execInstr, Expr.eval, Cond.eval, goPc]⟩
  · exact ⟨[3, 0, 0, 0, 0], by
      simp [lrun, hp, a1, a2, a12, a19, a32, isLoc, execInstr, Expr.eval, Cond.eval, goPc]⟩
  · exact ⟨[4, 0, 0, 0, 0, 0], by
      simp [lrun, hp, a1, a2, a12, a19, a32, a47, isLoc, execInstr, Expr.eval, Cond.eval, goPc]⟩
  · exact ⟨[5, 0, 0, 0, 0, 0, 0], by
      simp [lrun, hp, a1, a2, a12, a19, a32, a47, a95, isLoc, execInstr, Expr.eval, Cond.eval, goPc]⟩
  · exact ⟨[6, 0, 0, 0, 0, 0, 0, 0], by
      simp [lrun, hp, a1, a2, a12, a19, a32, a47, a95, a108, isLoc, execInstr, Expr.eval, Cond.eval,
        goPc]⟩
  · exact ⟨[7, 0, 0, 0, 0, 0, 0, 0, 0], by
      simp [lrun, hp, a1, a2, a12, a19, a32, a47, a95, a108, a115, isLoc, execInstr, Expr.eval,
        Cond.eval, goPc]⟩
  · exact ⟨[8, 0, 0, 0, 0, 0, 0, 0, 0, 0], by
      simp [lrun, hp, a1, a2, a12, a19, a32, a47, a95, a108, a115, a128, isLoc, execInstr, Expr.eval,
        Cond.eval, goPc]⟩
  · exact ⟨[9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], by
      simp [lrun, hp, a1, a2, a12, a19, a32, a47, a95, a108, a115, a128, a157, isLoc, execInstr,
        Expr.eval, Cond.eval, goPc]⟩
  · exact ⟨[10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], by
      simp [lrun, hp, a1, a2, a12, a19, a32, a47, a95, a108, a115, a128, a157, a167, isLoc, execInstr,
        Expr.eval, Cond.eval, goPc]⟩
  · exact ⟨[11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], by
      simp [lrun, hp, a1, a2, a12, a19, a32, a47, a95, a108, a115, a128, a157, a167, a212, isLoc,
        execInstr, Expr.eval, Cond.eval, goPc]⟩
  · exact ⟨[12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], by
      simp [lrun, hp, a1, a2, a12, a19, a32, a47, a95, a108, a115, a128, a157, a167, a212, a222, isLoc,
        execInstr, Expr.eval, Cond.eval, goPc]⟩
  · exact ⟨[13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], by
      simp [lrun, hp, a1, a2, a12, a19, a32, a47, a95, a108, a115, a128, a157, a167, a212, a222, a232,
        isLoc, execInstr, Expr.eval, Cond.eval, goPc]⟩
  · exact ⟨[14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], by
      simp [lrun, hp, a1, a2, a12, a19, a32, a47, a95, a108, a115, a128, a157, a167, a212, a222, a232,
        isLoc, execInstr, Expr.eval, Cond.eval, goPc]⟩

/-! ## The named places -/

/-- At a call's ghost `op = j`: vnode.lean's program chooses that
operation and walks its chain of tests. -/
theorem glue_go {c a : Sys n} {k : Fin n} {v j : Nat} (he : m.absS c = m.projS a)
    (hins : progL[(c.cpu k).pc]? = some (.assign "op" (.lit j)))
    (hφ : m.φ (c.cpu k).pc = 1) (hj : j < 15) (hφ1 : m.φ ((c.cpu k).pc + 1) = goPc.getD j 0) :
    ∃ vs, m.absS (step progL c k v) = m.projS (stepsK Vn.progL k a vs) := by
  have hpa : (a.cpu k).pc = 1 := by rw [rel_pc m he k]; exact hφ
  obtain ⟨vs, hrun⟩ := go_run a.g (a.cpu k) hpa j hj
  refine ⟨vs, ?_⟩
  rw [stepsK_lrun' a k hrun, step_plain hins rfl]
  refine rel_set he rfl (Cpu.ext' ?_ ?_ ?_)
  · simp only [RMap.abs, RMap.proj, execInstr]; exact hφ1
  · exact (rel_id m he k).symm
  · simp only [RMap.abs, RMap.proj, execInstr, Expr.eval]
    rw [m.locals_upd_kept keep_op, m.locals_upd_kept keep_op, rel_locals m he k]

/-- At the ghost `lk = 0`: vnode.lean's program chooses that lookup. -/
theorem glue_pick {c a : Sys n} {k : Fin n} {v : Nat} (he : m.absS c = m.projS a)
    (hins : progL[(c.cpu k).pc]? = some (.assign "lk" (.lit 0)))
    (hφ : m.φ (c.cpu k).pc = 234) (hφ1 : m.φ ((c.cpu k).pc + 1) = 235) :
    ∃ vs, m.absS (step progL c k v) = m.projS (stepsK Vn.progL k a vs) := by
  have hpa : (a.cpu k).pc = 234 := by rw [rel_pc m he k]; exact hφ
  have hrun : lrun Vn.progL a.g (a.cpu k) [0] =
      some { pc := 235, id := (a.cpu k).id, l := upd (a.cpu k).l "lk" 0 } := by
    simp [lrun, hpa, a234, isLoc, execInstr, Expr.eval]
  refine ⟨[0], ?_⟩
  rw [stepsK_lrun' a k hrun, step_plain hins rfl]
  refine rel_set he rfl (Cpu.ext' ?_ ?_ ?_)
  · simp only [RMap.abs, RMap.proj, execInstr]; exact hφ1
  · exact (rel_id m he k).symm
  · simp only [RMap.abs, RMap.proj, execInstr, Expr.eval]
    rw [m.locals_upd_kept keep_lk, m.locals_upd_kept keep_lk, rel_locals m he k]

/-- After a lookup from no start: vnode.lean's program tests for a
start to put and finds none, the start being its hand (`lsHv`) and
the hand empty (`hand_empty`). -/
theorem glue_noStart {c a : Sys n} {k : Fin n} {v : Nat} (he : m.absS c = m.projS a)
    (hI : LocOK (a.cpu k)) (hhv : (c.cpu k).l "hv" = 0)
    (hins : progL[(c.cpu k).pc]? = some (.assign "t_" (.lit 0)))
    (hφ : m.φ (c.cpu k).pc = 524) (hφ1 : m.φ ((c.cpu k).pc + 1) = 537) :
    ∃ vs, m.absS (step progL c k v) = m.projS (stepsK Vn.progL k a vs) := by
  have hpa : (a.cpu k).pc = 524 := by rw [rel_pc m he k]; exact hφ
  have hls : (a.cpu k).l "ls" = 0 := by
    rw [hI.lsHv (by omega), rel_local m he k keep_hv]; exact hhv
  have hrun : lrun Vn.progL a.g (a.cpu k) [0] =
      some { pc := 537, id := (a.cpu k).id, l := (a.cpu k).l } := by
    simp [lrun, hpa, a424, isLoc, execInstr, Expr.eval, Cond.eval, hls]
  refine ⟨[0], ?_⟩
  rw [stepsK_lrun' a k hrun, step_plain hins rfl]
  refine rel_set he rfl (Cpu.ext' ?_ ?_ ?_)
  · simp only [RMap.abs, RMap.proj, execInstr]; exact hφ1
  · exact (rel_id m he k).symm
  · simp only [RMap.abs, RMap.proj, execInstr]
    rw [m.locals_upd_unkept drop_t]; exact (rel_locals m he k).symm

/-- What a named place is. -/
theorem namedOK_spec {p : Nat} {ins : Instr} (h : namedOK m p ins = true) :
    (∃ j, ins = .assign "op" (.lit j) ∧ m.φ p = 1 ∧ j < 15 ∧ m.φ (p + 1) = goPc.getD j 0) ∨
    (ins = .assign "lk" (.lit 0) ∧ m.φ p = 234 ∧ m.φ (p + 1) = 235) ∨
    (ins = .assign "t_" (.lit 0) ∧ m.φ p = 524 ∧ m.φ (p + 1) = 537) := by
  unfold namedOK at h
  split at h
  · rename_i x j
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with (⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ | ⟨⟨⟨rfl, rfl⟩, h2⟩, h3⟩) | ⟨⟨⟨rfl, rfl⟩, h2⟩, h3⟩
    · exact Or.inl ⟨j, rfl, h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨rfl, h2, h3⟩)
    · exact Or.inr (Or.inr ⟨rfl, h2, h3⟩)
  · cases h

/-- A place where the test's program tests for a start it was not
handed is among the empty-hand places. -/
theorem noStart_hand {p : Nat} (h : progL[p]? = some (.assign "t_" (.lit 0))) :
    inHandless p = true := by
  have := seqAll_get noStart_handless h
  simpa [nsOK] using this

/-! ## The simulation -/

theorem sim_step (c a : Sys n) (k : Fin n) (v : Nat) (hc : Reach progL (init n) c)
    (ha : Reach Vn.progL (init n) a) (he : m.absS c = m.projS a) :
    ∃ a', Reach Vn.progL (init n) a' ∧ m.absS (step progL c k v) = m.projS a' := by
  cases hins : progL[(c.cpu k).pc]? with
  | none => exact ⟨a, ha, by rw [step_none hins]; exact he⟩
  | some ins =>
    have hlt : (c.cpu k).pc < progN := by
      have := (List.getElem?_eq_some_iff.1 hins).1
      rw [progL_length] at this; exact this
    have hcl := cls_chunk_all _ hlt
    unfold cls at hcl
    simp only [hins, insOK, Bool.or_eq_true] at hcl
    rcases hcl with (hs | hm) | hn
    · exact ⟨a, ha, stutter_rel m he hins hs⟩
    · obtain ⟨insA, hA, hk⟩ := matchOK_abs hm
      rw [← rel_pc m he k] at hA
      exact ⟨step Vn.progL a k v, Reach.next k v ha, match_rel m he hins hm hA hk⟩
    · rcases namedOK_spec hn with ⟨j, rfl, hφ, hj, hφ1⟩ | ⟨rfl, hφ, hφ1⟩ | ⟨rfl, hφ, hφ1⟩
      · obtain ⟨vs, h⟩ := glue_go (v := v) he hins hφ hj hφ1
        exact ⟨_, ha.stepsK k vs, h⟩
      · obtain ⟨vs, h⟩ := glue_pick (v := v) he hins hφ hφ1
        exact ⟨_, ha.stepsK k vs, h⟩
      · have hI : Inv a := inv_reach (by rw [Vn.prog_eq]; exact ha)
        obtain ⟨vs, h⟩ := glue_noStart (v := v) he (hI.loc k) (hand_empty hc k (noStart_hand hins))
          hins hφ hφ1
        exact ⟨_, ha.stepsK k vs, h⟩

theorem init_rel : m.absS (init n) = m.projS (init n) := by
  have h0 : m.φ 0 = 0 := by decide +kernel
  refine Sys.ext' rfl ?_ ?_
  · funext i; simp [RMap.absS, RMap.projS, RMap.abs, RMap.proj, init, h0]
  · funext t; simp [RMap.absS, RMap.projS, RMap.absT, RMap.projT, init, h0]

/-- **Every state the joined program reaches is, through the map, a
state vnode.lean's program reaches.** -/
theorem joined {s : Sys n} (h : Reach prog (init n) s) :
    ∃ a, Reach Vn.prog (init n) a ∧ m.absS s = m.projS a := by
  rw [prog_eq] at h
  rw [Vn.prog_eq]
  exact sim_reach (Rel := fun c a => m.absS c = m.projS a) init_rel
    (fun c a k v hc ha he => sim_step c a k v hc ha he) h

/-! ## The vnode count's invariant, of the joined state -/

/-- vnode.lean's invariant holds of the related state, which has the
joined state's words and, of each CPU, its place through the map and
its values of vnode.lean's locals. -/
theorem joined_inv {s : Sys n} (h : Reach prog (init n) s) :
    ∃ a, Inv a ∧ (∀ w i, m.keepW w = true → s.g w i = a.g w i) ∧
      ∀ c, m.abs (s.cpu c) = m.proj (a.cpu c) := by
  obtain ⟨a, hr, he⟩ := joined h
  exact ⟨a, inv_reach hr, fun w i hw => (rel_word m he hw i).symm, fun c => rel_cpu m he c⟩

/-- The roles read kept locals only. -/
theorem heldV_proj (c : Cpu) : heldV (m.proj c) = heldV c := rfl
theorem heldF_proj (c : Cpu) : heldF (m.proj c) = heldF c := rfl

theorem cpuSum_abs {f : Cpu → Nat} {cpu cpu' : Fin n → Cpu} (g : Cpu → Cpu)
    (e : ∀ c, f (g (cpu c)) = f (cpu' c)) : cpuSum cpu (fun c => f (g c)) = cpuSum cpu' f := by
  unfold cpuSum; congr 1; exact List.map_congr_left (fun c _ => e c)

/-- **The vnode count covers a CPU inside a call**: a vnode's count is
the references kept elsewhere, the files' words and the mounts' words
naming it, and the references the CPUs hold, a CPU of the joined
program holding what vnode.lean's program holds at the place it is
mapped to. -/
theorem vnode_count {s : Sys n} (h : Reach prog (init n) s) (x : Nat) (hx : 1 ≤ x) :
    s.g "vcnt" x =
      s.g "ext" x + countBelow s.g "fv" x FB + countBelow s.g "mroot" x MB +
        countBelow s.g "mcov" x MB + cpuSum s.cpu (fun c => (heldV (m.abs c)).count x) := by
  obtain ⟨a, hi, hw, hc⟩ := joined_inv h
  rw [hw "vcnt" x rfl, hw "ext" x rfl, countBelow_congr FB (fun j _ => hw "fv" j rfl),
    countBelow_congr MB (fun j _ => hw "mroot" j rfl), countBelow_congr MB (fun j _ => hw "mcov" j rfl),
    hi.vcount x hx,
    cpuSum_abs (f := fun c => (heldV c).count x) (cpu' := a.cpu) m.abs
      (fun c => by simp only [hc c, heldV_proj])]

/-- A file's count likewise: the descriptors' references and what
the CPUs hold. -/
theorem file_count {s : Sys n} (h : Reach prog (init n) s) (t : Nat) (ht : 1 ≤ t) :
    s.g "frefs" t = s.g "fext" t + cpuSum s.cpu (fun c => (heldF (m.abs c)).count t) := by
  obtain ⟨a, hi, hw, hc⟩ := joined_inv h
  rw [hw "frefs" t rfl, hw "fext" t rfl, hi.fcount t ht,
    cpuSum_abs (f := fun c => (heldF c).count t) (cpu' := a.cpu) m.abs
      (fun c => by simp only [hc c, heldF_proj])]

/-- A vnode is released exactly when the last reference goes: at
count zero nothing keeps one elsewhere, no file's word and no
mount's names it, and no CPU holds it, inside a call or out. -/
theorem freed_unnamed {s : Sys n} (h : Reach prog (init n) s) (x : Nat) (hx : 1 ≤ x)
    (hz : s.g "vcnt" x = 0) :
    s.g "ext" x = 0 ∧ (∀ f, f < FB → s.g "fv" f ≠ x) ∧
    (∀ j, j < MB → s.g "mroot" j ≠ x ∧ s.g "mcov" j ≠ x) ∧ ∀ c, x ∉ heldV (m.abs (s.cpu c)) := by
  have e := vnode_count h x hx
  refine ⟨by omega, fun f hf hs => ?_, fun j hj => ⟨fun hs => ?_, fun hs => ?_⟩, fun c hm => ?_⟩
  · have := countBelow_pos s.g "fv" x FB f hf hs; omega
  · have := countBelow_pos s.g "mroot" x MB j hj hs; omega
  · have := countBelow_pos s.g "mcov" x MB j hj hs; omega
  · have h1 := cpuSum_ge s.cpu (fun c => (heldV (m.abs c)).count x) c
    have h2 : 1 ≤ (heldV (m.abs (s.cpu c))).count x := count_pos_of_mem hm
    omega

/-- A reference a CPU of the joined program holds, at the place it
is mapped to, is counted: the vnode is not released. -/
theorem held_live {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) {y : Nat} (hy : y ≠ 0)
    (hm : y ∈ heldV (m.abs (s.cpu c))) : 1 ≤ s.g "vcnt" y := by
  have e := vnode_count h y (by omega)
  have h1 := cpuSum_ge s.cpu (fun c => (heldV (m.abs c)).count y) c
  have h2 : 1 ≤ (heldV (m.abs (s.cpu c))).count y := count_pos_of_mem hm
  omega

/-! ## A vnode a call is using

Two facts of the joined text, each of a set of places from how the
text enters them (files/calls_fdg_sim.lean's `region_gen`, written
again), and what they give at a use. -/

/-- A fact `Q` of the locals `xs` at the places `R`: they are entered
only by an edge `E` admits, which makes it true, or from inside by an
instruction that assigns none of `xs`. -/
theorem region_gen {P : List Instr} {R : Nat → Bool} {xs : List String}
    {E : Nat → Instr → Nat → Bool} {Q : Cpu → Prop} {Ok : Cpu → Prop}
    (hok : ∀ p ins, P[p]? = some ins → regOK R xs E p ins = true)
    (hOk : ∀ s : Sys n, Reach P (init n) s → ∀ k, Ok (s.cpu k))
    (hinit : ∀ i, R ((init n).cpu i).pc = true → Q ((init n).cpu i))
    (hQ : ∀ c c' : Cpu, (∀ x ∈ xs, c'.l x = c.l x) → Q c → Q c')
    (hE : ∀ (g : Store) (c : Cpu) (v : Nat) (ins : Instr), Ok c → P[c.pc]? = some ins →
      E c.pc ins (execInstr g c v ins).2.pc = true → Q (execInstr g c v ins).2)
    {s : Sys n} (h : Reach P (init n) s) : ∀ i, R (s.cpu i).pc = true → Q (s.cpu i) := by
  induction h with
  | refl => exact hinit
  | @next s0 k v hr ih =>
    intro i hp
    by_cases hik : i = k
    · subst hik
      cases hins : P[(s0.cpu i).pc]? with
      | none => rw [step_none hins] at hp ⊢; exact ih i hp
      | some ins =>
        have hk := hok _ _ hins
        unfold regOK at hk
        simp only [Bool.and_eq_true, List.all_eq_true] at hk
        obtain ⟨hpl, hsucc⟩ := hk
        rw [step_plain hins hpl] at hp ⊢
        simp only [upd_same] at hp ⊢
        have hq := hsucc _ (exec_pc_succs s0.g (s0.cpu i) v hpl)
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hq
        rcases hq with (hno | ⟨hin, hw⟩) | he
        · rw [hno] at hp; cases hp
        · exact hQ _ _ (fun x hx => exec_keeps_local (by simpa using hw x hx) _ _ _) (ih i hin)
        · exact hE _ _ _ _ (hOk s0 hr i) hins he
    · rw [step_cpu_other _ _ _ _ _ hik] at hp ⊢; exact ih i hp

theorem cvR0 : inR cvR 0 = false := by decide +kernel
theorem useR0 : inR useR 0 = false := by decide +kernel

/-- At the places `cvR` the caller's vnode is the hand's. -/
theorem cv_hand {s : Sys n} (h : Reach progL (init n) s) (i : Fin n)
    (hp : inR cvR (s.cpu i).pc = true) : (s.cpu i).l "cv" = (s.cpu i).l "hv" := by
  refine region_gen (P := progL) (R := inR cvR) (xs := ["cv", "hv"]) (E := eCv)
    (Q := fun c => c.l "cv" = c.l "hv") (Ok := fun _ => True)
    (fun p ins hins => by
      have hlt := (List.getElem?_eq_some_iff.1 hins).1
      rw [progL_length] at hlt
      have := cv_chunk_all p hlt
      simpa [cvAt, hins, cvOK] using this)
    (fun _ _ _ => trivial) (fun i h0 => by rw [show ((init n).cpu i).pc = 0 from rfl, cvR0] at h0; cases h0)
    (fun c c' he hq => by rw [he "cv" (by simp), he "hv" (by simp)]; exact hq) ?_ h i hp
  intro g c v ins _ _ he
  simp only [eCv, beq_iff_eq] at he
  subst he
  simp [execInstr, Expr.eval]

/-- At the places `useR` the caller's vnode is the hand's and is not
NULL: the caller tested it. -/
theorem use_fact {s : Sys n} (h : Reach progL (init n) s) (i : Fin n)
    (hp : inR useR (s.cpu i).pc = true) :
    (s.cpu i).l "cv" = (s.cpu i).l "hv" ∧ (s.cpu i).l "cv" ≠ 0 := by
  refine region_gen (P := progL) (R := inR useR) (xs := ["cv", "hv"]) (E := eUse)
    (Q := fun c => c.l "cv" = c.l "hv" ∧ c.l "cv" ≠ 0)
    (Ok := fun c => inR cvR c.pc = true → c.l "cv" = c.l "hv")
    (fun p ins hins => by
      have hlt := (List.getElem?_eq_some_iff.1 hins).1
      rw [progL_length] at hlt
      have := use_chunk_all p hlt
      simpa [useAt, hins, useOK] using this)
    (fun s hs k hk => cv_hand hs k hk)
    (fun i h0 => by rw [show ((init n).cpu i).pc = 0 from rfl, useR0] at h0; cases h0)
    (fun c c' he hq => by rw [he "cv" (by simp), he "hv" (by simp)]; exact hq) ?_ h i hp
  intro g c v ins hok _ he
  simp only [eUse, Bool.and_eq_true] at he
  obtain ⟨hcv, he⟩ := he
  have e := hok hcv
  cases ins with
  | br cd t =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at he
    simp only [execInstr] at he ⊢
    refine ⟨e, ?_⟩
    rcases he with ⟨⟨rfl, hq⟩, hne⟩ | ⟨⟨rfl, hq⟩, hne⟩
    · by_cases hcd : (Cond.ne (.var "cv") (.sym "NULL" 0)).eval c = true
      · simpa [Cond.eval, Expr.eval] using hcd
      · simp only [hcd] at hq; exact absurd hq hne
    · by_cases hcd : (Cond.eq (.var "cv") (.sym "NULL" 0)).eval c = true
      · simp only [hcd, ite_true] at hq; exact absurd hq.symm hne
      · simpa [Cond.eval, Expr.eval] using hcd
  | _ => simp at he

/-- **A vnode a call is using is live**: at each use of a vnode
(`vn_stat`, `vn_access`, `vn_readlink`: the instruction that is the
use), the vnode used is not NULL, the CPU holds exactly it, one
reference in its hand, and its count is at least one, so it is not
released while the call uses it. -/
theorem use_live {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hins : progL[(s.cpu c).pc]? = some useI) :
    (s.cpu c).l "cv" ≠ 0 ∧ heldV (m.abs (s.cpu c)) = [(s.cpu c).l "cv"] ∧
      1 ≤ s.g "vcnt" ((s.cpu c).l "cv") := by
  have hu := seqAll_get uses_ok hins
  simp only [Nat.zero_add, usePl, bne_self_eq_false, Bool.false_or, Bool.and_eq_true,
    beq_iff_eq] at hu
  obtain ⟨hin, hφ⟩ := hu
  obtain ⟨e, hnz⟩ := use_fact (by rw [← prog_eq]; exact h) c hin
  have hh : heldV (m.abs (s.cpu c)) = [(s.cpu c).l "cv"] := by
    have : (m.locals (s.cpu c).l) "hv" = (s.cpu c).l "hv" := by simp [RMap.locals, keep_hv]
    simp [heldV, heldL, heldW1, heldW2, heldP, heldS, putHeld, RMap.abs, hφ, this, e]
  exact ⟨hnz, hh, held_live h c hnz (by rw [hh]; simp)⟩

/-! ## sys_getcwd's use -/

theorem cwdR0 : inR cwdR 0 = false := by decide +kernel

/-- At the places `cwdR` the caller's `cwd` is the hand's vnode. -/
theorem cwd_hand {s : Sys n} (h : Reach progL (init n) s) (i : Fin n)
    (hp : inR cwdR (s.cpu i).pc = true) : (s.cpu i).l "cwd" = (s.cpu i).l "hv" := by
  refine region_gen (P := progL) (R := inR cwdR) (xs := ["cwd", "hv"]) (E := eCwd)
    (Q := fun c => c.l "cwd" = c.l "hv") (Ok := fun _ => True)
    (fun p ins hins => by
      have hlt := (List.getElem?_eq_some_iff.1 hins).1
      rw [progL_length] at hlt
      have := cwd_chunk_all p hlt
      simpa [cwdAt, hins, cwdOK] using this)
    (fun _ _ _ => trivial) (fun i h0 => by rw [show ((init n).cpu i).pc = 0 from rfl, cwdR0] at h0; cases h0)
    (fun c c' he hq => by rw [he "cwd" (by simp), he "hv" (by simp)]; exact hq) ?_ h i hp
  intro g c v ins _ _ he
  simp only [eCwd, beq_iff_eq] at he
  subst he
  simp [execInstr, Expr.eval]

/-- **The vnode sys_getcwd is using**: at its use (`vfs_path_of`: the
instruction that is the use), the vnode used is the hand's and the
CPU holds exactly it, one reference; where it is a vnode its count
is at least one, so it is not released while the call uses it. -/
theorem path_live {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hins : progL[(s.cpu c).pc]? = some pathI) :
    heldV (m.abs (s.cpu c)) = [(s.cpu c).l "cwd"] ∧
      ((s.cpu c).l "cwd" ≠ 0 → 1 ≤ s.g "vcnt" ((s.cpu c).l "cwd")) := by
  have hu := seqAll_get paths_ok hins
  simp only [Nat.zero_add, pathPl, bne_self_eq_false, Bool.false_or, Bool.and_eq_true,
    beq_iff_eq] at hu
  obtain ⟨hin, hφ⟩ := hu
  have e := cwd_hand (by rw [← prog_eq]; exact h) c hin
  have hh : heldV (m.abs (s.cpu c)) = [(s.cpu c).l "cwd"] := by
    have : (m.locals (s.cpu c).l) "hv" = (s.cpu c).l "hv" := by simp [RMap.locals, keep_hv]
    simp [heldV, heldL, heldW1, heldW2, heldP, heldS, putHeld, RMap.abs, hφ, this, e]
  exact ⟨hh, fun hnz => held_live h c hnz (by rw [hh]; simp)⟩

/-! ## Under x86-TSO

The joined program's only plain stores are sys_getcwd's two to the
caller's word `len`, and no instruction loads or exchanges that word
(`prog_dead`): the calls' other instructions are assignments,
choices and tests, and the test's are vnode.lean's, whose every
write is a read-modify-write. So every state it reaches under TSO
has the CPUs, the contexts and, off `len`, the memory of a state it
reaches under SC (`Model.ReachT_dead`, model/Erase.lean), and the
theorems above, which read the CPUs and the counts' words, hold as
stated.

`calls_tso` was, before sys_getcwd was in the program, that the TSO
state itself is SC-reachable with every buffer empty
(`ReachT_storeFree`). That is false of a program that stores
(model/Erase.lean, `EraseCheck.stale_not_sc`); what stands in its
place is the strongest of that shape that is true. -/

/-- The caller's word `*len`, sys_getcwd's. -/
def lenW (x : String) : Bool := x == "len"

set_option maxRecDepth 1000000 in
/-- Every plain store of the joined program is to `len`, and no other
instruction names that word. -/
theorem prog_dead : deadStores lenW prog = true := by rw [prog_eq]; decide +kernel

theorem calls_tso {T : SysT n} (h : ReachT prog (initT n) T) :
    ∃ S : Sys n, Reach prog (init n) S ∧ S.cpu = T.cpu ∧ S.ctx = T.ctx ∧
      (∀ x k, x ≠ "len" → S.g x k = T.g x k) ∧ ∀ j e, e ∈ T.buf j → e.1 = "len" := by
  obtain ⟨S, hS, hc, hx, hg, hb⟩ := ReachT_dead prog_dead h
  exact ⟨S, hS, hc, hx, fun x k hne => hg x k (by simp [lenW, hne]),
    fun j e he => by simpa [lenW] using hb j e he⟩

theorem vnode_count_tso {T : SysT n} (h : ReachT prog (initT n) T) (x : Nat) (hx : 1 ≤ x) :
    T.g "vcnt" x =
      T.g "ext" x + countBelow T.g "fv" x FB + countBelow T.g "mroot" x MB +
        countBelow T.g "mcov" x MB + cpuSum T.cpu (fun c => (heldV (m.abs c)).count x) := by
  obtain ⟨S, hS, hc, -, hg, -⟩ := calls_tso h
  have e := vnode_count hS x hx
  rw [hc, hg "vcnt" x (by decide), hg "ext" x (by decide),
    countBelow_congr FB (fun j _ => hg "fv" j (by decide)),
    countBelow_congr MB (fun j _ => hg "mroot" j (by decide)),
    countBelow_congr MB (fun j _ => hg "mcov" j (by decide))] at e
  exact e

theorem freed_unnamed_tso {T : SysT n} (h : ReachT prog (initT n) T) (x : Nat) (hx : 1 ≤ x)
    (hz : T.g "vcnt" x = 0) :
    T.g "ext" x = 0 ∧ (∀ f, f < FB → T.g "fv" f ≠ x) ∧
    (∀ j, j < MB → T.g "mroot" j ≠ x ∧ T.g "mcov" j ≠ x) ∧ ∀ c, x ∉ heldV (m.abs (T.cpu c)) := by
  obtain ⟨S, hS, hc, -, hg, -⟩ := calls_tso h
  have e := freed_unnamed hS x hx ((hg "vcnt" x (by decide)).trans hz)
  rw [hc, hg "ext" x (by decide)] at e
  exact ⟨e.1, fun f hf => hg "fv" f (by decide) ▸ e.2.1 f hf,
    fun j hj => ⟨hg "mroot" j (by decide) ▸ (e.2.2.1 j hj).1,
      hg "mcov" j (by decide) ▸ (e.2.2.1 j hj).2⟩, e.2.2.2⟩

theorem use_live_tso {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n)
    (hins : progL[(T.cpu c).pc]? = some useI) :
    (T.cpu c).l "cv" ≠ 0 ∧ heldV (m.abs (T.cpu c)) = [(T.cpu c).l "cv"] ∧
      1 ≤ T.g "vcnt" ((T.cpu c).l "cv") := by
  obtain ⟨S, hS, hc, -, hg, -⟩ := calls_tso h
  have e := use_live hS c (by rw [hc]; exact hins)
  rw [hc, hg "vcnt" _ (by decide)] at e
  exact e

theorem path_live_tso {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n)
    (hins : progL[(T.cpu c).pc]? = some pathI) :
    heldV (m.abs (T.cpu c)) = [(T.cpu c).l "cwd"] ∧
      ((T.cpu c).l "cwd" ≠ 0 → 1 ≤ T.g "vcnt" ((T.cpu c).l "cwd")) := by
  obtain ⟨S, hS, hc, -, hg, -⟩ := calls_tso h
  have e := path_live hS c (by rw [hc]; exact hins)
  rw [hc, hg "vcnt" _ (by decide)] at e
  exact e

/-! No `sorry` beneath the theorems. -/

/-- info: 'Files.CallsVn.joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms joined
/-- info: 'Files.CallsVn.vnode_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vnode_count
/-- info: 'Files.CallsVn.freed_unnamed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms freed_unnamed
/-- info: 'Files.CallsVn.use_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms use_live
/-- info: 'Files.CallsVn.use_live_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms use_live_tso
/-- info: 'Files.CallsVn.path_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms path_live
/-- info: 'Files.CallsVn.path_live_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms path_live_tso
/-- info: 'Files.CallsVn.calls_tso' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms calls_tso
/-- info: 'Files.CallsVn.vnode_count_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vnode_count_tso
/-- info: 'Files.CallsVn.freed_unnamed_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms freed_unnamed_tso

end Files.CallsVn
