-- Copyright 2026 Pebblebed Management Company, LLC.
import files.calls_fd_tab

/-!
# files/calls_fd_sim.lean

The descriptor calls' steps are steps of files/fd.lean's program
(PLAN.md, grain c10): a forward simulation (model/Sim.lean) of the
joined program of files/calls_fd.lean onto fd.lean's `progA`, and the
table's invariant read of a CPU inside a call.

## The theorem

`joined`: every state the joined program reaches is related to a
state fd.lean's program reaches, by model/Refine.lean's equation of
projections under files/calls_fd_tab.lean's map: the same words
(`slot`, `cloex`, `resv`, `refs`, `fcnt`, `tlive`, `box`, the lock's
owner), the same values of fd.lean's locals, each CPU at the mapped
place. So fd.lean's `Inv` holds of the related state (`joined_inv`),
and what it says of words and of those locals it says of the joined
state:

* `open_file_count`: a file's count is the slots naming it and the
  references the CPUs hold, where a CPU inside sys_read, sys_write,
  sys_getdents64, sys_lseek, sys_fstat or sys_ioctl holds what
  fd.lean's sixth operation holds at the place it is mapped to, and
  one inside sys_close what its seventh holds;
* `call_holds`: from the test that found a file to the put, at every
  instruction of the O_PATH test, the check, the position lock and
  the use, that is exactly the file the call got;
* `call_file`, `call_live`: that file is one (not NULL), and its count
  is at least one: it is not freed under the call;
* `freed_unnamed`: at count zero no slot names a file and no CPU
  holds it, a CPU inside a call among them.

This is the preferred form of fdcall.lean's reference theorem: the
call's steps are the steps of fd.lean's sixth operation or stutters
over words its invariant does not read.

## How

A step of the joined program is answered, by its instruction's kind
(files/calls_fd_tab.lean's `cls`, checked of every instruction by
evaluation): by nothing (a stutter), by the same instruction (a
match), or at fifteen places by a run of fd.lean's program computed
outright (`lrun`: instructions that leave memory alone, so the run is
a function of the one CPU):

* `glue_op6`, `glue_op7`, at an arm's ghost `op = 6` or `op = 7`:
  fd.lean's program chooses that operation and walks its chain of
  tests to the operation's test for a table;
* `glue_tab6`, `glue_tab7`, at the test for a table: with one it
  falls into the operation; with none it ends its round, having
  nothing to drop, and is at its choice again;
* `glue_null`, at a call's test for a file: with none fd.lean's
  program ends its round the same way; with one it passes the
  round's first drop (no table to put: fd.lean's `ptZ`), enters the
  second, and stands at the put's first instruction. That it stands
  there from now on, before the call has made the calls between, is
  the difference in order between the two programs: fd.lean's round
  puts the file at once and this text uses it first, and nothing the
  use does is a step of fd.lean's program;
* in sys_close, `glue_same` and `glue_brF`: the call's own
  `t = fd_table()` and its test of the table, which change nothing
  because fd.lean's operation has the table and has tested it
  (`fdtCl`, `tabCl`, read across the relation), `glue_dead` for the
  branch never taken, and `glue_tail` where fd.lean's round ends
  after the close with nothing to drop.

Two facts of the joined program's own states are needed and proved of
it directly, each from a check of the text: at a call's test for a
file `pf` is the file got (`rec_inv`), and from that test's far side
to the put the file is not NULL (`nz_inv`).

## What is not here

The calls files/calls_fd.lean's header lists: those with no run in
fd.lean's test, and sys_dup2, sys_dup3 and sys_openat, which have
one. The program with the lock's real bodies in place of
its specification: this is of the lock's specification, as fd.lean's
own step theorem is; files/fd_inv.lean's refinement is of fd.lean's
test and would be made again for this one. x86-TSO likewise
(files/fd_tso.lean).
-/

set_option warningAsError true

namespace Files.CallsFd
open Model
open Files.Fd (progA progAL progA_eq Inv inv_reach LocOK heldF SB)

variable {n : Nat}

/-! ## Two facts of the joined program -/

theorem mem_of_contains {l : List Nat} {a : Nat} (h : l.contains a = true) : a ∈ l := by
  simpa using h

/-- At a call's test for a file, `pf` is the file the get answered. -/
theorem rec_inv {s : Sys n} (h : Reach progL (init n) s) (i : Fin n)
    (hp : (s.cpu i).pc ∈ glueNull) : (s.cpu i).l "pf" = (s.cpu i).l "f" := by
  induction h with
  | refl => simp [init, glueNull] at hp
  | @next s0 k v _ ih =>
    by_cases hik : i = k
    · subst hik
      cases hins : progL[(s0.cpu i).pc]? with
      | none => rw [step_none hins] at hp ⊢; exact ih hp
      | some ins =>
        have hlt := (List.getElem?_eq_some_iff.1 hins).1
        have hok := rec_ok
        unfold recOK at hok
        have hok := List.all_eq_true.1 hok _ (List.mem_range.2 hlt)
        simp only [hins, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', beq_iff_eq] at hok
        obtain ⟨hpl, hsucc⟩ := hok
        rw [step_plain hins hpl] at hp ⊢
        simp only [upd_same] at hp ⊢
        rcases hsucc _ (exec_pc_succs s0.g (s0.cpu i) v hpl) with hno | ⟨rfl, _⟩
        · have : glueNull.contains (execInstr s0.g (s0.cpu i) v ins).2.pc = true := by
            simpa using hp
          rw [hno] at this; cases this
        · simp [execInstr, Expr.eval]
    · rw [step_cpu_other _ _ _ _ _ hik] at hp ⊢; exact ih hp

/-- An instruction's assignment to the local `x`, if it makes one. -/
def writesL (x : String) : Instr → Bool
  | .assign y _ | .load y _ | .fetchAdd y _ _ | .cas y _ _ _ | .xchg y _ _ | .choose y _ => y == x
  | _ => false

theorem exec_keeps_local {x : String} {ins : Instr} (h : writesL x ins = false) (g : Store)
    (c : Cpu) (v : Nat) : (execInstr g c v ins).2.l x = c.l x := by
  cases ins <;> simp_all [writesL, execInstr, upd_apply] <;> (intro e; exact absurd e.symm h)

/-- Inside a call with a file: from the far side of the test for one
to the put's last exchange. -/
def inCall (p : Nat) : Bool := p < roundAt && 450 ≤ m.φ p && m.φ p ≤ 455

/-- That region is entered only by a test for a file that found one,
and no instruction in it assigns `f`. -/
def nzOK : Bool :=
  (List.range progL.length).all fun p =>
    match progL[p]? with
    | some ins =>
        ins.plain && (ins.succs p).all fun q =>
          !inCall q || (inCall p && !writesL "f" ins) ||
            (match ins with
             | .br c t => c == .eq (.var "f") (.sym "NULL" 0) && q == t && t != p + 1
             | _ => false)
    | none => true

set_option maxRecDepth 100000 in
theorem nz_ok : nzOK = true := by decide +kernel

theorem inCall0 : inCall 0 = false := by decide +kernel

/-- Inside a call past its test for a file, the file is one. -/
theorem nz_inv {s : Sys n} (h : Reach progL (init n) s) (i : Fin n)
    (hp : inCall (s.cpu i).pc = true) : (s.cpu i).l "f" ≠ 0 := by
  induction h with
  | refl => rw [show ((init n).cpu i).pc = 0 from rfl, inCall0] at hp; cases hp
  | @next s0 k v _ ih =>
    by_cases hik : i = k
    · subst hik
      cases hins : progL[(s0.cpu i).pc]? with
      | none => rw [step_none hins] at hp ⊢; exact ih hp
      | some ins =>
        have hlt := (List.getElem?_eq_some_iff.1 hins).1
        have hok := nz_ok
        unfold nzOK at hok
        have hok := List.all_eq_true.1 hok _ (List.mem_range.2 hlt)
        simp only [hins, Bool.and_eq_true, List.all_eq_true] at hok
        obtain ⟨hpl, hsucc⟩ := hok
        rw [step_plain hins hpl] at hp ⊢
        simp only [upd_same] at hp ⊢
        have hq := hsucc _ (exec_pc_succs s0.g (s0.cpu i) v hpl)
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hq
        rcases hq with (hno | ⟨hin, hw⟩) | hbr
        · rw [hno] at hp; cases hp
        · rw [exec_keeps_local hw]; exact ih hin
        · cases ins with
          | br cd t =>
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hbr
            obtain ⟨⟨rfl, hqt⟩, hne⟩ := hbr
            simp only [execInstr] at hqt ⊢
            by_cases hcd : (Cond.eq (.var "f") (.sym "NULL" 0)).eval (s0.cpu i) = true
            · simp only [hcd, ite_true] at hqt; exact absurd hqt.symm hne
            · simpa [Cond.eval, Expr.eval] using hcd
          | _ => cases hbr
    · rw [step_cpu_other _ _ _ _ _ hik] at hp ⊢; exact ih hp

/-! ## Runs of fd.lean's program that leave memory alone -/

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

/-! ## fd.lean's instructions on the runs -/

theorem a2 : progAL[2]? = some (.br .tt 459) := by decide +kernel
theorem a3 : progAL[3]? = some (.choose "op" (.lit 13)) := by decide +kernel
theorem a4 : progAL[4]? = some (.br (.eq (.var "op") (.lit 0)) 17) := by decide +kernel
theorem a17 : progAL[17]? = some (.br (.eq (.var "op") (.lit 1)) 60) := by decide +kernel
theorem a60 : progAL[60]? = some (.br (.eq (.var "op") (.lit 2)) 70) := by decide +kernel
theorem a70 : progAL[70]? = some (.br (.eq (.var "op") (.lit 3)) 75) := by decide +kernel
theorem a75 : progAL[75]? = some (.br (.eq (.var "op") (.lit 4)) 81) := by decide +kernel
theorem a81 : progAL[81]? = some (.br (.eq (.var "op") (.lit 5)) 124) := by decide +kernel
theorem a124 : progAL[124]? = some (.br (.eq (.var "op") (.lit 6)) 148) := by decide +kernel
theorem a125 : progAL[125]? = some (.br (.ne (.var "tab") (.lit 0)) 147) := by decide +kernel
theorem a148 : progAL[148]? = some (.br (.eq (.var "op") (.lit 7)) 179) := by decide +kernel
theorem a149 : progAL[149]? = some (.br (.ne (.var "tab") (.lit 0)) 178) := by decide +kernel
theorem a177 : progAL[177]? = some (.jmp 178) := by decide +kernel
theorem a178 : progAL[178]? = some (.jmp 419) := by decide +kernel
theorem a146 : progAL[146]? = some (.jmp 147) := by decide +kernel
theorem a147 : progAL[147]? = some (.jmp 419) := by decide +kernel
theorem a419 : progAL[419]? = some (.br (.ne (.var "pt") (.lit 0)) 448) := by decide +kernel
theorem a448 : progAL[448]? = some (.br (.ne (.var "pf") (.lit 0)) 458) := by decide +kernel
theorem a449 : progAL[449]? = some (.assign "f" (.var "pf")) := by decide +kernel
theorem a458 : progAL[458]? = some (.jmp 2) := by decide +kernel

theorem keep_op : m.keepL "op" = true := by decide
theorem keep_f : m.keepL "f" = true := by decide
theorem keep_pf : m.keepL "pf" = true := by decide
theorem keep_tab : m.keepL "tab" = true := by decide
theorem keep_fdt : m.keepL "fdt" = true := by decide
theorem drop_g : m.keepL "g_" = false := by decide

/-! ## The six calls' places -/

/-- The arm's ghost: fd.lean's program chooses its sixth operation
and walks to that operation's test for a table. -/
theorem glue_op6 {c a : Sys n} {k : Fin n} {v : Nat} (he : m.absS c = m.projS a)
    (hp : (c.cpu k).pc = glueOp6) :
    ∃ vs, m.absS (step progL c k v) = m.projS (stepsK progAL k a vs) := by
  obtain ⟨hins, hφ, hφ1⟩ := glueOp6_ok
  have hins' : progL[(c.cpu k).pc]? = some (.assign "op" (.lit 6)) := by rw [hp]; exact hins
  have hpa : (a.cpu k).pc = 3 := by rw [rel_pc m he k, hp]; exact hφ
  refine ⟨[6, 0, 0, 0, 0, 0, 0, 0], ?_⟩
  have hrun : lrun progAL a.g (a.cpu k) [6, 0, 0, 0, 0, 0, 0, 0] =
      some { pc := 125, id := (a.cpu k).id, l := upd (a.cpu k).l "op" 6 } := by
    simp [lrun, hpa, a3, a4, a17, a60, a70, a75, a81, a124, isLoc, execInstr, Expr.eval, Cond.eval]
  rw [stepsK_lrun' a k hrun, step_plain hins' rfl]
  refine rel_set he rfl (Cpu.ext' ?_ ?_ ?_)
  · simp only [RMap.abs, RMap.proj, execInstr]; rw [hp]; exact hφ1
  · exact (rel_id m he k).symm
  · simp only [RMap.abs, RMap.proj, execInstr, Expr.eval]
    rw [m.locals_upd_kept keep_op, m.locals_upd_kept keep_op, rel_locals m he k]

/-- The test for a table: into the operation with one; with none the
round ends with nothing to drop. -/
theorem glue_tab6 {c a : Sys n} {k : Fin n} {v : Nat} (he : m.absS c = m.projS a)
    (hI : LocOK (a.cpu k)) (hp : (c.cpu k).pc = glueTab6) :
    ∃ vs, m.absS (step progL c k v) = m.projS (stepsK progAL k a vs) := by
  obtain ⟨q, hins, hφ, hφ1, hφq⟩ := glueTab6_ok
  have hins' : progL[(c.cpu k).pc]? = some (.br (.ne (.var "tab") (.lit 0)) q) := by
    rw [hp]; exact hins
  have hpa : (a.cpu k).pc = 125 := by rw [rel_pc m he k, hp]; exact hφ
  have htab : (a.cpu k).l "tab" = (c.cpu k).l "tab" := rel_local m he k keep_tab
  have hpt : (a.cpu k).l "pt" = 0 := hI.ptZ (by omega)
  have hpf : (a.cpu k).l "pf" = 0 := hI.pfZ (by omega)
  by_cases ht : (c.cpu k).l "tab" = 0
  · refine ⟨[0, 0, 0, 0, 0, 0], ?_⟩
    have hrun : lrun progAL a.g (a.cpu k) [0, 0, 0, 0, 0, 0] =
        some { pc := 3, id := (a.cpu k).id, l := (a.cpu k).l } := by
      simp [lrun, hpa, a125, a147, a419, a448, a458, a2, isLoc, execInstr, Expr.eval, Cond.eval,
        htab, ht, hpt, hpf]
    rw [stepsK_lrun' a k hrun, step_plain hins' rfl]
    refine rel_set he rfl (Cpu.ext' ?_ ?_ ?_)
    · simp only [RMap.abs, RMap.proj, execInstr, Cond.eval, Expr.eval, ht]
      simpa using hφq
    · exact (rel_id m he k).symm
    · exact (rel_locals m he k).symm
  · refine ⟨[0], ?_⟩
    have hrun : lrun progAL a.g (a.cpu k) [0] =
        some { pc := 126, id := (a.cpu k).id, l := (a.cpu k).l } := by
      simp [lrun, hpa, a125, isLoc, execInstr, Expr.eval, Cond.eval, htab, ht]
    rw [stepsK_lrun' a k hrun, step_plain hins' rfl]
    refine rel_set he rfl (Cpu.ext' ?_ ?_ ?_)
    · simp only [RMap.abs, RMap.proj, execInstr, Cond.eval, Expr.eval]
      rw [hp]; simpa [ht, hp] using hφ1
    · exact (rel_id m he k).symm
    · exact (rel_locals m he k).symm

theorem nullAt_spec {p : Nat} (h : nullAt p = true) :
    ∃ q, progL[p]? = some (.br (.eq (.var "f") (.sym "NULL" 0)) q) ∧ m.φ p = 146 ∧
      m.φ (p + 1) = 3 ∧ m.φ q = 450 := by
  unfold nullAt at h
  split at h
  · rename_i cd q heq
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := h
    exact ⟨q, heq, h1, h2, h3⟩
  · cases h

/-- A call's test for a file: with none the round ends; with one
fd.lean's program passes to its put and stands at its first
instruction. -/
theorem glue_null {c a : Sys n} {k : Fin n} {v : Nat} (he : m.absS c = m.projS a)
    (hI : LocOK (a.cpu k)) (hF : (c.cpu k).l "pf" = (c.cpu k).l "f")
    (hp : (c.cpu k).pc ∈ glueNull) :
    ∃ vs, m.absS (step progL c k v) = m.projS (stepsK progAL k a vs) := by
  obtain ⟨q, hins, hφ, hφ1, hφq⟩ := nullAt_spec (List.all_eq_true.1 glueNull_ok _ hp)
  have hpa : (a.cpu k).pc = 146 := by rw [rel_pc m he k]; exact hφ
  have hpt : (a.cpu k).l "pt" = 0 := hI.ptZ (by omega)
  have hpf : (a.cpu k).l "pf" = (c.cpu k).l "f" := by rw [rel_local m he k keep_pf, hF]
  by_cases hf : (c.cpu k).l "f" = 0
  · refine ⟨[0, 0, 0, 0, 0, 0], ?_⟩
    have hrun : lrun progAL a.g (a.cpu k) [0, 0, 0, 0, 0, 0] =
        some { pc := 3, id := (a.cpu k).id, l := (a.cpu k).l } := by
      simp [lrun, hpa, a146, a147, a419, a448, a458, a2, isLoc, execInstr, Expr.eval, Cond.eval,
        hpt, hpf, hf]
    rw [stepsK_lrun' a k hrun, step_plain hins rfl]
    refine rel_set he rfl (Cpu.ext' ?_ ?_ ?_)
    · simp only [RMap.abs, RMap.proj, execInstr, Cond.eval, Expr.eval, hf]
      simpa using hφ1
    · exact (rel_id m he k).symm
    · exact (rel_locals m he k).symm
  · refine ⟨[0, 0, 0, 0, 0], ?_⟩
    have hrun : lrun progAL a.g (a.cpu k) [0, 0, 0, 0, 0] =
        some { pc := 450, id := (a.cpu k).id,
               l := upd (a.cpu k).l "f" ((a.cpu k).l "pf") } := by
      simp [lrun, hpa, a146, a147, a419, a448, a449, isLoc, execInstr, Expr.eval, Cond.eval,
        hpt, hpf, hf]
    rw [stepsK_lrun' a k hrun, step_plain hins rfl]
    refine rel_set he rfl (Cpu.ext' ?_ ?_ ?_)
    · simp only [RMap.abs, RMap.proj, execInstr, Cond.eval, Expr.eval]
      simpa [hf] using hφq
    · exact (rel_id m he k).symm
    · simp only [RMap.abs, RMap.proj, execInstr]
      have e : (a.cpu k).l "pf" = m.locals (c.cpu k).l "f" := by
        rw [hpf]; simp [RMap.locals, keep_f]
      rw [m.locals_upd_kept keep_f, rel_locals m he k, e, upd_eq_self]

/-! ## sys_close's places -/

/-- The arm's ghost: fd.lean's program chooses its seventh operation
and walks to that operation's test for a table. -/
theorem glue_op7 {c a : Sys n} {k : Fin n} {v : Nat} (he : m.absS c = m.projS a)
    (hp : (c.cpu k).pc = glueOp7) :
    ∃ vs, m.absS (step progL c k v) = m.projS (stepsK progAL k a vs) := by
  obtain ⟨hins, hφ, hφ1⟩ := glueOp7_ok
  have hins' : progL[(c.cpu k).pc]? = some (.assign "op" (.lit 7)) := by rw [hp]; exact hins
  have hpa : (a.cpu k).pc = 3 := by rw [rel_pc m he k, hp]; exact hφ
  refine ⟨[7, 0, 0, 0, 0, 0, 0, 0, 0], ?_⟩
  have hrun : lrun progAL a.g (a.cpu k) [7, 0, 0, 0, 0, 0, 0, 0, 0] =
      some { pc := 149, id := (a.cpu k).id, l := upd (a.cpu k).l "op" 7 } := by
    simp [lrun, hpa, a3, a4, a17, a60, a70, a75, a81, a124, a148, isLoc, execInstr, Expr.eval,
      Cond.eval]
  rw [stepsK_lrun' a k hrun, step_plain hins' rfl]
  refine rel_set he rfl (Cpu.ext' ?_ ?_ ?_)
  · simp only [RMap.abs, RMap.proj, execInstr]; rw [hp]; exact hφ1
  · exact (rel_id m he k).symm
  · simp only [RMap.abs, RMap.proj, execInstr, Expr.eval]
    rw [m.locals_upd_kept keep_op, m.locals_upd_kept keep_op, rel_locals m he k]

/-- The test for a table: into the operation with one; with none the
round ends with nothing to drop. -/
theorem glue_tab7 {c a : Sys n} {k : Fin n} {v : Nat} (he : m.absS c = m.projS a)
    (hI : LocOK (a.cpu k)) (hp : (c.cpu k).pc = glueTab7) :
    ∃ vs, m.absS (step progL c k v) = m.projS (stepsK progAL k a vs) := by
  obtain ⟨q, hins, hφ, hφ1, hφq⟩ := glueTab7_ok
  have hins' : progL[(c.cpu k).pc]? = some (.br (.ne (.var "tab") (.lit 0)) q) := by
    rw [hp]; exact hins
  have hpa : (a.cpu k).pc = 149 := by rw [rel_pc m he k, hp]; exact hφ
  have htab : (a.cpu k).l "tab" = (c.cpu k).l "tab" := rel_local m he k keep_tab
  have hpt : (a.cpu k).l "pt" = 0 := hI.ptZ (by omega)
  have hpf : (a.cpu k).l "pf" = 0 := hI.pfZ (by omega)
  by_cases ht : (c.cpu k).l "tab" = 0
  · refine ⟨[0, 0, 0, 0, 0, 0], ?_⟩
    have hrun : lrun progAL a.g (a.cpu k) [0, 0, 0, 0, 0, 0] =
        some { pc := 3, id := (a.cpu k).id, l := (a.cpu k).l } := by
      simp [lrun, hpa, a149, a178, a419, a448, a458, a2, isLoc, execInstr, Expr.eval, Cond.eval,
        htab, ht, hpt, hpf]
    rw [stepsK_lrun' a k hrun, step_plain hins' rfl]
    refine rel_set he rfl (Cpu.ext' ?_ ?_ ?_)
    · simp only [RMap.abs, RMap.proj, execInstr, Cond.eval, Expr.eval, ht]
      simpa using hφq
    · exact (rel_id m he k).symm
    · exact (rel_locals m he k).symm
  · refine ⟨[0], ?_⟩
    have hrun : lrun progAL a.g (a.cpu k) [0] =
        some { pc := 150, id := (a.cpu k).id, l := (a.cpu k).l } := by
      simp [lrun, hpa, a149, isLoc, execInstr, Expr.eval, Cond.eval, htab, ht]
    rw [stepsK_lrun' a k hrun, step_plain hins' rfl]
    refine rel_set he rfl (Cpu.ext' ?_ ?_ ?_)
    · simp only [RMap.abs, RMap.proj, execInstr, Cond.eval, Expr.eval]
      rw [hp]; simpa [ht, hp] using hφ1
    · exact (rel_id m he k).symm
    · exact (rel_locals m he k).symm

/-- A step of the joined program that fd.lean's program answers with
none, from the CPU's state after it. -/
theorem rel_stay {c a : Sys n} {k : Fin n} (he : m.absS c = m.projS a) {cc : Cpu}
    (hcpu : m.abs cc = m.proj (a.cpu k)) :
    m.absS { c with g := c.g, cpu := upd c.cpu k cc } = m.projS (stepsK progAL k a []) := by
  have := rel_set (k := k) he (g' := c.g) rfl hcpu
  rwa [setCpu_self] at this

/-- The call's `t = fd_table()` assigns the table fd.lean's operation
already has in `fdt` (its `fdtCl`): nothing changes. -/
theorem glue_same {c a : Sys n} {k : Fin n} {v : Nat} (he : m.absS c = m.projS a)
    (hI : LocOK (a.cpu k)) (hp : (c.cpu k).pc = glueSame) :
    ∃ vs, m.absS (step progL c k v) = m.projS (stepsK progAL k a vs) := by
  obtain ⟨hins, hφ, hφ1⟩ := glueSame_ok
  have hins' : progL[(c.cpu k).pc]? = some (.assign "fdt" (.var "tab")) := by rw [hp]; exact hins
  have hpa : (a.cpu k).pc = 152 := by rw [rel_pc m he k, hp]; exact hφ
  have hft : (a.cpu k).l "fdt" = (a.cpu k).l "tab" := hI.fdtCl (by omega)
  refine ⟨[], ?_⟩
  rw [step_plain hins' rfl]
  refine rel_stay he (Cpu.ext' ?_ ?_ ?_)
  · simp only [RMap.abs, RMap.proj, execInstr]; rw [hp, hφ1, hpa]
  · exact (rel_id m he k).symm
  · simp only [RMap.abs, RMap.proj, execInstr, Expr.eval]
    have e : (c.cpu k).l "tab" = m.locals (c.cpu k).l "fdt" := by
      rw [← rel_local m he k keep_tab, ← hft, rel_local m he k keep_fdt]
      simp [RMap.locals, keep_fdt]
    rw [m.locals_upd_kept keep_fdt, e, upd_eq_self]
    exact (rel_locals m he k).symm

/-- The call's test for a table finds one: fd.lean's operation is
past its own (`tabCl`). -/
theorem glue_brF {c a : Sys n} {k : Fin n} {v : Nat} (he : m.absS c = m.projS a)
    (hI : LocOK (a.cpu k)) (hp : (c.cpu k).pc = glueBrF) :
    ∃ vs, m.absS (step progL c k v) = m.projS (stepsK progAL k a vs) := by
  obtain ⟨q, hins, hφ, hφq⟩ := glueBrF_ok
  have hins' : progL[(c.cpu k).pc]? = some (.br (.eq (.var "fdt") (.sym "NULL" 0)) q) := by
    rw [hp]; exact hins
  have hpa : (a.cpu k).pc = 152 := by rw [rel_pc m he k, hp]; exact hφ
  have hft : (a.cpu k).l "fdt" = (a.cpu k).l "tab" := hI.fdtCl (by omega)
  have htz : (a.cpu k).l "tab" ≠ 0 := hI.tabCl (by omega)
  have hne : (c.cpu k).l "fdt" ≠ 0 := by rw [← rel_local m he k keep_fdt, hft]; exact htz
  refine ⟨[], ?_⟩
  rw [step_plain hins' rfl]
  refine rel_stay he (Cpu.ext' ?_ ?_ ?_)
  · simp only [RMap.abs, RMap.proj, execInstr, Cond.eval, Expr.eval]
    rw [hpa]; simpa [hne] using hφq
  · exact (rel_id m he k).symm
  · exact (rel_locals m he k).symm

/-- After fd.lean's close: its round ends with nothing to drop. -/
theorem glue_tail {c a : Sys n} {k : Fin n} {v : Nat} (he : m.absS c = m.projS a)
    (hI : LocOK (a.cpu k)) (hp : (c.cpu k).pc = glueTail) :
    ∃ vs, m.absS (step progL c k v) = m.projS (stepsK progAL k a vs) := by
  obtain ⟨hins, hφ, hφ1⟩ := glueTail_ok
  have hins' : progL[(c.cpu k).pc]? = some (.assign "g_" (.lit 0)) := by rw [hp]; exact hins
  have hpa : (a.cpu k).pc = 177 := by rw [rel_pc m he k, hp]; exact hφ
  have hpt : (a.cpu k).l "pt" = 0 := hI.ptZ (by omega)
  have hpf : (a.cpu k).l "pf" = 0 := hI.pfZ (by omega)
  refine ⟨[0, 0, 0, 0, 0, 0], ?_⟩
  have hrun : lrun progAL a.g (a.cpu k) [0, 0, 0, 0, 0, 0] =
      some { pc := 3, id := (a.cpu k).id, l := (a.cpu k).l } := by
    simp [lrun, hpa, a177, a178, a419, a448, a458, a2, isLoc, execInstr, Expr.eval, Cond.eval,
      hpt, hpf]
  rw [stepsK_lrun' a k hrun, step_plain hins' rfl]
  refine rel_set he rfl (Cpu.ext' ?_ ?_ ?_)
  · simp only [RMap.abs, RMap.proj, execInstr]; rw [hp]; exact hφ1
  · exact (rel_id m he k).symm
  · simp only [RMap.abs, RMap.proj, execInstr]
    rw [m.locals_upd_unkept drop_g]; exact (rel_locals m he k).symm

/-- No CPU is at the branch the call's test for a table never takes:
it is mapped to a place fd.lean's program is never at (`dead`). -/
theorem glue_dead {c a : Sys n} {k : Fin n} (he : m.absS c = m.projS a)
    (hI : LocOK (a.cpu k)) (hp : (c.cpu k).pc ∈ glueDead) : False := by
  have h30 := List.all_eq_true.1 glueDead_ok _ hp
  have hpa : (a.cpu k).pc = 30 := by rw [rel_pc m he k]; simpa using h30
  exact hI.dead.1 hpa

/-! ## The simulation -/

theorem sim_step (c a : Sys n) (k : Fin n) (v : Nat) (hc : Reach progL (init n) c)
    (ha : Reach progAL (init n) a) (he : m.absS c = m.projS a) :
    ∃ a', Reach progAL (init n) a' ∧ m.absS (step progL c k v) = m.projS a' := by
  cases hins : progL[(c.cpu k).pc]? with
  | none => exact ⟨a, ha, by rw [step_none hins]; exact he⟩
  | some ins =>
    have hlt : (c.cpu k).pc < 792 := by
      have := (List.getElem?_eq_some_iff.1 hins).1
      rw [progL_length] at this; exact this
    have hcl := cls_all _ hlt
    unfold cls at hcl
    simp only [hins, Bool.or_eq_true, beq_iff_eq] at hcl
    have hI : Inv a := inv_reach (by rw [progA_eq]; exact ha)
    rcases hcl with (((((((((hs | hm) | hop) | htab) | hnull) | hop7) | htab7) | hsame) | hbrf) |
      htail) | hdead
    · exact ⟨a, ha, stutter_rel m he hins hs⟩
    · obtain ⟨insA, hA, hk⟩ := matchOK_abs hm
      rw [← rel_pc m he k] at hA
      exact ⟨step progAL a k v, Reach.next k v ha, match_rel m he hins hm hA hk⟩
    · obtain ⟨vs, h⟩ := glue_op6 (v := v) he hop
      exact ⟨_, ha.stepsK k vs, h⟩
    · obtain ⟨vs, h⟩ := glue_tab6 (v := v) he (hI.loc k) htab
      exact ⟨_, ha.stepsK k vs, h⟩
    · have hmem := mem_of_contains hnull
      obtain ⟨vs, h⟩ := glue_null (v := v) he (hI.loc k) (rec_inv hc k hmem) hmem
      exact ⟨_, ha.stepsK k vs, h⟩
    · obtain ⟨vs, h⟩ := glue_op7 (v := v) he hop7
      exact ⟨_, ha.stepsK k vs, h⟩
    · obtain ⟨vs, h⟩ := glue_tab7 (v := v) he (hI.loc k) htab7
      exact ⟨_, ha.stepsK k vs, h⟩
    · obtain ⟨vs, h⟩ := glue_same (v := v) he (hI.loc k) hsame
      exact ⟨_, ha.stepsK k vs, h⟩
    · obtain ⟨vs, h⟩ := glue_brF (v := v) he (hI.loc k) hbrf
      exact ⟨_, ha.stepsK k vs, h⟩
    · obtain ⟨vs, h⟩ := glue_tail (v := v) he (hI.loc k) htail
      exact ⟨_, ha.stepsK k vs, h⟩
    · exact (glue_dead he (hI.loc k) (mem_of_contains hdead)).elim

theorem init_rel : m.absS (init n) = m.projS (init n) := by
  have h0 : m.φ 0 = 0 := by decide +kernel
  refine Sys.ext' rfl ?_ ?_
  · funext i; simp [RMap.absS, RMap.projS, RMap.abs, RMap.proj, init, h0]
  · funext t; simp [RMap.absS, RMap.projS, RMap.absT, RMap.projT, init, h0]

/-- Every state the joined program reaches is, through the map, a
state fd.lean's program reaches. -/
theorem joined {s : Sys n} (h : Reach prog (init n) s) :
    ∃ a, Reach progA (init n) a ∧ m.absS s = m.projS a := by
  rw [prog_eq] at h
  rw [progA_eq]
  exact sim_reach (Rel := fun c a => m.absS c = m.projS a) init_rel
    (fun c a k v hc ha he => sim_step c a k v hc ha he) h

/-! ## The table's invariant, of the joined state -/

/-- fd.lean's invariant holds of the related state, which has the
joined state's words and, of each CPU, its place through the map and
its values of fd.lean's locals. -/
theorem joined_inv {s : Sys n} (h : Reach prog (init n) s) :
    ∃ a, Inv a ∧ (∀ w i, m.keepW w = true → s.g w i = a.g w i) ∧
      ∀ c, m.abs (s.cpu c) = m.proj (a.cpu c) := by
  obtain ⟨a, hr, he⟩ := joined h
  exact ⟨a, inv_reach hr, fun w i hw => (rel_word m he hw i).symm, fun c => rel_cpu m he c⟩

/-- The roles read kept locals only (files/fd_inv.lean's
`heldF_proj`). -/
theorem heldF_proj (c : Cpu) : heldF (m.proj c) = heldF c := rfl

/-- The open-file count covers a CPU inside a call: a file's count is
the slots naming it in every table plus the references the CPUs hold,
a CPU of the joined program holding what fd.lean's program holds at
the place it is mapped to. -/
theorem open_file_count {s : Sys n} (h : Reach prog (init n) s) (x : Nat) (hx : 1 ≤ x) :
    s.g "fcnt" x =
      countBelow s.g "slot" x SB + cpuSum s.cpu (fun c => (heldF (m.abs c)).count x) := by
  obtain ⟨a, hi, hw, hc⟩ := joined_inv h
  rw [hw "fcnt" x rfl, countBelow_congr SB (fun j _ => hw "slot" j rfl), hi.fcount x hx]
  congr 1
  exact (cpuSum_congr (fun c => by simp only [hc c, heldF_proj])).symm

/-- A file is freed exactly when the last reference goes: at count
zero no slot names it and no CPU holds it, inside a call or out. -/
theorem freed_unnamed {s : Sys n} (h : Reach prog (init n) s) (x : Nat) (hx : 1 ≤ x)
    (hz : s.g "fcnt" x = 0) :
    (∀ j, j < SB → s.g "slot" j ≠ x) ∧ ∀ c, x ∉ heldF (m.abs (s.cpu c)) := by
  have e := open_file_count h x hx
  refine ⟨fun j hj hs => ?_, fun c hm => ?_⟩
  · have := countBelow_pos s.g "slot" x SB j hj hs; omega
  · have h1 := cpuSum_ge s.cpu (fun c => (heldF (m.abs c)).count x) c
    have h2 : 1 ≤ (heldF (m.abs (s.cpu c))).count x := Fd.count_pos_of_mem hm
    omega

/-- Inside a call, from the test that found a file to the put's first
instruction (the O_PATH test, the check, the position lock, the use,
each result's assignment), the CPU holds exactly the file it got. -/
theorem call_holds {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : m.φ (s.cpu c).pc = 450) : heldF (m.abs (s.cpu c)) = [(s.cpu c).l "f"] := by
  obtain ⟨a, hi, -, hc⟩ := joined_inv h
  have hpa : (a.cpu c).pc = 450 := by
    have := congrArg Cpu.pc (hc c); simp only [RMap.abs, RMap.proj] at this; rw [← this, hp]
  have hf : (a.cpu c).l "f" = (s.cpu c).l "f" := by
    have := congrArg (fun q => q.l "f") (hc c)
    simpa [RMap.abs, RMap.proj, RMap.locals, keep_f] using this.symm
  have hpf : (a.cpu c).l "pf" = (s.cpu c).l "pf" := by
    have := congrArg (fun q => q.l "pf") (hc c)
    simpa [RMap.abs, RMap.proj, RMap.locals, keep_pf] using this.symm
  have e := (hi.loc c).fPf (by omega)
  have e1 : heldF (m.abs (s.cpu c)) = [(m.abs (s.cpu c)).l "pf"] := by
    simp [heldF, Fd.putHeld, Fd.pfDropped, RMap.abs, hp]
  rw [e1]
  simp only [RMap.abs, RMap.locals, keep_pf, ite_true]
  rw [← hpf, ← e, hf]

/-- The file a call holds is a file: not NULL. -/
theorem call_file {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : inCall (s.cpu c).pc = true) : (s.cpu c).l "f" ≠ 0 :=
  nz_inv (by rw [← prog_eq]; exact h) c hp

/-- The file a call holds is not freed under it: its count is at
least one from the test that found it to the put. -/
theorem call_live {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hlt : (s.cpu c).pc < roundAt) (hp : m.φ (s.cpu c).pc = 450) :
    1 ≤ s.g "fcnt" ((s.cpu c).l "f") := by
  have hin : inCall (s.cpu c).pc = true := by simp [inCall, hlt, hp]
  have hf := call_file h c hin
  have e := open_file_count h ((s.cpu c).l "f") (by omega)
  have h1 := cpuSum_ge s.cpu (fun q => (heldF (m.abs q)).count ((s.cpu c).l "f")) c
  have h2 : (heldF (m.abs (s.cpu c))).count ((s.cpu c).l "f") = 1 := by
    rw [call_holds h c hp]; simp
  omega

/-! No `sorry` beneath the theorems. -/

/-- info: 'Files.CallsFd.joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms joined
/-- info: 'Files.CallsFd.open_file_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms open_file_count
/-- info: 'Files.CallsFd.call_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_live

end Files.CallsFd
