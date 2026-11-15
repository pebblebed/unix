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
  fd.lean's sixth operation holds at the place it is mapped to, one
  inside sys_close what its seventh holds, one inside sys_dup2 what
  its sixth or eighth holds, one inside sys_dup3 what its eighth
  holds, one inside sys_openat what its fifth holds, one inside sys_dup or
  sys_fcntl what its thirteenth holds, and one inside sys_pipe2,
  sys_pipe2_commit or sys_pipe2_abort, or between them at the
  dispatcher's copy, what its fourteenth holds;
* `call_holds`: from the test that found a file to the put, at every
  instruction of the O_PATH test, the check, the position lock and
  the use, that is exactly the file the call got;
* `call_file`, `call_live`: that file is one (not NULL), and its count
  is at least one: it is not freed under the call;
* `freed_unnamed`: at count zero no slot names a file and no CPU
  holds it, a CPU inside a call among them;
* `call_holds_hf`: inside sys_dup or sys_fcntl, from the test that
  found a file to its put or to the store that hands it to a slot,
  the CPU holds that file, which is one and whose count is at least
  one;
* `call_holds_ab`: inside sys_pipe2 and its second half, from the
  first reserve to the first put or the first commit, the CPU holds
  both files pipe_create made, and each count is at least one;
* `resv_own_at`: at each fd_commit and fd_unreserve of sys_pipe2's
  three, at the store that takes the mark away, the slot named is
  marked and is held reserved by this CPU and by no other. That is
  what fd.h requires of those functions' callers; here it is a
  theorem of the joined state, by fd.lean's `Inv.resv_own`, and no
  longer the callers' contract.

This is the preferred form of fdcall.lean's reference theorem: the
call's steps are the steps of fd.lean's sixth operation or stutters
over words its invariant does not read.

## How

A step of the joined program is answered, by its instruction's kind
(files/calls_fd_tab.lean's `cls`, checked of every instruction by
evaluation): by nothing (a stutter), by the same instruction (a
match), or at the named places by a run of fd.lean's program computed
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
  after the close with nothing to drop;
* `glue_xo`, at the second ghost after each of the six calls' puts:
  fd.lean's round makes its second choice, of neither of its last
  two operations, by choosing the value `op` already has (below 13
  through the round's first part: fd.lean's `opB`), so that no local
  changes.

For sys_dup and sys_fcntl (grain c16), onto fd.lean's thirteenth
operation, four more; sys_pipe2's three need none, every instruction
of theirs being a stutter or a match:

* `glue_cmd0`, `glue_pa`, at sys_dup's two ghosts: fd.lean's
  operation is sys_fcntl's text, and takes sys_dup as its F_DUPFD
  arm by choosing that request, and at the install that the file
  refuses nothing, then walking its test for a refusal and its test
  for a dup. That the request is still F_DUPFD there is a fact of
  the joined program (`cmd_inv`);
* `glue_br`, `glue_brJ`, at the test of the install's result: the
  call tests its own local and fd.lean's operation the install's,
  which are equal there (`cr_inv`).

For sys_dup2 and sys_dup3 (grain c17), onto fd.lean's sixth or
eighth operation, four more kinds:

* `glue_walkG`, at the ghost in the first call on the table: fd.lean's
  program chooses the operation, walks its chain of tests and passes
  the operation's test for a table, which the CPU has (`tab_inv`);
* `glue_ch`, where the call hands over a descriptor it compared:
  fd.lean's operation chooses that value, which is below the choice's
  bound (`xo_inv`);
* `glue_t225`, after fd_dup2: fd.lean's round ends with nothing to
  drop;
* the lookup's test for a file and the put's second choice are the
  six calls' (`glue_null`, `glue_xo`).

`tab_inv` and `xo_inv` are facts of regions of the text, by one lemma
(`region_gen`): a fact of some locals at a set of places that the
text enters only by an instruction making it true, or from inside by
one writing none of those locals.

For sys_openat (grain c17), onto fd.lean's fifth operation, three
more and a walk (`glue_walkG` again, at the open):

* `glue_go`, at the text's test of the open's answer, which is a
  function of the making's exchange (`go_inv`): fd.lean's operation
  tests the exchange, into its install with a file made, or to its
  round's end with none;
* `glue_gi`, at the test of the install's answer, which is fd.lean's
  (`cr_inv`) and a slot or an error (`r118_inv`, of fd.lean's
  program): fd.lean's test of it against FD_MAX goes the same way;
* `glue_gn`, after the put's record of the file: fd.lean's round
  walks to its drop of that file, which is one (`f_inv`, of fd.lean's
  program);
* the put's second choice is the six calls' (`glue_xo`).

Facts of the joined program's own states are needed and proved of
it directly, each from a check of the text (files/calls_fd_tab.lean,
with the kinds): at a call's test for a file `pf` is the file got
(`rec_inv`); and the two above, for sys_dup and sys_fcntl. That a
call's file is not NULL from its test to its put (`call_file`) is
fd.lean's: through the round's drop of a file the file to drop is
one (`pf_inv`, a fact of a region of fd.lean's text read with its
invariant at the place that enters it).

## What is not here

The program with the lock's real bodies in place of its specification:
this is of the lock's specification, as fd.lean's own step theorem is;
files/fd_inv.lean's refinement is of fd.lean's test and would be made
again for this one. x86-TSO likewise (files/fd_tso.lean). -/

set_option warningAsError true

namespace Files.CallsFd
open Model
open Files.Fd (progA progAL progA_eq Inv inv_reach LocOK heldF heldR SB)

variable {n : Nat}

/-! ## Two facts of the joined program -/

theorem mem_of_contains {l : List Nat} {a : Nat} (h : l.contains a = true) : a ∈ l := by
  simpa using h

/-- At a place of `T`, reached only from the assignment `x = y`, the
two locals are equal. -/
theorem rec_gen {T : List Nat} {x y : String} (hall : ∀ p, p < 1477 → recG T x y p = true)
    (hT0 : T.contains 0 = false) {s : Sys n} (h : Reach progL (init n) s) (i : Fin n)
    (hp : (s.cpu i).pc ∈ T) : (s.cpu i).l x = (s.cpu i).l y := by
  induction h with
  | refl =>
    have : T.contains 0 = true := by simpa [init] using hp
    rw [hT0] at this; cases this
  | @next s0 k v _ ih =>
    by_cases hik : i = k
    · subst hik
      cases hins : progL[(s0.cpu i).pc]? with
      | none => rw [step_none hins] at hp ⊢; exact ih hp
      | some ins =>
        have hlt := (List.getElem?_eq_some_iff.1 hins).1
        rw [progL_length] at hlt
        have hok := hall _ hlt
        unfold recG at hok
        simp only [hins, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', beq_iff_eq] at hok
        obtain ⟨hpl, hsucc⟩ := hok
        rw [step_plain hins hpl] at hp ⊢
        simp only [upd_same] at hp ⊢
        rcases hsucc _ (exec_pc_succs s0.g (s0.cpu i) v hpl) with hno | ⟨rfl, _⟩
        · have : T.contains (execInstr s0.g (s0.cpu i) v ins).2.pc = true := by
            simpa using hp
          rw [hno] at this; cases this
        · simp [execInstr, Expr.eval, upd_apply]
    · rw [step_cpu_other _ _ _ _ _ hik] at hp ⊢; exact ih hp

/-- At a call's test for a file, `pf` is the file the get answered. -/
theorem rec_inv {s : Sys n} (h : Reach progL (init n) s) (i : Fin n)
    (hp : (s.cpu i).pc ∈ glueNull ++ [glueGN]) : (s.cpu i).l "pf" = (s.cpu i).l "f" :=
  rec_gen rec_at (by decide) h i hp

theorem exec_keeps_local {x : String} {ins : Instr} (h : writesL x ins = false) (g : Store)
    (c : Cpu) (v : Nat) : (execInstr g c v ins).2.l x = c.l x := by
  cases ins <;> simp_all [writesL, execInstr, upd_apply] <;> (intro e; exact absurd e.symm h)

/-- At the test of an install's result, the caller's result is the
install's. -/
theorem cr_inv {s : Sys n} (h : Reach progL (init n) s) (i : Fin n)
    (hp : (s.cpu i).pc ∈ glueBrs ++ [glueGI]) : (s.cpu i).l "cr" = (s.cpu i).l "r" :=
  rec_gen cr_at (by decide) h i hp

theorem inDup0 : inDup 0 = false := by decide +kernel

/-- In sys_dup's arm, from its ghost to the install's, the request is
F_DUPFD. -/
theorem cmd_inv {s : Sys n} (h : Reach progL (init n) s) (i : Fin n)
    (hp : inDup (s.cpu i).pc = true) : (s.cpu i).l "cmd" = 0 := by
  induction h with
  | refl => rw [show ((init n).cpu i).pc = 0 from rfl, inDup0] at hp; cases hp
  | @next s0 k v _ ih =>
    by_cases hik : i = k
    · subst hik
      cases hins : progL[(s0.cpu i).pc]? with
      | none => rw [step_none hins] at hp ⊢; exact ih hp
      | some ins =>
        have hlt := (List.getElem?_eq_some_iff.1 hins).1
        rw [progL_length] at hlt
        have hok := cmd_at _ hlt
        unfold cmdAt at hok
        simp only [hins, Bool.and_eq_true, List.all_eq_true] at hok
        obtain ⟨hpl, hsucc⟩ := hok
        rw [step_plain hins hpl] at hp ⊢
        simp only [upd_same] at hp ⊢
        have hq := hsucc _ (exec_pc_succs s0.g (s0.cpu i) v hpl)
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hq
        rcases hq with (hno | ⟨hin, hw⟩) | ⟨rfl, _⟩
        · rw [hno] at hp; cases hp
        · rw [exec_keeps_local hw]; exact ih hin
        · simp [execInstr, Expr.eval]
    · rw [step_cpu_other _ _ _ _ _ hik] at hp ⊢; exact ih hp

/-! ## Facts of a region of a program's text (grain c17)

A local's value at a set of places `R`, from how the text enters them:
only by an instruction `E` admits (which makes the fact true), or from
inside by one that writes none of the locals the fact reads. One
lemma for every such fact, of the joined program and of fd.lean's. -/

theorem region_gen {P : List Instr} {R : Nat → Bool} {xs : List String}
    {E : Nat → Instr → Nat → Bool} {Q : Cpu → Prop} {Ok : Cpu → Prop}
    (hok : ∀ p ins, P[p]? = some ins → regOK P R xs E p = true)
    (hOk : ∀ s : Sys n, Reach P (init n) s → ∀ k, Ok (s.cpu k))
    (hinit : ∀ i, R ((init n).cpu i).pc = true → Q ((init n).cpu i))
    (hQ : ∀ c c' : Cpu, (∀ x ∈ xs, c'.l x = c.l x) → Q c → Q c')
    (hE : ∀ (g : Store) (c : Cpu) (v : Nat) (ins : Instr), Ok c → P[c.pc]? = some ins →
      E c.pc ins (execInstr g c v ins).2.pc = true → (R c.pc = true → Q c) →
      Q (execInstr g c v ins).2)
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
        simp only [hins, Bool.and_eq_true, List.all_eq_true] at hk
        obtain ⟨hpl, hsucc⟩ := hk
        rw [step_plain hins hpl] at hp ⊢
        simp only [upd_same] at hp ⊢
        have hq := hsucc _ (exec_pc_succs s0.g (s0.cpu i) v hpl)
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hq
        rcases hq with (hno | ⟨hin, hw⟩) | he
        · rw [hno] at hp; cases hp
        · exact hQ _ _ (fun x hx => exec_keeps_local (by simpa using hw x hx) _ _ _) (ih i hin)
        · exact hE _ _ _ _ (hOk s0 hr i) hins he (ih i)
    · rw [step_cpu_other _ _ _ _ _ hik] at hp ⊢; exact ih i hp

/-- Inside the arms of sys_dup2 and sys_dup3 (the calls that take
the table in the middle of their text), past the arm's test, the CPU
has a table. -/
theorem tab_inv {s : Sys n} (h : Reach progL (init n) s) (i : Fin n)
    (hp : inTab (s.cpu i).pc = true) : (s.cpu i).l "tab" ≠ 0 := by
  refine region_gen (P := progL) (R := inTab) (xs := ["tab"]) (E := eTab) (Q := fun c => c.l "tab" ≠ 0) (Ok := fun _ => True)
    (fun p ins hins => tab_at p (by
      have := (List.getElem?_eq_some_iff.1 hins).1; rw [progL_length] at this; exact this))
    (fun _ _ _ => trivial) (fun i h0 => by cases (show inTab 0 = false by decide) ▸ h0)
    (fun c c' he hq => by rw [he "tab" (by simp)]; exact hq) ?_ h i hp
  intro g c v ins _ _ he _
  cases ins with
  | br cd t =>
    simp only [eTab, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at he
    obtain ⟨⟨rfl, hq⟩, hne⟩ := he
    simp only [execInstr] at hq ⊢
    by_cases hcd : (Cond.ne (.var "tab") (.lit 0)).eval c = true
    · simpa [Cond.eval, Expr.eval] using hcd
    · simp only [hcd] at hq; exact absurd hq hne
  | _ => simp [eTab] at he

/-- The descriptors the test picks are below its choices' bound: the
only assignments to them are those choices. -/
theorem xo_inv {s : Sys n} (h : Reach progL (init n) s) (i : Fin n) :
    (s.cpu i).l "xo" < 1025 ∧ (s.cpu i).l "xn" < 1025 := by
  refine region_gen (P := progL) (R := fun _ => true) (xs := ["xo", "xn"]) (E := eCh)
    (Q := fun c => c.l "xo" < 1025 ∧ c.l "xn" < 1025) (Ok := fun _ => True)
    (fun p ins hins => xo_at p (by
      have := (List.getElem?_eq_some_iff.1 hins).1; rw [progL_length] at this; exact this))
    (fun _ _ _ => trivial) (fun _ _ => by simp [init])
    (fun c c' he hq => by rw [he "xo" (by simp), he "xn" (by simp)]; exact hq) ?_ h i rfl
  intro g c v ins _ _ he hq
  have hq := hq rfl
  simp only [eCh, Bool.or_eq_true, beq_iff_eq] at he
  rcases he with rfl | rfl <;> simp only [execInstr, Expr.eval, upd_apply] <;>
    refine ⟨?_, ?_⟩ <;> simp <;>
    first | exact hq.1 | exact hq.2 | (by_cases hv : v < 1025 <;> simp [hv])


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

theorem a2 : progAL[2]? = some (.br .tt 806) := by decide +kernel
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
theorem a458 : progAL[458]? = some (.choose "op" (.lit 16)) := by decide +kernel
theorem a459 : progAL[459]? = some (.br (.eq (.var "op") (.lit 13)) 584) := by decide +kernel
theorem a584 : progAL[584]? = some (.br (.eq (.var "op") (.lit 14)) 805) := by decide +kernel
theorem a805 : progAL[805]? = some (.jmp 2) := by decide +kernel
theorem a179 : progAL[179]? = some (.br (.eq (.var "op") (.lit 8)) 227) := by decide +kernel
theorem a180 : progAL[180]? = some (.br (.ne (.var "tab") (.lit 0)) 226) := by decide +kernel
theorem a225 : progAL[225]? = some (.jmp 226) := by decide +kernel
theorem a226 : progAL[226]? = some (.jmp 419) := by decide +kernel
theorem a464 : progAL[464]? = some (.choose "cmd" (.lit 1031)) := by decide +kernel
theorem a488 : progAL[488]? = some (.choose "rf" (.lit 2)) := by decide +kernel
theorem a489 : progAL[489]? = some (.br Fd.refusedA 497) := by decide +kernel
theorem a497 :
    progAL[497]? =
      some (.br (.or (.eq (.var "cmd") Fd.fDupfd) (.eq (.var "cmd") Fd.fDupfdCloexec)) 534) := by
  decide +kernel
theorem a525 : progAL[525]? = some (.br (Fd.isErr "r") 533) := by decide +kernel
theorem a533 : progAL[533]? = some (.jmp 583) := by decide +kernel

theorem keep_op : m.keepL "op" = true := by decide
theorem keep_f : m.keepL "f" = true := by decide
theorem keep_pf : m.keepL "pf" = true := by decide
theorem keep_tab : m.keepL "tab" = true := by decide
theorem keep_fdt : m.keepL "fdt" = true := by decide
theorem drop_g : m.keepL "g_" = false := by decide
theorem keep_cmd : m.keepL "cmd" = true := by decide
theorem keep_rf : m.keepL "rf" = true := by decide
theorem keep_r : m.keepL "r" = true := by decide
theorem keep_fd : m.keepL "fd" = true := by decide
theorem keep_hf : m.keepL "hf" = true := by decide
theorem keep_fa : m.keepL "fa" = true := by decide
theorem keep_fb : m.keepL "fb" = true := by decide
theorem keep_ok : m.keepL "ok" = true := by decide

/-- The open's answer as the text tests it: from its assignment to
the test, 0 exactly when the making's exchange found the file free. -/
theorem go_inv {s : Sys n} (h : Reach progL (init n) s) (i : Fin n)
    (hp : inGO (s.cpu i).pc = true) :
    (s.cpu i).l "cr" = 18446744073709551593 * (1 - (1 - (s.cpu i).l "ok")) := by
  refine region_gen (P := progL) (R := inGO) (xs := ["cr", "ok"])
    (E := fun p ins q => ins == enfI && q == p + 1)
    (Q := fun c => c.l "cr" = 18446744073709551593 * (1 - (1 - c.l "ok")))
    (Ok := fun _ => True)
    (fun p ins hins => go_at p (by
      have := (List.getElem?_eq_some_iff.1 hins).1; rw [progL_length] at this; exact this))
    (fun _ _ _ => trivial) (fun i h0 => by cases (show inGO 0 = false by decide) ▸ h0)
    (fun c c' he hq => by rw [he "cr" (by simp), he "ok" (by simp)]; exact hq) ?_ h i hp
  intro g c v ins _ _ he _
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨rfl, _⟩ := he
  simp [enfI, enfE, execInstr, Expr.eval]

/-- fd.lean's program's states, with its invariant of each CPU. -/
theorem abs_ok {s : Sys n} (h : Reach progAL (init n) s) (k : Fin n) : LocOK (s.cpu k) :=
  (inv_reach (by rw [progA_eq]; exact h)).loc k

theorem abs_lt {p : Nat} {ins : Instr} (h : progAL[p]? = some ins) : p < 806 := by
  have := (List.getElem?_eq_some_iff.1 h).1
  have e : progAL.length = 806 := by decide +kernel
  omega

theorem a82 : progAL[82]? = some (.br (.ne (.var "tab") (.lit 0)) 123) := by decide +kernel
theorem a86 : progAL[86]? = some (.br (.eq (.var "ok") (.lit 0)) 122) := by decide +kernel
theorem a88 : progAL[88]? = some (.assign "f" (.var "nf")) := by decide +kernel
theorem a111 : progAL[111]? = some (.jmp 118) := by decide +kernel
theorem a116 : progAL[116]? = some (.jmp 118) := by decide +kernel
theorem a117 : progAL[117]? = some (.assign "r" (.sym "ERR(EINVAL)" 18446744073709551594)) := by
  decide +kernel
theorem a118 : progAL[118]? = some (.br (.lt (.var "r") (.sym "FD_MAX" 1024)) 120) := by
  decide +kernel
theorem a119 : progAL[119]? = some (.jmp 121) := by decide +kernel
theorem a121 : progAL[121]? = some (.jmp 122) := by decide +kernel
theorem a122 : progAL[122]? = some (.jmp 123) := by decide +kernel
theorem a123 : progAL[123]? = some (.jmp 419) := by decide +kernel

/-- In fd.lean's fifth operation, where the install's three ways out
meet, its answer is a slot or an error. -/
theorem r118_inv {s : Sys n} (h : Reach progAL (init n) s) (i : Fin n)
    (hp : (s.cpu i).pc = 118) :
    (s.cpu i).l "r" < 1024 ∨ 18446744073709547521 ≤ (s.cpu i).l "r" := by
  refine region_gen (P := progAL) (R := fun q => q == 118) (xs := ["r"]) (E := eR118)
    (Q := fun c => c.l "r" < 1024 ∨ 18446744073709547521 ≤ c.l "r") (Ok := LocOK)
    (fun p ins hins => by have := abs_at p (abs_lt hins); simp only [absAt, Bool.and_eq_true] at this; exact this.1.1)
    (fun s h k => abs_ok h k) (fun i h0 => by simp [init] at h0)
    (fun c c' he hq => by rw [he "r" (by simp)]; exact hq) ?_ h i (by simp [hp])
  intro g c v ins hl hins he _
  simp only [eR118, Bool.or_eq_true, beq_iff_eq] at he
  rcases he with (e | e) | e <;> rw [e] at hins
  · rw [a111] at hins; cases hins; left; simpa [execInstr] using hl.rIn2 (by omega)
  · rw [a116] at hins; cases hins; right; have := hl.rIn (by omega); simp [execInstr]; omega
  · rw [a117] at hins; cases hins; right; simp [execInstr, Expr.eval]

/-- In fd.lean's fifth operation, from its `f = nf` to the drop its
round walks to, the file is one. -/
theorem f_inv {s : Sys n} (h : Reach progAL (init n) s) (i : Fin n)
    (hp : 89 ≤ (s.cpu i).pc ∧ (s.cpu i).pc ≤ 121) : (s.cpu i).l "f" ≠ 0 := by
  refine region_gen (P := progAL) (R := fun q => 89 ≤ q && q ≤ 121) (xs := ["f"]) (E := eF88)
    (Q := fun c => c.l "f" ≠ 0) (Ok := LocOK)
    (fun p ins hins => by have := abs_at p (abs_lt hins); simp only [absAt, Bool.and_eq_true] at this; exact this.1.2)
    (fun s h k => abs_ok h k) (fun i h0 => by simp [init] at h0)
    (fun c c' he hq => by rw [he "f" (by simp)]; exact hq) ?_ h i (by simp [hp])
  intro g c v ins hl hins he _
  simp only [eF88, beq_iff_eq] at he
  rw [he, a88] at hins; cases hins
  have := hl.nfB (by omega)
  simp [execInstr, Expr.eval]; omega

/-- Through the round's drop of a file, the file to drop is one. -/
theorem pf_inv {s : Sys n} (h : Reach progAL (init n) s) (i : Fin n)
    (hp : 449 ≤ (s.cpu i).pc ∧ (s.cpu i).pc ≤ 455) : (s.cpu i).l "pf" ≠ 0 := by
  refine region_gen (P := progAL) (R := fun q => 449 ≤ q && q ≤ 455) (xs := ["pf"]) (E := ePf)
    (Q := fun c => c.l "pf" ≠ 0) (Ok := LocOK)
    (fun p ins hins => by have := abs_at p (abs_lt hins); simp only [absAt, Bool.and_eq_true] at this; exact this.2)
    (fun s h k => abs_ok h k) (fun i h0 => by simp [init] at h0)
    (fun c c' he hq => by rw [he "pf" (by simp)]; exact hq) ?_ h i (by simp [hp])
  intro g c v ins _ hins he _
  simp only [ePf, Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨e, hq⟩ := he
  rw [e, a448] at hins; cases hins
  simp only [execInstr, e] at hq ⊢
  by_cases hcd : (Cond.ne (.var "pf") (.lit 0)).eval c = true
  · simpa [Cond.eval, Expr.eval] using hcd
  · simp [hcd] at hq


/-- Two runs, one after the other. -/
theorem lrun_trans {P : List Instr} {g : Store} :
    ∀ (vs ws : List Nat) (c c1 c2 : Cpu), lrun P g c vs = some c1 → lrun P g c1 ws = some c2 →
      lrun P g c (vs ++ ws) = some c2 := by
  intro vs
  induction vs with
  | nil => intro ws c c1 c2 h1 h2; simp only [lrun, Option.some.injEq] at h1; subst h1; exact h2
  | cons v vs ih =>
    intro ws c c1 c2 h1 h2
    simp only [lrun, List.cons_append] at h1 ⊢
    cases hins : P[c.pc]? with
    | none => simp [hins] at h1
    | some ins =>
      simp only [hins] at h1 ⊢
      by_cases hl : isLoc ins = true
      · simp only [hl, ite_true] at h1 ⊢; exact ih ws _ c1 c2 h1 h2
      · simp [hl] at h1

/-- The round's end from its second choice: fd.lean's program chooses
neither of its last two operations (the value `op` has, below 13:
its `opB`) and is at the loop's jump. -/
theorem tail458 {g : Store} {c0 : Cpu} (hp : c0.pc = 458) (hop : c0.l "op" < 13) :
    lrun progAL g c0 [c0.l "op", 0, 0, 0] = some { pc := 2, id := c0.id, l := c0.l } := by
  have h16 : c0.l "op" < 16 := by omega
  have h13 : (c0.l "op" = 13) = False := by simp; omega
  have h14 : (c0.l "op" = 14) = False := by simp; omega
  simp [lrun, hp, a458, a459, a584, a805, isLoc, execInstr, Expr.eval, Cond.eval, h16, h13, h14,
    upd_eq_self]

/-- The same from the round's test for a file to drop, with none: to
its next round's choice. -/
theorem tail448 {g : Store} {c0 : Cpu} (hp : c0.pc = 448) (hpf : c0.l "pf" = 0)
    (hop : c0.l "op" < 13) :
    lrun progAL g c0 [0, c0.l "op", 0, 0, 0, 0] = some { pc := 3, id := c0.id, l := c0.l } := by
  have h1 : lrun progAL g c0 [0] = some { pc := 458, id := c0.id, l := c0.l } := by
    simp [lrun, hp, a448, isLoc, execInstr, Expr.eval, Cond.eval, hpf]
  have h2 := tail458 (g := g) (c0 := { pc := 458, id := c0.id, l := c0.l }) rfl hop
  have h3 : lrun progAL g { pc := 2, id := c0.id, l := c0.l } [0] =
      some { pc := 3, id := c0.id, l := c0.l } := by
    simp [lrun, a2, isLoc, execInstr, Cond.eval]
  exact lrun_trans [0] _ _ _ _ h1 (lrun_trans _ [0] _ _ _ h2 h3)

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
  · refine ⟨[0, 0, 0] ++ [0, (a.cpu k).l "op", 0, 0, 0, 0], ?_⟩
    have h1 : lrun progAL a.g (a.cpu k) [0, 0, 0] =
        some { pc := 448, id := (a.cpu k).id, l := (a.cpu k).l } := by
      simp [lrun, hpa, a125, a147, a419, isLoc, execInstr, Expr.eval, Cond.eval, htab, ht, hpt]
    have hrun := lrun_trans _ _ _ _ _ h1 (tail448 rfl hpf (hI.opB (by omega)))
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
  · refine ⟨[0, 0, 0] ++ [0, (a.cpu k).l "op", 0, 0, 0, 0], ?_⟩
    have h1 : lrun progAL a.g (a.cpu k) [0, 0, 0] =
        some { pc := 448, id := (a.cpu k).id, l := (a.cpu k).l } := by
      simp [lrun, hpa, a146, a147, a419, isLoc, execInstr, Expr.eval, Cond.eval, hpt]
    have hrun := lrun_trans _ _ _ _ _ h1 (tail448 rfl (by rw [hpf, hf]) (hI.opB (by omega)))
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

/-- After a call's put, the second of its three ghosts: fd.lean's
round makes its second choice, of neither operation, and stands at
the loop's jump. -/
theorem glue_xo {c a : Sys n} {k : Fin n} {v : Nat} (he : m.absS c = m.projS a)
    (hI : LocOK (a.cpu k)) (hp : (c.cpu k).pc ∈ glueXo) :
    ∃ vs, m.absS (step progL c k v) = m.projS (stepsK progAL k a vs) := by
  have hx := List.all_eq_true.1 glueXo_ok _ hp
  unfold xoAt at hx
  simp only [Bool.and_eq_true, beq_iff_eq] at hx
  obtain ⟨⟨hins, hφ⟩, hφ1⟩ := hx
  have hpa : (a.cpu k).pc = 458 := by rw [rel_pc m he k]; exact hφ
  refine ⟨[(a.cpu k).l "op", 0, 0, 0], ?_⟩
  rw [stepsK_lrun' a k (tail458 hpa (hI.opB (by omega))), step_plain hins rfl]
  refine rel_set he rfl (Cpu.ext' ?_ ?_ ?_)
  · simp only [RMap.abs, RMap.proj, execInstr]; exact hφ1
  · exact (rel_id m he k).symm
  · simp only [RMap.abs, RMap.proj, execInstr]
    rw [m.locals_upd_unkept drop_g]; exact (rel_locals m he k).symm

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
  · refine ⟨[0, 0, 0] ++ [0, (a.cpu k).l "op", 0, 0, 0, 0], ?_⟩
    have h1 : lrun progAL a.g (a.cpu k) [0, 0, 0] =
        some { pc := 448, id := (a.cpu k).id, l := (a.cpu k).l } := by
      simp [lrun, hpa, a149, a178, a419, isLoc, execInstr, Expr.eval, Cond.eval, htab, ht, hpt]
    have hrun := lrun_trans _ _ _ _ _ h1 (tail448 rfl hpf (hI.opB (by omega)))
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

/-! ## sys_dup's and sys_fcntl's places -/

/-- sys_dup's ghost `cmd = 0`: fd.lean's operation chooses the request
F_DUPFD. -/
theorem glue_cmd0 {c a : Sys n} {k : Fin n} {v : Nat} (he : m.absS c = m.projS a)
    (hp : (c.cpu k).pc = glueCmd0) :
    ∃ vs, m.absS (step progL c k v) = m.projS (stepsK progAL k a vs) := by
  obtain ⟨hins, hφ, hφ1⟩ := glueCmd0_ok
  have hins' : progL[(c.cpu k).pc]? = some (.assign "cmd" (.lit 0)) := by rw [hp]; exact hins
  have hpa : (a.cpu k).pc = 464 := by rw [rel_pc m he k, hp]; exact hφ
  refine ⟨[0], ?_⟩
  have hrun : lrun progAL a.g (a.cpu k) [0] =
      some { pc := 465, id := (a.cpu k).id, l := upd (a.cpu k).l "cmd" 0 } := by
    simp [lrun, hpa, a464, isLoc, execInstr, Expr.eval]
  rw [stepsK_lrun' a k hrun, step_plain hins' rfl]
  refine rel_set he rfl (Cpu.ext' ?_ ?_ ?_)
  · simp only [RMap.abs, RMap.proj, execInstr]; rw [hp]; exact hφ1
  · exact (rel_id m he k).symm
  · simp only [RMap.abs, RMap.proj, execInstr, Expr.eval]
    rw [m.locals_upd_kept keep_cmd, m.locals_upd_kept keep_cmd, rel_locals m he k]

/-- sys_dup's ghost at its install: fd.lean's operation chooses that
the file refuses nothing, and with the request F_DUPFD (`cmd_inv`)
passes its test for a refusal and its test for a dup, to the install. -/
theorem glue_pa {c a : Sys n} {k : Fin n} {v : Nat} (he : m.absS c = m.projS a)
    (hC : (c.cpu k).l "cmd" = 0) (hp : (c.cpu k).pc = gluePa) :
    ∃ vs, m.absS (step progL c k v) = m.projS (stepsK progAL k a vs) := by
  obtain ⟨hins, hφ, hφ1⟩ := gluePa_ok
  have hins' : progL[(c.cpu k).pc]? = some (.assign "rf" (.lit 0)) := by rw [hp]; exact hins
  have hpa : (a.cpu k).pc = 488 := by rw [rel_pc m he k, hp]; exact hφ
  have hcmd : (a.cpu k).l "cmd" = 0 := by rw [rel_local m he k keep_cmd]; exact hC
  refine ⟨[0, 0, 0], ?_⟩
  have hrun : lrun progAL a.g (a.cpu k) [0, 0, 0] =
      some { pc := 498, id := (a.cpu k).id, l := upd (a.cpu k).l "rf" 0 } := by
    simp [lrun, hpa, a488, a489, a497, isLoc, execInstr, Expr.eval, Cond.eval, Fd.refusedA,
      Fd.fDupfd, Fd.fDupfdCloexec, Fd.fGetfd, Fd.fSetfd, Fd.fGetfl, Fd.v, hcmd]
  rw [stepsK_lrun' a k hrun, step_plain hins' rfl]
  refine rel_set he rfl (Cpu.ext' ?_ ?_ ?_)
  · simp only [RMap.abs, RMap.proj, execInstr]; rw [hp]; exact hφ1
  · exact (rel_id m he k).symm
  · simp only [RMap.abs, RMap.proj, execInstr, Expr.eval]
    rw [m.locals_upd_kept keep_rf, m.locals_upd_kept keep_rf, rel_locals m he k]

/-- The test of an install's result: the caller's result is the
install's (`cr_inv`), so fd.lean's test of its own goes the same
way; `j` is where its far side goes on (sys_dup's has one more jump
of fd.lean's program before the call's end). -/
theorem glue_brG {c a : Sys n} {k : Fin n} {v : Nat} (he : m.absS c = m.projS a)
    (hCR : (c.cpu k).l "cr" = (c.cpu k).l "r") {q j : Nat} {vs : List Nat}
    (hins : progL[(c.cpu k).pc]? = some (.br isErrCr q)) (hφ : m.φ (c.cpu k).pc = 525)
    (hφ1 : m.φ ((c.cpu k).pc + 1) = 526) (hφq : m.φ q = j)
    (hj : ∀ c0 : Cpu, lrun progAL a.g { pc := 533, id := c0.id, l := c0.l } vs =
      some { pc := j, id := c0.id, l := c0.l }) :
    ∃ vs, m.absS (step progL c k v) = m.projS (stepsK progAL k a vs) := by
  have hpa : (a.cpu k).pc = 525 := by rw [rel_pc m he k]; exact hφ
  have hr : (a.cpu k).l "r" = (c.cpu k).l "cr" := by rw [rel_local m he k keep_r]; exact hCR.symm
  by_cases hc : 18446744073709547520 < (c.cpu k).l "cr"
  · refine ⟨[0], ?_⟩
    have hrun : lrun progAL a.g (a.cpu k) [0] =
        some { pc := 526, id := (a.cpu k).id, l := (a.cpu k).l } := by
      simp [lrun, hpa, a525, isLoc, execInstr, Expr.eval, Cond.eval, Fd.isErr, hr, hc]
    rw [stepsK_lrun' a k hrun, step_plain hins rfl]
    refine rel_set he rfl (Cpu.ext' ?_ ?_ ?_)
    · simp only [RMap.abs, RMap.proj, execInstr, Cond.eval, Expr.eval, isErrCr]
      simpa [hc] using hφ1
    · exact (rel_id m he k).symm
    · exact (rel_locals m he k).symm
  · refine ⟨[0] ++ vs, ?_⟩
    have h1 : lrun progAL a.g (a.cpu k) [0] =
        some { pc := 533, id := (a.cpu k).id, l := (a.cpu k).l } := by
      simp [lrun, hpa, a525, isLoc, execInstr, Expr.eval, Cond.eval, Fd.isErr, hr, hc]
    have hrun := lrun_trans _ _ _ _ _ h1 (hj (a.cpu k))
    rw [stepsK_lrun' a k hrun, step_plain hins rfl]
    refine rel_set he rfl (Cpu.ext' ?_ ?_ ?_)
    · simp only [RMap.abs, RMap.proj, execInstr, Cond.eval, Expr.eval, isErrCr]
      simpa [hc] using hφq
    · exact (rel_id m he k).symm
    · exact (rel_locals m he k).symm

theorem glue_br {c a : Sys n} {k : Fin n} {v : Nat} (he : m.absS c = m.projS a)
    (hCR : (c.cpu k).l "cr" = (c.cpu k).l "r") (hp : (c.cpu k).pc = glueBr) :
    ∃ vs, m.absS (step progL c k v) = m.projS (stepsK progAL k a vs) := by
  obtain ⟨q, hins, hφ, hφ1, hφq⟩ := glueBr_ok
  exact glue_brG (vs := []) he hCR (by rw [hp]; exact hins) (by rw [hp]; exact hφ)
    (by rw [hp]; exact hφ1) hφq (fun _ => rfl)

theorem glue_brJ {c a : Sys n} {k : Fin n} {v : Nat} (he : m.absS c = m.projS a)
    (hCR : (c.cpu k).l "cr" = (c.cpu k).l "r") (hp : (c.cpu k).pc = glueBrJ) :
    ∃ vs, m.absS (step progL c k v) = m.projS (stepsK progAL k a vs) := by
  obtain ⟨q, hins, hφ, hφ1, hφq⟩ := glueBrJ_ok
  exact glue_brG (vs := [0]) he hCR (by rw [hp]; exact hins) (by rw [hp]; exact hφ)
    (by rw [hp]; exact hφ1) hφq (fun _ => by simp [lrun, a533, isLoc, execInstr])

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
  refine ⟨[0, 0, 0] ++ [0, (a.cpu k).l "op", 0, 0, 0, 0], ?_⟩
  have h1 : lrun progAL a.g (a.cpu k) [0, 0, 0] =
      some { pc := 448, id := (a.cpu k).id, l := (a.cpu k).l } := by
    simp [lrun, hpa, a177, a178, a419, isLoc, execInstr, Expr.eval, Cond.eval, hpt]
  have hrun := lrun_trans _ _ _ _ _ h1 (tail448 rfl hpf (hI.opB (by omega)))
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

/-! ## sys_dup2's and sys_dup3's places (grain c17) -/

/-- At a call's ghost `op = j`: fd.lean's program chooses that
operation, walks its chain of tests and, the CPU having a table
(`tab_inv`), passes the operation's test for one. -/
theorem glue_walkG {c a : Sys n} {k : Fin n} {v j q : Nat} {vs : List Nat}
    (he : m.absS c = m.projS a)
    (hins : progL[(c.cpu k).pc]? = some (.assign "op" (.lit j)))
    (hφ : m.φ (c.cpu k).pc = 3) (hφ1 : m.φ ((c.cpu k).pc + 1) = q)
    (htab : (c.cpu k).l "tab" ≠ 0)
    (hrun : ∀ c0 : Cpu, c0.pc = 3 → c0.l "tab" ≠ 0 →
      lrun progAL a.g c0 vs = some { pc := q, id := c0.id, l := upd c0.l "op" j }) :
    ∃ vs, m.absS (step progL c k v) = m.projS (stepsK progAL k a vs) := by
  have hpa : (a.cpu k).pc = 3 := by rw [rel_pc m he k]; exact hφ
  have ht : (a.cpu k).l "tab" ≠ 0 := by rw [rel_local m he k keep_tab]; exact htab
  refine ⟨vs, ?_⟩
  rw [stepsK_lrun' a k (hrun _ hpa ht), step_plain hins rfl]
  refine rel_set he rfl (Cpu.ext' ?_ ?_ ?_)
  · simp only [RMap.abs, RMap.proj, execInstr]; exact hφ1
  · exact (rel_id m he k).symm
  · simp only [RMap.abs, RMap.proj, execInstr, Expr.eval]
    rw [m.locals_upd_kept keep_op, m.locals_upd_kept keep_op, rel_locals m he k]

/-- The call hands over a descriptor the test picked: fd.lean's
operation chooses that value (below the choice's bound: `xo_inv`). -/
theorem glue_ch {c a : Sys n} {k : Fin n} {v : Nat} (he : m.absS c = m.projS a)
    {x y : String} {N p : Nat}
    (hins : progL[(c.cpu k).pc]? = some (.assign x (.var y)))
    (hφ : m.φ (c.cpu k).pc = p) (hφ1 : m.φ ((c.cpu k).pc + 1) = p + 1)
    (hA : progAL[p]? = some (.choose x (.lit N))) (hx : m.keepL x = true)
    (hy : (c.cpu k).l y < N) :
    ∃ vs, m.absS (step progL c k v) = m.projS (stepsK progAL k a vs) := by
  have hpa : (a.cpu k).pc = p := by rw [rel_pc m he k]; exact hφ
  have hrun : lrun progAL a.g (a.cpu k) [(c.cpu k).l y] =
      some { pc := p + 1, id := (a.cpu k).id, l := upd (a.cpu k).l x ((c.cpu k).l y) } := by
    simp [lrun, hpa, hA, isLoc, execInstr, Expr.eval, hy]
  refine ⟨[(c.cpu k).l y], ?_⟩
  rw [stepsK_lrun' a k hrun, step_plain hins rfl]
  refine rel_set he rfl (Cpu.ext' ?_ ?_ ?_)
  · simp only [RMap.abs, RMap.proj, execInstr]; exact hφ1
  · exact (rel_id m he k).symm
  · simp only [RMap.abs, RMap.proj, execInstr, Expr.eval]
    rw [m.locals_upd_kept hx, m.locals_upd_kept hx, rel_locals m he k]

/-- After fd.lean's dup2: its round ends with nothing to drop. -/
theorem glue_t225 {c a : Sys n} {k : Fin n} {v : Nat} (he : m.absS c = m.projS a)
    (hI : LocOK (a.cpu k))
    (hins : progL[(c.cpu k).pc]? = some (.assign "g_" (.lit 0)))
    (hφ : m.φ (c.cpu k).pc = 225) (hφ1 : m.φ ((c.cpu k).pc + 1) = 3) :
    ∃ vs, m.absS (step progL c k v) = m.projS (stepsK progAL k a vs) := by
  have hpa : (a.cpu k).pc = 225 := by rw [rel_pc m he k]; exact hφ
  have hpt : (a.cpu k).l "pt" = 0 := hI.ptZ (by omega)
  have hpf : (a.cpu k).l "pf" = 0 := hI.pfZ (by omega)
  refine ⟨[0, 0, 0] ++ [0, (a.cpu k).l "op", 0, 0, 0, 0], ?_⟩
  have h1 : lrun progAL a.g (a.cpu k) [0, 0, 0] =
      some { pc := 448, id := (a.cpu k).id, l := (a.cpu k).l } := by
    simp [lrun, hpa, a225, a226, a419, isLoc, execInstr, Expr.eval, Cond.eval, hpt]
  have hrun := lrun_trans _ _ _ _ _ h1 (tail448 rfl hpf (hI.opB (by omega)))
  rw [stepsK_lrun' a k hrun, step_plain hins rfl]
  refine rel_set he rfl (Cpu.ext' ?_ ?_ ?_)
  · simp only [RMap.abs, RMap.proj, execInstr]; exact hφ1
  · exact (rel_id m he k).symm
  · simp only [RMap.abs, RMap.proj, execInstr]
    rw [m.locals_upd_unkept drop_g]; exact (rel_locals m he k).symm

theorem walkAt_spec {j q p : Nat} (h : walkAt j q p = true) :
    progL[p]? = some (.assign "op" (.lit j)) ∧ m.φ p = 3 ∧ m.φ (p + 1) = q ∧ inTab p = true := by
  simp only [walkAt, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem chAt_spec {p : Nat} (h : chAt p = true) :
    ∃ x y, progL[p]? = some (.assign x (.var y)) ∧ (y = "xo" ∨ y = "xn") ∧
      progAL[m.φ p]? = some (.choose x (.lit 1025)) ∧ m.φ (p + 1) = m.φ p + 1 ∧ m.keepL x = true := by
  unfold chAt at h
  split at h
  · rename_i x y heq
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hy, hA⟩, h1⟩, hx⟩ := h
    exact ⟨x, y, heq, hy, hA, h1, hx⟩
  · cases h

theorem t225At_spec {p : Nat} (h : t225At p = true) :
    progL[p]? = some (.assign "g_" (.lit 0)) ∧ m.φ p = 225 ∧ m.φ (p + 1) = 3 := by
  simp only [t225At, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩



/-! ## sys_openat's places (grain c17) -/

/-- The text's test of the open's answer, which is a function of the
making's exchange (`go_inv`): fd.lean's operation tests its exchange,
into its install with a file made, or to the round's end with none
and nothing to drop. -/
theorem glue_go {c a : Sys n} {k : Fin n} {v : Nat} (he : m.absS c = m.projS a)
    (hI : LocOK (a.cpu k))
    (hcr : (c.cpu k).l "cr" = 18446744073709551593 * (1 - (1 - (c.cpu k).l "ok")))
    (hp : (c.cpu k).pc = glueGO) :
    ∃ vs, m.absS (step progL c k v) = m.projS (stepsK progAL k a vs) := by
  obtain ⟨q, hins, hφ, hφ1, hφq, -⟩ := glueGO_ok
  have hins' : progL[(c.cpu k).pc]? = some (.br notErrCr q) := by rw [hp]; exact hins
  have hpa : (a.cpu k).pc = 86 := by rw [rel_pc m he k, hp]; exact hφ
  have hok : (a.cpu k).l "ok" = (c.cpu k).l "ok" := rel_local m he k keep_ok
  have hpt : (a.cpu k).l "pt" = 0 := hI.ptZ (by omega)
  have hpf : (a.cpu k).l "pf" = 0 := hI.pfZ (by omega)
  by_cases h0 : (c.cpu k).l "ok" = 0
  · have hc0 : (c.cpu k).l "cr" = 0 := by rw [hcr, h0]
    refine ⟨[0], ?_⟩
    have hrun : lrun progAL a.g (a.cpu k) [0] =
        some { pc := 87, id := (a.cpu k).id, l := (a.cpu k).l } := by
      simp [lrun, hpa, a86, isLoc, execInstr, Expr.eval, Cond.eval, hok, h0]
    rw [stepsK_lrun' a k hrun, step_plain hins' rfl]
    refine rel_set he rfl (Cpu.ext' ?_ ?_ ?_)
    · simp only [RMap.abs, RMap.proj, execInstr, Cond.eval, Expr.eval, notErrCr]
      rw [hp]; simpa [hc0, hp] using hφ1
    · exact (rel_id m he k).symm
    · exact (rel_locals m he k).symm
  · have hc1 : (c.cpu k).l "cr" = 18446744073709551593 := by rw [hcr]; omega
    refine ⟨[0, 0, 0, 0] ++ [0, (a.cpu k).l "op", 0, 0, 0, 0], ?_⟩
    have h1 : lrun progAL a.g (a.cpu k) [0, 0, 0, 0] =
        some { pc := 448, id := (a.cpu k).id, l := (a.cpu k).l } := by
      simp [lrun, hpa, a86, a122, a123, a419, isLoc, execInstr, Expr.eval, Cond.eval, hok, h0, hpt]
    have hrun := lrun_trans _ _ _ _ _ h1 (tail448 rfl hpf (hI.opB (by omega)))
    rw [stepsK_lrun' a k hrun, step_plain hins' rfl]
    refine rel_set he rfl (Cpu.ext' ?_ ?_ ?_)
    · simp only [RMap.abs, RMap.proj, execInstr, Cond.eval, Expr.eval, notErrCr, hc1]
      simpa using hφq
    · exact (rel_id m he k).symm
    · exact (rel_locals m he k).symm

/-- The text's test of the install's answer, which is fd.lean's
(`cr_inv`) and a slot or an error (`r118_inv`): fd.lean's operation
tests it against FD_MAX the same way, to its record of the file to
drop, or to the round's end with nothing to drop. -/
theorem glue_gi {c a : Sys n} {k : Fin n} {v : Nat} (he : m.absS c = m.projS a)
    (ha : Reach progAL (init n) a) (hI : LocOK (a.cpu k))
    (hCR : (c.cpu k).l "cr" = (c.cpu k).l "r") (hp : (c.cpu k).pc = glueGI) :
    ∃ vs, m.absS (step progL c k v) = m.projS (stepsK progAL k a vs) := by
  obtain ⟨q, hins, hφ, hφ1, hφq⟩ := glueGI_ok
  have hins' : progL[(c.cpu k).pc]? = some (.br isErrCr q) := by rw [hp]; exact hins
  have hpa : (a.cpu k).pc = 118 := by rw [rel_pc m he k, hp]; exact hφ
  have hr : (a.cpu k).l "r" = (c.cpu k).l "cr" := by rw [rel_local m he k keep_r]; exact hCR.symm
  have hR := r118_inv ha k hpa
  have hpt : (a.cpu k).l "pt" = 0 := hI.ptZ (by omega)
  have hpf : (a.cpu k).l "pf" = 0 := hI.pfZ (by omega)
  by_cases hc : 18446744073709547520 < (c.cpu k).l "cr"
  · have hn : ¬ (a.cpu k).l "r" < 1024 := by omega
    refine ⟨[0], ?_⟩
    have hrun : lrun progAL a.g (a.cpu k) [0] =
        some { pc := 120, id := (a.cpu k).id, l := (a.cpu k).l } := by
      simp [lrun, hpa, a118, isLoc, execInstr, Expr.eval, Cond.eval, hn]
    rw [stepsK_lrun' a k hrun, step_plain hins' rfl]
    refine rel_set he rfl (Cpu.ext' ?_ ?_ ?_)
    · simp only [RMap.abs, RMap.proj, execInstr, Cond.eval, Expr.eval, isErrCr]
      rw [hp]; simpa [hc, hp] using hφ1
    · exact (rel_id m he k).symm
    · exact (rel_locals m he k).symm
  · have hy : (a.cpu k).l "r" < 1024 := by omega
    refine ⟨[0, 0, 0, 0, 0, 0] ++ [0, (a.cpu k).l "op", 0, 0, 0, 0], ?_⟩
    have h1 : lrun progAL a.g (a.cpu k) [0, 0, 0, 0, 0, 0] =
        some { pc := 448, id := (a.cpu k).id, l := (a.cpu k).l } := by
      simp [lrun, hpa, a118, a119, a121, a122, a123, a419, isLoc, execInstr, Expr.eval, Cond.eval,
        hy, hpt]
    have hrun := lrun_trans _ _ _ _ _ h1 (tail448 rfl hpf (hI.opB (by omega)))
    rw [stepsK_lrun' a k hrun, step_plain hins' rfl]
    refine rel_set he rfl (Cpu.ext' ?_ ?_ ?_)
    · simp only [RMap.abs, RMap.proj, execInstr, Cond.eval, Expr.eval, isErrCr]
      simpa [hc] using hφq
    · exact (rel_id m he k).symm
    · exact (rel_locals m he k).symm

/-- After the put's record of the file (`pf = f`, the text's `rec_inv`):
fd.lean's round walks to its drop of that file, which is one
(`f_inv`), and stands at the put's first instruction. -/
theorem glue_gn {c a : Sys n} {k : Fin n} {v : Nat} (he : m.absS c = m.projS a)
    (ha : Reach progAL (init n) a) (hI : LocOK (a.cpu k))
    (hPF : (c.cpu k).l "pf" = (c.cpu k).l "f") (hp : (c.cpu k).pc = glueGN) :
    ∃ vs, m.absS (step progL c k v) = m.projS (stepsK progAL k a vs) := by
  obtain ⟨hins, hφ, hφ1⟩ := glueGN_ok
  have hins' : progL[(c.cpu k).pc]? = some (.assign "g_" (.lit 0)) := by rw [hp]; exact hins
  have hpa : (a.cpu k).pc = 121 := by rw [rel_pc m he k, hp]; exact hφ
  have hpf : (a.cpu k).l "pf" = (a.cpu k).l "f" := by
    rw [rel_local m he k keep_pf, rel_local m he k keep_f]; exact hPF
  have hF : (a.cpu k).l "f" ≠ 0 := f_inv ha k (by omega)
  have hpt : (a.cpu k).l "pt" = 0 := hI.ptZ (by omega)
  refine ⟨[0, 0, 0, 0, 0, 0], ?_⟩
  have hrun : lrun progAL a.g (a.cpu k) [0, 0, 0, 0, 0, 0] =
      some { pc := 450, id := (a.cpu k).id, l := (a.cpu k).l } := by
    simp [lrun, hpa, a121, a122, a123, a419, a448, a449, isLoc, execInstr, Expr.eval, Cond.eval,
      hpt, hpf, hF, upd_eq_self]
  rw [stepsK_lrun' a k hrun, step_plain hins' rfl]
  refine rel_set he rfl (Cpu.ext' ?_ ?_ ?_)
  · simp only [RMap.abs, RMap.proj, execInstr]; rw [hp]; exact hφ1
  · exact (rel_id m he k).symm
  · simp only [RMap.abs, RMap.proj, execInstr]
    rw [m.locals_upd_unkept drop_g]; exact (rel_locals m he k).symm

/-! ## The simulation -/

theorem sim_step (c a : Sys n) (k : Fin n) (v : Nat) (hc : Reach progL (init n) c)
    (ha : Reach progAL (init n) a) (he : m.absS c = m.projS a) :
    ∃ a', Reach progAL (init n) a' ∧ m.absS (step progL c k v) = m.projS a' := by
  cases hins : progL[(c.cpu k).pc]? with
  | none => exact ⟨a, ha, by rw [step_none hins]; exact he⟩
  | some ins =>
    have hlt : (c.cpu k).pc < 1477 := by
      have := (List.getElem?_eq_some_iff.1 hins).1
      rw [progL_length] at this; exact this
    have hcl := cls_all _ hlt
    unfold cls at hcl
    simp only [hins, Bool.or_eq_true, beq_iff_eq] at hcl
    have hI : Inv a := inv_reach (by rw [progA_eq]; exact ha)
    rcases hcl with ((((((((((((((((((((((hs | hm) | hop) | htab) | hnull) | hop7) | htab7) |
      hsame) | hbrf) | htail) | hdead) | hxo) | hcmd) | hpa) | hbr) | hbrj) | hw6) | hw8) | hch) |
      ht225) | hw5) | hgo) | hgi) | hgn
    · exact ⟨a, ha, stutter_rel m he hins hs⟩
    · obtain ⟨insA, hA, hk⟩ := matchOK_abs hm
      rw [← rel_pc m he k] at hA
      exact ⟨step progAL a k v, Reach.next k v ha, match_rel m he hins hm hA hk⟩
    · obtain ⟨vs, h⟩ := glue_op6 (v := v) he hop
      exact ⟨_, ha.stepsK k vs, h⟩
    · obtain ⟨vs, h⟩ := glue_tab6 (v := v) he (hI.loc k) htab
      exact ⟨_, ha.stepsK k vs, h⟩
    · have hmem := mem_of_contains hnull
      obtain ⟨vs, h⟩ := glue_null (v := v) he (hI.loc k) (rec_inv hc k (List.mem_append_left _ hmem)) hmem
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
    · obtain ⟨vs, h⟩ := glue_xo (v := v) he (hI.loc k) (mem_of_contains hxo)
      exact ⟨_, ha.stepsK k vs, h⟩
    · obtain ⟨vs, h⟩ := glue_cmd0 (v := v) he hcmd
      exact ⟨_, ha.stepsK k vs, h⟩
    · have hin : inDup (c.cpu k).pc = true := by rw [hpa]; decide
      obtain ⟨vs, h⟩ := glue_pa (v := v) he (cmd_inv hc k hin) hpa
      exact ⟨_, ha.stepsK k vs, h⟩
    · have hmem : (c.cpu k).pc ∈ glueBrs := by rw [hbr]; decide
      obtain ⟨vs, h⟩ := glue_br (v := v) he (cr_inv hc k (List.mem_append_left _ hmem)) hbr
      exact ⟨_, ha.stepsK k vs, h⟩
    · have hmem : (c.cpu k).pc ∈ glueBrs := by rw [hbrj]; decide
      obtain ⟨vs, h⟩ := glue_brJ (v := v) he (cr_inv hc k (List.mem_append_left _ hmem)) hbrj
      exact ⟨_, ha.stepsK k vs, h⟩
    · obtain ⟨hins', hφ, hφ1, hT⟩ := walkAt_spec (List.all_eq_true.1 glueW6_ok _ (mem_of_contains hw6))
      obtain ⟨vs, h⟩ := glue_walkG (v := v) (vs := [6, 0, 0, 0, 0, 0, 0, 0, 0]) he hins' hφ hφ1
        (tab_inv hc k hT) (fun c0 hp0 ht0 => by
          simp [lrun, hp0, a3, a4, a17, a60, a70, a75, a81, a124, a125, isLoc, execInstr, Expr.eval,
            Cond.eval, ht0])
      exact ⟨_, ha.stepsK k vs, h⟩
    · obtain ⟨hins', hφ, hφ1, hT⟩ := walkAt_spec (List.all_eq_true.1 glueW8_ok _ (mem_of_contains hw8))
      obtain ⟨vs, h⟩ := glue_walkG (v := v) (vs := [8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) he hins' hφ hφ1
        (tab_inv hc k hT) (fun c0 hp0 ht0 => by
          simp [lrun, hp0, a3, a4, a17, a60, a70, a75, a81, a124, a148, a179, a180, isLoc, execInstr,
            Expr.eval, Cond.eval, ht0])
      exact ⟨_, ha.stepsK k vs, h⟩
    · obtain ⟨x, y, hins', hy, hA, hφ1, hx⟩ :=
        chAt_spec (List.all_eq_true.1 glueCh_ok _ (mem_of_contains hch))
      have hb : (c.cpu k).l y < 1025 := by
        rcases hy with rfl | rfl
        · exact (xo_inv hc k).1
        · exact (xo_inv hc k).2
      obtain ⟨vs, h⟩ := glue_ch (v := v) he hins' rfl hφ1 hA hx hb
      exact ⟨_, ha.stepsK k vs, h⟩
    · obtain ⟨hins', hφ, hφ1⟩ := t225At_spec (List.all_eq_true.1 glueT225_ok _ (mem_of_contains ht225))
      obtain ⟨vs, h⟩ := glue_t225 (v := v) he (hI.loc k) hins' hφ hφ1
      exact ⟨_, ha.stepsK k vs, h⟩
    · obtain ⟨hins', hφ, hφ1, hT⟩ := walkAt_spec (List.all_eq_true.1 glueW5_ok _ (mem_of_contains hw5))
      obtain ⟨vs, h⟩ := glue_walkG (v := v) (vs := [5, 0, 0, 0, 0, 0, 0, 0]) he hins' hφ hφ1
        (tab_inv hc k hT) (fun c0 hp0 ht0 => by
          simp [lrun, hp0, a3, a4, a17, a60, a70, a75, a81, a82, isLoc, execInstr, Expr.eval,
            Cond.eval, ht0])
      exact ⟨_, ha.stepsK k vs, h⟩
    · obtain ⟨vs, h⟩ := glue_go (v := v) he (hI.loc k) (go_inv hc k (by rw [hgo]; decide)) hgo
      exact ⟨_, ha.stepsK k vs, h⟩
    · obtain ⟨vs, h⟩ := glue_gi (v := v) he ha (hI.loc k)
        (cr_inv hc k (by rw [hgi]; decide)) hgi
      exact ⟨_, ha.stepsK k vs, h⟩
    · obtain ⟨vs, h⟩ := glue_gn (v := v) he ha (hI.loc k)
        (rec_inv hc k (by rw [hgn]; decide)) hgn
      exact ⟨_, ha.stepsK k vs, h⟩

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
  rw [hw "fcnt" x rfl, countBelow_congr SB (fun j _ => hw "slot" j rfl), hi.fcount x hx,
    Fd.cpuSum_abs (f := fun c => (heldF c).count x) (cpu' := a.cpu) m.abs
      (fun c => by simp only [hc c, heldF_proj])]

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
    (hp : inCall (s.cpu c).pc = true) : (s.cpu c).l "f" ≠ 0 := by
  obtain ⟨a, hr, he⟩ := joined h
  rw [progA_eq] at hr
  have hpa := rel_pc m he c
  simp only [inCall, Bool.and_eq_true, decide_eq_true_eq] at hp
  have hl := abs_ok hr c
  have e := hl.fPf (by omega)
  have hpf := pf_inv hr c (by omega)
  rw [← rel_local m he c keep_f, e]; exact hpf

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

/-! ## A CPU inside sys_dup, sys_fcntl or sys_pipe2's three

The same reading of fd.lean's invariant at the places these calls'
instructions are mapped to: its thirteenth operation's for sys_dup
and sys_fcntl, its fourteenth's for sys_pipe2, sys_pipe2_commit and
sys_pipe2_abort. -/

theorem heldR_proj (c : Cpu) : heldR (m.proj c) = heldR c := rfl

theorem abs_pc {s a : Sys n} (hc : ∀ c, m.abs (s.cpu c) = m.proj (a.cpu c)) (c : Fin n) :
    (a.cpu c).pc = m.φ (s.cpu c).pc := by
  have := congrArg Cpu.pc (hc c); simpa [RMap.abs, RMap.proj] using this.symm

theorem abs_local {s a : Sys n} (hc : ∀ c, m.abs (s.cpu c) = m.proj (a.cpu c)) (c : Fin n)
    {x : String} (hx : m.keepL x = true) : (a.cpu c).l x = (s.cpu c).l x := by
  have := congrArg (fun q => q.l x) (hc c)
  simpa [RMap.abs, RMap.proj, RMap.locals, hx] using this.symm

/-- fd.lean's places of the stores that take a mark away, in its
fourteenth operation: fd_unreserve's three (after a second reserve
that failed, and the abort's two) and fd_commit's two. -/
def markStores : List Nat := [690, 738, 750, 783, 799]

theorem markStores_ok :
    markStores.all (fun p =>
      progAL[p]? == some (.store (Fd.resvOf (.var "fdt") (.var "fd")) (.lit 0))) = true := by
  decide +kernel

/-- What fd_commit and fd_unreserve require of their caller (fd.h: a
slot it reserved in this table and has neither committed nor given
back), of the joined state: at each of their stores that take the
mark away, in sys_pipe2, sys_pipe2_commit and sys_pipe2_abort, the
slot named is one, is marked, and is held reserved by this CPU and
by no other. -/
theorem resv_own_at {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : m.φ (s.cpu c).pc ∈ markStores) :
    (s.cpu c).l "fd" < 1024 ∧
    s.g "resv" ((s.cpu c).l "fdt" * 1024 + (s.cpu c).l "fd") = 1 ∧
    1 ≤ (heldR (m.abs (s.cpu c))).count ((s.cpu c).l "fdt" * 1024 + (s.cpu c).l "fd") ∧
    ∀ c', c' ≠ c → (s.cpu c).l "fdt" * 1024 + (s.cpu c).l "fd" ∉ heldR (m.abs (s.cpu c')) := by
  obtain ⟨a, hi, hw, hc⟩ := joined_inv h
  have hpa := abs_pc hc c
  have hfdt := abs_local hc c keep_fdt
  have hfd := abs_local hc c keep_fd
  have hl := hi.loc c
  have hcount : (a.cpu c).l "fd" < 1024 ∧
      1 ≤ (heldR (a.cpu c)).count ((a.cpu c).l "fdt" * 1024 + (a.cpu c).l "fd") := by
    simp only [markStores, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rw [← hpa] at hp
    rcases hp with hp | hp | hp | hp | hp
    · have e := hl.fdRa (by omega); have b := hl.raB (by omega)
      exact ⟨by omega, Fd.held_ra (by omega) b e⟩
    · have e := hl.fdRa (by omega); have b := hl.raB (by omega)
      exact ⟨by omega, Fd.held_ra (by omega) b e⟩
    · have e := hl.fdRb (by omega); have b := hl.rbB (by omega)
      exact ⟨by omega, Fd.held_rb (by omega) b e⟩
    · have e := hl.fdRa (by omega); have b := hl.raB (by omega)
      exact ⟨by omega, Fd.held_ra (by omega) b e⟩
    · have e := hl.fdRb (by omega); have b := hl.rbB (by omega)
      exact ⟨by omega, Fd.held_rb (by omega) b e⟩
  have hown := hi.resv_own c hcount.2
  rw [hfdt, hfd] at hcount hown
  refine ⟨hcount.1, by rw [hw "resv" _ rfl]; exact hown, by rw [hc c, heldR_proj]; exact hcount.2,
    fun c' hne hm => ?_⟩
  rw [hc c', heldR_proj] at hm
  have h1 := Fd.count_pos_of_mem hm
  have h2 := cpuSum_ge2 a.cpu
    (fun q => (heldR q).count ((s.cpu c).l "fdt" * 1024 + (s.cpu c).l "fd")) hne
  have h3 := hi.rcount ((s.cpu c).l "fdt" * 1024 + (s.cpu c).l "fd")
  have h4 := hi.rone ((s.cpu c).l "fdt" * 1024 + (s.cpu c).l "fd")
  have h5 := hcount.2
  omega

/-- fd.lean's places where its thirteenth operation holds the file it
looked up: from the test that found one to its put's first exchange,
or to the store that hands it to a slot. -/
def holdsHf (q : Nat) : Bool :=
  decide ((488 ≤ q ∧ q ≤ 491) ∨ (497 ≤ q ∧ q ≤ 514) ∨ (520 ≤ q ∧ q ≤ 524) ∨ (526 ≤ q ∧ q ≤ 527) ∨
    (534 ≤ q ∧ q ≤ 578))

theorem held_hf {c0 : Cpu} (h : holdsHf c0.pc = true) : c0.l "hf" ∈ heldF c0 := by
  simp only [holdsHf, decide_eq_true_eq] at h
  have hg : (486 ≤ c0.pc ∧ c0.pc ≤ 489) ∨ Fd.putHeld c0 490 ∨ (497 ≤ c0.pc ∧ c0.pc ≤ 514) ∨ (520 ≤ c0.pc ∧ c0.pc ≤ 524) ∨ (c0.pc = 525 ∧ 18446744073709547520 < c0.l "r") ∨ Fd.putHeld c0 526 ∨ (534 ≤ c0.pc ∧ c0.pc ≤ 576) ∨ Fd.putHeld c0 577 := by
    unfold Fd.putHeld; omega
  simp [heldF, hg]

/-- Inside sys_dup or sys_fcntl, from the test that found a file to
the put or to the store that hands the file to a slot (the O_PATH
test, the dispatch on the request, the install's or the flag's
section of the table's lock), the CPU holds the file it got, the
file is one, and its count is at least one: it is not freed under
the call. -/
theorem call_holds_hf {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : holdsHf (m.φ (s.cpu c).pc) = true) :
    (s.cpu c).l "hf" ∈ heldF (m.abs (s.cpu c)) ∧ (s.cpu c).l "hf" ≠ 0 ∧
      1 ≤ s.g "fcnt" ((s.cpu c).l "hf") := by
  obtain ⟨a, hi, -, hc⟩ := joined_inv h
  have hpa := abs_pc hc c
  have hhf := abs_local hc c keep_hf
  have hm : (s.cpu c).l "hf" ∈ heldF (m.abs (s.cpu c)) := by
    rw [hc c, heldF_proj, ← hhf]; exact held_hf (by rw [hpa]; exact hp)
  have hnz : (s.cpu c).l "hf" ≠ 0 := by
    rw [← hhf]
    refine (hi.loc c).hfNZ ?_
    rw [hpa]; simp only [holdsHf, decide_eq_true_eq] at hp; omega
  refine ⟨hm, hnz, ?_⟩
  have e := open_file_count h ((s.cpu c).l "hf") (by omega)
  have h1 := cpuSum_ge s.cpu (fun q => (heldF (m.abs q)).count ((s.cpu c).l "hf")) c
  have h2 := Fd.count_pos_of_mem hm
  omega

/-- fd.lean's places where its fourteenth operation holds both files
it made: from the first reserve to the first of the two puts, on each
way, or to the first commit's store. -/
def holdsAB (q : Nat) : Bool :=
  decide ((615 ≤ q ∧ q ≤ 691) ∨ (721 ≤ q ∧ q ≤ 751) ∨ (766 ≤ q ∧ q ≤ 784))

theorem held_fa {c0 : Cpu} (h : holdsAB c0.pc = true) : c0.l "fa" ∈ heldF c0 := by
  simp only [holdsAB, decide_eq_true_eq] at h
  have hg : (598 ≤ c0.pc ∧ c0.pc ≤ 604) ∨ Fd.putHeld c0 605 ∨ ((c0.pc = 612 ∨ c0.pc = 614 ∨ c0.pc = 705 ∨ c0.pc = 719 ∨ c0.pc = 720) ∧ c0.l "pr" < 18446744073709547521) ∨ (615 ≤ c0.pc ∧ c0.pc ≤ 691) ∨ Fd.putHeld c0 692 ∨ Fd.putHeld c0 706 ∨ (721 ≤ c0.pc ∧ c0.pc ≤ 751) ∨ Fd.putHeld c0 752 ∨ (766 ≤ c0.pc ∧ c0.pc ≤ 784) := by
    omega
  simp [heldF, hg]

theorem held_fb {c0 : Cpu} (h : holdsAB c0.pc = true) : c0.l "fb" ∈ heldF c0 := by
  simp only [holdsAB, decide_eq_true_eq] at h
  have hg : (603 ≤ c0.pc ∧ c0.pc ≤ 604) ∨ ((c0.pc = 612 ∨ c0.pc = 614 ∨ c0.pc = 705 ∨ c0.pc = 719 ∨ c0.pc = 720) ∧ c0.l "pr" < 18446744073709547521) ∨ (615 ≤ c0.pc ∧ c0.pc ≤ 697) ∨ Fd.putHeld c0 698 ∨ (706 ≤ c0.pc ∧ c0.pc ≤ 711) ∨ Fd.putHeld c0 712 ∨ (721 ≤ c0.pc ∧ c0.pc ≤ 757) ∨ Fd.putHeld c0 758 ∨ (766 ≤ c0.pc ∧ c0.pc ≤ 800) := by
    omega
  simp [heldF, hg]

/-- Inside sys_pipe2, sys_pipe2_commit or sys_pipe2_abort, from the
first reserve to the first put or the first commit (the two reserves,
the record's keeping, the dispatcher's copy, the record's reading
back, each giving back), the CPU holds both files pipe_create made,
each is a file, and each count is at least one: neither is freed
under the call. -/
theorem call_holds_ab {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : holdsAB (m.φ (s.cpu c).pc) = true) :
    (s.cpu c).l "fa" ∈ heldF (m.abs (s.cpu c)) ∧ (s.cpu c).l "fb" ∈ heldF (m.abs (s.cpu c)) ∧
      1 ≤ s.g "fcnt" ((s.cpu c).l "fa") ∧ 1 ≤ s.g "fcnt" ((s.cpu c).l "fb") := by
  obtain ⟨a, hi, -, hc⟩ := joined_inv h
  have hpa := abs_pc hc c
  have hfa := abs_local hc c keep_fa
  have hfb := abs_local hc c keep_fb
  have hp' : holdsAB (a.cpu c).pc = true := by rw [hpa]; exact hp
  have hma : (s.cpu c).l "fa" ∈ heldF (m.abs (s.cpu c)) := by
    rw [hc c, heldF_proj, ← hfa]; exact held_fa hp'
  have hmb : (s.cpu c).l "fb" ∈ heldF (m.abs (s.cpu c)) := by
    rw [hc c, heldF_proj, ← hfb]; exact held_fb hp'
  simp only [holdsAB, decide_eq_true_eq] at hp'
  have ha1 : 1 ≤ (s.cpu c).l "fa" := by rw [← hfa]; exact (hi.loc c).faNZ (by omega)
  have hb1 : 1 ≤ (s.cpu c).l "fb" := by rw [← hfb]; exact (hi.loc c).fbNZ (by omega)
  refine ⟨hma, hmb, ?_, ?_⟩
  · have e := open_file_count h ((s.cpu c).l "fa") ha1
    have h1 := cpuSum_ge s.cpu (fun q => (heldF (m.abs q)).count ((s.cpu c).l "fa")) c
    have h2 := Fd.count_pos_of_mem hma
    omega
  · have e := open_file_count h ((s.cpu c).l "fb") hb1
    have h1 := cpuSum_ge s.cpu (fun q => (heldF (m.abs q)).count ((s.cpu c).l "fb")) c
    have h2 := Fd.count_pos_of_mem hmb
    omega

/-! No `sorry` beneath the theorems. -/

/-- info: 'Files.CallsFd.joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms joined
/-- info: 'Files.CallsFd.open_file_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms open_file_count
/-- info: 'Files.CallsFd.call_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_live
/-- info: 'Files.CallsFd.resv_own_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resv_own_at
/-- info: 'Files.CallsFd.call_holds_hf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_holds_hf
/-- info: 'Files.CallsFd.call_holds_ab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_holds_ab

end Files.CallsFd
