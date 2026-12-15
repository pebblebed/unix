-- Copyright 2026 Pebblebed Management Company, LLC.
import files.calls_vn_sim
import files.vnode_path

/-!
# files/calls_vn_path.lean

files/vnode_path.lean's `PathOK` of files/calls_vn.lean's joined
program (PLAN.md, x-getcwd-vnode-path; the vnode_path entry's LEFT,
(e)): where sys_getcwd's vfs_path_of stops and what it answers, the
statements vnode_path.lean makes of vnode.lean's program, made of a
CPU inside the call.

It is no new invariant. `joined` (files/calls_vn_sim.lean) relates
every state the joined program reaches to one vnode.lean's program
reaches, each CPU seen through the map (`m.abs`: its place by
`phiT`, its locals those `keptL` keeps) equal to the other's CPU with
the same locals kept (`m.proj`). `PathOK` reads a CPU's place and six
of its locals, `r`, `root`, `m`, `dir`, `cur` and `w`, every one kept
(`pathOK_proj`), and no shared word; vnode_path.lean's `path_reach`
has it of every CPU of the related state. So it holds of every CPU of
the joined program as the map sees it (`path_reach_joined`), and the
clauses read in the CPU's own locals at the places that map to
vfs_path_of's (`getcwd_*`).

* `getcwd_copy`: sys_getcwd's copy of vfs_path_of is the joined
  program's pcs 5288 to 5435, mapped into vnode.lean's 549 to 696,
  its loop's test (5290) to 551, its body's first instruction to 552
  and its return to 696; the statements below are of it (and of the
  test round's own copy, which maps there too).
* `getcwd_stops`: in the loop's body, the step it calls among it, the
  vnode stood on is not the caller's root; `getcwd_step_from`, the
  directory handed to the step is that vnode.
* `getcwd_next`: after a pass it stands on the step's answer.
* `getcwd_loop_zero`: at the loop's test the answer so far is zero.
* `getcwd_answer`: where it returns, with no context the answer is an
  error, and with one it is zero exactly where the loop ended on the
  root.
* `getcwd_up_record`: the crossing up is asked of a record.
* The same under x86-TSO (`_tso`), by `calls_tso`: the TSO state has
  the CPUs of a state the program reaches under SC.
* `up_step`, `up_bounded`: the tail after a NULL takes at most six
  of the CPU's own joined steps, in every copy of the loop.

As in vnode_path.lean, the model leaves the path bytes, the name
".." and the filesystem's choice of parent to the implementation.

Tried on executions first: files/calls_vn_path_sim.py runs the joined
listing and checks `PathOK` through the map after every step (a
million steps of three CPUs and of four, every kind of event in
getcwd's copy), and catches the mutant whose loop test lets a CPU in
on the root.
-/

set_option warningAsError true

namespace Files.CallsVn
open Model

variable {n : Nat}

/-! ## The map keeps what `PathOK` reads -/

theorem proj_l {x : Cpu} {y : String} (hy : keptL y = true) : (m.proj x).l y = x.l y := by
  simp [RMap.proj, RMap.locals, m, hy]

theorem abs_l {x : Cpu} {y : String} (hy : keptL y = true) : (m.abs x).l y = x.l y := by
  simp [RMap.abs, RMap.locals, m, hy]

theorem abs_pc (x : Cpu) : (m.abs x).pc = m.φ x.pc := rfl

/-- `PathOK` of a CPU of vnode.lean's program is `PathOK` of it with
the joined program's private locals dropped. -/
theorem pathOK_proj {x : Cpu} (hp : Vn.PathOK x) : Vn.PathOK (m.proj x) := by
  have er : (m.proj x).l "r" = x.l "r" := proj_l (by decide)
  have eo : (m.proj x).l "root" = x.l "root" := proj_l (by decide)
  have em : (m.proj x).l "m" = x.l "m" := proj_l (by decide)
  have ed : (m.proj x).l "dir" = x.l "dir" := proj_l (by decide)
  have ec : (m.proj x).l "cur" = x.l "cur" := proj_l (by decide)
  have ew : (m.proj x).l "w" = x.l "w" := proj_l (by decide)
  have ep : (m.proj x).pc = x.pc := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hp
  exact ⟨by simpa only [ep, er] using h1, by simpa only [ep, eo] using h2,
    by simpa only [ep, er, eo] using h3, by simpa only [ep, em] using h4,
    by simpa only [ep, em] using h5, by simpa only [ep, ed, ec] using h6,
    by simpa only [ep, ec, eo] using h7, by simpa only [ep, er] using h8,
    by simpa only [ep, er] using h9, by simpa only [ep, ec, ew] using h10,
    by simpa only [ep, er, ec, eo] using h11, by simpa only [ep, eo] using h12,
    by simpa only [ep, er, ec, eo] using h13⟩

/-! ## Every CPU of the joined program -/

/-- **`PathOK` of every CPU of the joined program, through the map.** -/
theorem path_reach_joined {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    Vn.PathOK (m.abs (s.cpu c)) := by
  obtain ⟨a, ha, he⟩ := joined h
  rw [rel_cpu m he c]
  exact pathOK_proj (Vn.path_reach ha c)

theorem path_reach_joined_tso {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n) :
    Vn.PathOK (m.abs (T.cpu c)) := by
  obtain ⟨S, hS, hc, _⟩ := calls_tso h
  rw [← hc]
  exact path_reach_joined hS c

/-! ## sys_getcwd's copy of vfs_path_of -/

set_option maxRecDepth 100000 in
/-- sys_getcwd's copy of vfs_path_of, the joined program's pcs 5288
to 5435: each mapped into vnode.lean's vfs_path_of (549 to 696), its
loop's test, its body's first instruction and its return to that
function's. -/
theorem getcwd_copy :
    (∀ p, p < 148 → 549 ≤ m.φ (5288 + p) ∧ m.φ (5288 + p) ≤ 696) ∧
    progL[5290]? = some (.br (.ne (.var "cur") (.var "root")) 5415) ∧
    m.φ 5290 = 551 ∧ m.φ 5291 = 552 ∧ m.φ 5435 = 696 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [m_eq]; decide +kernel
  · decide +kernel
  · simp only [m_eq]; decide +kernel

/-! What the clauses say of a CPU whose image has them, in its own
locals; the SC and the TSO forms below are these of a reached
state. -/

theorem stops_of {x : Cpu} (hx : Vn.PathOK (m.abs x))
    (hp : 552 ≤ m.φ x.pc ∧ m.φ x.pc ≤ 674) : x.l "cur" ≠ x.l "root" := by
  have e := hx.pNe hp
  rwa [abs_l (y := "cur") (by decide), abs_l (y := "root") (by decide)] at e

theorem step_from_of {x : Cpu} (hx : Vn.PathOK (m.abs x)) (hp : m.φ x.pc = 554) :
    x.l "dir" = x.l "cur" ∧ x.l "dir" ≠ x.l "root" := by
  have e := hx.pDir hp
  rw [abs_l (y := "dir") (by decide), abs_l (y := "cur") (by decide)] at e
  exact ⟨e, e ▸ stops_of hx (by omega)⟩

theorem next_of {x : Cpu} (hx : Vn.PathOK (m.abs x)) (hp : m.φ x.pc = 675) :
    x.l "cur" = x.l "w" := by
  have e := hx.pNext hp
  rwa [abs_l (y := "cur") (by decide), abs_l (y := "w") (by decide)] at e

theorem loop_zero_of {x : Cpu} (hx : Vn.PathOK (m.abs x)) (hp : m.φ x.pc = 551) :
    x.l "r" = 0 := by
  have e := hx.pRZ (Or.inl hp)
  rwa [abs_l (y := "r") (by decide)] at e

theorem answer_of {x : Cpu} (hx : Vn.PathOK (m.abs x)) (hp : m.φ x.pc = 696) :
    (x.l "root" = 0 → x.l "r" ≠ 0) ∧
    (x.l "root" ≠ 0 → (x.l "r" = 0 ↔ x.l "cur" = x.l "root")) := by
  have e := hx.pEnd hp
  rw [abs_l (y := "root") (by decide), abs_l (y := "r") (by decide),
    abs_l (y := "cur") (by decide)] at e
  refine ⟨e.1, fun hr => ⟨(e.2 hr).1, fun hc => ?_⟩⟩
  exact Classical.byContradiction fun hne => (e.2 hr).2 hne hc

theorem up_record_of {x : Cpu} (hx : Vn.PathOK (m.abs x)) (hp : m.φ x.pc = 576) :
    x.l "m" ≠ 0 := by
  have e := hx.upM (Or.inr hp)
  rwa [abs_l (y := "m") (by decide)] at e

/-- **sys_getcwd's vfs_path_of does not step past the caller's
root.** In its loop's body, the step it calls among it, the vnode it
stands on is not the root. -/
theorem getcwd_stops {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : 552 ≤ m.φ (s.cpu c).pc ∧ m.φ (s.cpu c).pc ≤ 674) :
    (s.cpu c).l "cur" ≠ (s.cpu c).l "root" :=
  stops_of (path_reach_joined h c) hp

theorem getcwd_step_from {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : m.φ (s.cpu c).pc = 554) :
    (s.cpu c).l "dir" = (s.cpu c).l "cur" ∧ (s.cpu c).l "dir" ≠ (s.cpu c).l "root" :=
  step_from_of (path_reach_joined h c) hp

theorem getcwd_next {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : m.φ (s.cpu c).pc = 675) : (s.cpu c).l "cur" = (s.cpu c).l "w" :=
  next_of (path_reach_joined h c) hp

theorem getcwd_loop_zero {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : m.φ (s.cpu c).pc = 551) : (s.cpu c).l "r" = 0 :=
  loop_zero_of (path_reach_joined h c) hp

/-- **sys_getcwd's vfs_path_of's answer.** Where it returns: with no
context the answer is an error; with one, zero exactly where the loop
ended standing on the root. -/
theorem getcwd_answer {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : m.φ (s.cpu c).pc = 696) :
    ((s.cpu c).l "root" = 0 → (s.cpu c).l "r" ≠ 0) ∧
    ((s.cpu c).l "root" ≠ 0 →
      ((s.cpu c).l "r" = 0 ↔ (s.cpu c).l "cur" = (s.cpu c).l "root")) :=
  answer_of (path_reach_joined h c) hp

theorem getcwd_up_record {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : m.φ (s.cpu c).pc = 576) : (s.cpu c).l "m" ≠ 0 :=
  up_record_of (path_reach_joined h c) hp

theorem getcwd_stops_tso {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n)
    (hp : 552 ≤ m.φ (T.cpu c).pc ∧ m.φ (T.cpu c).pc ≤ 674) :
    (T.cpu c).l "cur" ≠ (T.cpu c).l "root" :=
  stops_of (path_reach_joined_tso h c) hp

theorem getcwd_answer_tso {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n)
    (hp : m.φ (T.cpu c).pc = 696) :
    ((T.cpu c).l "root" = 0 → (T.cpu c).l "r" ≠ 0) ∧
    ((T.cpu c).l "root" ≠ 0 →
      ((T.cpu c).l "r" = 0 ↔ (T.cpu c).l "cur" = (T.cpu c).l "root")) :=
  answer_of (path_reach_joined_tso h c) hp

/-! ## The last pass through the mounts

The general simulation admits stutters and sequences of steps. In
the tail every joined instruction matches exactly one vnode step. -/

def upRank (x : Cpu) : Nat := Vn.upRank (m.abs x)

private def upPc (p : Nat) : Bool :=
  [366, 386, 384, 385, 372, 371, 368, 575, 595, 593, 594, 581, 580, 577].contains p

private theorem upPc_of_rank {x : Cpu} {r : Nat} (h : Vn.upRank x = r + 1) :
    upPc x.pc = true := by
  simp only [upPc, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq]
  unfold Vn.upRank at h
  repeat' split at h
  all_goals omega

private def upCheck (mm : RMap) (p : Nat) (ins : Instr) : Bool :=
  !upPc (mm.φ p) || matchOK mm Vn.progL p ins

set_option maxRecDepth 1000000 in
private theorem up_table : seqAll (upCheck m) 0 progL = true := by
  simp only [m_eq]
  decide +kernel

private theorem up_match {p : Nat} (hp : upPc (m.φ p) = true) :
    ∃ ins, progL[p]? = some ins ∧ matchOK m Vn.progL p ins = true := by
  cases hi : progL[p]? with
  | none =>
    have h : phiT.length ≤ p := by
      rw [phiT_length, ← progL_length]
      exact List.getElem?_eq_none_iff.mp hi
    change upPc (phiT.getD p 698) = true at hp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h] at hp
    contradiction
  | some ins =>
    refine ⟨ins, rfl, ?_⟩
    simpa only [Nat.zero_add, upCheck, hp, Bool.not_true, Bool.false_or] using
      seqAll_get up_table hi

private theorem up_proj (x : Cpu) : Vn.upRank (m.proj x) = Vn.upRank x := by
  simp only [Vn.upRank, proj_l (y := "m") (by decide), proj_l (y := "x") (by decide),
    proj_l (y := "c") (by decide), show (m.proj x).pc = x.pc from rfl]

/-- A joined step lowers the positive rank by one. From one it
reaches the instruction after the loop, through the pc map. -/
theorem up_step (s : Sys n) (k : Fin n) (v : Nat) {r : Nat} (hr : upRank (s.cpu k) = r + 1) :
    upRank ((step prog s k v).cpu k) = r ∧
      (r = 0 → m.φ ((step prog s k v).cpu k).pc = 387 ∨
        m.φ ((step prog s k v).cpu k).pc = 596) := by
  obtain ⟨ins, hi, hm⟩ := up_match (p := (s.cpu k).pc) (upPc_of_rank (x := m.abs (s.cpu k)) hr)
  have he := match_sound m (s := s) (k := k) (v := v) hi hm
  rw [← prog_eq, ← Vn.prog_eq] at he
  have hc := rel_cpu m he k
  unfold upRank
  rw [← abs_pc, hc, up_proj]
  exact Vn.up_step (m.absS s) k v hr

/-- The ranking of model/Progress.lean: pending while `upRank` is not
zero, the CPU itself awaited. -/
theorem up_ranked (s0 : Sys n) (k : Fin n) :
    Ranked prog s0 (fun s => 0 < upRank (s.cpu k)) (fun _ j => j = k)
      (fun s r => r = upRank (s.cpu k)) where
  pos := by
    intro s m _ hP hm
    subst hm
    exact hP
  step := by
    intro s m j v _ hP hm _
    subst hm
    refine ⟨_, rfl, ?_⟩
    by_cases hj : j = k
    · subst hj
      obtain ⟨r, hr⟩ : ∃ r, upRank (s.cpu j) = r + 1 := ⟨upRank (s.cpu j) - 1, by omega⟩
      have := (up_step s j v hr).1
      exact ⟨by omega, fun _ => by omega⟩
    · rw [step_cpu_other prog s j k v (Ne.symm hj)]
      exact ⟨Nat.le_refl _, fun e => absurd e hj⟩

/-- **After a reader's NULL the CPU is out of the walk up within
`Vn.UP_TAIL` of its own steps**, on every schedule. -/
theorem up_bounded {s0 s : Sys n} (k : Fin n) (hr : Reach prog s0 s) {σ : Trace n} {c : Nat}
    (ha : Awaited prog (fun s => 0 < upRank (s.cpu k)) (fun _ j => j = k) s σ c) :
    c ≤ Vn.UP_TAIL :=
  Nat.le_trans ((up_ranked s0 k).bound hr rfl ha) (Vn.upRank_le _)

/-! ## Axiom checks -/

/-- info: 'Files.CallsVn.up_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms up_step
/-- info: 'Files.CallsVn.up_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms up_bounded

/-- info: 'Files.CallsVn.path_reach_joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms path_reach_joined
/-- info: 'Files.CallsVn.path_reach_joined_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms path_reach_joined_tso
/-- info: 'Files.CallsVn.getcwd_copy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms getcwd_copy
/-- info: 'Files.CallsVn.getcwd_stops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms getcwd_stops
/-- info: 'Files.CallsVn.getcwd_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms getcwd_answer
/-- info: 'Files.CallsVn.getcwd_answer_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms getcwd_answer_tso

end Files.CallsVn
