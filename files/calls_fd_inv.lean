-- Copyright 2026 Pebblebed Management Company, LLC.
import files.calls_fd_inv_tab
import files.calls_fd_sim

/-!
# files/calls_fd_inv.lean

The descriptor calls joined to the table's program, with the
adaptive lock's real bodies (PLAN.md, grain c18): the theorems of
files/calls_fd_sim.lean, of the program the C has.

## The construction

files/calls_fd_inv_tab.lean refines `progR`, the joined test over
`acquire` and `release` (the lock's real bodies, inlined as the C
calls them), to files/calls_fd.lean's `prog`, the same test over the
lock's specification, by files/fd_inv.lean's method: the pc map is
`phiOf` walking the two statements, which have one shape, and
mapping each lock body by concurrency/adaptive_spec.lean's tables;
the projection keeps every word and local but the lock's private
ones; `simOK` is checked by evaluation in chunks. model/Refine.lean's
`Reach_refines` then makes every state `progR` reaches the image of
one `prog` reaches.

`joined` composes that with files/calls_fd_sim.lean's `joined`: the
map from `progR` to fd.lean's program is the composition of the two,
`mc` (its pc map c10's after `rc`'s; its words and locals c10's,
which `rc` keeps). Nothing else relates the two programs. The
theorems below are then calls_fd_sim.lean's, each read of the related
state of `prog`: the words they name and the locals of the CPU are
kept by `rc`, and the CPU's place in fd.lean's program is `mc`'s.

* `joined`, `joined_inv`: every state `progR` reaches is related by
  `mc` to a state fd.lean's program reaches, whose invariant holds;
* `open_file_count`, `freed_unnamed`: the count equation, with a CPU
  inside a call among the holders, and its corollary;
* `call_holds`, `call_file`, `call_live`, `call_holds_hf`,
  `call_holds_ab`: a call holds its file, which is one and is not
  freed under it;
* `resv_own_at`: at fd_commit's and fd_unreserve's stores in
  sys_pipe2's three, the slot is held reserved by this CPU alone.

Sequentially consistent; files/calls_fd_tso.lean has x86-TSO. What
it rests on beyond calls_fd_sim.lean: nothing (the lock's bodies are
concurrency/adaptive.lean's, which the refinement reads as text).
-/

set_option warningAsError true

namespace Files.CallsFdC
open Model
open Files.Fd (progA Inv heldF heldR SB)
open Files.CallsFd (m prog inCall roundAt markStores holdsHf holdsAB)

variable {n : Nat}

/-! ## The composed map -/

/-- From `progR` to fd.lean's program: `rc`'s pc map, then c10's;
c10's words and locals. -/
def mc : RMap := { keepW := m.keepW, keepL := m.keepL, φ := fun p => m.φ (rc.φ p) }

/-- c10's words are not the lock's private ones. -/
theorem keepW_sub {w : String} (h : m.keepW w = true) : rc.keepW w = true := by
  cases hw : rc.keepW w
  · simp only [rc, Bool.not_eq_false', Bool.or_eq_true, beq_iff_eq, or_assoc] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [m, Fd.rmap] at h
  · rfl

/-- c10's locals are not the lock's private ones. -/
theorem keepL_sub {x : String} (h : m.keepL x = true) : rc.keepL x = true := by
  cases hx : rc.keepL x
  · simp only [rc, Bool.not_eq_false', Bool.or_eq_true, beq_iff_eq, or_assoc] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [m, Fd.rmap] at h
  · rfl

/-- `rc`'s relation, seen through c10's map, is `mc`'s. -/
theorem absS_comp {s s' : Sys n} (he : rc.absS s = rc.projS s') : mc.absS s = m.absS s' := by
  refine Sys.ext' ?_ ?_ ?_
  · funext w i
    simp only [RMap.absS, RMap.store, mc]
    split
    · next hw => exact refines_word rc he (keepW_sub hw) i
    · rfl
  · funext c
    have hl : ∀ x, mc.locals (s.cpu c).l x = m.locals (s'.cpu c).l x := by
      intro x
      by_cases hx : m.keepL x = true
      · simp only [RMap.locals, mc, hx, ite_true]
        exact refines_local rc he c (keepL_sub hx)
      · simp [RMap.locals, mc, hx]
    refine Cpu.ext' ?_ ?_ (funext hl)
    · show m.φ (rc.φ (s.cpu c).pc) = m.φ (s'.cpu c).pc
      rw [refines_pc rc he c]
    · exact (rel_id rc he c).symm
  · funext t
    have e := rel_ctx rc he t
    have hpc : rc.φ (s.ctx t).pc = (s'.ctx t).pc := by
      have := congrArg Ctxt.pc e; simpa [RMap.absT, RMap.projT] using this
    have hl : ∀ x, rc.keepL x = true → (s.ctx t).l x = (s'.ctx t).l x := by
      intro x hx
      have := congrArg (fun q => q.l x) e
      simpa [RMap.absT, RMap.projT, RMap.locals, hx] using this
    simp only [RMap.absS, RMap.absT, mc]
    congr 1
    · rw [hpc]
    · funext x
      by_cases hx : m.keepL x = true
      · simp only [RMap.locals, hx, ite_true]
        exact hl x (keepL_sub hx)
      · simp [RMap.locals, hx]

/-- A CPU of `progR`, read in fd.lean's program, is the related CPU of
`prog` read there. -/
theorem abs_comp {s s' : Sys n} (he : rc.absS s = rc.projS s') (c : Fin n) :
    mc.abs (s.cpu c) = m.abs (s'.cpu c) :=
  congrFun (congrArg Sys.cpu (absS_comp he)) c

/-! ## The relation -/

/-- Every state `progR` reaches is, through `rc`, a state `prog`
reaches. -/
theorem refines {s : Sys n} (h : Reach progR (init n) s) :
    ∃ s', Reach prog (init n) s' ∧ rc.absS s = rc.projS s' :=
  Reach_refines rc respects_ok sim_ok phi0 h

/-- Every state the joined program with the lock's real bodies
reaches is, through the composed map, a state fd.lean's program
reaches. -/
theorem joined {s : Sys n} (h : Reach progR (init n) s) :
    ∃ a, Reach progA (init n) a ∧ mc.absS s = m.projS a := by
  obtain ⟨s', hr, he⟩ := refines h
  obtain ⟨a, ha, he'⟩ := CallsFd.joined hr
  exact ⟨a, ha, (absS_comp he).trans he'⟩

/-- fd.lean's invariant holds of the related state, which has the
joined state's words and, of each CPU, its place through the composed
map and its values of fd.lean's locals. -/
theorem joined_inv {s : Sys n} (h : Reach progR (init n) s) :
    ∃ a, Inv a ∧ (∀ w i, m.keepW w = true → s.g w i = a.g w i) ∧
      ∀ c, mc.abs (s.cpu c) = m.proj (a.cpu c) := by
  obtain ⟨a, hr, he⟩ := joined h
  refine ⟨a, Fd.inv_reach hr, fun w i hw => ?_, fun c => congrFun (congrArg Sys.cpu he) c⟩
  have := congrFun (congrFun (congrArg Sys.g he) w) i
  simpa [RMap.absS, RMap.projS, RMap.store, mc, hw] using this

/-! ## The theorems, read of the related state of `prog` -/

theorem word_eq {s s' : Sys n} (he : rc.absS s = rc.projS s') {w : String}
    (hw : rc.keepW w = true) (i : Nat) : s.g w i = s'.g w i := refines_word rc he hw i

theorem local_eq {s s' : Sys n} (he : rc.absS s = rc.projS s') (c : Fin n) {x : String}
    (hx : rc.keepL x = true) : (s.cpu c).l x = (s'.cpu c).l x := refines_local rc he c hx

theorem pc_eq {s s' : Sys n} (he : rc.absS s = rc.projS s') (c : Fin n) :
    rc.φ (s.cpu c).pc = (s'.cpu c).pc := refines_pc rc he c

/-- A sum over the CPUs of what each holds in fd.lean's program is the
same read through either map. -/
theorem cpuSum_comp {s s' : Sys n} (he : rc.absS s = rc.projS s') (f : Cpu → Nat) :
    cpuSum s.cpu (fun c => f (mc.abs c)) = cpuSum s'.cpu (fun c => f (m.abs c)) := by
  unfold cpuSum; congr 1
  exact List.map_congr_left (fun c _ => by
    show f (mc.abs (s.cpu c)) = f (m.abs (s'.cpu c)); rw [abs_comp he c])

/-- The open-file count covers a CPU inside a call, with the lock's
real bodies: a file's count is the slots naming it in every table
plus the references the CPUs hold, each CPU holding what fd.lean's
program holds at the place the composed map gives it. -/
theorem open_file_count {s : Sys n} (h : Reach progR (init n) s) (x : Nat) (hx : 1 ≤ x) :
    s.g "fcnt" x =
      countBelow s.g "slot" x SB + cpuSum s.cpu (fun c => (heldF (mc.abs c)).count x) := by
  obtain ⟨s', hr, he⟩ := refines h
  rw [word_eq he (w := "fcnt") rfl, countBelow_congr SB (fun j _ => word_eq he (w := "slot") rfl j),
    CallsFd.open_file_count hr x hx, cpuSum_comp he (fun c => (heldF c).count x)]

/-- A file is freed exactly when the last reference goes: at count
zero no slot names it and no CPU holds it, inside a call or out. -/
theorem freed_unnamed {s : Sys n} (h : Reach progR (init n) s) (x : Nat) (hx : 1 ≤ x)
    (hz : s.g "fcnt" x = 0) :
    (∀ j, j < SB → s.g "slot" j ≠ x) ∧ ∀ c, x ∉ heldF (mc.abs (s.cpu c)) := by
  have e := open_file_count h x hx
  refine ⟨fun j hj hs => ?_, fun c hm => ?_⟩
  · have := countBelow_pos s.g "slot" x SB j hj hs; omega
  · have h1 := cpuSum_ge s.cpu (fun c => (heldF (mc.abs c)).count x) c
    have h2 : 1 ≤ (heldF (mc.abs (s.cpu c))).count x := Fd.count_pos_of_mem hm
    omega

/-- Inside a call, from the test that found a file to the put's first
instruction, the CPU holds exactly the file it got. -/
theorem call_holds {s : Sys n} (h : Reach progR (init n) s) (c : Fin n)
    (hp : mc.φ (s.cpu c).pc = 450) : heldF (mc.abs (s.cpu c)) = [(s.cpu c).l "f"] := by
  obtain ⟨s', hr, he⟩ := refines h
  have hp' : m.φ (s'.cpu c).pc = 450 := by rw [← pc_eq he c]; exact hp
  rw [abs_comp he c, local_eq he c (x := "f") rfl]
  exact CallsFd.call_holds hr c hp'

/-- The file a call holds is a file: not NULL. -/
theorem call_file {s : Sys n} (h : Reach progR (init n) s) (c : Fin n)
    (hp : inCall (rc.φ (s.cpu c).pc) = true) : (s.cpu c).l "f" ≠ 0 := by
  obtain ⟨s', hr, he⟩ := refines h
  rw [local_eq he c (x := "f") rfl]
  exact CallsFd.call_file hr c (by rw [← pc_eq he c]; exact hp)

/-- The file a call holds is not freed under it: its count is at
least one from the test that found it to the put. -/
theorem call_live {s : Sys n} (h : Reach progR (init n) s) (c : Fin n)
    (hlt : rc.φ (s.cpu c).pc < roundAt) (hp : mc.φ (s.cpu c).pc = 450) :
    1 ≤ s.g "fcnt" ((s.cpu c).l "f") := by
  obtain ⟨s', hr, he⟩ := refines h
  rw [local_eq he c (x := "f") rfl, word_eq he (w := "fcnt") rfl]
  exact CallsFd.call_live hr c (by rw [← pc_eq he c]; exact hlt)
    (by rw [← pc_eq he c]; exact hp)

/-- At each fd_commit and fd_unreserve of sys_pipe2's three, at the
store that takes the mark away, the slot named is one, is marked,
and is held reserved by this CPU and by no other. -/
theorem resv_own_at {s : Sys n} (h : Reach progR (init n) s) (c : Fin n)
    (hp : mc.φ (s.cpu c).pc ∈ markStores) :
    (s.cpu c).l "fd" < 1024 ∧
    s.g "resv" ((s.cpu c).l "fdt" * 1024 + (s.cpu c).l "fd") = 1 ∧
    1 ≤ (heldR (mc.abs (s.cpu c))).count ((s.cpu c).l "fdt" * 1024 + (s.cpu c).l "fd") ∧
    ∀ c', c' ≠ c → (s.cpu c).l "fdt" * 1024 + (s.cpu c).l "fd" ∉ heldR (mc.abs (s.cpu c')) := by
  obtain ⟨s', hr, he⟩ := refines h
  have hp' : m.φ (s'.cpu c).pc ∈ markStores := by rw [← pc_eq he c]; exact hp
  obtain ⟨h1, h2, h3, h4⟩ := CallsFd.resv_own_at hr c hp'
  rw [local_eq he c (x := "fd") rfl, local_eq he c (x := "fdt") rfl,
    word_eq he (w := "resv") rfl, abs_comp he c]
  exact ⟨h1, h2, h3, fun c' hne => by rw [abs_comp he c']; exact h4 c' hne⟩

/-- Inside sys_dup or sys_fcntl, from the test that found a file to
the put or to the store that hands it to a slot, the CPU holds the
file it got, the file is one, and its count is at least one. -/
theorem call_holds_hf {s : Sys n} (h : Reach progR (init n) s) (c : Fin n)
    (hp : holdsHf (mc.φ (s.cpu c).pc) = true) :
    (s.cpu c).l "hf" ∈ heldF (mc.abs (s.cpu c)) ∧ (s.cpu c).l "hf" ≠ 0 ∧
      1 ≤ s.g "fcnt" ((s.cpu c).l "hf") := by
  obtain ⟨s', hr, he⟩ := refines h
  have hp' : holdsHf (m.φ (s'.cpu c).pc) = true := by rw [← pc_eq he c]; exact hp
  rw [local_eq he c (x := "hf") rfl, word_eq he (w := "fcnt") rfl, abs_comp he c]
  exact CallsFd.call_holds_hf hr c hp'

/-- Inside sys_pipe2, sys_pipe2_commit or sys_pipe2_abort, from the
first reserve to the first put or the first commit, the CPU holds both
files pipe_create made, and each count is at least one. -/
theorem call_holds_ab {s : Sys n} (h : Reach progR (init n) s) (c : Fin n)
    (hp : holdsAB (mc.φ (s.cpu c).pc) = true) :
    (s.cpu c).l "fa" ∈ heldF (mc.abs (s.cpu c)) ∧ (s.cpu c).l "fb" ∈ heldF (mc.abs (s.cpu c)) ∧
      1 ≤ s.g "fcnt" ((s.cpu c).l "fa") ∧ 1 ≤ s.g "fcnt" ((s.cpu c).l "fb") := by
  obtain ⟨s', hr, he⟩ := refines h
  have hp' : holdsAB (m.φ (s'.cpu c).pc) = true := by rw [← pc_eq he c]; exact hp
  rw [local_eq he c (x := "fa") rfl, local_eq he c (x := "fb") rfl,
    word_eq he (w := "fcnt") rfl, word_eq he (w := "fcnt") rfl, abs_comp he c]
  exact CallsFd.call_holds_ab hr c hp'

/-! No `sorry` beneath the theorems. -/

/-- info: 'Files.CallsFdC.joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms joined
/-- info: 'Files.CallsFdC.open_file_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms open_file_count
/-- info: 'Files.CallsFdC.call_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_live
/-- info: 'Files.CallsFdC.resv_own_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resv_own_at
/-- info: 'Files.CallsFdC.call_holds_hf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_holds_hf
/-- info: 'Files.CallsFdC.call_holds_ab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_holds_ab

end Files.CallsFdC
