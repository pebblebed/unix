-- Copyright 2026 Pebblebed Management Company, LLC.
import files.calls_fdg_sim
import files.fdg_tso

/-!
# files/calls_fdg_ci.lean

The growing table's invariant, of a CPU inside a descriptor call
(PLAN.md, c26b; files/calls_fd_sim.lean's second half over the
growing table, files/fdg.lean).

files/calls_fdg_sim.lean's `joined` puts every state of the joined
program at a state of the table's program with the storages' words
(`progP`); files/fdg_vinv.lean's `sim` puts that one beside a state
of the logical program, where the invariant is. `CJ M s a` is the two
together, of any program whose map `M` keeps what the table's does:
files/fdg_foot.lean's `CI` (the mapped places, the holds, the words,
the tables' slots as the storages' words through each table's storage
and size), every local of the table's program the same, and the CPUs
those of a state `progP` reaches. `cj_of` makes it from a refinement
to `progP`; `beside` is it of the joined program over the lock's
specification, and files/calls_fdg_inv.lean's of the one with the
lock's real bodies.

Read off it, for any such program, at the places of the table's
program its map gives:

* `open_file_count_j`, `freed_unnamed_j`: a file's count is the slots
  naming it in the logical state plus the references the CPUs hold;
  at count zero no slot names it and no CPU holds it;
* `call_holds_j`, `call_file_j`, `call_live_j`: inside one of the six
  calls, from the test that found a file to the put, the CPU holds
  exactly that file, it is one, and its count is at least one;
* `call_holds_hf_j`, `call_holds_ab_j`: the same of sys_dup's and
  sys_fcntl's file, and of sys_pipe2's two;
* `resv_own_at_j`: at each store of fd_commit and fd_unreserve that
  takes a mark away, the slot named is below FD_MAX, is marked in the
  table's storage, and is held reserved by this CPU and by no other.

What differs from files/calls_fd_sim.lean's statements, and why: the
slots are the logical state's (`a.g "slot"`), which are this memory's
storages' words through `CJ.ci.view`, where fd.lean's table had them
as its own words; `resv_own_at_j` says the mark of the storage's own
word besides (`prsv` at the table's storage), which is the word the C
stores; the holds of other CPUs are the logical CPUs', which
`CI.heldf` and `CJ.locs` read of the program's own.
-/

set_option warningAsError true

namespace Files.CallsFdg
open Model
open Files.Fdg (progP progPL progP_eq LocOK heldF heldR heldT SB viewAt chan isP)
open Files.Fdg.Foot (CI)

variable {n : Nat}

/-- A state `s` of a program beside the logical program's `a`, with
every local of the table's program and the physical program's CPUs. -/
structure CJ (M : RMap) (s a : Sys n) : Prop where
  ci : CI M s a
  locs : ∀ c x, Fdg.rmap.keepL x = true → (s.cpu c).l x = (a.cpu c).l x
  phys : ∃ sP : Sys n, Reach progP (init n) sP ∧ sP.cpu = a.cpu

/-- From a refinement to `progP` by a map that keeps what the table's
keeps. -/
theorem cj_of {M : RMap} (hW : M.keepW = Fdg.rmap.keepW) (hL : M.keepL = Fdg.rmap.keepL)
    {s sP : Sys n} (hr : Reach progP (init n) sP)
    (hw : ∀ w i, M.keepW w = true → s.g w i = sP.g w i)
    (hc : ∀ c, M.abs (s.cpu c) = M.proj (sP.cpu c)) : ∃ a : Sys n, CJ M s a := by
  obtain ⟨kW, kL, φ⟩ := M
  simp only at hW hL
  subst hW; subst hL
  generalize hM : RMap.mk Fdg.rmap.keepW Fdg.rmap.keepL φ = M at hw hc ⊢
  have kW : ∀ w, M.keepW w = Fdg.rmap.keepW w := fun w => by rw [← hM]
  have kL : ∀ x, M.keepL x = Fdg.rmap.keepL x := fun x => by rw [← hM]
  have hT : ∀ c, heldT (M.proj c) = heldT c := fun c => by rw [← hM]; rfl
  have hF : ∀ c, heldF (M.proj c) = heldF c := fun c => by rw [← hM]; rfl
  obtain ⟨sA, ra, -, hcpu, -, r⟩ := Fdg.sim hr
  have hc' : ∀ c, M.abs (s.cpu c) = M.proj (sA.cpu c) := fun c => by rw [hc c, hcpu]
  have oth : ∀ w, Fdg.rmap.keepW w = true → ¬ isP w → ∀ i, s.g w i = sA.g w i := by
    intro w hk hp i
    rw [hw w i (by rw [kW]; exact hk)]
    refine r.oth w (fun hl => ?_) hp i
    rcases hl with e | e | e <;> (rw [e] at hk; exact absurd hk (by decide))
  have hloc : ∀ c x, Fdg.rmap.keepL x = true → (s.cpu c).l x = (sA.cpu c).l x := by
    intro c x hx
    have := congrArg (fun q => q.l x) (hc' c)
    simpa [RMap.abs, RMap.proj, RMap.locals, kL, hx] using this
  refine ⟨sA, ⟨ra, fun c => ?_, fun c x hx => hloc c x (Fdg.klocs_kept hx), fun c => ?_, fun c => ?_,
    oth "stor" (by decide) Fdg.not_isP_stor, oth "cap" (by decide) Fdg.not_isP_cap,
    oth "refs" (by decide) (by simp [isP]), oth "box" (by decide) (by simp [isP]),
    oth "slive" (by decide) (by simp [isP]), oth "fcnt" (by decide) (by simp [isP]),
    fun lw pw hch t j hj => ?_⟩, hloc, sP, hr, hcpu⟩
  · have := congrArg (fun q => q.pc) (hc' c)
    simpa [RMap.abs, RMap.proj] using this.symm
  · rw [hc' c]; exact hT _
  · rw [hc' c]; exact hF _
  · rw [r.view lw pw hch t j hj]
    have e1 : Fdg.rmap.keepW pw = true := by
      rcases hch with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> (rw [e]; decide)
    unfold viewAt
    rw [hw "stor" _ (by rw [kW]; decide), hw "cap" _ (by rw [kW]; decide),
      hw pw _ (by rw [kW]; exact e1)]

/-- Every state of the joined program, over the lock's specification,
stands beside a state of the logical program. -/
theorem beside {s : Sys n} (h : Reach prog (init n) s) : ∃ a : Sys n, CJ m s a := by
  obtain ⟨aP, hr, he⟩ := joined h
  exact cj_of (M := m) rfl rfl hr (fun w i hw => (rel_word m he hw i).symm) (fun c => rel_cpu m he c)

section
variable {M : RMap} {s a : Sys n}

/-- The open-file count covers a CPU inside a call. -/
theorem open_file_count_j (j : CJ M s a) (x : Nat) (hx : 1 ≤ x) :
    s.g "fcnt" x =
      countBelow a.g "slot" x SB + cpuSum s.cpu (fun c => (heldF (M.abs c)).count x) := by
  rw [j.ci.fcnt, j.ci.inv.fcount x hx,
    Fdg.Foot.cpuSum_abs (f := fun c => (heldF c).count x) (cpu' := a.cpu) M.abs
      (fun c => by rw [j.ci.heldf c])]

/-- At count zero no slot names the file and no CPU holds it, inside
a call or out. -/
theorem freed_unnamed_j (j : CJ M s a) (x : Nat) (hx : 1 ≤ x) (hz : s.g "fcnt" x = 0) :
    (∀ i, i < SB → a.g "slot" i ≠ x) ∧ ∀ c, x ∉ heldF (M.abs (s.cpu c)) := by
  have e := open_file_count_j j x hx
  refine ⟨fun i hi hs => ?_, fun c hm => ?_⟩
  · have := countBelow_pos a.g "slot" x SB i hi hs; omega
  · have h1 := cpuSum_ge s.cpu (fun c => (heldF (M.abs c)).count x) c
    have h2 : 1 ≤ (heldF (M.abs (s.cpu c))).count x := Fdg.count_pos_of_mem hm
    omega

/-- Inside a call, from the test that found a file to the put's first
instruction, the CPU holds exactly the file it got. -/
theorem call_holds_j (j : CJ M s a) (c : Fin n) (hp : M.φ (s.cpu c).pc = 733) :
    heldF (M.abs (s.cpu c)) = [(s.cpu c).l "f"] := by
  have hpa : (a.cpu c).pc = 733 := by rw [j.ci.pc c, hp]
  have e := (j.ci.inv.loc c).fPf (by omega)
  have e1 : heldF (a.cpu c) = [(a.cpu c).l "pf"] := by
    simp [heldF, Fdg.putHeld, Fdg.pfDropped, hpa]
  rw [j.ci.heldf c, e1, ← e, j.locs c "f" rfl]

/-- The file a call holds is a file: not NULL. -/
theorem call_file_j (j : CJ M s a) (c : Fin n)
    (hp : 733 ≤ M.φ (s.cpu c).pc ∧ M.φ (s.cpu c).pc ≤ 738) : (s.cpu c).l "f" ≠ 0 := by
  obtain ⟨sP, hr, hcpu⟩ := j.phys
  rw [progP_eq] at hr
  have hpa : (sP.cpu c).pc = M.φ (s.cpu c).pc := by rw [hcpu, j.ci.pc c]
  have e := (j.ci.inv.loc c).fPf (by rw [← hcpu, hpa]; omega)
  have hpf := pf_inv hr c (by rw [hpa]; omega)
  rw [j.locs c "f" rfl, e, ← hcpu]; exact hpf

/-- The file a call holds is not freed under it. -/
theorem call_live_j (j : CJ M s a) (c : Fin n) (hp : M.φ (s.cpu c).pc = 733) :
    1 ≤ s.g "fcnt" ((s.cpu c).l "f") := by
  have hf := call_file_j j c (by omega)
  have e := open_file_count_j j ((s.cpu c).l "f") (by omega)
  have h1 := cpuSum_ge s.cpu (fun q => (heldF (M.abs q)).count ((s.cpu c).l "f")) c
  have h2 : (heldF (M.abs (s.cpu c))).count ((s.cpu c).l "f") = 1 := by
    rw [call_holds_j j c hp]; simp
  omega

/-- The table's program's stores that take a mark away, in its
fourteenth operation: fd_unreserve's three and fd_commit's two. -/
def markStores : List Nat := [1115, 1164, 1177, 1211, 1228]

theorem markStores_ok :
    markStores.all (fun p =>
      progPL[p]? == some (.store (Fdg.prsvOf (.var "sl") (.var "fd")) (.lit 0))) = true := by
  decide +kernel

/-- What fd_commit and fd_unreserve require of their caller, of the
state: at each of their stores that take the mark away the slot named
is one, is marked (in the logical table, and so in the table's
storage, the word the store is to), and is held reserved by this CPU
and by no other. -/
theorem resv_own_at_j (j : CJ M s a) (c : Fin n) (hp : M.φ (s.cpu c).pc ∈ markStores) :
    (s.cpu c).l "fd" < 1024 ∧
    a.g "resv" ((s.cpu c).l "fdt" * 1024 + (s.cpu c).l "fd") = 1 ∧
    s.g "prsv" (s.g "stor" ((s.cpu c).l "fdt") * 1024 + (s.cpu c).l "fd") = 1 ∧
    1 ≤ (heldR (a.cpu c)).count ((s.cpu c).l "fdt" * 1024 + (s.cpu c).l "fd") ∧
    ∀ c', c' ≠ c → (s.cpu c).l "fdt" * 1024 + (s.cpu c).l "fd" ∉ heldR (a.cpu c') := by
  have hi := j.ci.inv
  have hpa := j.ci.pc c
  have hfdt := j.locs c "fdt" rfl
  have hfd := j.locs c "fd" rfl
  have hl := hi.loc c
  have hcount : (a.cpu c).l "fd" < 1024 ∧
      1 ≤ (heldR (a.cpu c)).count ((a.cpu c).l "fdt" * 1024 + (a.cpu c).l "fd") := by
    simp only [markStores, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rw [← hpa] at hp
    rcases hp with hp | hp | hp | hp | hp
    · have e := hl.fdRa (by omega); have b := hl.raB (by omega)
      exact ⟨by omega, Fdg.held_ra (by omega) b e⟩
    · have e := hl.fdRa (by omega); have b := hl.raB (by omega)
      exact ⟨by omega, Fdg.held_ra (by omega) b e⟩
    · have e := hl.fdRb (by omega); have b := hl.rbB (by omega)
      exact ⟨by omega, Fdg.held_rb (by omega) b e⟩
    · have e := hl.fdRa (by omega); have b := hl.raB (by omega)
      exact ⟨by omega, Fdg.held_ra (by omega) b e⟩
    · have e := hl.fdRb (by omega); have b := hl.rbB (by omega)
      exact ⟨by omega, Fdg.held_rb (by omega) b e⟩
  have hown := hi.resv_own c hcount.2
  rw [← hfdt, ← hfd] at hcount hown
  refine ⟨hcount.1, hown, ?_, hcount.2, fun c' hne hm => ?_⟩
  · have e := j.ci.view "resv" "prsv" (Or.inr (Or.inr ⟨rfl, rfl⟩)) ((s.cpu c).l "fdt")
      ((s.cpu c).l "fd") hcount.1
    rw [hown] at e
    unfold viewAt at e
    split at e
    · exact e.symm
    · cases e
  · have h1 := Fdg.count_pos_of_mem hm
    have h2 := cpuSum_ge2 a.cpu
      (fun q => (heldR q).count ((s.cpu c).l "fdt" * 1024 + (s.cpu c).l "fd")) hne
    have h3 := hi.rcount ((s.cpu c).l "fdt" * 1024 + (s.cpu c).l "fd")
    have h4 := hi.rone ((s.cpu c).l "fdt" * 1024 + (s.cpu c).l "fd")
    have h5 := hcount.2
    omega

/-- The table's program's places where its thirteenth operation holds
the file it looked up: from the test that found one to its put's
first exchange, or to the store that hands it to a slot. -/
def holdsHf (q : Nat) : Bool :=
  decide ((775 ≤ q ∧ q ≤ 778) ∨ (784 ≤ q ∧ q ≤ 804) ∨ (810 ≤ q ∧ q ≤ 854) ∨ (856 ≤ q ∧ q ≤ 857) ∨
    (864 ≤ q ∧ q ≤ 916))

theorem held_hf {c0 : Cpu} (h : holdsHf c0.pc = true) : c0.l "hf" ∈ heldF c0 := by
  simp only [holdsHf, decide_eq_true_eq] at h
  have hg : (773 ≤ c0.pc ∧ c0.pc ≤ 776) ∨ Fdg.putHeld c0 777 ∨ (784 ≤ c0.pc ∧ c0.pc ≤ 804) ∨
      (810 ≤ c0.pc ∧ c0.pc ≤ 854) ∨ (c0.pc = 855 ∧ 18446744073709547520 < c0.l "r") ∨
      Fdg.putHeld c0 856 ∨ (864 ≤ c0.pc ∧ c0.pc ≤ 914) ∨ Fdg.putHeld c0 915 := by
    unfold Fdg.putHeld; omega
  simp [heldF, hg]

/-- Inside sys_dup or sys_fcntl, from the test that found a file to
the put or to the store that hands the file to a slot, the CPU holds
the file it got, the file is one, and its count is at least one. -/
theorem call_holds_hf_j (j : CJ M s a) (c : Fin n) (hp : holdsHf (M.φ (s.cpu c).pc) = true) :
    (s.cpu c).l "hf" ∈ heldF (M.abs (s.cpu c)) ∧ (s.cpu c).l "hf" ≠ 0 ∧
      1 ≤ s.g "fcnt" ((s.cpu c).l "hf") := by
  have hpa := j.ci.pc c
  have hhf := j.locs c "hf" rfl
  have hm : (s.cpu c).l "hf" ∈ heldF (M.abs (s.cpu c)) := by
    rw [j.ci.heldf c, hhf]; exact held_hf (by rw [hpa]; exact hp)
  have hnz : (s.cpu c).l "hf" ≠ 0 := by
    rw [hhf]
    refine (j.ci.inv.loc c).hfNZ ?_
    rw [hpa]; simp only [holdsHf, decide_eq_true_eq] at hp; omega
  refine ⟨hm, hnz, ?_⟩
  have e := open_file_count_j j ((s.cpu c).l "hf") (by omega)
  have h1 := cpuSum_ge s.cpu (fun q => (heldF (M.abs q)).count ((s.cpu c).l "hf")) c
  have h2 := Fdg.count_pos_of_mem hm
  omega

/-- The places where the fourteenth operation holds both files it
made: from the first reserve to the first of the two puts, on each
way, or to the first commit's store. -/
def holdsAB (q : Nat) : Bool :=
  decide ((953 ≤ q ∧ q ≤ 1116) ∨ (1146 ≤ q ∧ q ≤ 1178) ∨ (1193 ≤ q ∧ q ≤ 1212))

theorem held_fa {c0 : Cpu} (h : holdsAB c0.pc = true) : c0.l "fa" ∈ heldF c0 := by
  simp only [holdsAB, decide_eq_true_eq] at h
  have hg : (936 ≤ c0.pc ∧ c0.pc ≤ 942) ∨ Fdg.putHeld c0 943 ∨
      ((c0.pc = 950 ∨ c0.pc = 952 ∨ c0.pc = 1130 ∨ c0.pc = 1144 ∨ c0.pc = 1145) ∧
        c0.l "pr" < 18446744073709547521) ∨
      (953 ≤ c0.pc ∧ c0.pc ≤ 1116) ∨ Fdg.putHeld c0 1117 ∨ Fdg.putHeld c0 1131 ∨
      (1146 ≤ c0.pc ∧ c0.pc ≤ 1178) ∨ Fdg.putHeld c0 1179 ∨ (1193 ≤ c0.pc ∧ c0.pc ≤ 1212) := by
    omega
  simp [heldF, hg]

theorem held_fb {c0 : Cpu} (h : holdsAB c0.pc = true) : c0.l "fb" ∈ heldF c0 := by
  simp only [holdsAB, decide_eq_true_eq] at h
  have hg : (941 ≤ c0.pc ∧ c0.pc ≤ 942) ∨
      ((c0.pc = 950 ∨ c0.pc = 952 ∨ c0.pc = 1130 ∨ c0.pc = 1144 ∨ c0.pc = 1145) ∧
        c0.l "pr" < 18446744073709547521) ∨
      (953 ≤ c0.pc ∧ c0.pc ≤ 1122) ∨ Fdg.putHeld c0 1123 ∨ (1131 ≤ c0.pc ∧ c0.pc ≤ 1136) ∨
      Fdg.putHeld c0 1137 ∨ (1146 ≤ c0.pc ∧ c0.pc ≤ 1184) ∨ Fdg.putHeld c0 1185 ∨
      (1193 ≤ c0.pc ∧ c0.pc ≤ 1229) := by
    omega
  simp [heldF, hg]

/-- Inside sys_pipe2, sys_pipe2_commit or sys_pipe2_abort, from the
first reserve to the first put or the first commit, the CPU holds
both files pipe_create made, and each count is at least one. -/
theorem call_holds_ab_j (j : CJ M s a) (c : Fin n) (hp : holdsAB (M.φ (s.cpu c).pc) = true) :
    (s.cpu c).l "fa" ∈ heldF (M.abs (s.cpu c)) ∧ (s.cpu c).l "fb" ∈ heldF (M.abs (s.cpu c)) ∧
      1 ≤ s.g "fcnt" ((s.cpu c).l "fa") ∧ 1 ≤ s.g "fcnt" ((s.cpu c).l "fb") := by
  have hpa := j.ci.pc c
  have hfa := j.locs c "fa" rfl
  have hfb := j.locs c "fb" rfl
  have hp' : holdsAB (a.cpu c).pc = true := by rw [hpa]; exact hp
  have hma : (s.cpu c).l "fa" ∈ heldF (M.abs (s.cpu c)) := by
    rw [j.ci.heldf c, hfa]; exact held_fa hp'
  have hmb : (s.cpu c).l "fb" ∈ heldF (M.abs (s.cpu c)) := by
    rw [j.ci.heldf c, hfb]; exact held_fb hp'
  simp only [holdsAB, decide_eq_true_eq] at hp'
  have ha1 : 1 ≤ (s.cpu c).l "fa" := by rw [hfa]; exact (j.ci.inv.loc c).faNZ (by omega)
  have hb1 : 1 ≤ (s.cpu c).l "fb" := by rw [hfb]; exact (j.ci.inv.loc c).fbNZ (by omega)
  refine ⟨hma, hmb, ?_, ?_⟩
  · have e := open_file_count_j j ((s.cpu c).l "fa") ha1
    have h1 := cpuSum_ge s.cpu (fun q => (heldF (M.abs q)).count ((s.cpu c).l "fa")) c
    have h2 := Fdg.count_pos_of_mem hma
    omega
  · have e := open_file_count_j j ((s.cpu c).l "fb") hb1
    have h1 := cpuSum_ge s.cpu (fun q => (heldF (M.abs q)).count ((s.cpu c).l "fb")) c
    have h2 := Fdg.count_pos_of_mem hmb
    omega

end

/-! No `sorry` beneath the theorems. -/

/-- info: 'Files.CallsFdg.joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms joined
/-- info: 'Files.CallsFdg.beside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms beside
/-- info: 'Files.CallsFdg.call_live_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_live_j
/-- info: 'Files.CallsFdg.resv_own_at_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resv_own_at_j
/-- info: 'Files.CallsFdg.call_holds_hf_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_holds_hf_j
/-- info: 'Files.CallsFdg.call_holds_ab_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_holds_ab_j

end Files.CallsFdg
