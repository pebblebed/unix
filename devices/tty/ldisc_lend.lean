-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import model.CallAt
import concurrency.adaptive_gate2
import devices.tty.ldisc_lock

/-!
# devices/tty/ldisc_lend.lean

The line discipline under the terminal's lock with the HAND-OFF
acquire and release inlined (`progLend`; PEB-1099, S4b; at the hand-off bodies since PEB-1144):
devices/tty/ldisc_real.lean's theorems, which are of the previous
bodies, carried to the hand-off ones, in the same statements under
the names that file has, in this namespace (Devices.Tty.Lend).

`progLend` stutter-refines ldisc_lock.lean's `progA` by the hand-off
bodies' contract (concurrency/adaptive_gate2.lean,
`gate2_client`; `respects_lend`, one pass over the abstract
program), which carries what is said of the words and the places:
`mutex`, `free_good`, `enter_good`. What is said of a run does not
come through a projection, in ldisc_real.lean or here, and is proved
of `progLend`'s own instructions: its section is the same statement
at another place (`sect_embL`), closed against the words the hand-off
bodies write (`closedL`: `current`, the owner word and the lock's
own, the hand-off bodies' among them), so the triples apply as they
stand (`section_run`, `section_spec`). So this carry, unlike the
others of S4b, does examine the program with the hand-off bodies:
checks by evaluation over its instructions (`closedL`, `sect_embL`,
`outside_writesL`, `outside_next`, and the two instructions at the
section's ends, `at_ent` and `at_exit`), as ldisc_real.lean has of
the program with the previous bodies. They are this module's build
time, about 75 s where the other carries take a few.

The map is the contract's with its pc map read from the one-pass
table (`Contract.phiT`; `lmap_eq`: it is the contract's map), so the
section's ends are computed (`entL`, `exitL`, model/CallAt.lean,
`Contract.psi`) and named by no number.

`client_inline_lend`: `progLend` is the client written with the hand-off
bodies as they enter the contract (`gate2Acquire`, `gate2Release`:
concurrency/gatelock2.lean's with their names made the lock's own
(concurrency/adaptive_gate2.lean): the hand-off lock, which
concurrency/gatelock2.c, the kernel's lock since the switch of
PEB-1144, is printed from; the renaming is read, not tied step for
step to that program as lendlock2's was). The bound is the
section's own instructions, as in ldisc_real.lean; the hand-off
lock's two procedures are bounded by the lock's theorems, not here.

This module imports the hand-off leaf and ldisc_lock.lean only: it
reaches nothing of the previous bodies (tools/sealcheck.py) and
changes no statement of ldisc_real.lean, which is the theorem of
the previous lock. Sequential consistency only:
the x86-TSO theorem (ldisc_tso.lean) is of the previous bodies
(PEB-1125, part 2).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Devices.Tty.Lend
open Model Model.Seq Devices.Tty
open Concurrency.Adaptive.Spec (absAcquire absRelease gate2Acquire gate2Release gate2Contract
  gate2Contract_ok gate2Words gate2Keep respects_gate2Keep gate2_client)
open Devices.Tty.Lock (progA sect SECT DW KL SectPost)
open Devices.Tty.Real (tw good_words)

/-- The client with the abstract bodies, whose statement the map is
constructed from. -/
abbrev clientA : Stmt := Lock.client absAcquire absRelease

/-- The program with the hand-off lock's bodies inlined. -/
def progLend : List Instr := compile (gate2Contract.inline clientA) 0

set_option maxRecDepth 100000 in
/-- The program with the hand-off bodies is the abstract one with
each call of the lock made the call of its hand-off body. -/
theorem client_inline_lend : gate2Contract.inline clientA = Lock.client gate2Acquire gate2Release := by
  decide +kernel

/-- The map: everything kept but the lock's own, the hand-off bodies'
names among them, and the pc map constructed from the client's
statement, read from its one-pass table (model/Call.lean,
`Contract.phiT`). -/
def lmap : RMap := gate2Contract.rmapOf (gate2Contract.phiT clientA)

set_option maxRecDepth 100000 in
/-- It is the hand-off contract's map for the client. -/
theorem lmap_eq : lmap = gate2Contract.rmap clientA := by
  unfold lmap Call.Contract.rmap
  rw [gate2Contract.phiT_eq gate2Contract_ok clientA (by decide +kernel)]

set_option maxRecDepth 100000 in
/-- The client's instructions read nothing that is the lock's own,
the hand-off bodies' names among them: the one pass the hand-off
contract asks (concurrency/adaptive_gate2.lean, `gate2_client`). -/
theorem respects_lend : respects gate2Keep progA = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The same pass, said of the map. -/
theorem respects_lmap : respects lmap progA = true := by
  rw [lmap_eq]; exact (respects_gate2Keep clientA _).trans respects_lend

set_option maxRecDepth 100000 in
/-- The program with the hand-off bodies refines the one over the
specification, by the contract. -/
theorem sim_lend : simOK lmap progLend progA = true := by
  rw [lmap_eq]; exact gate2_client clientA respects_lend

/-! ## The section in `progLend` -/

/-- The words CPUs outside the section write: the lock's. -/
def DWL (x : String) : Bool := x == "current" || x == "owner" || gate2Words.contains x
/-- The section, said through the map: the pcs whose image is in the
abstract program's section, from its label (abstract 37) to the
instruction before the release's exchange (383), its exit. -/
def inSL (p : Nat) : Bool := decide (37 ≤ lmap.φ p ∧ lmap.φ p < 383)

/-- Where the label stands in `progLend`: the abstract label's pc sent
forward (model/CallAt.lean, `Contract.psi`). It moves with the
lock's bodies and is named by no number. -/
def entL : Nat := gate2Contract.psi clientA 37
/-- Where the release's exchange stands: the abstract release's pc
sent forward. -/
def exitL : Nat := gate2Contract.psi clientA 383

set_option maxRecDepth 100000 in
/-- The label, the section's 345 instructions, then the exchange. -/
theorem exitC_eq : exitL = entL + 1 + 345 := by decide +kernel

set_option maxRecDepth 100000 in
theorem phi_ent : lmap.φ entL = 37 := by decide +kernel
set_option maxRecDepth 100000 in
theorem phi_exit : lmap.φ exitL = 383 := by decide +kernel
set_option maxRecDepth 100000 in
theorem ent_in : inSL entL = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exit_out : inSL exitL = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem after_out : inSL (exitL + 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem init_out : inSL 0 = false ∧ 0 ≠ exitL := by decide +kernel

/-- The one pc with a given image: a walk of the map's table shows
that only `q` has the image `a`, and the abstract program's end is
not `a`. -/
theorem phi_only (a q : Nat)
    (h : Call.Contract.walkAll (fun p v => decide (v = a → p = q)) clientA.size
      (gate2Contract.phiTab clientA) 0 (gate2Contract.phiTab clientA).length = true)
    (hend : clientA.size ≠ a) {p : Nat} (hp : lmap.φ p = a) : p = q := by
  by_cases hl : p < (gate2Contract.phiTab clientA).length
  · exact of_decide_eq_true (gate2Contract.phiT_all clientA _ _ h hl) hp
  · exact absurd ((gate2Contract.phiT_past clientA (by omega)).symm.trans hp) hend

set_option maxRecDepth 100000 in
/-- The label is the one pc whose image is the abstract label. -/
theorem phi_ent_only {p : Nat} (hp : lmap.φ p = 37) : p = entL :=
  phi_only 37 entL (by decide +kernel) (by decide +kernel) hp
set_option maxRecDepth 100000 in
/-- The release's exchange is the one pc whose image is the abstract
release: the hand-off release's other instructions stand at the pc
after it. -/
theorem phi_exit_only {p : Nat} (hp : lmap.φ p = 383) : p = exitL :=
  phi_only 383 exitL (by decide +kernel) (by decide +kernel) hp

theorem closedL : closed progLend DWL KL inSL exitL = true := by decide +kernel
theorem sect_embL : Emb progLend (entL + 1) (compileAt sect (entL + 1) 0) := emb_of_eq (by decide +kernel)
theorem sect_lenL : (compileAt sect (entL + 1) 0).length = 345 := by decide +kernel
theorem at_ent : progLend[entL]? = some (.label "crit") := by decide +kernel
theorem at_exit : progLend[exitL]? =
    some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by decide +kernel

/-- Every instruction outside the section writes only the lock's
words. -/
theorem outside_writesL :
    (List.range progLend.length).all (fun p => inSL p || writesD DWL progLend[p]?) = true := by decide +kernel

/-- Where an instruction outside the section may go: not into the
section but at its first instruction. -/
def okTo (q : Nat) : Bool := (!inSL q && q != exitL) || q == entL
def nextOK (p : Nat) : Option Instr → Bool
  | some (.br _ t) => okTo (p + 1) && okTo t
  | some (.jmp t) => okTo t
  | some (.switch _ _) | some (.ctxinit _ _) => false
  | some _ => okTo (p + 1)
  | none => true

theorem outside_next :
    (List.range progLend.length).all (fun p => inSL p || p == exitL || nextOK p progLend[p]?) = true := by
  decide +kernel

theorem exit_stopsL (g : Store) (c : Cpu) (hp : c.pc = exitL) :
    fstep bounds progLend g c = none := by
  simp [fstep, hp, at_exit, okInstr]

theorem tw_kept : ∀ x, x ∈ tw → lmap.keepW x = true := by decide
theorem tw_apart : ∀ x, x ∈ tw → DWL x = false := by decide

theorem good_agree {g g2 : Store} (ha : AgreeOff DWL g g2) (hg : Good g) : Good g2 :=
  good_words (fun x hx => funext fun i => ha x i (tw_apart x hx)) hg

/-! ## The invariant -/

/-- From here this CPU, alone, reaches the release within the
section's bound, no index out of its array, the terminal well formed
there. -/
def RunLL (g : Store) (c : Cpu) : Prop :=
  ∃ m g' c', m ≤ SECT + 2 ∧ frun bounds progLend m g c = some (g', c') ∧ c'.pc = exitL ∧ Good g'

theorem RunLL.congr {g g2 : Store} {c : Cpu} (hp : inSL c.pc = true ∨ c.pc = exitL)
    (ha : AgreeOff DWL g g2) (h : RunLL g c) : RunLL g2 c := by
  obtain ⟨m, g', c', hm, hr, hpc, hg⟩ := h
  obtain ⟨g2', hr2, ha'⟩ := frun_congr closedL exit_stopsL hp ha hr
  exact ⟨m, g2', c', hm, hr2, hpc, good_agree ha' hg⟩

/-- The section entered, with what the run leaves: the chosen
function's specification of the memory and the locals at the label. -/
theorem run_specL {g : Store} {c : Cpu} (hp : c.pc = entL) (hg : Good g) :
    ∃ m g' c', m ≤ SECT + 2 ∧ frun bounds progLend m g c = some (g', c') ∧ c'.pc = exitL ∧
      SectPost g c.l g' c'.l := by
  obtain ⟨pc, idn, l⟩ := c
  simp only at hp
  subst hp
  obtain ⟨g', l', m, hm, hr, hq⟩ :=
    (Lock.sect_spec (id := idn) g l).flat (entL + 1) 0 sect_embL g l ⟨hg, rfl, rfl⟩
  rw [sect_lenL] at hr
  have h1 : frun bounds progLend 1 g ⟨entL, idn, l⟩ = some (g, ⟨entL + 1, idn, l⟩) := by
    rw [frun_one (c := ⟨entL, idn, l⟩) at_ent rfl]; rfl
  rw [← exitC_eq] at hr
  exact ⟨1 + m, g', ⟨exitL, idn, l'⟩, by omega, frun_add h1 hr, rfl, hq⟩

theorem run_enterL {g : Store} {c : Cpu} (hp : c.pc = entL) (hg : Good g) : RunLL g c := by
  obtain ⟨m, g', c', hm, hr, hpc, hq⟩ := run_specL hp hg
  exact ⟨m, g', c', hm, hr, hpc, hq.1⟩

/-- A state of `progLend`: it projects to a state `progA` reaches, and a
CPU in the section has its run to the release. -/
structure InvL {n : Nat} (s : Sys n) : Prop where
  abs : ∃ s', Reach progA (init n) s' ∧ lmap.absS s = lmap.projS s'
  run : ∀ k : Fin n, (inSL (s.cpu k).pc = true ∨ (s.cpu k).pc = exitL) → RunLL s.g (s.cpu k)

variable {n : Nat}

theorem owns_proj (c : Cpu) : Lock.owns (lmap.proj c) ↔ Lock.owns c := by
  simp [Lock.owns, RMap.proj, RMap.locals, show lmap.keepL "old" = true by decide]

/-- A CPU in the section of `progLend` is in the abstract one. -/
theorem in_owns {s s' : Sys n} (he : lmap.absS s = lmap.projS s') {k : Fin n}
    (hk : inSL (s.cpu k).pc = true ∨ (s.cpu k).pc = exitL) : Lock.owns (s'.cpu k) := by
  have hpc := refines_pc lmap he k
  rcases hk with hk | hk
  · simp only [inSL, decide_eq_true_eq] at hk
    rw [hpc] at hk
    exact Or.inr (Or.inl ((Lock.inS_true _).2 (Or.inr hk)))
  · rw [hk, phi_exit] at hpc
    exact Or.inr (Or.inr hpc.symm)

theorem exclL {s : Sys n} (h : InvL s) {j k : Fin n}
    (hj : inSL (s.cpu j).pc = true ∨ (s.cpu j).pc = exitL)
    (hk : inSL (s.cpu k).pc = true ∨ (s.cpu k).pc = exitL) : j = k := by
  obtain ⟨s', hr', he⟩ := h.abs
  exact Lock.owns_unique (Lock.reach_inv hr') (in_owns he hj) (in_owns he hk)

/-- Where a step outside the section goes. -/
theorem step_next {s : Sys n} {k : Fin n} (v : Nat)
    (h : nextOK (s.cpu k).pc progLend[(s.cpu k).pc]? = true) (h0 : okTo (s.cpu k).pc = true) :
    okTo ((step progLend s k v).cpu k).pc = true := by
  unfold step
  cases hi : progLend[(s.cpu k).pc]? with
  | none => simpa using h0
  | some ins =>
    rw [hi] at h
    cases ins <;> simp only [nextOK] at h <;> simp [execInstr, upd_apply] <;>
      first | exact h | cases h | skip
    case br c t =>
      simp only [Bool.and_eq_true] at h
      split
      · exact h.1
      · exact h.2

theorem inv_initL : InvL (init n) :=
  ⟨Reach_refines lmap respects_lmap sim_lend (gate2Contract.phiT_zero gate2Contract_ok clientA (by decide)) Reach.refl,
    fun k h => by
      have h0 : ((init n).cpu k).pc = 0 := rfl
      rw [h0] at h
      rcases h with h | h
      · rw [init_out.1] at h; cases h
      · exact (init_out.2 h).elim⟩

theorem inv_stepL (s : Sys n) (k : Fin n) (v : Nat) (h : InvL s) : InvL (step progLend s k v) := by
  obtain ⟨s', hr', he⟩ := h.abs
  have habs : ∃ s'', Reach progA (init n) s'' ∧
      lmap.absS (step progLend s k v) = lmap.projS s'' := by
    rcases sim_step lmap sim_lend s k v with hs | hm
    · exact ⟨s', hr', hs.trans he⟩
    · exact ⟨step progA s' k v, Reach.next k v hr', by
        rw [hm, he]; exact (projS_step lmap respects_lmap s' k v).symm⟩
  refine ⟨habs, ?_⟩
  by_cases hS : inSL (s.cpu k).pc = true
  · -- the holder's step: its run's first
    obtain ⟨m, g', c', hm, hr, hpc, hg⟩ := h.run k (Or.inl hS)
    cases m with
    | zero =>
      simp only [frun, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨_, rfl⟩ := hr
      rw [hpc, exit_out] at hS; cases hS
    | succ m =>
      obtain ⟨r1, hs1, hr1⟩ := frun_succ hr
      rw [fstep_step hs1 v]
      intro j hj
      by_cases hjk : j = k
      · subst hjk
        simp only [upd_apply, ite_true]
        exact ⟨m, g', c', by omega, hr1, hpc, hg⟩
      · simp only [upd_apply, hjk, ite_false] at hj
        exact absurd (exclL h hj (Or.inl hS)) hjk
  · by_cases hX : (s.cpu k).pc = exitL
    · -- the release's exchange
      intro j hj
      by_cases hjk : j = k
      · subst hjk
        have e : ((step progLend s j v).cpu j).pc = exitL + 1 := by
          simp [step, hX, at_exit, execInstr, upd_apply]
        rw [e] at hj
        rcases hj with hj | hj
        · rw [after_out] at hj; cases hj
        · omega
      · rw [step_other s v (fun e => hjk e.symm)] at hj
        exact absurd (exclL h hj (Or.inr hX)) hjk
    · -- a step outside the section
      have hSf : inSL (s.cpu k).pc = false := by simpa using hS
      have hw : writesD DWL progLend[(s.cpu k).pc]? = true := by
        by_cases hlt : (s.cpu k).pc < progLend.length
        · have := (List.all_eq_true.1 outside_writesL) _ (List.mem_range.2 hlt)
          simpa [hSf] using this
        · rw [List.getElem?_eq_none (by omega)]; rfl
      have hn : nextOK (s.cpu k).pc progLend[(s.cpu k).pc]? = true := by
        by_cases hlt : (s.cpu k).pc < progLend.length
        · have := (List.all_eq_true.1 outside_next) _ (List.mem_range.2 hlt)
          simpa [hSf, hX] using this
        · rw [List.getElem?_eq_none (by omega)]; rfl
      have hag : AgreeOff DWL s.g (step progLend s k v).g := step_writesD v hw
      intro j hj
      by_cases hjk : j = k
      · subst hjk
        have hok := step_next v hn (by simp [okTo, hSf, hX])
        have h67 : ((step progLend s j v).cpu j).pc = entL := by
          rcases hj with hj | hj
          · simpa [okTo, hj] using hok
          · rw [hj] at hok
            simp only [okTo, bne_self_eq_false, Bool.and_false, Bool.false_or, beq_iff_eq] at hok
            rw [exitC_eq] at hok; omega
        obtain ⟨s'', hr'', he''⟩ := habs
        have hpc'' : (s''.cpu j).pc = 37 := by
          rw [← refines_pc lmap he'' j, h67]; exact phi_ent
        have hg'' := Lock.enter_good hr'' j (Or.inr hpc'')
        exact run_enterL h67 (good_words (fun x hx => funext fun i =>
          refines_word lmap he'' (tw_kept x hx) i) hg'')
      · rw [step_other s v (fun e => hjk e.symm)] at hj ⊢
        exact (h.run j hj).congr hj hag

/-! ## The theorems -/

theorem reach_invL {s : Sys n} (h : Reach progLend (init n) s) : InvL s :=
  Reach.inv inv_initL (fun s k v hs => inv_stepL s k v hs) h

/-- At most one CPU has the terminal's lock: is, read through the pc
map, between the compare-and-swap that took it and the exchange that
gives it back. -/
theorem mutex {s : Sys n} (h : Reach progLend (init n) s) {j k : Fin n}
    (hj : Lock.owns (lmap.abs (s.cpu j))) (hk : Lock.owns (lmap.abs (s.cpu k))) : j = k := by
  obtain ⟨s', hr', he⟩ := (reach_invL h).abs
  have hcpu : ∀ c, lmap.abs (s.cpu c) = lmap.proj (s'.cpu c) := fun c =>
    congrArg (fun t => t.cpu c) he
  rw [hcpu, owns_proj] at hj hk
  exact Lock.mutex hr' hj hk

/-- Whenever the lock is free the terminal is well formed. -/
theorem free_good {s : Sys n} (h : Reach progLend (init n) s) (hf : s.g "owner" 1 = 0) :
    Good s.g := by
  obtain ⟨s', hr', he⟩ := (reach_invL h).abs
  have ho : s'.g "owner" 1 = 0 := by
    rw [← refines_word lmap he (w := "owner") (by decide) 1]; exact hf
  exact good_words (fun x hx => funext fun i => refines_word lmap he (tw_kept x hx) i)
    (Lock.free_good hr' ho)

/-- A CPU in the section, run alone from where it is, reaches the
release within the section's bound, every index in its array, with
the terminal well formed. -/
theorem section_run {s : Sys n} (h : Reach progLend (init n) s) (k : Fin n)
    (hS : inSL (s.cpu k).pc = true) :
    ∃ m g' c', m ≤ SECT + 2 ∧ frun bounds progLend m s.g (s.cpu k) = some (g', c') ∧ c'.pc = exitL ∧
      Good g' :=
  (reach_invL h).run k (Or.inl hS)

/-- The terminal is well formed when a CPU has just taken the lock. -/
theorem enter_good {s : Sys n} (h : Reach progLend (init n) s) (k : Fin n)
    (hp : lmap.φ (s.cpu k).pc = 37) : Good s.g := by
  obtain ⟨s', hr', he⟩ := (reach_invL h).abs
  have hpc : (s'.cpu k).pc = 37 := by rw [← refines_pc lmap he k]; exact hp
  exact good_words (fun x hx => funext fun i => refines_word lmap he (tw_kept x hx) i)
    (Lock.enter_good hr' k (Or.inr hpc))

/-- No CPU but the holder is at an instruction that writes a word of
the terminal's. -/
theorem inv_outL {s : Sys n} (hi : InvL s) {j k : Fin n} (hS : inSL (s.cpu k).pc = true)
    (hjk : j ≠ k) : writesD DWL progLend[(s.cpu j).pc]? = true := by
  have hnot : inSL (s.cpu j).pc = false := by
    cases hc : inSL (s.cpu j).pc with
    | false => rfl
    | true => exact absurd (exclL hi (Or.inl hc) (Or.inl hS)) hjk
  by_cases hlt : (s.cpu j).pc < progLend.length
  · have := (List.all_eq_true.1 outside_writesL) _ (List.mem_range.2 hlt)
    simpa [hnot] using this
  · rw [List.getElem?_eq_none (by omega)]; rfl

/-- The section is its specification, with the hand-off lock's bodies, on
any number of CPUs. Let CPU `k` have just taken the lock in a
reachable state `s`. The terminal is well formed there (`enter_good`),
and there is the run of `k` alone from `s`: within SECT + 2
instructions, every index in its array, to the release, leaving what
the chosen function's specification says of the terminal as it is in
`s` (`SectPost`: `Spec.input`, `Spec.take`, `Spec.flush`, `Spec.mode`
or `Spec.readable`, state, results and echo). And that run is what
happens: in every state `t` reached from `s`, whatever the other CPUs
did, in the lock's bodies or anywhere, either `k` is where `i` of the
run's steps put it and the terminal's words are what they made them,
or `k` went through the run's last state, the terminal's words the
run's last. -/
theorem section_spec {s t : Sys n} (h : Reach progLend (init n) s) (k : Fin n)
    (hp : lmap.φ (s.cpu k).pc = 37) (ht : Reach progLend s t) :
    ∃ m g' c', m ≤ SECT + 2 ∧ frun bounds progLend m s.g (s.cpu k) = some (g', c') ∧ c'.pc = exitL ∧
      SectPost s.g (s.cpu k).l g' c'.l ∧
      ((∃ i gi, i ≤ m ∧ frun bounds progLend i s.g (s.cpu k) = some (gi, t.cpu k) ∧
          AgreeOff DWL gi t.g) ∨
       (∃ u, Reach progLend s u ∧ Reach progLend u t ∧ u.cpu k = c' ∧ AgreeOff DWL g' u.g)) := by
  have hp' := phi_ent_only hp
  obtain ⟨m, g', c', hm, hr, hpc, hq⟩ := run_specL hp' (enter_good h k hp)
  exact ⟨m, g', c', hm, hr, hpc, hq,
    (follows (I := fun s => InvL s) closedL exit_stopsL (fun s j v hs => inv_stepL s j v hs)
      (fun s j hs hS hjk => inv_outL hs hS hjk) (reach_invL h) (Or.inl (by rw [hp']; exact ent_in)) hr hpc
      ht).2⟩

/-- info: 'Devices.Tty.Lend.mutex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mutex

/-- info: 'Devices.Tty.Lend.section_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms section_spec

end Devices.Tty.Lend
