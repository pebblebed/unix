-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import model.CallAt
import concurrency.adaptive_call
import devices.tty.ldisc_lock

/-!
# devices/tty/ldisc_real.lean

The line discipline under the terminal's lock with the lock's real
bodies: ldisc_lock.lean's theorems, of the program the C was until
the lending switch (PEB-1099): the previous lock's bodies inlined.
The kernel's is devices/tty/ldisc_lend.lean's. Proof
only; HACKING.md, recipes 9 and 15.

`progC` is ldisc_lock.lean's client with `adaptive_acquire` and
`adaptive_release` as concurrency/adaptive.lean has them (the spin,
the turnstile, the wake) where `progA` has their specification. It
stutter-refines `progA` (model/Refine.lean; `sim_ok`, a check of its
446 instructions), which carries what is said of the words and the
places: `mutex` and `free_good`. What is said of a run does not come
through a projection, and is proved here of `progC`'s own
instructions: its section is the same statement at another place
(`sect_embC`), closed against the words the lock's bodies write
(`closedC`: the owner word, the thread table and the lock's private
words, the turnstile's among them), so the triples apply as they
stand.

Of every state `progC` reaches from zeroed memory:

* `mutex`: at most one CPU is between the lock's being taken and the
  exchange that gives it back.
* `free_good`: whenever the lock is free the terminal is well formed.
* `section_run`: a CPU in the section, alone, reaches the release
  within SECT + 2 instructions, every index in its array, the
  terminal well formed there.
* `section_spec`: a CPU that has just taken the lock finds the
  terminal well formed; its run alone from there leaves what the
  chosen function's specification says of that terminal
  (`Lock.SectPost`); and that run is what happens, whatever the other
  CPUs do meanwhile (model/SeqRegion.lean, `follows`).

The bound is the section's own instructions: class tty's TTY_MAX
(concurrency/LOCKORDER) in model steps, the echo's console section
apart. The lock's two procedures are bounded by the lock's theorems
(concurrency/adaptive_bound.lean), not here.

Assumed: that tty.c takes and releases the lock around each call as
this program does; `tty_emit` (arch/x86_64/INVARIANTS.md). The
semantics is sequentially consistent (ldisc_tso.lean has x86-TSO);
one thread per CPU.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Devices.Tty.Real
open Model Model.Seq Devices.Tty Concurrency.Adaptive
open Devices.Tty.Lock (progA sect SECT DW KL SectPost)

/-- The program the C was until the lending switch (PEB-1099): the
previous lock's real bodies inlined. -/
def progC : List Instr := compile (Lock.client acquire release) 0

/-- The map: everything kept but the lock's own, and the pc map
constructed from the client's statement (model/Call.lean,
`Contract.phiT`): the client's instructions go to themselves, moved
by the bodies' sizes, the bodies by their maps. Where the bodies'
lengths put the label, the section and the release in `progC` is
computed from this map (`entC`, `exitC`) and named by no number. -/
def rmap : RMap :=
  { keepW := fun w => !Spec.privateWords.contains w
    keepL := fun x => !Spec.privateLocals.contains x
    φ := Spec.lockContract.phiT (Lock.client Spec.absAcquire Spec.absRelease) }

theorem respects_ok : respects rmap progA = true := by decide +kernel
set_option maxRecDepth 100000 in
/-- The client's instructions read nothing that is the lock's own:
the pass over the abstract program that the lock's contract asks
(concurrency/adaptive_call.lean, `lockContract`). -/
theorem respects_lock : respects (Spec.lockContract.rmap (Lock.client Spec.absAcquire Spec.absRelease)) progA = true := by
  decide +kernel
set_option maxRecDepth 100000 in
/-- The program with the real bodies is the abstract one with each
call of the lock made the call of its real body. -/
theorem client_inline : Spec.lockContract.inline (Lock.client Spec.absAcquire Spec.absRelease) = Lock.client acquire release := by
  decide +kernel
/-- The program with the real lock refines the one over its
specification: by the lock's contract (model/Call.lean,
`Contract.simOK_inline_of`), with no check of the 446 instructions
that inline the real bodies. -/
theorem sim_ok : simOK rmap progC progA = true := by
  have h := Spec.lockContract.simOK_inline_of Spec.lockContract_ok (Lock.client Spec.absAcquire Spec.absRelease) rmap
    (Spec.lockContract.phiT_eq Spec.lockContract_ok _ (by decide)) (by decide) respects_lock respects_ok
  rwa [client_inline] at h

/-! ## The section in `progC` -/

/-- The words CPUs outside the section write: the lock's. -/
def DWC (x : String) : Bool := x == "current" || x == "owner" || Spec.privateWords.contains x
/-- The client with the abstract bodies, whose statement the map is
constructed from. -/
abbrev clientA : Stmt := Lock.client Spec.absAcquire Spec.absRelease

/-- The section, said through the map: the pcs whose image is in the
abstract program's section, from its label (abstract 37) to the
instruction before the release's exchange (383), its exit. -/
def inSC (p : Nat) : Bool := decide (37 ≤ rmap.φ p ∧ rmap.φ p < 383)

/-- Where the label stands in `progC`: the abstract label's pc sent
forward (model/CallAt.lean, `Contract.psi`). It moves with the
lock's bodies and is named by no number. -/
def entC : Nat := Spec.lockContract.psi clientA 37
/-- Where the release's exchange stands: the abstract release's pc
sent forward. -/
def exitC : Nat := Spec.lockContract.psi clientA 383

set_option maxRecDepth 100000 in
/-- The label, the section's 345 instructions, then the exchange. -/
theorem exitC_eq : exitC = entC + 1 + 345 := by decide +kernel

set_option maxRecDepth 100000 in
theorem phi_ent : rmap.φ entC = 37 := by decide +kernel
set_option maxRecDepth 100000 in
theorem phi_exit : rmap.φ exitC = 383 := by decide +kernel
set_option maxRecDepth 100000 in
theorem ent_in : inSC entC = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exit_out : inSC exitC = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem after_out : inSC (exitC + 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem init_out : inSC 0 = false ∧ 0 ≠ exitC := by decide +kernel

/-- The one pc with a given image: a walk of the map's table shows
that only `q` has the image `a`, and the abstract program's end is
not `a`. -/
theorem phi_only (a q : Nat)
    (h : Call.Contract.walkAll (fun p v => decide (v = a → p = q)) clientA.size
      (Spec.lockContract.phiTab clientA) 0 (Spec.lockContract.phiTab clientA).length = true)
    (hend : clientA.size ≠ a) {p : Nat} (hp : rmap.φ p = a) : p = q := by
  by_cases hl : p < (Spec.lockContract.phiTab clientA).length
  · exact of_decide_eq_true (Spec.lockContract.phiT_all clientA _ _ h hl) hp
  · exact absurd ((Spec.lockContract.phiT_past clientA (by omega)).symm.trans hp) hend

set_option maxRecDepth 100000 in
/-- The label is the one pc whose image is the abstract label. -/
theorem phi_ent_only {p : Nat} (hp : rmap.φ p = 37) : p = entC :=
  phi_only 37 entC (by decide +kernel) (by decide +kernel) hp
set_option maxRecDepth 100000 in
/-- The release's exchange is the one pc whose image is the abstract
release: the real release's other instructions stand at the pc after
it. -/
theorem phi_exit_only {p : Nat} (hp : rmap.φ p = 383) : p = exitC :=
  phi_only 383 exitC (by decide +kernel) (by decide +kernel) hp

theorem closedC : closed progC DWC KL inSC exitC = true := by decide +kernel
theorem sect_embC : Emb progC (entC + 1) (compileAt sect (entC + 1) 0) := emb_of_eq (by decide +kernel)
theorem sect_lenC : (compileAt sect (entC + 1) 0).length = 345 := by decide +kernel
theorem at_ent : progC[entC]? = some (.label "crit") := by decide +kernel
theorem at_exit : progC[exitC]? =
    some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by decide +kernel

/-- Every instruction outside the section writes only the lock's
words. -/
theorem outside_writesC :
    (List.range progC.length).all (fun p => inSC p || writesD DWC progC[p]?) = true := by decide +kernel

/-- Where an instruction outside the section may go: not into the
section but at its first instruction. -/
def okTo (q : Nat) : Bool := (!inSC q && q != exitC) || q == entC
def nextOK (p : Nat) : Option Instr → Bool
  | some (.br _ t) => okTo (p + 1) && okTo t
  | some (.jmp t) => okTo t
  | some (.switch _ _) | some (.ctxinit _ _) => false
  | some _ => okTo (p + 1)
  | none => true

theorem outside_next :
    (List.range progC.length).all (fun p => inSC p || p == exitC || nextOK p progC[p]?) = true := by
  decide +kernel

theorem exit_stopsC (g : Store) (c : Cpu) (hp : c.pc = exitC) :
    fstep bounds progC g c = none := by
  simp [fstep, hp, at_exit, okInstr]

theorem tw_kept : ∀ x, x ∈ tw → rmap.keepW x = true := by decide
theorem tw_apart : ∀ x, x ∈ tw → DWC x = false := by decide

theorem good_agree {g g2 : Store} (ha : AgreeOff DWC g g2) (hg : Good g) : Good g2 :=
  good_words (fun x hx => funext fun i => ha x i (tw_apart x hx)) hg

/-! ## The invariant -/

/-- From here this CPU, alone, reaches the release within the
section's bound, no index out of its array, the terminal well formed
there. -/
def RunCC (g : Store) (c : Cpu) : Prop :=
  ∃ m g' c', m ≤ SECT + 2 ∧ frun bounds progC m g c = some (g', c') ∧ c'.pc = exitC ∧ Good g'

theorem RunCC.congr {g g2 : Store} {c : Cpu} (hp : inSC c.pc = true ∨ c.pc = exitC)
    (ha : AgreeOff DWC g g2) (h : RunCC g c) : RunCC g2 c := by
  obtain ⟨m, g', c', hm, hr, hpc, hg⟩ := h
  obtain ⟨g2', hr2, ha'⟩ := frun_congr closedC exit_stopsC hp ha hr
  exact ⟨m, g2', c', hm, hr2, hpc, good_agree ha' hg⟩

/-- The section entered, with what the run leaves: the chosen
function's specification of the memory and the locals at the label. -/
theorem run_specC {g : Store} {c : Cpu} (hp : c.pc = entC) (hg : Good g) :
    ∃ m g' c', m ≤ SECT + 2 ∧ frun bounds progC m g c = some (g', c') ∧ c'.pc = exitC ∧
      SectPost g c.l g' c'.l := by
  obtain ⟨pc, idn, l⟩ := c
  simp only at hp
  subst hp
  obtain ⟨g', l', m, hm, hr, hq⟩ :=
    (Lock.sect_spec (id := idn) g l).flat (entC + 1) 0 sect_embC g l ⟨hg, rfl, rfl⟩
  rw [sect_lenC] at hr
  have h1 : frun bounds progC 1 g ⟨entC, idn, l⟩ = some (g, ⟨entC + 1, idn, l⟩) := by
    rw [frun_one (c := ⟨entC, idn, l⟩) at_ent rfl]; rfl
  rw [← exitC_eq] at hr
  exact ⟨1 + m, g', ⟨exitC, idn, l'⟩, by omega, frun_add h1 hr, rfl, hq⟩

theorem run_enterC {g : Store} {c : Cpu} (hp : c.pc = entC) (hg : Good g) : RunCC g c := by
  obtain ⟨m, g', c', hm, hr, hpc, hq⟩ := run_specC hp hg
  exact ⟨m, g', c', hm, hr, hpc, hq.1⟩

/-- A state of `progC`: it projects to a state `progA` reaches, and a
CPU in the section has its run to the release. -/
structure InvC {n : Nat} (s : Sys n) : Prop where
  abs : ∃ s', Reach progA (init n) s' ∧ rmap.absS s = rmap.projS s'
  run : ∀ k : Fin n, (inSC (s.cpu k).pc = true ∨ (s.cpu k).pc = exitC) → RunCC s.g (s.cpu k)

variable {n : Nat}

theorem owns_proj (c : Cpu) : Lock.owns (rmap.proj c) ↔ Lock.owns c := by
  simp [Lock.owns, RMap.proj, RMap.locals, rmap, Spec.privateLocals]

/-- A CPU in the concrete section is in the abstract one. -/
theorem in_owns {s s' : Sys n} (he : rmap.absS s = rmap.projS s') {k : Fin n}
    (hk : inSC (s.cpu k).pc = true ∨ (s.cpu k).pc = exitC) : Lock.owns (s'.cpu k) := by
  have hpc := refines_pc rmap he k
  rcases hk with hk | hk
  · simp only [inSC, decide_eq_true_eq] at hk
    rw [hpc] at hk
    exact Or.inr (Or.inl ((Lock.inS_true _).2 (Or.inr hk)))
  · rw [hk, phi_exit] at hpc
    exact Or.inr (Or.inr hpc.symm)

theorem exclC {s : Sys n} (h : InvC s) {j k : Fin n}
    (hj : inSC (s.cpu j).pc = true ∨ (s.cpu j).pc = exitC)
    (hk : inSC (s.cpu k).pc = true ∨ (s.cpu k).pc = exitC) : j = k := by
  obtain ⟨s', hr', he⟩ := h.abs
  exact Lock.owns_unique (Lock.reach_inv hr') (in_owns he hj) (in_owns he hk)

/-- Where a step outside the section goes. -/
theorem step_next {s : Sys n} {k : Fin n} (v : Nat)
    (h : nextOK (s.cpu k).pc progC[(s.cpu k).pc]? = true) (h0 : okTo (s.cpu k).pc = true) :
    okTo ((step progC s k v).cpu k).pc = true := by
  unfold step
  cases hi : progC[(s.cpu k).pc]? with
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

theorem inv_initC : InvC (init n) :=
  ⟨Reach_refines rmap respects_ok sim_ok (Spec.lockContract.phiT_zero Spec.lockContract_ok (Lock.client Spec.absAcquire Spec.absRelease) (by decide)) Reach.refl,
    fun k h => by
      have h0 : ((init n).cpu k).pc = 0 := rfl
      rw [h0] at h
      rcases h with h | h
      · rw [init_out.1] at h; cases h
      · exact (init_out.2 h).elim⟩

theorem inv_stepC (s : Sys n) (k : Fin n) (v : Nat) (h : InvC s) : InvC (step progC s k v) := by
  obtain ⟨s', hr', he⟩ := h.abs
  have habs : ∃ s'', Reach progA (init n) s'' ∧
      rmap.absS (step progC s k v) = rmap.projS s'' := by
    rcases sim_step rmap sim_ok s k v with hs | hm
    · exact ⟨s', hr', hs.trans he⟩
    · exact ⟨step progA s' k v, Reach.next k v hr', by
        rw [hm, he]; exact (projS_step rmap respects_ok s' k v).symm⟩
  refine ⟨habs, ?_⟩
  by_cases hS : inSC (s.cpu k).pc = true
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
        exact absurd (exclC h hj (Or.inl hS)) hjk
  · by_cases hX : (s.cpu k).pc = exitC
    · -- the release's exchange
      intro j hj
      by_cases hjk : j = k
      · subst hjk
        have e : ((step progC s j v).cpu j).pc = exitC + 1 := by
          simp [step, hX, at_exit, execInstr, upd_apply]
        rw [e] at hj
        rcases hj with hj | hj
        · rw [after_out] at hj; cases hj
        · omega
      · rw [step_other s v (fun e => hjk e.symm)] at hj
        exact absurd (exclC h hj (Or.inr hX)) hjk
    · -- a step outside the section
      have hSf : inSC (s.cpu k).pc = false := by simpa using hS
      have hw : writesD DWC progC[(s.cpu k).pc]? = true := by
        by_cases hlt : (s.cpu k).pc < progC.length
        · have := (List.all_eq_true.1 outside_writesC) _ (List.mem_range.2 hlt)
          simpa [hSf] using this
        · rw [List.getElem?_eq_none (by omega)]; rfl
      have hn : nextOK (s.cpu k).pc progC[(s.cpu k).pc]? = true := by
        by_cases hlt : (s.cpu k).pc < progC.length
        · have := (List.all_eq_true.1 outside_next) _ (List.mem_range.2 hlt)
          simpa [hSf, hX] using this
        · rw [List.getElem?_eq_none (by omega)]; rfl
      have hag : AgreeOff DWC s.g (step progC s k v).g := step_writesD v hw
      intro j hj
      by_cases hjk : j = k
      · subst hjk
        have hok := step_next v hn (by simp [okTo, hSf, hX])
        have h67 : ((step progC s j v).cpu j).pc = entC := by
          rcases hj with hj | hj
          · simpa [okTo, hj] using hok
          · rw [hj] at hok
            simp only [okTo, bne_self_eq_false, Bool.and_false, Bool.false_or, beq_iff_eq] at hok
            rw [exitC_eq] at hok; omega
        obtain ⟨s'', hr'', he''⟩ := habs
        have hpc'' : (s''.cpu j).pc = 37 := by
          rw [← refines_pc rmap he'' j, h67]; exact phi_ent
        have hg'' := Lock.enter_good hr'' j (Or.inr hpc'')
        exact run_enterC h67 (good_words (fun x hx => funext fun i =>
          refines_word rmap he'' (tw_kept x hx) i) hg'')
      · rw [step_other s v (fun e => hjk e.symm)] at hj ⊢
        exact (h.run j hj).congr hj hag

/-! ## The theorems -/

theorem reach_invC {s : Sys n} (h : Reach progC (init n) s) : InvC s :=
  Reach.inv inv_initC (fun s k v hs => inv_stepC s k v hs) h

/-- At most one CPU has the terminal's lock: is, read through the pc
map, between the compare-and-swap that took it and the exchange that
gives it back. -/
theorem mutex {s : Sys n} (h : Reach progC (init n) s) {j k : Fin n}
    (hj : Lock.owns (rmap.abs (s.cpu j))) (hk : Lock.owns (rmap.abs (s.cpu k))) : j = k := by
  obtain ⟨s', hr', he⟩ := (reach_invC h).abs
  have hcpu : ∀ c, rmap.abs (s.cpu c) = rmap.proj (s'.cpu c) := fun c =>
    congrArg (fun t => t.cpu c) he
  rw [hcpu, owns_proj] at hj hk
  exact Lock.mutex hr' hj hk

/-- Whenever the lock is free the terminal is well formed. -/
theorem free_good {s : Sys n} (h : Reach progC (init n) s) (hf : s.g "owner" 1 = 0) :
    Good s.g := by
  obtain ⟨s', hr', he⟩ := (reach_invC h).abs
  have ho : s'.g "owner" 1 = 0 := by
    rw [← refines_word rmap he (w := "owner") (by decide) 1]; exact hf
  exact good_words (fun x hx => funext fun i => refines_word rmap he (tw_kept x hx) i)
    (Lock.free_good hr' ho)

/-- A CPU in the section, run alone from where it is, reaches the
release within the section's bound, every index in its array, with
the terminal well formed. -/
theorem section_run {s : Sys n} (h : Reach progC (init n) s) (k : Fin n)
    (hS : inSC (s.cpu k).pc = true) :
    ∃ m g' c', m ≤ SECT + 2 ∧ frun bounds progC m s.g (s.cpu k) = some (g', c') ∧ c'.pc = exitC ∧
      Good g' :=
  (reach_invC h).run k (Or.inl hS)

/-- The terminal is well formed when a CPU has just taken the lock. -/
theorem enter_good {s : Sys n} (h : Reach progC (init n) s) (k : Fin n)
    (hp : rmap.φ (s.cpu k).pc = 37) : Good s.g := by
  obtain ⟨s', hr', he⟩ := (reach_invC h).abs
  have hpc : (s'.cpu k).pc = 37 := by rw [← refines_pc rmap he k]; exact hp
  exact good_words (fun x hx => funext fun i => refines_word rmap he (tw_kept x hx) i)
    (Lock.enter_good hr' k (Or.inr hpc))

/-- No CPU but the holder is at an instruction that writes a word of
the terminal's. -/
theorem inv_outC {s : Sys n} (hi : InvC s) {j k : Fin n} (hS : inSC (s.cpu k).pc = true)
    (hjk : j ≠ k) : writesD DWC progC[(s.cpu j).pc]? = true := by
  have hnot : inSC (s.cpu j).pc = false := by
    cases hc : inSC (s.cpu j).pc with
    | false => rfl
    | true => exact absurd (exclC hi (Or.inl hc) (Or.inl hS)) hjk
  by_cases hlt : (s.cpu j).pc < progC.length
  · have := (List.all_eq_true.1 outside_writesC) _ (List.mem_range.2 hlt)
    simpa [hnot] using this
  · rw [List.getElem?_eq_none (by omega)]; rfl

/-- The section is its specification, with the lock's real bodies, on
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
theorem section_spec {s t : Sys n} (h : Reach progC (init n) s) (k : Fin n)
    (hp : rmap.φ (s.cpu k).pc = 37) (ht : Reach progC s t) :
    ∃ m g' c', m ≤ SECT + 2 ∧ frun bounds progC m s.g (s.cpu k) = some (g', c') ∧ c'.pc = exitC ∧
      SectPost s.g (s.cpu k).l g' c'.l ∧
      ((∃ i gi, i ≤ m ∧ frun bounds progC i s.g (s.cpu k) = some (gi, t.cpu k) ∧
          AgreeOff DWC gi t.g) ∨
       (∃ u, Reach progC s u ∧ Reach progC u t ∧ u.cpu k = c' ∧ AgreeOff DWC g' u.g)) := by
  have hp' := phi_ent_only hp
  obtain ⟨m, g', c', hm, hr, hpc, hq⟩ := run_specC hp' (enter_good h k hp)
  exact ⟨m, g', c', hm, hr, hpc, hq,
    (follows (I := fun s => InvC s) closedC exit_stopsC (fun s j v hs => inv_stepC s j v hs)
      (fun s j hs hS hjk => inv_outC hs hS hjk) (reach_invC h) (Or.inl (by rw [hp']; exact ent_in)) hr hpc
      ht).2⟩

/-- info: 'Devices.Tty.Real.mutex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mutex

/-- info: 'Devices.Tty.Real.section_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms section_spec

end Devices.Tty.Real
