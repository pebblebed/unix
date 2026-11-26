-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import concurrency.adaptive_call
import devices.tty.ldisc_lock

/-!
# devices/tty/ldisc_real.lean

The line discipline under the terminal's lock with the lock's real
bodies: ldisc_lock.lean's theorems, of the program the C is. Proof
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

/-- The program the C is: the lock's real bodies inlined. -/
def progC : List Instr := compile (Lock.client acquire release) 0

/-- The map: everything kept but the lock's own, and the pc map
constructed from the client's statement (model/Call.lean,
`Contract.phiT`): the client's instructions go to themselves, moved
by the bodies' sizes, the bodies by their maps. Concrete 29 to 66 is
`acquire`, 67 the label, 68 to 412 the section, 413 to 444 `release`. -/
def rmap : RMap :=
  { keepW := fun w => !Spec.privateWords.contains w
    keepL := fun x => !Spec.privateLocals.contains x
    φ := Spec.lockContract.phiT (Lock.client Spec.absAcquire Spec.absRelease) }

theorem progC_len : progC.length = 446 := by decide +kernel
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
/-- The section: from the label to the release (413), its exit. -/
def inSC (p : Nat) : Bool := 67 ≤ p && p < 413

theorem closedC : closed progC DWC KL inSC 413 = true := by decide +kernel
theorem sect_embC : Emb progC 68 (compileAt sect 68 0) := emb_of_eq (by decide +kernel)
theorem sect_lenC : (compileAt sect 68 0).length = 345 := by decide +kernel
theorem at_67 : progC[67]? = some (.label "crit") := by decide +kernel
theorem at_413 : progC[413]? =
    some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by decide +kernel

/-- Every instruction outside the section writes only the lock's
words. -/
theorem outside_writesC :
    (List.range 446).all (fun p => inSC p || writesD DWC progC[p]?) = true := by decide +kernel

/-- Where an instruction outside the section may go: not into the
section but at its first instruction. -/
def okTo (q : Nat) : Bool := (!inSC q && q != 413) || q == 67
def nextOK (p : Nat) : Option Instr → Bool
  | some (.br _ t) => okTo (p + 1) && okTo t
  | some (.jmp t) => okTo t
  | some (.switch _ _) | some (.ctxinit _ _) => false
  | some _ => okTo (p + 1)
  | none => true

theorem outside_next :
    (List.range 446).all (fun p => inSC p || p == 413 || nextOK p progC[p]?) = true := by
  decide +kernel

theorem exit_stopsC (g : Store) (c : Cpu) (hp : c.pc = 413) :
    fstep bounds progC g c = none := by
  simp [fstep, hp, at_413, okInstr]

theorem phi_sect_all :
    (List.range 347).all (fun i => rmap.φ (67 + i) == 37 + i) = true := by decide +kernel

/-- The section's pcs map to the abstract section's, in step. -/
theorem phi_sect {p : Nat} (h1 : 67 ≤ p) (h2 : p ≤ 413) : rmap.φ p = p - 30 := by
  have h := (List.all_eq_true.1 phi_sect_all) (p - 67) (List.mem_range.2 (by omega))
  have e : 67 + (p - 67) = p := by omega
  rw [e] at h
  have := beq_iff_eq.1 h
  omega

/-- The terminal's words, which `Good` reads. -/
def tw : List String := ["ifl", "lfl", "cc", "in", "head", "len", "edit", "ll", "lh", "nl"]

theorem good_words {g g2 : Store} (e : ∀ x, x ∈ tw → g2 x = g x) (hg : Good g) : Good g2 := by
  have ht : absTio g2 = absTio g := by
    simp [absTio, e "ifl" (by decide), e "lfl" (by decide), e "cc" (by decide)]
  have hs : absSt g2 = absSt g := by
    simp [absSt, e "in" (by decide), e "head" (by decide), e "len" (by decide),
      e "edit" (by decide), e "ll" (by decide), e "lh" (by decide), e "nl" (by decide)]
  exact ⟨by rw [e "head" (by decide)]; exact hg.head, by rw [e "lh" (by decide)]; exact hg.lh,
    by rw [ht, hs]; exact hg.wf⟩

theorem tw_kept : ∀ x, x ∈ tw → rmap.keepW x = true := by decide
theorem tw_apart : ∀ x, x ∈ tw → DWC x = false := by decide

theorem good_agree {g g2 : Store} (ha : AgreeOff DWC g g2) (hg : Good g) : Good g2 :=
  good_words (fun x hx => funext fun i => ha x i (tw_apart x hx)) hg

/-! ## The invariant -/

/-- From here this CPU, alone, reaches the release within the
section's bound, no index out of its array, the terminal well formed
there. -/
def RunCC (g : Store) (c : Cpu) : Prop :=
  ∃ m g' c', m ≤ SECT + 2 ∧ frun bounds progC m g c = some (g', c') ∧ c'.pc = 413 ∧ Good g'

theorem RunCC.congr {g g2 : Store} {c : Cpu} (hp : inSC c.pc = true ∨ c.pc = 413)
    (ha : AgreeOff DWC g g2) (h : RunCC g c) : RunCC g2 c := by
  obtain ⟨m, g', c', hm, hr, hpc, hg⟩ := h
  obtain ⟨g2', hr2, ha'⟩ := frun_congr closedC exit_stopsC hp ha hr
  exact ⟨m, g2', c', hm, hr2, hpc, good_agree ha' hg⟩

/-- The section entered, with what the run leaves: the chosen
function's specification of the memory and the locals at the label. -/
theorem run_specC {g : Store} {c : Cpu} (hp : c.pc = 67) (hg : Good g) :
    ∃ m g' c', m ≤ SECT + 2 ∧ frun bounds progC m g c = some (g', c') ∧ c'.pc = 413 ∧
      SectPost g c.l g' c'.l := by
  obtain ⟨pc, idn, l⟩ := c
  simp only at hp
  subst hp
  obtain ⟨g', l', m, hm, hr, hq⟩ :=
    (Lock.sect_spec (id := idn) g l).flat 68 0 sect_embC g l ⟨hg, rfl, rfl⟩
  rw [sect_lenC] at hr
  have h1 : frun bounds progC 1 g ⟨67, idn, l⟩ = some (g, ⟨68, idn, l⟩) := by
    rw [frun_one (c := ⟨67, idn, l⟩) at_67 rfl]; rfl
  exact ⟨1 + m, g', ⟨413, idn, l'⟩, by omega, frun_add h1 hr, rfl, hq⟩

theorem run_enterC {g : Store} {c : Cpu} (hp : c.pc = 67) (hg : Good g) : RunCC g c := by
  obtain ⟨m, g', c', hm, hr, hpc, hq⟩ := run_specC hp hg
  exact ⟨m, g', c', hm, hr, hpc, hq.1⟩

/-- A state of `progC`: it projects to a state `progA` reaches, and a
CPU in the section has its run to the release. -/
structure InvC {n : Nat} (s : Sys n) : Prop where
  abs : ∃ s', Reach progA (init n) s' ∧ rmap.absS s = rmap.projS s'
  run : ∀ k : Fin n, (inSC (s.cpu k).pc = true ∨ (s.cpu k).pc = 413) → RunCC s.g (s.cpu k)

variable {n : Nat}

theorem owns_proj (c : Cpu) : Lock.owns (rmap.proj c) ↔ Lock.owns c := by
  simp [Lock.owns, RMap.proj, RMap.locals, rmap, Spec.privateLocals]

/-- A CPU in the concrete section is in the abstract one. -/
theorem in_owns {s s' : Sys n} (he : rmap.absS s = rmap.projS s') {k : Fin n}
    (hk : inSC (s.cpu k).pc = true ∨ (s.cpu k).pc = 413) : Lock.owns (s'.cpu k) := by
  have hpc := refines_pc rmap he k
  have hr : 67 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 413 := by
    rcases hk with hk | hk
    · simp [inSC] at hk; omega
    · omega
  rw [phi_sect hr.1 hr.2] at hpc
  by_cases hx : (s.cpu k).pc = 413
  · exact Or.inr (Or.inr (by omega))
  · exact Or.inr (Or.inl ((Lock.inS_true _).2 (Or.inr (by omega))))

theorem exclC {s : Sys n} (h : InvC s) {j k : Fin n}
    (hj : inSC (s.cpu j).pc = true ∨ (s.cpu j).pc = 413)
    (hk : inSC (s.cpu k).pc = true ∨ (s.cpu k).pc = 413) : j = k := by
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
    fun k h => by simp [init, inSC] at h⟩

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
      rw [hpc] at hS; simp [inSC] at hS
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
  · by_cases hX : (s.cpu k).pc = 413
    · -- the release's exchange
      intro j hj
      by_cases hjk : j = k
      · subst hjk
        have e : ((step progC s j v).cpu j).pc = 414 := by
          simp [step, hX, at_413, execInstr, upd_apply]
        rw [e] at hj; simp [inSC] at hj
      · rw [step_other s v (fun e => hjk e.symm)] at hj
        exact absurd (exclC h hj (Or.inr hX)) hjk
    · -- a step outside the section
      have hSf : inSC (s.cpu k).pc = false := by simpa using hS
      have hw : writesD DWC progC[(s.cpu k).pc]? = true := by
        by_cases hlt : (s.cpu k).pc < 446
        · have := (List.all_eq_true.1 outside_writesC) _ (List.mem_range.2 hlt)
          simpa [hSf] using this
        · rw [List.getElem?_eq_none (by rw [progC_len]; omega)]; rfl
      have hn : nextOK (s.cpu k).pc progC[(s.cpu k).pc]? = true := by
        by_cases hlt : (s.cpu k).pc < 446
        · have := (List.all_eq_true.1 outside_next) _ (List.mem_range.2 hlt)
          simpa [hSf, hX] using this
        · rw [List.getElem?_eq_none (by rw [progC_len]; omega)]; rfl
      have hag : AgreeOff DWC s.g (step progC s k v).g := step_writesD v hw
      intro j hj
      by_cases hjk : j = k
      · subst hjk
        have hok := step_next v hn (by simp [okTo, hSf, hX])
        have h67 : ((step progC s j v).cpu j).pc = 67 := by
          rcases hj with hj | hj
          · simpa [okTo, hj] using hok
          · simp [okTo, hj] at hok
        obtain ⟨s'', hr'', he''⟩ := habs
        have hpc'' : (s''.cpu j).pc = 37 := by
          rw [← refines_pc rmap he'' j, h67]; decide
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
    ∃ m g' c', m ≤ SECT + 2 ∧ frun bounds progC m s.g (s.cpu k) = some (g', c') ∧ c'.pc = 413 ∧
      Good g' :=
  (reach_invC h).run k (Or.inl hS)

/-- The terminal is well formed when a CPU has just taken the lock. -/
theorem enter_good {s : Sys n} (h : Reach progC (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 67) : Good s.g := by
  obtain ⟨s', hr', he⟩ := (reach_invC h).abs
  have hpc : (s'.cpu k).pc = 37 := by rw [← refines_pc rmap he k, hp]; decide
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
  by_cases hlt : (s.cpu j).pc < 446
  · have := (List.all_eq_true.1 outside_writesC) _ (List.mem_range.2 hlt)
    simpa [hnot] using this
  · rw [List.getElem?_eq_none (by rw [progC_len]; omega)]; rfl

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
    (hp : (s.cpu k).pc = 67) (ht : Reach progC s t) :
    ∃ m g' c', m ≤ SECT + 2 ∧ frun bounds progC m s.g (s.cpu k) = some (g', c') ∧ c'.pc = 413 ∧
      SectPost s.g (s.cpu k).l g' c'.l ∧
      ((∃ i gi, i ≤ m ∧ frun bounds progC i s.g (s.cpu k) = some (gi, t.cpu k) ∧
          AgreeOff DWC gi t.g) ∨
       (∃ u, Reach progC s u ∧ Reach progC u t ∧ u.cpu k = c' ∧ AgreeOff DWC g' u.g)) := by
  obtain ⟨m, g', c', hm, hr, hpc, hq⟩ := run_specC hp (enter_good h k hp)
  exact ⟨m, g', c', hm, hr, hpc, hq,
    (follows (I := fun s => InvC s) closedC exit_stopsC (fun s j v hs => inv_stepC s j v hs)
      (fun s j hs hS hjk => inv_outC hs hS hjk) (reach_invC h) (Or.inl (by rw [hp]; decide)) hr hpc
      ht).2⟩

/-- info: 'Devices.Tty.Real.mutex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mutex

/-- info: 'Devices.Tty.Real.section_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms section_spec

end Devices.Tty.Real
