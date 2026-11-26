-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import devices.tty.ldisc_lock
import devices.tty.tty_lockA

/-!
# devices/tty/tty_io.lean

The terminal's entries, emitted: what was tty.c's text around the line
discipline, function by function (PLAN.md, the proof backlog, "The
terminal's line discipline"). So far `tty_input`, a byte from a
device's interrupt thread; tty_io_gen.lean prints it as tty_io.c.

`ttyInput` is the function: the terminal's lock taken, the
discipline's call (`tty_ldisc_input`'s own body, ldisc.lean's, and
its result word, the caller's `sg`), the foreground group's word read
as one word, the lock released, and then, holding nothing,
`tty_wake_readers` if the call reported a wake and `proc_send_pgrp`
if it reported a signal and the group was not 0. The test: every CPU,
forever, is handed a byte and calls it. The lock is the adaptive
lock's specification, as in ldisc_lock.lean.

What is proved, of every state reached from zeroed memory
(`reach_invT`), for any number of CPUs:

* `mutex`: at most one CPU is in the call, at the group's word or at
  the release; `free_good`: with none there the terminal is well
  formed.
* `section_run`: a CPU in the call, alone, reaches its end within
  SECT = INPUT_MAX + 3 instructions, every index in its array, with
  the terminal well formed and its own `sg` and `wake` the
  specification's signal and wake for the byte it was handed, of a
  well-formed terminal (`Res`). No other CPU's step moves a word the
  call reads (`closedP`, `quiet_writes`), so that run is what happens.
* `wake_called`, `sig_sent`: a CPU is at the call of
  `tty_wake_readers` only with a wake so reported, and at
  `proc_send_pgrp(pg, sg)` only with a signal so reported and a group
  that was not 0 when read under the lock. With ldisc_sig.lean: only
  for the interrupt, quit or suspend character under ISIG.

How. Mutual exclusion comes by refinement onto the lock alone
(tty_lockA.lean; `sim_ok`): to the lock everything between its calls
is a stutter. The call is a closed region of the program cut at its
end (model/SeqRegion.lean, `fstep_cut`), entered with the terminal
well formed because nobody else has it in hand, and its run at the
entry is ldisc_input.lean's triple; the eight instructions after it
are argued one by one.

What it does not say. That the wake reaches a reader: that is
ldisc_wait.lean's theorem, of a program whose byte's path is this
function's instructions in this order, but which is not yet this
program (it is when tty_read is emitted beside it). `Res` names a
well-formed terminal and not the one the call found: the exact state
is ldisc_real.lean's `section_spec`, of the same body. `proc_send_pgrp`
and `tty_wake_readers` are primitives (tty_io_prims.h;
arch/x86_64/INVARIANTS.md). The lock's real bodies and x86-TSO are
ldisc_real.lean's and ldisc_tso.lean's arguments, not repeated for
this program yet. The interrupt thread that calls this can be woken
by its stub while asleep on the lock (PLAN.md, "FOUND"). Sequentially
consistent; one thread per CPU.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Devices.Tty.Io
open Model Model.Seq Devices.Tty Concurrency.Adaptive

/-- The foreground process group: proc's word, read here as one word. -/
def pgrpR : Ref := Ref.scalar "pgrp"

/-- `tty_wake_readers(t)` to a caller: the sequence word counted up,
one step with the wake (devices/tty/ldisc_wait.lean, `wakeS`). -/
def wakeS : Stmt := .fetchAdd "_" (Ref.at "seq" (.lit 0)) (.lit 1)

/-- The call of the discipline: `tty_ldisc_input`'s body, and its
result word, which is the caller's `sg`. `c0` is the byte passed, kept
for the proofs (the callee's `c` is its own). -/
def inputCall : Stmt :=
  .seq (.assign "c0" (v "c")) (.seq input (.load "sg" sigR))

/-- `tty_input(t, c)`: a byte from a device's interrupt thread. -/
def ttyInput (acq rel : Stmt) : Stmt := seqs
  [ .ghost (.assign "l" (.lit 1)),
    .call "adaptive_acquire(&t->lock)" acq,
    .call "wake = tty_ldisc_input(t, c, &sg)" inputCall,
    .load "pg" pgrpR,
    .call "adaptive_release(&t->lock)" rel,
    .ite (nz "wake") (.call "tty_wake_readers(t)" wakeS) .skip,
    .ite (.and (nz "sg") (nz "pg")) (.prim "proc_send_pgrp") .skip ]

/-- Every CPU, forever: a byte arrives. -/
def clientT (acq rel : Stmt) : Stmt :=
  .seq initCpu (.«while» .tt (.seq (.choose "c" (.lit 256)) (ttyInput acq rel)))

def progT : List Instr := compile (clientT Spec.absAcquire Spec.absRelease) 0
/-- The program up to the call's end: where the section runs. -/
def progP : List Instr := progT.take 236

/-- The pc map onto the lock alone: the call and the group's word are
the lock held; the wake and the signal are after it. -/
def phi (p : Nat) : Nat :=
  if p ≤ 3 then p else if p ≤ 12 then p - 1 else if p ≤ 237 then 12 else if p ≤ 244 then 13
  else 14

def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "state" || w == "owner"
    keepL := fun x => x == "l" || x == "me" || x == "self" || x == "old"
    φ := phi }

theorem progT_len : progT.length = 245 := by decide +kernel
theorem respects_ok : respects rmap LockA.progL = true := by decide +kernel
theorem sim_ok : simOK rmap progT LockA.progL = true := by decide +kernel

/-- The words CPUs outside the section write. -/
def DWT (x : String) : Bool := x == "current" || x == "state" || x == "owner" || x == "seq"
def KT (x : String) : Bool := x == "l" || x == "self"
def KT2 (x : String) : Bool := x == "l" || x == "self" || x == "c0"
/-- The section: the acquire's return and the call. -/
def inR (p : Nat) : Bool := p == 10 || (13 ≤ p && p < 236)
def inR2 (p : Nat) : Bool := 14 ≤ p && p < 236

theorem closedP : closed progP DWT KT inR 236 = true := by decide +kernel
theorem closedP2 : closed progP DWT KT2 inR2 236 = true := by decide +kernel
theorem call_emb : Emb progP 14 (compileAt (.seq input (.load "sg" sigR)) 14 0) :=
  emb_of_eq (by decide +kernel)
theorem call_len : (compileAt (.seq input (.load "sg" sigR)) 14 0).length = 222 := by
  decide +kernel
theorem at_10 : progP[10]? = some (.jmp 13) := by decide +kernel
theorem at_13 : progP[13]? = some (.assign "c0" (.var "c")) := by decide +kernel

theorem at_236 : progT[236]? = some (.load "pg" (Ref.scalar "pgrp")) := by decide +kernel
theorem at_237 : progT[237]? =
    some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by decide +kernel
theorem at_238 : progT[238]? = some (.br (.ne (.var "wake") (.lit 0)) 241) := by decide +kernel
theorem at_239 : progT[239]? = some (.fetchAdd "_" (Ref.at "seq" (.lit 0)) (.lit 1)) := by
  decide +kernel
theorem at_240 : progT[240]? = some (.jmp 241) := by decide +kernel
theorem at_241 : progT[241]? =
    some (.br (.and (.ne (.var "sg") (.lit 0)) (.ne (.var "pg") (.lit 0))) 244) := by
  decide +kernel
theorem at_242 : progT[242]? = some (.prim "proc_send_pgrp") := by decide +kernel
theorem at_243 : progT[243]? = some (.jmp 244) := by decide +kernel

/-- The pcs with nothing of the terminal's in hand. -/
def quietP (p : Nat) : Bool := p ≤ 9 || p == 11 || p == 12 || 244 ≤ p
def DQ (x : String) : Bool := x == "current" || x == "state" || x == "owner"

theorem quiet_writes :
    (List.range 245).all (fun p => !quietP p || writesD DQ progT[p]?) = true := by decide +kernel

def okTo (q : Nat) : Bool := quietP q || q == 10
def nextOK (p : Nat) : Option Instr → Bool
  | some (.br .tt _) => okTo (p + 1)
  | some (.br _ t) => okTo (p + 1) && okTo t
  | some (.jmp t) => okTo t
  | some (.switch _ _) | some (.ctxinit _ _) => false
  | some _ => okTo (p + 1)
  | none => true

theorem quiet_next :
    (List.range 245).all (fun p => !quietP p || nextOK p progT[p]?) = true := by decide +kernel

/-! ## The section's run -/

variable {N : Nat}

theorem tw_apart : ∀ x, x ∈ Real.tw → DWT x = false := by decide

theorem good_agree {g g2 : Store} (ha : AgreeOff DWT g g2) (hg : Good g) : Good g2 :=
  Real.good_words (fun x hx => funext fun i => ha x i (tw_apart x hx)) hg

/-- A bound on the section's instructions. -/
def SECT : Nat := INPUT_MAX + 3

theorem exit_stops (g : Store) (c : Cpu) (hp : c.pc = 236) : fstep bounds progP g c = none :=
  fstep_cut g c hp

/-- The call, as a triple: `Spec.input`, and the result word in `sg`. -/
theorem call_tr {id : Nat} {t : Tio} {s : St} {log : List Nat} {c0 : Nat} :
    Tr bounds id (INPUT_MAX + 1) (InPre t s log c0) (.seq input (.load "sg" sigR))
      (fun g l => InPost t s log c0 g l ∧ l "sg" = g "sigout" 0) := by
  refine Tr.seq input_tr ?_
  intro g l h
  refine ⟨g, upd l "sg" (g "sigout" 0), 1, ?_, Nat.le_refl _, ?_, by simp [upd_apply]⟩
  · exact Exec.load (by simp [sigR, Ref.scalar, inB, bounds])
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨h1, h2, h3, h4, by simpa [upd_apply] using h5, h6⟩

/-- What the caller holds after the call: the specification's signal
and wake for the byte it passed, of some well-formed terminal. -/
def Res (l : Loc) : Prop :=
  ∃ (t : Tio) (s : St), WF t s ∧ l "sg" = (Spec.input t s (l "c0")).2.sig ∧
    (l "wake" != 0) = (Spec.input t s (l "c0")).2.wake

theorem Res.congr {l l' : Loc} (h : Res l) (h1 : l' "sg" = l "sg") (h2 : l' "c0" = l "c0")
    (h3 : l' "wake" = l "wake") : Res l' := by
  obtain ⟨t, s, hw, e1, e2⟩ := h
  exact ⟨t, s, hw, by rw [h1, h2]; exact e1, by rw [h3, h2]; exact e2⟩

/-- The section entered: the run to its end, and what it leaves, of
the memory and the byte at the entry. -/
theorem run_spec {g : Store} {c : Cpu} (hp : c.pc = 10) (hg : Good g) :
    ∃ m g' c', m ≤ SECT ∧ frun bounds progP m g c = some (g', c') ∧ c'.pc = 236 ∧
      InPost (absTio g) (absSt g) (logOf g) (c.l "c") g' c'.l ∧ c'.l "sg" = g' "sigout" 0 ∧
      c'.l "c0" = c.l "c" := by
  obtain ⟨pc, idn, l⟩ := c
  simp only at hp
  subst hp
  have h1 : frun bounds progP 1 g ⟨10, idn, l⟩ = some (g, ⟨13, idn, l⟩) := by
    rw [frun_one (c := ⟨10, idn, l⟩) at_10 rfl]; rfl
  have h2 : frun bounds progP 1 g ⟨13, idn, l⟩ = some (g, ⟨14, idn, upd l "c0" (l "c")⟩) := by
    rw [frun_one (c := ⟨13, idn, l⟩) at_13 rfl]; rfl
  obtain ⟨g', l', m, hm, hr, hq, hsg⟩ :=
    (call_tr (id := idn) (t := absTio g) (s := absSt g) (log := logOf g) (c0 := l "c")).flat
      14 0 call_emb g (upd l "c0" (l "c")) ⟨hg, rfl, rfl, rfl, by simp [upd_apply]⟩
  rw [call_len] at hr
  have hk := frun_keep closedP2 exit_stops (Or.inl (show inR2 14 = true by decide)) hr
  refine ⟨1 + 1 + m, g', ⟨236, idn, l'⟩, by unfold SECT; omega, frun_add (frun_add h1 h2) hr, rfl,
    hq, hsg, ?_⟩
  have := hk "c0" (by decide)
  simpa [upd_apply] using this

/-- From here this CPU, alone, reaches the call's end within the
bound, the terminal well formed there and its results the
specification's. -/
def RunT (g : Store) (c : Cpu) : Prop :=
  ∃ m g' c', m ≤ SECT ∧ frun bounds progP m g c = some (g', c') ∧ c'.pc = 236 ∧ Good g' ∧
    Res c'.l

theorem RunT.congr {g g2 : Store} {c : Cpu} (hp : inR c.pc = true ∨ c.pc = 236)
    (ha : AgreeOff DWT g g2) (h : RunT g c) : RunT g2 c := by
  obtain ⟨m, g', c', hm, hr, hpc, hg, hres⟩ := h
  obtain ⟨g2', hr2, ha'⟩ := frun_congr closedP exit_stops hp ha hr
  exact ⟨m, g2', c', hm, hr2, hpc, good_agree ha' hg, hres⟩

theorem run_enter {g : Store} {c : Cpu} (hp : c.pc = 10) (hg : Good g) : RunT g c := by
  obtain ⟨m, g', c', hm, hr, hpc, hq, hsg, hc0⟩ := run_spec hp hg
  obtain ⟨hgd, _, _, _, hwk, hsig⟩ := hq
  exact ⟨m, g', c', hm, hr, hpc, hgd, absTio g, absSt g, hg.wf,
    by rw [hsg, hsig, hc0], by rw [hwk, hc0]⟩

/-! ## The invariant -/

/-- The pcs at which the terminal is this CPU's: the section, the
group's word and the release. -/
def heldT (p : Nat) : Bool := inR p || p == 236 || p == 237

structure InvT (s : Sys N) : Prop where
  abs : ∃ s', Reach LockA.progL (init N) s' ∧ rmap.absS s = rmap.projS s'
  good : (∀ k : Fin N, heldT (s.cpu k).pc = false) → Good s.g
  run : ∀ k : Fin N, inR (s.cpu k).pc = true → RunT s.g (s.cpu k)
  tail : ∀ k : Fin N, ((s.cpu k).pc = 236 ∨ (s.cpu k).pc = 237) → Good s.g ∧ Res (s.cpu k).l
  res : ∀ k : Fin N, 238 ≤ (s.cpu k).pc → (s.cpu k).pc ≤ 243 → Res (s.cpu k).l
  br1 : ∀ k : Fin N, (s.cpu k).pc = 239 → (s.cpu k).l "wake" ≠ 0
  br2 : ∀ k : Fin N, (s.cpu k).pc = 242 → (s.cpu k).l "sg" ≠ 0 ∧ (s.cpu k).l "pg" ≠ 0

theorem phi_held {p : Nat} (h : heldT p = true) : phi p = 9 ∨ phi p = 12 := by
  simp only [heldT, inR, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold phi
  by_cases h10 : p = 10
  · subst h10; left; decide
  · right
    simp [show ¬ p ≤ 3 by omega, show ¬ p ≤ 12 by omega, show p ≤ 237 by omega]

/-- A CPU with the terminal in hand has the lock. -/
theorem excl {s : Sys N} (ha : ∃ s', Reach LockA.progL (init N) s' ∧ rmap.absS s = rmap.projS s')
    {j k : Fin N} (hj : heldT (s.cpu j).pc = true) (hk : heldT (s.cpu k).pc = true) : j = k := by
  obtain ⟨s', hr', he⟩ := ha
  have own : ∀ c : Fin N, heldT (s.cpu c).pc = true → LockA.owns (s'.cpu c) := by
    intro c hc
    have hpc : phi (s.cpu c).pc = (s'.cpu c).pc := refines_pc rmap he c
    rcases phi_held hc with h | h
    · exact Or.inr (Or.inl (by rw [← hpc]; exact h))
    · exact Or.inr (Or.inr (by rw [← hpc]; exact h))
  exact LockA.owns_unique (LockA.reach_inv hr') (own j hj) (own k hk)

theorem not_held {s : Sys N} (h : InvT s) {j : Fin N} (hj : heldT (s.cpu j).pc = true)
    (k : Fin N) (hkj : k ≠ j) : heldT (s.cpu k).pc = false := by
  cases hc : heldT (s.cpu k).pc with
  | false => rfl
  | true => exact absurd (excl h.abs hc hj) hkj

/-- A step by a CPU that is not in the section, before or after. -/
theorem InvT.move {s : Sys N} (h : InvT s) (j : Fin N) (g' : Store) (c' : Cpu)
    (habs : ∃ s'', Reach LockA.progL (init N) s'' ∧
      rmap.absS { s with g := g', cpu := upd s.cpu j c' } = rmap.projS s'')
    (hj' : inR c'.pc = false) (hag : AgreeOff DWT s.g g')
    (hG : heldT c'.pc = false → (∀ k : Fin N, k ≠ j → heldT (s.cpu k).pc = false) → Good s.g)
    (htail : (c'.pc = 236 ∨ c'.pc = 237) → Good s.g ∧ Res c'.l)
    (hres : 238 ≤ c'.pc → c'.pc ≤ 243 → Res c'.l)
    (hb1 : c'.pc = 239 → c'.l "wake" ≠ 0)
    (hb2 : c'.pc = 242 → c'.l "sg" ≠ 0 ∧ c'.l "pg" ≠ 0) :
    InvT { s with g := g', cpu := upd s.cpu j c' } := by
  refine ⟨habs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hq
    have hjq : heldT c'.pc = false := by have := hq j; simpa [upd_apply] using this
    refine good_agree hag (hG hjq (fun k hkj => ?_))
    have := hq k; simpa [upd_apply, hkj] using this
  · intro k (hk : inR (upd s.cpu j c' k).pc = true)
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at hk; rw [hj'] at hk; cases hk
    · simp only [upd_apply, hkj, ite_false] at hk
      have := (h.run k hk).congr (Or.inl hk) hag
      show RunT g' (upd s.cpu j c' k)
      simpa [upd_apply, hkj] using this
  · intro k (hk : (upd s.cpu j c' k).pc = 236 ∨ (upd s.cpu j c' k).pc = 237)
    show Good g' ∧ Res (upd s.cpu j c' k).l
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at hk ⊢
      exact ⟨good_agree hag (htail hk).1, (htail hk).2⟩
    · simp only [upd_apply, hkj, ite_false] at hk ⊢
      exact ⟨good_agree hag (h.tail k hk).1, (h.tail k hk).2⟩
  · intro k (h1 : 238 ≤ (upd s.cpu j c' k).pc) (h2 : (upd s.cpu j c' k).pc ≤ 243)
    show Res (upd s.cpu j c' k).l
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at h1 h2 ⊢; exact hres h1 h2
    · simp only [upd_apply, hkj, ite_false] at h1 h2 ⊢; exact h.res k h1 h2
  · intro k (h1 : (upd s.cpu j c' k).pc = 239)
    show (upd s.cpu j c' k).l "wake" ≠ 0
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at h1 ⊢; exact hb1 h1
    · simp only [upd_apply, hkj, ite_false] at h1 ⊢; exact h.br1 k h1
  · intro k (h1 : (upd s.cpu j c' k).pc = 242)
    show (upd s.cpu j c' k).l "sg" ≠ 0 ∧ (upd s.cpu j c' k).l "pg" ≠ 0
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at h1 ⊢; exact hb2 h1
    · simp only [upd_apply, hkj, ite_false] at h1 ⊢; exact h.br2 k h1

/-! ## Every step keeps it -/

theorem inR_range {p : Nat} (h : inR p = true) : p = 10 ∨ (13 ≤ p ∧ p < 236) := by
  simpa [inR] using h

/-- The holder's step: its run's first. -/
theorem step_region {s : Sys N} (h : InvT s) (j : Fin N) (v : Nat)
    (habs : ∃ s'', Reach LockA.progL (init N) s'' ∧
      rmap.absS (step progT s j v) = rmap.projS s'')
    (hS : inR (s.cpu j).pc = true) : InvT (step progT s j v) := by
  obtain ⟨m, g1, c1, hm, hr, hpc, hg, hres⟩ := h.run j hS
  have hS' := inR_range hS
  have hheld : heldT (s.cpu j).pc = true := by simp [heldT, hS]
  cases m with
  | zero =>
    simp only [frun, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨_, rfl⟩ := hr
    omega
  | succ m =>
    obtain ⟨r1, hs1, hr1⟩ := frun_succ hr
    obtain ⟨hpc1, _, _, _⟩ := fstep_reg closedP hS hs1
    rw [fstep_step (fstep_take hs1) v] at habs ⊢
    have hpc1' : r1.2.pc = 10 ∨ (13 ≤ r1.2.pc ∧ r1.2.pc ≤ 236) := by
      rcases hpc1 with h1 | h1
      · have := inR_range h1; omega
      · omega
    have hoth := not_held h hheld
    have hothpc : ∀ k : Fin N, k ≠ j → ¬ (13 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 237) := by
      intro k hkj hk
      have := hoth k hkj
      simp [heldT, inR] at this
      omega
    refine ⟨habs, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hq
      have := hq j
      simp only [upd_apply, ite_true, heldT, inR, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
        Bool.and_eq_false_iff, decide_eq_false_iff_not] at this
      omega
    · intro k (hk : inR (upd s.cpu j r1.2 k).pc = true)
      show RunT r1.1 (upd s.cpu j r1.2 k)
      by_cases hkj : k = j
      · subst hkj
        simp only [upd_apply, ite_true]
        exact ⟨m, g1, c1, by omega, hr1, hpc, hg, hres⟩
      · simp only [upd_apply, hkj, ite_false] at hk
        have := hoth k hkj
        simp [heldT, hk] at this
    · intro k (hk : (upd s.cpu j r1.2 k).pc = 236 ∨ (upd s.cpu j r1.2 k).pc = 237)
      show Good r1.1 ∧ Res (upd s.cpu j r1.2 k).l
      by_cases hkj : k = j
      · subst hkj
        simp only [upd_apply, ite_true] at hk ⊢
        have hx : r1.2.pc = 236 := by omega
        have e := frun_exit exit_stops hx hr1
        simp only [Prod.mk.injEq] at e
        rw [← e.1, ← e.2]; exact ⟨hg, hres⟩
      · simp only [upd_apply, hkj, ite_false] at hk
        exact absurd ⟨by omega, by omega⟩ (hothpc k hkj)
    · intro k (h1 : 238 ≤ (upd s.cpu j r1.2 k).pc) (h2 : (upd s.cpu j r1.2 k).pc ≤ 243)
      show Res (upd s.cpu j r1.2 k).l
      by_cases hkj : k = j
      · subst hkj; simp only [upd_apply, ite_true] at h1; omega
      · simp only [upd_apply, hkj, ite_false] at h1 h2 ⊢; exact h.res k h1 h2
    · intro k (h1 : (upd s.cpu j r1.2 k).pc = 239)
      show (upd s.cpu j r1.2 k).l "wake" ≠ 0
      by_cases hkj : k = j
      · subst hkj; simp only [upd_apply, ite_true] at h1; omega
      · simp only [upd_apply, hkj, ite_false] at h1 ⊢; exact h.br1 k h1
    · intro k (h1 : (upd s.cpu j r1.2 k).pc = 242)
      show (upd s.cpu j r1.2 k).l "sg" ≠ 0 ∧ (upd s.cpu j r1.2 k).l "pg" ≠ 0
      by_cases hkj : k = j
      · subst hkj; simp only [upd_apply, ite_true] at h1; omega
      · simp only [upd_apply, hkj, ite_false] at h1 ⊢; exact h.br2 k h1

/-- Where a step at a quiet pc goes, and that it switches no context. -/
theorem step_next {s : Sys N} {k : Fin N} (v : Nat)
    (h : nextOK (s.cpu k).pc progT[(s.cpu k).pc]? = true) (h0 : okTo (s.cpu k).pc = true) :
    okTo ((step progT s k v).cpu k).pc = true ∧ (step progT s k v).ctx = s.ctx := by
  unfold step
  cases hi : progT[(s.cpu k).pc]? with
  | none => exact ⟨by simpa using h0, rfl⟩
  | some ins =>
    rw [hi] at h
    cases ins <;> try (simp only [nextOK] at h <;> simp [execInstr, upd_apply] <;>
      first | exact h | cases h | skip)
    case br c t =>
      cases c <;> simp only [nextOK] at h <;> simp [execInstr, upd_apply, Cond.eval]
      · exact h
      all_goals
        simp only [Bool.and_eq_true] at h
        split
        · first | exact h.1 | exact h.2
        · first | exact h.1 | exact h.2

theorem quiet_out {p : Nat} (h : quietP p = true) : heldT p = false ∧ ¬ (236 ≤ p ∧ p ≤ 243) := by
  simp only [quietP, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨?_, by omega⟩
  simp only [heldT, inR, Bool.or_eq_false_iff, beq_eq_false_iff_ne, Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  omega

/-- A step before the lock is taken, or after the wake and the signal. -/
theorem step_quiet {s : Sys N} (h : InvT s) (j : Fin N) (v : Nat)
    (habs : ∃ s'', Reach LockA.progL (init N) s'' ∧
      rmap.absS (step progT s j v) = rmap.projS s'')
    (hQ : quietP (s.cpu j).pc = true) : InvT (step progT s j v) := by
  obtain ⟨hnh, hnt⟩ := quiet_out hQ
  have hw : writesD DQ progT[(s.cpu j).pc]? = true := by
    by_cases hlt : (s.cpu j).pc < 245
    · have := (List.all_eq_true.1 quiet_writes) _ (List.mem_range.2 hlt)
      simpa [hQ] using this
    · rw [List.getElem?_eq_none (by rw [progT_len]; omega)]; rfl
  have hn : nextOK (s.cpu j).pc progT[(s.cpu j).pc]? = true := by
    by_cases hlt : (s.cpu j).pc < 245
    · have := (List.all_eq_true.1 quiet_next) _ (List.mem_range.2 hlt)
      simpa [hQ] using this
    · rw [List.getElem?_eq_none (by rw [progT_len]; omega)]; rfl
  have hag0 : AgreeOff DQ s.g (step progT s j v).g := step_writesD v hw
  obtain ⟨hok, hctx⟩ := step_next v hn (by simp [okTo, hQ])
  obtain ⟨g', c', hg', hc', hsys⟩ : ∃ g' c', g' = (step progT s j v).g ∧
      c' = (step progT s j v).cpu j ∧
      step progT s j v = { s with g := g', cpu := upd s.cpu j c' } := by
    refine ⟨_, _, rfl, rfl, Sys.ext' rfl ?_ hctx⟩
    funext k
    by_cases hkj : k = j
    · subst hkj; simp [upd_apply]
    · simp only [upd_apply, hkj, ite_false]
      exact step_other s v (fun e => hkj e.symm)
  rw [← hg'] at hag0
  rw [← hc'] at hok
  rw [hsys] at habs ⊢
  have hag : AgreeOff DWT s.g g' := fun x i hx => hag0 x i (by
    simp only [DWT, Bool.or_eq_false_iff] at hx
    simp only [DQ, Bool.or_eq_false_iff]
    exact hx.1)
  by_cases h10 : c'.pc = 10
  · -- the lock taken: the section entered
    have hnone : ∀ k : Fin N, k ≠ j → heldT (s.cpu k).pc = false := by
      intro k hkj
      cases hc : heldT (s.cpu k).pc with
      | false => rfl
      | true =>
        refine absurd (excl habs (j := k) (k := j) ?_ ?_) hkj
        · show heldT (upd s.cpu j c' k).pc = true
          simpa [upd_apply, hkj] using hc
        · show heldT (upd s.cpu j c' j).pc = true
          simp only [upd_apply, ite_true, h10]; decide
    have hgood : Good g' := good_agree hag (h.good (fun k => by
      by_cases hkj : k = j
      · subst hkj; exact hnh
      · exact hnone k hkj))
    have hpcs : ∀ k : Fin N, k ≠ j → ¬ (13 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 237) := by
      intro k hkj hk
      have := hnone k hkj
      simp [heldT, inR] at this
      omega
    refine ⟨habs, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hq
      have := hq j
      simp only [upd_apply, ite_true, h10] at this
      exact absurd this (by decide)
    · intro k (hk : inR (upd s.cpu j c' k).pc = true)
      show RunT g' (upd s.cpu j c' k)
      by_cases hkj : k = j
      · subst hkj; simp only [upd_apply, ite_true]; exact run_enter h10 hgood
      · simp only [upd_apply, hkj, ite_false] at hk
        have := hnone k hkj
        simp [heldT, hk] at this
    · intro k (hk : (upd s.cpu j c' k).pc = 236 ∨ (upd s.cpu j c' k).pc = 237)
      by_cases hkj : k = j
      · subst hkj; simp only [upd_apply, ite_true] at hk; omega
      · simp only [upd_apply, hkj, ite_false] at hk
        exact absurd ⟨by omega, by omega⟩ (hpcs k hkj)
    · intro k (h1 : 238 ≤ (upd s.cpu j c' k).pc) (h2 : (upd s.cpu j c' k).pc ≤ 243)
      show Res (upd s.cpu j c' k).l
      by_cases hkj : k = j
      · subst hkj; simp only [upd_apply, ite_true] at h1; omega
      · simp only [upd_apply, hkj, ite_false] at h1 h2 ⊢; exact h.res k h1 h2
    · intro k (h1 : (upd s.cpu j c' k).pc = 239)
      show (upd s.cpu j c' k).l "wake" ≠ 0
      by_cases hkj : k = j
      · subst hkj; simp only [upd_apply, ite_true] at h1; omega
      · simp only [upd_apply, hkj, ite_false] at h1 ⊢; exact h.br1 k h1
    · intro k (h1 : (upd s.cpu j c' k).pc = 242)
      show (upd s.cpu j c' k).l "sg" ≠ 0 ∧ (upd s.cpu j c' k).l "pg" ≠ 0
      by_cases hkj : k = j
      · subst hkj; simp only [upd_apply, ite_true] at h1; omega
      · simp only [upd_apply, hkj, ite_false] at h1 ⊢; exact h.br2 k h1
  · have hq' : quietP c'.pc = true := by
      simp only [okTo, Bool.or_eq_true, beq_iff_eq] at hok
      rcases hok with h1 | h1
      · exact h1
      · exact absurd h1 h10
    obtain ⟨hnh', hnt'⟩ := quiet_out hq'
    have hin' : inR c'.pc = false := by
      simp only [heldT, Bool.or_eq_false_iff] at hnh'; exact hnh'.1.1
    exact InvT.move h j g' c' habs hin' hag
      (fun _ ho => h.good (fun k => by
        by_cases hkj : k = j
        · subst hkj; exact hnh
        · exact ho k hkj))
      (fun hp => by omega) (fun h1 h2 => by omega) (fun hp => by omega) (fun hp => by omega)

theorem inv_initT : InvT (init N) :=
  ⟨Reach_refines rmap respects_ok sim_ok (by decide) Reach.refl,
    fun _ => Lock.good_zero,
    fun k h => by simp [init, inR] at h,
    fun k h => by simp [init] at h, fun k h => by simp [init] at h,
    fun k h => by simp [init] at h, fun k h => by simp [init] at h⟩

set_option hygiene false in
/-- Rewrite the step at a pc whose instruction is known. -/
macro "at_stepT " hp:ident at_p:ident : tactic =>
  `(tactic| simp only [step, $hp:ident, $at_p:ident, execInstr, Expr.eval, Cond.eval, Ref.eval_at,
      Ref.at_name, Ref.at, Ref.eval, Ref.scalar] at habs ⊢)

theorem inv_stepT (s : Sys N) (j : Fin N) (v : Nat) (h : InvT s) :
    InvT (step progT s j v) := by
  obtain ⟨s', hr', he⟩ := h.abs
  have habs : ∃ s'', Reach LockA.progL (init N) s'' ∧
      rmap.absS (step progT s j v) = rmap.projS s'' := by
    rcases sim_step rmap sim_ok s j v with hs | hm
    · exact ⟨s', hr', hs.trans he⟩
    · exact ⟨step LockA.progL s' j v, Reach.next j v hr', by
        rw [hm, he]; exact (projS_step rmap respects_ok s' j v).symm⟩
  by_cases hS : inR (s.cpu j).pc = true
  · exact step_region h j v habs hS
  by_cases hQ : quietP (s.cpu j).pc = true
  · exact step_quiet h j v habs hQ
  have hcases : (s.cpu j).pc = 236 ∨ (s.cpu j).pc = 237 ∨ (s.cpu j).pc = 238 ∨
      (s.cpu j).pc = 239 ∨ (s.cpu j).pc = 240 ∨ (s.cpu j).pc = 241 ∨ (s.cpu j).pc = 242 ∨
      (s.cpu j).pc = 243 := by
    simp only [inR, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hS
    simp only [quietP, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hQ
    omega
  rcases hcases with hp | hp | hp | hp | hp | hp | hp | hp
  · -- 236: the foreground group's word, under the lock
    obtain ⟨hgd, hrs⟩ := h.tail j (Or.inl hp)
    at_stepT hp at_236
    refine InvT.move h j _ _ habs (by simp [inR]) (AgreeOff.refl _ _) (fun hh => ?_) ?_ ?_ ?_ ?_
    · simp [heldT, inR] at hh
    · intro _; exact ⟨hgd, hrs.congr (by simp [upd_apply]) (by simp [upd_apply])
        (by simp [upd_apply])⟩
    · intro h1; simp at h1
    · intro h1; simp at h1
    · intro h1; simp at h1
  · -- 237: the release
    obtain ⟨hgd, hrs⟩ := h.tail j (Or.inr hp)
    at_stepT hp at_237
    refine InvT.move h j _ _ habs (by simp [inR])
      (fun x i hx => by simp [DWT] at hx; simp [Store.set_def, hx]) (fun _ _ => hgd) ?_ ?_ ?_ ?_
    · intro h1; simp at h1
    · intro _ _; exact hrs.congr (by simp [upd_apply]) (by simp [upd_apply]) (by simp [upd_apply])
    · intro h1; simp at h1
    · intro h1; simp at h1
  · -- 238: a wake to make, or not
    have hrs := h.res j (by omega) (by omega)
    at_stepT hp at_238
    refine InvT.move h j _ _ habs (by split <;> simp [inR]) (AgreeOff.refl _ _)
      (fun _ ho => h.good (fun k => by
        by_cases hkj : k = j
        · subst hkj; rw [hp]; decide
        · exact ho k hkj)) ?_ ?_ ?_ ?_
    · intro h1; dsimp only at h1; split at h1 <;> omega
    · intro _ _; exact hrs
    · intro h1; dsimp only at h1
      split at h1
      · rename_i hc; simpa using hc
      · omega
    · intro h1; dsimp only at h1; split at h1 <;> omega
  · -- 239: the wake
    have hrs := h.res j (by omega) (by omega)
    at_stepT hp at_239
    refine InvT.move h j _ _ habs (by simp [inR])
      (fun x i hx => by simp [DWT] at hx; simp [Store.set_def, hx])
      (fun _ ho => h.good (fun k => by
        by_cases hkj : k = j
        · subst hkj; rw [hp]; decide
        · exact ho k hkj)) ?_ ?_ ?_ ?_
    · intro h1; simp at h1
    · intro _ _; exact hrs.congr (by simp [upd_apply]) (by simp [upd_apply]) (by simp [upd_apply])
    · intro h1; simp at h1
    · intro h1; simp at h1
  · -- 240
    have hrs := h.res j (by omega) (by omega)
    at_stepT hp at_240
    refine InvT.move h j _ _ habs (by simp [inR]) (AgreeOff.refl _ _)
      (fun _ ho => h.good (fun k => by
        by_cases hkj : k = j
        · subst hkj; rw [hp]; decide
        · exact ho k hkj)) ?_ ?_ ?_ ?_
    · intro h1; simp at h1
    · intro _ _; exact hrs
    · intro h1; simp at h1
    · intro h1; simp at h1
  · -- 241: a signal to send, or not
    have hrs := h.res j (by omega) (by omega)
    at_stepT hp at_241
    refine InvT.move h j _ _ habs (by split <;> simp [inR]) (AgreeOff.refl _ _)
      (fun _ ho => h.good (fun k => by
        by_cases hkj : k = j
        · subst hkj; rw [hp]; decide
        · exact ho k hkj)) ?_ ?_ ?_ ?_
    · intro h1; dsimp only at h1; split at h1 <;> omega
    · intro _ _; exact hrs
    · intro h1; dsimp only at h1; split at h1 <;> omega
    · intro h1; dsimp only at h1
      split at h1
      · rename_i hc; simpa using hc
      · omega
  · -- 242: the signal
    have hrs := h.res j (by omega) (by omega)
    at_stepT hp at_242
    refine InvT.move h j _ _ habs (by simp [inR]) (AgreeOff.refl _ _)
      (fun _ ho => h.good (fun k => by
        by_cases hkj : k = j
        · subst hkj; rw [hp]; decide
        · exact ho k hkj)) ?_ ?_ ?_ ?_
    · intro h1; simp at h1
    · intro _ _; exact hrs
    · intro h1; simp at h1
    · intro h1; simp at h1
  · -- 243
    at_stepT hp at_243
    refine InvT.move h j _ _ habs (by simp [inR]) (AgreeOff.refl _ _)
      (fun _ ho => h.good (fun k => by
        by_cases hkj : k = j
        · subst hkj; rw [hp]; decide
        · exact ho k hkj)) ?_ ?_ ?_ ?_
    · intro h1; simp at h1
    · intro h1 h2; simp at h2
    · intro h1; simp at h1
    · intro h1; simp at h1

/-! ## The theorems -/

theorem reach_invT {s : Sys N} (h : Reach progT (init N) s) : InvT s :=
  Reach.inv inv_initT (fun s k v hs => inv_stepT s k v hs) h

/-- At most one CPU has the terminal in hand: is in the call, at the
group's word or at the release. -/
theorem mutex {s : Sys N} (h : Reach progT (init N) s) {j k : Fin N}
    (hj : heldT (s.cpu j).pc = true) (hk : heldT (s.cpu k).pc = true) : j = k :=
  excl (reach_invT h).abs hj hk

/-- With the terminal in no CPU's hand it is well formed. -/
theorem free_good {s : Sys N} (h : Reach progT (init N) s)
    (hq : ∀ k : Fin N, heldT (s.cpu k).pc = false) : Good s.g :=
  (reach_invT h).good hq

/-- A CPU in the call, run alone from where it is, reaches the call's
end within the bound, every index in its array, the terminal well
formed there, and holding the specification's results for the byte it
passed. -/
theorem section_run {s : Sys N} (h : Reach progT (init N) s) (k : Fin N)
    (hS : inR (s.cpu k).pc = true) :
    ∃ m g' c', m ≤ SECT ∧ frun bounds progP m s.g (s.cpu k) = some (g', c') ∧ c'.pc = 236 ∧
      Good g' ∧ Res c'.l :=
  (reach_invT h).run k hS

/-- `tty_wake_readers` is called only after a call that reported a
wake, which is the specification's for the byte. -/
theorem wake_called {s : Sys N} (h : Reach progT (init N) s) (k : Fin N)
    (hp : (s.cpu k).pc = 239) : (s.cpu k).l "wake" ≠ 0 ∧ Res (s.cpu k).l :=
  ⟨(reach_invT h).br1 k hp, (reach_invT h).res k (by omega) (by omega)⟩

/-- `proc_send_pgrp(pg, sg)` is called only with a signal the call
reported, the specification's for the byte, and a foreground group
that was not 0 when read under the lock. -/
theorem sig_sent {s : Sys N} (h : Reach progT (init N) s) (k : Fin N)
    (hp : (s.cpu k).pc = 242) :
    (s.cpu k).l "sg" ≠ 0 ∧ (s.cpu k).l "pg" ≠ 0 ∧ Res (s.cpu k).l :=
  ⟨((reach_invT h).br2 k hp).1, ((reach_invT h).br2 k hp).2,
    (reach_invT h).res k (by omega) (by omega)⟩

/-- info: 'Devices.Tty.Io.sig_sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sig_sent

end Devices.Tty.Io
