-- Copyright 2026 Pebblebed Management Company, LLC.
import model.SeqRegion
import concurrency.adaptive_spec
import devices.tty.ldisc_take
import devices.tty.ldisc_latch

/-!
# devices/tty/ldisc_lock.lean

The line discipline under the terminal's lock, on any number of CPUs:
"run alone" (devices/tty/ldisc_input.lean, ldisc_take.lean) as a
theorem of every interleaving. Proof only; HACKING.md, recipes 9, 13
and 15.

The program. Every CPU, forever: choose what to do (a byte's arrival,
a read, a flush, new settings with the mode's fix-up, the readable
test) and with what arguments, take the terminal's lock, do it,
release. The lock is the adaptive lock's specification
(concurrency/adaptive_spec.lean, `absAcquire` and `absRelease`: a
compare-and-swap loop on the owner word, and the exchange that clears
it); the five bodies are ldisc.lean's own statements, the ones
printed as ldisc.c. New settings are the twenty-one words the
discipline reads, each stored from a value chosen before the lock was
taken, which is what tty.c's TCSETS does by a copy.

What is proved, of every state reached from zeroed memory (`Inv`,
`reach_inv`):

* `mutex`: at most one CPU is between the compare-and-swap that took
  the lock and the exchange that gives it back.
* `free_good`: whenever the lock is free the terminal is well formed
  (`Good`: both rings' heads in range and `WF` of what they hold).
* `section_run`: a CPU in the section, run alone from where it is,
  reaches the release in at most SECT + 2 instructions with no index
  outside its array and the terminal well formed there. SECT is
  INPUT_MAX + 8: TTY_MAX in model steps (concurrency/LOCKORDER), the
  echo's console section apart.
* `others_keep`: while a CPU is in the section, a step of any other
  CPU changes no word but the lock's and the thread table's
  (`current`, `state`, `owner`), which the section does not read
  (`closedA`, a check on the program's text); so the run above is
  what happens (`holder_step`: the holder's step is that run's first),
  whatever the other CPUs do between its steps.

The argument is recipe 13's in model/SeqRegion.lean's form: the
section is a closed region, the invariant carries "from here, alone,
to the release with `Good`" for the holder, another CPU's step leaves
that standing by `frun_congr`, and the run at the section's entry is
`sect_tr` through `Tr.flat`, which is where the five triples enter.

Owed (PLAN.md, the proof backlog): the refinement to the lock's real
bodies (model/Refine.lean; the copy loop's local `b` is one of the
real acquire's private names and must be renamed first), the same
under x86-TSO, and each function's own post-state (`InPost`,
`TakePost`) carried through the interleaving as this module carries
`Good`. The semantics is sequentially consistent; one thread per CPU.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Devices.Tty.Lock
open Model Model.Seq Devices.Tty Concurrency.Adaptive Concurrency.Adaptive.Spec

/-- The settings' words the discipline reads, each stored from a local
chosen before the lock was taken: what TCSETS's copy does. -/
def tioWords : List (Ref × String) :=
  [ (iflag "IGNCR" 0o200, "s0"), (iflag "ICRNL" 0o400, "s1"), (iflag "INLCR" 0o100, "s2"),
    (lflag "ISIG" 0o1, "s3"), (lflag "ICANON" 0o2, "s4"), (lflag "ECHO" 0o10, "s5"),
    (lflag "ECHOE" 0o20, "s6"), (lflag "ECHOK" 0o40, "s7"), (lflag "ECHONL" 0o100, "s8"),
    (lflag "NOFLSH" 0o200, "s9"), (lflag "ECHOCTL" 0o1000, "s10"), (lflag "ECHOKE" 0o4000, "s11"),
    (ccAt "VINTR" 0, "s12"), (ccAt "VQUIT" 1, "s13"), (ccAt "VERASE" 2, "s14"),
    (ccAt "VKILL" 3, "s15"), (ccAt "VEOF" 4, "s16"), (ccAt "VTIME" 5, "s17"),
    (ccAt "VMIN" 6, "s18"), (ccAt "VSUSP" 10, "s19"), (ccAt "VEOL" 11, "s20") ]

def storeTio : Stmt := seqs (tioWords.map fun p => .store p.1 (.var p.2))

/-- New settings, then the mode's fix-up: tty_ioctl's TCSETS. -/
def setPre : Stmt := seqs
  [ .load "was" (lflag "ICANON" 0o2), storeTio, .load "now" (lflag "ICANON" 0o2) ]

def setTio : Stmt := seqs [ setPre, mode ]

/-- A read's call: the caller hands the discipline the VMIN and VTIME
its own call began with, here any two values (the two chosen for a
change of settings, which a read does not otherwise use). -/
def takeCall : Stmt := seqs [ .assign "vmin" (v "s18"), .assign "vtime" (v "s17"), take ]

/-- What is done under the lock: one of the five. -/
def sect : Stmt :=
  .ite (.eq (.var "op") (.lit 0)) input
    (.ite (.eq (.var "op") (.lit 1)) takeCall
      (.ite (.eq (.var "op") (.lit 2)) flush
        (.ite (.eq (.var "op") (.lit 3)) setTio readable)))

def chooseArgs : Stmt := seqs
  ([ .choose "op" (.lit 5), .choose "c" (.lit 256), .choose "n" (.lit (2 ^ 64)),
     .choose "expired" (.lit 2) ] ++ tioWords.map fun p => .choose p.2 (.lit 256))

/-- Every CPU, forever: choose what to do and with what, take the
terminal's lock, do it, release. -/
def client (acq rel : Stmt) : Stmt :=
  .seq initCpu
    (.«while» .tt (seqs
      [ chooseArgs,
        .assign "l" (.lit 1),
        .call "adaptive_acquire(&t->lock)" acq,
        .label "crit",
        sect,
        .call "adaptive_release(&t->lock)" rel ]))

/-- The abstract program: the lock's specification inlined. -/
def progA : List Instr := compile (client absAcquire absRelease) 0

/-! ## What the section does, whichever it is -/

variable {id : Nat}

/-- A bound on the section's instructions. -/
def SECT : Nat := INPUT_MAX + 8

/-- The read's call is `Spec.take` at the terminal's settings with the
caller's VMIN and VTIME. -/
theorem takeCall_tr (g0 : Store) (l0 : Loc) :
    Tr bounds id (TAKE_MAX + 2) (fun g l => Good g ∧ g = g0 ∧ l = l0) takeCall
      (TakePostL (absTio g0) (absSt g0) (logOf g0) (l0 "n") (l0 "expired") (l0 "s18")
        (l0 "s17")) := by
  intro g l ⟨hg, hg0, hl0⟩
  subst hg0 hl0
  obtain ⟨g', l', m, e, hm, hq⟩ :=
    take_latched (id := id) (t := absTio g) (s := absSt g) (log := logOf g) (n := l "n")
      (ex := l "expired") (vm := l "s18") (vt := l "s17") g
      (upd (upd l "vmin" ((v "s18").eval ⟨0, id, l⟩)) "vtime"
        ((v "s17").eval ⟨0, id, upd l "vmin" ((v "s18").eval ⟨0, id, l⟩)⟩))
      ⟨hg, rfl, rfl, rfl, by simp [upd_apply], by simp [upd_apply],
        by simp [upd_apply, v, Expr.eval], by simp [upd_apply, v, Expr.eval]⟩
  exact ⟨g', l', 1 + (1 + m), .seq .assign (.seq .assign e), by omega, hq⟩

theorem setTio_tr : Tr bounds id (setPre.size + mode.size) (fun g _ => Good g) setTio
    (fun g _ => Good g) := by
  intro g l hg
  have h1 : wp bounds id setPre (fun g1 l1 =>
      Mem (absTio g1) (absSt g) (logOf g) g1 ∧ (l1 "was" != 0) = (absTio g).icanon ∧
        (l1 "now" != 0) = (absTio g1).icanon) g l := by
    wp_simp [setPre, storeTio, tioWords]
    refine ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
      simp [absSt, absTio, logOf, set_other, Store.set_def, upd_apply, hg.head, hg.lh]
  obtain ⟨g1, l1, m1, e1, hm1, hq, hw, hn⟩ := wp_sound _ _ g l h1
  obtain ⟨g2, l2, m2, e2, hm2, hq2⟩ := mode_tr (id := id) g1 l1 ⟨hq, hw, hn⟩
  exact ⟨g2, l2, m1 + m2, .seq e1 e2, by omega, Mem.good hq2 (mode_wf hg.wf)⟩

theorem sect_tr : Tr bounds id SECT (fun g _ => Good g) sect (fun g _ => Good g) := by
  refine (Tr.ite (N := INPUT_MAX + 6) ?_ (Tr.ite (N := INPUT_MAX + 4) ?_
    (Tr.ite (N := INPUT_MAX + 2) ?_ (Tr.ite (N := INPUT_MAX) ?_ ?_)))).mono (by decide)
  · exact Tr.pt fun g l hg => ⟨InPre (absTio g) (absSt g) (logOf g) (l "c"),
      ⟨hg.1, rfl, rfl, rfl, rfl⟩, (input_tr.post fun _ _ h => h.1).mono (by decide)⟩
  · exact Tr.pt fun g l hg => ⟨fun g1 l1 => Good g1 ∧ g1 = g ∧ l1 = l, ⟨hg.1.1, rfl, rfl⟩,
      ((takeCall_tr g l).post fun _ _ h => h.1).mono (by decide)⟩
  · exact Tr.pt fun g l hg => ⟨fun g1 _ => Mem (absTio g) (absSt g) (logOf g) g1,
      Mem.ofGood hg.1.1.1,
      (flush_tr.post fun _ _ h => Mem.good h flush_wf).mono (by decide)⟩
  · exact (setTio_tr.pre fun _ _ h => h.1.1.1.1).mono (by decide)
  · exact Tr.pt fun g l hg => ⟨fun g1 _ => Mem (absTio g) (absSt g) (logOf g) g1,
      Mem.ofGood hg.1.1.1.1,
      (readable_tr.post fun _ _ h => Mem.good h.1 hg.1.1.1.1.wf).mono (by decide)⟩

/-- What the section leaves, by what was chosen, as a function of the
memory `g0` and the locals `l0` it was entered with: each of the five
functions' own post-state (`InPost`, `TakePost` and the three `Mem`s),
`Spec`'s state, results and echo; for a read, at the terminal's
settings with the VMIN and VTIME of its call (`TakePostL`). For new settings the state is
`Spec.mode`'s between the settings that were and the settings that
are, `t1`: whatever the twenty-one words now hold. -/
def SectPost (g0 : Store) (l0 : Loc) (g : Store) (l : Loc) : Prop :=
  Good g ∧
  (l0 "op" = 0 → InPost (absTio g0) (absSt g0) (logOf g0) (l0 "c") g l) ∧
  (l0 "op" = 1 → TakePostL (absTio g0) (absSt g0) (logOf g0) (l0 "n") (l0 "expired")
    (l0 "s18") (l0 "s17") g l) ∧
  (l0 "op" = 2 → Mem (absTio g0) (Spec.flush (absSt g0)) (logOf g0) g) ∧
  (l0 "op" = 3 →
    ∃ t1, Mem t1 (Spec.mode (absSt g0) (absTio g0).icanon t1.icanon) (logOf g0) g) ∧
  (4 ≤ l0 "op" → Mem (absTio g0) (absSt g0) (logOf g0) g ∧
    (l "rd" != 0) = Spec.readable (absTio g0) (absSt g0))

theorem setTio_spec (g0 : Store) :
    Tr bounds id (setPre.size + mode.size) (fun g _ => Good g ∧ g = g0) setTio
      (fun g _ => Good g ∧
        ∃ t1, Mem t1 (Spec.mode (absSt g0) (absTio g0).icanon t1.icanon) (logOf g0) g) := by
  intro g l ⟨hg, he⟩
  subst he
  have h1 : wp bounds id setPre (fun g1 l1 =>
      Mem (absTio g1) (absSt g) (logOf g) g1 ∧ (l1 "was" != 0) = (absTio g).icanon ∧
        (l1 "now" != 0) = (absTio g1).icanon) g l := by
    wp_simp [setPre, storeTio, tioWords]
    refine ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
      simp [absSt, absTio, logOf, set_other, Store.set_def, upd_apply, hg.head, hg.lh]
  obtain ⟨g1, l1, m1, e1, hm1, hq, hw, hn⟩ := wp_sound _ _ g l h1
  obtain ⟨g2, l2, m2, e2, hm2, hq2⟩ := mode_tr (id := id) g1 l1 ⟨hq, hw, hn⟩
  exact ⟨g2, l2, m1 + m2, .seq e1 e2, by omega, Mem.good hq2 (mode_wf hg.wf), _, hq2⟩

/-- The section is `Spec`: entered with memory `g0`, well formed, and
locals `l0`, it ends with what the chosen function's specification
says of them. -/
theorem sect_spec (g0 : Store) (l0 : Loc) :
    Tr bounds id SECT (fun g l => Good g ∧ g = g0 ∧ l = l0) sect (SectPost g0 l0) := by
  refine (Tr.ite (N := INPUT_MAX + 6) ?_ (Tr.ite (N := INPUT_MAX + 4) ?_
    (Tr.ite (N := INPUT_MAX + 2) ?_ (Tr.ite (N := INPUT_MAX) ?_ ?_)))).mono (by decide)
  · refine Tr.pt fun g l hg => ?_
    obtain ⟨⟨hgd, rfl, rfl⟩, h0⟩ := hg
    have h0' : l "op" = 0 := by simpa [Cond.eval, Expr.eval] using h0
    exact ⟨InPre (absTio g) (absSt g) (logOf g) (l "c"), ⟨hgd, rfl, rfl, rfl, rfl⟩,
      (input_tr.post fun _ _ h => ⟨h.1, fun _ => h, fun h1 => by omega, fun h1 => by omega,
        fun h1 => by omega, fun h1 => by omega⟩).mono (by decide)⟩
  · refine Tr.pt fun g l hg => ?_
    obtain ⟨⟨⟨hgd, rfl, rfl⟩, h0⟩, h1⟩ := hg
    have h0' : l "op" ≠ 0 := by simpa [Cond.eval, Expr.eval] using h0
    have h1' : l "op" = 1 := by simpa [Cond.eval, Expr.eval] using h1
    exact ⟨fun g1 l1 => Good g1 ∧ g1 = g ∧ l1 = l, ⟨hgd, rfl, rfl⟩,
      ((takeCall_tr g l).post fun _ _ h => ⟨h.1, fun h1 => by omega, fun _ => h, fun h1 => by omega,
        fun h1 => by omega, fun h1 => by omega⟩).mono (by decide)⟩
  · refine Tr.pt fun g l hg => ?_
    obtain ⟨⟨⟨⟨hgd, rfl, rfl⟩, h0⟩, h1⟩, h2⟩ := hg
    have h0' : l "op" ≠ 0 := by simpa [Cond.eval, Expr.eval] using h0
    have h1' : l "op" ≠ 1 := by simpa [Cond.eval, Expr.eval] using h1
    have h2' : l "op" = 2 := by simpa [Cond.eval, Expr.eval] using h2
    exact ⟨fun g1 _ => Mem (absTio g) (absSt g) (logOf g) g1, Mem.ofGood hgd,
      (flush_tr.post fun _ _ h => ⟨Mem.good h flush_wf, fun h1 => by omega, fun h1 => by omega,
        fun _ => h, fun h1 => by omega, fun h1 => by omega⟩).mono (by decide)⟩
  · refine Tr.pt fun g l hg => ?_
    obtain ⟨⟨⟨⟨⟨hgd, rfl, rfl⟩, h0⟩, h1⟩, h2⟩, h3⟩ := hg
    have h0' : l "op" ≠ 0 := by simpa [Cond.eval, Expr.eval] using h0
    have h1' : l "op" ≠ 1 := by simpa [Cond.eval, Expr.eval] using h1
    have h2' : l "op" ≠ 2 := by simpa [Cond.eval, Expr.eval] using h2
    have h3' : l "op" = 3 := by simpa [Cond.eval, Expr.eval] using h3
    exact ⟨fun g1 _ => Good g1 ∧ g1 = g, ⟨hgd, rfl⟩,
      ((setTio_spec g).post fun _ _ h => ⟨h.1, fun h1 => by omega, fun h1 => by omega,
        fun h1 => by omega, fun _ => h.2, fun h1 => by omega⟩).mono (by decide)⟩
  · refine Tr.pt fun g l hg => ?_
    obtain ⟨⟨⟨⟨⟨hgd, rfl, rfl⟩, h0⟩, h1⟩, h2⟩, h3⟩ := hg
    have h0' : l "op" ≠ 0 := by simpa [Cond.eval, Expr.eval] using h0
    have h1' : l "op" ≠ 1 := by simpa [Cond.eval, Expr.eval] using h1
    have h2' : l "op" ≠ 2 := by simpa [Cond.eval, Expr.eval] using h2
    have h3' : l "op" ≠ 3 := by simpa [Cond.eval, Expr.eval] using h3
    exact ⟨fun g1 _ => Mem (absTio g) (absSt g) (logOf g) g1, Mem.ofGood hgd,
      (readable_tr.post fun _ _ h => ⟨Mem.good h.1 hgd.wf, fun h1 => by omega, fun h1 => by omega,
        fun h1 => by omega, fun h1 => by omega, fun _ => h⟩).mono (by decide)⟩

/-! ## The program's text -/

/-- The words CPUs outside the section write. -/
def DW (x : String) : Bool := x == "current" || x == "state" || x == "owner"
/-- The lock's locals, which the section leaves alone. -/
def KL (x : String) : Bool := x == "l" || x == "self"
/-- The section: the return from the acquire, and from the label to
the release (383), which is its exit. -/
def inS (p : Nat) : Bool := p == 34 || (37 ≤ p && p < 383)

theorem progA_len : progA.length = 385 := by decide +kernel
theorem closedA : closed progA DW KL inS 383 = true := by decide +kernel
theorem sect_emb : Emb progA 38 (compileAt sect 38 0) := emb_of_eq (by decide +kernel)
theorem sect_len : (compileAt sect 38 0).length = 345 := by decide +kernel

theorem at_0 : progA[0]? = some (.xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1))) := by
  decide +kernel
theorem at_1 : progA[1]? = some (.xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1)) := by
  decide +kernel
theorem at_2 : progA[2]? = some (.br .tt 385) := by decide +kernel
theorem at_28 : progA[28]? = some (.assign "l" (.lit 1)) := by decide +kernel
theorem at_29 : progA[29]? = some (.assign "me" .cpu) := by decide +kernel
theorem at_30 : progA[30]? = some (.load "self" (Ref.at "current" (.var "me"))) := by
  decide +kernel
theorem at_31 : progA[31]? = some (.br .tt 37) := by decide +kernel
theorem at_32 : progA[32]? =
    some (.cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self")) := by
  decide +kernel
theorem at_33 : progA[33]? = some (.br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 36) := by
  decide +kernel
theorem at_34 : progA[34]? = some (.jmp 37) := by decide +kernel
theorem at_35 : progA[35]? = some (.jmp 36) := by decide +kernel
theorem at_36 : progA[36]? = some (.jmp 31) := by decide +kernel
theorem at_37 : progA[37]? = some (.label "crit") := by decide +kernel
theorem at_383 : progA[383]? =
    some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by decide +kernel
theorem at_384 : progA[384]? = some (.jmp 2) := by decide +kernel

/-- The choices: pcs 3 to 27, none of a local the lock or the
invariant reads. -/
def isChoose (i : Option Instr) : Bool :=
  match i with
  | some (.choose x _) => x != "l" && x != "self" && x != "me" && x != "old"
  | _ => false

theorem at_choose : (List.range 25).all (fun i => isChoose progA[3 + i]?) = true := by
  decide +kernel

theorem exit_stops (g : Store) (c : Cpu) (hp : c.pc = 383) : fstep bounds progA g c = none := by
  simp [fstep, hp, at_383, okInstr]

/-- An instruction that does not go back before the section's first
instruction. -/
def fwd : Option Instr → Bool
  | some (.br _ t) => decide (38 ≤ t)
  | some (.jmp t) => decide (38 ≤ t)
  | _ => true

theorem sect_fwd :
    (List.range 385).all (fun p => !(decide (38 ≤ p) && decide (p < 383)) || fwd progA[p]?)
      = true := by decide +kernel

/-- Past the label the section does not come back to it. -/
theorem fstep_fwd {g : Store} {c : Cpu} {r : Store × Cpu} (h1 : 38 ≤ c.pc) (h2 : c.pc < 383)
    (h : fstep bounds progA g c = some r) : 38 ≤ r.2.pc := by
  obtain ⟨ins, hi, _, rfl⟩ := fstep_inv h
  have hf := (List.all_eq_true.1 sect_fwd) c.pc (List.mem_range.2 (by omega))
  simp only [hi, h1, h2, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at hf
  cases ins <;> simp [fwd] at hf <;> simp [execInstr] <;> try omega
  case br cnd t => split <;> omega

/-! ## The invariant -/

theorem good_congr {g g2 : Store} (ha : AgreeOff DW g g2) (hg : Good g) : Good g2 := by
  have e : ∀ x, DW x = false → g2 x = g x := fun x hx => funext fun i => ha x i hx
  have ht : absTio g2 = absTio g := by
    simp [absTio, e "ifl" (by decide), e "lfl" (by decide), e "cc" (by decide)]
  have hs : absSt g2 = absSt g := by
    simp [absSt, e "in" (by decide), e "head" (by decide), e "len" (by decide),
      e "edit" (by decide), e "ll" (by decide), e "lh" (by decide), e "nl" (by decide)]
  exact ⟨by rw [e "head" (by decide)]; exact hg.head, by rw [e "lh" (by decide)]; exact hg.lh,
    by rw [ht, hs]; exact hg.wf⟩

/-- This CPU's thread has the lock: from the compare-and-swap that
took it to the exchange that gives it back. -/
def owns (c : Cpu) : Prop := (c.pc = 33 ∧ c.l "old" = 0) ∨ inS c.pc = true ∨ c.pc = 383

/-- From here this CPU, alone, reaches the release within the
section's bound, no index out of its array, with the terminal well
formed there. -/
def RunC (g : Store) (c : Cpu) : Prop :=
  ∃ m g' c', m ≤ SECT + 2 ∧ frun bounds progA m g c = some (g', c') ∧ c'.pc = 383 ∧ Good g' ∧
    ((c.pc = 34 ∨ c.pc = 37) → Good g)

theorem RunC.congr {g g2 : Store} {c : Cpu} (hp : inS c.pc = true ∨ c.pc = 383)
    (ha : AgreeOff DW g g2) (h : RunC g c) : RunC g2 c := by
  obtain ⟨m, g', c', hm, hr, hpc, hg, he⟩ := h
  obtain ⟨g2', hr2, ha'⟩ := frun_congr closedA exit_stops hp ha hr
  exact ⟨m, g2', c', hm, hr2, hpc, good_congr ha' hg, fun hc => good_congr ha (he hc)⟩

structure Inv {n : Nat} (s : Sys n) : Prop where
  idc : ∀ k : Fin n, (s.cpu k).id = k.val
  cur : ∀ k : Fin n, 1 ≤ (s.cpu k).pc → s.g "current" k.val = k.val + 1
  mec : ∀ k : Fin n, (s.cpu k).pc = 30 → (s.cpu k).l "me" = k.val
  selfc : ∀ k : Fin n, 31 ≤ (s.cpu k).pc → (s.cpu k).pc ≤ 383 → (s.cpu k).l "self" = k.val + 1
  lc : ∀ k : Fin n, 29 ≤ (s.cpu k).pc → (s.cpu k).pc ≤ 383 → (s.cpu k).l "l" = 1
  own : ∀ k : Fin n, owns (s.cpu k) → s.g "owner" 1 = k.val + 1
  free : s.g "owner" 1 = 0 → Good s.g
  pre : ∀ k : Fin n, (s.cpu k).pc = 33 → (s.cpu k).l "old" = 0 → Good s.g
  run : ∀ k : Fin n, (inS (s.cpu k).pc = true ∨ (s.cpu k).pc = 383) → RunC s.g (s.cpu k)

variable {n : Nat}

/-- A step of a CPU that does not have the lock, before or after, and
writes only the words outside the terminal. -/
theorem Inv.other {s : Sys n} (h : Inv s) (k : Fin n) (g' : Store) (c' : Cpu)
    (hag : AgreeOff DW s.g g') (how : g' "owner" 1 = s.g "owner" 1)
    (hcur : ∀ j : Fin n, 1 ≤ (upd s.cpu k c' j).pc → g' "current" j.val = j.val + 1)
    (hk' : ¬ owns c') (hid : c'.id = k.val)
    (hself : 31 ≤ c'.pc → c'.pc ≤ 383 → c'.l "self" = k.val + 1)
    (hl : 29 ≤ c'.pc → c'.pc ≤ 383 → c'.l "l" = 1)
    (hme : c'.pc = 30 → c'.l "me" = k.val) :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  constructor
  · intro j; by_cases hj : j = k
    · subst hj; simpa [upd_apply] using hid
    · simpa [upd_apply, hj] using h.idc j
  · exact hcur
  · intro j; by_cases hj : j = k
    · subst hj; simpa [upd_apply] using hme
    · simpa [upd_apply, hj] using h.mec j
  · intro j; by_cases hj : j = k
    · subst hj; simpa [upd_apply] using hself
    · simpa [upd_apply, hj] using h.selfc j
  · intro j; by_cases hj : j = k
    · subst hj; simpa [upd_apply] using hl
    · simpa [upd_apply, hj] using h.lc j
  · intro j; by_cases hj : j = k
    · subst hj; intro ho; simp [upd_apply] at ho; exact absurd ho hk'
    · intro ho; simp only [upd_apply, hj, ite_false] at ho
      show g' "owner" 1 = _; rw [how]; exact h.own j ho
  · intro hf
    exact good_congr hag (h.free (by rw [← how]; exact hf))
  · intro j; by_cases hj : j = k
    · subst hj; intro h1 h2; simp [upd_apply] at h1 h2; exact absurd (Or.inl ⟨h1, h2⟩) hk'
    · intro h1 h2; simp only [upd_apply, hj, ite_false] at h1 h2
      exact good_congr hag (h.pre j h1 h2)
  · intro j; by_cases hj : j = k
    · subst hj; intro h1; simp [upd_apply] at h1; exact absurd (Or.inr h1) hk'
    · intro h1; simp only [upd_apply, hj, ite_false] at h1 ⊢
      exact (h.run j h1).congr h1 hag

theorem inS_true (p : Nat) : inS p = true ↔ (p = 34 ∨ (37 ≤ p ∧ p < 383)) := by simp [inS]
theorem inS_false (p : Nat) : inS p = false ↔ (p ≠ 34 ∧ (p < 37 ∨ 383 ≤ p)) := by
  simp [inS]; omega

theorem owns_unique {s : Sys n} (h : Inv s) {j k : Fin n} (hj : owns (s.cpu j))
    (hk : owns (s.cpu k)) : j = k := by
  have := h.own j hj; have := h.own k hk; exact Fin.ext (by omega)

theorem cur_keep {s : Sys n} (h : Inv s) {k : Fin n} {g' : Store} {c' : Cpu}
    (hc : ∀ i, g' "current" i = s.g "current" i) (hk : 1 ≤ c'.pc → 1 ≤ (s.cpu k).pc) :
    ∀ j : Fin n, 1 ≤ (upd s.cpu k c' j).pc → g' "current" j.val = j.val + 1 := by
  intro j; by_cases hj : j = k
  · subst hj; intro h1; simp [upd_apply] at h1; rw [hc]; exact h.cur j (hk h1)
  · intro h1; simp only [upd_apply, hj, ite_false] at h1; rw [hc]; exact h.cur j h1

/-- A step that writes no memory, by a CPU without the lock. -/
theorem Inv.loc {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (hk1 : 1 ≤ c'.pc → 1 ≤ (s.cpu k).pc) (hk' : ¬ owns c') (hid : c'.id = k.val)
    (hself : 31 ≤ c'.pc → c'.pc ≤ 383 → c'.l "self" = k.val + 1)
    (hl : 29 ≤ c'.pc → c'.pc ≤ 383 → c'.l "l" = 1) (hme : c'.pc = 30 → c'.l "me" = k.val) :
    Inv { s with g := s.g, cpu := upd s.cpu k c' } :=
  Inv.other h k s.g c' (AgreeOff.refl _ _) rfl (cur_keep h (fun _ => rfl) hk1) hk' hid hself hl hme

/-- A step of the CPU that has the lock, to a state in which it still
has it: memory outside the terminal as it was, and a run from there. -/
theorem Inv.mine {s : Sys n} (h : Inv s) (k : Fin n) (g' : Store) (c' : Cpu)
    (hko : owns (s.cpu k)) (hold : 31 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 383)
    (hD : ∀ x i, DW x = true → g' x i = s.g x i) (hpc : inS c'.pc = true ∨ c'.pc = 383)
    (hid : c'.id = k.val) (hself : c'.l "self" = (s.cpu k).l "self")
    (hl : c'.l "l" = (s.cpu k).l "l") (hrun : RunC g' c') :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  have hothers : ∀ j, j ≠ k → ¬ owns (s.cpu j) := fun j hj ho => hj (owns_unique h ho hko)
  have hown : g' "owner" 1 = k.val + 1 := by rw [hD "owner" 1 (by decide)]; exact h.own k hko
  have hpc' : c'.pc = 34 ∨ (37 ≤ c'.pc ∧ c'.pc ≤ 383) := by
    rcases hpc with h1 | h1
    · rw [inS_true] at h1; omega
    · omega
  constructor
  · intro j; by_cases hj : j = k
    · subst hj; simpa [upd_apply] using hid
    · simpa [upd_apply, hj] using h.idc j
  · intro j h1
    show g' "current" j.val = _
    rw [hD "current" _ (by decide)]
    by_cases hj : j = k
    · subst hj; exact h.cur j (by omega)
    · simp only [upd_apply, hj, ite_false] at h1; exact h.cur j h1
  · intro j; by_cases hj : j = k
    · subst hj; intro h1; simp [upd_apply] at h1; omega
    · simpa [upd_apply, hj] using h.mec j
  · intro j; by_cases hj : j = k
    · subst hj; intro _ _; simp only [upd_apply, ite_true]; rw [hself]; exact h.selfc j hold.1 hold.2
    · simpa [upd_apply, hj] using h.selfc j
  · intro j; by_cases hj : j = k
    · subst hj; intro _ _; simp only [upd_apply, ite_true]; rw [hl]
      exact h.lc j (by omega) hold.2
    · simpa [upd_apply, hj] using h.lc j
  · intro j; by_cases hj : j = k
    · subst hj; intro _; exact hown
    · intro ho; simp only [upd_apply, hj, ite_false] at ho; exact absurd ho (hothers j hj)
  · intro hf; change g' "owner" 1 = 0 at hf; omega
  · intro j; by_cases hj : j = k
    · subst hj; intro h1; simp [upd_apply] at h1; omega
    · intro h1 h2; simp only [upd_apply, hj, ite_false] at h1 h2
      exact absurd (Or.inl ⟨h1, h2⟩) (hothers j hj)
  · intro j; by_cases hj : j = k
    · subst hj; intro _; simpa [upd_apply] using hrun
    · intro h1; simp only [upd_apply, hj, ite_false] at h1
      exact absurd (Or.inr h1) (hothers j hj)

/-- The section entered: from the return of the acquire, memory well
formed, the CPU alone reaches the release. -/
theorem run_enter {g : Store} {idn : Nat} {l : Loc} (hg : Good g) : RunC g ⟨34, idn, l⟩ := by
  obtain ⟨g', l', m, hm, hr, hq⟩ := (sect_tr (id := idn)).flat 38 0 sect_emb g l hg
  rw [sect_len] at hr
  have h1 : frun bounds progA 1 g ⟨34, idn, l⟩ = some (g, ⟨37, idn, l⟩) := by
    rw [frun_one (c := ⟨34, idn, l⟩) at_34 rfl]; rfl
  have h2 : frun bounds progA 1 g ⟨37, idn, l⟩ = some (g, ⟨38, idn, l⟩) := by
    rw [frun_one (c := ⟨37, idn, l⟩) at_37 rfl]; rfl
  exact ⟨1 + 1 + m, g', ⟨383, idn, l'⟩, by omega, frun_add (frun_add h1 h2) hr, rfl, hq,
    fun _ => hg⟩

/-- The same run, with what it leaves: the chosen function's
specification of the memory and the locals at the entry. -/
theorem run_spec {g : Store} {idn : Nat} {l : Loc} (hg : Good g) :
    ∃ m g' c', m ≤ SECT + 2 ∧ frun bounds progA m g ⟨34, idn, l⟩ = some (g', c') ∧ c'.pc = 383 ∧
      SectPost g l g' c'.l := by
  obtain ⟨g', l', m, hm, hr, hq⟩ :=
    (sect_spec (id := idn) g l).flat 38 0 sect_emb g l ⟨hg, rfl, rfl⟩
  rw [sect_len] at hr
  have h1 : frun bounds progA 1 g ⟨34, idn, l⟩ = some (g, ⟨37, idn, l⟩) := by
    rw [frun_one (c := ⟨34, idn, l⟩) at_34 rfl]; rfl
  have h2 : frun bounds progA 1 g ⟨37, idn, l⟩ = some (g, ⟨38, idn, l⟩) := by
    rw [frun_one (c := ⟨37, idn, l⟩) at_37 rfl]; rfl
  exact ⟨1 + 1 + m, g', ⟨383, idn, l'⟩, by omega, frun_add (frun_add h1 h2) hr, rfl, hq⟩

theorem good_zero : Good (fun _ _ => 0) := by
  refine ⟨by simp, by simp, ?_⟩
  constructor <;> simp [absSt, absTio, ringOf]

theorem inv_init (n : Nat) : Inv (init n) := by
  constructor <;> intro k <;> simp [init, owns, inS]
  exact good_zero

/-! ## Every step keeps it -/

/-- Rewrite the step at a pc whose instruction is known. -/
macro "at_step " hp:ident at_p:ident : tactic =>
  `(tactic| simp only [step, $hp:ident, $at_p:ident, execInstr, Expr.eval, Cond.eval, Ref.eval_at,
      Ref.at_name, Ref.at, Ref.eval])

theorem step_sect {s : Sys n} (h : Inv s) (k : Fin n) (v : Nat)
    (hS : inS (s.cpu k).pc = true) : Inv (step progA s k v) := by
  obtain ⟨m, g', c', hm, hr, hpc, hg, hent⟩ := h.run k (Or.inl hS)
  have hS' := (inS_true _).1 hS
  cases m with
  | zero =>
    simp only [frun, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨_, rfl⟩ := hr
    omega
  | succ m =>
    obtain ⟨r1, hs1, hr1⟩ := frun_succ hr
    obtain ⟨hpc1, hK, hid1, hD⟩ := fstep_reg closedA hS hs1
    rw [fstep_step hs1 v]
    refine Inv.mine h k r1.1 r1.2 (Or.inr (Or.inl hS)) (by omega)
      (fun x i hx => hD x i (by simp [hx])) hpc1 (hid1.trans (h.idc k))
      (hK "self" (by decide)) (hK "l" (by decide)) ⟨m, g', c', by omega, hr1, hpc, hg, ?_⟩
    intro he
    have h3 : (s.cpu k).pc = 34 ∨ (s.cpu k).pc = 37 ∨ 38 ≤ (s.cpu k).pc := by omega
    rcases h3 with hp | hp | hp
    · have e : r1 = execInstr s.g (s.cpu k) 0 (.jmp 37) := by
        have := hs1; simp [fstep, hp, at_34, okInstr] at this; exact this.symm
      rw [e]; exact hent (Or.inl hp)
    · have e : r1 = execInstr s.g (s.cpu k) 0 (.label "crit") := by
        have := hs1; simp [fstep, hp, at_37, okInstr] at this; exact this.symm
      rw [e] at he; simp [execInstr, hp] at he
    · have := fstep_fwd hp (by omega) hs1; omega

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step progA s k v) := by
  by_cases hS : inS (s.cpu k).pc = true
  · exact step_sect h k v hS
  have hSf := (inS_false _).1 (by simpa using hS)
  have hid := h.idc k
  have hcases : (s.cpu k).pc = 0 ∨ (s.cpu k).pc = 1 ∨ (s.cpu k).pc = 2 ∨
      (3 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 27) ∨ (s.cpu k).pc = 28 ∨ (s.cpu k).pc = 29 ∨
      (s.cpu k).pc = 30 ∨ (s.cpu k).pc = 31 ∨ (s.cpu k).pc = 32 ∨ (s.cpu k).pc = 33 ∨
      (s.cpu k).pc = 35 ∨ (s.cpu k).pc = 36 ∨ (s.cpu k).pc = 383 ∨ (s.cpu k).pc = 384 ∨
      385 ≤ (s.cpu k).pc := by omega
  rcases hcases with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · -- 0: current[cpu] = cpu + 1
    at_step hp at_0
    refine Inv.other h k _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x i hx; simp [DW] at hx; simp [Store.set_def, hx]
    · simp [Store.set_def]
    · intro j; by_cases hj : j = k
      · subst hj; intro _; simp [Store.set_def, hid]
      · intro h1; simp only [upd_apply, hj, ite_false] at h1
        have hne : j.val ≠ k.val := fun e => hj (Fin.ext e)
        simp [Store.set_def, hid, hne]; exact h.cur j h1
    all_goals simp [owns, inS, hid]
  · -- 1: state[cpu + 1] = RUNNING
    at_step hp at_1
    refine Inv.other h k _ _ ?_ ?_ (cur_keep h (fun i => by simp [Store.set_def]) (by simp [hp]))
      ?_ ?_ ?_ ?_ ?_
    · intro x i hx; simp [DW] at hx; simp [Store.set_def, hx]
    · simp [Store.set_def]
    all_goals simp [owns, inS, hid]
  · -- 2: the loop's top
    at_step hp at_2
    refine Inv.loc h k _ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [owns, inS, hid, hp]
  · -- 3 to 27: the choices
    have hi := (List.all_eq_true.1 at_choose) ((s.cpu k).pc - 3) (List.mem_range.2 (by omega))
    have e : 3 + ((s.cpu k).pc - 3) = (s.cpu k).pc := by omega
    rw [e] at hi
    cases hins : progA[(s.cpu k).pc]? with
    | none => simp [hins, isChoose] at hi
    | some ins =>
      cases ins <;> simp [hins, isChoose] at hi
      case choose x b =>
        simp only [step, hins, execInstr]
        refine Inv.loc h k _ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [owns, inS_false, hid, upd_apply] <;> omega
  · -- 28: l = the terminal's lock
    at_step hp at_28
    refine Inv.loc h k _ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [owns, inS, hid, hp, upd_apply]
  · -- 29: me = cpu
    at_step hp at_29
    have hl := h.lc k (by omega) (by omega)
    refine Inv.loc h k _ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [owns, inS, hid, hp, upd_apply, hl]
  · -- 30: self = current[me]
    at_step hp at_30
    have hl := h.lc k (by omega) (by omega)
    have hme := h.mec k hp
    have hcur := h.cur k (by omega)
    refine Inv.loc h k _ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [owns, inS, hid, hp, upd_apply, hl, hme, hcur]
  · -- 31: the acquire's loop
    at_step hp at_31
    have hl := h.lc k (by omega) (by omega)
    have hsf := h.selfc k (by omega) (by omega)
    refine Inv.loc h k _ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [owns, inS, hid, hp, upd_apply, hl, hsf]
  · -- 32: the compare-and-swap
    have hl := h.lc k (by omega) (by omega)
    have hsf := h.selfc k (by omega) (by omega)
    at_step hp at_32
    simp only [hl, hsf]
    by_cases ho : s.g "owner" 1 = 0
    · -- taken
      have hnone : ∀ j : Fin n, ¬ owns (s.cpu j) := fun j hj => by
        have := h.own j hj; omega
      have hg := h.free ho
      simp only [ho, ite_true]
      constructor
      · intro j; by_cases hj : j = k
        · subst hj; simpa [upd_apply] using hid
        · simpa [upd_apply, hj] using h.idc j
      · exact cur_keep h (fun i => by simp [Store.set_def]) (by simp [hp])
      · intro j; by_cases hj : j = k
        · subst hj; simp [upd_apply]
        · simpa [upd_apply, hj] using h.mec j
      · intro j; by_cases hj : j = k
        · subst hj; simp [upd_apply, hsf]
        · simpa [upd_apply, hj] using h.selfc j
      · intro j; by_cases hj : j = k
        · subst hj; simp [upd_apply, hl]
        · simpa [upd_apply, hj] using h.lc j
      · intro j; by_cases hj : j = k
        · subst hj; intro _; simp [Store.set_def]
        · intro hown; simp only [upd_apply, hj, ite_false] at hown; exact absurd hown (hnone j)
      · intro hf; simp [Store.set_def] at hf
      · intro j; by_cases hj : j = k
        · subst hj; intro _ _
          exact good_congr (fun x i hx => by simp [DW] at hx; simp [Store.set_def, hx]) hg
        · intro h1 h2; simp only [upd_apply, hj, ite_false] at h1 h2
          exact absurd (Or.inl ⟨h1, h2⟩) (hnone j)
      · intro j; by_cases hj : j = k
        · subst hj; intro h1; simp [upd_apply, inS] at h1
        · intro h1; simp only [upd_apply, hj, ite_false] at h1
          exact absurd (Or.inr h1) (hnone j)
    · -- not taken
      simp only [ho, ite_false]
      refine Inv.loc h k _ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [owns, inS, hid, hp, upd_apply, hl, hsf, ho]
  · -- 33: did it take the lock?
    have hl := h.lc k (by omega) (by omega)
    have hsf := h.selfc k (by omega) (by omega)
    at_step hp at_33
    by_cases hold : (s.cpu k).l "old" = 0
    · simp only [hold, beq_self_eq_true, ite_true]
      have hg := h.pre k hp hold
      have hc : ({ pc := 33 + 1, id := (s.cpu k).id, l := (s.cpu k).l } : Cpu)
          = ⟨34, (s.cpu k).id, (s.cpu k).l⟩ := rfl
      rw [hc]
      exact Inv.mine h k s.g ⟨34, (s.cpu k).id, (s.cpu k).l⟩ (Or.inl ⟨hp, hold⟩) (by omega)
        (fun _ _ _ => rfl) (Or.inl (show inS 34 = true by decide)) hid rfl rfl (run_enter hg)
    · have hne : ((s.cpu k).l "old" == 0) = false := by simpa using hold
      simp only [hne]
      refine Inv.loc h k _ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [owns, inS, hid, hp, upd_apply, hl, hsf]
  · -- 35
    have hl := h.lc k (by omega) (by omega)
    have hsf := h.selfc k (by omega) (by omega)
    at_step hp at_35
    refine Inv.loc h k _ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [owns, inS, hid, hp, upd_apply, hl, hsf]
  · -- 36
    have hl := h.lc k (by omega) (by omega)
    have hsf := h.selfc k (by omega) (by omega)
    at_step hp at_36
    refine Inv.loc h k _ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [owns, inS, hid, hp, upd_apply, hl, hsf]
  · -- 383: the release
    have hl := h.lc k (by omega) (by omega)
    have hko : owns (s.cpu k) := Or.inr (Or.inr hp)
    have hothers : ∀ j, j ≠ k → ¬ owns (s.cpu j) := fun j hj ho => hj (owns_unique h ho hko)
    obtain ⟨m, g', c', _, hr, _, hg, _⟩ := h.run k (Or.inr hp)
    have hgood : Good s.g := by
      cases m with
      | zero =>
        simp only [frun, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, _⟩ := hr; exact hg
      | succ m =>
        obtain ⟨r1, hs1, _⟩ := frun_succ hr
        rw [exit_stops _ _ hp] at hs1; cases hs1
    at_step hp at_383
    simp only [hl]
    have hag : AgreeOff DW s.g (s.g.set "owner" 1 0) := fun x i hx => by
      simp [DW] at hx; simp [Store.set_def, hx]
    constructor
    · intro j; by_cases hj : j = k
      · subst hj; simpa [upd_apply] using hid
      · simpa [upd_apply, hj] using h.idc j
    · exact cur_keep h (fun i => by simp [Store.set_def]) (by simp [hp])
    · intro j; by_cases hj : j = k
      · subst hj; simp [upd_apply]
      · simpa [upd_apply, hj] using h.mec j
    · intro j; by_cases hj : j = k
      · subst hj; simp [upd_apply]
      · simpa [upd_apply, hj] using h.selfc j
    · intro j; by_cases hj : j = k
      · subst hj; simp [upd_apply]
      · simpa [upd_apply, hj] using h.lc j
    · intro j; by_cases hj : j = k
      · subst hj; intro ho; simp [upd_apply, owns, inS] at ho
      · intro ho; simp only [upd_apply, hj, ite_false] at ho; exact absurd ho (hothers j hj)
    · intro _; exact good_congr hag hgood
    · intro j; by_cases hj : j = k
      · subst hj; simp [upd_apply]
      · intro h1 h2; simp only [upd_apply, hj, ite_false] at h1 h2
        exact absurd (Or.inl ⟨h1, h2⟩) (hothers j hj)
    · intro j; by_cases hj : j = k
      · subst hj; intro h1; simp [upd_apply, inS] at h1
      · intro h1; simp only [upd_apply, hj, ite_false] at h1
        exact absurd (Or.inr h1) (hothers j hj)
  · -- 384: again
    at_step hp at_384
    refine Inv.loc h k _ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [owns, inS, hid, hp]
  · -- off the end
    have hnone : progA[(s.cpu k).pc]? = none := List.getElem?_eq_none (by rw [progA_len]; exact hp)
    simp only [step, hnone]; exact h

/-! ## The theorems -/

theorem reach_inv {s : Sys n} (h : Reach progA (init n) s) : Inv s :=
  Reach.inv (inv_init n) (fun s k v hs => inv_step s k v hs) h

/-- At most one CPU has the terminal's lock. -/
theorem mutex {s : Sys n} (h : Reach progA (init n) s) {j k : Fin n} (hj : owns (s.cpu j))
    (hk : owns (s.cpu k)) : j = k :=
  owns_unique (reach_inv h) hj hk

/-- Whenever the lock is free the terminal is well formed. -/
theorem free_good {s : Sys n} (h : Reach progA (init n) s) (hf : s.g "owner" 1 = 0) :
    Good s.g :=
  (reach_inv h).free hf

/-- A CPU in the section, run alone from where it is, reaches the
release within the section's bound, every index in its array, with
the terminal well formed. -/
theorem section_run {s : Sys n} (h : Reach progA (init n) s) (k : Fin n)
    (hS : inS (s.cpu k).pc = true) :
    ∃ m g' c', m ≤ SECT + 2 ∧ frun bounds progA m s.g (s.cpu k) = some (g', c') ∧ c'.pc = 383 ∧
      Good g' := by
  obtain ⟨m, g', c', hm, hr, hpc, hg, _⟩ := (reach_inv h).run k (Or.inl hS)
  exact ⟨m, g', c', hm, hr, hpc, hg⟩

/-- The terminal is well formed when a CPU has just taken the lock. -/
theorem enter_good {s : Sys n} (h : Reach progA (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 34 ∨ (s.cpu k).pc = 37) : Good s.g := by
  obtain ⟨_, _, _, _, _, _, _, he⟩ :=
    (reach_inv h).run k (Or.inl (by rcases hp with hp | hp <;> rw [hp] <;> decide))
  exact he hp

/-- Every instruction outside the section writes only the lock's and
the thread table's words. -/
theorem outside_writes :
    (List.range 385).all (fun p => inS p || writesD DW progA[p]?) = true := by decide +kernel

/-- While a CPU is in the section, a step of another changes no word
of the terminal's, nor that CPU. -/
theorem others_keep {s : Sys n} (h : Reach progA (init n) s) {j k : Fin n} (v : Nat)
    (hS : inS (s.cpu k).pc = true) (hjk : j ≠ k) :
    AgreeOff DW s.g (step progA s j v).g ∧ (step progA s j v).cpu k = s.cpu k := by
  have hi := reach_inv h
  have hnot : inS (s.cpu j).pc = false := by
    cases hc : inS (s.cpu j).pc with
    | false => rfl
    | true => exact absurd (owns_unique hi (Or.inr (Or.inl hc)) (Or.inr (Or.inl hS))) hjk
  constructor
  · apply step_writesD
    by_cases hlt : (s.cpu j).pc < 385
    · have := (List.all_eq_true.1 outside_writes) _ (List.mem_range.2 hlt)
      simpa [hnot] using this
    · rw [List.getElem?_eq_none (by rw [progA_len]; omega)]; rfl
  · have hkj : k ≠ j := fun e => hjk e.symm
    unfold step
    split <;> simp [upd_apply, hkj]

/-- No CPU but the holder is at an instruction that writes a word of
the terminal's. -/
theorem inv_out {s : Sys n} (hi : Inv s) {j k : Fin n} (hS : inS (s.cpu k).pc = true)
    (hjk : j ≠ k) : writesD DW progA[(s.cpu j).pc]? = true := by
  have hnot : inS (s.cpu j).pc = false := by
    cases hc : inS (s.cpu j).pc with
    | false => rfl
    | true => exact absurd (owns_unique hi (Or.inr (Or.inl hc)) (Or.inr (Or.inl hS))) hjk
  by_cases hlt : (s.cpu j).pc < 385
  · have := (List.all_eq_true.1 outside_writes) _ (List.mem_range.2 hlt)
    simpa [hnot] using this
  · rw [List.getElem?_eq_none (by rw [progA_len]; omega)]; rfl

/-- The section is its specification, on any number of CPUs. Let CPU
`k` have just taken the lock in a reachable state `s`. Then the
terminal is well formed, and there is the run of `k` alone from `s`:
within SECT + 2 instructions, every index in its array, to the
release, leaving what the chosen function's specification says of the
terminal as it is in `s` (`SectPost`). And that run is what happens:
in every state `t` reached from `s`, whatever the other CPUs did,
either `k` is where `i` of the run's steps put it and the terminal's
words are what they made them, or `k` went through the run's last
state, the terminal's words the run's last. -/
theorem section_spec {s t : Sys n} (h : Reach progA (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 34) (ht : Reach progA s t) :
    ∃ m g' c', m ≤ SECT + 2 ∧ frun bounds progA m s.g (s.cpu k) = some (g', c') ∧ c'.pc = 383 ∧
      SectPost s.g (s.cpu k).l g' c'.l ∧
      ((∃ i gi, i ≤ m ∧ frun bounds progA i s.g (s.cpu k) = some (gi, t.cpu k) ∧
          AgreeOff DW gi t.g) ∨
       (∃ u, Reach progA s u ∧ Reach progA u t ∧ u.cpu k = c' ∧ AgreeOff DW g' u.g)) := by
  have hg := enter_good h k (Or.inl hp)
  obtain ⟨m, g', c', hm, hr, hpc, hq⟩ :=
    run_spec (g := s.g) (idn := (s.cpu k).id) (l := (s.cpu k).l) hg
  have hc : (⟨34, (s.cpu k).id, (s.cpu k).l⟩ : Cpu) = s.cpu k := by
    rw [← hp]
  rw [hc] at hr
  exact ⟨m, g', c', hm, hr, hpc, hq,
    (follows (I := fun s => Inv s) closedA exit_stops (fun s j v hs => inv_step s j v hs)
      (fun s j hs hS hjk => inv_out hs hS hjk) (reach_inv h) (Or.inl (by rw [hp]; decide)) hr hpc
      ht).2⟩

/-- The holder's step is its run's first: the system does what the
function, alone, does. -/
theorem holder_step {s : Sys n} {k : Fin n} {r : Store × Cpu} (v : Nat)
    (hs : fstep bounds progA s.g (s.cpu k) = some r) :
    step progA s k v = { s with g := r.1, cpu := upd s.cpu k r.2 } :=
  fstep_step hs v

/-- info: 'Devices.Tty.Lock.section_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms section_run

/-- info: 'Devices.Tty.Lock.others_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms others_keep

/-- info: 'Devices.Tty.Lock.section_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms section_spec

end Devices.Tty.Lock

namespace Devices.Tty.Real
open Model Devices.Tty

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

end Devices.Tty.Real
