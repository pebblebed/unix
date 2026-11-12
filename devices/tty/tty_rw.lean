-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import devices.tty.ldisc_real
import devices.tty.ldisc_latch
import devices.tty.tty_io
import devices.tty.tty_lockF
import model.Wait

/-!
# devices/tty/tty_rw.lean

The terminal's entries for a byte and for a read, in one program:
`tty_input` (tty_io.lean's statement, unchanged) and `tty_read`, the
read's loop that was tty.c's (PLAN.md, the proof backlog, "The
terminal's line discipline", owed 1). tty_io_gen.lean prints both as
tty_io.c.

`ttyRead` is the function. A background reader is turned away by
proc's check before anything is taken. Then, for as long as the read
is not answered: the terminal's lock; on the first turn only, VMIN and
VTIME loaded into the call's own two locals (a read goes by the
settings of its first look, ldisc_latch.lean); VTIME's timer asked, in
raw mode with VTIME set; the discipline's call (`tty_ldisc_take`'s own
body, ldisc.lean's, and its result word, the caller's `rdo`); if it
answered, the release and the count; if the file is O_NONBLOCK, the
release and EAGAIN; else the sequence word read under the lock, the
release, and the wait on that word with the value read, after which a
signal's kick is ERESTARTSYS and anything else another turn. The test:
every CPU, forever, either is handed a byte and calls `tty_input` or
calls `tty_read` with a count. The lock is the adaptive lock's
specification, as in ldisc_lock.lean.

What is proved, of every state reached from zeroed memory
(`reach_inv`), for any number of CPUs:

* `mutex`: at most one CPU has the terminal in hand, that is, is in a
  call of the discipline or anywhere between an acquire's return and a
  release (`heldT`); `free_good`, `held_good`: with none there, and at
  every one of tty_read's and tty_input's own lines under the lock,
  the terminal is well formed.
* `input_run`, `take_run`: a CPU in a call, alone, reaches its end
  within INPUT_MAX + 2 or TAKE_MAX + 1 instructions, every index in
  its array, with the terminal well formed and its results the
  specification's (`Io.Res`; `ResT`: whether the read is answered and
  with how many bytes are `Spec.take`'s for the count asked and the
  two locals the first turn loaded, the terminal's settings with VMIN
  and VTIME replaced by them). The call's own text assigns none of the
  caller's locals (`closed2`, `K2`), so the model's one namespace and
  C's by-value arguments agree. No other CPU's step moves a word a
  call reads (`closed1`, `closed2`; `tbl_ok`: an instruction outside
  the calls writes the lock's words and the sequence word only).
  `run_spec1`, `run_spec2` are the same of the exact state at the
  entry (`InPost`, `TakePostL`).
* `wake_called`, `sig_sent`: tty_io.lean's two, of this program.
* `read_answered`: tty_read is at the release that returns the count
  only after a call that answered the read.

How. Mutual exclusion is by refinement onto the lock alone
(tty_lockF.lean, a flat program with one idle pc; `sim_ok`). The two
calls are closed regions, each the program cut at its end
(model/SeqRegion.lean), entered with the terminal well formed, their
runs ldisc_input.lean's and ldisc_latch.lean's triples. The hundred
and nine instructions outside them are not argued one by one: `tbl`
says of an instruction and each pc it can go to what the invariant
needs (what it writes; that with nothing in hand it goes to another
such pc or returns from an acquire, and with the lock in hand it stays
so, enters a call at its first instruction or has released; that the
locals a result is kept in are not assigned while the result is in
use), `tbl_ok` checks the program's text, and `step_out` is the one
argument. Three branches are read by name (`at_241`, `at_244`,
`at_346`). A function added to the test is a region, its rows of the
classification and a new run of the checks.

What the test covers. From zeroed memory the settings are raw with
VMIN and VTIME 0, and nothing in this program changes them (the
settings' path of tty_ioctl is the next function owed): every read
there is answered at once and no line is edited, so the theorems
above, read of `Reach progR (init N)`, are of those runs. They are
not of those settings: the invariant is inductive from any
well-formed terminal with the lock free (`inv_from`, `reach_from`),
and `run_spec1`, `run_spec2` are of any. The waits begin when the
settings can change.

What it does not say. No lost wakeup: that is ldisc_wait.lean's
theorem, of a program whose reader's and byte's paths are these
instructions in this order but which is not yet this program; the
statement for this one is owed, and is worth stating only once a
read here can wait (the sequence word is read at pc 357 and waited
on from 359). The wait and the wake are
the sleep queue's specification to a client, as there (`waitS`,
`Io.wakeS`). `proc_tty_check`, `tty_now_ticks`, `tty_vtime_left` and
`tty_wait_readers` are primitives (tty_io_prims.h;
arch/x86_64/INVARIANTS.md): to the model the check and the clock are
any value, the timer any `expired` and any ticks, written to its
caller's own locals, and what the timer computes is trusted
(PLAN.md, owed 4). The open file's O_NONBLOCK is a word nobody here
writes. `ResT` names a well-formed terminal and not the one the call
found: the exact state is `run_spec2`'s. The lock's real bodies and
x86-TSO are ldisc_real.lean's and ldisc_tso.lean's arguments, not
repeated for this program yet. Sequentially consistent; one thread per
CPU.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Devices.Tty.RW
open Model Model.Seq Devices.Tty Concurrency.Adaptive

/-- The terminal's sequence word, as the reader loads it under the
lock. -/
def seqR : Ref := Ref.scalar "seq"
/-- The open file's O_NONBLOCK: a flag's word is whether its bit is
set, as the settings' are (ldisc.lean, "Memory"). files/'s word. -/
def nbR : Ref := Ref.at "ffl" (.sym "O_NONBLOCK" 0o4000)

/-- `proc_tty_check(t, SIGTTIN)` to a caller: 0, or the error a
background reader is answered with (its group has been stopped). -/
def checkS : Stmt := .choose "r" (.lit (2 ^ 64))
/-- `tty_now_ticks()`: the clock VTIME is kept on. -/
def nowS : Stmt := .choose "start" (.lit (2 ^ 64))
/-- `tty_vtime_left(...)`, trusted: the ticks still to wait, whether
the timer has run out, and its own two words of state. -/
def vtimeS : Stmt := seqs
  [ .choose "expired" (.lit 2), .choose "ticks" (.lit (2 ^ 64)), .choose "seen" (.lit (2 ^ 64)),
    .choose "mark" (.lit (2 ^ 64)) ]
/-- The call of the discipline: `tty_ldisc_take`'s body, and its
result word, which is the caller's `rdo`. -/
def takeCall : Stmt := .seq take (.load "rdo" readyR)
/-- `tty_wait_readers(t, sq, ticks)` to a caller: the sleep queue's
wait on the sequence word (devices/tty/ldisc_wait.lean, `waitS`), and
its reason. -/
def waitS : Stmt := seqs
  [ .load "cur" seqR, .choose "to" (.lit 2),
    .«while» (.and (.eq (v "cur") (v "sq")) (.eq (v "to") (.lit 0)))
      (seqs [ .load "cur" seqR, .choose "to" (.lit 2) ]),
    .choose "w" (.lit 4) ]

/-- `tty_read(t, f, buf, n)`. -/
def ttyRead (acq rel : Stmt) : Stmt := .block (seqs
  [ .call "r = proc_tty_check(t, SIGTTIN)" checkS,
    .ite (nz "r") .ret .skip,
    .call "start = tty_now_ticks()" nowS,
    .assign "seen" (.lit 0), .assign "mark" (v "start"),
    .assign "vmin" (.lit 0), .assign "vtime" (.lit 0), .assign "first" (.lit 1),
    .«while» .tt (seqs
      [ .ghost (.assign "l" (.lit 1)),
        .call "adaptive_acquire(&t->lock)" acq,
        .ite (nz "first")
          (seqs [ .load "vmin" (ccAt "VMIN" 6), .load "vtime" (ccAt "VTIME" 5),
                  .assign "first" (.lit 0) ]) .skip,
        .assign "expired" (.lit 0), .assign "ticks" (.lit 0),
        .load "canon" (lflag "ICANON" 0o2),
        .ite (.and (z "canon") (nz "vtime"))
          (.call "ticks = tty_vtime_left(t, vmin, vtime, start, &seen, &mark, &expired)" vtimeS)
          .skip,
        .call "got = tty_ldisc_take(t, buf, n, expired, vmin, vtime, &rdo)" takeCall,
        .ite (nz "rdo")
          (seqs [ .call "adaptive_release(&t->lock)" rel, .assign "r" (v "got"), .ret ]) .skip,
        .load "nb" nbR,
        .ite (nz "nb")
          (seqs [ .call "adaptive_release(&t->lock)" rel,
                  .assign "r" (.sym "ERR(EAGAIN)" (2 ^ 64 - 11)), .ret ]) .skip,
        .load "sq" seqR,
        .call "adaptive_release(&t->lock)" rel,
        .call "w = tty_wait_readers(t, sq, ticks)" waitS,
        .ite (.eq (v "w") (.sym "SLEEPQ_INTR" 3))
          (seqs [ .assign "r" (.sym "ERR(ERESTARTSYS)" (2 ^ 64 - 512)), .ret ]) .skip ]) ])

/-- Every CPU, forever: a byte arrives, or a read of `n` is made. -/
def clientR (acq rel : Stmt) : Stmt :=
  .seq initCpu (.«while» .tt (seqs
    [ .choose "f" (.lit 2), .choose "n" (.lit (2 ^ 64)),
      .ite (.eq (v "f") (.lit 0))
        (.seq (.choose "c" (.lit 256)) (Io.ttyInput acq rel))
        (ttyRead acq rel) ]))

def progR : List Instr := compile (clientR Spec.absAcquire Spec.absRelease) 0

theorem progR_len : progR.length = 372 := by decide +kernel

/-! ## The lock: by refinement onto the lock alone -/

/-- The pc map onto tty_lockF.lean's program: holding nothing and not
asking is its pc 2, the acquires are its acquire, everything between
an acquire's return and a release is its release, and what follows a
release is its jump back. -/
def phi (p : Nat) : Nat :=
  if p ≤ 1 then p else if p ≤ 6 then 2 else if p ≤ 15 then p - 5 else if p ≤ 240 then 11
  else if p ≤ 247 then 12 else if p ≤ 258 then 2 else if p ≤ 267 then p - 257
  else if p ≤ 347 then 11 else if p ≤ 349 then 12 else if p ≤ 353 then 11
  else if p ≤ 355 then 12 else if p ≤ 358 then 11 else if p ≤ 370 then 12 else 2

def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "state" || w == "owner"
    keepL := fun x => x == "l" || x == "me" || x == "self" || x == "old"
    φ := phi }

theorem respects_ok : respects rmap LockF.progF = true := by decide +kernel
theorem sim_ok : simOK rmap progR LockF.progF = true := by decide +kernel

/-! ## The pcs -/

/-- The call of the discipline for a byte, and for a read. -/
def inR1 (p : Nat) : Bool := 16 ≤ p && p < 239
def inR2 (p : Nat) : Bool := 282 ≤ p && p < 346
/-- The lock held, outside the two calls: an acquire's return, the
foreground group's word and the releases, and tty_read's lines around
its call. -/
def holdP (p : Nat) : Bool :=
  p == 13 || p == 239 || p == 240 || p == 265 || (268 ≤ p && p ≤ 281) || p == 346 || p == 347 ||
    (350 ≤ p && p ≤ 353) || (356 ≤ p && p ≤ 358)
/-- The pcs at which the terminal is this CPU's. -/
def heldT (p : Nat) : Bool := holdP p || inR1 p || inR2 p

/-- The words CPUs outside the calls write. -/
def DW (x : String) : Bool := x == "current" || x == "state" || x == "owner" || x == "seq"
def K1 (x : String) : Bool := x == "l" || x == "self"
def K1b (x : String) : Bool := x == "l" || x == "self" || x == "c0"
def inR1b (p : Nat) : Bool := 17 ≤ p && p < 239
/-- What tty_read's call leaves alone: the lock's locals and the
caller's own, its arguments to the call among them. -/
def K2 (x : String) : Bool :=
  x == "l" || x == "self" || x == "n" || x == "vmin" || x == "vtime" || x == "expired" ||
    x == "first" || x == "ticks" || x == "start" || x == "seen" || x == "mark" || x == "r"

def progP1 : List Instr := progR.take 239
def progP2 : List Instr := progR.take 346

theorem closed1 : closed progP1 DW K1 inR1 239 = true := by decide +kernel
theorem closed1b : closed progP1 DW K1b inR1b 239 = true := by decide +kernel
theorem closed2 : closed progP2 DW K2 inR2 346 = true := by decide +kernel
theorem call1_emb : Emb progP1 17 (compileAt (.seq input (.load "sg" sigR)) 17 0) :=
  emb_of_eq (by decide +kernel)
theorem call1_len : (compileAt (.seq input (.load "sg" sigR)) 17 0).length = 222 := by
  decide +kernel
theorem call2_emb : Emb progP2 282 (compileAt takeCall 282 0) := emb_of_eq (by decide +kernel)
theorem call2_len : (compileAt takeCall 282 0).length = 64 := by decide +kernel
theorem at_16 : progP1[16]? = some (.assign "c0" (.var "c")) := by decide +kernel

/-- What an instruction outside the calls must be, by the pcs it can
go to: it writes only the lock's words and the sequence word; with
nothing in hand it goes to another such pc or returns from an acquire
with the lock; with the lock in hand it stays so, enters a call at
its first instruction, or has released; and it leaves alone the
locals a result is kept in while the result is in use. -/
def keeps (L : List String) (ins : Instr) : Bool :=
  match ins.def? with
  | some x => !L.contains x
  | none => true

def resL : List String := ["sg", "c0", "wake"]
def resTL : List String := ["rdo", "got", "n", "vmin", "vtime", "expired"]

def okNext (p q : Nat) : Bool :=
  if holdP p then holdP q || !heldT q || q == 16 || q == 282
  else !heldT q || q == 13 || q == 265

/-- Where an instruction at `p` can go: a `while (1)`'s test only on. -/
def succs (p : Nat) : Instr → List Nat
  | .br .tt _ => [p + 1]
  | ins => ins.nextPcs p

theorem exec_succs (g : Store) (c : Cpu) (v : Nat) (ins : Instr) :
    (execInstr g c v ins).2.pc ∈ succs c.pc ins := by
  cases ins with
  | br cnd t =>
    cases cnd with
    | tt => simp [execInstr, succs, Cond.eval]
    | _ => exact Wait.exec_pc_mem g c v _
  | _ => exact Wait.exec_pc_mem g c v _

def tbl (p : Nat) (ins : Instr) : Bool :=
  ins.plain && writesD DW (some ins) &&
  (succs p ins).all (fun q =>
    okNext p q &&
    (!(239 ≤ q && q ≤ 246) || (239 ≤ p && p ≤ 246 && keeps resL ins)) &&
    (!(346 ≤ q && q ≤ 349) || (346 ≤ p && p ≤ 349 && keeps resTL ins)) &&
    (!(q == 242) || p == 241) && (!(q == 245) || p == 244) && (!(q == 347) || p == 346))

theorem tbl_ok :
    (List.range 372).all (fun p => inR1 p || inR2 p ||
      (match progR[p]? with
       | some ins => tbl p ins
       | none => false)) = true := by decide +kernel

theorem at_241 : progR[241]? = some (.br (.ne (.var "wake") (.lit 0)) 244) := by decide +kernel
theorem at_244 : progR[244]? =
    some (.br (.and (.ne (.var "sg") (.lit 0)) (.ne (.var "pg") (.lit 0))) 247) := by
  decide +kernel
theorem at_346 : progR[346]? = some (.br (.ne (.var "rdo") (.lit 0)) 351) := by decide +kernel

/-- A CPU with the terminal in hand is, to the lock, its owner. -/
theorem phi_held_tbl :
    (List.range 372).all (fun p => !heldT p || phi p == 8 || phi p == 11) = true := by
  decide +kernel

theorem held_lt {p : Nat} (h : heldT p = true) : p < 372 := by
  simp only [heldT, holdP, inR1, inR2, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
    decide_eq_true_eq] at h
  omega

theorem phi_held {p : Nat} (h : heldT p = true) : phi p = 8 ∨ phi p = 11 := by
  have := (List.all_eq_true.1 phi_held_tbl) p (List.mem_range.2 (held_lt h))
  simpa [h] using this

/-! ## The calls' runs -/

variable {N : Nat}

theorem tw_apart : ∀ x, x ∈ Real.tw → DW x = false := by decide

theorem good_agree {g g2 : Store} (ha : AgreeOff DW g g2) (hg : Good g) : Good g2 :=
  Real.good_words (fun x hx => funext fun i => ha x i (tw_apart x hx)) hg

/-- Bounds on the calls' instructions. -/
def SECT1 : Nat := INPUT_MAX + 2
def SECT2 : Nat := TAKE_MAX + 1

theorem exit1 (g : Store) (c : Cpu) (hp : c.pc = 239) : fstep bounds progP1 g c = none :=
  fstep_cut g c hp
theorem exit2 (g : Store) (c : Cpu) (hp : c.pc = 346) : fstep bounds progP2 g c = none :=
  fstep_cut g c hp

/-- The byte's call entered: the run to its end, and what it leaves,
of the memory and the byte at the entry. -/
theorem run_spec1 {g : Store} {c : Cpu} (hp : c.pc = 16) (hg : Good g) :
    ∃ m g' c', m ≤ SECT1 ∧ frun bounds progP1 m g c = some (g', c') ∧ c'.pc = 239 ∧
      InPost (absTio g) (absSt g) (logOf g) (c.l "c") g' c'.l ∧ c'.l "sg" = g' "sigout" 0 ∧
      c'.l "c0" = c.l "c" := by
  obtain ⟨pc, idn, l⟩ := c
  simp only at hp
  subst hp
  have h2 : frun bounds progP1 1 g ⟨16, idn, l⟩ = some (g, ⟨17, idn, upd l "c0" (l "c")⟩) := by
    rw [frun_one (c := ⟨16, idn, l⟩) at_16 rfl]; rfl
  obtain ⟨g', l', m, hm, hr, hq, hsg⟩ :=
    (Io.call_tr (id := idn) (t := absTio g) (s := absSt g) (log := logOf g) (c0 := l "c")).flat
      17 0 call1_emb g (upd l "c0" (l "c")) ⟨hg, rfl, rfl, rfl, by simp [upd_apply]⟩
  rw [call1_len] at hr
  have hk := frun_keep closed1b exit1 (Or.inl (show inR1b 17 = true by decide)) hr
  refine ⟨1 + m, g', ⟨239, idn, l'⟩, by unfold SECT1; omega, frun_add h2 hr, rfl, hq, hsg, ?_⟩
  have := hk "c0" (by decide)
  simpa [upd_apply] using this

/-- The read's call, as a triple: `Spec.take` at the call's VMIN and
VTIME, and the result word in `rdo`. -/
theorem call2_tr {id : Nat} {t : Tio} {s : St} {log : List Nat} {n ex vm vt : Nat} :
    Tr bounds id (TAKE_MAX + 1) (TakePreL t s log n ex vm vt) takeCall
      (fun g l => TakePostL t s log n ex vm vt g l ∧ l "rdo" = g "readyout" 0) := by
  refine Tr.seq take_latched ?_
  intro g l h
  refine ⟨g, upd l "rdo" (g "readyout" 0), 1, ?_, Nat.le_refl _, ?_, by simp [upd_apply]⟩
  · exact Exec.load (by simp [readyR, Ref.scalar, inB, bounds])
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨h1, h2, h3, h4, by simpa [upd_apply] using h5, h6⟩

/-- The read's call entered: the run to its end, and what it leaves,
of the memory and the caller's arguments at the entry. -/
theorem run_spec2 {g : Store} {c : Cpu} (hp : c.pc = 282) (hg : Good g) :
    ∃ m g' c', m ≤ SECT2 ∧ frun bounds progP2 m g c = some (g', c') ∧ c'.pc = 346 ∧
      TakePostL (absTio g) (absSt g) (logOf g) (c.l "n") (c.l "expired") (c.l "vmin")
        (c.l "vtime") g' c'.l ∧
      c'.l "rdo" = g' "readyout" 0 ∧ ∀ x, K2 x = true → c'.l x = c.l x := by
  obtain ⟨pc, idn, l⟩ := c
  simp only at hp
  subst hp
  obtain ⟨g', l', m, hm, hr, hq, hrd⟩ :=
    (call2_tr (id := idn) (t := absTio g) (s := absSt g) (log := logOf g) (n := l "n")
      (ex := l "expired") (vm := l "vmin") (vt := l "vtime")).flat
      282 0 call2_emb g l ⟨hg, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [call2_len] at hr
  have hk := frun_keep closed2 exit2 (Or.inl (show inR2 282 = true by decide)) hr
  exact ⟨m, g', ⟨346, idn, l'⟩, by unfold SECT2; omega, hr, rfl, hq, hrd, hk⟩

/-- What tty_read holds after its call: whether the read is answered,
and with how many bytes, are the specification's for the count asked
and the VMIN and VTIME of the call, of some well-formed terminal. -/
def ResT (l : Loc) : Prop :=
  ∃ (t : Tio) (s : St), WF t s ∧
    (l "rdo" != 0) =
      (Spec.take (t.read (l "vmin") (l "vtime")) s (l "n") (l "expired" != 0)).2.2 ∧
    l "got" = (Spec.take (t.read (l "vmin") (l "vtime")) s (l "n") (l "expired" != 0)).2.1.length

theorem ResT.congr {l l' : Loc} (h : ResT l) (e : ∀ x, x ∈ resTL → l' x = l x) : ResT l' := by
  obtain ⟨t, s, hw, e1, e2⟩ := h
  refine ⟨t, s, hw, ?_, ?_⟩
  · rw [e "rdo" (by decide), e "vmin" (by decide), e "vtime" (by decide), e "n" (by decide),
      e "expired" (by decide)]; exact e1
  · rw [e "got" (by decide), e "vmin" (by decide), e "vtime" (by decide), e "n" (by decide),
      e "expired" (by decide)]; exact e2

theorem Res.congr' {l l' : Loc} (h : Io.Res l) (e : ∀ x, x ∈ resL → l' x = l x) : Io.Res l' :=
  h.congr (e "sg" (by decide)) (e "c0" (by decide)) (e "wake" (by decide))

/-- From here this CPU, alone, reaches the call's end `e` within the
bound, the terminal well formed there and its results `Post`. -/
def RunTo (e B : Nat) (Post : Loc → Prop) (g : Store) (c : Cpu) : Prop :=
  ∃ m g' c', m ≤ B ∧ frun bounds (progR.take e) m g c = some (g', c') ∧ c'.pc = e ∧ Good g' ∧
    Post c'.l

theorem RunTo.congr {e B : Nat} {Post : Loc → Prop} {K : String → Bool} {inS : Nat → Bool}
    (hc : closed (progR.take e) DW K inS e = true) {g g2 : Store} {c : Cpu}
    (hp : inS c.pc = true) (ha : AgreeOff DW g g2) (h : RunTo e B Post g c) :
    RunTo e B Post g2 c := by
  obtain ⟨m, g', c', hm, hr, hpc, hg, hres⟩ := h
  obtain ⟨g2', hr2, ha'⟩ := frun_congr hc (fun g c hp => fstep_cut g c hp) (Or.inl hp) ha hr
  exact ⟨m, g2', c', hm, hr2, hpc, good_agree ha' hg, hres⟩

/-- The holder's step is its run's first, and what is left of the run
is the run from where the step leaves it. -/
theorem RunTo.next {e B : Nat} {Post : Loc → Prop} {K : String → Bool} {inS : Nat → Bool}
    (hc : closed (progR.take e) DW K inS e = true) (hne : inS e = false) {g : Store} {c : Cpu}
    (hp : inS c.pc = true) (h : RunTo e B Post g c) :
    ∃ r, fstep bounds progR g c = some r ∧
      ((inS r.2.pc = true ∧ RunTo e B Post r.1 r.2) ∨ (r.2.pc = e ∧ Good r.1 ∧ Post r.2.l)) := by
  obtain ⟨m, g1, c1, hm, hr, hpc, hg, hres⟩ := h
  cases m with
  | zero =>
    simp only [frun, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨_, rfl⟩ := hr
    rw [hpc, hne] at hp; cases hp
  | succ m =>
    obtain ⟨r1, hs1, hr1⟩ := frun_succ hr
    obtain ⟨hpc1, _, _, _⟩ := fstep_reg hc hp hs1
    refine ⟨r1, fstep_take hs1, ?_⟩
    rcases hpc1 with h1 | h1
    · exact Or.inl ⟨h1, m, g1, c1, by omega, hr1, hpc, hg, hres⟩
    · right
      have e' := frun_exit (fun g c hp => fstep_cut g c hp) h1 hr1
      simp only [Prod.mk.injEq] at e'
      refine ⟨h1, ?_, ?_⟩
      · rw [← e'.1]; exact hg
      · rw [← e'.2]; exact hres

theorem run_enter1 {g : Store} {c : Cpu} (hp : c.pc = 16) (hg : Good g) :
    RunTo 239 SECT1 Io.Res g c := by
  obtain ⟨m, g', c', hm, hr, hpc, hq, hsg, hc0⟩ := run_spec1 hp hg
  obtain ⟨hgd, _, _, _, hwk, hsig⟩ := hq
  exact ⟨m, g', c', hm, hr, hpc, hgd, absTio g, absSt g, hg.wf,
    by rw [hsg, hsig, hc0], by rw [hwk, hc0]⟩

theorem run_enter2 {g : Store} {c : Cpu} (hp : c.pc = 282) (hg : Good g) :
    RunTo 346 SECT2 ResT g c := by
  obtain ⟨m, g', c', hm, hr, hpc, hq, hrd, hk⟩ := run_spec2 hp hg
  obtain ⟨hgd, _, _, _, hbytes, hready⟩ := hq
  refine ⟨m, g', c', hm, hr, hpc, hgd, absTio g, absSt g, hg.wf, ?_, ?_⟩
  · rw [hrd, hk "vmin" (by decide), hk "vtime" (by decide), hk "n" (by decide),
      hk "expired" (by decide)]; exact hready
  · rw [hk "vmin" (by decide), hk "vtime" (by decide), hk "n" (by decide),
      hk "expired" (by decide), ← hbytes]; simp

/-! ## The invariant -/

structure InvR (s : Sys N) : Prop where
  abs : ∃ s', Reach LockF.progF (init N) s' ∧ rmap.absS s = rmap.projS s'
  good : (∀ k : Fin N, heldT (s.cpu k).pc = false) → Good s.g
  hold : ∀ k : Fin N, holdP (s.cpu k).pc = true → Good s.g
  run1 : ∀ k : Fin N, inR1 (s.cpu k).pc = true → RunTo 239 SECT1 Io.Res s.g (s.cpu k)
  run2 : ∀ k : Fin N, inR2 (s.cpu k).pc = true → RunTo 346 SECT2 ResT s.g (s.cpu k)
  res : ∀ k : Fin N, 239 ≤ (s.cpu k).pc → (s.cpu k).pc ≤ 246 → Io.Res (s.cpu k).l
  rest : ∀ k : Fin N, 346 ≤ (s.cpu k).pc → (s.cpu k).pc ≤ 349 → ResT (s.cpu k).l
  br1 : ∀ k : Fin N, (s.cpu k).pc = 242 → (s.cpu k).l "wake" ≠ 0
  br2 : ∀ k : Fin N, (s.cpu k).pc = 245 → (s.cpu k).l "sg" ≠ 0 ∧ (s.cpu k).l "pg" ≠ 0
  brt : ∀ k : Fin N, (s.cpu k).pc = 347 → (s.cpu k).l "rdo" ≠ 0

/-- A CPU with the terminal in hand has the lock. -/
theorem excl {s : Sys N} (ha : ∃ s', Reach LockF.progF (init N) s' ∧ rmap.absS s = rmap.projS s')
    {j k : Fin N} (hj : heldT (s.cpu j).pc = true) (hk : heldT (s.cpu k).pc = true) : j = k := by
  obtain ⟨s', hr', he⟩ := ha
  have own : ∀ c : Fin N, heldT (s.cpu c).pc = true → LockF.owns (s'.cpu c) := by
    intro c hc
    have hpc : phi (s.cpu c).pc = (s'.cpu c).pc := refines_pc rmap he c
    rcases phi_held hc with h | h
    · exact Or.inr (Or.inl (by rw [← hpc]; exact h))
    · exact Or.inr (Or.inr (by rw [← hpc]; exact h))
  exact LockF.owns_unique (LockF.reach_inv hr') (own j hj) (own k hk)

theorem not_held {s : Sys N} (ha : ∃ s', Reach LockF.progF (init N) s' ∧
    rmap.absS s = rmap.projS s') {j : Fin N} (hj : heldT (s.cpu j).pc = true)
    (k : Fin N) (hkj : k ≠ j) : heldT (s.cpu k).pc = false := by
  cases hc : heldT (s.cpu k).pc with
  | false => rfl
  | true => exact absurd (excl ha hc hj) hkj

/-- One CPU moves, to a pc and locals for which its own clauses hold;
memory changes at most in the words CPUs outside the calls write; no
other CPU is in a call unless this one holds nothing before and
after. -/
theorem InvR.move {s : Sys N} (h : InvR s) (j : Fin N) (g' : Store) (c' : Cpu)
    (habs : ∃ s'', Reach LockF.progF (init N) s'' ∧
      rmap.absS { s with g := g', cpu := upd s.cpu j c' } = rmap.projS s'')
    (hag : AgreeOff DW s.g g')
    (hG : heldT c'.pc = false → (∀ k : Fin N, k ≠ j → heldT (s.cpu k).pc = false) → Good s.g)
    (hH : holdP c'.pc = true → Good s.g)
    (h1 : inR1 c'.pc = true → RunTo 239 SECT1 Io.Res g' c')
    (h2 : inR2 c'.pc = true → RunTo 346 SECT2 ResT g' c')
    (hres : 239 ≤ c'.pc → c'.pc ≤ 246 → Io.Res c'.l)
    (hrest : 346 ≤ c'.pc → c'.pc ≤ 349 → ResT c'.l)
    (hb1 : c'.pc = 242 → c'.l "wake" ≠ 0)
    (hb2 : c'.pc = 245 → c'.l "sg" ≠ 0 ∧ c'.l "pg" ≠ 0)
    (hbt : c'.pc = 347 → c'.l "rdo" ≠ 0) :
    InvR { s with g := g', cpu := upd s.cpu j c' } := by
  refine ⟨habs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hq
    have hjq : heldT c'.pc = false := by have := hq j; simpa [upd_apply] using this
    refine good_agree hag (hG hjq (fun k hkj => ?_))
    have := hq k; simpa [upd_apply, hkj] using this
  · intro k (hk : holdP (upd s.cpu j c' k).pc = true)
    show Good g'
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at hk; exact good_agree hag (hH hk)
    · simp only [upd_apply, hkj, ite_false] at hk; exact good_agree hag (h.hold k hk)
  · intro k (hk : inR1 (upd s.cpu j c' k).pc = true)
    show RunTo 239 SECT1 Io.Res g' (upd s.cpu j c' k)
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at hk ⊢; exact h1 hk
    · simp only [upd_apply, hkj, ite_false] at hk ⊢
      exact (h.run1 k hk).congr closed1 hk hag
  · intro k (hk : inR2 (upd s.cpu j c' k).pc = true)
    show RunTo 346 SECT2 ResT g' (upd s.cpu j c' k)
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at hk ⊢; exact h2 hk
    · simp only [upd_apply, hkj, ite_false] at hk ⊢
      exact (h.run2 k hk).congr closed2 hk hag
  · intro k (ha : 239 ≤ (upd s.cpu j c' k).pc) (hb : (upd s.cpu j c' k).pc ≤ 246)
    show Io.Res (upd s.cpu j c' k).l
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at ha hb ⊢; exact hres ha hb
    · simp only [upd_apply, hkj, ite_false] at ha hb ⊢; exact h.res k ha hb
  · intro k (ha : 346 ≤ (upd s.cpu j c' k).pc) (hb : (upd s.cpu j c' k).pc ≤ 349)
    show ResT (upd s.cpu j c' k).l
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at ha hb ⊢; exact hrest ha hb
    · simp only [upd_apply, hkj, ite_false] at ha hb ⊢; exact h.rest k ha hb
  · intro k (ha : (upd s.cpu j c' k).pc = 242)
    show (upd s.cpu j c' k).l "wake" ≠ 0
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at ha ⊢; exact hb1 ha
    · simp only [upd_apply, hkj, ite_false] at ha ⊢; exact h.br1 k ha
  · intro k (ha : (upd s.cpu j c' k).pc = 245)
    show (upd s.cpu j c' k).l "sg" ≠ 0 ∧ (upd s.cpu j c' k).l "pg" ≠ 0
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at ha ⊢; exact hb2 ha
    · simp only [upd_apply, hkj, ite_false] at ha ⊢; exact h.br2 k ha
  · intro k (ha : (upd s.cpu j c' k).pc = 347)
    show (upd s.cpu j c' k).l "rdo" ≠ 0
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at ha ⊢; exact hbt ha
    · simp only [upd_apply, hkj, ite_false] at ha ⊢; exact h.brt k ha

/-! ## Every step keeps it -/

theorem inR1_iff {p : Nat} : inR1 p = true ↔ 16 ≤ p ∧ p < 239 := by simp [inR1]
theorem inR2_iff {p : Nat} : inR2 p = true ↔ 282 ≤ p ∧ p < 346 := by simp [inR2]
theorem holdP_iff {p : Nat} : holdP p = true ↔
    (p = 13 ∨ p = 239 ∨ p = 240 ∨ p = 265 ∨ (268 ≤ p ∧ p ≤ 281) ∨ p = 346 ∨ p = 347 ∨
      (350 ≤ p ∧ p ≤ 353) ∨ (356 ≤ p ∧ p ≤ 358)) := by
  simp [holdP, or_assoc]
theorem heldT_iff {p : Nat} : heldT p = true ↔ (holdP p = true ∨ inR1 p = true ∨ inR2 p = true) := by
  simp [heldT, or_assoc]

/-- A step of the holder inside a call. -/
theorem step_region {s : Sys N} (h : InvR s) (j : Fin N) (v : Nat) {e B : Nat}
    {Post : Loc → Prop} {K : String → Bool} {inS : Nat → Bool}
    (habs : ∃ s'', Reach LockF.progF (init N) s'' ∧
      rmap.absS (step progR s j v) = rmap.projS s'')
    (hc : closed (progR.take e) DW K inS e = true) (hne : inS e = false)
    (hS : inS (s.cpu j).pc = true) (hrun : RunTo e B Post s.g (s.cpu j))
    (hheld : heldT (s.cpu j).pc = true)
    (hin : ∀ q, inS q = true → heldT q = true ∧ holdP q = false ∧ ¬ (239 ≤ q ∧ q ≤ 246) ∧
      ¬ (346 ≤ q ∧ q ≤ 349))
    (he : holdP e = true ∧ e ≠ 242 ∧ e ≠ 245 ∧ e ≠ 347 ∧ inR1 e = false ∧ inR2 e = false)
    (hin1 : ∀ c, inS c.pc = true → inR1 c.pc = true → ∀ g, RunTo e B Post g c →
      RunTo 239 SECT1 Io.Res g c)
    (hin2 : ∀ c, inS c.pc = true → inR2 c.pc = true → ∀ g, RunTo e B Post g c →
      RunTo 346 SECT2 ResT g c)
    (hpost1 : ∀ l, 239 ≤ e → e ≤ 246 → Post l → Io.Res l)
    (hpost2 : ∀ l, 346 ≤ e → e ≤ 349 → Post l → ResT l) :
    InvR (step progR s j v) := by
  obtain ⟨r1, hs1, hnext⟩ := hrun.next hc hne hS
  rw [fstep_step hs1 v] at habs ⊢
  have hoth : ∀ k : Fin N, k ≠ j → heldT (s.cpu k).pc = false := by
    intro k hkj
    cases hck : heldT (s.cpu k).pc with
    | false => rfl
    | true =>
      refine absurd (excl habs (j := k) (k := j) ?_ ?_) hkj
      · show heldT (upd s.cpu j r1.2 k).pc = true
        simpa [upd_apply, hkj] using hck
      · show heldT (upd s.cpu j r1.2 j).pc = true
        simp only [upd_apply, ite_true]
        rcases hnext with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hin _ h1).1
        · rw [h1]; exact heldT_iff.2 (Or.inl he.1)
  have hothF : ∀ k : Fin N, k ≠ j → ∀ P : Prop, heldT (s.cpu k).pc = true → P := by
    intro k hkj P hk; rw [hoth k hkj] at hk; cases hk
  refine ⟨habs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hq
    have := hq j
    simp only [upd_apply, ite_true] at this
    rcases hnext with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [(hin _ h1).1] at this; cases this
    · rw [h1, heldT_iff.2 (Or.inl he.1)] at this; cases this
  · intro k (hk : holdP (upd s.cpu j r1.2 k).pc = true)
    show Good r1.1
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at hk
      rcases hnext with ⟨h1, _⟩ | ⟨_, hg, _⟩
      · rw [(hin _ h1).2.1] at hk; cases hk
      · exact hg
    · simp only [upd_apply, hkj, ite_false] at hk
      exact hothF k hkj _ (heldT_iff.2 (Or.inl hk))
  · intro k (hk : inR1 (upd s.cpu j r1.2 k).pc = true)
    show RunTo 239 SECT1 Io.Res r1.1 (upd s.cpu j r1.2 k)
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at hk ⊢
      rcases hnext with ⟨h1, hr⟩ | ⟨h1, _⟩
      · exact hin1 _ h1 hk _ hr
      · rw [h1, he.2.2.2.2.1] at hk; cases hk
    · simp only [upd_apply, hkj, ite_false] at hk
      exact hothF k hkj _ (heldT_iff.2 (Or.inr (Or.inl hk)))
  · intro k (hk : inR2 (upd s.cpu j r1.2 k).pc = true)
    show RunTo 346 SECT2 ResT r1.1 (upd s.cpu j r1.2 k)
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at hk ⊢
      rcases hnext with ⟨h1, hr⟩ | ⟨h1, _⟩
      · exact hin2 _ h1 hk _ hr
      · rw [h1, he.2.2.2.2.2] at hk; cases hk
    · simp only [upd_apply, hkj, ite_false] at hk
      exact hothF k hkj _ (heldT_iff.2 (Or.inr (Or.inr hk)))
  · intro k (ha : 239 ≤ (upd s.cpu j r1.2 k).pc) (hb : (upd s.cpu j r1.2 k).pc ≤ 246)
    show Io.Res (upd s.cpu j r1.2 k).l
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at ha hb ⊢
      rcases hnext with ⟨h1, _⟩ | ⟨h1, _, hp⟩
      · exact absurd ⟨ha, hb⟩ (hin _ h1).2.2.1
      · rw [h1] at ha hb; exact hpost1 _ ha hb hp
    · simp only [upd_apply, hkj, ite_false] at ha hb ⊢; exact h.res k ha hb
  · intro k (ha : 346 ≤ (upd s.cpu j r1.2 k).pc) (hb : (upd s.cpu j r1.2 k).pc ≤ 349)
    show ResT (upd s.cpu j r1.2 k).l
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at ha hb ⊢
      rcases hnext with ⟨h1, _⟩ | ⟨h1, _, hp⟩
      · exact absurd ⟨ha, hb⟩ (hin _ h1).2.2.2
      · rw [h1] at ha hb; exact hpost2 _ ha hb hp
    · simp only [upd_apply, hkj, ite_false] at ha hb ⊢; exact h.rest k ha hb
  · intro k (ha : (upd s.cpu j r1.2 k).pc = 242)
    show (upd s.cpu j r1.2 k).l "wake" ≠ 0
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at ha
      rcases hnext with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd ⟨by omega, by omega⟩ (hin _ h1).2.2.1
      · exact absurd (h1.symm.trans ha) he.2.1
    · simp only [upd_apply, hkj, ite_false] at ha ⊢; exact h.br1 k ha
  · intro k (ha : (upd s.cpu j r1.2 k).pc = 245)
    show (upd s.cpu j r1.2 k).l "sg" ≠ 0 ∧ (upd s.cpu j r1.2 k).l "pg" ≠ 0
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at ha
      rcases hnext with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd ⟨by omega, by omega⟩ (hin _ h1).2.2.1
      · exact absurd (h1.symm.trans ha) he.2.2.1
    · simp only [upd_apply, hkj, ite_false] at ha ⊢; exact h.br2 k ha
  · intro k (ha : (upd s.cpu j r1.2 k).pc = 347)
    show (upd s.cpu j r1.2 k).l "rdo" ≠ 0
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at ha
      rcases hnext with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd ⟨by omega, by omega⟩ (hin _ h1).2.2.2
      · exact absurd (h1.symm.trans ha) he.2.2.2.1
    · simp only [upd_apply, hkj, ite_false] at ha ⊢; exact h.brt k ha

theorem inv_init : InvR (init N) :=
  ⟨Reach_refines rmap respects_ok sim_ok (by decide) Reach.refl,
    fun _ => Lock.good_zero,
    fun k h => by simp [init, holdP] at h,
    fun k h => by simp [init, inR1] at h, fun k h => by simp [init, inR2] at h,
    fun k h => by simp [init] at h, fun k h => by simp [init] at h,
    fun k h => by simp [init] at h, fun k h => by simp [init] at h,
    fun k h => by simp [init] at h⟩

theorem tbl_at {p : Nat} (hlt : p < 372) (h1 : inR1 p = false) (h2 : inR2 p = false) :
    ∃ ins, progR[p]? = some ins ∧ tbl p ins = true := by
  have := (List.all_eq_true.1 tbl_ok) p (List.mem_range.2 hlt)
  rw [h1, h2] at this
  cases hi : progR[p]? with
  | none => rw [hi] at this; simp at this
  | some ins => rw [hi] at this; exact ⟨ins, rfl, by simpa using this⟩

theorem keeps_def {L : List String} {ins : Instr} (h : keeps L ins = true) {x : String}
    (hx : x ∈ L) : ins.def? ≠ some x := by
  unfold keeps at h
  intro e
  rw [e] at h
  simp at h
  exact h hx

theorem imp_of_bor {a b : Bool} (h : (!a || b) = true) (ha : a = true) : b = true := by
  cases a <;> simp_all

/-- A branch that went on found its condition true, and assigned
nothing. -/
theorem br_on (g : Store) (c : Cpu) (v : Nat) (cnd : Cond) (t : Nat)
    (h : (execInstr g c v (.br cnd t)).2.pc = c.pc + 1) (ht : t ≠ c.pc + 1) :
    cnd.eval c = true ∧ (execInstr g c v (.br cnd t)).2.l = c.l := by
  refine ⟨?_, rfl⟩
  simp only [execInstr] at h
  cases hc : cnd.eval c with
  | true => rfl
  | false => rw [hc] at h; simp at h; exact absurd h ht

/-- A step outside the calls, by what the table says of its
instruction. -/
theorem step_out {s : Sys N} (h : InvR s) (j : Fin N) (v : Nat)
    (habs : ∃ s'', Reach LockF.progF (init N) s'' ∧
      rmap.absS (step progR s j v) = rmap.projS s'')
    (hlt : (s.cpu j).pc < 372) (hn1 : inR1 (s.cpu j).pc = false)
    (hn2 : inR2 (s.cpu j).pc = false) : InvR (step progR s j v) := by
  obtain ⟨ins, hi, ht⟩ := tbl_at hlt hn1 hn2
  simp only [tbl, Bool.and_eq_true, List.all_eq_true] at ht
  obtain ⟨⟨hplain, hw⟩, hnx⟩ := ht
  have hag0 : AgreeOff DW s.g (step progR s j v).g := step_writesD v (by rw [hi]; exact hw)
  rw [step_plain hi hplain] at habs hag0 ⊢
  have hq := hnx _ (exec_succs s.g (s.cpu j) v ins)
  have hkeep : ∀ {L : List String}, keeps L ins = true → ∀ x, x ∈ L →
      (execInstr s.g (s.cpu j) v ins).2.l x = (s.cpu j).l x :=
    fun hk x hx => Wait.exec_keeps s.g (s.cpu j) v (keeps_def hk hx)
  have hbr : ∀ {p : Nat} {cnd : Cond} {t : Nat}, (s.cpu j).pc = p →
      progR[p]? = some (.br cnd t) → (execInstr s.g (s.cpu j) v ins).2.pc = p + 1 → t ≠ p + 1 →
      cnd.eval (s.cpu j) = true ∧ (execInstr s.g (s.cpu j) v ins).2.l = (s.cpu j).l := by
    intro p cnd t hp hat hpc htn
    rw [hp, hat] at hi
    have e : ins = .br cnd t := (Option.some.inj hi).symm
    subst e
    exact br_on s.g (s.cpu j) v cnd t (by rw [hpc, hp]) (by rw [hp]; exact htn)
  generalize execInstr s.g (s.cpu j) v ins = r at habs hag0 hq hkeep hbr ⊢
  obtain ⟨⟨⟨⟨⟨hok, hres⟩, hrest⟩, hb1⟩, hb2⟩, hbt⟩ := hq
  have hnh : holdP (s.cpu j).pc = false → heldT (s.cpu j).pc = false := by
    intro hh; simp [heldT, hh, hn1, hn2]
  -- the terminal is well formed whenever this CPU has it, or nobody has
  have hGood : (holdP (s.cpu j).pc = true ∨
      ∀ k : Fin N, k ≠ j → heldT (s.cpu k).pc = false) → Good s.g := by
    intro hh
    cases hp : holdP (s.cpu j).pc with
    | true => exact h.hold j hp
    | false =>
      rcases hh with hh | hh
      · rw [hp] at hh; cases hh
      · exact h.good (fun k => by
          by_cases hkj : k = j
          · subst hkj; exact hnh hp
          · exact hh k hkj)
  have hoth : heldT r.2.pc = true → ∀ k : Fin N, k ≠ j → heldT (s.cpu k).pc = false := by
    intro hr k hkj
    cases hck : heldT (s.cpu k).pc with
    | false => rfl
    | true =>
      refine absurd (excl habs (j := k) (k := j) ?_ ?_) hkj
      · show heldT (upd s.cpu j r.2 k).pc = true
        simpa [upd_apply, hkj] using hck
      · show heldT (upd s.cpu j r.2 j).pc = true
        simpa [upd_apply] using hr
  refine InvR.move h j r.1 r.2 habs hag0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ ho; exact hGood (Or.inr ho)
  · intro hr; exact hGood (Or.inr (hoth (heldT_iff.2 (Or.inl hr))))
  · intro hr
    have hr' := inR1_iff.1 hr
    cases hp : holdP (s.cpu j).pc with
    | true =>
      simp only [okNext, hp, ite_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
      rcases hok with ((hq | hq) | hq) | hq
      · have := holdP_iff.1 hq; omega
      · rw [heldT_iff.2 (Or.inr (Or.inl hr))] at hq; cases hq
      · exact run_enter1 hq (good_agree hag0 (h.hold j hp))
      · omega
    | false =>
      simp only [okNext, hp, Bool.false_eq_true, ite_false, Bool.or_eq_true, Bool.not_eq_true',
        beq_iff_eq] at hok
      rcases hok with (hq | hq) | hq
      · rw [heldT_iff.2 (Or.inr (Or.inl hr))] at hq; cases hq
      · omega
      · omega
  · intro hr
    have hr' := inR2_iff.1 hr
    cases hp : holdP (s.cpu j).pc with
    | true =>
      simp only [okNext, hp, ite_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
      rcases hok with ((hq | hq) | hq) | hq
      · have := holdP_iff.1 hq; omega
      · rw [heldT_iff.2 (Or.inr (Or.inr hr))] at hq; cases hq
      · omega
      · exact run_enter2 hq (good_agree hag0 (h.hold j hp))
    | false =>
      simp only [okNext, hp, Bool.false_eq_true, ite_false, Bool.or_eq_true, Bool.not_eq_true',
        beq_iff_eq] at hok
      rcases hok with (hq | hq) | hq
      · rw [heldT_iff.2 (Or.inr (Or.inr hr))] at hq; cases hq
      · omega
      · omega
  · intro ha hb
    have := imp_of_bor hres (by simp; omega)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact Res.congr' (h.res j this.1.1 this.1.2) (hkeep this.2)
  · intro ha hb
    have := imp_of_bor hrest (by simp; omega)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ResT.congr (h.rest j this.1.1 this.1.2) (hkeep this.2)
  · intro ha
    have hp : (s.cpu j).pc = 241 := by simpa using imp_of_bor hb1 (by simp [ha])
    obtain ⟨hc, hl⟩ := hbr hp at_241 ha (by decide)
    rw [hl]
    simpa [Cond.eval, Expr.eval] using hc
  · intro ha
    have hp : (s.cpu j).pc = 244 := by simpa using imp_of_bor hb2 (by simp [ha])
    obtain ⟨hc, hl⟩ := hbr hp at_244 ha (by decide)
    rw [hl]
    simpa [Cond.eval, Expr.eval] using hc
  · intro ha
    have hp : (s.cpu j).pc = 346 := by simpa using imp_of_bor hbt (by simp [ha])
    obtain ⟨hc, hl⟩ := hbr hp at_346 ha (by decide)
    rw [hl]
    simpa [Cond.eval, Expr.eval] using hc

theorem inv_step (s : Sys N) (j : Fin N) (v : Nat) (h : InvR s) : InvR (step progR s j v) := by
  obtain ⟨s', hr', he⟩ := h.abs
  have habs : ∃ s'', Reach LockF.progF (init N) s'' ∧
      rmap.absS (step progR s j v) = rmap.projS s'' := by
    rcases sim_step rmap sim_ok s j v with hs | hm
    · exact ⟨s', hr', hs.trans he⟩
    · exact ⟨step LockF.progF s' j v, Reach.next j v hr', by
        rw [hm, he]; exact (projS_step rmap respects_ok s' j v).symm⟩
  cases h1 : inR1 (s.cpu j).pc with
  | true =>
    refine step_region h j v habs closed1 (by decide) h1 (h.run1 j h1)
      (heldT_iff.2 (Or.inr (Or.inl h1))) ?_ (by decide) (fun _ _ _ _ hr => hr) ?_
      (fun _ _ _ hp => hp) (fun _ ha _ _ => absurd ha (by decide))
    · intro q hq
      have := inR1_iff.1 hq
      exact ⟨heldT_iff.2 (Or.inr (Or.inl hq)), by simp [holdP]; omega, by omega, by omega⟩
    · intro c hc hc2
      have := inR1_iff.1 hc; have := inR2_iff.1 hc2; omega
  | false =>
    cases h2 : inR2 (s.cpu j).pc with
    | true =>
      refine step_region h j v habs closed2 (by decide) h2 (h.run2 j h2)
        (heldT_iff.2 (Or.inr (Or.inr h2))) ?_ (by decide) ?_ (fun _ _ _ _ hr => hr)
        (fun _ _ hb _ => absurd hb (by decide)) (fun _ _ _ hp => hp)
      · intro q hq
        have := inR2_iff.1 hq
        exact ⟨heldT_iff.2 (Or.inr (Or.inr hq)), by simp [holdP]; omega, by omega, by omega⟩
      · intro c hc hc1
        have := inR2_iff.1 hc; have := inR1_iff.1 hc1; omega
    | false =>
      by_cases hlt : (s.cpu j).pc < 372
      · exact step_out h j v habs hlt h1 h2
      · have hnone : progR[(s.cpu j).pc]? = none :=
          List.getElem?_eq_none (by rw [progR_len]; omega)
        simp only [step, hnone]; exact h

/-! ## The theorems -/

theorem reach_inv {s : Sys N} (h : Reach progR (init N) s) : InvR s :=
  Reach.inv inv_init (fun s k v hs => inv_step s k v hs) h

/-- The invariant holds as well at a start with any well-formed
terminal in memory, the lock free: nothing here is of the zeroed
settings alone. -/
theorem inv_from {g : Store} (hg : Good g) (h0 : ∀ x i, rmap.keepW x = true → g x i = 0) :
    InvR ({ init N with g := g } : Sys N) := by
  refine ⟨⟨init N, Reach.refl, Sys.ext' ?_ rfl rfl⟩, fun _ => hg,
    fun k h => by simp [init, holdP] at h,
    fun k h => by simp [init, inR1] at h, fun k h => by simp [init, inR2] at h,
    fun k h => by simp [init] at h, fun k h => by simp [init] at h,
    fun k h => by simp [init] at h, fun k h => by simp [init] at h,
    fun k h => by simp [init] at h⟩
  funext w i
  show rmap.store g w i = rmap.store (init N).g w i
  unfold RMap.store
  by_cases h : rmap.keepW w = true
  · simp [h, h0 w i h, init]
  · simp [h]

/-- And from any state it holds in, in every state reached. -/
theorem reach_from {s0 s : Sys N} (h0 : InvR s0) (h : Reach progR s0 s) : InvR s :=
  Reach.inv h0 (fun s k v hs => inv_step s k v hs) h

/-- At most one CPU has the terminal in hand: is in a call of the
discipline or anywhere between an acquire's return and a release. -/
theorem mutex {s : Sys N} (h : Reach progR (init N) s) {j k : Fin N}
    (hj : heldT (s.cpu j).pc = true) (hk : heldT (s.cpu k).pc = true) : j = k :=
  excl (reach_inv h).abs hj hk

/-- With the terminal in no CPU's hand it is well formed. -/
theorem free_good {s : Sys N} (h : Reach progR (init N) s)
    (hq : ∀ k : Fin N, heldT (s.cpu k).pc = false) : Good s.g :=
  (reach_inv h).good hq

/-- And whenever a CPU holds the lock outside the calls: tty_read's
own lines under the lock see a well-formed terminal. -/
theorem held_good {s : Sys N} (h : Reach progR (init N) s) (k : Fin N)
    (hk : holdP (s.cpu k).pc = true) : Good s.g :=
  (reach_inv h).hold k hk

/-- A CPU in the byte's call, run alone from where it is, reaches the
call's end within the bound, every index in its array, the terminal
well formed there, holding the specification's signal and wake for
the byte it passed. -/
theorem input_run {s : Sys N} (h : Reach progR (init N) s) (k : Fin N)
    (hS : inR1 (s.cpu k).pc = true) :
    ∃ m g' c', m ≤ SECT1 ∧ frun bounds progP1 m s.g (s.cpu k) = some (g', c') ∧ c'.pc = 239 ∧
      Good g' ∧ Io.Res c'.l :=
  (reach_inv h).run1 k hS

/-- A CPU in the read's call, likewise: it reaches the call's end
holding the specification's answer and count for the count asked and
the VMIN and VTIME of its call. -/
theorem take_run {s : Sys N} (h : Reach progR (init N) s) (k : Fin N)
    (hS : inR2 (s.cpu k).pc = true) :
    ∃ m g' c', m ≤ SECT2 ∧ frun bounds progP2 m s.g (s.cpu k) = some (g', c') ∧ c'.pc = 346 ∧
      Good g' ∧ ResT c'.l :=
  (reach_inv h).run2 k hS

/-- `tty_wake_readers` is called only after a call that reported a
wake, which is the specification's for the byte. -/
theorem wake_called {s : Sys N} (h : Reach progR (init N) s) (k : Fin N)
    (hp : (s.cpu k).pc = 242) : (s.cpu k).l "wake" ≠ 0 ∧ Io.Res (s.cpu k).l :=
  ⟨(reach_inv h).br1 k hp, (reach_inv h).res k (by omega) (by omega)⟩

/-- `proc_send_pgrp(pg, sg)` is called only with a signal the call
reported, the specification's for the byte, and a foreground group
that was not 0 when read under the lock. -/
theorem sig_sent {s : Sys N} (h : Reach progR (init N) s) (k : Fin N)
    (hp : (s.cpu k).pc = 245) :
    (s.cpu k).l "sg" ≠ 0 ∧ (s.cpu k).l "pg" ≠ 0 ∧ Io.Res (s.cpu k).l :=
  ⟨((reach_inv h).br2 k hp).1, ((reach_inv h).br2 k hp).2,
    (reach_inv h).res k (by omega) (by omega)⟩

/-- tty_read releases the lock to return `got` only when the call
answered the read, and the answer and `got` are the specification's. -/
theorem read_answered {s : Sys N} (h : Reach progR (init N) s) (k : Fin N)
    (hp : (s.cpu k).pc = 347) : (s.cpu k).l "rdo" ≠ 0 ∧ ResT (s.cpu k).l :=
  ⟨(reach_inv h).brt k hp, (reach_inv h).rest k (by omega) (by omega)⟩

/-- info: 'Devices.Tty.RW.read_answered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read_answered

/-- info: 'Devices.Tty.RW.sig_sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sig_sent

end Devices.Tty.RW
