-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import devices.tty.ldisc_real
import devices.tty.ldisc_ready

/-!
# devices/tty/ldisc_wait.lean

No lost wakeup on the terminal: the reader's wait and the wake around
the line discipline, on any number of CPUs. Proof only; HACKING.md,
recipes 9 and 15. The simulator is ldisc_wait_sim.lean, run first.

The program. ldisc_lock.lean's client, with what tty.c does after the
discipline's call in place of the bare release (`tailS`): under the
lock still, the read's result and the terminal's sequence word are
read; the lock is released; then a read that was not answered waits
on the sequence word with the value it read, and a byte that reported
a wake, or new settings, count the word up. Every CPU, forever,
chooses which of the five it does and with what.

The sleep queue is its specification to a client, assumed here and
stated by name. `waitS`, for `sleepq_wait(chan, &t->seq, seq, ticks,
0)`: the wait returns once the word differs from the value given, or
earlier for any other reason (the timeout, a signal's kick, a stray
wake: `to`, chosen by the environment at every look). `wakeS`, for
tty.c's `wake_readers`: the word counted up, in one step with the wake
of every sleeper, which is what the count and `sleepq_wake_locked`
under the sleep queue's lock are to a waiter that compares under that
lock. This is concurrency/INVARIANTS.md's "a waker that stores to the
word and then wakes under the lock cannot be missed"; what
scheduler/sleepq*.lean prove of the queues is their lists, that a wake
finds its thread BLOCKED (`wake_blocked`), that a wait returns a
reason (`wait_reason`) and that one CPU holds a queue's lock
(`lock_excl`); the refinement of this specification by that program
is owed there, as it is for the pipe.

What is proved, of every state reached from zeroed memory
(`reach_invW`):

* `no_lost_wakeup`: with no CPU inside the discipline, take a reader
  that was not answered, anywhere from its reading of the sequence
  word to the end of its wait, and suppose the terminal now holds
  what a read of its size, with the VMIN and VTIME of its call, is
  answered with (`Spec.ready`: a completed
  line or an end of file in canonical mode; in raw mode VMIN bytes,
  or the count asked if fewer, or anything at all asked with VMIN and
  VTIME both 0). Then the sequence word is no longer the one the
  reader read, so its wait returns or never sleeps; or a wake is on
  its way: some CPU is between the end of a section that reported one
  and its count (`inWin`: six instructions of its own, and then the
  sleep queue's lock).
* `no_lost_wakeup_held`: the same while a CPU is inside the
  discipline, of the state its run alone ends in.
* `seq_ahead`: the word only counts up, so a reader's value, once
  behind, stays behind.

The argument is the discipline's own part and the protocol's. The
discipline's (ldisc_ready.lean, through `Lock.SectPost`): a section
makes a read possible only if it reports a wake, and a read that was
not answered is not ready in the state it leaves (`ExitOK`). The
protocol's: a reader reads the sequence word under the terminal's
lock, in the section in which it found nothing; so whatever makes its
read possible is a later section, whose CPU is a wake on its way from
its section's end until it has counted the word past the reader's
value (`Cov`, carried across every step). The facts about the lock
come through a refinement onto ldisc_lock.lean's program (`sim_ok`);
the section is not visited.

VTIME. A raw read's timer is the wait's own timeout, which is the
`to` above: the reader returns to tty.c's loop, where `vtime_left`,
trusted, computes `expired` from the boot CPU's tick count and the
discipline answers by `Spec.take`'s four cases of VMIN and VTIME.
What that rests on in time/callout_thm.lean: `fn_due`, a callout's
function runs only past its deadline, so the timeout is not early;
`cancel_sync`, a cancelled callout's function is not running and will
not run, so no timeout outlives its wait (with the sleep queue's
`wait_reason`). That a timer which is due does fire, the bound on its
lateness, is owed there (time/INVARIANTS.md), and with it the bound on
how long a read whose VTIME ran out stays asleep.

Assumed besides: that tty.c is this program around the discipline;
no wrap of the sequence word (2^64 wakes); sequential consistency (the
word is read under the terminal's lock and counted under the sleep
queue's: the reader's plain load can be of a stale value under
x86-TSO, and then its compare under the sleep queue's lock, which the
waker's release has drained, differs: argued, not proved); one thread
per CPU.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Devices.Tty.Wait
open Model Model.Seq Devices.Tty Concurrency.Adaptive
open Devices.Tty.Lock (sect SECT SectPost chooseArgs)

/-- The terminal's sequence word. -/
def seqW : Ref := Ref.at "seq" (.lit 0)

/-- `sleepq_wait(chan, &t->seq, sq, ticks, 0)` to a client: it returns
once the word differs from the value given, or before (`to`: the
timeout, a signal's kick, a stray wake). -/
def waitS : Stmt := seqs
  [ .load "cur" seqW, .choose "to" (.lit 2),
    .«while» (.and (.eq (v "cur") (v "sq")) (.eq (v "to") (.lit 0)))
      (seqs [ .load "cur" seqW, .choose "to" (.lit 2) ]) ]

/-- `wake_readers` to a client: the word counted up, which under the
sleep queue's lock is one step with the wake of every sleeper. -/
def wakeS : Stmt := .fetchAdd "_" seqW (.lit 1)

/-- What tty.c does after the discipline's call: the read's result and
the sequence word read under the lock, the release, and then the wait
of a read that was not answered, or the wake after a byte that
reported one and after new settings. -/
def tailS (rel : Stmt) : Stmt := seqs
  [ .load "rdo" (Ref.at "readyout" (.lit 0)), .load "sq" seqW,
    .call "adaptive_release(&t->lock)" rel,
    .ite (.and (.eq (v "op") (.lit 1)) (.eq (v "rdo") (.lit 0))) waitS
      (.ite (.or (.and (.eq (v "op") (.lit 0)) (.ne (v "wake") (.lit 0))) (.eq (v "op") (.lit 3)))
        wakeS .skip) ]

def clientW (acq rel : Stmt) : Stmt :=
  .seq initCpu
    (.«while» .tt (seqs
      [ chooseArgs, .assign "l" (.lit 1), .call "adaptive_acquire(&t->lock)" acq,
        .label "crit", sect, tailS rel ]))

def progW : List Instr := compile (clientW Spec.absAcquire Spec.absRelease) 0

/-- The program up to the section's end: where the section runs. -/
def progP : List Instr := progW.take 383

/-- The pc map onto ldisc_lock.lean's program: the same up to the
section's end; the two loads and the release at its release; the
wait and the wake at its jump back. -/
def phi (p : Nat) : Nat :=
  if p ≤ 382 then p else if p ≤ 385 then 383 else if p ≤ 397 then 384 else 385

def rmap : RMap :=
  { keepW := fun w => w != "seq"
    keepL := fun x => !(["_", "rdo", "sq", "cur", "to"].contains x)
    φ := phi }

theorem progW_len : progW.length = 398 := by decide +kernel
theorem respects_ok : respects rmap Lock.progA = true := by decide +kernel
theorem sim_ok : simOK rmap progW Lock.progA = true := by decide +kernel

/-- The words CPUs outside the section write. -/
def DWW (x : String) : Bool := x == "current" || x == "state" || x == "owner" || x == "seq"
/-- The locals the section leaves alone: the lock's, and what was
asked. -/
def KW (x : String) : Bool :=
  x == "l" || x == "self" || x == "n" || x == "op" || x == "s18" || x == "s17"

theorem closedP : closed progP DWW KW Lock.inS 383 = true := by decide +kernel
theorem sect_embP : Emb progP 38 (compileAt sect 38 0) := emb_of_eq (by decide +kernel)
theorem at_34 : progP[34]? = some (.jmp 37) := by decide +kernel
theorem at_37 : progP[37]? = some (.label "crit") := by decide +kernel

theorem at_383 : progW[383]? = some (.load "rdo" (Ref.at "readyout" (.lit 0))) := by
  decide +kernel
theorem at_384 : progW[384]? = some (.load "sq" (Ref.at "seq" (.lit 0))) := by decide +kernel
theorem at_385 : progW[385]? =
    some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by decide +kernel
theorem at_386 : progW[386]? =
    some (.br (.and (.eq (.var "op") (.lit 1)) (.eq (.var "rdo") (.lit 0))) 394) := by
  decide +kernel
theorem at_387 : progW[387]? = some (.load "cur" (Ref.at "seq" (.lit 0))) := by decide +kernel
theorem at_388 : progW[388]? = some (.choose "to" (.lit 2)) := by decide +kernel
theorem at_389 : progW[389]? =
    some (.br (.and (.eq (.var "cur") (.var "sq")) (.eq (.var "to") (.lit 0))) 393) := by
  decide +kernel
theorem at_390 : progW[390]? = some (.load "cur" (Ref.at "seq" (.lit 0))) := by decide +kernel
theorem at_391 : progW[391]? = some (.choose "to" (.lit 2)) := by decide +kernel
theorem at_392 : progW[392]? = some (.jmp 389) := by decide +kernel
theorem at_393 : progW[393]? = some (.jmp 397) := by decide +kernel
theorem at_394 : progW[394]? =
    some (.br (.or (.and (.eq (.var "op") (.lit 0)) (.ne (.var "wake") (.lit 0)))
      (.eq (.var "op") (.lit 3))) 397) := by decide +kernel
theorem at_395 : progW[395]? = some (.fetchAdd "_" (Ref.at "seq" (.lit 0)) (.lit 1)) := by
  decide +kernel

/-- The pcs with nothing of the terminal's in hand: before the lock
is taken, and after the wait or the wake. -/
def quietP (p : Nat) : Bool := p ≤ 33 || p == 35 || p == 36 || 396 ≤ p
/-- The words they write. -/
def DQ (x : String) : Bool := x == "current" || x == "state" || x == "owner"

theorem quiet_writes :
    (List.range 398).all (fun p => !quietP p || writesD DQ progW[p]?) = true := by decide +kernel

/-- Where they go: to another of them, or into the section at its
first instruction. -/
def okTo (q : Nat) : Bool := quietP q || q == 34
def nextOK (p : Nat) : Option Instr → Bool
  | some (.br .tt _) => okTo (p + 1)
  | some (.br _ t) => okTo (p + 1) && okTo t
  | some (.jmp t) => okTo t
  | some (.switch _ _) | some (.ctxinit _ _) => false
  | some _ => okTo (p + 1)
  | none => true

theorem quiet_next :
    (List.range 398).all (fun p => !quietP p || nextOK p progW[p]?) = true := by decide +kernel

/-! ## What the invariant is made of -/

variable {N : Nat}

/-- What a reader asks by: the count, and the VMIN and VTIME of its
call (the program's `s18` and `s17`, ldisc_lock.lean's `takeCall`). -/
def key (l : Loc) : Nat × Nat × Nat := (l "n", l "s18", l "s17")

/-- A read so keyed would be answered, of the terminal in memory. -/
def rdy (g : Store) (k : Nat × Nat × Nat) : Bool :=
  Spec.ready ((absTio g).read k.2.1 k.2.2) (absSt g) k.1

theorem abs_words {g g2 : Store} (e : ∀ x, x ∈ Real.tw → g2 x = g x) :
    absTio g2 = absTio g ∧ absSt g2 = absSt g := by
  constructor
  · simp [absTio, e "ifl" (by decide), e "lfl" (by decide), e "cc" (by decide)]
  · simp [absSt, e "in" (by decide), e "head" (by decide), e "len" (by decide),
      e "edit" (by decide), e "ll" (by decide), e "lh" (by decide), e "nl" (by decide)]

theorem tw_apart : ∀ x, x ∈ Real.tw → DWW x = false := by decide
theorem tw_kept : ∀ x, x ∈ Real.tw → rmap.keepW x = true := by decide

theorem rdy_agree {g g2 : Store} (ha : AgreeOff DWW g g2) : rdy g2 = rdy g := by
  obtain ⟨h1, h2⟩ := abs_words (g := g) (g2 := g2)
    (fun x hx => funext fun i => ha x i (tw_apart x hx))
  funext n; simp [rdy, h1, h2]

theorem good_agree {g g2 : Store} (ha : AgreeOff DWW g g2) (hg : Good g) : Good g2 :=
  Real.good_words (fun x hx => funext fun i => ha x i (tw_apart x hx)) hg

/-- This CPU has a wake to make: a byte that reported one, or new
settings. -/
def wakes (l : Loc) : Prop := (l "op" = 0 ∧ l "wake" ≠ 0) ∨ l "op" = 3

/-- A wake on its way: from the section's end to the count. -/
def inWin (c : Cpu) : Prop :=
  wakes c.l ∧ (c.pc = 383 ∨ c.pc = 384 ∨ c.pc = 385 ∨ c.pc = 386 ∨ c.pc = 394 ∨ c.pc = 395)

/-- A reader that was not answered, from its reading of the sequence
word to the end of its wait. -/
def waitPh (c : Cpu) : Prop := c.l "op" = 1 ∧ c.l "rdo" = 0 ∧ 385 ≤ c.pc ∧ c.pc ≤ 392

/-- Every waiting reader that `R` says could be answered is covered:
the word has moved since it read it, or a wake is on its way. -/
def Cov (s : Sys N) (R : Nat × Nat × Nat → Bool) : Prop :=
  ∀ r : Fin N, waitPh (s.cpu r) → R (key (s.cpu r).l) = true →
    s.g "seq" 0 ≠ (s.cpu r).l "sq" ∨ ∃ k : Fin N, inWin (s.cpu k)

/-- What the section's run leaves, `R0` being what could be answered
when it was entered: only a section that reports a wake makes a read
possible, and a read that was not answered is not ready. -/
structure ExitOK (R0 : Nat × Nat × Nat → Bool) (g : Store) (l : Loc) : Prop where
  good : Good g
  mono : ∀ n, rdy g n = true → R0 n = true ∨ wakes l
  unready : l "op" = 1 → g "readyout" 0 = 0 → rdy g (key l) = false

theorem ExitOK.congr {R0 : Nat × Nat × Nat → Bool} {g g2 : Store} {l : Loc} (ha : AgreeOff DWW g g2)
    (h : ExitOK R0 g l) : ExitOK R0 g2 l := by
  have e := rdy_agree ha
  exact ⟨good_agree ha h.good, fun n hn => h.mono n (by rw [← e]; exact hn),
    fun h1 h2 => by rw [e]; exact h.unready h1 (by rw [← ha "readyout" 0 (by decide)]; exact h2)⟩

/-- The section's specification gives it. -/
theorem exit_of_post {g : Store} {l : Loc} {g' : Store} {l' : Loc} (hq : SectPost g l g' l')
    (hop : l' "op" = l "op") (hn : l' "n" = l "n") (h18 : l' "s18" = l "s18")
    (h17 : l' "s17" = l "s17") : ExitOK (rdy g) g' l' := by
  obtain ⟨hgd, h0, h1, h2, h3, h4⟩ := hq
  refine ⟨hgd, ?_, ?_⟩
  · intro n hr
    have hcases : l "op" = 0 ∨ l "op" = 1 ∨ l "op" = 2 ∨ l "op" = 3 ∨ 4 ≤ l "op" := by omega
    rcases hcases with hc | hc | hc | hc | hc
    · obtain ⟨_, ht, hs, _, hw, _⟩ := h0 hc
      cases hwk : (Spec.input (absTio g) (absSt g) (l "c")).2.wake with
      | true =>
        right; left
        refine ⟨by rw [hop]; exact hc, ?_⟩
        rw [hwk] at hw; simpa using hw
      | false =>
        left
        cases hR : rdy g n with
        | true => rfl
        | false =>
          have := Spec.input_keeps (t := absTio g) (u := (absTio g).read n.2.1 n.2.2)
            (n := n.1) rfl hR hwk
          simp only [rdy, ht, hs] at hr
          rw [this] at hr; cases hr
    · obtain ⟨_, ht, hs, _, _, _⟩ := h1 hc
      left
      cases hR : rdy g n with
      | true => rfl
      | false =>
        have := Spec.take_keeps (u := (absTio g).read n.2.1 n.2.2)
          (t := (absTio g).read (l "s18") (l "s17")) (n := n.1) (n' := l "n")
          (ex := (l "expired" != 0)) rfl hR
        simp only [rdy, ht, hs] at hr
        rw [this] at hr; cases hr
    · have hm := h2 hc
      left
      cases hR : rdy g n with
      | true => rfl
      | false =>
        have := Spec.flush_keeps (t := (absTio g).read n.2.1 n.2.2) (n := n.1) hR
        simp only [rdy, hm.tio, Mem.absSt hm] at hr
        rw [this] at hr; cases hr
    · right; right; rw [hop]; exact hc
    · have hm := (h4 hc).1
      left
      simpa [rdy, hm.tio, Mem.absSt hm] using hr
  · intro ho hz
    have hc : l "op" = 1 := by rw [← hop]; exact ho
    obtain ⟨_, ht, hs, _, _, hrd⟩ := h1 hc
    have hf : (Spec.take ((absTio g).read (l "s18") (l "s17")) (absSt g) (l "n")
        (l "expired" != 0)).2.2 = false := by
      rw [← hrd, hz]; rfl
    have := Spec.take_unready hf
    simp only [rdy, key, ht, hs, hn, h18, h17]
    exact this

/-! ## The section's run -/

theorem exit_stopsP (g : Store) (c : Cpu) (hp : c.pc = 383) : fstep bounds progP g c = none :=
  fstep_cut g c hp

/-- The section entered: the run to its end, and what it leaves. -/
theorem run_specW {g : Store} {c : Cpu} (hp : c.pc = 34) (hg : Good g) :
    ∃ m g' c', m ≤ SECT + 2 ∧ frun bounds progP m g c = some (g', c') ∧ c'.pc = 383 ∧
      ExitOK (rdy g) g' c'.l := by
  obtain ⟨pc, idn, l⟩ := c
  simp only at hp
  subst hp
  obtain ⟨g', l', m, hm, hr, hq⟩ :=
    (Lock.sect_spec (id := idn) g l).flat 38 0 sect_embP g l ⟨hg, rfl, rfl⟩
  rw [Lock.sect_len] at hr
  have h1 : frun bounds progP 1 g ⟨34, idn, l⟩ = some (g, ⟨37, idn, l⟩) := by
    rw [frun_one (c := ⟨34, idn, l⟩) at_34 rfl]; rfl
  have h2 : frun bounds progP 1 g ⟨37, idn, l⟩ = some (g, ⟨38, idn, l⟩) := by
    rw [frun_one (c := ⟨37, idn, l⟩) at_37 rfl]; rfl
  have hrun := frun_add (frun_add h1 h2) hr
  have hk := frun_keep closedP exit_stopsP (Or.inl (show Lock.inS 34 = true by decide)) hrun
  exact ⟨1 + 1 + m, g', ⟨383, idn, l'⟩, by omega, hrun, rfl,
    exit_of_post hq (hk "op" (by decide)) (hk "n" (by decide)) (hk "s18" (by decide))
      (hk "s17" (by decide))⟩

/-- CPU `k`, in the section: there is what could be answered when it
entered, every waiting reader covered for that; and its run alone
ends with only a reported wake having added to it. -/
def RunW (s : Sys N) (k : Fin N) : Prop :=
  ∃ R0 : Nat × Nat × Nat → Bool, Cov s R0 ∧ ∃ m g' c', m ≤ SECT + 2 ∧
    frun bounds progP m s.g (s.cpu k) = some (g', c') ∧ c'.pc = 383 ∧ ExitOK R0 g' c'.l

structure InvW (s : Sys N) : Prop where
  abs : ∃ s', Reach Lock.progA (init N) s' ∧ rmap.absS s = rmap.projS s'
  run : ∀ k : Fin N, Lock.inS (s.cpu k).pc = true → RunW s k
  quiet : (∀ k : Fin N, Lock.inS (s.cpu k).pc = false) → Cov s (rdy s.g)
  ex1 : ∀ k : Fin N, (s.cpu k).pc = 383 → (s.cpu k).l "op" = 1 → s.g "readyout" 0 = 0 →
    rdy s.g (key (s.cpu k).l) = false
  ex2 : ∀ k : Fin N, (s.cpu k).pc = 384 → (s.cpu k).l "op" = 1 → (s.cpu k).l "rdo" = 0 →
    rdy s.g (key (s.cpu k).l) = false
  sqle : ∀ k : Fin N, waitPh (s.cpu k) → (s.cpu k).l "sq" ≤ s.g "seq" 0

theorem phi_own {p : Nat} (h : Lock.inS p = true ∨ (383 ≤ p ∧ p ≤ 385)) :
    Lock.inS (phi p) = true ∨ phi p = 383 := by
  rcases h with h | h
  · have h' := (Lock.inS_true p).1 h
    have e : phi p = p := by unfold phi; simp [show p ≤ 382 by omega]
    left; rw [e]; exact h
  · right; unfold phi; simp [show ¬ p ≤ 382 by omega, show p ≤ 385 by omega]

/-- A CPU in the section or at the two loads and the release has the
lock. -/
theorem exclW {s : Sys N} (ha : ∃ s', Reach Lock.progA (init N) s' ∧ rmap.absS s = rmap.projS s')
    {j k : Fin N}
    (hj : Lock.inS (s.cpu j).pc = true ∨ (383 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 385))
    (hk : Lock.inS (s.cpu k).pc = true ∨ (383 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 385)) : j = k := by
  obtain ⟨s', hr', he⟩ := ha
  have own : ∀ c : Fin N, (Lock.inS (s.cpu c).pc = true ∨ (383 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 385)) →
      Lock.owns (s'.cpu c) := by
    intro c hc
    have hpc : phi (s.cpu c).pc = (s'.cpu c).pc := refines_pc rmap he c
    rcases phi_own hc with h | h
    · exact Or.inr (Or.inl (by rw [← hpc]; exact h))
    · exact Or.inr (Or.inr (by rw [← hpc]; exact h))
  exact Lock.owns_unique (Lock.reach_inv hr') (own j hj) (own k hk)

/-- A step that changes one CPU and counts the word up at most once
keeps every waiting reader covered. -/
theorem Cov.step {s : Sys N} {R : Nat × Nat × Nat → Bool} (hc : Cov s R)
    (hsq : ∀ k : Fin N, waitPh (s.cpu k) → (s.cpu k).l "sq" ≤ s.g "seq" 0)
    (j : Fin N) (g' : Store) (c' : Cpu)
    (hseq : g' "seq" 0 = s.g "seq" 0 ∨ g' "seq" 0 = s.g "seq" 0 + 1)
    (hwin : g' "seq" 0 = s.g "seq" 0 → inWin (s.cpu j) → inWin c')
    (hwt : waitPh c' → (waitPh (s.cpu j) ∧ key c'.l = key (s.cpu j).l ∧
      c'.l "sq" = (s.cpu j).l "sq") ∨ R (key c'.l) = false) :
    Cov { s with g := g', cpu := upd s.cpu j c' } R := by
  intro r (hw : waitPh (upd s.cpu j c' r)) (hR : R (key (upd s.cpu j c' r).l) = true)
  show g' "seq" 0 ≠ (upd s.cpu j c' r).l "sq" ∨ ∃ k, inWin (upd s.cpu j c' k)
  have key : waitPh (s.cpu r) ∧ (upd s.cpu j c' r).l "sq" = (s.cpu r).l "sq" ∧
      R (key (s.cpu r).l) = true := by
    by_cases hrj : r = j
    · subst hrj
      simp only [upd_apply, ite_true] at hw hR ⊢
      rcases hwt hw with ⟨h1, h2, h3⟩ | h1
      · exact ⟨h1, h3, by rw [← h2]; exact hR⟩
      · rw [h1] at hR; cases hR
    · simp only [upd_apply, hrj, ite_false] at hw hR ⊢
      exact ⟨hw, trivial, hR⟩
  obtain ⟨hw0, hsqe, hR0⟩ := key
  rw [hsqe]
  rcases hseq with hs | hs
  · rcases hc r hw0 hR0 with h1 | ⟨k, hk⟩
    · left; rw [hs]; exact h1
    · right
      by_cases hkj : k = j
      · subst hkj; exact ⟨k, by simpa [upd_apply] using hwin hs hk⟩
      · exact ⟨k, by simpa [upd_apply, hkj] using hk⟩
  · left; have := hsq r hw0; omega

/-- A step by a CPU outside the section, before and after. -/
theorem InvW.move {s : Sys N} (h : InvW s) (j : Fin N) (g' : Store) (c' : Cpu)
    (habs : ∃ s'', Reach Lock.progA (init N) s'' ∧
      rmap.absS { s with g := g', cpu := upd s.cpu j c' } = rmap.projS s'')
    (hj : Lock.inS (s.cpu j).pc = false) (hj' : Lock.inS c'.pc = false)
    (hag : AgreeOff DWW s.g g')
    (hseq : g' "seq" 0 = s.g "seq" 0 ∨ g' "seq" 0 = s.g "seq" 0 + 1)
    (hwin : g' "seq" 0 = s.g "seq" 0 → inWin (s.cpu j) → inWin c')
    (hwt : waitPh c' → c'.l "sq" ≤ g' "seq" 0 ∧
      ((waitPh (s.cpu j) ∧ key c'.l = key (s.cpu j).l ∧ c'.l "sq" = (s.cpu j).l "sq") ∨
       ((∀ k : Fin N, Lock.inS (s.cpu k).pc = false) ∧ rdy s.g (key c'.l) = false)))
    (he1 : c'.pc = 383 → c'.l "op" = 1 → g' "readyout" 0 = 0 → rdy g' (key c'.l) = false)
    (he2 : c'.pc = 384 → c'.l "op" = 1 → c'.l "rdo" = 0 → rdy g' (key c'.l) = false) :
    InvW { s with g := g', cpu := upd s.cpu j c' } := by
  have hrd := rdy_agree hag
  have hro : g' "readyout" 0 = s.g "readyout" 0 := hag "readyout" 0 (by decide)
  have hsle : s.g "seq" 0 ≤ g' "seq" 0 := by omega
  refine ⟨habs, ?_, ?_, ?_, ?_, ?_⟩
  · intro k (hk : Lock.inS (upd s.cpu j c' k).pc = true)
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at hk; rw [hj'] at hk; cases hk
    · simp only [upd_apply, hkj, ite_false] at hk
      obtain ⟨R0, hcov, m, g1, c1, hm, hr, hpc, hex⟩ := h.run k hk
      obtain ⟨g2, hr2, ha2⟩ := frun_congr closedP exit_stopsP (Or.inl hk) hag hr
      refine ⟨R0, ?_, m, g2, c1, hm, ?_, hpc, hex.congr ha2⟩
      · refine hcov.step h.sqle j g' c' hseq hwin (fun hw => ?_)
        rcases (hwt hw).2 with h1 | h1
        · exact Or.inl h1
        · have := h1.1 k; rw [hk] at this; cases this
      · show frun bounds progP m g' (upd s.cpu j c' k) = _
        simpa [upd_apply, hkj] using hr2
  · intro hq
    have hq0 : ∀ k : Fin N, Lock.inS (s.cpu k).pc = false := by
      intro k; by_cases hkj : k = j
      · subst hkj; exact hj
      · have := hq k; simpa [upd_apply, hkj] using this
    have := (h.quiet hq0).step h.sqle j g' c' hseq hwin (fun hw => by
      rcases (hwt hw).2 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1.2)
    show Cov _ (rdy g'); rw [hrd]; exact this
  · intro k (hk : (upd s.cpu j c' k).pc = 383)
    show (upd s.cpu j c' k).l "op" = 1 → g' "readyout" 0 = 0 →
      rdy g' (key (upd s.cpu j c' k).l) = false
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at hk ⊢; exact he1 hk
    · simp only [upd_apply, hkj, ite_false] at hk ⊢
      intro h1 h2
      rw [hrd]; exact h.ex1 k hk h1 (by rw [← hro]; exact h2)
  · intro k (hk : (upd s.cpu j c' k).pc = 384)
    show (upd s.cpu j c' k).l "op" = 1 → (upd s.cpu j c' k).l "rdo" = 0 →
      rdy g' (key (upd s.cpu j c' k).l) = false
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at hk ⊢; exact he2 hk
    · simp only [upd_apply, hkj, ite_false] at hk ⊢
      intro h1 h2
      rw [hrd]; exact h.ex2 k hk h1 h2
  · intro k (hk : waitPh (upd s.cpu j c' k))
    show (upd s.cpu j c' k).l "sq" ≤ g' "seq" 0
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at hk ⊢; exact (hwt hk).1
    · simp only [upd_apply, hkj, ite_false] at hk ⊢
      have := h.sqle k hk; omega

/-! ## Every step keeps it -/

/-- The holder's step: its run's first. -/
theorem step_region {s : Sys N} (h : InvW s) (j : Fin N) (v : Nat)
    (habs : ∃ s'', Reach Lock.progA (init N) s'' ∧
      rmap.absS (step progW s j v) = rmap.projS s'')
    (hS : Lock.inS (s.cpu j).pc = true) : InvW (step progW s j v) := by
  obtain ⟨R0, hcov, m, g1, c1, hm, hr, hpc, hex⟩ := h.run j hS
  have hS' := (Lock.inS_true _).1 hS
  cases m with
  | zero =>
    simp only [frun, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨_, rfl⟩ := hr
    omega
  | succ m =>
    obtain ⟨r1, hs1, hr1⟩ := frun_succ hr
    obtain ⟨hpc1, _, _, hD⟩ := fstep_reg closedP hS hs1
    rw [fstep_step (fstep_take hs1) v] at habs ⊢
    have hseq : r1.1 "seq" 0 = s.g "seq" 0 := hD "seq" 0 (by decide)
    have hpc1' : r1.2.pc ≤ 383 := by
      rcases hpc1 with h1 | h1
      · have := (Lock.inS_true _).1 h1; omega
      · omega
    have hothers : ∀ k : Fin N, k ≠ j →
        ¬ (Lock.inS (s.cpu k).pc = true ∨ (383 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 385)) :=
      fun k hkj hk => hkj (exclW h.abs hk (Or.inl hS))
    have hcov' : Cov { s with g := r1.1, cpu := upd s.cpu j r1.2 } R0 :=
      hcov.step h.sqle j r1.1 r1.2 (Or.inl hseq)
        (fun _ hw => by obtain ⟨_, hw⟩ := hw; omega)
        (fun hw => by obtain ⟨_, _, hw, _⟩ := hw; omega)
    refine ⟨habs, ?_, ?_, ?_, ?_, ?_⟩
    · intro k (hk : Lock.inS (upd s.cpu j r1.2 k).pc = true)
      by_cases hkj : k = j
      · subst hkj
        refine ⟨R0, hcov', m, g1, c1, by omega, ?_, hpc, hex⟩
        show frun bounds progP m r1.1 (upd s.cpu k r1.2 k) = _
        simpa [upd_apply] using hr1
      · simp only [upd_apply, hkj, ite_false] at hk
        exact absurd (Or.inl hk) (hothers k hkj)
    · intro hq
      have hj' : Lock.inS r1.2.pc = false := by
        have := hq j; simpa [key, upd_apply] using this
      have hx : r1.2.pc = 383 := by
        rcases hpc1 with h1 | h1
        · rw [hj'] at h1; cases h1
        · exact h1
      have e := frun_exit exit_stopsP hx hr1
      simp only [Prod.mk.injEq] at e
      intro r hw hR
      rcases hex.mono _ (by rw [e.1]; exact hR) with h1 | h1
      · exact hcov' r hw h1
      · right
        refine ⟨j, ?_⟩
        show inWin (upd s.cpu j r1.2 j)
        simp only [upd_apply, ite_true]
        exact ⟨by rw [← e.2]; exact h1, Or.inl hx⟩
    · intro k (hk : (upd s.cpu j r1.2 k).pc = 383)
      show (upd s.cpu j r1.2 k).l "op" = 1 → r1.1 "readyout" 0 = 0 →
        rdy r1.1 (key (upd s.cpu j r1.2 k).l) = false
      by_cases hkj : k = j
      · subst hkj
        simp only [upd_apply, ite_true] at hk ⊢
        have e := frun_exit exit_stopsP hk hr1
        simp only [Prod.mk.injEq] at e
        intro h1 h2
        have := hex.unready (by rw [e.2]; exact h1) (by rw [e.1]; exact h2)
        rw [e.1, e.2] at this; exact this
      · simp only [upd_apply, hkj, ite_false] at hk
        exact absurd (Or.inr ⟨by omega, by omega⟩) (hothers k hkj)
    · intro k (hk : (upd s.cpu j r1.2 k).pc = 384)
      by_cases hkj : k = j
      · subst hkj; simp only [upd_apply, ite_true] at hk; omega
      · simp only [upd_apply, hkj, ite_false] at hk
        exact absurd (Or.inr ⟨by omega, by omega⟩) (hothers k hkj)
    · intro k (hk : waitPh (upd s.cpu j r1.2 k))
      show (upd s.cpu j r1.2 k).l "sq" ≤ r1.1 "seq" 0
      by_cases hkj : k = j
      · subst hkj; simp only [upd_apply, ite_true] at hk
        obtain ⟨_, _, hk, _⟩ := hk; omega
      · simp only [upd_apply, hkj, ite_false] at hk ⊢
        have := h.sqle k hk; omega

/-- Where a step at a quiet pc goes, and that it switches no context. -/
theorem step_next {s : Sys N} {k : Fin N} (v : Nat)
    (h : nextOK (s.cpu k).pc progW[(s.cpu k).pc]? = true) (h0 : okTo (s.cpu k).pc = true) :
    okTo ((step progW s k v).cpu k).pc = true ∧ (step progW s k v).ctx = s.ctx := by
  unfold step
  cases hi : progW[(s.cpu k).pc]? with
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

theorem quiet_out {p : Nat} (h : quietP p = true) :
    Lock.inS p = false ∧ ¬ (383 ≤ p ∧ p ≤ 395) := by
  simp only [quietP, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨?_, by omega⟩
  rw [Lock.inS_false]; omega

/-- A step before the lock is taken, or after the wait or the wake. -/
theorem step_quiet {s : Sys N} (h : InvW s) (j : Fin N) (v : Nat)
    (habs : ∃ s'', Reach Lock.progA (init N) s'' ∧
      rmap.absS (step progW s j v) = rmap.projS s'')
    (hQ : quietP (s.cpu j).pc = true) : InvW (step progW s j v) := by
  obtain ⟨hSf, hnt⟩ := quiet_out hQ
  have hw : writesD DQ progW[(s.cpu j).pc]? = true := by
    by_cases hlt : (s.cpu j).pc < 398
    · have := (List.all_eq_true.1 quiet_writes) _ (List.mem_range.2 hlt)
      simpa [hQ] using this
    · rw [List.getElem?_eq_none (by rw [progW_len]; omega)]; rfl
  have hn : nextOK (s.cpu j).pc progW[(s.cpu j).pc]? = true := by
    by_cases hlt : (s.cpu j).pc < 398
    · have := (List.all_eq_true.1 quiet_next) _ (List.mem_range.2 hlt)
      simpa [hQ] using this
    · rw [List.getElem?_eq_none (by rw [progW_len]; omega)]; rfl
  have hag0 : AgreeOff DQ s.g (step progW s j v).g := step_writesD v hw
  obtain ⟨hok, hctx⟩ := step_next v hn (by simp [okTo, hQ])
  obtain ⟨g', c', hg', hc', hsys⟩ : ∃ g' c', g' = (step progW s j v).g ∧
      c' = (step progW s j v).cpu j ∧
      step progW s j v = { s with g := g', cpu := upd s.cpu j c' } := by
    refine ⟨_, _, rfl, rfl, Sys.ext' rfl ?_ hctx⟩
    funext k
    by_cases hkj : k = j
    · subst hkj; simp [upd_apply]
    · simp only [upd_apply, hkj, ite_false]
      exact step_other s v (fun e => hkj e.symm)
  rw [← hg'] at hag0
  rw [← hc'] at hok
  rw [hsys] at habs ⊢
  have hag : AgreeOff DWW s.g g' := fun x i hx => hag0 x i (by
    simp only [DWW, Bool.or_eq_false_iff] at hx
    simp only [DQ, Bool.or_eq_false_iff]
    exact hx.1)
  have hseq : g' "seq" 0 = s.g "seq" 0 := hag0 "seq" 0 (by decide)
  by_cases h34 : c'.pc = 34
  · -- the lock taken: the section entered
    have hnone : ∀ k : Fin N, k ≠ j →
        ¬ (Lock.inS (s.cpu k).pc = true ∨ (383 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 385)) := by
      intro k hkj hk
      refine hkj (exclW habs (j := k) (k := j) ?_ ?_)
      · show Lock.inS (upd s.cpu j c' k).pc = true ∨ _
        simpa [upd_apply, hkj] using hk
      · left; show Lock.inS (upd s.cpu j c' j).pc = true
        simp [upd_apply, h34]; decide
    have hq0 : ∀ k : Fin N, Lock.inS (s.cpu k).pc = false := by
      intro k; by_cases hkj : k = j
      · subst hkj; exact hSf
      · cases hc : Lock.inS (s.cpu k).pc with
        | false => rfl
        | true => exact absurd (Or.inl hc) (hnone k hkj)
    have hgood : Good g' := by
      obtain ⟨s'', hr'', he''⟩ := habs
      have hpc'' : (s''.cpu j).pc = 34 := by
        have := refines_pc rmap he'' j
        simp only [upd_apply, ite_true, h34] at this
        rw [← this]; rfl
      exact Real.good_words (fun x hx => funext fun i =>
        refines_word rmap he'' (tw_kept x hx) i) (Lock.enter_good hr'' j (Or.inl hpc''))
    have hcov : Cov { s with g := g', cpu := upd s.cpu j c' } (rdy g') := by
      rw [rdy_agree hag]
      exact (h.quiet hq0).step h.sqle j g' c' (Or.inl hseq)
        (fun _ hw => by obtain ⟨_, hw⟩ := hw; omega)
        (fun hw => by obtain ⟨_, _, hw, _⟩ := hw; omega)
    obtain ⟨m, g1, c1, hm, hr, hpc, hex⟩ := run_specW h34 hgood
    refine ⟨habs, ?_, ?_, ?_, ?_, ?_⟩
    · intro k (hk : Lock.inS (upd s.cpu j c' k).pc = true)
      by_cases hkj : k = j
      · subst hkj
        refine ⟨rdy g', hcov, m, g1, c1, hm, ?_, hpc, hex⟩
        show frun bounds progP m g' (upd s.cpu k c' k) = _
        simpa [upd_apply] using hr
      · simp only [upd_apply, hkj, ite_false] at hk
        exact absurd (Or.inl hk) (hnone k hkj)
    · intro hq
      have := hq j
      simp only [upd_apply, ite_true, h34] at this
      exact absurd this (by decide)
    · intro k (hk : (upd s.cpu j c' k).pc = 383)
      by_cases hkj : k = j
      · subst hkj; simp only [upd_apply, ite_true] at hk; omega
      · simp only [upd_apply, hkj, ite_false] at hk
        exact absurd (Or.inr ⟨by omega, by omega⟩) (hnone k hkj)
    · intro k (hk : (upd s.cpu j c' k).pc = 384)
      by_cases hkj : k = j
      · subst hkj; simp only [upd_apply, ite_true] at hk; omega
      · simp only [upd_apply, hkj, ite_false] at hk
        exact absurd (Or.inr ⟨by omega, by omega⟩) (hnone k hkj)
    · intro k (hk : waitPh (upd s.cpu j c' k))
      show (upd s.cpu j c' k).l "sq" ≤ g' "seq" 0
      by_cases hkj : k = j
      · subst hkj; simp only [upd_apply, ite_true] at hk
        obtain ⟨_, _, hk, _⟩ := hk; omega
      · simp only [upd_apply, hkj, ite_false] at hk ⊢
        have := h.sqle k hk; omega
  · have hq' : quietP c'.pc = true := by
      simp only [okTo, Bool.or_eq_true, beq_iff_eq] at hok
      rcases hok with h1 | h1
      · exact h1
      · exact absurd h1 h34
    obtain ⟨hSf', hnt'⟩ := quiet_out hq'
    exact InvW.move h j g' c' habs hSf hSf' hag (Or.inl hseq)
      (fun _ hw => by obtain ⟨_, hw⟩ := hw; omega)
      (fun hw => by obtain ⟨_, _, hw1, hw2⟩ := hw; omega)
      (fun hp => by omega) (fun hp => by omega)

theorem inv_initW : InvW (init N) :=
  ⟨Reach_refines rmap respects_ok sim_ok (by decide) Reach.refl,
    fun k h => by simp [init, Lock.inS] at h,
    fun _ r hw => by simp [waitPh, init] at hw,
    fun k h => by simp [init] at h, fun k h => by simp [init] at h,
    fun k hw => by simp [waitPh, init] at hw⟩

set_option hygiene false in
/-- Rewrite the step at a pc whose instruction is known. -/
macro "at_stepW " hp:ident at_p:ident : tactic =>
  `(tactic| simp only [step, $hp:ident, $at_p:ident, execInstr, Expr.eval, Cond.eval, Ref.eval_at,
      Ref.at_name, Ref.at, Ref.eval, Devices.Tty.v] at habs ⊢)

theorem inv_stepW (s : Sys N) (j : Fin N) (v : Nat) (h : InvW s) :
    InvW (step progW s j v) := by
  obtain ⟨s', hr', he⟩ := h.abs
  have habs : ∃ s'', Reach Lock.progA (init N) s'' ∧
      rmap.absS (step progW s j v) = rmap.projS s'' := by
    rcases sim_step rmap sim_ok s j v with hs | hm
    · exact ⟨s', hr', hs.trans he⟩
    · exact ⟨step Lock.progA s' j v, Reach.next j v hr', by
        rw [hm, he]; exact (projS_step rmap respects_ok s' j v).symm⟩
  by_cases hS : Lock.inS (s.cpu j).pc = true
  · exact step_region h j v habs hS
  by_cases hQ : quietP (s.cpu j).pc = true
  · exact step_quiet h j v habs hQ
  have hSf : Lock.inS (s.cpu j).pc = false := by simpa using hS
  have hcases : (s.cpu j).pc = 383 ∨ (s.cpu j).pc = 384 ∨ (s.cpu j).pc = 385 ∨
      (s.cpu j).pc = 386 ∨ (s.cpu j).pc = 387 ∨ (s.cpu j).pc = 388 ∨ (s.cpu j).pc = 389 ∨
      (s.cpu j).pc = 390 ∨ (s.cpu j).pc = 391 ∨ (s.cpu j).pc = 392 ∨ (s.cpu j).pc = 393 ∨
      (s.cpu j).pc = 394 ∨ (s.cpu j).pc = 395 := by
    have h1 := (Lock.inS_false _).1 hSf
    simp only [quietP, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hQ
    omega
  rcases hcases with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · -- 383: the read's result
    at_stepW hp at_383
    refine InvW.move h j _ _ habs hSf (by simp [Lock.inS]) (AgreeOff.refl _ _) (Or.inl rfl) ?_ ?_ ?_ ?_
    · intro _ hw; obtain ⟨hwk, _⟩ := hw
      exact ⟨by simpa [wakes, upd_apply] using hwk, by simp⟩
    · intro hw; simp [waitPh] at hw
    · intro hpc; simp at hpc
    · intro _ h1 h2
      have := h.ex1 j hp (by simpa [upd_apply] using h1) (by simpa [upd_apply] using h2)
      simpa [key, upd_apply] using this
  · -- 384: the sequence word read, under the lock
    at_stepW hp at_384
    refine InvW.move h j _ _ habs hSf (by simp [Lock.inS]) (AgreeOff.refl _ _) (Or.inl rfl) ?_ ?_ ?_ ?_
    · intro _ hw; obtain ⟨hwk, _⟩ := hw
      exact ⟨by simpa [wakes, upd_apply] using hwk, by simp⟩
    · intro hw
      obtain ⟨h1, h2, _, _⟩ := hw
      refine ⟨by simp [upd_apply], Or.inr ⟨?_, ?_⟩⟩
      · intro k
        cases hc : Lock.inS (s.cpu k).pc with
        | false => rfl
        | true =>
          have := exclW h.abs (j := k) (k := j) (Or.inl hc) (Or.inr ⟨by omega, by omega⟩)
          subst this; rw [hSf] at hc; cases hc
      · have := h.ex2 j hp (by simpa [upd_apply] using h1) (by simpa [upd_apply] using h2)
        simpa [key, upd_apply] using this
    · intro hpc; simp at hpc
    · intro hpc; simp at hpc
  · -- 385: the release
    at_stepW hp at_385
    refine InvW.move h j _ _ habs hSf (by simp [Lock.inS])
      (fun x i hx => by simp [DWW] at hx; simp [Store.set_def, hx])
      (Or.inl (by simp [Store.set_def])) ?_ ?_ ?_ ?_
    · intro _ hw; obtain ⟨hwk, _⟩ := hw
      exact ⟨by simpa [wakes, upd_apply] using hwk, by simp⟩
    · intro hw
      obtain ⟨h1, h2, _, _⟩ := hw
      have hw0 : waitPh (s.cpu j) :=
        ⟨by simpa [upd_apply] using h1, by simpa [upd_apply] using h2, by omega, by omega⟩
      exact ⟨by simpa [upd_apply, Store.set_def] using h.sqle j hw0,
        Or.inl ⟨hw0, by simp [key, upd_apply], by simp [upd_apply]⟩⟩
    · intro hpc; simp at hpc
    · intro hpc; simp at hpc
  · -- 386: wait, or not
    at_stepW hp at_386
    refine InvW.move h j _ _ habs hSf (by split <;> simp [Lock.inS]) (AgreeOff.refl _ _) (Or.inl rfl)
      ?_ ?_ ?_ ?_
    · intro _ hw; obtain ⟨hwk, _⟩ := hw
      refine ⟨hwk, ?_⟩
      have hne : (s.cpu j).l "op" ≠ 1 := by
        rcases hwk with ⟨h1, _⟩ | h1 <;> omega
      simp [hne]
    · intro hw
      obtain ⟨h1, h2, _, _⟩ := hw
      have hw0 : waitPh (s.cpu j) := ⟨h1, h2, by omega, by omega⟩
      exact ⟨h.sqle j hw0, Or.inl ⟨hw0, rfl, rfl⟩⟩
    · intro hpc; dsimp only at hpc; split at hpc <;> omega
    · intro hpc; dsimp only at hpc; split at hpc <;> omega
  · -- 387: the wait reads the word
    at_stepW hp at_387
    refine InvW.move h j _ _ habs hSf (by simp [Lock.inS]) (AgreeOff.refl _ _) (Or.inl rfl) ?_ ?_ ?_ ?_
    · intro _ hw; obtain ⟨_, hw⟩ := hw; omega
    · intro hw
      obtain ⟨h1, h2, _, _⟩ := hw
      have hw0 : waitPh (s.cpu j) :=
        ⟨by simpa [upd_apply] using h1, by simpa [upd_apply] using h2, by omega, by omega⟩
      exact ⟨by simpa [upd_apply] using h.sqle j hw0,
        Or.inl ⟨hw0, by simp [key, upd_apply], by simp [upd_apply]⟩⟩
    · intro hpc; simp at hpc
    · intro hpc; simp at hpc
  · -- 388: or is ended some other way
    at_stepW hp at_388
    refine InvW.move h j _ _ habs hSf (by simp [Lock.inS]) (AgreeOff.refl _ _) (Or.inl rfl) ?_ ?_ ?_ ?_
    · intro _ hw; obtain ⟨_, hw⟩ := hw; omega
    · intro hw
      obtain ⟨h1, h2, _, _⟩ := hw
      have hw0 : waitPh (s.cpu j) :=
        ⟨by simpa [upd_apply] using h1, by simpa [upd_apply] using h2, by omega, by omega⟩
      exact ⟨by simpa [upd_apply] using h.sqle j hw0,
        Or.inl ⟨hw0, by simp [key, upd_apply], by simp [upd_apply]⟩⟩
    · intro hpc; simp at hpc
    · intro hpc; simp at hpc
  · -- 389: asleep while the word is the one it read
    at_stepW hp at_389
    refine InvW.move h j _ _ habs hSf (by split <;> simp [Lock.inS]) (AgreeOff.refl _ _) (Or.inl rfl)
      ?_ ?_ ?_ ?_
    · intro _ hw; obtain ⟨_, hw⟩ := hw; omega
    · intro hw
      obtain ⟨h1, h2, _, _⟩ := hw
      have hw0 : waitPh (s.cpu j) := ⟨h1, h2, by omega, by omega⟩
      exact ⟨h.sqle j hw0, Or.inl ⟨hw0, rfl, rfl⟩⟩
    · intro hpc; dsimp only at hpc; split at hpc <;> omega
    · intro hpc; dsimp only at hpc; split at hpc <;> omega
  · -- 390
    at_stepW hp at_390
    refine InvW.move h j _ _ habs hSf (by simp [Lock.inS]) (AgreeOff.refl _ _) (Or.inl rfl) ?_ ?_ ?_ ?_
    · intro _ hw; obtain ⟨_, hw⟩ := hw; omega
    · intro hw
      obtain ⟨h1, h2, _, _⟩ := hw
      have hw0 : waitPh (s.cpu j) :=
        ⟨by simpa [upd_apply] using h1, by simpa [upd_apply] using h2, by omega, by omega⟩
      exact ⟨by simpa [upd_apply] using h.sqle j hw0,
        Or.inl ⟨hw0, by simp [key, upd_apply], by simp [upd_apply]⟩⟩
    · intro hpc; simp at hpc
    · intro hpc; simp at hpc
  · -- 391
    at_stepW hp at_391
    refine InvW.move h j _ _ habs hSf (by simp [Lock.inS]) (AgreeOff.refl _ _) (Or.inl rfl) ?_ ?_ ?_ ?_
    · intro _ hw; obtain ⟨_, hw⟩ := hw; omega
    · intro hw
      obtain ⟨h1, h2, _, _⟩ := hw
      have hw0 : waitPh (s.cpu j) :=
        ⟨by simpa [upd_apply] using h1, by simpa [upd_apply] using h2, by omega, by omega⟩
      exact ⟨by simpa [upd_apply] using h.sqle j hw0,
        Or.inl ⟨hw0, by simp [key, upd_apply], by simp [upd_apply]⟩⟩
    · intro hpc; simp at hpc
    · intro hpc; simp at hpc
  · -- 392
    at_stepW hp at_392
    refine InvW.move h j _ _ habs hSf (by simp [Lock.inS]) (AgreeOff.refl _ _) (Or.inl rfl) ?_ ?_ ?_ ?_
    · intro _ hw; obtain ⟨_, hw⟩ := hw; omega
    · intro hw
      obtain ⟨h1, h2, _, _⟩ := hw
      have hw0 : waitPh (s.cpu j) := ⟨h1, h2, by omega, by omega⟩
      exact ⟨h.sqle j hw0, Or.inl ⟨hw0, rfl, rfl⟩⟩
    · intro hpc; simp at hpc
    · intro hpc; simp at hpc
  · -- 393: the wait over
    at_stepW hp at_393
    refine InvW.move h j _ _ habs hSf (by simp [Lock.inS]) (AgreeOff.refl _ _) (Or.inl rfl) ?_ ?_ ?_ ?_
    · intro _ hw; obtain ⟨_, hw⟩ := hw; omega
    · intro hw; simp [waitPh] at hw
    · intro hpc; simp at hpc
    · intro hpc; simp at hpc
  · -- 394: a wake to make, or not
    at_stepW hp at_394
    refine InvW.move h j _ _ habs hSf (by split <;> simp [Lock.inS]) (AgreeOff.refl _ _) (Or.inl rfl)
      ?_ ?_ ?_ ?_
    · intro _ hw; obtain ⟨hwk, _⟩ := hw
      refine ⟨hwk, ?_⟩
      have hc : ((s.cpu j).l "op" = 0 ∧ (s.cpu j).l "wake" ≠ 0) ∨ (s.cpu j).l "op" = 3 := hwk
      simp [hc]
    · intro hw; obtain ⟨_, _, _, hw2⟩ := hw
      dsimp only at hw2; split at hw2 <;> omega
    · intro hpc; dsimp only at hpc; split at hpc <;> omega
    · intro hpc; dsimp only at hpc; split at hpc <;> omega
  · -- 395: the word counted up: the wake
    at_stepW hp at_395
    refine InvW.move h j _ _ habs hSf (by simp [Lock.inS])
      (fun x i hx => by simp [DWW] at hx; simp [Store.set_def, hx])
      (Or.inr (by simp [Store.set_def])) ?_ ?_ ?_ ?_
    · intro hs; simp [Store.set_def] at hs
    · intro hw; simp [waitPh] at hw
    · intro hpc; simp at hpc
    · intro hpc; simp at hpc

/-! ## The theorems -/

theorem reach_invW {s : Sys N} (h : Reach progW (init N) s) : InvW s :=
  Reach.inv inv_initW (fun s k v hs => inv_stepW s k v hs) h

/-- No lost wakeup. In a state with no CPU inside the discipline, a
reader that was not answered and is waiting, or about to, while the
terminal now holds what a read of its size would be answered with,
is not left asleep: the sequence word is no longer the one it read
(its wait returns, or never sleeps), or a wake is on its way (a CPU
between the end of a section that reported one and the count). -/
theorem no_lost_wakeup {s : Sys N} (h : Reach progW (init N) s)
    (hq : ∀ k : Fin N, Lock.inS (s.cpu k).pc = false) (r : Fin N) (hr : waitPh (s.cpu r))
    (hrd : Spec.ready ((absTio s.g).read ((s.cpu r).l "s18") ((s.cpu r).l "s17")) (absSt s.g)
      (((s.cpu r).l) "n") = true) :
    s.g "seq" 0 ≠ (s.cpu r).l "sq" ∨ ∃ k : Fin N, inWin (s.cpu k) :=
  (reach_invW h).quiet hq r hr hrd

/-- The same while a CPU is inside the discipline: of the state its
run alone ends in, the holder then being a wake on its way if its
section reported one. -/
theorem no_lost_wakeup_held {s : Sys N} (h : Reach progW (init N) s) (k : Fin N)
    (hk : Lock.inS (s.cpu k).pc = true) (r : Fin N) (hr : waitPh (s.cpu r)) :
    ∃ m g' c', m ≤ SECT + 2 ∧ frun bounds progP m s.g (s.cpu k) = some (g', c') ∧ c'.pc = 383 ∧
      (Spec.ready ((absTio g').read ((s.cpu r).l "s18") ((s.cpu r).l "s17")) (absSt g')
          (((s.cpu r).l) "n") = true →
        s.g "seq" 0 ≠ (s.cpu r).l "sq" ∨ (∃ k' : Fin N, inWin (s.cpu k')) ∨ wakes c'.l) := by
  obtain ⟨R0, hcov, m, g', c', hm, hrun, hpc, hex⟩ := (reach_invW h).run k hk
  refine ⟨m, g', c', hm, hrun, hpc, fun hrd => ?_⟩
  rcases hex.mono (key (s.cpu r).l) hrd with h1 | h1
  · rcases hcov r hr h1 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h1)

/-- A reader's reading of the sequence word is never ahead of it: the
word only counts up, so "no longer the one it read" stays so. -/
theorem seq_ahead {s : Sys N} (h : Reach progW (init N) s) (r : Fin N)
    (hr : waitPh (s.cpu r)) : (s.cpu r).l "sq" ≤ s.g "seq" 0 :=
  (reach_invW h).sqle r hr

/-- info: 'Devices.Tty.Wait.no_lost_wakeup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_lost_wakeup

end Devices.Tty.Wait
