-- Copyright 2026 Pebblebed Management Company, LLC.
import devices.tty.tty_rw
import devices.tty.ldisc_ready

/-!
# devices/tty/tty_rw_wait.lean

No lost wakeup on the terminal, of the emitted program: tty_rw.lean's
five entries (tty_io.c), on any number of CPUs. Proof only. The
statement ran first (devices/tty/tty_rw_sim.lean: sleeps and both
kinds of wake counted, and the check shown to bite).

What is proved, of every state reached from zeroed memory
(`reach_invW`):

* `no_lost_wakeup`: with no CPU inside a call of the discipline, take
  a reader in tty_read anywhere from its reading of the sequence word
  to the end of its wait (`waitPh`), and suppose the terminal now
  holds what a read of its count, with the VMIN and VTIME of its
  call, is answered with (`rdy`, `Spec.ready`). Then the sequence
  word is no longer the one the reader read, so its wait returns or
  never sleeps; or a wake is on its way (`inWin`): some CPU is in
  tty_input between the end of a call that reported a wake and its
  `tty_wake_readers`, or in tty_ioctl between the end of new settings
  and theirs.
* `no_lost_wakeup_held`: the same while a CPU is inside a call, of
  the state its run alone ends in (`RunX`, `ExitQ`).
* `seq_ahead`: the word only counts up. `unanswered`: at tty_read's
  lines between a call that did not answer and the reading of the
  word, the terminal would not answer that read: the word is read in
  the section in which the read found nothing.

The argument is ldisc_wait.lean's, over tty_rw.lean's invariant and
its list of calls. The discipline's part, at each call's end
(`enter1` to `enter6`, by ldisc_ready.lean): a byte makes a read
possible only if it reports a wake; a read's call, a poll's and a
flush make none possible; a read that was not answered is not ready
in the state its call leaves; new settings may make any read possible
and are always followed by the wake. The protocol's: whatever makes a
waiting reader's read possible is a later section, whose CPU is a
wake on its way from its call's end until it has counted the word
past the reader's value (`Cov`, carried across every step). A wake on
its way stays one until its count: the request's test after the
release goes the way it went before the lock was taken, the request
being a local nothing assigns (`setl`, the table's rows for `req`).
The two hundred instructions outside the calls are again a table
checked on the text (`tblW`, `tblW_ok`) and one argument
(`step_outW`); six are read by name.

Assumed, and stated by name: the sleep queue is its specification to
a client, as in ldisc_wait.lean. tty_rw.lean's `waitS`, for
`tty_wait_readers`: the wait returns once the word differs from the
value given, or earlier for any reason (`to`). `Io.wakeS`, for
`tty_wake_readers`: the word counted up, one step with the wake of
every sleeper. That scheduler/sleepq.lean's program refines that is
owed there. VTIME's timer is the wait's own timeout, the "earlier for
any reason"; what it computes is `tty_vtime_left`'s, trusted. No wrap
of the sequence word. Sequentially consistent (under x86-TSO the
reader's plain load of the word can be stale, and then its compare
under the sleep queue's lock, which the waker's release has drained,
differs: argued, not proved); one thread per CPU. That a reader does
come to wait in this program is the simulator's count, not a theorem.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Devices.Tty.RWait
open Model Model.Seq Devices.Tty Concurrency.Adaptive Devices.Tty.RW

variable {N : Nat}

/-- What a reader asks by: the count, and the VMIN and VTIME of its
call, tty_read's two locals. -/
def key (l : Loc) : Nat × Nat × Nat := (l "n", l "vmin", l "vtime")

/-- A read so keyed would be answered, of the terminal in memory. -/
def rdy (g : Store) (k : Nat × Nat × Nat) : Bool :=
  Spec.ready ((absTio g).read k.2.1 k.2.2) (absSt g) k.1

theorem abs_words {g g2 : Store} (e : ∀ x, x ∈ Real.tw → g2 x = g x) :
    absTio g2 = absTio g ∧ absSt g2 = absSt g := by
  constructor
  · simp [absTio, e "ifl" (by decide), e "lfl" (by decide), e "cc" (by decide)]
  · simp [absSt, e "in" (by decide), e "head" (by decide), e "len" (by decide),
      e "edit" (by decide), e "ll" (by decide), e "lh" (by decide), e "nl" (by decide)]

theorem rdy_agree {g g2 : Store} (ha : AgreeOff DW g g2) : rdy g2 = rdy g := by
  obtain ⟨h1, h2⟩ := abs_words (g := g) (g2 := g2)
    (fun x hx => funext fun i => ha x i (tw_apart x hx))
  funext n; simp [rdy, h1, h2]

/-- The request is one of the three that set the terminal's settings. -/
def isSetL (l : Loc) : Prop := l "req" = 0x5402 ∨ l "req" = 0x5403 ∨ l "req" = 0x5404

theorem isSetL.congr {l l' : Loc} (h : isSetL l) (e : l' "req" = l "req") : isSetL l' := by
  unfold isSetL at *; rw [e]; exact h

/-- A wake on its way: from the end of a byte's call that reported one
to its count, and from the end of new settings to theirs. -/
def inWin (c : Cpu) : Prop :=
  ((c.pc = 239 ∨ c.pc = 240 ∨ c.pc = 241) ∧ c.l "wake" ≠ 0) ∨ c.pc = 242 ∨
    ((c.pc = 490 ∨ c.pc = 513 ∨ c.pc = 514) ∧ isSetL c.l) ∨ c.pc = 515

/-- A reader that was not answered, from its reading of the sequence
word to the end of its wait. -/
def waitPh (c : Cpu) : Prop := 359 ≤ c.pc ∧ c.pc ≤ 365

/-- Every waiting reader that `R` says could be answered is covered:
the word has moved since it read it, or a wake is on its way. -/
def Cov (s : Sys N) (R : Nat × Nat × Nat → Bool) : Prop :=
  ∀ r : Fin N, waitPh (s.cpu r) → R (key (s.cpu r).l) = true →
    s.g "seq" 0 ≠ (s.cpu r).l "sq" ∨ ∃ k : Fin N, inWin (s.cpu k)

/-- What a call's run leaves, `R0` being what could be answered when
it was entered: only a byte that reports a wake, or new settings, make
a read possible; a read that was not answered is not ready; and the
request that brought tty_ioctl to its settings is still the one. -/
structure ExitQ (hi : Nat) (R0 : Nat × Nat × Nat → Bool) (g : Store) (l : Loc) : Prop where
  good : Good g
  mono : ∀ n, rdy g n = true → R0 n = true ∨ (hi = 239 ∧ l "wake" ≠ 0) ∨ (hi = 490 ∧ isSetL l)
  unready : hi = 347 → l "rdo" = 0 → rdy g (key l) = false
  setl : (hi = 456 ∨ hi = 490) → isSetL l

theorem ExitQ.congr {hi : Nat} {R0 : Nat × Nat × Nat → Bool} {g g2 : Store} {l : Loc}
    (ha : AgreeOff DW g g2) (h : ExitQ hi R0 g l) : ExitQ hi R0 g2 l := by
  have e := rdy_agree ha
  exact ⟨good_agree ha h.good, fun n hn => h.mono n (by rw [← e]; exact hn),
    fun h1 h2 => by rw [e]; exact h.unready h1 h2, h.setl⟩

/-- From here this CPU, alone, reaches the call's end within the
bound, leaving `ExitQ`. -/
def RunX (e B : Nat) (R0 : Nat × Nat × Nat → Bool) (g : Store) (c : Cpu) : Prop :=
  ∃ m g' c', m ≤ B ∧ frun bounds (progR.take e) m g c = some (g', c') ∧ c'.pc = e ∧
    ExitQ e R0 g' c'.l

/-- The locals tty_ioctl's calls leave alone: the request among them. -/
def Kr (x : String) : Bool := x == "l" || x == "self" || x == "req"
theorem closed4r : closed progP4 DW Kr inR4 456 = true := by decide +kernel
theorem closed5r : closed progP5 DW Kr inR5 490 = true := by decide +kernel

theorem enter1 {g : Store} {c : Cpu} (hp : c.pc = 16) (hg : Good g) :
    RunX 239 SECT1 (rdy g) g c := by
  obtain ⟨m, g', c', hm, hr, hpc, hq, _, hc0⟩ := run_spec1 hp hg
  obtain ⟨hgd, ht, hs, _, hw, _⟩ := hq
  refine ⟨m, g', c', hm, hr, hpc, hgd, ?_, fun h => absurd h (by decide),
    fun h => absurd h (by decide)⟩
  intro n hrn
  cases hwk : (Spec.input (absTio g) (absSt g) (c.l "c")).2.wake with
  | true =>
    right; left
    refine ⟨rfl, ?_⟩
    rw [hwk] at hw; simpa using hw
  | false =>
    left
    cases hR : rdy g n with
    | true => rfl
    | false =>
      have := Spec.input_keeps (t := absTio g) (u := (absTio g).read n.2.1 n.2.2)
        (n := n.1) rfl hR hwk
      simp only [rdy, ht, hs] at hrn
      rw [this] at hrn; cases hrn

theorem enter2 {g : Store} {c : Cpu} (hp : c.pc = 283) (hg : Good g) :
    RunX 347 SECT2 (rdy g) g c := by
  obtain ⟨m, g', c', hm, hr, hpc, hq, hrd, hk⟩ := run_spec2 hp hg
  obtain ⟨hgd, ht, hs, _, _, hready⟩ := hq
  refine ⟨m, g', c', hm, hr, hpc, hgd, ?_, ?_, fun h => absurd h (by decide)⟩
  · intro n hrn
    left
    cases hR : rdy g n with
    | true => rfl
    | false =>
      have := Spec.take_keeps (u := (absTio g).read n.2.1 n.2.2)
        (t := (absTio g).read (c.l "vmin") (c.l "vtime")) (n := n.1) (n' := c.l "n")
        (ex := (c.l "expired" != 0)) rfl hR
      simp only [rdy, ht, hs] at hrn
      rw [this] at hrn; cases hrn
  · intro _ hz
    have hf : (Spec.take ((absTio g).read (c.l "vmin") (c.l "vtime")) (absSt g) (c.l "n")
        (c.l "expired" != 0)).2.2 = false := by
      rw [← hready, ← hrd, hz]; rfl
    have := Spec.take_unready hf
    simp only [rdy, key, ht, hs, hk "n" (by decide), hk "vmin" (by decide),
      hk "vtime" (by decide)]
    exact this

theorem enter3 {g : Store} {c : Cpu} (hp : c.pc = 383) (hg : Good g) :
    RunX 396 readable.size (rdy g) g c := by
  obtain ⟨pc, idn, l⟩ := c
  simp only at hp
  subst hp
  obtain ⟨g', l', m, hm, hr, hq⟩ :=
    (readable_tr (id := idn) (t := absTio g) (s := absSt g) (log := logOf g)).flat
      383 0 call3_emb g l (Mem.ofGood hg)
  rw [call3_len] at hr
  refine ⟨m, g', ⟨396, idn, l'⟩, hm, hr, rfl, Mem.good hq.1 hg.wf, ?_,
    fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  intro n hrn
  left
  simpa [rdy, hq.1.tio, Mem.absSt hq.1] using hrn

theorem flush_exit {g g' : Store} (hm : Mem (absTio g) (Spec.flush (absSt g)) (logOf g) g')
    (n : Nat × Nat × Nat) (hrn : rdy g' n = true) : rdy g n = true := by
  cases hR : rdy g n with
  | true => rfl
  | false =>
    have := Spec.flush_keeps (t := (absTio g).read n.2.1 n.2.2) (n := n.1) hR
    simp only [rdy, hm.tio, Mem.absSt hm] at hrn
    rw [this] at hrn; cases hrn

theorem enter4 {g : Store} {c : Cpu} (hp : c.pc = 451) (hg : Good g) (hset : isSetL c.l) :
    RunX 456 flush.size (rdy g) g c := by
  obtain ⟨pc, idn, l⟩ := c
  simp only at hp
  subst hp
  obtain ⟨g', l', m, hm, hr, hq⟩ :=
    (flush_tr (id := idn) (t := absTio g) (s := absSt g) (log := logOf g)).flat
      451 0 call4_emb g l (Mem.ofGood hg)
  rw [call4_len] at hr
  have hk := frun_keep closed4r (fun g c hp => fstep_cut g c hp)
    (Or.inl (show inR4 451 = true by decide)) hr
  exact ⟨m, g', ⟨456, idn, l'⟩, hm, hr, rfl, Mem.good hq flush_wf,
    fun n hrn => Or.inl (flush_exit hq n hrn), fun h => absurd h (by decide),
    fun _ => hset.congr (hk "req" (by decide))⟩

theorem enter5 {g : Store} {c : Cpu} (hp : c.pc = 457) (hg : Good g) (hset : isSetL c.l) :
    RunX 490 (Lock.setPre.size + mode.size) (rdy g) g c := by
  obtain ⟨pc, idn, l⟩ := c
  simp only at hp
  subst hp
  obtain ⟨g', l', m, hm, hr, hq⟩ :=
    (Lock.setTio_spec (id := idn) g).flat 457 0 call5_emb g l ⟨hg, rfl⟩
  rw [call5_len] at hr
  have hk := frun_keep closed5r (fun g c hp => fstep_cut g c hp)
    (Or.inl (show inR5 457 = true by decide)) hr
  have hs' : isSetL l' := hset.congr (hk "req" (by decide))
  exact ⟨m, g', ⟨490, idn, l'⟩, hm, hr, rfl, hq.1,
    fun _ _ => Or.inr (Or.inr ⟨rfl, hs'⟩), fun h => absurd h (by decide), fun _ => hs'⟩

theorem enter6 {g : Store} {c : Cpu} (hp : c.pc = 502) (hg : Good g) :
    RunX 507 flush.size (rdy g) g c := by
  obtain ⟨pc, idn, l⟩ := c
  simp only at hp
  subst hp
  obtain ⟨g', l', m, hm, hr, hq⟩ :=
    (flush_tr (id := idn) (t := absTio g) (s := absSt g) (log := logOf g)).flat
      502 0 call6_emb g l (Mem.ofGood hg)
  rw [call6_len] at hr
  exact ⟨m, g', ⟨507, idn, l'⟩, hm, hr, rfl, Mem.good hq flush_wf,
    fun n hrn => Or.inl (flush_exit hq n hrn), fun h => absurd h (by decide),
    fun h => absurd h (by decide)⟩

/-! ## The invariant -/

structure InvW (s : Sys N) : Prop where
  run : ∀ (k : Fin N) (r : Region), r ∈ regions → r.inS (s.cpu k).pc = true →
    ∃ R0, Cov s R0 ∧ RunX r.hi r.B R0 s.g (s.cpu k)
  quiet : (∀ k : Fin N, inAny (s.cpu k).pc = false) → Cov s (rdy s.g)
  ex0 : ∀ k : Fin N, (s.cpu k).pc = 347 → (s.cpu k).l "rdo" = 0 →
    rdy s.g (key (s.cpu k).l) = false
  ex1 : ∀ k : Fin N, ((s.cpu k).pc = 351 ∨ (s.cpu k).pc = 352 ∨ (s.cpu k).pc = 353 ∨
    (s.cpu k).pc = 357 ∨ (s.cpu k).pc = 358) → rdy s.g (key (s.cpu k).l) = false
  sqle : ∀ k : Fin N, waitPh (s.cpu k) → (s.cpu k).l "sq" ≤ s.g "seq" 0
  setl : ∀ k : Fin N, ((s.cpu k).pc = 450 ∨ (s.cpu k).pc = 456 ∨ (s.cpu k).pc = 490) →
    isSetL (s.cpu k).l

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
  have hkey : waitPh (s.cpu r) ∧ (upd s.cpu j c' r).l "sq" = (s.cpu r).l "sq" ∧
      R (key (s.cpu r).l) = true := by
    by_cases hrj : r = j
    · subst hrj
      simp only [upd_apply, ite_true] at hw hR ⊢
      rcases hwt hw with ⟨h1, h2, h3⟩ | h1
      · exact ⟨h1, h3, by rw [← h2]; exact hR⟩
      · rw [h1] at hR; cases hR
    · simp only [upd_apply, hrj, ite_false] at hw hR ⊢
      exact ⟨hw, trivial, hR⟩
  obtain ⟨hw0, hsqe, hR0⟩ := hkey
  rw [hsqe]
  rcases hseq with hs | hs
  · rcases hc r hw0 hR0 with h1 | ⟨k, hk⟩
    · left; rw [hs]; exact h1
    · right
      by_cases hkj : k = j
      · subst hkj; exact ⟨k, by simpa [upd_apply] using hwin hs hk⟩
      · exact ⟨k, by simpa [upd_apply, hkj] using hk⟩
  · left; have := hsq r hw0; omega

/-- A call's end is one of six. -/
theorem hi_cases {r : Region} (h : r ∈ regions) :
    r.hi = 239 ∨ r.hi = 347 ∨ r.hi = 396 ∨ r.hi = 456 ∨ r.hi = 490 ∨ r.hi = 507 := by
  rcases mem_regions h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [reg1, reg2, reg3, reg4, reg5, reg6]

/-- Inside a call a CPU is neither waiting nor a wake on its way, nor
at a line this invariant names. -/
theorem any_out {p : Nat} (h : inAny p = true) :
    ¬ (359 ≤ p ∧ p ≤ 365) ∧ ¬ (239 ≤ p ∧ p ≤ 242) ∧ p ≠ 490 ∧ ¬ (513 ≤ p ∧ p ≤ 515) ∧
      ¬ (347 ≤ p ∧ p ≤ 358) ∧ p ≠ 450 ∧ p ≠ 456 := by
  have := inAny_iff.1 h
  omega

theorem not_win {c : Cpu} (h : inAny c.pc = true) : ¬ inWin c := by
  have := any_out h
  intro hw
  rcases hw with ⟨h1, _⟩ | h1 | ⟨h1, _⟩ | h1 <;> omega

theorem RunX.congr {e B : Nat} {R0 : Nat × Nat × Nat → Bool} {K : String → Bool}
    {inS : Nat → Bool} (hc : closed (progR.take e) DW K inS e = true) {g g2 : Store} {c : Cpu}
    (hp : inS c.pc = true) (ha : AgreeOff DW g g2) (h : RunX e B R0 g c) : RunX e B R0 g2 c := by
  obtain ⟨m, g', c', hm, hr, hpc, hq⟩ := h
  obtain ⟨g2', hr2, ha'⟩ := frun_congr hc (fun g c hp => fstep_cut g c hp) (Or.inl hp) ha hr
  exact ⟨m, g2', c', hm, hr2, hpc, hq.congr ha'⟩

/-- The holder's step is its run's first; it writes none of the words
CPUs outside the calls write. -/
theorem RunX.next {e B : Nat} {R0 : Nat × Nat × Nat → Bool} {K : String → Bool}
    {inS : Nat → Bool} (hc : closed (progR.take e) DW K inS e = true) (hne : inS e = false)
    {g : Store} {c : Cpu} (hp : inS c.pc = true) (h : RunX e B R0 g c) :
    ∃ r, fstep bounds progR g c = some r ∧ r.1 "seq" 0 = g "seq" 0 ∧
      ((inS r.2.pc = true ∧ RunX e B R0 r.1 r.2) ∨ (r.2.pc = e ∧ ExitQ e R0 r.1 r.2.l)) := by
  obtain ⟨m, g1, c1, hm, hr, hpc, hq⟩ := h
  cases m with
  | zero =>
    simp only [frun, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨_, rfl⟩ := hr
    rw [hpc, hne] at hp; cases hp
  | succ m =>
    obtain ⟨r1, hs1, hr1⟩ := frun_succ hr
    obtain ⟨hpc1, _, _, hD⟩ := fstep_reg hc hp hs1
    refine ⟨r1, fstep_take hs1, hD "seq" 0 (by decide), ?_⟩
    rcases hpc1 with h1 | h1
    · exact Or.inl ⟨h1, m, g1, c1, by omega, hr1, hpc, hq⟩
    · right
      have e' := frun_exit (fun g c hp => fstep_cut g c hp) h1 hr1
      simp only [Prod.mk.injEq] at e'
      refine ⟨h1, ?_⟩
      rw [← e'.1, ← e'.2]; exact hq

/-- A step of the holder inside a call. -/
theorem step_regionW {s : Sys N} {j : Fin N} {v : Nat} (hR' : InvR (step progR s j v))
    (h : InvW s) {r : Region} (hr : r ∈ regions) (hS : r.inS (s.cpu j).pc = true) :
    InvW (step progR s j v) := by
  have ok := reg_ok hr
  have hne : r.inS r.hi = false := by simp [Region.inS]
  obtain ⟨R0, hcov, hrun⟩ := h.run j r hr hS
  obtain ⟨r1, hs1, hseq, hnext⟩ := RunX.next ok.closed hne hS hrun
  have habs := hR'.abs
  rw [fstep_step hs1 v] at habs ⊢
  have hany := ok.sub _ hS
  have hheld' : heldT r1.2.pc = true := by
    rcases hnext with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact heldT_iff.2 (Or.inr (ok.sub _ h1))
    · rw [h1]; exact heldT_iff.2 (Or.inl ok.ehold)
  have hoth : ∀ k : Fin N, k ≠ j → heldT (s.cpu k).pc = false := by
    intro k hkj
    cases hck : heldT (s.cpu k).pc with
    | false => rfl
    | true =>
      refine absurd (excl habs (j := k) (k := j) ?_ ?_) hkj
      · show heldT (upd s.cpu j r1.2 k).pc = true
        simpa [upd_apply, hkj] using hck
      · show heldT (upd s.cpu j r1.2 j).pc = true
        simpa [upd_apply] using hheld'
  have hothA : ∀ k : Fin N, k ≠ j → inAny (s.cpu k).pc = false := by
    intro k hkj
    cases hck : inAny (s.cpu k).pc with
    | false => rfl
    | true => have := hoth k hkj; rw [heldT_iff.2 (Or.inr hck)] at this; cases this
  have hothH : ∀ k : Fin N, k ≠ j → holdP (s.cpu k).pc = false := by
    intro k hkj
    cases hck : holdP (s.cpu k).pc with
    | false => rfl
    | true => have := hoth k hkj; rw [heldT_iff.2 (Or.inl hck)] at this; cases this
  -- where the holder is after the step: in the call, or at its end
  have hpc' : inAny r1.2.pc = true ∨ r1.2.pc = r.hi := by
    rcases hnext with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl (ok.sub _ h1)
    · exact Or.inr h1
  have hhi := hi_cases hr
  have hnw : ¬ waitPh r1.2 := by
    intro hw
    rcases hpc' with h1 | h1
    · exact (any_out h1).1 hw
    · unfold waitPh at hw; omega
  have hcov' : Cov { s with g := r1.1, cpu := upd s.cpu j r1.2 } R0 :=
    hcov.step h.sqle j r1.1 r1.2 (Or.inl hseq) (fun _ hw => absurd hw (not_win hany))
      (fun hw => absurd hw hnw)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k r' hr' (hk : r'.inS (upd s.cpu j r1.2 k).pc = true)
    show ∃ R0, Cov _ R0 ∧ RunX r'.hi r'.B R0 r1.1 (upd s.cpu j r1.2 k)
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at hk ⊢
      rcases hnext with ⟨h1, hrn⟩ | ⟨h1, _⟩
      · rw [← reg_same hr hr' h1 hk]; exact ⟨R0, hcov', hrn⟩
      · have := (reg_ok hr').sub _ hk
        rw [h1, ok.eout] at this; cases this
    · simp only [upd_apply, hkj, ite_false] at hk
      have := hothA k hkj
      rw [(reg_ok hr').sub _ hk] at this; cases this
  · intro hq
    have hj' : inAny r1.2.pc = false := by have := hq j; simpa [upd_apply] using this
    rcases hnext with ⟨h1, _⟩ | ⟨h1, hex⟩
    · rw [ok.sub _ h1] at hj'; cases hj'
    · intro rd hw hRd
      rcases hex.mono _ hRd with h2 | ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact hcov' rd hw h2
      · right; refine ⟨j, ?_⟩
        show inWin (upd s.cpu j r1.2 j)
        simp only [upd_apply, ite_true]
        exact Or.inl ⟨Or.inl (h1.trans h2), h3⟩
      · right; refine ⟨j, ?_⟩
        show inWin (upd s.cpu j r1.2 j)
        simp only [upd_apply, ite_true]
        exact Or.inr (Or.inr (Or.inl ⟨Or.inl (h1.trans h2), h3⟩))
  · intro k (hk : (upd s.cpu j r1.2 k).pc = 347)
    show (upd s.cpu j r1.2 k).l "rdo" = 0 → rdy r1.1 (key (upd s.cpu j r1.2 k).l) = false
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at hk ⊢
      rcases hnext with ⟨h1, _⟩ | ⟨h1, hex⟩
      · have := (any_out (ok.sub _ h1)).2.2.2.2.1; omega
      · exact hex.unready (h1.symm.trans hk)
    · simp only [upd_apply, hkj, ite_false] at hk
      have := hothH k hkj; rw [hk] at this; exact absurd this (by decide)
  · intro k (hk : (upd s.cpu j r1.2 k).pc = 351 ∨ (upd s.cpu j r1.2 k).pc = 352 ∨
      (upd s.cpu j r1.2 k).pc = 353 ∨ (upd s.cpu j r1.2 k).pc = 357 ∨
      (upd s.cpu j r1.2 k).pc = 358)
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at hk
      rcases hpc' with h1 | h1
      · have := (any_out h1).2.2.2.2.1; omega
      · omega
    · simp only [upd_apply, hkj, ite_false] at hk
      have := hothH k hkj
      rcases hk with hk | hk | hk | hk | hk <;> rw [hk] at this <;>
        exact absurd this (by decide)
  · intro k (hk : waitPh (upd s.cpu j r1.2 k))
    show (upd s.cpu j r1.2 k).l "sq" ≤ r1.1 "seq" 0
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at hk; exact absurd hk hnw
    · simp only [upd_apply, hkj, ite_false] at hk ⊢
      have := h.sqle k hk; omega
  · intro k (hk : (upd s.cpu j r1.2 k).pc = 450 ∨ (upd s.cpu j r1.2 k).pc = 456 ∨
      (upd s.cpu j r1.2 k).pc = 490)
    show isSetL (upd s.cpu j r1.2 k).l
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at hk ⊢
      rcases hnext with ⟨h1, _⟩ | ⟨h1, hex⟩
      · have := any_out (ok.sub _ h1); omega
      · exact hex.setl (by omega)
    · simp only [upd_apply, hkj, ite_false] at hk
      have := hothH k hkj
      rcases hk with hk | hk | hk <;> rw [hk] at this <;> exact absurd this (by decide)

/-- One CPU, outside the calls, moves. -/
theorem InvW.move {s : Sys N} (h : InvW s) (j : Fin N) (g' : Store) (c' : Cpu)
    (hj : inAny (s.cpu j).pc = false) (hag : AgreeOff DW s.g g')
    (hseq : g' "seq" 0 = s.g "seq" 0 ∨ g' "seq" 0 = s.g "seq" 0 + 1)
    (hwin : g' "seq" 0 = s.g "seq" 0 → inWin (s.cpu j) → inWin c')
    (hwt : waitPh c' → c'.l "sq" ≤ g' "seq" 0 ∧
      ((waitPh (s.cpu j) ∧ key c'.l = key (s.cpu j).l ∧ c'.l "sq" = (s.cpu j).l "sq") ∨
       ((∀ k : Fin N, inAny (s.cpu k).pc = false) ∧ rdy s.g (key c'.l) = false)))
    (hent : ∀ r : Region, r ∈ regions → r.inS c'.pc = true →
      (∀ k : Fin N, inAny (s.cpu k).pc = false) ∧ RunX r.hi r.B (rdy g') g' c')
    (he0 : c'.pc = 347 → c'.l "rdo" = 0 → rdy g' (key c'.l) = false)
    (he1 : (c'.pc = 351 ∨ c'.pc = 352 ∨ c'.pc = 353 ∨ c'.pc = 357 ∨ c'.pc = 358) →
      rdy g' (key c'.l) = false)
    (hsl : (c'.pc = 450 ∨ c'.pc = 456 ∨ c'.pc = 490) → isSetL c'.l) :
    InvW { s with g := g', cpu := upd s.cpu j c' } := by
  have hrd := rdy_agree hag
  have hsle : s.g "seq" 0 ≤ g' "seq" 0 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k r hr (hk : r.inS (upd s.cpu j c' k).pc = true)
    show ∃ R0, Cov _ R0 ∧ RunX r.hi r.B R0 g' (upd s.cpu j c' k)
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at hk ⊢
      obtain ⟨hq0, hrx⟩ := hent r hr hk
      refine ⟨rdy g', ?_, hrx⟩
      rw [hrd]
      exact (h.quiet hq0).step h.sqle k g' c' hseq hwin
        (fun hw => absurd hw (any_out ((reg_ok hr).sub _ hk)).1)
    · simp only [upd_apply, hkj, ite_false] at hk ⊢
      obtain ⟨R0, hcov, hrx⟩ := h.run k r hr hk
      refine ⟨R0, ?_, hrx.congr (reg_ok hr).closed hk hag⟩
      refine hcov.step h.sqle j g' c' hseq hwin (fun hw => ?_)
      rcases (hwt hw).2 with h1 | h1
      · exact Or.inl h1
      · have := h1.1 k; rw [(reg_ok hr).sub _ hk] at this; cases this
  · intro hq
    have hq0 : ∀ k : Fin N, inAny (s.cpu k).pc = false := by
      intro k; by_cases hkj : k = j
      · subst hkj; exact hj
      · have := hq k; simpa [upd_apply, hkj] using this
    have := (h.quiet hq0).step h.sqle j g' c' hseq hwin (fun hw => by
      rcases (hwt hw).2 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1.2)
    show Cov _ (rdy g'); rw [hrd]; exact this
  · intro k (hk : (upd s.cpu j c' k).pc = 347)
    show (upd s.cpu j c' k).l "rdo" = 0 → rdy g' (key (upd s.cpu j c' k).l) = false
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at hk ⊢; exact he0 hk
    · simp only [upd_apply, hkj, ite_false] at hk ⊢
      rw [hrd]; exact h.ex0 k hk
  · intro k (hk : (upd s.cpu j c' k).pc = 351 ∨ (upd s.cpu j c' k).pc = 352 ∨
      (upd s.cpu j c' k).pc = 353 ∨ (upd s.cpu j c' k).pc = 357 ∨ (upd s.cpu j c' k).pc = 358)
    show rdy g' (key (upd s.cpu j c' k).l) = false
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at hk ⊢; exact he1 hk
    · simp only [upd_apply, hkj, ite_false] at hk ⊢
      rw [hrd]; exact h.ex1 k hk
  · intro k (hk : waitPh (upd s.cpu j c' k))
    show (upd s.cpu j c' k).l "sq" ≤ g' "seq" 0
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at hk ⊢; exact (hwt hk).1
    · simp only [upd_apply, hkj, ite_false] at hk ⊢
      have := h.sqle k hk; omega
  · intro k (hk : (upd s.cpu j c' k).pc = 450 ∨ (upd s.cpu j c' k).pc = 456 ∨
      (upd s.cpu j c' k).pc = 490)
    show isSetL (upd s.cpu j c' k).l
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at hk ⊢; exact hsl hk
    · simp only [upd_apply, hkj, ite_false] at hk ⊢; exact h.setl k hk

/-! ## The instructions outside the calls, by a table -/

/-- The lock's words: what an instruction outside the calls writes,
but for the two counts of the sequence word. -/
def DQ (x : String) : Bool := x == "current" || x == "state" || x == "owner"

/-- What this invariant needs of an instruction outside the calls and
each pc it can go to: only the two counts write the sequence word; a
wake on its way goes on to its count with what it goes by kept; the
waiting reader's pcs are entered at the reading of the word and keep
the key and the value read; the pcs of a read not answered are
entered at the branch on its answer; tty_ioctl's settings are reached
through the test of the request, which is kept. -/
def tblW (p : Nat) (ins : Instr) : Bool :=
  (p == 242 || p == 515 || writesD DQ (some ins)) &&
  (succs p ins).all (fun q =>
    (!(p == 239 || p == 240) || (q == p + 1 && keeps ["wake"] ins)) &&
    (!(p == 490) || (q == 513 && keeps ["req"] ins)) &&
    (!(p == 513) || (q == 514 && keeps ["req"] ins)) &&
    (!(359 ≤ q && q ≤ 365) ||
      ((359 ≤ p && p ≤ 365 && keeps ["n", "vmin", "vtime", "sq"] ins) ||
        (p == 358 && keeps ["n", "vmin", "vtime"] ins))) &&
    !(q == 347) &&
    (!(q == 351 || q == 352 || q == 353 || q == 357 || q == 358) ||
      (((p == 351 || p == 352 || p == 353 || p == 357) && keeps ["n", "vmin", "vtime"] ins) ||
        p == 347)) &&
    !(q == 456) && !(q == 490) && (!(q == 450) || p == 449) &&
    (!(q == 451 || q == 457) || ((p == 450 || p == 456) && keeps ["req"] ins)))

theorem tblW_ok :
    (List.range 529).all (fun p => inAny p ||
      (match progR[p]? with
       | some ins => tblW p ins
       | none => false)) = true := by decide +kernel

theorem tblW_at {p : Nat} (hlt : p < 529) (h1 : inAny p = false) :
    ∃ ins, progR[p]? = some ins ∧ tblW p ins = true := by
  have := (List.all_eq_true.1 tblW_ok) p (List.mem_range.2 hlt)
  rw [h1] at this
  cases hi : progR[p]? with
  | none => rw [hi] at this; simp at this
  | some ins => rw [hi] at this; exact ⟨ins, rfl, by simpa using this⟩

theorem at_242 : progR[242]? = some (.fetchAdd "_" (Ref.at "seq" (.lit 0)) (.lit 1)) := by
  decide +kernel
theorem at_514 : progR[515]? = some (.fetchAdd "_" (Ref.at "seq" (.lit 0)) (.lit 1)) := by
  decide +kernel
theorem at_358 : progR[358]? = some (.load "sq" (Ref.scalar "seq")) := by decide +kernel
theorem at_448 : progR[449]? = some (.br isSet 491) := by decide +kernel
theorem at_513 : progR[514]? = some (.br isSet 517) := by decide +kernel

theorem isSet_eval {c : Cpu} : isSet.eval c = true ↔ isSetL c.l := by
  simp [isSet, rq, Cond.eval, Expr.eval, isSetL, v]

/-- A branch whose condition holds goes on. -/
theorem br_true (g : Store) (c : Cpu) (v : Nat) (cnd : Cond) (t : Nat)
    (h : cnd.eval c = true) :
    (execInstr g c v (.br cnd t)).2.pc = c.pc + 1 ∧ (execInstr g c v (.br cnd t)).2.l = c.l := by
  simp [execInstr, h]

/-- A branch that did not go on found its condition false. -/
theorem br_off (g : Store) (c : Cpu) (v : Nat) (cnd : Cond) (t : Nat)
    (h : (execInstr g c v (.br cnd t)).2.pc ≠ c.pc + 1) :
    cnd.eval c = false ∧ (execInstr g c v (.br cnd t)).2.l = c.l := by
  refine ⟨?_, rfl⟩
  simp only [execInstr] at h
  cases hc : cnd.eval c with
  | false => rfl
  | true => rw [hc] at h; simp at h

/-- A call entered at its first instruction, with the terminal well
formed and, for tty_ioctl's settings, the request one that sets. -/
theorem enterX {r : Region} (hr : r ∈ regions) {g : Store} {c : Cpu}
    (hin : r.inS c.pc = true) (he : entryP c.pc = true) (hg : Good g)
    (hset : (c.pc = 451 ∨ c.pc = 457) → isSetL c.l) : RunX r.hi r.B (rdy g) g c := by
  have h1 := inS_iff.1 hin
  have h2 : c.pc = 16 ∨ c.pc = 283 ∨ c.pc = 383 ∨ c.pc = 451 ∨ c.pc = 457 ∨ c.pc = 502 := by
    simpa [entryP, or_assoc] using he
  rcases mem_regions hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact enter1 (by simp only [reg1] at h1; omega) hg
  · exact enter2 (by simp only [reg2] at h1; omega) hg
  · exact enter3 (by simp only [reg3] at h1; omega) hg
  · have hp : c.pc = 451 := by simp only [reg4] at h1; omega
    exact enter4 hp hg (hset (Or.inl hp))
  · have hp : c.pc = 457 := by simp only [reg5] at h1; omega
    exact enter5 hp hg (hset (Or.inr hp))
  · exact enter6 (by simp only [reg6] at h1; omega) hg

/-- A step outside the calls, by what the two tables say of its
instruction. -/
theorem step_outW {s : Sys N} {j : Fin N} {v : Nat} (hR : InvR s)
    (hR' : InvR (step progR s j v)) (h : InvW s) (hlt : (s.cpu j).pc < 529)
    (hn : inAny (s.cpu j).pc = false) : InvW (step progR s j v) := by
  obtain ⟨ins, hi, ht⟩ := tbl_at hlt hn
  obtain ⟨ins2, hi2, htw⟩ := tblW_at hlt hn
  have e : ins2 = ins := by rw [hi] at hi2; exact (Option.some.inj hi2).symm
  subst e
  simp only [tbl, Bool.and_eq_true, List.all_eq_true] at ht
  obtain ⟨⟨hplain, hw⟩, hnx⟩ := ht
  simp only [tblW, Bool.and_eq_true, List.all_eq_true] at htw
  obtain ⟨hwq, hnxw⟩ := htw
  have hag0 : AgreeOff DW s.g (step progR s j v).g := step_writesD v (by rw [hi2]; exact hw)
  have hseq0 : (s.cpu j).pc ≠ 242 → (s.cpu j).pc ≠ 515 →
      (step progR s j v).g "seq" 0 = s.g "seq" 0 := by
    intro h1 h2
    have hq : writesD DQ progR[(s.cpu j).pc]? = true := by
      rw [hi2]; simpa [h1, h2] using hwq
    exact step_writesD (D := DQ) v hq "seq" 0 (by decide)
  rw [step_plain hi2 hplain] at hag0 hseq0 ⊢
  have hq := hnx _ (exec_succs s.g (s.cpu j) v ins2)
  have hqw := hnxw _ (exec_succs s.g (s.cpu j) v ins2)
  have hkeep : ∀ {L : List String}, keeps L ins2 = true → ∀ x, x ∈ L →
      (execInstr s.g (s.cpu j) v ins2).2.l x = (s.cpu j).l x :=
    fun hk x hx => Wait.exec_keeps s.g (s.cpu j) v (keeps_def hk hx)
  have hbr : ∀ {p : Nat} {cnd : Cond} {t : Nat}, (s.cpu j).pc = p →
      progR[p]? = some (.br cnd t) →
      ((execInstr s.g (s.cpu j) v ins2).2.pc = p + 1 → t ≠ p + 1 → cnd.eval (s.cpu j) = true) ∧
      ((execInstr s.g (s.cpu j) v ins2).2.pc ≠ p + 1 → cnd.eval (s.cpu j) = false) ∧
      (cnd.eval (s.cpu j) = true → (execInstr s.g (s.cpu j) v ins2).2.pc = p + 1) ∧
      (execInstr s.g (s.cpu j) v ins2).2.l = (s.cpu j).l := by
    intro p cnd t hp hat
    rw [hp, hat] at hi2
    have e : ins2 = .br cnd t := (Option.some.inj hi2).symm
    subst e
    refine ⟨fun hpc htn => (br_on s.g (s.cpu j) v cnd t (by rw [hpc, hp])
      (by rw [hp]; exact htn)).1, fun hpc => (br_off s.g (s.cpu j) v cnd t (by rw [hp]; exact hpc)).1,
      fun hc => by rw [← hp]; exact (br_true s.g (s.cpu j) v cnd t hc).1, rfl⟩
  have hadd : ((s.cpu j).pc = 242 ∨ (s.cpu j).pc = 515) →
      (execInstr s.g (s.cpu j) v ins2).1 "seq" 0 = s.g "seq" 0 + 1 := by
    intro hp
    have hat : progR[(s.cpu j).pc]? = some (.fetchAdd "_" (Ref.at "seq" (.lit 0)) (.lit 1)) := by
      rcases hp with hp | hp <;> rw [hp]
      · exact at_242
      · exact at_514
    rw [hat] at hi2
    have e : ins2 = _ := (Option.some.inj hi2).symm
    subst e
    simp [execInstr, Expr.eval, Ref.eval_at, Ref.at_name, Ref.at, Ref.eval, Store.set_def]
  have hload : (s.cpu j).pc = 358 →
      (execInstr s.g (s.cpu j) v ins2).2.l "sq" = s.g "seq" 0 := by
    intro hp
    rw [hp, at_358] at hi2
    have e : ins2 = _ := (Option.some.inj hi2).symm
    subst e
    simp [execInstr, Ref.eval, Ref.scalar, upd_apply]
  generalize execInstr s.g (s.cpu j) v ins2 = r at hR' hag0 hseq0 hq hqw hkeep hbr hadd hload ⊢
  obtain ⟨⟨⟨⟨⟨hok, _⟩, _⟩, _⟩, _⟩, _⟩ := hq
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩, t8⟩, t9⟩, t10⟩ := hqw
  have hrd := rdy_agree hag0
  -- the others, when this CPU has the lock in hand outside the calls
  have hothers : holdP (s.cpu j).pc = true → ∀ k : Fin N, inAny (s.cpu k).pc = false := by
    intro hp k
    by_cases hkj : k = j
    · subst hkj; exact hn
    · cases hck : inAny (s.cpu k).pc with
      | false => rfl
      | true =>
        exact absurd (excl hR.abs (heldT_iff.2 (Or.inr hck)) (heldT_iff.2 (Or.inl hp))) hkj
  have hkey : keeps ["n", "vmin", "vtime"] ins2 = true → key r.2.l = key (s.cpu j).l := by
    intro hk
    simp [key, hkeep hk "n" (by decide), hkeep hk "vmin" (by decide), hkeep hk "vtime" (by decide)]
  refine InvW.move h j r.1 r.2 hn hag0 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · by_cases hp : (s.cpu j).pc = 242 ∨ (s.cpu j).pc = 515
    · exact Or.inr (hadd hp)
    · exact Or.inl (hseq0 (fun e => hp (Or.inl e)) (fun e => hp (Or.inr e)))
  · intro hs hwn
    rcases hwn with ⟨hp3, hwk⟩ | hp | ⟨hp3, hset⟩ | hp
    · rcases hp3 with hp | hp | hp
      · have := imp_of_bor t1 (by simp [hp])
        simp only [Bool.and_eq_true, beq_iff_eq] at this
        exact Or.inl ⟨Or.inr (Or.inl (by rw [this.1, hp])), by
          rw [hkeep this.2 "wake" (by decide)]; exact hwk⟩
      · have := imp_of_bor t1 (by simp [hp])
        simp only [Bool.and_eq_true, beq_iff_eq] at this
        exact Or.inl ⟨Or.inr (Or.inr (by rw [this.1, hp])), by
          rw [hkeep this.2 "wake" (by decide)]; exact hwk⟩
      · have := (hbr hp RW.at_241).2.2.1 (by simpa [Cond.eval, Expr.eval] using hwk)
        exact Or.inr (Or.inl this)
    · have := hadd (Or.inl hp); omega
    · rcases hp3 with hp | hp | hp
      · have := imp_of_bor t2 (by simp [hp])
        simp only [Bool.and_eq_true, beq_iff_eq] at this
        exact Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inl this.1),
          hset.congr (hkeep this.2 "req" (by decide))⟩))
      · have := imp_of_bor t3 (by simp [hp])
        simp only [Bool.and_eq_true, beq_iff_eq] at this
        exact Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr this.1),
          hset.congr (hkeep this.2 "req" (by decide))⟩))
      · have := (hbr hp at_513).2.2.1 (isSet_eval.2 hset)
        exact Or.inr (Or.inr (Or.inr this))
    · have := hadd (Or.inr hp); omega
  · intro hwt
    have := imp_of_bor t4 (by unfold waitPh at hwt; simp; omega)
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    rcases this with ⟨⟨h1, h2⟩, hk⟩ | ⟨hp, hk⟩
    · have hsq : r.2.l "sq" = (s.cpu j).l "sq" := hkeep hk "sq" (by decide)
      have hle := h.sqle j ⟨h1, h2⟩
      have hs : r.1 "seq" 0 = s.g "seq" 0 := hseq0 (by omega) (by omega)
      refine ⟨by omega, Or.inl ⟨⟨h1, h2⟩, ?_, hsq⟩⟩
      simp [key, hkeep hk "n" (by decide), hkeep hk "vmin" (by decide),
        hkeep hk "vtime" (by decide)]
    · have hs : r.1 "seq" 0 = s.g "seq" 0 := hseq0 (by omega) (by omega)
      refine ⟨by rw [hload hp, hs]; exact Nat.le_refl _, Or.inr ⟨hothers (by rw [hp]; decide), ?_⟩⟩
      rw [hkey hk]
      exact h.ex1 j (Or.inr (Or.inr (Or.inr (Or.inr hp))))
  · intro rg hrg hin
    have ok := reg_ok hrg
    have hany := ok.sub _ hin
    have hheld : heldT r.2.pc = true := heldT_iff.2 (Or.inr hany)
    cases hp : holdP (s.cpu j).pc with
    | true =>
      simp only [okNext, hp, ite_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
      rcases hok with (hq | hq) | hq
      · rw [(any_plain hany).1] at hq; cases hq
      · rw [hheld] at hq; cases hq
      · refine ⟨hothers hp, enterX hrg hin hq (good_agree hag0 (hR.hold j hp)) ?_⟩
        intro h45
        have := imp_of_bor t10 (by simpa using h45)
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
        refine (h.setl j ?_).congr (hkeep this.2 "req" (by decide))
        rcases this.1 with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
    | false =>
      simp only [okNext, hp, Bool.false_eq_true, ite_false, Bool.or_eq_true,
        Bool.not_eq_true'] at hok
      rcases hok with hq | hq
      · rw [hheld] at hq; cases hq
      · have := acq_hold hq
        rw [(any_plain hany).1] at this; cases this
  · intro hp
    simp [hp] at t5
  · intro hp
    have := imp_of_bor t6 (by simpa [or_assoc] using hp)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
    rcases this with ⟨hp0, hk⟩ | hp0
    · rw [hrd, hkey hk]
      refine h.ex1 j ?_
      rcases hp0 with ((h1 | h1) | h1) | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    · obtain ⟨_, hoff, _, hl⟩ := hbr hp0 RW.at_347
      have hz : (s.cpu j).l "rdo" = 0 := by
        have := hoff (by omega)
        simpa [Cond.eval, Expr.eval] using this
      rw [hrd, hl]
      exact h.ex0 j hp0 hz
  · intro hp
    rcases hp with hp | hp | hp
    · have hp0 : (s.cpu j).pc = 449 := by simpa using imp_of_bor t9 (by simp [hp])
      obtain ⟨hon, _, _, hl⟩ := hbr hp0 at_448
      rw [hl]
      exact isSet_eval.1 (hon hp (by decide))
    · simp [hp] at t7
    · simp [hp] at t8

theorem inv_stepW {s : Sys N} (j : Fin N) (v : Nat) (hR : InvR s) (h : InvW s) :
    InvW (step progR s j v) := by
  have hR' := inv_step s j v hR
  cases hany : inAny (s.cpu j).pc with
  | true =>
    obtain ⟨r, hr, hS⟩ := any_reg hany
    exact step_regionW hR' h hr hS
  | false =>
    by_cases hlt : (s.cpu j).pc < 529
    · exact step_outW hR hR' h hlt hany
    · have hnone : progR[(s.cpu j).pc]? = none :=
        List.getElem?_eq_none (by rw [progR_len]; omega)
      simp only [step, hnone]; exact h

theorem inv_initW : InvW (init N) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k r hr h
    rcases mem_regions hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [init, Region.inS, reg1, reg2, reg3, reg4, reg5, reg6] at h
  · intro _ r hw; simp [init, waitPh] at hw
  · intro k h; simp [init] at h
  · intro k h; simp [init] at h
  · intro k h; simp [init, waitPh] at h
  · intro k h; simp [init] at h

/-! ## The theorems -/

theorem reach_invW {s : Sys N} (h : Reach progR (init N) s) : InvR s ∧ InvW s :=
  Reach.inv (P := fun s => InvR s ∧ InvW s) ⟨inv_init, inv_initW⟩
    (fun s k v hs => ⟨inv_step s k v hs.1, inv_stepW k v hs.1 hs.2⟩) h

/-- No lost wakeup. With no CPU inside a call of the discipline, a
reader that was not answered, anywhere from its reading of the
sequence word to the end of its wait, while the terminal holds what a
read of its count with the VMIN and VTIME of its call is answered
with, finds the word no longer the one it read, so that its wait
returns or never sleeps; or a wake is on its way: a CPU between the
end of a byte's call that reported one and its count of the word, or
between the end of new settings and theirs. -/
theorem no_lost_wakeup {s : Sys N} (h : Reach progR (init N) s)
    (hq : ∀ k : Fin N, inAny (s.cpu k).pc = false) (r : Fin N) (hw : waitPh (s.cpu r))
    (hrd : rdy s.g (key (s.cpu r).l) = true) :
    s.g "seq" 0 ≠ (s.cpu r).l "sq" ∨ ∃ k : Fin N, inWin (s.cpu k) :=
  (reach_invW h).2.quiet hq r hw hrd

/-- The same while a CPU is inside a call, of the state its run alone
ends in: what could be answered when the call was entered is covered
now, and the run adds to it only by a byte's reported wake or by new
settings, whose CPU is then a wake on its way. -/
theorem no_lost_wakeup_held {s : Sys N} (h : Reach progR (init N) s) (k : Fin N) {r : Region}
    (hr : r ∈ regions) (hS : r.inS (s.cpu k).pc = true) :
    ∃ R0, Cov s R0 ∧ RunX r.hi r.B R0 s.g (s.cpu k) :=
  (reach_invW h).2.run k r hr hS

/-- The sequence word only counts up: a reader's value, once behind,
stays behind. -/
theorem seq_ahead {s : Sys N} (h : Reach progR (init N) s) (k : Fin N) (hw : waitPh (s.cpu k)) :
    (s.cpu k).l "sq" ≤ s.g "seq" 0 :=
  (reach_invW h).2.sqle k hw

/-- A read that was not answered, at tty_read's lines between its
call and its reading of the sequence word, is not one the terminal
would answer: the word it then reads is read in the section in which
it found nothing. -/
theorem unanswered {s : Sys N} (h : Reach progR (init N) s) (k : Fin N)
    (hp : (s.cpu k).pc = 352 ∨ (s.cpu k).pc = 353 ∨ (s.cpu k).pc = 358) :
    rdy s.g (key (s.cpu k).l) = false :=
  (reach_invW h).2.ex1 k (by
    rcases hp with h1 | h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h1))))

/-- info: 'Devices.Tty.RWait.no_lost_wakeup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_lost_wakeup

/-- info: 'Devices.Tty.RWait.no_lost_wakeup_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_lost_wakeup_held

end Devices.Tty.RWait
