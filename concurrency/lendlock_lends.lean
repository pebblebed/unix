-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_whole

/-!
# concurrency/lendlock_lends.lean

The walk's hop, of lendlock.lean's listing (PLAN.md, G8g): the third
part of the cover, after `level_covers` (lendlock_level.lean) and
`quiet_lends` (lendlock_busy.lean). Proofs only: the listing is as
it was.

  `lent_queued`    A thread that b's record lends to and that is
                   itself enrolled on a lock, past the store of its
                   level (78), is queued there at least as well as
                   what `b` lends it, `tpri[o] ≤ tepri[b]`, whenever
                   no walker that lent to it at `b` is on its way to
                   raise it (`hopWit`).
  `lent_queued_pc` The same with the window a pc and a lock: no
                   walker at 119 to 212 standing at `b`.
  `hop_travels`    With `level_quiet`: no chain held on `b` and no
                   such walker, a thread enrolled on `b` and the
                   thread `b` lends to, itself enrolled, give the
                   second queued at the first's level or better.

The window (`HopWit`): walker `c` stands at `b` (`x`), its thread
(`o`) is the one lent to, its level (`p`) is at least as good as
what `b` lends, and it is past its lend (119 to 159), or past its
read of the lock `o` sleeps on with `o` still enrolled there (160 to
212 but for the walk's ways out: 166, 179 to 182, 186 to 188, 192
and 193); and, once it has read the count of `o` (159), the count
is as it read it: `o` has not enrolled since. It is the family's
`hopWit` (lend_walk2_epoch.lean) and the simulator's `J:`
(lendlock_sim.py), at this listing's pcs.

Why it holds is one more layer, `HInv`, on the layers under it. Of
a record `b` lending to a thread `o` enrolled on a lock, one of two
things is so (`Hop`):

  `Direct`   `o` has not read past b's level: its scan of its own
             counts (51 to 61) stands at or before `tepri[b]`, and
             at that level reads the count standing (`lends_counted`:
             `back` is read first and `lent` only grows); or its
             result (57, 62), the level it queues at (63 to 77) and
             then its queued level `tpri[o]` (78 to 223) is at least
             as good as `tepri[b]`.
  `HopWit`   a walker is on its way to raise `o`, as above.

A loan is made or raised to an enrolled thread only by a walk (118,
123, 147), which is then the witness; the release's lend_inherit
(324, 329) lends to the thread it has popped, enrolled nowhere
(`popped`). A witness ends by raising `o` (212), by finding it
queued well enough already (184, 191), or because `o` is no longer
enrolled where it was; it does not end at the walk's comparison of
the count (178), which a fresh witness passes: the per-CPU clauses
`mlRd` and `e1Rd` are for that (under the hop's chain the second
read of `on[o]` and of the count are the words themselves while `o`
is enrolled there, since `o` enrols and counts only under that
chain). A thread that enrols afresh (38, 39) stands before its scan,
where `Direct` holds of every level. `tpri[o]` is only lowered while
`o` sleeps (212): `qRd` and `upL`, the walk's read of the level and
that the level it asks is better. Those two are lendlock_move.lean's
`qRead` and `up` proved again here, on `OnK`'s neighbour `move_on`
(lendlock_level.lean): that module could not be imported beside
lendlock_whole.lean when this was written, since turnstile2_fifo.lean
and turnstile2_tso.lean each declared a `Concurrency.Turnstile2.
lts_keep` (PLAN.md, G8g; apart since G8m, lendlock_all.lean).

NOT as the family has it (lend_walk2_hop.lean, lend_walk2_epoch.
lean), and why. The statement was not found false of the listing;
four things differ.
(1) The sleeper's range. The family asks 58 ≤ pc ≤ 174 of the thread
lent to: its enqueue is one instruction there. Here the level is a
plain store at the end of the append (77), so the thread is asked to
be past it, 78 ≤ pc; the upper end is `asleep_above` (a thread whose
`on` word names a lock is in 39 to 223).
(2) The spin. A thread woken and lent to by the release may lose the
lock and spin (18 to 21, 225) with the loan standing. It is enrolled
nowhere then (`on` is 0: the waker cleared it, 279), so the theorem
does not speak of it; when it enrols again on the same lock it
gives the loan back (42 to 48) before its scan.
(3) The fast-path release. A release that reads the flag as 0
(237, 238) gives nothing back; but then the record does not lend to
it (`cand_slow`), and the theorem's thread is enrolled, not
releasing. Nothing in this layer reads the flag.
(4) The window is narrower than the family's by the ways out: a
walker that has left by 166, 179, 186 or 192 is no witness (the
family's stays one to its last pc).

Under x86-TSO the same of the drained view, by lendlock_tso.lean's
`sc_to_tso` (`lent_queued_tso`, `lent_queued_pc_tso`,
`hop_travels_tso`).

The step is lendlock_busy.lean's shape: `HInv.frame`, one table of
the text for the instructions that touch nothing the invariant reads
(`hOK`, `hq_tbl`), and a case each for the rest.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Concurrency.LendLock
open Model

variable {n : Nat} {s : Sys n}

/-! ## The invariant -/

/-- Thread `o`, on CPU `c`, has not read past level `e`, or has read
its level and it is at least as good as `e`. `tp` and `lent` are the
`tpri` and `lent` words. -/
structure Direct (tp lent : Nat → Nat) (c : Cpu) (o e : Nat) : Prop where
  scan : (c.pc = 52 ∨ c.pc = 53 ∨ c.pc = 56 ∨ c.pc = 60) → c.l "q" ≤ e
  bkRd : c.pc = 54 → c.l "q" ≤ e ∧ (e = c.l "q" → c.l "bk" < lent (o * 4 + c.l "q"))
  lnRd : c.pc = 55 → c.l "q" ≤ e ∧ (e = c.l "q" → c.l "bk" ≠ c.l "ln")
  nxt : (c.pc = 58 ∨ c.pc = 59) → c.l "q" < e
  base : c.pc = 61 → c.l "b" ≤ e
  res : (c.pc = 57 ∨ c.pc = 62) → c.l "r" ≤ e
  lvl : (63 ≤ c.pc ∧ c.pc ≤ 77) → c.l "p" ≤ e
  queued : (78 ≤ c.pc ∧ c.pc ≤ 223) → tp o ≤ e

/-- Past the walk's lend, to its read of where its thread sleeps. -/
abbrev wA (p : Nat) : Prop := 119 ≤ p ∧ p ≤ 159

/-- Past that read, on the way to the raise; the ways out apart. -/
abbrev wB (p : Nat) : Prop :=
  (160 ≤ p ∧ p ≤ 165) ∨ (168 ≤ p ∧ p ≤ 178) ∨ (183 ≤ p ∧ p ≤ 185) ∨ (189 ≤ p ∧ p ≤ 191) ∨
  (194 ≤ p ∧ p ≤ 212)

/-- CPU `c` is a walker that lent to `o` at `b`, at the level `b`
lends, and is on its way to raise `o`; and, once it has read the
count of `o`, `o` has not enrolled since. -/
def HopWit (g : Store) (c : Cpu) (b o : Nat) : Prop :=
  c.l "x" = b ∧ c.l "o" = o ∧ c.l "p" ≤ g "tepri" b ∧
  (wA c.pc ∨ (wB c.pc ∧ c.l "l2" = g "on" o)) ∧
  ((159 ≤ c.pc ∧ c.pc ≤ 212) → c.l "e0" = g "ep" o)

/-- The clause. -/
def Hop (s : Sys n) : Prop :=
  ∀ b (j : Fin n), s.g "inh" b = j.val + 1 → s.g "on" (j.val + 1) ≠ 0 →
    Direct (s.g "tpri") (s.g "lent") (s.cpu j) (j.val + 1) (s.g "tepri" b) ∨
    ∃ c : Fin n, HopWit s.g (s.cpu c) b (j.val + 1)

/-- The per-CPU clauses: lend_epri's thread is the CPU's own; and
the walk's reads under the hop's chain (where its thread sleeps, its
count, its level) are the words themselves while its thread is
enrolled on the hop's lock, and the level it asks is better than the
level read (lendlock_move.lean's `qRead` and `up`, which could not
be imported beside lendlock_tso.lean when this was written: both
families' roots declared a `lts_keep`). -/
structure HcOK (g : Store) (c : Cpu) : Prop where
  tScan : (50 ≤ c.pc ∧ c.pc ≤ 61) → c.l "t" = c.id + 1
  mlRd : (c.pc = 177 ∨ c.pc = 178) → g "on" (c.l "o") = c.l "l2" → c.l "ml" = c.l "l2"
  e1Rd : c.pc = 178 → g "on" (c.l "o") = c.l "l2" → c.l "e1" = g "ep" (c.l "o")
  qRd : (c.pc = 184 ∨ c.pc = 191) → g "on" (c.l "o") = c.l "l2" → c.l "q" = g "tpri" (c.l "o")
  upL : (c.pc = 185 ∨ (189 ≤ c.pc ∧ c.pc ≤ 212)) → g "on" (c.l "o") = c.l "l2" →
    c.l "p" < g "tpri" (c.l "o")

/-- **The hop's invariant.** -/
structure HInv (s : Sys n) : Prop where
  cpu : ∀ c, HcOK s.g (s.cpu c)
  hop : Hop s

/-- The window of `lent_queued_pc`: a walker between its lend at `b`
and its raise of the thread it lent to. -/
def hopWin (c : Cpu) (b : Nat) : Prop := 119 ≤ c.pc ∧ c.pc ≤ 212 ∧ c.l "x" = b

theorem HopWit.win {g : Store} {c : Cpu} {b o : Nat} (h : HopWit g c b o) : hopWin c b := by
  obtain ⟨h1, -, -, h4, -⟩ := h
  unfold hopWin
  rcases h4 with a | ⟨a, -⟩ <;> exact ⟨by omega, by omega, h1⟩

theorem Direct.mono {tp lent lent' : Nat → Nat} {c : Cpu} {o e : Nat} (h : Direct tp lent c o e)
    (hl : ∀ i, lent i ≤ lent' i) : Direct tp lent' c o e :=
  { h with bkRd := fun hp => ⟨(h.bkRd hp).1, fun he => Nat.lt_of_lt_of_le ((h.bkRd hp).2 he) (hl _)⟩ }

theorem Direct.lower {tp tp' lent : Nat → Nat} {c : Cpu} {o e : Nat} (h : Direct tp lent c o e)
    (ht : tp' o ≤ tp o) : Direct tp' lent c o e :=
  { h with queued := fun hp => Nat.le_trans ht (h.queued hp) }

/-- A CPU outside the scan and the append satisfies `Direct` of
every level but for the queued one. -/
theorem Direct.of_out {tp lent : Nat → Nat} {c : Cpu} {o e : Nat}
    (hout : ¬ (52 ≤ c.pc ∧ c.pc ≤ 77)) (hq : (78 ≤ c.pc ∧ c.pc ≤ 223) → tp o ≤ e) :
    Direct tp lent c o e := by
  constructor
  all_goals first
    | exact hq
    | (intro hp; exfalso; omega)

/-- `Direct` between two pcs past the store of the level. -/
theorem Direct.past {tp tp' lent lent' : Nat → Nat} {c c' : Cpu} {o e : Nat}
    (h : Direct tp lent c o e) (hp : 78 ≤ c.pc ∧ c.pc ≤ 223) (hp' : ¬ (52 ≤ c'.pc ∧ c'.pc ≤ 77))
    (ht : tp' o ≤ tp o) : Direct tp' lent' c' o e :=
  Direct.of_out hp' (fun _ => Nat.le_trans ht (h.queued hp))

/-! ## The frame -/

/-- **The clause across a step** of CPU `k`. Each pair after the
step (a record lending to an enrolled thread) is a pair of before
with the same level, and its thread's `on` and count as they were,
or is shown afresh (`hpair`). No other thread's level is raised
(`htp`), no count of loans lowered (`hlent`). Of the stepping CPU
the caller shows that it is `Direct` still where it was (`kD`), and
that where it was a witness it still is, or its thread is `Direct`
now (`kW`). -/
theorem Hop.frame (h : Hop s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hlent : ∀ i, s.g "lent" i ≤ g' "lent" i)
    (htp : ∀ j : Fin n, j ≠ k → g' "tpri" (j.val + 1) ≤ s.g "tpri" (j.val + 1))
    (hpair : ∀ b (j : Fin n), g' "inh" b = j.val + 1 → g' "on" (j.val + 1) ≠ 0 →
      (s.g "inh" b = j.val + 1 ∧ g' "on" (j.val + 1) = s.g "on" (j.val + 1) ∧
        g' "tepri" b = s.g "tepri" b ∧ g' "ep" (j.val + 1) = s.g "ep" (j.val + 1)) ∨
      Direct (g' "tpri") (g' "lent") (upd s.cpu k c' j) (j.val + 1) (g' "tepri" b) ∨
      HopWit g' c' b (j.val + 1))
    (kD : ∀ b, s.g "inh" b = k.val + 1 → s.g "on" (k.val + 1) ≠ 0 →
      Direct (s.g "tpri") (s.g "lent") (s.cpu k) (k.val + 1) (s.g "tepri" b) →
      Direct (g' "tpri") (g' "lent") c' (k.val + 1) (s.g "tepri" b))
    (kW : ∀ b (j : Fin n), s.g "inh" b = j.val + 1 → s.g "on" (j.val + 1) ≠ 0 →
      HopWit s.g (s.cpu k) b (j.val + 1) →
      HopWit s.g c' b (j.val + 1) ∨
      Direct (g' "tpri") (g' "lent") (upd s.cpu k c' j) (j.val + 1) (s.g "tepri" b)) :
    Hop { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  intro b j hi hon
  replace hi : g' "inh" b = j.val + 1 := hi
  replace hon : g' "on" (j.val + 1) ≠ 0 := hon
  show Direct (g' "tpri") (g' "lent") (upd s.cpu k c' j) (j.val + 1) (g' "tepri" b) ∨
    ∃ c : Fin n, HopWit g' (upd s.cpu k c' c) b (j.val + 1)
  rcases hpair b j hi hon with ⟨e1, e2, e3, e4⟩ | d | w
  · have hon0 : s.g "on" (j.val + 1) ≠ 0 := by rw [← e2]; exact hon
    have cg : ∀ c : Cpu, HopWit s.g c b (j.val + 1) → HopWit g' c b (j.val + 1) := by
      intro c ⟨a1, a2, a3, a4, a5⟩
      exact ⟨a1, a2, by rw [e3]; exact a3, by rw [e2]; exact a4, by rw [e4]; exact a5⟩
    rcases h b j e1 hon0 with d | ⟨c, w⟩
    · refine Or.inl ?_
      rw [e3]
      by_cases e : j = k
      · rw [e, upd_same]; rw [e] at d e1 hon0; exact kD b e1 hon0 d
      · rw [upd_ne _ _ _ _ e]
        exact (d.mono hlent).lower (htp j e)
    · by_cases e : c = k
      · rw [e] at w
        rcases kW b j e1 hon0 w with a | a
        · exact Or.inr ⟨k, by rw [upd_same]; exact cg _ a⟩
        · exact Or.inl (by rw [e3]; exact a)
      · exact Or.inr ⟨c, by rw [upd_ne _ _ _ _ e]; exact cg _ w⟩
  · exact Or.inl d
  · exact Or.inr ⟨k, by rw [upd_same]; exact w⟩

/-- A CPU's clauses in another memory: the two that read a word read
what they read. -/
theorem HcOK.mono {g g' : Store} {c : Cpu} (a : HcOK g c)
    (hw : hopNewP c.pc → g' "on" (c.l "o") = c.l "l2" →
      g "on" (c.l "o") = c.l "l2" ∧ g' "ep" (c.l "o") = g "ep" (c.l "o") ∧
      g' "tpri" (c.l "o") = g "tpri" (c.l "o")) : HcOK g' c := by
  refine ⟨a.tScan, fun hp e => ?_, fun hp e => ?_, fun hp e => ?_, fun hp e => ?_⟩
  · exact a.mlRd hp (hw (by unfold hopNewP; omega) e).1
  · obtain ⟨x1, x2, -⟩ := hw (by unfold hopNewP; omega) e
    rw [x2]; exact a.e1Rd hp x1
  · obtain ⟨x1, -, x3⟩ := hw (by unfold hopNewP; omega) e
    rw [x3]; exact a.qRd hp x1
  · obtain ⟨x1, -, x3⟩ := hw (by unfold hopNewP; omega) e
    rw [x3]; exact a.upL hp x1

/-- **The invariant across a step**: `Hop.frame`, the stepping CPU's
own clauses (`hcpu`), and that no other walker under a hop's chain
sees its thread's `on` word become the hop's lock, or its count or
level move while it is (`hoth`). -/
theorem HInv.frame (h : HInv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hcpu : HcOK g' c')
    (hoth : ∀ c : Fin n, c ≠ k → hopNewP (s.cpu c).pc →
      g' "on" ((s.cpu c).l "o") = (s.cpu c).l "l2" →
      s.g "on" ((s.cpu c).l "o") = (s.cpu c).l "l2" ∧
        g' "ep" ((s.cpu c).l "o") = s.g "ep" ((s.cpu c).l "o") ∧
        g' "tpri" ((s.cpu c).l "o") = s.g "tpri" ((s.cpu c).l "o"))
    (hlent : ∀ i, s.g "lent" i ≤ g' "lent" i)
    (htp : ∀ j : Fin n, j ≠ k → g' "tpri" (j.val + 1) ≤ s.g "tpri" (j.val + 1))
    (hpair : ∀ b (j : Fin n), g' "inh" b = j.val + 1 → g' "on" (j.val + 1) ≠ 0 →
      (s.g "inh" b = j.val + 1 ∧ g' "on" (j.val + 1) = s.g "on" (j.val + 1) ∧
        g' "tepri" b = s.g "tepri" b ∧ g' "ep" (j.val + 1) = s.g "ep" (j.val + 1)) ∨
      Direct (g' "tpri") (g' "lent") (upd s.cpu k c' j) (j.val + 1) (g' "tepri" b) ∨
      HopWit g' c' b (j.val + 1))
    (kD : ∀ b, s.g "inh" b = k.val + 1 → s.g "on" (k.val + 1) ≠ 0 →
      Direct (s.g "tpri") (s.g "lent") (s.cpu k) (k.val + 1) (s.g "tepri" b) →
      Direct (g' "tpri") (g' "lent") c' (k.val + 1) (s.g "tepri" b))
    (kW : ∀ b (j : Fin n), s.g "inh" b = j.val + 1 → s.g "on" (j.val + 1) ≠ 0 →
      HopWit s.g (s.cpu k) b (j.val + 1) →
      HopWit s.g c' b (j.val + 1) ∨
      Direct (g' "tpri") (g' "lent") (upd s.cpu k c' j) (j.val + 1) (s.g "tepri" b)) :
    HInv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine ⟨fun c => ?_, h.hop.frame k c' g' hlent htp hpair kD kW⟩
  show HcOK g' (upd s.cpu k c' c)
  by_cases e : c = k
  · rw [e, upd_same]; exact hcpu
  · rw [upd_ne _ _ _ _ e]; exact (h.cpu c).mono (hoth c e)

/-! ## The table -/

def dScan (p : Nat) : Bool := p == 52 || p == 53 || p == 56 || p == 60
def dBk (p : Nat) : Bool := p == 54
def dLn (p : Nat) : Bool := p == 55
def dNxt (p : Nat) : Bool := p == 58 || p == 59
def dBase (p : Nat) : Bool := p == 61
def dRes (p : Nat) : Bool := p == 57 || p == 62
def dLvl (p : Nat) : Bool := rg 63 77 p
def dQ (p : Nat) : Bool := rg 78 223 p
def hTs (p : Nat) : Bool := rg 50 61 p
def hMl (p : Nat) : Bool := rg 177 178 p
def hE1 (p : Nat) : Bool := p == 178
def hQr (p : Nat) : Bool := p == 184 || p == 191
def hUp (p : Nat) : Bool := p == 185 || rg 189 212 p

/-- A step from `p` to `q` that defines `d` keeps `Direct`: it
enters no range, and assigns no local a clause
it stays in reads. -/
def hStay (p q : Nat) (d : Option String) : Bool :=
  stayOK dScan ["q"] p q d &&
  stayOK dBk ["q", "bk"] p q d &&
  stayOK dLn ["q", "bk", "ln"] p q d &&
  stayOK dNxt ["q"] p q d &&
  stayOK dBase ["b"] p q d &&
  stayOK dRes ["r"] p q d &&
  stayOK dLvl ["p"] p q d &&
  stayOK dQ [] p q d

/-- The same of the per-CPU clauses. -/
def cStay (p q : Nat) (d : Option String) : Bool :=
  stayOK hTs ["t"] p q d &&
  stayOK hMl ["o", "l2", "ml"] p q d &&
  stayOK hE1 ["o", "l2", "e1"] p q d &&
  stayOK hQr ["o", "l2", "q"] p q d &&
  stayOK hUp ["o", "l2", "p"] p q d

/-- And leaves a witness one: it stays in its part of the window,
does not reach the read of the count, and assigns nothing the
window reads. -/
def hWin (p q : Nat) (d : Option String) : Bool :=
  decide (wA p → wA q ∧ q ≠ 159 ∧ d ≠ some "x" ∧ d ≠ some "o" ∧ d ≠ some "p") &&
  decide (wB p → wB q ∧ d ≠ some "x" ∧ d ≠ some "o" ∧ d ≠ some "p" ∧ d ≠ some "l2" ∧
    d ≠ some "e0")

/-- The instruction at `p` touches nothing the invariant reads. -/
def hOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "on" && ins.keepsW "inh" && ins.keepsW "tepri" && ins.keepsW "tpri" &&
  ins.keepsW "ep" && ins.keepsW "lent" &&
  (ins.nextPcs p).all fun q => hStay p q ins.def? && cStay p q ins.def? && hWin p q ins.def?

theorem Direct.keep {tp lent : Nat → Nat} {c c' : Cpu} {o e : Nat} {d : Option String}
    (h : Direct tp lent c o e) (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (hk : hStay c.pc c'.pc d = true) : Direct tp lent c' o e := by
  simp only [hStay, Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩ := hk
  refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_,
    fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨a1, a2⟩ := stay_sound (R := dScan) k1
      (by simp only [dScan, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [dScan, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "q" (by simp))]
    exact h.scan (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := dBk) k2
      (by simp only [dBk, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [dBk, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "q" (by simp)), hl _ (a2 "bk" (by simp))]
    exact h.bkRd (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := dLn) k3
      (by simp only [dLn, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [dLn, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "q" (by simp)), hl _ (a2 "bk" (by simp)), hl _ (a2 "ln" (by simp))]
    exact h.lnRd (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := dNxt) k4
      (by simp only [dNxt, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [dNxt, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "q" (by simp))]
    exact h.nxt (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := dBase) k5
      (by simp only [dBase, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [dBase, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "b" (by simp))]
    exact h.base (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := dRes) k6
      (by simp only [dRes, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [dRes, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "r" (by simp))]
    exact h.res (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := dLvl) k7
      (by simp only [dLvl, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [dLvl, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "p" (by simp))]
    exact h.lvl (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := dQ) k8
      (by simp only [dQ, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [dQ, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    exact h.queued (by omega)

theorem HcOK.keep {g : Store} {c c' : Cpu} {d : Option String} (h : HcOK g c)
    (hid : c'.id = c.id) (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (hk : cStay c.pc c'.pc d = true) : HcOK g c' := by
  simp only [cStay, Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩ := hk
  refine ⟨fun hq => ?_, fun hq e0 => ?_, fun hq e0 => ?_, fun hq e0 => ?_, fun hq e0 => ?_⟩
  · obtain ⟨a1, a2⟩ := stay_sound (R := hTs) k1
      (by simp only [hTs, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [hTs, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "t" (by simp)), hid]
    exact h.tScan (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := hMl) k2
      (by simp only [hMl, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [hMl, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "o" (by simp)), hl _ (a2 "l2" (by simp))] at e0
    simp only [hl _ (a2 "ml" (by simp)), hl _ (a2 "l2" (by simp))]
    exact h.mlRd (by omega) e0
  · obtain ⟨a1, a2⟩ := stay_sound (R := hE1) k3
      (by simp only [hE1, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [hE1, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "o" (by simp)), hl _ (a2 "l2" (by simp))] at e0
    simp only [hl _ (a2 "o" (by simp)), hl _ (a2 "e1" (by simp))]
    exact h.e1Rd (by omega) e0
  · obtain ⟨a1, a2⟩ := stay_sound (R := hQr) k4
      (by simp only [hQr, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [hQr, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "o" (by simp)), hl _ (a2 "l2" (by simp))] at e0
    simp only [hl _ (a2 "o" (by simp)), hl _ (a2 "q" (by simp))]
    exact h.qRd (by omega) e0
  · obtain ⟨a1, a2⟩ := stay_sound (R := hUp) k5
      (by simp only [hUp, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [hUp, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "o" (by simp)), hl _ (a2 "l2" (by simp))] at e0
    simp only [hl _ (a2 "o" (by simp)), hl _ (a2 "p" (by simp))]
    exact h.upL (by omega) e0

theorem HopWit.keep {g : Store} {c c' : Cpu} {b o : Nat} {d : Option String}
    (h : HopWit g c b o) (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (hk : hWin c.pc c'.pc d = true) : HopWit g c' b o := by
  simp only [hWin, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨kA, kB⟩ := hk
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  rcases a4 with a | ⟨a, e⟩
  · obtain ⟨x1, x2, x3, x4, x5⟩ := kA a
    exact ⟨by rw [hl _ x3]; exact a1, by rw [hl _ x4]; exact a2, by rw [hl _ x5]; exact a3,
      Or.inl x1, fun hq => by exfalso; omega⟩
  · obtain ⟨x1, x3, x4, x5, x6, x7⟩ := kB a
    exact ⟨by rw [hl _ x3]; exact a1, by rw [hl _ x4]; exact a2, by rw [hl _ x5]; exact a3,
      Or.inr ⟨x1, by rw [hl _ x6]; exact e⟩, fun _ => by rw [hl _ x7]; exact a5 (by omega)⟩

/-- The pcs argued by name: a word the invariant reads is written, a
range entered, a local it reads assigned, the window entered or
left. -/
def hX : List Nat :=
  [38, 39, 44, 47, 49, 51, 52, 53, 54, 55, 56, 59, 61, 62, 77, 116, 117, 118, 122, 123, 134, 145,
   146, 147, 151, 152, 158, 159, 165, 176, 177, 178, 183, 184, 190, 191, 212, 256, 279, 322, 323,
   324, 328, 329]

set_option maxRecDepth 100000 in
theorem hq_tbl : allPcs progL.1 351 (fun p => hX.contains p) hOK = true := by
  decide +kernel

variable {k : Fin n} {v : Nat}

/-- **A step outside `hX` keeps the invariant.** -/
theorem HInv.table (h : HInv s) (k : Fin n) (v : Nat) (hlt : (s.cpu k).pc < 351)
    (hx : hX.contains (s.cpu k).pc = false) : HInv (step prog s k v) := by
  obtain ⟨ins, hi, hk⟩ := allPcs_get hq_tbl hlt hx
  rw [← progL.2] at hi
  simp only [hOK, Bool.and_eq_true, List.all_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨hpl, w1⟩, w2⟩, w3⟩, w4⟩, w5⟩, w6⟩, hq⟩ := hk
  obtain ⟨⟨q1, q3⟩, q2⟩ := hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
  have e1 := exec_keepsW w1 s.g (s.cpu k) v
  have e2 := exec_keepsW w2 s.g (s.cpu k) v
  have e3 := exec_keepsW w3 s.g (s.cpu k) v
  have e4 := exec_keepsW w4 s.g (s.cpu k) v
  have e5 := exec_keepsW w5 s.g (s.cpu k) v
  have e6 := exec_keepsW w6 s.g (s.cpu k) v
  have hl := exec_frame s.g (s.cpu k) v ins
  rw [step_plain hi hpl]
  refine h.frame k _ _ ?_ (fun c _ _ e => ⟨by rw [e1] at e; exact e, by rw [e5], by rw [e4]⟩)
    (fun i => by rw [e6]; exact Nat.le_refl _) (fun j _ => by rw [e4]; exact Nat.le_refl _)
    (fun b j hi hon => Or.inl ⟨by rw [e2] at hi; exact hi, by rw [e1], by rw [e3], by rw [e5]⟩)
    (fun b _ _ d => by rw [e4, e6]; exact d.keep hl q1)
    (fun b j _ _ w => Or.inl (w.keep hl q2))
  have := (h.cpu k).keep (Wait.exec_id s.g (s.cpu k) v ins) hl q3
  exact this.mono (fun _ e => ⟨by rw [e1] at e; exact e, by rw [e5], by rw [e4]⟩)

/-! ## The cases -/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- A witness past its lend stays one short of its read of the
count. -/
theorem HopWit.stayA {g : Store} {c c' : Cpu} {b o : Nat} (h : HopWit g c b o)
    (hx : c'.l "x" = c.l "x") (ho : c'.l "o" = c.l "o") (hp : c'.l "p" = c.l "p")
    (hA : 119 ≤ c'.pc ∧ c'.pc < 159) : HopWit g c' b o := by
  obtain ⟨a1, a2, a3, -, -⟩ := h
  exact ⟨by rw [hx]; exact a1, by rw [ho]; exact a2, by rw [hp]; exact a3,
    Or.inl ⟨hA.1, by omega⟩, fun hq => by exfalso; omega⟩

/-- A witness past its read of where its thread sleeps stays one. -/
theorem HopWit.stayB {g : Store} {c c' : Cpu} {b o : Nat} (h : HopWit g c b o)
    (hx : c'.l "x" = c.l "x") (ho : c'.l "o" = c.l "o") (hp : c'.l "p" = c.l "p")
    (hl2 : c'.l "l2" = c.l "l2") (he0 : c'.l "e0" = c.l "e0")
    (hB : wB c.pc) (hB' : wB c'.pc) : HopWit g c' b o := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  have e : c.l "l2" = g "on" o := by
    rcases a4 with a | ⟨-, a⟩
    · exfalso; omega
    · exact a
  exact ⟨by rw [hx]; exact a1, by rw [ho]; exact a2, by rw [hp]; exact a3,
    Or.inr ⟨hB', by rw [hl2]; exact e⟩, fun _ => by rw [he0]; exact a5 (by omega)⟩

/-- The thread a walker under the hop's chain is about to raise is
asleep past its own chain section, on another CPU. -/
theorem wit_asleep (hI : Inv s) (hA : AsleepAbove s) {k j : Fin n}
    (hp : hopNewP (s.cpu k).pc) (hl2 : (s.cpu k).l "l2" = s.g "on" (j.val + 1))
    (hon : s.g "on" (j.val + 1) ≠ 0) :
    j ≠ k ∧ 219 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 223 := by
  obtain ⟨hr, hl⟩ := hA j hon
  have hk : Holds (s.cpu k) (s.g "on" (j.val + 1)) := Or.inr (Or.inl ⟨hp, hl2.symm⟩)
  have h219 : 219 ≤ (s.cpu j).pc := by
    refine Classical.byContradiction fun hlt => ?_
    have hj : Holds (s.cpu j) (s.g "on" (j.val + 1)) :=
      Or.inl ⟨Or.inl (Or.inr ⟨by omega, by omega⟩), hl⟩
    have e := hI.chains.one j k _ hj hk
    rw [e] at hl hl2
    exact (hI.cpu k).hopNe hp (hl2.trans hl)
  refine ⟨fun e => ?_, h219, hr.2⟩
  rw [e] at h219
  unfold hopNewP at hp; omega

set_option hygiene false in
/-- The stepping CPU's clauses at its new pc, each goal once: out of
force, or carried; what is left is what the step brings into
force. -/
macro "hq_ck" : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  first
    | (focus (intro hq; exfalso; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (h.cpu k).tScan (by dsimp only at hq; omega)
        simpa [upd_apply, Store.set_def] using hf))
    | rotate_left
  first
    | (focus (intro hq; exfalso; dsimp only at hq; omega))
    | (focus (
        intro hq e0
        have hf := (h.cpu k).mlRd (by dsimp only at hq; omega)
          (by simpa [upd_apply, Store.set_def] using e0)
        simpa [upd_apply, Store.set_def] using hf))
    | rotate_left
  first
    | (focus (intro hq; exfalso; dsimp only at hq; omega))
    | (focus (
        intro hq e0
        have hf := (h.cpu k).e1Rd (by dsimp only at hq; omega)
          (by simpa [upd_apply, Store.set_def] using e0)
        simpa [upd_apply, Store.set_def] using hf))
    | rotate_left
  first
    | (focus (intro hq; exfalso; dsimp only at hq; omega))
    | (focus (
        intro hq e0
        have hf := (h.cpu k).qRd (by dsimp only at hq; omega)
          (by simpa [upd_apply, Store.set_def] using e0)
        simpa [upd_apply, Store.set_def] using hf))
    | rotate_left
  first
    | (focus (intro hq; exfalso; dsimp only at hq; omega))
    | (focus (
        intro hq e0
        have hf := (h.cpu k).upL (by dsimp only at hq; omega)
          (by simpa [upd_apply, Store.set_def] using e0)
        simpa [upd_apply, Store.set_def] using hf))
    | rotate_left))

/-- No other walker under a hop's chain is disturbed: `on`, the
count and the level are not written. -/
macro "hq_oth" : tactic => `(tactic| (
  intro c hnc hq e
  exact ⟨by first | exact e | simpa [Store.set_def] using e,
    by first | rfl | simp [Store.set_def], by first | rfl | simp [Store.set_def]⟩))

/-- Two CPUs do not hold one hop's chain. -/
theorem oth_apart (hI : Inv s) {c k : Fin n} (hck : c ≠ k) (hq : hopNewP (s.cpu c).pc)
    (hh : Holds (s.cpu k) ((s.cpu c).l "l2")) : False :=
  hck (hI.chains.one c k _ (Or.inr (Or.inl ⟨hq, rfl⟩)) hh)
macro "hq_lent_le" : tactic => `(tactic| (
  intro i
  first
    | exact Nat.le_refl _
    | (simp [Store.set_def]; split <;> first | omega | (subst_vars; omega))))
macro "hq_tp" : tactic => `(tactic| (
  intro j hj
  first | exact Nat.le_refl _ | (simp [Store.set_def]; done)))
/-- The pairs are as they were. -/
macro "hq_pairs" : tactic => `(tactic| (
  intro b j hi hon
  exact Or.inl ⟨by first | exact hi | simpa [Store.set_def] using hi,
    by first | rfl | simp [Store.set_def], by first | rfl | simp [Store.set_def],
    by first | rfl | simp [Store.set_def]⟩))
set_option hygiene false in
/-- The stepping CPU is outside the scan and the append after the
step, and outside the sleep or past the store of its level. -/
macro "hq_kd" : tactic => `(tactic| (
  intro b hi hon d
  first
    | exact Direct.of_out (by dsimp only; omega) (fun hq => by exfalso; dsimp only at hq; omega)
    | exact d.past (by omega) (by dsimp only; omega)
        (by first | exact Nat.le_refl _ | (simp [Store.set_def]; done))))
set_option hygiene false in
/-- The stepping CPU is in no window. -/
macro "hq_kw0" : tactic => `(tactic| (
  intro b j hi hon w; exfalso; have hwin := w.win; unfold hopWin at hwin; omega))
set_option hygiene false in
/-- The stepping CPU stays in the first part of its window. -/
macro "hq_kwA" : tactic => `(tactic| (
  intro b j hi hon w
  exact Or.inl (w.stayA (by simp [upd_apply]) (by simp [upd_apply]) (by simp [upd_apply])
    (by dsimp only; omega))))
set_option hygiene false in
/-- The stepping CPU stays in the second part of its window. -/
macro "hq_kwB" : tactic => `(tactic| (
  intro b j hi hon w
  exact Or.inl (w.stayB (by simp [upd_apply]) (by simp [upd_apply]) (by simp [upd_apply])
    (by simp [upd_apply]) (by simp [upd_apply]) (by unfold wB; omega)
    (by unfold wB; dsimp only; omega))))

set_option hygiene false in
/-- A step that writes none of the words, by a CPU outside the scan
and the window, or staying in a part of it. -/
macro "hq_loc" : tactic => `(tactic| (
  refine h.frame k _ _ ?_ (by hq_oth) (by hq_lent_le) (by hq_tp) (by hq_pairs) (by hq_kd)
    (by first | hq_kw0 | hq_kwA | hq_kwB)
  hq_ck))

/-- `Direct` at a pc of the scan or the append: the clauses out of
force; the one in force is left. -/
macro "hq_dk" : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | (intro hq; exfalso; dsimp only at hq; omega) | skip))

set_option hygiene false in
/-- A step of the scan: no word written, the window not entered;
`Direct` at the new pc is left, from `Direct` at the old. -/
macro "hq_scan" : tactic => `(tactic| (
  refine h.frame k _ _ ?_ (by hq_oth) (by hq_lent_le) (by hq_tp) (by hq_pairs) ?_ (by hq_kw0)
  · hq_ck
  intro b hi hon d
  hq_dk))

/-- The enrolment: the thread stands before its scan. -/
theorem hq_38 (hI : Inv s) (h : HInv s) (hp : (s.cpu k).pc = 38) : HInv (step prog s k v) := by
  have hself := (hI.cpu k).selfId (by omega)
  have hid := hI.ids k
  have hh : Holds (s.cpu k) ((s.cpu k).l "l") := Or.inl ⟨Or.inl (Or.inr ⟨by omega, by omega⟩), rfl⟩
  step_simp hp prog_eq
  refine h.frame k _ _ ?_ (fun c hnc hq e => ?_) (by hq_lent_le) (by hq_tp) (fun b j hi hon => ?_)
    (by hq_kd) (by hq_kw0)
  · hq_ck
  · refine ⟨?_, by simp [Store.set_def], by simp [Store.set_def]⟩
    by_cases eo : (s.cpu c).l "o" = (s.cpu k).l "self"
    · exfalso
      have e' : (s.cpu k).l "l" = (s.cpu c).l "l2" := by simpa [Store.set_def, eo] using e
      exact oth_apart hI hnc hq (by rw [← e']; exact hh)
    · simpa [Store.set_def, eo] using e
  · by_cases ej : j = k
    · refine Or.inr (Or.inl ?_)
      rw [ej, upd_same]
      exact Direct.of_out (by dsimp only; omega) (fun hq => by exfalso; dsimp only at hq; omega)
    · have ne : j.val + 1 ≠ (s.cpu k).l "self" := by
        rw [hself, hid]; exact fun e => ej (Fin.ext (by omega))
      exact Or.inl ⟨by simpa [Store.set_def] using hi, by simp [Store.set_def, ne],
        by simp [Store.set_def], by simp [Store.set_def]⟩

/-- The enrolment counted: the same, and no walker under the hop's
chain is at its comparison of this thread's count. -/
theorem hq_39 (hI : Inv s) (hA : AsleepAbove s) (h : HInv s) (hp : (s.cpu k).pc = 39) :
    HInv (step prog s k v) := by
  have hself := (hI.cpu k).selfId (by omega)
  have hid := hI.ids k
  have hh : Holds (s.cpu k) ((s.cpu k).l "l") := Or.inl ⟨Or.inl (Or.inr ⟨by omega, by omega⟩), rfl⟩
  step_simp hp prog_eq
  refine h.frame k _ _ ?_ (fun c hnc hq e => ?_) (by hq_lent_le) (by hq_tp) (fun b j hi hon => ?_)
    (by hq_kd) (by hq_kw0)
  · hq_ck
  · replace e : s.g "on" ((s.cpu c).l "o") = (s.cpu c).l "l2" := by
      simpa [Store.set_def] using e
    refine ⟨e, ?_, by simp [Store.set_def]⟩
    by_cases eo : (s.cpu c).l "o" = (s.cpu k).l "self"
    · exfalso
      have hpos := (hI.cpu c).l2Pos (by unfold hopNewP at hq; omega)
      rw [eo, hself, hid] at e
      obtain ⟨-, hl⟩ := hA k (by rw [e]; exact hpos)
      exact oth_apart hI hnc hq (by rw [← e, hl]; exact hh)
    · simp [Store.set_def, eo]
  · by_cases ej : j = k
    · refine Or.inr (Or.inl ?_)
      rw [ej, upd_same]
      exact Direct.of_out (by dsimp only; omega) (fun hq => by exfalso; dsimp only at hq; omega)
    · have ne : j.val + 1 ≠ (s.cpu k).l "self" := by
        rw [hself, hid]; exact fun e => ej (Fin.ext (by omega))
      exact Or.inl ⟨by simpa [Store.set_def] using hi, by simp [Store.set_def],
        by simp [Store.set_def], by simp [Store.set_def, ne]⟩

/-- lend_return is over: lend_epri's thread is the CPU's own. -/
theorem hq_44 (hC : CInv s) (h : HInv s) (hp : (s.cpu k).pc = 44 ∨ (s.cpu k).pc = 49) :
    HInv (step prog s k v) := by
  have ht := (hC.cpu k).tSelf (Or.inl (by omega))
  rcases hp with hp | hp
  all_goals
    step_simp hp prog_eq
    hq_loc
    intro _
    first | exact ht | simpa [upd_apply] using ht

/-- The scan begins at level 0. -/
theorem hq_51 (h : HInv s) (hp : (s.cpu k).pc = 51) : HInv (step prog s k v) := by
  step_simp hp prog_eq
  hq_scan
  intro _; simp [upd_apply]

/-- The scan's test: a level below the base is read next; at the
base the scan is over, at or before the level lent. -/
theorem hq_52 (h : HInv s) (hp : (s.cpu k).pc = 52) : HInv (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hcnd
  · hq_scan
    intro _; exact d.scan (Or.inl hp)
  · hq_scan
    intro _
    have := d.scan (Or.inl hp)
    have hc : ¬ (s.cpu k).l "q" < (s.cpu k).l "b" := fun x => hcnd (decide_eq_true x)
    dsimp only; omega

/-- The scan reads what was given back: at the level lent, less than
what is lent (`lends_counted`). -/
theorem hq_53 (hI : Inv s) (h : HInv s)
    (hLC : ∀ b, s.g "inh" b ≠ 0 → s.g "back" (s.g "inh" b * NPRIO + s.g "tepri" b) <
      s.g "lent" (s.g "inh" b * NPRIO + s.g "tepri" b))
    (hp : (s.cpu k).pc = 53) : HInv (step prog s k v) := by
  have ht := (h.cpu k).tScan (by omega)
  have hid := hI.ids k
  step_simp hp prog_eq
  hq_scan
  intro _
  have hc := hLC b (by rw [hi]; omega)
  rw [hi] at hc
  refine ⟨by simpa [upd_apply] using d.scan (Or.inr (Or.inl hp)), fun he => ?_⟩
  have he' : s.g "tepri" b = (s.cpu k).l "q" := by simpa [upd_apply] using he
  rw [he'] at hc
  simpa [upd_apply, ht, hid, NPRIO, Concurrency.Lend.NPRIO] using hc

/-- The scan reads what is lent: more than was given back. -/
theorem hq_54 (hI : Inv s) (h : HInv s) (hp : (s.cpu k).pc = 54) : HInv (step prog s k v) := by
  have ht := (h.cpu k).tScan (by omega)
  have hid := hI.ids k
  step_simp hp prog_eq
  hq_scan
  intro _
  obtain ⟨d1, d2⟩ := d.bkRd hp
  refine ⟨by simpa [upd_apply] using d1, fun he => ?_⟩
  have x := d2 (by simpa [upd_apply] using he)
  have : (s.cpu k).l "bk" ≠ s.g "lent" ((s.cpu k).l "t" * 4 + (s.cpu k).l "q") := by
    rw [ht, hid]; omega
  simpa [upd_apply] using this

/-- The scan's comparison: a level that is lent is the answer; one
that is not is not the level this record lends. -/
theorem hq_55 (h : HInv s) (hp : (s.cpu k).pc = 55) : HInv (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hcnd
  · hq_scan
    intro _; exact (d.lnRd hp).1
  · hq_scan
    intro _
    obtain ⟨d1, d2⟩ := d.lnRd hp
    have hc : (s.cpu k).l "bk" = (s.cpu k).l "ln" := by
      refine Classical.byContradiction fun hne => hcnd ?_
      simp [hne]
    have : s.g "tepri" b ≠ (s.cpu k).l "q" := fun e => d2 e hc
    dsimp only; omega

theorem hq_56 (h : HInv s) (hp : (s.cpu k).pc = 56) : HInv (step prog s k v) := by
  step_simp hp prog_eq
  hq_scan
  intro _; simpa [upd_apply] using d.scan (Or.inr (Or.inr (Or.inl hp)))

theorem hq_59 (h : HInv s) (hp : (s.cpu k).pc = 59) : HInv (step prog s k v) := by
  step_simp hp prog_eq
  hq_scan
  intro _
  have := d.nxt (Or.inr hp)
  simp [upd_apply]; omega

theorem hq_61 (h : HInv s) (hp : (s.cpu k).pc = 61) : HInv (step prog s k v) := by
  step_simp hp prog_eq
  hq_scan
  intro _; simpa [upd_apply] using d.base hp

theorem hq_62 (h : HInv s) (hp : (s.cpu k).pc = 62) : HInv (step prog s k v) := by
  step_simp hp prog_eq
  hq_scan
  intro _; simpa [upd_apply] using d.res (Or.inr hp)

/-- The level stored: the thread is queued at the level it asked. -/
theorem hq_77 (hI : Inv s) (hA : AsleepAbove s) (h : HInv s) (hp : (s.cpu k).pc = 77) :
    HInv (step prog s k v) := by
  have hself := (hI.cpu k).selfId (by omega)
  have hid := hI.ids k
  have hh : Holds (s.cpu k) ((s.cpu k).l "l") := Or.inl ⟨Or.inl (Or.inr ⟨by omega, by omega⟩), rfl⟩
  have hoth : ∀ c : Fin n, c ≠ k → hopNewP (s.cpu c).pc →
      s.g "on" ((s.cpu c).l "o") = (s.cpu c).l "l2" → (s.cpu c).l "o" ≠ (s.cpu k).l "self" := by
    intro c hnc hq e eo
    have hpos := (hI.cpu c).l2Pos (by unfold hopNewP at hq; omega)
    rw [eo, hself, hid] at e
    obtain ⟨-, hl⟩ := hA k (by rw [e]; exact hpos)
    exact oth_apart hI hnc hq (by rw [← e, hl]; exact hh)
  step_simp hp prog_eq
  refine h.frame k _ _ ?_ (fun c hnc hq e => ⟨e, rfl, by
      have := hoth c hnc hq e
      simp [Store.set_def, this]⟩) (by hq_lent_le) (fun j hj => ?_) (by hq_pairs) (fun b hi hon d => ?_)
    (by hq_kw0)
  · hq_ck
  · have ne : j.val + 1 ≠ (s.cpu k).l "self" := by
      rw [hself, hid]; exact fun e => hj (Fin.ext (by omega))
    simp [Store.set_def, ne]
  · hq_dk
    intro _
    have := d.lvl ⟨by omega, by omega⟩
    simpa [Store.set_def, hself, hid] using this

/-- A loan counted: `lent` grows. -/
theorem hq_lent (h : HInv s)
    (hp : (s.cpu k).pc = 116 ∨ (s.cpu k).pc = 122 ∨ (s.cpu k).pc = 145 ∨ (s.cpu k).pc = 322 ∨
      (s.cpu k).pc = 328) : HInv (step prog s k v) := by
  rcases hp with hp | hp | hp | hp | hp
  all_goals
    step_simp hp prog_eq
    hq_loc

/-- A level written into a record that lends to nobody. -/
theorem hq_tep (hF : FInv s) (hV : Cov s) (h : HInv s)
    (hp : (s.cpu k).pc = 117 ∨ (s.cpu k).pc = 146 ∨ (s.cpu k).pc = 323) :
    HInv (step prog s k v) := by
  have hnone := (hV.cpu k).none (by omega)
  have hx : (119 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 212) → (s.cpu k).l "ts" = (s.cpu k).l "x" :=
    fun a => (hF.cpu k).tsX (by omega)
  rcases hp with hp | hp | hp
  all_goals
    step_simp hp prog_eq
    refine h.frame k _ _ ?_ (by hq_oth) (by hq_lent_le) (by hq_tp) (fun b j hi hon => ?_) (by hq_kd)
      (fun b j hi hon w => ?_)
    · hq_ck
    · by_cases eb : b = (s.cpu k).l "ts"
      · exfalso
        have : s.g "inh" b = j.val + 1 := by simpa [Store.set_def] using hi
        rw [eb, hnone] at this; omega
      · exact Or.inl ⟨by simpa [Store.set_def] using hi, by simp [Store.set_def],
          by simp [Store.set_def, eb], by simp [Store.set_def]⟩
    · exfalso
      have hwin := w.win
      unfold hopWin at hwin
      have := hx ⟨hwin.1, hwin.2.1⟩
      rw [← hwin.2.2, ← this, hnone] at hi; omega

/-- The walk lends: its CPU is the witness. -/
theorem hq_118 (hF : FInv s) (hC : CInv s) (hV : Cov s) (h : HInv s)
    (hp : (s.cpu k).pc = 118 ∨ (s.cpu k).pc = 147) : HInv (step prog s k v) := by
  have hnone := (hV.cpu k).none (by omega)
  have hts := (hF.cpu k).tsX (by omega)
  have hto := (hC.cpu k).tO (by omega)
  have htep := (hV.cpu k).tepEq (by omega)
  rcases hp with hp | hp
  all_goals
    step_simp hp prog_eq
    refine h.frame k _ _ ?_ (by hq_oth) (by hq_lent_le) (by hq_tp) (fun b j hi hon => ?_) (by hq_kd)
      (fun b j hi hon w => ?_)
    · hq_ck
    · by_cases eb : b = (s.cpu k).l "ts"
      · refine Or.inr (Or.inr ⟨?_, ?_, ?_, Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩,
          fun hq => by exfalso; dsimp only at hq; omega⟩)
        · simp [upd_apply, eb, hts]
        · have : (s.cpu k).l "t" = j.val + 1 := by simpa [Store.set_def, eb] using hi
          simp [upd_apply, ← hto, this]
        · simp [upd_apply, Store.set_def, eb, htep]
      · exact Or.inl ⟨by simpa [Store.set_def, eb] using hi, by simp [Store.set_def],
          by simp [Store.set_def], by simp [Store.set_def]⟩
    · exfalso
      have hwin := w.win
      unfold hopWin at hwin
      rw [← hwin.2.2, ← hts, hnone] at hi; omega

/-- The walk raises a loan to its thread: its CPU is the witness. -/
theorem hq_123 (hF : FInv s) (hC : CInv s) (hV : Cov s) (h : HInv s)
    (hp : (s.cpu k).pc = 123) : HInv (step prog s k v) := by
  have hmine := (hV.cpu k).mine (Or.inl (by omega))
  have hts := (hF.cpu k).tsX (by omega)
  have hto := (hC.cpu k).tO (by omega)
  step_simp hp prog_eq
  refine h.frame k _ _ ?_ (by hq_oth) (by hq_lent_le) (by hq_tp) (fun b j hi hon => ?_) (by hq_kd) (by hq_kwA)
  · hq_ck
  · by_cases eb : b = (s.cpu k).l "ts"
    · refine Or.inr (Or.inr ⟨?_, ?_, ?_, Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩,
        fun hq => by exfalso; dsimp only at hq; omega⟩)
      · simp [upd_apply, eb, hts]
      · have : s.g "inh" b = j.val + 1 := by simpa [Store.set_def] using hi
        rw [eb, hmine, hto] at this
        simp [upd_apply, this]
      · simp [upd_apply, Store.set_def, eb]
    · exact Or.inl ⟨by simpa [Store.set_def] using hi, by simp [Store.set_def],
        by simp [Store.set_def, eb], by simp [Store.set_def]⟩

/-- A record gives back, or is waived: it lends to nobody. -/
theorem hq_back (h : HInv s)
    (hp : (s.cpu k).pc = 47 ∨ (s.cpu k).pc = 134 ∨ (s.cpu k).pc = 256) :
    HInv (step prog s k v) := by
  rcases hp with hp | hp | hp
  all_goals
    step_simp hp prog_eq
    refine h.frame k _ _ ?_ (by hq_oth) (by hq_lent_le) (by hq_tp) (fun b j hi hon => ?_) (by hq_kd)
      (by first | hq_kw0 | hq_kwA)
    · hq_ck
    · by_cases eb : b = (s.cpu k).l "ts"
      · exfalso
        simp [Store.set_def, eb] at hi
      · exact Or.inl ⟨by simpa [Store.set_def, eb] using hi, by simp [Store.set_def],
          by simp [Store.set_def], by simp [Store.set_def]⟩

/-- The walk reads its thread's count: the witness is fresh. -/
theorem hq_158 (h : HInv s) (hp : (s.cpu k).pc = 158) : HInv (step prog s k v) := by
  step_simp hp prog_eq
  refine h.frame k _ _ ?_ (by hq_oth) (by hq_lent_le) (by hq_tp) (by hq_pairs) (by hq_kd) (fun b j hi hon w => ?_)
  · hq_ck
  · obtain ⟨a1, a2, a3, -, -⟩ := w
    exact Or.inl ⟨by simpa [upd_apply] using a1, by simpa [upd_apply] using a2,
      by simpa [upd_apply] using a3, Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩,
      fun _ => by simp [upd_apply, a2]⟩

/-- The walk reads where its thread sleeps. -/
theorem hq_159 (h : HInv s) (hp : (s.cpu k).pc = 159) : HInv (step prog s k v) := by
  step_simp hp prog_eq
  refine h.frame k _ _ ?_ (by hq_oth) (by hq_lent_le) (by hq_tp) (by hq_pairs) (by hq_kd) (fun b j hi hon w => ?_)
  · hq_ck
  · obtain ⟨a1, a2, a3, -, a5⟩ := w
    exact Or.inl ⟨by simpa [upd_apply] using a1, by simpa [upd_apply] using a2,
      by simpa [upd_apply] using a3,
      Or.inr ⟨by unfold wB; dsimp only; omega, by simp [upd_apply, a2]⟩,
      fun _ => by simpa [upd_apply] using a5 (by omega)⟩

/-- The walk's thread sleeps on no lock: no witness was needed. -/
theorem hq_165 (h : HInv s) (hp : (s.cpu k).pc = 165) : HInv (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hcnd
  · refine h.frame k _ _ ?_ (by hq_oth) (by hq_lent_le) (by hq_tp) (by hq_pairs) (by hq_kd) (fun b j hi hon w => ?_)
    · hq_ck
    · exfalso
      obtain ⟨-, -, -, a4, -⟩ := w
      rcases a4 with a | ⟨-, a⟩
      · omega
      · have : (s.cpu k).l "l2" = 0 := by simpa using hcnd
        rw [this] at a; exact hon a.symm
  · hq_loc

/-- The second read of where the thread sleeps, under the hop's
chain. -/
theorem hq_176 (h : HInv s) (hp : (s.cpu k).pc = 176) : HInv (step prog s k v) := by
  step_simp hp prog_eq
  hq_loc
  intro _ e0
  have e0' : s.g "on" ((s.cpu k).l "o") = (s.cpu k).l "l2" := by simpa [upd_apply] using e0
  simp [upd_apply, e0']

/-- The second read of the count. -/
theorem hq_177 (h : HInv s) (hp : (s.cpu k).pc = 177) : HInv (step prog s k v) := by
  step_simp hp prog_eq
  hq_loc
  intro _ e0
  simp [upd_apply]

/-- The comparison: a fresh witness passes it. -/
theorem hq_178 (h : HInv s) (hp : (s.cpu k).pc = 178) : HInv (step prog s k v) := by
  have hml := (h.cpu k).mlRd (Or.inr hp)
  have he1 := (h.cpu k).e1Rd hp
  step_simp hp prog_eq
  split <;> rename_i hcnd
  · refine h.frame k _ _ ?_ (by hq_oth) (by hq_lent_le) (by hq_tp) (by hq_pairs) (by hq_kd) (fun b j hi hon w => ?_)
    · hq_ck
    · exfalso
      obtain ⟨-, a2, -, a4, a5⟩ := w
      have a : (s.cpu k).l "l2" = s.g "on" (j.val + 1) := by
        rcases a4 with a | ⟨-, a⟩
        · exfalso; omega
        · exact a
      rw [← a2] at a
      have x1 := hml a.symm
      have x2 := he1 a.symm
      have x3 := a5 (by omega)
      rw [← a2] at x3
      simp [x1, x2, x3] at hcnd
  · hq_loc

/-- The walk reads its thread's level, under the hop's chain; so
does the move. -/
theorem hq_183 (h : HInv s) (hp : (s.cpu k).pc = 183 ∨ (s.cpu k).pc = 190) :
    HInv (step prog s k v) := by
  rcases hp with hp | hp
  all_goals
    step_simp hp prog_eq
    hq_loc
    intro _ e0
    simp [upd_apply]

/-- The walk's test of its thread's level: queued well enough
already, the thread is `Direct`. -/
theorem hq_184 (hI : Inv s) (hA : AsleepAbove s) (h : HInv s)
    (hp : (s.cpu k).pc = 184) : HInv (step prog s k v) := by
  have hq0 := (h.cpu k).qRd (Or.inl hp)
  step_simp hp prog_eq
  split <;> rename_i hcnd
  · hq_loc
    intro _ e0
    have e0' : s.g "on" ((s.cpu k).l "o") = (s.cpu k).l "l2" := by simpa [upd_apply] using e0
    have := hq0 e0'
    have hc : (s.cpu k).l "p" < (s.cpu k).l "q" := of_decide_eq_true hcnd
    dsimp only; omega
  · refine h.frame k _ _ ?_ (by hq_oth) (by hq_lent_le) (by hq_tp) (by hq_pairs) (by hq_kd)
      (fun b j hi hon w => ?_)
    · hq_ck
    · obtain ⟨-, a2, a3, a4, -⟩ := w
      have a : (s.cpu k).l "l2" = s.g "on" (j.val + 1) := by
        rcases a4 with a | ⟨-, a⟩
        · exfalso; omega
        · exact a
      obtain ⟨hne, hlo, hhi⟩ := wit_asleep hI hA (by unfold hopNewP; omega) a hon
      refine Or.inr ?_
      rw [upd_ne _ _ _ _ hne]
      refine Direct.of_out (by omega) (fun _ => ?_)
      have hc : ¬ (s.cpu k).l "p" < (s.cpu k).l "q" := fun x => hcnd (decide_eq_true x)
      have := hq0 (by rw [a2]; exact a.symm)
      rw [this, a2] at hc
      omega

/-- The move's test: for a witness the level asked is not the level
read. -/
theorem hq_191 (h : HInv s) (hp : (s.cpu k).pc = 191) : HInv (step prog s k v) := by
  have hq0 := (h.cpu k).qRd (Or.inr hp)
  have hu := (h.cpu k).upL (Or.inr ⟨by omega, by omega⟩)
  step_simp hp prog_eq
  split <;> rename_i hcnd
  · refine h.frame k _ _ ?_ (by hq_oth) (by hq_lent_le) (by hq_tp) (by hq_pairs) (by hq_kd)
      (fun b j hi hon w => ?_)
    · hq_ck
    · exfalso
      obtain ⟨-, a2, -, a4, -⟩ := w
      have a : (s.cpu k).l "l2" = s.g "on" (j.val + 1) := by
        rcases a4 with a | ⟨-, a⟩
        · exfalso; omega
        · exact a
      have e : s.g "on" ((s.cpu k).l "o") = (s.cpu k).l "l2" := by rw [a2]; exact a.symm
      have x1 := hq0 e
      have x2 := hu e
      have : (s.cpu k).l "q" = (s.cpu k).l "p" := by simpa using hcnd
      omega
  · hq_loc

/-- The raise: the thread is queued at the witness's level, at least
as good as what the record lends. -/
theorem hq_212 (hI : Inv s) (hA : AsleepAbove s) (h : HInv s)
    (hmo : s.g "on" ((s.cpu k).l "o") = (s.cpu k).l "l2")
    (hp : (s.cpu k).pc = 212) : HInv (step prog s k v) := by
  have hu := (h.cpu k).upL (Or.inr ⟨by omega, by omega⟩) hmo
  have hh : Holds (s.cpu k) ((s.cpu k).l "l2") :=
    Or.inr (Or.inl ⟨by unfold hopNewP; omega, rfl⟩)
  have hoth : ∀ c : Fin n, c ≠ k → hopNewP (s.cpu c).pc →
      s.g "on" ((s.cpu c).l "o") = (s.cpu c).l "l2" → (s.cpu c).l "o" ≠ (s.cpu k).l "o" := by
    intro c hnc hq e eo
    rw [eo, hmo] at e
    exact oth_apart hI hnc hq (by rw [← e]; exact hh)
  step_simp hp prog_eq
  have htl : ∀ τ, (Store.set s.g "tpri" ((s.cpu k).l "o") ((s.cpu k).l "p")) "tpri" τ ≤
      s.g "tpri" τ := by
    intro τ
    by_cases e : τ = (s.cpu k).l "o"
    · simp [Store.set_def, e]; omega
    · simp [Store.set_def, e]
  refine h.frame k _ _ ?_ (fun c hnc hq e => ⟨e, rfl, by
      have := hoth c hnc hq e
      simp [Store.set_def, this]⟩) (by hq_lent_le) (fun j _ => htl _) (by hq_pairs)
    (fun b hi hon d => d.past (by omega) (by dsimp only; omega) (htl _)) (fun b j hi hon w => ?_)
  · hq_ck
  · obtain ⟨-, a2, a3, a4, -⟩ := w
    have a : (s.cpu k).l "l2" = s.g "on" (j.val + 1) := by
      rcases a4 with a | ⟨-, a⟩
      · exfalso; omega
      · exact a
    obtain ⟨hne, hlo, hhi⟩ := wit_asleep hI hA (by unfold hopNewP; omega) a hon
    refine Or.inr ?_
    rw [upd_ne _ _ _ _ hne]
    refine Direct.of_out (by omega) (fun _ => ?_)
    simpa [Store.set_def, a2] using a3

/-- The wake clears its thread's `on` word: its pairs are gone. -/
theorem hq_279 (hI : Inv s) (h : HInv s) (hp : (s.cpu k).pc = 279) : HInv (step prog s k v) := by
  step_simp hp prog_eq
  refine h.frame k _ _ ?_ (fun c hnc hq e => ?_) (by hq_lent_le) (by hq_tp) (fun b j hi hon => ?_)
    (by hq_kd) (by hq_kw0)
  · hq_ck
  · refine ⟨?_, by simp [Store.set_def], by simp [Store.set_def]⟩
    by_cases eo : (s.cpu c).l "o" = (s.cpu k).l "t"
    · exfalso
      have hpos := (hI.cpu c).l2Pos (by unfold hopNewP at hq; omega)
      have : (0 : Nat) = (s.cpu c).l "l2" := by simpa [Store.set_def, eo] using e
      exact hpos this.symm
    · simpa [Store.set_def, eo] using e
  · by_cases ej : j.val + 1 = (s.cpu k).l "t"
    · exfalso; exact hon (by simp [Store.set_def, ej])
    · exact Or.inl ⟨by simpa [Store.set_def] using hi, by simp [Store.set_def, ej],
        by simp [Store.set_def], by simp [Store.set_def]⟩

/-- The release lends to the thread it popped, enrolled nowhere. -/
theorem hq_rel (hF : FInv s) (hV : Cov s) (hPop : Popped s) (h : HInv s)
    (hp : (s.cpu k).pc = 324 ∨ (s.cpu k).pc = 329) : HInv (step prog s k v) := by
  obtain ⟨j0, hj0, -, -, hon0, -⟩ := hPop k (by unfold popP; omega)
  have hpT : pT (s.cpu k) = (s.cpu k).l "t" := by
    unfold pT
    split
    · exfalso; omega
    · rfl
  rw [hpT] at hon0
  replace hon0 := hon0 (by omega)
  have hmine : (s.cpu k).pc = 329 → s.g "inh" ((s.cpu k).l "ts") = (s.cpu k).l "t" :=
    fun a => (hV.cpu k).mine (Or.inr (by omega))
  rcases hp with hp | hp
  all_goals
    step_simp hp prog_eq
    refine h.frame k _ _ ?_ (by hq_oth) (by hq_lent_le) (by hq_tp) (fun b j hi hon => ?_) (by hq_kd) (by hq_kw0)
    · hq_ck
    · by_cases eb : b = (s.cpu k).l "ts"
      · exfalso
        have : (s.cpu k).l "t" = j.val + 1 := by
          first
            | simpa [Store.set_def, eb] using hi
            | (have hi' : s.g "inh" ((s.cpu k).l "ts") = j.val + 1 := by
                 simpa [Store.set_def, eb] using hi
               rw [hmine hp] at hi'; exact hi')
        rw [← this] at hon
        exact hon (by simpa [Store.set_def] using hon0)
      · exact Or.inl ⟨by simpa [Store.set_def, eb] using hi, by simp [Store.set_def],
          by simp [Store.set_def, eb], by simp [Store.set_def]⟩

/-! ## Every step, every reachable state -/

theorem hq_step (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (hr : Reach prog (init n) s)
    (h : HInv s) (k : Fin n) (v : Nat) : HInv (step prog s k v) := by
  by_cases hN' : 351 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact h
  have hN : (s.cpu k).pc < 351 := by omega
  obtain ⟨hI, -, s2, hr2, hR⟩ := vinv_reach hn hr
  have hT := Concurrency.Turnstile2.inv_reach hn hr2
  have hF := finv_reach hn hr
  have hC := cinv_reach hn hr
  have hV := cov_reach hn hr
  have hA := asleep_above hn hr
  have hPop := popped hn hr
  cases hx : hX.contains (s.cpu k).pc with
  | false => exact h.table k v hN hx
  | true =>
    simp only [hX, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · exact hq_38 hI h hp
    · exact hq_39 hI hA h hp
    · exact hq_44 hC h (Or.inl hp)
    · exact hq_back h (Or.inl hp)
    · exact hq_44 hC h (Or.inr hp)
    · exact hq_51 h hp
    · exact hq_52 h hp
    · exact hq_53 hI h (fun b hb => lends_counted hn hr b hb) hp
    · exact hq_54 hI h hp
    · exact hq_55 h hp
    · exact hq_56 h hp
    · exact hq_59 h hp
    · exact hq_61 h hp
    · exact hq_62 h hp
    · exact hq_77 hI hA h hp
    · exact hq_lent h (Or.inl hp)
    · exact hq_tep hF hV h (Or.inl hp)
    · exact hq_118 hF hC hV h (Or.inl hp)
    · exact hq_lent h (Or.inr (Or.inl hp))
    · exact hq_123 hF hC hV h hp
    · exact hq_back h (Or.inr (Or.inl hp))
    · exact hq_lent h (Or.inr (Or.inr (Or.inl hp)))
    · exact hq_tep hF hV h (Or.inr (Or.inl hp))
    · exact hq_118 hF hC hV h (Or.inr hp)
    · exact absurd (Or.inr (by omega)) (hV.cpu k).never
    · exact absurd (Or.inr (by omega)) (hV.cpu k).never
    · exact hq_158 h hp
    · exact hq_159 h hp
    · exact hq_165 h hp
    · exact hq_176 h hp
    · exact hq_177 h hp
    · exact hq_178 h hp
    · exact hq_183 h (Or.inl hp)
    · exact hq_184 hI hA h hp
    · exact hq_183 h (Or.inr hp)
    · exact hq_191 h hp
    · exact hq_212 hI hA h (move_on hT hR k hp) hp
    · exact hq_back h (Or.inr (Or.inr hp))
    · exact hq_279 hI h hp
    · exact hq_lent h (Or.inr (Or.inr (Or.inr (Or.inl hp))))
    · exact hq_tep hF hV h (Or.inr (Or.inr hp))
    · exact hq_rel hF hV hPop h (Or.inl hp)
    · exact hq_lent h (Or.inr (Or.inr (Or.inr (Or.inr hp))))
    · exact hq_rel hF hV hPop h (Or.inr hp)

theorem hq_init : HInv (init n) where
  cpu := fun c => by constructor <;> intro hq <;> simp [init] at hq
  hop := fun b j hi _ => by simp [init] at hi

/-- **The invariant, of every reachable state.** -/
theorem hinv_reach (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    HInv s := by
  induction h with
  | refl => exact hq_init
  | next i v hr ih => exact hq_step hn hr ih i v

/-! ## The theorems -/

/-- **The hop.** A thread that b's record lends to and that is
itself enrolled on a lock, past the store of its level, is queued
there at least as well as what `b` lends it, whenever no walker that
lent to it at `b` is on its way to raise it. -/
theorem lent_queued (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s)
    (b : Nat) (j : Fin n) (hi : s.g "inh" b = j.val + 1) (hon : s.g "on" (j.val + 1) ≠ 0)
    (hlo : 78 ≤ (s.cpu j).pc) (hw : ∀ c : Fin n, ¬ HopWit s.g (s.cpu c) b (j.val + 1)) :
    s.g "tpri" (j.val + 1) ≤ s.g "tepri" b := by
  have hpc := (asleep_above hn h j hon).1
  rcases (hinv_reach hn h).hop b j hi hon with d | ⟨c, w⟩
  · exact d.queued ⟨hlo, hpc.2⟩
  · exact absurd w (hw c)

/-- The hop with the window a pc and a lock: no walker between its
lend and its raise (119 to 212) standing at `b`. -/
theorem lent_queued_pc (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
    (h : Reach prog (init n) s) (b : Nat) (j : Fin n) (hi : s.g "inh" b = j.val + 1)
    (hon : s.g "on" (j.val + 1) ≠ 0) (hlo : 78 ≤ (s.cpu j).pc)
    (hw : ∀ c : Fin n, ¬ hopWin (s.cpu c) b) : s.g "tpri" (j.val + 1) ≤ s.g "tepri" b :=
  lent_queued hn h b j hi hon hlo (fun c hc => hw c hc.win)

/-- **The level travels one lock up.** With no chain lock held on
`b` and no walker on its way to raise the thread `b` lends to, a
thread enrolled on `b` and the thread `b` lends to, itself enrolled
and past the store of its level, give the second queued at the
first's level or better. -/
theorem hop_travels (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s)
    (b : Nat) (hb : b ≠ 0) (hq : ∀ c : Fin n, ¬ Holds (s.cpu c) b) (j : Fin n)
    (hw : ∀ c : Fin n, ¬ HopWit s.g (s.cpu c) b (j.val + 1))
    (hi : s.g "inh" b = j.val + 1) (hon : s.g "on" (j.val + 1) ≠ 0) (hlo : 78 ≤ (s.cpu j).pc)
    (k : Fin n) (hk : s.g "on" (k.val + 1) = b) :
    s.g "tpri" (j.val + 1) ≤ s.g "tpri" (k.val + 1) := by
  obtain ⟨hpc, hlk⟩ := asleep_above hn h k (by rw [hk]; exact hb)
  have h78 : 78 ≤ (s.cpu k).pc := by
    refine Classical.byContradiction fun hlt => hq k ?_
    exact Or.inl ⟨Or.inl (Or.inr ⟨by omega, by omega⟩), by rw [← hlk, hk]⟩
  exact Nat.le_trans (lent_queued hn h b j hi hon hlo hw)
    (level_quiet hn h b hb hq (by rw [hi]; omega) k hk h78)

/-! ## Under x86-TSO -/

section tso
variable {T : SysT n}

/-- The invariant of the drained view of every state the listing
reaches under x86-TSO (concurrency/lendlock_tso.lean's
`sc_to_tso`). -/
theorem hinv_tso (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : ReachT prog (initT n) T) :
    HInv T.view := sc_to_tso hn (fun _ hs => hinv_reach hn hs) h

theorem lent_queued_tso (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
    (h : ReachT prog (initT n) T) (b : Nat) (j : Fin n) (hi : T.view.g "inh" b = j.val + 1)
    (hon : T.view.g "on" (j.val + 1) ≠ 0) (hlo : 78 ≤ (T.view.cpu j).pc)
    (hw : ∀ c : Fin n, ¬ HopWit T.view.g (T.view.cpu c) b (j.val + 1)) :
    T.view.g "tpri" (j.val + 1) ≤ T.view.g "tepri" b :=
  sc_to_tso hn (Q := fun s => ∀ (b : Nat) (j : Fin n), s.g "inh" b = j.val + 1 →
      s.g "on" (j.val + 1) ≠ 0 → 78 ≤ (s.cpu j).pc →
      (∀ c : Fin n, ¬ HopWit s.g (s.cpu c) b (j.val + 1)) →
      s.g "tpri" (j.val + 1) ≤ s.g "tepri" b)
    (fun _ hs => lent_queued hn hs) h b j hi hon hlo hw

theorem lent_queued_pc_tso (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
    (h : ReachT prog (initT n) T) (b : Nat) (j : Fin n) (hi : T.view.g "inh" b = j.val + 1)
    (hon : T.view.g "on" (j.val + 1) ≠ 0) (hlo : 78 ≤ (T.view.cpu j).pc)
    (hw : ∀ c : Fin n, ¬ hopWin (T.view.cpu c) b) :
    T.view.g "tpri" (j.val + 1) ≤ T.view.g "tepri" b :=
  lent_queued_tso hn h b j hi hon hlo (fun c hc => hw c hc.win)

theorem hop_travels_tso (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
    (h : ReachT prog (initT n) T) (b : Nat) (hb : b ≠ 0)
    (hq : ∀ c : Fin n, ¬ Holds (T.view.cpu c) b) (j : Fin n)
    (hw : ∀ c : Fin n, ¬ HopWit T.view.g (T.view.cpu c) b (j.val + 1))
    (hi : T.view.g "inh" b = j.val + 1) (hon : T.view.g "on" (j.val + 1) ≠ 0)
    (hlo : 78 ≤ (T.view.cpu j).pc) (k : Fin n) (hk : T.view.g "on" (k.val + 1) = b) :
    T.view.g "tpri" (j.val + 1) ≤ T.view.g "tpri" (k.val + 1) :=
  hop_travels hn (lendlock_view_tso hn h) b hb hq j hw hi hon hlo k hk

end tso

/-- info: 'Concurrency.LendLock.hinv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hinv_reach

/-- info: 'Concurrency.LendLock.lent_queued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lent_queued

/-- info: 'Concurrency.LendLock.hop_travels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hop_travels

/-- info: 'Concurrency.LendLock.lent_queued_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lent_queued_tso

end Concurrency.LendLock
