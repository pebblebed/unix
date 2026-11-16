-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_sleep

/-!
# concurrency/lendlock_cand.lean

Whom a lock's record may lend to, of concurrency/lendlock.lean's
listing (PLAN.md, "G8d"): lend_walk2_inv.lean's `Cand` and
`ownerPinned` and lend_walk2_cover.lean's `LendsCand`, at this
listing's pcs, the two proved together as there. A layer on the
first invariant (concurrency/lendlock_step.lean), the flag's
(concurrency/lendlock_flag.lean) and the sleeper's side
(concurrency/lendlock_sleep.lean's `Popped`). Of every state the
listing reaches on at most four CPUs (`n + n ≤ 8`), under SC.

`Cand s t b`: thread `t` owns lock `b`, or its CPU, with `l = b`, is

* between its clear of `b`'s owner word and its lend_return under
  `b`'s chain (`relWin`: 236, 237 with the flag read as set, 240 to
  256), or
* in transit for `b` (`tranWin`): popped and still in its sleep loop
  (219 to 223, its `on` word 0), woken (224, 225), trying the lock
  again (13 to 15, the spin 18 to 21, the chain and the second
  compare-and-swap 22 to 32), or enrolled again and not yet through
  its own lend_return (37 to 47).

What is not the family's. Its release always takes the chain lock,
so its `relWin` is every pc from the clear to lend_return. Here the
release returns by its fast path when the flag reads 0 (237 to 238,
then 345), with no lend_return. So `relWin` has 237 only with `w`
not 0, and a candidate at 236 stays one only if the flag is set:
which it is while anyone rests on the candidate, a walker that holds
the lock's chain (`flagOuter`, `hopFlag`: a lock a walk stands at is
flagged) or the record itself (`flag_while_lends`, the clause that
family had no need of). `CInv.mk'` has that as the last way out of a
window. And the family's spinner goes from a failed compare-and-swap
to the chain lock; here it may spin (18 to 21) and try again with no
chain taken, which `tranWin` takes in.

The invariant (`CInv`): `ownerPinned` (a walker that has read whom to
lend to at the lock it stands at, 84 to 87 and 95 to 159, under that
lock's chain: the thread is a candidate of the lock), `LendsCand` (a
record lends only to a candidate of its lock), the five clauses of
lend_walk2_cover.lean's `CovOK` the two need (`tSelf`, `tO`, `iG`,
`gNot`; `selfR`, the release's `self`), and two facts of the words
that turn a thread's number into its CPU (`ownerRange`, `onDead`).

The method is lendlock_flag.lean's: the carry a Bool of an
instruction (`cdOK`, `tblC`), the rest a case each.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Concurrency.LendLock
open Model

variable {n : Nat} {s : Sys n}

/-! ## Candidates -/

/-- Cleared the owner word of `l` and not yet through lend_return:
the read of the flag, the flag read as set, the chain's acquire and
lend_return to its exchange. The fast path (237 with `w` 0, 238) is
not in it. -/
def relWin (c : Cpu) : Prop :=
  c.pc = 236 ∨ (c.pc = 237 ∧ c.l "w" ≠ 0) ∨ (240 ≤ c.pc ∧ c.pc ≤ 256)

/-- In transit for `l`: popped and still in the sleep loop; woken;
trying the lock again, spinning or under the chain; enrolled again
and not yet through its own lend_return. -/
def tranWin (g : Store) (c : Cpu) : Prop :=
  (219 ≤ c.pc ∧ c.pc ≤ 223 ∧ g "on" (c.id + 1) = 0) ∨ (224 ≤ c.pc ∧ c.pc ≤ 225) ∨
  (13 ≤ c.pc ∧ c.pc ≤ 15) ∨ (18 ≤ c.pc ∧ c.pc ≤ 32) ∨ (37 ≤ c.pc ∧ c.pc ≤ 47)

/-- Thread `t` is one the record of lock `b` may lend to. -/
def Cand (s : Sys n) (t b : Nat) : Prop :=
  s.g "owner" b = t ∨
  ∃ k : Fin n, k.val + 1 = t ∧ (s.cpu k).l "l" = b ∧
    (relWin (s.cpu k) ∨ tranWin s.g (s.cpu k))

/-- Read the thread `o` to lend to at the lock `x` it stands at,
under that lock's chain, and not yet read what `o` sleeps on. -/
abbrev pinP (p : Nat) : Prop := (84 ≤ p ∧ p ≤ 87) ∨ (95 ≤ p ∧ p ≤ 159)

/-- A walker that has read whom to lend to: that thread is still a
candidate of the lock the walk stands at. -/
def ownerPinned (s : Sys n) : Prop :=
  ∀ c : Fin n, pinP (s.cpu c).pc → (s.cpu c).l "o" ≠ 0 →
    Cand s ((s.cpu c).l "o") ((s.cpu c).l "x")

/-- A record lends only to a candidate of its lock. -/
def LendsCand (s : Sys n) : Prop :=
  ∀ b, s.g "inh" b ≠ 0 → Cand s (s.g "inh" b) b

/-- The per-CPU clauses (lend_walk2_cover.lean's names). -/
structure CandCpu (g : Store) (c : Cpu) : Prop where
  /-- lend_return's thread is the CPU's own. -/
  tSelf : ((42 ≤ c.pc ∧ c.pc ≤ 49) ∨ (251 ≤ c.pc ∧ c.pc ≤ 258)) → c.l "t" = c.id + 1
  /-- lend_inherit's thread is the one the walk read. -/
  tO : ((110 ≤ c.pc ∧ c.pc ≤ 135) ∨ (139 ≤ c.pc ∧ c.pc ≤ 157)) → c.l "t" = c.l "o"
  /-- lend_return has read the record of its lock. -/
  iG : (c.pc = 43 ∨ c.pc = 252) → c.l "i" = g "inh" (c.l "l")
  /-- and found it lending to another: nothing to give back. -/
  gNot : (c.pc = 44 ∨ c.pc = 253) → g "inh" (c.l "l") ≠ c.id + 1
  /-- The release has named its thread. -/
  selfR : (249 ≤ c.pc ∧ c.pc ≤ 250) → c.l "self" = c.id + 1

/-- **The candidates' invariant.** -/
structure CInv (s : Sys n) : Prop where
  cpu : ∀ c, CandCpu s.g (s.cpu c)
  pinned : ownerPinned s
  lends : LendsCand s
  /-- An owner word names a thread or none. -/
  ownerRange : ∀ y, s.g "owner" y ≤ n
  /-- The `on` word of no thread stays 0. -/
  onDead : ∀ t, (t = 0 ∨ n < t) → s.g "on" t = 0

/-! ## Across a step -/

theorem pin_holds {c : Cpu} (h : pinP c.pc) : Holds c (c.l "x") := by
  have h' : (84 ≤ c.pc ∧ c.pc ≤ 87) ∨ (95 ≤ c.pc ∧ c.pc ≤ 159) := h
  by_cases e : c.l "x" = c.l "l"
  · rw [e]
    exact outHolds (show (30 ≤ c.pc ∧ c.pc ≤ 33) ∨ (37 ≤ c.pc ∧ c.pc ≤ 218) by omega)
  · exact hopHolds (show c.pc = 214 ∨ (82 ≤ c.pc ∧ c.pc ≤ 90) ∨ (95 ≤ c.pc ∧ c.pc ≤ 162) by omega) e

/-- A lock a walker has read the owner of is flagged: its own by
`flagOuter`, one hopped to by `hopFlag`. -/
theorem pin_flag (hI : Inv s) (hF : FInv s) (c : Fin n) (h : pinP (s.cpu c).pc) :
    s.g "waiters" ((s.cpu c).l "x") = 1 := by
  have h' : (84 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 87) ∨ (95 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 159) := h
  by_cases e : (s.cpu c).l "x" = (s.cpu c).l "l"
  · rw [e]; exact (hI.cpu c).flagOuter (Or.inr (by omega))
  · exact (hF.cpu c).hopFlag
      (show (s.cpu c).pc = 214 ∨ (82 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 90) ∨
        (95 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 162) by omega) e

/-- A candidate across a step of CPU `k` (lend_walk2_step.lean's
`Cand.keep` and `.own` in one): an owner stays one or is the
stepping CPU, now in a window; another thread's clear `on` word is
still clear; and the stepping CPU, if it is the witness, is still in
a window, or owns its lock. -/
theorem Cand.keep {t b : Nat} (h : Cand s t b) (hids : ∀ c, (s.cpu c).id = c.val)
    (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (hw : s.g "owner" b = t → g' "owner" b = t ∨
      (k.val + 1 = t ∧ c'.l "l" = b ∧ (relWin c' ∨ tranWin g' c')))
    (hon0 : ∀ u, s.g "on" u = 0 → u ≠ k.val + 1 → g' "on" u = 0)
    (hC : relWin (s.cpu k) ∨ tranWin s.g (s.cpu k) → k.val + 1 = t → (s.cpu k).l "l" = b →
      ((relWin c' ∨ tranWin g' c') ∧ c'.l "l" = (s.cpu k).l "l") ∨
      g' "owner" ((s.cpu k).l "l") = k.val + 1) :
    Cand { g := g', cpu := upd s.cpu k c', ctx := ctx } t b := by
  rcases h with e | ⟨k2, e1, e2, e3⟩
  · rcases hw e with a | ⟨a1, a2, a3⟩
    · exact Or.inl a
    · exact Or.inr ⟨k, a1, by
        show (upd s.cpu k c' k).l "l" = b ∧
          (relWin (upd s.cpu k c' k) ∨ tranWin g' (upd s.cpu k c' k))
        rw [upd_same]; exact ⟨a2, a3⟩⟩
  · by_cases ek : k2 = k
    · subst ek
      rcases hC e3 e1 e2 with ⟨a1, a2⟩ | a
      · exact Or.inr ⟨k2, e1, by
          show (upd s.cpu k2 c' k2).l "l" = b ∧
            (relWin (upd s.cpu k2 c' k2) ∨ tranWin g' (upd s.cpu k2 c' k2))
          rw [upd_same]; exact ⟨a2.trans e2, a1⟩⟩
      · exact Or.inl (by show g' "owner" b = t; rw [← e2, a, e1])
    · refine Or.inr ⟨k2, e1, ?_⟩
      show (upd s.cpu k c' k2).l "l" = b ∧
        (relWin (upd s.cpu k c' k2) ∨ tranWin g' (upd s.cpu k c' k2))
      rw [upd_ne _ _ _ _ ek]
      refine ⟨e2, ?_⟩
      rcases e3 with a | a
      · exact Or.inl a
      · right
        have hne : (s.cpu k2).id + 1 ≠ k.val + 1 := by
          rw [hids k2]; intro e; exact ek (Fin.ext (by omega))
        unfold tranWin at a ⊢
        rcases a with ⟨a1, a2, a3⟩ | a | a | a | a
        · exact Or.inl ⟨a1, a2, hon0 _ a3 hne⟩
        · exact Or.inr (Or.inl a)
        · exact Or.inr (Or.inr (Or.inl a))
        · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr a)))

/-- Another CPU's clauses across a write: the record of a lock whose
chain it holds is as it was. -/
theorem CandCpu.frame {g g' : Store} {c : Cpu} (h : CandCpu g c)
    (hI : (outerP c.pc ∨ relP c.pc) → g' "inh" (c.l "l") = g "inh" (c.l "l")) :
    CandCpu g' c where
  tSelf := h.tSelf
  tO := h.tO
  iG := fun hp => by
    rw [hI (by
      rcases hp with hp | hp
      · exact Or.inl (show (30 ≤ c.pc ∧ c.pc ≤ 33) ∨ (37 ≤ c.pc ∧ c.pc ≤ 218) by omega)
      · exact Or.inr (show 248 ≤ c.pc ∧ c.pc ≤ 343 by omega))]
    exact h.iG hp
  gNot := fun hp => by
    rw [hI (by
      rcases hp with hp | hp
      · exact Or.inl (show (30 ≤ c.pc ∧ c.pc ≤ 33) ∨ (37 ≤ c.pc ∧ c.pc ≤ 218) by omega)
      · exact Or.inr (show 248 ≤ c.pc ∧ c.pc ≤ 343 by omega))]
    exact h.gNot hp
  selfR := h.selfR

/-- The invariant after a step of CPU `k`, from its parts
(lend_walk2_step.lean's `ownerPinned.keep` and `.own` and
lend_walk2_cover.lean's `Cov.keep`, `.write` and `.owner` in one).
`hW` is the stepping CPU's way out of a window: still in one; or
owner of its lock; or, with the record not lending to it, holder of
its lock's chain (no walker then rests on it) or the flag not set
(no walker stands at an unflagged lock: the fast path). -/
theorem CInv.mk' (hC : CInv s) (hI : Inv s) (hF : FInv s) (k : Fin n) {c' : Cpu} {g' : Store}
    {ctx : Nat → Ctxt}
    (hcpu : CandCpu g' c') (hoth : ∀ c, c ≠ k → CandCpu g' (s.cpu c))
    (hw : ∀ t b, t ≠ 0 → s.g "owner" b = t → g' "owner" b = t ∨
      (k.val + 1 = t ∧ c'.l "l" = b ∧ (relWin c' ∨ tranWin g' c')))
    (hon0 : ∀ u, s.g "on" u = 0 → u ≠ k.val + 1 → g' "on" u = 0)
    (hW : relWin (s.cpu k) ∨ tranWin s.g (s.cpu k) →
      ((relWin c' ∨ tranWin g' c') ∧ c'.l "l" = (s.cpu k).l "l") ∨
      g' "owner" ((s.cpu k).l "l") = k.val + 1 ∨
      ((Holds (s.cpu k) ((s.cpu k).l "l") ∨ s.g "waiters" ((s.cpu k).l "l") ≠ 1) ∧
        g' "inh" ((s.cpu k).l "l") ≠ k.val + 1))
    (hP : pinP c'.pc → c'.l "o" ≠ 0 →
      (pinP (s.cpu k).pc ∧ c'.l "x" = (s.cpu k).l "x" ∧ c'.l "o" = (s.cpu k).l "o") ∨
      Cand { g := g', cpu := upd s.cpu k c', ctx := ctx } (c'.l "o") (c'.l "x"))
    (hL : ∀ b, g' "inh" b ≠ 0 → g' "inh" b = s.g "inh" b ∨
      Cand { g := g', cpu := upd s.cpu k c', ctx := ctx } (g' "inh" b) b)
    (hor : ∀ y, g' "owner" y ≤ n) (hod : ∀ t, (t = 0 ∨ n < t) → g' "on" t = 0) :
    CInv { g := g', cpu := upd s.cpu k c', ctx := ctx } where
  cpu c := by
    show CandCpu g' (upd s.cpu k c' c)
    by_cases e : c = k
    · subst e; rw [upd_same]; exact hcpu
    · rw [upd_ne _ _ _ _ e]; exact hoth c e
  pinned := by
    intro c hp ho
    replace hp : pinP (upd s.cpu k c' c).pc := hp
    replace ho : (upd s.cpu k c' c).l "o" ≠ 0 := ho
    show Cand _ ((upd s.cpu k c' c).l "o") ((upd s.cpu k c' c).l "x")
    by_cases e : c = k
    · subst e
      rw [upd_same] at hp ho ⊢
      rcases hP hp ho with ⟨a1, a2, a3⟩ | a
      · rw [a2, a3]
        have ho' : (s.cpu c).l "o" ≠ 0 := by rw [← a3]; exact ho
        refine Cand.keep (hC.pinned c a1 ho') hI.ids c (hw _ _ ho') hon0 (fun e3 _ _ => ?_)
        exfalso
        have a1' : (84 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 87) ∨
          (95 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 159) := a1
        unfold relWin tranWin at e3
        omega
      · exact a
    · rw [upd_ne _ _ _ _ e] at hp ho ⊢
      refine Cand.keep (hC.pinned c hp ho) hI.ids k (hw _ _ ho) hon0 (fun e3 _ eb => ?_)
      rcases hW e3 with b | b | ⟨b | b, -⟩
      · exact Or.inl b
      · exact Or.inr b
      · rw [eb] at b
        exact absurd (hI.chains.one c k _ (pin_holds hp) b) e
      · rw [eb] at b
        exact absurd (pin_flag hI hF c hp) b
  lends := by
    intro b hb
    replace hb : g' "inh" b ≠ 0 := hb
    show Cand _ (g' "inh" b) b
    rcases hL b hb with e | a
    · rw [e] at hb ⊢
      refine Cand.keep (hC.lends b hb) hI.ids k (hw _ _ hb) hon0 (fun e3 et eb => ?_)
      rcases hW e3 with x | x | ⟨-, x⟩
      · exact Or.inl x
      · exact Or.inr x
      · exact absurd (by rw [eb, e]; exact et.symm) x
    · exact a
  ownerRange := hor
  onDead := hod

/-- The same of a step that writes no owner word, no `on` word and
no record. -/
theorem CInv.loc (hC : CInv s) (hI : Inv s) (hF : FInv s) (k : Fin n) {c' : Cpu} {g' : Store}
    {ctx : Nat → Ctxt}
    (h1 : g' "owner" = s.g "owner") (h2 : g' "on" = s.g "on") (h3 : g' "inh" = s.g "inh")
    (hk : CandCpu g' c')
    (hW : relWin (s.cpu k) ∨ tranWin s.g (s.cpu k) →
      ((relWin c' ∨ tranWin g' c') ∧ c'.l "l" = (s.cpu k).l "l") ∨
      g' "owner" ((s.cpu k).l "l") = k.val + 1 ∨
      ((Holds (s.cpu k) ((s.cpu k).l "l") ∨ s.g "waiters" ((s.cpu k).l "l") ≠ 1) ∧
        g' "inh" ((s.cpu k).l "l") ≠ k.val + 1))
    (hP : pinP c'.pc → c'.l "o" ≠ 0 →
      (pinP (s.cpu k).pc ∧ c'.l "x" = (s.cpu k).l "x" ∧ c'.l "o" = (s.cpu k).l "o") ∨
      Cand { g := g', cpu := upd s.cpu k c', ctx := ctx } (c'.l "o") (c'.l "x")) :
    CInv { g := g', cpu := upd s.cpu k c', ctx := ctx } :=
  hC.mk' hI hF k hk (fun c _ => (hC.cpu c).frame (fun _ => by rw [h3]))
    (fun t b _ e => Or.inl (by rw [h1]; exact e)) (fun u e _ => by rw [h2]; exact e) hW hP
    (fun b _ => Or.inl (by rw [h3])) (fun y => by rw [h1]; exact hC.ownerRange y)
    (fun t ht => by rw [h2]; exact hC.onDead t ht)

/-- A candidate across a step of a CPU in no window, the owner words
and the `on` words as they were. -/
theorem Cand.same {t b : Nat} (h : Cand s t b) (hids : ∀ c, (s.cpu c).id = c.val)
    (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (h1 : g' "owner" = s.g "owner") (h2 : g' "on" = s.g "on")
    (hk : ¬ (relWin (s.cpu k) ∨ tranWin s.g (s.cpu k))) :
    Cand { g := g', cpu := upd s.cpu k c', ctx := ctx } t b :=
  h.keep hids k (fun e => Or.inl (by rw [h1]; exact e)) (fun u e _ => by rw [h2]; exact e)
    (fun e3 _ _ => absurd e3 hk)

/-! ## The table -/

theorem rg_iff {a b p : Nat} : rg a b p = true ↔ a ≤ p ∧ p ≤ b := by simp [rg]

/-- The pcs of `tranWin`. -/
def tranB (p : Nat) : Bool := rg 219 225 p || rg 13 15 p || rg 18 32 p || rg 37 47 p

/-- A step from `p` to `q` leaves no window (236 and 237 are cases)
and does not assign the lock; it enters the sleep loop from no other
part of the transit. -/
def winStay (p q : Nat) (d : Option String) : Bool :=
  (!rg 240 256 p || (rg 240 256 q && d != some "l")) &&
  (!tranB p || (tranB q && d != some "l" && (!rg 219 223 q || rg 219 223 p)))

def pinB (p : Nat) : Bool := rg 84 87 p || rg 95 159 p

/-- A step enters no pin, and assigns neither of its locals. -/
def pinStay (p q : Nat) (d : Option String) : Bool :=
  !pinB q || (pinB p && d != some "o" && d != some "x")

def rSelf (p : Nat) : Bool := rg 42 49 p || rg 251 258 p
def rTO (p : Nat) : Bool := rg 110 135 p || rg 139 157 p
def rIG (p : Nat) : Bool := p == 43 || p == 252
def rGNot (p : Nat) : Bool := p == 44 || p == 253

/-- The instruction writes none of the three words, brings its CPU
into no clause's range and out of no window, and assigns no local a
clause or a window reads. -/
def cdOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "owner" && ins.keepsW "on" && ins.keepsW "inh" &&
  p != 236 && p != 237 &&
  (ins.nextPcs p).all fun q =>
    stayOK rSelf ["t"] p q ins.def? && stayOK rTO ["t", "o"] p q ins.def? &&
    stayOK rIG ["i", "l"] p q ins.def? && stayOK rGNot ["l"] p q ins.def? &&
    stayOK (rg 249 250) ["self"] p q ins.def? && winStay p q ins.def? && pinStay p q ins.def?

def cPcs : List Nat :=
  [13, 14, 15, 31, 32, 38, 41, 42, 43, 44, 47, 83, 85, 94, 109, 118, 134, 138, 147, 235, 236, 237,
   248, 250, 251, 252, 253, 256, 279, 324]

set_option maxRecDepth 100000 in
theorem tblC : allPcs progL.1 351 (fun p => cPcs.contains p) cdOK = true := by
  decide +kernel

theorem tranWin_congr {g g' : Store} {c : Cpu} (h : g' "on" = g "on") :
    tranWin g' c ↔ tranWin g c := by
  unfold tranWin; rw [h]

/-- A CPU's clauses across its own step that passes the check. -/
theorem CandCpu.keep {g : Store} {c c' : Cpu} {d : Option String} (h : CandCpu g c)
    (hid : c'.id = c.id) (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (k1 : stayOK rSelf ["t"] c.pc c'.pc d = true)
    (k2 : stayOK rTO ["t", "o"] c.pc c'.pc d = true)
    (k3 : stayOK rIG ["i", "l"] c.pc c'.pc d = true)
    (k4 : stayOK rGNot ["l"] c.pc c'.pc d = true)
    (k5 : stayOK (rg 249 250) ["self"] c.pc c'.pc d = true) : CandCpu g c' := by
  refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨a1, a2⟩ := stay_sound (R := rSelf) k1
      (by simp only [rSelf, Bool.or_eq_true, rg_iff]; exact hq)
    rw [hl _ (a2 "t" (by simp)), hid]
    exact h.tSelf (by simpa only [rSelf, Bool.or_eq_true, rg_iff] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rTO) k2
      (by simp only [rTO, Bool.or_eq_true, rg_iff]; exact hq)
    rw [hl _ (a2 "t" (by simp)), hl _ (a2 "o" (by simp))]
    exact h.tO (by simpa only [rTO, Bool.or_eq_true, rg_iff] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rIG) k3
      (by simp only [rIG, Bool.or_eq_true, beq_iff_eq]; exact hq)
    rw [hl _ (a2 "i" (by simp)), hl _ (a2 "l" (by simp))]
    exact h.iG (by simpa only [rIG, Bool.or_eq_true, beq_iff_eq] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rGNot) k4
      (by simp only [rGNot, Bool.or_eq_true, beq_iff_eq]; exact hq)
    rw [hl _ (a2 "l" (by simp)), hid]
    exact h.gNot (by simpa only [rGNot, Bool.or_eq_true, beq_iff_eq] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 249 250) k5 (rg_iff.2 hq)
    rw [hl _ (a2 "self" (by simp)), hid]
    exact h.selfR (rg_iff.1 a1)

/-- A CPU in a window is in one after a step that passes. -/
theorem win_sound {g : Store} {c c' : Cpu} {d : Option String} (hid : c'.id = c.id)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y) (h6 : c.pc ≠ 236) (h7 : c.pc ≠ 237)
    (hk : winStay c.pc c'.pc d = true) (hw : relWin c ∨ tranWin g c) :
    (relWin c' ∨ tranWin g c') ∧ c'.l "l" = c.l "l" := by
  unfold winStay at hk
  rw [Bool.and_eq_true] at hk
  obtain ⟨k1, k2⟩ := hk
  rcases hw with hw | hw
  · have hr : rg 240 256 c.pc = true := rg_iff.2 (by unfold relWin at hw; omega)
    rw [hr] at k1
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq] at k1
    exact ⟨Or.inl (Or.inr (Or.inr (rg_iff.1 k1.1))), hl _ k1.2⟩
  · have hr : tranB c.pc = true := by
      unfold tranWin at hw
      simp only [tranB, Bool.or_eq_true, rg_iff]; omega
    rw [hr] at k2
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq,
      Bool.or_eq_true, Bool.not_eq_true'] at k2
    obtain ⟨⟨a1, a2⟩, a3⟩ := k2
    simp only [tranB, Bool.or_eq_true, rg_iff] at a1
    refine ⟨Or.inr ?_, hl _ a2⟩
    unfold tranWin at hw ⊢
    rw [hid]
    by_cases hq : 219 ≤ c'.pc ∧ c'.pc ≤ 223
    · have hpq : 219 ≤ c.pc ∧ c.pc ≤ 223 := by
        rcases a3 with a3 | a3
        · rw [rg_iff.2 hq] at a3; exact absurd a3 (by simp)
        · exact rg_iff.1 a3
      rcases hw with ⟨-, -, h0⟩ | hw
      · exact Or.inl ⟨hq.1, hq.2, h0⟩
      · omega
    · omega

theorem pin_sound {c c' : Cpu} {d : Option String} (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (hk : pinStay c.pc c'.pc d = true) (hq : pinP c'.pc) :
    pinP c.pc ∧ c'.l "x" = c.l "x" ∧ c'.l "o" = c.l "o" := by
  have hq' : pinB c'.pc = true := by
    simp only [pinB, Bool.or_eq_true, rg_iff]; exact hq
  simp only [pinStay, hq', Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq]
    at hk
  obtain ⟨⟨a1, a2⟩, a3⟩ := hk
  simp only [pinB, Bool.or_eq_true, rg_iff] at a1
  exact ⟨a1, hl _ a3, hl _ a2⟩

theorem neutral_c {k : Fin n} {v : Nat} {ins : Instr} (hI : Inv s) (hF : FInv s) (hC : CInv s)
    (hi : prog[(s.cpu k).pc]? = some ins) (hx : cdOK (s.cpu k).pc ins = true) :
    CInv (step prog s k v) := by
  simp only [cdOK, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨hpl, k1⟩, k2⟩, k3⟩, h6⟩, h7⟩, hq⟩ := hx
  rw [step_plain hi hpl]
  obtain ⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩ := hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
  have hl := exec_frame s.g (s.cpu k) v ins
  have hid := Wait.exec_id s.g (s.cpu k) v ins
  have e1 := exec_keepsW k1 s.g (s.cpu k) v
  have e2 := exec_keepsW k2 s.g (s.cpu k) v
  have e3 := exec_keepsW k3 s.g (s.cpu k) v
  refine hC.loc hI hF k e1 e2 e3 ?_ (fun hw => Or.inl ?_) (fun hp _ => Or.inl ?_)
  · exact ((hC.cpu k).frame (fun _ => by rw [e3])).keep hid hl q1 q2 q3 q4 q5
  · rw [tranWin_congr e2]
    exact win_sound hid hl h6 h7 q6 hw
  · exact pin_sound hl q7 hp

/-! ## The cases by name -/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

set_option hygiene false in
/-- The stepping CPU's clauses at its new pc: out of force, or
carried from the old pc's; what is left is what the step brings
into force. -/
macro "ck " hp:ident : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals try (first
    | (intro hq; dsimp only at hq; omega)
    | (intro hq
       have hf := (hC.cpu k).tSelf (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hC.cpu k).tO (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hC.cpu k).iG (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hC.cpu k).gNot (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := (hC.cpu k).selfR (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf))))

/-- The stepping CPU was in no window. -/
macro "nowin" : tactic => `(tactic| (
  intro hw; exfalso; unfold relWin tranWin at hw; omega))

/-- The stepping CPU is at no pin after the step. -/
macro "nopin" : tactic => `(tactic| (
  intro hq; exact absurd hq (by dsimp only [pinP]; omega)))

/-- The stepping CPU's pin is the one it had. -/
macro "keeppin" : tactic => `(tactic| (
  intro _ _
  exact Or.inl ⟨by dsimp only [pinP]; omega, by simp [upd_apply], by simp [upd_apply]⟩))

/-- The stepping CPU is in transit after the step, by its pc. -/
macro "tranin" : tactic => `(tactic| (
  intro _
  exact Or.inl ⟨Or.inr (by unfold tranWin; dsimp only; omega), by simp [upd_apply]⟩))

/-- The stepping CPU is in the release's window after the step. -/
macro "relin" : tactic => `(tactic| (
  intro _
  exact Or.inl ⟨Or.inl (by unfold relWin; dsimp only; omega), by simp [upd_apply]⟩))

set_option hygiene false in
/-- The lock's compare-and-swap, at 14 and at 31. Won: no thread
owned the lock. Either way the CPU is still in transit. -/
macro "ccas " hp:ident : tactic => `(tactic| (
  have hself := (hI.cpu k).selfId (by omega)
  have hidk := hI.ids k
  by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0
  · step_simp $hp prog_eq
    simp only [h0, ↓reduceIte]
    refine hC.mk' hI hF k ?_ (fun c _ => (hC.cpu c).frame (fun _ => by simp [Store.set_def]))
      (fun t b ht e => Or.inl ?_) (fun u e _ => by simpa [Store.set_def] using e)
      (by tranin) (by nopin)
      (fun b _ => Or.inl (by simp [Store.set_def])) (fun y => ?_)
      (fun t ht => by simpa [Store.set_def] using hC.onDead t ht)
    · ck $hp
    · have eb : b ≠ (s.cpu k).l "l" := fun eb => ht (by rw [← e, eb, h0])
      simpa [Store.set_def, eb] using e
    · by_cases e : y = (s.cpu k).l "l"
      · have := k.isLt
        simp [Store.set_def, e, hself, hidk]; omega
      · simpa [Store.set_def, e] using hC.ownerRange y
  · step_simp $hp prog_eq
    simp only [h0, ↓reduceIte]
    refine hC.loc hI hF k rfl rfl rfl ?_ (by tranin) (by nopin)
    ck $hp))

/-- The loop's head: its test is `tt`, and the exit the listing
names is never taken. -/
theorem c_13 (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 13) : CInv (step prog s k v) := by
  step_simp hp prog_eq
  simp only [↓reduceIte]
  refine hC.loc hI hF k rfl rfl rfl ?_ (by tranin) (by nopin)
  ck hp

theorem c_14 (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 14) : CInv (step prog s k v) := by
  ccas hp

theorem c_31 (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 31) : CInv (step prog s k v) := by
  ccas hp

/-- The test of the compare-and-swap: won, the thread owns its lock;
lost, it is still in transit. -/
theorem c_15 (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 15) : CInv (step prog s k v) := by
  have hwon := (hI.cpu k).wonB (Or.inl hp)
  have hidk := hI.ids k
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine hC.loc hI hF k rfl rfl rfl ?_ (fun _ => Or.inr (Or.inl ?_)) (by nopin)
    · ck hp
    · rw [← hidk]; exact hwon (by simpa using hc)
  · refine hC.loc hI hF k rfl rfl rfl ?_ (by tranin) (by nopin)
    ck hp

theorem c_32 (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 32) : CInv (step prog s k v) := by
  have hwon := (hI.cpu k).wonB (Or.inr hp)
  have hidk := hI.ids k
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine hC.loc hI hF k rfl rfl rfl ?_ (fun _ => Or.inr (Or.inl ?_)) (by nopin)
    · ck hp
    · rw [← hidk]; exact hwon (by simpa using hc)
  · refine hC.loc hI hF k rfl rfl rfl ?_ (by tranin) (by nopin)
    ck hp

/-- The enrolment: the thread's own `on` word. -/
theorem c_38 (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 38) : CInv (step prog s k v) := by
  have hself := (hI.cpu k).selfId (by omega)
  have hidk := hI.ids k
  step_simp hp prog_eq
  refine hC.mk' hI hF k ?_ (fun c _ => (hC.cpu c).frame (fun _ => by simp [Store.set_def]))
    (fun t b _ e => Or.inl (by simpa [Store.set_def] using e)) (fun u e hu => ?_)
    (by tranin) (by nopin)
    (fun b _ => Or.inl (by simp [Store.set_def]))
    (fun y => by simpa [Store.set_def] using hC.ownerRange y) (fun t ht => ?_)
  · ck hp
  · have hne : u ≠ (s.cpu k).l "self" := by rw [hself, hidk]; exact hu
    simpa [Store.set_def, hne] using e
  · have hne : t ≠ (s.cpu k).l "self" := by
      rw [hself, hidk]; have := k.isLt; omega
    simpa [Store.set_def, hne] using hC.onDead t ht

theorem c_41 (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 41) : CInv (step prog s k v) := by
  have hself := (hI.cpu k).selfId (by omega)
  step_simp hp prog_eq
  refine hC.loc hI hF k rfl rfl rfl ?_ (by tranin) (by nopin)
  ck hp
  intro _; simpa [upd_apply] using hself

theorem c_42 (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 42) : CInv (step prog s k v) := by
  have hts := (hF.cpu k).tsBlk (by omega)
  step_simp hp prog_eq
  refine hC.loc hI hF k rfl rfl rfl ?_ (by tranin) (by nopin)
  ck hp
  intro _; simp [upd_apply, hts]

/-- lend_return's test: the record lends to another thread. -/
theorem c_43 (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 43) : CInv (step prog s k v) := by
  have hi := (hC.cpu k).iG (Or.inl hp)
  have ht := (hC.cpu k).tSelf (Or.inl (by omega))
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine hC.loc hI hF k rfl rfl rfl ?_ (by tranin) (by nopin)
    ck hp
    intro _
    show s.g "inh" ((s.cpu k).l "l") ≠ (s.cpu k).id + 1
    rw [← hi, ← ht]; simpa using hc
  · refine hC.loc hI hF k rfl rfl rfl ?_ (by tranin) (by nopin)
    ck hp

/-- Nothing to give back: the thread leaves its transit holding its
lock's chain, the record lending to another. -/
theorem c_44 (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 44) : CInv (step prog s k v) := by
  have hg := (hC.cpu k).gNot (Or.inl hp)
  have hidk := hI.ids k
  have hh : Holds (s.cpu k) ((s.cpu k).l "l") :=
    outHolds (show (30 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 33) ∨
      (37 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 218) by omega)
  step_simp hp prog_eq
  refine hC.loc hI hF k rfl rfl rfl ?_
    (fun _ => Or.inr (Or.inr ⟨Or.inl hh, by rw [← hidk]; exact hg⟩)) (by nopin)
  ck hp

theorem c_253 (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 253) : CInv (step prog s k v) := by
  have hg := (hC.cpu k).gNot (Or.inr hp)
  have hidk := hI.ids k
  have hh : Holds (s.cpu k) ((s.cpu k).l "l") :=
    relHolds (show 248 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 343 by omega)
  step_simp hp prog_eq
  refine hC.loc hI hF k rfl rfl rfl ?_
    (fun _ => Or.inr (Or.inr ⟨Or.inl hh, by rw [← hidk]; exact hg⟩)) (by nopin)
  ck hp

set_option hygiene false in
/-- A write of a record by a CPU that holds its lock's chain (`hh`),
the rest of the step given: the other CPUs' clauses, the owner words
and the `on` words. -/
macro "cinh " hp:ident " with " w:term ", " p:term ", " l:term : tactic => `(tactic| (
  refine hC.mk' hI hF k ?_ (fun c hck => (hC.cpu c).frame (fun hr => ?_))
    (fun t b _ e => Or.inl (by simpa [Store.set_def] using e))
    (fun u e _ => by simpa [Store.set_def] using e) $w $p $l
    (fun y => by simpa [Store.set_def] using hC.ownerRange y)
    (fun t ht => by simpa [Store.set_def] using hC.onDead t ht)
  · ck $hp
  · have e := holds_ne hI hck (Or.inl ⟨hr, rfl⟩) hh
    simp [Store.set_def, e]))

/-- lend_return's give-back, in the block: the record lends to
nobody, and the thread leaves its transit holding the chain. -/
theorem c_47 (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 47) : CInv (step prog s k v) := by
  have hts := (hF.cpu k).tsBlk (by omega)
  have hl : Holds (s.cpu k) ((s.cpu k).l "l") :=
    outHolds (show (30 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 33) ∨
      (37 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 218) by omega)
  have hh : Holds (s.cpu k) ((s.cpu k).l "ts") := by rw [hts]; exact hl
  step_simp hp prog_eq
  cinh hp with (fun _ => Or.inr (Or.inr ⟨Or.inl hl, by simp [Store.set_def, hts]⟩)),
    (by nopin), (fun b hb => Or.inl ?_)
  by_cases e : b = (s.cpu k).l "ts"
  · simp [Store.set_def, e] at hb
  · simp [Store.set_def, e]

theorem c_256 (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 256) : CInv (step prog s k v) := by
  have hts := (hF.cpu k).tsRel (by omega)
  have hl : Holds (s.cpu k) ((s.cpu k).l "l") :=
    relHolds (show 248 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 343 by omega)
  have hh : Holds (s.cpu k) ((s.cpu k).l "ts") := by rw [hts]; exact hl
  step_simp hp prog_eq
  cinh hp with (fun _ => Or.inr (Or.inr ⟨Or.inl hl, by simp [Store.set_def, hts]⟩)),
    (by nopin), (fun b hb => Or.inl ?_)
  by_cases e : b = (s.cpu k).l "ts"
  · simp [Store.set_def, e] at hb
  · simp [Store.set_def, e]

/-- The walk reads the owner: a candidate by the owner word. -/
theorem c_83 (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 83) : CInv (step prog s k v) := by
  step_simp hp prog_eq
  refine hC.loc hI hF k rfl rfl rfl ?_ (by nowin) (fun _ _ => Or.inr (Or.inl ?_))
  · ck hp
  · simp [upd_apply]

/-- The walk at a free lock reads the record: a candidate by
`LendsCand`, which is why the two are proved together. -/
theorem c_85 (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 85) : CInv (step prog s k v) := by
  have hnw : ¬ (relWin (s.cpu k) ∨ tranWin s.g (s.cpu k)) := by
    unfold relWin tranWin; omega
  have hl := hC.lends ((s.cpu k).l "x")
  step_simp hp prog_eq
  refine hC.loc hI hF k rfl rfl rfl ?_ (fun hw => absurd hw hnw) (fun _ ho => Or.inr ?_)
  · ck hp
  · have ho' : s.g "inh" ((s.cpu k).l "x") ≠ 0 := by simpa [upd_apply] using ho
    simp only [upd_apply, ↓reduceIte]
    simp
    exact (hl ho').same hI.ids k rfl rfl hnw

theorem c_94 (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 94) : CInv (step prog s k v) :=
  ((hI.cpu k).dead (Or.inl hp)).elim

theorem c_109 (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 109) : CInv (step prog s k v) := by
  step_simp hp prog_eq
  refine hC.loc hI hF k rfl rfl rfl ?_ (by nowin) (by keeppin)
  ck hp
  intro _; simp [upd_apply]

theorem c_138 (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 138) : CInv (step prog s k v) := by
  step_simp hp prog_eq
  refine hC.loc hI hF k rfl rfl rfl ?_ (by nowin) (by keeppin)
  ck hp
  intro _; simp [upd_apply]

set_option hygiene false in
/-- lend_inherit's write of the record, in the walk (118, 147): to
the thread the walk read, a candidate of the lock by its pin. -/
macro "cwalk " hp:ident : tactic => `(tactic| (
  have hts := (hF.cpu k).tsX (by omega)
  have hto := (hC.cpu k).tO (by omega)
  have hpin : pinP (s.cpu k).pc := by dsimp only [pinP]; omega
  have hh : Holds (s.cpu k) ((s.cpu k).l "ts") := by rw [hts]; exact pin_holds hpin
  have hnw : ¬ (relWin (s.cpu k) ∨ tranWin s.g (s.cpu k)) := by
    unfold relWin tranWin; omega
  have hcand := hC.pinned k hpin
  step_simp $hp prog_eq
  cinh $hp with (fun hw => absurd hw hnw), (by keeppin), (fun b hb => ?_)
  by_cases e : b = (s.cpu k).l "ts"
  · right
    have e1 : (s.g.set "inh" ((s.cpu k).l "ts") ((s.cpu k).l "t")) "inh" b = (s.cpu k).l "o" := by
      simp [Store.set_def, e, hto]
    have ho : (s.cpu k).l "o" ≠ 0 := by rw [← e1]; exact hb
    rw [e1, e, hts]
    exact (hcand ho).same hI.ids k (by funext x; simp [Store.set_def])
      (by funext x; simp [Store.set_def]) hnw
  · left; simp [Store.set_def, e]))

theorem c_118 (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 118) : CInv (step prog s k v) := by
  cwalk hp

theorem c_147 (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 147) : CInv (step prog s k v) := by
  cwalk hp

/-- The waive: the record lends to nobody. -/
theorem c_134 (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 134) : CInv (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hpin : pinP (s.cpu k).pc := by dsimp only [pinP]; omega
  have hh : Holds (s.cpu k) ((s.cpu k).l "ts") := by rw [hts]; exact pin_holds hpin
  step_simp hp prog_eq
  cinh hp with (by nowin), (by keeppin), (fun b hb => Or.inl ?_)
  by_cases e : b = (s.cpu k).l "ts"
  · simp [Store.set_def, e] at hb
  · simp [Store.set_def, e]

/-- The release's clear of the owner word: the owner is now in the
release's window. -/
theorem c_235 (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 235) : CInv (step prog s k v) := by
  have hrl := (hI.cpu k).relL (by omega)
  have hown := (hI.cpu k).topOwned (Or.inl (by omega)) (by rw [← hrl.1]; exact hrl.2)
  rw [← hrl.1] at hown
  have hidk := hI.ids k
  step_simp hp prog_eq
  refine hC.mk' hI hF k ?_ (fun c _ => (hC.cpu c).frame (fun _ => by simp [Store.set_def]))
    (fun t b ht e => ?_) (fun u e _ => by simpa [Store.set_def] using e)
    (by nowin) (by nopin)
    (fun b _ => Or.inl (by simp [Store.set_def])) (fun y => ?_)
    (fun t ht => by simpa [Store.set_def] using hC.onDead t ht)
  · ck hp
  · by_cases eb : b = (s.cpu k).l "l"
    · right
      refine ⟨?_, by simp [upd_apply, eb], Or.inl (Or.inl rfl)⟩
      rw [← e, eb, hown, hidk]
    · left; simpa [Store.set_def, eb] using e
  · by_cases e : y = (s.cpu k).l "l"
    · simp [Store.set_def, e]
    · simpa [Store.set_def, e] using hC.ownerRange y

/-- The release's read of the flag. Set: the thread stays in its
window, bound for the chain. Clear: the fast path; then the record
lends to nobody (`flag_while_lends`), and no walker stands at the
lock (`CInv.mk'`). -/
theorem c_236 (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 236) : CInv (step prog s k v) := by
  step_simp hp prog_eq
  refine hC.loc hI hF k rfl rfl rfl ?_ (fun _ => ?_) (by nopin)
  · ck hp
  · by_cases hw : s.g "waiters" ((s.cpu k).l "l") = 1
    · exact Or.inl ⟨Or.inl (Or.inr (Or.inl ⟨rfl, by simp [upd_apply, hw]⟩)), by simp [upd_apply]⟩
    · exact Or.inr (Or.inr ⟨Or.inr hw, fun e => hw (hF.lf _ (by rw [e]; omega))⟩)

theorem c_237 (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 237) : CInv (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine hC.loc hI hF k rfl rfl rfl ?_ (fun hw => ?_) (by nopin)
    · ck hp
    · exfalso
      have hw0 : (s.cpu k).l "w" = 0 := by simpa using hc
      unfold relWin tranWin at hw
      omega
  · refine hC.loc hI hF k rfl rfl rfl ?_ (by relin) (by nopin)
    ck hp

theorem c_248 (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 248) : CInv (step prog s k v) := by
  have hcur := (hI.cpu k).cur (by omega)
  step_simp hp prog_eq
  refine hC.loc hI hF k rfl rfl rfl ?_ (by relin) (by nopin)
  ck hp
  intro _; simpa [upd_apply] using hcur

theorem c_250 (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 250) : CInv (step prog s k v) := by
  step_simp hp prog_eq
  refine hC.loc hI hF k rfl rfl rfl ?_ (by relin) (by nopin)
  ck hp

theorem c_251 (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 251) : CInv (step prog s k v) := by
  have hts := (hF.cpu k).tsRel (by omega)
  step_simp hp prog_eq
  refine hC.loc hI hF k rfl rfl rfl ?_ (by relin) (by nopin)
  ck hp
  intro _; simp [upd_apply, hts]

theorem c_252 (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 252) : CInv (step prog s k v) := by
  have hi := (hC.cpu k).iG (Or.inr hp)
  have ht := (hC.cpu k).tSelf (Or.inr (by omega))
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine hC.loc hI hF k rfl rfl rfl ?_ (by relin) (by nopin)
    ck hp
    intro _
    show s.g "inh" ((s.cpu k).l "l") ≠ (s.cpu k).id + 1
    rw [← hi, ← ht]; simpa using hc
  · refine hC.loc hI hF k rfl rfl rfl ?_ (by relin) (by nopin)
    ck hp

/-- The wake's clear of the popped thread's `on` word. -/
theorem c_279 (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 279) : CInv (step prog s k v) := by
  step_simp hp prog_eq
  refine hC.mk' hI hF k ?_ (fun c _ => (hC.cpu c).frame (fun _ => by simp [Store.set_def]))
    (fun t b _ e => Or.inl (by simpa [Store.set_def] using e)) (fun u e _ => ?_)
    (by nowin) (by nopin)
    (fun b _ => Or.inl (by simp [Store.set_def]))
    (fun y => by simpa [Store.set_def] using hC.ownerRange y) (fun t ht => ?_)
  · ck hp
  · by_cases eu : u = (s.cpu k).l "t" <;> simp [Store.set_def, eu, e]
  · by_cases et : t = (s.cpu k).l "t" <;> simp [Store.set_def, et, hC.onDead t ht]

/-- The release lends to the thread it popped: in its sleep loop on
this lock, its `on` word cleared (`Popped`), so in transit. -/
theorem c_324 (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 324) : CInv (step prog s k v) := by
  have hts := (hF.cpu k).tsRel (by omega)
  have hh : Holds (s.cpu k) ((s.cpu k).l "ts") := by
    rw [hts]; exact relHolds (show 248 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 343 by omega)
  have hnw : ¬ (relWin (s.cpu k) ∨ tranWin s.g (s.cpu k)) := by
    unfold relWin tranWin; omega
  obtain ⟨j, ej, hjp, hjl, hon, -⟩ := hPop k (show 273 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 335 by omega)
  have ht : pT (s.cpu k) = (s.cpu k).l "t" := by simp [pT, hp]
  rw [ht] at ej hon
  have hon0 := hon (by omega)
  have hjk : j ≠ k := fun e => by rw [e] at hjp; omega
  have hidj := hI.ids j
  step_simp hp prog_eq
  cinh hp with (fun hw => absurd hw hnw), (by nopin), (fun b hb => ?_)
  by_cases e : b = (s.cpu k).l "ts"
  · right
    have e1 : (s.g.set "inh" ((s.cpu k).l "ts") ((s.cpu k).l "t")) "inh" b = (s.cpu k).l "t" := by
      simp [Store.set_def, e]
    rw [e1, e]
    refine Or.inr ⟨j, ej, ?_⟩
    dsimp only
    rw [upd_ne _ _ _ _ hjk]
    refine ⟨by rw [hjl, hts], Or.inr (Or.inl ⟨hjp.1, hjp.2, ?_⟩)⟩
    rw [hidj, ej]; simpa [Store.set_def] using hon0
  · left; simp [Store.set_def, e]

/-! ## Every step, every reachable state -/

theorem cinv_step (hI : Inv s) (hF : FInv s) (hPop : Popped s) (hC : CInv s) (k : Fin n)
    (v : Nat) : CInv (step prog s k v) := by
  by_cases hN' : 351 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hC
  have hN : (s.cpu k).pc < 351 := by omega
  cases hx : cPcs.contains (s.cpu k).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblC hN hx
    rw [← progL.2] at hi
    exact neutral_c hI hF hC hi ho
  | true =>
    simp only [cPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · exact c_13 hI hF hPop hC k v hp
    · exact c_14 hI hF hPop hC k v hp
    · exact c_15 hI hF hPop hC k v hp
    · exact c_31 hI hF hPop hC k v hp
    · exact c_32 hI hF hPop hC k v hp
    · exact c_38 hI hF hPop hC k v hp
    · exact c_41 hI hF hPop hC k v hp
    · exact c_42 hI hF hPop hC k v hp
    · exact c_43 hI hF hPop hC k v hp
    · exact c_44 hI hF hPop hC k v hp
    · exact c_47 hI hF hPop hC k v hp
    · exact c_83 hI hF hPop hC k v hp
    · exact c_85 hI hF hPop hC k v hp
    · exact c_94 hI hF hPop hC k v hp
    · exact c_109 hI hF hPop hC k v hp
    · exact c_118 hI hF hPop hC k v hp
    · exact c_134 hI hF hPop hC k v hp
    · exact c_138 hI hF hPop hC k v hp
    · exact c_147 hI hF hPop hC k v hp
    · exact c_235 hI hF hPop hC k v hp
    · exact c_236 hI hF hPop hC k v hp
    · exact c_237 hI hF hPop hC k v hp
    · exact c_248 hI hF hPop hC k v hp
    · exact c_250 hI hF hPop hC k v hp
    · exact c_251 hI hF hPop hC k v hp
    · exact c_252 hI hF hPop hC k v hp
    · exact c_253 hI hF hPop hC k v hp
    · exact c_256 hI hF hPop hC k v hp
    · exact c_279 hI hF hPop hC k v hp
    · exact c_324 hI hF hPop hC k v hp

theorem cinv_init : CInv (init n) where
  cpu := fun c => by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro hq <;> simp [init] at hq
  pinned := fun c hp => absurd hp (by simp [init, pinP])
  lends := fun b hb => absurd rfl hb
  ownerRange := fun y => Nat.zero_le _
  onDead := fun t _ => rfl

/-- **The candidates' invariant, of every reachable state.** -/
theorem cinv_reach (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    CInv s := by
  induction h with
  | refl => exact cinv_init
  | next i v hr ih =>
    obtain ⟨hI, -, -⟩ := vinv_reach hn hr
    exact cinv_step hI (finv_reach hn hr) (popped hn hr) ih i v

/-! ## The theorems -/

/-- **ownerPinned.** A walker that has read whom to lend to at the
lock it stands at, and holds that lock's chain: the thread owns the
lock, or is in its release's window, or is in transit for it. -/
theorem owner_pinned (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    ownerPinned s :=
  (cinv_reach hn h).pinned

/-- **A record lends only to a candidate of its lock**: to the
owner, to a releaser that has not yet given its loan back and is
bound for the chain, or to a thread in transit. -/
theorem lends_to_cand (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    LendsCand s :=
  (cinv_reach hn h).lends

/-- A candidate's release does not return by its fast path: at the
test of the flag (237) a thread a walker rests on, or the record
lends to, has read the flag as set. -/
theorem cand_slow (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s)
    (k : Fin n) (hp : (s.cpu k).pc = 237)
    (hc : s.g "inh" ((s.cpu k).l "l") = k.val + 1 ∨
      ∃ c : Fin n, pinP (s.cpu c).pc ∧ (s.cpu c).l "o" = k.val + 1 ∧
        (s.cpu c).l "x" = (s.cpu k).l "l") :
    (s.cpu k).l "w" ≠ 0 := by
  obtain ⟨hI, -, -⟩ := vinv_reach hn h
  have hC := cinv_reach hn h
  have hg := (hI.cpu k).gave (by omega)
  have key : Cand s (k.val + 1) ((s.cpu k).l "l") := by
    rcases hc with e | ⟨c, hc, eo, ex⟩
    · have := hC.lends ((s.cpu k).l "l") (by rw [e]; omega)
      rwa [e] at this
    · have := hC.pinned c hc (by rw [eo]; omega)
      rwa [eo, ex] at this
  clear hc
  rcases key with e | ⟨k2, e1, -, e3⟩
  · rw [hI.ids k] at hg; exact absurd e hg
  · have : k2 = k := Fin.ext (by omega)
    subst this
    unfold relWin tranWin at e3
    omega

/-- info: 'Concurrency.LendLock.cinv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cinv_reach

/-- info: 'Concurrency.LendLock.owner_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms owner_pinned

/-- info: 'Concurrency.LendLock.lends_to_cand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lends_to_cand

/-- info: 'Concurrency.LendLock.cand_slow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cand_slow

end Concurrency.LendLock
