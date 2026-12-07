-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock2_hold

/-!
# concurrency/gatelock2_cand.lean

Whom a lock's record may lend to, of concurrency/gatelock2.lean's
listing, on every state reached on at most `MAX_CPUS = 8` CPUs under
SC (Linear PEB-1144). concurrency/lendlock2_cand.lean, with the
candidate redefined for the gate: the walk reads a lock's holder
from the gate word, so a candidate of lock `b` (`Cand`) is

* the thread `gate[b]` names: the owner, a thread that has won the
  gate and not yet the owner word, a release that has not let the
  gate go, or a sleeper handed it; or
* a release of `b` past its free of the gate on the fast path and
  not yet through its second look at the flag, or bound for the
  chain, or not yet through `lend_return` (`relWin`); or
* a thread in its acquire of `b`, or woken from its sleep on `b`
  (`tranWin`).

What moved. lendlock2's argument at the release's one read of the
flag (clear: no walker is pinned at the lock, its record lends to
nobody) is at the SECOND look. New: the slow path lets the gate go
(freed, or handed on) under the lock's chain and past its own
`lend_return`, so no walker is pinned there and the record does not
lend to it (`gNot`, kept from the loan returned to the gate let
go); at the hand-off the gate's new holder is a candidate by the
gate word.

* `owner_pinned`: a walker that has read `o` at `x` under `x`'s
  chain finds `o` a candidate of `x`.
* `lends_to_cand`: a record lends only to a candidate of its lock.
* `retire_clean_inh`: a dead lock's record lends to nobody.
* `cand_step_pin`: while a CPU is pinned at `x`, a step of another
  CPU keeps `Cand s t x`.

`CInv` carries the two layers of the gate it stands on (`gate`,
`hold`), so the layers over this one read whom a gate names through
it.

This is concurrency/gatelock_cand.lean at this listing's pcs. What
differs:

* A walker is pinned in either walk (`pinP`), and the losing
  release's walk reads and lends as the enroller's does. Before its
  first hop it stands at its own lock under that lock's chain,
  which it holds as a release (`pin_holds`), and the lock is flagged
  because it found the lock's turnstile (`pin_flag`).
* THE LOSING RELEASE DOES NOT LEND ITS OWN LOCK'S RECORD TO ITSELF
  (`twin_not_self`), so `gNot` holds through its walk: the thread it
  read at its lock is a candidate of the lock, and the releaser is
  none, being in no candidate's window, its lock's gate not its
  thread's (gatelock2_hold.lean) and the lock not its own
  (gatelock2_inv.lean, `gave`). At a lock it has hopped to it may
  lend to itself, as any walker may lend to the lock's holder.
* The release's retake of the gate (307) writes the gate where it
  is free, as the acquire's two compare-and-swaps do; a release in
  the retake is a candidate of its lock only by the gate word.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Concurrency.GateLock2
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS BLOCKED RUNNING RUNNABLE)

variable {n : Nat} {s : Sys n}

/-! ## Candidates -/

/-- Freed the gate on the fast path and not yet looked again, or looked and
found the flag set, or on the slow path not yet through `lend_return`. A
release that still holds the gate is a candidate by the gate word. -/
def relWin (c : Cpu) : Prop :=
  (c.pc = 276 ∨ c.pc = 277) ∨ (c.pc = 278 ∧ c.l "w" ≠ 0) ∨ (281 ≤ c.pc ∧ c.pc ≤ 303)

/-- In transit for `l`: popped in sleep loop (`on = 0`), woken, retrying, or re-enrolled
before its own `lend_return`. -/
def tranWin (g : Store) (c : Cpu) : Prop :=
  (246 ≤ c.pc ∧ c.pc ≤ 250 ∧ g "on" (c.id + 1) = 0) ∨ (251 ≤ c.pc ∧ c.pc ≤ 254) ∨
  (17 ≤ c.pc ∧ c.pc ≤ 25) ∨ (26 ≤ c.pc ∧ c.pc ≤ 53) ∨ (54 ≤ c.pc ∧ c.pc ≤ 65)

/-- Thread `t` is one the record of lock `b` may lend to. -/
def Cand (s : Sys n) (t b : Nat) : Prop :=
  s.g "gate" b = t ∨
  ∃ k : Fin n, k.val + 1 = t ∧ (s.cpu k).l "l" = b ∧
    (relWin (s.cpu k) ∨ tranWin s.g (s.cpu k))

/-- Read `o` at `x` under `x`'s chain, not yet read `on[o]` (pc 177;
396 in the losing release's walk). -/
abbrev pinP (p : Nat) : Prop :=
  (103 ≤ p ∧ p ≤ 106) ∨ (113 ≤ p ∧ p ≤ 177) ∨ (322 ≤ p ∧ p ≤ 325) ∨ (332 ≤ p ∧ p ≤ 396)

def ownerPinned (s : Sys n) : Prop :=
  ∀ c : Fin n, pinP (s.cpu c).pc → (s.cpu c).l "o" ≠ 0 →
    Cand s ((s.cpu c).l "o") ((s.cpu c).l "x")

def LendsCand (s : Sys n) : Prop :=
  ∀ b, s.g "inh" b ≠ 0 → Cand s (s.g "inh" b) b

/-- Per-CPU clauses for `CInv0`. -/
structure CandCpu (g : Store) (c : Cpu) : Prop where
  tSelf : ((60 ≤ c.pc ∧ c.pc ≤ 67) ∨ (298 ≤ c.pc ∧ c.pc ≤ 305)) → c.l "t" = c.id + 1
  tO : ((128 ≤ c.pc ∧ c.pc ≤ 153) ∨ (157 ≤ c.pc ∧ c.pc ≤ 175) ∨
    (347 ≤ c.pc ∧ c.pc ≤ 372) ∨ (376 ≤ c.pc ∧ c.pc ≤ 394)) → c.l "t" = c.l "o"
  iG : (c.pc = 61 ∨ c.pc = 299) → c.l "i" = g "inh" (c.l "l")
  /-- The record does not lend to the thread: where its `lend_return` found so,
  and in a release from the loan returned to the gate let go. -/
  gNot : (c.pc = 62 ∨ c.pc = 300 ∨ (304 ≤ c.pc ∧ c.pc ≤ 545)) → g "inh" (c.l "l") ≠ c.id + 1
  selfR : (296 ≤ c.pc ∧ c.pc ≤ 297) → c.l "self" = c.id + 1

/-- **The candidates' invariant.** -/
structure CInv0 (s : Sys n) : Prop where
  cpu : ∀ c, CandCpu s.g (s.cpu c)
  pinned : ownerPinned s
  lends : LendsCand s
  gateRange : ∀ y, s.g "gate" y ≤ n
  onDead : ∀ t, (t = 0 ∨ n < t) → s.g "on" t = 0

/-! ## Across a step -/

theorem pin_holds (hI : Inv s) (hK : Claim s) {c : Fin n} (h : pinP (s.cpu c).pc) :
    Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "x") + 1) := by
  have h' : (103 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 106) ∨ (113 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 177) ∨
      (322 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 325) ∨ (332 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 396) := h
  by_cases hch : (s.cpu c).l "ch" = 0
  · rw [(hK.cpu c).xOwn (by omega) hch]
    by_cases h1 : (s.cpu c).pc ≤ 177
    · exact outHolds hI (by unfold outerP; omega)
    · exact relHolds hI (by unfold relP; omega)
  · exact hopHolds hK (by unfold hopOldP; omega) hch

theorem pin_flag (hI : Inv s) (hK : Claim s) (hF : FInv s) (c : Fin n) (h : pinP (s.cpu c).pc) :
    s.g "waiters" ((s.cpu c).l "x") = 1 := by
  have h' : (103 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 106) ∨ (113 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 177) ∨
      (322 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 325) ∨ (332 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 396) := h
  by_cases hch : (s.cpu c).l "ch" = 0
  · rw [(hK.cpu c).xOwn (by omega) hch]
    by_cases h1 : (s.cpu c).pc ≤ 177
    · exact (hI.cpu c).flagOuter (Or.inr (by omega))
    · exact (hF.cpu c).relFlag (by omega)
  · exact (hF.cpu c).hopFlag (by unfold hopOldP; omega) hch

theorem Cand.keep {t b : Nat} (h : Cand s t b) (hids : ∀ c, (s.cpu c).id = c.val)
    (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (hw : s.g "gate" b = t → g' "gate" b = t ∨
      (k.val + 1 = t ∧ c'.l "l" = b ∧ (relWin c' ∨ tranWin g' c')))
    (hon0 : ∀ u, s.g "on" u = 0 → u ≠ k.val + 1 → g' "on" u = 0)
    (hC : relWin (s.cpu k) ∨ tranWin s.g (s.cpu k) → k.val + 1 = t → (s.cpu k).l "l" = b →
      ((relWin c' ∨ tranWin g' c') ∧ c'.l "l" = (s.cpu k).l "l") ∨
      g' "gate" ((s.cpu k).l "l") = k.val + 1) :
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
      · exact Or.inl (by show g' "gate" b = t; rw [← e2, a, e1])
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

theorem CandCpu.frame {g g' : Store} {c : Cpu} (h : CandCpu g c)
    (hI : (outerP c.pc ∨ relP c.pc) → g' "inh" (c.l "l") = g "inh" (c.l "l")) :
    CandCpu g' c where
  tSelf := h.tSelf
  tO := h.tO
  iG := fun hp => by
    rw [hI (by
      rcases hp with hp | hp
      · exact Or.inl (by unfold outerP; omega)
      · exact Or.inr (by unfold relP; omega))]
    exact h.iG hp
  gNot := fun hp => by
    rw [hI (by
      rcases hp with hp | hp
      · exact Or.inl (by unfold outerP; omega)
      · exact Or.inr (by unfold relP; omega))]
    exact h.gNot hp
  selfR := h.selfR

theorem CInv0.mk' (hC : CInv0 s) (hI : Inv s) (hK : Claim s) (hF : FInv s) (k : Fin n)
    {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (hcpu : CandCpu g' c') (hoth : ∀ c, c ≠ k → CandCpu g' (s.cpu c))
    (hw : ∀ t b, t ≠ 0 → s.g "gate" b = t → g' "gate" b = t ∨
      (k.val + 1 = t ∧ c'.l "l" = b ∧ (relWin c' ∨ tranWin g' c')) ∨
      (k.val + 1 = t ∧ (s.cpu k).l "l" = b ∧ ¬ pinP (s.cpu k).pc ∧
        Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "l") + 1) ∧
        g' "inh" ((s.cpu k).l "l") ≠ k.val + 1))
    (hon0 : ∀ u, s.g "on" u = 0 → u ≠ k.val + 1 → g' "on" u = 0)
    (hW : relWin (s.cpu k) ∨ tranWin s.g (s.cpu k) →
      ((relWin c' ∨ tranWin g' c') ∧ c'.l "l" = (s.cpu k).l "l") ∨
      g' "gate" ((s.cpu k).l "l") = k.val + 1 ∨
      ((Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "l") + 1) ∨
        s.g "waiters" ((s.cpu k).l "l") ≠ 1) ∧
        g' "inh" ((s.cpu k).l "l") ≠ k.val + 1))
    (hP : pinP c'.pc → c'.l "o" ≠ 0 →
      (pinP (s.cpu k).pc ∧ c'.l "x" = (s.cpu k).l "x" ∧ c'.l "o" = (s.cpu k).l "o") ∨
      Cand { g := g', cpu := upd s.cpu k c', ctx := ctx } (c'.l "o") (c'.l "x"))
    (hL : ∀ b, g' "inh" b ≠ 0 → g' "inh" b = s.g "inh" b ∨
      Cand { g := g', cpu := upd s.cpu k c', ctx := ctx } (g' "inh" b) b)
    (hor : ∀ y, g' "gate" y ≤ n) (hod : ∀ t, (t = 0 ∨ n < t) → g' "on" t = 0) :
    CInv0 { g := g', cpu := upd s.cpu k c', ctx := ctx } where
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
        refine Cand.keep (hC.pinned c a1 ho') hI.ids c (fun eg => ?_) hon0 (fun e3 _ _ => ?_)
        · rcases hw _ _ ho' eg with x | x | ⟨-, -, np, -⟩
          · exact Or.inl x
          · exact Or.inr x
          · exact absurd a1 np
        exfalso
        have a1' : (103 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 106) ∨
          (113 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 177) ∨
          (322 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 325) ∨
          (332 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 396) := a1
        unfold relWin tranWin at e3
        omega
      · exact a
    · rw [upd_ne _ _ _ _ e] at hp ho ⊢
      refine Cand.keep (hC.pinned c hp ho) hI.ids k (fun eg => ?_) hon0 (fun e3 _ eb => ?_)
      · rcases hw _ _ ho eg with x | x | ⟨-, c2, -, hh, -⟩
        · exact Or.inl x
        · exact Or.inr x
        · rw [c2] at hh
          exact absurd (hI.chains.one c k _ (pin_holds hI hK hp) hh) e
      rcases hW e3 with b | b | ⟨b | b, -⟩
      · exact Or.inl b
      · exact Or.inr b
      · rw [eb] at b
        exact absurd (hI.chains.one c k _ (pin_holds hI hK hp) b) e
      · rw [eb] at b
        exact absurd (pin_flag hI hK hF c hp) b
  lends := by
    intro b hb
    replace hb : g' "inh" b ≠ 0 := hb
    show Cand _ (g' "inh" b) b
    rcases hL b hb with e | a
    · rw [e] at hb ⊢
      refine Cand.keep (hC.lends b hb) hI.ids k (fun eg => ?_) hon0 (fun e3 et eb => ?_)
      · rcases hw _ _ hb eg with x | x | ⟨c1, c2, -, -, ni⟩
        · exact Or.inl x
        · exact Or.inr x
        · exact absurd (by rw [c2, e]; exact c1.symm) ni
      rcases hW e3 with x | x | ⟨-, x⟩
      · exact Or.inl x
      · exact Or.inr x
      · exact absurd (by rw [eb, e]; exact et.symm) x
    · exact a
  gateRange := hor
  onDead := hod

theorem CInv0.loc (hC : CInv0 s) (hI : Inv s) (hK : Claim s) (hF : FInv s) (k : Fin n)
    {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (h1 : g' "gate" = s.g "gate") (h2 : g' "on" = s.g "on") (h3 : g' "inh" = s.g "inh")
    (hk : CandCpu g' c')
    (hW : relWin (s.cpu k) ∨ tranWin s.g (s.cpu k) →
      ((relWin c' ∨ tranWin g' c') ∧ c'.l "l" = (s.cpu k).l "l") ∨
      g' "gate" ((s.cpu k).l "l") = k.val + 1 ∨
      ((Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "l") + 1) ∨
        s.g "waiters" ((s.cpu k).l "l") ≠ 1) ∧
        g' "inh" ((s.cpu k).l "l") ≠ k.val + 1))
    (hP : pinP c'.pc → c'.l "o" ≠ 0 →
      (pinP (s.cpu k).pc ∧ c'.l "x" = (s.cpu k).l "x" ∧ c'.l "o" = (s.cpu k).l "o") ∨
      Cand { g := g', cpu := upd s.cpu k c', ctx := ctx } (c'.l "o") (c'.l "x")) :
    CInv0 { g := g', cpu := upd s.cpu k c', ctx := ctx } :=
  hC.mk' hI hK hF k hk (fun c _ => (hC.cpu c).frame (fun _ => by rw [h3]))
    (fun t b _ e => Or.inl (by rw [h1]; exact e)) (fun u e _ => by rw [h2]; exact e) hW hP
    (fun b _ => Or.inl (by rw [h3])) (fun y => by rw [h1]; exact hC.gateRange y)
    (fun t ht => by rw [h2]; exact hC.onDead t ht)

theorem Cand.same {t b : Nat} (h : Cand s t b) (hids : ∀ c, (s.cpu c).id = c.val)
    (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (h1 : g' "gate" = s.g "gate") (h2 : g' "on" = s.g "on")
    (hk : ¬ (relWin (s.cpu k) ∨ tranWin s.g (s.cpu k))) :
    Cand { g := g', cpu := upd s.cpu k c', ctx := ctx } t b :=
  h.keep hids k (fun e => Or.inl (by rw [h1]; exact e)) (fun u e _ => by rw [h2]; exact e)
    (fun e3 _ _ => absurd e3 hk)

/-! ## The table -/

theorem rg_iff {a b p : Nat} : rg a b p = true ↔ a ≤ p ∧ p ≤ b := by simp [rg]

def tranB (p : Nat) : Bool := rg 246 254 p || rg 17 25 p || rg 26 53 p || rg 54 65 p

def winStay (p q : Nat) (d : Option String) : Bool :=
  (!rg 281 303 p || (rg 281 303 q && d != some "l")) &&
  (!tranB p || (tranB q && d != some "l" && (!rg 246 250 q || rg 246 250 p)))

def pinB (p : Nat) : Bool := rg 103 106 p || rg 113 177 p || rg 322 325 p || rg 332 396 p

def pinStay (p q : Nat) (d : Option String) : Bool :=
  !pinB q || (pinB p && d != some "o" && d != some "x")

def rSelf (p : Nat) : Bool := rg 60 67 p || rg 298 305 p
def rTO (p : Nat) : Bool := rg 128 153 p || rg 157 175 p || rg 347 372 p || rg 376 394 p
def rIG (p : Nat) : Bool := p == 61 || p == 299
def rGNot (p : Nat) : Bool := p == 62 || p == 300 || rg 304 545 p

def cdOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && ins.keepsW "gate" && ins.keepsW "on" && ins.keepsW "inh" &&
  p != 276 && p != 277 && p != 278 &&
  (ins.nextPcs p).all fun q =>
    stayOK rSelf ["t"] p q ins.def? && stayOK rTO ["t", "o"] p q ins.def? &&
    stayOK rIG ["i", "l"] p q ins.def? && stayOK rGNot ["l"] p q ins.def? &&
    stayOK (rg 296 297) ["self"] p q ins.def? && winStay p q ins.def? && pinStay p q ins.def?

def cdPcs : List Nat :=
  [19, 22, 48, 56, 59, 60, 61, 62, 65, 102, 104, 112, 127, 136, 152, 156, 165,
   254, 275, 276, 277, 278, 295, 297, 298, 299, 300, 303, 307, 321, 323, 331, 346, 355, 371,
   375, 384, 465, 484, 529, 543, 545, 591]

set_option maxRecDepth 100000 in
theorem tblCd : allPcs progL.1 598 (fun p => cdPcs.contains p) cdOK = true := by
  decide +kernel

theorem tranWin_congr {g g' : Store} {c : Cpu} (h : g' "on" = g "on") :
    tranWin g' c ↔ tranWin g c := by
  unfold tranWin; rw [h]

theorem CandCpu.keep {g : Store} {c c' : Cpu} {d : Option String} (h : CandCpu g c)
    (hid : c'.id = c.id) (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (k1 : stayOK rSelf ["t"] c.pc c'.pc d = true)
    (k2 : stayOK rTO ["t", "o"] c.pc c'.pc d = true)
    (k3 : stayOK rIG ["i", "l"] c.pc c'.pc d = true)
    (k4 : stayOK rGNot ["l"] c.pc c'.pc d = true)
    (k5 : stayOK (rg 296 297) ["self"] c.pc c'.pc d = true) : CandCpu g c' := by
  refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨a1, a2⟩ := stay_sound (R := rSelf) k1
      (by simp only [rSelf, Bool.or_eq_true, rg_iff]; exact hq)
    rw [hl _ (a2 "t" (by simp)), hid]
    exact h.tSelf (by simpa only [rSelf, Bool.or_eq_true, rg_iff] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rTO) k2
      (by simp only [rTO, Bool.or_eq_true, rg_iff, or_assoc]; exact hq)
    rw [hl _ (a2 "t" (by simp)), hl _ (a2 "o" (by simp))]
    exact h.tO (by simpa only [rTO, Bool.or_eq_true, rg_iff, or_assoc] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rIG) k3
      (by simp only [rIG, Bool.or_eq_true, beq_iff_eq]; exact hq)
    rw [hl _ (a2 "i" (by simp)), hl _ (a2 "l" (by simp))]
    exact h.iG (by simpa only [rIG, Bool.or_eq_true, beq_iff_eq] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rGNot) k4
      (by simp only [rGNot, Bool.or_eq_true, beq_iff_eq, rg_iff, or_assoc]; exact hq)
    rw [hl _ (a2 "l" (by simp)), hid]
    exact h.gNot (by simpa only [rGNot, Bool.or_eq_true, beq_iff_eq, rg_iff, or_assoc] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 296 297) k5 (rg_iff.2 hq)
    rw [hl _ (a2 "self" (by simp)), hid]
    exact h.selfR (rg_iff.1 a1)

theorem win_sound {g : Store} {c c' : Cpu} {d : Option String} (hid : c'.id = c.id)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y) (h6 : c.pc ≠ 276) (h7 : c.pc ≠ 277) (h8 : c.pc ≠ 278)
    (hk : winStay c.pc c'.pc d = true) (hw : relWin c ∨ tranWin g c) :
    (relWin c' ∨ tranWin g c') ∧ c'.l "l" = c.l "l" := by
  unfold winStay at hk
  rw [Bool.and_eq_true] at hk
  obtain ⟨k1, k2⟩ := hk
  rcases hw with hw | hw
  · have hr : rg 281 303 c.pc = true := rg_iff.2 (by unfold relWin at hw; omega)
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
    by_cases hq : 246 ≤ c'.pc ∧ c'.pc ≤ 250
    · have hpq : 246 ≤ c.pc ∧ c.pc ≤ 250 := by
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
    simp only [pinB, Bool.or_eq_true, rg_iff, or_assoc]; exact hq
  simp only [pinStay, hq', Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq]
    at hk
  obtain ⟨⟨a1, a2⟩, a3⟩ := hk
  simp only [pinB, Bool.or_eq_true, rg_iff, or_assoc] at a1
  exact ⟨a1, hl _ a3, hl _ a2⟩

theorem neutral_c {k : Fin n} {v : Nat} {ins : Instr} (hI : Inv s) (hK : Claim s)
    (hF : FInv s) (hC : CInv0 s)
    (hi : prog[(s.cpu k).pc]? = some ins) (hx : cdOK (s.cpu k).pc ins = true) :
    CInv0 (step prog s k v) := by
  simp only [cdOK, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨he, k1⟩, k2⟩, k3⟩, h6⟩, h7⟩, h8⟩, hq⟩ := hx
  rw [step_execOK hi he]
  obtain ⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩ := hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
  have hl := exec_frame s.g (s.cpu k) v ins
  have hid := Wait.exec_id s.g (s.cpu k) v ins
  have e1 := exec_keepsW k1 s.g (s.cpu k) v
  have e2 := exec_keepsW k2 s.g (s.cpu k) v
  have e3 := exec_keepsW k3 s.g (s.cpu k) v
  refine hC.loc hI hK hF k e1 e2 e3 ?_ (fun hw => Or.inl ?_) (fun hp _ => Or.inl ?_)
  · exact ((hC.cpu k).frame (fun _ => by rw [e3])).keep hid hl q1 q2 q3 q4 q5
  · rw [tranWin_congr e2]
    exact win_sound hid hl h6 h7 h8 q6 hw
  · exact pin_sound hl q7 hp

/-! ## The 39 hand cases -/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

set_option hygiene false in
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
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq; simp [upd_apply, Store.set_def, hts]; done)
    | (intro hq; simpa [upd_apply, Store.set_def, hts] using hgn))))

macro "nowin" : tactic => `(tactic| (
  intro hw; exfalso; unfold relWin tranWin at hw; omega))

macro "nopin" : tactic => `(tactic| (
  intro hq; exact absurd hq (by dsimp only [pinP]; omega)))

macro "keeppin" : tactic => `(tactic| (
  intro _ _
  exact Or.inl ⟨by dsimp only [pinP]; omega, by simp [upd_apply], by simp [upd_apply]⟩))

macro "tranin" : tactic => `(tactic| (
  intro _
  exact Or.inl ⟨Or.inr (by unfold tranWin; dsimp only; omega), by simp [upd_apply]⟩))

macro "relin" : tactic => `(tactic| (
  intro _
  exact Or.inl ⟨Or.inl (by unfold relWin; dsimp only; omega), by simp [upd_apply]⟩))

set_option hygiene false in
macro "ccas " hp:ident : tactic => `(tactic| (
  have hself := (hI.cpu k).selfId (by omega)
  have hidk := hI.ids k
  by_cases h0 : s.g "gate" ((s.cpu k).l "l") = 0
  · step_simp $hp prog_eq
    simp only [h0, ↓reduceIte]
    refine hC.mk' hI hK hF k ?_ (fun c _ => (hC.cpu c).frame (fun _ => by simp [Store.set_def]))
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
      · simpa [Store.set_def, e] using hC.gateRange y
  · step_simp $hp prog_eq
    simp only [h0, ↓reduceIte]
    refine hC.loc hI hK hF k rfl rfl rfl ?_ (by tranin) (by nopin)
    ck $hp))

theorem c_19 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 19) : CInv0 (step prog s k v) := by
  step_simp hp prog_eq; simp only [↓reduceIte]
  refine hC.loc hI hK hF k rfl rfl rfl ?_ (by tranin) (by nopin); ck hp

theorem c_22 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 22) : CInv0 (step prog s k v) := by ccas hp

theorem c_48 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 48) : CInv0 (step prog s k v) := by ccas hp

theorem c_56 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 56) : CInv0 (step prog s k v) := by
  have hself := (hI.cpu k).selfId (by omega)
  have hidk := hI.ids k
  step_simp hp prog_eq
  refine hC.mk' hI hK hF k ?_ (fun c _ => (hC.cpu c).frame (fun _ => by simp [Store.set_def]))
    (fun t b _ e => Or.inl (by simpa [Store.set_def] using e)) (fun u e hu => ?_)
    (by tranin) (by nopin)
    (fun b _ => Or.inl (by simp [Store.set_def]))
    (fun y => by simpa [Store.set_def] using hC.gateRange y) (fun t ht => ?_)
  · ck hp
  · have hne : u ≠ (s.cpu k).l "self" := by rw [hself, hidk]; exact hu
    simpa [Store.set_def, hne] using e
  · have hne : t ≠ (s.cpu k).l "self" := by rw [hself, hidk]; have := k.isLt; omega
    simpa [Store.set_def, hne] using hC.onDead t ht

theorem c_59 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 59) : CInv0 (step prog s k v) := by
  have hself := (hI.cpu k).selfId (by omega)
  step_simp hp prog_eq
  refine hC.loc hI hK hF k rfl rfl rfl ?_ (by tranin) (by nopin)
  ck hp; intro _; simpa [upd_apply] using hself

theorem c_60 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 60) : CInv0 (step prog s k v) := by
  have hts := (hF.cpu k).tsBlk (by omega)
  step_simp hp prog_eq
  refine hC.loc hI hK hF k rfl rfl rfl ?_ (by tranin) (by nopin)
  ck hp

theorem c_61 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 61) : CInv0 (step prog s k v) := by
  have hi := (hC.cpu k).iG (Or.inl hp)
  have ht := (hC.cpu k).tSelf (Or.inl (by omega))
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine hC.loc hI hK hF k rfl rfl rfl ?_ (by tranin) (by nopin)
    ck hp; intro _
    show s.g "inh" ((s.cpu k).l "l") ≠ (s.cpu k).id + 1
    rw [← hi, ← ht]; simpa using hc
  · refine hC.loc hI hK hF k rfl rfl rfl ?_ (by tranin) (by nopin); ck hp

theorem c_62 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 62) : CInv0 (step prog s k v) := by
  have hg := (hC.cpu k).gNot (Or.inl hp)
  have hidk := hI.ids k
  have hh := outHolds hI (c := k) (by unfold outerP; omega)
  step_simp hp prog_eq
  refine hC.loc hI hK hF k rfl rfl rfl ?_
    (fun _ => Or.inr (Or.inr ⟨Or.inl hh, by rw [← hidk]; exact hg⟩)) (by nopin)
  ck hp

theorem c_300 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 300) : CInv0 (step prog s k v) := by
  have hg := (hC.cpu k).gNot (Or.inr (Or.inl hp))
  have hidk := hI.ids k
  have hh := relHolds hI (c := k) (by unfold relP; omega)
  step_simp hp prog_eq
  refine hC.loc hI hK hF k rfl rfl rfl ?_
    (fun _ => Or.inr (Or.inr ⟨Or.inl hh, by rw [← hidk]; exact hg⟩)) (by nopin)
  ck hp

set_option hygiene false in
macro "cinh " hp:ident " with " w:term ", " p:term ", " l:term : tactic => `(tactic| (
  refine hC.mk' hI hK hF k ?_ (fun c hck => (hC.cpu c).frame (fun hr => ?_))
    (fun t b _ e => Or.inl (by simpa [Store.set_def] using e))
    (fun u e _ => by simpa [Store.set_def] using e) $w $p $l
    (fun y => by simpa [Store.set_def] using hC.gateRange y)
    (fun t ht => by simpa [Store.set_def] using hC.onDead t ht)
  · ck $hp
  · have hcc : Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "l") + 1) := by
      rcases hr with hr | hr
      · exact outHolds hI hr
      · exact relHolds hI hr
    have e := lock_ne_of_chain hI hck hcc hh
    simp [Store.set_def, e]))

theorem c_65 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 65) : CInv0 (step prog s k v) := by
  have hts := (hF.cpu k).tsBlk (by omega)
  have hl := outHolds hI (c := k) (by unfold outerP; omega)
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by rw [hts]; exact hl
  step_simp hp prog_eq
  cinh hp with (fun _ => Or.inr (Or.inr ⟨Or.inl hl, by simp [Store.set_def, hts]⟩)),
    (by nopin), (fun b hb => Or.inl ?_)
  by_cases e : b = (s.cpu k).l "ts"
  · simp [Store.set_def, e] at hb
  · simp [Store.set_def, e]

theorem c_303 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 303) : CInv0 (step prog s k v) := by
  have hts := (hF.cpu k).tsRel (by omega)
  have hl := relHolds hI (c := k) (by unfold relP; omega)
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by rw [hts]; exact hl
  step_simp hp prog_eq
  cinh hp with (fun _ => Or.inr (Or.inr ⟨Or.inl hl, by simp [Store.set_def, hts]⟩)),
    (by nopin), (fun b hb => Or.inl ?_)
  by_cases e : b = (s.cpu k).l "ts"
  · simp [Store.set_def, e] at hb
  · simp [Store.set_def, e]

theorem c_102 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 102) : CInv0 (step prog s k v) := by
  step_simp hp prog_eq
  refine hC.loc hI hK hF k rfl rfl rfl ?_ (by nowin) (fun _ _ => Or.inr (Or.inl ?_))
  · ck hp
  · simp [upd_apply]

theorem c_104 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 104) : CInv0 (step prog s k v) := by
  have hnw : ¬ (relWin (s.cpu k) ∨ tranWin s.g (s.cpu k)) := by unfold relWin tranWin; omega
  have hl := hC.lends ((s.cpu k).l "x")
  step_simp hp prog_eq
  refine hC.loc hI hK hF k rfl rfl rfl ?_ (fun hw => absurd hw hnw) (fun _ ho => Or.inr ?_)
  · ck hp
  · have ho' : s.g "inh" ((s.cpu k).l "x") ≠ 0 := by simpa [upd_apply] using ho
    simp only [upd_apply, ↓reduceIte]; simp
    exact (hl ho').same hI.ids k rfl rfl hnw

theorem c_112 (hI : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 112) :
    CInv0 (step prog s k v) := ((hI.cpu k).dead (by omega)).elim

theorem c_127 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 127) : CInv0 (step prog s k v) := by
  step_simp hp prog_eq
  refine hC.loc hI hK hF k rfl rfl rfl ?_ (by nowin) (by keeppin)
  ck hp; intro _; simp [upd_apply]

theorem c_156 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 156) : CInv0 (step prog s k v) := by
  step_simp hp prog_eq
  refine hC.loc hI hK hF k rfl rfl rfl ?_ (by nowin) (by keeppin)
  ck hp; intro _; simp [upd_apply]

set_option hygiene false in
macro "cwalk " hp:ident : tactic => `(tactic| (
  have hts := (hF.cpu k).tsX (by omega)
  have hto := (hC.cpu k).tO (by omega)
  have hpin : pinP (s.cpu k).pc := by dsimp only [pinP]; omega
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by
    rw [hts]; exact pin_holds hI hK hpin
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

theorem c_136 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 136) : CInv0 (step prog s k v) := by cwalk hp

theorem c_165 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 165) : CInv0 (step prog s k v) := by cwalk hp

theorem c_152 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 152) : CInv0 (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hpin : pinP (s.cpu k).pc := by dsimp only [pinP]; omega
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by
    rw [hts]; exact pin_holds hI hK hpin
  step_simp hp prog_eq
  cinh hp with (by nowin), (by keeppin), (fun b hb => Or.inl ?_)
  by_cases e : b = (s.cpu k).l "ts"
  · simp [Store.set_def, e] at hb
  · simp [Store.set_def, e]

theorem c_371 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 371) : CInv0 (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hpin : pinP (s.cpu k).pc := by dsimp only [pinP]; omega
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by
    rw [hts]; exact pin_holds hI hK hpin
  have hgn : (s.g.set "inh" ((s.cpu k).l "ts") 0) "inh" ((s.cpu k).l "l") ≠
      (s.cpu k).id + 1 := by
    by_cases e : (s.cpu k).l "l" = (s.cpu k).l "ts"
    · simp [Store.set_def, e]
    · simpa [Store.set_def, e] using (hC.cpu k).gNot (by omega)
  step_simp hp prog_eq
  cinh hp with (by nowin), (by keeppin), (fun b hb => Or.inl ?_)
  by_cases e : b = (s.cpu k).l "ts"
  · simp [Store.set_def, e] at hb
  · simp [Store.set_def, e]

theorem c_321 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 321) : CInv0 (step prog s k v) := by
  step_simp hp prog_eq
  refine hC.loc hI hK hF k rfl rfl rfl ?_ (by nowin) (fun _ _ => Or.inr (Or.inl ?_))
  · ck hp
  · simp [upd_apply]

theorem c_323 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 323) : CInv0 (step prog s k v) := by
  have hnw : ¬ (relWin (s.cpu k) ∨ tranWin s.g (s.cpu k)) := by unfold relWin tranWin; omega
  have hl := hC.lends ((s.cpu k).l "x")
  step_simp hp prog_eq
  refine hC.loc hI hK hF k rfl rfl rfl ?_ (fun hw => absurd hw hnw) (fun _ ho => Or.inr ?_)
  · ck hp
  · have ho' : s.g "inh" ((s.cpu k).l "x") ≠ 0 := by simpa [upd_apply] using ho
    simp only [upd_apply, ↓reduceIte]; simp
    exact (hl ho').same hI.ids k rfl rfl hnw

theorem c_346 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 346) : CInv0 (step prog s k v) := by
  step_simp hp prog_eq
  refine hC.loc hI hK hF k rfl rfl rfl ?_ (by nowin) (by keeppin)
  ck hp

theorem c_375 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 375) : CInv0 (step prog s k v) := by
  step_simp hp prog_eq
  refine hC.loc hI hK hF k rfl rfl rfl ?_ (by nowin) (by keeppin)
  ck hp

theorem c_331 (hI : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 331) :
    CInv0 (step prog s k v) := ((hI.cpu k).dead (by omega)).elim

/-- The losing release's walk does not lend its own lock's record to
the releasing thread: the thread it read there is a candidate of the
lock, the releaser stands in no candidate's window, and its lock's
gate is not its thread's (it lost the retake) nor the lock its own
(it cleared the owner word). -/
theorem twin_not_self (hI : Inv s) (hH : HInv s) (hC : CInv0 s) {k : Fin n}
    (hp : 332 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 396) (hx : (s.cpu k).l "x" = (s.cpu k).l "l") :
    (s.cpu k).l "o" ≠ (s.cpu k).id + 1 := by
  intro e
  have hidk := hI.ids k
  have hc := hC.pinned k (by dsimp only [pinP]; omega) (by rw [e]; omega)
  rw [e, hx, hidk] at hc
  rcases hc with g | ⟨k2, e1, e2, e3⟩
  · rcases hH.back k _ g with a | ⟨-, a⟩
    · exact (hI.cpu k).gave (by omega) (by rw [hidk]; exact a)
    · dsimp only [holdP] at a; omega
  · have ek : k2 = k := Fin.ext (by omega)
    subst ek
    unfold relWin tranWin at e3; omega

set_option hygiene false in
macro "cwalk2 " hp:ident : tactic => `(tactic| (
  have hts := (hF.cpu k).tsX (by omega)
  have hto := (hC.cpu k).tO (by omega)
  have hpin : pinP (s.cpu k).pc := by dsimp only [pinP]; omega
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by
    rw [hts]; exact pin_holds hI hK hpin
  have hnw : ¬ (relWin (s.cpu k) ∨ tranWin s.g (s.cpu k)) := by
    unfold relWin tranWin; omega
  have hcand := hC.pinned k hpin
  have hgn : (s.g.set "inh" ((s.cpu k).l "ts") ((s.cpu k).l "t")) "inh" ((s.cpu k).l "l") ≠
      (s.cpu k).id + 1 := by
    by_cases e : (s.cpu k).l "l" = (s.cpu k).l "ts"
    · have := twin_not_self hI hH hC (k := k) (by omega) (by rw [← hts, e])
      simpa [Store.set_def, e, hto] using this
    · simpa [Store.set_def, e] using (hC.cpu k).gNot (by omega)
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

theorem c_355 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hH : HInv s) (hC : CInv0 s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 355) : CInv0 (step prog s k v) := by cwalk2 hp

theorem c_384 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hH : HInv s) (hC : CInv0 s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 384) : CInv0 (step prog s k v) := by cwalk2 hp

/-- The release's retake of the gate. -/
theorem c_307 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 307) : CInv0 (step prog s k v) := by
  have hself := (hI.cpu k).selfOff (by omega)
  have hidk := hI.ids k
  by_cases h0 : s.g "gate" ((s.cpu k).l "l") = 0
  · step_simp hp prog_eq
    simp only [h0, ↓reduceIte]
    refine hC.mk' hI hK hF k ?_ (fun c _ => (hC.cpu c).frame (fun _ => by simp [Store.set_def]))
      (fun t b ht e => Or.inl ?_) (fun u e _ => by simpa [Store.set_def] using e)
      (by nowin) (by nopin)
      (fun b _ => Or.inl (by simp [Store.set_def])) (fun y => ?_)
      (fun t ht => by simpa [Store.set_def] using hC.onDead t ht)
    · ck hp
    · have eb : b ≠ (s.cpu k).l "l" := fun eb => ht (by rw [← e, eb, h0])
      simpa [Store.set_def, eb] using e
    · by_cases e : y = (s.cpu k).l "l"
      · have := k.isLt
        simp [Store.set_def, e, hself, hidk]; omega
      · simpa [Store.set_def, e] using hC.gateRange y
  · step_simp hp prog_eq
    simp only [h0, ↓reduceIte]
    refine hC.loc hI hK hF k rfl rfl rfl ?_ (by nowin) (by nopin)
    ck hp

theorem c_295 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 295) : CInv0 (step prog s k v) := by
  have hcur := (hI.cpu k).cur (by omega)
  step_simp hp prog_eq
  refine hC.loc hI hK hF k rfl rfl rfl ?_ (by relin) (by nopin)
  ck hp; intro _; simpa [upd_apply] using hcur

theorem c_297 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 297) : CInv0 (step prog s k v) := by
  step_simp hp prog_eq
  refine hC.loc hI hK hF k rfl rfl rfl ?_ (by relin) (by nopin); ck hp

theorem c_298 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 298) : CInv0 (step prog s k v) := by
  have hts := (hF.cpu k).tsRel (by omega)
  step_simp hp prog_eq
  refine hC.loc hI hK hF k rfl rfl rfl ?_ (by relin) (by nopin)
  ck hp

theorem c_299 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 299) : CInv0 (step prog s k v) := by
  have hi := (hC.cpu k).iG (Or.inr hp)
  have ht := (hC.cpu k).tSelf (Or.inr (by omega))
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine hC.loc hI hK hF k rfl rfl rfl ?_ (by relin) (by nopin)
    ck hp; intro _
    show s.g "inh" ((s.cpu k).l "l") ≠ (s.cpu k).id + 1
    rw [← hi, ← ht]; simpa using hc
  · refine hC.loc hI hK hF k rfl rfl rfl ?_ (by relin) (by nopin); ck hp

theorem c_484 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 484) : CInv0 (step prog s k v) := by
  step_simp hp prog_eq
  refine hC.mk' hI hK hF k ?_ (fun c _ => (hC.cpu c).frame (fun _ => by simp [Store.set_def]))
    (fun t b _ e => Or.inl (by simpa [Store.set_def] using e)) (fun u e _ => ?_)
    (by nowin) (by nopin)
    (fun b _ => Or.inl (by simp [Store.set_def]))
    (fun y => by simpa [Store.set_def] using hC.gateRange y) (fun t ht => ?_)
  · ck hp
  · by_cases eu : u = (s.cpu k).l "t" <;> simp [Store.set_def, eu, e]
  · by_cases et : t = (s.cpu k).l "t" <;> simp [Store.set_def, et, hC.onDead t ht]

theorem c_529 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hPop : Popped s) (hC : CInv0 s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 529) : CInv0 (step prog s k v) := by
  have hts := (hF.cpu k).tsRel (by omega)
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by
    rw [hts]; exact relHolds hI (c := k) (by unfold relP; omega)
  have hnw : ¬ (relWin (s.cpu k) ∨ tranWin s.g (s.cpu k)) := by unfold relWin tranWin; omega
  obtain ⟨j, ej, hjp, hjl, hon, -⟩ := hPop k (by unfold popP; omega)
  have ht : pT (s.cpu k) = (s.cpu k).l "t" := by simp [pT, hp]
  rw [ht] at ej hon
  have hon0 := hon (by omega)
  have hjk : j ≠ k := fun e => by rw [e] at hjp; omega
  have hidj := hI.ids j
  have hgn : (s.cpu k).l "t" ≠ (s.cpu k).id + 1 := by
    rw [← ej, hI.ids k]; intro e; exact hjk (Fin.ext (by omega))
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

theorem c_591 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 591) : CInv0 (step prog s k v) := by
  have hdead := ((hI.cpu k).retB (by omega)).1
  step_simp hp prog_eq
  refine hC.mk' hI hK hF k ?_ (fun c _ => (hC.cpu c).frame (fun hr => ?_))
    (fun t b _ e => Or.inl (by simpa [Store.set_def] using e))
    (fun u e _ => by simpa [Store.set_def] using e)
    (by nowin) (by nopin)
    (fun b hb => Or.inl ?_)
    (fun y => by simpa [Store.set_def] using hC.gateRange y)
    (fun t ht => by simpa [Store.set_def] using hC.onDead t ht)
  · ck hp
  · have hal : s.g "gets" ((s.cpu c).l "l") % 2 = 0 := by
      rcases hr with hr | hr
      · unfold outerP at hr
        exact inUse_alive hI (Or.inr (Or.inl (by omega)))
      · exact inUse_alive hI (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by unfold relP at hr; omega)))))))
    have hne : (s.cpu c).l "l" ≠ (s.cpu k).l "rl" := fun e => by rw [e] at hal; omega
    simp [Store.set_def, hne]
  · by_cases e : b = (s.cpu k).l "rl"
    · simp [Store.set_def, e] at hb
    · simp [Store.set_def, e]

/-! ### The gate's own steps -/

/-- The owner word won: the thread leaves its acquire path, a candidate still
by the gate, which is its own. -/
theorem c_254 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hG : GInv s) (hC : CInv0 s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 254) : CInv0 (step prog s k v) := by
  obtain ⟨hg, h0⟩ := (hG.cpu k).gateH (by omega)
  have hidk := hI.ids k
  step_simp hp prog_eq
  simp only [h0, ↓reduceIte]
  refine hC.mk' hI hK hF k ?_ (fun c _ => (hC.cpu c).frame (fun _ => by simp [Store.set_def]))
    (fun t b _ e => Or.inl (by simpa [Store.set_def] using e))
    (fun u e _ => by simpa [Store.set_def] using e)
    (fun _ => Or.inr (Or.inl ?_)) (by nopin)
    (fun b _ => Or.inl (by simp [Store.set_def]))
    (fun y => by simpa [Store.set_def] using hC.gateRange y)
    (fun t ht => by simpa [Store.set_def] using hC.onDead t ht)
  · ck hp
  · rw [← hidk]; simpa [Store.set_def] using hg

/-- The fast path frees the gate: the release is a candidate still, until it
has looked at the flag again. -/
theorem c_275 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hG : GInv s) (hC : CInv0 s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 275) : CInv0 (step prog s k v) := by
  obtain ⟨hg, -⟩ := (hG.cpu k).gateR (by omega)
  have hidk := hI.ids k
  step_simp hp prog_eq
  refine hC.mk' hI hK hF k ?_ (fun c _ => (hC.cpu c).frame (fun _ => by simp [Store.set_def]))
    (fun t b ht e => ?_) (fun u e _ => by simpa [Store.set_def] using e)
    (by nowin) (by nopin)
    (fun b _ => Or.inl (by simp [Store.set_def])) (fun y => ?_)
    (fun t ht => by simpa [Store.set_def] using hC.onDead t ht)
  · ck hp
  · by_cases eb : b = (s.cpu k).l "l"
    · right; left
      refine ⟨?_, by simp [upd_apply, eb], Or.inl (Or.inl (Or.inl rfl))⟩
      rw [← e, eb, hg, hidk]
    · left; simpa [Store.set_def, eb] using e
  · by_cases e : y = (s.cpu k).l "l"
    · simp [Store.set_def, e]
    · simpa [Store.set_def, e] using hC.gateRange y

theorem c_276 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 276) : CInv0 (step prog s k v) := by
  step_simp hp prog_eq
  refine hC.loc hI hK hF k rfl rfl rfl ?_ (by relin) (by nopin); ck hp

/-- The second look at the flag. Clear: no walker is pinned at the lock and its
record lends to nobody, so the release is nobody's candidate. -/
theorem c_277 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 277) : CInv0 (step prog s k v) := by
  step_simp hp prog_eq
  refine hC.loc hI hK hF k rfl rfl rfl ?_ (fun _ => ?_) (by nopin)
  · ck hp
  · by_cases hw : s.g "waiters" ((s.cpu k).l "l") = 1
    · exact Or.inl ⟨Or.inl (Or.inr (Or.inl ⟨rfl, by simp [upd_apply, hw]⟩)), by simp [upd_apply]⟩
    · exact Or.inr (Or.inr ⟨Or.inr hw, fun e => hw (hF.lf _ (by rw [e]; omega))⟩)

theorem c_278 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv0 s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 278) : CInv0 (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine hC.loc hI hK hF k rfl rfl rfl ?_ (fun hw => ?_) (by nopin)
    · ck hp
    · exfalso; have hw0 : (s.cpu k).l "w" = 0 := by simpa using hc
      unfold relWin tranWin at hw; omega
  · refine hC.loc hI hK hF k rfl rfl rfl ?_ (by relin) (by nopin); ck hp

set_option hygiene false in
/-- The slow path lets the gate go, freed or handed on, under the lock's chain
and past its own `lend_return`: no walker is pinned at the lock, and the record
does not lend to the release. `hle` bounds the word written. -/
macro "cdrop " hp:ident : tactic => `(tactic| (
  obtain ⟨hg, -⟩ := (hG.cpu k).gateS (by omega) ((hG.cpu k).hgP (by omega))
  have hnl := (hC.cpu k).gNot (Or.inr (Or.inr (by omega)))
  have hidk := hI.ids k
  have hh := relHolds hI (c := k) (by unfold relP; omega)
  step_simp $hp prog_eq
  refine hC.mk' hI hK hF k ?_ (fun c _ => (hC.cpu c).frame (fun _ => by simp [Store.set_def]))
    (fun t b ht e => ?_) (fun u e _ => by simpa [Store.set_def] using e)
    (by nowin) (by nopin)
    (fun b _ => Or.inl (by simp [Store.set_def])) (fun y => ?_)
    (fun t ht => by simpa [Store.set_def] using hC.onDead t ht)
  · ck $hp
  · by_cases eb : b = (s.cpu k).l "l"
    · right; right
      refine ⟨by rw [← e, eb, hg, hidk], eb.symm, fun hq => by dsimp only [pinP] at hq; omega,
        hh, ?_⟩
      rw [← hidk]; simpa [Store.set_def] using hnl
    · left; simpa [Store.set_def, eb] using e
  · by_cases e : y = (s.cpu k).l "l"
    · first | (simp [Store.set_def, e]; done) | simpa [Store.set_def, e] using hle
    · simpa [Store.set_def, e] using hC.gateRange y))

theorem c_465 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hG : GInv s) (hC : CInv0 s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 465) : CInv0 (step prog s k v) := by
  have hle : 0 ≤ n := Nat.zero_le _
  cdrop hp

theorem c_545 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hG : GInv s) (hC : CInv0 s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 545) : CInv0 (step prog s k v) := by
  have hle : 0 ≤ n := Nat.zero_le _
  cdrop hp

/-- The hand-off: the gate goes to the thread the release has popped. -/
theorem c_543 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hG : GInv s) (hPop : Popped s)
    (hC : CInv0 s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 543) :
    CInv0 (step prog s k v) := by
  obtain ⟨j, ej, -⟩ := hPop k (by unfold popP; omega)
  have ht : pT (s.cpu k) = (s.cpu k).l "t" := by simp [pT, hp]
  rw [ht] at ej
  have hle : (s.cpu k).l "t" ≤ n := by rw [← ej]; exact j.isLt
  cdrop hp

/-! ## Every step, every reachable state -/

theorem cinv0_step (hI : Inv s) (hK : Claim s) (hF : FInv s) (hG : GInv s) (hH : HInv s)
    (hPop : Popped s) (hC : CInv0 s) (k : Fin n) (v : Nat) : CInv0 (step prog s k v) := by
  by_cases hN' : 598 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hC
  have hN : (s.cpu k).pc < 598 := by omega
  cases hx : cdPcs.contains (s.cpu k).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblCd hN hx
    rw [← progL.2] at hi
    exact neutral_c hI hK hF hC hi ho
  | true =>
    simp only [cdPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp
    · exact c_19 hI hK hF hC k v hp
    · exact c_22 hI hK hF hC k v hp
    · exact c_48 hI hK hF hC k v hp
    · exact c_56 hI hK hF hC k v hp
    · exact c_59 hI hK hF hC k v hp
    · exact c_60 hI hK hF hC k v hp
    · exact c_61 hI hK hF hC k v hp
    · exact c_62 hI hK hF hC k v hp
    · exact c_65 hI hK hF hC k v hp
    · exact c_102 hI hK hF hC k v hp
    · exact c_104 hI hK hF hC k v hp
    · exact c_112 hI k v hp
    · exact c_127 hI hK hF hC k v hp
    · exact c_136 hI hK hF hC k v hp
    · exact c_152 hI hK hF hC k v hp
    · exact c_156 hI hK hF hC k v hp
    · exact c_165 hI hK hF hC k v hp
    · exact c_254 hI hK hF hG hC k v hp
    · exact c_275 hI hK hF hG hC k v hp
    · exact c_276 hI hK hF hC k v hp
    · exact c_277 hI hK hF hC k v hp
    · exact c_278 hI hK hF hC k v hp
    · exact c_295 hI hK hF hC k v hp
    · exact c_297 hI hK hF hC k v hp
    · exact c_298 hI hK hF hC k v hp
    · exact c_299 hI hK hF hC k v hp
    · exact c_300 hI hK hF hC k v hp
    · exact c_303 hI hK hF hC k v hp
    · exact c_307 hI hK hF hC k v hp
    · exact c_321 hI hK hF hC k v hp
    · exact c_323 hI hK hF hC k v hp
    · exact c_331 hI k v hp
    · exact c_346 hI hK hF hC k v hp
    · exact c_355 hI hK hF hH hC k v hp
    · exact c_371 hI hK hF hC k v hp
    · exact c_375 hI hK hF hC k v hp
    · exact c_384 hI hK hF hH hC k v hp
    · exact c_465 hI hK hF hG hC k v hp
    · exact c_484 hI hK hF hC k v hp
    · exact c_529 hI hK hF hPop hC k v hp
    · exact c_543 hI hK hF hG hPop hC k v hp
    · exact c_545 hI hK hF hG hC k v hp
    · exact c_591 hI hK hF hC k v hp

theorem cinv0_init : CInv0 (init n) where
  cpu := fun c => by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro hq <;> simp [init] at hq
  pinned := fun c hp => absurd hp (by simp [init, pinP])
  lends := fun b hb => absurd rfl hb
  gateRange := fun _ => Nat.zero_le _
  onDead := fun _ _ => rfl

/-- **The candidates' invariant**, with the two layers of the gate
it stands on (concurrency/gatelock2_gate.lean, gatelock2_hold.lean):
the layers over this one read whom a gate names through it. -/
structure CInv (s : Sys n) : Prop where
  base : CInv0 s
  gate : GInv s
  hold : HInv s

theorem CInv.cpu (h : CInv s) (c : Fin n) : CandCpu s.g (s.cpu c) := h.base.cpu c
theorem CInv.pinned (h : CInv s) : ownerPinned s := h.base.pinned
theorem CInv.lends (h : CInv s) : LendsCand s := h.base.lends
theorem CInv.gateRange (h : CInv s) : ∀ y, s.g "gate" y ≤ n := h.base.gateRange
theorem CInv.onDead (h : CInv s) : ∀ t, (t = 0 ∨ n < t) → s.g "on" t = 0 := h.base.onDead

theorem cinv_step (hI : Inv s) (hK : Claim s) (hF : FInv s) (hPop : Popped s) (hC : CInv s)
    (k : Fin n) (v : Nat) : CInv (step prog s k v) :=
  ⟨cinv0_step hI hK hF hC.gate hC.hold hPop hC.base k v, ginv_step hI hC.gate k v,
    hinv_step hI hC.gate hPop hC.hold k v⟩

theorem cinv_init : CInv (init n) := ⟨cinv0_init, ginv_init, hinv_init⟩

/-- **The candidates' invariant, of every reachable state.** -/
theorem cinv_reach (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) : CInv s := by
  induction h with
  | refl => exact cinv_init
  | next i v hr ih =>
    exact cinv_step (inv_reach hr) (claim_reach hn hr) (finv_reach hn hr) (popped hn hr) ih i v

theorem owner_pinned (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) : ownerPinned s :=
  (cinv_reach hn h).pinned

theorem lends_to_cand (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) : LendsCand s :=
  (cinv_reach hn h).lends

/-- **`X:` (loan half, invariant form)** — from `Inv` and `CInv`, every dead
lock (`gets[y] % 2 = 1`) has `inh[y] = 0`. -/
theorem retire_clean_inh_of (hI : Inv s) (hC : CInv s) {y : Nat}
    (hdead : s.g "gets" y % 2 = 1) : s.g "inh" y = 0 :=
  Classical.byContradiction fun hne => by
    rcases hC.lends y hne with e | ⟨k, -, hl, hwin⟩
    · have := gate_alive_of hI hC.gateRange hC.hold (y := y) (by rw [e]; exact hne)
      omega
    · have hal : s.g "gets" ((s.cpu k).l "l") % 2 = 0 := by
        rcases hwin with hr | ht
        · unfold relWin at hr
          exact inUse_alive hI (by unfold inUse; omega)
        · unfold tranWin at ht
          exact inUse_alive hI (by unfold inUse; omega)
      rw [hl] at hal; omega

/-- **`X:` (loan half)** — every dead lock (`gets[y] % 2 = 1`) has `inh[y] = 0`. -/
theorem retire_clean_inh (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) {y : Nat}
    (hdead : s.g "gets" y % 2 = 1) : s.g "inh" y = 0 :=
  retire_clean_inh_of (inv_reach h) (cinv_reach hn h) hdead

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- While CPU `c` is pinned at `x` (`pinP`), any step of another CPU `k ≠ c`
preserves `Cand s t ((s.cpu c).l "x")` for any `t ≠ 0`. -/
theorem cand_step_pin (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s)
    {c k : Fin n} (hck : c ≠ k) (hpin : pinP (s.cpu c).pc) {t : Nat} (_ht : t ≠ 0)
    (hcand : Cand s t ((s.cpu c).l "x")) (v : Nat) :
    Cand (step prog s k v) t ((s.cpu c).l "x") := by
  have hG := hC.gate
  by_cases hN' : 598 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hcand
  have hN : (s.cpu k).pc < 598 := by omega
  have hhold : Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "x") + 1) := pin_holds hI hK hpin
  have hflg : s.g "waiters" ((s.cpu c).l "x") = 1 := pin_flag hI hK hF c hpin
  cases hx : cdPcs.contains (s.cpu k).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblCd hN hx
    rw [← progL.2] at hi
    simp only [cdOK, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at ho
    obtain ⟨⟨⟨⟨⟨⟨⟨he, k1⟩, k2⟩, -⟩, h6⟩, h7⟩, h8⟩, hq⟩ := ho
    rw [step_execOK hi he]
    obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, q6⟩, -⟩ := hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
    have e1 := exec_keepsW k1 s.g (s.cpu k) v
    have e2 := exec_keepsW k2 s.g (s.cpu k) v
    have hl := exec_frame s.g (s.cpu k) v ins
    have hid := Wait.exec_id s.g (s.cpu k) v ins
    exact hcand.keep hI.ids k
      (fun he => Or.inl (by rw [e1]; exact he))
      (fun u hu _ => by rw [e2]; exact hu)
      (fun hwin _ _ => Or.inl (by rw [tranWin_congr e2]; exact win_sound hid hl h6 h7 h8 q6 hwin))
  | true =>
    simp only [cdPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp
    · -- 19: br tt 259
      step_simp hp prog_eq
      exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
        (fun _ _ _ => Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl (by simp only [↓reduceIte]; omega)))), rfl⟩)
    · -- 22: cas owner[l] 0 self
      step_simp hp prog_eq
      have hself : (s.cpu k).l "self" = k.val + 1 := by
        rw [(hI.cpu k).selfId (by omega), hI.ids k]
      by_cases h0 : s.g "gate" ((s.cpu k).l "l") = 0
      · simp only [h0, ↓reduceIte]
        exact hcand.keep hI.ids k
          (fun he => Or.inl (by
            simp only [Store.set_def]
            split
            · rename_i eb; exfalso
              have hne : (s.cpu c).l "x" ≠ (s.cpu k).l "l" := by
                intro e; rw [e] at he; omega
              exact hne eb.2
            · exact he))
          (fun _ hu _ => hu)
          (fun _ _ _ => Or.inr (by simp [Store.set_def, hself]))
      · simp only [h0, ↓reduceIte]
        exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
          (fun _ _ _ => Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl (by dsimp only; omega)))), by simp [upd_apply]⟩)
    · -- 48: cas owner[l] 0 self (holds cls[l]+1 -> l ≠ x)
      have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (outHolds hI (by unfold outerP; omega)))
      step_simp hp prog_eq
      by_cases h0 : s.g "gate" ((s.cpu k).l "l") = 0
      · simp only [h0, ↓reduceIte]
        exact hcand.keep hI.ids k
          (fun he => Or.inl (by simp [Store.set_def, Ne.symm hne, he]))
          (fun _ hu _ => hu)
          (fun _ _ e2 => absurd e2 hne)
      · simp only [h0, ↓reduceIte]
        exact hcand.keep hI.ids k
          (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · -- 56: xchg on[self] l
      have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (outHolds hI (by unfold outerP; omega)))
      have hself : (s.cpu k).l "self" = k.val + 1 := by
        rw [(hI.cpu k).selfId (by omega), hI.ids k]
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he)
        (fun u hu hne' => by
          simp only [Store.set_def]
          split
          · rename_i eu; rw [hself] at eu; exact absurd eu.2 hne'
          · exact hu)
        (fun _ _ e2 => absurd e2 hne)
    · have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (outHolds hI (by unfold outerP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (outHolds hI (by unfold outerP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (outHolds hI (by unfold outerP; omega)))
      step_simp hp prog_eq
      split <;> exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (outHolds hI (by unfold outerP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (outHolds hI (by unfold outerP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · step_simp hp prog_eq
      exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
        (fun hw _ _ => by simp only [relWin, tranWin] at hw; omega)
    · step_simp hp prog_eq
      exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
        (fun hw _ _ => by simp only [relWin, tranWin] at hw; omega)
    · exact ((hI.cpu k).dead (by omega)).elim
    · step_simp hp prog_eq
      exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
        (fun hw _ _ => by simp only [relWin, tranWin] at hw; omega)
    · step_simp hp prog_eq
      exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
        (fun hw _ _ => by simp only [relWin, tranWin] at hw; omega)
    · step_simp hp prog_eq
      exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
        (fun hw _ _ => by simp only [relWin, tranWin] at hw; omega)
    · step_simp hp prog_eq
      exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
        (fun hw _ _ => by simp only [relWin, tranWin] at hw; omega)
    · step_simp hp prog_eq
      exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
        (fun hw _ _ => by simp only [relWin, tranWin] at hw; omega)
    · -- 254: the owner word won; the gate is the thread's
      have hgk : s.g "gate" ((s.cpu k).l "l") = k.val + 1 := by
        rw [← hI.ids k]; exact ((hG.cpu k).gateH (by omega)).1
      have h0 := ((hG.cpu k).gateH (by omega)).2
      step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      exact hcand.keep hI.ids k (fun he => Or.inl (by simpa [Store.set_def] using he))
        (fun _ hu _ => by simpa [Store.set_def] using hu)
        (fun _ _ _ => Or.inr (by simpa [Store.set_def] using hgk))
    · -- 275: the fast path frees the gate
      have hgk : s.g "gate" ((s.cpu k).l "l") = k.val + 1 := by
        rw [← hI.ids k]; exact ((hG.cpu k).gateR (by omega)).1
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => by
          by_cases eb : (s.cpu c).l "x" = (s.cpu k).l "l"
          · right
            rw [eb] at he
            exact ⟨by rw [← he, hgk], eb.symm, Or.inl (Or.inl (Or.inl rfl))⟩
          · left; simp [Store.set_def, eb, he])
        (fun _ hu _ => by simpa [Store.set_def] using hu)
        (fun hw _ _ => by simp only [relWin, tranWin] at hw; omega)
    · -- 276: hg = 0, the second look to come
      step_simp hp prog_eq
      exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
        (fun _ _ _ => Or.inl ⟨Or.inl (Or.inl (Or.inr rfl)), by simp [upd_apply]⟩)
    · -- 277: load w waiters[l]
      step_simp hp prog_eq
      exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
        (fun _ _ e2 => Or.inl ⟨Or.inl (Or.inr (Or.inl ⟨rfl, by simp [upd_apply, e2, hflg]⟩)), by simp [upd_apply]⟩)
    · -- 278: br (w == 0) 281
      step_simp hp prog_eq
      by_cases hw0 : (s.cpu k).l "w" = 0
      · simp only [hw0, beq_self_eq_true, ↓reduceIte]
        exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
          (fun hw _ _ => by simp only [relWin, tranWin] at hw; omega)
      · simp only [hw0, beq_iff_eq, ↓reduceIte]
        exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
          (fun _ _ _ => Or.inl ⟨Or.inl (Or.inr (Or.inr (by dsimp only; omega))), rfl⟩)
    · have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (relHolds hI (by unfold relP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (relHolds hI (by unfold relP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (relHolds hI (by unfold relP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (relHolds hI (by unfold relP; omega)))
      step_simp hp prog_eq
      split <;> exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (relHolds hI (by unfold relP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (relHolds hI (by unfold relP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · -- 307: the release's retake of the gate (holds cls[l]+1 -> l ≠ x)
      have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (relHolds hI (by unfold relP; omega)))
      step_simp hp prog_eq
      by_cases h0 : s.g "gate" ((s.cpu k).l "l") = 0
      · simp only [h0, ↓reduceIte]
        exact hcand.keep hI.ids k
          (fun he => Or.inl (by simp [Store.set_def, Ne.symm hne, he]))
          (fun _ hu _ => hu)
          (fun _ _ e2 => absurd e2 hne)
      · simp only [h0, ↓reduceIte]
        exact hcand.keep hI.ids k
          (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (relHolds hI (by unfold relP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (relHolds hI (by unfold relP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · exact ((hI.cpu k).dead (by omega)).elim
    · have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (relHolds hI (by unfold relP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (relHolds hI (by unfold relP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (relHolds hI (by unfold relP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (relHolds hI (by unfold relP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (relHolds hI (by unfold relP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (relHolds hI (by unfold relP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl (by simp [Store.set_def, Ne.symm hne, he]))
        (fun _ hu _ => by simpa [Store.set_def] using hu) (fun _ _ e2 => absurd e2 hne)
    · -- 484: xchg on[t] 0
      have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (relHolds hI (by unfold relP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he)
        (fun u hu _ => by
          simp only [Store.set_def]
          split
          · rfl
          · exact hu)
        (fun _ _ e2 => absurd e2 hne)
    · -- 529: xchg inh[ts] t
      have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (relHolds hI (by unfold relP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (relHolds hI (by unfold relP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl (by simp [Store.set_def, Ne.symm hne, he]))
        (fun _ hu _ => by simpa [Store.set_def] using hu) (fun _ _ e2 => absurd e2 hne)
    · have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (relHolds hI (by unfold relP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl (by simp [Store.set_def, Ne.symm hne, he]))
        (fun _ hu _ => by simpa [Store.set_def] using hu) (fun _ _ e2 => absurd e2 hne)
    · -- 591: xchg inh[rl] 0
      step_simp hp prog_eq
      exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
        (fun hw _ _ => by simp only [relWin, tranWin] at hw; omega)

/-- info: 'Concurrency.GateLock2.cinv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cinv_reach
/-- info: 'Concurrency.GateLock2.retire_clean_inh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms retire_clean_inh
/-- info: 'Concurrency.GateLock2.cand_step_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cand_step_pin

end Concurrency.GateLock2
