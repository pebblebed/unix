-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock2_sleep

/-!
# concurrency/lendlock2_cand.lean

Whom a lock's record may lend to, of `concurrency/lendlock2.lean`'s listing,
on every state reached on at most `MAX_CPUS = 8` CPUs under SC:

* `owner_pinned`: a walker that has read `o` at `x` (`94..97` or `104..168`)
  under `x`'s chain finds `o` is a candidate of `x` (`Cand s o x`).
* `lends_to_cand`: a lock's `inh` record lends only to a candidate of that lock.
* `retire_clean_inh_of`, `retire_clean_inh` (`X:`, loan half): a dead lock
  (`gets[y] % 2 = 1`) has `inh[y] = 0`.
* `cand_step_pin`: while a CPU is pinned at `x` (`pinP`), any step of another
  CPU preserves `Cand s t x`.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Concurrency.LendLock2
open Model

variable {n : Nat} {s : Sys n}

/-! ## Candidates -/

/-- Cleared `owner[l]` and not yet through `lend_return` (excluding the fast path). -/
def relWin (c : Cpu) : Prop :=
  c.pc = 257 ∨ (c.pc = 258 ∧ c.l "w" ≠ 0) ∨ (261 ≤ c.pc ∧ c.pc ≤ 282)

/-- In transit for `l`: popped in sleep loop (`on = 0`), woken, retrying, or re-enrolled
before its own `lend_return`. -/
def tranWin (g : Store) (c : Cpu) : Prop :=
  (237 ≤ c.pc ∧ c.pc ≤ 241 ∧ g "on" (c.id + 1) = 0) ∨ (242 ≤ c.pc ∧ c.pc ≤ 243) ∨
  (17 ≤ c.pc ∧ c.pc ≤ 19) ∨ (22 ≤ c.pc ∧ c.pc ≤ 41) ∨ (46 ≤ c.pc ∧ c.pc ≤ 56)

/-- Thread `t` is one the record of lock `b` may lend to. -/
def Cand (s : Sys n) (t b : Nat) : Prop :=
  s.g "owner" b = t ∨
  ∃ k : Fin n, k.val + 1 = t ∧ (s.cpu k).l "l" = b ∧
    (relWin (s.cpu k) ∨ tranWin s.g (s.cpu k))

/-- Read `o` at `x` under `x`'s chain, not yet read `on[o]` (pc 168). -/
abbrev pinP (p : Nat) : Prop := (94 ≤ p ∧ p ≤ 97) ∨ (104 ≤ p ∧ p ≤ 168)

def ownerPinned (s : Sys n) : Prop :=
  ∀ c : Fin n, pinP (s.cpu c).pc → (s.cpu c).l "o" ≠ 0 →
    Cand s ((s.cpu c).l "o") ((s.cpu c).l "x")

def LendsCand (s : Sys n) : Prop :=
  ∀ b, s.g "inh" b ≠ 0 → Cand s (s.g "inh" b) b

/-- Per-CPU clauses for `CInv`. -/
structure CandCpu (g : Store) (c : Cpu) : Prop where
  tSelf : ((51 ≤ c.pc ∧ c.pc ≤ 58) ∨ (277 ≤ c.pc ∧ c.pc ≤ 284)) → c.l "t" = c.id + 1
  tO : ((119 ≤ c.pc ∧ c.pc ≤ 144) ∨ (148 ≤ c.pc ∧ c.pc ≤ 166)) → c.l "t" = c.l "o"
  iG : (c.pc = 52 ∨ c.pc = 278) → c.l "i" = g "inh" (c.l "l")
  gNot : (c.pc = 53 ∨ c.pc = 279) → g "inh" (c.l "l") ≠ c.id + 1
  selfR : (275 ≤ c.pc ∧ c.pc ≤ 276) → c.l "self" = c.id + 1

/-- **The candidates' invariant.** -/
structure CInv (s : Sys n) : Prop where
  cpu : ∀ c, CandCpu s.g (s.cpu c)
  pinned : ownerPinned s
  lends : LendsCand s
  ownerRange : ∀ y, s.g "owner" y ≤ n
  onDead : ∀ t, (t = 0 ∨ n < t) → s.g "on" t = 0

/-! ## Across a step -/

theorem pin_holds (hI : Inv s) (hK : Claim s) {c : Fin n} (h : pinP (s.cpu c).pc) :
    Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "x") + 1) := by
  have h' : (94 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 97) ∨ (104 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 168) := h
  by_cases hch : (s.cpu c).l "ch" = 0
  · rw [(hK.cpu c).xOwn (by omega) hch]
    exact outHolds hI (by unfold outerP; omega)
  · exact hopHolds hK (by unfold hopOldP; omega) hch

theorem pin_flag (hI : Inv s) (hK : Claim s) (hF : FInv s) (c : Fin n) (h : pinP (s.cpu c).pc) :
    s.g "waiters" ((s.cpu c).l "x") = 1 := by
  have h' : (94 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 97) ∨ (104 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 168) := h
  by_cases hch : (s.cpu c).l "ch" = 0
  · rw [(hK.cpu c).xOwn (by omega) hch]
    exact (hI.cpu c).flagOuter (Or.inr (by omega))
  · exact (hF.cpu c).hopFlag (by unfold hopOldP; omega) hch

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

theorem CInv.mk' (hC : CInv s) (hI : Inv s) (hK : Claim s) (hF : FInv s) (k : Fin n)
    {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (hcpu : CandCpu g' c') (hoth : ∀ c, c ≠ k → CandCpu g' (s.cpu c))
    (hw : ∀ t b, t ≠ 0 → s.g "owner" b = t → g' "owner" b = t ∨
      (k.val + 1 = t ∧ c'.l "l" = b ∧ (relWin c' ∨ tranWin g' c')))
    (hon0 : ∀ u, s.g "on" u = 0 → u ≠ k.val + 1 → g' "on" u = 0)
    (hW : relWin (s.cpu k) ∨ tranWin s.g (s.cpu k) →
      ((relWin c' ∨ tranWin g' c') ∧ c'.l "l" = (s.cpu k).l "l") ∨
      g' "owner" ((s.cpu k).l "l") = k.val + 1 ∨
      ((Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "l") + 1) ∨
        s.g "waiters" ((s.cpu k).l "l") ≠ 1) ∧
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
        have a1' : (94 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 97) ∨
          (104 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 168) := a1
        unfold relWin tranWin at e3
        omega
      · exact a
    · rw [upd_ne _ _ _ _ e] at hp ho ⊢
      refine Cand.keep (hC.pinned c hp ho) hI.ids k (hw _ _ ho) hon0 (fun e3 _ eb => ?_)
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
      refine Cand.keep (hC.lends b hb) hI.ids k (hw _ _ hb) hon0 (fun e3 et eb => ?_)
      rcases hW e3 with x | x | ⟨-, x⟩
      · exact Or.inl x
      · exact Or.inr x
      · exact absurd (by rw [eb, e]; exact et.symm) x
    · exact a
  ownerRange := hor
  onDead := hod

theorem CInv.loc (hC : CInv s) (hI : Inv s) (hK : Claim s) (hF : FInv s) (k : Fin n)
    {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (h1 : g' "owner" = s.g "owner") (h2 : g' "on" = s.g "on") (h3 : g' "inh" = s.g "inh")
    (hk : CandCpu g' c')
    (hW : relWin (s.cpu k) ∨ tranWin s.g (s.cpu k) →
      ((relWin c' ∨ tranWin g' c') ∧ c'.l "l" = (s.cpu k).l "l") ∨
      g' "owner" ((s.cpu k).l "l") = k.val + 1 ∨
      ((Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "l") + 1) ∨
        s.g "waiters" ((s.cpu k).l "l") ≠ 1) ∧
        g' "inh" ((s.cpu k).l "l") ≠ k.val + 1))
    (hP : pinP c'.pc → c'.l "o" ≠ 0 →
      (pinP (s.cpu k).pc ∧ c'.l "x" = (s.cpu k).l "x" ∧ c'.l "o" = (s.cpu k).l "o") ∨
      Cand { g := g', cpu := upd s.cpu k c', ctx := ctx } (c'.l "o") (c'.l "x")) :
    CInv { g := g', cpu := upd s.cpu k c', ctx := ctx } :=
  hC.mk' hI hK hF k hk (fun c _ => (hC.cpu c).frame (fun _ => by rw [h3]))
    (fun t b _ e => Or.inl (by rw [h1]; exact e)) (fun u e _ => by rw [h2]; exact e) hW hP
    (fun b _ => Or.inl (by rw [h3])) (fun y => by rw [h1]; exact hC.ownerRange y)
    (fun t ht => by rw [h2]; exact hC.onDead t ht)

theorem Cand.same {t b : Nat} (h : Cand s t b) (hids : ∀ c, (s.cpu c).id = c.val)
    (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (h1 : g' "owner" = s.g "owner") (h2 : g' "on" = s.g "on")
    (hk : ¬ (relWin (s.cpu k) ∨ tranWin s.g (s.cpu k))) :
    Cand { g := g', cpu := upd s.cpu k c', ctx := ctx } t b :=
  h.keep hids k (fun e => Or.inl (by rw [h1]; exact e)) (fun u e _ => by rw [h2]; exact e)
    (fun e3 _ _ => absurd e3 hk)

/-! ## The table -/

theorem rg_iff {a b p : Nat} : rg a b p = true ↔ a ≤ p ∧ p ≤ b := by simp [rg]

def tranB (p : Nat) : Bool := rg 237 243 p || rg 17 19 p || rg 22 41 p || rg 46 56 p

def winStay (p q : Nat) (d : Option String) : Bool :=
  (!rg 261 282 p || (rg 261 282 q && d != some "l")) &&
  (!tranB p || (tranB q && d != some "l" && (!rg 237 241 q || rg 237 241 p)))

def pinB (p : Nat) : Bool := rg 94 97 p || rg 104 168 p

def pinStay (p q : Nat) (d : Option String) : Bool :=
  !pinB q || (pinB p && d != some "o" && d != some "x")

def rSelf (p : Nat) : Bool := rg 51 58 p || rg 277 284 p
def rTO (p : Nat) : Bool := rg 119 144 p || rg 148 166 p
def rIG (p : Nat) : Bool := p == 52 || p == 278
def rGNot (p : Nat) : Bool := p == 53 || p == 279

def cdOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && ins.keepsW "owner" && ins.keepsW "on" && ins.keepsW "inh" &&
  p != 257 && p != 258 &&
  (ins.nextPcs p).all fun q =>
    stayOK rSelf ["t"] p q ins.def? && stayOK rTO ["t", "o"] p q ins.def? &&
    stayOK rIG ["i", "l"] p q ins.def? && stayOK rGNot ["l"] p q ins.def? &&
    stayOK (rg 275 276) ["self"] p q ins.def? && winStay p q ins.def? && pinStay p q ins.def?

def cdPcs : List Nat :=
  [17, 18, 19, 40, 41, 47, 50, 51, 52, 53, 56, 93, 95, 103, 118, 127, 143, 147, 156,
   256, 257, 258, 274, 276, 277, 278, 279, 282, 305, 350, 405]

set_option maxRecDepth 100000 in
theorem tblCd : allPcs progL.1 412 (fun p => cdPcs.contains p) cdOK = true := by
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
    (k5 : stayOK (rg 275 276) ["self"] c.pc c'.pc d = true) : CandCpu g c' := by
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
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 275 276) k5 (rg_iff.2 hq)
    rw [hl _ (a2 "self" (by simp)), hid]
    exact h.selfR (rg_iff.1 a1)

theorem win_sound {g : Store} {c c' : Cpu} {d : Option String} (hid : c'.id = c.id)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y) (h6 : c.pc ≠ 257) (h7 : c.pc ≠ 258)
    (hk : winStay c.pc c'.pc d = true) (hw : relWin c ∨ tranWin g c) :
    (relWin c' ∨ tranWin g c') ∧ c'.l "l" = c.l "l" := by
  unfold winStay at hk
  rw [Bool.and_eq_true] at hk
  obtain ⟨k1, k2⟩ := hk
  rcases hw with hw | hw
  · have hr : rg 261 282 c.pc = true := rg_iff.2 (by unfold relWin at hw; omega)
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
    by_cases hq : 237 ≤ c'.pc ∧ c'.pc ≤ 241
    · have hpq : 237 ≤ c.pc ∧ c.pc ≤ 241 := by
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

theorem neutral_c {k : Fin n} {v : Nat} {ins : Instr} (hI : Inv s) (hK : Claim s)
    (hF : FInv s) (hC : CInv s)
    (hi : prog[(s.cpu k).pc]? = some ins) (hx : cdOK (s.cpu k).pc ins = true) :
    CInv (step prog s k v) := by
  simp only [cdOK, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨he, k1⟩, k2⟩, k3⟩, h6⟩, h7⟩, hq⟩ := hx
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
    exact win_sound hid hl h6 h7 q6 hw
  · exact pin_sound hl q7 hp

/-! ## The 31 hand cases -/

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
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf))))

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
  by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0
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
      · simpa [Store.set_def, e] using hC.ownerRange y
  · step_simp $hp prog_eq
    simp only [h0, ↓reduceIte]
    refine hC.loc hI hK hF k rfl rfl rfl ?_ (by tranin) (by nopin)
    ck $hp))

theorem c_17 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 17) : CInv (step prog s k v) := by
  step_simp hp prog_eq; simp only [↓reduceIte]
  refine hC.loc hI hK hF k rfl rfl rfl ?_ (by tranin) (by nopin); ck hp

theorem c_18 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 18) : CInv (step prog s k v) := by ccas hp

theorem c_40 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 40) : CInv (step prog s k v) := by ccas hp

theorem c_19 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 19) : CInv (step prog s k v) := by
  have hwon := (hI.cpu k).wonB (Or.inl hp)
  have hidk := hI.ids k
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine hC.loc hI hK hF k rfl rfl rfl ?_ (fun _ => Or.inr (Or.inl ?_)) (by nopin)
    · ck hp
    · rw [← hidk]; exact hwon (by simpa using hc)
  · refine hC.loc hI hK hF k rfl rfl rfl ?_ (by tranin) (by nopin); ck hp

theorem c_41 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 41) : CInv (step prog s k v) := by
  have hwon := (hI.cpu k).wonB (Or.inr hp)
  have hidk := hI.ids k
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine hC.loc hI hK hF k rfl rfl rfl ?_ (fun _ => Or.inr (Or.inl ?_)) (by nopin)
    · ck hp
    · rw [← hidk]; exact hwon (by simpa using hc)
  · refine hC.loc hI hK hF k rfl rfl rfl ?_ (by tranin) (by nopin); ck hp

theorem c_47 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 47) : CInv (step prog s k v) := by
  have hself := (hI.cpu k).selfId (by omega)
  have hidk := hI.ids k
  step_simp hp prog_eq
  refine hC.mk' hI hK hF k ?_ (fun c _ => (hC.cpu c).frame (fun _ => by simp [Store.set_def]))
    (fun t b _ e => Or.inl (by simpa [Store.set_def] using e)) (fun u e hu => ?_)
    (by tranin) (by nopin)
    (fun b _ => Or.inl (by simp [Store.set_def]))
    (fun y => by simpa [Store.set_def] using hC.ownerRange y) (fun t ht => ?_)
  · ck hp
  · have hne : u ≠ (s.cpu k).l "self" := by rw [hself, hidk]; exact hu
    simpa [Store.set_def, hne] using e
  · have hne : t ≠ (s.cpu k).l "self" := by rw [hself, hidk]; have := k.isLt; omega
    simpa [Store.set_def, hne] using hC.onDead t ht

theorem c_50 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 50) : CInv (step prog s k v) := by
  have hself := (hI.cpu k).selfId (by omega)
  step_simp hp prog_eq
  refine hC.loc hI hK hF k rfl rfl rfl ?_ (by tranin) (by nopin)
  ck hp; intro _; simpa [upd_apply] using hself

theorem c_51 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 51) : CInv (step prog s k v) := by
  have hts := (hF.cpu k).tsBlk (by omega)
  step_simp hp prog_eq
  refine hC.loc hI hK hF k rfl rfl rfl ?_ (by tranin) (by nopin)
  ck hp; intro _; simp [upd_apply, hts]

theorem c_52 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 52) : CInv (step prog s k v) := by
  have hi := (hC.cpu k).iG (Or.inl hp)
  have ht := (hC.cpu k).tSelf (Or.inl (by omega))
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine hC.loc hI hK hF k rfl rfl rfl ?_ (by tranin) (by nopin)
    ck hp; intro _
    show s.g "inh" ((s.cpu k).l "l") ≠ (s.cpu k).id + 1
    rw [← hi, ← ht]; simpa using hc
  · refine hC.loc hI hK hF k rfl rfl rfl ?_ (by tranin) (by nopin); ck hp

theorem c_53 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 53) : CInv (step prog s k v) := by
  have hg := (hC.cpu k).gNot (Or.inl hp)
  have hidk := hI.ids k
  have hh := outHolds hI (c := k) (by unfold outerP; omega)
  step_simp hp prog_eq
  refine hC.loc hI hK hF k rfl rfl rfl ?_
    (fun _ => Or.inr (Or.inr ⟨Or.inl hh, by rw [← hidk]; exact hg⟩)) (by nopin)
  ck hp

theorem c_279 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 279) : CInv (step prog s k v) := by
  have hg := (hC.cpu k).gNot (Or.inr hp)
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
    (fun y => by simpa [Store.set_def] using hC.ownerRange y)
    (fun t ht => by simpa [Store.set_def] using hC.onDead t ht)
  · ck $hp
  · have hcc : Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "l") + 1) := by
      rcases hr with hr | hr
      · exact outHolds hI hr
      · exact relHolds hI hr
    have e := lock_ne_of_chain hI hck hcc hh
    simp [Store.set_def, e]))

theorem c_56 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 56) : CInv (step prog s k v) := by
  have hts := (hF.cpu k).tsBlk (by omega)
  have hl := outHolds hI (c := k) (by unfold outerP; omega)
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by rw [hts]; exact hl
  step_simp hp prog_eq
  cinh hp with (fun _ => Or.inr (Or.inr ⟨Or.inl hl, by simp [Store.set_def, hts]⟩)),
    (by nopin), (fun b hb => Or.inl ?_)
  by_cases e : b = (s.cpu k).l "ts"
  · simp [Store.set_def, e] at hb
  · simp [Store.set_def, e]

theorem c_282 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 282) : CInv (step prog s k v) := by
  have hts := (hF.cpu k).tsRel (by omega)
  have hl := relHolds hI (c := k) (by unfold relP; omega)
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by rw [hts]; exact hl
  step_simp hp prog_eq
  cinh hp with (fun _ => Or.inr (Or.inr ⟨Or.inl hl, by simp [Store.set_def, hts]⟩)),
    (by nopin), (fun b hb => Or.inl ?_)
  by_cases e : b = (s.cpu k).l "ts"
  · simp [Store.set_def, e] at hb
  · simp [Store.set_def, e]

theorem c_93 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 93) : CInv (step prog s k v) := by
  step_simp hp prog_eq
  refine hC.loc hI hK hF k rfl rfl rfl ?_ (by nowin) (fun _ _ => Or.inr (Or.inl ?_))
  · ck hp
  · simp [upd_apply]

theorem c_95 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 95) : CInv (step prog s k v) := by
  have hnw : ¬ (relWin (s.cpu k) ∨ tranWin s.g (s.cpu k)) := by unfold relWin tranWin; omega
  have hl := hC.lends ((s.cpu k).l "x")
  step_simp hp prog_eq
  refine hC.loc hI hK hF k rfl rfl rfl ?_ (fun hw => absurd hw hnw) (fun _ ho => Or.inr ?_)
  · ck hp
  · have ho' : s.g "inh" ((s.cpu k).l "x") ≠ 0 := by simpa [upd_apply] using ho
    simp only [upd_apply, ↓reduceIte]; simp
    exact (hl ho').same hI.ids k rfl rfl hnw

theorem c_103 (hI : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 103) :
    CInv (step prog s k v) := ((hI.cpu k).dead (Or.inl hp)).elim

theorem c_118 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 118) : CInv (step prog s k v) := by
  step_simp hp prog_eq
  refine hC.loc hI hK hF k rfl rfl rfl ?_ (by nowin) (by keeppin)
  ck hp; intro _; simp [upd_apply]

theorem c_147 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 147) : CInv (step prog s k v) := by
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

theorem c_127 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 127) : CInv (step prog s k v) := by cwalk hp

theorem c_156 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 156) : CInv (step prog s k v) := by cwalk hp

theorem c_143 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 143) : CInv (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hpin : pinP (s.cpu k).pc := by dsimp only [pinP]; omega
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by
    rw [hts]; exact pin_holds hI hK hpin
  step_simp hp prog_eq
  cinh hp with (by nowin), (by keeppin), (fun b hb => Or.inl ?_)
  by_cases e : b = (s.cpu k).l "ts"
  · simp [Store.set_def, e] at hb
  · simp [Store.set_def, e]

theorem c_256 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 256) : CInv (step prog s k v) := by
  have hrl := (hI.cpu k).relL (by omega)
  have hown := (hI.cpu k).topOwned (Or.inl (by omega)) (by rw [← hrl.1]; exact hrl.2)
  rw [← hrl.1] at hown
  have hidk := hI.ids k
  step_simp hp prog_eq
  refine hC.mk' hI hK hF k ?_ (fun c _ => (hC.cpu c).frame (fun _ => by simp [Store.set_def]))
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

theorem c_257 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 257) : CInv (step prog s k v) := by
  step_simp hp prog_eq
  refine hC.loc hI hK hF k rfl rfl rfl ?_ (fun _ => ?_) (by nopin)
  · ck hp
  · by_cases hw : s.g "waiters" ((s.cpu k).l "l") = 1
    · exact Or.inl ⟨Or.inl (Or.inr (Or.inl ⟨rfl, by simp [upd_apply, hw]⟩)), by simp [upd_apply]⟩
    · exact Or.inr (Or.inr ⟨Or.inr hw, fun e => hw (hF.lf _ (by rw [e]; omega))⟩)

theorem c_258 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 258) : CInv (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine hC.loc hI hK hF k rfl rfl rfl ?_ (fun hw => ?_) (by nopin)
    · ck hp
    · exfalso; have hw0 : (s.cpu k).l "w" = 0 := by simpa using hc
      unfold relWin tranWin at hw; omega
  · refine hC.loc hI hK hF k rfl rfl rfl ?_ (by relin) (by nopin); ck hp

theorem c_274 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 274) : CInv (step prog s k v) := by
  have hcur := (hI.cpu k).cur (by omega)
  step_simp hp prog_eq
  refine hC.loc hI hK hF k rfl rfl rfl ?_ (by relin) (by nopin)
  ck hp; intro _; simpa [upd_apply] using hcur

theorem c_276 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 276) : CInv (step prog s k v) := by
  step_simp hp prog_eq
  refine hC.loc hI hK hF k rfl rfl rfl ?_ (by relin) (by nopin); ck hp

theorem c_277 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 277) : CInv (step prog s k v) := by
  have hts := (hF.cpu k).tsRel (by omega)
  step_simp hp prog_eq
  refine hC.loc hI hK hF k rfl rfl rfl ?_ (by relin) (by nopin)
  ck hp; intro _; simp [upd_apply, hts]

theorem c_278 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 278) : CInv (step prog s k v) := by
  have hi := (hC.cpu k).iG (Or.inr hp)
  have ht := (hC.cpu k).tSelf (Or.inr (by omega))
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine hC.loc hI hK hF k rfl rfl rfl ?_ (by relin) (by nopin)
    ck hp; intro _
    show s.g "inh" ((s.cpu k).l "l") ≠ (s.cpu k).id + 1
    rw [← hi, ← ht]; simpa using hc
  · refine hC.loc hI hK hF k rfl rfl rfl ?_ (by relin) (by nopin); ck hp

theorem c_305 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 305) : CInv (step prog s k v) := by
  step_simp hp prog_eq
  refine hC.mk' hI hK hF k ?_ (fun c _ => (hC.cpu c).frame (fun _ => by simp [Store.set_def]))
    (fun t b _ e => Or.inl (by simpa [Store.set_def] using e)) (fun u e _ => ?_)
    (by nowin) (by nopin)
    (fun b _ => Or.inl (by simp [Store.set_def]))
    (fun y => by simpa [Store.set_def] using hC.ownerRange y) (fun t ht => ?_)
  · ck hp
  · by_cases eu : u = (s.cpu k).l "t" <;> simp [Store.set_def, eu, e]
  · by_cases et : t = (s.cpu k).l "t" <;> simp [Store.set_def, et, hC.onDead t ht]

theorem c_350 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hPop : Popped s) (hC : CInv s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 350) : CInv (step prog s k v) := by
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

theorem c_405 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 405) : CInv (step prog s k v) := by
  have hdead := ((hI.cpu k).retB (by omega)).1
  step_simp hp prog_eq
  refine hC.mk' hI hK hF k ?_ (fun c _ => (hC.cpu c).frame (fun hr => ?_))
    (fun t b _ e => Or.inl (by simpa [Store.set_def] using e))
    (fun u e _ => by simpa [Store.set_def] using e)
    (by nowin) (by nopin)
    (fun b hb => Or.inl ?_)
    (fun y => by simpa [Store.set_def] using hC.ownerRange y)
    (fun t ht => by simpa [Store.set_def] using hC.onDead t ht)
  · ck hp
  · have hal : s.g "gets" ((s.cpu c).l "l") % 2 = 0 := by
      rcases hr with hr | hr
      · unfold outerP at hr
        by_cases h1 : (s.cpu c).pc ≤ 40
        · exact inUse_alive hI (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
        · by_cases h2 : 46 ≤ (s.cpu c).pc
          · exact inUse_alive hI (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
          · by_cases h3 : (s.cpu c).pc = 41 ∧ (s.cpu c).l "old" ≠ 0
            · exact inUse_alive hI (Or.inr (Or.inr (Or.inl ⟨Or.inr h3.1, h3.2⟩)))
            · have ho : s.g "owner" ((s.cpu c).l "l") = (s.cpu c).id + 1 := by
                by_cases h41 : (s.cpu c).pc = 41
                · exact (hI.cpu c).wonB (Or.inr h41) (by omega)
                · exact (hI.cpu c).wonA (Or.inr (Or.inl (by omega)))
              exact owned_alive hI (by rw [ho]; omega)
      · exact inUse_alive hI (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by unfold relP at hr; omega)))))))
    have hne : (s.cpu c).l "l" ≠ (s.cpu k).l "rl" := fun e => by rw [e] at hal; omega
    simp [Store.set_def, hne]
  · by_cases e : b = (s.cpu k).l "rl"
    · simp [Store.set_def, e] at hb
    · simp [Store.set_def, e]

/-! ## Every step, every reachable state -/

theorem cinv_step (hI : Inv s) (hK : Claim s) (hF : FInv s) (hPop : Popped s) (hC : CInv s)
    (k : Fin n) (v : Nat) : CInv (step prog s k v) := by
  by_cases hN' : 412 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hC
  have hN : (s.cpu k).pc < 412 := by omega
  cases hx : cdPcs.contains (s.cpu k).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblCd hN hx
    rw [← progL.2] at hi
    exact neutral_c hI hK hF hC hi ho
  | true =>
    simp only [cdPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · exact c_17 hI hK hF hC k v hp
    · exact c_18 hI hK hF hC k v hp
    · exact c_19 hI hK hF hC k v hp
    · exact c_40 hI hK hF hC k v hp
    · exact c_41 hI hK hF hC k v hp
    · exact c_47 hI hK hF hC k v hp
    · exact c_50 hI hK hF hC k v hp
    · exact c_51 hI hK hF hC k v hp
    · exact c_52 hI hK hF hC k v hp
    · exact c_53 hI hK hF hC k v hp
    · exact c_56 hI hK hF hC k v hp
    · exact c_93 hI hK hF hC k v hp
    · exact c_95 hI hK hF hC k v hp
    · exact c_103 hI k v hp
    · exact c_118 hI hK hF hC k v hp
    · exact c_127 hI hK hF hC k v hp
    · exact c_143 hI hK hF hC k v hp
    · exact c_147 hI hK hF hC k v hp
    · exact c_156 hI hK hF hC k v hp
    · exact c_256 hI hK hF hC k v hp
    · exact c_257 hI hK hF hC k v hp
    · exact c_258 hI hK hF hC k v hp
    · exact c_274 hI hK hF hC k v hp
    · exact c_276 hI hK hF hC k v hp
    · exact c_277 hI hK hF hC k v hp
    · exact c_278 hI hK hF hC k v hp
    · exact c_279 hI hK hF hC k v hp
    · exact c_282 hI hK hF hC k v hp
    · exact c_305 hI hK hF hC k v hp
    · exact c_350 hI hK hF hPop hC k v hp
    · exact c_405 hI hK hF hC k v hp

theorem cinv_init : CInv (init n) where
  cpu := fun c => by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro hq <;> simp [init] at hq
  pinned := fun c hp => absurd hp (by simp [init, pinP])
  lends := fun b hb => absurd rfl hb
  ownerRange := fun _ => Nat.zero_le _
  onDead := fun _ _ => rfl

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
    · exact hne (e.symm.trans (hI.life.dead y hdead).2.1)
    · have hal : s.g "gets" ((s.cpu k).l "l") % 2 = 0 := by
        rcases hwin with hr | ht
        · unfold relWin at hr
          exact inUse_alive hI (by unfold inUse; omega)
        · unfold tranWin at ht
          rcases ht with ⟨h1, h2, -⟩ | h | h | h | h
          · exact inUse_alive hI (by unfold inUse; omega)
          · exact inUse_alive hI (by unfold inUse; omega)
          · by_cases h19 : (s.cpu k).pc = 19 ∧ (s.cpu k).l "old" = 0
            · exact owned_alive hI (by rw [(hI.cpu k).wonB (Or.inl h19.1) h19.2]; omega)
            · exact inUse_alive hI (by unfold inUse; omega)
          · by_cases h41 : (s.cpu k).pc = 41 ∧ (s.cpu k).l "old" = 0
            · exact owned_alive hI (by rw [(hI.cpu k).wonB (Or.inr h41.1) h41.2]; omega)
            · exact inUse_alive hI (by unfold inUse; omega)
          · exact inUse_alive hI (by unfold inUse; omega)
      rw [hl] at hal; omega

/-- **`X:` (loan half)** — every dead lock (`gets[y] % 2 = 1`) has `inh[y] = 0`. -/
theorem retire_clean_inh (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) {y : Nat}
    (hdead : s.g "gets" y % 2 = 1) : s.g "inh" y = 0 :=
  retire_clean_inh_of (inv_reach h) (cinv_reach hn h) hdead

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- While CPU `c` is pinned at `x` (`pinP`), any step of another CPU `k ≠ c`
preserves `Cand s t ((s.cpu c).l "x")` for any `t ≠ 0`. -/
theorem cand_step_pin (hI : Inv s) (hK : Claim s) (hF : FInv s) (_hC : CInv s)
    {c k : Fin n} (hck : c ≠ k) (hpin : pinP (s.cpu c).pc) {t : Nat} (_ht : t ≠ 0)
    (hcand : Cand s t ((s.cpu c).l "x")) (v : Nat) :
    Cand (step prog s k v) t ((s.cpu c).l "x") := by
  by_cases hN' : 412 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hcand
  have hN : (s.cpu k).pc < 412 := by omega
  have hhold : Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "x") + 1) := pin_holds hI hK hpin
  have hflg : s.g "waiters" ((s.cpu c).l "x") = 1 := pin_flag hI hK hF c hpin
  cases hx : cdPcs.contains (s.cpu k).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblCd hN hx
    rw [← progL.2] at hi
    simp only [cdOK, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at ho
    obtain ⟨⟨⟨⟨⟨⟨he, k1⟩, k2⟩, -⟩, h6⟩, h7⟩, hq⟩ := ho
    rw [step_execOK hi he]
    obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, q6⟩, -⟩ := hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
    have e1 := exec_keepsW k1 s.g (s.cpu k) v
    have e2 := exec_keepsW k2 s.g (s.cpu k) v
    have hl := exec_frame s.g (s.cpu k) v ins
    have hid := Wait.exec_id s.g (s.cpu k) v ins
    exact hcand.keep hI.ids k
      (fun he => Or.inl (by rw [e1]; exact he))
      (fun u hu _ => by rw [e2]; exact hu)
      (fun hwin _ _ => Or.inl (by rw [tranWin_congr e2]; exact win_sound hid hl h6 h7 q6 hwin))
  | true =>
    simp only [cdPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · -- 17: br tt 244
      step_simp hp prog_eq
      exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
        (fun _ _ _ => Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl (by simp only [↓reduceIte]; omega)))), rfl⟩)
    · -- 18: cas owner[l] 0 self
      step_simp hp prog_eq
      have hself : (s.cpu k).l "self" = k.val + 1 := by
        rw [(hI.cpu k).selfId (by omega), hI.ids k]
      by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0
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
    · -- 19: br (old == 0) 22
      step_simp hp prog_eq
      by_cases h0 : (s.cpu k).l "old" = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte]
        exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
          (fun _ _ _ => Or.inr (by rw [(hI.cpu k).wonB (Or.inl hp) h0, hI.ids k]))
      · simp only [h0, beq_iff_eq, ↓reduceIte]
        exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
          (fun _ _ _ => Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by dsimp only; omega))))), rfl⟩)
    · -- 40: cas owner[l] 0 self (holds cls[l]+1 -> l ≠ x)
      have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (outHolds hI (by unfold outerP; omega)))
      step_simp hp prog_eq
      by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0
      · simp only [h0, ↓reduceIte]
        exact hcand.keep hI.ids k
          (fun he => Or.inl (by simp [Store.set_def, Ne.symm hne, he]))
          (fun _ hu _ => hu)
          (fun _ _ e2 => absurd e2 hne)
      · simp only [h0, ↓reduceIte]
        exact hcand.keep hI.ids k
          (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · -- 41: br (old == 0) 46
      have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (outHolds hI (by unfold outerP; omega)))
      step_simp hp prog_eq
      split <;> exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · -- 47: xchg on[self] l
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
    · -- 50..53, 56: hold cls[l]+1 -> l ≠ x
      have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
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
    · -- 93, 95, 103, 118, 127, 143, 147, 156
      step_simp hp prog_eq
      exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
        (fun hw _ _ => by simp only [relWin, tranWin] at hw; omega)
    · step_simp hp prog_eq
      exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
        (fun hw _ _ => by simp only [relWin, tranWin] at hw; omega)
    · exact ((hI.cpu k).dead (Or.inl hp)).elim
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
    · -- 256: xchg owner[l] 0
      have hrl := (hI.cpu k).relL (by omega)
      have hown := (hI.cpu k).topOwned (Or.inl (by omega)) (by rw [← hrl.1]; exact hrl.2)
      rw [← hrl.1, hI.ids k] at hown
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => by
          by_cases eb : (s.cpu c).l "x" = (s.cpu k).l "l"
          · right
            rw [eb] at he
            exact ⟨by rw [← he, hown], eb.symm, Or.inl (Or.inl rfl)⟩
          · left; simp [Store.set_def, eb, he])
        (fun _ hu _ => hu)
        (fun hw _ _ => by simp only [relWin, tranWin] at hw; omega)
    · -- 257: load w waiters[l]
      step_simp hp prog_eq
      exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
        (fun _ _ e2 => Or.inl ⟨Or.inl (Or.inr (Or.inl ⟨rfl, by simp [upd_apply, e2, hflg]⟩)), by simp [upd_apply]⟩)
    · -- 258: br (w == 0) 261
      step_simp hp prog_eq
      by_cases hw0 : (s.cpu k).l "w" = 0
      · simp only [hw0, beq_self_eq_true, ↓reduceIte]
        exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
          (fun hw _ _ => by simp only [relWin, tranWin] at hw; omega)
      · simp only [hw0, beq_iff_eq, ↓reduceIte]
        exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
          (fun _ _ _ => Or.inl ⟨Or.inl (Or.inr (Or.inr (by dsimp only; omega))), rfl⟩)
    · -- 274, 276, 277, 278, 279, 282, 305, 350: all hold cls[l]+1 -> l ≠ x
      have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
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
    · -- 305: xchg on[t] 0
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
    · -- 350: xchg inh[ts] t
      have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (relHolds hI (by unfold relP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · -- 405: xchg inh[rl] 0
      step_simp hp prog_eq
      exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
        (fun hw _ _ => by simp only [relWin, tranWin] at hw; omega)

/-- info: 'Concurrency.LendLock2.cinv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cinv_reach
/-- info: 'Concurrency.LendLock2.retire_clean_inh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms retire_clean_inh
/-- info: 'Concurrency.LendLock2.cand_step_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cand_step_pin

end Concurrency.LendLock2
