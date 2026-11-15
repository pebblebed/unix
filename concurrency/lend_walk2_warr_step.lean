-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lend_walk2_warr

/-!
# concurrency/lend_walk2_warr_step.lean

lend_walk2_warr.lean's invariant `Xa` across a step of `prog0`
(`xa_step`) and across `leave` (`xa_leave`), given the other five
invariants of the state before it (`Pre`) and what the caller keeps
of the three parameters (`XH`).

Most instructions keep it for a reason in the program's text: they
write none of the six words the invariant reads, assign no local a
role reads while their CPU is in the role, and leave their CPU in
the roles it was in (`xOK`, `xa_tbl`, `Xa.table`: HACKING.md, "Slow
step theorems"). The rest, `xX`, have a case each (`xa_at_N`), all
but four by lend_walk2_warr.lean's `Xa.frame`:

    44 to 57    the thread's own scan of its counts: the level in
                hand is warranted at each step. 48, the read of
                `lent`, is where the count's equation is used
                (`Cnt`): a count that differs from `back` is a
                turnstile lending, a lender counting, or a walker
                that has lowered the loan and owes the count back
                (the witness); the other terms of the equation are
                the thread's own or a popped thread's, or a waive's,
                and then the thread is tainted (`owed`).
    41, 109,    a turnstile cleared: its own thread's, which is not
    199         in its scan; or a waive's, which taints.
    92, 93,     a turnstile set where it lent to nobody; 93 and 122
    121, 122    make a lender's count the turnstile's words.
    241 to 247  the release's lend, to a thread it has popped.
    98          the lowering: the walker is the witness from 99.
    99, 110,    the counts given back: 99 is the witness's; 110 the
    42, 200,    waive's, to a tainted thread; the others the
    248         thread's own or a popped thread's.
    133 to 157  the witness's way to the raise: it does not leave
                at 139, 151 or 157.
    162         the raise: the loan stands (`Stands`), at the
                walker's level, or at a better one with a walker
                from 99 on (`HopN`).
    33, 217     `on` written: the thread enrols (nothing is in hand
                at 34), or is popped (nothing to show).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.LendWalk2.Base
open Model

variable {n : Nat} {s : Sys n}
variable {F F' : Fin n → Nat → Prop} {T T' : Nat → Prop} {Lv Lv' : Fin n → Nat → Prop}

/-- The five invariants a step of `Xa` uses of the state before. -/
structure Pre (F : Fin n → Nat → Prop) (s : Sys n) : Prop where
  inv : Inv s
  cov : Cov s
  lvl : Lvl s
  cnt : Cnt s
  ts : TS s
  hop : HopN F s

/-- What the caller keeps of the parameters across a step of `k`:
the hop's condition survives and holds of a walker that has not read
its thread's lock; a taint stays but for the thread's own enrolment,
is set by a waive, and is set at an enrolment with a waive's count
owed; no walker becomes live, none is live for a thread just
enrolled, and one at the raise is. -/
structure XH (F F' : Fin n → Nat → Prop) (T T' : Nat → Prop) (Lv Lv' : Fin n → Nat → Prop)
    (s : Sys n) (k : Fin n) : Prop where
  fa : ∀ c o, c ≠ k → F c o → F' c o
  fk : ∀ o, F k o → F' k o
  fn : (s.cpu k).pc ≤ 131 → ∀ o, F' k o
  fo : ∀ c o, c ≠ k → (s.cpu c).pc ≤ 132 → F' c o
  tk : ∀ t, T t → T' t ∨ ((s.cpu k).pc = 33 ∧ t = k.val + 1)
  t109 : (s.cpu k).pc = 109 → T' (s.g "inh" ((s.cpu k).l "x"))
  t33 : (s.cpu k).pc = 33 → ∀ c : Fin n, (s.cpu c).pc = 110 → (s.cpu c).l "i" = k.val + 1 →
    T' (k.val + 1)
  lv : ∀ c o, Lv' c o → Lv c o
  l33 : (s.cpu k).pc = 33 → ∀ c, ¬ Lv' c (k.val + 1)
  l162 : (s.cpu k).pc = 162 → Lv k ((s.cpu k).l "o")

theorem XH.tk' {k : Fin n} (H : XH F F' T T' Lv Lv' s k) (h33 : (s.cpu k).pc ≠ 33) :
    ∀ t, T t → T' t := fun t a => (H.tk t a).elim id (fun b => absurd b.1 h33)

/-! ## The table -/

abbrev wH1 (p : Nat) : Prop := 99 ≤ p ∧ p ≤ 133
abbrev wH2 (p : Nat) : Prop :=
  (134 ≤ p ∧ p ≤ 139) ∨ (142 ≤ p ∧ p ≤ 150) ∨ (156 ≤ p ∧ p ≤ 158) ∨ p = 162
abbrev wE (p : Nat) : Prop := 97 ≤ p ∧ p ≤ 99
abbrev sB (p : Nat) : Prop := 45 ≤ p ∧ p ≤ 55
abbrev sR (p : Nat) : Prop := p = 51 ∨ p = 56
abbrev sQ (p : Nat) : Prop := 58 ≤ p ∧ p ≤ 174

/-- The instruction at `p` keeps the invariant, by its text. -/
def xOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "on" && ins.keepsW "tpri" && ins.keepsW "base" && ins.keepsW "inh" &&
  ins.keepsW "tepri" && ins.keepsW "back" &&
  (ins.nextPcs p).all fun q =>
    decide (jA p → jA q ∧ ins.def? ≠ some "t" ∧ ins.def? ≠ some "p") &&
    decide (wH1 p → wH1 q ∧ ins.def? ≠ some "x" ∧ ins.def? ≠ some "o" ∧ ins.def? ≠ some "p") &&
    decide ((wH2 q ↔ wH2 p) ∧ (wH2 p → ins.def? ≠ some "x" ∧ ins.def? ≠ some "o" ∧
      ins.def? ≠ some "p" ∧ ins.def? ≠ some "l2")) &&
    decide (p ≠ 151 ∧ q ≠ 151 ∧ q ≠ 94 ∧ q ≠ 110 ∧ q ≠ 48 ∧ q ≠ 49 ∧ q ≠ 50 ∧ q ≠ 57) &&
    decide (wE q → wE p ∧ ins.def? ≠ some "p" ∧ ins.def? ≠ some "e") &&
    decide (sB q → sB p ∧ ins.def? ≠ some "b") &&
    decide (sR q → sR p ∧ ins.def? ≠ some "r") &&
    decide (sQ q → sQ p)

/-- What a CPU's step keeps of the roles the invariant reads. -/
structure KeepF (c c' : Cpu) : Prop where
  a : jA c.pc → jA c'.pc ∧ c'.l "t" = c.l "t" ∧ c'.l "p" = c.l "p"
  w : ∀ (on tep : Nat → Nat) b o, HopWit on tep c b o → 99 ≤ c.pc →
    HopWit on tep c' b o ∧ 99 ≤ c'.pc
  r : ∀ (on : Nat → Nat) o, RShape on c' o →
    RShape on c o ∧ c'.l "x" = c.l "x" ∧ c'.l "p" = c.l "p"
  n94 : c'.pc ≠ 94
  n110 : c'.pc ≠ 110
  n48 : c'.pc ≠ 48
  e : (97 ≤ c'.pc ∧ c'.pc ≤ 99) → (97 ≤ c.pc ∧ c.pc ≤ 99) ∧ c'.l "p" = c.l "p" ∧ c'.l "e" = c.l "e"
  b : (45 ≤ c'.pc ∧ c'.pc ≤ 55) → (45 ≤ c.pc ∧ c.pc ≤ 55) ∧ c'.l "b" = c.l "b"
  wn : ∀ tp q, wants c' tp q → wants c tp q

/-- An instruction that passes keeps them. -/
theorem x_of_ok {g : Store} {c : Cpu} {v : Nat} {ins : Instr} (h : xOK c.pc ins = true) :
    KeepF c (execInstr g c v ins).2 := by
  simp only [xOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hA, hH1⟩, hH2⟩, hN⟩, hE⟩, hB⟩, hR⟩, hQ⟩ := h.2 _ (Wait.exec_pc_mem g c v ins)
  have hl : ∀ y, ins.def? ≠ some y → (execInstr g c v ins).2.l y = c.l y :=
    fun y hy => Wait.exec_keeps g c v hy
  refine ⟨fun a => ?_, fun on tep b o w p99 => ?_, fun on o r => ?_, hN.2.2.1, hN.2.2.2.1,
    hN.2.2.2.2.1, fun a => ?_, fun a => ?_, fun tp q a => ?_⟩
  · obtain ⟨x1, x2, x3⟩ := hA a
    exact ⟨x1, hl _ x2, hl _ x3⟩
  · obtain ⟨w1, w2, w3, w4⟩ := w
    rcases w4 with d | d | d
    · obtain ⟨x1, x2, x3, x4⟩ := hH1 ⟨p99, d.2⟩
      exact ⟨⟨by rw [hl _ x2]; exact w1, by rw [hl _ x3]; exact w2, by rw [hl _ x4]; exact w3,
        Or.inl ⟨by omega, x1.2⟩⟩, x1.1⟩
    · obtain ⟨x2, x3, x4, x5⟩ := hH2.2 d.1
      have x1 := hH2.1.2 d.1
      exact ⟨⟨by rw [hl _ x2]; exact w1, by rw [hl _ x3]; exact w2, by rw [hl _ x4]; exact w3,
        Or.inr (Or.inl ⟨x1, by rw [hl _ x5]; exact d.2⟩)⟩, by omega⟩
    · exact absurd d.1 hN.1
  · obtain ⟨r1, r2, r3⟩ := r
    have d : wH2 (execInstr g c v ins).2.pc := by
      rcases r3 with d | d | d | d | d
      · exact Or.inl d
      · exact Or.inr (Or.inl d)
      · exact Or.inr (Or.inr (Or.inl d))
      · exact Or.inr (Or.inr (Or.inr d))
      · exact absurd d.1 hN.2.1
    have d0 := hH2.1.1 d
    obtain ⟨x2, x3, x4, x5⟩ := hH2.2 d0
    rw [hl _ x3] at r1
    rw [hl _ x5] at r2
    refine ⟨⟨r1, r2, ?_⟩, hl _ x2, hl _ x4⟩
    rcases d0 with d | d | d | d
    · exact Or.inl d
    · exact Or.inr (Or.inl d)
    · exact Or.inr (Or.inr (Or.inl d))
    · exact Or.inr (Or.inr (Or.inr (Or.inl d)))
  · obtain ⟨x1, x2, x3⟩ := hE a
    exact ⟨x1, hl _ x2, hl _ x3⟩
  · obtain ⟨x1, x2⟩ := hB a
    exact ⟨x1, hl _ x2⟩
  · unfold wants at a ⊢
    rcases a with a | a | a | a | a
    · exact absurd a.1 hN.2.2.2.2.2.1
    · exact absurd a.1 hN.2.2.2.2.2.2.1
    · obtain ⟨x1, x2⟩ := hR a.1
      exact Or.inr (Or.inr (Or.inl ⟨x1, by rw [← hl _ x2]; exact a.2⟩))
    · exact absurd a.1 hN.2.2.2.2.2.2.2
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(hQ ⟨a.1, a.2.1⟩).1, (hQ ⟨a.1, a.2.1⟩).2, a.2.2⟩)))

/-- The pcs that fail the check: the writers of the six words, the
thread's scan where a level comes to hand, the walker's steps into
and out of a role, and two jumps no CPU reaches. -/
def xX : List Nat :=
  [2, 33, 41, 42, 44, 47, 48, 49, 50, 55, 56, 57, 92, 93, 96, 98, 99, 109, 110, 121, 122, 127,
   128, 133, 139, 141, 150, 151, 155, 157, 162, 174, 199, 200, 217, 241, 242, 247, 248]

set_option maxRecDepth 100000 in
/-- Every other instruction passes: the program's text, read by the
kernel. -/
theorem xa_tbl : allPcs prog0 259 (fun p => xX.contains p) xOK = true := by
  rw [prog0_eq]; decide +kernel

/-- **The frame by the table.** A step at a pc outside `xX` keeps
the invariant. -/
theorem Xa.table (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hlt : (s.cpu k).pc < 259) (hx : xX.contains (s.cpu k).pc = false) :
    Xa F' T' Lv' (step prog0 s k v) := by
  obtain ⟨ins, hi, hk⟩ := allPcs_get xa_tbl hlt hx
  have kf := x_of_ok (g := s.g) (v := v) hk
  simp only [xOK, Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨hpl, w1⟩, w2⟩, w3⟩, w4⟩, w5⟩, w6⟩, -⟩ := hk
  have h33 : (s.cpu k).pc ≠ 33 := fun e => by rw [e] at hx; exact absurd hx (by decide)
  have hTk := H.tk' h33
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have e1 := exec_keepsW w1 s.g (s.cpu k) v
  have e2 := exec_keepsW w2 s.g (s.cpu k) v
  have e3 := exec_keepsW w3 s.g (s.cpu k) v
  have e4 := exec_keepsW w4 s.g (s.cpu k) v
  have e5 := exec_keepsW w5 s.g (s.cpu k) v
  have e6 := exec_keepsW w6 s.g (s.cpu k) v
  rw [step_plain hi hpl]
  refine h.frame k _ _ H.fa hTk H.lv e1 (fun w _ => by rw [e2]) (fun w _ => by rw [e3])
    (fun j b _ _ hi _ => ⟨by rw [e4]; exact hi, by rw [e5]⟩) (fun w _ _ _ _ => Or.inl (by rw [e6]))
    (fun a => ?_) (fun a => absurd a kf.n110) (fun a => absurd a kf.n94)
    (fun j _ _ _ r => Or.inl (kf.r _ _ r)) (fun w q _ _ a t p => ?_)
    (fun w b q _ _ _ _ _ wt f p99 => ?_) (fun hw hTw => ?_)
  · obtain ⟨x1, x2, x3⟩ := kf.e a
    rw [x2, x3]; exact h.pe k x1
  · obtain ⟨x1, x2, x3⟩ := kf.a a
    exact Or.inl ⟨x1, by rw [x2]; exact t, by rw [x3]; exact p⟩
  · obtain ⟨x1, x2⟩ := kf.w _ _ _ _ wt p99
    exact ⟨x1, H.fk _ f, x2⟩
  · have old := h.ex k hw (hT' _ hTw)
    refine old.move _ (fun hp => ?_) (fun hp => ?_) (fun q hp _ => ?_) (fun q hq => ?_)
      (fun q hq a => ?_)
    · replace hp : 45 ≤ (upd s.cpu k (execInstr s.g (s.cpu k) v ins).2 k).pc ∧
          (upd s.cpu k (execInstr s.g (s.cpu k) v ins).2 k).pc ≤ 55 := hp
      rw [upd_same] at hp
      obtain ⟨x1, x2⟩ := kf.b hp
      exact ⟨x1, by show (upd s.cpu k (execInstr s.g (s.cpu k) v ins).2 k).l "b" = _
                    rw [upd_same]; exact x2,
        by show (execInstr s.g (s.cpu k) v ins).1 "base" (k.val + 1) = _; rw [e3]⟩
    · replace hp : (upd s.cpu k (execInstr s.g (s.cpu k) v ins).2 k).pc = 48 := hp
      rw [upd_same] at hp
      exact absurd hp kf.n48
    · exact absurd hp (fun e => by rw [e] at hx; exact absurd hx (by decide))
    · replace hq : wants (upd s.cpu k (execInstr s.g (s.cpu k) v ins).2 k)
          ((execInstr s.g (s.cpu k) v ins).1 "tpri" (k.val + 1)) q := hq
      rw [upd_same, e2] at hq
      exact kf.wn _ _ hq
    · refine a.keep k _ _ (by rw [e3]) (fun b bi => ⟨by rw [e4]; exact bi, by rw [e5]⟩)
        (by rw [e1]) H.fa (fun x t p => ?_) (fun b _ _ wt f p99 => ?_)
      · obtain ⟨x1, x2, x3⟩ := kf.a x
        exact Or.inl ⟨x1, by rw [x2]; exact t, by rw [x3]; exact p⟩
      · obtain ⟨x1, x2⟩ := kf.w _ _ _ _ wt p99
        exact ⟨x1, H.fk _ f, x2⟩

/-! ## The cases: helpers -/

/-- A warrant across a step of a CPU that is in no lender's role and
writes none of the words a warrant reads. -/
theorem Warr.quiet {t q : Nat} (a : Warr F s t q) (k : Fin n) (c' : Cpu) (g' : Store)
    (hb : g' "base" = s.g "base") (hi : g' "inh" = s.g "inh") (ht : g' "tepri" = s.g "tepri")
    (ho : g' "on" = s.g "on") (hFa : ∀ c o, c ≠ k → F c o → F' c o)
    (hA : ¬ jA (s.cpu k).pc) (h99 : (s.cpu k).pc < 99) :
    Warr F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } t q :=
  a.keep k c' g' (by rw [hb]) (fun b bi => ⟨by rw [hi]; exact bi, by rw [ht]⟩) (by rw [ho]) hFa
    (fun x => absurd x hA) (fun b _ _ _ _ p99 => by omega)

theorem lockSum_pos (g : Store) (t p : Nat) :
    ∀ N, lockSum g t p N ≠ 0 → ∃ b, 1 ≤ b ∧ b ≤ N ∧ g "inh" b = t ∧ g "tepri" b = p
  | 0 => fun h => absurd rfl h
  | N + 1 => fun h => by
    simp only [lockSum] at h
    by_cases e : lk g t p (N + 1) = 0
    · obtain ⟨b, b1, b2, b3⟩ := lockSum_pos g t p N (by omega)
      exact ⟨b, b1, by omega, b3⟩
    · refine ⟨N + 1, by omega, Nat.le_refl _, ?_⟩
      unfold lk at e
      split at e
      · rename_i x; exact ⟨x.1.symm, x.2.symm⟩
      · exact absurd rfl e

theorem cpuSum_pos {cpu : Fin n → Cpu} {f : Cpu → Nat} (h : cpuSum cpu f ≠ 0) :
    ∃ c, f (cpu c) ≠ 0 :=
  Classical.byContradiction fun hn =>
    h (cpuSum_eq_zero fun c => Classical.byContradiction fun e => hn ⟨c, e⟩)

/-- A thread with its `on` word set is a thread. -/
theorem on_thread (hI : Inv s) {o : Nat} (h : s.g "on" o ≠ 0) : ∃ j : Fin n, j.val + 1 = o := by
  have h1 : ¬ (o = 0 ∨ n < o) := fun e => h (hI.onDead o e)
  exact ⟨⟨o - 1, by omega⟩, by show o - 1 + 1 = o; omega⟩

set_option hygiene false in
/-- The stepping CPU's own clauses, where its new pc has none. -/
macro "x_vac" : tactic => `(tactic| (
  intro _ _
  refine ⟨?_, ?_, ?_⟩ <;> simp [wants, upd_same]))

set_option hygiene false in
/-- The discharges of `Xa.frame` that say nothing at this pc. -/
macro "x_on" : tactic => `(tactic| (first | rfl | (funext y; simp [Store.set_def])))
macro "x_tp" : tactic => `(tactic| (intro w _; first | rfl | simp [Store.set_def]))
macro "x_base" : tactic => `(tactic| (intro w _; first | rfl | simp [Store.set_def]))
macro "x_inh" : tactic => `(tactic| (
  intro j b _ _ hi _
  exact ⟨by first | exact hi | simpa [Store.set_def] using hi, by first | rfl | simp [Store.set_def]⟩))
macro "x_bk" : tactic => `(tactic| (
  intro w _ _ _ _; exact Or.inl (by first | rfl | simp [Store.set_def])))
macro "x_no" : tactic => `(tactic| simp)
macro "x_r" : tactic => `(tactic| (
  intro j _ _ _ r
  first | (have := r.pc; simp at this; done) | (simp [RShape] at r; done)))
set_option hygiene false in
macro "x_a" : tactic => `(tactic| (intro w q _ _ a; exact absurd a (by rw [hp]; decide)))
set_option hygiene false in
macro "x_w" : tactic => `(tactic| (
  intro w b q _ _ _ _ _ wt _ p99
  first | omega | (have := wt.win; unfold hopWin at this; omega)))

/-! ## The thread's own scan -/

set_option maxRecDepth 100000 in
theorem xa_at_2 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 2) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hid := P.inv.ids k
  have hself := hik.self (by omega)
  have hon0 : s.g "on" (k.val + 1) = 0 := Classical.byContradiction fun hne => by
    have := (hik.asleepAbove (by rw [hid]; exact hne)).1
    unfold blocking at this; omega
  step_simp hp prog0_eq
  refine h.frame k _ _ H.fa (H.tk' (by omega)) H.lv (by x_on) (by x_tp) (fun w hw => ?_) (by x_inh)
    (by x_bk) (by x_no) (by x_no) (by x_no) (by x_r) (by x_a) (by x_w) (fun hw _ => absurd hon0 hw)
  have hne : w.val ≠ k.val := fun e => hw (by rw [e]; exact hon0)
  simp [Store.set_def, hself, hid, hne]

set_option maxRecDepth 100000 in
theorem xa_at_44 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 44) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hid := P.inv.ids k
  have hself := hik.self (by omega)
  step_simp hp prog0_eq
  refine h.frame k _ _ H.fa (H.tk' (by omega)) H.lv (by x_on) (by x_tp) (by x_base) (by x_inh)
    (by x_bk) (by x_no) (by x_no) (by x_no) (by x_r) (by x_a) (by x_w) (fun _ _ => ?_)
  refine ⟨?_, ?_, ?_⟩ <;> simp [wants, upd_same, upd_apply, hself, hid]

set_option maxRecDepth 100000 in
theorem xa_at_47 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 47) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hid := P.inv.ids k
  have hself := hik.self (by omega)
  have hts := P.ts k (by omega) (by omega)
  have hTk := H.tk' (s := s) (k := k) (by omega)
  step_simp hp prog0_eq
  refine h.frame k _ _ H.fa hTk H.lv (by x_on) (by x_tp) (by x_base) (by x_inh)
    (by x_bk) (by x_no) (by x_no) (by x_no) (by x_r) (by x_a) (by x_w) (fun hw hTw => ?_)
  have old := h.ex k hw (fun a => hTw (hTk _ a))
  have hb := old.bs (by omega)
  refine ⟨?_, ?_, ?_⟩
  · simp [upd_same, upd_apply]; exact hb
  · simp [upd_same, upd_apply, hts, hself, hid]
  · simp [wants, upd_same]

set_option maxRecDepth 100000 in
theorem xa_at_48 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 48) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hid := P.inv.ids k
  have hself := hik.self (by omega)
  have hts := P.ts k (by omega) (by omega)
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hqb := (P.cnt.cpu k).qB (by omega)
  have hbb := (P.cnt.cpu k).bB (by omega)
  step_simp hp prog0_eq
  refine h.frame k _ _ H.fa hTk H.lv (by x_on) (by x_tp) (by x_base) (by x_inh)
    (by x_bk) (by x_no) (by x_no) (by x_no) (by x_r) (by x_a) (by x_w) (fun hw hTw => ?_)
  have hT : ¬ T (k.val + 1) := fun a => hTw (hTk _ a)
  have old := h.ex k hw hT
  have hb := old.bs (by omega)
  refine ⟨?_, ?_, fun q hq => ?_⟩
  · simp [upd_same, upd_apply]; exact hb
  · simp [upd_same]
  · have hq' : (s.cpu k).l "bk" ≠ s.g "lent" ((k.val + 1) * 4 + (s.cpu k).l "q") ∧
        q = (s.cpu k).l "q" := by
      simpa [wants, upd_same, upd_apply, hts, hself, hid] using hq
    obtain ⟨hne, hqe⟩ := hq'
    rw [hqe]
    rcases old.bk hp with hbk | hbk
    · -- the count differs from `back`: someone holds it
      have hc := P.cnt.cnt (k.val + 1) ((s.cpu k).l "q") (by omega) (by omega)
      rw [← hbk] at hc
      by_cases hls : lockSum s.g (k.val + 1) ((s.cpu k).l "q") NLOCKS = 0
      · have hcs : cpuSum s.cpu (J (k.val + 1) ((s.cpu k).l "q")) ≠ 0 := by omega
        obtain ⟨c, hJ⟩ := cpuSum_pos hcs
        have hck : c ≠ k := fun e => by
          rw [e] at hJ; simp [J, hp] at hJ
        unfold J at hJ
        split at hJ
        · rename_i hJ'
          rcases hJ' with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
          · refine Or.inr (Or.inl ⟨c, ?_, ?_, ?_⟩)
            · show jA (upd s.cpu k _ c).pc
              rw [upd_ne _ _ _ _ hck]; exact a1
            · show (upd s.cpu k _ c).l "t" = _
              rw [upd_ne _ _ _ _ hck]; exact a2.symm
            · show (upd s.cpu k _ c).l "p" = _
              rw [upd_ne _ _ _ _ hck]; exact a3.symm
          · have hic := P.inv.cpu c
            have hcc := P.cov.cpu c
            have hidc := P.inv.ids c
            rcases a1 with a1 | a1 | a1 | a1
            · exfalso
              have e1 := hcc.tSelf (Or.inl ⟨by omega, by omega⟩)
              have e2 := hic.self (by omega)
              exact hck (Fin.ext (by omega))
            · -- a walker has lowered the loan and owes the count back
              have hx : 1 ≤ (s.cpu c).l "x" ∧ (s.cpu c).l "x" ≤ NLOCKS := by
                have a := hic.xAbove (by omega); have b := hic.lRange (by omega) (by omega); omega
              have hmine := hcc.mine (by omega)
              have hto := hcc.tO (Or.inl ⟨by omega, by omega⟩)
              have hte := hcc.tepEq (Or.inr (Or.inl a1))
              have hpe := h.pe c (by omega)
              refine Or.inr (Or.inr ⟨(s.cpu c).l "x", c, hx.1, hx.2, by show s.g "inh" _ = _; omega,
                by show s.g "tepri" _ < _; omega, ?_, H.fo c _ hck (by omega), ?_⟩)
              · show HopWit (s.g "on") (s.g "tepri") (upd s.cpu k _ c) _ _
                rw [upd_ne _ _ _ _ hck]
                exact ⟨rfl, by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
              · show 99 ≤ (upd s.cpu k _ c).pc
                rw [upd_ne _ _ _ _ hck]; omega
            · exfalso
              have e1 := hcc.tSelf (Or.inr ⟨by omega, by omega⟩)
              have e2 := hic.self (by omega)
              exact hck (Fin.ext (by omega))
            · exfalso
              have e1 := hcc.tWk ⟨by omega, by omega⟩
              obtain ⟨_, _, _, _, _, e0, _⟩ := P.inv.popped c (by omega) (by omega)
              rw [← e1, ← a2] at e0; exact hw e0
          · exact absurd (h.owed c k a1 a2.symm hw) hT
        · exact absurd rfl hJ
      · obtain ⟨b, b1, b2, b3, b4⟩ := lockSum_pos _ _ _ _ hls
        exact Or.inl (Or.inr ⟨b, b1, b2, b3, b4⟩)
    · exact Or.inr (Or.inr (hbk.keep k _ _ (fun b bi => ⟨bi, rfl⟩) rfl H.fa
        (fun b _ _ _ _ p99 => by omega)))

set_option maxRecDepth 100000 in
theorem xa_at_49 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 49) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  step_simp hp prog0_eq
  split <;> rename_i hc
  · refine h.frame k _ _ H.fa hTk H.lv (by x_on) (by x_tp) (by x_base) (by x_inh)
      (by x_bk) (by x_no) (by x_no) (by x_no) (by x_r) (by x_a) (by x_w) (fun hw hTw => ?_)
    have old := h.ex k hw (hT' _ hTw)
    have hb := old.bs (by omega)
    have hne : (s.cpu k).l "bk" ≠ (s.cpu k).l "ln" := by simpa using hc
    have hwq := old.warr ((s.cpu k).l "q") (Or.inl ⟨hp, hne, rfl⟩)
    refine ⟨fun _ => by simpa [upd_same] using hb, by simp [upd_same], fun q hq => ?_⟩
    have hq' : q = (s.cpu k).l "q" := by simpa [wants, upd_same] using hq
    rw [hq']
    exact hwq.quiet k _ _ rfl rfl rfl rfl H.fa (by rw [hp]; decide) (by omega)
  · refine h.frame k _ _ H.fa hTk H.lv (by x_on) (by x_tp) (by x_base) (by x_inh)
      (by x_bk) (by x_no) (by x_no) (by x_no) (by x_r) (by x_a) (by x_w) (fun hw hTw => ?_)
    have old := h.ex k hw (hT' _ hTw)
    have hb := old.bs (by omega)
    exact ⟨fun _ => by simpa [upd_same] using hb, by simp [upd_same], by simp [wants, upd_same]⟩

set_option maxRecDepth 100000 in
theorem xa_at_50 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 50) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  step_simp hp prog0_eq
  refine h.frame k _ _ H.fa hTk H.lv (by x_on) (by x_tp) (by x_base) (by x_inh)
    (by x_bk) (by x_no) (by x_no) (by x_no) (by x_r) (by x_a) (by x_w) (fun hw hTw => ?_)
  have old := h.ex k hw (hT' _ hTw)
  have hb := old.bs (by omega)
  have hwq := old.warr ((s.cpu k).l "q") (Or.inr (Or.inl ⟨hp, rfl⟩))
  refine ⟨fun _ => by simpa [upd_same, upd_apply] using hb, by simp [upd_same], fun q hq => ?_⟩
  have hq' : q = (s.cpu k).l "q" := by simpa [wants, upd_same, upd_apply] using hq
  rw [hq']
  exact hwq.quiet k _ _ rfl rfl rfl rfl H.fa (by rw [hp]; decide) (by omega)

set_option maxRecDepth 100000 in
theorem xa_at_55 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 55) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  step_simp hp prog0_eq
  refine h.frame k _ _ H.fa hTk H.lv (by x_on) (by x_tp) (by x_base) (by x_inh)
    (by x_bk) (by x_no) (by x_no) (by x_no) (by x_r) (by x_a) (by x_w) (fun hw hTw => ?_)
  have old := h.ex k hw (hT' _ hTw)
  have hb := old.bs (by omega)
  refine ⟨by simp [upd_same], by simp [upd_same], fun q hq => ?_⟩
  have hq' : q = (s.cpu k).l "b" := by simpa [wants, upd_same, upd_apply] using hq
  rw [hq', hb]
  exact Or.inl (Or.inl rfl)

set_option maxRecDepth 100000 in
theorem xa_at_56 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 56) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  step_simp hp prog0_eq
  refine h.frame k _ _ H.fa hTk H.lv (by x_on) (by x_tp) (by x_base) (by x_inh)
    (by x_bk) (by x_no) (by x_no) (by x_no) (by x_r) (by x_a) (by x_w) (fun hw hTw => ?_)
  have old := h.ex k hw (hT' _ hTw)
  have hwq := old.warr ((s.cpu k).l "r") (Or.inr (Or.inr (Or.inl ⟨Or.inr hp, rfl⟩)))
  refine ⟨by simp [upd_same], by simp [upd_same], fun q hq => ?_⟩
  have hq' : q = (s.cpu k).l "r" := by simpa [wants, upd_same, upd_apply] using hq
  rw [hq']
  exact hwq.quiet k _ _ rfl rfl rfl rfl H.fa (by rw [hp]; decide) (by omega)

set_option maxRecDepth 100000 in
theorem xa_at_57 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 57) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have hself := hik.self (by omega)
  step_simp hp prog0_eq
  refine h.frame k _ _ H.fa hTk H.lv (by x_on) (fun w hw => ?_) (by x_base) (by x_inh)
    (by x_bk) (by x_no) (by x_no) (by x_no) (by x_r) (by x_a) (by x_w) (fun hw hTw => ?_)
  · have hne : w.val ≠ k.val := fun e => hw (Fin.ext e)
    simp [Store.set_def, hself, hid, hne]
  · have old := h.ex k hw (hT' _ hTw)
    have hwq := old.warr ((s.cpu k).l "p") (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, rfl⟩))))
    refine ⟨by simp [upd_same], by simp [upd_same], fun q hq => ?_⟩
    have hq' : q = (s.cpu k).l "p" := by simpa [wants, upd_same, Store.set_def, hself, hid] using hq
    rw [hq']
    exact hwq.quiet k _ _ (by x_on) (by x_on) (by x_on) (by x_on) H.fa (by rw [hp]; decide) (by omega)

set_option maxRecDepth 100000 in
theorem xa_at_41 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 41) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have hts := hck.tsL (Or.inl ⟨by omega, by omega⟩)
  have hself := hik.self (by omega)
  have hi1 := hck.iG (Or.inr (Or.inr (Or.inl hp)))
  have hi2 := hck.iMine (Or.inr (Or.inl hp))
  have hi3 := hck.tSelf (Or.inl ⟨by omega, by omega⟩)
  step_simp hp prog0_eq
  refine h.frame k _ _ H.fa hTk H.lv (by x_on) (by x_tp) (by x_base) (fun j b hon hT hi hx => ?_)
    (by x_bk) (by x_no) (by x_no) (by x_no) (by x_r) (by x_a) (by x_w) (by x_vac)
  by_cases hb : b = (s.cpu k).l "l"
  · exfalso
    have hjk : j = k := Fin.ext (by rw [hb] at hi; omega)
    rcases hx with hx | ⟨c, r, ex⟩
    · exact hx hjk
    · rw [hjk] at r hon
      have hl := (hik.asleepAbove (by rw [hid]; exact hon)).2
      rw [hid] at hl
      have h2 := (P.inv.cpu c).l2Above (by have := r.pc; omega)
      have r2 := r.2.1
      omega
  · exact ⟨by simpa [Store.set_def, hts, hb] using hi, by simp [Store.set_def]⟩

set_option maxRecDepth 100000 in
theorem xa_at_42 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 42) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have hself := hik.self (by omega)
  have hi3 := hck.tSelf (Or.inl ⟨by omega, by omega⟩)
  have heB := (P.cnt.cpu k).eB (by omega)
  step_simp hp prog0_eq
  refine h.frame k _ _ H.fa hTk H.lv (by x_on) (by x_tp) (by x_base) (by x_inh)
    (fun w hwk _ _ hw48 => Or.inl ?_) (by x_no) (by x_no) (by x_no) (by x_r) (by x_a) (by x_w) (by x_vac)
  · have hqb := (P.cnt.cpu w).qB (by omega)
    have hbb := (P.cnt.cpu w).bB (by omega)
    have hne : w.val ≠ k.val := fun e => hwk (Fin.ext e)
    have hidx : (w.val + 1) * 4 + (s.cpu w).l "q" ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "e" := by omega
    simp [Store.set_def, hidx]

set_option maxRecDepth 100000 in
theorem xa_at_200 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 200) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have hself := hik.self (by omega)
  have hi3 := hck.tSelf (Or.inr ⟨by omega, by omega⟩)
  have heB := (P.cnt.cpu k).eB (by omega)
  step_simp hp prog0_eq
  refine h.frame k _ _ H.fa hTk H.lv (by x_on) (by x_tp) (by x_base) (by x_inh)
    (fun w hwk _ _ hw48 => Or.inl ?_) (by x_no) (by x_no) (by x_no) (by x_r) (by x_a) (by x_w) (fun hw _ => ?_)
  · have hqb := (P.cnt.cpu w).qB (by omega)
    have hbb := (P.cnt.cpu w).bB (by omega)
    have hne : w.val ≠ k.val := fun e => hwk (Fin.ext e)
    have hidx : (w.val + 1) * 4 + (s.cpu w).l "q" ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "e" := by omega
    simp [Store.set_def, hidx]
  · have := (hik.asleepAbove (by rw [hid]; exact hw)).1
    unfold blocking at this; omega

set_option maxRecDepth 100000 in
theorem xa_at_199 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 199) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have hts := hck.tsL (Or.inr ⟨by omega, by omega⟩)
  have hself := hik.self (by omega)
  have hi1 := hck.iG (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp)))))
  have hi2 := hck.iMine (Or.inr (Or.inr (Or.inr hp)))
  have hi3 := hck.tSelf (Or.inr ⟨by omega, by omega⟩)
  have hoff : s.g "on" (k.val + 1) = 0 := Classical.byContradiction fun hne => by
    have := (hik.asleepAbove (by rw [hid]; exact hne)).1
    unfold blocking at this; omega
  step_simp hp prog0_eq
  refine h.frame k _ _ H.fa hTk H.lv (by x_on) (by x_tp) (by x_base) (fun j b hon hT hi hx => ?_)
    (by x_bk) (by x_no) (by x_no) (by x_no) (by x_r) (by x_a) (by x_w) (fun hw _ => absurd hoff hw)
  by_cases hb : b = (s.cpu k).l "l"
  · exfalso
    have hjk : j = k := Fin.ext (by rw [hb] at hi; omega)
    rw [hjk] at hon; exact hon hoff
  · exact ⟨by simpa [Store.set_def, hts, hb] using hi, by simp [Store.set_def]⟩

set_option maxRecDepth 100000 in
theorem xa_at_174 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 174) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have hself := hik.self (by omega)
  have hw0 : s.g "on" (k.val + 1) = 0 := by have := hik.woke (by omega); rwa [hid] at this
  step_simp hp prog0_eq
  refine h.frame k _ _ H.fa hTk H.lv ?_ (by x_tp) (by x_base) (by x_inh)
    (by x_bk) (by x_no) (by x_no) (by x_no) (by x_r) (by x_a) (by x_w) (fun hw _ => absurd hw0 hw)
  funext w
  by_cases e : w = k.val + 1 <;> simp [Store.set_def, hself, hid, e, hw0]

set_option hygiene false in
/-- A walker at 99 to 132 stays the witness it was. -/
macro "x_w1" : tactic => `(tactic| (
  intro w b q _ _ _ _ _ wt f _
  obtain ⟨w1, w2, w3, w4⟩ := wt
  exact ⟨⟨by simpa [upd_apply] using w1, by simpa [upd_apply] using w2, by simpa [upd_apply] using w3,
    Or.inl ⟨by simp, by simp⟩⟩, H.fk _ f, by simp⟩))

/-! ## The lenders -/

set_option maxRecDepth 100000 in
theorem xa_at_92 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 92) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have hts := hck.tsX (by omega)
  have h0 := hck.none (by omega)
  step_simp hp prog0_eq
  refine h.frameQ k _ _ (by omega) (by simp) H.fa hTk H.lv (by x_on) (fun w => by simp [Store.set_def]) (by x_base)
    (fun j b _ _ hi => ?_) (by x_bk) (by x_no) (by x_no) (by x_no) (by x_r)
    (fun w q _ _ _ t p => ?_) (by x_w)
  · have hb : b ≠ (s.cpu k).l "x" := fun e => by rw [e, h0] at hi; omega
    exact ⟨by simpa [Store.set_def] using hi, by simp [Store.set_def, hts, hb]⟩
  · exact Or.inl ⟨by simp [jA], by simpa [upd_apply] using t, by simpa [upd_apply] using p⟩

set_option maxRecDepth 100000 in
theorem xa_at_121 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 121) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have hts := hck.tsX (by omega)
  have h0 := hck.none (by omega)
  step_simp hp prog0_eq
  refine h.frameQ k _ _ (by omega) (by simp) H.fa hTk H.lv (by x_on) (fun w => by simp [Store.set_def]) (by x_base)
    (fun j b _ _ hi => ?_) (by x_bk) (by x_no) (by x_no) (by x_no) (by x_r)
    (fun w q _ _ _ t p => ?_) (fun w b q _ _ _ bi _ wt _ _ => ?_)
  · have hb : b ≠ (s.cpu k).l "x" := fun e => by rw [e, h0] at hi; omega
    exact ⟨by simpa [Store.set_def] using hi, by simp [Store.set_def, hts, hb]⟩
  · exact Or.inl ⟨by simp [jA], by simpa [upd_apply] using t, by simpa [upd_apply] using p⟩
  · have := wt.1
    rw [← this, h0] at bi; omega

set_option maxRecDepth 100000 in
theorem xa_at_93 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 93) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have hts := hck.tsX (by omega)
  have h0 := hck.none (by omega)
  have hte := hck.tepEq (by omega)
  have hto := hck.tO (by omega)
  have hx : 1 ≤ (s.cpu k).l "x" ∧ (s.cpu k).l "x" ≤ NLOCKS := by
    have a := hik.xAbove (by omega); have b := hik.lRange (by omega) (by omega); omega
  step_simp hp prog0_eq
  refine h.frameQ k _ _ (by omega) (by simp) H.fa hTk H.lv (by x_on) (fun w => by simp [Store.set_def]) (by x_base)
    (fun j b _ _ hi => ?_) (by x_bk) (by x_no) (by x_no)
    (fun _ => Or.inr (by simpa [upd_apply] using h0)) (by x_r)
    (fun w q _ _ _ t p => ?_) (by x_w)
  · have hb : b ≠ (s.cpu k).l "x" := fun e => by rw [e, h0] at hi; omega
    exact ⟨by simpa [Store.set_def, hts, hb] using hi, by simp [Store.set_def]⟩
  · exact Or.inr (Or.inr ⟨(s.cpu k).l "x", hx.1, hx.2, by simp [Store.set_def, hts, t],
      by simp [Store.set_def]; omega⟩)

set_option maxRecDepth 100000 in
theorem xa_at_122 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 122) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have hts := hck.tsX (by omega)
  have h0 := hck.none (by omega)
  have hte := hck.tepEq (by omega)
  have hto := hck.tO (by omega)
  have hx : 1 ≤ (s.cpu k).l "x" ∧ (s.cpu k).l "x" ≤ NLOCKS := by
    have a := hik.xAbove (by omega); have b := hik.lRange (by omega) (by omega); omega
  step_simp hp prog0_eq
  refine h.frameQ k _ _ (by omega) (by simp) H.fa hTk H.lv (by x_on) (fun w => by simp [Store.set_def]) (by x_base)
    (fun j b _ _ hi => ?_) (by x_bk) (by x_no) (by x_no)
    (by x_no) (by x_r)
    (fun w q _ _ _ t p => ?_) (fun w b q _ _ _ bi _ wt _ _ => ?_)
  · have hb : b ≠ (s.cpu k).l "x" := fun e => by rw [e, h0] at hi; omega
    exact ⟨by simpa [Store.set_def, hts, hb] using hi, by simp [Store.set_def]⟩
  · exact Or.inr (Or.inr ⟨(s.cpu k).l "x", hx.1, hx.2, by simp [Store.set_def, hts, t],
      by simp [Store.set_def]; omega⟩)
  · have := wt.1
    rw [← this, h0] at bi; omega

set_option maxRecDepth 100000 in
theorem xa_at_96 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 96) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  step_simp hp prog0_eq
  split <;> rename_i hc
  · have hlt : (s.cpu k).l "p" < (s.cpu k).l "e" := of_decide_eq_true hc
    refine h.frameQ k _ _ (by omega) (by simp) H.fa hTk H.lv (by x_on) (fun w => rfl) (by x_base)
      (fun j b _ _ hi => ⟨by first | exact hi | simpa [Store.set_def] using hi, by first | rfl | simp [Store.set_def]⟩) (by x_bk) (fun _ => hlt) (by x_no) (by x_no) (by x_r) (by x_a) (by x_w)
  · refine h.frameQ k _ _ (by omega) (by simp) H.fa hTk H.lv (by x_on) (fun w => rfl) (by x_base)
      (fun j b _ _ hi => ⟨by first | exact hi | simpa [Store.set_def] using hi, by first | rfl | simp [Store.set_def]⟩) (by x_bk) (by x_no) (by x_no) (by x_no) (by x_r) (by x_a) (by x_w)

set_option maxRecDepth 100000 in
theorem xa_at_99 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 99) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have hmine := hck.mine (by omega)
  have hto := hck.tO (by omega)
  have hte := hck.tepEq (by omega)
  have hpe := h.pe k (by omega)
  have heB := (P.cnt.cpu k).eB (by omega)
  have hx : 1 ≤ (s.cpu k).l "x" ∧ (s.cpu k).l "x" ≤ NLOCKS := by
    have a := hik.xAbove (by omega); have b := hik.lRange (by omega) (by omega); omega
  step_simp hp prog0_eq
  refine h.frameQ k _ _ (by omega) (by simp) H.fa hTk H.lv (by x_on) (fun w => by simp [Store.set_def]) (by x_base)
    (fun j b _ _ hi => ⟨by first | exact hi | simpa [Store.set_def] using hi, by first | rfl | simp [Store.set_def]⟩) (fun w hwk hw hTw hw48 => ?_) (by x_no) (by x_no) (by x_no) (by x_r) (by x_a) (by x_w1)
  have hqb := (P.cnt.cpu w).qB (by omega)
  have hbb := (P.cnt.cpu w).bB (by omega)
  by_cases e : (s.cpu k).l "t" = w.val + 1 ∧ (s.cpu k).l "e" = (s.cpu w).l "q"
  · refine Or.inr ⟨(s.cpu k).l "x", k, hx.1, hx.2, ?_, ?_, ?_, H.fn (by omega) _, ?_⟩
    · simp [Store.set_def]; omega
    · simp [Store.set_def]; omega
    · simp only [upd_same]
      exact ⟨by simp [upd_apply], by simp [upd_apply]; omega, by simp [Store.set_def, upd_apply]; omega,
        Or.inl ⟨by simp, by simp⟩⟩
    · simp [upd_same]
  · have hidx : (w.val + 1) * 4 + (s.cpu w).l "q" ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "e" := by omega
    exact Or.inl (by simp [Store.set_def, hidx])

set_option maxRecDepth 100000 in
theorem xa_at_109 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 109) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have hts := hck.tsX (by omega)
  have hi0 := hck.iRd (by omega)
  have hT109 := H.t109 hp
  step_simp hp prog0_eq
  refine h.frameQ k _ _ (by omega) (by simp) H.fa hTk H.lv (by x_on) (fun w => by simp [Store.set_def]) (by x_base)
    (fun j b _ hT hi => ?_) (by x_bk) (by x_no) (fun _ => Or.inr (fun j hj => ?_)) (by x_no) (by x_r)
    (by x_a) (by x_w1)
  · have hb : b ≠ (s.cpu k).l "x" := fun e => hT (by rw [e] at hi; rw [← hi]; exact hT109)
    exact ⟨by simpa [Store.set_def, hts, hb] using hi, by simp [Store.set_def]⟩
  · have e : (s.cpu k).l "i" = j.val + 1 := by simpa [upd_apply] using hj
    rw [← e, hi0]; exact hT109

set_option maxRecDepth 100000 in
theorem xa_at_110 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 110) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have heB := (P.cnt.cpu k).eB (by omega)
  step_simp hp prog0_eq
  refine h.frameQ k _ _ (by omega) (by simp) H.fa hTk H.lv (by x_on) (fun w => by simp [Store.set_def]) (by x_base)
    (fun j b _ _ hi => ⟨by first | exact hi | simpa [Store.set_def] using hi, by first | rfl | simp [Store.set_def]⟩) (fun w hwk hw hTw hw48 => ?_) (by x_no) (by x_no) (by x_no) (by x_r) (by x_a) (by x_w1)
  have hqb := (P.cnt.cpu w).qB (by omega)
  have hbb := (P.cnt.cpu w).bB (by omega)
  by_cases e : (s.cpu k).l "i" = w.val + 1
  · exact absurd (hTk _ (h.owed k w hp e hw)) hTw
  · have hidx : (w.val + 1) * 4 + (s.cpu w).l "q" ≠ (s.cpu k).l "i" * 4 + (s.cpu k).l "e" := by omega
    exact Or.inl (by simp [Store.set_def, hidx])

set_option maxRecDepth 100000 in
theorem xa_at_241 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 241) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have hts := hck.tsL (by omega)
  have h0 := hck.noneR (by omega)
  have hoff : s.g "on" (k.val + 1) = 0 := Classical.byContradiction fun hne => by
    have := (hik.asleepAbove (by rw [hid]; exact hne)).1
    unfold blocking at this; omega
  step_simp hp prog0_eq
  refine h.frame k _ _ H.fa hTk H.lv (by x_on) (by x_tp) (by x_base) (fun j b _ _ hi _ => ?_)
    (by x_bk) (by x_no) (by x_no) (by x_no) (by x_r) (fun w q _ _ _ t p => ?_) (by x_w)
    (fun hw _ => absurd hoff hw)
  · have hb : b ≠ (s.cpu k).l "l" := fun e => by rw [e, h0] at hi; omega
    exact ⟨by simpa [Store.set_def] using hi, by simp [Store.set_def, hts, hb]⟩
  · exact Or.inl ⟨by simp [jA], by simpa [upd_apply] using t, by simpa [upd_apply] using p⟩

set_option maxRecDepth 100000 in
theorem xa_at_242 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 242) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have hts := hck.tsL (by omega)
  have h0 := hck.noneR (by omega)
  have htw := hck.tWk (by omega)
  have hoff : s.g "on" (k.val + 1) = 0 := Classical.byContradiction fun hne => by
    have := (hik.asleepAbove (by rw [hid]; exact hne)).1
    unfold blocking at this; omega
  step_simp hp prog0_eq
  refine h.frame k _ _ H.fa hTk H.lv (by x_on) (by x_tp) (by x_base) (fun j b _ _ hi _ => ?_)
    (by x_bk) (by x_no) (by x_no) (by x_no) (by x_r) (fun w q hw _ _ t _ => ?_) (by x_w)
    (fun hw _ => absurd hoff hw)
  · have hb : b ≠ (s.cpu k).l "l" := fun e => by rw [e, h0] at hi; omega
    exact ⟨by simpa [Store.set_def, hts, hb] using hi, by simp [Store.set_def]⟩
  · exfalso
    obtain ⟨_, _, _, _, _, e0, _⟩ := P.inv.popped k (by omega) (by omega)
    rw [← htw, t] at e0; exact hw e0

set_option maxRecDepth 100000 in
theorem xa_at_247 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 247) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have hts := hck.tsL (by omega)
  have hm := hck.mineR (by omega)
  have htw := hck.tWk (by omega)
  have hoff : s.g "on" (k.val + 1) = 0 := Classical.byContradiction fun hne => by
    have := (hik.asleepAbove (by rw [hid]; exact hne)).1
    unfold blocking at this; omega
  step_simp hp prog0_eq
  refine h.frame k _ _ H.fa hTk H.lv (by x_on) (by x_tp) (by x_base) (fun j b hon _ hi _ => ?_)
    (by x_bk) (by x_no) (by x_no) (by x_no) (by x_r) (fun w q hw _ _ t _ => ?_) (by x_w)
    (fun hw _ => absurd hoff hw)
  · have hb : b ≠ (s.cpu k).l "l" := fun e => by
      rw [e, hm] at hi
      obtain ⟨_, _, _, _, _, e0, _⟩ := P.inv.popped k (by omega) (by omega)
      rw [hi] at e0; exact hon e0
    exact ⟨by simpa [Store.set_def] using hi, by simp [Store.set_def, hts, hb]⟩
  · exfalso
    obtain ⟨_, _, _, _, _, e0, _⟩ := P.inv.popped k (by omega) (by omega)
    rw [← htw, t] at e0; exact hw e0

set_option maxRecDepth 100000 in
theorem xa_at_248 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 248) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have htw := hck.tWk (by omega)
  have heB := (P.cnt.cpu k).eB (by omega)
  have hoff : s.g "on" (k.val + 1) = 0 := Classical.byContradiction fun hne => by
    have := (hik.asleepAbove (by rw [hid]; exact hne)).1
    unfold blocking at this; omega
  step_simp hp prog0_eq
  refine h.frame k _ _ H.fa hTk H.lv (by x_on) (by x_tp) (by x_base) (by x_inh)
    (fun w hwk hw _ hw48 => Or.inl ?_) (by x_no) (by x_no) (by x_no) (by x_r) (by x_a) (by x_w)
    (fun hw _ => absurd hoff hw)
  have hqb := (P.cnt.cpu w).qB (by omega)
  have hbb := (P.cnt.cpu w).bB (by omega)
  have hne : (s.cpu k).l "t" ≠ w.val + 1 := fun e => by
    obtain ⟨_, _, _, _, _, e0, _⟩ := P.inv.popped k (by omega) (by omega)
    rw [← htw, e] at e0; exact hw e0
  have hidx : (w.val + 1) * 4 + (s.cpu w).l "q" ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "e" := by omega
  simp [Store.set_def, hidx]

theorem xa_at_127 (P : Pre F s) (k : Fin n) (hp : (s.cpu k).pc = 127) : False :=
  (P.cov.cpu k).never (Or.inr ⟨by omega, by omega⟩)

theorem xa_at_128 (P : Pre F s) (k : Fin n) (hp : (s.cpu k).pc = 128) : False :=
  (P.cov.cpu k).never (Or.inr ⟨by omega, by omega⟩)

theorem xa_at_141 (P : Pre F s) (k : Fin n) (hp : (s.cpu k).pc = 141) : False := by
  have := (P.inv.cpu k).dead; omega

theorem xa_at_155 (P : Pre F s) (k : Fin n) (hp : (s.cpu k).pc = 155) : False := by
  have := (P.inv.cpu k).dead; omega

/-! ## The witness's way to the raise -/

set_option maxRecDepth 100000 in
theorem xa_at_133 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 133) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have hgood := hck.good (by omega)
  step_simp hp prog0_eq
  refine h.frameQ k _ _ (by omega) (by simp) H.fa hTk H.lv (by x_on) (fun w => rfl) (by x_base)
    (fun j b _ _ hi => ⟨hi, rfl⟩) (by x_bk) (by x_no) (by x_no) (by x_no) (fun j _ _ _ r => Or.inr ?_) (by x_a)
    (fun w b q _ _ _ _ _ wt f _ => ?_)
  · have ho : (s.cpu k).l "o" = j.val + 1 := by simpa [upd_apply] using r.1
    refine ⟨by simp [upd_apply]; omega, by simp [upd_apply]; exact hgood.2, fun c2 hc2 p94 ex => ?_⟩
    have ex' : (s.cpu c2).l "x" = (s.cpu k).l "x" := by simpa [upd_apply] using ex
    exact hc2 (P.inv.chains.one c2 k _ (holds_x ⟨by omega, by omega⟩)
      (by rw [ex']; exact holds_x ⟨by omega, by omega⟩))
  · obtain ⟨w1, w2, w3, w4⟩ := wt
    exact ⟨⟨by simpa [upd_apply] using w1, by simpa [upd_apply] using w2, by simpa [upd_apply] using w3,
      Or.inr (Or.inl ⟨Or.inl ⟨by simp, by simp⟩, by simp [upd_apply, w2]⟩)⟩, H.fk _ f, by simp⟩

set_option maxRecDepth 100000 in
theorem xa_at_139 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 139) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  step_simp hp prog0_eq
  split <;> rename_i hc
  · have h0 : (s.cpu k).l "l2" = 0 := by simpa using hc
    refine h.frameQ k _ _ (by omega) (by simp) H.fa hTk H.lv (by x_on) (fun w => rfl) (by x_base)
      (fun j b _ _ hi => ⟨hi, rfl⟩) (by x_bk) (by x_no) (by x_no) (by x_no) (by x_r) (by x_a)
      (fun w b q hw _ _ _ _ wt f _ => ?_)
    exfalso
    obtain ⟨w1, w2, w3, w4⟩ := wt
    have hl2 : (s.cpu k).l "l2" = s.g "on" (w.val + 1) := by rcases w4 with a | a | a <;> omega
    omega
  · refine h.frameQ k _ _ (by omega) (by simp) H.fa hTk H.lv (by x_on) (fun w => rfl) (by x_base)
      (fun j b _ _ hi => ⟨hi, rfl⟩) (by x_bk) (by x_no) (by x_no) (by x_no)
      (fun j _ _ _ r => Or.inl ⟨⟨r.1, r.2.1, Or.inl ⟨by omega, by omega⟩⟩, rfl, rfl⟩) (by x_a)
      (fun w b q hw _ _ _ _ wt f _ => ?_)
    obtain ⟨w1, w2, w3, w4⟩ := wt
    have hl2 : (s.cpu k).l "l2" = s.g "on" (w.val + 1) := by rcases w4 with a | a | a <;> omega
    exact ⟨⟨w1, w2, w3, Or.inr (Or.inl ⟨Or.inr (Or.inl ⟨by simp, by simp⟩), hl2⟩)⟩, H.fk _ f, by simp⟩

set_option maxRecDepth 100000 in
theorem xa_at_150 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 150) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  step_simp hp prog0_eq
  refine h.frameQ k _ _ (by omega) (by simp) H.fa hTk H.lv (by x_on) (fun w => rfl) (by x_base)
    (fun j b _ _ hi => ⟨hi, rfl⟩) (by x_bk) (by x_no) (by x_no) (by x_no) (fun j _ _ _ r => Or.inl ?_) (by x_a)
    (fun w b q hw _ _ _ _ wt f _ => ?_)
  · obtain ⟨r1, r2, r3⟩ := r
    have r1' : (s.cpu k).l "o" = j.val + 1 := by simpa [upd_apply] using r1
    have r2' : (s.cpu k).l "l2" = s.g "on" (j.val + 1) := by simpa [upd_apply] using r2
    exact ⟨⟨r1', r2', Or.inr (Or.inl ⟨by omega, by omega⟩)⟩, by simp [upd_apply], by simp [upd_apply]⟩
  · obtain ⟨w1, w2, w3, w4⟩ := wt
    have hl2 : (s.cpu k).l "l2" = s.g "on" (w.val + 1) := by rcases w4 with a | a | a <;> omega
    exact ⟨⟨by simpa [upd_apply] using w1, by simpa [upd_apply] using w2, by simpa [upd_apply] using w3,
      Or.inr (Or.inr ⟨by simp, by simpa [upd_apply] using hl2, by simp [upd_apply, w2, hl2]⟩)⟩,
      H.fk _ f, by simp⟩

set_option maxRecDepth 100000 in
theorem xa_at_151 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 151) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  step_simp hp prog0_eq
  split <;> rename_i hc
  · have hm : (s.cpu k).l "m" ≠ (s.cpu k).l "l2" := by simpa using hc
    refine h.frameQ k _ _ (by omega) (by simp) H.fa hTk H.lv (by x_on) (fun w => rfl) (by x_base)
      (fun j b _ _ hi => ⟨hi, rfl⟩) (by x_bk) (by x_no) (by x_no) (by x_no) (by x_r) (by x_a)
      (fun w b q hw _ _ _ _ wt f _ => ?_)
    exfalso
    obtain ⟨_, _, _, w4⟩ := wt
    rcases w4 with a | a | a <;> omega
  · have hm : (s.cpu k).l "m" = (s.cpu k).l "l2" := by simpa using hc
    refine h.frameQ k _ _ (by omega) (by simp) H.fa hTk H.lv (by x_on) (fun w => rfl) (by x_base)
      (fun j b _ _ hi => ⟨hi, rfl⟩) (by x_bk) (by x_no) (by x_no) (by x_no)
      (fun j _ _ _ r => Or.inl ⟨⟨r.1, r.2.1, Or.inr (Or.inr (Or.inr (Or.inr ⟨hp, hm⟩)))⟩, rfl, rfl⟩)
      (by x_a) (fun w b q hw _ _ _ _ wt f _ => ?_)
    obtain ⟨w1, w2, w3, w4⟩ := wt
    have hl2 : (s.cpu k).l "l2" = s.g "on" (w.val + 1) := by rcases w4 with a | a | a <;> omega
    exact ⟨⟨w1, w2, w3, Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inl ⟨by simp, by simp⟩)), hl2⟩)⟩,
      H.fk _ f, by simp⟩

set_option maxRecDepth 100000 in
theorem xa_at_157 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 157) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have hq := hlk.qO (Or.inl hp)
  step_simp hp prog0_eq
  split <;> rename_i hc
  · refine h.frameQ k _ _ (by omega) (by simp) H.fa hTk H.lv (by x_on) (fun w => rfl) (by x_base)
      (fun j b _ _ hi => ⟨hi, rfl⟩) (by x_bk) (by x_no) (by x_no) (by x_no)
      (fun j _ _ _ r => Or.inl ⟨⟨r.1, r.2.1, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩, rfl, rfl⟩)
      (by x_a) (fun w b q hw _ _ _ _ wt f _ => ?_)
    obtain ⟨w1, w2, w3, w4⟩ := wt
    have hl2 : (s.cpu k).l "l2" = s.g "on" (w.val + 1) := by rcases w4 with a | a | a <;> omega
    exact ⟨⟨w1, w2, w3, Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inl ⟨by simp, by simp⟩)), hl2⟩)⟩,
      H.fk _ f, by simp⟩
  · have hqp : ¬ (s.cpu k).l "p" < (s.cpu k).l "q" := fun hlt => hc (decide_eq_true hlt)
    refine h.frameQ k _ _ (by omega) (by simp) H.fa hTk H.lv (by x_on) (fun w => rfl) (by x_base)
      (fun j b _ _ hi => ⟨hi, rfl⟩) (by x_bk) (by x_no) (by x_no) (by x_no) (by x_r) (by x_a)
      (fun w b q hw _ hint bi bt wt f _ => ?_)
    exfalso
    obtain ⟨w1, w2, w3, w4⟩ := wt
    have hl2 : (s.cpu k).l "l2" = s.g "on" (w.val + 1) := by rcases w4 with a | a | a <;> omega
    have hjk := wit_ne P.inv (k := k) (j := w) (by omega) hl2 hw
    have hpast := asleep_past P.inv hjk hw
      (by rw [← hl2]; exact holds_l2 (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    rw [w2] at hq
    unfold wants at hint
    omega

/-- A thread's clauses across a walker's step that keeps the walker
asleep-bound: the walker's own thread like any other. -/
theorem ExOK.stepQ {w : Fin n} (old : ExOK F s w) (k : Fin n) (c' : Cpu) (g' : Store)
    (hq : 58 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 174) (hq' : 58 ≤ c'.pc ∧ c'.pc ≤ 174)
    (hb : g' "base" (w.val + 1) = s.g "base" (w.val + 1))
    (htp : g' "tpri" (w.val + 1) = s.g "tpri" (w.val + 1))
    (hbk : g' "back" = s.g "back")
    (hH : ∀ q, Hopw F s (w.val + 1) q →
      Hopw F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } (w.val + 1) q)
    (hWr : ∀ q, Warr F s (w.val + 1) q →
      Warr F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } (w.val + 1) q) :
    ExOK F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } w := by
  by_cases e : w = k
  · refine old.move _ (fun hp => ?_) (fun hp => ?_) (fun q _ a => hH q a) (fun q hw' => ?_)
      (fun q _ a => hWr q a)
    · replace hp : 45 ≤ (upd s.cpu k c' w).pc ∧ (upd s.cpu k c' w).pc ≤ 55 := hp
      rw [e, upd_same] at hp; omega
    · replace hp : (upd s.cpu k c' w).pc = 48 := hp
      rw [e, upd_same] at hp; omega
    · replace hw' : wants (upd s.cpu k c' w) (g' "tpri" (w.val + 1)) q := hw'
      rw [htp] at hw'
      rw [e, upd_same] at hw'
      rw [e]
      unfold wants at hw' ⊢
      omega
  · exact old.other k c' g' e hb htp (fun _ => Or.inl (by rw [hbk])) (fun q _ a => hH q a)
      (fun q _ a => hWr q a)

set_option maxRecDepth 100000 in
theorem xa_at_98 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 98) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have hts := hck.tsX (by omega)
  have hmine := hck.mine (by omega)
  have hto := hck.tO (by omega)
  have her := hck.eRd (by omega)
  have hpe := h.pe k (by omega)
  have hx : 1 ≤ (s.cpu k).l "x" ∧ (s.cpu k).l "x" ≤ NLOCKS := by
    have a := hik.xAbove (by omega); have b := hik.lRange (by omega) (by omega); omega
  step_simp hp prog0_eq
  refine ⟨fun c => ?_, ?_, ?_, fun w hw hTw => ?_⟩
  · by_cases e : c = k
    · rw [e]; simp only [upd_same]; intro _; simpa [upd_apply] using hpe
    · simp only [upd_ne _ _ _ _ e]; exact h.pe c
  · exact h.owed.wr k _ _ (fun j a => by simpa [Store.set_def] using a) hTk (by x_no)
  · refine h.stands.wr k _ _ H.lv
      (fun j a b _ => ⟨by simpa [Store.set_def] using a, hT' _ b, by simp [Store.set_def]⟩)
      (fun j b _ _ hi _ => ⟨by simpa [Store.set_def] using hi, ?_⟩) (by x_no) (by x_r)
    by_cases hb : b = (s.cpu k).l "x"
    · simp [Store.set_def, hts, hb]; omega
    · simp [Store.set_def, hts, hb]
  · have hw0 : s.g "on" (w.val + 1) ≠ 0 := by simpa [Store.set_def] using hw
    have old := h.ex w hw0 (hT' _ hTw)
    refine old.stepQ k _ _ (by omega) (by simp) (by simp [Store.set_def]) (by simp [Store.set_def])
      (by x_on) (fun q a => ?_) (fun q a => ?_)
    · exact Hopw.lower k _ _ ((s.cpu k).l "x") hx.1 hx.2 (by x_on) (by x_on)
        (fun y hy => by simp [Store.set_def, hts, hy]) (by simp [Store.set_def, hts]; omega) H.fa
        (by omega)
        (fun hi => ⟨⟨by simp [upd_apply], by simp [upd_apply]; omega,
          by simp [Store.set_def, upd_apply, hts], Or.inl ⟨by simp, by simp⟩⟩, H.fn (by omega) _,
          by simp⟩) (Or.inl a)
    · exact Warr.lower k _ _ ((s.cpu k).l "x") hx.1 hx.2 (by x_on) (by x_on) (by x_on)
        (fun y hy => by simp [Store.set_def, hts, hy]) (by simp [Store.set_def, hts]; omega) H.fa
        (by omega)
        (fun hi => ⟨⟨by simp [upd_apply], by simp [upd_apply]; omega,
          by simp [Store.set_def, upd_apply, hts], Or.inl ⟨by simp, by simp⟩⟩, H.fn (by omega) _,
          by simp⟩)
        (fun _ t p => ⟨by omega, by simp [Store.set_def, hts]; omega⟩) a

set_option maxRecDepth 100000 in
theorem xa_at_33 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 33) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hself := hik.self (by omega)
  have hon0 : s.g "on" (k.val + 1) = 0 := Classical.byContradiction fun hne => by
    have := (hik.asleepAbove (by rw [hid]; exact hne)).1
    unfold blocking at this; omega
  have hTo : ∀ j : Fin n, j ≠ k → ¬ T' (j.val + 1) → ¬ T (j.val + 1) := fun j e a x =>
    (H.tk _ x).elim a (fun y => e (Fin.ext (by omega)))
  step_simp hp prog0_eq
  refine ⟨fun c => ?_, ?_, ?_, fun w hw hTw => ?_⟩
  · by_cases e : c = k
    · rw [e]; simp [upd_same]
    · simp only [upd_ne _ _ _ _ e]; exact h.pe c
  · intro c j hp' hi ho
    have hck' : c ≠ k := fun e => by rw [e] at hp'; simp [upd_same] at hp'
    simp [upd_ne _ _ _ _ hck'] at hp' hi
    by_cases e : j = k
    · rw [e]; exact H.t33 hp c hp' (by rw [e] at hi; exact hi)
    · have hne : j.val ≠ k.val := fun e' => e (Fin.ext e')
      have ho' : s.g "on" (j.val + 1) ≠ 0 := by simpa [Store.set_def, hself, hid, hne] using ho
      exact Classical.byContradiction fun a => hTo j e a (h.owed c j hp' hi ho')
  · refine h.stands.wr k _ _ H.lv (fun j a b hc => ?_)
      (fun j b _ _ hi _ => ⟨by simpa [Store.set_def] using hi, by simp [Store.set_def]⟩) (by x_no)
      (by x_r)
    obtain ⟨c, hc⟩ := hc
    by_cases e : j = k
    · rw [e] at hc; exact absurd hc (H.l33 hp c)
    · have hne : j.val ≠ k.val := fun e' => e (Fin.ext e')
      exact ⟨by simpa [Store.set_def, hself, hid, hne] using a, hTo j e b,
        by simp [Store.set_def, hself, hid, hne]⟩
  · by_cases e : w = k
    · rw [e]; refine ⟨?_, ?_, ?_⟩ <;> simp [wants, upd_same]
    · have hne : w.val ≠ k.val := fun e' => e (Fin.ext e')
      have hw0 : s.g "on" (w.val + 1) ≠ 0 := by simpa [Store.set_def, hself, hid, hne] using hw
      have old := h.ex w hw0 (hTo w e hTw)
      refine old.other k _ _ e (by simp [Store.set_def]) (by simp [Store.set_def])
        (fun _ => Or.inl (by simp [Store.set_def])) (fun q _ a => ?_) (fun q _ a => ?_)
      · exact a.keep k _ _ (fun b bi => ⟨by simpa [Store.set_def] using bi, by simp [Store.set_def]⟩)
          (by simp [Store.set_def, hself, hid, hne]) H.fa (fun b _ _ _ _ p99 => by omega)
      · exact a.keep k _ _ (by simp [Store.set_def])
          (fun b bi => ⟨by simpa [Store.set_def] using bi, by simp [Store.set_def]⟩)
          (by simp [Store.set_def, hself, hid, hne]) H.fa (fun x => absurd x (by rw [hp]; decide))
          (fun b _ _ _ _ p99 => by omega)

set_option maxRecDepth 100000 in
theorem xa_at_217 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 217) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have hoff : s.g "on" (k.val + 1) = 0 := Classical.byContradiction fun hne => by
    have := (hik.asleepAbove (by rw [hid]; exact hne)).1
    unfold blocking at this; omega
  step_simp hp prog0_eq
  refine ⟨fun c => ?_, ?_, ?_, fun w hw hTw => ?_⟩
  · by_cases e : c = k
    · rw [e]; simp [upd_same]
    · simp only [upd_ne _ _ _ _ e]; exact h.pe c
  · exact h.owed.wr k _ _ (fun j a => by simp [Store.set_def] at a; exact a.2) hTk (by x_no)
  · refine h.stands.wr k _ _ H.lv (fun j a b _ => ?_)
      (fun j b _ _ hi _ => ⟨by simpa [Store.set_def] using hi, by simp [Store.set_def]⟩) (by x_no)
      (by x_r)
    have a' : ¬ (j.val + 1 = (s.cpu k).l "wk") ∧ ¬ s.g "on" (j.val + 1) = 0 := by
      simpa [Store.set_def] using a
    exact ⟨a'.2, hT' _ b, by simp [Store.set_def, a'.1]⟩
  · have a' : ¬ (w.val + 1 = (s.cpu k).l "wk") ∧ ¬ s.g "on" (w.val + 1) = 0 := by
      simpa [Store.set_def] using hw
    have old := h.ex w a'.2 (hT' _ hTw)
    have e : w ≠ k := fun e => a'.2 (by rw [e]; exact hoff)
    refine old.other k _ _ e (by simp [Store.set_def]) (by simp [Store.set_def])
      (fun _ => Or.inl (by simp [Store.set_def])) (fun q _ a => ?_) (fun q _ a => ?_)
    · exact a.keep k _ _ (fun b bi => ⟨by simpa [Store.set_def] using bi, by simp [Store.set_def]⟩)
        (by simp [Store.set_def, a'.1]) H.fa
        (fun b _ _ wt _ _ => by have := wt.win; unfold hopWin at this; omega)
    · exact a.keep k _ _ (by simp [Store.set_def])
        (fun b bi => ⟨by simpa [Store.set_def] using bi, by simp [Store.set_def]⟩)
        (by simp [Store.set_def, a'.1]) H.fa (fun x => absurd x (by rw [hp]; decide))
        (fun b _ _ wt _ _ => by have := wt.win; unfold hopWin at this; omega)

set_option maxRecDepth 100000 in
theorem xa_at_162 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 162) : Xa F' T' Lv' (step prog0 s k v) := by
  have hik := P.inv.cpu k
  have hck := P.cov.cpu k
  have hlk := P.lvl.cpu k
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have hoo := hlk.oOn (Or.inr (Or.inr hp))
  have hq := hlk.qO (Or.inr (Or.inr hp))
  have hpq := hlk.pLtQ (Or.inr hp)
  have hl2 := hik.l2Pos (by omega)
  have hono : s.g "on" ((s.cpu k).l "o") ≠ 0 := by rw [hoo]; exact hl2
  obtain ⟨j0, hj0⟩ := on_thread P.inv hono
  have hon0 : s.g "on" (j0.val + 1) ≠ 0 := by rw [hj0]; exact hono
  have hjk : j0 ≠ k := wit_ne P.inv (k := k) (j := j0) (by omega) (by rw [hj0]; exact hoo.symm) hon0
  have hpast := asleep_past P.inv hjk hon0
    (by rw [hj0, hoo]; exact holds_l2 (Or.inr (Or.inr (Or.inl hp))))
  have hblk := ((P.inv.cpu j0).asleepAbove (by rw [P.inv.ids j0]; exact hon0)).1
  unfold blocking at hblk
  have hx : 1 ≤ (s.cpu k).l "x" ∧ (s.cpu k).l "x" ≤ NLOCKS := by
    have a := hik.xAbove (by omega); have b := hik.lRange (by omega) (by omega); omega
  have hLk := H.l162 hp
  step_simp hp prog0_eq
  refine ⟨fun c => ?_, ?_, ?_, fun w hw hTw => ?_⟩
  · by_cases e : c = k
    · rw [e]; simp [upd_same]
    · simp only [upd_ne _ _ _ _ e]; exact h.pe c
  · exact h.owed.wr k _ _ (fun j a => by simpa [Store.set_def] using a) hTk (by x_no)
  · exact h.stands.wr k _ _ H.lv
      (fun j a b _ => ⟨by simpa [Store.set_def] using a, hT' _ b, by simp [Store.set_def]⟩)
      (fun j b _ _ hi _ => ⟨by simpa [Store.set_def] using hi, by simp [Store.set_def]⟩) (by x_no)
      (by x_r)
  · have hw0 : s.g "on" (w.val + 1) ≠ 0 := by simpa [Store.set_def] using hw
    have hT := hT' _ hTw
    have old := h.ex w hw0 hT
    by_cases e0 : w = j0
    · -- the thread raised: the loan stands, at the walker's level or with a witness
      rw [e0] at hT ⊢
      have r : RShape (s.g "on") (s.cpu k) (j0.val + 1) :=
        ⟨hj0.symm, by rw [hj0]; exact hoo.symm, Or.inr (Or.inr (Or.inr (Or.inl hp)))⟩
      obtain ⟨s1, s2, s3⟩ := h.stands k j0 hon0 hT (by rw [hj0]; exact hLk) r
      refine ⟨?_, ?_, fun q hq' => ?_⟩
      · simp only [upd_ne _ _ _ _ hjk]; intro a; omega
      · simp only [upd_ne _ _ _ _ hjk]; intro a; omega
      · have hq2 : q = (s.cpu k).l "p" := by
          simp only [upd_ne _ _ _ _ hjk] at hq'
          unfold wants at hq'
          have : (s.g.set "tpri" ((s.cpu k).l "o") ((s.cpu k).l "p")) "tpri" (j0.val + 1) =
              (s.cpu k).l "p" := by simp [Store.set_def, hj0]
          omega
        rw [hq2]
        by_cases et : s.g "tepri" ((s.cpu k).l "x") = (s.cpu k).l "p"
        · exact Or.inl (Or.inr ⟨(s.cpu k).l "x", hx.1, hx.2, by simpa [Store.set_def] using s1,
            by simpa [Store.set_def] using et⟩)
        · rcases P.hop _ j0 s1 hon0 with d | ⟨c2, wN, f⟩
          · exfalso
            have := d.queued ⟨by omega, by omega⟩
            rw [← hj0] at hq
            omega
          · have hc2 : c2 ≠ k := fun e => by rw [e] at wN; have := wN.2.2.1; omega
            have h94 : (s.cpu c2).pc ≠ 94 := fun e => s3 c2 e wN.1
            have h99 : 99 ≤ (s.cpu c2).pc := by obtain ⟨_, _, _, w4⟩ := wN; omega
            refine Or.inr (Or.inr ⟨(s.cpu k).l "x", c2, hx.1, hx.2, by simpa [Store.set_def] using s1,
              by simp [Store.set_def]; omega, ?_, H.fa c2 _ hc2 f, ?_⟩)
            · simp only [upd_ne _ _ _ _ hc2]
              exact wN.wide.congr (by simp [Store.set_def]) (by simp [Store.set_def])
            · simp only [upd_ne _ _ _ _ hc2]; exact h99
    · -- any other thread: its level is as it was, and the walker was no witness of its
      have hne0 : (s.cpu k).l "o" ≠ w.val + 1 := fun e => e0 (Fin.ext (by omega))
      refine old.stepQ k _ _ (by omega) (by simp) (by simp [Store.set_def])
        (by simp [Store.set_def]; omega) (by x_on) (fun q a => ?_) (fun q a => ?_)
      · exact a.keep k _ _ (fun b bi => ⟨by simpa [Store.set_def] using bi, by simp [Store.set_def]⟩)
          (by simp [Store.set_def]) H.fa (fun b _ _ wt _ _ => absurd wt.2.1 hne0)
      · exact a.keep k _ _ (by simp [Store.set_def])
          (fun b bi => ⟨by simpa [Store.set_def] using bi, by simp [Store.set_def]⟩)
          (by simp [Store.set_def]) H.fa (fun x => absurd x (by rw [hp]; decide))
          (fun b _ _ wt _ _ => absurd wt.2.1 hne0)

/-! ## `leave`, the initial state, and every step -/

/-- The walk's end at the count's comparison (lend_walk2.lean's
`leave`): the walker ended is no witness, as for the hop's. -/
theorem xa_leave (h : Xa F T Lv s) (k : Fin n) (hp : (s.cpu k).pc = 151)
    (hFa : ∀ c o, c ≠ k → F c o → F' c o) (hTk : ∀ t, T t → T' t) (hLv : ∀ c o, Lv' c o → Lv c o)
    (hno : ∀ b o, HopWit (s.g "on") (s.g "tepri") (s.cpu k) b o → ¬ F k o) :
    Xa F' T' Lv' (leave s k) := by
  show Xa F' T' Lv' { g := s.g, cpu := upd s.cpu k { s.cpu k with pc := 152 }, ctx := s.ctx }
  exact h.frameQ k _ _ (by omega) (by simp) hFa hTk hLv rfl (fun w => rfl) (fun w _ => rfl)
    (fun j b _ _ hi => ⟨hi, rfl⟩) (fun w _ _ _ _ => Or.inl rfl) (by x_no) (by x_no) (by x_no) (by x_r)
    (fun w q _ _ a => absurd a (by rw [hp]; decide))
    (fun w b q _ _ _ _ _ wt f _ => absurd f (hno b _ wt))

theorem xa_init : Xa F T Lv (init n) :=
  ⟨fun c a => by simp [init] at a, fun c j a => by simp [init] at a,
    fun c j a => by simp [init] at a, fun w a => by simp [init] at a⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem xa_step_0_59 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k)
    (v : Nat) (hlo : 0 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 59) :
    Xa F' T' Lv' (step prog0 s k v) := by
  pc_cases (s.cpu k).pc : 0 .. 59 with hp
  · omega
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 0
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 1
  · exact xa_at_2 P h k H v hp   -- 2
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 3
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 4
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 5
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 6
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 7
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 8
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 9
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 10
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 11
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 12
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 13
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 14
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 15
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 16
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 17
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 18
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 19
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 20
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 21
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 22
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 23
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 24
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 25
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 26
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 27
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 28
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 29
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 30
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 31
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 32
  · exact xa_at_33 P h k H v hp   -- 33
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 34
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 35
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 36
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 37
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 38
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 39
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 40
  · exact xa_at_41 P h k H v hp   -- 41
  · exact xa_at_42 P h k H v hp   -- 42
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 43
  · exact xa_at_44 P h k H v hp   -- 44
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 45
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 46
  · exact xa_at_47 P h k H v hp   -- 47
  · exact xa_at_48 P h k H v hp   -- 48
  · exact xa_at_49 P h k H v hp   -- 49
  · exact xa_at_50 P h k H v hp   -- 50
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 51
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 52
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 53
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 54
  · exact xa_at_55 P h k H v hp   -- 55
  · exact xa_at_56 P h k H v hp   -- 56
  · exact xa_at_57 P h k H v hp   -- 57
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 58
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem xa_step_59_99 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k)
    (v : Nat) (hlo : 59 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 99) :
    Xa F' T' Lv' (step prog0 s k v) := by
  pc_cases (s.cpu k).pc : 59 .. 99 with hp
  · omega
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 59
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 60
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 61
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 62
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 63
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 64
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 65
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 66
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 67
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 68
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 69
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 70
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 71
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 72
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 73
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 74
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 75
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 76
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 77
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 78
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 79
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 80
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 81
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 82
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 83
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 84
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 85
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 86
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 87
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 88
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 89
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 90
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 91
  · exact xa_at_92 P h k H v hp   -- 92
  · exact xa_at_93 P h k H v hp   -- 93
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 94
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 95
  · exact xa_at_96 P h k H v hp   -- 96
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 97
  · exact xa_at_98 P h k H v hp   -- 98
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem xa_step_99_140 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k)
    (v : Nat) (hlo : 99 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 140) :
    Xa F' T' Lv' (step prog0 s k v) := by
  pc_cases (s.cpu k).pc : 99 .. 140 with hp
  · omega
  · exact xa_at_99 P h k H v hp   -- 99
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 100
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 101
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 102
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 103
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 104
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 105
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 106
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 107
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 108
  · exact xa_at_109 P h k H v hp   -- 109
  · exact xa_at_110 P h k H v hp   -- 110
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 111
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 112
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 113
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 114
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 115
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 116
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 117
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 118
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 119
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 120
  · exact xa_at_121 P h k H v hp   -- 121
  · exact xa_at_122 P h k H v hp   -- 122
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 123
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 124
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 125
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 126
  · exact (xa_at_127 P k hp).elim   -- 127
  · exact (xa_at_128 P k hp).elim   -- 128
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 129
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 130
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 131
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 132
  · exact xa_at_133 P h k H v hp   -- 133
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 134
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 135
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 136
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 137
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 138
  · exact xa_at_139 P h k H v hp   -- 139
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem xa_step_140_200 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k)
    (v : Nat) (hlo : 140 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 200) :
    Xa F' T' Lv' (step prog0 s k v) := by
  pc_cases (s.cpu k).pc : 140 .. 200 with hp
  · omega
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 140
  · exact (xa_at_141 P k hp).elim   -- 141
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 142
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 143
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 144
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 145
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 146
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 147
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 148
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 149
  · exact xa_at_150 P h k H v hp   -- 150
  · exact xa_at_151 P h k H v hp   -- 151
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 152
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 153
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 154
  · exact (xa_at_155 P k hp).elim   -- 155
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 156
  · exact xa_at_157 P h k H v hp   -- 157
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 158
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 159
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 160
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 161
  · exact xa_at_162 P h k H v hp   -- 162
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 163
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 164
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 165
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 166
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 167
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 168
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 169
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 170
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 171
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 172
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 173
  · exact xa_at_174 P h k H v hp   -- 174
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 175
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 176
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 177
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 178
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 179
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 180
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 181
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 182
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 183
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 184
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 185
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 186
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 187
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 188
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 189
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 190
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 191
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 192
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 193
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 194
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 195
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 196
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 197
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 198
  · exact xa_at_199 P h k H v hp   -- 199
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem xa_step_200_259 (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k)
    (v : Nat) (hlo : 200 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 259) :
    Xa F' T' Lv' (step prog0 s k v) := by
  pc_cases (s.cpu k).pc : 200 .. 259 with hp
  · omega
  · exact xa_at_200 P h k H v hp   -- 200
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 201
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 202
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 203
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 204
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 205
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 206
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 207
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 208
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 209
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 210
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 211
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 212
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 213
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 214
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 215
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 216
  · exact xa_at_217 P h k H v hp   -- 217
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 218
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 219
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 220
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 221
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 222
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 223
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 224
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 225
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 226
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 227
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 228
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 229
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 230
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 231
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 232
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 233
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 234
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 235
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 236
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 237
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 238
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 239
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 240
  · exact xa_at_241 P h k H v hp   -- 241
  · exact xa_at_242 P h k H v hp   -- 242
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 243
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 244
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 245
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 246
  · exact xa_at_247 P h k H v hp   -- 247
  · exact xa_at_248 P h k H v hp   -- 248
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 249
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 250
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 251
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 252
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 253
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 254
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 255
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 256
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 257
  · exact h.table k H v (by omega) (by rw [hp]; rfl)   -- 258
  · omega

/-- **The invariant across a step of `prog0`.** -/
theorem xa_step (P : Pre F s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat) :
    Xa F' T' Lv' (step prog0 s k v) := by
  have hmax := (P.inv.cpu k).pcMax
  by_cases h1 : (s.cpu k).pc < 59
  · exact xa_step_0_59 P h k H v (by omega) h1
  by_cases h2 : (s.cpu k).pc < 99
  · exact xa_step_59_99 P h k H v (by omega) h2
  by_cases h3 : (s.cpu k).pc < 140
  · exact xa_step_99_140 P h k H v (by omega) h3
  by_cases h4 : (s.cpu k).pc < 200
  · exact xa_step_140_200 P h k H v (by omega) h4
  · exact xa_step_200_259 P h k H v (by omega) (by omega)

end Concurrency.LendWalk2.Base
