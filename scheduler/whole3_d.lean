-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole3_dw
import scheduler.whole3_r
import model.Sim

/-!
# scheduler/whole3_d.lean

The third family's twin of scheduler/whole2_d.lean (PLAN.md, X12b):
that module's statements and proofs over scheduler/whole3.lean's
program, the scheduler loop with the wake list's drain in batches, at
that program's pcs (scheduler/whole3_renum.py is the map), in
`Scheduler.Whole3`. What follows is that module's account with the
names and the pcs this family's: where it says "the second family" it
is this one that is meant, and where it says what the drain does
(that it takes its CPU's whole list and empties it), scheduler/
whole3_live.lean's header is the account that holds: a pass takes the
remainder or the list and makes at most a batch runnable.

What the run queue's new words say in every state of the loop's
program (scheduler/whole3.lean): `qprev` the mirror of each list,
`qof` and `qlv` naming the list a thread is on. scheduler/
whole3_j.lean's `JQ` is of the three words the first family had
(heads, forward links, tails) and leaves these owed; they are what
`sched_requeue` reads (scheduler/runqueue2.lean), so a requeue beside
the loop needs them of the loop's own stores (PLAN.md, "Lending",
(d)).

    jd_reach   every reachable state has a witness with `JQ` and
               `JD`: the three clauses of runqueue2_inv.lean's
               invariant about the new words (`mirror`, `memOf`,
               `ofMem`), at this program's pcs, up to this program's
               excuses
    JD_step    `JD` is kept by every step, beside `JQ`, given what
               `JQ` asks of the callers (`Fresh`) before the step
               and after it
    JD.toDL    with `JQ` it is scheduler/dlist.lean's `DL` of the
               store, the excuses being the roles of
               scheduler/whole3_dw.lean

## The proof

A step is one of three kinds. Fourteen instructions store a new
word (`WR`): each is a case of `JD.local`, which asks of a step that
changes one CPU and keeps the witness that each word a clause reads
is as it was, unless the clause is excused after the step or the
word now holds what the clause asks. Seven change the witness (the
two link stores of each of the three enqueues, and the pop): `DL`'s
`append` and `erase` give the list facts at the new witness, fifo's
lemmas the forward chain they need, and the new witness is the one
`JQ` has after the step because a forward chain from a head is
unique. The other 228 write no new word and keep every role
(whole3_dw.lean), so `JD.local` again (`JD.keep`).

Beside the three clauses `JD` carries what an enqueue and a pick
know of their own stores: `qprev[et]` written before the link (`pvH`,
`pvT`), `qlv[et]` before `qof` (`lv`), and that a pick past its pop
holds the new head and is still inside its queue's lock section
(`nxh`).

`Twin`. Nothing in `JQ` or `Fresh` says two CPUs are not enqueueing
one thread, and two that were could overwrite each other's `qprev`.
The loop never does it (one owner per thread), and here that comes
out of `Fresh` alone: the clause about `qprev` is excused while
another CPU is enqueueing the same thread, and when either links,
`Fresh` of the state after would have the other enqueueing a thread
that is on a list. That is why `JD_step` takes `Fresh` on both
sides.

scheduler/whole3_d_sim.py checks every clause, with these excuses,
after every step of its runs; it was run first.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 2000

namespace Scheduler.Whole3
open Model Scheduler.Fifo
open Scheduler.RunQueue2 (DL Ex NPRIO setQ setQ_ne setQ_same)

variable {n : Nat} {s : Sys n} {Q : Nat → List Nat}

/-! ## The invariant -/

/-- Another CPU is enqueueing the same thread. No caller does that
(`Fresh` of the state after either's link refutes it), and until then
neither's `qprev` store can be told from the other's. -/
def Twin (s : Sys n) (c : Fin n) : Prop :=
  ∃ c', c' ≠ c ∧ siteWin (s.cpu c') ∧ (s.cpu c').l "et" = (s.cpu c).l "et"

def atHead (c : Cpu) : Prop := c.pc = 51 ∨ c.pc = 100 ∨ c.pc = 226
def atLinkT (c : Cpu) : Prop := c.pc = 55 ∨ c.pc = 104 ∨ c.pc = 230
def atSetOf (c : Cpu) : Prop := c.pc = 58 ∨ c.pc = 107 ∨ c.pc = 233
def atNx (c : Cpu) : Prop := c.pc = 150 ∨ c.pc = 151

/-- What the new words say in every state of the loop's program,
against the witness of `JQ`. -/
structure JD (s : Sys n) (Q : Nat → List Nat) : Prop where
  mirror : ∀ i l1 b l2, Q i = l1 ++ b :: l2 → (∀ c, ¬ prevX (s.cpu c) b) →
             s.g "qprev" b = l1.getLast?.getD 0
  memOf  : ∀ q p τ, p < NPRIO → τ ∈ Q (q * NPRIO + p) → (∀ c, ¬ linkX (s.cpu c) τ) →
             s.g "qof" τ = q + 1 ∧ s.g "qlv" τ = p
  ofMem  : ∀ τ, s.g "qof" τ ≠ 0 → (∀ c, ¬ unlX (s.cpu c) τ) →
             s.g "qlv" τ < NPRIO ∧ τ ∈ Q ((s.g "qof" τ - 1) * NPRIO + s.g "qlv" τ)
  /-- An enqueue about to link has written its thread's `qprev`. -/
  pvH : ∀ c, atHead (s.cpu c) → s.g "qprev" ((s.cpu c).l "et") = 0 ∨ Twin s c
  pvT : ∀ c, atLinkT (s.cpu c) →
          s.g "qprev" ((s.cpu c).l "et") = (s.cpu c).l "el" ∨ Twin s c
  /-- An enqueue about to write `qof` has written `qlv`. -/
  lv  : ∀ c, atSetOf (s.cpu c) → s.g "qlv" ((s.cpu c).l "et") = (s.cpu c).l "ep"
  /-- A pick that popped holds the new head of its list. -/
  nxh : ∀ c, atNx (s.cpu c) → crIdx (s.cpu c) ((s.cpu c).l "pi") ∧
          ((s.cpu c).l "nx" ≠ 0 → ∃ L, Q ((s.cpu c).l "pi") = (s.cpu c).l "nx" :: L)

/-- A role some CPU plays after `k` moved was played before, if `k`'s
own was. -/
theorem no_role {P : Cpu → Nat → Prop} {k : Fin n} {c' : Cpu} {x : Nat}
    (h : ∀ c, ¬ P (upd s.cpu k c' c) x) (hk : P (s.cpu k) x → P c' x) : ∀ c, ¬ P (s.cpu c) x := by
  intro c hc; by_cases hck : c = k
  · subst hck; exact h c (by simp only [upd_same]; exact hk hc)
  · exact h c (by simp only [upd_ne _ _ _ _ hck]; exact hc)

/-- **A step that changes one CPU and keeps the witness.** Each new
word a clause reads is as it was unless the clause is excused after
the step or the word now holds what the clause asks; a `qprev` store
is to the stepping enqueue's own thread or to a listed thread; a
`qlv` store is the insert's. -/
theorem JD.local (hj : JQ s Q) (hd : JD s Q) (hf : Fresh s Q) (k : Fin n) (c' : Cpu) (g' : Store)
    (ctx' : Nat → Ctxt)
    (hprev : ∀ i l1 b l2, Q i = l1 ++ b :: l2 → ¬ prevX c' b →
      (¬ prevX (s.cpu k) b ∧ g' "qprev" b = s.g "qprev" b) ∨ g' "qprev" b = l1.getLast?.getD 0)
    (hmem : ∀ q p τ, p < NPRIO → τ ∈ Q (q * NPRIO + p) → ¬ linkX c' τ →
      (¬ linkX (s.cpu k) τ ∧ g' "qof" τ = s.g "qof" τ ∧ g' "qlv" τ = s.g "qlv" τ) ∨
      (g' "qof" τ = q + 1 ∧ g' "qlv" τ = p))
    (hof : ∀ τ, g' "qof" τ ≠ 0 → ¬ unlX c' τ →
      (¬ unlX (s.cpu k) τ ∧ g' "qof" τ = s.g "qof" τ ∧ g' "qlv" τ = s.g "qlv" τ) ∨
      (g' "qlv" τ < NPRIO ∧ τ ∈ Q ((g' "qof" τ - 1) * NPRIO + g' "qlv" τ)))
    (hpw : ∀ x, g' "qprev" x = s.g "qprev" x ∨ (siteWin c' ∧ c'.l "et" = x) ∨
      (∃ i, x ∈ Q i) ∨ x = 0)
    (hsw : siteWin (s.cpu k) → siteWin c' ∧ c'.l "et" = (s.cpu k).l "et")
    (hlw : ∀ x, g' "qlv" x = s.g "qlv" x ∨
      ((∃ i, (Q i).getLast? = some x) ∧ inCrit (s.cpu k) ∧ ∀ i, x ∈ Q i → crIdx (s.cpu k) i))
    (hkH : atHead c' → g' "qprev" (c'.l "et") = 0)
    (hkT : atLinkT c' → g' "qprev" (c'.l "et") = c'.l "el")
    (hkS : atSetOf c' → g' "qlv" (c'.l "et") = c'.l "ep")
    (hkN : atNx c' → crIdx c' (c'.l "pi") ∧
      (c'.l "nx" ≠ 0 → ∃ L, Q (c'.l "pi") = c'.l "nx" :: L)) :
    JD { g := g', cpu := upd s.cpu k c', ctx := ctx' } Q := by
  have htwin : ∀ c, c ≠ k → Twin s c → Twin { g := g', cpu := upd s.cpu k c', ctx := ctx' } c := by
    rintro c hck ⟨c0, hne, hw, he⟩
    refine ⟨c0, hne, ?_⟩
    show siteWin (upd s.cpu k c' c0) ∧ (upd s.cpu k c' c0).l "et" = (upd s.cpu k c' c).l "et"
    rw [upd_ne _ _ _ _ hck]
    by_cases e : c0 = k
    · subst e; rw [upd_same]; obtain ⟨a, b⟩ := hsw hw; exact ⟨a, b.trans he⟩
    · rw [upd_ne _ _ _ _ e]; exact ⟨hw, he⟩
  have hpv : ∀ c, c ≠ k → siteWin (s.cpu c) → ∀ val, (s.g "qprev" ((s.cpu c).l "et") = val ∨ Twin s c) →
      g' "qprev" ((s.cpu c).l "et") = val ∨ Twin { g := g', cpu := upd s.cpu k c', ctx := ctx' } c := by
    intro c hck hw val h
    rcases h with h | h
    · rcases hpw ((s.cpu c).l "et") with e | ⟨hw', he⟩ | ⟨i, hi⟩ | e0
      · exact Or.inl (e.trans h)
      · refine Or.inr ⟨k, fun e => hck e.symm, ?_⟩
        show siteWin (upd s.cpu k c' k) ∧ (upd s.cpu k c' k).l "et" = (upd s.cpu k c' c).l "et"
        rw [upd_same, upd_ne _ _ _ _ hck]; exact ⟨hw', he⟩
      · exact absurd hi ((hf c hw).2.1 i)
      · exact absurd e0 (hf c hw).1
    · exact Or.inr (htwin c hck h)
  exact {
    mirror := fun i l1 b l2 e hn => by
      have hnk : ¬ prevX c' b := by have := hn k; simpa only [upd_same] using this
      rcases hprev i l1 b l2 e hnk with ⟨hx, e'⟩ | e'
      · show g' "qprev" b = _
        rw [e']; exact hd.mirror i l1 b l2 e (no_role (P := prevX) hn fun h => absurd h hx)
      · exact e'
    memOf := fun q p τ hp hm hn => by
      have hnk : ¬ linkX c' τ := by have := hn k; simpa only [upd_same] using this
      rcases hmem q p τ hp hm hnk with ⟨hx, e1, e2⟩ | e'
      · show g' "qof" τ = _ ∧ g' "qlv" τ = _
        rw [e1, e2]; exact hd.memOf q p τ hp hm (no_role (P := linkX) hn fun h => absurd h hx)
      · exact e'
    ofMem := fun τ h0 hn => by
      have hnk : ¬ unlX c' τ := by have := hn k; simpa only [upd_same] using this
      rcases hof τ h0 hnk with ⟨hx, e1, e2⟩ | e'
      · show g' "qlv" τ < _ ∧ τ ∈ Q ((g' "qof" τ - 1) * NPRIO + g' "qlv" τ)
        rw [e1, e2]
        exact hd.ofMem τ (by rw [← e1]; exact h0) (no_role (P := unlX) hn fun h => absurd h hx)
      · exact e'
    pvH := fun c hc => by
      show g' "qprev" ((upd s.cpu k c' c).l "et") = 0 ∨ _
      by_cases hck : c = k
      · subst hck; simp only [upd_same] at hc ⊢; exact Or.inl (hkH hc)
      · simp only [upd_ne _ _ _ _ hck] at hc ⊢
        exact hpv c hck (by unfold atHead at hc; unfold siteWin; omega) 0 (hd.pvH c hc)
    pvT := fun c hc => by
      show g' "qprev" ((upd s.cpu k c' c).l "et") = (upd s.cpu k c' c).l "el" ∨ _
      by_cases hck : c = k
      · subst hck; simp only [upd_same] at hc ⊢; exact Or.inl (hkT hc)
      · simp only [upd_ne _ _ _ _ hck] at hc ⊢
        exact hpv c hck (by unfold atLinkT at hc; unfold siteWin; omega) _ (hd.pvT c hc)
    lv := fun c hc => by
      show g' "qlv" ((upd s.cpu k c' c).l "et") = (upd s.cpu k c' c).l "ep"
      by_cases hck : c = k
      · subst hck; simp only [upd_same] at hc ⊢; exact hkS hc
      · simp only [upd_ne _ _ _ _ hck] at hc ⊢
        rcases hlw ((s.cpu c).l "et") with e | ⟨-, hkc, hall⟩
        · rw [e]; exact hd.lv c hc
        · exfalso
          have hl := (hj.cpu c).last (by unfold atSetOf at hc; omega)
          have hcc := (hj.cpu c).cr_ei (by unfold atSetOf at hc; omega)
          exact hj.cr_ne hck hcc (hall _ (mem_of_getLast? hl)) rfl
    nxh := fun c hc => by
      show crIdx (upd s.cpu k c' c) ((upd s.cpu k c' c).l "pi") ∧
        ((upd s.cpu k c' c).l "nx" ≠ 0 →
          ∃ L, Q ((upd s.cpu k c' c).l "pi") = (upd s.cpu k c' c).l "nx" :: L)
      by_cases hck : c = k
      · subst hck; simp only [upd_same] at hc ⊢; exact hkN hc
      · simp only [upd_ne _ _ _ _ hck] at hc ⊢; exact hd.nxh c hc }

/-! ## The steps that keep the witness -/

/-- A step changes its own CPU only. -/
theorem step_shape (s : Sys n) (k : Fin n) (v : Nat) :
    step prog s k v = { g := (step prog s k v).g, cpu := upd s.cpu k ((step prog s k v).cpu k),
                        ctx := (step prog s k v).ctx } := by
  have e : (step prog s k v).cpu = upd s.cpu k ((step prog s k v).cpu k) := by
    funext c
    by_cases h : c = k
    · subst h; simp
    · rw [upd_ne _ _ _ _ h, step_cpu_other prog s k c v h]
  rw [← e]

/-- Every instruction but the fourteen stores of the new words and
the seven that change the witness. -/
theorem JD.keep (hj : JQ s Q) (hd : JD s Q) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    (hw : ¬ WR (s.cpu k).pc) (hwit : ¬ WIT (s.cpu k).pc) : JD (step prog s k v) Q := by
  have hnw := nw_step s k v hw
  have hrk : RoleKeep (s.cpu k) ((step prog s k v).cpu k) := by
    by_cases hsw : (s.cpu k).pc = 192
    · exact role_switch s k v hj.ctx hsw
    · exact role_step s k v hw hwit hsw
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrk
  rw [step_shape]
  refine JD.local hj hd hf k _ _ _ ?_ ?_ ?_ ?_ r4 ?_ ?_ ?_ ?_ ?_
  · intro i l1 b l2 _ hn; exact Or.inl ⟨fun h => hn (r1 b h), (hnw b).1⟩
  · intro q p τ _ _ hn; exact Or.inl ⟨fun h => hn (r2 τ h), (hnw τ).2.1, (hnw τ).2.2⟩
  · intro τ _ hn; exact Or.inl ⟨fun h => hn (r3 τ h), (hnw τ).2.1, (hnw τ).2.2⟩
  · intro x; exact Or.inl (hnw x).1
  · intro x; exact Or.inl (hnw x).2.2
  · intro h; exact absurd (by unfold atHead at h; unfold PV; omega) r5
  · intro h; exact absurd (by unfold atLinkT at h; unfold PV; omega) r5
  · intro h; exact absurd (by unfold atSetOf at h; unfold PV; omega) r5
  · intro h
    obtain ⟨hp, e1, e2, e3⟩ := r6 h
    obtain ⟨⟨_, j, hj4, ej⟩, hx⟩ := hd.nxh k (Or.inl hp)
    refine ⟨⟨by unfold inCrit; unfold atNx at h; omega, j, hj4, ?_⟩, ?_⟩
    · have l1 : lq ((step prog s k v).cpu k) = ((step prog s k v).cpu k).l "q" := by
        unfold lq; unfold atNx at h; split <;> first | rfl | omega
      have l2 : lq (s.cpu k) = (s.cpu k).l "q" := by unfold lq; split <;> first | rfl | omega
      rw [l1, e2, e3, ← l2]; exact ej
    · intro h0; rw [e1, e2]; rw [e1] at h0; exact hx h0

/-- `qprev[et] = 0`, before a head store. -/
theorem JD.s50 (hj : JQ s Q) (hd : JD s Q) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 50 ∨ (s.cpu k).pc = 99 ∨ (s.cpu k).pc = 225) :
    JD (step prog s k v) Q := by
  have hfk := hf k (by unfold siteWin; omega)
  rcases hp with hp | hp | hp <;>
  ( step_simp hp prog_eq with [progL]
    refine JD.local hj hd hf k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i l1 b l2 e _
      have hb : b ≠ (s.cpu k).l "et" := fun e' => hfk.2.1 i (by rw [← e', e]; simp)
      exact Or.inl ⟨by simp [prevX, hp], by simp [Store.set_def, hb]⟩
    · intro q p τ _ _ _
      exact Or.inl ⟨by simp [linkX, hp], by simp [Store.set_def], by simp [Store.set_def]⟩
    · intro τ _ _
      exact Or.inl ⟨by simp [unlX, linkX, hp], by simp [Store.set_def], by simp [Store.set_def]⟩
    · intro x
      by_cases e : x = (s.cpu k).l "et"
      · exact Or.inr (Or.inl ⟨by simp [siteWin], e.symm⟩)
      · exact Or.inl (by simp [Store.set_def, e])
    · intro _; exact ⟨by simp [siteWin], rfl⟩
    · intro x; exact Or.inl (by simp [Store.set_def])
    · intro _; simp [Store.set_def]
    · intro h; simp [atLinkT] at h
    · intro h; simp [atSetOf] at h
    · intro h; simp [atNx] at h )

/-- `qprev[et] = el`, before a link at the tail. -/
theorem JD.s54 (hj : JQ s Q) (hd : JD s Q) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 54 ∨ (s.cpu k).pc = 103 ∨ (s.cpu k).pc = 229) :
    JD (step prog s k v) Q := by
  have hfk := hf k (by unfold siteWin; omega)
  rcases hp with hp | hp | hp <;>
  ( step_simp hp prog_eq with [progL]
    refine JD.local hj hd hf k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i l1 b l2 e _
      have hb : b ≠ (s.cpu k).l "et" := fun e' => hfk.2.1 i (by rw [← e', e]; simp)
      exact Or.inl ⟨by simp [prevX, hp], by simp [Store.set_def, hb]⟩
    · intro q p τ _ _ _
      exact Or.inl ⟨by simp [linkX, hp], by simp [Store.set_def], by simp [Store.set_def]⟩
    · intro τ _ _
      exact Or.inl ⟨by simp [unlX, linkX, hp], by simp [Store.set_def], by simp [Store.set_def]⟩
    · intro x
      by_cases e : x = (s.cpu k).l "et"
      · exact Or.inr (Or.inl ⟨by simp [siteWin], e.symm⟩)
      · exact Or.inl (by simp [Store.set_def, e])
    · intro _; exact ⟨by simp [siteWin], rfl⟩
    · intro x; exact Or.inl (by simp [Store.set_def])
    · intro h; simp [atHead] at h
    · intro _; simp [Store.set_def]
    · intro h; simp [atSetOf] at h
    · intro h; simp [atNx] at h )

/-- `qlv[et] = ep`, the thread linked. -/
theorem JD.s57 (hj : JQ s Q) (hd : JD s Q) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 57 ∨ (s.cpu k).pc = 106 ∨ (s.cpu k).pc = 232) :
    JD (step prog s k v) Q := by
  have hl := (hj.cpu k).last (by omega)
  have hcr := (hj.cpu k).cr_ei (by omega)
  rcases hp with hp | hp | hp <;>
  ( step_simp hp prog_eq with [progL]
    refine JD.local hj hd hf k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i l1 b l2 e _
      exact Or.inl ⟨by simp [prevX, hp], by simp [Store.set_def]⟩
    · intro q p τ _ _ hn
      have hne : τ ≠ (s.cpu k).l "et" := fun e => hn (by simp [linkX, e])
      exact Or.inl ⟨by simp [linkX, hp]; exact fun e => hne e.symm, by simp [Store.set_def],
        by simp [Store.set_def, hne]⟩
    · intro τ _ hn
      have hne : τ ≠ (s.cpu k).l "et" := fun e => hn (by simp [unlX, linkX, e])
      exact Or.inl ⟨by simp [unlX, linkX, hp]; exact fun e => hne e.symm, by simp [Store.set_def],
        by simp [Store.set_def, hne]⟩
    · intro x; exact Or.inl (by simp [Store.set_def])
    · intro h; simp [siteWin, hp] at h
    · intro x
      by_cases e : x = (s.cpu k).l "et"
      · subst e
        exact Or.inr ⟨⟨_, hl⟩, hcr.1, fun i hi => by
          rw [hj.qs.disj i _ _ hi (mem_of_getLast? hl)]; exact hcr⟩
      · exact Or.inl (by simp [Store.set_def, e])
    · intro h; simp [atHead] at h
    · intro h; simp [atLinkT] at h
    · intro _; simp [Store.set_def]
    · intro h; simp [atNx] at h )

/-- `qof[et] = eq + 1`: the insert's excuse ends. -/
theorem JD.s58 (hj : JQ s Q) (hd : JD s Q) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 58 ∨ (s.cpu k).pc = 107 ∨ (s.cpu k).pc = 233) :
    JD (step prog s k v) Q := by
  have hl := (hj.cpu k).last (by omega)
  have hm := mem_of_getLast? hl
  have hei := (hj.cpu k).ei (by omega)
  have hep := (hj.cpu k).ep (by omega)
  have hlv := hd.lv k (by unfold atSetOf; omega)
  rw [hei] at hm
  rcases hp with hp | hp | hp <;>
  ( step_simp hp prog_eq with [progL]
    refine JD.local hj hd hf k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i l1 b l2 e _
      exact Or.inl ⟨by simp [prevX, hp], by simp [Store.set_def]⟩
    · intro q p τ hpp hmm _
      by_cases e : τ = (s.cpu k).l "et"
      · subst e
        have hi := hj.qs.disj _ _ _ hmm hm
        have hq : q = (s.cpu k).l "eq" ∧ p = (s.cpu k).l "ep" := by
          unfold NPRIO at hi hpp; omega
        exact Or.inr ⟨by simp [Store.set_def, hq.1], by simp [Store.set_def, hlv, hq.2]⟩
      · exact Or.inl ⟨by simp [linkX, hp]; exact fun e' => e e'.symm, by simp [Store.set_def, e],
          by simp [Store.set_def]⟩
    · intro τ _ _
      by_cases e : τ = (s.cpu k).l "et"
      · subst e
        refine Or.inr ?_
        simp only [Store.set_def]
        simpa [hlv, NPRIO] using ⟨hep, hm⟩
      · exact Or.inl ⟨by simp [unlX, linkX, hp]; exact fun e' => e e'.symm,
          by simp [Store.set_def, e], by simp [Store.set_def]⟩
    · intro x; exact Or.inl (by simp [Store.set_def])
    · intro h; simp [siteWin, hp] at h
    · intro x; exact Or.inl (by simp [Store.set_def])
    · intro h; simp [atHead] at h
    · intro h; simp [atLinkT] at h
    · intro h; simp [atSetOf] at h
    · intro h; simp [atNx] at h )

/-- `qprev[nx] = 0`: the new head's mirror, after the pop. -/
theorem JD.s151 (hj : JQ s Q) (hd : JD s Q) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 151) : JD (step prog s k v) Q := by
  step_simp hp prog_eq with [progL]
  refine JD.local hj hd hf k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i l1 b l2 e _
    by_cases eb : b = (s.cpu k).l "nx"
    · subst eb
      have hb0 : (s.cpu k).l "nx" ≠ 0 := (hj.qs.chain i).mem_ne_zero (by rw [e]; simp)
      obtain ⟨L, hL⟩ := (hd.nxh k (Or.inr hp)).2 hb0
      have hi : i = (s.cpu k).l "pi" :=
        hj.qs.disj _ _ ((s.cpu k).l "nx") (by rw [e]; simp) (by rw [hL]; simp)
      subst hi
      have hnd := hj.qs.nodup ((s.cpu k).l "pi")
      rw [e] at hL hnd
      cases l1 with
      | nil => exact Or.inr (by simp [Store.set_def])
      | cons a l1' =>
        exfalso
        have ea : a = (s.cpu k).l "nx" := by simpa using (List.cons.inj hL).1
        subst ea
        simp at hnd
    · exact Or.inl ⟨by simp [prevX, hp]; exact fun e' => absurd e'.symm eb, by simp [Store.set_def, eb]⟩
  · intro q p τ _ _ _
    exact Or.inl ⟨by simp [linkX, hp], by simp [Store.set_def], by simp [Store.set_def]⟩
  · intro τ _ hn
    exact Or.inl ⟨fun h => hn (by simpa [unlX, linkX, hp] using h), by simp [Store.set_def],
      by simp [Store.set_def]⟩
  · intro x
    by_cases e : x = (s.cpu k).l "nx"
    · subst e
      by_cases h0 : (s.cpu k).l "nx" = 0
      · exact Or.inr (Or.inr (Or.inr h0))
      · obtain ⟨L, hL⟩ := (hd.nxh k (Or.inr hp)).2 h0
        exact Or.inr (Or.inr (Or.inl ⟨_, by rw [hL]; simp⟩))
    · exact Or.inl (by simp [Store.set_def, e])
  · intro h; simp [siteWin, hp] at h
  · intro x; exact Or.inl (by simp [Store.set_def])
  · intro h; simp [atHead] at h
  · intro h; simp [atLinkT] at h
  · intro h; simp [atSetOf] at h
  · intro h; simp [atNx] at h

/-- `qof[next] = 0`: the pop's excuse ends. -/
theorem JD.s153 (hj : JQ s Q) (hd : JD s Q) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 153) : JD (step prog s k v) Q := by
  have hnz := (hj.cpu k).nz (by omega)
  have hoff := hj.off k ((s.cpu k).l "next") ⟨rfl, hnz, by omega⟩
  step_simp hp prog_eq with [progL]
  refine JD.local hj hd hf k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i l1 b l2 e _
    exact Or.inl ⟨by simp [prevX, hp], by simp [Store.set_def]⟩
  · intro q p τ _ hm _
    have hne : τ ≠ (s.cpu k).l "next" := fun e => hoff _ (e ▸ hm)
    exact Or.inl ⟨by simp [linkX, hp], by simp [Store.set_def, hne], by simp [Store.set_def]⟩
  · intro τ h0 _
    have hne : τ ≠ (s.cpu k).l "next" := fun e => h0 (by simp [Store.set_def, e])
    exact Or.inl ⟨by simp [unlX, linkX, hp]; exact fun e => absurd e.symm hne,
      by simp [Store.set_def, hne], by simp [Store.set_def]⟩
  · intro x; exact Or.inl (by simp [Store.set_def])
  · intro h; simp [siteWin, hp] at h
  · intro x; exact Or.inl (by simp [Store.set_def])
  · intro h; simp [atHead] at h
  · intro h; simp [atLinkT] at h
  · intro h; simp [atSetOf] at h
  · intro h; simp [atNx] at h

/-! ## The steps that change the witness -/

/-- The excuses scheduler/dlist.lean's `DL` takes, as this program's
roles. -/
def XR (s : Sys n) : Ex where
  stale := fun i => ∃ c, stale (s.cpu c) i
  prev  := fun b => ∃ c, prevX (s.cpu c) b
  link  := fun τ => ∃ c, linkX (s.cpu c) τ
  unl   := fun τ => ∃ c, unlX (s.cpu c) τ

/-- `JQ` and `JD` together are `DL` of this program's store. -/
theorem JD.toDL (hj : JQ s Q) (hd : JD s Q) : DL s.g Q (XR s) where
  chain := hj.qs.chain
  nodup := hj.qs.nodup
  disj := hj.qs.disj
  tail := fun i a hl hn => hj.qs.tail i a hl hn
  mirror := fun i l1 b l2 e hn => hd.mirror i l1 b l2 e fun c hc => hn ⟨c, hc⟩
  memOf := fun q p τ hp hm hn => hd.memOf q p τ hp hm fun c hc => hn ⟨c, hc⟩
  ofMem := fun τ h0 hn => hd.ofMem τ h0 fun c hc => hn ⟨c, hc⟩

theorem ex_role {P : Cpu → Nat → Prop} {k : Fin n} {c' : Cpu} {x : Nat}
    (hk : P (s.cpu k) x → P c' x) (h : ∃ c, P (s.cpu c) x) : ∃ c, P (upd s.cpu k c' c) x := by
  obtain ⟨c, hc⟩ := h
  by_cases e : c = k
  · subst e; exact ⟨c, by rw [upd_same]; exact hk hc⟩
  · exact ⟨c, by rw [upd_ne _ _ _ _ e]; exact hc⟩

/-- `JD` at a new witness, from `DL` there: the three clauses are
`DL`'s, and the CPUs' own are kept by a step that wrote neither
`qprev` nor `qlv`. -/
theorem JD.rewit (hd : JD s Q) (k : Fin n) (c' : Cpu) (g' : Store) (ctx' : Nat → Ctxt)
    {Q' : Nat → List Nat}
    (hdl : DL g' Q' (XR { g := g', cpu := upd s.cpu k c', ctx := ctx' }))
    (hgp : ∀ x, g' "qprev" x = s.g "qprev" x) (hgl : ∀ x, g' "qlv" x = s.g "qlv" x)
    (hH : ¬ atHead c') (hT : ¬ atLinkT c') (hS : ¬ atSetOf c')
    (htw : ∀ c, c ≠ k → siteWin (s.cpu c) → Twin s c →
      Twin { g := g', cpu := upd s.cpu k c', ctx := ctx' } c)
    (hN : atNx c' → crIdx c' (c'.l "pi") ∧
      (c'.l "nx" ≠ 0 → ∃ L, Q' (c'.l "pi") = c'.l "nx" :: L))
    (hNo : ∀ c, c ≠ k → atNx (s.cpu c) → ∀ L, Q ((s.cpu c).l "pi") = (s.cpu c).l "nx" :: L →
      ∃ L', Q' ((s.cpu c).l "pi") = (s.cpu c).l "nx" :: L') :
    JD { g := g', cpu := upd s.cpu k c', ctx := ctx' } Q' where
  mirror := fun i l1 b l2 e hn => hdl.mirror i l1 b l2 e fun ⟨c, hc⟩ => hn c hc
  memOf := fun q p τ hp hm hn => hdl.memOf q p τ hp hm fun ⟨c, hc⟩ => hn c hc
  ofMem := fun τ h0 hn => hdl.ofMem τ h0 fun ⟨c, hc⟩ => hn c hc
  pvH := fun c hc => by
    show g' "qprev" ((upd s.cpu k c' c).l "et") = 0 ∨ _
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc; exact absurd hc hH
    · simp only [upd_ne _ _ _ _ hck] at hc ⊢
      rcases hd.pvH c hc with h | h
      · exact Or.inl ((hgp _).trans h)
      · exact Or.inr (htw c hck (by unfold atHead at hc; unfold siteWin; omega) h)
  pvT := fun c hc => by
    show g' "qprev" ((upd s.cpu k c' c).l "et") = (upd s.cpu k c' c).l "el" ∨ _
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc; exact absurd hc hT
    · simp only [upd_ne _ _ _ _ hck] at hc ⊢
      rcases hd.pvT c hc with h | h
      · exact Or.inl ((hgp _).trans h)
      · exact Or.inr (htw c hck (by unfold atLinkT at hc; unfold siteWin; omega) h)
  lv := fun c hc => by
    show g' "qlv" ((upd s.cpu k c' c).l "et") = (upd s.cpu k c' c).l "ep"
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc; exact absurd hc hS
    · simp only [upd_ne _ _ _ _ hck] at hc ⊢
      exact (hgl _).trans (hd.lv c hc)
  nxh := fun c hc => by
    show crIdx (upd s.cpu k c' c) ((upd s.cpu k c' c).l "pi") ∧
      ((upd s.cpu k c' c).l "nx" ≠ 0 →
        ∃ L, Q' ((upd s.cpu k c' c).l "pi") = (upd s.cpu k c' c).l "nx" :: L)
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc ⊢; exact hN hc
    · simp only [upd_ne _ _ _ _ hck] at hc ⊢
      obtain ⟨h1, h2⟩ := hd.nxh c hc
      exact ⟨h1, fun h0 => by obtain ⟨L, hL⟩ := h2 h0; exact hNo c hck hc L hL⟩

/-- A twin of a CPU other than `k` is still one after `k` linked its
thread, or `Fresh` fails of the state after. -/
theorem twin_link {k : Fin n} {c' : Cpu} {g' : Store} {ctx' : Nat → Ctxt} {Q' : Nat → List Nat}
    (hf' : Fresh { g := g', cpu := upd s.cpu k c', ctx := ctx' } Q')
    (hon : onQ Q' ((s.cpu k).l "et")) (c : Fin n) (hck : c ≠ k) (hw : siteWin (s.cpu c))
    (ht : Twin s c) : Twin { g := g', cpu := upd s.cpu k c', ctx := ctx' } c := by
  obtain ⟨c0, hne, hw0, he⟩ := ht
  by_cases e : c0 = k
  · subst e
    exfalso
    have hfc := hf' c (by show siteWin (upd s.cpu c0 c' c); rw [upd_ne _ _ _ _ hck]; exact hw)
    obtain ⟨i, hi⟩ := hon
    have : (upd s.cpu c0 c' c).l "et" = (s.cpu c0).l "et" := by rw [upd_ne _ _ _ _ hck]; exact he.symm
    exact hfc.2.1 i (by show (upd s.cpu c0 c' c).l "et" ∈ Q' i; rw [this]; exact hi)
  · refine ⟨c0, hne, ?_⟩
    show siteWin (upd s.cpu k c' c0) ∧ (upd s.cpu k c' c0).l "et" = (upd s.cpu k c' c).l "et"
    rw [upd_ne _ _ _ _ e, upd_ne _ _ _ _ hck]; exact ⟨hw0, he⟩

/-- `qhead[ei] = et` into an empty list: the thread is linked. -/
theorem JD.linkH (hj : JQ s Q) (hd : JD s Q) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 51 ∨ (s.cpu k).pc = 100 ∨ (s.cpu k).pc = 226) {Q' : Nat → List Nat}
    (hj' : JQ (step prog s k v) Q') (hon : onQ Q' ((s.cpu k).l "et"))
    (hf' : Fresh (step prog s k v) Q') : JD (step prog s k v) Q' := by
  have hfk := hf k (by unfold siteWin; omega)
  have hq := hj.cpu k
  have hn0 := hq.nx0 (by omega)
  have hQ0 : Q ((s.cpu k).l "ei") = [] := hj.qs.head_zero (hq.hd0 (by omega))
  have hqs := hj.qs.headStore (i := (s.cpu k).l "ei") hn0 hfk.1 hfk.2.1
  have e : step prog s k v =
      { g := s.g.set "qhead" ((s.cpu k).l "ei") ((s.cpu k).l "et"),
        cpu := upd s.cpu k { s.cpu k with pc := (s.cpu k).pc + 1 }, ctx := s.ctx } := by
    rcases hp with hp | hp | hp <;> step_simp hp prog_eq with [progL]
  rw [e] at hj' hf' ⊢
  have hpv0 : s.g "qprev" ((s.cpu k).l "et") = 0 := by
    rcases hd.pvH k (by unfold atHead; omega) with h | ⟨c0, hne, hw0, he⟩
    · exact h
    · exfalso
      have hfc := hf' c0 (by show siteWin (upd s.cpu k _ c0); rw [upd_ne _ _ _ _ hne]; exact hw0)
      obtain ⟨i, hi⟩ := hon
      exact hfc.2.1 i (by
        show (upd s.cpu k _ c0).l "et" ∈ Q' i
        rw [upd_ne _ _ _ _ hne, he]; exact hi)
  have hdl' : DL (s.g.set "qhead" ((s.cpu k).l "ei") ((s.cpu k).l "et"))
      (setQ Q ((s.cpu k).l "ei") (Q ((s.cpu k).l "ei") ++ [(s.cpu k).l "et"]))
      (XR { g := s.g.set "qhead" ((s.cpu k).l "ei") ((s.cpu k).l "et"),
            cpu := upd s.cpu k { s.cpu k with pc := (s.cpu k).pc + 1 }, ctx := s.ctx }) := by
    refine (JD.toDL hj hd).append hfk.2.1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have := hqs.chain ((s.cpu k).l "ei"); rw [upd_same] at this; rw [hQ0]; exact this
    · intro j hj0; simp [Store.set_def, hj0]
    · intro j a _ _; simp [Store.set_def]
    · intro j; simp [Store.set_def]
    · intro b; simp [Store.set_def]
    · intro τ; simp [Store.set_def]
    · intro τ; simp [Store.set_def]
    · intro _; rw [hQ0]; simpa using hpv0
    · exact ⟨k, by dsimp only; rw [upd_same]; exact ⟨rfl, by dsimp only; omega⟩⟩
    · exact ⟨k, by dsimp only; rw [upd_same]; exact ⟨rfl, by dsimp only; omega⟩⟩
    · intro i h; exact ex_role (P := stale) (fun h => by unfold stale at h; omega) h
    · intro b h; exact ex_role (P := prevX) (fun h => by unfold prevX at h; omega) h
    · intro τ h; exact ex_role (P := linkX) (fun h => by unfold linkX at h; omega) h
    · intro τ h; exact ex_role (P := unlX) (fun h => by unfold unlX linkX at h; omega) h
  have hQ' : Q' = setQ Q ((s.cpu k).l "ei") (Q ((s.cpu k).l "ei") ++ [(s.cpu k).l "et"]) :=
    funext fun j => Chain.unique (fun a b b' h1 h2 => h1.symm.trans h2) (hj'.qs.chain j)
      (hdl'.chain j)
  subst hQ'
  refine JD.rewit hd k _ _ _ hdl' (fun x => by simp [Store.set_def])
    (fun x => by simp [Store.set_def]) (by unfold atHead; dsimp only; omega)
    (by unfold atLinkT; dsimp only; omega) (by unfold atSetOf; dsimp only; omega)
    (twin_link hf' hon) (fun h => by unfold atNx at h; dsimp only at h; omega) ?_
  intro c _ _ L hL
  by_cases e : (s.cpu c).l "pi" = (s.cpu k).l "ei"
  · rw [e, hQ0] at hL; simp at hL
  · exact ⟨L, by rw [setQ_ne _ _ e]; exact hL⟩

/-- `qnext[el] = et` at the tail of a list: the thread is linked. -/
theorem JD.linkT (hj : JQ s Q) (hd : JD s Q) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 55 ∨ (s.cpu k).pc = 104 ∨ (s.cpu k).pc = 230) {Q' : Nat → List Nat}
    (hj' : JQ (step prog s k v) Q') (hon : onQ Q' ((s.cpu k).l "et"))
    (hf' : Fresh (step prog s k v) Q') : JD (step prog s k v) Q' := by
  have hfk := hf k (by unfold siteWin; omega)
  have hq := hj.cpu k
  have hcr := hq.cr_ei (by omega)
  have hn0 := hq.nx0 (by omega)
  obtain ⟨L0, hL0⟩ := hj.qs.head_ne (hq.hdN (by omega))
  obtain ⟨a, ha⟩ := getLast?_of_ne_nil (L := Q ((s.cpu k).l "ei")) (by rw [hL0]; simp)
  have hns : ¬ ∃ c, stale (s.cpu c) ((s.cpu k).l "ei") := by
    rintro ⟨c, hc⟩
    by_cases hck : c = k
    · subst hck; unfold stale at hc; omega
    · have hcc := (hj.cpu c).cr_ei (by unfold stale at hc; omega)
      rw [hc.1] at hcc
      exact hj.cr_ne hck hcc hcr rfl
  have hel : (s.cpu k).l "el" = a := by rw [hq.el (by omega)]; exact hj.qs.tail _ a ha hns
  have ham : a ∈ Q ((s.cpu k).l "ei") := mem_of_getLast? ha
  have hqs := hj.qs.tailLink ha hn0 hfk.1 hfk.2.1
  have e : step prog s k v =
      { g := s.g.set "qnext" ((s.cpu k).l "el") ((s.cpu k).l "et"),
        cpu := upd s.cpu k { s.cpu k with pc := (s.cpu k).pc + 1 }, ctx := s.ctx } := by
    rcases hp with hp | hp | hp <;> step_simp hp prog_eq with [progL]
  rw [e, hel] at hj' hf' ⊢
  have hpv0 : s.g "qprev" ((s.cpu k).l "et") = a := by
    rcases hd.pvT k (by unfold atLinkT; omega) with h | ⟨c0, hne, hw0, he⟩
    · exact h.trans hel
    · exfalso
      have hfc := hf' c0 (by show siteWin (upd s.cpu k _ c0); rw [upd_ne _ _ _ _ hne]; exact hw0)
      obtain ⟨i, hi⟩ := hon
      exact hfc.2.1 i (by
        show (upd s.cpu k _ c0).l "et" ∈ Q' i
        rw [upd_ne _ _ _ _ hne, he]; exact hi)
  have hdl' : DL (s.g.set "qnext" a ((s.cpu k).l "et"))
      (setQ Q ((s.cpu k).l "ei") (Q ((s.cpu k).l "ei") ++ [(s.cpu k).l "et"]))
      (XR { g := s.g.set "qnext" a ((s.cpu k).l "et"),
            cpu := upd s.cpu k { s.cpu k with pc := (s.cpu k).pc + 1 }, ctx := s.ctx }) := by
    refine (JD.toDL hj hd).append hfk.2.1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have := hqs.chain ((s.cpu k).l "ei"); rw [upd_same] at this; exact this
    · intro j _; simp [Store.set_def]
    · intro j x hj0 hx
      have hne : x ≠ a := fun e' => hj0 (hj.qs.disj _ _ _ hx (e' ▸ ham))
      simp [Store.set_def, hne]
    · intro j; simp [Store.set_def]
    · intro b; simp [Store.set_def]
    · intro τ; simp [Store.set_def]
    · intro τ; simp [Store.set_def]
    · intro _; rw [ha]; simpa using hpv0
    · exact ⟨k, by dsimp only; rw [upd_same]; exact ⟨rfl, by dsimp only; omega⟩⟩
    · exact ⟨k, by dsimp only; rw [upd_same]; exact ⟨rfl, by dsimp only; omega⟩⟩
    · intro i h; exact ex_role (P := stale) (fun h => by unfold stale at h; omega) h
    · intro b h; exact ex_role (P := prevX) (fun h => by unfold prevX at h; omega) h
    · intro τ h; exact ex_role (P := linkX) (fun h => by unfold linkX at h; omega) h
    · intro τ h; exact ex_role (P := unlX) (fun h => by unfold unlX linkX at h; omega) h
  have hQ' : Q' = setQ Q ((s.cpu k).l "ei") (Q ((s.cpu k).l "ei") ++ [(s.cpu k).l "et"]) :=
    funext fun j => Chain.unique (fun a b b' h1 h2 => h1.symm.trans h2) (hj'.qs.chain j)
      (hdl'.chain j)
  subst hQ'
  refine JD.rewit hd k _ _ _ hdl' (fun x => by simp [Store.set_def])
    (fun x => by simp [Store.set_def]) (by unfold atHead; dsimp only; omega)
    (by unfold atLinkT; dsimp only; omega) (by unfold atSetOf; dsimp only; omega)
    (twin_link hf' hon) (fun h => by unfold atNx at h; dsimp only at h; omega) ?_
  intro c _ _ L hL
  by_cases e : (s.cpu c).l "pi" = (s.cpu k).l "ei"
  · exact ⟨L ++ [(s.cpu k).l "et"], by rw [e, setQ_same, ← e, hL]; rfl⟩
  · exact ⟨L, by rw [setQ_ne _ _ e]; exact hL⟩

/-- `qhead[pi] = nx`: the pop. -/
theorem JD.pop (hj : JQ s Q) (hd : JD s Q) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 149) {Q' : Nat → List Nat}
    (hj' : JQ (step prog s k v) Q') : JD (step prog s k v) Q' := by
  have hq := hj.cpu k
  have hfn := hq.fnd (Or.inr (Or.inr hp))
  have hcr := hfn.cr (by omega)
  have hnx := hq.nx hp
  have hhd := hfn.2.2.2.2
  obtain ⟨h', L, eL, hr, hc⟩ := (hj.qs.chain ((s.cpu k).l "pi")).uncons (by rw [hhd]; exact hfn.1)
  rw [hhd] at eL hr
  have hnx' : (s.cpu k).l "nx" = h' := hnx.trans hr
  have hqs := hj.qs.pop (i := (s.cpu k).l "pi") hhd hfn.1
  have e : step prog s k v =
      { g := s.g.set "qhead" ((s.cpu k).l "pi") ((s.cpu k).l "nx"),
        cpu := upd s.cpu k { s.cpu k with pc := 149 + 1 }, ctx := s.ctx } := by
    step_simp hp prog_eq with [progL]
  rw [e] at hj' ⊢
  have hdl' : DL (s.g.set "qhead" ((s.cpu k).l "pi") ((s.cpu k).l "nx"))
      (setQ Q ((s.cpu k).l "pi") ([] ++ L))
      (XR { g := s.g.set "qhead" ((s.cpu k).l "pi") ((s.cpu k).l "nx"),
            cpu := upd s.cpu k { s.cpu k with pc := 149 + 1 }, ctx := s.ctx }) := by
    refine (JD.toDL hj hd).erase (t := (s.cpu k).l "next") (by simpa using eL)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have := hqs.chain ((s.cpu k).l "pi")
      rw [upd_same, eL, ← hnx] at this
      exact this
    · intro j hj0; simp [Store.set_def, hj0]
    · intro j a _ _; simp [Store.set_def]
    · intro j; simp [Store.set_def]
    · intro b; simp [Store.set_def]
    · intro τ; simp [Store.set_def]
    · intro τ; simp [Store.set_def]
    · exact ⟨k, by dsimp only; rw [upd_same]; exact Or.inl ⟨rfl, hfn.1, by dsimp only; omega, by dsimp only; omega⟩⟩
    · intro _ h; exact absurd rfl h
    · intro b y eb
      subst eb
      cases hc with
      | cons hb0 _ _ =>
        exact ⟨k, by dsimp only; rw [upd_same]; exact ⟨hnx', hb0, Or.inl rfl⟩⟩
    · intro i h; exact ex_role (P := stale) (fun h => by unfold stale at h; omega) h
    · intro b h; exact ex_role (P := prevX) (fun h => by unfold prevX at h; omega) h
    · intro τ h; exact ex_role (P := linkX) (fun h => by unfold linkX at h; omega) h
    · intro τ h; exact ex_role (P := unlX) (fun h => by unfold unlX linkX at h; omega) h
  have hQ' : Q' = setQ Q ((s.cpu k).l "pi") ([] ++ L) :=
    funext fun j => Chain.unique (fun a b b' h1 h2 => h1.symm.trans h2) (hj'.qs.chain j)
      (hdl'.chain j)
  subst hQ'
  refine JD.rewit hd k _ _ _ hdl' (fun x => by simp [Store.set_def])
    (fun x => by simp [Store.set_def]) (by unfold atHead; dsimp only; omega)
    (by unfold atLinkT; dsimp only; omega) (by unfold atSetOf; dsimp only; omega) ?_ ?_ ?_
  · rintro c hck _ ⟨c0, hne, hw0, he⟩
    have e0 : c0 ≠ k := fun e' => by subst e'; unfold siteWin at hw0; omega
    refine ⟨c0, hne, ?_⟩
    show siteWin (upd s.cpu k _ c0) ∧ (upd s.cpu k _ c0).l "et" = (upd s.cpu k _ c).l "et"
    rw [upd_ne _ _ _ _ e0, upd_ne _ _ _ _ hck]; exact ⟨hw0, he⟩
  · intro _
    obtain ⟨_, j, hj4, ej⟩ := hcr
    refine ⟨⟨by unfold inCrit; dsimp only; omega, j, hj4, ?_⟩, fun h0 => ?_⟩
    · have l1 : lq { s.cpu k with pc := 149 + 1 } = (s.cpu k).l "q" := by
        unfold lq; dsimp only; split <;> first | rfl | omega
      have l2 : lq (s.cpu k) = (s.cpu k).l "q" := by unfold lq; split <;> first | rfl | omega
      rw [l1, ← l2]; exact ej
    · show ∃ L', setQ Q ((s.cpu k).l "pi") ([] ++ L) ((s.cpu k).l "pi") = (s.cpu k).l "nx" :: L'
      rw [setQ_same]
      cases hc with
      | nil => exact absurd hnx' h0
      | cons _ _ _ => exact ⟨_, by rw [hnx']; rfl⟩
  · intro c hck hc L1 hL1
    have hne : (s.cpu c).l "pi" ≠ (s.cpu k).l "pi" := fun e' =>
      hj.cr_ne hck (hd.nxh c hc).1 hcr e'
    exact ⟨L1, by rw [setQ_ne _ _ hne]; exact hL1⟩

/-! ## The step theorem -/

/-- **`JD` is kept by every step**, beside `JQ`, given what `JQ`
needs of the callers (`Fresh`) before the step and after it. -/
theorem JD_step (hj : JQ s Q) (hd : JD s Q) (hf : Fresh s Q) (k : Fin n) (v : Nat) :
    ∃ Q', JQ (step prog s k v) Q' ∧ Qrel s k Q Q' ∧
      (Fresh (step prog s k v) Q' → JD (step prog s k v) Q') := by
  obtain ⟨Q', hj', hq⟩ := JQ_step hj hf k v
  refine ⟨Q', hj', hq, fun hf' => ?_⟩
  by_cases hH : (s.cpu k).pc = 51 ∨ (s.cpu k).pc = 100 ∨ (s.cpu k).pc = 226
  · have hon : onQ Q' ((s.cpu k).l "et") := by
      unfold Qrel at hq
      split at hq
      · exact (hq _).2 (Or.inr rfl)
      · omega
    exact hd.linkH hj hf k v hH hj' hon hf'
  by_cases hT : (s.cpu k).pc = 55 ∨ (s.cpu k).pc = 104 ∨ (s.cpu k).pc = 230
  · have hon : onQ Q' ((s.cpu k).l "et") := by
      unfold Qrel at hq
      split at hq
      · exact (hq _).2 (Or.inr rfl)
      · omega
    exact hd.linkT hj hf k v hT hj' hon hf'
  by_cases hP : (s.cpu k).pc = 149
  · exact hd.pop hj k v hP hj'
  have hQ : Q' = Q := by
    unfold Qrel at hq
    split at hq
    · omega
    · first
      | exact hq
      | (split at hq
         · omega
         · exact hq)
  subst hQ
  by_cases h50 : (s.cpu k).pc = 50 ∨ (s.cpu k).pc = 99 ∨ (s.cpu k).pc = 225
  · exact hd.s50 hj hf k v h50
  by_cases h54 : (s.cpu k).pc = 54 ∨ (s.cpu k).pc = 103 ∨ (s.cpu k).pc = 229
  · exact hd.s54 hj hf k v h54
  by_cases h57 : (s.cpu k).pc = 57 ∨ (s.cpu k).pc = 106 ∨ (s.cpu k).pc = 232
  · exact hd.s57 hj hf k v h57
  by_cases h58 : (s.cpu k).pc = 58 ∨ (s.cpu k).pc = 107 ∨ (s.cpu k).pc = 233
  · exact hd.s58 hj hf k v h58
  by_cases h151 : (s.cpu k).pc = 151
  · exact hd.s151 hj hf k v h151
  by_cases h153 : (s.cpu k).pc = 153
  · exact hd.s153 hj hf k v h153
  exact hd.keep hj hf k v (by unfold WR; omega) (by unfold WIT; omega)

/-- Initially: no thread is on a list and every word is 0. -/
theorem JD_init : JD (init n) (fun _ => []) where
  mirror := fun i l1 b l2 e _ => by simp at e
  memOf := fun q p τ _ hm _ => by simp at hm
  ofMem := fun τ h0 _ => by simp [init] at h0
  pvH := fun c hc => by simp [init, atHead] at hc
  pvT := fun c hc => by simp [init, atLinkT] at hc
  lv := fun c hc => by simp [init, atSetOf] at hc
  nxh := fun c hc => by simp [init, atNx] at hc

/-- **Of every reachable state**: the loop's program keeps the list
facts the requeue reads, at the witness of `JQ`. `Fresh` is the
loop's own theorem of every reachable state (scheduler/
whole3_r.lean, `fresh_of`, across the simulation), at the same
witness, the forward chains being unique. -/
theorem jd_reach (hn : n ≤ Scheduler.Loop.NCPU) {c : Sys n} (h : Reach prog (init n) c) :
    ∃ Q, JQ c Q ∧ JD c Q := by
  have hfresh : ∀ {c : Sys n}, Reach prog (init n) c → ∀ Q, JQ c Q → Fresh c Q := by
    intro c hr Q hjq
    obtain ⟨a, ha, he, _, Q0, L, hJ, hW, _, h2, hLQ⟩ := rel_reach hn hr
    have hf0 := fresh_of he hJ hW h2 hLQ (Scheduler.Loop.inv_reach hn ha)
    have : Q0 = Q := funext fun j =>
      Chain.unique (fun a b b' h1 h2 => h1.symm.trans h2) (hJ.qs.chain j) (hjq.qs.chain j)
    exact this ▸ hf0
  induction h with
  | refl => exact ⟨_, JQ_init, JD_init⟩
  | next k v hr ih =>
    obtain ⟨Q, hj, hd⟩ := ih
    obtain ⟨Q', hj', _, hd'⟩ := JD_step hj hd (hfresh hr Q hj) k v
    exact ⟨Q', hj', hd' (hfresh (Reach.next k v hr) Q' hj')⟩

/-- info: 'Scheduler.Whole3.jd_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms jd_reach

end Scheduler.Whole3
