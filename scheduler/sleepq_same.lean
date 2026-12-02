-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.sleepq
import model.Run

set_option warningAsError true

namespace Scheduler.Sleepq
open Model Run

/-- Called with the source lock held after the wake share. Each matching
waiter stays on its channel, including one whose kick is in flight. -/
private def countMore : Cond := .and (.ne (v "nc") NONE) (.lt (v "moved") (v "nmove"))

private def countOne : Stmt := seqs [
  .load "wa" (wcaOf (v "nc")),
  .load "wb" (wcbOf (v "nc")),
  .ite (.and (.eq (v "wa") (v "c.a")) (.eq (v "wb") (v "c.b")))
    (.assign "moved" (.add (v "moved") (.lit 1))) .skip,
  .load "nc" (nxtOf (v "nc"))]

def countSame : Stmt := seqs [
  .load "nc" (headOf (v "i")),
  .assign "moved" (.lit 0),
  .«while» countMore countOne,
  .assign "done" (.add (v "done") (v "moved"))]

/-- Dispatch by the full channel key. Different channels can share a bucket. -/
def requeueChannels : Stmt := requeueWith
  (.ite (.and (.eq (v "c.a") (v "d.a")) (.eq (v "c.b") (v "d.b"))) countSame moveWaiters)

/-- Compare both words, including when several channels hash to one lock. -/
def matchesChannel (g : Store) (a b t : Nat) : Bool :=
  g "wca" t == a && g "wcb" t == b

private theorem count_one (id : Nat) (g : Store) (l : String → Nat) :
    ∃ o, Ev id countOne g l o ∧ o.g = g ∧ o.ret = false ∧ o.n ≤ 6 ∧
      o.l "nc" = g "nxt" (l "nc") ∧ o.l "nmove" = l "nmove" ∧
      o.l "c.a" = l "c.a" ∧ o.l "c.b" = l "c.b" ∧ o.l "done" = l "done" ∧
      o.l "moved" = l "moved" + (matchesChannel g (l "c.a") (l "c.b") (l "nc")).toNat := by
  let t := l "nc"
  let reads := upd (upd l "wa" (g "wca" t)) "wb" (g "wcb" t)
  cases hm : matchesChannel g (l "c.a") (l "c.b") t with
  | false =>
    have h : ¬(g "wca" t = l "c.a" ∧ g "wcb" t = l "c.b") := by
      rintro ⟨ha, hb⟩
      simp [matchesChannel, ha, hb] at hm
    refine ⟨⟨g, upd reads "nc" (g "nxt" t), false, 4⟩, ⟨6, ?_⟩, rfl, rfl, by change 4 ≤ 6; decide, ?_⟩
    · dsimp [t] at h
      simp [countOne, seqs, evalS, atom, cpuOf, execInstr, Cond.eval, Expr.eval,
        v, wcaOf, wcbOf, nxtOf, reads, upd, t, h]
    · simp [reads, upd, t]
  | true =>
    have h : g "wca" t = l "c.a" ∧ g "wcb" t = l "c.b" := by
      simpa [matchesChannel] using hm
    refine ⟨⟨g, upd (upd reads "moved" (l "moved" + 1)) "nc" (g "nxt" t), false, 6⟩,
      ⟨6, ?_⟩, rfl, rfl, Nat.le_refl 6, ?_⟩
    · dsimp [t] at h
      simp [countOne, seqs, evalS, atom, cpuOf, execInstr, Cond.eval, Expr.eval,
        v, wcaOf, wcbOf, nxtOf, reads, upd, t, h]
    · simp [reads, upd, t]

private theorem count_loop (id : Nat) (g : Store) (l : String → Nat)
    {xs : List Nat} {head : Nat} (chain : Chain (Nxt g) head xs)
    (cursor : l "nc" = head) (room : l "moved" ≤ l "nmove") :
    ∃ o, Ev id (.«while» countMore countOne) g l o ∧ o.g = g ∧ o.ret = false ∧
      o.n ≤ 8 * xs.length + 1 ∧ o.l "done" = l "done" ∧
      o.l "moved" = min (l "nmove")
        (l "moved" + xs.countP (matchesChannel g (l "c.a") (l "c.b"))) := by
  induction chain generalizing l with
  | nil =>
    have stop : countMore.eval (cpuOf id l) = false := by simp [countMore, Cond.eval, Expr.eval, NONE, v, cpuOf, cursor]
    exact ⟨_, Ev.while_false stop, rfl, rfl, Nat.le_refl 1, rfl, by simp [Nat.min_eq_right room]⟩
  | @cons t next rest nz link _ ih =>
    by_cases full : l "moved" = l "nmove"
    · have stop : countMore.eval (cpuOf id l) = false := by simp [countMore, Cond.eval, Expr.eval, v, cpuOf, full]
      exact ⟨_, Ev.while_false stop, rfl, rfl, by simp, rfl, by simp [full]⟩
    · have lt : l "moved" < l "nmove" := by omega
      have go : countMore.eval (cpuOf id l) = true := by
        simp [countMore, Cond.eval, Expr.eval, v, NONE, cpuOf, cursor, nz, lt]
      obtain ⟨b, hb, bg, br, bn, bc, bl, ba, bb, bd, bm⟩ := count_one id g l
      have bc' : b.l "nc" = next := by rw [bc, cursor]; exact link
      have room' : b.l "moved" ≤ b.l "nmove" := by
        rw [bm, bl]; cases matchesChannel g (l "c.a") (l "c.b") (l "nc") <;> simp <;> omega
      obtain ⟨o, ho, og, ort, on_, od, om⟩ := ih b.l bc' room'
      refine ⟨_, Ev.while_true go hb br (bg ▸ ho), og, ort, ?_, od.trans bd, ?_⟩
      · simp only [List.length_cons]; omega
      · simp only [om, bl, ba, bb, bm, cursor, List.countP_cons]
        cases matchesChannel g (l "c.a") (l "c.b") t <;> simp [Nat.add_assoc, Nat.add_comm]

/-- On the locked bucket chain the emitted self-requeue move share counts up
to its limit, preserves memory, and costs at most eight instructions per
bucket entry plus the loop test and setup. -/
theorem count_same (id : Nat) (g : Store) (l : String → Nat) {xs : List Nat}
    (chain : Chain (Nxt g) (g "head" (l "i")) xs) :
    ∃ o, Ev id countSame g l o ∧ o.g = g ∧ o.ret = false ∧ o.n ≤ 8 * xs.length + 4 ∧
      o.l "done" = l "done" + min (l "nmove") (xs.countP (matchesChannel g (l "c.a") (l "c.b"))) := by
  let start := upd (upd l "nc" (g "head" (l "i"))) "moved" 0
  obtain ⟨o, ho, og, ort, on_, od, om⟩ := count_loop id g start chain rfl (Nat.zero_le _)
  have headRead : Ev id (.load "nc" (headOf (v "i"))) g l _ := ⟨1, rfl⟩
  have zeroed : Ev id (.assign "moved" (.lit 0)) g (upd l "nc" (g "head" (l "i"))) _ := ⟨1, rfl⟩
  have total : Ev id (.assign "done" (.add (v "done") (v "moved"))) o.g o.l _ := ⟨1, rfl⟩
  refine ⟨_, headRead.seq rfl (zeroed.seq rfl (ho.seq ort total)), og, rfl, ?_, ?_⟩
  · change 1 + (1 + (o.n + 1)) ≤ _; omega
  · change o.l "done" + o.l "moved" = _
    simp [od, om, start, upd]

/-- info: 'Scheduler.Sleepq.count_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count_same

end Scheduler.Sleepq
