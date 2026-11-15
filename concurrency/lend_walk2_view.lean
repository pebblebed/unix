-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import model.Frame
import concurrency.lend_walk2

/-!
# concurrency/lend_walk2_view.lean

The walk with the enrolment count, `prog`, seen as the walk without
it, `prog0`: the link between lend_walk2.lean's two listings, by
which the family's per-pc proofs, which are of `prog0` (namespace
`Base`), are proofs of `prog` (lend_walk2_epoch.lean).

`prog` is `prog0` with three instructions made jumps to nine appended
ones. `seenPc` reads each appended pc as the pc of `prog0` it stands
for, by the state it leaves:

    259, 260   34   `on[self]` written, `ts` not
    261        35   `ts` written
    262, 263   133  `on[o]` not read
    264 to 266 151  `m` read, l2's chain held
    267        152  `m` found not `l2`, on the way out

and `seen s` is `s` with every CPU's pc so read and the count's own
state dropped: the `ep` words and the locals `e0`, `e1` and `en`
read as 0 (model/Refine.lean's `absS`).

`seen_step` is the whole link. A step of `prog` is, seen,

  * nothing (the jumps to and from the appended pcs, the count's
    fetch-and-add, the two reads of the count, the comparison that
    finds the count as it was), or
  * the step of `prog0` (every other instruction, by a check of the
    two texts, `sim_tbl`: 259 and the appended `ts = l` and the
    appended copy of 151's branch among them), or
  * at 265 with the count changed, `leave`: a CPU at 151 put at 152
    with nothing else changed. `prog0` does that only when `m` is not
    `l2`; here the walk also ends when `m` is `l2` and the thread it
    lent to has enrolled afresh. This is the one step of `prog` that
    `prog0` cannot make, and each invariant of `prog0` is proved
    across it by itself (`Base.inv_leave`, `cov_leave`, `cnt_leave`,
    `lvl_leave`, and `hop_leave`, whose witness
    lend_walk2_epoch.lean keeps fresh).

So an invariant of `prog0`'s states that every step of `prog0` and
`leave` keep holds of `seen s` for every state `s` that `prog`
reaches (`seen_reach`).
-/

set_option warningAsError true

namespace Concurrency.LendWalk2
open Model

variable {n : Nat}

/-- The pc of `prog0` that a pc of `prog` stands for. -/
def seenPc (p : Nat) : Nat :=
  if p < 259 then p else if p < 261 then 34 else if p = 261 then 35 else
  if p < 264 then 133 else if p < 267 then 151 else if p = 267 then 152 else p

/-- What `prog0`'s proofs keep of a state of `prog`: every word but
the count, every local but the count's three, the pc through
`seenPc`. -/
def cm : RMap where
  keepW := fun w => w != "ep"
  keepL := fun x => x != "e0" && x != "e1" && x != "en"
  φ := seenPc

/-- A CPU of `prog` as `prog0`'s proofs read it. -/
def seenC (c : Cpu) : Cpu := cm.abs c

/-- A state of `prog` as `prog0`'s proofs read it. -/
def seen (s : Sys n) : Sys n := cm.absS s

/-! ## Reading `seen` -/

theorem seen_cpu (s : Sys n) (c : Fin n) : (seen s).cpu c = seenC (s.cpu c) := rfl
theorem seenC_pc (c : Cpu) : (seenC c).pc = seenPc c.pc := rfl
theorem seenC_id (c : Cpu) : (seenC c).id = c.id := rfl

/-- A word that is not the count is as it is. -/
theorem seen_g (s : Sys n) {w : String} (h : w ≠ "ep") : (seen s).g w = s.g w := by
  funext i; simp [seen, RMap.absS, RMap.store, cm, h]

/-- A local that is not the count's is as it is. -/
theorem seenC_l (c : Cpu) {x : String} (h0 : x ≠ "e0") (h1 : x ≠ "e1") (h2 : x ≠ "en") :
    (seenC c).l x = c.l x := by
  simp [seenC, RMap.abs, RMap.locals, cm, h0, h1, h2]

theorem seenPc_lt {p : Nat} (h : p < 259) : seenPc p = p := by simp [seenPc, h]

/-- A pc of `prog` stands for a pc of `prog0`. -/
theorem seenPc_le {p : Nat} (h : p ≤ 267) : seenPc p ≤ 258 := by
  unfold seenPc; (repeat' split) <;> omega

/-- And only a pc of `prog` does. -/
theorem le_of_seenPc {p : Nat} (h : seenPc p ≤ 258) : p ≤ 267 := by
  unfold seenPc at h; (repeat' split at h) <;> omega

theorem seen_init : seen (init n) = init n := by
  refine Sys.ext' ?_ ?_ ?_
  · funext w i; simp [seen, RMap.absS, RMap.store, init]
  · funext i; simp only [seen, RMap.absS, RMap.abs, init]
    refine Cpu.ext' (by simp [cm, seenPc]) rfl ?_
    funext x; simp [RMap.locals]
  · funext t; simp only [seen, RMap.absS, RMap.absT, init]
    have hl : cm.locals (fun _ => 0) = fun _ => 0 := by funext x; simp [RMap.locals]
    rw [hl]; simp [cm, seenPc]

/-! ## The two texts -/

set_option maxRecDepth 100000 in
/-- Every instruction of `prog` but two changes nothing `prog0` has,
or is `prog0`'s instruction at the pc it stands for: the two texts,
read by the kernel. The two are the comparison at 265 and the test
of the test's `while (true)` at 4, whose target, never taken, is the
end of `prog0` and so the first appended pc. -/
theorem sim_tbl : allPcs prog 268 (fun p => p == 4 || p == 265)
    (fun p ins => stutterOK cm p ins || matchOK cm prog0 p ins) = true := by
  rw [prog_eq, prog0_eq]; decide +kernel

set_option maxRecDepth 100000 in
/-- `prog0` writes nothing of the count's. -/
theorem base_keeps : prog0.all (fun ins => ins.plain && ins.keepsW "ep" &&
    decide (ins.def? ≠ some "e0") && decide (ins.def? ≠ some "e1") &&
    decide (ins.def? ≠ some "en")) = true := by
  rw [prog0_eq]; decide +kernel

/-- So a step of `prog0` from a state without the count's state is
one. -/
theorem proj_fix (s : Sys n) (k : Fin n) (v : Nat) :
    cm.projS (step prog0 (seen s) k v) = step prog0 (seen s) k v := by
  cases hi : prog0[((seen s).cpu k).pc]? with
  | none => rw [step_none hi]; exact cm.projS_absS s
  | some ins =>
    have hk := List.all_eq_true.1 base_keeps ins (List.mem_of_getElem? hi)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨⟨⟨⟨hpl, hw⟩, h0⟩, h1⟩, h2⟩ := hk
    rw [step_plain hi hpl]
    refine Sys.ext' ?_ ?_ ?_
    · funext w i
      show (if cm.keepW w then (execInstr _ _ v ins).1 w i else 0) = (execInstr _ _ v ins).1 w i
      by_cases e : w = "ep"
      · subst e
        rw [exec_keepsW hw]
        simp [cm, seen, RMap.absS, RMap.store]
      · simp [cm, e]
    · funext i
      by_cases e : i = k
      · subst e
        show cm.proj (upd _ i _ i) = upd _ i _ i
        rw [upd_same]
        refine Cpu.ext' rfl rfl ?_
        funext x
        show (if cm.keepL x then _ else 0) = _
        by_cases hx : cm.keepL x = true
        · simp [hx]
        · have hx' : x = "e0" ∨ x = "e1" ∨ x = "en" := by
            simp only [cm, Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, Classical.not_not] at hx
            by_cases a : x = "e0"
            · exact Or.inl a
            · by_cases b : x = "e1"
              · exact Or.inr (Or.inl b)
              · exact Or.inr (Or.inr (hx ⟨a, b⟩))
          simp only [hx, Bool.false_eq_true, ite_false]
          rcases hx' with rfl | rfl | rfl
          · rw [Wait.exec_keeps _ _ _ h0]; simp [seen, RMap.absS, RMap.abs, RMap.locals, cm]
          · rw [Wait.exec_keeps _ _ _ h1]; simp [seen, RMap.absS, RMap.abs, RMap.locals, cm]
          · rw [Wait.exec_keeps _ _ _ h2]; simp [seen, RMap.absS, RMap.abs, RMap.locals, cm]
      · show cm.proj (upd _ k _ i) = upd _ k _ i
        rw [upd_ne _ _ _ _ e]
        exact cm.proj_abs _
    · funext t
      exact cm.projT_absT _

/-! ## A step of `prog`, seen -/

set_option maxRecDepth 100000 in
/-- **The link.** A step of `prog`, seen, is nothing, or the step of
`prog0`, or, at the comparison that finds the count changed,
`leave`. -/
theorem seen_step (s : Sys n) (k : Fin n) (v : Nat) :
    seen (step prog s k v) = seen s ∨
    seen (step prog s k v) = step prog0 (seen s) k v ∨
    ((s.cpu k).pc = 265 ∧ (s.cpu k).l "e1" ≠ (s.cpu k).l "e0" ∧
      seen (step prog s k v) = leave (seen s) k) := by
  by_cases hp : (s.cpu k).pc = 265
  · by_cases he : (s.cpu k).l "e1" = (s.cpu k).l "e0"
    · left
      step_simp hp prog_eq
      simp only [beq_iff_eq, he, ite_true]
      refine Sys.ext' rfl ?_ rfl
      funext i
      by_cases e : i = k
      · subst e
        simp [seen, RMap.absS, RMap.abs, upd_same, hp, cm, seenPc]
      · simp [seen, RMap.absS, upd_ne _ _ _ _ e]
    · right; right
      refine ⟨hp, he, ?_⟩
      step_simp hp prog_eq
      simp only [beq_iff_eq, he, ite_false]
      refine Sys.ext' rfl ?_ rfl
      funext i
      by_cases e : i = k
      · subst e
        simp [seen, leave, RMap.absS, RMap.abs, upd_same, cm, seenPc]
      · simp [seen, leave, RMap.absS, upd_ne _ _ _ _ e]
  · by_cases hp4 : (s.cpu k).pc = 4
    · right; left
      have hp' : ((seen s).cpu k).pc = 4 := by rw [seen_cpu, seenC_pc, hp4]; rfl
      step_simp hp4 prog_eq
      step_simp hp' prog0_eq
      refine Sys.ext' rfl ?_ rfl
      funext i
      by_cases e : i = k
      · subst e
        simp [seen, RMap.absS, RMap.abs, upd_same, hp4, cm, seenPc]
      · simp [seen, RMap.absS, upd_ne _ _ _ _ e]
    by_cases hlt : (s.cpu k).pc < 268
    · obtain ⟨ins, hi, hok⟩ := allPcs_get sim_tbl hlt (by simp [hp, hp4])
      rcases Bool.or_eq_true _ _ ▸ hok with hs | hm
      · exact Or.inl (stutter_sound cm hi hs)
      · right; left
        have := match_sound cm (v := v) hi hm
        rw [show cm.absS s = seen s from rfl, proj_fix] at this
        exact this
    · left
      have hnone : prog[(s.cpu k).pc]? = none := by
        rw [List.getElem?_eq_none_iff, prog_length]; omega
      rw [step_none hnone]

set_option maxRecDepth 100000 in
/-- The count's fetch-and-add and the walker's first read of it
change nothing `prog0` has. -/
theorem stut_tbl : allPcs prog 268 (fun p => !(p == 259 || p == 262))
    (fun p ins => stutterOK cm p ins) = true := by
  rw [prog_eq]; decide +kernel

/-- So, seen, they are no step. -/
theorem seen_count (s : Sys n) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 259 ∨ (s.cpu k).pc = 262) : seen (step prog s k v) = seen s := by
  have hlt : (s.cpu k).pc < 268 := by omega
  have hx : (!((s.cpu k).pc == 259 || (s.cpu k).pc == 262)) = false := by
    rcases hp with h | h <;> simp [h]
  obtain ⟨ins, hi, hok⟩ := allPcs_get stut_tbl hlt hx
  exact stutter_sound cm hi hok

/-- An invariant of `prog0`'s states that every step of `prog0` and
`leave` keep holds, seen, of every state `prog` reaches. `Q` is what
the proof may use of the state itself at the comparison. -/
theorem seen_reach {P : Sys n → Prop} (h0 : P (init n))
    (hstep : ∀ t k v, P t → P (step prog0 t k v))
    (hleave : ∀ t k, P t → (t.cpu k).pc = 151 → P (leave t k))
    {s : Sys n} (h : Reach prog (init n) s) : P (seen s) := by
  induction h with
  | refl => rw [seen_init]; exact h0
  | next k v _ ih =>
    rcases seen_step _ k v with e | e | ⟨hp, _, e⟩
    · rw [e]; exact ih
    · rw [e]; exact hstep _ k v ih
    · rw [e]; exact hleave _ k ih (by rw [seen_cpu, seenC_pc, hp]; rfl)

end Concurrency.LendWalk2
