-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import model.Tactics
import concurrency.adaptive

/-!
# concurrency/adaptive_spec.lean

The adaptive lock's specification for its clients (PLAN.md, item 7d),
and the first client, a counter under the lock, proved against the
specification and carried to the real bodies by model/Refine.lean.

To a client, `adaptive_acquire(l)` is a CAS loop on the owner word and
`adaptive_release(l)` is the store of THREAD_NONE to it: `absAcquire`
and `absRelease`. The real bodies (concurrency/adaptive.lean, `acquire`
and `release`) touch the owner word at exactly those instructions and
otherwise only the lock's private words (waiters, the chain locks, the
turnstile's words, the thread states), so a program that inlines the
real bodies stutter-refines the same program with the abstract ones:
`Reach_refines`, checked instruction by instruction by `decide`. The
client proves its invariant over the abstract program (eighteen
instructions here) and reads it off the concrete one (seventy-nine).

The private words and locals, which a client's projection drops, are
listed at `rmapOf`; a client keeps its own words and locals, the owner
word and `current`. A client's locals must not collide with the
bodies' (`me`, `self`, `old`, `st`, `b`, `tk`, `sv`, `st2`, `w`,
`more`, `cnt`, `t`, `m`, `wo`); `me`, `self` and `old` are shared
with the abstract body and kept.

What this does not carry over is liveness: a concrete body that
blocks forever is a stutter. That the lock does wake its waiters is
adaptive_step.lean's wake_finds_blocked and waiters_flagged.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.Adaptive.Spec
open Model Concurrency.Adaptive

variable {n : Nat} {s : Sys n}

/-! ## The specification -/

/-- `adaptive_acquire(l)` to a client: become the owner. -/
def absAcquire : Stmt :=
  .block (
  .seq (.assign "me" .cpu)
  (.seq (.load "self" (curOf (.var "me")))
        (.«while» .tt
          (.seq (.cas "old" (ownerOf (.var "l")) cNONE (.var "self"))
                (.ite (.eq (.var "old") cNONE) .ret .skip)))))

/-- `adaptive_release(l)` to a client: stop being the owner. -/
def absRelease : Stmt := .xchg "_" (ownerOf (.var "l")) cNONE

/-- The lock's private words: what a client's projection drops. -/
def privateWords : List String :=
  ["waiters", "state", "onts", "nwait", "blk", "lk_next", "lk_owner"]
/-- The bodies' private locals. -/
def privateLocals : List String :=
  ["st", "b", "tk", "sv", "st2", "w", "more", "cnt", "t", "m", "wo", "_"]

/-- The pc map of the real `acquire` body, relative to its base in the
concrete program and to the abstract body's base in the abstract one
(the abstract body is eight instructions: me, self, the loop head, the
CAS, the test, the return, a dead jump, the loop back). -/
def acquireMap : List Nat :=
  [0, 1, 2, 3, 4, 5, 7, 7, 7, 7, 7, 7, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 5, 5, 5, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]
/-- The pc map of the real `release` body: the exchange, then stutters
at the abstract body's end. -/
def releaseMap : List Nat := 0 :: List.replicate 31 1

/-! ## The first client: a counter under the lock -/

def cntOf (l : Expr) : Ref := Ref.at "cnt" l

/-- Every CPU, forever: pick a lock, take it, bump its counter, drop it. -/
def client (acq rel : Stmt) : Stmt :=
  .seq initCpu
    (.«while» .tt
      (.seq (.choose "l" (.lit NLOCKS))
      (.seq (.assign "l" (.add (.var "l") (.lit 1)))
      (.seq (.call "adaptive_acquire(l)" acq)
      (.seq (.label "crit")
      (.seq (.load "c" (cntOf (.var "l")))
      (.seq (.store (cntOf (.var "l")) (.add (.var "c") (.lit 1)))
            (.call "adaptive_release(l)" rel))))))))

/-- The concrete program: the real bodies inlined, as the C has them. -/
def progC : List Instr := compile (client acquire release) 0
/-- The abstract program: the specifications inlined. -/
def progA : List Instr := compile (client absAcquire absRelease) 0

theorem progA_eq : progA =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 18,   -- 2
      .choose "l" (.lit 3),   -- 3
      .assign "l" (.add (.var "l") (.lit 1)),   -- 4
      .assign "me" .cpu,   -- 5
      .load "self" (Ref.at "current" (.var "me")),   -- 6
      .br .tt 13,   -- 7
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 8
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 12,   -- 9
      .jmp 13,   -- 10
      .jmp 12,   -- 11
      .jmp 7,   -- 12
      .label "crit",   -- 13
      .load "c" (Ref.at "cnt" (.var "l")),   -- 14
      .store (Ref.at "cnt" (.var "l")) (.add (.var "c") (.lit 1)),   -- 15
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 16
      .jmp 2   -- 17
    ] := by
  decide

/-- The pc map of the whole concrete program: the client's own
instructions shift by the bodies' sizes, the bodies by their maps.
Concrete 5..42 is `acquire`, 46..77 is `release`. -/
def phiTable : List Nat :=
  [0, 1, 2, 3, 4] ++ acquireMap.map (· + 5) ++ [13, 14, 15] ++ releaseMap.map (· + 16) ++ [17, 18]

def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "owner" || w == "cnt"
    keepL := fun x => x == "l" || x == "c" || x == "me" || x == "self" || x == "old"
    φ := fun p => phiTable.getD p 18 }

theorem respects_ok : respects rmap progA = true := by decide
theorem sim_ok : simOK rmap progC progA = true := by decide

/-! ## The client's invariant, over the abstract program -/

/-- This CPU's thread is the owner of its lock: from the successful
CAS to the release. -/
def holdsA (c : Cpu) : Prop :=
  (c.pc = 9 ∧ c.l "old" = 0) ∨ c.pc = 10 ∨ (13 ≤ c.pc ∧ c.pc ≤ 16)

structure CpuOK (g : Store) (c : Cpu) : Prop where
  cur   : 1 ≤ c.pc → g "current" c.id = c.id + 1
  me    : 6 ≤ c.pc → c.l "me" = c.id
  self  : 7 ≤ c.pc → c.l "self" = c.id + 1
  holds : holdsA c → g "owner" (c.l "l") = c.id + 1

structure Inv (s : Sys n) : Prop where
  ids : ∀ c, (s.cpu c).id = c.val
  cpu : ∀ c, CpuOK s.g (s.cpu c)

theorem inv_init : Inv (init n) where
  ids := fun _ => rfl
  cpu := fun c => by constructor <;> simp [init, holdsA]

/-- Another CPU's step keeps this CPU's clauses if it leaves this CPU's
`current` word alone and, while this CPU holds, its lock's owner word. -/
theorem CpuOK.frame {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (hcur : g' "current" c.id = g "current" c.id)
    (hown : holdsA c → g' "owner" (c.l "l") = g "owner" (c.l "l")) : CpuOK g' c where
  cur := fun hp => by rw [hcur]; exact h.cur hp
  me := h.me
  self := h.self
  holds := fun hh => by rw [hown hh]; exact h.holds hh

theorem ids_upd' (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id) :
    ∀ c, (upd s.cpu k c' c).id = c.val := by
  intro c; by_cases hck : c = k
  · subst hck; simp [upd_same, hid, h.ids]
  · simp [upd_ne _ _ _ _ hck, h.ids]

theorem id_ne (h : Inv s) {c k : Fin n} (hck : c ≠ k) : (s.cpu c).id ≠ (s.cpu k).id := by
  rw [h.ids, h.ids]; exact fun e => hck (Fin.ext e)

/-- Two holders of one lock are one CPU. -/
theorem mutex_abs (h : Inv s) (c c' : Fin n) (hc : holdsA (s.cpu c)) (hc' : holdsA (s.cpu c'))
    (hl : (s.cpu c).l "l" = (s.cpu c').l "l") : c = c' := by
  have h1 := (h.cpu c).holds hc
  have h2 := (h.cpu c').holds hc'
  rw [hl, h2, h.ids, h.ids] at h1
  exact Fin.ext (by omega)

set_option hygiene false in
/-- A pc that touches neither `current` nor `owner`: the mover's own
clauses by arithmetic, the others by `frame`. -/
macro "spec_plain " hp:ident : tactic =>
  `(tactic| (step_simp $hp progA_eq with [curOf, ownerOf, cntOf, stateOf]
             refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
             by_cases hck : c = k
             · rw [hck]; simp only [upd_same]
               have ⟨kcur, kme, kself, kholds⟩ := hk
               constructor <;> intro hh <;>
                 simp only [$hp:ident, holdsA, upd_apply, Store.set_def, String.reduceEq, ↓reduceIte,
                            ite_true, ite_false, true_and, and_true, false_and, and_false, false_or, or_false,
                            NLOCKS] at kcur kme kself kholds hh ⊢ <;>
                 (try simp_all) <;> omega
             · simp only [upd_ne _ _ _ _ hck]
               exact (h.cpu c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])))

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  by_cases h18 : 18 ≤ (s.cpu k).pc
  · step_halted progA progA_eq h (s.cpu k).pc
  pc_cases (s.cpu k).pc : 18 with hp
  · -- pc 0: this CPU's current word
    step_simp hp progA_eq with [curOf, ownerOf, cntOf, stateOf]
    refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
    by_cases hck : c = k
    · rw [hck]; simp only [upd_same]
      constructor <;> intro hh <;> simp [hp, holdsA, upd_apply, Store.set_def] at hh ⊢
    · simp only [upd_ne _ _ _ _ hck]
      exact (h.cpu c).frame (by simp [Store.set_def, id_ne h hck]) (fun _ => by simp [Store.set_def])
  · spec_plain hp   -- pc 1
  · spec_plain hp   -- pc 2
  · spec_plain hp   -- pc 3
  · spec_plain hp   -- pc 4
  · spec_plain hp   -- pc 5
  · spec_plain hp   -- pc 6
  · spec_plain hp   -- pc 7
  · -- pc 8: the CAS
    step_simp hp progA_eq with [curOf, ownerOf, cntOf, stateOf]
    have kself := hk.self (by omega)
    by_cases e : s.g "owner" ((s.cpu k).l "l") = 0
    · simp only [e, ite_true]
      refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
      by_cases hck : c = k
      · rw [hck]; simp only [upd_same]
        have ⟨kcur, kme, kself, kholds⟩ := hk
        constructor <;> intro hh <;>
          simp [hp, holdsA, upd_apply, Store.set_def] at kcur kme kself kholds hh ⊢ <;> omega
      · simp only [upd_ne _ _ _ _ hck]
        refine (h.cpu c).frame (by simp [Store.set_def]) (fun hh => ?_)
        have hc := (h.cpu c).holds hh
        by_cases hl : (s.cpu c).l "l" = (s.cpu k).l "l"
        · rw [hl] at hc; rw [hc] at e; omega
        · simp [Store.set_def, hl]
    · simp only [e, ite_false]
      refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
      by_cases hck : c = k
      · rw [hck]; simp only [upd_same]
        have ⟨kcur, kme, kself, kholds⟩ := hk
        constructor <;> intro hh <;>
          simp [hp, holdsA, upd_apply, Store.set_def] at kcur kme kself kholds hh ⊢ <;> omega
      · simp only [upd_ne _ _ _ _ hck]
        exact (h.cpu c).frame rfl (fun _ => rfl)
  · -- pc 9: the test of the CAS result
    step_simp hp progA_eq with [curOf, ownerOf, cntOf, stateOf]
    refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
    by_cases hck : c = k
    · rw [hck]; simp only [upd_same]
      have ⟨kcur, kme, kself, kholds⟩ := hk
      by_cases e : (s.cpu k).l "old" = 0 <;>
        constructor <;> intro hh <;>
        simp [hp, holdsA, upd_apply, Store.set_def, e] at kcur kme kself kholds hh ⊢ <;>
        omega
    · simp only [upd_ne _ _ _ _ hck]
      exact (h.cpu c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
  · spec_plain hp   -- pc 10
  · spec_plain hp   -- pc 11
  · spec_plain hp   -- pc 12
  · spec_plain hp   -- pc 13
  · spec_plain hp   -- pc 14
  · spec_plain hp   -- pc 15
  · -- pc 16: the release
    step_simp hp progA_eq with [curOf, ownerOf, cntOf, stateOf]
    have kholds := hk.holds (Or.inr (Or.inr ⟨by omega, by omega⟩))
    refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
    by_cases hck : c = k
    · rw [hck]; simp only [upd_same]
      have ⟨kcur, kme, kself, _⟩ := hk
      constructor <;> intro hh <;>
        simp [hp, holdsA, upd_apply, Store.set_def] at kcur kme kself hh ⊢ <;> omega
    · simp only [upd_ne _ _ _ _ hck]
      refine (h.cpu c).frame (by simp [Store.set_def]) (fun hh => ?_)
      have hc := (h.cpu c).holds hh
      by_cases hl : (s.cpu c).l "l" = (s.cpu k).l "l"
      · exfalso; rw [hl, kholds] at hc; exact id_ne h hck (by omega)
      · simp [Store.set_def, hl]
  · spec_plain hp   -- pc 17
  · omega

theorem inv_reach {s : Sys n} (h : Reach progA (init n) s) : Inv s :=
  Reach.inv inv_init (fun s k v hs => inv_step s k v hs) h

/-! ## The theorem, read off the concrete program -/

/-- The client's critical section in the concrete program: the label,
the load and the store between the real `acquire` and `release`. -/
def critC (c : Cpu) : Prop := 43 ≤ c.pc ∧ c.pc ≤ 45

theorem phi_crit {p : Nat} (h : 43 ≤ p ∧ p ≤ 45) : 13 ≤ rmap.φ p ∧ rmap.φ p ≤ 16 := by
  rcases (show p = 43 ∨ p = 44 ∨ p = 45 by omega) with e | e | e <;> subst e <;> decide

/-- No two CPUs are in the critical section of one lock, in the program
that inlines the real adaptive lock: proved against the specification
and carried over by refinement. -/
theorem mutual_exclusion_client {s : Sys n} (h : Reach progC (init n) s) (c c' : Fin n)
    (hc : critC (s.cpu c)) (hc' : critC (s.cpu c')) (hl : (s.cpu c).l "l" = (s.cpu c').l "l") : c = c' := by
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok rfl h
  have hi := inv_reach hr
  have hpc := refines_pc rmap he c
  have hpc' := refines_pc rmap he c'
  have hl1 := refines_local rmap he c (x := "l") (by decide)
  have hl2 := refines_local rmap he c' (x := "l") (by decide)
  refine mutex_abs hi c c' ?_ ?_ (by rw [← hl1, ← hl2]; exact hl)
  · have := phi_crit hc; rw [hpc] at this; exact Or.inr (Or.inr this)
  · have := phi_crit hc'; rw [hpc'] at this; exact Or.inr (Or.inr this)

/-- info: 'Concurrency.Adaptive.Spec.mutual_exclusion_client' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mutual_exclusion_client

end Concurrency.Adaptive.Spec
