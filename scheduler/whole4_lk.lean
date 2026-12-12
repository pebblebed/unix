-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_lb

/-!
# scheduler/whole4_lk.lean

The WAKE'S HAND ESTABLISHED and the block, as cases of "every step
keeps R" (Linear PEB-1171): the loop's pcs 25, 30, 31 and 289, at
each of which a seat of the related state takes runqueue3's own
steps, one of them the same store as the loop's. The wake lists
(pcs 78, 91, 94) are not here, nor the theorem over reachable
states, and NO REACHABLE-STATE THEOREM OF THE LISTS FOLLOWS FROM
THIS FILE.

    R_b25    the wake's compare-and-swap of `state[t]`, BLOCKED to
             WAKING. LOST: the word is unchanged, the related state
             is as it was, and the CPU has no hand (`old` is not
             0). WON: the word read BLOCKED in the related state's
             store too, so by `blocked_free` the worker's seat is
             at rest; it walks runqueue3's test to its own
             compare-and-swap (0, 1, 2, 7, 8, 9), wins it on the
             same word (10), and stands at 12 (11): `wake_walk`.
             R's `WakeHand.won` holds from here. THIS IS THE STEP
             THAT ESTABLISHES A WAKE HAND, and with it `oneHand`
             and `offHand` for the thread: `blocked_free` says no
             other CPU had it in hand and the wake lists did not
             hold it.
    R_b30    the base's choice: the seat makes the same choice at
             runqueue3's 12.
    R_b31    the base's store of `prio[t]`: the seat makes the same
             store at 13 and walks 14, 15, 17, 63 to parked
             (`prio_walk`). R's `WakeHand.hand` holds from here.
    R_b289   the block's store of `state[p]`, BLOCKED: the seat
             that runs the thread switched from (not NONE, not the
             idle thread) chooses the block in runqueue3's test,
             makes the same store at 57 and walks to rest
             (`block_walk`). R's `nDone` holds from here.

None of the walks passes runqueue3's pc 72.

## What a wake that wins finds

`blocked_free`, of any state related by R to a state with
runqueue3's invariant: a worker thread whose state word reads
BLOCKED

  - has its worker's seat at rest (`seat_busy`: off rest, R puts
    the seat at 12, 13 or parked, each a role of the invariant for
    the thread, whose state word is then WAKING or RUNNING);
  - is not held by the wake lists (R's `listed` would park the
    seat);
  - is in no CPU's wake hand (`hand_busy`: each hand's clause puts
    the seat off rest);
  - and by `RunQueue3.Inv.blocked_nowhere` of the related state: no
    seat owns it, none is moving it, and it is on no run queue's
    list in that state's store, which is the loop's as runqueue3's
    program sees it.

At 25 the swap wins exactly when that word reads BLOCKED, so this
is what the woken thread is at that pc. The wake lists' half and
"each thread in one place" are to take it from here.

## The store

At 25, 31 and 289 the loop writes a word of runqueue3's vocabulary
and the related state must write the same. The loop's step is read
off the viewed store (scheduler/whole4_lv.lean, `loop_view_reach`),
the seat's off the walk's lemma, and the two are one `Store.set`
of the same word with the same value: the thread is the seat's `t`
by R, the base the seat's `bp` by R.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Scheduler.Whole4
open Model Scheduler.Whole

variable {n m : Nat}

/-! ## The seats' walks with a store -/

/-- A worker's seat from rest through the wake's compare-and-swap,
won: 0, 1 (choosing the wake), 2, 7, 8 (choosing the thread), 9, 10
(the swap), 11. -/
theorem wake_walk {N : Nat} (S : Sys N) (i : Fin N) (hp : (S.cpu i).pc = 0) (u : Nat)
    (hu : u < 64) (hb : S.g "state" (u + 1) = 0) :
    stepsK RunQueue3.prog i S [0, 0, 0, 0, u, 0, 0, 0] =
      { S with
        g := S.g.set "state" (u + 1) 3
        cpu := (upd S.cpu i (walkC (S.cpu i) 12
          (upd (upd (upd (upd (S.cpu i).l "op" 0) "t" u) "t" (u + 1)) "old" 0))) } := by
  have h1 : step RunQueue3.prog S i 0 =
      { S with cpu := upd S.cpu i (walkC (S.cpu i) 1 (S.cpu i).l) } := by
    have := seated_step S i (S.cpu i) (walkC (S.cpu i) 1 (S.cpu i).l) 0
      (ins := .br .tt 191) (by rw [hp, RunQueue3.prog_eq]; rfl) rfl
      (by simp [execInstr, Cond.eval, walkC, hp])
    rw [upd_eq_self] at this; exact this
  have h2 := seated_step S i (walkC (S.cpu i) 1 (S.cpu i).l)
    (walkC (S.cpu i) 2 (upd (S.cpu i).l "op" 0)) 0 (ins := .choose "op" (.lit 3))
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Expr.eval, walkC])
  have h3 := seated_step S i (walkC (S.cpu i) 2 (upd (S.cpu i).l "op" 0))
    (walkC (S.cpu i) 7 (upd (S.cpu i).l "op" 0)) 0 (ins := .br (.eq (.var "op") (.lit 2)) 7)
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Cond.eval, Expr.eval, walkC])
  have h4 := seated_step S i (walkC (S.cpu i) 7 (upd (S.cpu i).l "op" 0))
    (walkC (S.cpu i) 8 (upd (S.cpu i).l "op" 0)) 0 (ins := .br (.eq (.var "op") (.lit 0)) 18)
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Cond.eval, Expr.eval, walkC])
  have h5 := seated_step S i (walkC (S.cpu i) 8 (upd (S.cpu i).l "op" 0))
    (walkC (S.cpu i) 9 (upd (upd (S.cpu i).l "op" 0) "t" u)) u (ins := .choose "t" (.lit 64))
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Expr.eval, walkC, hu])
  have h6 := seated_step S i (walkC (S.cpu i) 9 (upd (upd (S.cpu i).l "op" 0) "t" u))
    (walkC (S.cpu i) 10 (upd (upd (upd (S.cpu i).l "op" 0) "t" u) "t" (u + 1))) 0
    (ins := .assign "t" (.add (.var "t") (.lit 1)))
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Expr.eval, walkC])
  have h7 : step RunQueue3.prog
      { S with cpu := (upd S.cpu i
        (walkC (S.cpu i) 10 (upd (upd (upd (S.cpu i).l "op" 0) "t" u) "t" (u + 1)))) } i 0 =
      { S with
        g := S.g.set "state" (u + 1) 3
        cpu := (upd S.cpu i (walkC (S.cpu i) 11
          (upd (upd (upd (upd (S.cpu i).l "op" 0) "t" u) "t" (u + 1)) "old" 0))) } := by
    rw [step_plain (ins := .cas "old" { name := "state", idx := some (.var "t") } (.lit 0) (.lit 3))
      (by simp only [upd_same]; rw [RunQueue3.prog_eq]; rfl) rfl]
    simp [execInstr, Ref.eval, Expr.eval, walkC, hb, upd_twice]
  have h8 := seated_step { S with g := S.g.set "state" (u + 1) 3 } i
    (walkC (S.cpu i) 11 (upd (upd (upd (upd (S.cpu i).l "op" 0) "t" u) "t" (u + 1)) "old" 0))
    (walkC (S.cpu i) 12 (upd (upd (upd (upd (S.cpu i).l "op" 0) "t" u) "t" (u + 1)) "old" 0)) 0
    (ins := .br (.eq (.var "old") (.lit 0)) 16)
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Cond.eval, Expr.eval, walkC])
  simp only [stepsK_cons, stepsK_nil, h1, h2, h3, h4, h5, h6, h7]
  exact h8

/-- A worker's seat through the base's store to parked: 13 (the
store), 14, 15, 17, 63. -/
theorem prio_walk {N : Nat} (S : Sys N) (i : Fin N) (hp : (S.cpu i).pc = 13) :
    stepsK RunQueue3.prog i S [0, 0, 0, 0, 0] =
      { S with
        g := S.g.set "prio" ((S.cpu i).l "t") ((S.cpu i).l "bp")
        cpu := (upd S.cpu i (walkC (S.cpu i) 151 (upd (S.cpu i).l "mode" 1))) } := by
  have h1 : step RunQueue3.prog S i 0 =
      { S with
        g := S.g.set "prio" ((S.cpu i).l "t") ((S.cpu i).l "bp")
        cpu := upd S.cpu i (walkC (S.cpu i) 14 (S.cpu i).l) } := by
    rw [step_plain (ins := .store { name := "prio", idx := some (.var "t") } (.var "bp"))
      (by rw [hp, RunQueue3.prog_eq]; rfl) rfl]
    simp [execInstr, Ref.eval, Expr.eval, walkC, hp]
  have h2 := seated_step { S with g := S.g.set "prio" ((S.cpu i).l "t") ((S.cpu i).l "bp") } i
    (walkC (S.cpu i) 14 (S.cpu i).l) (walkC (S.cpu i) 15 (upd (S.cpu i).l "mode" 1)) 0
    (ins := .assign "mode" (.lit 1))
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Expr.eval, walkC])
  have h3 := seated_step { S with g := S.g.set "prio" ((S.cpu i).l "t") ((S.cpu i).l "bp") } i
    (walkC (S.cpu i) 15 (upd (S.cpu i).l "mode" 1)) (walkC (S.cpu i) 17 (upd (S.cpu i).l "mode" 1)) 0
    (ins := .jmp 17) (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, walkC])
  have h4 := seated_step { S with g := S.g.set "prio" ((S.cpu i).l "t") ((S.cpu i).l "bp") } i
    (walkC (S.cpu i) 17 (upd (S.cpu i).l "mode" 1)) (walkC (S.cpu i) 63 (upd (S.cpu i).l "mode" 1)) 0
    (ins := .jmp 63) (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, walkC])
  have h5 := seated_step { S with g := S.g.set "prio" ((S.cpu i).l "t") ((S.cpu i).l "bp") } i
    (walkC (S.cpu i) 63 (upd (S.cpu i).l "mode" 1)) (walkC (S.cpu i) 151 (upd (S.cpu i).l "mode" 1)) 0
    (ins := .br (.lt (.lit 1) (.var "mode")) 151)
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Cond.eval, Expr.eval, walkC])
  simp only [stepsK_cons, stepsK_nil, h1]
  rw [h2, h3, h4]; exact h5

/-- A seat running a thread through the block: 51, 52 (choosing
it), 53, 56, 57 (the BLOCKED store), 58, 59, 61, 63, 151, 189 (the
test's choice of a pick's limit, here 0), 190, to rest. -/
theorem block_walk {N : Nat} (S : Sys N) (i : Fin N) (hp : (S.cpu i).pc = 51) :
    stepsK RunQueue3.prog i S [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] =
      { S with
        g := S.g.set "state" ((S.cpu i).l "t") 0
        cpu := (upd S.cpu i
          (walkC (S.cpu i) 0 (upd (upd (upd (S.cpu i).l "b" 1) "mode" 0) "lw" 0))) } := by
  have h1 : step RunQueue3.prog S i 0 =
      { S with cpu := upd S.cpu i (walkC (S.cpu i) 52 (S.cpu i).l) } := by
    have := seated_step S i (S.cpu i) (walkC (S.cpu i) 52 (S.cpu i).l) 0
      (ins := .label "running") (by rw [hp, RunQueue3.prog_eq]; rfl) rfl
      (by simp [execInstr, walkC, hp])
    rw [upd_eq_self] at this; exact this
  have h2 := seated_step S i (walkC (S.cpu i) 52 (S.cpu i).l)
    (walkC (S.cpu i) 53 (upd (S.cpu i).l "b" 1)) 1 (ins := .choose "b" (.lit 3))
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Expr.eval, walkC])
  have h3 := seated_step S i (walkC (S.cpu i) 53 (upd (S.cpu i).l "b" 1))
    (walkC (S.cpu i) 56 (upd (S.cpu i).l "b" 1)) 0 (ins := .br (.eq (.var "b") (.lit 0)) 56)
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Cond.eval, Expr.eval, walkC])
  have h4 := seated_step S i (walkC (S.cpu i) 56 (upd (S.cpu i).l "b" 1))
    (walkC (S.cpu i) 57 (upd (S.cpu i).l "b" 1)) 0 (ins := .br (.eq (.var "b") (.lit 1)) 60)
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Cond.eval, Expr.eval, walkC])
  have h5 : step RunQueue3.prog
      { S with cpu := (upd S.cpu i (walkC (S.cpu i) 57 (upd (S.cpu i).l "b" 1))) } i 0 =
      { S with
        g := S.g.set "state" ((S.cpu i).l "t") 0
        cpu := (upd S.cpu i (walkC (S.cpu i) 58 (upd (S.cpu i).l "b" 1))) } := by
    rw [step_plain (ins := .store { name := "state", idx := some (.var "t") } (.lit 0))
      (by simp only [upd_same]; rw [RunQueue3.prog_eq]; rfl) rfl]
    simp [execInstr, Ref.eval, Expr.eval, walkC, upd_twice, upd_apply]
  have h6 := seated_step { S with g := S.g.set "state" ((S.cpu i).l "t") 0 } i
    (walkC (S.cpu i) 58 (upd (S.cpu i).l "b" 1))
    (walkC (S.cpu i) 59 (upd (upd (S.cpu i).l "b" 1) "mode" 0)) 0
    (ins := .assign "mode" (.lit 0))
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Expr.eval, walkC])
  have h7 := seated_step { S with g := S.g.set "state" ((S.cpu i).l "t") 0 } i
    (walkC (S.cpu i) 59 (upd (upd (S.cpu i).l "b" 1) "mode" 0))
    (walkC (S.cpu i) 61 (upd (upd (S.cpu i).l "b" 1) "mode" 0)) 0
    (ins := .jmp 61) (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, walkC])
  have h8 := seated_step { S with g := S.g.set "state" ((S.cpu i).l "t") 0 } i
    (walkC (S.cpu i) 61 (upd (upd (S.cpu i).l "b" 1) "mode" 0))
    (walkC (S.cpu i) 63 (upd (upd (S.cpu i).l "b" 1) "mode" 0)) 0
    (ins := .jmp 63) (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, walkC])
  have h9 := seated_step { S with g := S.g.set "state" ((S.cpu i).l "t") 0 } i
    (walkC (S.cpu i) 63 (upd (upd (S.cpu i).l "b" 1) "mode" 0))
    (walkC (S.cpu i) 151 (upd (upd (S.cpu i).l "b" 1) "mode" 0)) 0
    (ins := .br (.lt (.lit 1) (.var "mode")) 151)
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Cond.eval, Expr.eval, walkC])
  have h10 := seated_step { S with g := S.g.set "state" ((S.cpu i).l "t") 0 } i
    (walkC (S.cpu i) 151 (upd (upd (S.cpu i).l "b" 1) "mode" 0))
    (walkC (S.cpu i) 189 (upd (upd (S.cpu i).l "b" 1) "mode" 0)) 0
    (ins := .br (.eq (.var "mode") (.lit 1)) 189)
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Cond.eval, Expr.eval, walkC])
  have h11 := seated_step { S with g := S.g.set "state" ((S.cpu i).l "t") 0 } i
    (walkC (S.cpu i) 189 (upd (upd (S.cpu i).l "b" 1) "mode" 0))
    (walkC (S.cpu i) 190 (upd (upd (upd (S.cpu i).l "b" 1) "mode" 0) "lw" 0)) 0
    (ins := .choose "lw" (.lit 4))
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Expr.eval, walkC])
  have h12 := seated_step { S with g := S.g.set "state" ((S.cpu i).l "t") 0 } i
    (walkC (S.cpu i) 190 (upd (upd (upd (S.cpu i).l "b" 1) "mode" 0) "lw" 0))
    (walkC (S.cpu i) 0 (upd (upd (upd (S.cpu i).l "b" 1) "mode" 0) "lw" 0)) 0
    (ins := .jmp 0) (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, walkC])
  simp only [stepsK_cons, stepsK_nil, h1, h2, h3, h4, h5]
  rw [h6, h7, h8, h9, h10, h11]; exact h12

/-! ## A worker's seat off its rest owns the thread -/

/-- **A worker's seat that is not at rest is in a role of
runqueue3's invariant for its thread**, whose state word is then
not BLOCKED: R puts it at 12 or 13 (`arr`) or parked (`pre`), and
nowhere else. -/
theorem seat_busy {Wk : Nat → Prop} {x : Joint n m} {S : Sys (Seats n m)}
    (inv : RunQueue3.Inv S) (h : R Wk x S) (w : Fin Scheduler.Loop.NWORK)
    (hne : ¬ Rest (S.cpu (seatT w))) : S.g "state" (workerOf w) ≠ 0 := by
  have park : Parked (workerOf w) (S.cpu (seatT w)) → S.g "state" (workerOf w) ≠ 0 :=
    fun ⟨p1, p2, p3⟩ => (inv.roles (seatT w)).own_ne_blocked
      (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨p3, Or.inr (Or.inr p1), p2⟩)))))
  rcases h.idleT w hne with ⟨k, hk⟩ | hW
  · rcases hk with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a3⟩ | ⟨a1, a2, a3⟩
    · by_cases c1 : (x.p.cpu k).pc ≤ 30
      · obtain ⟨p1, p2⟩ := (h.hands k w).won ⟨a1, c1, a3, a4⟩
        exact (inv.roles (seatT w)).own_ne_blocked (Or.inl (Or.inl ⟨p2, Or.inr (Or.inl p1)⟩))
      · by_cases c2 : (x.p.cpu k).pc = 31
        · obtain ⟨p1, p2, _⟩ := (h.hands k w).base ⟨c2, a3⟩
          exact (inv.roles (seatT w)).own_ne_blocked
            (Or.inl (Or.inl ⟨p2, Or.inr (Or.inr (Or.inl p1))⟩))
        · exact park ((h.hands k w).hand ⟨Or.inl ⟨by omega, a2⟩, a3⟩)
    · exact park ((h.hands k w).hand ⟨Or.inr ⟨a1, a2⟩, a3⟩)
    · exact park ((h.hands k w).drain (Or.inl ⟨a1, a3⟩))
    · exact park ((h.hands k w).drain (Or.inr ⟨a1, a2, a3⟩))
  · exact park (h.listed w hW)

/-- A CPU with a thread in a wake hand has its worker's seat off
rest. -/
theorem hand_busy {Wk : Nat → Prop} {x : Joint n m} {S : Sys (Seats n m)} (h : R Wk x S)
    (k : Fin n) (w : Fin Scheduler.Loop.NWORK) (hk : inWakeHand (x.p.cpu k) (workerOf w)) :
    ¬ Rest (S.cpu (seatT w)) := by
  intro hr
  have hr' : (S.cpu (seatT w)).pc = 0 := hr
  rcases hk with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a3⟩ | ⟨a1, a2, a3⟩
  · by_cases c1 : (x.p.cpu k).pc ≤ 30
    · have := ((h.hands k w).won ⟨a1, c1, a3, a4⟩).1; omega
    · by_cases c2 : (x.p.cpu k).pc = 31
      · have := ((h.hands k w).base ⟨c2, a3⟩).1; omega
      · have := ((h.hands k w).hand ⟨Or.inl ⟨by omega, a2⟩, a3⟩).1; omega
  · have := ((h.hands k w).hand ⟨Or.inr ⟨a1, a2⟩, a3⟩).1; omega
  · have := ((h.hands k w).drain (Or.inl ⟨a1, a3⟩)).1; omega
  · have := ((h.hands k w).drain (Or.inr ⟨a1, a2, a3⟩)).1; omega

/-- R after a step of CPU `k` that had worker `w`'s thread in a
wake hand and still has. -/
theorem R_in_hand {Wk : Nat → Prop} {x : Joint n m} {S S' : Sys (Seats n m)} (hr : JReach x)
    (h : R Wk x S) (k : Fin n) (v : Nat) (w : Fin Scheduler.Loop.NWORK) (b : Bool)
    (hstore : S'.g = viewG (step prog x.p k v).g)
    (hother : ∀ c : Fin (Seats n m), c ≠ seatT w → c ≠ nSeat b k → c ≠ oSeat b k →
      S'.cpu c = S.cpu c)
    (hin : inWakeHand (x.p.cpu k) (workerOf w))
    (hin' : inWakeHand ((step prog x.p k v).cpu k) (workerOf w))
    (hseat : LoopSeats (step prog x.p k v).g ((step prog x.p k v).cpu k)
      (S'.cpu (nSeat b k)) (S'.cpu (oSeat b k)))
    (hhandw : WakeHand ((step prog x.p k v).cpu k) (workerOf w) (S'.cpu (seatT w))) :
    R Wk { x with p := step prog x.p k v } S' :=
  R_of_hand hr h k v w b hstore hother (fun k' hk' hh => hk' (h.oneHand k' k w hh hin))
    (fun hW => h.offHand w hW k hin) hseat hhandw (fun _ => hin')
    (fun _ hw' => ⟨fun h1 => absurd (workerOf_inj (inWakeHand_unique h1 hin)) hw',
      fun h2 => absurd (workerOf_inj (inWakeHand_unique h2 hin')) hw'⟩)
    (fun _ hw' => WakeHand.vac (fun h2 => hw' (workerOf_inj (inWakeHand_unique h2 hin'))) _)

/-- The worker whose thread a CPU's `t` is, from the compare-and-swap
to the enqueue. -/
theorem worker_t (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (hr : JReach x) (k : Fin n)
    (hp : 25 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 39) :
    ∃ w : Fin Scheduler.Loop.NWORK, workerOf w = (x.p.cpu k).l "t" := by
  have ht := ((more_jreach hn hr) k).t25 (by
    simp only [rT25, Bool.and_eq_true, decide_eq_true_eq]; omega)
  exact ⟨⟨(x.p.cpu k).l "t" - 5, by unfold Scheduler.Loop.NWORK; omega⟩,
     by unfold workerOf Scheduler.Loop.NCPU; simp only []; omega⟩

/-- The clauses a pc outside every range leaves empty. -/
local macro "vac" : tactic => `(tactic| (intro hq'; omega))

/-! ## The base: 30, 31 -/

/-- 30, the base's choice: the worker's seat makes runqueue3's same
choice at its 12. -/
theorem R_b30 (hn : n ≤ Scheduler.Loop.NCPU) {Wk : Nat → Prop} {x : Joint n m}
    {S : Sys (Seats n m)} (hr : JReach x) (inv : RunQueue3.InvL S) (h : R Wk x S) (k : Fin n)
    (v : Nat) (hp : (x.p.cpu k).pc = 30) :
    ∃ S', RunQueue3.InvL S' ∧ R Wk { x with p := step prog x.p k v } S' := by
  obtain ⟨b, hb⟩ := h.loop k
  obtain ⟨w, hw⟩ := worker_t hn hr k (by omega)
  have hi : prog[(x.p.cpu k).pc]? = some (.choose "bp" (.lit 4)) := by rw [hp, prog_eq]; rfl
  have hc := step_cpu (v := v) hi rfl
  have hgE : (step prog x.p k v).g = x.p.g := by rw [step_plain hi rfl]; rfl
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [hc, exec_id]
  have hpc : ((step prog x.p k v).cpu k).pc = 31 := by rw [hc]; simp [execInstr, hp]
  have hlt : ((step prog x.p k v).cpu k).l "t" = (x.p.cpu k).l "t" := by
    rw [hc]; simp [execInstr, Expr.eval, upd_apply]
  have hin : inWakeHand (x.p.cpu k) (workerOf w) :=
    Or.inl ⟨by omega, by omega, hw.symm, fun e => by omega⟩
  have hin' : inWakeHand ((step prog x.p k v).cpu k) (workerOf w) :=
    Or.inl ⟨by omega, by omega, by rw [hlt]; exact hw.symm, fun e => by omega⟩
  obtain ⟨tpc, tt⟩ := (h.hands k w).won ⟨by omega, by omega, hw.symm, fun e => by omega⟩
  have hiT : RunQueue3.prog[(S.cpu (seatT w)).pc]? = some (.choose "bp" (.lit 4)) := by
    rw [tpc, RunQueue3.prog_eq]; rfl
  have hT := step_cpu (v := v) hiT rfl
  have hSg : (step RunQueue3.prog S (seatT w) v).g = S.g := by rw [step_plain hiT rfl]; rfl
  refine ⟨step RunQueue3.prog S (seatT w) v, RunQueue3.invl_step S _ v inv, ?_⟩
  refine R_in_hand hr h k v w b
    (by rw [hSg, loop_frame_reach hn hr k v (by rw [hp]; decide)]; exact h.store)
    (fun c h1 _ _ => step_cpu_other RunQueue3.prog S (seatT w) c v h1) hin hin' ?_ ?_
  · rw [step_cpu_other RunQueue3.prog S (seatT w) _ v (seatT_ne_n b k w).symm,
      step_cpu_other RunQueue3.prog S (seatT w) _ v (seatT_ne_o b k w).symm]
    constructor
    · intro _; rw [hid, hgE]; exact hb.nCur (by omega)
    · vac
    · vac
    · intro _; exact hb.oRest (by omega)
    · vac
    · vac
    · vac
    · vac
    · vac
    · vac
    · vac
  · constructor
    case base =>
      rintro ⟨_, _⟩
      rw [hT, hc]
      simp [execInstr, Expr.eval, tpc, tt, upd_apply] <;> first | rfl | (split <;> rfl)
    all_goals vac

/-- 31, the base's store: the worker's seat makes runqueue3's same
store at its 13 and walks on to parked. -/
theorem R_b31 (hn : n ≤ Scheduler.Loop.NCPU) {Wk : Nat → Prop} {x : Joint n m}
    {S : Sys (Seats n m)} (hr : JReach x) (inv : RunQueue3.InvL S) (h : R Wk x S) (k : Fin n)
    (v : Nat) (hp : (x.p.cpu k).pc = 31) :
    ∃ S', RunQueue3.InvL S' ∧ R Wk { x with p := step prog x.p k v } S' := by
  obtain ⟨b, hb⟩ := h.loop k
  obtain ⟨w, hw⟩ := worker_t hn hr k (by omega)
  have hi : prog[(x.p.cpu k).pc]? =
      some (.store { name := "prio", idx := some (.var "t") } (.var "bp")) := by
    rw [hp, prog_eq]; rfl
  have hc := step_cpu (v := v) hi rfl
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [hc, exec_id]
  have hpc : ((step prog x.p k v).cpu k).pc = 32 := by rw [hc]; simp [execInstr, hp]
  have hlt : ((step prog x.p k v).cpu k).l "t" = (x.p.cpu k).l "t" := by rw [hc]; rfl
  have hcur : ∀ z, (step prog x.p k v).g "current" z = x.p.g "current" z := fun z => by
    rw [step_plain hi rfl]; simp [execInstr]
  have hv := loop_view_reach hn hr k v (by rw [hp]; decide)
  have hvg : viewG (step prog x.p k v).g =
      (viewG x.p.g).set "prio" ((x.p.cpu k).l "t") ((x.p.cpu k).l "bp") := by
    have e : (step prog (viewed x.p) k v).g = viewG (step prog x.p k v).g := by rw [hv]; rfl
    rw [step_plain (s := viewed x.p) hi rfl] at e
    rw [← e]; simp [execInstr, Ref.eval, Expr.eval, viewed]
  have hin : inWakeHand (x.p.cpu k) (workerOf w) :=
    Or.inl ⟨by omega, by omega, hw.symm, fun e => by omega⟩
  have hin' : inWakeHand ((step prog x.p k v).cpu k) (workerOf w) :=
    Or.inl ⟨by omega, by omega, by rw [hlt]; exact hw.symm, fun e => by omega⟩
  obtain ⟨tpc, tt, tbp⟩ := (h.hands k w).base ⟨hp, hw.symm⟩
  refine ⟨stepsK RunQueue3.prog (seatT w) S [0, 0, 0, 0, 0], inv_stepsK _ _ _ inv, ?_⟩
  rw [prio_walk S (seatT w) tpc]
  refine R_in_hand hr h k v w b (by rw [hvg, ← h.store, tt, tbp, hw])
    (fun c h1 _ _ => by
      show upd S.cpu (seatT w) _ c = S.cpu c
      rw [upd_ne _ _ _ _ h1]) hin hin' ?_ ?_
  · show LoopSeats _ _ (upd S.cpu (seatT w) _ (nSeat b k)) (upd S.cpu (seatT w) _ (oSeat b k))
    rw [upd_ne _ _ _ _ (seatT_ne_n b k w).symm, upd_ne _ _ _ _ (seatT_ne_o b k w).symm]
    constructor
    · intro _; rw [hid, hcur]; exact hb.nCur (by omega)
    · vac
    · vac
    · intro _; exact hb.oRest (by omega)
    · vac
    · vac
    · vac
    · vac
    · vac
    · vac
    · vac
  · show WakeHand _ _ (upd S.cpu (seatT w) _ (seatT w))
    rw [upd_same]
    constructor
    case hand =>
      rintro ⟨_, _⟩
      exact ⟨rfl, by simp [walkC], by simp [walkC, upd_apply, tt]⟩
    all_goals vac

/-! ## The wake's compare-and-swap: 25 -/

/-- **A worker thread whose state word is BLOCKED is nowhere**: its
seat is at rest, the wake lists do not hold it, no CPU has it in a
wake hand, and by runqueue3's invariant of the related state no seat
owns it, none is moving it and it is on no run queue's list. This
is what a wake that wins its compare-and-swap finds. -/
theorem blocked_free {Wk : Nat → Prop} {x : Joint n m} {S : Sys (Seats n m)}
    (inv : RunQueue3.Inv S) (h : R Wk x S) (w : Fin Scheduler.Loop.NWORK)
    (hb : S.g "state" (workerOf w) = 0) :
    Rest (S.cpu (seatT w)) ∧ ¬ Wk (workerOf w) ∧
    (∀ k, ¬ inWakeHand (x.p.cpu k) (workerOf w)) ∧
    (∀ c, ¬ RunQueue3.own (S.cpu c) (workerOf w)) ∧
    (∀ c, ¬ RunQueue3.moving (S.cpu c) (workerOf w)) ∧
    ∀ i, ¬ RunQueue3.onFifo S i (workerOf w) := by
  have hrest : Rest (S.cpu (seatT w)) :=
    Classical.byContradiction fun hne => seat_busy inv h w hne hb
  obtain ⟨b1, b2, b3⟩ := inv.blocked_nowhere (workerOf w) hb
  refine ⟨hrest, fun hW => ?_, fun k hk => hand_busy h k w hk hrest, b1, b2, b3⟩
  have hr' : (S.cpu (seatT w)).pc = 0 := hrest
  have := (h.listed w hW).1
  omega

/-- 25, the wake's compare-and-swap. Lost, nothing R reads changes
but `old`, and there is no hand. Won, the thread was BLOCKED, so its
worker's seat was at rest (`blocked_free`); the seat walks to
runqueue3's own compare-and-swap, wins it on the same word, and
stands at 12. The hand is established here: no other CPU had the
thread and the wake lists did not. -/
theorem R_b25 (hn : n ≤ Scheduler.Loop.NCPU) {Wk : Nat → Prop} {x : Joint n m}
    {S : Sys (Seats n m)} (hr : JReach x) (inv : RunQueue3.InvL S) (h : R Wk x S) (k : Fin n)
    (v : Nat) (hp : (x.p.cpu k).pc = 25) :
    ∃ S', RunQueue3.InvL S' ∧ R Wk { x with p := step prog x.p k v } S' := by
  obtain ⟨b, hb⟩ := h.loop k
  obtain ⟨w, hw⟩ := worker_t hn hr k (by omega)
  have hi : prog[(x.p.cpu k).pc]? =
      some (.cas "old" { name := "state", idx := some (.var "t") } (.lit 0) (.lit 3)) := by
    rw [hp, prog_eq]; rfl
  have hv := loop_view_reach hn hr k v (by rw [hp]; decide)
  -- the step, read off the viewed store
  have hc : (step prog x.p k v).cpu k = (execInstr (viewG x.p.g) (x.p.cpu k) v
      (.cas "old" { name := "state", idx := some (.var "t") } (.lit 0) (.lit 3))).2 := by
    have e : (step prog (viewed x.p) k v).cpu k = (step prog x.p k v).cpu k := by rw [hv]; rfl
    rw [step_cpu (s := viewed x.p) hi rfl] at e; exact e.symm
  have hvg : viewG (step prog x.p k v).g = (execInstr (viewG x.p.g) (x.p.cpu k) v
      (.cas "old" { name := "state", idx := some (.var "t") } (.lit 0) (.lit 3))).1 := by
    have e : (step prog (viewed x.p) k v).g = viewG (step prog x.p k v).g := by rw [hv]; rfl
    rw [step_plain (s := viewed x.p) hi rfl] at e; exact e.symm
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [hc, exec_id]
  have hpc : ((step prog x.p k v).cpu k).pc = 26 := by rw [hc]; simp [execInstr, hp]
  have hlt : ((step prog x.p k v).cpu k).l "t" = (x.p.cpu k).l "t" := by
    rw [hc]; simp [execInstr, upd_apply]
  have hold : ((step prog x.p k v).cpu k).l "old" = S.g "state" (workerOf w) := by
    rw [hc, h.store, hw]; simp [execInstr, Ref.eval, Expr.eval, upd_apply]
  have hcur : ∀ z, (step prog x.p k v).g "current" z = x.p.g "current" z := fun z =>
    step_keepsW (fun ins h' => by rw [hi] at h'; cases h'; rfl) z
  have seats : LoopSeats (step prog x.p k v).g ((step prog x.p k v).cpu k) (S.cpu (nSeat b k))
      (S.cpu (oSeat b k)) := by
    constructor
    · intro _; rw [hid, hcur]; exact hb.nCur (by omega)
    · vac
    · vac
    · intro _; exact hb.oRest (by omega)
    · vac
    · vac
    · vac
    · vac
    · vac
    · vac
    · vac
  by_cases hwin : S.g "state" (workerOf w) = 0
  · -- won
    obtain ⟨hrest, hnW, hnone, _, _, _⟩ := blocked_free inv h w hwin
    have hw5 : 5 ≤ workerOf w := by unfold workerOf Scheduler.Loop.NCPU; omega
    have hw12 : workerOf w ≤ 12 := by
      have := w.isLt; unfold workerOf Scheduler.Loop.NCPU; unfold Scheduler.Loop.NWORK at this; omega
    have hu : workerOf w - 1 + 1 = workerOf w := by omega
    have hin' : inWakeHand ((step prog x.p k v).cpu k) (workerOf w) :=
      Or.inl ⟨by omega, by omega, by rw [hlt]; exact hw.symm, fun _ => by rw [hold]; exact hwin⟩
    refine ⟨stepsK RunQueue3.prog (seatT w) S [0, 0, 0, 0, workerOf w - 1, 0, 0, 0],
      inv_stepsK _ _ _ inv, ?_⟩
    rw [wake_walk S (seatT w) hrest (workerOf w - 1) (by omega) (by rw [hu]; exact hwin)]
    refine R_of_hand hr h k v w b ?_
      (fun c h1 _ _ => by
        show upd S.cpu (seatT w) _ c = S.cpu c
        rw [upd_ne _ _ _ _ h1])
      (fun k' _ hh => hnone k' hh) hnW ?_ ?_ (fun _ => hin')
      (fun w' hw' => ⟨fun h1 => by unfold inWakeHand at h1; omega,
        fun h2 => absurd (workerOf_inj (inWakeHand_unique h2 hin')) hw'⟩)
      (fun _ hw' => WakeHand.vac (fun h2 => hw' (workerOf_inj (inWakeHand_unique h2 hin'))) _)
    · show S.g.set "state" (workerOf w - 1 + 1) 3 = _
      rw [hvg, hu, h.store]
      have e0 : viewG x.p.g "state" ((x.p.cpu k).l "t") = 0 := by rw [← hw, ← h.store]; exact hwin
      simp [execInstr, Ref.eval, Expr.eval, e0, hw]
    · show LoopSeats _ _ (upd S.cpu (seatT w) _ (nSeat b k)) (upd S.cpu (seatT w) _ (oSeat b k))
      rw [upd_ne _ _ _ _ (seatT_ne_n b k w).symm, upd_ne _ _ _ _ (seatT_ne_o b k w).symm]
      exact seats
    · show WakeHand _ _ (upd S.cpu (seatT w) _ (seatT w))
      rw [upd_same]
      constructor
      case won =>
        rintro _
        exact ⟨rfl, by simp [walkC, upd_apply]; omega⟩
      all_goals vac
  · -- lost
    have hvg' : viewG (step prog x.p k v).g = viewG x.p.g := by
      rw [hvg]
      have e0 : viewG x.p.g "state" ((x.p.cpu k).l "t") ≠ 0 := by rw [← hw, ← h.store]; exact hwin
      simp [execInstr, Ref.eval, Expr.eval, e0]
    refine ⟨S, inv, R_stay hr h k v hvg' b seats (fun w' => ?_)
      (fun τ hτ => by unfold inWakeHand at hτ; omega) (fun τ hτ => ?_)⟩
    · constructor
      case won =>
        rintro ⟨_, _, _, a4⟩
        exact absurd (by rw [← hold]; exact a4 hpc) hwin
      all_goals vac
    · rcases hτ with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a3⟩ | ⟨a1, a2, a3⟩
      all_goals first
        | omega
        | exact absurd (by rw [← hold]; exact a4 hpc) hwin

/-! ## The block: 289 -/

/-- 289, the block's BLOCKED store: the seat that runs the thread
switched from makes runqueue3's same store and walks to rest. -/
theorem R_b289 (hn : n ≤ Scheduler.Loop.NCPU) {Wk : Nat → Prop} {x : Joint n m}
    {S : Sys (Seats n m)} (hr : JReach x) (inv : RunQueue3.InvL S) (h : R Wk x S) (k : Fin n)
    (v : Nat) (hp : (x.p.cpu k).pc = 289) :
    ∃ S', RunQueue3.InvL S' ∧ R Wk { x with p := step prog x.p k v } S' := by
  obtain ⟨b, hb⟩ := h.loop k
  have ent := ent_jreach hr k
  have own := own_jreach hr k
  have hpn : (x.p.cpu k).l "p" ≠ (x.p.cpu k).l "idl" := ent.pn (by rw [hp]; decide)
  have hidl : (x.p.cpu k).l "idl" = (x.p.cpu k).id + 1 := own.idl (by rw [hp]; decide)
  have hpp : (x.p.cpu k).l "p" = x.p.g "prev" (x.p.cpu k).id := own.p (by rw [hp]; decide)
  have hp0 : x.p.g "prev" (x.p.cpu k).id ≠ 0 := ((more_jreach hn hr) k).prev (by rw [hp]; decide)
  have hrun : Runs (x.p.g "prev" (x.p.cpu k).id) (S.cpu (nSeat b k)) := by
    have hne : ¬ (x.p.g "prev" (x.p.cpu k).id = 0 ∨
        x.p.g "prev" (x.p.cpu k).id = (x.p.cpu k).id + 1) := by
      rw [← hpp, ← hidl]; rintro (e | e)
      · rw [hpp] at e; exact hp0 e
      · exact hpn e
    have : Holds (x.p.cpu k).id (x.p.g "prev" (x.p.cpu k).id) (S.cpu (nSeat b k)) :=
      hb.nPrev (by omega)
    unfold Holds at this; rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at this; exact this
  obtain ⟨npc, nt⟩ := hrun
  have hi : prog[(x.p.cpu k).pc]? =
      some (.store { name := "state", idx := some (.var "p") } (.sym "THREAD_BLOCKED" 0)) := by
    rw [hp, prog_eq]; rfl
  have hc := step_cpu (v := v) hi rfl
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [hc, exec_id]
  have hpc : ((step prog x.p k v).cpu k).pc = 290 := by rw [hc]; simp [execInstr, hp]
  have hnext : ∀ z, (step prog x.p k v).g "next" z = x.p.g "next" z := fun z => by
    rw [step_plain hi rfl]; simp [execInstr]
  have hv := loop_view_reach hn hr k v (by rw [hp]; decide)
  have hvg : viewG (step prog x.p k v).g = (viewG x.p.g).set "state" ((x.p.cpu k).l "p") 0 := by
    have e : (step prog (viewed x.p) k v).g = viewG (step prog x.p k v).g := by rw [hv]; rfl
    rw [step_plain (s := viewed x.p) hi rfl] at e
    rw [← e]; simp [execInstr, Ref.eval, Expr.eval, viewed]
  refine ⟨stepsK RunQueue3.prog (nSeat b k) S [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    inv_stepsK _ _ _ inv, ?_⟩
  rw [block_walk S (nSeat b k) npc]
  refine R_of_seats hr h k v b (by rw [hvg, ← h.store, nt, hpp])
    (fun c h1 _ => by
      show upd S.cpu (nSeat b k) _ c = S.cpu c
      rw [upd_ne _ _ _ _ h1]) ⟨b, ?_⟩
    (fun w => by constructor <;> intro hq' <;> omega)
    (fun τ hτ => by unfold inWakeHand at hτ; omega)
    (fun τ hτ => by unfold inWakeHand at hτ; omega)
  show LoopSeats _ _ (upd S.cpu (nSeat b k) _ (nSeat b k)) (upd S.cpu (nSeat b k) _ (oSeat b k))
  rw [upd_same, upd_ne _ _ _ _ (nSeat_ne_o b k).symm]
  constructor
  · vac
  · vac
  · intro _; rfl
  · vac
  · vac
  · vac
  · intro _; rw [hid, hnext]; exact hb.oNew (by omega)
  · vac
  · vac
  · vac
  · vac

/-- info: 'Scheduler.Whole4.R_b30' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_b30

/-- info: 'Scheduler.Whole4.R_b31' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_b31

/-- info: 'Scheduler.Whole4.blocked_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms blocked_free

/-- info: 'Scheduler.Whole4.R_b25' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_b25

/-- info: 'Scheduler.Whole4.R_b289' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_b289

end Scheduler.Whole4
