-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.turnstile2_wakers
import model.DRF
import model.Wait

/-!
# concurrency/turnstile2_tso.lean

The levelled turnstile under x86-TSO (PLAN.md, "Memory model", B2's
T.11; model/DRF.lean), as concurrency/turnstile_tso.lean is the first
family's. concurrency/turnstile2_thm.lean proves `Inv` of every state
the program reaches under the sequentially consistent semantics, and
turnstile2_named.lean and turnstile2_wakers.lean read the named
theorems off it; this module carries them to every state the program
reaches under x86-TSO, read of `T.view`, the state with every store
buffer drained, with `T`'s own pcs and locals.

Stored plainly (`protW`), under the lock's chain lock: the lock's
turnstile `lts`, a turnstile's `sobj`, `cnt`, and its levels' `head`
and `tail`, a thread's `tnext`, `tprev`, `tpri` and `ts`, and a CPU's
`blk`. Written by read-modify-writes only, which drain: `on` and
`state` (exchanges and the wake's compare-and-swap), `current` and the
chain lock's words. Those are outside the footprint, so the walk's
unlocked read of `on` and the sleep's spin on `state` need nothing, and
`unprot_tso` says memory has them as the view does.

The chain lock is per chain, named by a local, so several CPUs are in
sections at once and the footprint form applies (`drf_tso_foot`).
A CPU's footprint (`Pend`) is its slots (`table`): words named by its
pc and locals, in force from their store to the instruction that
drains them, in four windows, the block's stores to the exchange that
publishes BLOCKED (pcs 23 to 39), the wake's unlink to its exchange on
`on` (63 to 70), its count, hand-back and swap to the compare-and-swap
(72 to 92), and the move's unlink and append to the release (106 to
123); and, from 88 to 92, the turnstile word of every thread that
names the CPU's lock, which covers the swap's partner after 89, where
the CPU's locals no longer name it. The release at 123 is reached
from the wake and from a move that returned early as well, so the
move's slots carry a guard on the locals that tells the paths apart
(`Gd.mv`). That the slots only grow across a CPU's own instruction
that does not drain, that every plain store's word is a slot at its
pc, that every protected access is a store, one of nineteen loads
(`ldList`) or the turnstile's first exchange of a CPU's own thread's
word at pc 2, and that `on`, `lts` and `ts` are written at seven pcs
(`wrList`) are one check of the text (`prog_text`).

Apartness is by claims. A CPU in its chain section claims the threads
whose `on` names its lock and, from the wake's exchange on `on` to its
compare-and-swap, the thread it unlinked; it claims its lock's
turnstile and those of the threads it claims (`Claim`, `TClaim`). Two
CPUs claim nothing in common (`nf_apart`): they hold different locks;
an unlinked thread names no lock and is one waker's (`popU`); and the
live threads' turnstiles are one to one but at the swap (`ownInj`),
whose two threads are its waker's, while the thread naming a lock's
turnstile is that lock's sleeper or in transit in its section
(`carry`). Every slot is claimed by its CPU (`pend_nf`) and every
protected access by the accessing CPU (`load_nf`, `store_in_pend`);
the exchange at pc 2 is of a thread that names no lock and is not
asleep (`first_apart`). The footprint is a function of the CPU but
for its `on` part, which another CPU's step keeps (`on_keep`): `on`
changes only at a block's exchange, of a thread that names no lock,
and at a wake's, of its own lock's thread.

`CpuOK` does not state everything the claims read: which operation a
CPU is in at the shared release, that a move's level changes, that a
successor, a predecessor or an old tail the CPU holds in a local names
its lock, and whose turnstile the wake holds at its compare-and-swap.
`Aux` states these, each kept from the branch or clause that makes it
to the slot that reads it, by the CPU's own steps (`aux_own`: a check
of the text per fact that every step into its pcs is from them, with
its locals and words kept, or from an entry argued by hand) and by
other CPUs' (`Aux.frame`, from `on_keep`, `lts_keep`, `ts_keep`). It
is proved of every reachable state alongside `Inv` (`aux_reach`).
Nothing of the program, `Inv` or a proved statement changed.

What is proved, for every x86-TSO state `T` the program reaches with
at most NTHREADS CPUs:

* `turnstile2_tso`: `T.view` satisfies `Inv`, so every theorem of
  turnstile2_named.lean and turnstile2_wakers.lean holds of it:
  `chain_exclusive_tso`, `wake_finds_blocked_tso`, `ownership_tso`,
  `active_named_tso`, `fifos_tso`, `pop_unlisted_tso`,
  `pop_exclusive_tso`, `wake_takes_best_tso`, `on_under_chain_tso`,
  `awake_off_tso`, `wake_cleared_tso`, `move_enrolled_tso`,
  `pop_asleep_tso`, `wake_takes_one_tso`, `queued_in_block_tso`
  (`turnstile2_view`: the view is a state the program reaches under SC).
* `pending_tso`: a buffer holds only its CPU's footprint;
  `buffers_tso`: a CPU outside the four windows, so one spinning for
  its chain lock, asleep in its block, or past the release, has
  nothing pending.
* `unprot_tso`: a word not stored plainly is in memory as the view
  has it; so the no lost wakeup holds of memory as it is
  (`wake_finds_blocked_mem`), and so does `awake_off`
  (`awake_off_mem`), which is what the walk reads with no lock.

What it does not cover: the structure's words are the drained
memory's, and a reader outside the program that reads them is outside
the theorem; the lending words, which this program does not model
(`lend_return` a primitive, `lend_epri` a choice); one thread per CPU,
no preemption inside a section, and the C compiler, as in
model/DRF.lean. No hardware assumption is added.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000

namespace Concurrency.Turnstile2
open Model

variable {n : Nat} {s : Sys n}

/-! ## The words stored plainly -/

/-- Every word the program stores plainly: the lock's turnstile, a
turnstile's mark, count, heads and tails, a thread's links, level and
turnstile, a CPU's chain word. `on`, `state`, `current` and the chain
lock's words are written by read-modify-writes only. -/
def protB (x : String) : Bool :=
  x == "lts" || x == "sobj" || x == "cnt" || x == "head" || x == "tail" ||
  x == "tnext" || x == "tprev" || x == "tpri" || x == "ts" || x == "blk"

def protW (x : String) : Prop := protB x = true

/-! ## The footprint, by pc and locals

A slot is a word a CPU may have pending at a pc: a name, an index over
the CPU's locals, and guards on the locals. -/

inductive Gd where
  /-- The local is not 0. -/
  | nz (x : String)
  /-- On the move's path: not a wake, the thread named the lock, a new
  level. -/
  | mv
  deriving DecidableEq

def Gd.holds (c : Cpu) : Gd → Prop
  | .nz x => c.l x ≠ 0
  | .mv => c.l "op" ≠ 1 ∧ c.l "m" = c.l "l" ∧ c.l "q" ≠ c.l "p"

def Gd.vars : Gd → List String
  | .nz x => [x]
  | .mv => ["op", "m", "l", "q", "p"]

structure Slot where
  nm : String
  ix : Expr
  gd : List Gd
  deriving DecidableEq

def eVars : Expr → List String
  | .var x => [x]
  | .add a b | .mul a b | .mod a b | .sub a b => eVars a ++ eVars b
  | _ => []

def Slot.vars (sl : Slot) : List String := eVars sl.ix ++ sl.gd.flatMap Gd.vars

def sl (nm : String) (ix : Expr) (gd : List Gd := []) : Slot := ⟨nm, ix, gd⟩
def vr (x : String) : Expr := .var x
def iPx : Expr := idx (vr "ts") (vr "p")
def iQx : Expr := idx (vr "ts") (vr "q")

/-- The slots, each with the pcs it is in force at: the block's
stores, from the donation to the exchange that publishes BLOCKED (23
to 39); the wake's unlink, to the exchange on `on` (63 to 70); the
wake's count, hand-back and swap, to the compare-and-swap (72 to 92);
the move's unlink and append, to the release (106 to 123). A slot is
in force from its store's pc to the draining instruction. -/
def table : List (Nat × Nat × Slot) :=
  [(23, 39, sl "lts" (vr "l")), (23, 39, sl "sobj" (vr "ts")), (23, 39, sl "cnt" (vr "ts")),
   (23, 39, sl "head" iPx), (23, 39, sl "tail" iPx), (23, 39, sl "tnext" (vr "self")),
   (23, 39, sl "tprev" (vr "self")), (23, 39, sl "tpri" (vr "self")), (23, 39, sl "blk" .cpu),
   (32, 39, sl "tnext" (vr "tl") [.nz "tl"]),
   (63, 70, sl "head" iQx), (63, 70, sl "tail" iQx),
   (69, 70, sl "tprev" (vr "n") [.nz "n"]),
   (72, 92, sl "cnt" (vr "ts")), (72, 92, sl "sobj" (vr "ts")), (72, 92, sl "lts" (vr "l")),
   (87, 89, sl "ts" (vr "w")), (90, 92, sl "ts" (vr "t")),
   (106, 123, sl "head" iQx [.mv]), (106, 123, sl "tail" iQx [.mv]),
   (106, 123, sl "head" iPx [.mv]), (106, 123, sl "tail" iPx [.mv]),
   (106, 123, sl "tnext" (vr "t") [.mv]), (106, 123, sl "tprev" (vr "t") [.mv]),
   (106, 123, sl "tpri" (vr "t") [.mv]),
   (108, 123, sl "tnext" (vr "pv") [.mv, .nz "pv"]),
   (112, 123, sl "tprev" (vr "n") [.mv, .nz "n"]),
   (119, 123, sl "tnext" (vr "tl") [.mv, .nz "tl"])]

/-- The slots in force at a pc. -/
def slots (pc : Nat) : List Slot :=
  (table.filter fun e => decide (e.1 ≤ pc ∧ pc ≤ e.2.1)).map (·.2.2)

theorem mem_slots {pc : Nat} {b : Slot} :
    b ∈ slots pc ↔ ∃ lo hi, (lo, hi, b) ∈ table ∧ lo ≤ pc ∧ pc ≤ hi := by
  unfold slots
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨lo, hi, b'⟩, ⟨hm, h1, h2⟩, rfl⟩; exact ⟨lo, hi, hm, h1, h2⟩
  · rintro ⟨lo, hi, hm, h1, h2⟩; exact ⟨(lo, hi, b), ⟨hm, h1, h2⟩, rfl⟩

theorem table_prot : table.all (fun e => protB e.2.2.nm) = true := by decide

/-- The words CPU `j`'s buffer may hold in state `s`: its slots, and,
from the swap's second store to the compare-and-swap, the turnstile
word of every thread that names the CPU's lock (the swap's partner,
whose name the CPU no longer keeps after 89). -/
def Pend (s : Sys n) (j : Fin n) (w : String) (x : Nat) : Prop :=
  (∃ b ∈ slots (s.cpu j).pc, (∀ g ∈ b.gd, g.holds (s.cpu j)) ∧ b.nm = w ∧
    b.ix.eval (s.cpu j) = x) ∨
  (88 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 92 ∧ w = "ts" ∧ s.g "on" x = (s.cpu j).l "l")

/-! ## The program's text -/

/-- The guards a store's slot may carry, by its pc: each is proved of
the state at that pc (`needG_holds`). -/
def needG (pc : Nat) : List Gd :=
  (if pc = 32 ∨ pc = 119 then [Gd.nz "tl"] else []) ++
  (if pc = 69 ∨ pc = 112 then [Gd.nz "n"] else []) ++
  (if pc = 108 then [Gd.nz "pv"] else []) ++
  (if 106 ≤ pc ∧ pc ≤ 121 then [Gd.mv] else [])

/-- The protected loads, with their words. -/
def ldList : List (Nat × Ref) :=
  [(20, ltsOf (vr "l")), (22, tsOf (vr "self")), (27, tailAt (vr "ts") (vr "p")),
   (35, cntOf (vr "ts")), (49, ltsOf (vr "l")), (55, headAt (vr "ts") (vr "q")),
   (58, headAt (vr "ts") (vr "q")), (60, tnextOf (vr "t")), (61, tprevOf (vr "t")),
   (71, cntOf (vr "ts")), (78, tsOf (vr "t")), (81, headAt (vr "ts") (vr "q")),
   (84, headAt (vr "ts") (vr "q")), (86, tsOf (vr "t")), (98, ltsOf (vr "l")),
   (99, tpriOf (vr "t")), (103, tnextOf (vr "t")), (104, tprevOf (vr "t")),
   (114, tailAt (vr "ts") (vr "p"))]

/-- The writes to `on`, `lts` and `ts`. -/
def wrList : List (Nat × Ref) :=
  [(17, onOf (vr "self")), (70, onOf (vr "t")), (23, ltsOf (vr "l")), (74, ltsOf (vr "l")),
   (2, tsOf (.add .cpu (.lit 1))), (87, tsOf (vr "w")), (88, tsOf (vr "t"))]

/-- Across a non-draining instruction a CPU's slots stay, with the
locals they read (but at 89, where `t` takes `w`'s value); the turnstile
words of the lock's threads stay from 88 to 92. -/
def keepB (pc : Nat) (ins : Instr) : Bool :=
  ins.drains || pc == 89 ||
  (((ins.nextPcs pc).all fun pc' => (slots pc).all fun b =>
      (slots pc').contains b && b.vars.all fun y => ins.def? != some y) &&
   (!(decide (88 ≤ pc ∧ pc ≤ 92)) ||
     ((ins.nextPcs pc).all (fun pc' => decide (88 ≤ pc' ∧ pc' ≤ 92)) &&
      ins.def? != some "l" &&
      (match ins.wref? with | some r => r.name != "on" | none => true))))

/-- Every plain store is to a protected word, which is a slot at its
pc with the guards `needG` gives (the dead pc 65, and 88, whose word
is the partner's); every protected access is a store, a load of
`ldList` or the turnstile's first exchange (pc 2); every write to
`on`, `lts` or `ts` is in `wrList`; no context operation. -/
def textB (pc : Nat) (ins : Instr) : Bool :=
  keepB pc ins &&
  (match ins with
   | .store r _ => protB r.name && (pc == 65 || pc == 88 || (slots pc).any fun b =>
       b.nm == r.name && r.idx == some b.ix && b.gd.all fun g => (needG pc).contains g)
   | .switch .. => false
   | .ctxinit .. => false
   | _ => true) &&
  (match ins.ref? with
   | some r => !protB r.name || ins.isStore || pc == 2 ||
       (match ins with | .load _ r' => ldList.contains (pc, r') | _ => false)
   | none => true) &&
  (match ins.wref? with
   | some r => !(r.name == "on" || r.name == "lts" || r.name == "ts") || wrList.contains (pc, r)
   | none => true)

def progB : Bool :=
  (List.range 126).all fun pc =>
    match prog[pc]? with
    | none => true
    | some ins => textB pc ins

set_option maxRecDepth 100000 in
theorem prog_text : progB = true := by
  unfold progB; rw [prog_eq]; decide +kernel

theorem text_at {pc : Nat} {ins : Instr} (h : prog[pc]? = some ins) : textB pc ins = true := by
  have hlt : pc < prog.length := (List.getElem?_eq_some_iff.1 h).1
  rw [prog_length] at hlt
  have := List.all_eq_true.1 prog_text pc (List.mem_range.2 hlt)
  simpa [h] using this

/-! ## One step, generically -/

theorem no_ctx {pc : Nat} {ins : Instr} (h : prog[pc]? = some ins) :
    (∀ a b, ins ≠ Instr.switch a b) ∧ (∀ t p, ins ≠ Instr.ctxinit t p) := by
  have := text_at h
  refine ⟨fun a b e => ?_, fun t p e => ?_⟩ <;> subst e <;> simp [textB] at this

theorem step_eq {s : Sys n} {k : Fin n} {v : Nat} {ins : Instr}
    (h : prog[(s.cpu k).pc]? = some ins) :
    step prog s k v = { s with g := (execInstr s.g (s.cpu k) v ins).1,
                               cpu := upd s.cpu k (execInstr s.g (s.cpu k) v ins).2 } := by
  obtain ⟨h1, h2⟩ := no_ctx h
  unfold step; rw [h]
  cases ins with
  | switch a b => exact absurd rfl (h1 a b)
  | ctxinit t p => exact absurd rfl (h2 t p)
  | _ => rfl

theorem step_self {s : Sys n} {k : Fin n} {v : Nat} {ins : Instr}
    (h : prog[(s.cpu k).pc]? = some ins) :
    (step prog s k v).cpu k = (execInstr s.g (s.cpu k) v ins).2 := by
  rw [step_eq h]; simp [upd_same]

theorem step_other {s : Sys n} {k j : Fin n} {v : Nat} (hjk : j ≠ k) :
    (step prog s k v).cpu j = s.cpu j := step_cpu_ne s k j v hjk

theorem step_g {s : Sys n} {k : Fin n} {v : Nat} {ins : Instr}
    (h : prog[(s.cpu k).pc]? = some ins) :
    (step prog s k v).g = (execInstr s.g (s.cpu k) v ins).1 := by
  rw [step_eq h]

/-- Memory after a step, at a word its instruction does not write. -/
theorem step_g_frame {s : Sys n} {k : Fin n} {v : Nat} {ins : Instr}
    (h : prog[(s.cpu k).pc]? = some ins) {w : String} {x : Nat}
    (hw : ∀ r, ins.wref? = some r → ¬ (w = r.name ∧ x = r.eval (s.cpu k))) :
    (step prog s k v).g w x = s.g w x := by
  rw [step_g h]; exact Wait.exec_g_frame ins s.g (s.cpu k) v hw

/-- A step changes `on`, `lts` or `ts` only at a write of `wrList`. -/
theorem step_wr {s : Sys n} {k : Fin n} {v : Nat} {w : String} {x : Nat}
    (hw : w = "on" ∨ w = "lts" ∨ w = "ts") (hne : (step prog s k v).g w x ≠ s.g w x) :
    ∃ r, ((s.cpu k).pc, r) ∈ wrList ∧ w = r.name ∧ x = r.eval (s.cpu k) := by
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · exact absurd (by simp [step, hins]) hne
  · refine Classical.byContradiction fun hno => hne (step_g_frame hins fun r hr hh => hno ⟨r, ?_, hh⟩)
    have ht := text_at hins
    simp only [textB, hr, Bool.and_eq_true] at ht
    have := ht.2
    obtain ⟨e1, -⟩ := hh
    have hn : (r.name == "on" || r.name == "lts" || r.name == "ts") = true := by
      rcases hw with rfl | rfl | rfl <;> simp [← e1]
    rw [hn] at this
    simpa using this

theorem eval_congr {c c' : Cpu} (e : Expr) (hid : c'.id = c.id)
    (hl : ∀ y ∈ eVars e, c'.l y = c.l y) : e.eval c' = e.eval c := by
  induction e with
  | lit _ => rfl
  | var x => exact hl x (by simp [eVars])
  | cpu => exact hid
  | sym _ _ => rfl
  | add a b iha ihb =>
    simp only [Expr.eval]
    rw [iha fun y hy => hl y (by simp [eVars, hy]), ihb fun y hy => hl y (by simp [eVars, hy])]
  | mul a b iha ihb =>
    simp only [Expr.eval]
    rw [iha fun y hy => hl y (by simp [eVars, hy]), ihb fun y hy => hl y (by simp [eVars, hy])]
  | mod a b iha ihb =>
    simp only [Expr.eval]
    rw [iha fun y hy => hl y (by simp [eVars, hy]), ihb fun y hy => hl y (by simp [eVars, hy])]
  | sub a b iha ihb =>
    simp only [Expr.eval]
    rw [iha fun y hy => hl y (by simp [eVars, hy]), ihb fun y hy => hl y (by simp [eVars, hy])]

theorem Gd.holds_congr {c c' : Cpu} (g : Gd) (hl : ∀ y ∈ g.vars, c'.l y = c.l y) :
    g.holds c' ↔ g.holds c := by
  cases g with
  | nz x => simp only [Gd.holds, hl x (by simp [Gd.vars])]
  | mv =>
    simp only [Gd.holds, hl "op" (by simp [Gd.vars]), hl "m" (by simp [Gd.vars]),
      hl "l" (by simp [Gd.vars]), hl "q" (by simp [Gd.vars]), hl "p" (by simp [Gd.vars])]

/-! ## Who holds a word

A CPU in its chain section claims the threads that name its lock,
and, from the wake's exchange on `on` to its compare-and-swap, the
thread it unlinked; it claims the turnstile its lock names and those
of the threads it claims. Two CPUs claim nothing in common: they hold
different locks, a thread names one lock, an unlinked thread names
none and is one waker's, and the live threads' turnstiles are one to
one but for the swap, whose two threads are its waker's. -/

def Claim (s : Sys n) (c : Fin n) (τ : Nat) : Prop :=
  inCrit (s.cpu c) ∧ (s.g "on" τ = (s.cpu c).l "l" ∨
    ((71 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 92) ∧ τ = poppedT (s.cpu c)))

def TClaim (s : Sys n) (c : Fin n) (u : Nat) : Prop :=
  inCrit (s.cpu c) ∧ ((s.g "lts" ((s.cpu c).l "l") = u ∧ u ≠ 0) ∨
    ∃ τ, Claim s c τ ∧ s.g "ts" τ = u)

/-- A protected word, as some CPU's: a lock's, a CPU's own, a
thread's, a turnstile's, a level's. -/
def NF (s : Sys n) (c : Fin n) (w : String) (x : Nat) : Prop :=
  (w = "lts" ∧ inCrit (s.cpu c) ∧ x = (s.cpu c).l "l") ∨
  (w = "blk" ∧ x = (s.cpu c).id) ∨
  ((w = "tnext" ∨ w = "tprev" ∨ w = "tpri" ∨ w = "ts") ∧ Claim s c x) ∨
  ((w = "sobj" ∨ w = "cnt") ∧ TClaim s c x) ∨
  ((w = "head" ∨ w = "tail") ∧ TClaim s c (x / NPRIO))

section claims
variable {W : Nat → List Nat} (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c))
include h hL hC

omit h hL in
theorem l_pos (c : Fin n) (hc : inCrit (s.cpu c)) : 1 ≤ (s.cpu c).l "l" :=
  ((hC c).lRange (by unfold inCrit at hc; omega)).1

omit hL in
theorem lock_ne {i j : Fin n} (hij : i ≠ j) (hi : inCrit (s.cpu i)) (hj : inCrit (s.cpu j)) :
    (s.cpu i).l "l" ≠ (s.cpu j).l "l" := fun e => hij (h.sameLock hC i j hi hj e)

theorem claim_apart {i j : Fin n} (hij : i ≠ j) {τ : Nat} (hi : Claim s i τ) (hj : Claim s j τ) :
    False := by
  have hne := lock_ne h hC hij hi.1 hj.1
  rcases hi with ⟨hci, hi | ⟨hpi, rfl⟩⟩ <;> rcases hj with ⟨hcj, hj | ⟨hpj, ej⟩⟩
  · exact hne (hi.symm.trans hj)
  · have := (hC j).onClr hpj
    rw [← ej, hi] at this
    have := l_pos hC i hci; omega
  · have := (hC i).onClr hpi
    rw [hj] at this
    have := l_pos hC j hcj; omega
  · exact hij (hL.popU i j (by unfold popping; omega) (by unfold popping; omega) ej)

omit h in
theorem claim_live {c : Fin n} {τ : Nat} (hc : Claim s c τ) : live s τ := by
  rcases hc with ⟨hci, hon | ⟨hp, rfl⟩⟩
  · refine Classical.byContradiction fun hn => ?_
    have := (hL.ownDead τ hn).2
    rw [hon] at this
    have := l_pos hC c hci; omega
  · obtain ⟨c', e, hs⟩ := hL.popSpin c (by unfold popping; omega)
    exact ⟨c', e, by unfold sleeping at hs; omega⟩

omit h hC in
/-- A sleeper of a lock names it. -/
theorem member_on {l τ p : Nat} (hl : s.g "lts" l ≠ 0) (hp : p < NPRIO)
    (hm : τ ∈ W (s.g "lts" l * NPRIO + p)) : s.g "on" τ = l :=
  hL.memOn l τ hl ⟨p, hp, hm⟩

omit h hL hC in
theorem claim_w88 {c : Fin n} (hp : (s.cpu c).pc = 88) : Claim s c ((s.cpu c).l "w") :=
  ⟨by unfold inCrit; omega, Or.inr ⟨by omega, by simp [poppedT, hp]⟩⟩

omit h in
theorem claim_t88 {c : Fin n} (hp : (s.cpu c).pc = 88) : Claim s c ((s.cpu c).l "t") := by
  obtain ⟨_, j, hj, hm⟩ := (hC c).partner (by omega)
  obtain ⟨hts, hts0⟩ := (hC c).tsActive (by omega)
  refine ⟨by unfold inCrit; omega, Or.inl ?_⟩
  exact member_on hL (by rw [hts]; exact hts0) hj (by rw [hts]; exact hm)

/-- The swap's two threads are its waker's, so two CPUs' claims are
not the swap's pair. -/
theorem no_swap_pair {i j : Fin n} (hij : i ≠ j) {τ τ' : Nat} (hi : Claim s i τ)
    (hj : Claim s j τ') :
    ∀ c, ¬ ((s.cpu c).pc = 88 ∧ (((s.cpu c).l "w" = τ ∧ (s.cpu c).l "t" = τ') ∨
      ((s.cpu c).l "w" = τ' ∧ (s.cpu c).l "t" = τ))) := by
  rintro c ⟨hp, ⟨hw, ht⟩ | ⟨hw, ht⟩⟩
  · have a := claim_w88 hp; rw [hw] at a
    have b := claim_t88 hL hC hp; rw [ht] at b
    have e1 : c = i := Classical.byContradiction fun hn => claim_apart h hL hC hn a hi
    have e2 : c = j := Classical.byContradiction fun hn => claim_apart h hL hC hn b hj
    exact hij (e1.symm.trans e2)
  · have a := claim_w88 hp; rw [hw] at a
    have b := claim_t88 hL hC hp; rw [ht] at b
    have e1 : c = j := Classical.byContradiction fun hn => claim_apart h hL hC hn a hj
    have e2 : c = i := Classical.byContradiction fun hn => claim_apart h hL hC hn b hi
    exact hij (e2.symm.trans e1)

theorem ts_ne {i j : Fin n} (hij : i ≠ j) {τ τ' : Nat} (hi : Claim s i τ) (hj : Claim s j τ') :
    s.g "ts" τ ≠ s.g "ts" τ' := by
  have hne : τ ≠ τ' := by rintro rfl; exact claim_apart h hL hC hij hi hj
  exact hL.ownInj τ τ' (claim_live hL hC hi) (claim_live hL hC hj) hne
    (no_swap_pair h hL hC hij hi hj)

/-- The thread whose word names a lock's turnstile is claimed by the
CPU in the lock's section. -/
theorem carrier_claim {i : Fin n} (hi : inCrit (s.cpu i)) {τ : Nat}
    (hc : carrier s W ((s.cpu i).l "l") τ) : Claim s i τ := by
  refine ⟨hi, ?_⟩
  rcases hc.1 with hm | ⟨c, ht⟩
  · exact Or.inl (hL.memOn _ τ (by
      intro e; obtain ⟨p, _, hp⟩ := hm; rw [e] at hp
      simp only [Nat.zero_mul, Nat.zero_add] at hp
      rw [hL.zero p (by assumption)] at hp; simp at hp) hm)
  · have hcc := inCrit_of_transit ht
    have e : c = i := h.sameLock hC c i hcc hi ht.1
    subst e
    obtain ⟨_, hr⟩ := ht
    rcases hr with ⟨hp, hs⟩ | ⟨hp, hpt⟩ | ⟨hm, ht⟩
    · left; rw [← hs, (hC c).self (by omega)]; exact (hC c).onSelf (by omega)
    · by_cases h70 : (s.cpu c).pc ≤ 70
      · left
        have : poppedT (s.cpu c) = (s.cpu c).l "t" := by simp [poppedT]; omega
        rw [← hpt, this]; exact (hC c).onPop (by omega)
      · exact Or.inr ⟨by omega, hpt.symm⟩
    · left; rw [← ht]; exact ((hC c).onT (by unfold moving at hm; omega)).1

theorem tclaim_act_own {i j : Fin n} (hij : i ≠ j) (hi : inCrit (s.cpu i))
    (h0 : s.g "lts" ((s.cpu i).l "l") ≠ 0) {τ : Nat} (hj : Claim s j τ) :
    s.g "ts" τ ≠ s.g "lts" ((s.cpu i).l "l") := by
  intro e
  by_cases hsw : ∃ c, swapWin (s.cpu c) ((s.cpu i).l "l")
  · obtain ⟨c, hcw⟩ := hsw
    have ec : c = i := h.sameLock hC c i (inCrit_of_swapWin hcw) hi hcw.1
    subst ec
    have hp := hcw.2
    rw [((hC c).tsActive (by omega)).1] at e
    exact (hC c).swapFree hp τ e
  · obtain ⟨τ0, hτ0, _⟩ := hL.carry _ h0 (fun c hc => hsw ⟨c, hc⟩)
    exact ts_ne h hL hC hij (carrier_claim h hL hC hi hτ0) hj (hτ0.2.trans e.symm)

theorem tclaim_apart {i j : Fin n} (hij : i ≠ j) {u : Nat} (hi : TClaim s i u)
    (hj : TClaim s j u) : False := by
  rcases hi with ⟨hci, ⟨ai, ai0⟩ | ⟨τ, hτ, eτ⟩⟩ <;> rcases hj with ⟨hcj, ⟨aj, aj0⟩ | ⟨τ', hτ', eτ'⟩⟩
  · exact lock_ne h hC hij hci hcj
      (hL.ltsInj _ _ (by rw [ai]; exact ai0) (ai.trans aj.symm))
  · exact tclaim_act_own h hL hC hij hci (by rw [ai]; exact ai0) hτ' (eτ'.trans ai.symm)
  · exact tclaim_act_own h hL hC (Ne.symm hij) hcj (by rw [aj]; exact aj0) hτ (eτ.trans aj.symm)
  · exact ts_ne h hL hC hij hτ hτ' (eτ.trans eτ'.symm)

theorem nf_apart {i j : Fin n} (hij : i ≠ j) {w : String} {x : Nat} (hi : NF s i w x)
    (hj : NF s j w x) : False := by
  unfold NF at hi hj
  rcases hi with ⟨rfl, hci, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hw, hc⟩ | ⟨hw, hc⟩ | ⟨hw, hc⟩ <;>
  rcases hj with ⟨hw', hcj, ex⟩ | ⟨hw', ex⟩ | ⟨hw', hc'⟩ | ⟨hw', hc'⟩ | ⟨hw', hc'⟩ <;>
  first
    | (simp_all; done)
    | (exact lock_ne h hC hij hci hcj ex)
    | (exact hij (Fin.ext (by rw [← h.ids i, ← h.ids j]; exact ex)))
    | (exact claim_apart h hL hC hij hc hc')
    | (exact tclaim_apart h hL hC hij hc hc')
    | (rcases hw with rfl | rfl | rfl | rfl <;> simp_all)
    | (rcases hw with rfl | rfl <;> simp_all)

end claims

/-! ## The claims at the slots and the loads -/

theorem claim_on {c : Fin n} (hc : inCrit (s.cpu c)) {x : Nat}
    (hx : s.g "on" x = (s.cpu c).l "l") : Claim s c x := ⟨hc, Or.inl hx⟩

theorem claim_pop {c : Fin n} (hp : 71 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 92) {x : Nat}
    (hx : x = poppedT (s.cpu c)) : Claim s c x := ⟨by unfold inCrit; omega, Or.inr ⟨hp, hx⟩⟩

theorem tclaim_act {c : Fin n} (hc : inCrit (s.cpu c))
    (ha : s.g "lts" ((s.cpu c).l "l") = (s.cpu c).l "ts" ∧ (s.cpu c).l "ts" ≠ 0) :
    TClaim s c ((s.cpu c).l "ts") := ⟨hc, Or.inl ha⟩

theorem tclaim_own {c : Fin n} {τ u : Nat} (hτ : Claim s c τ) (hu : s.g "ts" τ = u) :
    TClaim s c u := ⟨hτ.1, Or.inr ⟨τ, hτ, hu⟩⟩

theorem nf_thr {c : Fin n} {w : String} {x : Nat}
    (hw : w = "tnext" ∨ w = "tprev" ∨ w = "tpri" ∨ w = "ts") (hx : Claim s c x) : NF s c w x :=
  Or.inr (Or.inr (Or.inl ⟨hw, hx⟩))

theorem nf_ts {c : Fin n} {w : String} {u : Nat} (hw : w = "sobj" ∨ w = "cnt")
    (hu : TClaim s c u) : NF s c w u :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨hw, hu⟩)))

theorem nf_lv {c : Fin n} {w : String} {u p : Nat} (hw : w = "head" ∨ w = "tail")
    (hu : TClaim s c u) (hp : p < NPRIO) : NF s c w (u * NPRIO + p) := by
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hw, ?_⟩)))
  have : (u * NPRIO + p) / NPRIO = u := by simp only [NPRIO] at *; omega
  rw [this]; exact hu

theorem nf_lts {c : Fin n} (hc : inCrit (s.cpu c)) : NF s c "lts" ((s.cpu c).l "l") :=
  Or.inl ⟨rfl, hc, rfl⟩

/-- A thread on a level of a lock's turnstile names the lock. -/
theorem mem_on {W : Nat → List Nat} (hL : ListsOK s W) {l u p x : Nat} (hl : s.g "lts" l = u)
    (hu : u ≠ 0) (hp : p < NPRIO) (hx : x ∈ W (u * NPRIO + p)) : s.g "on" x = l :=
  hL.memOn l x (by rw [hl]; exact hu) ⟨p, hp, by rw [hl]; exact hx⟩

/-- The head of a level of a lock's turnstile, if any, names the lock. -/
theorem head_on {W : Nat → List Nat} (hL : ListsOK s W) {l u p x : Nat} (hl : s.g "lts" l = u)
    (hu : u ≠ 0) (hp : p < NPRIO) (hh : s.g "head" (u * NPRIO + p) = x) :
    x = 0 ∨ s.g "on" x = l := by
  have hc := hL.chain (u * NPRIO + p)
  rw [hh] at hc
  rcases hc.head_cases with e | hm
  · exact Or.inl e
  · exact Or.inr (mem_on hL hl hu hp hm)

/-- The wake's partner names the lock. -/
theorem t88_on {W : Nat → List Nat} (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c))
    {c : Fin n} (hp : 86 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 88) :
    s.g "on" ((s.cpu c).l "t") = (s.cpu c).l "l" := by
  obtain ⟨_, j, hj, hm⟩ := (hC c).partner hp
  obtain ⟨hts, hts0⟩ := (hC c).tsActive (by omega)
  exact mem_on hL hts hts0 hj hm

/-! ## What the footprint needs beyond the invariant

Facts of one CPU that `CpuOK` does not state, each kept from where a
branch or a clause makes it to where a slot reads it: which operation
a CPU is in, the move's level changing, a successor or predecessor or
old tail naming the lock, whose turnstile the wake holds at its
compare-and-swap, and at the release after a move all of these. -/

/-- At the release, after a move: what the move's slots need. -/
def EndOK (g : Store) (c : Cpu) : Prop :=
  g "on" (c.l "t") = c.l "l" ∧ c.l "t" ≠ 0 ∧ g "lts" (c.l "l") = c.l "ts" ∧ c.l "ts" ≠ 0 ∧
  c.l "q" < NPRIO ∧ c.l "p" < NPRIO ∧
  (c.l "pv" = 0 ∨ g "on" (c.l "pv") = c.l "l") ∧ (c.l "n" = 0 ∨ g "on" (c.l "n") = c.l "l") ∧
  (c.l "tl" = 0 ∨ g "on" (c.l "tl") = c.l "l")

structure Aux (g : Store) (c : Cpu) : Prop where
  op1  : (49 ≤ c.pc ∧ c.pc ≤ 93) → c.l "op" = 1
  op2  : (94 ≤ c.pc ∧ c.pc ≤ 121) → c.l "op" ≠ 1
  mL   : (98 ≤ c.pc ∧ c.pc ≤ 121) → c.l "m" = c.l "l"
  q101 : c.pc = 101 → c.l "q" = c.l "p"
  qp   : (103 ≤ c.pc ∧ c.pc ≤ 121) → c.l "q" ≠ c.l "p" ∧ c.l "q" < NPRIO
  n69  : c.pc = 69 → c.l "n" ≠ 0
  n112 : c.pc = 112 → c.l "n" ≠ 0
  tlB  : (31 ≤ c.pc ∧ c.pc ≤ 39) → c.l "tl" = 0 ∨ g "on" (c.l "tl") = c.l "l"
  nU   : (c.pc = 64 ∨ (66 ≤ c.pc ∧ c.pc ≤ 70)) → c.l "n" = 0 ∨ g "on" (c.l "n") = c.l "l"
  ts92 : c.pc = 92 → (g "lts" (c.l "l") = c.l "ts" ∧ c.l "ts" ≠ 0) ∨ g "ts" (c.l "t") = c.l "ts"
  pvC  : (105 ≤ c.pc ∧ c.pc ≤ 121) → c.l "pv" = 0 ∨ g "on" (c.l "pv") = c.l "l"
  nC   : (110 ≤ c.pc ∧ c.pc ≤ 121) → c.l "n" = 0 ∨ g "on" (c.l "n") = c.l "l"
  tlC  : (118 ≤ c.pc ∧ c.pc ≤ 121) → c.l "tl" = 0 ∨ g "on" (c.l "tl") = c.l "l"
  fin  : (c.pc = 122 ∨ c.pc = 123) → Gd.mv.holds c → EndOK g c

theorem aux_init (c : Cpu) (hc : c.pc = 0) (g : Store) : Aux g c := by
  constructor <;> intro hh <;> first | omega | (rcases hh with hh | hh <;> omega)

/-- Another CPU's step: the words the facts read are kept. -/
theorem Aux.frame {g g' : Store} {c : Cpu} (ha : Aux g c)
    (hon : inCrit c → ∀ x, g "on" x = c.l "l" → g' "on" x = c.l "l")
    (hlts : inCrit c → g' "lts" (c.l "l") = g "lts" (c.l "l"))
    (hts : c.pc = 92 → g' "ts" (c.l "t") = g "ts" (c.l "t")) : Aux g' c := by
  have on' : ∀ y, inCrit c → (c.l y = 0 ∨ g "on" (c.l y) = c.l "l") →
      (c.l y = 0 ∨ g' "on" (c.l y) = c.l "l") := fun y hc hy => hy.imp id (hon hc _)
  refine ⟨ha.op1, ha.op2, ha.mL, ha.q101, ha.qp, ha.n69, ha.n112, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hp; exact on' "tl" (by unfold inCrit; omega) (ha.tlB hp)
  · intro hp; exact on' "n" (by unfold inCrit; omega) (ha.nU hp)
  · intro hp
    rcases ha.ts92 hp with e | e
    · exact Or.inl (by rw [hlts (by unfold inCrit; omega)]; exact e)
    · exact Or.inr (by rw [hts hp]; exact e)
  · intro hp; exact on' "pv" (by unfold inCrit; omega) (ha.pvC hp)
  · intro hp; exact on' "n" (by unfold inCrit; omega) (ha.nC hp)
  · intro hp; exact on' "tl" (by unfold inCrit; omega) (ha.tlC hp)
  · intro hp hm
    have hc : inCrit c := by unfold inCrit; omega
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := ha.fin hp hm
    exact ⟨hon hc _ e1, e2, by rw [hlts hc]; exact e3, e4, e5, e6, on' "pv" hc e7,
      on' "n" hc e8, on' "tl" hc e9⟩

/-! ### The words another CPU's step keeps -/

section keep
variable {W : Nat → List Nat} (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c))

include h hC in
theorem self_id {k : Fin n} (hp : 17 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 47) :
    (s.cpu k).l "self" = k.val + 1 := by
  rw [(hC k).self hp, h.ids k]

include h hC in
/-- `on` names a lock while its chain is held: only the lock's own
section writes it, or a block's exchange of a thread that names none. -/
theorem on_keep (hoff : AwakeOff s) {j k : Fin n} (hjk : j ≠ k) (hj : inCrit (s.cpu j))
    (v : Nat) {x : Nat} (hx : s.g "on" x = (s.cpu j).l "l") :
    (step prog s k v).g "on" x = (s.cpu j).l "l" := by
  by_cases e : (step prog s k v).g "on" x = s.g "on" x
  · rw [e, hx]
  · obtain ⟨r, hm, hn, hxr⟩ := step_wr (Or.inl rfl) e
    simp only [wrList, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ |
      ⟨hp, rfl⟩ <;> simp only [onOf, ltsOf, tsOf, Ref.at_name, Ref.eval_at, vr, Expr.eval] at hn hxr
    all_goals first | (simp at hn; done) | skip
    · -- the block's exchange: the thread named no lock
      have h0 := hoff k (by omega)
      rw [← self_id h hC (by omega), ← hxr, hx] at h0
      have := l_pos hC j hj; omega
    · -- the wake's exchange: the lock's own thread
      have h1 := (hC k).onPop (by omega)
      rw [← hxr, hx] at h1
      exact (lock_ne h hC hjk hj (by unfold inCrit; omega) h1).elim

include h hC in
/-- A lock's turnstile word is written in the lock's section only. -/
theorem lts_keep {j k : Fin n} (hjk : j ≠ k) (hj : inCrit (s.cpu j)) (v : Nat) :
    (step prog s k v).g "lts" ((s.cpu j).l "l") = s.g "lts" ((s.cpu j).l "l") := by
  refine Classical.byContradiction fun e => ?_
  obtain ⟨r, hm, hn, hxr⟩ := step_wr (Or.inr (Or.inl rfl)) e
  simp only [wrList, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ |
    ⟨hp, rfl⟩ <;> simp only [onOf, ltsOf, tsOf, Ref.at_name, Ref.eval_at, vr, Expr.eval] at hn hxr
  all_goals first | (simp at hn; done) | skip
  all_goals exact lock_ne h hC hjk hj (by unfold inCrit; omega) hxr

include h hL hC in
/-- At the compare-and-swap the woken thread's turnstile word is the
waker's to write: no other CPU has the thread. -/
theorem ts_keep {j k : Fin n} (hjk : j ≠ k) (hj : (s.cpu j).pc = 92) (v : Nat) :
    (step prog s k v).g "ts" ((s.cpu j).l "t") = s.g "ts" ((s.cpu j).l "t") := by
  refine Classical.byContradiction fun e => ?_
  have hpj : poppedT (s.cpu j) = (s.cpu j).l "t" := by simp [poppedT, hj]
  obtain ⟨r, hm, hn, hxr⟩ := step_wr (Or.inr (Or.inr rfl)) e
  simp only [wrList, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ |
    ⟨hp, rfl⟩ <;> simp only [onOf, ltsOf, tsOf, Ref.at_name, Ref.eval_at, vr, Expr.eval] at hn hxr
  all_goals first | (simp at hn; done) | skip
  · -- the first exchange: CPU `k`'s own thread, which is not asleep
    obtain ⟨c', e1, hs⟩ := hL.popSpin j (by unfold popping; omega)
    rw [hpj, hxr, h.ids k] at e1
    have : c' = k := Fin.ext (by omega)
    subst this; unfold sleeping at hs; omega
  · -- the swap's first store: CPU `k`'s unlinked thread
    have hpk : poppedT (s.cpu k) = (s.cpu k).l "w" := by simp [poppedT, hp]
    exact hjk (hL.popU j k (by unfold popping; omega) (by unfold popping; omega)
      (by rw [hpj, hpk, hxr]))
  · -- the swap's second store: CPU `k`'s partner, which names `k`'s lock
    have h1 := t88_on hL hC (c := k) (by omega)
    have h2 := (hC j).onClr (by omega)
    rw [hpj, hxr, h1] at h2
    have := l_pos hC k (by unfold inCrit; omega); omega

end keep

/-! ### One step of the CPU itself -/

/-- A fact kept over the pcs `R`: every step into `R` is from an
entry of `E`, or from `R` with the locals `V` and the words `M`
kept. -/
def fldB (R : Nat → Bool) (E : List Nat) (V M : List String) : Bool :=
  (List.range 126).all fun pc =>
    match prog[pc]? with
    | none => true
    | some ins => E.contains pc || (ins.nextPcs pc).all fun pc' => !R pc' ||
        (R pc && V.all (fun y => ins.def? != some y) &&
          M.all fun m => match ins.wref? with | some r => r.name != m | none => true)

theorem fld_step {R : Nat → Bool} {E : List Nat} {V M : List String} (hf : fldB R E V M = true)
    {k : Fin n} {v : Nat} {ins : Instr} (hins : prog[(s.cpu k).pc]? = some ins)
    (hR : R ((step prog s k v).cpu k).pc = true) :
    (s.cpu k).pc ∈ E ∨ (R (s.cpu k).pc = true ∧
      (∀ y ∈ V, ((step prog s k v).cpu k).l y = (s.cpu k).l y) ∧
      ∀ m ∈ M, ∀ x, (step prog s k v).g m x = s.g m x) := by
  have hlt : (s.cpu k).pc < 126 := by
    have := (List.getElem?_eq_some_iff.1 hins).1; rwa [prog_length] at this
  have hall := List.all_eq_true.1 hf _ (List.mem_range.2 hlt)
  rw [hins] at hall
  simp only [Bool.or_eq_true] at hall
  rcases hall with hE | hA
  · exact Or.inl (by simpa using hE)
  · right
    have hpc : ((step prog s k v).cpu k).pc ∈ ins.nextPcs (s.cpu k).pc := by
      rw [step_self hins]; exact Wait.exec_pc_mem _ _ _ _
    have := List.all_eq_true.1 hA _ hpc
    rw [hR] at this
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at this
    obtain ⟨⟨h1, h2⟩, h3⟩ := this
    refine ⟨h1, fun y hy => ?_, fun m hm x => ?_⟩
    · rw [step_self hins]
      exact Wait.exec_keeps _ _ _ (by have := h2 y hy; simpa using this)
    · apply step_g_frame hins
      intro r hr ⟨e, _⟩
      have := h3 m hm
      rw [hr] at this
      simp only [bne_iff_ne, ne_eq] at this
      exact this (e ▸ rfl)

theorem br_step {k : Fin n} {v : Nat} {cnd : Cond} {t : Nat}
    (hins : prog[(s.cpu k).pc]? = some (Instr.br cnd t)) :
    ((step prog s k v).cpu k).pc = (if cnd.eval (s.cpu k) then (s.cpu k).pc + 1 else t) ∧
    ((step prog s k v).cpu k).l = (s.cpu k).l ∧ (step prog s k v).g = s.g := by
  rw [step_self hins, step_g hins]; simp [execInstr]

theorem ins_of {k : Fin n} {pc : Nat} {ins ins' : Instr} (hins : prog[(s.cpu k).pc]? = some ins)
    (hp : (s.cpu k).pc = pc) (h' : prog[pc]? = some ins') : ins = ins' := by
  rw [hp, h'] at hins; exact (Option.some.inj hins).symm

theorem post_pc {k : Fin n} {v : Nat} {ins : Instr} (hins : prog[(s.cpu k).pc]? = some ins) :
    ((step prog s k v).cpu k).pc ∈ ins.nextPcs (s.cpu k).pc := by
  rw [step_self hins]; exact Wait.exec_pc_mem _ _ _ _

theorem post_l {k : Fin n} {v : Nat} {ins : Instr} (hins : prog[(s.cpu k).pc]? = some ins)
    (hd : ins.def? = none) : ((step prog s k v).cpu k).l = (s.cpu k).l := by
  funext y; rw [step_self hins]; exact Wait.exec_keeps _ _ _ (by rw [hd]; simp)

theorem post_g_none {k : Fin n} {v : Nat} {ins : Instr} (hins : prog[(s.cpu k).pc]? = some ins)
    (hw : ins.wref? = none) : (step prog s k v).g = s.g := by
  funext w x; exact step_g_frame hins (by intro r hr; rw [hw] at hr; cases hr)

/-! The facts' checks of the text. -/

set_option maxRecDepth 100000

theorem f_op1 : fldB (fun pc => decide (49 ≤ pc ∧ pc ≤ 93)) [48] ["op"] [] = true := by
  unfold fldB; rw [prog_eq]; decide +kernel
theorem f_op2 : fldB (fun pc => decide (94 ≤ pc ∧ pc ≤ 121)) [48] ["op"] [] = true := by
  unfold fldB; rw [prog_eq]; decide +kernel
theorem f_mL : fldB (fun pc => decide (98 ≤ pc ∧ pc ≤ 121)) [97] ["m", "l"] [] = true := by
  unfold fldB; rw [prog_eq]; decide +kernel
theorem f_q101 : fldB (fun pc => decide (pc = 101)) [100] ["q", "p"] [] = true := by
  unfold fldB; rw [prog_eq]; decide +kernel
theorem f_qp : fldB (fun pc => decide (103 ≤ pc ∧ pc ≤ 121)) [100, 102] ["q", "p"] [] = true := by
  unfold fldB; rw [prog_eq]; decide +kernel
theorem f_n69 : fldB (fun pc => decide (pc = 69)) [66] ["n"] [] = true := by
  unfold fldB; rw [prog_eq]; decide +kernel
theorem f_n112 : fldB (fun pc => decide (pc = 112)) [109] ["n"] [] = true := by
  unfold fldB; rw [prog_eq]; decide +kernel
theorem f_tlB : fldB (fun pc => decide (31 ≤ pc ∧ pc ≤ 39)) [29, 30] ["tl", "l"] ["on"] = true := by
  unfold fldB; rw [prog_eq]; decide +kernel
theorem f_nU : fldB (fun pc => decide (pc = 64 ∨ (66 ≤ pc ∧ pc ≤ 70))) [63, 65] ["n", "l"] ["on"] =
    true := by
  unfold fldB; rw [prog_eq]; decide +kernel
theorem f_ts92 : fldB (fun pc => decide (pc = 92)) [77, 91] ["l", "ts", "t"] ["lts", "ts"] =
    true := by
  unfold fldB; rw [prog_eq]; decide +kernel
theorem f_pvC : fldB (fun pc => decide (105 ≤ pc ∧ pc ≤ 121)) [104] ["pv", "l"] ["on"] = true := by
  unfold fldB; rw [prog_eq]; decide +kernel
theorem f_nC : fldB (fun pc => decide (110 ≤ pc ∧ pc ≤ 121)) [109] ["n", "l"] ["on"] = true := by
  unfold fldB; rw [prog_eq]; decide +kernel
theorem f_tlC : fldB (fun pc => decide (118 ≤ pc ∧ pc ≤ 121)) [116, 117] ["tl", "l"] ["on"] =
    true := by
  unfold fldB; rw [prog_eq]; decide +kernel
theorem f_fin : fldB (fun pc => decide (pc = 122 ∨ pc = 123)) [121, 101, 93, 97]
    ["t", "l", "ts", "q", "p", "pv", "n", "tl", "op", "m"] ["on", "lts"] = true := by
  unfold fldB; rw [prog_eq]; decide +kernel

theorem p29 : prog[29]? = some (.br (.eq (.var "tl") (.sym "THREAD_NONE" 0)) 32) := by
  rw [prog_eq]; rfl
theorem p48 : prog[48]? = some (.br (.eq (.var "op") (.lit 1)) 94) := by rw [prog_eq]; rfl
theorem p66 : prog[66]? = some (.br (.eq (.var "n") (.sym "THREAD_NONE" 0)) 69) := by
  rw [prog_eq]; rfl
theorem p97 : prog[97]? = some (.br (.eq (.var "m") (.var "l")) 123) := by rw [prog_eq]; rfl
theorem p100 : prog[100]? = some (.br (.eq (.var "q") (.var "p")) 103) := by rw [prog_eq]; rfl
theorem p109 : prog[109]? = some (.br (.eq (.var "n") (.sym "THREAD_NONE" 0)) 112) := by
  rw [prog_eq]; rfl
theorem p116 : prog[116]? = some (.br (.eq (.var "tl") (.sym "THREAD_NONE" 0)) 119) := by
  rw [prog_eq]; rfl
theorem p30 : prog[30]? = some (.store (Ref.at "head" (.add (.mul (.var "ts") (.lit 4))
    (.var "p"))) (.var "self")) := by rw [prog_eq]; rfl
theorem p63 : prog[63]? = some (.store (Ref.at "head" (.add (.mul (.var "ts") (.lit 4))
    (.var "q"))) (.var "n")) := by rw [prog_eq]; rfl
theorem p77 : prog[77]? = some (.jmp 92) := by rw [prog_eq]; rfl
theorem p91 : prog[91]? = some (.assign "more" (.lit 1)) := by rw [prog_eq]; rfl
theorem p93 : prog[93]? = some (.jmp 123) := by rw [prog_eq]; rfl
theorem p101 : prog[101]? = some (.jmp 122) := by rw [prog_eq]; rfl
theorem p104 : prog[104]? = some (.load "pv" (Ref.at "tprev" (.var "t"))) := by rw [prog_eq]; rfl
theorem p117 : prog[117]? = some (.store (Ref.at "head" (.add (.mul (.var "ts") (.lit 4))
    (.var "p"))) (.var "t")) := by rw [prog_eq]; rfl
theorem p121 : prog[121]? = some (.store (Ref.at "tpri" (.var "t")) (.var "p")) := by
  rw [prog_eq]; rfl

/-- The branch at `pc` with condition `a = b` took the side `pc'`. -/
theorem br_eq_side {k : Fin n} {v : Nat} {a b : Expr} {t : Nat}
    (hins : prog[(s.cpu k).pc]? = some (Instr.br (.eq a b) t)) :
    (((step prog s k v).cpu k).pc = (s.cpu k).pc + 1 ∧ a.eval (s.cpu k) = b.eval (s.cpu k)) ∨
    (((step prog s k v).cpu k).pc = t ∧ a.eval (s.cpu k) ≠ b.eval (s.cpu k)) := by
  obtain ⟨hpc, -, -⟩ := br_step (v := v) hins
  by_cases hc : a.eval (s.cpu k) = b.eval (s.cpu k)
  · left; refine ⟨?_, hc⟩; rw [hpc]; simp [Cond.eval, hc]
  · right; refine ⟨?_, hc⟩; rw [hpc]; simp [Cond.eval, hc]

set_option maxHeartbeats 4000000 in
/-- The CPU's own step keeps its facts. -/
theorem aux_own {W W' : Nat → List Nat}
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) {k : Fin n} {v : Nat} (h' : Inv (step prog s k v))
    (hL' : ListsOK (step prog s k v) W') (hC' : ∀ c, CpuOK (step prog s k v).g W' ((step prog s k v).cpu c))
    (ha : Aux s.g (s.cpu k)) : Aux (step prog s k v).g ((step prog s k v).cpu k) := by
  have hk := hC k
  have hk' := hC' k
  obtain ⟨ins, hins⟩ : ∃ ins, prog[(s.cpu k).pc]? = some ins :=
    ⟨_, List.getElem?_eq_getElem (by rw [prog_length]; have := hk.pcMax; omega)⟩
  constructor
  · -- op1
    intro hR
    rcases fld_step f_op1 hins (by simpa using hR) with hE | ⟨hR0, hV, -⟩
    · have hp : (s.cpu k).pc = 48 := by simpa using hE
      have e := ins_of hins hp p48; subst e
      rcases br_eq_side (v := v) hins with ⟨hpc, hc⟩ | ⟨hpc, -⟩
      · rw [(br_step (v := v) hins).2.1]; simpa [Expr.eval] using hc
      · omega
    · rw [hV "op" (by simp)]; exact ha.op1 (by simpa using hR0)
  · -- op2
    intro hR
    rcases fld_step f_op2 hins (by simpa using hR) with hE | ⟨hR0, hV, -⟩
    · have hp : (s.cpu k).pc = 48 := by simpa using hE
      have e := ins_of hins hp p48; subst e
      rcases br_eq_side (v := v) hins with ⟨hpc, -⟩ | ⟨hpc, hc⟩
      · omega
      · rw [(br_step (v := v) hins).2.1]; simpa [Expr.eval] using hc
    · rw [hV "op" (by simp)]; exact ha.op2 (by simpa using hR0)
  · -- mL
    intro hR
    rcases fld_step f_mL hins (by simpa using hR) with hE | ⟨hR0, hV, -⟩
    · have hp : (s.cpu k).pc = 97 := by simpa using hE
      have e := ins_of hins hp p97; subst e
      rcases br_eq_side (v := v) hins with ⟨hpc, hc⟩ | ⟨hpc, -⟩
      · rw [(br_step (v := v) hins).2.1]; simpa [Expr.eval] using hc
      · omega
    · rw [hV "m" (by simp), hV "l" (by simp)]; exact ha.mL (by simpa using hR0)
  · -- q101
    intro hR
    rcases fld_step f_q101 hins (by simpa using hR) with hE | ⟨hR0, hV, -⟩
    · have hp : (s.cpu k).pc = 100 := by simpa using hE
      have e := ins_of hins hp p100; subst e
      rcases br_eq_side (v := v) hins with ⟨hpc, hc⟩ | ⟨hpc, -⟩
      · rw [(br_step (v := v) hins).2.1]; simpa [Expr.eval] using hc
      · omega
    · rw [hV "q" (by simp), hV "p" (by simp)]; exact ha.q101 (by simpa using hR0)
  · -- qp
    intro hR
    rcases fld_step f_qp hins (by simpa using hR) with hE | ⟨hR0, hV, -⟩
    · have hp : (s.cpu k).pc = 100 ∨ (s.cpu k).pc = 102 := by simpa using hE
      rcases hp with hp | hp
      · have e := ins_of hins hp p100; subst e
        rcases br_eq_side (v := v) hins with ⟨hpc, -⟩ | ⟨hpc, hc⟩
        · omega
        · rw [(br_step (v := v) hins).2.1]
          exact ⟨by simpa [Expr.eval] using hc, by
            have := hk'.qLt (by omega); rwa [(br_step (v := v) hins).2.1] at this⟩
      · exact absurd hp hk.dead.2.2
    · rw [hV "q" (by simp), hV "p" (by simp)]; exact ha.qp (by simpa using hR0)
  · -- n69
    intro hR
    rcases fld_step f_n69 hins (by simpa using hR) with hE | ⟨hR0, hV, -⟩
    · have hp : (s.cpu k).pc = 66 := by simpa using hE
      have e := ins_of hins hp p66; subst e
      rcases br_eq_side (v := v) hins with ⟨hpc, -⟩ | ⟨hpc, hc⟩
      · omega
      · rw [(br_step (v := v) hins).2.1]; simpa [Expr.eval] using hc
    · rw [hV "n" (by simp)]; exact ha.n69 (by simpa using hR0)
  · -- n112
    intro hR
    rcases fld_step f_n112 hins (by simpa using hR) with hE | ⟨hR0, hV, -⟩
    · have hp : (s.cpu k).pc = 109 := by simpa using hE
      have e := ins_of hins hp p109; subst e
      rcases br_eq_side (v := v) hins with ⟨hpc, -⟩ | ⟨hpc, hc⟩
      · omega
      · rw [(br_step (v := v) hins).2.1]; simpa [Expr.eval] using hc
    · rw [hV "n" (by simp)]; exact ha.n112 (by simpa using hR0)
  · -- tlB
    intro hR
    rcases fld_step f_tlB hins (by simpa using hR) with hE | ⟨hR0, hV, hM⟩
    · have hp : (s.cpu k).pc = 29 ∨ (s.cpu k).pc = 30 := by simpa using hE
      rcases hp with hp | hp
      · have e := ins_of hins hp p29; subst e
        rcases br_eq_side (v := v) hins with ⟨hpc, -⟩ | ⟨hpc, -⟩
        · omega
        · obtain ⟨ht0, hlast⟩ := hk'.tlLast hpc
          obtain ⟨hts, hts0⟩ := hk'.tsActive (by omega)
          exact Or.inr (mem_on hL' hts hts0 (hk'.pRange (by omega)) (mem_of_getLast? hlast))
      · have e := ins_of hins hp p30; subst e
        rw [post_l hins rfl]; exact Or.inl (hk.tl0 hp).1
    · rw [hV "tl" (by simp), hV "l" (by simp), hM "on" (by simp)]
      exact ha.tlB (by simpa using hR0)
  · -- nU
    intro hR
    rcases fld_step f_nU hins (by simpa using hR) with hE | ⟨hR0, hV, hM⟩
    · have hp : (s.cpu k).pc = 63 ∨ (s.cpu k).pc = 65 := by simpa using hE
      rcases hp with hp | hp
      · have e := ins_of hins hp p63; subst e
        have hpc : ((step prog s k v).cpu k).pc = 64 := by
          have := post_pc (v := v) hins; simp [Instr.nextPcs, hp] at this; exact this
        obtain ⟨hh, -, hq⟩ := hk'.gapW (Or.inl hpc)
        obtain ⟨hts, hts0⟩ := hk'.tsActive (by omega)
        exact head_on hL' hts hts0 hq hh
      · exact absurd hp hk.dead.2.1
    · rw [hV "n" (by simp), hV "l" (by simp), hM "on" (by simp)]
      exact ha.nU (by simpa using hR0)
  · -- ts92
    intro hR
    rcases fld_step f_ts92 hins (by simpa using hR) with hE | ⟨hR0, hV, hM⟩
    · have hp : (s.cpu k).pc = 77 ∨ (s.cpu k).pc = 91 := by simpa using hE
      rcases hp with hp | hp
      · have e := ins_of hins hp p77; subst e
        rw [post_l hins rfl, post_g_none hins rfl]
        exact Or.inr (hk.lastKeeps (by omega))
      · have e := ins_of hins hp p91; subst e
        rw [post_g_none hins rfl]
        have hl : ∀ y, y ≠ "more" → ((step prog s k v).cpu k).l y = (s.cpu k).l y := by
          intro y hy; rw [step_self hins]; exact Wait.exec_keeps _ _ _ (by simp [Instr.def?]; exact Ne.symm hy)
        rw [hl "l" (by decide), hl "ts" (by decide)]
        exact Or.inl (hk.tsActive (by omega))
    · rw [hV "l" (by simp), hV "ts" (by simp), hV "t" (by simp), hM "lts" (by simp),
        hM "ts" (by simp)]
      exact ha.ts92 (by simpa using hR0)
  · -- pvC
    intro hR
    rcases fld_step f_pvC hins (by simpa using hR) with hE | ⟨hR0, hV, hM⟩
    · have hp : (s.cpu k).pc = 104 := by simpa using hE
      have e := ins_of hins hp p104; subst e
      have hpc : ((step prog s k v).cpu k).pc = 105 := by
        have := post_pc (v := v) hins; simp [Instr.nextPcs, hp] at this; exact this
      have hpv := hk'.pvPrev (Or.inl hpc)
      have hin := hk'.inLevel (Or.inl ⟨by omega, by omega⟩)
      obtain ⟨hts, hts0⟩ := hk'.tsActive (by omega)
      have hq := hk'.qLt (by omega)
      obtain ⟨l1, l2, eW⟩ := List.append_of_mem hin
      have hm := hL'.mirror _ l1 _ l2 eW
        (h'.no_prevStale hL' hC' k (by unfold inCrit; omega) hts hq hin
          (by simp [prevStale, hpc]))
      rw [hpv] at hm
      cases hl1 : l1.getLast? with
      | none => left; rw [hm, hl1]; rfl
      | some a =>
        right
        rw [hm, hl1]
        have ha1 : a ∈ W' (iQ ((step prog s k v).cpu k)) := by
          rw [eW]; exact List.mem_append_left _ (mem_of_getLast? hl1)
        exact mem_on hL' hts hts0 hq ha1
    · rw [hV "pv" (by simp), hV "l" (by simp), hM "on" (by simp)]
      exact ha.pvC (by simpa using hR0)
  · -- nC
    intro hR
    rcases fld_step f_nC hins (by simpa using hR) with hE | ⟨hR0, hV, hM⟩
    · have hp : (s.cpu k).pc = 109 := by simpa using hE
      have e := ins_of hins hp p109; subst e
      rcases br_eq_side (v := v) hins with ⟨hpc, -⟩ | ⟨hpc, -⟩
      · exact Or.inl (hk'.n110 (by omega))
      · obtain ⟨l1, l2, eW, -, hn⟩ := hk'.gap (by omega)
        obtain ⟨hts, hts0⟩ := hk'.tsActive (by omega)
        have hq := hk'.qLt (by omega)
        cases l2 with
        | nil => left; simpa using hn
        | cons x l2 =>
          right
          simp only [List.head?_cons, Option.getD_some] at hn
          rw [hn]
          exact mem_on hL' hts hts0 hq (by show x ∈ W' (iQ _); rw [eW]; simp)
    · rw [hV "n" (by simp), hV "l" (by simp), hM "on" (by simp)]
      exact ha.nC (by simpa using hR0)
  · -- tlC
    intro hR
    rcases fld_step f_tlC hins (by simpa using hR) with hE | ⟨hR0, hV, hM⟩
    · have hp : (s.cpu k).pc = 116 ∨ (s.cpu k).pc = 117 := by simpa using hE
      rcases hp with hp | hp
      · have e := ins_of hins hp p116; subst e
        rcases br_eq_side (v := v) hins with ⟨hpc, -⟩ | ⟨hpc, -⟩
        · omega
        · obtain ⟨ht0, hlast⟩ := hk'.tlLastb hpc
          obtain ⟨hts, hts0⟩ := hk'.tsActive (by omega)
          exact Or.inr (mem_on hL' hts hts0 (hk'.pRange (by omega)) (mem_of_getLast? hlast))
      · have e := ins_of hins hp p117; subst e
        rw [post_l hins rfl]; exact Or.inl (hk.tl0b hp).1
    · rw [hV "tl" (by simp), hV "l" (by simp), hM "on" (by simp)]
      exact ha.tlC (by simpa using hR0)
  · -- fin
    intro hR hmv
    rcases fld_step f_fin hins (by simpa using hR) with hE | ⟨hR0, hV, hM⟩
    · have hp : (s.cpu k).pc = 121 ∨ (s.cpu k).pc = 101 ∨ (s.cpu k).pc = 93 ∨
          (s.cpu k).pc = 97 := by simpa using hE
      rcases hp with hp | hp | hp | hp
      · have e := ins_of hins hp p121; subst e
        have hl := post_l (v := v) hins rfl
        simp only [Gd.holds, hl] at hmv ⊢
        have hon : ∀ x, (step prog s k v).g "on" x = s.g "on" x := fun x =>
          step_g_frame hins (by intro r hr; simp [Instr.wref?] at hr; subst hr; simp)
        have hlt : ∀ x, (step prog s k v).g "lts" x = s.g "lts" x := fun x =>
          step_g_frame hins (by intro r hr; simp [Instr.wref?] at hr; subst hr; simp)
        simp only [EndOK, hon, hlt, hl]
        obtain ⟨o1, o2⟩ := hk.onT (by omega)
        obtain ⟨a1, a2⟩ := hk.tsActive (by omega)
        exact ⟨o1, o2, a1, a2, (ha.qp (by omega)).2, hk.pRange (by omega), ha.pvC (by omega),
          ha.nC (by omega), ha.tlC (by omega)⟩
      · have e := ins_of hins hp p101; subst e
        have hl := post_l (v := v) hins rfl
        simp only [Gd.holds, hl] at hmv
        exact absurd (ha.q101 hp) hmv.2.2
      · have e := ins_of hins hp p93; subst e
        have hl := post_l (v := v) hins rfl
        simp only [Gd.holds, hl] at hmv
        exact absurd (ha.op1 (by omega)) hmv.1
      · have e := ins_of hins hp p97; subst e
        rcases br_eq_side (v := v) hins with ⟨hpc, -⟩ | ⟨hpc, hc⟩
        · omega
        · have hl := (br_step (v := v) hins).2.1
          simp only [Gd.holds, hl] at hmv
          exact absurd (by simpa [Expr.eval] using hmv.2.1) hc
    · have hmv0 : Gd.mv.holds (s.cpu k) := by
        simp only [Gd.holds] at hmv ⊢
        rwa [hV "op" (by simp), hV "m" (by simp), hV "l" (by simp), hV "q" (by simp),
          hV "p" (by simp)] at hmv
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := ha.fin (by simpa using hR0) hmv0
      simp only [EndOK, hV "t" (by simp), hV "l" (by simp), hV "ts" (by simp), hV "q" (by simp),
        hV "p" (by simp), hV "pv" (by simp), hV "n" (by simp), hV "tl" (by simp),
        hM "on" (by simp), hM "lts" (by simp)]
      exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩

/-- The facts hold of every reachable state. -/
theorem aux_reach (hn : n ≤ NTHREADS) (hr : Reach prog (init n) s) :
    ∀ c, Aux s.g (s.cpu c) := by
  induction hr with
  | refl => intro c; exact aux_init _ rfl _
  | @next s k v hr ih =>
    intro c
    have h := inv_reach hn hr
    have h' := inv_step _ k v h
    obtain ⟨W, hL, hC⟩ := h.lists
    obtain ⟨W', hL', hC'⟩ := h'.lists
    by_cases hck : c = k
    · subst hck; exact aux_own hC h' hL' hC' (ih c)
    · rw [step_other hck]
      refine (ih c).frame ?_ ?_ ?_
      · intro hc x hx; exact on_keep h hC (awake_off hn hr) hck hc v hx
      · intro hc; exact lts_keep h hC hck hc v
      · intro hp; exact ts_keep h hL hC hck hp v

/-! ## Every footprint word and every protected access is claimed -/

section nf
variable {W : Nat → List Nat} (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c))

theorem poppedT_w {c : Cpu} (hp : 81 ≤ c.pc ∧ c.pc ≤ 89) : c.l "w" = poppedT c := by
  unfold poppedT; split <;> omega

theorem poppedT_t {c : Cpu} (hp : c.pc < 81 ∨ 89 < c.pc) : c.l "t" = poppedT c := by
  unfold poppedT; split <;> omega

include hC in
theorem factsB {j : Fin n} (hp : 23 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 39) :
    inCrit (s.cpu j) ∧ TClaim s j ((s.cpu j).l "ts") ∧ Claim s j ((s.cpu j).l "self") ∧
      (s.cpu j).l "p" < NPRIO := by
  have hk := hC j
  have hc : inCrit (s.cpu j) := by unfold inCrit; omega
  have hself : Claim s j ((s.cpu j).l "self") := by
    refine claim_on hc ?_
    rw [hk.self (by omega)]; exact hk.onSelf (by omega)
  refine ⟨hc, ?_, hself, hk.pRange (by omega)⟩
  by_cases h23 : (s.cpu j).pc = 23
  · refine tclaim_own hself ?_
    rw [hk.self (by omega)]; exact (hk.tsOwn h23).1
  · exact tclaim_act hc (hk.tsActive (by omega))

include hC in
theorem factsU {j : Fin n} (hp : 63 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 70) :
    inCrit (s.cpu j) ∧ TClaim s j ((s.cpu j).l "ts") ∧ (s.cpu j).l "q" < NPRIO := by
  have hk := hC j
  have hc : inCrit (s.cpu j) := by unfold inCrit; omega
  exact ⟨hc, tclaim_act hc (hk.tsActive (by omega)), hk.qLtW (by omega)⟩

include hC in
theorem factsS {j : Fin n} (ha : Aux s.g (s.cpu j)) (hp : 72 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 92) :
    inCrit (s.cpu j) ∧ TClaim s j ((s.cpu j).l "ts") := by
  have hk := hC j
  have hc : inCrit (s.cpu j) := by unfold inCrit; omega
  refine ⟨hc, ?_⟩
  by_cases h1 : (s.cpu j).pc ≤ 74
  · exact tclaim_act hc (hk.tsActive (by omega))
  by_cases h2 : (s.cpu j).pc ≤ 77
  · exact tclaim_own (claim_pop ⟨by omega, by omega⟩ (poppedT_t (by omega)))
      (hk.lastKeeps (by omega))
  by_cases h3 : (s.cpu j).pc ≤ 91
  · exact tclaim_act hc (hk.tsActive (by omega))
  rcases ha.ts92 (by omega) with e | e
  · exact tclaim_act hc e
  · exact tclaim_own (claim_pop ⟨by omega, by omega⟩ (poppedT_t (by omega))) e

include hC in
theorem factsC {j : Fin n} (ha : Aux s.g (s.cpu j))
    (hp : 106 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 123) (hmv : Gd.mv.holds (s.cpu j)) :
    inCrit (s.cpu j) ∧ TClaim s j ((s.cpu j).l "ts") ∧ (s.cpu j).l "q" < NPRIO ∧
      (s.cpu j).l "p" < NPRIO ∧ Claim s j ((s.cpu j).l "t") ∧
      (108 ≤ (s.cpu j).pc → (s.cpu j).l "pv" ≠ 0 → Claim s j ((s.cpu j).l "pv")) ∧
      (112 ≤ (s.cpu j).pc → (s.cpu j).l "n" ≠ 0 → Claim s j ((s.cpu j).l "n")) ∧
      (119 ≤ (s.cpu j).pc → (s.cpu j).l "tl" ≠ 0 → Claim s j ((s.cpu j).l "tl")) := by
  have hk := hC j
  have hc : inCrit (s.cpu j) := by unfold inCrit; omega
  have on0 : ∀ y, ((s.cpu j).l y = 0 ∨ s.g "on" ((s.cpu j).l y) = (s.cpu j).l "l") →
      (s.cpu j).l y ≠ 0 → Claim s j ((s.cpu j).l y) := fun y hy h0 =>
    claim_on hc (hy.resolve_left h0)
  by_cases h121 : (s.cpu j).pc ≤ 121
  · refine ⟨hc, tclaim_act hc (hk.tsActive (by omega)), (ha.qp (by omega)).2,
      hk.pRange (by omega), claim_on hc (hk.onT (by omega)).1, ?_, ?_, ?_⟩
    · intro h8; exact on0 "pv" (ha.pvC (by omega))
    · intro h8; exact on0 "n" (ha.nC (by omega))
    · intro h8; exact on0 "tl" (ha.tlC (by omega))
  · obtain ⟨e1, -, e3, e4, e5, e6, e7, e8, e9⟩ := ha.fin (by omega) hmv
    exact ⟨hc, tclaim_act hc ⟨e3, e4⟩, e5, e6, claim_on hc e1, fun _ => on0 "pv" e7,
      fun _ => on0 "n" e8, fun _ => on0 "tl" e9⟩

include hC in
/-- Every word in a CPU's footprint is the CPU's. -/
theorem pend_nf {j : Fin n} (ha : Aux s.g (s.cpu j)) {w : String} {x : Nat}
    (hp : Pend s j w x) : NF s j w x := by
  rcases hp with ⟨b, hb, hg, rfl, rfl⟩ | ⟨h1, h2, rfl, hx⟩
  · obtain ⟨lo, hi, hm, h1, h2⟩ := mem_slots.1 hb
    simp only [table, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    all_goals simp only [sl, vr, iPx, iQx, idx, Expr.eval] at hg ⊢
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Gd.holds, false_implies, implies_true, and_true] at hg
    · exact nf_lts (factsB hC ⟨h1, h2⟩).1
    · exact nf_ts (Or.inl rfl) (factsB hC ⟨h1, h2⟩).2.1
    · exact nf_ts (Or.inr rfl) (factsB hC ⟨h1, h2⟩).2.1
    · exact nf_lv (Or.inl rfl) (factsB hC ⟨h1, h2⟩).2.1 (factsB hC ⟨h1, h2⟩).2.2.2
    · exact nf_lv (Or.inr rfl) (factsB hC ⟨h1, h2⟩).2.1 (factsB hC ⟨h1, h2⟩).2.2.2
    · exact nf_thr (Or.inl rfl) (factsB hC ⟨h1, h2⟩).2.2.1
    · exact nf_thr (Or.inr (Or.inl rfl)) (factsB hC ⟨h1, h2⟩).2.2.1
    · exact nf_thr (Or.inr (Or.inr (Or.inl rfl))) (factsB hC ⟨h1, h2⟩).2.2.1
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact nf_thr (Or.inl rfl) (claim_on (factsB hC ⟨by omega, h2⟩).1
        ((ha.tlB ⟨by omega, h2⟩).resolve_left hg))
    · exact nf_lv (Or.inl rfl) (factsU hC ⟨h1, h2⟩).2.1 (factsU hC ⟨h1, h2⟩).2.2
    · exact nf_lv (Or.inr rfl) (factsU hC ⟨h1, h2⟩).2.1 (factsU hC ⟨h1, h2⟩).2.2
    · exact nf_thr (Or.inr (Or.inl rfl)) (claim_on (factsU hC ⟨by omega, h2⟩).1
        ((ha.nU (Or.inr ⟨by omega, h2⟩)).resolve_left hg))
    · exact nf_ts (Or.inr rfl) (factsS hC ha ⟨h1, h2⟩).2
    · exact nf_ts (Or.inl rfl) (factsS hC ha ⟨h1, h2⟩).2
    · exact nf_lts (factsS hC ha ⟨h1, h2⟩).1
    · exact nf_thr (Or.inr (Or.inr (Or.inr rfl))) (claim_pop ⟨by omega, by omega⟩ (poppedT_w ⟨by omega, h2⟩))
    · exact nf_thr (Or.inr (Or.inr (Or.inr rfl))) (claim_pop ⟨by omega, h2⟩ (poppedT_t (by omega)))
    · obtain ⟨-, hT, hq, -⟩ := factsC hC ha ⟨h1, h2⟩ hg; exact nf_lv (Or.inl rfl) hT hq
    · obtain ⟨-, hT, hq, -⟩ := factsC hC ha ⟨h1, h2⟩ hg; exact nf_lv (Or.inr rfl) hT hq
    · obtain ⟨-, hT, -, hp4, -⟩ := factsC hC ha ⟨h1, h2⟩ hg; exact nf_lv (Or.inl rfl) hT hp4
    · obtain ⟨-, hT, -, hp4, -⟩ := factsC hC ha ⟨h1, h2⟩ hg; exact nf_lv (Or.inr rfl) hT hp4
    · obtain ⟨-, -, -, -, ht, -⟩ := factsC hC ha ⟨h1, h2⟩ hg; exact nf_thr (Or.inl rfl) ht
    · obtain ⟨-, -, -, -, ht, -⟩ := factsC hC ha ⟨h1, h2⟩ hg
      exact nf_thr (Or.inr (Or.inl rfl)) ht
    · obtain ⟨-, -, -, -, ht, -⟩ := factsC hC ha ⟨h1, h2⟩ hg
      exact nf_thr (Or.inr (Or.inr (Or.inl rfl))) ht
    · obtain ⟨-, -, -, -, -, hpv, -⟩ := factsC hC ha ⟨by omega, h2⟩ hg.1
      exact nf_thr (Or.inl rfl) (hpv h1 hg.2)
    · obtain ⟨-, -, -, -, -, -, hn, -⟩ := factsC hC ha ⟨by omega, h2⟩ hg.1
      exact nf_thr (Or.inr (Or.inl rfl)) (hn h1 hg.2)
    · obtain ⟨-, -, -, -, -, -, -, htl⟩ := factsC hC ha ⟨by omega, h2⟩ hg.1
      exact nf_thr (Or.inl rfl) (htl h1 hg.2)
  · exact nf_thr (Or.inr (Or.inr (Or.inr rfl))) (claim_on (by unfold inCrit; omega) hx)

include hL hC in
/-- Every protected load is of the loading CPU's word. -/
theorem load_nf {i : Fin n} {r : Ref} (hm : ((s.cpu i).pc, r) ∈ ldList) :
    NF s i r.name (r.eval (s.cpu i)) := by
  have hk := hC i
  simp only [ldList, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ |
    ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ |
    ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩
  all_goals have hci : inCrit (s.cpu i) := by unfold inCrit; rw [hp]; decide
  all_goals simp only [ltsOf, tsOf, tailAt, headAt, cntOf, tnextOf, tprevOf, tpriOf, idx, vr,
    Ref.at_name, Ref.eval_at, Expr.eval]
  · exact nf_lts hci
  · refine nf_thr (Or.inr (Or.inr (Or.inr rfl))) (claim_on hci ?_)
    rw [hk.self (by omega)]; exact hk.onSelf (by omega)
  · exact nf_lv (Or.inr rfl) (tclaim_act hci (hk.tsActive (by omega))) (hk.pRange (by omega))
  · exact nf_ts (Or.inr rfl) (tclaim_act hci (hk.tsActive (by omega)))
  · exact nf_lts hci
  · exact nf_lv (Or.inl rfl) (tclaim_act hci (hk.tsActive (by omega))) (hk.scanLt (by omega))
  · exact nf_lv (Or.inl rfl) (tclaim_act hci (hk.tsActive (by omega))) (hk.scanLt (by omega))
  · obtain ⟨ht0, hq, hh⟩ := hk.found (by omega)
    obtain ⟨hts, hts0⟩ := hk.tsActive (by omega)
    exact nf_thr (Or.inl rfl) (claim_on hci ((head_on hL hts hts0 hq hh).resolve_left ht0))
  · obtain ⟨ht0, hq, hh⟩ := hk.found (by omega)
    obtain ⟨hts, hts0⟩ := hk.tsActive (by omega)
    exact nf_thr (Or.inr (Or.inl rfl))
      (claim_on hci ((head_on hL hts hts0 hq hh).resolve_left ht0))
  · exact nf_ts (Or.inr rfl) (tclaim_act hci (hk.tsActive (by omega)))
  · exact nf_thr (Or.inr (Or.inr (Or.inr rfl))) (claim_pop (by omega) (poppedT_t (by omega)))
  · exact nf_lv (Or.inl rfl) (tclaim_act hci (hk.tsActive (by omega))) (hk.scanLt (by omega))
  · exact nf_lv (Or.inl rfl) (tclaim_act hci (hk.tsActive (by omega))) (hk.scanLt (by omega))
  · exact nf_thr (Or.inr (Or.inr (Or.inr rfl))) (claim_on hci (t88_on hL hC (by omega)))
  · exact nf_lts hci
  · exact nf_thr (Or.inr (Or.inr (Or.inl rfl))) (claim_on hci (hk.onT (by omega)).1)
  · exact nf_thr (Or.inl rfl) (claim_on hci (hk.onT (by omega)).1)
  · exact nf_thr (Or.inr (Or.inl rfl)) (claim_on hci (hk.onT (by omega)).1)
  · exact nf_lv (Or.inr rfl) (tclaim_act hci (hk.tsActive (by omega))) (hk.pRange (by omega))

include hC in
theorem needG_holds {k : Fin n} (ha : Aux s.g (s.cpu k)) {g : Gd} (hg : g ∈ needG (s.cpu k).pc) :
    g.holds (s.cpu k) := by
  have hk := hC k
  unfold needG at hg
  simp only [List.mem_append] at hg
  rcases hg with ((hg | hg) | hg) | hg <;> split at hg <;> simp at hg <;> subst hg
  · rename_i hp
    rcases hp with hp | hp
    · exact (hk.tlLast hp).1
    · exact (hk.tlLastb hp).1
  · rename_i hp
    rcases hp with hp | hp
    · exact ha.n69 hp
    · exact ha.n112 hp
  · rename_i hp; exact hk.pv106 hp
  · rename_i hp; exact ⟨ha.op2 (by omega), ha.mL (by omega), (ha.qp (by omega)).1⟩

theorem p88 : prog[88]? = some (.store (Ref.at "ts" (.var "t")) (.var "ts")) := by
  rw [prog_eq]; rfl

include hL hC in
/-- A plain store's word is in its CPU's footprint already. -/
theorem store_in_pend {k : Fin n} (ha : Aux s.g (s.cpu k)) {r : Ref} {e : Expr}
    (hins : prog[(s.cpu k).pc]? = some (Instr.store r e)) : Pend s k r.name (r.eval (s.cpu k)) := by
  have hk := hC k
  have ht := text_at hins
  simp only [textB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
  rcases ht.1.1.2.2 with (hp | hp) | hany
  · exact absurd hp hk.dead.2.1
  · have e := ins_of hins hp p88
    cases e
    exact Or.inr ⟨by omega, by omega, rfl, t88_on hL hC (by omega)⟩
  · obtain ⟨b, hb, hh⟩ := List.any_eq_true.1 hany
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hh
    obtain ⟨⟨hnm, hix⟩, hgd⟩ := hh
    refine Or.inl ⟨b, hb, fun g hg => needG_holds hC ha (by simpa using hgd g hg), hnm, ?_⟩
    unfold Ref.eval; rw [hix]

end nf

/-! ## The footprint form -/

theorem p89 : prog[89]? = some (.assign "t" (.var "w")) := by rw [prog_eq]; rfl
theorem p2 : prog[2]? = some (.xchg "_" (Ref.at "ts" (.add .cpu (.lit 1))) (.add .cpu (.lit 1))) := by
  rw [prog_eq]; rfl

/-- Across its own instruction that does not drain, a CPU's footprint
only grows. -/
theorem keep_own {k : Fin n} {v : Nat} {ins : Instr} (hins : prog[(s.cpu k).pc]? = some ins)
    (hdr : ins.drains = false) {w : String} {x : Nat} (hp : Pend s k w x) :
    Pend (step prog s k v) k w x := by
  have ht := text_at hins
  simp only [textB, Bool.and_eq_true] at ht
  have hkb := ht.1.1.1
  simp only [keepB, hdr, Bool.false_or, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
    List.all_eq_true] at hkb
  have hpc := post_pc (v := v) hins
  have hid : ((step prog s k v).cpu k).id = (s.cpu k).id := by
    rw [step_self hins]; exact Wait.exec_id _ _ _ _
  rcases hkb with h89 | ⟨hsl, hmem⟩
  · have e := ins_of hins h89 p89; subst e
    have hpc' : ((step prog s k v).cpu k).pc = 90 := by
      simpa [Instr.nextPcs, h89] using hpc
    have hl : ∀ y, y ≠ "t" → ((step prog s k v).cpu k).l y = (s.cpu k).l y := fun y hy => by
      rw [step_self hins]; exact Wait.exec_keeps _ _ _ (by simp [Instr.def?]; exact Ne.symm hy)
    have htw : ((step prog s k v).cpu k).l "t" = (s.cpu k).l "w" := by
      rw [step_self hins]; simp [execInstr, upd_apply, Expr.eval]
    have hg : (step prog s k v).g = s.g := post_g_none hins rfl
    rcases hp with ⟨b, hb, -, rfl, rfl⟩ | ⟨-, -, rfl, hx⟩
    · obtain ⟨lo, hi, hm, h1, h2⟩ := mem_slots.1 hb
      rw [h89] at h1 h2
      simp only [table, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (try omega)
      · exact Or.inl ⟨sl "cnt" (vr "ts"), mem_slots.2 ⟨72, 92, by simp [table], by omega, by omega⟩,
          by simp [sl], rfl, by simp [sl, vr, Expr.eval, hl "ts" (by decide)]⟩
      · exact Or.inl ⟨sl "sobj" (vr "ts"), mem_slots.2 ⟨72, 92, by simp [table], by omega, by omega⟩,
          by simp [sl], rfl, by simp [sl, vr, Expr.eval, hl "ts" (by decide)]⟩
      · exact Or.inl ⟨sl "lts" (vr "l"), mem_slots.2 ⟨72, 92, by simp [table], by omega, by omega⟩,
          by simp [sl], rfl, by simp [sl, vr, Expr.eval, hl "l" (by decide)]⟩
      · exact Or.inl ⟨sl "ts" (vr "t"), mem_slots.2 ⟨90, 92, by simp [table], by omega, by omega⟩,
          by simp [sl], rfl, by simp [sl, vr, Expr.eval, htw]⟩
    · exact Or.inr ⟨by omega, by omega, rfl, by rw [hg, hl "l" (by decide)]; exact hx⟩
  · rcases hp with ⟨b, hb, hg, rfl, rfl⟩ | ⟨h1, h2, rfl, hx⟩
    · obtain ⟨hin, hv⟩ := hsl _ hpc b hb
      have hl : ∀ y ∈ b.vars, ((step prog s k v).cpu k).l y = (s.cpu k).l y := fun y hy => by
        rw [step_self hins]; exact Wait.exec_keeps _ _ _ (by simpa using hv y hy)
      refine Or.inl ⟨b, by simpa using hin, fun g hgm => ?_, rfl, ?_⟩
      · exact (Gd.holds_congr g fun y hy => hl y (by
          simp only [Slot.vars, List.mem_append, List.mem_flatMap]
          exact Or.inr ⟨g, hgm, hy⟩)).2 (hg g hgm)
      · exact eval_congr b.ix hid fun y hy => hl y (by simp [Slot.vars, hy])
    · simp only [Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true, Bool.and_eq_true,
        List.all_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hmem
      rcases hmem with hn | ⟨⟨hnx, hdl⟩, hwr⟩
      · exact absurd ⟨h1, h2⟩ hn
      · obtain ⟨p1, p2⟩ := hnx _ hpc
        refine Or.inr ⟨p1, p2, rfl, ?_⟩
        have hlk : ((step prog s k v).cpu k).l "l" = (s.cpu k).l "l" := by
          rw [step_self hins]; exact Wait.exec_keeps _ _ _ (by simpa using hdl)
        rw [hlk, step_g_frame hins (by
          intro r hr ⟨e, _⟩
          rw [hr] at hwr
          simp only [bne_iff_ne, ne_eq] at hwr
          exact hwr e.symm)]
        exact hx

/-- Another CPU's step leaves a CPU's footprint as it was. -/
theorem keep_other {W : Nat → List Nat} (h : Inv s) (hC : ∀ c, CpuOK s.g W (s.cpu c))
    (hoff : AwakeOff s) {k j : Fin n} (hjk : j ≠ k) (v : Nat) {w : String} {x : Nat}
    (hp : Pend s j w x) : Pend (step prog s k v) j w x := by
  unfold Pend at hp ⊢
  rw [step_other hjk]
  rcases hp with hp | ⟨h1, h2, h3, hx⟩
  · exact Or.inl hp
  · exact Or.inr ⟨h1, h2, h3, on_keep h hC hoff hjk (by unfold inCrit; omega) v hx⟩

theorem pend_prot {s : Sys n} {j : Fin n} {w : String} {x : Nat} (hp : Pend s j w x) : protW w := by
  rcases hp with ⟨b, hb, -, rfl, -⟩ | ⟨-, -, rfl, -⟩
  · obtain ⟨lo, hi, hm, -, -⟩ := mem_slots.1 hb
    exact List.all_eq_true.1 table_prot _ hm
  · rfl

/-- The turnstile's first exchange, of CPU `i`'s own thread's word, is
in no other CPU's footprint: the thread names no lock and is not
asleep. -/
theorem first_apart {W : Nat → List Nat} (h : Inv s) (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (hoff : AwakeOff s) {i j : Fin n} (hij : i ≠ j)
    (hp : (s.cpu i).pc = 2) (hj : NF s j "ts" ((s.cpu i).id + 1)) : False := by
  rcases hj with ⟨he, -⟩ | ⟨he, -⟩ | ⟨-, hcl⟩ | ⟨he, -⟩ | ⟨he, -⟩
  all_goals try (simp at he; done)
  · rw [h.ids i] at hcl
    rcases hcl with ⟨hcj, hon | ⟨hpj, ht⟩⟩
    · have := hoff i (by omega)
      rw [hon] at this
      have := l_pos hC j hcj; omega
    · obtain ⟨c', e, hs⟩ := hL.popSpin j (by unfold popping; omega)
      rw [← ht] at e
      have : c' = i := Fin.ext (by omega)
      subst this; unfold sleeping at hs; omega

/-- **The footprint discipline.** Every plain store's word is in its
CPU's footprint, which only grows until the CPU drains and is left
alone by other CPUs' steps; two CPUs' footprints, and a footprint and
another CPU's access to a protected word, are apart. -/
theorem footprint (hn : n ≤ NTHREADS) : Footprint (n := n) prog protW Pend where
  plain := fun pc r e hins => by
    have := text_at hins
    simp only [textB, Bool.and_eq_true] at this
    exact this.1.1.2.1
  pendProt := fun s j w x hp => pend_prot hp
  noSwitch := fun s _ k a b hins => absurd rfl ((no_ctx hins).1 a b)
  keepOwn := fun s _ k v ins hins hdr w x hp => keep_own hins hdr hp
  keepOther := fun s hr k j v hjk w x hp => by
    have h := inv_reach hn hr
    obtain ⟨W, -, hC⟩ := h.lists
    exact keep_other h hC (awake_off hn hr) hjk v hp
  stored := fun s hr k v r e hins => by
    obtain ⟨W, hL, hC⟩ := (inv_reach hn hr).lists
    exact keep_own hins rfl (store_in_pend hL hC (aux_reach hn hr k) hins)
  apartPend := fun s hr i j hij w x hi hj => by
    have h := inv_reach hn hr
    obtain ⟨W, hL, hC⟩ := h.lists
    exact nf_apart h hL hC hij (pend_nf hC (aux_reach hn hr i) hi) (pend_nf hC (aux_reach hn hr j) hj)
  apartAcc := fun s hr i j hij ins r hins hrf hp hj => by
    have h := inv_reach hn hr
    obtain ⟨W, hL, hC⟩ := h.lists
    have hnj := pend_nf hC (aux_reach hn hr j) hj
    have ht := text_at hins
    simp only [textB, hrf, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
    rcases ht.1.2 with ((hnp | hst) | h2) | hld
    · simp only [Bool.not_eq_true'] at hnp
      exact absurd hp (by unfold protW; rw [hnp]; decide)
    · obtain ⟨r', e', rfl⟩ := Instr.isStore_eq hst
      simp only [Instr.ref?, Option.some.injEq] at hrf
      subst hrf
      exact nf_apart h hL hC hij (pend_nf hC (aux_reach hn hr i) (store_in_pend hL hC
        (aux_reach hn hr i) hins)) hnj
    · have e := ins_of hins h2 p2; subst e
      simp only [Instr.ref?, Option.some.injEq] at hrf
      subst hrf
      simp only [Ref.at_name, Ref.eval_at, Expr.eval] at hnj
      exact first_apart h hL hC (awake_off hn hr) hij h2 hnj
    · cases ins with
      | load x r' =>
        simp only [Instr.ref?, Option.some.injEq] at hrf
        subst hrf
        exact nf_apart h hL hC hij (load_nf hL hC (by simpa using hld)) hnj
      | _ => simp at hld

/-! ## The theorems under TSO -/

section tso
variable {T : SysT n}

/-- Every x86-TSO state the program reaches has, as its drained view,
a state the program reaches under SC. -/
theorem turnstile2_view (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) :
    Reach prog (init n) T.view :=
  (drf_tso_foot (footprint hn) h).1

/-- The invariant holds of the drained view of every x86-TSO state the
program reaches. -/
theorem turnstile2_tso (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) : Inv T.view :=
  inv_reach hn (turnstile2_view hn h)

/-- What a store buffer holds: words of its CPU's footprint. -/
theorem pending_tso (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) : BufIn Pend T :=
  (drf_tso_foot (footprint hn) h).2

/-- The pcs where a buffer may hold a store: the four store windows. -/
def inWin (pc : Nat) : Prop :=
  (23 ≤ pc ∧ pc ≤ 39) ∨ (63 ≤ pc ∧ pc ≤ 70) ∨ (72 ≤ pc ∧ pc ≤ 92) ∨ (106 ≤ pc ∧ pc ≤ 123)

theorem pend_win {s : Sys n} {j : Fin n} {w : String} {x : Nat} (hp : Pend s j w x) :
    inWin (s.cpu j).pc := by
  unfold inWin
  rcases hp with ⟨b, hb, -⟩ | ⟨h1, h2, -⟩
  · obtain ⟨lo, hi, hm, h1, h2⟩ := mem_slots.1 hb
    simp only [table, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
  · omega

/-- A CPU outside the four store windows has nothing pending: in
particular one spinning for its chain lock, asleep in its block, or
past the release. -/
theorem buffers_tso (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) (j : Fin n)
    (hj : ¬ inWin (T.cpu j).pc) : T.buf j = [] := by
  cases hb : T.buf j with
  | nil => rfl
  | cons e t =>
    exfalso
    have := pending_tso hn h j e (by rw [hb]; exact List.mem_cons_self)
    exact hj (pend_win this)

/-- A word the program writes only by read-modify-writes (`on`,
`state`, `current`, the chain lock's) is in memory as the view has
it. -/
theorem unprot_tso (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) {w : String} (hw : ¬ protW w)
    (x : Nat) : T.view.g w x = T.g w x := by
  simp only [SysT.view_g]
  apply drainAll_at
  intro j e he ⟨h1, _⟩
  exact hw (h1 ▸ pend_prot (pending_tso hn h j e he))

/-! The named theorems of concurrency/turnstile2_named.lean and
concurrency/turnstile2_wakers.lean, of the drained view. A statement
of pcs and locals only holds of `T` itself (`T.view.cpu = T.cpu`), and
one of `on` and `state` of `T`'s memory (`unprot_tso`). -/

theorem chain_exclusive_tso (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) :
    ChainExclusive T.view := chain_exclusive hn (turnstile2_view hn h)
theorem wake_finds_blocked_tso (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) :
    WakeFindsBlocked T.view := wake_finds_blocked hn (turnstile2_view hn h)
theorem ownership_tso (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) : Ownership T.view :=
  ownership hn (turnstile2_view hn h)
theorem active_named_tso (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) :
    ActiveNamed T.view := active_named hn (turnstile2_view hn h)
theorem fifos_tso (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) : Fifos T.view :=
  fifos hn (turnstile2_view hn h)
theorem pop_unlisted_tso (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) :
    PopUnlisted T.view := pop_unlisted hn (turnstile2_view hn h)
theorem pop_exclusive_tso (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) :
    PopExclusive T.view := pop_exclusive hn (turnstile2_view hn h)
theorem wake_takes_best_tso (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) :
    WakeTakesBest T.view := wake_takes_best hn (turnstile2_view hn h)
theorem on_under_chain_tso (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) :
    OnUnderChain T.view := on_under_chain hn (turnstile2_view hn h)
theorem awake_off_tso (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) : AwakeOff T.view :=
  awake_off hn (turnstile2_view hn h)
theorem wake_cleared_tso (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) :
    WakeCleared T.view := wake_cleared hn (turnstile2_view hn h)
theorem move_enrolled_tso (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) :
    MoveEnrolled T.view := move_enrolled hn (turnstile2_view hn h)

theorem pop_asleep_tso (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) (c : Fin n)
    (hc : popping (T.cpu c)) :
    ∃ c' : Fin n, c'.val + 1 = poppedT (T.cpu c) ∧ sleeping (T.cpu c') ∧
      T.view.g "state" (poppedT (T.cpu c)) = BLOCKED :=
  pop_asleep hn (turnstile2_view hn h) c hc
theorem wake_takes_one_tso (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) (c : Fin n)
    (hp : (T.cpu c).pc = 92) :
    (∃ c' : Fin n, c'.val + 1 = (T.cpu c).l "t" ∧ sleeping (T.cpu c')) ∧
    T.view.g "state" ((T.cpu c).l "t") = BLOCKED ∧
    (∀ i, ¬ onList T.view i ((T.cpu c).l "t")) ∧
    (∀ c' : Fin n, (T.cpu c').pc = 92 → (T.cpu c').l "t" = (T.cpu c).l "t" → c' = c) :=
  wake_takes_one hn (turnstile2_view hn h) c hp
theorem queued_in_block_tso (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) {l p τ : Nat}
    {L : List Nat} (hl : T.view.g "lts" l ≠ 0) (hp : p < NPRIO)
    (hc : Chain (Nxt T.view.g) (T.view.g "head" (T.view.g "lts" l * NPRIO + p)) L) (hτ : τ ∈ L) :
    ∃ c : Fin n, c.val + 1 = τ ∧ (T.cpu c).l "l" = l ∧
      (appended (T.cpu c) ∨ (sleeping (T.cpu c) ∧ T.view.g "state" τ = BLOCKED)) :=
  queued_in_block hn (turnstile2_view hn h) hl hp hc hτ

/-- The wake's compare-and-swap finds its thread BLOCKED in memory as
it is: `state` is written by read-modify-writes only. -/
theorem wake_finds_blocked_mem (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) (c : Fin n)
    (hp : (T.cpu c).pc = 92) : T.g "state" ((T.cpu c).l "t") = BLOCKED := by
  rw [← unprot_tso hn h (by simp [protW, protB])]
  exact wake_finds_blocked_tso hn h c hp

/-- A thread outside its block names no lock in memory as it is: `on`
is written by exchanges only. -/
theorem awake_off_mem (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) (c : Fin n)
    (hp : (T.cpu c).pc ≤ 17 ∨ 46 ≤ (T.cpu c).pc) : T.g "on" (c.val + 1) = 0 := by
  rw [← unprot_tso hn h (by simp [protW, protB])]
  exact awake_off_tso hn h c hp

end tso

/-- info: 'Concurrency.Turnstile2.turnstile2_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms turnstile2_tso
/-- info: 'Concurrency.Turnstile2.buffers_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms buffers_tso
/-- info: 'Concurrency.Turnstile2.unprot_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unprot_tso

end Concurrency.Turnstile2
