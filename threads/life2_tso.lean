-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.life2_tso_stab

/-!
# threads/life2_tso.lean

threads/life2.lean's program under x86-TSO (PLAN.md, S4's grain (6)):
the lifetime theorems, the token's and the queues', of the drained
state of every run of model/Switch.lean's machine on the program the
C mirrors, with no discipline assumed.

## The form, and why

model/Switch.lean's bridge does not apply to life2.lean's program:
two of its plain loads are made with stores pending of words another
CPU writes meanwhile (threads/life2_tso_prog.lean's header: the
reaper's read of a zombie's state at 34, behind its own store of
`reaping`; thread_exit's first read of `zombies` at 193). So the
theorems are carried in two steps.

1. `tso_sim`: every state `F` the machine reaches on life2.lean's
   program is matched by a state `F2` it reaches on
   threads/life2_tso_prog.lean's (the two stores of `reaping` made at
   once, the read at 193 a read of any value): the CPUs and the
   context table are the same, `F2`'s buffers are `F`'s without their
   leading stores of `reaping`, and `F2`'s memory is `F`'s with those
   applied (`Rel`).
2. threads/life2_tso_stab.lean: the drained view of `F2` is an SC
   state of that program, of which threads/life2_tso_thm.lean has the
   theorems.

And the two views are one (`view_eq`), so `life_tso`: **the drained
view of `F` is a state threads/life2_tso_prog.lean's program reaches
under sequential consistency.** It is not claimed to be a state
life2.lean's own program reaches: by the read at 193 it need not be
(two reads that each miss the other CPU's write, which no
interleaving gives).

## The theorems

Of every state `F` the machine reaches on life2.lean's program,
`n ≤ NCPU`, with `F.view` its drained view (every buffer emptied,
saves included; its CPUs are `F`'s):

* `inv_tso`: the lifetime invariant, the token, the cache's lock and
  the scheduler's facts hold of `F.view`;
* threads/life2_thm.lean's and life2_queue.lean's theorems, the same
  statements of `F.view`: `recycle_published_tso`,
  `recycle_unlisted_tso`, `zombie_states_tso`,
  `exit_marks_running_tso`, `arrival_holds_tso`,
  `wake_not_zombie_tso`, `hand_exclusive_tso`, `firm_blocked_tso`,
  `unborn_blocked_tso`, `cache_ok_tso`, `enrolled_parked_tso`,
  `exit_in_no_hand_tso`, `exit_armed_tso`, `queued_not_blocked_tso`,
  `recycle_unqueued_tso`;
* of the machine itself: `resume_saved_tso` (no CPU is at the switch
  about to resume a thread whose save is in another CPU's buffer) and
  `buffers_tso` (nothing is pending outside the windows).

## Why the simulation holds

A store of `reaping` is first in its CPU's buffer (the exchange that
took the flag or the list, or the push's lock, drained it, and
nothing but stores of `reaping` follows until the read-modify-write
after the second), so the buffer is such stores and then the rest
(`Rel.buf`). Taking them as made at once changes what a load reads
only for a load of `reaping`, which is the holder of `reap_busy`'s
own, at 27, with nothing pending. That no other CPU has such a store
pending then is mutual exclusion on the flag, read of the comparison
program's lagging SC state (`lag_held`, `Rel.cnd`): a CPU with a
store of `reaping` pending is still inside the flag's section, or
has the store that gives the flag back behind it in its buffer, and
either way holds the flag in the lagging state (`Run.replay_back`).
The exchange at 30 or 37 returns what its local already holds, by the
lifetime invariant and the token of that state (`fact_30`, `fact_37`).
The read at 193 returns a value below 13 because `zombies` is never
stored plainly, so the read is of memory, which is an SC state's,
whose zombie list is of workers.

## What is assumed

As model/Switch.lean and arch/x86_64/INVARIANTS.md ("Memory model")
have it: stores wait in a per-CPU buffer in order, a load sees its
own CPU's buffer, locked instructions drain it. `n ≤ NCPU`.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 2000

namespace Threads.Life2.P2
open Model Model.Switch
open Scheduler.Whole3 (isSw isSw_false)
open Threads (BLOCKED RUNNING RUNNABLE WAKING)
open Scheduler.Loop (NCPU isWorker)
open Threads.Life (LL Lists holdK gR readW readL)

variable {n : Nat}

/-! ## Buffers with stores of `reaping` at their head -/

/-- A store of `reaping`. -/
def early (v : Nat) : Ent := Ent.st "reaping" 0 v

/-- No store of `reaping` and none of `zombies`. -/
def clean (b : BufF) : Prop := ∀ w i v, Ent.st w i v ∈ b → w ≠ "reaping" ∧ w ≠ "zombies"

/-- Two memories that differ at most in `reaping`. -/
def offCell (g g' : Store) : Prop := ∀ w i, ¬ (w = "reaping" ∧ i = 0) → g w i = g' w i

theorem clean_nil : clean [] := fun _ _ _ h => by simp at h

theorem clean_tail {e : Ent} {b : BufF} (h : clean (e :: b)) : clean b :=
  fun w i v hm => h w i v (List.mem_cons_of_mem _ hm)

theorem clean_snoc {e : Ent} {b : BufF} (h : clean b)
    (he : ∀ w i v, e = Ent.st w i v → w ≠ "reaping" ∧ w ≠ "zombies") : clean (b ++ [e]) := by
  intro w i v hm
  rcases List.mem_append.1 hm with hm | hm
  · exact h w i v hm
  · exact he w i v (List.mem_singleton.1 hm).symm

/-- The table's half of a drain does not read memory. -/
theorem drain_snd (g g' : Store) (x : Nat → Ctxt) (b : BufF) :
    (drain (g, x) b).2 = (drain (g', x) b).2 := by
  induction b generalizing g g' x with
  | nil => rfl
  | cons e b ih =>
    rw [drain_cons, drain_cons]
    cases e with
    | st w i v => exact ih _ _ _
    | sv t cx => exact ih _ _ _

/-- A drain keeps two memories apart only where they were. -/
theorem drain_off {g g' : Store} (x : Nat → Ctxt) (b : BufF) (h : offCell g g') :
    offCell (drain (g, x) b).1 (drain (g', x) b).1 := by
  induction b generalizing g g' x with
  | nil => exact h
  | cons e b ih =>
    rw [drain_cons, drain_cons]
    cases e with
    | st w i v =>
      refine ih _ ?_
      intro w' i' hc
      simp only [Store.set_def]
      split
      · rfl
      · exact h w' i' hc
    | sv t cx => exact ih _ h

/-- A drain leaves a word no entry stores. -/
theorem drain_keep (g : Store) (x : Nat → Ctxt) (b : BufF) (w0 : String) (i0 : Nat)
    (h : ∀ w i v, Ent.st w i v ∈ b → w ≠ w0) : (drain (g, x) b).1 w0 i0 = g w0 i0 := by
  induction b generalizing g x with
  | nil => rfl
  | cons e b ih =>
    rw [drain_cons]
    have ht : ∀ w i v, Ent.st w i v ∈ b → w ≠ w0 := fun w i v hm =>
      h w i v (List.mem_cons_of_mem _ hm)
    cases e with
    | st w i v =>
      have hne := h w i v (List.mem_cons.2 (Or.inl rfl))
      show (drain (g.set w i v, x) b).1 w0 i0 = g w0 i0
      rw [ih _ _ ht]
      simp only [Store.set_def]
      split
      · rename_i hh; exact absurd hh.1.symm hne
      · rfl
    | sv t cx => exact ih _ _ ht

/-- Stores of `reaping` write `reaping` alone, and no context. -/
theorem drain_early (g : Store) (x : Nat → Ctxt) (vs : List Nat) :
    (drain (g, x) (vs.map early)).2 = x ∧ offCell (drain (g, x) (vs.map early)).1 g := by
  induction vs generalizing g with
  | nil => exact ⟨rfl, fun _ _ _ => rfl⟩
  | cons v vs ih =>
    obtain ⟨h1, h2⟩ := ih (g.set "reaping" 0 v)
    refine ⟨h1, fun w i hc => ?_⟩
    have := h2 w i hc
    simp only [Store.set_def, hc, ite_false] at this
    exact this

/-- And leave the last one's value there. -/
theorem drain_early_last (g : Store) (x : Nat → Ctxt) (vs : List Nat) (v : Nat)
    (h : vs.getLast? = some v) : (drain (g, x) (vs.map early)).1 "reaping" 0 = v := by
  induction vs generalizing g with
  | nil => simp at h
  | cons a vs ih =>
    cases vs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at h
      subst h
      simp [drain, early, Ent.app, Store.set_def]
    | cons b t =>
      rw [List.getLast?_cons_cons] at h
      exact ih (g.set "reaping" 0 a) h

/-- The holder's own view: its stores of `reaping` over memory are the
memory in which they are made already. -/
theorem view_holder {g g2 : Store} (x : Nat → Ctxt) {E : List Nat} (B : BufF)
    (hoff : offCell g2 g) (hcell : ∀ v, E.getLast? = some v → g2 "reaping" 0 = v) (hne : E ≠ []) :
    drain (g, x) (E.map early ++ B) = drain (g2, x) B := by
  rw [drain_append]
  obtain ⟨h1, h2⟩ := drain_early g x E
  have hv : ∃ v, E.getLast? = some v := by
    cases hl : E.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 hl) hne
    | some v => exact ⟨v, rfl⟩
  obtain ⟨v, hv⟩ := hv
  have : drain (g, x) (E.map early) = (g2, x) := by
    refine Prod.ext (funext fun w => funext fun i => ?_) h1
    by_cases hc : w = "reaping" ∧ i = 0
    · obtain ⟨rfl, rfl⟩ := hc
      show (drain (g, x) (E.map early)).1 "reaping" 0 = g2 "reaping" 0
      rw [drain_early_last g x E v hv, hcell v hv]
    · show (drain (g, x) (E.map early)).1 w i = g2 w i
      rw [h2 w i hc, hoff w i hc]
  rw [this]

/-- A read-modify-write of another word, on two memories that differ
at most in `reaping`: the same result, the same difference. -/
theorem rmw_frame {ins : Instr} (hd : ins.drains = true)
    (hr : ∀ r, ins.wref? = some r → r.name ≠ "reaping") {g g' : Store} (c : Cpu) (v : Nat)
    (h : offCell g g') :
    (execInstr g c v ins).2 = (execInstr g' c v ins).2 ∧
    offCell (execInstr g c v ins).1 (execInstr g' c v ins).1 ∧
    (execInstr g c v ins).1 "reaping" 0 = g "reaping" 0 ∧
    (execInstr g' c v ins).1 "reaping" 0 = g' "reaping" 0 := by
  cases ins with
  | fetchAdd x r e =>
    have hn := hr r rfl
    have hg : g r.name (r.eval c) = g' r.name (r.eval c) := h _ _ (fun hc => hn hc.1)
    refine ⟨by simp only [execInstr, hg], fun w i hc => ?_, ?_, ?_⟩
    · simp only [execInstr, Store.set_def, hg]
      split
      · rfl
      · exact h w i hc
    · simp [execInstr, Store.set_def, Ne.symm hn]
    · simp [execInstr, Store.set_def, Ne.symm hn]
  | cas x r a b =>
    have hn := hr r rfl
    have hg : g r.name (r.eval c) = g' r.name (r.eval c) := h _ _ (fun hc => hn hc.1)
    refine ⟨by simp only [execInstr, hg], fun w i hc => ?_, ?_, ?_⟩
    · simp only [execInstr, hg]
      split
      · simp only [Store.set_def]
        split
        · rfl
        · exact h w i hc
      · exact h w i hc
    · simp only [execInstr]
      split <;> simp [Store.set_def, Ne.symm hn]
    · simp only [execInstr]
      split <;> simp [Store.set_def, Ne.symm hn]
  | xchg x r e =>
    have hn := hr r rfl
    have hg : g r.name (r.eval c) = g' r.name (r.eval c) := h _ _ (fun hc => hn hc.1)
    refine ⟨by simp only [execInstr, hg], fun w i hc => ?_, ?_, ?_⟩
    · simp only [execInstr, Store.set_def]
      split
      · rfl
      · exact h w i hc
    · simp [execInstr, Store.set_def, Ne.symm hn]
    · simp [execInstr, Store.set_def, Ne.symm hn]
  | fence => exact ⟨rfl, h, rfl, rfl⟩
  | _ => simp [Instr.drains] at hd

/-! ## The program's text -/

/-- Where a store of `reaping` may be pending behind the flag: from
the first to the store that gives the flag back, and to the push's
lock. -/
def zoneB (pc : Nat) : Bool := decide ((31 ≤ pc ∧ pc ≤ 44) ∨ (71 ≤ pc ∧ pc ≤ 77))

/-- The store that gives the flag back. -/
def rbStore : Instr := .store (Ref.scalar "reap_busy") (.lit 0)

/-- No store of `reaping` or `zombies`, and of `reap_busy` only at
77; `reaping` is loaded at 27 only and exchanged at 30 and 37 only. -/
def chkNames (pc : Nat) (ins : Instr) : Bool :=
  (match ins with
   | .store r _ => r.name != "reaping" && r.name != "zombies" && (r.name != "reap_busy" || pc == 77)
   | .load _ r => r.name != "reaping" || pc == 27
   | _ => true) &&
  (match ins.wref? with
   | some r => !ins.drains || r.name != "reaping" || pc == 30 || pc == 37
   | none => true)

/-- From the zone a step drains, gives the flag back, or stays. -/
def chkZone (pc : Nat) (ins : Instr) : Bool :=
  !zoneB pc || (!isSw ins &&
    (ins.drains || (pc == 77 && ins == rbStore) || (ins.nextPcs pc).all zoneB))

/-- A non-draining instruction of a window that can step to where the
flag is held is where it is held. -/
def chkHold (pc : Nat) (ins : Instr) : Bool :=
  !Wb pc || ins.drains || isSw ins ||
    !((ins.nextPcs pc).any fun q => decide (23 ≤ q ∧ q ≤ 77)) || decide (27 ≤ pc ∧ pc ≤ 77)

set_option maxRecDepth 100000 in
theorem text_check : ((List.range prog.length).all fun pc =>
    match prog[pc]? with
    | none => true
    | some ins => chkNames pc ins && chkZone pc ins && chkHold pc ins) = true := by
  decide +kernel

theorem text (pc : Nat) (ins : Instr) (hins : prog[pc]? = some ins) :
    chkNames pc ins = true ∧ chkZone pc ins = true ∧ chkHold pc ins = true := by
  have hlt : pc < prog.length := (List.getElem?_eq_some_iff.1 hins).1
  have := List.all_eq_true.1 text_check pc (List.mem_range.2 hlt)
  simp only [hins, Bool.and_eq_true] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

set_option maxRecDepth 100000 in
/-- Where the flag is held, by the lifetime invariant's key. -/
theorem hold_tbl : ∀ p, p < 449 →
    ((27 ≤ p ∧ p ≤ 77) → 14 ≤ rp2 p ∧ rp2 p ≤ 34) ∧
    (¬ (23 ≤ p ∧ p ≤ 77) → ¬ (rp2 p = 10 ∨ rp2 p = 11 ∨ (14 ≤ rp2 p ∧ rp2 p ≤ 34))) := by
  decide +kernel

theorem held_pc {c : Cpu} (hlt : c.pc < 449) (h : 27 ≤ c.pc ∧ c.pc ≤ 77) : holdK (key2 c) :=
  Or.inr (by simpa [key2, kpc2, pcc] using (hold_tbl _ hlt).1 h)

theorem held_zone {c : Cpu} (hlt : c.pc < 449) (h : holdK (key2 c)) : 23 ≤ c.pc ∧ c.pc ≤ 77 := by
  apply Classical.byContradiction
  intro hn
  refine (hold_tbl _ hlt).2 hn ?_
  unfold holdK at h
  simp only [key2, kpc2, pcc] at h
  omega

/-! ## Who holds the flag, in the lagging state -/

/-- The entries of a run that are stores were made by stores the run
reaches. -/
theorem Run.split_st {prog : List Instr} {W : Nat → Prop} {g : Store} {x : Nat → Ctxt}
    {c c' : Cpu} {b : BufF} (h : Run prog W g x c b c') {w : String} {i v : Nat}
    (hm : Ent.st w i v ∈ b) :
    ∃ b1 cm r e, Run prog W g x c b1 cm ∧ prog[cm.pc]? = some (Instr.store r e) ∧
      r.name = w := by
  induction h with
  | done g x c => simp at hm
  | loc v' ins' hW' hins' hl' _ ih =>
    obtain ⟨b1, cm, r, e, hr, hi, hn⟩ := ih hm
    exact ⟨b1, cm, r, e, Run.loc v' ins' hW' hins' hl' hr, hi, hn⟩
  | @st g x c c' b r' e' hW' hins' _ ih =>
    rcases List.mem_cons.1 hm with h0 | h0
    · cases h0
      exact ⟨[], c, r', e', Run.done _ _ _, hins', rfl⟩
    · obtain ⟨b1, cm, r, e, hr, hi, hn⟩ := ih h0
      exact ⟨_, cm, r, e, Run.st r' e' hW' hins' hr, hi, hn⟩
  | sw sa ld hW' hins' _ ih =>
    rcases List.mem_cons.1 hm with h0 | h0
    · cases h0
    · obtain ⟨b1, cm, r, e, hr, hi, hn⟩ := ih h0
      exact ⟨_, cm, r, e, Run.sw sa ld hW' hins' hr, hi, hn⟩
  | ci t p hW' hins' _ ih =>
    rcases List.mem_cons.1 hm with h0 | h0
    · cases h0
    · obtain ⟨b1, cm, r, e, hr, hi, hn⟩ := ih h0
      exact ⟨_, cm, r, e, Run.ci t p hW' hins' hr, hi, hn⟩

/-- Holding the flag is kept going back over a non-draining
instruction of a window: the flag is taken by an exchange. -/
theorem held_back (hn : n ≤ NCPU) (s : Sys n) (hr : Reach prog (init n) s) (k : Fin n) (v : Nat)
    (ins : Instr) (hins : prog[(s.cpu k).pc]? = some ins) (hW : Wb (s.cpu k).pc = true)
    (hdr : ins.drains = false) (hq : holdK (key2 ((step prog s k v).cpu k))) :
    holdK (key2 (s.cpu k)) := by
  have hlt := (sch2 hn hr).pcLt k
  have hlt' := (sch2 hn (Reach.next k v hr)).pcLt k
  have hz := held_zone hlt' hq
  by_cases hsw : ∃ a b, ins = Instr.switch a b
  · obtain ⟨a, b, rfl⟩ := hsw
    rw [switch_pc hn hr k v hins] at hz
    omega
  · have hs : ∀ a b, ins ≠ Instr.switch a b := fun a b hh => hsw ⟨a, b, hh⟩
    have hmem := step_pc_mem s k v hins hs
    have h := (text _ ins hins).2.2
    have hany : ((ins.nextPcs (s.cpu k).pc).any fun q => decide (23 ≤ q ∧ q ≤ 77)) = true :=
      List.any_eq_true.2 ⟨_, hmem, by simpa using hz⟩
    simp only [chkHold, hW, hdr, isSw_false hs, hany, Bool.not_true, Bool.false_or,
      decide_eq_true_eq] at h
    exact held_pc hlt h

/-- **A CPU inside the flag's section past its first store of
`reaping`, or with the store that gives the flag back still in its
buffer, holds the flag in the lagging state.** -/
theorem lag_held (hn : n ≤ NCPU) {F2 : SysF n} {s : Sys n}
    (hs : LagInv prog (fun pc => Wb pc = true) F2 s) (k : Fin n)
    (hc : zoneB (F2.cpu k).pc = true ∨ Ent.st "reap_busy" 0 0 ∈ F2.buf k) :
    holdK (key2 (s.cpu k)) := by
  have hQ : ∀ s : Sys n, Reach prog (init n) s → ∀ (k : Fin n) (v : Nat) ins,
      prog[(s.cpu k).pc]? = some ins → Wb (s.cpu k).pc = true → ins.drains = false →
      holdK (key2 ((step prog s k v).cpu k)) → holdK (key2 (s.cpu k)) :=
    fun s hr k v ins hins hW hdr hq => held_back hn s hr k v ins hins hW hdr hq
  have hzone : ∀ c : Cpu, c.pc < 449 → zoneB c.pc = true → holdK (key2 c) := fun c hlt hz => by
    simp only [zoneB, decide_eq_true_eq] at hz
    exact held_pc hlt (by omega)
  rcases hs.cpu k with ⟨hb, hck⟩ | ⟨-, hrun, -, -⟩
  · rcases hc with hz | hm
    · rw [hck]
      exact hzone _ (by rw [← hck]; exact (sch2 hn hs.reach).pcLt k) hz
    · rw [hb] at hm; simp at hm
  · rcases hc with hz | hm
    · obtain ⟨s', hr', hc', hq⟩ := hrun.replay_back (Q := fun s k => holdK (key2 (s.cpu k))) hQ
        s k hs.reach rfl hs.g hs.ctx
      refine hq ?_
      show holdK (key2 (s'.cpu k))
      rw [hc']
      exact hzone _ (by rw [← hc']; exact (sch2 hn hr').pcLt k) hz
    · obtain ⟨b1, cm, r, e, hpre, hi, hrn⟩ := Run.split_st hrun hm
      obtain ⟨s', hr', hc', hq⟩ := hpre.replay_back (Q := fun s k => holdK (key2 (s.cpu k))) hQ
        s k hs.reach rfl hs.g hs.ctx
      refine hq ?_
      show holdK (key2 (s'.cpu k))
      rw [hc']
      have hlt : cm.pc < 449 := by rw [← hc']; exact (sch2 hn hr').pcLt k
      have h := (text _ _ hi).1
      simp only [chkNames, hrn, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
      have h77 : cm.pc = 77 := by
        rcases h.1.2 with h | h
        · exact absurd rfl h
        · exact h
      exact held_pc hlt (by omega)

/-! ## The relation between the two machines -/

/-- `F2`, a state of the comparison program's machine, stands for
`F`, a state of life2.lean's: the same CPUs and contexts; `F`'s
buffers are `F2`'s behind stores of `reaping` (`E k`, the values,
oldest first); `F2`'s memory is `F`'s with those stores made; at most
one CPU has any, and it is in the flag's section or has the store that
gives the flag back pending. -/
structure Rel (F F2 : SysF n) (E : Fin n → List Nat) : Prop where
  cpu : F2.cpu = F.cpu
  ctx : F2.ctx = F.ctx
  buf : ∀ k, F.buf k = (E k).map early ++ F2.buf k
  cln : ∀ k, clean (F2.buf k)
  off : offCell F2.g F.g
  cell0 : (∀ k, E k = []) → F2.g "reaping" 0 = F.g "reaping" 0
  cellk : ∀ k v, (E k).getLast? = some v → F2.g "reaping" 0 = v
  one : ∀ k j, E k ≠ [] → E j ≠ [] → k = j
  cnd : ∀ k, E k ≠ [] → zoneB (F2.cpu k).pc = true ∨ Ent.st "reap_busy" 0 0 ∈ F2.buf k

section rel
variable {F F2 : SysF n} {E : Fin n → List Nat}

/-- A CPU that alone may have stores of `reaping` pending sees the
same memory and contexts on both machines. -/
theorem Rel.view (hR : Rel F F2 E) (j : Fin n) (hj : ∀ i, i ≠ j → E i = []) :
    drain (F.g, F.ctx) (F.buf j) = drain (F2.g, F2.ctx) (F2.buf j) := by
  rw [hR.buf j, hR.ctx]
  by_cases he : E j = []
  · have hall : ∀ k, E k = [] := fun k => by
      by_cases hk : k = j
      · rw [hk]; exact he
      · exact hj k hk
    have hg : F2.g = F.g := funext fun w => funext fun i => by
      by_cases hc : w = "reaping" ∧ i = 0
      · obtain ⟨rfl, rfl⟩ := hc; exact hR.cell0 hall
      · exact hR.off w i hc
    rw [he, hg]; rfl
  · exact view_holder F.ctx (F2.buf j) hR.off (hR.cellk j) he

/-- Every CPU sees the same contexts on both. -/
theorem Rel.ctxv (hR : Rel F F2 E) (j : Fin n) :
    (drain (F.g, F.ctx) (F.buf j)).2 = (drain (F2.g, F2.ctx) (F2.buf j)).2 := by
  rw [hR.buf j, hR.ctx, drain_append]
  have h1 := (drain_early F.g F.ctx (E j)).1
  have : drain (F.g, F.ctx) ((E j).map early) =
      ((drain (F.g, F.ctx) ((E j).map early)).1, F.ctx) := Prod.ext rfl h1
  rw [this]; exact drain_snd _ _ _ _

/-- A CPU with no store of `reaping` pending sees memories that
differ at most in `reaping`. -/
theorem Rel.offv (hR : Rel F F2 E) (j : Fin n) (he : E j = []) :
    offCell (drain (F2.g, F2.ctx) (F2.buf j)).1 (drain (F.g, F.ctx) (F.buf j)).1 := by
  rw [hR.buf j, he, hR.ctx]
  exact drain_off _ _ hR.off

/-- An entry made on both machines. -/
theorem Rel.enter (hR : Rel F F2 E) (j : Fin n) (ent : Ent) (c' : Cpu)
    (hcl : ∀ w i v, ent = Ent.st w i v → w ≠ "reaping" ∧ w ≠ "zombies")
    (hz : zoneB (F2.cpu j).pc = true → zoneB c'.pc = true ∨ ent = Ent.st "reap_busy" 0 0) :
    Rel { F with buf := upd F.buf j (F.buf j ++ [ent]), cpu := upd F.cpu j c' }
      { F2 with buf := upd F2.buf j (F2.buf j ++ [ent]), cpu := upd F2.cpu j c' } E where
  cpu := by show upd F2.cpu j c' = upd F.cpu j c'; rw [hR.cpu]
  ctx := hR.ctx
  buf := fun k => by
    show upd F.buf j _ k = _ ++ upd F2.buf j _ k
    by_cases hk : k = j
    · subst hk; simp only [upd_same]; rw [hR.buf k, List.append_assoc]
    · simp only [upd_ne _ _ _ _ hk]; exact hR.buf k
  cln := fun k => by
    show clean (upd F2.buf j _ k)
    by_cases hk : k = j
    · subst hk; simp only [upd_same]; exact clean_snoc (hR.cln k) hcl
    · simp only [upd_ne _ _ _ _ hk]; exact hR.cln k
  off := hR.off
  cell0 := hR.cell0
  cellk := hR.cellk
  one := hR.one
  cnd := fun k hk => by
    show zoneB ((upd F2.cpu j c') k).pc = true ∨ _ ∈ upd F2.buf j _ k
    by_cases hkj : k = j
    · subst hkj; simp only [upd_same]
      rcases hR.cnd k hk with h | h
      · rcases hz h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (by rw [h']; simp)
      · exact Or.inr (List.mem_append.2 (Or.inl h))
    · simp only [upd_ne _ _ _ _ hkj]; exact hR.cnd k hk

/-- A local step made on both machines. -/
theorem Rel.loc (hR : Rel F F2 E) (j : Fin n) (c' : Cpu)
    (hz : zoneB (F2.cpu j).pc = true → zoneB c'.pc = true) :
    Rel { F with cpu := upd F.cpu j c' } { F2 with cpu := upd F2.cpu j c' } E where
  cpu := by show upd F2.cpu j c' = upd F.cpu j c'; rw [hR.cpu]
  ctx := hR.ctx
  buf := hR.buf
  cln := hR.cln
  off := hR.off
  cell0 := hR.cell0
  cellk := hR.cellk
  one := hR.one
  cnd := fun k hk => by
    show zoneB ((upd F2.cpu j c') k).pc = true ∨ _
    by_cases hkj : k = j
    · subst hkj; simp only [upd_same]
      rcases hR.cnd k hk with h | h
      · exact Or.inl (hz h)
      · exact Or.inr h
    · simp only [upd_ne _ _ _ _ hkj]; exact hR.cnd k hk

/-- A read-modify-write of the one CPU that may have stores of
`reaping` pending: it drains them, and the machines are equal. -/
theorem Rel.drainA (hR : Rel F F2 E) (j : Fin n) (hj : ∀ i, i ≠ j → E i = [])
    (g' : Store) (x' : Nat → Ctxt) (c' : Cpu) :
    Rel { g := g', ctx := x', buf := upd F.buf j [], cpu := upd F.cpu j c' }
      { g := g', ctx := x', buf := upd F2.buf j [], cpu := upd F2.cpu j c' } (fun _ => []) where
  cpu := by show upd F2.cpu j c' = upd F.cpu j c'; rw [hR.cpu]
  ctx := rfl
  buf := fun k => by
    show upd F.buf j [] k = _ ++ upd F2.buf j [] k
    by_cases hk : k = j
    · subst hk; simp only [upd_same]; rfl
    · simp only [upd_ne _ _ _ _ hk]; rw [hR.buf k, hj k hk]
  cln := fun k => by
    show clean (upd F2.buf j [] k)
    by_cases hk : k = j
    · subst hk; simp only [upd_same]; exact clean_nil
    · simp only [upd_ne _ _ _ _ hk]; exact hR.cln k
  off := fun _ _ _ => rfl
  cell0 := fun _ => rfl
  cellk := fun _ _ h => by simp at h
  one := fun _ _ h => absurd rfl h
  cnd := fun _ h => absurd rfl h

/-- A read-modify-write of a CPU while another has stores of `reaping`
pending. -/
theorem Rel.drainB (hR : Rel F F2 E) (j i : Fin n) (hi : i ≠ j) (hEi : E i ≠ [])
    (gA gB : Store) (x' : Nat → Ctxt) (c' : Cpu) (hoff : offCell gB gA)
    (hc : gB "reaping" 0 = F2.g "reaping" 0) :
    Rel { g := gA, ctx := x', buf := upd F.buf j [], cpu := upd F.cpu j c' }
      { g := gB, ctx := x', buf := upd F2.buf j [], cpu := upd F2.cpu j c' } E where
  cpu := by show upd F2.cpu j c' = upd F.cpu j c'; rw [hR.cpu]
  ctx := rfl
  buf := fun k => by
    show upd F.buf j [] k = _ ++ upd F2.buf j [] k
    by_cases hk : k = j
    · subst hk; simp only [upd_same]
      have : E k = [] := Classical.byContradiction fun h => hi (hR.one i k hEi h)
      rw [this]; rfl
    · simp only [upd_ne _ _ _ _ hk]; exact hR.buf k
  cln := fun k => by
    show clean (upd F2.buf j [] k)
    by_cases hk : k = j
    · subst hk; simp only [upd_same]; exact clean_nil
    · simp only [upd_ne _ _ _ _ hk]; exact hR.cln k
  off := hoff
  cell0 := fun h => absurd (h i) hEi
  cellk := fun k v h => by show gB "reaping" 0 = v; rw [hc]; exact hR.cellk k v h
  one := hR.one
  cnd := fun k hk => by
    show zoneB ((upd F2.cpu j c') k).pc = true ∨ _ ∈ upd F2.buf j [] k
    have hkj : k ≠ j := fun e => hi ((hR.one i k hEi hk).trans e)
    simp only [upd_ne _ _ _ _ hkj]; exact hR.cnd k hk

end rel

/-! ## What the lagging state gives the simulation -/

/-- A CPU inside the flag's section with nothing pending is the only
one that can have a store of `reaping` pending. -/
theorem excl_hold (hn : n ≤ NCPU) {F F2 : SysF n} {E : Fin n → List Nat}
    (h2 : ReachF prog (initF n) F2) (hR : Rel F F2 E) (i j : Fin n) (hEi : E i ≠ [])
    (hb : F2.buf j = []) (hp : 27 ≤ (F2.cpu j).pc ∧ (F2.cpu j).pc ≤ 77) : i = j := by
  obtain ⟨s, hs⟩ := switch_tso windows (stable hn) h2
  have hi := lag_held hn hs i (hR.cnd i hEi)
  have hcj : s.cpu j = F2.cpu j := by
    rcases hs.cpu j with ⟨-, h⟩ | ⟨hne, -⟩
    · exact h
    · exact absurd hb hne
  have hj : holdK (key2 (s.cpu j)) := by
    rw [hcj]; exact held_pc (by rw [← hcj]; exact (sch2 hn hs.reach).pcLt j) hp
  have hL := (inv_reach hn hs.reach).1
  unfold L2 at hL
  exact hL.holdU i j hi hj

/-- The zombie list's head is no thread or a worker that was made:
below 13. -/
theorem zombies_lt (hn : n ≤ NCPU) {s : Sys n} (hr : Reach prog (init n) s) :
    s.g "zombies" 0 < 13 := by
  obtain ⟨hL, hT, -⟩ := inv_reach hn hr
  unfold L2 at hL
  obtain ⟨Lz, Lp, Lq, hl⟩ := hL.lists
  obtain ⟨Lc, hTT⟩ := hT.glob
  have hz : gR s.g "zombies" 0 = s.g "zombies" 0 := by simp [gR, readW]
  have key : ∀ τ, gR s.g "zombies" 0 = τ → τ = 0 ∨ τ ∈ Lz → τ < 13 := by
    intro τ _ h
    rcases h with h0 | hm
    · omega
    · have hd := hl.md _ (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl hm))))
      have hw := (hL.dead _ hd).1
      have hdm : gM tW s.g "dead" τ = 1 := by
        have : gR s.g "dead" τ = s.g "dead" τ := by simp [gR, readW]
        rw [this] at hd
        simpa [gM, tW] using hd
      have hb : gM tW s.g "born" τ ≠ 0 := fun hb0 => by
        have := ((hTT.th τ hw).unborn hb0).2.1
        omega
      have := (hTT.bornR τ hb).2
      omega
  rw [← hz]
  exact key _ rfl hl.cz.head_cases

/-! ## The simulation -/

section sim
variable {F F2 : SysF n} {E : Fin n → List Nat}

theorem stepF_store {P : List Instr} {F : SysF n} {i : Fin n} (v : Nat) {r : Ref} {e : Expr}
    (hins : P[(F.cpu i).pc]? = some (Instr.store r e)) :
    stepF P F i v =
      { F with buf := upd F.buf i
                 (F.buf i ++ [Ent.st r.name (r.eval (F.cpu i)) (e.eval (F.cpu i))]),
               cpu := upd F.cpu i { F.cpu i with pc := (F.cpu i).pc + 1 } } := by
  unfold stepF; rw [hins]

theorem stepF_switch {P : List Instr} {F : SysF n} {i : Fin n} (v : Nat) {sa ld : Expr}
    (hins : P[(F.cpu i).pc]? = some (Instr.switch sa ld)) :
    stepF P F i v =
      { F with buf := upd F.buf i
                 (F.buf i ++ [Ent.sv (sa.eval (F.cpu i)) ⟨(F.cpu i).pc + 1, (F.cpu i).l⟩]),
               cpu := upd F.cpu i (swTo (drain (F.g, F.ctx) (F.buf i)).2 (F.cpu i) sa ld) } := by
  unfold stepF; rw [hins]

theorem stepF_ctxinit {P : List Instr} {F : SysF n} {i : Fin n} (v : Nat) {t : Expr} {p0 : Nat}
    (hins : P[(F.cpu i).pc]? = some (Instr.ctxinit t p0)) :
    stepF P F i v =
      { F with buf := upd F.buf i (F.buf i ++ [Ent.sv (t.eval (F.cpu i)) ⟨p0, (F.cpu i).l⟩]),
               cpu := upd F.cpu i { F.cpu i with pc := (F.cpu i).pc + 1 } } := by
  unfold stepF; rw [hins]

/-- Out of the zone only by a drain or the store that gives the flag
back. -/
theorem zone_next {pc pc' : Nat} {ins : Instr} (hins : prog[pc]? = some ins)
    (hz : zoneB pc = true) (hdr : ins.drains = false) (hne : ins ≠ rbStore)
    (hmem : pc' ∈ ins.nextPcs pc) : zoneB pc' = true := by
  have h := (text _ ins hins).2.1
  have hb : (ins == rbStore) = false := by simpa using hne
  simp only [chkZone, hz, hdr, hb, Bool.not_true, Bool.false_or, Bool.and_false, Bool.or_false,
    Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 pc' hmem

theorem zone_nosw {pc : Nat} {a b : Expr} (hins : prog[pc]? = some (Instr.switch a b)) :
    zoneB pc = false := by
  have h := (text _ _ hins).2.1
  cases hz : zoneB pc with
  | false => rfl
  | true => simp [chkZone, hz, isSw] at h

/-- **One instruction of life2.lean's machine is one of the
comparison program's.** -/
theorem sim_exec (hn : n ≤ NCPU) (h2 : ReachF prog (initF n) F2) (hR : Rel F F2 E) (j : Fin n)
    (v : Nat) :
    ∃ F2' E', ReachF prog (initF n) F2' ∧ Rel (stepF Life2.prog F j v) F2' E' := by
  have hcj : F2.cpu j = F.cpu j := by rw [hR.cpu]
  obtain ⟨s, hs⟩ := switch_tso windows (stable hn) h2
  have hlag : F2.buf j = [] → s.cpu j = F2.cpu j := fun hb => by
    rcases hs.cpu j with ⟨-, h⟩ | ⟨hne, -⟩
    · exact h
    · exact absurd hb hne
  obtain ⟨hL, hT, -⟩ := inv_reach hn hs.reach
  -- the two stores of `reaping`
  have hearly : ∀ (x rr : String), ((F.cpu j).pc = 30 ∨ (F.cpu j).pc = 37) →
      Life2.prog[(F.cpu j).pc]? = some (.store (Ref.scalar "reaping") (.var rr)) →
      prog[(F.cpu j).pc]? = some (.xchg x (Ref.scalar "reaping") (.var rr)) →
      (s.cpu j = F2.cpu j → s.g "reaping" 0 = (s.cpu j).l x) →
      ∃ F2' E', ReachF prog (initF n) F2' ∧ Rel (stepF Life2.prog F j v) F2' E' := by
    intro x rr hp h1 h2' hfact
    have hWf : Wb (F2.cpu j).pc = false := by
      rw [hcj]; rcases hp with hp | hp <;> (rw [hp]; decide)
    have hb : F2.buf j = [] := life_buffers hn h2 j hWf
    have hsc := hlag hb
    have hval : F2.g "reaping" 0 = (F2.cpu j).l x := by
      have := hfact hsc
      rwa [hs.g, hsc] at this
    have hx : execInstr F2.g (F2.cpu j) v (.xchg x (Ref.scalar "reaping") (.var rr)) =
        (F2.g.set "reaping" 0 ((F2.cpu j).l rr), { F2.cpu j with pc := (F2.cpu j).pc + 1 }) := by
      rw [exec_xchg_store _ _ _ _ _ _ (by simpa using hval)]; rfl
    refine ⟨stepF prog F2 j v, upd E j (E j ++ [(F.cpu j).l rr]), ReachF.exec j v h2, ?_⟩
    rw [stepF_store v h1, stepF_drain v (by rw [hcj]; exact h2') rfl, hb]
    simp only [drain_nil, hx]
    have hone : ∀ k, E k ≠ [] → k = j := fun k hk =>
      excl_hold hn h2 hR k j hk hb (by rw [hcj]; rcases hp with hp | hp <;> (rw [hp]; omega))
    refine ⟨?_, hR.ctx, fun k => ?_, fun k => ?_, ?_, fun hall => ?_, fun k w hk => ?_,
      fun k k' hk hk' => ?_, fun k hk => ?_⟩
    · show upd F2.cpu j _ = upd F.cpu j _
      rw [hR.cpu]
    · show upd F.buf j _ k = (upd E j _ k).map early ++ upd F2.buf j [] k
      by_cases hk : k = j
      · subst hk
        simp only [upd_same]
        have := hR.buf k
        rw [hb, List.append_nil] at this
        rw [this, List.map_append, List.append_nil]
        rfl
      · simp only [upd_ne _ _ _ _ hk]; exact hR.buf k
    · show clean (upd F2.buf j [] k)
      by_cases hk : k = j
      · subst hk; simp only [upd_same]; exact clean_nil
      · simp only [upd_ne _ _ _ _ hk]; exact hR.cln k
    · intro w i hc
      show (F2.g.set "reaping" 0 _) w i = F.g w i
      simp only [Store.set_def, hc, ite_false]
      exact hR.off w i hc
    · have := hall j
      simp [upd_same] at this
    · show (F2.g.set "reaping" 0 _) "reaping" 0 = w
      by_cases hkj : k = j
      · subst hkj
        simp only [upd_same, List.getLast?_concat, Option.some.injEq] at hk
        simp [Store.set_def, hk, hcj]
      · simp only [upd_ne _ _ _ _ hkj] at hk
        exact absurd (hone k (fun e => by rw [e] at hk; simp at hk)) hkj
    · have a1 : k = j := Classical.byContradiction fun hkj =>
        hkj (hone k (by simpa [upd_ne _ _ _ _ hkj] using hk))
      have a2 : k' = j := Classical.byContradiction fun hkj =>
        hkj (hone k' (by simpa [upd_ne _ _ _ _ hkj] using hk'))
      rw [a1, a2]
    · have a1 : k = j := Classical.byContradiction fun hkj =>
        hkj (hone k (by simpa [upd_ne _ _ _ _ hkj] using hk))
      subst a1
      left
      show zoneB ((upd F2.cpu k _) k).pc = true
      simp only [upd_same]
      rw [hcj]; rcases hp with hp | hp <;> (rw [hp]; decide)
  by_cases h30 : (F.cpu j).pc = 30
  · refine hearly "hv" "rz" (Or.inl h30) (by rw [h30]; exact Life2.at_30)
      (by rw [h30]; exact at_30) (fun hsc => ?_)
    exact fact_30 hL hT (by rw [hsc, hcj]; exact h30)
  by_cases h37 : (F.cpu j).pc = 37
  · refine hearly "rz" "rn" (Or.inr h37) (by rw [h37]; exact Life2.at_37)
      (by rw [h37]; exact at_37) (fun hsc => ?_)
    exact fact_37 hL (by rw [hsc, hcj]; exact h37)
  by_cases h193 : (F.cpu j).pc = 193
  · -- thread_exit's read of `zombies`: memory's value, which is an SC state's
    have h1 : Life2.prog[(F.cpu j).pc]? = some (.load "xold" (Ref.scalar "zombies")) := by
      rw [h193]; exact Life2.at_193
    have h2' : prog[(F2.cpu j).pc]? = some i193 := by rw [hcj, h193]; exact at_193
    have hzk : (drain (F.g, F.ctx) (F.buf j)).1 "zombies" 0 = F.g "zombies" 0 := by
      refine drain_keep _ _ _ _ _ (fun w i v hm => ?_)
      rw [hR.buf j] at hm
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨a, -, ha⟩ := List.mem_map.1 hm
        cases ha; decide
      · exact (hR.cln j w i v hm).2
    have hlt : (drain (F.g, F.ctx) (F.buf j)).1 "zombies" 0 < 13 := by
      rw [hzk, ← hR.off "zombies" 0 (by decide), ← hs.g]
      exact zombies_lt hn hs.reach
    refine ⟨stepF prog F2 j ((drain (F.g, F.ctx) (F.buf j)).1 "zombies" 0), E,
      ReachF.exec j _ h2, ?_⟩
    rw [stepF_local v h1 rfl, stepF_local _ h2' rfl]
    have hc : (execInstr (drain (F2.g, F2.ctx) (F2.buf j)).1 (F2.cpu j)
        ((drain (F.g, F.ctx) (F.buf j)).1 "zombies" 0) i193).2 =
        (execInstr (drain (F.g, F.ctx) (F.buf j)).1 (F.cpu j) v
          (.load "xold" (Ref.scalar "zombies"))).2 := by
      simp only [i193, execInstr, Expr.eval, hlt, ite_true, hcj]
      rfl
    rw [hc]
    refine hR.loc j _ (fun hz => ?_)
    rw [hcj, h193] at hz
    exact absurd hz (by decide)
  -- everywhere else the instruction is the same
  have hsame : prog[(F.cpu j).pc]? = Life2.prog[(F.cpu j).pc]? := at_same h30 h37 h193
  cases hins : Life2.prog[(F.cpu j).pc]? with
  | none =>
    refine ⟨F2, E, h2, ?_⟩
    rw [stepF_none v hins]; exact hR
  | some ins =>
    have h2i : prog[(F2.cpu j).pc]? = some ins := by rw [hcj, hsame, hins]
    have hpi : prog[(F.cpu j).pc]? = some ins := by rw [hsame, hins]
    have hnames := (text _ ins hpi).1
    have hzstep : ∀ c' : Cpu, ins.drains = false → ins ≠ rbStore →
        c'.pc ∈ ins.nextPcs (F.cpu j).pc → zoneB (F2.cpu j).pc = true → zoneB c'.pc = true :=
      fun c' hdr hne hmem hz =>
      zone_next hpi (by rw [← hcj]; exact hz) hdr hne hmem
    by_cases hsw : ∃ a b, ins = Instr.switch a b
    · obtain ⟨sa, ld, rfl⟩ := hsw
      refine ⟨stepF prog F2 j v, E, ReachF.exec j v h2, ?_⟩
      rw [stepF_switch v hins, stepF_switch v h2i, ← hR.ctxv j, hcj]
      refine hR.enter j _ _ (fun w i v h => by cases h) (fun hz => ?_)
      rw [hcj, zone_nosw hpi] at hz
      cases hz
    by_cases hci : ∃ t p, ins = Instr.ctxinit t p
    · obtain ⟨t, p0, rfl⟩ := hci
      refine ⟨stepF prog F2 j v, E, ReachF.exec j v h2, ?_⟩
      rw [stepF_ctxinit v hins, stepF_ctxinit v h2i, hcj]
      refine hR.enter j _ _ (fun w i v h => by cases h) (fun hz => Or.inl ?_)
      exact hzstep _ rfl (by simp [rbStore]) (by simp [Instr.nextPcs]) hz
    by_cases hst : ∃ r e, ins = Instr.store r e
    · obtain ⟨r, e, rfl⟩ := hst
      refine ⟨stepF prog F2 j v, E, ReachF.exec j v h2, ?_⟩
      rw [stepF_store v hins, stepF_store v h2i, hcj]
      simp only [chkNames, Bool.and_eq_true, bne_iff_ne, ne_eq] at hnames
      refine hR.enter j _ _ (fun w i v h => ?_) (fun hz => ?_)
      · cases h; exact ⟨hnames.1.1.1, hnames.1.1.2⟩
      · by_cases hrb : Instr.store r e = rbStore
        · right
          simp only [rbStore, Instr.store.injEq] at hrb
          obtain ⟨rfl, rfl⟩ := hrb
          rfl
        · exact Or.inl (hzstep _ rfl hrb (by simp [Instr.nextPcs]) hz)
    by_cases hdr : ins.drains = true
    · refine ⟨stepF prog F2 j v, ?_⟩
      have hrn : ∀ r, ins.wref? = some r → r.name ≠ "reaping" := by
        intro r hr
        simp only [chkNames, hr, hdr, Bool.and_eq_true, Bool.or_eq_true, Bool.not_true,
          Bool.false_or, bne_iff_ne, ne_eq, beq_iff_eq] at hnames
        rcases hnames.2 with (h | h) | h
        · exact h
        · exact absurd h h30
        · exact absurd h h37
      by_cases hj : ∀ i, i ≠ j → E i = []
      · refine ⟨fun _ => [], ReachF.exec j v h2, ?_⟩
        rw [stepF_drain v hins hdr, stepF_drain v h2i hdr, ← hR.view j hj, hcj]
        exact hR.drainA j hj _ _ _
      · have hex : ∃ i, i ≠ j ∧ E i ≠ [] := Classical.byContradiction fun hno =>
          hj fun i hi => Classical.byContradiction fun he => hno ⟨i, hi, he⟩
        obtain ⟨i, hi, hEi⟩ := hex
        have hEj : E j = [] := Classical.byContradiction fun h => hi (hR.one i j hEi h)
        refine ⟨E, ReachF.exec j v h2, ?_⟩
        rw [stepF_drain v hins hdr, stepF_drain v h2i hdr, ← hR.ctxv j, hcj]
        obtain ⟨e1, e2, e3, -⟩ := rmw_frame hdr hrn (F.cpu j) v (hR.offv j hEj)
        rw [e1]
        refine hR.drainB j i hi hEi _ _ _ _ e2 ?_
        rw [e3]
        exact drain_keep _ _ _ _ _ (fun w i v hm => (hR.cln j w i v hm).1)
    · -- a local instruction
      have hl : ins.isLocal = true := by
        cases ins <;> simp_all [Instr.isLocal, Instr.drains]
      have hdr' : ins.drains = false := by simpa using hdr
      refine ⟨stepF prog F2 j v, E, ReachF.exec j v h2, ?_⟩
      rw [stepF_local v hins hl, stepF_local v h2i hl, hcj]
      have hc : (execInstr (drain (F2.g, F2.ctx) (F2.buf j)).1 (F.cpu j) v ins).2 =
          (execInstr (drain (F.g, F.ctx) (F.buf j)).1 (F.cpu j) v ins).2 := by
        by_cases hj : ∀ i, i ≠ j → E i = []
        · rw [hR.view j hj]
        · have hex : ∃ i, i ≠ j ∧ E i ≠ [] := Classical.byContradiction fun hno =>
            hj fun i hi => Classical.byContradiction fun he => hno ⟨i, hi, he⟩
          obtain ⟨i, hi, hEi⟩ := hex
          have hEj : E j = [] := Classical.byContradiction fun h => hi (hR.one i j hEi h)
          refine execInstr_local_congr hl _ _ _ _ (fun x r hr => ?_)
          subst hr
          refine hR.offv j hEj _ _ (fun hc => ?_)
          -- a load of `reaping` is the holder's, at 27, with nothing pending
          simp only [chkNames, hc.1, Bool.and_eq_true, Bool.or_eq_true, bne_self_eq_false,
            Bool.false_or, beq_iff_eq] at hnames
          have h27 : (F.cpu j).pc = 27 := hnames.1
          have hb : F2.buf j = [] := life_buffers hn h2 j (by rw [hcj, h27]; decide)
          exact hi (excl_hold hn h2 hR i j hEi hb (by rw [hcj, h27]; omega))
      rw [hc]
      refine hR.loc j _ (fun hz => ?_)
      refine hzstep _ hdr' ?_ (Switch.exec_pc_mem _ _ _ _) hz
      intro h
      rw [h] at hl
      simp [rbStore, Instr.isLocal] at hl

/-- **A flush of life2.lean's machine is one of the comparison
program's, or, of a store of `reaping`, none.** -/
theorem sim_flush (h2 : ReachF prog (initF n) F2) (hR : Rel F F2 E) (j : Fin n) :
    ∃ F2' E', ReachF prog (initF n) F2' ∧ Rel (flushF F j) F2' E' := by
  cases hb : F.buf j with
  | nil =>
    refine ⟨F2, E, h2, ?_⟩
    have : flushF F j = F := by unfold flushF; rw [hb]
    rw [this]; exact hR
  | cons e rest =>
    have hf : flushF F j =
        { F with g := (e.app (F.g, F.ctx)).1, ctx := (e.app (F.g, F.ctx)).2,
                 buf := upd F.buf j rest } := by
      unfold flushF; rw [hb]
    rw [hf]
    cases hE : E j with
    | nil =>
      -- an entry both machines have
      have hb2 : F2.buf j = e :: rest := by
        have := hR.buf j
        rw [hE, hb] at this
        exact this.symm
      have hf2 : flushF F2 j =
          { F2 with g := (e.app (F2.g, F2.ctx)).1, ctx := (e.app (F2.g, F2.ctx)).2,
                    buf := upd F2.buf j rest } := by
        unfold flushF; rw [hb2]
      refine ⟨flushF F2 j, E, ReachF.flush j h2, ?_⟩
      rw [hf2]
      have hcl := hR.cln j
      rw [hb2] at hcl
      have hbuf : ∀ k, upd F.buf j rest k = (E k).map early ++ upd F2.buf j rest k := fun k => by
        by_cases hk : k = j
        · subst hk; simp only [upd_same, hE]; rfl
        · simp only [upd_ne _ _ _ _ hk]; exact hR.buf k
      have hcln : ∀ k, clean (upd F2.buf j rest k) := fun k => by
        by_cases hk : k = j
        · subst hk; simp only [upd_same]; exact clean_tail hcl
        · simp only [upd_ne _ _ _ _ hk]; exact hR.cln k
      have hcnd : ∀ k, E k ≠ [] →
          zoneB (F2.cpu k).pc = true ∨ Ent.st "reap_busy" 0 0 ∈ upd F2.buf j rest k := fun k hk => by
        have hkj : k ≠ j := fun e => by rw [e] at hk; exact hk hE
        simp only [upd_ne _ _ _ _ hkj]; exact hR.cnd k hk
      cases e with
      | st w i v =>
        have hw := (hcl w i v (List.mem_cons.2 (Or.inl rfl))).1
        have hset : ∀ g : Store, (g.set w i v) "reaping" 0 = g "reaping" 0 := fun g => by
          simp only [Store.set_def]
          split
          · rename_i hh; exact absurd hh.1.symm hw
          · rfl
        refine ⟨hR.cpu, hR.ctx, hbuf, hcln, ?_, fun hall => ?_, fun k v' hk => ?_, hR.one, hcnd⟩
        · intro w' i' hc
          show (F2.g.set w i v) w' i' = (F.g.set w i v) w' i'
          simp only [Store.set_def]
          split
          · rfl
          · exact hR.off w' i' hc
        · show (F2.g.set w i v) "reaping" 0 = (F.g.set w i v) "reaping" 0
          rw [hset, hset]; exact hR.cell0 hall
        · show (F2.g.set w i v) "reaping" 0 = v'
          rw [hset]; exact hR.cellk k v' hk
      | sv t cx =>
        refine ⟨hR.cpu, ?_, hbuf, hcln, hR.off, hR.cell0, hR.cellk, hR.one, hcnd⟩
        show upd F2.ctx t cx = upd F.ctx t cx
        rw [hR.ctx]
    | cons a E' =>
      -- a store of `reaping`: made already on the other machine
      have hbb := hR.buf j
      rw [hE, hb] at hbb
      have he : e = early a := (List.cons.inj hbb).1
      have hrest : rest = E'.map early ++ F2.buf j := (List.cons.inj hbb).2
      subst he
      refine ⟨F2, upd E j E', h2, ?_⟩
      have hne : ∀ k, upd E j E' k ≠ [] → E k ≠ [] := fun k hk => by
        by_cases hkj : k = j
        · subst hkj; rw [hE]; simp
        · simpa [upd_ne _ _ _ _ hkj] using hk
      refine ⟨hR.cpu, hR.ctx, fun k => ?_, hR.cln, ?_, fun hall => ?_, fun k v' hk => ?_,
        fun k k' hk hk' => hR.one k k' (hne k hk) (hne k' hk'), fun k hk => hR.cnd k (hne k hk)⟩
      · show upd F.buf j rest k = (upd E j E' k).map early ++ F2.buf k
        by_cases hk : k = j
        · subst hk; simp only [upd_same]; exact hrest
        · simp only [upd_ne _ _ _ _ hk]; exact hR.buf k
      · intro w i hc
        show F2.g w i = (F.g.set "reaping" 0 a) w i
        simp only [Store.set_def, hc, ite_false]
        exact hR.off w i hc
      · show F2.g "reaping" 0 = (F.g.set "reaping" 0 a) "reaping" 0
        have hE' : E' = [] := by simpa [upd_same] using hall j
        simp only [Store.set_def, and_self, ite_true]
        exact hR.cellk j a (by rw [hE, hE']; rfl)
      · by_cases hkj : k = j
        · subst hkj
          simp only [upd_same] at hk
          refine hR.cellk k v' ?_
          rw [hE]
          cases E' with
          | nil => simp at hk
          | cons b t => rw [List.getLast?_cons_cons]; exact hk
        · simp only [upd_ne _ _ _ _ hkj] at hk
          exact hR.cellk k v' hk

end sim

theorem rel_init (n : Nat) : Rel (initF n) (initF n) (fun _ => []) where
  cpu := rfl
  ctx := rfl
  buf := fun _ => rfl
  cln := fun _ => clean_nil
  off := fun _ _ _ => rfl
  cell0 := fun _ => rfl
  cellk := fun _ _ h => by simp at h
  one := fun _ _ h => absurd rfl h
  cnd := fun _ h => absurd rfl h

/-- **Every x86-TSO run of life2.lean's program is a run of the
comparison program**, up to the stores of `reaping` taken as made at
once. -/
theorem tso_sim (hn : n ≤ NCPU) {F : SysF n} (h : ReachF Life2.prog (initF n) F) :
    ∃ F2 E, ReachF prog (initF n) F2 ∧ Rel F F2 E := by
  induction h with
  | refl => exact ⟨initF n, fun _ => [], ReachF.refl, rel_init n⟩
  | exec i v _ ih =>
    obtain ⟨F2, E, h2, hR⟩ := ih
    exact sim_exec hn h2 hR i v
  | flush i _ ih =>
    obtain ⟨F2, E, h2, hR⟩ := ih
    exact sim_flush h2 hR i

/-! ## The two drained views are one -/

section view
variable {F F2 : SysF n} {E : Fin n → List Nat}

/-- Draining a list of CPUs' buffers, one after another, from two
memories that differ at most in `reaping` and agree there once the
CPU with stores of `reaping` pending has drained. -/
theorem fold_eq (hbuf : ∀ k, F.buf k = (E k).map early ++ F2.buf k)
    (hcl : ∀ k, clean (F2.buf k)) (L : List (Fin n)) (hnd : L.Nodup) :
    ∀ (g g2 : Store) (x : Nat → Ctxt), offCell g2 g →
      ((g2 "reaping" 0 = g "reaping" 0 ∧ ∀ k ∈ L, E k = []) ∨
       (∃ k ∈ L, E k ≠ [] ∧ (∀ v, (E k).getLast? = some v → g2 "reaping" 0 = v) ∧
          ∀ j ∈ L, j ≠ k → E j = [])) →
      L.foldl (fun m j => drain m (F.buf j)) (g, x) =
        L.foldl (fun m j => drain m (F2.buf j)) (g2, x) := by
  induction L with
  | nil =>
    intro g g2 x hoff hc
    rcases hc with ⟨hc, -⟩ | ⟨k, hk, -⟩
    · have : g2 = g := funext fun w => funext fun i => by
        by_cases hh : w = "reaping" ∧ i = 0
        · obtain ⟨rfl, rfl⟩ := hh; exact hc
        · exact hoff w i hh
      rw [this]; rfl
    · simp at hk
  | cons a L ih =>
    intro g g2 x hoff hc
    have hnd' : L.Nodup := (List.nodup_cons.1 hnd).2
    have ha : a ∉ L := (List.nodup_cons.1 hnd).1
    simp only [List.foldl_cons]
    -- with no store of `reaping` in CPU a's buffer, the two drains keep the difference
    have plain : E a = [] →
        (drain (g, x) (F.buf a)).2 = (drain (g2, x) (F2.buf a)).2 ∧
        offCell (drain (g2, x) (F2.buf a)).1 (drain (g, x) (F.buf a)).1 ∧
        (drain (g2, x) (F2.buf a)).1 "reaping" 0 = g2 "reaping" 0 ∧
        (drain (g, x) (F.buf a)).1 "reaping" 0 = g "reaping" 0 := fun he => by
      have hb : F.buf a = F2.buf a := by rw [hbuf a, he]; rfl
      rw [hb]
      exact ⟨drain_snd _ _ _ _, drain_off _ _ hoff,
        drain_keep _ _ _ _ _ (fun w i v hm => (hcl a w i v hm).1),
        drain_keep _ _ _ _ _ (fun w i v hm => (hcl a w i v hm).1)⟩
    have step : ∀ m m2 : Mem, m.2 = m2.2 → offCell m2.1 m.1 →
        ((m2.1 "reaping" 0 = m.1 "reaping" 0 ∧ ∀ k ∈ L, E k = []) ∨
         (∃ k ∈ L, E k ≠ [] ∧ (∀ v, (E k).getLast? = some v → m2.1 "reaping" 0 = v) ∧
            ∀ j ∈ L, j ≠ k → E j = [])) →
        L.foldl (fun m j => drain m (F.buf j)) m = L.foldl (fun m j => drain m (F2.buf j)) m2 := by
      intro m m2 hx ho hcc
      obtain ⟨g', x'⟩ := m
      obtain ⟨g2', x2'⟩ := m2
      cases hx
      exact ih hnd' g' g2' x' ho hcc
    rcases hc with ⟨hc, hall⟩ | ⟨k, hk, hEk, hcell, hoth⟩
    · obtain ⟨p1, p2, p3, p4⟩ := plain (hall a (List.mem_cons.2 (Or.inl rfl)))
      exact step _ _ p1 p2 (Or.inl ⟨by rw [p3, p4, hc],
        fun k hk => hall k (List.mem_cons_of_mem _ hk)⟩)
    · by_cases hka : k = a
      · subst hka
        have hv : drain (g, x) (F.buf k) = drain (g2, x) (F2.buf k) := by
          rw [hbuf k]; exact view_holder x (F2.buf k) hoff hcell hEk
        rw [hv]
        exact step _ _ rfl (fun _ _ _ => rfl) (Or.inl ⟨rfl, fun j hj =>
          hoth j (List.mem_cons_of_mem _ hj) (fun e => ha (e ▸ hj))⟩)
      · have hkL : k ∈ L := by
          rcases List.mem_cons.1 hk with h | h
          · exact absurd h hka
          · exact h
        obtain ⟨p1, p2, p3, -⟩ :=
          plain (hoth a (List.mem_cons.2 (Or.inl rfl)) (fun e => hka e.symm))
        exact step _ _ p1 p2 (Or.inr ⟨k, hkL, hEk, fun v hv => by rw [p3]; exact hcell v hv,
          fun j hj hjk => hoth j (List.mem_cons_of_mem _ hj) hjk⟩)

/-- **The two machines have the same drained view.** -/
theorem view_eq (hR : Rel F F2 E) : F.view = F2.view := by
  have key : drainAllF (F.g, F.ctx) F.buf = drainAllF (F2.g, F2.ctx) F2.buf := by
    unfold drainAllF
    rw [hR.ctx]
    refine fold_eq hR.buf hR.cln _ (List.nodup_finRange n) _ _ _ hR.off ?_
    by_cases hall : ∀ k, E k = []
    · exact Or.inl ⟨hR.cell0 hall, fun k _ => hall k⟩
    · have hex : ∃ k, E k ≠ [] := Classical.byContradiction fun hno =>
        hall fun k => Classical.byContradiction fun he => hno ⟨k, he⟩
      obtain ⟨k, hk⟩ := hex
      exact Or.inr ⟨k, List.mem_finRange k, hk, hR.cellk k, fun j _ hjk =>
        Classical.byContradiction fun he => hjk (hR.one j k he hk)⟩
  unfold SysF.view
  rw [key, hR.cpu]

end view

end Threads.Life2.P2

/-! ## The theorems, of life2.lean's own program under x86-TSO -/

namespace Threads.Life2
open Model Model.Switch
open Threads (BLOCKED RUNNING RUNNABLE WAKING)
open Scheduler.Loop (NCPU isWorker)
open Threads.Life (nx)

variable {n : Nat} {F : SysF n}

/-- **The drained view of every state life2.lean's program reaches
under x86-TSO is a state the comparison program reaches under
sequential consistency.** -/
theorem life_tso (hn : n ≤ NCPU) (h : ReachF prog (initF n) F) :
    Reach P2.prog (init n) F.view := by
  obtain ⟨F2, E, h2, hR⟩ := P2.tso_sim hn h
  rw [P2.view_eq hR]
  exact P2.life_view hn h2

/-- **The lifetime invariant, the token and the cache's lock hold of
the drained view**, and the scheduler's facts with them. -/
theorem inv_tso (hn : n ≤ NCPU) (h : ReachF prog (initF n) F) :
    L2 F.view ∧ T F.view ∧ CL F.view ∧ Sch2 F.view :=
  have h' := life_tso hn h
  ⟨(P2.inv_reach hn h').1, (P2.inv_reach hn h').2.1, (P2.inv_reach hn h').2.2, P2.sch2 hn h'⟩

/-- No CPU is at the switch about to resume a thread whose save is
still in another CPU's buffer. -/
theorem resume_saved_tso (hn : n ≤ NCPU) (h : ReachF prog (initF n) F) (i j : Fin n)
    (hij : i ≠ j) (hp : (F.cpu j).pc = 392) (cx : Ctxt) :
    Ent.sv ((F.cpu j).l "next") cx ∉ F.buf i := by
  obtain ⟨F2, E, h2, hR⟩ := P2.tso_sim hn h
  intro hm
  have hcj : F2.cpu j = F.cpu j := by rw [hR.cpu]
  refine P2.resume_saved hn h2 i j hij (by rw [hcj]; exact hp) cx ?_
  rw [hcj]
  rw [hR.buf i] at hm
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨a, -, ha⟩ := List.mem_map.1 hm
    cases ha
  · exact hm

/-- A CPU outside the comparison program's windows, and not between
its first store of `reaping` and the next read-modify-write or the
store that gives the flag back, has nothing pending. -/
theorem buffers_tso (hn : n ≤ NCPU) (h : ReachF prog (initF n) F) (j : Fin n)
    (hW : P2.Wb (F.cpu j).pc = false) (hz : P2.zoneB (F.cpu j).pc = false) : F.buf j = [] := by
  obtain ⟨F2, E, h2, hR⟩ := P2.tso_sim hn h
  have hcj : F2.cpu j = F.cpu j := by rw [hR.cpu]
  have hb : F2.buf j = [] := P2.life_buffers hn h2 j (by rw [hcj]; exact hW)
  have hE : E j = [] := Classical.byContradiction fun he => by
    rcases hR.cnd j he with h1 | h1
    · rw [hcj, hz] at h1; cases h1
    · rw [hb] at h1; simp at h1
  rw [hR.buf j, hE, hb]; rfl

/-- **The lifetime theorem under x86-TSO**, of the drained view: a record
is recycled only after the thread's final switch-out is published,
when it is enrolled on no queue, owned by no CPU and in no CPU's
hand, and by one CPU. -/
theorem recycle_published_tso (hn : n ≤ NCPU) (h : ReachF prog (initF n) F) (k : Fin n)
    (hp : 38 ≤ (F.view.cpu k).pc ∧ (F.view.cpu k).pc ≤ 42) :
    isWorker ((F.view.cpu k).l "rz") ∧
    F.view.g "dead" ((F.view.cpu k).l "rz") = 1 ∧
    F.view.g "state" ((F.view.cpu k).l "rz") = BLOCKED ∧
    F.view.g "enr" ((F.view.cpu k).l "rz") = 0 ∧
    (∀ c, ¬ own2 F.view.g (F.view.cpu c) ((F.view.cpu k).l "rz")) ∧
    (∀ c : Fin n, ¬ firm (F.view.cpu c) ((F.view.cpu k).l "rz") ∧
      ¬ tent (F.view.cpu c) ((F.view.cpu k).l "rz")) ∧
    (∀ c : Fin n, (38 ≤ (F.view.cpu c).pc ∧ (F.view.cpu c).pc ≤ 42) → c = k) :=
  P2.recycle_published hn (life_tso hn h) k hp

/-- The record recycled is on neither zombie list nor on the cache. -/
theorem recycle_unlisted_tso (hn : n ≤ NCPU) (h : ReachF prog (initF n) F) (k : Fin n)
    (hp : 38 ≤ (F.view.cpu k).pc ∧ (F.view.cpu k).pc ≤ 42) {Lx : List Nat}
    (hc : Chain (nx F.view.g) (F.view.g "zombies" 0) Lx ∨ Chain (nx F.view.g) (F.view.g "reaping" 0) Lx ∨
      Chain (nx F.view.g) (F.view.g "chead" 0) Lx) :
    (F.view.cpu k).l "rz" ∉ Lx :=
  P2.recycle_unlisted hn (life_tso hn h) k hp hc

/-- An exited thread is RUNNING and owned, or BLOCKED. -/
theorem zombie_states_tso (hn : n ≤ NCPU) (h : ReachF prog (initF n) F) (τ : Nat)
    (hd : F.view.g "dead" τ = 1) :
    isWorker τ ∧
    ((F.view.g "state" τ = RUNNING ∧ ∃ c, own2 F.view.g (F.view.cpu c) τ) ∨
      F.view.g "state" τ = BLOCKED) :=
  P2.zombie_states hn (life_tso hn h) τ hd

/-- The thread thread_exit marks and pushes is the thread running on
the CPU. -/
theorem exit_marks_running_tso (hn : n ≤ NCPU) (h : ReachF prog (initF n) F) (k : Fin n)
    (hp : 192 ≤ (F.view.cpu k).pc ∧ (F.view.cpu k).pc ≤ 200) :
    (F.view.cpu k).l "xt" = run2 (F.view.cpu k) :=
  P2.exit_marks_running hn (life_tso hn h) k hp

/-- The arrival's target is the one the work named, BLOCKED, not exited
and not enrolled. -/
theorem arrival_holds_tso (hn : n ≤ NCPU) (h : ReachF prog (initF n) F) (k : Fin n)
    (hp : (F.view.cpu k).pc = 225) :
    (F.view.cpu k).l "t" = (F.view.cpu k).l "tg" ∧ isWorker ((F.view.cpu k).l "t") ∧
      F.view.g "state" ((F.view.cpu k).l "t") = BLOCKED ∧ F.view.g "dead" ((F.view.cpu k).l "t") = 0 ∧
      F.view.g "enr" ((F.view.cpu k).l "t") = 0 :=
  P2.arrival_holds hn (life_tso hn h) k hp

/-- No arrival is aimed at an exited thread. -/
theorem wake_not_zombie_tso (hn : n ≤ NCPU) (h : ReachF prog (initF n) F) (k : Fin n)
    (hp : (F.view.cpu k).pc = 225) : F.view.g "dead" ((F.view.cpu k).l "t") = 0 :=
  P2.wake_not_zombie hn (life_tso hn h) k hp

/-- A worker is in at most one CPU's hand. -/
theorem hand_exclusive_tso (hn : n ≤ NCPU) (h : ReachF prog (initF n) F) {τ : Nat} (hw : isWorker τ)
    {c c' : Fin n} (hc : firm (F.view.cpu c) τ ∨ tent (F.view.cpu c) τ)
    (hc' : firm (F.view.cpu c') τ ∨ tent (F.view.cpu c') τ) : c = c' :=
  P2.hand_exclusive hn (life_tso hn h) hw hc hc'

/-- A worker firmly in a CPU's hand is born, BLOCKED, not exited and
not enrolled. -/
theorem firm_blocked_tso (hn : n ≤ NCPU) (h : ReachF prog (initF n) F) {τ : Nat} (hw : isWorker τ)
    {c : Fin n} (hc : firm (F.view.cpu c) τ) :
    F.view.g "born" τ ≠ 0 ∧ F.view.g "state" τ = BLOCKED ∧ F.view.g "dead" τ = 0 ∧
      F.view.g "enr" τ = 0 :=
  P2.firm_blocked hn (life_tso hn h) hw hc

/-- A record never made is BLOCKED, not exited and not enrolled. -/
theorem unborn_blocked_tso (hn : n ≤ NCPU) (h : ReachF prog (initF n) F) {τ : Nat} (hw : isWorker τ)
    (hb : F.view.g "born" τ = 0) :
    F.view.g "state" τ = BLOCKED ∧ F.view.g "dead" τ = 0 ∧ F.view.g "enr" τ = 0 :=
  P2.unborn_blocked hn (life_tso hn h) hw hb

/-- The cache's chain has no repeat, and its records are born, BLOCKED,
not exited, not enrolled and in no hand. -/
theorem cache_ok_tso (hn : n ≤ NCPU) (h : ReachF prog (initF n) F) {Lx : List Nat}
    (hc : Chain (nx F.view.g) (F.view.g "chead" 0) Lx) :
    Lx.Nodup ∧ ∀ τ, τ ∈ Lx → isWorker τ ∧ F.view.g "born" τ ≠ 0 ∧
      F.view.g "state" τ = BLOCKED ∧ F.view.g "dead" τ = 0 ∧ F.view.g "enr" τ = 0 ∧
      ∀ c : Fin n, ¬ firm (F.view.cpu c) τ ∧ ¬ tent (F.view.cpu c) τ :=
  P2.cache_ok hn (life_tso hn h) hc

/-- An enrolled or tentatively held worker has not exited and is
BLOCKED or on its way to be. -/
theorem enrolled_parked_tso (hn : n ≤ NCPU) (h : ReachF prog (initF n) F) {τ : Nat} (hw : isWorker τ)
    (he : F.view.g "enr" τ = 1 ∨ ∃ c : Fin n, tent (F.view.cpu c) τ) :
    F.view.g "born" τ ≠ 0 ∧ F.view.g "dead" τ = 0 ∧
      (F.view.g "state" τ = BLOCKED ∨
        ∃ c : Fin n, onWay F.view.g (F.view.cpu c) τ ∨ publishing F.view.g (F.view.cpu c) τ) :=
  P2.enrolled_parked hn (life_tso hn h) hw he

/-- The thread that begins its exit is in no hand. -/
theorem exit_in_no_hand_tso (hn : n ≤ NCPU) (h : ReachF prog (initF n) F) (k : Fin n)
    (hp : (F.view.cpu k).pc = 192) (c : Fin n) :
    ¬ firm (F.view.cpu c) ((F.view.cpu k).l "xt") ∧ ¬ tent (F.view.cpu c) ((F.view.cpu k).l "xt") :=
  P2.exit_in_no_hand hn (life_tso hn h) k hp c

/-- An exiting thread's CPU is armed for a switch with SCHED_BLOCK
recorded. -/
theorem exit_armed_tso (hn : n ≤ NCPU) (h : ReachF prog (initF n) F) (k : Fin n)
    (hp : 207 ≤ (F.view.cpu k).pc ∧ (F.view.cpu k).pc ≤ 392) (hr : (F.view.cpu k).l "role" = 6)
    (hs : (F.view.cpu k).l "self" ≠ (F.view.cpu k).id + 1) : armed F.view.g (F.view.cpu k) :=
  P2.exit_armed hn (life_tso hn h) k hp hr hs

/-- A thread on a FIFO is a worker and not BLOCKED. -/
theorem queued_not_blocked_tso (hn : n ≤ NCPU) (h : ReachF prog (initF n) F) {i τ : Nat}
    {M : List Nat} (hc : Chain (Scheduler.Fifo.Nx F.view.g) (F.view.g "qhead" i) M) (hm : τ ∈ M) :
    isWorker τ ∧ F.view.g "state" τ ≠ BLOCKED :=
  P2.queued_not_blocked hn (life_tso hn h) hc hm

/-- The record thread_free resets is on no run queue. -/
theorem recycle_unqueued_tso (hn : n ≤ NCPU) (h : ReachF prog (initF n) F) (k : Fin n)
    (hp : 38 ≤ (F.view.cpu k).pc ∧ (F.view.cpu k).pc ≤ 42) {i : Nat} {M : List Nat}
    (hc : Chain (Scheduler.Fifo.Nx F.view.g) (F.view.g "qhead" i) M) : (F.view.cpu k).l "rz" ∉ M :=
  P2.recycle_unqueued hn (life_tso hn h) k hp hc

/-- info: 'Threads.Life2.life_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms life_tso
/-- info: 'Threads.Life2.resume_saved_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resume_saved_tso
/-- info: 'Threads.Life2.recycle_published_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recycle_published_tso
/-- info: 'Threads.Life2.recycle_unlisted_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recycle_unlisted_tso
/-- info: 'Threads.Life2.zombie_states_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zombie_states_tso
/-- info: 'Threads.Life2.exit_marks_running_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exit_marks_running_tso
/-- info: 'Threads.Life2.arrival_holds_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms arrival_holds_tso
/-- info: 'Threads.Life2.wake_not_zombie_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_not_zombie_tso
/-- info: 'Threads.Life2.hand_exclusive_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hand_exclusive_tso
/-- info: 'Threads.Life2.firm_blocked_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms firm_blocked_tso
/-- info: 'Threads.Life2.unborn_blocked_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unborn_blocked_tso
/-- info: 'Threads.Life2.cache_ok_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cache_ok_tso
/-- info: 'Threads.Life2.enrolled_parked_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms enrolled_parked_tso
/-- info: 'Threads.Life2.exit_in_no_hand_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exit_in_no_hand_tso
/-- info: 'Threads.Life2.exit_armed_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exit_armed_tso
/-- info: 'Threads.Life2.queued_not_blocked_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms queued_not_blocked_tso
/-- info: 'Threads.Life2.recycle_unqueued_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recycle_unqueued_tso

end Threads.Life2
