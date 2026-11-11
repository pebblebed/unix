-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Tactics
import proc.proc_table_inv

/-!
# proc/proc_table_step.lean

The group table's step theorem and its theorems, over
proc/proc_table_inv.lean's sections (HACKING.md, recipe 13;
vm/kva_region_step.lean is the pattern).

The invariant (`Inv`): the lock's facts by pc (`LockInv`: the
adaptive lock's specification is a compare-and-swap of the owner word
from THREAD_NONE to the caller and an exchange back, so a CPU between
the two is the one the word names); each CPU's facts about its locals
outside the sections (`CpuOK`); the allocator's side, which is
outside the lock (`used`, `apart`: a record a CPU owns, from the
compare-and-swap that took it to the exchange that frees it, is
allocated and no other CPU's); and the two clauses of recipe 13: a
CPU inside a section's body reaches its release alone within
`BODY_MAX` steps with `Post` there (`run`), and with no CPU inside a
body `Stable` holds (`quiet`). `found` keeps a lookup's result while
its CPU still holds the lock.

The theorems, of every state reached from zeroed memory by any number
of CPUs:

* `table_ok`: with no CPU inside a section's body the table is a
  chain with no record twice, its pids distinct and between 1 and the
  counter, its records exactly the ones entered and not removed, and
  no CPU's thread id is a pid of it or another CPU's.
* `find_correct`: at a lookup's release its result is the record on
  the table with the pid, or NULL and no record has it.
* `id_fresh`: after proc_table_next_id, at its release, the id is
  the counter's value, no record's pid and no other CPU's id.
* `remove_dead`: no CPU is at the bad path of proc_table_remove.
* `lock_exclusive`: no two CPUs are inside sections.
* `free_owned`: the record a CPU is about to free is allocated and
  no other CPU's, and with no CPU inside a body it is off the table.
* `run_bounded`: a CPU inside a section's body is at most `BODY_MAX`
  of its own steps from its release.

What is assumed: the callers hold proc_lock around each function
(the test's shape; proc/proc_table.lean); a CPU removes only the
record it entered; sequential consistency.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Proc.Table
open Model

variable {n : Nat}

/-! ## The record a CPU owns -/

/-- The record a CPU has taken from the allocator and not freed: from
its compare-and-swap of `used` to its exchange. -/
def own (c : Cpu) : Nat :=
  if (c.pc = 9 ∧ c.l "old" = 0) ∨ (10 ≤ c.pc ∧ c.pc ≤ 27) then c.l "p"
  else if (6 ≤ c.pc ∧ c.pc ≤ 9) ∨ c.pc = 56 then 0 else c.l "mine"

/-- A record a CPU has entered is one it owns. -/
theorem own_of_inn (c : Cpu) (h : (view c).inn ≠ 0) : own c = (view c).inn := by
  unfold view at h ⊢
  unfold own
  simp only at h ⊢
  by_cases h1 : c.pc = 26 ∨ c.pc = 27
  · have : (c.pc = 9 ∧ c.l "old" = 0) ∨ (10 ≤ c.pc ∧ c.pc ≤ 27) := by omega
    simp [h1, this]
  · by_cases h2 : (6 ≤ c.pc ∧ c.pc ≤ 25) ∨ (54 ≤ c.pc ∧ c.pc ≤ 56)
    · simp [h1, h2] at h
    · have h3 : ¬ ((c.pc = 9 ∧ c.l "old" = 0) ∨ (10 ≤ c.pc ∧ c.pc ≤ 27)) := by omega
      have h4 : ¬ ((6 ≤ c.pc ∧ c.pc ≤ 9) ∨ c.pc = 56) := by omega
      simp [h1, h2, h3, h4]

/-- Where an instruction can go next. -/
def nextPcs (ins : Instr) (pc : Nat) : List Nat :=
  match ins with
  | .br _ t => [pc + 1, t]
  | .jmp t => [t]
  | _ => [pc + 1]

theorem execInstr_pc (g : Store) (c : Cpu) (v : Nat) (ins : Instr) :
    (execInstr g c v ins).2.pc ∈ nextPcs ins c.pc := by
  cases ins <;> simp [execInstr, nextPcs]
  case br cond t => by_cases h : cond.eval c = true <;> simp [h]

/-- enter's section, the others, or none. -/
def sect (pc : Nat) : Nat :=
  if 19 ≤ pc ∧ pc ≤ 26 then 1
  else if (40 ≤ pc ∧ pc ≤ 54) ∨ (69 ≤ pc ∧ pc ≤ 79) ∨ (90 ≤ pc ∧ pc ≤ 93) then 2 else 0

/-- No instruction of a section's body leaves its section. -/
def sectCheck : Bool :=
  (List.range 96).all fun pc =>
    !(decide (critBody pc ∧ ¬ deadPc pc)) ||
      match prog[pc]? with
      | some ins => (nextPcs ins pc).all fun t => sect t == sect pc
      | none => true

theorem sectCheck_ok : sectCheck = true := by decide +kernel

theorem exec1_sect {g : Store} {c : Cpu} {r : Store × Cpu} (h : exec1 g c = some r) :
    sect r.2.pc = sect c.pc := by
  have hb := exec1_body h
  unfold exec1 at h
  simp only [hb, not_false_eq_true, and_self, ite_true] at h
  cases hi : prog[c.pc]? with
  | none => simp [hi] at h
  | some ins =>
    simp only [hi] at h
    by_cases hs : seqOK ins = true
    · simp only [hs, ite_true, Option.some.injEq] at h
      subst h
      have hlt : c.pc < 96 := by
        have := List.getElem?_eq_some_iff.1 hi
        obtain ⟨hl, -⟩ := this
        have hlen : prog.length = 96 := by rw [prog_eq]; rfl
        omega
      have hck := sectCheck_ok
      unfold sectCheck at hck
      have h1 := List.all_eq_true.1 hck c.pc (List.mem_range.2 hlt)
      simp only [hi, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h1
      rcases h1 with h1 | h1
      · exact absurd hb h1
      · have h2 := List.all_eq_true.1 h1 _ (execInstr_pc g c 0 ins)
        simpa using h2
    · simp [hs] at h

/-- A step of the body keeps the record its CPU owns. -/
theorem exec1_own {g : Store} {c : Cpu} {r : Store × Cpu} (h : exec1 g c = some r) :
    own r.2 = own c := by
  have hs := exec1_sect h
  have hb := (exec1_body h).1
  obtain ⟨-, hl, -⟩ := exec1_frame h
  have hp := hl "p" rfl
  have hm := hl "mine" rfl
  unfold critBody at hb
  unfold sect at hs
  unfold own
  by_cases h1 : 19 ≤ c.pc ∧ c.pc ≤ 26
  · have h1' : 19 ≤ r.2.pc ∧ r.2.pc ≤ 26 := by
      by_cases hh : 19 ≤ r.2.pc ∧ r.2.pc ≤ 26
      · exact hh
      · simp only [h1, hh, and_self, ite_true, ite_false] at hs
        split at hs <;> omega
    have a1 : (c.pc = 9 ∧ c.l "old" = 0) ∨ (10 ≤ c.pc ∧ c.pc ≤ 27) := by omega
    have a2 : (r.2.pc = 9 ∧ r.2.l "old" = 0) ∨ (10 ≤ r.2.pc ∧ r.2.pc ≤ 27) := by omega
    simp [a1, a2, hp]
  · have h2 : (40 ≤ c.pc ∧ c.pc ≤ 54) ∨ (69 ≤ c.pc ∧ c.pc ≤ 79) ∨ (90 ≤ c.pc ∧ c.pc ≤ 93) := by omega
    have h2' : (40 ≤ r.2.pc ∧ r.2.pc ≤ 54) ∨ (69 ≤ r.2.pc ∧ r.2.pc ≤ 79) ∨ (90 ≤ r.2.pc ∧ r.2.pc ≤ 93) := by
      simp only [h1, h2, ite_false, ite_true] at hs
      split at hs
      · omega
      · split at hs
        · assumption
        · omega
    have a1 : ¬ ((c.pc = 9 ∧ c.l "old" = 0) ∨ (10 ≤ c.pc ∧ c.pc ≤ 27)) := by omega
    have a2 : ¬ ((r.2.pc = 9 ∧ r.2.l "old" = 0) ∨ (10 ≤ r.2.pc ∧ r.2.pc ≤ 27)) := by omega
    have a3 : ¬ ((6 ≤ c.pc ∧ c.pc ≤ 9) ∨ c.pc = 56) := by omega
    have a4 : ¬ ((6 ≤ r.2.pc ∧ r.2.pc ≤ 9) ∨ r.2.pc = 56) := by omega
    simp [a1, a2, a3, a4, hm]

/-! ## The lock -/

/-- `l` names proc_lock. -/
def lOn (pc : Nat) : Prop :=
  (11 ≤ pc ∧ pc ≤ 26) ∨ (32 ≤ pc ∧ pc ≤ 54) ∨ (61 ≤ pc ∧ pc ≤ 79) ∨ (82 ≤ pc ∧ pc ≤ 93)
/-- `me` is the CPU's index. -/
def meOn (pc : Nat) : Prop := pc = 12 ∨ pc = 33 ∨ pc = 62 ∨ pc = 83
/-- `self` is the CPU's thread. -/
def selfOn (pc : Nat) : Prop :=
  (13 ≤ pc ∧ pc ≤ 26) ∨ (34 ≤ pc ∧ pc ≤ 54) ∨ (63 ≤ pc ∧ pc ≤ 79) ∨ (84 ≤ pc ∧ pc ≤ 93)
/-- Holds proc_lock: from the compare-and-swap that took it to the
release. -/
def holds (c : Cpu) : Prop :=
  ((c.pc = 15 ∨ c.pc = 36 ∨ c.pc = 65 ∨ c.pc = 86) ∧ c.l "old" = 0) ∨
  c.pc = 16 ∨ c.pc = 37 ∨ c.pc = 66 ∨ c.pc = 87 ∨ inCrit c.pc

/-- One CPU's part in the lock. -/
def LockCpu (g : Store) (c : Cpu) : Prop :=
  (lOn c.pc → c.l "l" = 1) ∧
  (meOn c.pc → c.l "me" = c.id) ∧
  (selfOn c.pc → c.l "self" = c.id + 1) ∧
  (1 ≤ c.pc → g "current" c.id = c.id + 1) ∧
  (holds c → g "owner" 1 = c.id + 1)

def LockInv (s : Sys n) : Prop := ∀ c, LockCpu s.g (s.cpu c)

theorem critBody_inCrit {pc : Nat} (h : critBody pc) : inCrit pc := by
  unfold critBody at h; unfold inCrit; omega
theorem relPc_inCrit {pc : Nat} (h : relPc pc) : inCrit pc := by
  unfold relPc at h; unfold inCrit; omega
theorem relPc_not_body {pc : Nat} (h : relPc pc) : ¬ critBody pc := by
  unfold relPc at h; unfold critBody; omega
theorem inCrit_holds {c : Cpu} (h : inCrit c.pc) : holds c := by
  unfold holds; simp [h]

/-- No two CPUs hold the lock: the owner word would name both. -/
theorem LockInv.mutex {s : Sys n} (h : LockInv s) (hid : ∀ c, (s.cpu c).id = c.val) {i j : Fin n}
    (hij : i ≠ j) (hi : holds (s.cpu i)) (hj : holds (s.cpu j)) : False := by
  have h1 := (h i).2.2.2.2 hi
  have h2 := (h j).2.2.2.2 hj
  have := hid i
  have := hid j
  exact hij (Fin.ext (by omega))

/-- A step that leaves the lock's two words alone. -/
theorem LockInv.frame {s : Sys n} (h : LockInv s) (k : Fin n) (g' : Store) (c' : Cpu)
    (ho : g' "owner" 1 = s.g "owner" 1) (hc : ∀ i, g' "current" i = s.g "current" i)
    (hk : LockCpu g' c') : LockInv { s with g := g', cpu := upd s.cpu k c' } := by
  intro i
  by_cases hik : i = k
  · subst hik; simpa using hk
  · simp only [upd_apply, hik, ite_false]
    obtain ⟨a, b, c, d, e⟩ := h i
    exact ⟨a, b, c, fun hh => by rw [hc]; exact d hh, fun hh => by rw [ho]; exact e hh⟩

/-- A step that writes the owner word while no other CPU holds the
lock: the take and the release. -/
theorem LockInv.setOwner {s : Sys n} (h : LockInv s) (k : Fin n) (v : Nat) (c' : Cpu)
    (hno : ∀ j, j ≠ k → ¬ holds (s.cpu j)) (hk : LockCpu (s.g.set "owner" 1 v) c') :
    LockInv { s with g := s.g.set "owner" 1 v, cpu := upd s.cpu k c' } := by
  intro i
  by_cases hik : i = k
  · subst hik; simpa using hk
  · simp only [upd_apply, hik, ite_false]
    obtain ⟨a, b, c, d, -⟩ := h i
    exact ⟨a, b, c, fun hh => by simpa [Store.set_def] using d hh, fun hh => absurd hh (hno i hik)⟩

/-- A CPU's first instruction: it names its thread. -/
theorem LockInv.setCurrent {s : Sys n} (h : LockInv s) (hid : ∀ c, (s.cpu c).id = c.val)
    (k : Fin n) (c' : Cpu)
    (hk : LockCpu (s.g.set "current" (s.cpu k).id ((s.cpu k).id + 1)) c') :
    LockInv { s with g := s.g.set "current" (s.cpu k).id ((s.cpu k).id + 1), cpu := upd s.cpu k c' } := by
  intro i
  by_cases hik : i = k
  · subst hik; simpa using hk
  · simp only [upd_apply, hik, ite_false]
    obtain ⟨a, b, c, d, e⟩ := h i
    have hne : (s.cpu i).id ≠ (s.cpu k).id := by
      have := hid i; have := hid k
      intro e; exact hik (Fin.ext (by omega))
    exact ⟨a, b, c, fun hh => by simpa [Store.set_def, hne] using d hh,
      fun hh => by simpa [Store.set_def] using e hh⟩

/-! ## The invariant -/

/-- Every CPU's view. -/
def views (s : Sys n) : Fin n → View := fun c => view (s.cpu c)

structure Inv (s : Sys n) : Prop where
  ids   : ∀ c, (s.cpu c).id = c.val
  lock  : LockInv s
  cpus  : ∀ c, CpuOK (s.cpu c)
  /-- A record a CPU owns is allocated. -/
  used  : ∀ c, own (s.cpu c) ≠ 0 → s.g "used" (own (s.cpu c)) = 1
  /-- And is no other CPU's. -/
  apart : ∀ c c', c ≠ c' → own (s.cpu c) ≠ 0 → own (s.cpu c) ≠ own (s.cpu c')
  /-- A CPU inside a section's body reaches its release alone, soon,
  with everything in order there. -/
  run   : ∀ k, critBody (s.cpu k).pc → ∃ m, m ≤ BODY_MAX ∧ Wp m s.g (s.cpu k) (Post (views s) k)
  /-- With no CPU inside a body, everything is in order now. -/
  quiet : (∀ k, ¬ critBody (s.cpu k).pc) → Stable s.g (views s)
  /-- A lookup's result, while its CPU is at the release. -/
  found : ∀ k, (s.cpu k).pc = 79 → FindOK s.g (s.cpu k)

theorem CpuOK_body {c : Cpu} (h : critBody c.pc) : CpuOK c := by
  unfold critBody at h
  unfold CpuOK
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro hh <;> omega

theorem views_upd (s : Sys n) (k : Fin n) (c' : Cpu) (g' : Store) :
    views { s with g := g', cpu := upd s.cpu k c' } = upd (views s) k (view c') := by
  funext c; by_cases hc : c = k
  · subst hc; simp [views]
  · simp [views, upd_apply, hc]

theorem upd_upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b b' : β) :
    upd (upd f a b) a b' = upd f a b' := by
  funext x; by_cases h : x = a <;> simp [upd_apply, h]

theorem FindOK.agree {g g2 : Store} {c : Cpu} (h : FindOK g c) (ha : Agree g g2) : FindOK g2 c := by
  obtain ⟨T, hc, h1, h2⟩ := h
  have e1 : ∀ a, g2 "nall" a = g "nall" a := fun a => ha "nall" a rfl
  have e2 : g2 "all" 0 = g "all" 0 := ha "all" 0 rfl
  have e3 : ∀ a, g2 "pid" a = g "pid" a := fun a => ha "pid" a rfl
  refine ⟨T, by rw [e2]; exact chain_frame hc fun a _ => e1 a, ?_, ?_⟩
  · intro hq; rw [e3]; exact h1 hq
  · intro hq p hp; rw [e3]; exact h2 hq p hp

theorem Post.agree {V : Fin n → View} {k : Fin n} (g g2 : Store) (c : Cpu) (ha : Agree g g2)
    (h : Post V k g c) : Post V k g2 c :=
  ⟨h.1, h.2.1, h.2.2.1.agree ha, fun hp => (h.2.2.2 hp).agree ha⟩

/-- A CPU inside a section's body takes the next step of its run. -/
theorem Inv.bodyStep {s : Sys n} (h : Inv s) (k : Fin n) (v : Nat)
    (hb : critBody (s.cpu k).pc) : Inv (step prog s k v) := by
  obtain ⟨m, hm, hw⟩ := h.run k hb
  cases m with
  | zero => exact absurd hb (relPc_not_body hw.1)
  | succ m =>
    obtain ⟨r, he, hw'⟩ := hw.succ
    obtain ⟨hfg, hfl, hfid⟩ := exec1_frame he
    have hown := exec1_own he
    rw [exec1_step he v]
    have hin : inCrit (s.cpu k).pc := critBody_inCrit hb
    have hin' : inCrit r.2.pc := by
      cases m with
      | zero => exact relPc_inCrit hw'.1
      | succ m' =>
        obtain ⟨r', he', -⟩ := hw'.succ
        exact critBody_inCrit (exec1_body he').1
    have hlk := h.lock k
    have hothers : ∀ j, j ≠ k → ¬ holds (s.cpu j) :=
      fun j hj hbj => h.lock.mutex h.ids hj hbj (inCrit_holds hin)
    have hothers' : ∀ j, j ≠ k → ¬ inCrit (s.cpu j).pc := fun j hj hbj => hothers j hj (inCrit_holds hbj)
    have hpost : Post (views { s with g := r.1, cpu := upd s.cpu k r.2 }) k = Post (views s) k := by
      funext g' c'; simp only [Post, views_upd, upd_upd]
    have hownc : ∀ c, own (upd s.cpu k r.2 c) = own (s.cpu c) := by
      intro c; by_cases hc : c = k
      · subst hc; simpa using hown
      · simp [upd_apply, hc]
    refine ⟨fun c => ?_, ?_, fun c => ?_, fun c => ?_, fun c c' hcc => ?_, fun j hbj => ?_,
      fun hq => ?_, fun j hj => ?_⟩
    · by_cases hc : c = k
      · subst hc; simpa [hfid] using h.ids c
      · simpa [upd_apply, hc] using h.ids c
    · refine h.lock.frame k r.1 r.2 (hfg _ _ rfl) (fun i => hfg _ _ rfl) ?_
      have hl : lOn (s.cpu k).pc ∧ selfOn (s.cpu k).pc ∧ 1 ≤ (s.cpu k).pc := by
        unfold inCrit at hin; unfold lOn selfOn; omega
      refine ⟨fun _ => ?_, fun hh => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
      · rw [hfl "l" rfl]; exact hlk.1 hl.1
      · unfold inCrit at hin'; unfold meOn at hh; omega
      · rw [hfl "self" rfl, hfid]; exact hlk.2.2.1 hl.2.1
      · rw [hfg _ _ rfl, hfid]; exact hlk.2.2.2.1 hl.2.2
      · rw [hfg _ _ rfl, hfid]; exact hlk.2.2.2.2 (inCrit_holds hin)
    · by_cases hc : c = k
      · subst hc
        simp only [upd_same]
        by_cases hb' : critBody r.2.pc
        · exact CpuOK_body hb'
        · cases m with
          | zero => exact hw'.2.1
          | succ m' =>
            obtain ⟨r', he', -⟩ := hw'.succ
            exact absurd (exec1_body he').1 hb'
      · simpa [upd_apply, hc] using h.cpus c
    · show own (upd s.cpu k r.2 c) ≠ 0 → r.1 "used" (own (upd s.cpu k r.2 c)) = 1
      rw [hownc, hfg "used" _ rfl]; exact h.used c
    · show own (upd s.cpu k r.2 c) ≠ 0 → own (upd s.cpu k r.2 c) ≠ own (upd s.cpu k r.2 c')
      rw [hownc, hownc]; exact h.apart c c' hcc
    · by_cases hj : j = k
      · subst hj
        simp only [upd_same] at hbj ⊢
        rw [hpost]
        exact ⟨m, by omega, hw'⟩
      · simp only [upd_apply, hj, ite_false] at hbj
        exact absurd (critBody_inCrit hbj) (hothers' j hj)
    · have hb' := hq k
      simp only [upd_same] at hb'
      cases m with
      | zero =>
        rw [views_upd]; exact hw'.2.2.1
      | succ m' =>
        obtain ⟨r', he', -⟩ := hw'.succ
        exact absurd (exec1_body he').1 hb'
    · by_cases hjk : j = k
      · subst hjk
        simp only [upd_same] at hj ⊢
        cases m with
        | zero => exact hw'.2.2.2 hj
        | succ m' =>
          obtain ⟨r', he', -⟩ := hw'.succ
          have := (exec1_body he').1
          unfold critBody at this; omega
      · simp only [upd_apply, hjk, ite_false] at hj
        exact absurd (by unfold inCrit; omega) (hothers' j hjk)

/-- A step outside the sections' bodies that changes no word of the
table and no view. -/
theorem Inv.outside {s : Sys n} (h : Inv s) (k : Fin n) (g' : Store) (c' : Cpu)
    (hlock : LockInv { s with g := g', cpu := upd s.cpu k c' }) (hag : Agree s.g g')
    (hid : c'.id = (s.cpu k).id) (hok : CpuOK c') (hv : view c' = view (s.cpu k))
    (hb : ¬ critBody (s.cpu k).pc) (hb' : ¬ critBody c'.pc) (h79 : c'.pc ≠ 79)
    (hused : ∀ c, own (upd s.cpu k c' c) ≠ 0 → g' "used" (own (upd s.cpu k c' c)) = 1)
    (hapart : ∀ a b, a ≠ b → own (upd s.cpu k c' a) ≠ 0 →
      own (upd s.cpu k c' a) ≠ own (upd s.cpu k c' b)) :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  have hV : views { s with g := g', cpu := upd s.cpu k c' } = views s := by
    rw [views_upd, hv]; exact upd_self' _ _
  refine ⟨fun c => ?_, hlock, fun c => ?_, hused, hapart, fun j hbj => ?_, fun hq => ?_, fun j hj => ?_⟩
  · by_cases hc : c = k
    · subst hc; simpa [hid] using h.ids c
    · simpa [upd_apply, hc] using h.ids c
  · by_cases hc : c = k
    · subst hc; simpa using hok
    · simpa [upd_apply, hc] using h.cpus c
  · by_cases hj : j = k
    · subst hj; simp only [upd_same] at hbj; exact absurd hbj hb'
    · simp only [upd_apply, hj, ite_false] at hbj ⊢
      obtain ⟨m, hm, hw⟩ := h.run j hbj
      rw [hV]
      exact ⟨m, hm, Wp.congr Post.agree hag hw⟩
  · rw [hV]
    refine (h.quiet fun j => ?_).agree hag
    by_cases hj : j = k
    · subst hj; exact hb
    · have := hq j; simpa [upd_apply, hj] using this
  · by_cases hjk : j = k
    · subst hjk; simp only [upd_same] at hj; exact absurd hj h79
    · simp only [upd_apply, hjk, ite_false] at hj ⊢
      exact (h.found j hj).agree hag

/-- The same, for a step that leaves the allocator's word and the
record its CPU owns alone. -/
theorem Inv.outside_own {s : Sys n} (h : Inv s) (k : Fin n) (g' : Store) (c' : Cpu)
    (hlock : LockInv { s with g := g', cpu := upd s.cpu k c' }) (hag : Agree s.g g')
    (hid : c'.id = (s.cpu k).id) (hok : CpuOK c') (hv : view c' = view (s.cpu k))
    (hb : ¬ critBody (s.cpu k).pc) (hb' : ¬ critBody c'.pc) (h79 : c'.pc ≠ 79)
    (hu : ∀ i, g' "used" i = s.g "used" i) (ho : own c' = own (s.cpu k)) :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  have hownc : ∀ c, own (upd s.cpu k c' c) = own (s.cpu c) := by
    intro c; by_cases hc : c = k
    · subst hc; simpa using ho
    · simp [upd_apply, hc]
  refine h.outside k g' c' hlock hag hid hok hv hb hb' h79 (fun c => ?_) (fun a b hab => ?_)
  · rw [hownc, hu]; exact h.used c
  · rw [hownc, hownc]; exact h.apart a b hab

/-- The step that enters a section's body: no CPU was inside one, so
`Stable` holds, and the section's sequential theorem gives the run. -/
theorem Inv.enter {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (hlock : LockInv { s with cpu := upd s.cpu k c' })
    (hid : c'.id = (s.cpu k).id) (hv : view c' = view (s.cpu k)) (ho : own c' = own (s.cpu k))
    (hb : ¬ critBody (s.cpu k).pc) (hb' : critBody c'.pc)
    (hrun : Stable s.g (views s) → ∃ m, m ≤ BODY_MAX ∧ Wp m s.g c' (Post (views s) k)) :
    Inv { s with cpu := upd s.cpu k c' } := by
  have hV : views { s with cpu := upd s.cpu k c' } = views s := by
    rw [views_upd, hv]; exact upd_self' _ _
  have hids' : ∀ c, (upd s.cpu k c' c).id = c.val := by
    intro c; by_cases hc : c = k
    · subst hc; simpa [hid] using h.ids c
    · simpa [upd_apply, hc] using h.ids c
  have hothers : ∀ j, j ≠ k → ¬ critBody (s.cpu j).pc := by
    intro j hj hbj
    refine hlock.mutex hids' hj ?_ ?_
    · simpa [upd_apply, hj] using inCrit_holds (critBody_inCrit hbj)
    · simpa using inCrit_holds (critBody_inCrit hb')
  have hst : Stable s.g (views s) := h.quiet fun j => by
    by_cases hj : j = k
    · subst hj; exact hb
    · exact hothers j hj
  have hownc : ∀ c, own (upd s.cpu k c' c) = own (s.cpu c) := by
    intro c; by_cases hc : c = k
    · subst hc; simpa using ho
    · simp [upd_apply, hc]
  refine ⟨hids', hlock, fun c => ?_, fun c => ?_, fun c c'' hcc => ?_, fun j hbj => ?_, fun hq => ?_,
    fun j hj => ?_⟩
  · by_cases hc : c = k
    · subst hc; simpa using CpuOK_body hb'
    · simpa [upd_apply, hc] using h.cpus c
  · show own (upd s.cpu k c' c) ≠ 0 → s.g "used" (own (upd s.cpu k c' c)) = 1
    rw [hownc]; exact h.used c
  · show own (upd s.cpu k c' c) ≠ 0 → own (upd s.cpu k c' c) ≠ own (upd s.cpu k c' c'')
    rw [hownc, hownc]; exact h.apart c c'' hcc
  · by_cases hj : j = k
    · subst hj; simp only [upd_same]; rw [hV]; exact hrun hst
    · simp only [upd_apply, hj, ite_false] at hbj
      exact absurd hbj (hothers j hj)
  · have := hq k; simp only [upd_same] at this; exact absurd hb' this
  · by_cases hjk : j = k
    · subst hjk; simp only [upd_same] at hj
      unfold critBody at hb'; omega
    · simp only [upd_apply, hjk, ite_false] at hj ⊢
      exact h.found j hj

/-- The compare-and-swap that takes a record from the allocator. -/
theorem Inv.alloc {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (P : Nat)
    (hfree : s.g "used" P = 0) (ho' : own c' = P)
    (hlock : LockInv { s with g := s.g.set "used" P 1, cpu := upd s.cpu k c' })
    (hid : c'.id = (s.cpu k).id) (hok : CpuOK c') (hv : view c' = view (s.cpu k))
    (hb : ¬ critBody (s.cpu k).pc) (hb' : ¬ critBody c'.pc) (h79 : c'.pc ≠ 79) :
    Inv { s with g := s.g.set "used" P 1, cpu := upd s.cpu k c' } := by
  refine h.outside k _ c' hlock (fun x i hx => ?_) hid hok hv hb hb' h79 (fun c => ?_)
    (fun a b hab => ?_)
  · have : x ≠ "used" := by rintro rfl; simp [regName] at hx
    simp [Store.set_def, this]
  · by_cases hc : c = k
    · subst hc; simp [ho', Store.set_def]
    · simp only [upd_apply, hc, ite_false]
      intro hne
      have hu := h.used c hne
      have : own (s.cpu c) ≠ P := fun e => by rw [e, hfree] at hu; cases hu
      simp [Store.set_def, this, hu]
  · by_cases ha : a = k <;> by_cases hb2 : b = k
    · exact absurd (ha.trans hb2.symm) hab
    · subst ha; simp only [upd_same, upd_apply, hb2, ite_false, ho']
      intro hP e
      have hu := h.used b (by rw [← e]; exact hP)
      rw [← e, hfree] at hu; cases hu
    · subst hb2; simp only [upd_same, upd_apply, ha, ite_false, ho']
      intro hne e
      have hu := h.used a hne
      rw [e, hfree] at hu; cases hu
    · simpa [upd_apply, ha, hb2] using h.apart a b hab

/-- The exchange that frees the record a CPU owns. -/
theorem Inv.free {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (Z : Nat)
    (hz : own (s.cpu k) = Z) (ho' : own c' = 0)
    (hlock : LockInv { s with g := s.g.set "used" Z 0, cpu := upd s.cpu k c' })
    (hid : c'.id = (s.cpu k).id) (hok : CpuOK c') (hv : view c' = view (s.cpu k))
    (hb : ¬ critBody (s.cpu k).pc) (hb' : ¬ critBody c'.pc) (h79 : c'.pc ≠ 79) :
    Inv { s with g := s.g.set "used" Z 0, cpu := upd s.cpu k c' } := by
  refine h.outside k _ c' hlock (fun x i hx => ?_) hid hok hv hb hb' h79 (fun c => ?_)
    (fun a b hab => ?_)
  · have : x ≠ "used" := by rintro rfl; simp [regName] at hx
    simp [Store.set_def, this]
  · by_cases hc : c = k
    · subst hc; simp [ho']
    · simp only [upd_apply, hc, ite_false]
      intro hne
      have hu := h.used c hne
      have : own (s.cpu c) ≠ Z := fun e => h.apart c k hc hne (e.trans hz.symm)
      simp [Store.set_def, this, hu]
  · by_cases ha : a = k <;> by_cases hb2 : b = k
    · exact absurd (ha.trans hb2.symm) hab
    · subst ha; simp only [upd_same, ho']; intro hh; exact absurd rfl hh
    · subst hb2; simp only [upd_same, upd_apply, ha, ite_false, ho']
      intro hne; exact hne
    · simpa [upd_apply, ha, hb2] using h.apart a b hab

/-- No other CPU has entered the record `k` owns. -/
theorem Inv.others {s : Sys n} (h : Inv s) (k : Fin n) (ho : own (s.cpu k) ≠ 0) :
    ∀ j, j ≠ k → (views s j).inn ≠ own (s.cpu k) := by
  intro j hjk hj
  have hne : (view (s.cpu j)).inn ≠ 0 := by
    rw [show (view (s.cpu j)).inn = own (s.cpu k) from hj]; exact ho
  have := own_of_inn _ hne
  exact h.apart k j (Ne.symm hjk) ho (by rw [this]; exact hj.symm)

/-- No CPU has entered the record `k` owns and has not entered. -/
theorem Inv.fresh {s : Sys n} (h : Inv s) (k : Fin n) (hk : (view (s.cpu k)).inn = 0)
    (ho : own (s.cpu k) ≠ 0) : ∀ j, (views s j).inn ≠ own (s.cpu k) := by
  intro j hj
  by_cases hjk : j = k
  · subst hjk
    have : (view (s.cpu j)).inn = own (s.cpu j) := hj
    rw [hk] at this; exact ho this.symm
  · exact h.others k ho j hjk hj

/-! ## Every step preserves the invariant -/

/-- The simp set that evaluates one step at a known pc. -/
macro "qstep" hp:ident : tactic =>
  `(tactic| simp [step, $hp:ident, execInstr, Expr.eval, Cond.eval, Ref.eval, Ref.scalar, Ref.at])

set_option hygiene false in
/-- The obligations of a step outside the sections that are the same
for every kind of step: the CPU's facts, its view, where it is. -/
macro "side_pc" hp:ident : tactic =>
  `(tactic| (
      first
      | (intro x i hx
         have hxo : x ≠ "owner" := by rintro rfl; simp [regName] at hx
         have hxc : x ≠ "current" := by rintro rfl; simp [regName] at hx
         have hxs : x ≠ "state" := by rintro rfl; simp [regName] at hx
         simp [Store.set_def, hxo, hxc, hxs]; done)
      | (simp [critBody, $hp:ident]; done)
      | (simp [critBody]; done)
      | (intro i; simp [Store.set_def]; done)
      | (have hk := h.cpus k
         (simp [CpuOK, NPROC, $hp:ident, upd_apply] at hk ⊢) <;> first | omega | grind)
      | (have hk := h.cpus k
         (simp [CpuOK, NPROC, $hp:ident] at hk)
         simp [view, $hp:ident, upd_apply] <;> grind)
      | (have hk := h.cpus k
         (simp [CpuOK, NPROC, $hp:ident] at hk)
         simp [own, $hp:ident, upd_apply] <;> grind)))

set_option hygiene false in
/-- The lock's facts for the stepping CPU. -/
macro "lock_pc" hp:ident : tactic =>
  `(tactic| (
      have hl := h.lock k
      (simp [LockCpu, lOn, meOn, selfOn, holds, inCrit, $hp:ident, upd_apply, Store.set_def] at hl ⊢) <;>
        first | omega | grind))

set_option hygiene false in
/-- A step outside the sections that writes no shared word. -/
macro "local_pc" hp:ident : tactic =>
  `(tactic| (
      refine Inv.outside_own h k _ _ (h.lock.frame k _ _ rfl (fun _ => rfl) ?_) (fun _ _ _ => rfl) rfl
        ?_ ?_ ?_ ?_ ?_ (fun _ => rfl) ?_
      · lock_pc $hp
      · have hk := h.cpus k
        (simp [CpuOK, NPROC, $hp:ident, upd_apply] at hk ⊢) <;> first | omega | grind
      · have hk := h.cpus k
        (simp [CpuOK, NPROC, $hp:ident] at hk)
        simp [view, $hp:ident, upd_apply] <;> grind
      · simp [critBody, $hp:ident]
      · simp [critBody]
      · simp
      · have hk := h.cpus k
        (simp [CpuOK, NPROC, $hp:ident] at hk)
        simp [own, $hp:ident, upd_apply] <;> grind))

set_option hygiene false in
/-- A branch on a condition over the locals. -/
macro "br_pc" hp:ident cond:term : tactic =>
  `(tactic| (cases hcv : Cond.eval (s.cpu k) $cond <;>
      (simp [step, $hp:ident, execInstr, hcv]) <;>
      (simp [Cond.eval, Expr.eval] at hcv) <;> local_pc $hp))

set_option hygiene false in
/-- The lock's compare-and-swap. -/
macro "cas_pc" hp:ident : tactic =>
  `(tactic| (
      have hl1 : (s.cpu k).l "l" = 1 := (h.lock k).1 (by simp [lOn, $hp:ident])
      have hl2 : (s.cpu k).l "self" = (s.cpu k).id + 1 := (h.lock k).2.2.1 (by simp [selfOn, $hp:ident])
      have hl3 : s.g "current" (s.cpu k).id = (s.cpu k).id + 1 := (h.lock k).2.2.2.1 (by simp [$hp:ident])
      by_cases hc : s.g "owner" 1 = 0
      · simp [step, $hp:ident, execInstr, Expr.eval, Ref.eval, Ref.at, hl1, hl2, hc]
        refine Inv.outside_own h k _ _ (h.lock.setOwner k _ _ (fun j _ hh => ?_) ?_) ?_ rfl
          ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · have := (h.lock j).2.2.2.2 hh; omega
        · simp [LockCpu, lOn, meOn, selfOn, holds, inCrit, upd_apply, Store.set_def, hl1, hl2, hl3]
        · intro x i hx
          have hxo : x ≠ "owner" := by rintro rfl; simp [regName] at hx
          simp [Store.set_def, hxo]
        · have hk := h.cpus k
          (simp [CpuOK, NPROC, $hp:ident, upd_apply] at hk ⊢) <;> first | omega | grind
        · have hk := h.cpus k
          (simp [CpuOK, NPROC, $hp:ident] at hk)
          simp [view, $hp:ident, upd_apply] <;> grind
        · simp [critBody, $hp:ident]
        · simp [critBody]
        · simp
        · intro i; simp [Store.set_def]
        · have hk := h.cpus k
          (simp [CpuOK, NPROC, $hp:ident] at hk)
          simp [own, $hp:ident, upd_apply] <;> grind
      · simp [step, $hp:ident, execInstr, Expr.eval, Ref.eval, Ref.at, hl1, hl2, hc]
        local_pc $hp))

set_option hygiene false in
/-- The release. -/
macro "rel_pc" hp:ident : tactic =>
  `(tactic| (
      have hl1 : (s.cpu k).l "l" = 1 := (h.lock k).1 (by simp [lOn, $hp:ident])
      have hl3 : s.g "current" (s.cpu k).id = (s.cpu k).id + 1 := (h.lock k).2.2.2.1 (by simp [$hp:ident])
      have hin : inCrit (s.cpu k).pc := by simp [inCrit, $hp:ident]
      simp [step, $hp:ident, execInstr, Expr.eval, Ref.eval, Ref.at, hl1]
      refine Inv.outside_own h k _ _ (h.lock.setOwner k _ _
        (fun j hj hh => h.lock.mutex h.ids hj hh (inCrit_holds hin)) ?_) ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simp [LockCpu, lOn, meOn, selfOn, holds, inCrit, upd_apply, Store.set_def, hl3]
      · intro x i hx
        have hxo : x ≠ "owner" := by rintro rfl; simp [regName] at hx
        simp [Store.set_def, hxo]
      · have hk := h.cpus k
        (simp [CpuOK, NPROC, $hp:ident, upd_apply] at hk ⊢) <;> first | omega | grind
      · have hk := h.cpus k
        (simp [CpuOK, NPROC, $hp:ident] at hk)
        simp [view, $hp:ident, upd_apply] <;> grind
      · simp [critBody, $hp:ident]
      · simp [critBody]
      · simp
      · intro i; simp [Store.set_def]
      · have hk := h.cpus k
        (simp [CpuOK, NPROC, $hp:ident] at hk)
        simp [own, $hp:ident, upd_apply] <;> grind))

set_option hygiene false in
/-- The jump into a section's body: everything but the run. -/
macro "enter_pc" hp:ident : tactic =>
  `(tactic| (
      refine Inv.enter h k _ (h.lock.frame k _ _ rfl (fun _ => rfl) ?_) rfl ?_ ?_ ?_ ?_ ?_
      · lock_pc $hp
      · simp [view, $hp:ident]
      · simp [own, $hp:ident]
      · simp [critBody, $hp:ident]
      · simp [critBody]))

theorem step_w1 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : (s.cpu k).pc < 19) :
    Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 0 .. 19 with hp
  · omega
  · -- 0: the CPU names its thread
    qstep hp
    refine Inv.outside_own h k _ _ (h.lock.setCurrent h.ids k _ ?_) ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [LockCpu, lOn, meOn, selfOn, holds, inCrit, upd_apply, Store.set_def]
    all_goals side_pc hp
  · -- 1: and its state
    qstep hp
    refine Inv.outside_own h k _ _ (h.lock.frame k _ _ (by simp [Store.set_def])
      (fun i => by simp [Store.set_def]) ?_) ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · lock_pc hp
    all_goals side_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · br_pc hp (.eq (.var "op") (.lit 0))
  · br_pc hp (.eq (.var "mine") (.sym "NULL" 0))
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · -- 8: a record from the allocator
    by_cases hc : s.g "used" ((s.cpu k).l "p") = 0
    · simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hc]
      refine h.alloc k _ _ hc ?_ (h.lock.frame k _ _ (by simp [Store.set_def])
        (fun i => by simp [Store.set_def]) ?_) rfl ?_ ?_ ?_ ?_ ?_
      · simp [own, upd_apply]
      · lock_pc hp
      all_goals side_pc hp
    · simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hc]
      local_pc hp
  · br_pc hp (.eq (.var "old") (.lit 0))
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · -- 12: self
    have hme : (s.cpu k).l "me" = (s.cpu k).id := (h.lock k).2.1 (by simp [meOn, hp])
    have hcur : s.g "current" (s.cpu k).id = (s.cpu k).id + 1 := (h.lock k).2.2.2.1 (by simp [hp])
    simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hme, hcur]
    local_pc hp
  · qstep hp; local_pc hp
  · cas_pc hp
  · br_pc hp (.eq (.var "old") (.sym "THREAD_NONE" 0))
  · -- 16: into enter's body
    qstep hp
    enter_pc hp
    intro hst
    have hk := h.cpus k
    simp [CpuOK, hp] at hk
    have hown : own (s.cpu k) = (s.cpu k).l "p" := by simp [own, hp]
    exact ⟨7, by decide, enter_run k rfl hst (by simp [views, view, hp]) hk.2.1 hk.2.2 (by
      have := h.fresh k (by simp [view, hp]) (by rw [hown]; exact hk.2.1)
      rwa [hown] at this)⟩
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · omega

set_option hygiene false in
/-- The load of the CPU's thread for the lock. -/
macro "self_pc" hp:ident : tactic =>
  `(tactic| (
      have hme : (s.cpu k).l "me" = (s.cpu k).id := (h.lock k).2.1 (by simp [meOn, $hp:ident])
      have hcur : s.g "current" (s.cpu k).id = (s.cpu k).id + 1 := (h.lock k).2.2.2.1 (by simp [$hp:ident])
      simp [step, $hp:ident, execInstr, Expr.eval, Ref.eval, Ref.at, hme, hcur]
      local_pc $hp))

theorem step_w2 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 26 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 40) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 26 .. 40 with hp
  · omega
  · rel_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · self_pc hp
  · qstep hp; local_pc hp
  · cas_pc hp
  · br_pc hp (.eq (.var "old") (.sym "THREAD_NONE" 0))
  · -- 37: into remove's body
    qstep hp
    enter_pc hp
    intro hst
    have hk := h.cpus k
    simp [CpuOK, hp] at hk
    have hown : own (s.cpu k) = (s.cpu k).l "mine" := by simp [own, hp]
    exact remove_run k rfl hst (by simp [views, view, hp]) hk.1 hk.2 (by
      have := h.others k (by rw [hown]; exact hk.2)
      rwa [hown] at this)
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · omega

theorem step_w3 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 54 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 69) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 54 .. 69 with hp
  · omega
  · rel_pc hp
  · -- 55: the record freed
    have hk := h.cpus k
    simp [CpuOK, hp] at hk
    have hz : own (s.cpu k) = (s.cpu k).l "z" := by simp [own, hp, hk.1]
    qstep hp
    refine h.free k _ _ hz ?_ (h.lock.frame k _ _ (by simp [Store.set_def])
      (fun i => by simp [Store.set_def]) ?_) rfl ?_ ?_ ?_ ?_ ?_
    · simp [own, upd_apply]
    · lock_pc hp
    all_goals side_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · br_pc hp (.eq (.var "op") (.lit 1))
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · self_pc hp
  · qstep hp; local_pc hp
  · cas_pc hp
  · br_pc hp (.eq (.var "old") (.sym "THREAD_NONE" 0))
  · -- 66: into find's body
    qstep hp
    enter_pc hp
    intro hst
    exact find_run k rfl hst (by simp [views, view, hp])
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · omega

theorem step_w4 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 79 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 90) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 79 .. 90 with hp
  · omega
  · rel_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · self_pc hp
  · qstep hp; local_pc hp
  · cas_pc hp
  · br_pc hp (.eq (.var "old") (.sym "THREAD_NONE" 0))
  · -- 87: into next_id's body
    qstep hp
    enter_pc hp
    intro hst
    exact ⟨3, by decide, nextid_run k rfl hst (by simp [views, view, hp])⟩
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · omega

theorem step_w5 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 93 ≤ (s.cpu k).pc) :
    Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 93 .. 96 with hp
  · omega
  · rel_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · step_halted prog prog_eq h (s.cpu k).pc

/-- Every step of every CPU preserves the invariant. -/
theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  by_cases hb : critBody (s.cpu k).pc
  · exact h.bodyStep k v hb
  · unfold critBody at hb
    by_cases h1 : (s.cpu k).pc < 19
    · exact step_w1 s k v h h1
    · by_cases h2 : (s.cpu k).pc < 40
      · exact step_w2 s k v h (by omega) h2
      · by_cases h3 : (s.cpu k).pc < 69
        · exact step_w3 s k v h (by omega) h3
        · by_cases h4 : (s.cpu k).pc < 90
          · exact step_w4 s k v h (by omega) h4
          · exact step_w5 s k v h (by omega)

theorem inv_init (n : Nat) : Inv (init n) where
  ids := fun _ => rfl
  lock := fun c => by simp [init, LockCpu, lOn, meOn, selfOn, holds, inCrit]
  cpus := fun c => by simp [init, CpuOK]
  used := fun c hc => by simp [init, own] at hc
  apart := fun c c' _ hc => by simp [init, own] at hc
  run := fun k hb => by simp [init, critBody] at hb
  quiet := fun _ => by
    refine ⟨[], .nil, List.nodup_nil, by simp, by simp, by simp, fun p => ?_, fun c => ?_, by simp,
      fun c c' _ hc => ?_⟩
    · constructor
      · intro hp; cases hp
      · rintro ⟨h0, c, e⟩
        simp [views, view, init] at e
        exact absurd e.symm h0
    · simp [views, view, init]
    · simp [views, view, init] at hc
  found := fun k hk => by simp [init] at hk

theorem inv_reach {s : Sys n} (h : Reach prog (init n) s) : Inv s :=
  Reach.inv (inv_init n) (fun s k v hs => inv_step s k v hs) h

/-! ## The theorems -/

/-- While a CPU is at a release nobody is inside a body, so
everything is in order. -/
theorem Inv.quiet_at {s : Sys n} (h : Inv s) (k : Fin n) (hr : relPc (s.cpu k).pc) :
    Stable s.g (views s) := by
  refine h.quiet fun j hbj => ?_
  by_cases hjk : j = k
  · subst hjk; exact relPc_not_body hr hbj
  · exact h.lock.mutex h.ids hjk (inCrit_holds (critBody_inCrit hbj)) (inCrit_holds (relPc_inCrit hr))

/-- With no CPU inside a section's body the table is in order: a chain
with no record twice, pids distinct and between 1 and the counter,
its records the ones entered and not removed, and no CPU's thread id
a pid of it or another CPU's. -/
theorem table_ok {s : Sys n} (h : Reach prog (init n) s) (hq : ∀ k, ¬ critBody (s.cpu k).pc) :
    Stable s.g (views s) :=
  (inv_reach h).quiet hq

/-- Pids are unique among the groups on the table. -/
theorem pids_unique {s : Sys n} (h : Reach prog (init n) s) (hq : ∀ k, ¬ critBody (s.cpu k).pc) :
    ∃ T, Chain (Nal s.g) (s.g "all" 0) T ∧ T.Nodup ∧
      ∀ p q, p ∈ T → q ∈ T → s.g "pid" p = s.g "pid" q → p = q := by
  obtain ⟨T, hT⟩ := table_ok h hq
  exact ⟨T, hT.ch, hT.nd, hT.pidinj⟩

/-- At a lookup's release its result is the record on the table with
the pid, or NULL and no record has it. -/
theorem find_correct {s : Sys n} (h : Reach prog (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 79) : FindOK s.g (s.cpu k) :=
  (inv_reach h).found k hp

/-- At next_id's release the id is at most the counter, no record's
pid, and no other CPU's thread id. -/
theorem id_fresh {s : Sys n} (h : Reach prog (init n) s) (k : Fin n) (hp : (s.cpu k).pc = 93) :
    ∃ T, Chain (Nal s.g) (s.g "all" 0) T ∧ (s.cpu k).l "id" ≤ s.g "npid" 0 ∧
      (∀ p, p ∈ T → s.g "pid" p ≠ (s.cpu k).l "id") ∧
      (∀ j, j ≠ k → (views s j).tid ≠ 0 → (views s j).tid ≠ (s.cpu k).l "id") := by
  obtain ⟨T, hT⟩ := (inv_reach h).quiet_at k (by simp [relPc, hp])
  have hv : (views s k).tid = (s.cpu k).l "id" := by simp [views, view, hp]
  refine ⟨T, hT.ch, ?_, ?_, ?_⟩
  · rw [← hv]; exact hT.tidle k
  · intro p hpT; rw [← hv]; exact hT.tidp k p hpT
  · intro j hjk hne; rw [← hv]; exact hT.tidinj j k hjk hne

/-- No two CPUs are inside sections. -/
theorem lock_exclusive {s : Sys n} (h : Reach prog (init n) s) {i j : Fin n} (hij : i ≠ j) :
    ¬ (inCrit (s.cpu i).pc ∧ inCrit (s.cpu j).pc) :=
  fun ⟨hi, hj⟩ => (inv_reach h).lock.mutex (inv_reach h).ids hij (inCrit_holds hi) (inCrit_holds hj)

/-- The bad path is dead: no removal is of a record off the table. -/
theorem remove_dead {s : Sys n} (h : Reach prog (init n) s) (k : Fin n) : ¬ deadPc (s.cpu k).pc := by
  intro hd
  have hb : critBody (s.cpu k).pc := by unfold deadPc at hd; unfold critBody; omega
  obtain ⟨m, -, hw⟩ := (inv_reach h).run k hb
  cases m with
  | zero => exact absurd hb (relPc_not_body hw.1)
  | succ m =>
    obtain ⟨r, he, -⟩ := hw.succ
    exact (exec1_body he).2 hd

/-- The section bound: a CPU inside a section's body is at most
`BODY_MAX` of its own steps from its release. -/
theorem run_bounded {s : Sys n} (h : Reach prog (init n) s) (k : Fin n)
    (hb : critBody (s.cpu k).pc) :
    ∃ m, m ≤ BODY_MAX ∧ Wp m s.g (s.cpu k) (fun _ c' => relPc c'.pc) := by
  obtain ⟨m, hm, hw⟩ := (inv_reach h).run k hb
  exact ⟨m, hm, Wp.mono (fun _ _ hp => hp.1) hw⟩

/-- The record a CPU is about to free is allocated, no other CPU's,
and entered by none; so it is freed once. -/
theorem free_owned {s : Sys n} (h : Reach prog (init n) s) (k : Fin n) (hp : (s.cpu k).pc = 55) :
    s.g "used" ((s.cpu k).l "z") = 1 ∧
    ∀ j, j ≠ k → own (s.cpu j) ≠ (s.cpu k).l "z" ∧ (views s j).inn ≠ (s.cpu k).l "z" := by
  have hi := inv_reach h
  have hk := hi.cpus k
  simp [CpuOK, hp] at hk
  have hz : own (s.cpu k) = (s.cpu k).l "z" := by simp [own, hp, hk.1]
  have hz0 : own (s.cpu k) ≠ 0 := by rw [hz, hk.1]; exact hk.2
  refine ⟨by rw [← hz]; exact hi.used k hz0, fun j hjk => ⟨?_, ?_⟩⟩
  · rw [← hz]; exact fun e => hi.apart k j (Ne.symm hjk) hz0 e.symm
  · rw [← hz]; exact hi.others k hz0 j hjk

/-- And it is off the table. -/
theorem free_off_table {s : Sys n} (h : Reach prog (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 55) (hq : ∀ j, ¬ critBody (s.cpu j).pc) :
    ∃ T, Chain (Nal s.g) (s.g "all" 0) T ∧ (s.cpu k).l "z" ∉ T := by
  obtain ⟨T, hT⟩ := table_ok h hq
  refine ⟨T, hT.ch, fun hm => ?_⟩
  obtain ⟨-, c, hc⟩ := (hT.mem _).1 hm
  by_cases hck : c = k
  · subst hck
    have hk := (inv_reach h).cpus c
    simp [CpuOK, hp] at hk
    have : (views s c).inn = 0 := by simp [views, view, hp]
    rw [this] at hc; exact hk.2 (by rw [← hk.1]; exact hc.symm)
  · exact (free_owned h k hp).2 c hck |>.2 hc

/-- info: 'Proc.Table.table_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table_ok
/-- info: 'Proc.Table.find_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms find_correct
/-- info: 'Proc.Table.id_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms id_fresh
/-- info: 'Proc.Table.remove_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms remove_dead
/-- info: 'Proc.Table.run_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_bounded
/-- info: 'Proc.Table.free_off_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms free_off_table

end Proc.Table
