-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.TSO
import model.Tactics
import arch.x86_64.hal.uaccess

/-!
# arch/x86_64/hal/uaccess_fixup.lean

The fix-up table's walk. hal/uaccess.lean proves
what a raw copy does given a trap that lands a user-address fault at
a site on that site's landing (`fixup`, a `find?` over the table),
and until this module the C that does it, `uaccess_fixup`, was read
beside that definition. It is here, in `model/Lang.lean`, proved
against `model/Sem.lean`, and printed to `uaccess_fixup.c` by
`uaccess_fixup_gen.lean`. The two copy wrappers stay trusted C
(hal/user.c): since copy-on-write the copy out is a loop that makes
a faulting page the thread's own and copies again, which is vm's to
state and prove, not this module's.

## The walk

`uaccess_fixup(f)`: CR2 at or above USER_TOP is no fix-up; else the
entries of the table are compared with the frame's `rip` in order,
and the first whose site is `rip` has its landing written to the
frame. The table is the words `site[i]` and `landing[i]`
(`uaccess_fixup_start[i].site` in the C), read and never written.

## What is proved

For any table `G` and any number of CPUs, from any state in which
every CPU is at the top of the loop:

* `walk_post`: a CPU at the body's end holds `Post`: it returns 0
  with CR2 at or above USER_TOP or with no entry among the `n` whose
  site is `rip`; or 1 with CR2 below USER_TOP, `i` the first entry
  whose site is `rip`, and `land`, the value written to the frame,
  that entry's landing.
* `walk_is_fixup`: so, for a table that is the list `table`
  (`TableIs`), with `n` its length, the walk's answer is the model's:
  `Arch.Uaccess.fixup table cr2 rip` is `none` when it returns 0 and
  `some land` when it returns 1. The trap of hal/uaccess.lean's
  machine is this function, for any table: hal/uaccess_table.lean's
  theorems about the emitted table then speak of the C.
* The program writes no shared word (`prog_storeFree`): nothing of
  it is buffered under x86-TSO, and the table it reads is written by
  no one.

## What is read, not proved

* The texts of the calls: `cr2 = read_cr2()` (the faulting address,
  hal/cpu_prims.h), `rip = f->rip`, `f->rip = land` (the frame the
  entry code built and returns through), and the count, the linker
  script's two symbols around the section (boot/kernel.ld).
* The table's words are the `.uaccess_fixup` section, which
  hal/uaccess_site.S fills (emitted, hal/uaccess_table.lean) and
  nothing writes.
* That the trap's path calls this function for a page fault at CPL 0
  and resumes through the frame (hal/entry.S, hal/trap.c).
-/
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Arch.UaccessFixup
open Model

def userTop : Expr := .sym "USER_TOP" (2 ^ 47)

def cr2Call : String := "cr2 = read_cr2()"
def ripCall : String := "rip = f->rip"
def countCall : String := "n = (uint64_t)(uaccess_fixup_end - uaccess_fixup_start)"
def landCall : String := "f->rip = land"

def any (x : String) : Stmt := .choose x (.lit (2 ^ 64))

def fixupBody : Stmt :=
  .seq (.assign "ret" (.lit 0))
  (.seq (.call cr2Call (any "cr2"))
  (.ite (.lt (.var "cr2") userTop)
    (.seq (.call ripCall (any "rip"))
    (.seq (.call countCall (any "n"))
    (.seq (.assign "i" (.lit 0))
    (.«while» (.and (.lt (.var "i") (.var "n")) (.eq (.var "ret") (.lit 0)))
       (.seq (.load "s" (Ref.at "site" (.var "i")))
       (.ite (.eq (.var "s") (.var "rip"))
          (.seq (.load "land" (Ref.at "landing" (.var "i")))
          (.seq (.call landCall .skip) (.assign "ret" (.lit 1))))
          (.assign "i" (.add (.var "i") (.lit 1)))))))))
    .skip))

/-- What every CPU in the proof runs, forever: the walk, under any
CR2, `rip` and count (the calls' results). -/
def test : Stmt := .«while» .tt fixupBody

def prog : List Instr := compile test 0

theorem prog_eq : prog =
    [
      .br .tt 17,   -- 0
      .assign "ret" (.lit 0),   -- 1
      .choose "cr2" (.lit 18446744073709551616),   -- 2
      .br (.lt (.var "cr2") (.sym "USER_TOP" 140737488355328)) 16,   -- 3
      .choose "rip" (.lit 18446744073709551616),   -- 4
      .choose "n" (.lit 18446744073709551616),   -- 5
      .assign "i" (.lit 0),   -- 6
      .br (.and (.lt (.var "i") (.var "n")) (.eq (.var "ret") (.lit 0))) 15,   -- 7
      .load "s" (Ref.at "site" (.var "i")),   -- 8
      .br (.eq (.var "s") (.var "rip")) 13,   -- 9
      .load "land" (Ref.at "landing" (.var "i")),   -- 10
      .assign "ret" (.lit 1),   -- 11
      .jmp 14,   -- 12
      .assign "i" (.add (.var "i") (.lit 1)),   -- 13
      .jmp 7,   -- 14
      .jmp 16,   -- 15
      .jmp 0   -- 16
    ] := by
  decide

/-! ## The invariant -/

local notation "T" => (140737488355328 : Nat)

/-- No entry below `i` has `rip` for its site. -/
def NoneBelow (G : Store) (rip i : Nat) : Prop := ∀ j, j < i → G "site" j ≠ rip

theorem NoneBelow.mono {G : Store} {rip i k : Nat} (h : NoneBelow G rip i) (hk : k ≤ i) :
    NoneBelow G rip k := fun j hj => h j (by omega)

theorem NoneBelow.succ {G : Store} {rip i : Nat} (h : NoneBelow G rip i) (hi : G "site" i ≠ rip) :
    NoneBelow G rip (i + 1) := by
  intro j hj
  by_cases e : j = i
  · rw [e]; exact hi
  · exact h j (by omega)

/-- The walk has found `rip` at entry `i`, the first with it, and
`land` is that entry's landing. -/
def Found (G : Store) (c : Cpu) : Prop :=
  c.l "ret" = 1 ∧ c.l "i" < c.l "n" ∧ G "site" (c.l "i") = c.l "rip" ∧
  c.l "land" = G "landing" (c.l "i") ∧ NoneBelow G (c.l "rip") (c.l "i")

/-- What the body returns with: 0 for a fault at or above USER_TOP or
a `rip` no entry has; 1 with the first entry that has it. -/
def Post (G : Store) (c : Cpu) : Prop :=
  (c.l "ret" = 0 ∧ (T ≤ c.l "cr2" ∨ NoneBelow G (c.l "rip") (c.l "n"))) ∨
  (c.l "cr2" < T ∧ Found G c)

/-- The walk's bookkeeping, by pc (prog_eq), over a table `G` that
no step writes. -/
def InvCpu (G : Store) (c : Cpu) : Prop :=
  (2 ≤ c.pc ∧ c.pc ≤ 3 → c.l "ret" = 0) ∧
  (4 ≤ c.pc ∧ c.pc ≤ 6 → c.l "ret" = 0 ∧ c.l "cr2" < T) ∧
  (c.pc = 7 ∨ c.pc = 14 → c.l "cr2" < T ∧
     ((c.l "ret" = 0 ∧ NoneBelow G (c.l "rip") (c.l "i")) ∨ Found G c)) ∧
  (8 ≤ c.pc ∧ c.pc ≤ 11 ∨ c.pc = 13 → c.l "cr2" < T ∧ c.l "ret" = 0 ∧ c.l "i" < c.l "n" ∧
     NoneBelow G (c.l "rip") (c.l "i")) ∧
  (c.pc = 9 → c.l "s" = G "site" (c.l "i")) ∧
  (10 ≤ c.pc ∧ c.pc ≤ 11 → G "site" (c.l "i") = c.l "rip") ∧
  (c.pc = 11 → c.l "land" = G "landing" (c.l "i")) ∧
  (c.pc = 12 → c.l "cr2" < T ∧ Found G c) ∧
  (c.pc = 13 → G "site" (c.l "i") ≠ c.l "rip") ∧
  (c.pc = 15 → c.l "cr2" < T ∧
     ((c.l "ret" = 0 ∧ NoneBelow G (c.l "rip") (c.l "n")) ∨ Found G c)) ∧
  (c.pc = 16 → Post G c)

variable {n : Nat}

def Inv (G : Store) (s : Sys n) : Prop := s.g = G ∧ ∀ c, InvCpu G (s.cpu c)

/-- A step of CPU `k` leaves every other CPU as it was. -/
theorem step_other (s : Sys n) (k c : Fin n) (v : Nat) (hck : c ≠ k) :
    (step prog s k v).cpu c = s.cpu c := by
  unfold step
  split
  · rfl
  · simp [hck]
  · simp [hck]
  · simp [hck]

theorem NoneBelow.zero (G : Store) (rip : Nat) : NoneBelow G rip 0 := fun j hj => by omega

/-- One step of the stepping CPU keeps the table and the CPU's
clauses. -/
theorem inv_step_cpu (G : Store) (s : Sys n) (c : Fin n) (v : Nat) (h : Inv G s) :
    (step prog s c v).g = G ∧ InvCpu G ((step prog s c v).cpu c) := by
  obtain ⟨hg, hc⟩ := h
  have hi := hc c
  by_cases hlt : (s.cpu c).pc < 17
  · pc_cases (s.cpu c).pc : 17 with hp
    all_goals first
      | (exfalso; omega)
      | (simp only [InvCpu, hp, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
                    and_false, true_implies, false_implies, implies_true, and_self, or_false,
                    false_or, or_true, true_or] at hi
         step_simp hp prog_eq
         refine ⟨hg, ?_⟩
         (try split)
           <;> simp only [InvCpu, upd_same, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff,
                          true_and, and_true, false_and, and_false, true_implies, false_implies,
                          implies_true, and_self, or_false, false_or, or_true, true_or]
           <;> (try simp only [upd_apply, String.reduceEq, ite_false, ite_true, Found, Post,
                               Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true,
                               Bool.decide_eq_false, not_and, Nat.not_lt] at *)
           <;> (try subst hg)
           <;> first
             | omega
             | exact ⟨hi.1, Or.inl ⟨hi.2 ▸ rfl, NoneBelow.zero _ _⟩⟩
             | (simp_all; done)
             | (rename_i hb; exact ⟨hi, of_decide_eq_true hb⟩)
             | (rename_i hb
                exact Or.inl ⟨hi, Or.inl (Nat.le_of_not_lt (of_decide_eq_false hb))⟩)
             | exact ⟨hi.2, Or.inl ⟨hi.1, NoneBelow.zero _ _⟩⟩
             | exact ⟨hi.1.1, Or.inl ⟨hi.1.2.1, hi.1.2.2.2.succ hi.2⟩⟩
             | (rename_i hb
                rcases hi with ⟨h1, ⟨h2, h3⟩ | ⟨h2, _⟩⟩
                  <;> first
                    | exact ⟨h1, h2, of_decide_eq_true hb.1, h3⟩
                    | (exfalso; have := hb.2; omega))
             | (rename_i hb
                rcases hi with ⟨h1, ⟨h2, h3⟩ | hf⟩
                  <;> first
                    | exact ⟨h1, Or.inl ⟨h2, h3.mono (Nat.le_of_not_lt fun hl =>
                        hb (decide_eq_true hl) h2)⟩⟩
                    | exact ⟨h1, Or.inr hf⟩)
             | (rcases hi with ⟨h1, ⟨h2, h3⟩ | hf⟩
                  <;> first
                    | exact Or.inl ⟨h2, Or.inr h3⟩
                    | exact Or.inr ⟨h1, hf⟩))
  · have hc' : s.g = G ∧ InvCpu G (s.cpu c) := ⟨hg, hc c⟩
    step_halted prog prog_eq hc' (s.cpu c).pc

theorem inv_step (G : Store) (s : Sys n) (k : Fin n) (v : Nat) (h : Inv G s) :
    Inv G (step prog s k v) := by
  have hk := inv_step_cpu G s k v h
  refine ⟨hk.1, fun c => ?_⟩
  by_cases hck : c = k
  · rw [hck]; exact hk.2
  · rw [step_other s k c v hck]; exact h.2 c

/-- A state with the table `G` and every CPU at the top. -/
theorem inv_start (G : Store) {s0 : Sys n} (hg : s0.g = G) (h0 : ∀ c, (s0.cpu c).pc = 0) :
    Inv G s0 := by
  refine ⟨hg, fun c => ?_⟩
  simp [InvCpu, h0 c]

/-! ## The theorems -/

/-- In every state reachable from one with table `G` and every CPU
at the top, a CPU at the body's end has the walk's result. -/
theorem walk_post (G : Store) {s0 s : Sys n} (hg : s0.g = G) (h0 : ∀ c, (s0.cpu c).pc = 0)
    (h : Reach prog s0 s) (c : Fin n) (hpc : (s.cpu c).pc = 16) : Post G (s.cpu c) := by
  have hI : Inv G s := Reach.inv (P := Inv G) (inv_start G hg h0)
    (fun s k v hs => inv_step G s k v hs) h
  have hc := hI.2 c
  simp only [InvCpu] at hc
  exact hc.2.2.2.2.2.2.2.2.2.2 hpc

/-- The table `G` is the list `table`: entry `j`'s site and landing. -/
def TableIs (G : Store) (table : List (Nat × Nat)) : Prop :=
  ∀ j (hj : j < table.length), G "site" j = table[j].1 ∧ G "landing" j = table[j].2

theorem find_none (t : List (Nat × Nat)) (rip : Nat)
    (h : ∀ j (hj : j < t.length), t[j].1 ≠ rip) : t.find? (fun e => e.1 == rip) = none := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    rw [List.find?_cons_of_neg (by simpa using h0)]
    exact ih fun j hj => by
      have := h (j + 1) (by simpa using hj)
      simpa using this

theorem find_some (t : List (Nat × Nat)) (rip i : Nat) (hi : i < t.length) (he : t[i].1 = rip)
    (hn : ∀ j (hj : j < i), (t[j]'(by omega)).1 ≠ rip) :
    t.find? (fun e => e.1 == rip) = some t[i] := by
  induction t generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at he ⊢
      rw [List.find?_cons_of_pos (by simpa using he)]
    | succ i =>
      have h0 := hn 0 (by omega)
      simp only [List.getElem_cons_zero] at h0
      rw [List.find?_cons_of_neg (by simpa using h0)]
      simp only [List.getElem_cons_succ] at he ⊢
      exact ih i (by simpa using hi) he fun j hj => by
        have := hn (j + 1) (by omega)
        simpa using this

/-- The walk's result is the model's fix-up: for a table that is the
list `table`, walked over its whole length, a return of 0 is
`fixup = none` and a return of 1 is `fixup = some land`. -/
theorem walk_is_fixup (G : Store) (table : List (Nat × Nat)) (ht : TableIs G table)
    {c : Cpu} (hp : Post G c) (hn : c.l "n" = table.length) :
    (c.l "ret" = 0 ∧ Arch.Uaccess.fixup table (c.l "cr2") (c.l "rip") = none) ∨
    (c.l "ret" = 1 ∧ Arch.Uaccess.fixup table (c.l "cr2") (c.l "rip") = some (c.l "land")) := by
  have hT : Arch.Uaccess.USER_TOP = 140737488355328 := by decide
  rcases hp with ⟨hr, hcase⟩ | ⟨hlt, hr, hi, hs, hl, hb⟩
  · refine Or.inl ⟨hr, ?_⟩
    unfold Arch.Uaccess.fixup
    rcases hcase with hge | hnone
    · have hc2 : Arch.Uaccess.USER_TOP ≤ c.l "cr2" := by rw [hT]; exact hge
      simp only [hc2, ↓reduceIte]
    · split
      · rfl
      · rw [find_none table _ fun j hj => by
          have := hnone j (by omega)
          rw [(ht j hj).1] at this
          exact this]
        rfl
  · refine Or.inr ⟨hr, ?_⟩
    unfold Arch.Uaccess.fixup
    have hc2 : ¬ Arch.Uaccess.USER_TOP ≤ c.l "cr2" := by rw [hT]; omega
    simp only [hc2, ↓reduceIte]
    have hi' : c.l "i" < table.length := by omega
    rw [find_some table _ (c.l "i") hi' (by rw [← (ht _ hi').1]; exact hs) fun j hj => by
      have := hb j hj
      rw [(ht j (by omega)).1] at this
      exact this]
    simp only [Option.map_some]
    rw [hl, (ht _ hi').2]

/-- info: 'Arch.UaccessFixup.walk_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms walk_post
/-- info: 'Arch.UaccessFixup.walk_is_fixup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms walk_is_fixup

/-! ## Memory ordering -/

/-- The program stores to no shared word. -/
theorem prog_storeFree : storeFree prog = true := by decide

/-! ## The calls -/

def callTexts : Stmt → List String
  | .call t _ => [t]
  | .seq a b => callTexts a ++ callTexts b
  | .ite _ t e => callTexts t ++ callTexts e
  | .«while» _ b | .ghost b | .block b => callTexts b
  | _ => []

theorem calls_eq : callTexts fixupBody = [cr2Call, ripCall, countCall, landCall] := by decide

end Arch.UaccessFixup
