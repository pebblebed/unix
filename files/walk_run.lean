-- Copyright 2026 Pebblebed Management Company, LLC.
import files.walk_inst
import files.parent_inv
import files.mtabd_free

/-!
# files/walk_run.lean

The walk and the mount table's program in one run (PLAN.md, u1b3).

files/walk_inst.lean's theorem is of a walk beside an environment
that changes the mount records' words, with those words' history a
hypothesis (`Hist`). Here the environment is a program: some CPUs
(`Wk`) run files/walk.lean's, the rest files/mtabd.lean's (a mount,
an unmount, a crossing, its test's vnode traffic), over one memory,
in any interleaving (`IsRunC`).

* `run_hide`: as a walker sees it, a step of the mount table's
  program is the environment's step: it writes no word the walk's
  theorem reads but the records' two (`mt_keeps`, decided of that
  program). So a composed run is files/walk_env.lean's run.
* `InvC`, `invc_run`: the invariant of the composed run. The mount
  table's CPUs have files/mtabd_free.lean's `Inv0`, the table's
  invariant less the count's equation, with a walker's CPU seen as
  no CPU of that program (`mview`); a walker in a crossing has the
  lock's facts (`WL`: the owner word is its thread from the
  compare-and-swap that took it to the exchange that gives it up).
  A mounter's step is `Inv0_step`. A walker's step writes none of the
  words `Inv0` reads but the owner word, and that only as the lock
  allows: its compare-and-swap succeeds only on an owner word of
  zero, which no holder has, and its exchange is of a word that is
  its own, so no mounter is a holder then. The counts are the
  walker's to change as it will: `Inv0` does not read them.
* `run_histC`: the records' `covered` words through a composed run
  are files/mtabd_lin.lean's `Hist`.
* `walk_arrives_run`, `parent_arrives_run`: `walk_arrives_mounts` and
  `parent_arrives` of a composed run, with no hypothesis on the
  environment: it is the program.

* `held_still`, `cross_still`: while a walker is inside its section
  of the mount lock no step changes a record's word, so the words a
  crossing reads (the second look, the other word) are the record's
  at one instant, its release: files/mtabd_thm.lean's `up_sees` and
  `down_sees`, of the walk's own crossings.
* `climb_again_needs_mount`: the walk up through the mounts crosses
  a second time in one climb only if mount_add stored the vnode it
  climbed to as a root after the first crossing read it covered.

What is asked of the first state (`InvC`; `invc_start`): the mount
table's invariant of the mounting CPUs, in which a walker's CPU
stands for none of that program's, which has `current` name each
walker's thread, as boot leaves it and files/mtabd.lean's first
instruction writes it; and each walker outside its crossings (at
the walk's top, say).
-/

set_option warningAsError true
set_option maxRecDepth 100000

namespace Files.Walk
open Model Files.Naming Files.Path Files.Alone Files.Join Files.Mtab

variable {n : Nat}

/-! ## The run -/

/-- A run of walkers and of the mount table's program over one
memory: at each instant a CPU of `Wk` takes a step of files/walk.lean's
program, or another CPU one of files/mtabd.lean's. -/
def IsRunC (Wk : Fin n → Prop) (S : Nat → Sys n) : Prop :=
  ∀ t, ∃ i v, (Wk i ∧ S (t + 1) = step progL (S t) i v) ∨ (¬ Wk i ∧ S (t + 1) = step Mtabd.prog (S t) i v)

theorem sys_ext {a b : Sys n} (h1 : a.g = b.g) (h2 : a.cpu = b.cpu) (h3 : a.ctx = b.ctx) : a = b := by
  cases a; cases b; simp only at h1 h2 h3; subst h1 h2 h3; rfl

/-- A step commutes with any change to the other CPUs. -/
theorem step_view {prog : List Instr} (hpl : prog.all Instr.plain = true) (s : Sys n) (k : Fin n) (v : Nat)
    (f : Fin n → Cpu → Cpu) (hk : ∀ c, f k c = c) :
    ({ step prog s k v with cpu := fun j => f j ((step prog s k v).cpu j) } : Sys n) =
      step prog { s with cpu := fun j => f j (s.cpu j) } k v := by
  have hc : ({ s with cpu := fun j => f j (s.cpu j) } : Sys n).cpu k = s.cpu k := hk _
  cases hi : prog[(s.cpu k).pc]? with
  | none =>
    rw [step_none hi, step_none (s := { s with cpu := fun j => f j (s.cpu j) }) (by rw [hc]; exact hi)]
  | some ins =>
    have hp : ins.plain = true := List.all_eq_true.1 hpl ins (List.mem_of_getElem? hi)
    rw [step_plain hi hp, step_plain (s := { s with cpu := fun j => f j (s.cpu j) }) (by rw [hc]; exact hi) hp]
    refine sys_ext (by rw [hc]) ?_ rfl
    funext j
    by_cases hj : j = k
    · subst hj
      show f j (upd s.cpu j _ j) = upd _ j _ j
      rw [upd_same, upd_same, hk, hc]
    · show f j (upd s.cpu k _ j) = upd _ k _ j
      rw [upd_ne _ _ _ _ hj, upd_ne _ _ _ _ hj]

theorem plainL : progL.all Instr.plain = true :=
  List.all_eq_true.2 (fun ins hi => by
    have := List.all_eq_true.1 calm ins hi
    simp only [calmI, Bool.and_eq_true] at this; exact this.1.1)

/-! ## A mounter's step, as a walker sees it -/

/-- The run with the mount table's CPUs held as `c0` has them. -/
def hide (Wk : Fin n → Prop) [DecidablePred Wk] (c0 : Fin n → Cpu) (s : Sys n) : Sys n :=
  { s with cpu := fun i => if Wk i then s.cpu i else c0 i }

theorem hide_g (Wk : Fin n → Prop) [DecidablePred Wk] (c0 : Fin n → Cpu) (s : Sys n) : (hide Wk c0 s).g = s.g := rfl

theorem hide_cpu {Wk : Fin n → Prop} [DecidablePred Wk] (c0 : Fin n → Cpu) (s : Sys n) {k : Fin n} (hk : Wk k) :
    (hide Wk c0 s).cpu k = s.cpu k := by
  simp [hide, hk]

/-- The mount table's program writes no word the walk's theorem
reads but the records' two. -/
theorem mt_keeps : (List.range 239).all (fun p => ((Mtabd.prog[p]?).map (fun ins =>
    (F.ro ++ F.pr ++ F.jk).all (fun w => w == "mcov" || w == "mroot" || ins.keepsW w))).getD true) = true := by
  rw [Mtabd.prog_eq]; decide +kernel

theorem mt_keep {s : Sys n} {k : Fin n} {v : Nat} {w : String} (hw : w ∈ F.ro ++ F.pr ++ F.jk) (h1 : w ≠ "mcov")
    (h2 : w ≠ "mroot") : (step Mtabd.prog s k v).g w = s.g w := by
  funext x
  refine step_keepsW (fun ins hins => ?_) x
  have hlt : (s.cpu k).pc < 239 := by
    rcases Nat.lt_or_ge (s.cpu k).pc 239 with h | h
    · exact h
    · rw [List.getElem?_eq_none (by rw [Mtabd.prog_length]; exact h)] at hins; cases hins
  have ht := List.all_eq_true.1 mt_keeps _ (List.mem_range.2 hlt)
  simp only [hins, Option.map_some, Option.getD_some] at ht
  have := List.all_eq_true.1 ht w hw
  simpa [h1, h2] using this

/-- A composed run is a run of the walkers beside the environment. -/
theorem run_hide {Wk : Fin n → Prop} [DecidablePred Wk] {S : Nat → Sys n} (hr : IsRunC Wk S) (c0 : Fin n → Cpu) :
    IsRunE (fun t => hide Wk c0 (S t)) := fun t => by
  obtain ⟨i, v, ⟨hi, e⟩ | ⟨hi, e⟩⟩ := hr t
  · refine .inl ⟨i, v, ?_⟩
    show hide Wk c0 (S (t + 1)) = step progL (hide Wk c0 (S t)) i v
    rw [e]
    exact step_view plainL (S t) i v (fun j c => if Wk j then c else c0 j) (fun c => by simp [hi])
  · refine .inr ⟨?_, fun w hw h1 h2 => ?_⟩
    · show (fun j => if Wk j then (S (t + 1)).cpu j else c0 j) = fun j => if Wk j then (S t).cpu j else c0 j
      funext j
      by_cases hj : Wk j
      · have hne : j ≠ i := fun e' => hi (e' ▸ hj)
        simp only [hj, ↓reduceIte, e]
        exact step_cpu_ne hne
      · simp only [hj, ↓reduceIte]
    · show (S (t + 1)).g w = (S t).g w
      rw [e]; exact mt_keep hw h1 h2

/-! ## The lock, as a walker has it -/

/-- A walker's facts in its two crossings: the lock's index, its
thread, and that the owner word is its thread from the
compare-and-swap that took the lock to the exchange that gives it
up. -/
structure WL (g : Store) (c : Cpu) : Prop where
  l0 : (224 ≤ c.pc ∧ c.pc ≤ 240) ∨ (328 ≤ c.pc ∧ c.pc ≤ 344) → c.l "l" = 0
  me : (225 ≤ c.pc ∧ c.pc ≤ 231) ∨ (329 ≤ c.pc ∧ c.pc ≤ 335) → c.l "me" = c.id
  sf : (226 ≤ c.pc ∧ c.pc ≤ 231) ∨ (330 ≤ c.pc ∧ c.pc ≤ 335) → c.l "self" = c.id + 1
  hd : c.pc = 229 ∨ (232 ≤ c.pc ∧ c.pc ≤ 240) ∨ c.pc = 333 ∨ (336 ≤ c.pc ∧ c.pc ≤ 344) → g "owner" 0 = c.id + 1
  ht : c.pc = 228 ∨ c.pc = 332 → c.l "old" = 0 → g "owner" 0 = c.id + 1

theorem WL.frame {g g' : Store} {c : Cpu} (h : WL g c) (ho : g "owner" 0 = c.id + 1 → g' "owner" 0 = g "owner" 0) :
    WL g' c :=
  ⟨h.l0, h.me, h.sf, fun hp => by have := h.hd hp; rw [ho this]; exact this,
    fun hp hz => by have := h.ht hp hz; rw [ho this]; exact this⟩

abbrev Gl0 (p : Nat) : Prop := (224 ≤ p ∧ p ≤ 240) ∨ (328 ≤ p ∧ p ≤ 344)
abbrev Gme (p : Nat) : Prop := (225 ≤ p ∧ p ≤ 231) ∨ (329 ≤ p ∧ p ≤ 335)
abbrev Gsf (p : Nat) : Prop := (226 ≤ p ∧ p ≤ 231) ∨ (330 ≤ p ∧ p ≤ 335)
abbrev Ghd (p : Nat) : Prop := p = 229 ∨ (232 ≤ p ∧ p ≤ 240) ∨ p = 333 ∨ (336 ≤ p ∧ p ≤ 344)
abbrev Ght (p : Nat) : Prop := p = 228 ∨ p = 332

def casI : Instr := .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self")

/-- How each of a walker's facts comes to hold after an instruction
at `p` that goes to `q`: it held and the instruction leaves what it
reads, or the instruction is the one that makes it. -/
def LockP (p : Nat) (ins : Instr) (q : Nat) : Prop :=
  (Gl0 q → (Gl0 p ∧ lw ins ≠ some "l") ∨ ins = .assign "l" (.lit 0)) ∧
  (Gme q → (Gme p ∧ lw ins ≠ some "me") ∨ ins = .assign "me" .cpu) ∧
  (Gsf q → (Gsf p ∧ lw ins ≠ some "self") ∨ (ins = .load "self" (Ref.at "current" (.var "me")) ∧ Gme p)) ∧
  (Ghd q → (Ghd p ∧ ins.keepsW "owner" = true) ∨
    (Ght p ∧ q = p + 1 ∧ ∃ t, t ≠ p + 1 ∧ ins = .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) t)) ∧
  (Ght q → ins = casI ∧ Gl0 p ∧ Gsf p)

/-- The same, as a check. -/
def lockB (p : Nat) (ins : Instr) (q : Nat) : Bool :=
  (decide (Gl0 q → (Gl0 p ∧ lw ins ≠ some "l") ∨ ins = .assign "l" (.lit 0))) &&
  (decide (Gme q → (Gme p ∧ lw ins ≠ some "me") ∨ ins = .assign "me" .cpu)) &&
  (decide (Gsf q → (Gsf p ∧ lw ins ≠ some "self") ∨ (ins = .load "self" (Ref.at "current" (.var "me")) ∧ Gme p))) &&
  (decide (Ghd q → (Ghd p ∧ ins.keepsW "owner" = true) ∨
    (Ght p ∧ q = p + 1 ∧ (match ins with
      | .br cd t => decide (t ≠ p + 1) && decide (cd = .eq (.var "old") (.sym "THREAD_NONE" 0))
      | _ => false) = true))) &&
  (decide (Ght q → ins = casI ∧ Gl0 p ∧ Gsf p))

/-- The lock's loop is `while (1)`: its test goes one way. -/
def brTT : Instr → Bool
  | .br .tt _ => true
  | _ => false

theorem brTT_pc {ins : Instr} (h : brTT ins = true) (g : Store) (c : Cpu) (v : Nat) :
    (execInstr g c v ins).2.pc = c.pc + 1 := by
  cases ins with
  | br cd t =>
    cases cd with
    | tt => simp [execInstr, Cond.eval]
    | _ => cases h
  | _ => cases h

theorem lock_ok : (List.range 492).all (fun p =>
    ((progL[p]?).map (fun ins => (succs p ins).all (fun q => (brTT ins && q != p + 1) || lockB p ins q))).getD
      true) = true := by
  decide +kernel

theorem lockB_P {p : Nat} {ins : Instr} {q : Nat} (h : lockB p ins q = true) : LockP p ins q := by
  simp only [lockB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, fun hq => ?_, h5⟩
  rcases h4 hq with h | ⟨a, b, c⟩
  · exact .inl h
  · refine .inr ⟨a, b, ?_⟩
    cases ins <;> simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at c
    case br cd t => exact ⟨t, c.1, by rw [c.2]⟩

/-- A walker's own step keeps its lock facts. -/
theorem wl_self {s : Sys n} {j : Fin n} (v : Nat) (h : WL s.g (s.cpu j))
    (hcur : s.g "current" (s.cpu j).id = (s.cpu j).id + 1) :
    WL (step progL s j v).g ((step progL s j v).cpu j) := by
  cases hi : progL[(s.cpu j).pc]? with
  | none => rw [step_none hi]; exact h
  | some ins =>
    have hpl : ins.plain = true := List.all_eq_true.1 plainL ins (List.mem_of_getElem? hi)
    have hlen : progL.length = 492 := by decide
    have hlt : (s.cpu j).pc < 492 := by
      rcases Nat.lt_or_ge (s.cpu j).pc 492 with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none (by rw [hlen]; exact h')] at hi; cases hi
    have hf := List.all_eq_true.1 lock_ok _ (List.mem_range.2 hlt)
    simp only [hi, Option.map_some, Option.getD_some] at hf
    have hg : (step progL s j v).g = (execInstr s.g (s.cpu j) v ins).1 := step_g hi hpl
    have hc : (step progL s j v).cpu j = (execInstr s.g (s.cpu j) v ins).2 := step_cpu_self hi hpl
    have hF : LockP (s.cpu j).pc ins ((step progL s j v).cpu j).pc := by
      rw [hc]
      have := List.all_eq_true.1 hf _ (exec_pc (s.g) (s.cpu j) v ins)
      simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at this
      rcases this with ⟨hb, hne⟩ | hb
      · exact absurd (brTT_pc hb _ _ _) hne
      · exact lockB_P hb
    have hid : ((step progL s j v).cpu j).id = (s.cpu j).id := by rw [hc]; exact exec_id _ _ _ _
    obtain ⟨f1, f2, f3, f4, f5⟩ := hF
    refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq hz => ?_⟩
    · rcases f1 hq with ⟨hp, hk⟩ | rfl
      · rw [hc, exec_l _ _ _ _ "l" hk]; exact h.l0 hp
      · rw [hc]; rfl
    · rw [hid]
      rcases f2 hq with ⟨hp, hk⟩ | rfl
      · rw [hc, exec_l _ _ _ _ "me" hk]; exact h.me hp
      · rw [hc]; rfl
    · rw [hid]
      rcases f3 hq with ⟨hp, hk⟩ | ⟨rfl, hp⟩
      · rw [hc, exec_l _ _ _ _ "self" hk]; exact h.sf hp
      · rw [hc]
        show upd (s.cpu j).l "self" (s.g "current" ((s.cpu j).l "me")) "self" = (s.cpu j).id + 1
        rw [upd_same, h.me hp]; exact hcur
    · rw [hid]
      rcases f4 hq with ⟨hp, hk⟩ | ⟨hp, hq1, t, ht, rfl⟩
      · have : (step progL s j v).g "owner" 0 = s.g "owner" 0 :=
          step_keepsW (fun ins' hins' => by rw [hi] at hins'; cases hins'; exact hk) 0
        rw [this]; exact h.hd hp
      · rw [hg]
        show s.g "owner" 0 = (s.cpu j).id + 1
        refine h.ht hp ?_
        rw [hc] at hq1
        have hq2 : (if (Cond.eq (.var "old") (.sym "THREAD_NONE" 0)).eval (s.cpu j) then (s.cpu j).pc + 1 else t) =
            (s.cpu j).pc + 1 := hq1
        by_cases hcd : (Cond.eq (.var "old") (.sym "THREAD_NONE" 0)).eval (s.cpu j) = true
        · simpa [Cond.eval, Expr.eval] using hcd
        · simp only [hcd, Bool.false_eq_true, ↓reduceIte] at hq2; exact absurd hq2 ht
    · rw [hid]
      obtain ⟨rfl, hp1, hp2⟩ := f5 hq
      have hl0 := h.l0 hp1
      have hsf := h.sf hp2
      rw [hc] at hz
      have hz' : s.g "owner" ((s.cpu j).l "l") = 0 := by
        have : upd (s.cpu j).l "old" (s.g "owner" ((s.cpu j).l "l")) "old" = 0 := hz
        rwa [upd_same] at this
      rw [hg]
      show (if s.g "owner" ((s.cpu j).l "l") = 0 then
        s.g.set "owner" ((s.cpu j).l "l") ((s.cpu j).l "self") else s.g) "owner" 0 = (s.cpu j).id + 1
      rw [hz', hl0]
      simp [Store.set_def, hsf]

/-! ## Who writes the owner word -/

theorem i227 : progL[227]? = some casI := by decide
theorem i331 : progL[331]? = some casI := by decide
theorem i240 : progL[240]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by decide
theorem i344 : progL[344]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by decide

theorem own_tabL : (List.range 492).all (fun p => p == 227 || p == 331 || p == 240 || p == 344 ||
    ((progL[p]?).map (Instr.keepsW "owner")).getD true) = true := by decide +kernel

/-- A walker's step leaves an owner word that is neither free nor its
own thread: its compare-and-swap fails and it is not at its
exchange. -/
theorem owner_walk {s : Sys n} {j : Fin n} (v : Nat) (h : WL s.g (s.cpu j)) (h1 : s.g "owner" 0 ≠ 0)
    (h2 : s.g "owner" 0 ≠ (s.cpu j).id + 1) : (step progL s j v).g "owner" 0 = s.g "owner" 0 := by
  have cas : ∀ {p : Nat}, (s.cpu j).pc = p → progL[p]? = some casI → Gl0 p →
      (step progL s j v).g "owner" 0 = s.g "owner" 0 := fun hp hi hl => by
    rw [← hp] at hi hl
    rw [step_g hi rfl]
    show (if s.g "owner" ((s.cpu j).l "l") = 0 then
      s.g.set "owner" ((s.cpu j).l "l") ((s.cpu j).l "self") else s.g) "owner" 0 = s.g "owner" 0
    rw [h.l0 hl]; simp [h1]
  by_cases p1 : (s.cpu j).pc = 227
  · exact cas p1 i227 (by omega)
  by_cases p2 : (s.cpu j).pc = 331
  · exact cas p2 i331 (by omega)
  by_cases p3 : (s.cpu j).pc = 240
  · exact absurd (h.hd (by omega)) h2
  by_cases p4 : (s.cpu j).pc = 344
  · exact absurd (h.hd (by omega)) h2
  refine step_keepsW (fun ins hins => ?_) 0
  have hlen : progL.length = 492 := by decide
  have hlt : (s.cpu j).pc < 492 := by
    rcases Nat.lt_or_ge (s.cpu j).pc 492 with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none (by rw [hlen]; exact h')] at hins; cases hins
  have ht := List.all_eq_true.1 own_tabL _ (List.mem_range.2 hlt)
  simpa [p1, p2, p3, p4, hins] using ht

theorem own_tabM : (List.range 239).all (fun p => p == 57 || p == 93 || p == 136 || p == 192 || p == 70 ||
    p == 106 || p == 165 || p == 213 || ((Mtabd.prog[p]?).map (Instr.keepsW "owner")).getD true) = true := by
  rw [Mtabd.prog_eq]; decide +kernel

theorem mcasI (p : Nat) (hp : p = 57 ∨ p = 93 ∨ p = 136 ∨ p = 192) : Mtabd.prog[p]? = some casI := by
  rw [Mtabd.prog_eq]; rcases hp with rfl | rfl | rfl | rfl <;> rfl

/-- A mounter's step leaves an owner word that is neither free nor
its own thread. -/
theorem owner_mount {s : Sys n} {k : Fin n} (v : Nat) (h : Mtabd.CpuOK s.g (s.cpu k)) (h1 : s.g "owner" 0 ≠ 0)
    (h2 : s.g "owner" 0 ≠ (s.cpu k).id + 1) : (step Mtabd.prog s k v).g "owner" 0 = s.g "owner" 0 := by
  by_cases pc : (s.cpu k).pc = 57 ∨ (s.cpu k).pc = 93 ∨ (s.cpu k).pc = 136 ∨ (s.cpu k).pc = 192
  · have hi := mcasI _ pc
    rw [step_g hi rfl]
    show (if s.g "owner" ((s.cpu k).l "l") = 0 then
      s.g.set "owner" ((s.cpu k).l "l") ((s.cpu k).l "self") else s.g) "owner" 0 = s.g "owner" 0
    rw [h.lp (.inl (by unfold Mtabd.lpP; omega))]; simp [h1]
  by_cases px : (s.cpu k).pc = 70 ∨ (s.cpu k).pc = 106 ∨ (s.cpu k).pc = 165 ∨ (s.cpu k).pc = 213
  · have hh : Mtabd.heldP (s.cpu k).pc := by unfold Mtabd.heldP; omega
    have := h.holdsH hh
    rw [h.lp (.inr hh)] at this
    exact absurd this h2
  refine step_keepsW (fun ins hins => ?_) 0
  have hlt : (s.cpu k).pc < 239 := by
    rcases Nat.lt_or_ge (s.cpu k).pc 239 with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none (by rw [Mtabd.prog_length]; exact h')] at hins; cases hins
  have ht := List.all_eq_true.1 own_tabM _ (List.mem_range.2 hlt)
  simp only [Bool.or_eq_true, beq_iff_eq, hins, Option.map_some, Option.getD_some] at ht
  rcases ht with ((((((((e | e) | e) | e) | e) | e) | e) | e) | e)
  all_goals first | exact e | (exfalso; omega)

/-! ## The composed invariant -/

/-- A walker's CPU as the mount table's program has it: halted, past
its last instruction. -/
def idle (i : Fin n) : Cpu := ⟨239, i.val, fun _ => 0⟩

/-- The state as the mount table's invariant reads it. -/
def mview (Wk : Fin n → Prop) [DecidablePred Wk] (s : Sys n) : Sys n :=
  { s with cpu := fun i => if Wk i then idle i else s.cpu i }

theorem idle_ok {g : Store} {i : Fin n} (h : g "current" i.val = i.val + 1) : Mtabd.CpuOK g (idle i) := by
  constructor
  case cur => exact fun _ => h
  all_goals
    intro hp
    exfalso
    revert hp
    simp [idle, Mtabd.own, Mtabd.testP, Mtabd.heldP, Mtabd.meP, Mtabd.selfP, Mtabd.lpP]

theorem idle_not_own (i : Fin n) : ¬ Mtabd.own (idle i) := by simp [idle, Mtabd.own]

theorem idle_not_holding (i : Fin n) : ¬ Mtabd.holding (idle i) := by
  simp [idle, Mtabd.holding, Mtabd.testP, Mtabd.heldP]

/-- The invariant of a composed run: the table's invariant, the
counts apart, of the mount table's CPUs, and each walker's lock
facts. -/
structure InvC (Wk : Fin n → Prop) [DecidablePred Wk] (s : Sys n) : Prop where
  ids : ∀ i, (s.cpu i).id = i.val
  mt : Mtabd.Inv0 (mview Wk s)
  wl : ∀ i, Wk i → WL s.g (s.cpu i)

variable {Wk : Fin n → Prop} [DecidablePred Wk]

theorem InvC.cur {s : Sys n} (h : InvC Wk s) {i : Fin n} (hi : Wk i) : s.g "current" i.val = i.val + 1 := by
  have := (h.mt.cpu i).cur (c := (mview Wk s).cpu i) (by simp [mview, hi, idle])
  simpa [mview, hi, idle] using this

theorem InvC.ok {s : Sys n} (h : InvC Wk s) {k : Fin n} (hk : ¬ Wk k) : Mtabd.CpuOK s.g (s.cpu k) := by
  have := h.mt.cpu k
  simpa [mview, hk] using this

theorem step_ids {prog : List Instr} (hpl : prog.all Instr.plain = true) {s : Sys n} (k : Fin n) (v : Nat)
    (h : ∀ i, (s.cpu i).id = i.val) : ∀ i, ((step prog s k v).cpu i).id = i.val := fun i => by
  by_cases hik : i = k
  · subst hik
    cases hi : prog[(s.cpu i).pc]? with
    | none => rw [step_none hi]; exact h i
    | some ins =>
      rw [step_cpu_self hi (List.all_eq_true.1 hpl ins (List.mem_of_getElem? hi)), exec_id]; exact h i
  · rw [step_cpu_ne hik]; exact h i

/-- A holder's owner word: whose it is. -/
theorem held_m {s : Sys n} (h : InvC Wk s) {c : Fin n} (hc : ¬ Wk c) (hh : Mtabd.holding (s.cpu c)) :
    s.g "owner" 0 = c.val + 1 := by
  have ok := h.ok hc
  rcases hh with hp | ⟨hp, ho⟩
  · have := ok.holdsH hp
    rwa [ok.lp (.inr hp), h.ids] at this
  · have := ok.holdsT hp ho
    rwa [ok.lp (.inl (by unfold Mtabd.testP at hp; unfold Mtabd.lpP; omega)), h.ids] at this

/-- The six words of the table's invariant that no walker writes. -/
theorem wk_keeps : (List.range 492).all (fun p => ((progL[p]?).map (fun ins =>
    ["current", "vmnt", "mroot", "mcov", "vcovd", "mstate"].all (fun w => ins.keepsW w))).getD true) = true := by
  decide +kernel

theorem wk_keep {s : Sys n} {j : Fin n} {v : Nat} {w : String}
    (hw : w ∈ ["current", "vmnt", "mroot", "mcov", "vcovd", "mstate"]) (x : Nat) :
    (step progL s j v).g w x = s.g w x := by
  refine step_keepsW (fun ins hins => ?_) x
  have hlen : progL.length = 492 := by decide
  have hlt : (s.cpu j).pc < 492 := by
    rcases Nat.lt_or_ge (s.cpu j).pc 492 with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none (by rw [hlen]; exact h')] at hins; cases hins
  have ht := List.all_eq_true.1 wk_keeps _ (List.mem_range.2 hlt)
  simp only [hins, Option.map_some, Option.getD_some] at ht
  exact List.all_eq_true.1 ht w hw

/-- A walker at the walk's top is in neither crossing. -/
theorem wl_top {g : Store} {c : Cpu} (h : c.pc = 0) : WL g c :=
  ⟨fun hp => by omega, fun hp => by omega, fun hp => by omega, fun hp => by omega, fun hp => by omega⟩

/-- The composed invariant of a state in which every walker is at
the walk's top: the mount table's invariant, of the mounting CPUs,
is all of it. -/
theorem invc_start {s : Sys n} (hids : ∀ i, (s.cpu i).id = i.val) (hm : Mtabd.Inv0 (mview Wk s))
    (htop : ∀ i, Wk i → (s.cpu i).pc = 0) : InvC Wk s :=
  ⟨hids, hm, fun i hi => wl_top (htop i hi)⟩

/-- A walker's step keeps the composed invariant. -/
theorem invc_walk {s : Sys n} (h : InvC Wk s) {j : Fin n} (hj : Wk j) (v : Nat) : InvC Wk (step progL s j v) := by
  have hids := step_ids plainL j v h.ids
  -- the owner word, where another CPU holds the lock
  have hown : ∀ c : Fin n, c ≠ j → s.g "owner" 0 = c.val + 1 → (step progL s j v).g "owner" 0 = s.g "owner" 0 :=
    fun c hc e => owner_walk v (h.wl j hj) (by rw [e]; omega) (by
      rw [e, h.ids j]; exact fun e' => hc (Fin.ext (by omega)))
  have hcpu : (mview Wk (step progL s j v)).cpu = (mview Wk s).cpu := by
    funext i
    by_cases hi : Wk i
    · simp [mview, hi]
    · have hne : i ≠ j := fun e => hi (e ▸ hj)
      simp only [mview, hi, ↓reduceIte]
      exact step_cpu_ne hne
  refine ⟨hids, ?_, fun i hi => ?_⟩
  · have m := h.mt
    refine ⟨fun c => by rw [hcpu]; exact m.ids c, fun c => ?_, ?_, fun c c' => by rw [hcpu]; exact m.ox c c',
      fun mm h1 h2 => ?_⟩
    · rw [hcpu]
      refine (m.cpu c).frame (wk_keep (by simp) _) (fun hh => ?_) (fun i => wk_keep (by simp) i)
        (fun _ => ⟨fun i => wk_keep (by simp) i, fun i => wk_keep (by simp) i, fun i => wk_keep (by simp) i⟩)
        (fun _ => ⟨wk_keep (by simp) _, wk_keep (by simp) _, wk_keep (by simp) _⟩)
      -- a holder is a mounter, and the owner word is its own
      by_cases hc : Wk c
      · exact absurd (by simpa [mview, hc] using hh) (idle_not_holding c)
      · have hh' : Mtabd.holding (s.cpu c) := by simpa [mview, hc] using hh
        have ok := h.ok hc
        have hl : ((mview Wk s).cpu c).l "l" = 0 := by
          have e : (mview Wk s).cpu c = s.cpu c := by simp [mview, hc]
          rw [e]
          rcases hh' with hp | ⟨hp, _⟩
          · exact ok.lp (.inr hp)
          · exact ok.lp (.inl (by unfold Mtabd.testP at hp; unfold Mtabd.lpP; omega))
        rw [hl]
        exact hown c (fun e => hc (e ▸ hj)) (held_m h hc hh')
    · exact m.tab.frame (fun i => wk_keep (by simp) i) (fun i => wk_keep (by simp) i)
        (fun i => wk_keep (by simp) i) (fun i => wk_keep (by simp) i) (fun i => wk_keep (by simp) i)
    · rw [hcpu]
      have h1' : (step progL s j v).g "mstate" mm ≠ 0 := h1
      have h2' : (step progL s j v).g "mroot" mm = 0 := h2
      rw [wk_keep (by simp) mm] at h1' h2'
      exact m.leak mm h1' h2'
  · by_cases hij : i = j
    · subst hij
      exact wl_self v (h.wl i hi) (by rw [h.ids i]; exact h.cur hi)
    · rw [step_cpu_ne hij]
      exact (h.wl i hi).frame (fun e => hown i hij (by rw [e, h.ids i]))

theorem mview_step {s : Sys n} {k : Fin n} (hk : ¬ Wk k) (v : Nat) :
    mview Wk (step Mtabd.prog s k v) = step Mtabd.prog (mview Wk s) k v :=
  step_view Mtabd.plain_tab s k v (fun i c => if Wk i then idle i else c) (fun c => by simp [hk])

/-- A mounter's step keeps the composed invariant. -/
theorem invc_mount {s : Sys n} (h : InvC Wk s) {k : Fin n} (hk : ¬ Wk k) (v : Nat) :
    InvC Wk (step Mtabd.prog s k v) := by
  refine ⟨step_ids Mtabd.plain_tab k v h.ids, ?_, fun i hi => ?_⟩
  · rw [mview_step hk]; exact Mtabd.Inv0_step _ k v h.mt
  · have hne : i ≠ k := fun e => hk (e ▸ hi)
    rw [step_cpu_ne hne]
    exact (h.wl i hi).frame (fun e => owner_mount v (h.ok hk) (by rw [e]; omega) (by
      rw [e, h.ids i, h.ids k]; exact fun e' => hne (Fin.ext (by omega))))

/-- The invariant at every instant of a composed run. -/
theorem invc_run {S : Nat → Sys n} (hr : IsRunC Wk S) (h0 : InvC Wk (S 0)) : ∀ t, InvC Wk (S t)
  | 0 => h0
  | t + 1 => by
    obtain ⟨i, v, ⟨hi, e⟩ | ⟨hi, e⟩⟩ := hr t
    · rw [e]; exact invc_walk (invc_run hr h0 t) hi v
    · rw [e]; exact invc_mount (invc_run hr h0 t) hi v

/-- **The records' `covered` words through a composed run are a
history**: at each instant at most one record covers a vnode, and a
step changes at most one record's word, from NULL or to NULL. -/
theorem run_histC {S : Nat → Sys n} (hr : IsRunC Wk S) (h0 : InvC Wk (S 0)) :
    Mtabd.Hist (fun t m => (S t).g "mcov" m) where
  uq := fun t m1 m2 he hm => (invc_run hr h0 t).mt.tab.uq m1 m2 he hm
  one := fun t => by
    obtain ⟨i, v, ⟨hi, e⟩ | ⟨hi, e⟩⟩ := hr t
    · refine ⟨0, fun m' _ => ?_, .inl ?_⟩ <;> simp only [e] <;> exact wk_keep (by simp) _
    · have := Mtabd.mcov_step0 (invc_run hr h0 t).mt i v
      rw [← mview_step hi] at this
      simp only [e]
      exact this

/-! ## A crossing is of one table -/

/-- A step of a composed run taken while a walker is inside a
section of the mount lock (from the test that found its
compare-and-swap won to its exchange) changes no record's word: no
walker writes one, and a mounter writes one only inside a section,
which it is not in. -/
theorem held_still {s : Sys n} (h : InvC Wk s) {i : Fin n} (hi : Wk i) (hh : Ghd (s.cpu i).pc) :
    (∀ j v, Wk j → (step progL s j v).g "mroot" = s.g "mroot" ∧ (step progL s j v).g "mcov" = s.g "mcov") ∧
    (∀ k v, ¬ Wk k → (step Mtabd.prog s k v).g "mroot" = s.g "mroot" ∧
      (step Mtabd.prog s k v).g "mcov" = s.g "mcov") := by
  refine ⟨fun j v _ => ⟨funext fun x => wk_keep (by simp) x, funext fun x => wk_keep (by simp) x⟩,
    fun k v hk => Mtabd.unheld_keeps k v (fun hp => ?_)⟩
  have e1 := (h.wl i hi).hd hh
  have e2 := held_m h hk (.inl hp)
  rw [h.ids i] at e1
  exact hk (by
    have : k = i := Fin.ext (by omega)
    exact this ▸ hi)

/-- **The words a crossing reads are one table's.** While a walker
stays inside its section of the mount lock, from `a` to `b`, the
records' two words are as they were at `a`: the second look, the
load of the other word and the release are of one table, the table
at the release. -/
theorem cross_still {S : Nat → Sys n} (hr : IsRunC Wk S) (hI : InvC Wk (S 0)) {i : Fin n} (hi : Wk i) (a : Nat) :
    ∀ d, (∀ u, a ≤ u → u < a + d → Ghd ((S u).cpu i).pc) →
      (S (a + d)).g "mroot" = (S a).g "mroot" ∧ (S (a + d)).g "mcov" = (S a).g "mcov"
  | 0, _ => ⟨rfl, rfl⟩
  | d + 1, hin => by
    obtain ⟨e1, e2⟩ := cross_still hr hI hi a d (fun u h1 h2 => hin u h1 (by omega))
    have hs := held_still (invc_run hr hI (a + d)) hi (hin (a + d) (by omega) (by omega))
    obtain ⟨j, v, ⟨hj, e⟩ | ⟨hj, e⟩⟩ := hr (a + d)
    · have := hs.1 j v hj
      rw [← e] at this
      exact ⟨this.1.trans e1, this.2.trans e2⟩
    · have := hs.2 j v hj
      rw [← e] at this
      exact ⟨this.1.trans e1, this.2.trans e2⟩

/-! ## The climb beside mounts -/

theorem first_eq {f : Nat → Nat} {d a : Nat} : ∀ k, f a ≠ d → f (a + k) = d →
    ∃ t, a ≤ t ∧ t < a + k ∧ f t ≠ d ∧ f (t + 1) = d
  | 0, h1, h2 => absurd h2 h1
  | k + 1, h1, h2 => by
    by_cases h : f (a + k) = d
    · obtain ⟨t, t1, t2, t3, t4⟩ := first_eq k h1 h
      exact ⟨t, t1, by omega, t3, t4⟩
    · exact ⟨a + k, by omega, by omega, h, h2⟩

/-- **A walk climbs through a second mount only if a mount landed
under it.** In a composed run, a vnode `d` that a record covers at
instant `a` (what a crossing up answered) is no record's root then;
if it is a record's root at a later instant `b` (what the next pass
of the climb needs to cross again), a step between is mount_add's
store of that root: a mount of `d` landed between the two. With no
such step the climb crosses once: its second `mount_rooted_at` or its
second look answers NULL. -/
theorem climb_again_needs_mount {S : Nat → Sys n} (hr : IsRunC Wk S) (hI : InvC Wk (S 0)) {a b m1 m2 d : Nat}
    (hab : a ≤ b) (hd : d ≠ 0) (hc : (S a).g "mcov" m1 = d) (hroot : (S b).g "mroot" m2 = d) :
    ∃ t i v, a ≤ t ∧ t < b ∧ ¬ Wk i ∧ ((S t).cpu i).pc = 162 ∧ S (t + 1) = step Mtabd.prog (S t) i v ∧
      (S (t + 1)).g "mroot" m2 = d := by
  have hflat : (S a).g "mroot" m2 ≠ d := by
    have := (invc_run hr hI a).mt.tab.flat m1 m2 (by show (S a).g "mcov" m1 ≠ 0; rw [hc]; exact hd)
    rw [← hc]; exact this
  obtain ⟨t, t1, t2, t3, t4⟩ := first_eq (f := fun u => (S u).g "mroot" m2) (b - a) hflat
    (by show (S (a + (b - a))).g "mroot" m2 = d; rw [show a + (b - a) = b by omega]; exact hroot)
  obtain ⟨i, v, ⟨hi, e⟩ | ⟨hi, e⟩⟩ := hr t
  · exfalso
    have : (S (t + 1)).g "mroot" m2 = (S t).g "mroot" m2 := by rw [e]; exact wk_keep (by simp) m2
    exact t3 (this ▸ t4)
  · refine ⟨t, i, v, t1, by omega, hi, ?_, e, t4⟩
    have t4' : (step Mtabd.prog (S t) i v).g "mroot" m2 = d := by rw [← e]; exact t4
    exact Mtabd.mroot_step i v hd t3 t4'

/-! ## The walk's theorems, of a composed run -/

theorem reading_hide (c0 : Fin n → Cpu) (s s' : Sys n) {k : Fin n} (hk : Wk k) :
    reading (hide Wk c0 s) (hide Wk c0 s') k = reading s s' k := by
  unfold reading
  rw [hide_cpu c0 s hk, hide_cpu c0 s' hk, hide_g]

theorem at_hide (c0 : Fin n → Cpu) (S : Nat → Sys n) {k : Fin n} (hk : Wk k) (tab : List Nat) (t t' : Nat)
    (r : Rd) : At (fun u => hide Wk c0 (S u)) k tab t t' r ↔ At S k tab t t' r := by
  cases r <;> simp only [At, Ins, hide_cpu c0 _ hk, hide_g]

theorem hide_self (s : Sys n) : hide Wk s.cpu s = s :=
  sys_ext rfl (by funext i; simp [hide]) rfl

/-- **vnode.c's walk beside the mount table's program.** A CPU of
`Wk` that starts at the walk's top, in a run in which the CPUs of
`Wk` run files/walk.lean's program and the others files/mtabd.lean's,
from a state the composed invariant holds of: for every world that
satisfies `Boot` and agrees, for each reading the walk makes before
`T`, with the table as it was at the reading's instants, if the walk
has ended at `T` its `r` and `w` are `walkP`'s answer in that world.
`walk_arrives_mounts` with its environment a program and its `Hist`
proved. -/
theorem walk_arrives_run (kids : Nat → List Nat) (tab : List Nat) (lt : Nat → List Nat) (ra cv : Nat → Nat)
    (g0 : Store) (S : Nat → Sys n) (k : Fin n) (text : List Nat) (T : Nat)
    (hr : IsRunC Wk S) (hk : Wk k) (hI : InvC Wk (S 0))
    (htab : Chain (S 0).g ((S 0).g "mounts" 0) tab)
    (hg0 : ∀ w, w ≠ "mcov" → w ≠ "mroot" → g0 w = (S 0).g w)
    (hpc : ((S 0).cpu k).pc = 0)
    (hwl : ((S 0).cpu k).l "want_last" ≠ 0)
    (hS : Str (S 0).g (((S 0).cpu k).l "path") text)
    (hl0 : (S 0).g "islnk" 0 = 0)
    (hlt : ∀ v, (S 0).g "islnk" v ≠ 0 → Str (S 0).g ((S 0).g "vlink" v) (lt v))
    (hX : ∀ j, j ≠ k → ((S 0).cpu j).l "ws" ≠ ((S 0).cpu k).l "ws")
    (htree : ∀ d, Ifs.Sib (S 0).g ((S 0).g "ichild" d) (kids d))
    (hB : Boot (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root"))
    (hag : ∀ t, t < T → ∀ r, reading (S t) (S (t + 1)) k = some r → ∀ t', At S k tab t t' r →
      (envW g0 kids lt ra cv).Agrees (S t').g tab r)
    (hend : ((S T).cpu k).pc = 492) :
    Arrived (walkP (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root") (((S 0).cpu k).l "start")
      (decide (((S 0).cpu k).l "follow" ≠ 0)) text) ((S T).cpu k).l := by
  have e0 : hide Wk (S 0).cpu (S 0) = S 0 := hide_self _
  have key := walk_arrives_mounts kids tab lt ra cv g0 (fun t => hide Wk (S 0).cpu (S t)) k text T
    (run_hide hr _) (run_histC (S := S) hr hI) (by simp only [e0]; exact htab) (by simp only [e0]; exact hg0)
    (by simp only [e0]; exact hpc) (by simp only [e0]; exact hwl) (by simp only [e0]; exact hS)
    (by simp only [e0]; exact hl0) (by simp only [e0]; exact hlt) (by simp only [e0]; exact hX)
    (by simp only [e0]; exact htree) (by simp only [e0]; exact hB)
    (fun t ht r hrd t' hat => hag t ht r (by rw [← reading_hide (S 0).cpu _ _ hk]; exact hrd) t'
      ((at_hide (S 0).cpu S hk tab t t' r).1 hat))
    (by show ((hide Wk (S 0).cpu (S T)).cpu k).pc = 492; rw [hide_cpu _ _ hk]; exact hend)
  simp only [e0] at key
  rw [hide_cpu _ _ hk] at key
  exact key

/-- **The walk to the parent beside the mount table's program**:
`parent_arrives` of a composed run. -/
theorem parent_arrives_run (kids : Nat → List Nat) (tab : List Nat) (lt : Nat → List Nat) (ra cv : Nat → Nat)
    (g0 : Store) (S : Nat → Sys n) (k : Fin n) (text : List Nat) (T : Nat)
    (hr : IsRunC Wk S) (hk : Wk k) (hI : InvC Wk (S 0))
    (htab : Chain (S 0).g ((S 0).g "mounts" 0) tab)
    (hg0 : ∀ w, w ≠ "mcov" → w ≠ "mroot" → g0 w = (S 0).g w)
    (hpc : ((S 0).cpu k).pc = 0)
    (hwl : ((S 0).cpu k).l "want_last" = 0)
    (hnm : ((S 0).cpu k).l "nmout" ≠ 0)
    (hS : Str (S 0).g (((S 0).cpu k).l "path") text)
    (hl0 : (S 0).g "islnk" 0 = 0)
    (hlt : ∀ v, (S 0).g "islnk" v ≠ 0 → Str (S 0).g ((S 0).g "vlink" v) (lt v))
    (hX : ∀ j, j ≠ k → ((S 0).cpu j).l "ws" ≠ ((S 0).cpu k).l "ws")
    (hNL : ∀ j, j ≠ k → ((S 0).cpu j).l "nmout" ≠ ((S 0).cpu k).l "nmout" ∧
      ((S 0).cpu j).l "nlout" ≠ ((S 0).cpu k).l "nlout")
    (htree : ∀ d, Ifs.Sib (S 0).g ((S 0).g "ichild" d) (kids d))
    (hB : Boot (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root"))
    (hag : ∀ t, t < T → ∀ r, reading (S t) (S (t + 1)) k = some r → ∀ t', At S k tab t t' r →
      (envW g0 kids lt ra cv).Agrees (S t').g tab r)
    (hend : ((S T).cpu k).pc = 492) :
    ∃ A, ParentOf (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root") (((S 0).cpu k).l "start") text A ∧
      ParentArrived A text (S T).g ((S T).cpu k).l := by
  have e0 : hide Wk (S 0).cpu (S 0) = S 0 := hide_self _
  have key := parent_arrives kids tab lt ra cv g0 (fun t => hide Wk (S 0).cpu (S t)) k text T
    (run_hide hr _) (run_histC (S := S) hr hI) (by simp only [e0]; exact htab) (by simp only [e0]; exact hg0)
    (by simp only [e0]; exact hpc) (by simp only [e0]; exact hwl) (by simp only [e0]; exact hnm)
    (by simp only [e0]; exact hS) (by simp only [e0]; exact hl0) (by simp only [e0]; exact hlt)
    (by simp only [e0]; exact hX) (by simp only [e0]; exact hNL) (by simp only [e0]; exact htree)
    (by simp only [e0]; exact hB)
    (fun t ht r hrd t' hat => hag t ht r (by rw [← reading_hide (S 0).cpu _ _ hk]; exact hrd) t'
      ((at_hide (S 0).cpu S hk tab t t' r).1 hat))
    (by show ((hide Wk (S 0).cpu (S T)).cpu k).pc = 492; rw [hide_cpu _ _ hk]; exact hend)
  simp only [e0] at key
  rw [hide_cpu _ _ hk] at key
  exact key

/-- info: 'Files.Walk.walk_arrives_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms walk_arrives_run
/-- info: 'Files.Walk.parent_arrives_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms parent_arrives_run

end Files.Walk
