-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_li

/-!
# scheduler/whole4_lw.lean

The loop's own words, with lenders beside it (Linear PEB-1171): a
CPU's per-CPU words `current`, `prev`, `next` and `idle` are written
by that CPU alone, and the locals that cache them hold what the
words hold, in every state the joined system reaches
(scheduler/whole4_la.lean). Nothing here is about the run queues.

## Why

The relation planned for PEB-1171 seats a CPU of
scheduler/runqueue3.lean's program for the thread a CPU of the loop
holds. Which thread that is, the loop keeps in a per-CPU word
(`current[me]`; across the switch, `prev[me]` and `next[me]`) and
reads into a local (`cur`; after the switch `p` and `n`), and the
loop's text then names the local. A thread migrates: after the
switch at 216 the locals are those of the incoming thread, saved
on whatever CPU it last ran, and the loop reloads `me`, `p`, `n`
and `idl` (221 to 225) before it uses them. So each fact below
holds from the pc after its load to the next switch:

    me     `me` is the CPU's number: 1 to 5, 18 to 216, 222 to 283
    self   at boot, 2 to 5, `self` is the number plus one
    idle   `idle[k]` is `k + 1` once CPU `k` has passed pc 5
    cur    20 to 216, `cur` is `current[k]`
    idl    21 to 216 and 226 to 283, `idl` is `k + 1`
    p      223 to 282, `p` is `prev[k]`
    n      225 to 282, `n` is `next[k]`

(283 is reached also from 210, by a pass that did not switch, with
`p` and `n` whatever an earlier pass left.)

## What it rests on

Three decided tables of the two listings. Of the loop's
(`own_tbl`): off fifteen pcs taken one by one, an instruction is
plain, enters no range from outside it, assigns no local whose
range it is in, and writes no word a local in range caches. Of the
loop's again (`wr_tbl`): every write to one of the four arrays is at
index `me`, at a pc where `me` is the CPU's number, so no CPU writes
another's word. Of runqueue3's (`lender_own`): no instruction on the
lender's path writes any of the four.

`own_jreach` is of every reachable state of the joined system. It
uses that the loop's CPUs are numbered by their index
(`IdsOK`, scheduler/whole4_li.lean) and that saved contexts resume
at the entry or are the initial one (`SavedAt`); a context that
resumed at pc 0 would run the boot again, and the statement is true
of that too.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Scheduler.Whole4
open Model

variable {n m : Nat}

/-! ## The ranges -/

def meR (p : Nat) : Bool := (1 ≤ p && p ≤ 5) || (18 ≤ p && p ≤ 216) || (222 ≤ p && p ≤ 283)
def selfR (p : Nat) : Bool := 2 ≤ p && p ≤ 5
def curR (p : Nat) : Bool := 20 ≤ p && p ≤ 216
def idlR (p : Nat) : Bool := (21 ≤ p && p ≤ 216) || (226 ≤ p && p ≤ 283)
def pR (p : Nat) : Bool := 223 ≤ p && p ≤ 282
def nR (p : Nat) : Bool := 225 ≤ p && p ≤ 282

/-- What one CPU's locals hold of its own words. -/
structure OwnCpu (g : Store) (c : Cpu) : Prop where
  me   : meR c.pc = true → c.l "me" = c.id
  self : selfR c.pc = true → c.l "self" = c.id + 1
  idle : g "idle" c.id = c.id + 1 ∨ (g "idle" c.id = 0 ∧ c.pc ≤ 5)
  cur  : curR c.pc = true → c.l "cur" = g "current" c.id
  idl  : idlR c.pc = true → c.l "idl" = c.id + 1
  p    : pR c.pc = true → c.l "p" = g "prev" c.id
  n    : nR c.pc = true → c.l "n" = g "next" c.id

def OwnWords (s : Sys n) : Prop := ∀ k, OwnCpu s.g (s.cpu k)

/-- It reads four words of the store, at the CPU's number. -/
theorem OwnCpu.of_g {g g' : Store} {c : Cpu} (h : OwnCpu g c)
    (e1 : g' "idle" c.id = g "idle" c.id) (e2 : g' "current" c.id = g "current" c.id)
    (e3 : g' "prev" c.id = g "prev" c.id) (e4 : g' "next" c.id = g "next" c.id) : OwnCpu g' c :=
  ⟨h.me, h.self, by rw [e1]; exact h.idle, fun hr => by rw [e2]; exact h.cur hr, h.idl,
   fun hr => by rw [e3]; exact h.p hr, fun hr => by rw [e4]; exact h.n hr⟩

/-! ## The tables -/

private def ownEdge : List Nat := [0, 1, 2, 3, 4, 5, 17, 19, 20, 28, 216, 221, 222, 224, 225]

private def ownChk (p : Nat) (i : Instr) : Bool :=
  i.plain &&
  (i.succs p).all (fun q =>
    (!meR q || (meR p && i.def? != some "me")) &&
    (!selfR q || (selfR p && i.def? != some "self")) &&
    (!curR q || (curR p && i.def? != some "cur" && i.keepsW "current")) &&
    (!idlR q || (idlR p && i.def? != some "idl")) &&
    (!pR q || (pR p && i.def? != some "p" && i.keepsW "prev")) &&
    (!nR q || (nR p && i.def? != some "n" && i.keepsW "next"))) &&
  i.keepsW "idle" && decide (6 ≤ p)

private theorem own_tbl : allPcs prog 284 ownEdge.contains ownChk = true := by decide +kernel

/-- The four arrays. -/
def ownW (w : String) : Bool := w == "current" || w == "prev" || w == "next" || w == "idle"

private def wrChk (p : Nat) (i : Instr) : Bool :=
  match i.wref? with
  | some r => !ownW r.name || (decide (r = Ref.at r.name (.var "me")) && meR p)
  | none => true

private theorem wr_tbl : allPcs prog 284 (fun _ => false) wrChk = true := by decide +kernel

/-- No instruction on the lender's path writes one of the four. -/
theorem lender_own :
    allPcs RunQueue3.prog 150 (fun p => !lenderPc p)
      (fun _ i => i.keepsW "current" && i.keepsW "prev" && i.keepsW "next" && i.keepsW "idle") =
      true := by decide +kernel

/-! ## A CPU writes its own words only -/

theorem own_frame {s : Sys n} (ids : IdsOK s) (h : OwnWords s) (j : Fin n) (v : Nat) {w : String}
    (hw : ownW w = true) {x : Nat} (hx : x ≠ j.val) : (step prog s j v).g w x = s.g w x := by
  by_cases bound : (s.cpu j).pc < 284
  · obtain ⟨i, hi, chk⟩ := allPcs_get wr_tbl bound rfl
    refine step_g_frame prog s j v hi fun r hr ⟨e1, e2⟩ => ?_
    simp only [wrChk, hr, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
      decide_eq_true_eq] at chk
    rcases chk with chk | ⟨er, hm⟩
    · rw [← e1, hw] at chk; cases chk
    · rw [er] at e2
      simp only [Ref.eval_at, Expr.eval] at e2
      rw [(h j).me hm, ids j] at e2
      exact hx e2
  · have endPC : prog[(s.cpu j).pc]? = none :=
      List.getElem?_eq_none (by rw [prog_length]; omega)
    rw [step_none endPC]

/-! ## The step -/

private theorem own_self {s : Sys n} (h : OwnWords s) (hs : SavedAt s) (k : Fin n) (v : Nat) :
    OwnCpu (step prog s k v).g ((step prog s k v).cpu k) := by
  have hk := h k
  by_cases bound : (s.cpu k).pc < 284
  · by_cases h216 : (s.cpu k).pc = 216
    · have hsw : prog[(s.cpu k).pc]? = some (.switch (.var "cur") (.var "next")) := by
        rw [h216]; exact entry_is.1
      have hpc : ((step prog s k v).cpu k).pc = 0 ∨ ((step prog s k v).cpu k).pc = ENTRY := by
        have := savedAt_step hs k v ((s.cpu k).l "next")
        simpa [step, hsw, Expr.eval] using this
      have hg : (step prog s k v).g = s.g := by simp only [step, hsw]
      have hid : ((step prog s k v).cpu k).id = (s.cpu k).id := by
        simp [step, hsw]
      have hl : s.g "idle" (s.cpu k).id = (s.cpu k).id + 1 := by
        rcases hk.idle with e | ⟨_, e⟩
        · exact e
        · omega
      refine ⟨fun hr => ?_, fun hr => ?_, ?_, fun hr => ?_, fun hr => ?_, fun hr => ?_,
        fun hr => ?_⟩
      case refine_3 => rw [hg, hid]; exact Or.inl hl
      all_goals
        rcases hpc with e | e <;> rw [e] at hr <;>
          simp [meR, selfR, curR, idlR, pR, nR, ENTRY] at hr
    by_cases ex : ownEdge.contains (s.cpu k).pc = true
    · simp only [ownEdge, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at ex
      have hme : meR (s.cpu k).pc = true → (s.cpu k).l "me" = (s.cpu k).id := hk.me
      have hself : selfR (s.cpu k).pc = true → (s.cpu k).l "self" = (s.cpu k).id + 1 := hk.self
      have hidle := hk.idle
      have hcur : curR (s.cpu k).pc = true → (s.cpu k).l "cur" = s.g "current" (s.cpu k).id := hk.cur
      have hidl : idlR (s.cpu k).pc = true → (s.cpu k).l "idl" = (s.cpu k).id + 1 := hk.idl
      have hp' : pR (s.cpu k).pc = true → (s.cpu k).l "p" = s.g "prev" (s.cpu k).id := hk.p
      have hn : nR (s.cpu k).pc = true → (s.cpu k).l "n" = s.g "next" (s.cpu k).id := hk.n
      rcases ex with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
      all_goals first
        | exact absurd hp h216
        | (rw [hp] at hme hself hcur hidl hp' hn hidle
           simp only [meR, selfR, curR, idlR, pR, nR, Bool.or_eq_true, Bool.and_eq_true,
             decide_eq_true_eq] at hme hself hcur hidl hp' hn
           step_simp hp prog_eq with [progL]
           constructor <;>
             simp_all [meR, selfR, curR, idlR, pR, nR] <;> omega)
    · obtain ⟨i, hi, chk⟩ := allPcs_get own_tbl bound (by simpa using ex)
      simp only [ownChk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at chk
      obtain ⟨⟨⟨pl, hall⟩, hidleK⟩, h6⟩ := chk
      have hq := hall _ (step_pc_succs (v := v) hi pl)
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hq
      obtain ⟨⟨⟨⟨⟨qme, qself⟩, qcur⟩, qidl⟩, qp⟩, qn⟩ := hq
      have hid : ((step prog s k v).cpu k).id = (s.cpu k).id := by rw [step_cpu hi pl, exec_id]
      have hl : ∀ y, i.def? ≠ some y →
          ((step prog s k v).cpu k).l y = (s.cpu k).l y := fun y hy =>
        step_keeps_local prog s k v hi (fun a b e => by subst e; simp [Instr.plain] at pl) hy
      have hg : ∀ w, i.keepsW w = true → ∀ x, (step prog s k v).g w x = s.g w x := fun w hw x =>
        step_keepsW (fun ins h' => by rw [hi] at h'; cases h'; exact hw) x
      refine ⟨fun hr => ?_, fun hr => ?_, ?_, fun hr => ?_, fun hr => ?_, fun hr => ?_,
        fun hr => ?_⟩
      · rcases qme with e | ⟨e1, e2⟩
        · rw [e] at hr; cases hr
        · rw [hl _ e2, hid]; exact hk.me e1
      · rcases qself with e | ⟨e1, e2⟩
        · rw [e] at hr; cases hr
        · rw [hl _ e2, hid]; exact hk.self e1
      · rw [hid, hg _ hidleK]
        rcases hk.idle with e | ⟨_, e⟩
        · exact Or.inl e
        · omega
      · rcases qcur with e | ⟨⟨e1, e2⟩, e3⟩
        · rw [e] at hr; cases hr
        · rw [hl _ e2, hid, hg _ e3]; exact hk.cur e1
      · rcases qidl with e | ⟨e1, e2⟩
        · rw [e] at hr; cases hr
        · rw [hl _ e2, hid]; exact hk.idl e1
      · rcases qp with e | ⟨⟨e1, e2⟩, e3⟩
        · rw [e] at hr; cases hr
        · rw [hl _ e2, hid, hg _ e3]; exact hk.p e1
      · rcases qn with e | ⟨⟨e1, e2⟩, e3⟩
        · rw [e] at hr; cases hr
        · rw [hl _ e2, hid, hg _ e3]; exact hk.n e1
  · have endPC : prog[(s.cpu k).pc]? = none :=
      List.getElem?_eq_none (by rw [prog_length]; omega)
    rw [step_none endPC]; exact hk

/-- **A step of the loop keeps it.** -/
theorem ownWords_step {s : Sys n} (ids : IdsOK s) (h : OwnWords s) (hs : SavedAt s) (k : Fin n)
    (v : Nat) : OwnWords (step prog s k v) := by
  intro j
  by_cases hj : j = k
  · subst hj; exact own_self h hs j v
  · rw [step_cpu_other prog s k j v hj]
    have ne : (s.cpu j).id ≠ k.val := by
      rw [ids j]; exact fun e => hj (Fin.ext e)
    exact (h j).of_g (own_frame ids h k v rfl ne) (own_frame ids h k v rfl ne)
      (own_frame ids h k v rfl ne) (own_frame ids h k v rfl ne)

/-- **A lender's step keeps it**: it writes none of the four. -/
theorem ownWords_lstep {x : Joint n m} (h : OwnWords x.p) (j : Fin m) (v : Nat)
    (hl : LPath (x.ag j)) : OwnWords (lstep x j v).p := by
  obtain ⟨i, hi, chk⟩ := allPcs_get lender_own (lpath_pc hl).2 (by simp [(lpath_pc hl).1])
  simp only [Bool.and_eq_true] at chk
  have keep : ∀ w, i.keepsW w = true → ∀ y, (lstep x j v).p.g w y = x.p.g w y := fun w hw y =>
    step_keepsW (s := x.sa) (fun ins h' => by
      have h'' : RunQueue3.prog[(x.ag j).pc]? = some ins := h'
      rw [hi] at h''; cases h''; exact hw) y
  intro k
  exact (h k).of_g (keep _ chk.2 _) (keep _ chk.1.1.1 _) (keep _ chk.1.1.2 _) (keep _ chk.1.2 _)

/-- **Of every state the joined system reaches.** -/
theorem own_jreach {x : Joint n m} (h : JReach x) : OwnWords x.p := by
  induction h with
  | init =>
    intro k
    constructor <;> first
      | exact Or.inr ⟨rfl, Nat.zero_le _⟩
      | (intro hr; simp [jinit, init, meR, selfR, curR, idlR, pR, nR] at hr)
  | step hr hs ih =>
    obtain ⟨ids, _, saved⟩ := boot_jreach hr
    cases hs with
    | prog k v => exact ownWords_step ids ih saved k v
    | lender j v _ => exact ownWords_lstep ih j v (lpath_reach hr j)
    | call j _ => exact ih

/-- info: 'Scheduler.Whole4.own_jreach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms own_jreach

end Scheduler.Whole4
