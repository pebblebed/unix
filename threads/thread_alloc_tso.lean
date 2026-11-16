-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.thread_alloc_step
import model.DRF

/-!
# threads/thread_alloc_tso.lean

The thread cache's program under x86-TSO (PLAN.md, "Memory model";
model/DRF.lean). thread_alloc_step.lean proves its theorems under the
sequentially consistent semantics; the cache's head, a cached
record's link, the count and the live threads' count are plain
stores under the core lock tcache. This module applies the data-race-freedom theorem to the
program, so that what is proved under SC holds of every state the
program reaches under TSO, up to the store buffers.

One store is outside the sections, so it is the footprint form,
`drf_tso_foot`: while a record is out of the cache its link is the
zombie list's, and the test's holder stores to it at pc 62 as
thread_exit does (threads/thread_life.lean). That store can still be
in its CPU's buffer when the CPU calls `thread_free`; the ticket's
fetch-and-add drains it before the section (`Scrib`, pcs 63 and 64).
So the footprint of a CPU is: inside a section (the take's and the
drops' among them), the head, the two counts and the link of a record that was made and is in no other hand; from
its store until it drains, the link of the record in its hand
(`Pend`). Two footprints are apart because no two CPUs are in a
section, no record is in two hands (`handed_once`), a section's
accesses to a link are to a record in no other hand (`body_safe`:
what the run of thread_alloc_inv.lean proves of each step), and a
record that comes into a hand outside the lock was not made before
(`view_step`), so it is none a section has a store pending to.

What is proved, for every TSO-reachable state `T` of any number of
CPUs (`cache_tso`, `cache_mutex_tso`, `cache_buffers_tso`,
`handed_once_tso`, `cache_ok_tso`, `refill_may_block_tso`): `T.view`,
the state with every store buffer drained, is reachable under SC; no
two CPUs are in a section; a CPU outside the sections and past the
two instructions after a holder's store has an empty buffer; and the
SC theorems hold of `T.view`, whose pcs and locals are `T`'s own.

What it does not cover: a record's other words; the trusted calls,
which are one step or none here (thread_alloc.lean); one thread per
CPU and the C compiler, as in model/DRF.lean.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

namespace Threads.Alloc
open Model

variable {cap : Nat}

variable {n : Nat}

/-! ## The sections, the words and the per-instruction check -/

/-- The sections, their releases included. -/
def Hc (pc : Nat) : Bool :=
  decide ((18 ≤ pc ∧ pc ≤ 23) ∨ (34 ≤ pc ∧ pc ≤ 38) ∨ (48 ≤ pc ∧ pc ≤ 56) ∨ (78 ≤ pc ∧ pc ≤ 80) ∨
    (98 ≤ pc ∧ pc ≤ 103) ∨ (112 ≤ pc ∧ pc ≤ 114))

/-- A section's body. -/
def Bc (pc : Nat) : Bool :=
  decide ((18 ≤ pc ∧ pc ≤ 22) ∨ (48 ≤ pc ∧ pc ≤ 55) ∨ (98 ≤ pc ∧ pc ≤ 102))

/-- From a holder's store to its record's link to the ticket's
fetch-and-add. -/
def Scrib (pc : Nat) : Bool := decide (pc = 91 ∨ pc = 92)

/-- The words the module stores plainly. -/
def protW (x : String) : Bool := x == "chead" || x == "cfree" || x == "cnext" || x == "clive"

/-- The local an instruction assigns. -/
def dst? : Instr → Option String
  | .assign x _ | .load x _ | .fetchAdd x _ _ | .cas x _ _ _ | .xchg x _ _ | .choose x _ => some x
  | _ => none

/-- The per-instruction discipline. An access to a protected word is
inside a section, where a link is `t`'s, read or written plainly in
the body, or is the holder's store at 62; a plain store is to a
protected word; no `switch`; a section is left only by a draining
instruction; after the holder's store a CPU drains or goes on to the
drain with `t` as it was; and `born` is written only by `unit_new`'s
compare-and-swap of 0 to 1. -/
def insCheck (pc : Nat) (ins : Instr) : Bool :=
  (match ins.ref? with
   | some r => !protW r.name ||
       (Hc pc && (r.name != "cnext" ||
          (r == nextOf (.var "t") && Bc pc &&
            (match ins with | .load .. | .store .. => true | _ => false)))) ||
       (pc == 90 && ins == .store (nextOf (.var "t")) (.var "x"))
   | none => true) &&
  (match ins with | .store r _ => protW r.name | _ => true) &&
  (match ins with | .switch .. => false | _ => true) &&
  (!Hc pc || ins.drains || (ins.nextPcs pc).all Hc) &&
  (!Scrib pc || ins.drains || ((ins.nextPcs pc).all Scrib && dst? ins != some "t")) &&
  (match ins.ref? with
   | some r => r.name != "born" || ins == .cas "ub" (bornOf (.var "u")) (.lit 0) (.lit 1)
   | none => true)

def footCheck : Bool :=
  (List.range (prog 0).length).all fun pc =>
    match (prog 0)[pc]? with
    | none => true
    | some ins => insCheck pc ins

set_option maxRecDepth 100000 in
theorem foot_check : footCheck = true := by decide +kernel

theorem key0 (pc : Nat) (ins : Instr) (hins : (prog 0)[pc]? = some ins) : insCheck pc ins = true := by
  have hlt : pc < (prog 0).length := (List.getElem?_eq_some_iff.1 hins).1
  have := List.all_eq_true.1 foot_check pc (List.mem_range.2 hlt)
  simpa [hins] using this

/-- The check is of every cap's program: the two compares with the
cap are branches whatever it is, and the rest is one text
(thread_alloc_inv.lean, `prog_set`). -/
theorem key (pc : Nat) (ins : Instr) (hins : (prog cap)[pc]? = some ins) : insCheck pc ins = true := by
  by_cases h35 : pc = 35
  · subst h35; rw [at_35] at hins; cases hins; rfl
  by_cases h40 : pc = 40
  · subst h40; rw [at_40] at hins; cases hins; rfl
  refine key0 pc ins ?_
  rw [← hins, prog_set (cap := cap), List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]

/-- An access to a protected word is in a section, where a link is
`t`'s, loaded or stored in the body, or is the holder's store. -/
theorem acc_where {pc : Nat} {ins : Instr} {r : Ref} (hins : (prog cap)[pc]? = some ins)
    (hrf : ins.ref? = some r) (hp : protW r.name = true) :
    (Hc pc = true ∧ (r.name = "cnext" → r = nextOf (.var "t") ∧ Bc pc = true ∧
        ((∃ x, ins = .load x r) ∨ (∃ e, ins = .store r e)))) ∨
    (pc = 90 ∧ ins = .store (nextOf (.var "t")) (.var "x")) := by
  have := key pc ins hins
  simp only [insCheck, hrf, hp, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at this
  rcases this.1.1.1.1.1 with ⟨hH, h⟩ | h
  · refine Or.inl ⟨hH, fun hn => ?_⟩
    rcases h with h | ⟨⟨h1, h2⟩, h3⟩
    · exact absurd hn h
    · refine ⟨h1, h2, ?_⟩
      cases ins <;> simp at h3
      · simp [Instr.ref?] at hrf; exact Or.inl ⟨_, by rw [hrf]⟩
      · simp [Instr.ref?] at hrf; exact Or.inr ⟨_, by rw [hrf]⟩
  · exact Or.inr h

theorem store_prot {pc : Nat} {r : Ref} {e : Expr} (hins : (prog cap)[pc]? = some (Instr.store r e)) :
    protW r.name = true := by
  have := key pc _ hins
  simp only [insCheck, Bool.and_eq_true] at this
  exact this.1.1.1.1.2

theorem no_switch {pc : Nat} {a b : Expr} (hins : (prog cap)[pc]? = some (Instr.switch a b)) : False := by
  have := key pc _ hins
  simp [insCheck] at this

theorem exit_ok {pc : Nat} {ins : Instr} (hins : (prog cap)[pc]? = some ins) (hH : Hc pc = true)
    (hdr : ins.drains = false) : ∀ pc' ∈ ins.nextPcs pc, Hc pc' = true := by
  have := key pc ins hins
  simp only [insCheck, Bool.and_eq_true, Bool.or_eq_true] at this
  rcases this.1.1.2 with (h | h) | h
  · simp [hH] at h
  · simp [hdr] at h
  · exact List.all_eq_true.1 h

theorem scrib_next {pc : Nat} {ins : Instr} (hins : (prog cap)[pc]? = some ins) (hS : Scrib pc = true)
    (hdr : ins.drains = false) :
    (∀ pc' ∈ ins.nextPcs pc, Scrib pc' = true) ∧ dst? ins ≠ some "t" := by
  have := key pc ins hins
  simp only [insCheck, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at this
  rcases this.1.2 with (h | h) | h
  · simp [hS] at h
  · simp [hdr] at h
  · exact ⟨List.all_eq_true.1 h.1, h.2⟩

/-- `born` is written by `unit_new`'s compare-and-swap alone. -/
theorem born_writer {pc : Nat} {ins : Instr} {r : Ref} (hins : (prog cap)[pc]? = some ins)
    (hrf : ins.ref? = some r) (hb : r.name = "born") :
    ins = .cas "ub" (bornOf (.var "u")) (.lit 0) (.lit 1) := by
  have := key pc ins hins
  simp only [insCheck, hrf, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at this
  rcases this.2 with h | h
  · exact absurd hb h
  · exact h

/-- A record that was made stays made. -/
theorem born_mono (s : Sys n) (k : Fin n) (v : Nat) {x : Nat} (h : s.g "born" x = 1) :
    (step (prog cap) s k v).g "born" x = 1 := by
  rcases hins : (prog cap)[(s.cpu k).pc]? with _ | ins
  · have : step (prog cap) s k v = s := by unfold step; rw [hins]
    rw [this]; exact h
  · by_cases hb : ∃ r, ins.ref? = some r ∧ r.name = "born"
    · obtain ⟨r, hrf, hrn⟩ := hb
      have := born_writer hins hrf hrn
      subst this
      simp only [step, hins, execInstr]
      split
      · simp only [Store.set_def]; split
        · rfl
        · exact h
      · exact h
    · have hne : ∀ r, ins.ref? = some r → ¬ ("born" = r.name) := fun r hr e => hb ⟨r, hr, e.symm⟩
      unfold step
      rw [hins]
      cases ins <;> simp [execInstr] <;> try exact h
      case store r e => simp [Store.set_def, hne r rfl, h]
      case fetchAdd y r e => simp [Store.set_def, hne r rfl, h]
      case xchg y r e => simp [Store.set_def, hne r rfl, h]
      case cas y r a b =>
        split
        · simp [Store.set_def, hne r rfl, h]
        · exact h

/-- A step leaves alone every local its instruction does not assign. -/
theorem step_local (s : Sys n) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : (prog cap)[(s.cpu k).pc]? = some ins) {y : String} (hd : dst? ins ≠ some y) :
    ((step (prog cap) s k v).cpu k).l y = (s.cpu k).l y := by
  unfold step
  rw [hins]
  cases ins <;> simp [execInstr, upd_apply, dst?] at hd ⊢ <;>
    first | exact fun e => absurd e.symm hd | exact (no_switch hins).elim

/-- A non-draining step from a section stays in it. -/
theorem step_Hc (s : Sys n) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : (prog cap)[(s.cpu k).pc]? = some ins) (hH : Hc (s.cpu k).pc = true)
    (hdr : ins.drains = false) : Hc ((step (prog cap) s k v).cpu k).pc = true := by
  have hs : ∀ a b, ins ≠ Instr.switch a b := fun a b hh => no_switch (hh ▸ hins)
  exact exit_ok hins hH hdr _ (step_pc_mem s k v hins hs)

theorem nextOf_eval (c : Cpu) (x : String) : (nextOf (.var x)).eval c = c.l x := rfl

theorem Hc_inCrit {pc : Nat} : Hc pc = true ↔ inCrit pc := by simp [Hc, inCrit]
theorem Bc_critBody {pc : Nat} : Bc pc = true ↔ critBody pc := by simp [Bc, critBody]

/-! ## The footprint -/

/-- The words CPU `j`'s buffer may hold in state `s`: inside a
section, the head, the count and the link of a record that was made
and is in no other hand; after a holder's store until it drains, the
link of the record in its hand. -/
def Pend (s : Sys n) (j : Fin n) (w : String) (x : Nat) : Prop :=
  protW w = true ∧
  ((Hc (s.cpu j).pc = true ∧
      (w = "cnext" → s.g "born" x = 1 ∧ ∀ i, i ≠ j → ¬ Handed (s.cpu i) x)) ∨
   (w = "cnext" ∧ Scrib (s.cpu j).pc = true ∧ x = (s.cpu j).l "t"))

theorem exclusive {s : Sys n} (hr : Model.Reach (prog cap) (init n) s) {i j : Fin n} (hij : i ≠ j)
    (hi : Hc (s.cpu i).pc = true) (hj : Hc (s.cpu j).pc = true) : False :=
  lock_exclusive hr hij ⟨Hc_inCrit.1 hi, Hc_inCrit.1 hj⟩

/-- A holder past its store has its record in hand. -/
theorem scrib_handed {s : Sys n} (hr : Model.Reach (prog cap) (init n) s) {j : Fin n}
    (hs : Scrib (s.cpu j).pc = true ∨ (s.cpu j).pc = 90) : Handed (s.cpu j) ((s.cpu j).l "t") := by
  have hpc : (s.cpu j).pc = 90 ∨ (s.cpu j).pc = 91 ∨ (s.cpu j).pc = 92 := by
    rcases hs with h | h
    · simp only [Scrib, decide_eq_true_eq] at h; omega
    · exact Or.inl h
  have ht := ((inv_reach hr).cpus j).2.2.1 (by omega)
  refine ⟨by unfold critBody; omega, ?_, ht⟩
  rcases hpc with h | h | h <;> simp [view, heldPc, h]

/-- A body's access to a link is to a record that was made and is in
no other hand: what the run of thread_alloc_inv.lean carries. -/
theorem body_safe {s : Sys n} (hr : Model.Reach (prog cap) (init n) s) (k : Fin n) {ins : Instr}
    (hins : (prog cap)[(s.cpu k).pc]? = some ins) (hb : Bc (s.cpu k).pc = true)
    (hacc : (∃ x, ins = .load x (nextOf (.var "t"))) ∨ (∃ e, ins = .store (nextOf (.var "t")) e)) :
    s.g "born" ((s.cpu k).l "t") = 1 ∧ ∀ j, j ≠ k → ¬ Handed (s.cpu j) ((s.cpu k).l "t") := by
  have hi := inv_reach hr
  have hcb := Bc_critBody.1 hb
  obtain ⟨m, -, hw⟩ := hi.run k hcb
  cases m with
  | zero => exact absurd hcb (relPc_not_body hw.1)
  | succ m =>
    obtain ⟨r, -, hs, -⟩ := hw.succ
    have hins := (prog_crit (cap := cap) hcb).trans hins
    have ht : touched (s.cpu k) = some ((s.cpu k).l "t") := by
      rcases hacc with ⟨x, rfl⟩ | ⟨e, rfl⟩ <;> simp [touched, hins, touch, nextOf, Ref.eval, Ref.at, Expr.eval]
    obtain ⟨h1, h2⟩ := hs _ ht
    exact ⟨h2, fun j hjk hh => h1 ⟨j, hjk, hh.2.1, hh.2.2⟩⟩

theorem footprint : Footprint (n := n) (prog cap) (fun x => protW x = true) Pend where
  plain := fun pc r e h => store_prot h
  pendProt := fun s j w k hp => hp.1
  noSwitch := fun s _ k a b h w x _ => no_switch h
  keepOwn := by
    intro s hr k v ins hins hdr w x hp
    have hs : ∀ a b, ins ≠ Instr.switch a b := fun a b e => no_switch (e ▸ hins)
    obtain ⟨hw, hcase⟩ := hp
    rcases hcase with ⟨hH, hon⟩ | ⟨hwn, hsc, hx⟩
    · refine ⟨hw, Or.inl ⟨step_Hc s k v hins hH hdr, fun hwn => ⟨born_mono s k v (hon hwn).1,
        fun i hik hheld => (hon hwn).2 i hik ?_⟩⟩⟩
      simpa [step_cpu_ne (prog := prog cap) s k i v hik] using hheld
    · obtain ⟨hnext, hd⟩ := scrib_next hins hsc hdr
      exact ⟨hw, Or.inr ⟨hwn, hnext _ (step_pc_mem s k v hins hs),
        by rw [step_local s k v hins hd]; exact hx⟩⟩
  keepOther := by
    intro s hr k j v hjk w x hp
    obtain ⟨hw, hcase⟩ := hp
    have hcj := step_cpu_ne (prog := prog cap) s k j v hjk
    rcases hcase with ⟨hH, hon⟩ | ⟨hwn, hsc, hx⟩
    · refine ⟨hw, Or.inl ⟨by rw [hcj]; exact hH, fun hwn => ⟨born_mono s k v (hon hwn).1,
        fun i hij hheld => ?_⟩⟩⟩
      by_cases hik : i = k
      · subst hik
        have hnb : ¬ critBody (s.cpu i).pc := fun hb =>
          exclusive hr hij (Hc_inCrit.2 (critBody_inCrit hb)) hH
        rcases view_step s i v (inv_reach hr) hnb with e | ⟨-, e⟩
        · exact (hon hwn).2 i hij ⟨hnb, e ▸ hheld.2.1, hheld.2.2⟩
        · rw [hheld.2.1, (hon hwn).1] at e; cases e
      · exact (hon hwn).2 i hij (by simpa [step_cpu_ne (prog := prog cap) s k i v hik] using hheld)
    · exact ⟨hw, Or.inr ⟨hwn, by rw [hcj]; exact hsc, by rw [hcj]; exact hx⟩⟩
  stored := by
    intro s hr k v r e hins
    have hp := store_prot hins
    have hs : ∀ a b, Instr.store r e ≠ Instr.switch a b := fun a b e => by cases e
    rcases acc_where hins rfl hp with ⟨hH, hon⟩ | ⟨h90, heq⟩
    · refine ⟨hp, Or.inl ⟨step_Hc s k v hins hH rfl, fun hwn => ?_⟩⟩
      obtain ⟨rfl, hb, -⟩ := hon hwn
      obtain ⟨h1, h2⟩ := body_safe hr k hins hb (Or.inr ⟨e, rfl⟩)
      rw [nextOf_eval]
      refine ⟨born_mono s k v h1, fun i hik hheld => h2 i hik ?_⟩
      simpa [step_cpu_ne (prog := prog cap) s k i v hik] using hheld
    · injection heq with hr1 he1
      subst hr1
      have hmem := step_pc_mem s k v hins hs
      simp only [Instr.nextPcs, List.mem_singleton] at hmem
      refine ⟨hp, Or.inr ⟨rfl, by rw [hmem, h90]; decide, ?_⟩⟩
      rw [step_local s k v hins (by simp [dst?]), nextOf_eval]
  apartPend := by
    intro s hr i j hij w x hi hj
    rcases hi.2 with ⟨hHi, honi⟩ | ⟨hwi, hsi, hxi⟩ <;> rcases hj.2 with ⟨hHj, honj⟩ | ⟨hwj, hsj, hxj⟩
    · exact exclusive hr hij hHi hHj
    · exact (honi hwj).2 j (fun e => hij e.symm) (hxj ▸ scrib_handed hr (Or.inl hsj))
    · exact (honj hwi).2 i hij (hxi ▸ scrib_handed hr (Or.inl hsi))
    · exact handed_once hr hij (scrib_handed hr (Or.inl hsi)) (scrib_handed hr (Or.inl hsj))
        (hxi.symm.trans hxj)
  apartAcc := by
    intro s hr i j hij ins r hins hrf hp hj
    rcases acc_where hins hrf hp with ⟨hH, hon⟩ | ⟨h90, heq⟩ <;>
      rcases hj.2 with ⟨hHj, honj⟩ | ⟨hwj, hsj, hxj⟩
    · exact exclusive hr hij hH hHj
    · obtain ⟨rfl, hb, hkind⟩ := hon hwj
      have hacc : (∃ x, ins = .load x (nextOf (.var "t"))) ∨
          (∃ e, ins = .store (nextOf (.var "t")) e) := hkind
      have := (body_safe hr i hins hb hacc).2 j (fun e => hij e.symm)
      rw [nextOf_eval] at hxj
      exact this (hxj ▸ scrib_handed hr (Or.inl hsj))
    · subst heq
      injection hrf with hr1
      subst hr1
      exact (honj rfl).2 i hij (by rw [nextOf_eval]; exact scrib_handed hr (Or.inr h90))
    · subst heq
      injection hrf with hr1
      subst hr1
      rw [nextOf_eval] at hxj
      exact handed_once hr hij (scrib_handed hr (Or.inr h90)) (scrib_handed hr (Or.inl hsj)) hxj

/-! ## The theorems under TSO -/

section tso
variable {T : SysT n}

/-- Every TSO-reachable state has an SC-reachable view, and every
buffered store is in its CPU's footprint. -/
theorem cache_tso (h : ReachT (prog cap) (initT n) T) :
    Model.Reach (prog cap) (init n) T.view ∧ BufIn Pend T :=
  drf_tso_foot footprint h

/-- The cache lock's mutual exclusion under TSO. -/
theorem cache_mutex_tso (h : ReachT (prog cap) (initT n) T) (i j : Fin n) (hij : i ≠ j) :
    ¬ (Hc (T.cpu i).pc = true ∧ Hc (T.cpu j).pc = true) :=
  fun ⟨h1, h2⟩ => exclusive (cache_tso h).1 hij h1 h2

/-- A CPU outside the sections and past the two instructions after a
holder's store has nothing pending. -/
theorem cache_buffers_tso (h : ReachT (prog cap) (initT n) T) (j : Fin n)
    (hj : Hc (T.cpu j).pc = false) (hs : Scrib (T.cpu j).pc = false) : T.buf j = [] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro e he
  have hp := (cache_tso h).2 j e he
  simp only [Pend, SysT.view_cpu] at hp
  rcases hp.2 with ⟨h1, -⟩ | ⟨-, h1, -⟩
  · rw [hj] at h1; cases h1
  · rw [hs] at h1; cases h1

/-- A record is handed out once, under TSO. -/
theorem handed_once_tso (h : ReachT (prog cap) (initT n) T) {c c' : Fin n} (hcc : c ≠ c') {t t' : Nat}
    (ht : Handed (T.cpu c) t) (ht' : Handed (T.cpu c') t') : t ≠ t' :=
  handed_once (cache_tso h).1 hcc ht ht'

/-- The cache in order, under TSO, of the drained state. -/
theorem cache_ok_tso (h : ReachT (prog cap) (initT n) T) (hq : ∀ k, ¬ critBody (T.cpu k).pc) :
    ∃ L : List Nat, Chain (Nxt T.view.g) (T.view.g "chead" 0) L ∧ L.Nodup ∧
      (∀ c t, Handed (T.cpu c) t → t ∉ L) ∧ T.view.g "cfree" 0 = L.length :=
  cache_ok (cache_tso h).1 hq

/-- Creation never blocks where its caller may not, under TSO. -/
theorem refill_may_block_tso (h : ReachT (prog cap) (initT n) T) (k : Fin n)
    (hp : 61 ≤ (T.cpu k).pc ∧ (T.cpu k).pc ≤ 68) : (T.cpu k).l "mb" ≠ 0 :=
  refill_may_block (cache_tso h).1 k hp

end tso

/-- info: 'Threads.Alloc.cache_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cache_tso

/-- info: 'Threads.Alloc.handed_once_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms handed_once_tso

/-- info: 'Threads.Alloc.cache_ok_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cache_ok_tso

end Threads.Alloc
