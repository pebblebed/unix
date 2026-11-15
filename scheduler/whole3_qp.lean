-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole3_qa

/-!
# scheduler/whole3_qp.lean

The third family's twin of scheduler/whole2_qp.lean (PLAN.md, X12b):
that module's statements and proofs over scheduler/whole3.lean's
program, the scheduler loop with the wake list's drain in batches, at
that program's pcs (scheduler/whole3_renum.py is the map), in
`Scheduler.Whole3`. What follows is that module's account with the
names and the pcs this family's: where it says "the second family" it
is this one that is meant, and where it says what the drain does
(that it takes its CPU's whole list and empties it), scheduler/
whole3_live.lean's header is the account that holds: a pass takes the
remainder or the list and makes at most a batch runnable.

A step of the loop's program in the joined system (scheduler/
whole3_qa.lean) keeps its invariant: `QI.pstep`.

The loop's half is kept by the theorems of a step at a fixed source,
the agents not moving: scheduler/whole3_rf.lean's `rel_stepW` and
whole3_df.lean's `JDF_step`. What is new here is that the step leaves
standing what an agent knows, and the two facts of `JP`:

    pf_step    what an instruction of the program writes of the six
               list words (`PF`): a head or a tail of a list whose
               section its CPU is inside; a link or a back link of
               its enqueue's thread before the link store, or of a
               thread on such a list; `qlv` of a thread it has
               linked; `qof` of a thread it has linked or popped;
               and of the two lock words, a ticket taken or the
               next one served. Thirty-five instructions store to
               one of the eight words; the other 214 are settled
               by a check of the text.
    jp_step    `JP` after the step: a pick gets its popped thread at
               the pop, where the thread was at the head of a list
               of its queue and named it; an enqueue gets its linked
               thread at a link store, where the thread named no
               queue (`roleB_step`: a CPU's role after a step it had
               before, but at those seven stores).
    ag_step    an agent's own clauses (`CpuOK`): inside its section
               no CPU is inside a section of its queue (`QI.excl`),
               so the heads, the tails and the lists of its queue
               stand; and its thread is on such a list or in
               mid-move, so no CPU's enqueue has it and no CPU has
               popped it.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 2000

namespace Scheduler.Whole3
open Model Scheduler.Fifo
open Threads (BLOCKED RUNNING RUNNABLE WAKING)
open Scheduler.RunQueue2 (DL Ex NPRIO setQ setQ_ne setQ_same CpuOK getLast?_of_ne_nil)

variable {n m : Nat} {s : Sys n} {Q : Nat → List Nat} {F : Src} {X : Ex}

/-! ## What an instruction writes of the list words -/

/-- The pcs whose instruction stores to a list word or a lock word. -/
def LW : List Nat :=
  [47, 50, 51, 54, 55, 56, 57, 58, 96, 99, 100, 103, 104, 105, 106, 107, 149, 151, 153,
   222, 225, 226, 229, 230, 231, 232, 233, 40, 89, 130, 215, 60, 109, 158, 235]

/-- The other pcs. -/
def NLpcs : List Nat := (List.range 249).filter fun p => !LW.contains p

/-- The instruction writes no list word. -/
def noListW (ins : Instr) : Bool :=
  match ins.wref? with
  | some r => r.name != "qhead" && r.name != "qtail" && r.name != "qnext" && r.name != "qprev" &&
              r.name != "qof" && r.name != "qlv" && r.name != "lk_owner" && r.name != "lk_next"
  | none => true

set_option maxRecDepth 100000 in
theorem tblNL : allAt (fun _ ins => noListW ins) NLpcs = true := by decide +kernel

theorem noListW_ne {ins : Instr} (h : noListW ins = true) {w : String}
    (hw : w = "qhead" ∨ w = "qtail" ∨ w = "qnext" ∨ w = "qprev" ∨ w = "qof" ∨ w = "qlv" ∨
          w = "lk_owner" ∨ w = "lk_next") :
    ∀ r, ins.wref? = some r → r.name ≠ w := by
  intro r hr e
  simp only [noListW, hr, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 e
  · exact h2 e
  · exact h3 e
  · exact h4 e
  · exact h5 e
  · exact h6 e
  · exact h7 e
  · exact h8 e

/-- What a step of CPU `k` writes of the six list words. -/
structure PF (s : Sys n) (Q : Nat → List Nat) (k : Fin n) (g' : Store) : Prop where
  head : ∀ i, g' "qhead" i = s.g "qhead" i ∨ crIdx (s.cpu k) i
  tail : ∀ i, g' "qtail" i = s.g "qtail" i ∨ crIdx (s.cpu k) i
  next : ∀ τ, g' "qnext" τ = s.g "qnext" τ ∨ (siteWin (s.cpu k) ∧ (s.cpu k).l "et" = τ) ∨
           ∃ i, crIdx (s.cpu k) i ∧ τ ∈ Q i
  prev : ∀ τ, g' "qprev" τ = s.g "qprev" τ ∨ (siteWin (s.cpu k) ∧ (s.cpu k).l "et" = τ) ∨
           (∃ i, crIdx (s.cpu k) i ∧ τ ∈ Q i) ∨ τ = 0
  lv   : ∀ τ, g' "qlv" τ = s.g "qlv" τ ∨ linkX (s.cpu k) τ
  of   : ∀ τ, g' "qof" τ = s.g "qof" τ ∨ (atSetOf (s.cpu k) ∧ (s.cpu k).l "et" = τ) ∨
           ((s.cpu k).pc = 153 ∧ (s.cpu k).l "next" = τ ∧ τ ≠ 0 ∧ g' "qof" τ = 0)
  own  : ∀ q, g' "lk_owner" q = s.g "lk_owner" q ∨
           (inCrit (s.cpu k) ∧ lq (s.cpu k) = q ∧ g' "lk_owner" q = s.g "lk_owner" q + 1)
  nxt  : ∀ q, s.g "lk_next" q ≤ g' "lk_next" q

theorem PF.same (k : Fin n) : PF s Q k s.g :=
  ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ => Or.inl rfl,
   fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ => Nat.le_refl _⟩

/-- The old tail an enqueue links behind is on its list. -/
theorem JQF.el_mem (hj : JQF s Q F) {k : Fin n}
    (hp : (s.cpu k).pc = 55 ∨ (s.cpu k).pc = 104 ∨ (s.cpu k).pc = 230) :
    (s.cpu k).l "el" ∈ Q ((s.cpu k).l "ei") := by
  have hq := hj.cpu k
  have hcr := hq.cr_ei (by omega)
  obtain ⟨L0, hL0⟩ := hj.qs.head_ne (hq.hdN (by omega))
  obtain ⟨a, ha⟩ := getLast?_of_ne_nil (L := Q ((s.cpu k).l "ei")) (by rw [hL0]; simp)
  have hns : ¬ St s.cpu F ((s.cpu k).l "ei") := by
    rintro (⟨c, hc⟩ | hF)
    · by_cases hck : c = k
      · subst hck; unfold stale at hc; omega
      · have hcc := (hj.cpu c).cr_ei (by unfold stale at hc; omega)
        rw [hc.1] at hcc
        exact hj.cr_ne hck hcc hcr rfl
    · exact hj.nofs hcr hF
  have hel : (s.cpu k).l "el" = a := by rw [hq.el (by omega)]; exact hj.qs.tail _ a ha hns
  rw [hel]; exact mem_of_getLast? ha

theorem set_inc_le (g : Store) (w : String) (i q : Nat) :
    g w q ≤ (g.set w i (g w i + 1)) w q := by
  simp only [Store.set_def]
  split
  · rename_i h; rw [h.2]; omega
  · exact Nat.le_refl _

set_option hygiene false in
/-- A field of `PF` whose word the store does not write. -/
macro "pf_o" : tactic => `(tactic| (intro x; simp [Store.set_def]; done))

/-- The same of the tickets' word, which is not written. -/
macro "pf_l" : tactic => `(tactic| (intro x; simp [Store.set_def]))

set_option maxHeartbeats 2000000 in
/-- **What a step writes of the list words.** -/
theorem pf_step (hj : JQF s Q F) (hd : JDF s Q X) (k : Fin n) (v : Nat) :
    PF s Q k (step prog s k v).g := by
  by_cases hlt : (s.cpu k).pc < 249
  · by_cases hmem : (s.cpu k).pc ∈ NLpcs
    · obtain ⟨ins, hins, hchk⟩ := allAt_mem tblNL hmem
      have hfr : ∀ w, (w = "qhead" ∨ w = "qtail" ∨ w = "qnext" ∨ w = "qprev" ∨ w = "qof" ∨
          w = "qlv" ∨ w = "lk_owner" ∨ w = "lk_next") → (step prog s k v).g w = s.g w :=
        fun w hw => step_word_frame hins (noListW_ne hchk hw)
      exact ⟨fun i => Or.inl (by rw [hfr _ (by simp)]),
        fun i => Or.inl (by rw [hfr _ (by simp)]),
        fun τ => Or.inl (by rw [hfr _ (by simp)]),
        fun τ => Or.inl (by rw [hfr _ (by simp)]),
        fun τ => Or.inl (by rw [hfr _ (by simp)]),
        fun τ => Or.inl (by rw [hfr _ (by simp)]),
        fun q => Or.inl (by rw [hfr _ (by simp)]),
        fun q => by rw [hfr _ (by simp)]; exact Nat.le_refl _⟩
    · have hLW : (s.cpu k).pc ∈ LW := by
        simp only [NLpcs, List.mem_filter, List.mem_range, Bool.not_eq_true',
          not_and, Bool.not_eq_false] at hmem
        have := hmem hlt
        simpa using this
      have hq := hj.cpu k
      simp only [LW, List.mem_cons, List.not_mem_nil, or_false] at hLW
      have hA : ((s.cpu k).pc = 47 ∨ (s.cpu k).pc = 96 ∨ (s.cpu k).pc = 222) ∨
          ((s.cpu k).pc = 50 ∨ (s.cpu k).pc = 99 ∨ (s.cpu k).pc = 225) ∨
          ((s.cpu k).pc = 54 ∨ (s.cpu k).pc = 103 ∨ (s.cpu k).pc = 229) ∨
          ((s.cpu k).pc = 51 ∨ (s.cpu k).pc = 100 ∨ (s.cpu k).pc = 226) ∨
          ((s.cpu k).pc = 55 ∨ (s.cpu k).pc = 104 ∨ (s.cpu k).pc = 230) ∨
          ((s.cpu k).pc = 56 ∨ (s.cpu k).pc = 105 ∨ (s.cpu k).pc = 231) ∨
          ((s.cpu k).pc = 57 ∨ (s.cpu k).pc = 106 ∨ (s.cpu k).pc = 232) ∨
          ((s.cpu k).pc = 58 ∨ (s.cpu k).pc = 107 ∨ (s.cpu k).pc = 233) ∨
          (s.cpu k).pc = 149 ∨ (s.cpu k).pc = 151 ∨ (s.cpu k).pc = 153 ∨
          ((s.cpu k).pc = 40 ∨ (s.cpu k).pc = 89 ∨ (s.cpu k).pc = 215 ∨ (s.cpu k).pc = 130) ∨
          ((s.cpu k).pc = 60 ∨ (s.cpu k).pc = 109 ∨ (s.cpu k).pc = 235 ∨ (s.cpu k).pc = 158) := by
        omega
      rcases hA with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
      · -- qnext[et] = 0
        have hw : siteWin (s.cpu k) := by unfold siteWin; omega
        rcases hp with hp | hp | hp <;>
        ( step_simp hp prog_eq with [progL]
          refine ⟨by pf_o, by pf_o, fun x => ?_, by pf_o, by pf_o, by pf_o, by pf_o, by pf_l⟩
          by_cases e : x = (s.cpu k).l "et"
          · exact Or.inr (Or.inl ⟨hw, e.symm⟩)
          · exact Or.inl (by simp [Store.set_def, e]) )
      · -- qprev[et] = 0
        have hw : siteWin (s.cpu k) := by unfold siteWin; omega
        rcases hp with hp | hp | hp <;>
        ( step_simp hp prog_eq with [progL]
          refine ⟨by pf_o, by pf_o, by pf_o, fun x => ?_, by pf_o, by pf_o, by pf_o, by pf_l⟩
          by_cases e : x = (s.cpu k).l "et"
          · exact Or.inr (Or.inl ⟨hw, e.symm⟩)
          · exact Or.inl (by simp [Store.set_def, e]) )
      · -- qprev[et] = el
        have hw : siteWin (s.cpu k) := by unfold siteWin; omega
        rcases hp with hp | hp | hp <;>
        ( step_simp hp prog_eq with [progL]
          refine ⟨by pf_o, by pf_o, by pf_o, fun x => ?_, by pf_o, by pf_o, by pf_o, by pf_l⟩
          by_cases e : x = (s.cpu k).l "et"
          · exact Or.inr (Or.inl ⟨hw, e.symm⟩)
          · exact Or.inl (by simp [Store.set_def, e]) )
      · -- qhead[ei] = et
        have hcr := hq.cr_ei (by omega)
        rcases hp with hp | hp | hp <;>
        ( step_simp hp prog_eq with [progL]
          refine ⟨fun x => ?_, by pf_o, by pf_o, by pf_o, by pf_o, by pf_o, by pf_o, by pf_l⟩
          by_cases e : x = (s.cpu k).l "ei"
          · exact Or.inr (e ▸ hcr)
          · exact Or.inl (by simp [Store.set_def, e]) )
      · -- qnext[el] = et
        have hcr := hq.cr_ei (by omega)
        have hel := hj.el_mem hp
        rcases hp with hp | hp | hp <;>
        ( step_simp hp prog_eq with [progL]
          refine ⟨by pf_o, by pf_o, fun x => ?_, by pf_o, by pf_o, by pf_o, by pf_o, by pf_l⟩
          by_cases e : x = (s.cpu k).l "el"
          · exact Or.inr (Or.inr ⟨_, hcr, e ▸ hel⟩)
          · exact Or.inl (by simp [Store.set_def, e]) )
      · -- qtail[ei] = et
        have hcr := hq.cr_ei (by omega)
        rcases hp with hp | hp | hp <;>
        ( step_simp hp prog_eq with [progL]
          refine ⟨by pf_o, fun x => ?_, by pf_o, by pf_o, by pf_o, by pf_o, by pf_o, by pf_l⟩
          by_cases e : x = (s.cpu k).l "ei"
          · exact Or.inr (e ▸ hcr)
          · exact Or.inl (by simp [Store.set_def, e]) )
      · -- qlv[et] = ep
        have hl : linkX (s.cpu k) ((s.cpu k).l "et") := ⟨rfl, by omega⟩
        rcases hp with hp | hp | hp <;>
        ( step_simp hp prog_eq with [progL]
          refine ⟨by pf_o, by pf_o, by pf_o, by pf_o, fun x => ?_, by pf_o, by pf_o, by pf_l⟩
          by_cases e : x = (s.cpu k).l "et"
          · exact Or.inr (e ▸ hl)
          · exact Or.inl (by simp [Store.set_def, e]) )
      · -- qof[et] = eq + 1
        have hl : atSetOf (s.cpu k) := hp
        rcases hp with hp | hp | hp <;>
        ( step_simp hp prog_eq with [progL]
          refine ⟨by pf_o, by pf_o, by pf_o, by pf_o, by pf_o, fun x => ?_, by pf_o, by pf_l⟩
          by_cases e : x = (s.cpu k).l "et"
          · exact Or.inr (Or.inl ⟨hl, e.symm⟩)
          · exact Or.inl (by simp [Store.set_def, e]) )
      · -- the pop: qhead[pi] = nx
        have hcr := (hq.fnd (Or.inr (Or.inr hp))).cr (by omega)
        step_simp hp prog_eq with [progL]
        refine ⟨fun x => ?_, by pf_o, by pf_o, by pf_o, by pf_o, by pf_o, by pf_o, by pf_l⟩
        by_cases e : x = (s.cpu k).l "pi"
        · exact Or.inr (e ▸ hcr)
        · exact Or.inl (by simp [Store.set_def, e])
      · -- qprev[nx] = 0
        obtain ⟨hcr, hnx⟩ := hd.nxh k (Or.inr hp)
        step_simp hp prog_eq with [progL]
        refine ⟨by pf_o, by pf_o, by pf_o, fun x => ?_, by pf_o, by pf_o, by pf_o, by pf_l⟩
        by_cases e : x = (s.cpu k).l "nx"
        · by_cases e0 : x = 0
          · exact Or.inr (Or.inr (Or.inr e0))
          · obtain ⟨L, hL⟩ := hnx (e ▸ e0)
            exact Or.inr (Or.inr (Or.inl ⟨_, hcr, by rw [hL, e]; exact List.mem_cons_self⟩))
        · exact Or.inl (by simp [Store.set_def, e])
      · -- qof[next] = 0
        have hnz := hq.nz (by omega)
        step_simp hp prog_eq with [progL]
        refine ⟨by pf_o, by pf_o, by pf_o, by pf_o, by pf_o, fun x => ?_, by pf_o, by pf_l⟩
        by_cases e : x = (s.cpu k).l "next"
        · exact Or.inr (Or.inr ⟨hp, e.symm, e ▸ hnz, by simp [Store.set_def, e]⟩)
        · exact Or.inl (by simp [Store.set_def, e])
      · -- a ticket taken: lk_next + 1
        rcases hp with hp | hp | hp | hp <;>
        ( step_simp hp prog_eq with [progL]
          refine ⟨by pf_o, by pf_o, by pf_o, by pf_o, by pf_o, by pf_o, by pf_o, fun q => ?_⟩
          exact set_inc_le _ _ _ _ )
      · -- the next ticket served: lk_owner + 1
        have hcr : inCrit (s.cpu k) := by unfold inCrit; omega
        rcases hp with hp | hp | hp | hp <;>
        ( step_simp hp prog_eq with [progL]
          refine ⟨by pf_o, by pf_o, by pf_o, by pf_o, by pf_o, by pf_o, fun q => ?_, by pf_l⟩
          by_cases e : q = lq (s.cpu k)
          · refine Or.inr ⟨hcr, e.symm, ?_⟩
            subst e; simp [Store.set_def, lq, hp]
          · refine Or.inl ?_
            have e' : q ≠ lq (s.cpu k) := e
            simp [lq, hp] at e'
            simp [Store.set_def, e'] )
  · have hnone : prog[(s.cpu k).pc]? = none := by
      apply List.getElem?_eq_none; rw [prog_length]; omega
    have hs : step prog s k v = s := by simp only [step, hnone]
    rw [hs]; exact PF.same k

/-! ## The roles `JP` reads, backwards -/

/-- A pc at which a CPU has a popped thread with its `qof` set, or a
linked thread with its `qof` clear. -/
def roleB (q : Nat) : Bool :=
  (decide (150 ≤ q) && decide (q ≤ 153)) ||
  [52, 56, 57, 58, 101, 105, 106, 107, 227, 231, 232, 233].contains q

/-- A plain instruction none of whose successors is such a pc. -/
def chkR (p : Nat) (ins : Instr) : Bool := ins.plain && (ins.succs p).all fun q => !roleB q

/-- The pcs outside the scan and the three inserts, but the switch and
the context's preparation. -/
def Rpcs : List Nat :=
  (List.range 249).filter fun p =>
    !(decide (138 ≤ p) && decide (p ≤ 156)) && !(decide (51 ≤ p) && decide (p ≤ 58)) &&
    !(decide (100 ≤ p) && decide (p ≤ 107)) && !(decide (226 ≤ p) && decide (p ≤ 233)) &&
    p != 192 && p != 28

set_option maxRecDepth 100000 in
theorem tblR : allAt chkR Rpcs = true := by decide +kernel

theorem roleB_of_unlPop {c : Cpu} {τ : Nat} (h : unlPop c τ) : roleB c.pc = true := by
  have := h.2.2; simp [roleB]; omega

theorem roleB_of_linkX {c : Cpu} {τ : Nat} (h : linkX c τ) : roleB c.pc = true := by
  have := h.2; simp [roleB]; omega

/-- What `JP` needs of a step's own CPU: a role it has after the step
it had before, or the step is the pop or a link store. -/
def RoleB (c c' : Cpu) : Prop :=
  (∀ τ, unlPop c' τ → c'.l "q" = c.l "q" ∧
     ((c.pc = 149 ∧ τ = c.l "next") ∨ (unlPop c τ ∧ c.pc ≠ 153))) ∧
  (∀ τ, linkX c' τ → ((atHead c ∨ atLinkT c) ∧ τ = c.l "et") ∨ (linkX c τ ∧ ¬ atSetOf c))

theorem RoleB.of_out {c c' : Cpu} (h : roleB c'.pc = false) : RoleB c c' :=
  ⟨fun τ hu => by rw [roleB_of_unlPop hu] at h; exact absurd h (by decide),
   fun τ hl => by rw [roleB_of_linkX hl] at h; exact absurd h (by decide)⟩

set_option hygiene false in
macro "rb_k " hp:ident : tactic => `(tactic| (
  unfold RoleB
  step_simp $hp prog_eq with [progL]
  first
  | (simp [unlPop, linkX, atHead, atLinkT, atSetOf, upd_apply, $hp:ident]; done)
  | (simp [unlPop, linkX, atHead, atLinkT, atSetOf, upd_apply, $hp:ident] <;> omega)
  | (split <;> simp_all [unlPop, linkX, atHead, atLinkT, atSetOf, upd_apply, $hp:ident]; done)
  | (split <;> simp_all [unlPop, linkX, atHead, atLinkT, atSetOf, upd_apply, $hp:ident] <;> omega)))

set_option maxHeartbeats 4000000 in
theorem roleB_scan (s : Sys n) (k : Fin n) (v : Nat)
    (hr : 138 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 156) :
    RoleB (s.cpu k) ((step prog s k v).cpu k) := by
  pc_cases (s.cpu k).pc : 138 .. 157 with hp
  all_goals first
    | omega
    | rb_k hp

set_option maxHeartbeats 4000000 in
theorem roleB_ins (s : Sys n) (k : Fin n) (v : Nat)
    (hr : (51 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 58) ∨ (100 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 107) ∨
          (226 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 233)) :
    RoleB (s.cpu k) ((step prog s k v).cpu k) := by
  rcases hr with hr | hr | hr
  · pc_cases (s.cpu k).pc : 51 .. 59 with hp
    all_goals first
      | omega
      | rb_k hp
  · pc_cases (s.cpu k).pc : 100 .. 108 with hp
    all_goals first
      | omega
      | rb_k hp
  · pc_cases (s.cpu k).pc : 226 .. 234 with hp
    all_goals first
      | omega
      | rb_k hp

/-- **A step's own roles, backwards.** -/
theorem roleB_step (hj : JQF s Q F) (k : Fin n) (v : Nat) :
    RoleB (s.cpu k) ((step prog s k v).cpu k) := by
  by_cases hlt : (s.cpu k).pc < 249
  · by_cases hsc : 138 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 156
    · exact roleB_scan s k v hsc
    by_cases hin : (51 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 58) ∨ (100 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 107) ∨
        (226 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 233)
    · exact roleB_ins s k v hin
    apply RoleB.of_out
    by_cases h28 : (s.cpu k).pc = 28
    · have hpc' : ((step prog s k v).cpu k).pc = 29 := by
        step_simp h28 prog_eq with [progL]
        simp
      rw [hpc']; decide
    by_cases h192 : (s.cpu k).pc = 192
    · have hjr : ¬ jreg ((step prog s k v).cpu k).pc := by
        step_simp h192 prog_eq with [progL]
        simp only [upd_same]
        by_cases e : (s.cpu k).l "next" = (s.cpu k).l "cur"
        · simp [e, jreg]
        · simp only [upd_ne _ _ _ _ e]
          exact hj.ctx ((s.cpu k).l "next")
      cases hb : roleB ((step prog s k v).cpu k).pc with
      | false => rfl
      | true =>
        exfalso; apply hjr
        simp [roleB] at hb
        unfold jreg; omega
    · have hmem : (s.cpu k).pc ∈ Rpcs := by
        simp only [Rpcs, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
          Bool.and_eq_false_iff, decide_eq_false_iff_not, bne_iff_ne, ne_eq]
        omega
      obtain ⟨ins, hins, hchk⟩ := allAt_mem tblR hmem
      simp only [chkR, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hchk
      exact hchk.2 _ (step_pc_succs (v := v) hins hchk.1)
  · have hnone : prog[(s.cpu k).pc]? = none := by
      apply List.getElem?_eq_none; rw [prog_length]; omega
    have hs : step prog s k v = s := by simp only [step, hnone]
    rw [hs]
    refine ⟨fun τ hu => ?_, fun τ hl => ?_⟩
    · have := hu.2.2; omega
    · have := hl.2; omega

/-! ## `JP` after a step of the program -/

/-- A linked thread is the last of its enqueue's list, inside that
list's section. -/
theorem JQF.linked_mem (hj : JQF s Q F) {c : Fin n} {τ : Nat} (hl : linkX (s.cpu c) τ) :
    τ ∈ Q ((s.cpu c).l "ei") ∧ crIdx (s.cpu c) ((s.cpu c).l "ei") := by
  have hpc := hl.2
  have h1 := (hj.cpu c).last (by omega)
  rw [hl.1] at h1
  exact ⟨mem_of_getLast? h1, (hj.cpu c).cr_ei (by omega)⟩

/-- **`JP` is kept by every step of the program**, given that the
source has not unlinked the thread an enqueue is about to link and is
linking none on a list whose section the CPU is inside. -/
theorem jp_step (hj : JQF s Q F) (hd : JDF s Q X) (hjp : JP s) (hf : Fresh s Q) (k : Fin n)
    (v : Nat) (hXu : siteWin (s.cpu k) → ¬ X.unl ((s.cpu k).l "et"))
    (hXl : ∀ i τ, crIdx (s.cpu k) i → τ ∈ Q i → ¬ X.link τ) : JP (step prog s k v) := by
  have hpf := pf_step hj hd k v
  obtain ⟨r1, r2⟩ := roleB_step hj k v
  have hpop : ∀ c τ, unlPop (s.cpu c) τ → popped (s.cpu c) τ :=
    fun c τ h => ⟨h.1, h.2.1, by have := h.2.2; omega⟩
  constructor
  · intro c τ hu
    by_cases hck : c = k
    · subst hck
      obtain ⟨eq, hcase⟩ := r1 τ hu
      rw [eq]
      rcases hcase with ⟨h149, rfl⟩ | ⟨hu0, h153⟩
      · have hfn := (hj.cpu c).fnd (Or.inr (Or.inr h149))
        have hcr := hfn.cr (by omega)
        have hmem := hj.found_mem hfn
        have e : (step prog s c v).g "qof" ((s.cpu c).l "next") = s.g "qof" ((s.cpu c).l "next") := by
          rcases hpf.of ((s.cpu c).l "next") with e | ⟨hs, -⟩ | ⟨h, -⟩
          · exact e
          · unfold atSetOf at hs; omega
          · omega
        rw [e]
        have hpi : (s.cpu c).l "pi" = (s.cpu c).l "q" * NPRIO + (s.cpu c).l "lvl" := hfn.2.2.2.1
        have hmem' : (s.cpu c).l "next" ∈ Q ((s.cpu c).l "q" * NPRIO + (s.cpu c).l "lvl") := hpi ▸ hmem
        refine (hd.memOf _ _ _ hfn.2.2.1 hmem' (fun c' hl => ?_) (hXl _ _ hcr hmem)).1
        obtain ⟨hm', hcr'⟩ := hj.linked_mem hl
        by_cases e' : c' = c
        · subst e'; have := hl.2; omega
        · exact hj.cr_ne e' hcr' hcr (hj.qs.disj _ _ _ hm' hmem)
      · rcases hpf.of τ with e | ⟨hs, -⟩ | ⟨h, -⟩
        · rw [e]; exact hjp.pop c τ hu0
        · have := hu0.2.2; unfold atSetOf at hs; omega
        · exact absurd h h153
    · rw [step_cpu_other _ _ _ _ _ hck] at hu ⊢
      rcases hpf.of τ with e | ⟨hs, he⟩ | ⟨h153, hn, -, -⟩
      · rw [e]; exact hjp.pop c τ hu
      · exfalso
        have hl : linkX (s.cpu k) τ := ⟨he, by unfold atSetOf at hs; omega⟩
        exact hj.off c τ (hpop c τ hu) _ (hj.linked_mem hl).1
      · exfalso
        exact hck (hj.one c k τ (hpop c τ hu) ⟨hn, hu.2.1, by omega⟩)
  · intro c τ hl
    by_cases hck : c = k
    · subst hck
      rcases r2 τ hl with ⟨hat, rfl⟩ | ⟨hl0, hns⟩
      · have hw : siteWin (s.cpu c) := by unfold atHead atLinkT at hat; unfold siteWin; omega
        have hfk := hf c hw
        have e : (step prog s c v).g "qof" ((s.cpu c).l "et") = s.g "qof" ((s.cpu c).l "et") := by
          rcases hpf.of ((s.cpu c).l "et") with e | ⟨hs, -⟩ | ⟨h, -⟩
          · exact e
          · unfold atHead atLinkT at hat; unfold atSetOf at hs; omega
          · unfold atHead atLinkT at hat; omega
        rw [e]
        apply Classical.byContradiction
        intro h0
        have hno : ∀ c', ¬ unlX (s.cpu c') ((s.cpu c).l "et") := by
          rintro c' (⟨h1, h2, h3, h4⟩ | hl')
          · exact hfk.2.2 c' ⟨h1, h2, by omega⟩
          · exact hfk.2.1 _ (hj.linked_mem hl').1
        exact hfk.2.1 _ (hd.ofMem _ h0 hno (hXu hw)).2
      · rcases hpf.of τ with e | ⟨hs, -⟩ | ⟨h, -, -, -⟩
        · rw [e]; exact hjp.lnk c τ hl0
        · exact absurd hs hns
        · have := hl0.2; omega
    · rw [step_cpu_other _ _ _ _ _ hck] at hl
      rcases hpf.of τ with e | ⟨hs, he⟩ | ⟨-, -, -, e0⟩
      · rw [e]; exact hjp.lnk c τ hl
      · exfalso
        have hlk : linkX (s.cpu k) τ := ⟨he, by unfold atSetOf at hs; omega⟩
        obtain ⟨m1, c1⟩ := hj.linked_mem hl
        obtain ⟨m2, c2⟩ := hj.linked_mem hlk
        exact hj.cr_ne hck c1 c2 (hj.qs.disj _ _ _ m1 m2)
      · exact e0

/-! ## What an agent knows, after a step of the program -/

variable {x : Joint n m} {a : Sys n} {L : Lists n}

/-- A thread whose `qof` an agent has read under its queue's lock is
on the list of that queue its `qlv` names: no CPU has it popped or
linked, and no other agent has it unlinked. -/
theorem QI.ag_on (h : QI x a Q L) (j : Fin m)
    (hpc : (26 ≤ (x.ag j).pc ∧ (x.ag j).pc ≤ 28) ∨ (x.ag j).pc = 33 ∨ (x.ag j).pc = 34) :
    x.p.g "qlv" ((x.ag j).l "t") < NPRIO ∧
    (x.ag j).l "t" ∈ Q ((x.ag j).l "q" * NPRIO + x.p.g "qlv" ((x.ag j).l "t")) := by
  have hk := h.ag j
  have hcr : RunQueue2.inCrit (x.ag j) := by unfold RunQueue2.inCrit; omega
  have hof := hk.ofRq (by omega)
  have h0 : x.p.g "qof" ((x.ag j).l "t") ≠ 0 := by rw [hof]; omega
  have hno : ∀ c, ¬ unlX (x.p.cpu c) ((x.ag j).l "t") := by
    rintro c (⟨u1, u2, u3, u4⟩ | hl)
    · have hq := h.jp.pop c _ ⟨u1, u2, u3, u4⟩
      rw [hof] at hq
      have hkc : inCrit (x.p.cpu c) := by unfold inCrit; omega
      have hlq : lq (x.p.cpu c) = (x.p.cpu c).l "q" := by unfold lq; split <;> first | rfl | omega
      exact h.excl hkc hcr (by rw [hlq]; omega)
    · have := h.jp.lnk c _ hl; rw [hof] at this; omega
  have hnx : ¬ (exOf x.ag).unl ((x.ag j).l "t") := by
    rintro ⟨j', hj'⟩
    have hpc' := hj'.2
    have hr' := (h.rng j').2
    have hof' := (h.ag j').ofRq (by omega)
    rw [hj'.1, hof] at hof'
    have hq : (x.ag j').l "q" = (x.ag j).l "q" := by omega
    have e := h.aexcl (j := j') (j' := j) (by unfold RunQueue2.inCrit; omega) hcr hq
    subst e; omega
  obtain ⟨hlv, hm⟩ := h.jd.ofMem _ h0 hno hnx
  rw [hof] at hm
  exact ⟨hlv, by simpa using hm⟩

/-- Where a clause reads the words of an agent's thread, the thread is
on a list of the agent's queue or in mid-move. -/
theorem QI.ag_thread (h : QI x a Q L) (j : Fin m) (hc : RunQueue2.claims (x.ag j)) :
    (∃ p', p' < NPRIO ∧ (x.ag j).l "t" ∈ Q ((x.ag j).l "q" * NPRIO + p')) ∨
    RunQueue2.moving (x.ag j) ((x.ag j).l "t") := by
  have hk := h.ag j
  have hr := (h.rng j).2
  have hcr : RunQueue2.inCrit (x.ag j) := RunQueue2.claims_inCrit hc
  unfold RunQueue2.claims at hc
  by_cases h1 : (26 ≤ (x.ag j).pc ∧ (x.ag j).pc ≤ 28) ∨ (x.ag j).pc = 33 ∨ (x.ag j).pc = 34
  · left
    obtain ⟨hlv, hm⟩ := h.ag_on j h1
    exact ⟨_, hlv, hm⟩
  by_cases h2 : (35 ≤ (x.ag j).pc ∧ (x.ag j).pc ≤ 38) ∨ (x.ag j).pc = 40
  · left
    obtain ⟨hi, hlv⟩ := hk.iRm (by omega)
    exact ⟨_, hlv, by rw [← hi]; exact hk.inRm (by omega)⟩
  by_cases h3 : (x.ag j).pc = 52 ∨ (56 ≤ (x.ag j).pc ∧ (x.ag j).pc ≤ 59)
  · left
    have hl := hk.last (by omega)
    exact ⟨_, hk.pRq (by omega), by rw [← hk.iIns (by omega)]; exact mem_of_getLast? hl⟩
  · right; exact ⟨rfl, by omega⟩

/-- A step of the program writes no word of an agent's thread where a
clause of the agent reads it. -/
theorem QI.ag_words (h : QI x a Q L) (hf : Fresh x.p Q) (k : Fin n) {g' : Store}
    (hpf : PF x.p Q k g')
    (hnm : siteWin (x.p.cpu k) → ¬ (srcOf x.ag).moving ((x.p.cpu k).l "et"))
    (j : Fin m) (hc : RunQueue2.claims (x.ag j)) :
    g' "qof" ((x.ag j).l "t") = x.p.g "qof" ((x.ag j).l "t") ∧
    g' "qlv" ((x.ag j).l "t") = x.p.g "qlv" ((x.ag j).l "t") ∧
    g' "qprev" ((x.ag j).l "t") = x.p.g "qprev" ((x.ag j).l "t") ∧
    g' "qnext" ((x.ag j).l "t") = x.p.g "qnext" ((x.ag j).l "t") := by
  have hcr : RunQueue2.inCrit (x.ag j) := RunQueue2.claims_inCrit hc
  have hr := (h.rng j).2
  have ht1 : 1 ≤ (x.ag j).l "t" :=
    (h.ag j).t5 (by unfold RunQueue2.claims at hc; omega)
  have hth := h.ag_thread j hc
  have key1 : ∀ i, crIdx (x.p.cpu k) i → (x.ag j).l "t" ∉ Q i := by
    intro i hci hm
    rcases hth with ⟨p', hp', hm'⟩ | hmv
    · have e := h.jq.qs.disj _ _ _ hm hm'
      subst e; exact h.no_cr hcr hp' hci
    · exact (h.mv _ ⟨j, hmv⟩).1 ⟨i, hm⟩
  have key2 : ¬ (siteWin (x.p.cpu k) ∧ (x.p.cpu k).l "et" = (x.ag j).l "t") := by
    rintro ⟨hw, he⟩
    rcases hth with ⟨p', hp', hm'⟩ | hmv
    · exact (hf k hw).2.1 _ (he ▸ hm')
    · exact hnm hw (he ▸ ⟨j, hmv⟩)
  have key3 : ¬ linkX (x.p.cpu k) ((x.ag j).l "t") := fun hl =>
    key1 _ (h.jq.linked_mem hl).2 (h.jq.linked_mem hl).1
  have key4 : ¬ popped (x.p.cpu k) ((x.ag j).l "t") := by
    intro hp
    rcases hth with ⟨p', hp', hm'⟩ | hmv
    · exact h.jq.off k _ hp _ hm'
    · exact (h.mv _ ⟨j, hmv⟩).2.1 k hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hpf.of ((x.ag j).l "t") with e | ⟨hs, he⟩ | ⟨h153, hnx, h0, -⟩
    · exact e
    · exact absurd ⟨he, by unfold atSetOf at hs; omega⟩ key3
    · exact absurd ⟨hnx, h0, by omega⟩ key4
  · rcases hpf.lv ((x.ag j).l "t") with e | hl
    · exact e
    · exact absurd hl key3
  · rcases hpf.prev ((x.ag j).l "t") with e | hs | ⟨i, hci, hm⟩ | e0
    · exact e
    · exact absurd hs key2
    · exact absurd hm (key1 i hci)
    · omega
  · rcases hpf.next ((x.ag j).l "t") with e | hs | ⟨i, hci, hm⟩
    · exact e
    · exact absurd hs key2
    · exact absurd hm (key1 i hci)

/-- A step of the program leaves the heads, the tails and the lists of
the queue an agent is inside. -/
theorem QI.ag_lists (h : QI x a Q L) (hf : Fresh x.p Q) (k : Fin n) {g' : Store}
    (hpf : PF x.p Q k g') {Q' : Nat → List Nat} (hch : ∀ i, Chain (Nx g') (g' "qhead" i) (Q' i))
    (j : Fin m) (hcr : RunQueue2.inCrit (x.ag j)) {p' : Nat} (hp' : p' < NPRIO) :
    g' "qhead" ((x.ag j).l "q" * NPRIO + p') = x.p.g "qhead" ((x.ag j).l "q" * NPRIO + p') ∧
    g' "qtail" ((x.ag j).l "q" * NPRIO + p') = x.p.g "qtail" ((x.ag j).l "q" * NPRIO + p') ∧
    Q' ((x.ag j).l "q" * NPRIO + p') = Q ((x.ag j).l "q" * NPRIO + p') := by
  have hnc := h.no_cr (k := k) hcr hp'
  have eh : g' "qhead" ((x.ag j).l "q" * NPRIO + p') = x.p.g "qhead" ((x.ag j).l "q" * NPRIO + p') := by
    rcases hpf.head ((x.ag j).l "q" * NPRIO + p') with e | hc
    · exact e
    · exact absurd hc hnc
  refine ⟨eh, ?_, ?_⟩
  · rcases hpf.tail ((x.ag j).l "q" * NPRIO + p') with e | hc
    · exact e
    · exact absurd hc hnc
  · have hc0 := h.jq.qs.chain ((x.ag j).l "q" * NPRIO + p')
    have hc1 : Chain (Nx g') (g' "qhead" ((x.ag j).l "q" * NPRIO + p'))
        (Q ((x.ag j).l "q" * NPRIO + p')) := by
      rw [eh]
      refine hc0.congr_on fun τ hτ b => ?_
      have en : g' "qnext" τ = x.p.g "qnext" τ := by
        rcases hpf.next τ with e | ⟨hw, he⟩ | ⟨i, hci, hm⟩
        · exact e
        · exact absurd (he ▸ hτ) ((hf k hw).2.1 _)
        · have e := h.jq.qs.disj _ _ _ hm hτ
          subst e; exact absurd hci hnc
      simp only [Nx, en]
    exact Chain.unique (R := Nx g') (fun _ _ _ h1 h2 => Nx_functional h1 h2) (hch _) hc1

/-- **An agent's own clauses are kept by a step of the program.** -/
theorem QI.ag_step (h : QI x a Q L) (hf : Fresh x.p Q) (k : Fin n) {g' : Store}
    (hpf : PF x.p Q k g') {Q' : Nat → List Nat} (hch : ∀ i, Chain (Nx g') (g' "qhead" i) (Q' i))
    (hnm : siteWin (x.p.cpu k) → ¬ (srcOf x.ag).moving ((x.p.cpu k).l "et"))
    (j : Fin m) : CpuOK g' Q' (x.ag j) := by
  refine (h.ag j).congr (fun hcr p' hp' => (h.ag_lists hf k hpf hch j hcr hp').1)
    (fun hcr p' hp' => (h.ag_lists hf k hpf hch j hcr hp').2.1)
    (fun hcr p' hp' => (h.ag_lists hf k hpf hch j hcr hp').2.2)
    (fun hc => h.ag_words hf k hpf hnm j hc) (fun h20 hon => ?_)
  have hof := (h.ag j).on20 ⟨h20, hon⟩
  have hcr : RunQueue2.inCrit (x.ag j) := by unfold RunQueue2.inCrit; omega
  rcases hpf.of ((x.ag j).l "t") with e | ⟨hs, he⟩ | ⟨h153, hnx, h0, -⟩
  · exact e
  · exfalso
    have := h.jp.lnk k _ ⟨he, by unfold atSetOf at hs; omega⟩
    rw [hof] at this; omega
  · exfalso
    have hq := h.jp.pop k _ ⟨hnx, h0, by omega, by omega⟩
    rw [hof] at hq
    have hkc : inCrit (x.p.cpu k) := by unfold inCrit; omega
    have hlq : lq (x.p.cpu k) = (x.p.cpu k).l "q" := by unfold lq; split <;> first | rfl | omega
    exact h.excl hkc hcr (by rw [hlq]; omega)

/-- The agents' tickets against the lock words after a step of the
program: a CPU serves a queue no agent is inside, and its ticket is no
agent's. -/
theorem QI.alk_step (h : QI x a Q L) (k : Fin n) {g' : Store} (hpf : PF x.p Q k g') :
    AgLock g' x.ag := by
  refine ⟨fun j => ?_, h.alk.2⟩
  obtain ⟨l1, l2, l3⟩ := h.alk.1 j
  have hnx := hpf.nxt ((x.ag j).l "q")
  rcases hpf.own ((x.ag j).l "q") with e | ⟨hkc, hq, e⟩
  · rw [e]
    exact ⟨fun hh => ⟨(l1 hh).1, Nat.lt_of_lt_of_le (l1 hh).2 hnx⟩, l2, l3⟩
  · have hk1 : ltk (x.p.cpu k) = x.p.g "lk_owner" (lq (x.p.cpu k)) := (h.jq.lock.2.1 k).2.2 hkc
    have hne : RunQueue2.holding (x.ag j) →
        (x.ag j).l "tk" ≠ x.p.g "lk_owner" ((x.ag j).l "q") := fun hh e' =>
      h.jq.fl.1 k (holding_of_inCrit hkc) ⟨j, hh, hq.symm, by rw [e', hk1, hq]⟩
    rw [e]
    refine ⟨fun hh => ⟨?_, Nat.lt_of_lt_of_le (l1 hh).2 hnx⟩, fun hh => ?_, fun hh => ?_⟩
    · have := (l1 hh).1; have := hne hh; omega
    · have := l2 hh; omega
    · exact absurd (l3 hh) (hne (ag_holding_of_inCrit hh))

/-! ## A step of the program -/

/-- **A step of the loop's program keeps the joined invariant.** -/
theorem QI.pstep (hn : n ≤ Scheduler.Loop.NCPU) (h : QI x a Q L) (k : Fin n) (v : Nat) :
    ∃ a' Q' L', QI ({ x with p := step prog x.p k v } : Joint n m) a' Q' L' := by
  obtain ⟨hI, -⟩ := Scheduler.Loop.bound_reach hn h.ra
  have hf : Fresh x.p Q := freshF_of h.e h.jq h.jw h.j2 h.lqc hI
  obtain ⟨vs, Q', L', hJ', hq, hW', hl, he', hO', hS', h2', hLQ', hM'⟩ :=
    rel_stepW hn x.p a k v h.ra h.e h.o h.jq h.jw h.s h.j2 h.lqc h.mv
  have ha' := h.ra.stepsK k vs
  obtain ⟨hI', -⟩ := Scheduler.Loop.bound_reach hn ha'
  have hf' : Fresh (step prog x.p k v) Q' := freshF_of he' hJ' hW' h2' hLQ' hI'
  have hpf := pf_step h.jq h.jd k v
  have hnm : siteWin (x.p.cpu k) → ¬ (srcOf x.ag).moving ((x.p.cpu k).l "et") :=
    nomoveQ h.e h.jq h.jw h.j2 h.mv hI k
  have hXu : siteWin (x.p.cpu k) → ¬ (exOf x.ag).unl ((x.p.cpu k).l "et") := by
    rintro hw ⟨j, hj⟩
    have hr := (h.rng j).2
    have hpc := hj.2
    exact hnm hw ⟨j, hj.1, by omega⟩
  have hXl : ∀ i τ, crIdx (x.p.cpu k) i → τ ∈ Q i → ¬ (exOf x.ag).link τ := by
    rintro i τ hci hm ⟨j, hj⟩
    have hr := (h.rng j).2
    have hpc := hj.2
    have hl := (h.ag j).last (by omega)
    rw [hj.1] at hl
    have e := h.jq.qs.disj _ _ _ hm (mem_of_getLast? hl)
    rw [e, (h.ag j).iIns (by omega)] at hci
    exact h.no_cr (by unfold RunQueue2.inCrit; omega) ((h.ag j).pRq (by omega)) hci
  exact ⟨_, Q', L',
    { ra := ha', e := he', o := hO', jq := hJ', jw := hW', s := hS', j2 := h2', lqc := hLQ',
      mv := hM', jd := JDF_step h.jq h.jd hf k v hJ' hq hf',
      jp := jp_step h.jq h.jd h.jp hf k v hXu hXl,
      ag := h.ag_step hf k hpf hJ'.qs.chain hnm, rng := h.rng, alk := h.alk_step k hpf,
      mvU := h.mvU }⟩

/-- info: 'Scheduler.Whole3.QI.pstep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms QI.pstep

end Scheduler.Whole3
