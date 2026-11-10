-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole_j
import scheduler.loop_bound
import model.Sim
import model.Lag

/-!
# scheduler/whole_r.lean

PLAN.md, 7b, first stage: every state the scheduler loop reaches with
the real run queue in its calls (`progQ`, scheduler/whole.lean) is
related to a state scheduler/loop.lean's abstract program reaches.

The relation has three parts.

* `E`: the two states agree on what the abstract program is about.
  The ten words of the loop (`state`, `current`, the CCB slots) are
  equal; each CPU's abstract pc is the map `phiQ` of its real pc; the
  loop's locals are equal; the saved contexts likewise. This is
  model/Sim.lean's equation of projections, with one adjustment: the
  real pick uses `next` as its scan cursor, so inside the scan the
  abstract `next` is 0 whatever the real one is (`mask`).
* `JQ` (scheduler/whole_j.lean): the real queue words are FIFOs.
* `J2`: the abstract membership word of a thread is non-zero exactly
  when the thread is on a real FIFO or popped and not yet claimed.

Each real step is answered by abstract steps of the same CPU
(`rel_step`): none, where the real instruction is the queue's own
business (the lock, the scan, the link's bookkeeping); the same
instruction, where it is the loop's; or the steps a linearization
point stands for. The insert's link store is the abstract membership
store. The claim's compare-and-swap is the whole abstract pick: its
choice of that thread and that queue, its membership test, its
compare-and-swap, its clearing of the word. A scan that finds nothing
is an abstract pick that chooses an idle thread and fails its test.

Most instructions are settled by a check over the program text
(`tblS`, `tblM`, `tblSc`: model/Refine.lean's `stutterOK` and
`matchOK` evaluated at each pc); eleven are argued one by one.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.Whole
open Model Scheduler.Fifo
open Threads (BLOCKED RUNNING RUNNABLE WAKING)

variable {n : Nat}

/-! ## The map -/

/-- The abstract pc of a real pc. An enqueue rests at the abstract
enqueue's first store until its link store and at the second until
its state store; the pick rests at the abstract pick's start, then
its choice, then its end. -/
def phiQ (p : Nat) : Nat :=
  if p ≤ 29 then p
  else if p ≤ 48 then 30
  else if p = 49 then 31
  else if p ≤ 51 then 30
  else if p ≤ 53 then 31
  else if p ≤ 56 then 32
  else if p ≤ 69 then p - 24
  else if p ≤ 78 then 46
  else if p ≤ 93 then 47
  else if p ≤ 97 then 58
  else if p ≤ 143 then p - 39
  else if p ≤ 162 then 105
  else if p = 163 then 106
  else if p ≤ 165 then 105
  else if p ≤ 167 then 106
  else if p ≤ 170 then 107
  else p - 63

/-- The words and locals the abstract program shares with the real
one. -/
def keptW : List String :=
  ["state", "current", "pcount", "prev", "prevst", "next", "idle", "blk", "need_resched", "slice"]
def keptL : List String :=
  ["me", "self", "fresh", "more", "cur", "idl", "nc", "lim", "q", "off", "rnd", "keep", "st", "dosw",
   "op", "sq", "p", "pst", "n", "lk", "t", "old", "next"]

def rm : RMap := { keepW := fun w => keptW.contains w, keepL := fun x => keptL.contains x, φ := phiQ }
/-- The same map without `next`: what the scan's instructions keep. -/
def rmS : RMap :=
  { keepW := fun w => keptW.contains w, keepL := fun x => keptL.contains x && x != "next", φ := phiQ }

/-- Inside the pick's scan, where `next` is its cursor. -/
def inScan (p : Nat) : Prop := 79 ≤ p ∧ p ≤ 93

instance : DecidablePred inScan := fun p => by unfold inScan; exact inferInstance

/-- A CPU as the abstract program sees it: no `next` inside the scan. -/
def maskC (c : Cpu) : Cpu := if inScan c.pc then { c with l := upd c.l "next" 0 } else c

abbrev mask (s : Sys n) : Sys n := mapCpu maskC s

/-- The states agree on the loop's words, pcs, locals and contexts. -/
def E (c a : Sys n) : Prop := rm.absS (mask c) = rm.projS a

/-- The membership word against the real queues. -/
def J2 (c a : Sys n) (Q : Nat → List Nat) : Prop :=
  ∀ τ, a.g "inq" τ ≠ 0 ↔ (onQ Q τ ∨ ∃ k, popped (c.cpu k) τ)

/-- The simulation relation. -/
def Rel (c a : Sys n) : Prop := E c a ∧ ∃ Q, JQ c Q ∧ J2 c a Q

/-! ## What `E` says -/

theorem maskC_pc (c : Cpu) : (maskC c).pc = c.pc := by unfold maskC; split <;> rfl
theorem maskC_id (c : Cpu) : (maskC c).id = c.id := by unfold maskC; split <;> rfl
theorem maskC_out {c : Cpu} (h : ¬ inScan c.pc) : maskC c = c := by unfold maskC; simp [h]
theorem maskC_l {c : Cpu} {x : String} (hx : x ≠ "next") : (maskC c).l x = c.l x := by
  unfold maskC; split <;> simp [upd, hx]
theorem maskC_next {c : Cpu} (h : inScan c.pc) : (maskC c).l "next" = 0 := by
  unfold maskC; simp [h]

variable {c a : Sys n}

theorem E.pc (h : E c a) (k : Fin n) : (a.cpu k).pc = phiQ (c.cpu k).pc :=
  (rel_pc rm h k).trans (congrArg phiQ (maskC_pc _))

theorem E.id (h : E c a) (k : Fin n) : (a.cpu k).id = (c.cpu k).id :=
  (rel_id rm h k).trans (maskC_id _)

theorem E.word (h : E c a) {w : String} (hw : rm.keepW w = true) (i : Nat) : a.g w i = c.g w i :=
  rel_word rm h hw i

theorem E.loc (h : E c a) (k : Fin n) {x : String} (hx : rm.keepL x = true) :
    (a.cpu k).l x = (maskC (c.cpu k)).l x := rel_local rm h k hx

theorem E.locOut (h : E c a) (k : Fin n) (hs : ¬ inScan (c.cpu k).pc) {x : String}
    (hx : rm.keepL x = true) : (a.cpu k).l x = (c.cpu k).l x := by
  rw [h.loc k hx, maskC_out hs]

theorem E.locNe (h : E c a) (k : Fin n) {x : String} (hx : rm.keepL x = true) (hne : x ≠ "next") :
    (a.cpu k).l x = (c.cpu k).l x := (h.loc k hx).trans (maskC_l hne)

/-- The mask commutes with a step that neither starts nor ends in the
scan. -/
theorem mask_step {P : List Instr} (c : Sys n) (k : Fin n) (v : Nat)
    (h1 : ¬ inScan (c.cpu k).pc) (h2 : ¬ inScan ((step P c k v).cpu k).pc) :
    mask (step P c k v) = step P (mask c) k v :=
  step_mapCpu maskC P c k v (maskC_out h1) (maskC_out h2)

theorem mask_pc (c : Sys n) (k : Fin n) : ((mask c).cpu k).pc = (c.cpu k).pc := maskC_pc _

/-! ## The checks over the program text -/

/-- `f` holds of every listed pc's instruction. -/
def allAt (f : Nat → Instr → Bool) (ps : List Nat) : Bool :=
  ps.all fun p => match progQL[p]? with
    | some i => f p i
    | none => false

theorem allAt_mem {f : Nat → Instr → Bool} {ps : List Nat} (h : allAt f ps = true) {p : Nat}
    (hp : p ∈ ps) : ∃ ins, progQ[p]? = some ins ∧ f p ins = true := by
  have := List.all_eq_true.1 h p hp
  rw [progQ_eq]
  cases hi : progQL[p]? with
  | none => rw [hi] at this; simp at this
  | some i => rw [hi] at this; exact ⟨i, rfl, this⟩

def scanB (p : Nat) : Bool := decide (79 ≤ p) && decide (p ≤ 93)

theorem scanB_iff (p : Nat) : scanB p = true ↔ inScan p := by simp [scanB, inScan]

/-- A real instruction with no abstract step, outside the scan. -/
def chkS (p : Nat) (ins : Instr) : Bool :=
  stutterOK rm p ins && !scanB p && (ins.succs p).all (fun q => !scanB q)

/-- The abstract instruction does not write the membership word. -/
def noInq (insA : Instr) : Bool :=
  match insA.wref? with
  | some r => r.name != "inq"
  | none => true

/-- A real instruction that is the abstract one, outside the scan. -/
def chkM (p : Nat) (ins : Instr) : Bool :=
  matchOK rm Scheduler.Loop.prog p ins && ins.plain && !scanB p && (ins.succs p).all (fun q => !scanB q) &&
  (match Scheduler.Loop.prog[phiQ p]? with
   | some insA => noInq insA
   | none => false)

/-- A real instruction inside the scan, staying in it. -/
def chkSc (p : Nat) (ins : Instr) : Bool :=
  stutterOK rmS p ins && scanB p && (ins.succs p).all scanB

def Spcs : List Nat :=
  [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 52, 54, 55,
   144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161,
   163, 164, 166, 168, 169, 70, 71, 72, 73, 74, 75, 76, 77, 94, 95, 96]

def Mpcs : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
   27, 29, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 97, 98, 99, 100, 101, 102, 103,
   104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122,
   123, 124, 125, 126, 127, 128, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142,
   143, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181]

def Scpcs : List Nat := [79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91]

set_option maxRecDepth 100000 in
theorem tblS : allAt chkS Spcs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem tblM : allAt chkM Mpcs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem tblSc : allAt chkSc Scpcs = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- Every pc of the program is in a class or argued by name. -/
theorem cover : ∀ p, p < 182 →
    p ∈ Spcs ∨ p ∈ Mpcs ∨ p ∈ Scpcs ∨ p = 28 ∨ p = 129 ∨ p = 48 ∨ p = 51 ∨ p = 162 ∨ p = 165 ∨
    p = 53 ∨ p = 167 ∨ p = 78 ∨ p = 92 ∨ p = 93 := by decide +kernel

/-! ## The classes -/

theorem not_popped_out {c : Cpu} (h : ¬ inScan c.pc) (τ : Nat) : ¬ popped c τ := by
  intro hp; unfold popped at hp; unfold inScan at h; omega

/-- A real instruction with no abstract step. -/
theorem E_stutter (he : E c a) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : progQ[(c.cpu k).pc]? = some ins) (hchk : chkS (c.cpu k).pc ins = true) :
    E (step progQ c k v) a ∧ ¬ inScan (c.cpu k).pc ∧ ¬ inScan ((step progQ c k v).cpu k).pc := by
  simp only [chkS, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hchk
  obtain ⟨⟨hst, hns⟩, hsucc⟩ := hchk
  have hef : ins.effectFree rm = true := by
    simp only [stutterOK, Bool.and_eq_true] at hst; exact hst.1
  have hpl := effectFree_plain hef
  have h1 : ¬ inScan (c.cpu k).pc := fun h => by
    rw [(scanB_iff _).2 h] at hns; exact absurd hns (by decide)
  have h2 : ¬ inScan ((step progQ c k v).cpu k).pc := fun h => by
    have := hsucc _ (step_pc_succs (v := v) hins hpl)
    rw [(scanB_iff _).2 h] at this; exact absurd this (by decide)
  refine ⟨?_, h1, h2⟩
  unfold E
  rw [mask_step c k v h1 h2]
  exact stutter_rel rm he (by rw [mask_pc]; exact hins) (by rw [mask_pc]; exact hst)

/-- A real instruction that is the abstract one. The abstract step
leaves the membership word alone. -/
theorem E_match (he : E c a) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : progQ[(c.cpu k).pc]? = some ins) (hchk : chkM (c.cpu k).pc ins = true) :
    E (step progQ c k v) (step Scheduler.Loop.prog a k v) ∧
    (step Scheduler.Loop.prog a k v).g "inq" = a.g "inq" ∧
    ¬ inScan (c.cpu k).pc ∧ ¬ inScan ((step progQ c k v).cpu k).pc := by
  simp only [chkM, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨hm, hpl⟩, hns⟩, hsucc⟩, hni⟩ := hchk
  obtain ⟨insA, hA, hk⟩ := matchOK_abs hm
  have hA' : Scheduler.Loop.prog[(a.cpu k).pc]? = some insA := by rw [he.pc k]; exact hA
  have h1 : ¬ inScan (c.cpu k).pc := fun h => by
    rw [(scanB_iff _).2 h] at hns; exact absurd hns (by decide)
  have h2 : ¬ inScan ((step progQ c k v).cpu k).pc := fun h => by
    have := hsucc _ (step_pc_succs (v := v) hins hpl)
    rw [(scanB_iff _).2 h] at this; exact absurd this (by decide)
  refine ⟨?_, ?_, h1, h2⟩
  · unfold E
    rw [mask_step c k v h1 h2]
    exact match_rel rm he (by rw [mask_pc]; exact hins) (by rw [mask_pc]; exact hm) hA' hk
  · funext x
    refine step_g_frame Scheduler.Loop.prog a k v hA' (fun r hr hrx => ?_)
    have e : Scheduler.Loop.prog[phiQ (c.cpu k).pc]? = some insA := hA
    rw [e] at hni
    simp [noInq, hr] at hni
    exact hni hrx.1.symm

/-- In the scan, a masked CPU is the CPU without `next`. -/
theorem abs_mask_scan {c : Cpu} (h : inScan c.pc) : rm.abs (maskC c) = rmS.abs c := by
  refine Cpu.ext' ?_ ?_ ?_
  · show phiQ (maskC c).pc = phiQ c.pc
    rw [maskC_pc]
  · exact maskC_id c
  · show rm.locals (maskC c).l = rmS.locals c.l
    funext x
    by_cases e : x = "next"
    · subst e; simp [RMap.locals, rm, rmS, maskC, h, upd, keptL]
    · simp [RMap.locals, rm, rmS, maskC, h, upd, e]

/-- A real instruction of the scan, staying in it: no abstract step,
whatever it does to the cursor. -/
theorem E_scan (he : E c a) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : progQ[(c.cpu k).pc]? = some ins) (hchk : chkSc (c.cpu k).pc ins = true) :
    E (step progQ c k v) a := by
  simp only [chkSc, Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨⟨hst, hs1⟩, hsucc⟩ := hchk
  have hef : ins.effectFree rmS = true := by
    simp only [stutterOK, Bool.and_eq_true] at hst; exact hst.1
  have hpl := effectFree_plain hef
  have h1 : inScan (c.cpu k).pc := (scanB_iff _).1 hs1
  have h2 : inScan ((step progQ c k v).cpu k).pc :=
    (scanB_iff _).1 (hsucc _ (step_pc_succs (v := v) hins hpl))
  have hst' : rmS.absS (step progQ c k v) = rmS.absS c := stutter_sound rmS hins hst
  have key : rm.absS (mask (step progQ c k v)) = rm.absS (mask c) := by
    refine Sys.ext' ?_ ?_ ?_
    · have hg : rmS.store (step progQ c k v).g = rmS.store c.g := congrArg Sys.g hst'
      exact hg
    · funext j
      by_cases hj : j = k
      · subst hj
        show rm.abs (maskC ((step progQ c j v).cpu j)) = rm.abs (maskC (c.cpu j))
        rw [abs_mask_scan h2, abs_mask_scan h1]
        exact congrFun (congrArg Sys.cpu hst') j
      · show rm.abs (maskC ((step progQ c k v).cpu j)) = rm.abs (maskC (c.cpu j))
        rw [step_cpu_other _ _ _ _ _ hj]
    · show (fun t => rm.absT ((step progQ c k v).ctx t)) = fun t => rm.absT (c.ctx t)
      rw [step_ctx_plain hins hpl]
  exact key.trans he

/-! ## The membership word's frame -/

theorem J2.frame {c' a' : Sys n} {Q : Nat → List Nat} (h : J2 c a Q)
    (hinq : a'.g "inq" = a.g "inq")
    (hpop : ∀ j τ, popped (c'.cpu j) τ ↔ popped (c.cpu j) τ) : J2 c' a' Q := by
  intro τ
  rw [hinq, h τ]
  constructor
  · rintro (hq | ⟨j, hj⟩)
    · exact Or.inl hq
    · exact Or.inr ⟨j, (hpop j τ).2 hj⟩
  · rintro (hq | ⟨j, hj⟩)
    · exact Or.inl hq
    · exact Or.inr ⟨j, (hpop j τ).1 hj⟩

theorem popped_step {P : List Instr} (c : Sys n) (k : Fin n) (v : Nat)
    (hk : ∀ τ, popped ((step P c k v).cpu k) τ ↔ popped (c.cpu k) τ) :
    ∀ j τ, popped ((step P c k v).cpu j) τ ↔ popped (c.cpu j) τ := by
  intro j τ
  by_cases hj : j = k
  · subst hj; exact hk τ
  · rw [step_cpu_other _ _ _ _ _ hj]

theorem popped_out_iff {c c' : Cpu} (h1 : ¬ inScan c.pc) (h2 : ¬ inScan c'.pc) (τ : Nat) :
    popped c' τ ↔ popped c τ :=
  ⟨fun h => absurd h (not_popped_out h2 τ), fun h => absurd h (not_popped_out h1 τ)⟩

theorem Qrel.same {k : Fin n} {Q Q' : Nat → List Nat} (h : Qrel c k Q Q')
    (hne : (c.cpu k).pc ≠ 48 ∧ (c.cpu k).pc ≠ 51 ∧ (c.cpu k).pc ≠ 162 ∧ (c.cpu k).pc ≠ 165 ∧
           (c.cpu k).pc ≠ 90) : Q' = Q := by
  unfold Qrel at h
  split at h
  · omega
  · split at h
    · omega
    · exact h

set_option maxRecDepth 100000 in
theorem Spcs_ne : ∀ p ∈ Spcs, p ≠ 48 ∧ p ≠ 51 ∧ p ≠ 162 ∧ p ≠ 165 ∧ p ≠ 90 := by decide +kernel
set_option maxRecDepth 100000 in
theorem Mpcs_ne : ∀ p ∈ Mpcs, p ≠ 48 ∧ p ≠ 51 ∧ p ≠ 162 ∧ p ≠ 165 ∧ p ≠ 90 := by decide +kernel

/-- What a real step needs of the abstract side: abstract steps of the
same CPU after which the states agree and the membership word matches
the queues. -/
def Ans (c a : Sys n) (k : Fin n) (v : Nat) (Q' : Nat → List Nat) : Prop :=
  ∃ vs, E (step progQ c k v) (stepsK Scheduler.Loop.prog k a vs) ∧
        J2 (step progQ c k v) (stepsK Scheduler.Loop.prog k a vs) Q'

theorem ans_S {k : Fin n} {v : Nat} {Q Q' : Nat → List Nat} (he : E c a) (h2 : J2 c a Q)
    (hq : Qrel c k Q Q') (hmem : (c.cpu k).pc ∈ Spcs) : Ans c a k v Q' := by
  obtain ⟨ins, hins, hchk⟩ := allAt_mem tblS hmem
  obtain ⟨he', h1, h2'⟩ := E_stutter he k v hins hchk
  have hQ := hq.same (Spcs_ne _ hmem)
  subst hQ
  exact ⟨[], he', h2.frame rfl (popped_step c k v (popped_out_iff h1 h2'))⟩

theorem ans_M {k : Fin n} {v : Nat} {Q Q' : Nat → List Nat} (he : E c a) (h2 : J2 c a Q)
    (hq : Qrel c k Q Q') (hmem : (c.cpu k).pc ∈ Mpcs) : Ans c a k v Q' := by
  obtain ⟨ins, hins, hchk⟩ := allAt_mem tblM hmem
  obtain ⟨he', hinq, h1, h2'⟩ := E_match he k v hins hchk
  have hQ := hq.same (Mpcs_ne _ hmem)
  subst hQ
  exact ⟨[v], he', h2.frame hinq (popped_step c k v (popped_out_iff h1 h2'))⟩

/-! ## One CPU's step, pointwise -/

/-- CPU `k` alone moves on both sides, and the new states agree. -/
theorem E.step_k (he : E c a) (k : Fin n) (g' ga' : Store) (c' a' : Cpu)
    (hg : ∀ w, rm.keepW w = true → ∀ i, g' w i = ga' w i)
    (hpc : a'.pc = phiQ c'.pc) (hid : a'.id = c'.id)
    (hl : ∀ x, rm.keepL x = true → a'.l x = (maskC c').l x) :
    E ({ g := g', cpu := upd c.cpu k c', ctx := c.ctx } : Sys n)
      ({ g := ga', cpu := upd a.cpu k a', ctx := a.ctx } : Sys n) := by
  unfold E
  refine Sys.ext' ?_ ?_ ?_
  · show rm.store g' = rm.store ga'
    funext w i
    by_cases hw : rm.keepW w = true
    · simp [RMap.store, hw, hg w hw i]
    · simp [RMap.store, hw]
  · funext j
    by_cases hj : j = k
    · subst hj
      show rm.abs (maskC (upd c.cpu j c' j)) = rm.proj (upd a.cpu j a' j)
      simp only [upd_same]
      refine Cpu.ext' ?_ ?_ ?_
      · show phiQ (maskC c').pc = a'.pc
        rw [maskC_pc, hpc]
      · show (maskC c').id = a'.id
        rw [maskC_id, hid]
      · show rm.locals (maskC c').l = rm.locals a'.l
        funext x
        by_cases hx : rm.keepL x = true
        · simp [RMap.locals, hx, hl x hx]
        · simp [RMap.locals, hx]
    · show rm.abs (maskC (upd c.cpu k c' j)) = rm.proj (upd a.cpu k a' j)
      simp only [upd_ne _ _ _ _ hj]
      exact rel_cpu rm he j
  · funext t; exact rel_ctx rm he t

/-- CPU `k` alone moves on the real side, to a state the abstract CPU
already matches. -/
theorem E.stay_k (he : E c a) (k : Fin n) (g' : Store) (c' : Cpu)
    (hg : ∀ w, rm.keepW w = true → ∀ i, g' w i = c.g w i)
    (hpc : phiQ c'.pc = phiQ (c.cpu k).pc) (hid : c'.id = (c.cpu k).id)
    (hl : ∀ x, rm.keepL x = true → (maskC c').l x = (maskC (c.cpu k)).l x) :
    E ({ g := g', cpu := upd c.cpu k c', ctx := c.ctx } : Sys n) a := by
  have h := he.step_k k g' a.g c' (a.cpu k) (fun w hw i => by rw [hg w hw i, he.word hw i])
    (by rw [he.pc k, hpc]) (by rw [he.id k, hid]) (fun x hx => by rw [he.loc k hx, hl x hx])
  have e : ({ g := a.g, cpu := upd a.cpu k (a.cpu k), ctx := a.ctx } : Sys n) = a :=
    Sys.ext' rfl (upd_eq_self _ _) rfl
  rwa [e] at h

/-! ## The abstract pick, run whole -/

/-- An abstract pick that chooses an idle thread and fails its test. -/
theorem abs_none (a : Sys n) (k : Fin n) (hpa : (a.cpu k).pc = 47) (h1 : a.g "inq" 1 = 0) :
    stepsK Scheduler.Loop.prog k a [0, 0, 0, 0, 0] =
      { g := a.g,
        cpu := upd a.cpu k
          { pc := 58, id := (a.cpu k).id,
            l := upd (upd (upd (a.cpu k).l "pt" 1) "pq" 0) "mem" 0 },
        ctx := a.ctx } := by
  simp only [stepsK_cons, stepsK_nil]
  simp only [step, Scheduler.Loop.prog_eq, hpa, upd_same, List.getElem?_cons_succ,
    List.getElem?_cons_zero, execInstr, Expr.eval, Cond.eval, Ref.eval, Ref.at, upd_twice,
    Scheduler.Loop.inqOf, Scheduler.Loop.stateOf]
  simp [upd_apply, h1]

/-- An abstract pick that chooses thread `t' + 1` on the queue its
membership word names, and claims it. -/
theorem abs_claim (a : Sys n) (k : Fin n) (t' m' : Nat) (hpa : (a.cpu k).pc = 47)
    (ht : t' < 12) (hm : m' < 4) (hinq : a.g "inq" (t' + 1) = m' + 1)
    (hst : a.g "state" (t' + 1) = 2) :
    stepsK Scheduler.Loop.prog k a [t', 0, m', 0, 0, 0, 0, 0, 0, 0, 0] =
      { g := (a.g.set "state" (t' + 1) 1).set "inq" (t' + 1) 0,
        cpu := upd a.cpu k
          { pc := 58, id := (a.cpu k).id,
            l := upd (upd (upd (upd (upd (a.cpu k).l "pt" (t' + 1)) "pq" m') "mem" (m' + 1)) "old" 2)
                   "next" (t' + 1) },
        ctx := a.ctx } := by
  simp [stepsK_cons, stepsK_nil, step, Scheduler.Loop.prog_eq, hpa, execInstr, Expr.eval, Cond.eval,
    Ref.eval, Ref.at, upd_twice, upd_apply, Scheduler.Loop.inqOf, Scheduler.Loop.stateOf, ht, hm,
    hinq, hst]

/-! ## The map, inverted where it matters -/

/-- Past the program the map is a shift. -/
theorem phiQ_big {p : Nat} (h : 171 ≤ p) : phiQ p = p - 63 := by
  unfold phiQ
  simp only [show ¬ p ≤ 29 from by omega, show ¬ p ≤ 48 from by omega, show ¬ p = 49 from by omega,
    show ¬ p ≤ 51 from by omega, show ¬ p ≤ 53 from by omega, show ¬ p ≤ 56 from by omega,
    show ¬ p ≤ 69 from by omega, show ¬ p ≤ 78 from by omega, show ¬ p ≤ 93 from by omega,
    show ¬ p ≤ 97 from by omega, show ¬ p ≤ 143 from by omega, show ¬ p ≤ 162 from by omega,
    show ¬ p = 163 from by omega, show ¬ p ≤ 165 from by omega, show ¬ p ≤ 167 from by omega,
    show ¬ p ≤ 170 from by omega, ↓reduceIte]

set_option maxRecDepth 100000 in
/-- The map at the program's pcs, by evaluation. -/
theorem phiQ_tbl : ∀ p, p < 182 →
    (((31 ≤ p ∧ p ≤ 48) ∨ p = 50 ∨ p = 51) → phiQ p = 30) ∧
    (((145 ≤ p ∧ p ≤ 162) ∨ p = 164 ∨ p = 165) → phiQ p = 105) ∧
    (phiQ p = 31 → p = 49 ∨ p = 52 ∨ p = 53) ∧
    (phiQ p = 106 → p = 163 ∨ p = 166 ∨ p = 167) ∧
    phiQ p ≠ 53 ∧ phiQ p ≠ 54 := by decide +kernel

theorem phiQ_siteA {p : Nat} (h : (31 ≤ p ∧ p ≤ 48) ∨ p = 50 ∨ p = 51) : phiQ p = 30 :=
  (phiQ_tbl p (by omega)).1 h

theorem phiQ_siteC {p : Nat} (h : (145 ≤ p ∧ p ≤ 162) ∨ p = 164 ∨ p = 165) : phiQ p = 105 :=
  (phiQ_tbl p (by omega)).2.1 h

theorem phiQ_eq_31 {p : Nat} (h : phiQ p = 31) : p = 49 ∨ p = 52 ∨ p = 53 := by
  by_cases hlt : p < 182
  · exact (phiQ_tbl p hlt).2.2.1 h
  · rw [phiQ_big (by omega)] at h; omega

theorem phiQ_eq_106 {p : Nat} (h : phiQ p = 106) : p = 163 ∨ p = 166 ∨ p = 167 := by
  by_cases hlt : p < 182
  · exact (phiQ_tbl p hlt).2.2.2.1 h
  · rw [phiQ_big (by omega)] at h; omega

theorem phiQ_ne_53 (p : Nat) : phiQ p ≠ 53 ∧ phiQ p ≠ 54 := by
  by_cases hlt : p < 182
  · exact (phiQ_tbl p hlt).2.2.2.2
  · rw [phiQ_big (by omega)]; omega

/-! ## What the queue needs of its callers, from the loop's invariant -/

/-- A thread being enqueued is on no FIFO and not popped: the abstract
enqueue is at its first store, where the loop's invariant has the
membership word 0. -/
theorem fresh_of {Q : Nat → List Nat} (he : E c a) (hJ : JQ c Q) (h2 : J2 c a Q)
    (hI : Scheduler.Loop.Inv a) : Fresh c Q := by
  intro k hw
  have hns : ¬ inScan (c.cpu k).pc := by unfold siteWin at hw; unfold inScan; omega
  by_cases hA : (c.cpu k).pc ≤ 55
  · have hpa : (a.cpu k).pc = 30 := by
      rw [he.pc k]; exact phiQ_siteA (by unfold siteWin at hw; omega)
    obtain ⟨hwk, h0⟩ := hI.fresh_t k hpa
    have het : (c.cpu k).l "et" = (a.cpu k).l "t" := by
      rw [(hJ.cpu k).etA (by unfold siteWin at hw; omega)]
      exact (he.locOut k hns (by decide)).symm
    rw [het]
    refine ⟨by unfold Scheduler.Loop.isWorker at hwk; omega, fun i hi => ?_, fun j hj => ?_⟩
    · exact (h2 _).2 (Or.inl ⟨i, hi⟩) h0
    · exact (h2 _).2 (Or.inr ⟨j, hj⟩) h0
  · have hpa : (a.cpu k).pc = 105 := by
      rw [he.pc k]; exact phiQ_siteC (by unfold siteWin at hw; omega)
    obtain ⟨hwk, h0⟩ := hI.fresh_p k hpa
    have het : (c.cpu k).l "et" = (a.cpu k).l "p" := by
      rw [(hJ.cpu k).etC (by unfold siteWin at hw; omega)]
      exact (he.locOut k hns (by decide)).symm
    rw [het]
    refine ⟨by unfold Scheduler.Loop.isWorker at hwk; omega, fun i hi => ?_, fun j hj => ?_⟩
    · exact (h2 _).2 (Or.inl ⟨i, hi⟩) h0
    · exact (h2 _).2 (Or.inr ⟨j, hj⟩) h0

/-! ## The steps argued one by one -/

variable {k : Fin n} {v : Nat} {Q Q' : Nat → List Nat}

/-- The context's preparation, made by both. -/
theorem ans_28 (he : E c a) (h2 : J2 c a Q) (hq : Qrel c k Q Q') (hp : (c.cpu k).pc = 28) :
    Ans c a k v Q' := by
  have hpa : (a.cpu k).pc = 28 := by rw [he.pc k, hp]; rfl
  have hQ := hq.same (by omega)
  subst hQ
  have h1 : ¬ inScan (c.cpu k).pc := by unfold inScan; omega
  have h2' : ¬ inScan ((step progQ c k v).cpu k).pc := by
    step_simp hp progQ_eq with [progQL]
    simp [inScan]
  have hA : Scheduler.Loop.prog[(a.cpu k).pc]? = some (.ctxinit (.var "t") 91) := by
    rw [hpa, Scheduler.Loop.prog_eq]; rfl
  refine ⟨[v], ?_, ?_⟩
  · show rm.absS (mask (step progQ c k v)) = rm.projS (step Scheduler.Loop.prog a k v)
    rw [mask_step c k v h1 h2']
    exact ctxinit_rel rm he (by rw [mask_pc, hp, progQ_eq]; rfl) hA (by decide) (by decide)
      (by rw [mask_pc, hp]; decide)
  · refine h2.frame ?_ (popped_step c k v (popped_out_iff h1 h2'))
    funext x
    exact step_g_frame _ a k v hA (fun r hr => by simp [Instr.wref?] at hr)

/-- The switch, made by both. -/
theorem ans_129 (he : E c a) (hJ : JQ c Q) (h2 : J2 c a Q) (hq : Qrel c k Q Q')
    (hp : (c.cpu k).pc = 129) : Ans c a k v Q' := by
  have hpa : (a.cpu k).pc = 90 := by rw [he.pc k, hp]; rfl
  have hQ := hq.same (by omega)
  subst hQ
  have h1 : ¬ inScan (c.cpu k).pc := by unfold inScan; omega
  have h2' : ¬ inScan ((step progQ c k v).cpu k).pc := by
    step_simp hp progQ_eq with [progQL]
    simp only [upd_same]
    by_cases e : (c.cpu k).l "next" = (c.cpu k).l "cur"
    · simp [e, inScan]
    · simp only [upd_ne _ _ _ _ e]
      intro hs
      exact hJ.ctx ((c.cpu k).l "next") (by unfold jreg; unfold inScan at hs; omega)
  have hA : Scheduler.Loop.prog[(a.cpu k).pc]? = some (.switch (.var "cur") (.var "next")) := by
    rw [hpa, Scheduler.Loop.prog_eq]; rfl
  refine ⟨[v], ?_, ?_⟩
  · show rm.absS (mask (step progQ c k v)) = rm.projS (step Scheduler.Loop.prog a k v)
    rw [mask_step c k v h1 h2']
    exact switch_rel rm he (by rw [mask_pc, hp, progQ_eq]; rfl) hA (by decide) (by decide)
      (by rw [mask_pc, hp]; decide)
  · refine h2.frame ?_ (popped_step c k v (popped_out_iff h1 h2'))
    funext x
    exact step_g_frame _ a k v hA (fun r hr => by simp [Instr.wref?] at hr)

/-- The membership word after a link store's abstract answer. -/
theorem J2.link {c' a' : Sys n} (h : J2 c a Q) {x m : Nat} (hm : m ≠ 0)
    (hg : ∀ τ, a'.g "inq" τ = if τ = x then m else a.g "inq" τ)
    (hQ : ∀ τ, onQ Q' τ ↔ (onQ Q τ ∨ τ = x))
    (hpop : ∀ j τ, popped (c'.cpu j) τ ↔ popped (c.cpu j) τ) : J2 c' a' Q' := by
  intro τ
  rw [hg τ, hQ τ]
  by_cases e : τ = x
  · simp [e, hm]
  · simp only [e, ↓reduceIte, or_false]
    rw [h τ]
    constructor
    · rintro (hq | ⟨j, hj⟩)
      · exact Or.inl hq
      · exact Or.inr ⟨j, (hpop j τ).2 hj⟩
    · rintro (hq | ⟨j, hj⟩)
      · exact Or.inl hq
      · exact Or.inr ⟨j, (hpop j τ).1 hj⟩

/-- The arrival's link store is the abstract membership store. -/
theorem ans_linkA (he : E c a) (hJ : JQ c Q) (h2 : J2 c a Q) (hq : Qrel c k Q Q')
    (hp : (c.cpu k).pc = 48 ∨ (c.cpu k).pc = 51) : Ans c a k v Q' := by
  have hpa : (a.cpu k).pc = 30 := by rw [he.pc k]; exact phiQ_siteA (by omega)
  have h1 : ¬ inScan (c.cpu k).pc := by unfold inScan; omega
  have het : (c.cpu k).l "et" = (a.cpu k).l "t" := by
    rw [(hJ.cpu k).etA (by omega)]; exact (he.locOut k h1 (by decide)).symm
  have hc : (c.cpu k).pc = 48 ∨ (c.cpu k).pc = 51 ∨ (c.cpu k).pc = 162 ∨ (c.cpu k).pc = 165 := by
    omega
  have hQ' : ∀ τ, onQ Q' τ ↔ (onQ Q τ ∨ τ = (a.cpu k).l "t") := by
    unfold Qrel at hq
    simp only [hc, ↓reduceIte] at hq
    intro τ; rw [← het]; exact hq τ
  have hA : Scheduler.Loop.prog[(a.cpu k).pc]? =
      some (.store (Ref.at "inq" (.var "t")) (.add (.var "me") (.lit 1))) := by
    rw [hpa, Scheduler.Loop.prog_eq]; rfl
  have hga : ∀ τ, (step Scheduler.Loop.prog a k v).g "inq" τ =
      if τ = (a.cpu k).l "t" then (a.cpu k).l "me" + 1 else a.g "inq" τ := by
    intro τ
    step_simp hpa Scheduler.Loop.prog_eq with [Scheduler.Loop.inqOf]
    simp [Store.set_def]
  have h2' : ¬ inScan ((step progQ c k v).cpu k).pc := by
    rcases hp with hp | hp <;> (step_simp hp progQ_eq with [progQL]; simp [inScan])
  refine ⟨[v], ?_, ?_⟩
  · show rm.absS (mask (step progQ c k v)) = rm.projS (step Scheduler.Loop.prog a k v)
    rw [mask_step c k v h1 h2']
    rcases hp with hp | hp
    · exact invis_rel rm he (ins := .store (Ref.at "qhead" (.var "ei")) (.var "et"))
        (by rw [mask_pc, hp, progQ_eq]; rfl) (by decide) hA (by decide)
        (fun _ _ h => by cases h) (fun _ h => by cases h)
        (by rw [mask_pc, hp]; intro q hq; simp [Instr.succs] at hq; subst hq; decide)
    · exact invis_rel rm he (ins := .store (Ref.at "qnext" (.var "el")) (.var "et"))
        (by rw [mask_pc, hp, progQ_eq]; rfl) (by decide) hA (by decide)
        (fun _ _ h => by cases h) (fun _ h => by cases h)
        (by rw [mask_pc, hp]; intro q hq; simp [Instr.succs] at hq; subst hq; decide)
  · exact h2.link (Nat.succ_ne_zero _) hga hQ' (popped_step c k v (popped_out_iff h1 h2'))

/-- The yielder's link store is the abstract membership store. -/
theorem ans_linkC (he : E c a) (hJ : JQ c Q) (h2 : J2 c a Q) (hq : Qrel c k Q Q')
    (hp : (c.cpu k).pc = 162 ∨ (c.cpu k).pc = 165) : Ans c a k v Q' := by
  have hpa : (a.cpu k).pc = 105 := by rw [he.pc k]; exact phiQ_siteC (by omega)
  have h1 : ¬ inScan (c.cpu k).pc := by unfold inScan; omega
  have het : (c.cpu k).l "et" = (a.cpu k).l "p" := by
    rw [(hJ.cpu k).etC (by omega)]; exact (he.locOut k h1 (by decide)).symm
  have hc : (c.cpu k).pc = 48 ∨ (c.cpu k).pc = 51 ∨ (c.cpu k).pc = 162 ∨ (c.cpu k).pc = 165 := by
    omega
  have hQ' : ∀ τ, onQ Q' τ ↔ (onQ Q τ ∨ τ = (a.cpu k).l "p") := by
    unfold Qrel at hq
    simp only [hc, ↓reduceIte] at hq
    intro τ; rw [← het]; exact hq τ
  have hA : Scheduler.Loop.prog[(a.cpu k).pc]? =
      some (.store (Ref.at "inq" (.var "p")) (.add (.var "me") (.lit 1))) := by
    rw [hpa, Scheduler.Loop.prog_eq]; rfl
  have hga : ∀ τ, (step Scheduler.Loop.prog a k v).g "inq" τ =
      if τ = (a.cpu k).l "p" then (a.cpu k).l "me" + 1 else a.g "inq" τ := by
    intro τ
    step_simp hpa Scheduler.Loop.prog_eq with [Scheduler.Loop.inqOf]
    simp [Store.set_def]
  have h2' : ¬ inScan ((step progQ c k v).cpu k).pc := by
    rcases hp with hp | hp <;> (step_simp hp progQ_eq with [progQL]; simp [inScan])
  refine ⟨[v], ?_, ?_⟩
  · show rm.absS (mask (step progQ c k v)) = rm.projS (step Scheduler.Loop.prog a k v)
    rw [mask_step c k v h1 h2']
    rcases hp with hp | hp
    · exact invis_rel rm he (ins := .store (Ref.at "qhead" (.var "ei")) (.var "et"))
        (by rw [mask_pc, hp, progQ_eq]; rfl) (by decide) hA (by decide)
        (fun _ _ h => by cases h) (fun _ h => by cases h)
        (by rw [mask_pc, hp]; intro q hq; simp [Instr.succs] at hq; subst hq; decide)
    · exact invis_rel rm he (ins := .store (Ref.at "qnext" (.var "el")) (.var "et"))
        (by rw [mask_pc, hp, progQ_eq]; rfl) (by decide) hA (by decide)
        (fun _ _ h => by cases h) (fun _ h => by cases h)
        (by rw [mask_pc, hp]; intro q hq; simp [Instr.succs] at hq; subst hq; decide)
  · exact h2.link (Nat.succ_ne_zero _) hga hQ' (popped_step c k v (popped_out_iff h1 h2'))

/-- The arrival's state store, made by both: the real one names its
argument, the abstract one the thread. -/
theorem ans_stateA (he : E c a) (hJ : JQ c Q) (h2 : J2 c a Q) (hq : Qrel c k Q Q')
    (hp : (c.cpu k).pc = 53) : Ans c a k v Q' := by
  have hpa : (a.cpu k).pc = 31 := by rw [he.pc k, hp]; rfl
  have hQ := hq.same (by omega)
  subst hQ
  have h1 : ¬ inScan (c.cpu k).pc := by unfold inScan; omega
  have h2' : ¬ inScan ((step progQ c k v).cpu k).pc := by
    step_simp hp progQ_eq with [progQL]
    simp [inScan]
  have het : (c.cpu k).l "et" = (a.cpu k).l "t" := by
    rw [(hJ.cpu k).etA (by omega)]; exact (he.locOut k h1 (by decide)).symm
  have hA : Scheduler.Loop.prog[(a.cpu k).pc]? =
      some (.store (Ref.at "state" (.var "t")) (.lit 2)) := by
    rw [hpa, Scheduler.Loop.prog_eq]; rfl
  refine ⟨[v], ?_, ?_⟩
  · show rm.absS (mask (step progQ c k v)) = rm.projS (step Scheduler.Loop.prog a k v)
    rw [mask_step c k v h1 h2']
    refine store_rel rm he (r := Ref.at "state" (.var "et")) (e := .lit 2)
      (by rw [mask_pc, hp, progQ_eq]; rfl) hA rfl ?_ rfl (by rw [mask_pc, hp]; decide)
    show ((mask c).cpu k).l "et" = (a.cpu k).l "t"
    rw [show (mask c).cpu k = c.cpu k from maskC_out h1]; exact het
  · refine h2.frame ?_ (popped_step c k v (popped_out_iff h1 h2'))
    funext x
    refine step_g_frame _ a k v hA (fun r hr hrx => ?_)
    simp [Instr.wref?] at hr
    subst hr
    exact absurd hrx.1 (by decide)

/-- The yielder's state store. -/
theorem ans_stateC (he : E c a) (hJ : JQ c Q) (h2 : J2 c a Q) (hq : Qrel c k Q Q')
    (hp : (c.cpu k).pc = 167) : Ans c a k v Q' := by
  have hpa : (a.cpu k).pc = 106 := by rw [he.pc k, hp]; rfl
  have hQ := hq.same (by omega)
  subst hQ
  have h1 : ¬ inScan (c.cpu k).pc := by unfold inScan; omega
  have h2' : ¬ inScan ((step progQ c k v).cpu k).pc := by
    step_simp hp progQ_eq with [progQL]
    simp [inScan]
  have het : (c.cpu k).l "et" = (a.cpu k).l "p" := by
    rw [(hJ.cpu k).etC (by omega)]; exact (he.locOut k h1 (by decide)).symm
  have hA : Scheduler.Loop.prog[(a.cpu k).pc]? =
      some (.store (Ref.at "state" (.var "p")) (.lit 2)) := by
    rw [hpa, Scheduler.Loop.prog_eq]; rfl
  refine ⟨[v], ?_, ?_⟩
  · show rm.absS (mask (step progQ c k v)) = rm.projS (step Scheduler.Loop.prog a k v)
    rw [mask_step c k v h1 h2']
    refine store_rel rm he (r := Ref.at "state" (.var "et")) (e := .lit 2)
      (by rw [mask_pc, hp, progQ_eq]; rfl) hA rfl ?_ rfl (by rw [mask_pc, hp]; decide)
    show ((mask c).cpu k).l "et" = (a.cpu k).l "p"
    rw [show (mask c).cpu k = c.cpu k from maskC_out h1]; exact het
  · refine h2.frame ?_ (popped_step c k v (popped_out_iff h1 h2'))
    funext x
    refine step_g_frame _ a k v hA (fun r hr hrx => ?_)
    simp [Instr.wref?] at hr
    subst hr
    exact absurd hrx.1 (by decide)

set_option maxRecDepth 100000 in
theorem tbl78 : allAt (fun p ins => matchOK rm Scheduler.Loop.prog p ins) [78] = true := by
  decide +kernel

/-- The pick's `next = THREAD_NONE` is the abstract pick's, and the
scan begins: from here the real `next` is the cursor. -/
theorem ans_78 (he : E c a) (h2 : J2 c a Q) (hq : Qrel c k Q Q') (hp : (c.cpu k).pc = 78) :
    Ans c a k v Q' := by
  have hpa : (a.cpu k).pc = 46 := by rw [he.pc k, hp]; rfl
  have hQ := hq.same (by omega)
  subst hQ
  obtain ⟨ins, hins, hm⟩ := allAt_mem tbl78 (p := (c.cpu k).pc) (by rw [hp]; simp)
  have hA : Scheduler.Loop.prog[(a.cpu k).pc]? =
      some (.assign "next" (.sym "THREAD_NONE" 0)) := by
    rw [hpa, Scheduler.Loop.prog_eq]; rfl
  have hpc' : ((step progQ c k v).cpu k).pc = 79 := by
    step_simp hp progQ_eq with [progQL]
    simp
  have hcomm : mask (step progQ c k v) = step progQ (mask c) k v := by
    refine step_mapCpu maskC progQ c k v (maskC_out (by unfold inScan; omega)) ?_
    step_simp hp progQ_eq with [progQL]
    simp [maskC, inScan, upd_twice]
  refine ⟨[v], ?_, ?_⟩
  · show rm.absS (mask (step progQ c k v)) = rm.projS (step Scheduler.Loop.prog a k v)
    rw [hcomm]
    exact match_rel rm he (by rw [mask_pc]; exact hins) (by rw [mask_pc]; exact hm) hA (by decide)
  · refine h2.frame ?_ (popped_step c k v (fun τ => ?_))
    · funext x
      exact step_g_frame _ a k v hA (fun r hr => by simp [Instr.wref?] at hr)
    · constructor <;> intro h <;> unfold popped at h <;> omega

/-! ## The scan -/

set_option maxHeartbeats 1000000 in
/-- Before the pop, and at the jump after it, a scan step leaves the
CPU's popped thread as it was. -/
theorem popped_scan_k (c : Sys n) (k : Fin n) (v : Nat)
    (hr : (79 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 89) ∨ (c.cpu k).pc = 91) :
    ∀ τ, popped ((step progQ c k v).cpu k) τ ↔ popped (c.cpu k) τ := by
  intro τ
  pc_cases (c.cpu k).pc : 79 .. 92 with hp
  · omega
  · by_cases hc : (c.cpu k).l "pp" < 4 <;>   -- 79
      (step_simp hp progQ_eq with [progQL]; simp [popped, hp, hc])
  · step_simp hp progQ_eq with [progQL]; simp [popped, hp]   -- 80
  · step_simp hp progQ_eq with [progQL]; simp [popped, hp]   -- 81
  · by_cases hc : (c.cpu k).l "next" = 0 <;>   -- 82
      (step_simp hp progQ_eq with [progQL]; simp [popped, hp, hc])
  · step_simp hp progQ_eq with [progQL]; simp [popped, hp]   -- 83
  · step_simp hp progQ_eq with [progQL]; simp [popped, hp]   -- 84
  · step_simp hp progQ_eq with [progQL]; simp [popped, hp]   -- 85
  · step_simp hp progQ_eq with [progQL]; simp [popped, hp]   -- 86
  · step_simp hp progQ_eq with [progQL]; simp [popped, hp]   -- 87
  · by_cases hc : (c.cpu k).l "next" = 0 <;>   -- 88
      (step_simp hp progQ_eq with [progQL]; simp [popped, hp, hc]) <;> omega
  · step_simp hp progQ_eq with [progQL]; simp [popped, hp]   -- 89
  · omega   -- 90
  · step_simp hp progQ_eq with [progQL]; simp [popped, hp]   -- 91
  · omega

/-- The scan: no abstract step. At the pop the thread leaves its FIFO
and is this CPU's popped thread, so the membership word still stands
for it. -/
theorem ans_Sc (he : E c a) (hJ : JQ c Q) (h2 : J2 c a Q) (hq : Qrel c k Q Q')
    (hmem : (c.cpu k).pc ∈ Scpcs) : Ans c a k v Q' := by
  obtain ⟨ins, hins, hchk⟩ := allAt_mem tblSc hmem
  have he' := E_scan he k v hins hchk
  have hr : 79 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 91 := by simp [Scpcs] at hmem; omega
  by_cases h90 : (c.cpu k).pc = 90
  · refine ⟨[], he', ?_⟩
    have hqr : ∀ τ, onQ Q' τ ↔ (onQ Q τ ∧ τ ≠ (c.cpu k).l "next") := by
      unfold Qrel at hq; rw [h90] at hq; simpa using hq
    have hfn := (hJ.cpu k).fnd (Or.inr (Or.inr h90))
    have hk' : ∀ τ, popped ((step progQ c k v).cpu k) τ ↔ τ = (c.cpu k).l "next" := by
      intro τ
      have hnz := hfn.1
      step_simp h90 progQ_eq with [progQL]
      simp only [upd_same, popped]
      constructor
      · rintro ⟨e, -, -⟩; exact e.symm
      · rintro rfl; exact ⟨rfl, hnz, Or.inl trivial⟩
    intro τ
    show a.g "inq" τ ≠ 0 ↔ _
    rw [h2 τ, hqr τ]
    constructor
    · rintro (hon | ⟨j, hj⟩)
      · by_cases e : τ = (c.cpu k).l "next"
        · exact Or.inr ⟨k, (hk' τ).2 e⟩
        · exact Or.inl ⟨hon, e⟩
      · have hjk : j ≠ k := by rintro rfl; unfold popped at hj; omega
        exact Or.inr ⟨j, by rw [step_cpu_other _ _ _ _ _ hjk]; exact hj⟩
    · rintro (⟨hon, -⟩ | ⟨j, hj⟩)
      · exact Or.inl hon
      · by_cases hjk : j = k
        · subst hjk
          rw [(hk' τ).1 hj]
          exact Or.inl ⟨_, hJ.found_mem hfn⟩
        · rw [step_cpu_other _ _ _ _ _ hjk] at hj; exact Or.inr ⟨j, hj⟩
  · have hQ := hq.same (by omega)
    subst hQ
    exact ⟨[], he', h2.frame rfl (popped_step c k v (popped_scan_k c k v (by omega)))⟩

/-- After the pop, the test before the claim: a thread was popped and
the claim is next, or nothing was found and the abstract pick runs to
its end having chosen an idle thread. -/
theorem ans_92 (he : E c a) (h2 : J2 c a Q) (hq : Qrel c k Q Q') (hI : Scheduler.Loop.Inv a)
    (hp : (c.cpu k).pc = 92) : Ans c a k v Q' := by
  have hpa : (a.cpu k).pc = 47 := by rw [he.pc k, hp]; rfl
  have hQ := hq.same (by omega)
  subst hQ
  have hs : inScan (c.cpu k).pc := by unfold inScan; omega
  by_cases hc : (c.cpu k).l "next" = 0
  · refine ⟨[0, 0, 0, 0, 0], ?_, ?_⟩
    · rw [abs_none a k hpa (hI.inqIdle 1 (by decide))]
      step_simp hp progQ_eq with [progQL]
      simp only [hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      refine he.step_k k _ _ _ _ (fun w hw i => (he.word hw i).symm) rfl (he.id k) ?_
      intro x hx
      have h1 : x ≠ "pt" := by rintro rfl; exact absurd hx (by decide)
      have h2 : x ≠ "pq" := by rintro rfl; exact absurd hx (by decide)
      have h3 : x ≠ "mem" := by rintro rfl; exact absurd hx (by decide)
      simp only [upd_apply, h1, h2, h3, ↓reduceIte]
      rw [maskC_out (by simp [inScan]), he.loc k hx]
      by_cases e : x = "next"
      · subst e; rw [maskC_next hs]; exact hc.symm
      · exact maskC_l e
    · rw [abs_none a k hpa (hI.inqIdle 1 (by decide))]
      refine h2.frame rfl (popped_step c k v (fun τ => ?_))
      step_simp hp progQ_eq with [progQL]
      simp [popped, hp, hc]
      omega
  · refine ⟨[], ?_, ?_⟩
    · show E (step progQ c k v) a
      step_simp hp progQ_eq with [progQL]
      simp only [hc, bne_iff_ne, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      refine he.stay_k k _ _ (fun _ _ _ => rfl) (by rw [hp]; rfl) rfl ?_
      intro x _
      simp [maskC, inScan, hp]
    · refine h2.frame rfl (popped_step c k v (fun τ => ?_))
      step_simp hp progQ_eq with [progQL]
      simp [popped, hp, hc]

/-! ## The claim -/

/-- The claim's compare-and-swap is the abstract pick, whole: it
chooses the popped thread and the queue its membership word names,
passes its test, wins its compare-and-swap and clears the word. The
real compare-and-swap wins because the thread is RUNNABLE: its word
is set, and every window in which a set word goes with another state
is an enqueue that has linked the thread and not yet stored its
state, which would have the thread on a FIFO; it is popped, so on
none. -/
theorem ans_93 (he : E c a) (hJ : JQ c Q) (h2 : J2 c a Q) (hq : Qrel c k Q Q')
    (hI : Scheduler.Loop.Inv a) (hB : Scheduler.Loop.Bound a) (hp : (c.cpu k).pc = 93) :
    Ans c a k v Q' := by
  have hpa : (a.cpu k).pc = 47 := by rw [he.pc k, hp]; rfl
  have hQ := hq.same (by omega)
  subst hQ
  have hnz : (c.cpu k).l "next" ≠ 0 := (hJ.cpu k).nz (by omega)
  have hpk : popped (c.cpu k) ((c.cpu k).l "next") := ⟨rfl, hnz, by omega⟩
  have hinq : a.g "inq" ((c.cpu k).l "next") ≠ 0 := (h2 _).2 (Or.inr ⟨k, hpk⟩)
  have hw : Scheduler.Loop.isWorker ((c.cpu k).l "next") := by
    unfold Scheduler.Loop.isWorker
    exact Nat.lt_of_not_le fun hle => hinq (hI.inqIdle _ hle)
  have hrun : a.g "state" ((c.cpu k).l "next") = RUNNABLE := by
    rcases hI.inqS _ hw hinq with h | ⟨j, (⟨ht, hpc⟩ | ⟨ht, hpc⟩) | ⟨hpp, hpc⟩⟩
    · exact h
    · exfalso
      have hjp := phiQ_eq_31 ((he.pc j).symm.trans hpc)
      have hns : ¬ inScan (c.cpu j).pc := by unfold inScan; omega
      have het : (c.cpu j).l "et" = (c.cpu k).l "next" := by
        rw [(hJ.cpu j).etA (by omega), ← he.locOut j hns (by decide)]; exact ht
      have hl := (hJ.cpu j).last (by omega)
      rw [het] at hl
      exact hJ.off k _ hpk _ (mem_of_getLast? hl)
    · exfalso
      have := phiQ_ne_53 (c.cpu j).pc
      rw [← he.pc j] at this
      rcases hpc with h | ⟨h, -⟩ <;> omega
    · exfalso
      have hjp := phiQ_eq_106 ((he.pc j).symm.trans hpc)
      have hns : ¬ inScan (c.cpu j).pc := by unfold inScan; omega
      have het : (c.cpu j).l "et" = (c.cpu k).l "next" := by
        rw [(hJ.cpu j).etC (by omega), ← he.locOut j hns (by decide)]; exact hpp
      have hl := (hJ.cpu j).last (by omega)
      rw [het] at hl
      exact hJ.off k _ hpk _ (mem_of_getLast? hl)
  have hstc : c.g "state" ((c.cpu k).l "next") = 2 := by
    rw [← he.word (w := "state") (by decide)]; exact hrun
  have hτ : (c.cpu k).l "next" ≤ 12 := hB.st _ (by rw [hrun]; decide)
  have hm : a.g "inq" ((c.cpu k).l "next") ≤ 4 := hB.inq _
  obtain ⟨t', ht'⟩ : ∃ t', (c.cpu k).l "next" = t' + 1 := ⟨(c.cpu k).l "next" - 1, by omega⟩
  rw [ht'] at hinq hrun hstc hτ hm hpk
  obtain ⟨m', hm'⟩ : ∃ m', a.g "inq" (t' + 1) = m' + 1 := ⟨a.g "inq" (t' + 1) - 1, by omega⟩
  have hrunA : stepsK Scheduler.Loop.prog k a [t', 0, m', 0, 0, 0, 0, 0, 0, 0, 0] = _ :=
    abs_claim a k t' m' hpa (by omega) (by omega) hm' hrun
  have hk' : ∀ τ, ¬ popped ((step progQ c k v).cpu k) τ := by
    intro τ
    step_simp hp progQ_eq with [progQL]
    simp [popped]
  refine ⟨[t', 0, m', 0, 0, 0, 0, 0, 0, 0, 0], ?_, ?_⟩
  · rw [hrunA]
    step_simp hp progQ_eq with [progQL]
    simp only [ht', hstc, ↓reduceIte]
    refine he.step_k k _ _ _ _ ?_ rfl (he.id k) ?_
    · intro w hw i
      have hne : w ≠ "inq" := by rintro rfl; exact absurd hw (by decide)
      simp [Store.set_def, hne, he.word hw i]
    · intro x hx
      have h1 : x ≠ "pt" := by rintro rfl; exact absurd hx (by decide)
      have h3 : x ≠ "pq" := by rintro rfl; exact absurd hx (by decide)
      have h4 : x ≠ "mem" := by rintro rfl; exact absurd hx (by decide)
      rw [maskC_out (by simp [inScan])]
      by_cases e1 : x = "next"
      · subst e1; simp [upd_apply, ht']
      · by_cases e2 : x = "old"
        · subst e2; simp [upd_apply]
        · simp only [upd_apply, e1, e2, h1, h3, h4, ↓reduceIte]
          exact he.locNe k hx e1
  · rw [hrunA]
    intro τ
    show ((a.g.set "state" (t' + 1) 1).set "inq" (t' + 1) 0) "inq" τ ≠ 0 ↔ _
    by_cases e : τ = t' + 1
    · subst e
      have e0 : ((a.g.set "state" (t' + 1) 1).set "inq" (t' + 1) 0) "inq" (t' + 1) = 0 := by
        simp [Store.set_def]
      rw [e0]
      constructor
      · intro h; exact absurd rfl h
      · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
        · exact absurd hi (hJ.off k _ hpk i)
        · exfalso
          by_cases hjk : j = k
          · subst hjk; exact hk' _ hj
          · rw [step_cpu_other _ _ _ _ _ hjk] at hj
            exact hjk (hJ.one j k _ hj hpk)
    · have e' : ((a.g.set "state" (t' + 1) 1).set "inq" (t' + 1) 0) "inq" τ = a.g "inq" τ := by
        simp [Store.set_def, e]
      rw [e', h2 τ]
      constructor
      · rintro (hon | ⟨j, hj⟩)
        · exact Or.inl hon
        · have hjk : j ≠ k := by rintro rfl; exact e (hj.1.symm.trans ht')
          exact Or.inr ⟨j, by rw [step_cpu_other _ _ _ _ _ hjk]; exact hj⟩
      · rintro (hon | ⟨j, hj⟩)
        · exact Or.inl hon
        · by_cases hjk : j = k
          · subst hjk; exact absurd hj (hk' _)
          · rw [step_cpu_other _ _ _ _ _ hjk] at hj; exact Or.inr ⟨j, hj⟩

/-! ## The simulation -/

theorem E_init : E (init n) (init n) := by
  unfold E
  refine Sys.ext' rfl ?_ rfl
  funext j
  show rm.abs (maskC ((init n).cpu j)) = rm.proj ((init n).cpu j)
  rw [maskC_out (by simp [init, inScan])]
  rfl

theorem rel_init : Rel (init n) (init n) :=
  ⟨E_init, fun _ => [], JQ_init, fun τ => by simp [init, onQ, popped]⟩

/-- Every real step is answered by abstract steps of the same CPU
that keep the relation. -/
theorem rel_step (hn : n ≤ Scheduler.Loop.NCPU) (c a : Sys n) (k : Fin n) (v : Nat)
    (ha : Reach Scheduler.Loop.prog (init n) a) (hr : Rel c a) :
    ∃ a', Reach Scheduler.Loop.prog (init n) a' ∧ Rel (step progQ c k v) a' := by
  obtain ⟨he, Q, hJ, h2⟩ := hr
  obtain ⟨hI, hB⟩ := Scheduler.Loop.bound_reach hn ha
  obtain ⟨Q', hJ', hq⟩ := JQ_step hJ (fresh_of he hJ h2 hI) k v
  have key : Ans c a k v Q' := by
    by_cases hlt : (c.cpu k).pc < 182
    · rcases cover _ hlt with h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact ans_S he h2 hq h
      · exact ans_M he h2 hq h
      · exact ans_Sc he hJ h2 hq h
      · exact ans_28 he h2 hq h
      · exact ans_129 he hJ h2 hq h
      · exact ans_linkA he hJ h2 hq (Or.inl h)
      · exact ans_linkA he hJ h2 hq (Or.inr h)
      · exact ans_linkC he hJ h2 hq (Or.inl h)
      · exact ans_linkC he hJ h2 hq (Or.inr h)
      · exact ans_stateA he hJ h2 hq h
      · exact ans_stateC he hJ h2 hq h
      · exact ans_78 he h2 hq h
      · exact ans_92 he h2 hq hI h
      · exact ans_93 he hJ h2 hq hI hB h
    · have hnone : progQ[(c.cpu k).pc]? = none := by
        apply List.getElem?_eq_none; rw [progQ_length]; omega
      have hs : step progQ c k v = c := by simp only [step, hnone]
      have hQ := hq.same (by omega)
      subst hQ
      exact ⟨[], by rw [hs]; exact he, by rw [hs]; exact h2⟩
  obtain ⟨vs, he', h2'⟩ := key
  exact ⟨stepsK Scheduler.Loop.prog k a vs, ha.stepsK k vs, he', Q', hJ', h2'⟩

/-- PLAN.md, 7b, first stage. Every state the scheduler loop reaches
with the real run queue in its calls is related to a state that
scheduler/loop.lean's abstract program reaches: the loop's words,
pcs, locals and contexts agree, the real queue words are FIFOs, and
the abstract membership word is set exactly of the threads on them
or popped from them. -/
theorem rel_reach (hn : n ≤ Scheduler.Loop.NCPU) {c : Sys n} (h : Reach progQ (init n) c) :
    ∃ a, Reach Scheduler.Loop.prog (init n) a ∧ Rel c a :=
  sim_reach rel_init (fun c a k v _ ha hr => rel_step hn c a k v ha hr) h

/-! No `sorry` beneath the theorem. -/

/-- info: 'Scheduler.Whole.rel_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rel_reach

end Scheduler.Whole
