-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole3_j
import scheduler.whole3_w
import scheduler.loop_bound
import model.Sim
import model.Lag

/-!
# scheduler/whole3_r.lean

The third family's twin of scheduler/whole2_r.lean (PLAN.md, X12b):
that module's statements and proofs over scheduler/whole3.lean's
program, the scheduler loop with the wake list's drain in batches, at
that program's pcs (scheduler/whole3_renum.py is the map), in
`Scheduler.Whole3`. What follows is that module's account with the
names and the pcs this family's: where it says "the second family" it
is this one that is meant, and where it says what the drain does
(that it takes its CPU's whole list and empties it), scheduler/
whole3_live.lean's header is the account that holds: a pass takes the
remainder or the list and makes at most a batch runnable.

scheduler/whole_r.lean over the second family's program: every state
the scheduler loop reaches with the doubly linked run queue and the
wake list in its calls (`prog`, scheduler/whole3.lean) is related to a
state scheduler/loop.lean's abstract program reaches. The relation,
the answers and the proofs are whole_r.lean's. The abstract pc of a pc
(`phi`) is whole_r.lean's of the pc it came from by whole3.lean's
table, a new instruction standing where the old one after it does;
the linearization points are the same instructions (an insert's link
store, the push's exchange, the claim). The twelve new stores in the
enqueues have no abstract step (the drain's two after its tail store
keep its linked thread, as its tail store does), and the pick's four
are inside the scan.

The relation:

* `E`: the two states agree on what the abstract program is about.
  The loop's words (`current`, the CCB slots) are equal; each CPU's
  abstract pc is the map `phi` of its real pc; the loop's locals are
  equal; the saved contexts likewise. This is model/Sim.lean's
  equation of projections, with one adjustment: the real pick uses
  `next` as its scan cursor, so inside the scan the abstract `next`
  is 0 whatever the real one is (`mask`).
* `JQ` (scheduler/whole3_j.lean): the real queue words are FIFOs.
* `JW` (scheduler/whole3_w.lean): the real list words are wake lists.
* `S`: the state words are equal, except of a thread on a wake list
  or a drainer's chain: it is WAKING here and RUNNABLE there.
* `J2`: the abstract membership word of a thread is non-zero exactly
  when the thread is on a real FIFO, popped and not yet claimed, or
  on a wake list or a drainer's chain.
* `LQ`: a thread on a wake list or chain is a worker, is not popped,
  and is on a FIFO only once its drainer has linked it.
* `O`: after the wake's compare-and-swap the two programs agree on
  whether it won (they need not agree on what it read).

So to the abstract loop a wake to another CPU is an arrival. At the
push's exchange the abstract CPU does its whole enqueue: abstractly
the thread is queued and RUNNABLE from then on, while really it is
WAKING and on a list until the drain's enqueue stores RUNNABLE; the
real drain is no abstract step at all. loop.lean's program is used
as it stands: no waker, no word for a thread in flight.

Each real step is answered by abstract steps of the same CPU
(`rel_step`): none, where the real instruction is the queue's or the
list's own business; the same instruction, where it is the loop's;
or the steps a linearization point stands for. An insert's link
store, from an arrival or a yield, is the abstract membership store.
The push's exchange is the abstract enqueue, both stores. The
claim's compare-and-swap is the whole abstract pick. A scan that
finds nothing is an abstract pick that chooses an idle thread and
fails its test.

Most instructions are settled by a check over the program text
(`tblS`, `tblM`, `tblSc`: model/Refine.lean's `stutterOK` and
`matchOK` evaluated at each pc); the rest are argued one by one.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
-- The listing is 249 instructions: a simp that walks it to a pc needs more than the default depth.
set_option maxRecDepth 2000

namespace Scheduler.Whole3
open Model Scheduler.Fifo
open Threads (BLOCKED RUNNING RUNNABLE WAKING)

variable {n : Nat}

/-! ## The map -/

/-- The abstract pc of a real pc. An enqueue from an arrival or a
yield rests at the abstract enqueue's first store until its link
store and at the second until its state store; a push rests at the
first until its exchange; the drain rests after the arrivals; the
pick rests at the abstract pick's start, then its choice, then its
end. -/
def phi (p : Nat) : Nat :=
  if p ≤ 29 then p
  else if p ≤ 51 then 30
  else if p = 52 then 31
  else if p ≤ 55 then 30
  else if p ≤ 59 then 31
  else if p ≤ 62 then 32
  else if p ≤ 65 then 30
  else if p ≤ 67 then 32
  else if p ≤ 69 then p - 35
  else if p ≤ 117 then 35
  else if p ≤ 128 then p - 83
  else if p ≤ 137 then 46
  else if p ≤ 156 then 47
  else if p ≤ 160 then 58
  else if p ≤ 206 then p - 102
  else if p ≤ 226 then 105
  else if p = 227 then 106
  else if p ≤ 230 then 105
  else if p ≤ 234 then 106
  else if p ≤ 237 then 107
  else p - 130

/-- The words and locals the abstract program shares with the real
one. The state word is not among them (`S` relates it), nor is `old`
(`O` does). -/
def keptW : List String :=
  ["current", "pcount", "prev", "prevst", "next", "idle", "blk", "need_resched", "slice"]
def keptL : List String :=
  ["me", "self", "fresh", "more", "cur", "idl", "nc", "lim", "q", "off", "rnd", "keep", "st", "dosw",
   "op", "sq", "p", "pst", "n", "lk", "t", "next"]

def rm : RMap := { keepW := fun w => keptW.contains w, keepL := fun x => keptL.contains x, φ := phi }
/-- The same map without `next`: what the scan's instructions keep. -/
def rmS : RMap :=
  { keepW := fun w => keptW.contains w, keepL := fun x => keptL.contains x && x != "next", φ := phi }

/-- Inside the pick's scan, where `next` is its cursor. -/
def inScan (p : Nat) : Prop := 138 ≤ p ∧ p ≤ 156

instance : DecidablePred inScan := fun p => by unfold inScan; exact inferInstance

/-- A CPU as the abstract program sees it: no `next` inside the scan. -/
def maskC (c : Cpu) : Cpu := if inScan c.pc then { c with l := upd c.l "next" 0 } else c

abbrev mask (s : Sys n) : Sys n := mapCpu maskC s

/-- The states agree on the loop's words, pcs, locals and contexts. -/
def E (c a : Sys n) : Prop := rm.absS (mask c) = rm.projS a

/-- The state words: equal, except of a thread on a wake list or a
drainer's chain, WAKING here and RUNNABLE there. -/
def S (c a : Sys n) (L : Lists n) : Prop :=
  ∀ τ, (L.mem τ → c.g "state" τ = WAKING ∧ a.g "state" τ = RUNNABLE) ∧
       (¬ L.mem τ → a.g "state" τ = c.g "state" τ)

/-- After the wake's compare-and-swap, whether it won. -/
def O (c a : Sys n) : Prop :=
  ∀ k, (c.cpu k).pc = 26 → ((c.cpu k).l "old" = 0 ↔ (a.cpu k).l "old" = 0)

/-- The membership word against the real queues and lists. -/
def J2 (c a : Sys n) (Q : Nat → List Nat) (L : Lists n) : Prop :=
  ∀ τ, a.g "inq" τ ≠ 0 ↔ (onQ Q τ ∨ (∃ k, popped (c.cpu k) τ) ∨ L.mem τ)

/-- The drain's enqueue has linked `τ` and not yet stored its state. -/
def linkedB (c : Cpu) (τ : Nat) : Prop := c.l "et" = τ ∧ (c.pc = 101 ∨ (105 ≤ c.pc ∧ c.pc ≤ 108))

/-- A thread on a wake list or chain: a worker, not popped, and on a
FIFO only once its drainer has linked it. -/
def LQ (c : Sys n) (Q : Nat → List Nat) (L : Lists n) : Prop :=
  ∀ τ, L.mem τ → Scheduler.Loop.isWorker τ ∧ (∀ k, ¬ popped (c.cpu k) τ) ∧
    (onQ Q τ → ∃ k, linkedB (c.cpu k) τ)

/-- The simulation relation. -/
def Rel (c a : Sys n) : Prop :=
  E c a ∧ O c a ∧ ∃ Q L, JQ c Q ∧ JW c L ∧ S c a L ∧ J2 c a Q L ∧ LQ c Q L

/-! ## What `E` says -/

theorem maskC_pc (c : Cpu) : (maskC c).pc = c.pc := by unfold maskC; split <;> rfl
theorem maskC_id (c : Cpu) : (maskC c).id = c.id := by unfold maskC; split <;> rfl
theorem maskC_out {c : Cpu} (h : ¬ inScan c.pc) : maskC c = c := by unfold maskC; simp [h]
theorem maskC_l {c : Cpu} {x : String} (hx : x ≠ "next") : (maskC c).l x = c.l x := by
  unfold maskC; split <;> simp [upd, hx]
theorem maskC_next {c : Cpu} (h : inScan c.pc) : (maskC c).l "next" = 0 := by
  unfold maskC; simp [h]

variable {c a : Sys n}

theorem E.pc (h : E c a) (k : Fin n) : (a.cpu k).pc = phi (c.cpu k).pc :=
  (rel_pc rm h k).trans (congrArg phi (maskC_pc _))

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

def scanB (p : Nat) : Bool := decide (138 ≤ p) && decide (p ≤ 156)

theorem scanB_iff (p : Nat) : scanB p = true ↔ inScan p := by simp [scanB, inScan]

/-- The instruction does not write the state word. -/
def noState (ins : Instr) : Bool :=
  match ins.wref? with
  | some r => r.name != "state"
  | none => true

/-- The instruction does not write the membership word. -/
def noInq (ins : Instr) : Bool :=
  match ins.wref? with
  | some r => r.name != "inq"
  | none => true

/-- Where the drain's enqueue holds a linked thread. -/
def lbB (p : Nat) : Bool := p == 101 || (decide (105 ≤ p) && decide (p ≤ 108))

/-- A real instruction with no abstract step, outside the scan, not
leading to the test of the wake's compare-and-swap. -/
def chkS (p : Nat) (ins : Instr) : Bool :=
  stutterOK rm p ins && !scanB p && (ins.succs p).all (fun q => !scanB q && q != 26)

/-- Such an instruction that also leaves the state word, the witness
and the drain's linked thread alone. -/
def pureS (p : Nat) (ins : Instr) : Bool :=
  noState ins && !lbB p && (ins.succs p).all (fun q => !lbB q)

/-- A real instruction that is the abstract one, outside the scan and
the drain's enqueue; the abstract one leaves the membership word
alone. -/
def chkM (p : Nat) (ins : Instr) : Bool :=
  matchOK rm Scheduler.Loop.prog p ins && ins.plain && !scanB p && !lbB p &&
  (ins.succs p).all (fun q => !scanB q && !lbB q) &&
  (match Scheduler.Loop.prog[phi p]? with
   | some insA => noInq insA
   | none => false)

/-- Such an instruction where neither side writes the state word, not
leading to the test of the wake's compare-and-swap. -/
def pureM (p : Nat) (ins : Instr) : Bool :=
  noState ins && (ins.succs p).all (fun q => q != 26) &&
  (match Scheduler.Loop.prog[phi p]? with
   | some insA => noState insA
   | none => false)

/-- A real instruction inside the scan, staying in it. -/
def chkSc (p : Nat) (ins : Instr) : Bool :=
  stutterOK rmS p ins && scanB p && (ins.succs p).all scanB && noState ins

def Spcs : List Nat :=
  [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54,
   56, 57, 58, 60, 61, 62, 63, 64, 66, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84,
   85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106,
   107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 129, 130, 131, 132, 133, 134, 135, 136,
   157, 158, 159, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222,
   223, 224, 225, 227, 228, 229, 231, 232, 233, 235, 236]

def SpurePcs : List Nat :=
  [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54,
   56, 57, 58, 60, 61, 62, 63, 64, 66, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84,
   85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 102, 103, 109, 110, 111, 112, 113,
   114, 115, 116, 117, 129, 130, 131, 132, 133, 134, 135, 136, 157, 158, 159, 207, 208, 209, 210,
   211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 227, 228, 229, 231,
   232, 233, 235, 236]

def Mpcs : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
   27, 29, 67, 68, 69, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 160, 161, 162, 163,
   164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182,
   183, 184, 185, 186, 187, 188, 189, 190, 191, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202,
   203, 204, 205, 206, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248]

def MpurePcs : List Nat :=
  [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 29,
   67, 68, 69, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 160, 161, 162, 163, 164, 165,
   166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184,
   185, 186, 187, 188, 189, 190, 191, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204,
   205, 206, 237, 238, 240, 241, 242, 243, 244, 245, 246, 247, 248]

def Scpcs : List Nat :=
  [138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154]

set_option maxRecDepth 100000 in
theorem tblS : allAt chkS Spcs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem tblSp : allAt pureS SpurePcs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem tblM : allAt chkM Mpcs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem tblMp : allAt pureM MpurePcs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem tblSc : allAt chkSc Scpcs = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- Every pc of the program is in a class or argued by name. -/
theorem cover : ∀ p, p < 249 →
    p ∈ Spcs ∨ p ∈ Mpcs ∨ p ∈ Scpcs ∨ p = 26 ∨ p = 28 ∨ p = 192 ∨ p = 51 ∨ p = 55 ∨ p = 226 ∨
    p = 230 ∨ p = 59 ∨ p = 234 ∨ p = 65 ∨ p = 137 ∨ p = 155 ∨ p = 156 := by decide +kernel

set_option maxRecDepth 100000 in
/-- The classes' pcs against the pcs that change a witness. -/
theorem Spcs_sub : ∀ p ∈ Spcs,
    p ∈ SpurePcs ∨ p = 100 ∨ p = 101 ∨ p = 104 ∨ (p = 105 ∨ p = 106 ∨ p = 107) ∨ p = 108 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem Mpcs_sub : ∀ p ∈ Mpcs, p ∈ MpurePcs ∨ p = 3 ∨ p = 25 ∨ p = 239 := by decide +kernel
set_option maxRecDepth 100000 in
theorem Spure_ne : ∀ p ∈ SpurePcs,
    p ≠ 51 ∧ p ≠ 55 ∧ p ≠ 100 ∧ p ≠ 104 ∧ p ≠ 226 ∧ p ≠ 230 ∧ p ≠ 149 ∧ p ≠ 65 ∧ p ≠ 108 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem Mpcs_ne : ∀ p ∈ Mpcs,
    p ≠ 51 ∧ p ≠ 55 ∧ p ≠ 100 ∧ p ≠ 104 ∧ p ≠ 226 ∧ p ≠ 230 ∧ p ≠ 149 ∧ p ≠ 65 ∧ p ≠ 108 := by
  decide +kernel

/-! ## The classes -/

/-- Where the drain's enqueue holds a linked thread. -/
def lbP (p : Nat) : Prop := p = 101 ∨ (105 ≤ p ∧ p ≤ 108)

theorem lbB_iff (p : Nat) : lbB p = true ↔ lbP p := by simp [lbB, lbP, or_assoc]

theorem not_popped_out {c : Cpu} (h : ¬ inScan c.pc) (τ : Nat) : ¬ popped c τ := by
  intro hp; unfold popped at hp; unfold inScan at h; omega

theorem not_linkedB_out {c : Cpu} (h : ¬ lbP c.pc) (τ : Nat) : ¬ linkedB c τ :=
  fun hl => h hl.2

/-- A step leaves alone a word its instruction does not write. -/
theorem step_word_frame {P : List Instr} {s : Sys n} {k : Fin n} {v : Nat} {ins : Instr}
    (hins : P[(s.cpu k).pc]? = some ins) {w : String}
    (hw : ∀ r, ins.wref? = some r → r.name ≠ w) : (step P s k v).g w = s.g w := by
  funext x
  exact step_g_frame P s k v hins (fun r hr hrx => hw r hr hrx.1.symm)

theorem noState_ne {ins : Instr} (h : noState ins = true) :
    ∀ r, ins.wref? = some r → r.name ≠ "state" := by
  intro r hr; simp [noState, hr] at h; exact h

theorem noInq_ne {ins : Instr} (h : noInq ins = true) :
    ∀ r, ins.wref? = some r → r.name ≠ "inq" := by
  intro r hr; simp [noInq, hr] at h; exact h

/-- A real instruction with no abstract step. -/
theorem E_stutter (he : E c a) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : prog[(c.cpu k).pc]? = some ins) (hchk : chkS (c.cpu k).pc ins = true) :
    E (step prog c k v) a ∧ ¬ inScan (c.cpu k).pc ∧ ¬ inScan ((step prog c k v).cpu k).pc ∧
    ((step prog c k v).cpu k).pc ≠ 26 := by
  simp only [chkS, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, List.all_eq_true] at hchk
  obtain ⟨⟨hst, hns⟩, hsucc⟩ := hchk
  have hef : ins.effectFree rm = true := by
    simp only [stutterOK, Bool.and_eq_true] at hst; exact hst.1
  have hpl := effectFree_plain hef
  have hmem := step_pc_succs (v := v) hins hpl
  have h1 : ¬ inScan (c.cpu k).pc := fun h => by
    rw [(scanB_iff _).2 h] at hns; exact absurd hns (by decide)
  have h2 : ¬ inScan ((step prog c k v).cpu k).pc := fun h => by
    have := (hsucc _ hmem).1
    rw [(scanB_iff _).2 h] at this; exact absurd this (by decide)
  refine ⟨?_, h1, h2, (hsucc _ hmem).2⟩
  unfold E
  rw [mask_step c k v h1 h2]
  exact stutter_rel rm he (by rw [mask_pc]; exact hins) (by rw [mask_pc]; exact hst)

/-- A real instruction that is the abstract one. The abstract step
leaves the membership word alone. -/
theorem E_match (he : E c a) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : prog[(c.cpu k).pc]? = some ins) (hchk : chkM (c.cpu k).pc ins = true) :
    E (step prog c k v) (step Scheduler.Loop.prog a k v) ∧
    (step Scheduler.Loop.prog a k v).g "inq" = a.g "inq" ∧
    ¬ inScan (c.cpu k).pc ∧ ¬ inScan ((step prog c k v).cpu k).pc ∧
    ¬ lbP (c.cpu k).pc ∧ ¬ lbP ((step prog c k v).cpu k).pc := by
  simp only [chkM, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨hm, hpl⟩, hns⟩, hnl⟩, hsucc⟩, hni⟩ := hchk
  obtain ⟨insA, hA, hk⟩ := matchOK_abs hm
  have hA' : Scheduler.Loop.prog[(a.cpu k).pc]? = some insA := by rw [he.pc k]; exact hA
  have hmem := step_pc_succs (v := v) hins hpl
  have h1 : ¬ inScan (c.cpu k).pc := fun h => by
    rw [(scanB_iff _).2 h] at hns; exact absurd hns (by decide)
  have h2 : ¬ inScan ((step prog c k v).cpu k).pc := fun h => by
    have := (hsucc _ hmem).1
    rw [(scanB_iff _).2 h] at this; exact absurd this (by decide)
  have h3 : ¬ lbP (c.cpu k).pc := fun h => by
    rw [(lbB_iff _).2 h] at hnl; exact absurd hnl (by decide)
  have h4 : ¬ lbP ((step prog c k v).cpu k).pc := fun h => by
    have := (hsucc _ hmem).2
    rw [(lbB_iff _).2 h] at this; exact absurd this (by decide)
  refine ⟨?_, ?_, h1, h2, h3, h4⟩
  · unfold E
    rw [mask_step c k v h1 h2]
    exact match_rel rm he (by rw [mask_pc]; exact hins) (by rw [mask_pc]; exact hm) hA' hk
  · have e : Scheduler.Loop.prog[phi (c.cpu k).pc]? = some insA := hA
    rw [e] at hni
    exact step_word_frame hA' (noInq_ne hni)

/-- In the scan, a masked CPU is the CPU without `next`. -/
theorem abs_mask_scan {c : Cpu} (h : inScan c.pc) : rm.abs (maskC c) = rmS.abs c := by
  refine Cpu.ext' ?_ ?_ ?_
  · show phi (maskC c).pc = phi c.pc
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
    (hins : prog[(c.cpu k).pc]? = some ins) (hchk : chkSc (c.cpu k).pc ins = true) :
    E (step prog c k v) a ∧ inScan ((step prog c k v).cpu k).pc ∧
    (step prog c k v).g "state" = c.g "state" := by
  simp only [chkSc, Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨⟨⟨hst, hs1⟩, hsucc⟩, hnst⟩ := hchk
  have hef : ins.effectFree rmS = true := by
    simp only [stutterOK, Bool.and_eq_true] at hst; exact hst.1
  have hpl := effectFree_plain hef
  have h1 : inScan (c.cpu k).pc := (scanB_iff _).1 hs1
  have h2 : inScan ((step prog c k v).cpu k).pc :=
    (scanB_iff _).1 (hsucc _ (step_pc_succs (v := v) hins hpl))
  have hst' : rmS.absS (step prog c k v) = rmS.absS c := stutter_sound rmS hins hst
  have key : rm.absS (mask (step prog c k v)) = rm.absS (mask c) := by
    refine Sys.ext' ?_ ?_ ?_
    · have hg : rmS.store (step prog c k v).g = rmS.store c.g := congrArg Sys.g hst'
      exact hg
    · funext j
      by_cases hj : j = k
      · subst hj
        show rm.abs (maskC ((step prog c j v).cpu j)) = rm.abs (maskC (c.cpu j))
        rw [abs_mask_scan h2, abs_mask_scan h1]
        exact congrFun (congrArg Sys.cpu hst') j
      · show rm.abs (maskC ((step prog c k v).cpu j)) = rm.abs (maskC (c.cpu j))
        rw [step_cpu_other _ _ _ _ _ hj]
    · show (fun t => rm.absT ((step prog c k v).ctx t)) = fun t => rm.absT (c.ctx t)
      rw [step_ctx_plain hins hpl]
  exact ⟨key.trans he, h2, step_word_frame hins (noState_ne hnst)⟩

/-! ## The frames of the relation's other parts -/

theorem O.frame {c' a' : Sys n} {k : Fin n} (h : O c a)
    (hc : ∀ j, j ≠ k → c'.cpu j = c.cpu j) (ha : ∀ j, j ≠ k → a'.cpu j = a.cpu j)
    (hk : (c'.cpu k).pc ≠ 26) : O c' a' := by
  intro j hj
  by_cases e : j = k
  · subst e; exact absurd hj hk
  · rw [hc j e] at hj ⊢; rw [ha j e]; exact h j hj

theorem S.frame {c' a' : Sys n} {L L' : Lists n} (h : S c a L)
    (hc : c'.g "state" = c.g "state") (ha : a'.g "state" = a.g "state")
    (hL : ∀ τ, L'.mem τ ↔ L.mem τ) : S c' a' L' := by
  intro τ
  rw [hc, ha]
  exact ⟨fun hm => (h τ).1 ((hL τ).1 hm), fun hm => (h τ).2 (fun hm' => hm ((hL τ).2 hm'))⟩

/-- Both sides store the same value in the state word of a thread on
no list. -/
theorem S.store {c' a' : Sys n} {L L' : Lists n} (h : S c a L) {i x : Nat}
    (hc : ∀ τ, c'.g "state" τ = if τ = i then x else c.g "state" τ)
    (ha : ∀ τ, a'.g "state" τ = if τ = i then x else a.g "state" τ)
    (hi : ¬ L.mem i) (hL : ∀ τ, L'.mem τ ↔ L.mem τ) : S c' a' L' := by
  intro τ
  by_cases e : τ = i
  · subst e
    have hc' : c'.g "state" τ = x := by rw [hc τ]; simp
    have ha' : a'.g "state" τ = x := by rw [ha τ]; simp
    rw [hc', ha']
    exact ⟨fun hm => absurd ((hL _).1 hm) hi, fun _ => rfl⟩
  · have hc' : c'.g "state" τ = c.g "state" τ := by rw [hc τ]; simp [e]
    have ha' : a'.g "state" τ = a.g "state" τ := by rw [ha τ]; simp [e]
    rw [hc', ha']
    exact ⟨fun hm => (h τ).1 ((hL τ).1 hm), fun hm => (h τ).2 (fun hm' => hm ((hL τ).2 hm'))⟩

theorem J2.frame {c' a' : Sys n} {Q : Nat → List Nat} {L L' : Lists n} (h : J2 c a Q L)
    (hinq : a'.g "inq" = a.g "inq")
    (hpop : ∀ j τ, popped (c'.cpu j) τ ↔ popped (c.cpu j) τ)
    (hL : ∀ τ, L'.mem τ ↔ L.mem τ) : J2 c' a' Q L' := by
  intro τ
  rw [hinq, h τ, hL τ]
  constructor
  · rintro (hq | ⟨j, hj⟩ | hm)
    · exact Or.inl hq
    · exact Or.inr (Or.inl ⟨j, (hpop j τ).2 hj⟩)
    · exact Or.inr (Or.inr hm)
  · rintro (hq | ⟨j, hj⟩ | hm)
    · exact Or.inl hq
    · exact Or.inr (Or.inl ⟨j, (hpop j τ).1 hj⟩)
    · exact Or.inr (Or.inr hm)

theorem LQ.frame {c' : Sys n} {Q : Nat → List Nat} {L L' : Lists n} (h : LQ c Q L)
    (hpop : ∀ j τ, popped (c'.cpu j) τ ↔ popped (c.cpu j) τ)
    (hlb : ∀ j τ, linkedB (c'.cpu j) τ ↔ linkedB (c.cpu j) τ)
    (hL : ∀ τ, L'.mem τ ↔ L.mem τ) : LQ c' Q L' := by
  intro τ hm
  obtain ⟨hw, hnp, hq⟩ := h τ ((hL τ).1 hm)
  refine ⟨hw, fun j hj => hnp j ((hpop j τ).1 hj), fun hon => ?_⟩
  obtain ⟨j, hj⟩ := hq hon
  exact ⟨j, (hlb j τ).2 hj⟩

/-- A per-CPU fact that a step of `k` leaves as it was. -/
theorem same_step {P : List Instr} {R : Cpu → Nat → Prop} (c : Sys n) (k : Fin n) (v : Nat)
    (hk : ∀ τ, R ((step P c k v).cpu k) τ ↔ R (c.cpu k) τ) :
    ∀ j τ, R ((step P c k v).cpu j) τ ↔ R (c.cpu j) τ := by
  intro j τ
  by_cases hj : j = k
  · subst hj; exact hk τ
  · rw [step_cpu_other _ _ _ _ _ hj]

theorem popped_out_iff {c c' : Cpu} (h1 : ¬ inScan c.pc) (h2 : ¬ inScan c'.pc) (τ : Nat) :
    popped c' τ ↔ popped c τ :=
  ⟨fun h => absurd h (not_popped_out h2 τ), fun h => absurd h (not_popped_out h1 τ)⟩

theorem linkedB_out_iff {c c' : Cpu} (h1 : ¬ lbP c.pc) (h2 : ¬ lbP c'.pc) (τ : Nat) :
    linkedB c' τ ↔ linkedB c τ :=
  ⟨fun h => absurd h (not_linkedB_out h2 τ), fun h => absurd h (not_linkedB_out h1 τ)⟩

theorem Qrel.same {k : Fin n} {Q Q' : Nat → List Nat} (h : Qrel c k Q Q')
    (hne : (c.cpu k).pc ≠ 51 ∧ (c.cpu k).pc ≠ 55 ∧ (c.cpu k).pc ≠ 100 ∧ (c.cpu k).pc ≠ 104 ∧
           (c.cpu k).pc ≠ 226 ∧ (c.cpu k).pc ≠ 230 ∧ (c.cpu k).pc ≠ 149) : Q' = Q := by
  unfold Qrel at h
  split at h
  · omega
  · split at h
    · omega
    · exact h

theorem Lrel.mem_same {k : Fin n} {L L' : Lists n} (h : Lrel c k L L')
    (hne : (c.cpu k).pc ≠ 65 ∧ (c.cpu k).pc ≠ 108) : ∀ τ, L'.mem τ ↔ L.mem τ := by
  unfold Lrel at h
  split at h
  · omega
  · split at h
    · omega
    · exact h

/-- What a real step needs of the abstract side: abstract steps of the
same CPU after which every part of the relation that speaks of the
abstract state holds again. -/
def Ans (c a : Sys n) (k : Fin n) (v : Nat) (Q' : Nat → List Nat) (L' : Lists n) : Prop :=
  ∃ vs, E (step prog c k v) (stepsK Scheduler.Loop.prog k a vs) ∧
        O (step prog c k v) (stepsK Scheduler.Loop.prog k a vs) ∧
        S (step prog c k v) (stepsK Scheduler.Loop.prog k a vs) L' ∧
        J2 (step prog c k v) (stepsK Scheduler.Loop.prog k a vs) Q' L' ∧
        LQ (step prog c k v) Q' L'

variable {k : Fin n} {v : Nat} {Q Q' : Nat → List Nat} {L L' : Lists n}

/-- A real instruction of the queue's or the list's own, changing no
witness: no abstract step. -/
theorem ans_Sp (he : E c a) (hO : O c a) (hS : S c a L) (h2 : J2 c a Q L) (hLQ : LQ c Q L)
    (hq : Qrel c k Q Q') (hl : Lrel c k L L') (hmem : (c.cpu k).pc ∈ SpurePcs)
    (hmemS : (c.cpu k).pc ∈ Spcs) : Ans c a k v Q' L' := by
  obtain ⟨ins, hins, hchk⟩ := allAt_mem tblS hmemS
  obtain ⟨ins', hins', hpure⟩ := allAt_mem tblSp hmem
  have e := Option.some.inj (hins.symm.trans hins')
  subst e
  obtain ⟨he', h1, h2', h26⟩ := E_stutter he k v hins hchk
  simp only [pureS, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hpure
  obtain ⟨⟨hnst, hlb1⟩, hlb2⟩ := hpure
  have hpl : ins.plain = true := by
    simp only [chkS, stutterOK, Bool.and_eq_true] at hchk
    exact effectFree_plain hchk.1.1.1
  have h3 : ¬ lbP (c.cpu k).pc := fun h => by
    rw [(lbB_iff _).2 h] at hlb1; exact absurd hlb1 (by decide)
  have h4 : ¬ lbP ((step prog c k v).cpu k).pc := fun h => by
    have := hlb2 _ (step_pc_succs (v := v) hins hpl)
    rw [(lbB_iff _).2 h] at this; exact absurd this (by decide)
  have hne := Spure_ne _ hmem
  have hQ := hq.same (by omega)
  subst hQ
  have hL := hl.mem_same (by omega)
  have hpop := same_step (R := popped) c k v (popped_out_iff h1 h2')
  have hlbs := same_step (R := linkedB) c k v (linkedB_out_iff h3 h4)
  exact ⟨[], he', hO.frame (fun j hj => step_cpu_other _ _ _ _ _ hj) (fun _ _ => rfl) h26,
    hS.frame (step_word_frame hins (noState_ne hnst)) rfl hL, h2.frame rfl hpop hL,
    hLQ.frame hpop hlbs hL⟩

/-- A real instruction that is the loop's, neither side writing the
state word: the same abstract instruction. -/
theorem ans_Mp (he : E c a) (hO : O c a) (hS : S c a L) (h2 : J2 c a Q L) (hLQ : LQ c Q L)
    (hq : Qrel c k Q Q') (hl : Lrel c k L L') (hmem : (c.cpu k).pc ∈ MpurePcs)
    (hmemM : (c.cpu k).pc ∈ Mpcs) : Ans c a k v Q' L' := by
  obtain ⟨ins, hins, hchk⟩ := allAt_mem tblM hmemM
  obtain ⟨ins', hins', hpure⟩ := allAt_mem tblMp hmem
  have e := Option.some.inj (hins.symm.trans hins')
  subst e
  obtain ⟨he', hinq, h1, h2', h3, h4⟩ := E_match he k v hins hchk
  simp only [pureM, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hpure
  obtain ⟨⟨hnst, h26⟩, hnA⟩ := hpure
  have hpl : ins.plain = true := by
    simp only [chkM, Bool.and_eq_true] at hchk
    exact hchk.1.1.1.1.2
  cases hA : Scheduler.Loop.prog[phi (c.cpu k).pc]? with
  | none => rw [hA] at hnA; simp at hnA
  | some insA =>
    rw [hA] at hnA
    have hA' : Scheduler.Loop.prog[(a.cpu k).pc]? = some insA := by rw [he.pc k]; exact hA
    have hne := Mpcs_ne _ hmemM
    have hQ := hq.same (by omega)
    subst hQ
    have hL := hl.mem_same (by omega)
    have hpop := same_step (R := popped) c k v (popped_out_iff h1 h2')
    have hlbs := same_step (R := linkedB) c k v (linkedB_out_iff h3 h4)
    exact ⟨[v], he', hO.frame (fun j hj => step_cpu_other _ _ _ _ _ hj)
        (fun j hj => step_cpu_other _ _ _ _ _ hj) (h26 _ (step_pc_succs (v := v) hins hpl)),
      hS.frame (step_word_frame hins (noState_ne hnst)) (step_word_frame hA' (noState_ne hnA)) hL,
      h2.frame hinq hpop hL, hLQ.frame hpop hlbs hL⟩

/-! ## One CPU's step, pointwise -/

/-- CPU `k` alone moves on both sides, and the new states agree. -/
theorem E.step_k (he : E c a) (k : Fin n) (g' ga' : Store) (c' a' : Cpu)
    (hg : ∀ w, rm.keepW w = true → ∀ i, g' w i = ga' w i)
    (hpc : a'.pc = phi c'.pc) (hid : a'.id = c'.id)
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
      · show phi (maskC c').pc = a'.pc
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
    (hpc : phi c'.pc = phi (c.cpu k).pc) (hid : c'.id = (c.cpu k).id)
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

/-- The abstract enqueue, both stores: what a push's exchange stands
for. -/
theorem abs_push (a : Sys n) (k : Fin n) (hpa : (a.cpu k).pc = 30) :
    stepsK Scheduler.Loop.prog k a [0, 0] =
      { g := (a.g.set "inq" ((a.cpu k).l "t") ((a.cpu k).l "me" + 1)).set "state" ((a.cpu k).l "t") 2,
        cpu := upd a.cpu k { pc := 32, id := (a.cpu k).id, l := (a.cpu k).l },
        ctx := a.ctx } := by
  simp [stepsK_cons, stepsK_nil, step, Scheduler.Loop.prog_eq, hpa, execInstr, Expr.eval, Cond.eval,
    Ref.eval, Ref.at, upd_twice, Scheduler.Loop.inqOf, Scheduler.Loop.stateOf]

/-! ## The map, inverted where it matters -/

/-- Past the program the map is a shift. -/
theorem phi_big {p : Nat} (h : 238 ≤ p) : phi p = p - 130 := by
  unfold phi
  simp only [show ¬ p ≤ 29 from by omega, show ¬ p ≤ 51 from by omega, show ¬ p = 52 from by omega,
    show ¬ p ≤ 55 from by omega, show ¬ p ≤ 59 from by omega, show ¬ p ≤ 62 from by omega,
    show ¬ p ≤ 65 from by omega, show ¬ p ≤ 67 from by omega, show ¬ p ≤ 69 from by omega,
    show ¬ p ≤ 117 from by omega, show ¬ p ≤ 128 from by omega, show ¬ p ≤ 137 from by omega,
    show ¬ p ≤ 156 from by omega, show ¬ p ≤ 160 from by omega, show ¬ p ≤ 206 from by omega,
    show ¬ p ≤ 226 from by omega, show ¬ p = 227 from by omega, show ¬ p ≤ 230 from by omega,
    show ¬ p ≤ 234 from by omega, show ¬ p ≤ 237 from by omega, ↓reduceIte]

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 1024 in
/-- The map at the program's pcs, by evaluation. -/
theorem phi_tbl : ∀ p, p < 249 →
    (((33 ≤ p ∧ p ≤ 51) ∨ (53 ≤ p ∧ p ≤ 55) ∨ p = 64 ∨ p = 65) → phi p = 30) ∧
    (((208 ≤ p ∧ p ≤ 226) ∨ (228 ≤ p ∧ p ≤ 230)) → phi p = 105) ∧
    (phi p = 31 → p = 52 ∨ (56 ≤ p ∧ p ≤ 58) ∨ p = 59) ∧
    (phi p = 106 → p = 227 ∨ (231 ≤ p ∧ p ≤ 233) ∨ p = 234) ∧
    phi p ≠ 53 ∧ phi p ≠ 54 := by decide +kernel

theorem phi_siteA {p : Nat} (h : (33 ≤ p ∧ p ≤ 51) ∨ (53 ≤ p ∧ p ≤ 55) ∨ p = 64 ∨ p = 65) :
    phi p = 30 := (phi_tbl p (by omega)).1 h

theorem phi_siteC {p : Nat} (h : (208 ≤ p ∧ p ≤ 226) ∨ (228 ≤ p ∧ p ≤ 230)) : phi p = 105 :=
  (phi_tbl p (by omega)).2.1 h

theorem phi_eq_31 {p : Nat} (h : phi p = 31) : p = 52 ∨ (56 ≤ p ∧ p ≤ 58) ∨ p = 59 := by
  by_cases hlt : p < 249
  · exact (phi_tbl p hlt).2.2.1 h
  · rw [phi_big (by omega)] at h; omega

theorem phi_eq_106 {p : Nat} (h : phi p = 106) : p = 227 ∨ (231 ≤ p ∧ p ≤ 233) ∨ p = 234 := by
  by_cases hlt : p < 249
  · exact (phi_tbl p hlt).2.2.2.1 h
  · rw [phi_big (by omega)] at h; omega

theorem phi_ne_53 (p : Nat) : phi p ≠ 53 ∧ phi p ≠ 54 := by
  by_cases hlt : p < 249
  · exact (phi_tbl p hlt).2.2.2.2
  · rw [phi_big (by omega)]; omega

/-! ## Assembling an answer from frames -/

/-- A real step that changes no witness and writes no state word,
answered by abstract steps that write neither the state nor the
membership word. -/
theorem ans_frame {vs : List Nat} (hO : O c a) (hS : S c a L) (h2 : J2 c a Q L) (hLQ : LQ c Q L)
    (hq : Qrel c k Q Q') (hl : Lrel c k L L')
    (hne : (c.cpu k).pc ≠ 51 ∧ (c.cpu k).pc ≠ 55 ∧ (c.cpu k).pc ≠ 100 ∧ (c.cpu k).pc ≠ 104 ∧
           (c.cpu k).pc ≠ 226 ∧ (c.cpu k).pc ≠ 230 ∧ (c.cpu k).pc ≠ 149 ∧ (c.cpu k).pc ≠ 65 ∧
           (c.cpu k).pc ≠ 108)
    (hE : E (step prog c k v) (stepsK Scheduler.Loop.prog k a vs))
    (h26 : ((step prog c k v).cpu k).pc ≠ 26)
    (hpop : ∀ τ, popped ((step prog c k v).cpu k) τ ↔ popped (c.cpu k) τ)
    (hlb : ∀ τ, linkedB ((step prog c k v).cpu k) τ ↔ linkedB (c.cpu k) τ)
    (hst : (step prog c k v).g "state" = c.g "state")
    (hsta : (stepsK Scheduler.Loop.prog k a vs).g "state" = a.g "state")
    (hinq : (stepsK Scheduler.Loop.prog k a vs).g "inq" = a.g "inq") : Ans c a k v Q' L' := by
  have hQ := hq.same (by omega)
  subst hQ
  have hL := hl.mem_same (by omega)
  have hpop' := same_step (R := popped) c k v hpop
  have hlb' := same_step (R := linkedB) c k v hlb
  exact ⟨vs, hE, hO.frame (fun j hj => step_cpu_other _ _ _ _ _ hj)
      (fun j hj => stepsK_cpu_other _ _ _ hj _ _) h26,
    hS.frame hst hsta hL, h2.frame hinq hpop' hL, hLQ.frame hpop' hlb' hL⟩

/-! ## What the queue and the list need of their callers -/

/-- A thread being enqueued is on no FIFO and not popped. From an
arrival or a yield: the abstract enqueue is at its first store, where
the loop's invariant has the membership word 0. From the drain: the
thread is on the drainer's chain, and a thread on a chain is on a
FIFO only once its drainer has linked it. -/
theorem fresh_of (he : E c a) (hJ : JQ c Q) (hW : JW c L) (h2 : J2 c a Q L) (hLQ : LQ c Q L)
    (hI : Scheduler.Loop.Inv a) : Fresh c Q := by
  intro k hw
  have hns : ¬ inScan (c.cpu k).pc := by unfold siteWin at hw; unfold inScan; omega
  by_cases hA : (c.cpu k).pc ≤ 61
  · have hpa : (a.cpu k).pc = 30 := by
      rw [he.pc k]; exact phi_siteA (by unfold siteWin at hw; omega)
    obtain ⟨hwk, h0⟩ := hI.fresh_t k hpa
    have het : (c.cpu k).l "et" = (a.cpu k).l "t" := by
      rw [(hJ.cpu k).etA (by unfold siteWin at hw; omega)]
      exact (he.locOut k hns (by decide)).symm
    rw [het]
    refine ⟨by unfold Scheduler.Loop.isWorker at hwk; omega, fun i hi => ?_, fun j hj => ?_⟩
    · exact (h2 _).2 (Or.inl ⟨i, hi⟩) h0
    · exact (h2 _).2 (Or.inr (Or.inl ⟨j, hj⟩)) h0
  · by_cases hB : (c.cpu k).pc ≤ 110
    · have hr : 77 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 108 := by unfold siteWin at hw; omega
      have het : (c.cpu k).l "et" = (c.cpu k).l "wc" :=
        (hJ.cpu k).etB (by unfold siteWin at hw; omega)
      have hm : L.mem ((c.cpu k).l "wc") := Or.inr ⟨k, hW.wc_mem k hr⟩
      obtain ⟨-, hnp, hon⟩ := hLQ _ hm
      rw [het]
      refine ⟨(hW.cpu k).wcNZ hr, fun i hi => ?_, hnp⟩
      obtain ⟨j, hj⟩ := hon ⟨i, hi⟩
      have hjp : (c.cpu j).pc = 101 ∨ (105 ≤ (c.cpu j).pc ∧ (c.cpu j).pc ≤ 108) := hj.2
      have hjw : (c.cpu j).l "wc" = (c.cpu k).l "wc" := by
        rw [← (hJ.cpu j).etB (by omega)]; exact hj.1
      have hjk : j = k := hW.DD j k _ (hjw ▸ hW.wc_mem j (by omega)) (hW.wc_mem k hr)
      subst hjk
      unfold siteWin at hw; omega
    · have hpa : (a.cpu k).pc = 105 := by
        rw [he.pc k]; exact phi_siteC (by unfold siteWin at hw; omega)
      obtain ⟨hwk, h0⟩ := hI.fresh_p k hpa
      have het : (c.cpu k).l "et" = (a.cpu k).l "p" := by
        rw [(hJ.cpu k).etC (by unfold siteWin at hw; omega)]
        exact (he.locOut k hns (by decide)).symm
      rw [het]
      refine ⟨by unfold Scheduler.Loop.isWorker at hwk; omega, fun i hi => ?_, fun j hj => ?_⟩
      · exact (h2 _).2 (Or.inl ⟨i, hi⟩) h0
      · exact (h2 _).2 (Or.inr (Or.inl ⟨j, hj⟩)) h0

/-- A thread being pushed is a thread id on no list: the abstract
enqueue is at its first store. -/
theorem freshW_of (he : E c a) (h2 : J2 c a Q L) (hI : Scheduler.Loop.Inv a)
    (hB : Scheduler.Loop.Bound a) : FreshW c L := by
  refine ⟨fun k => (he.id k).symm.trans (hI.ids k), ?_⟩
  intro k hp
  have hns : ¬ inScan (c.cpu k).pc := by unfold inScan; omega
  have hpa : (a.cpu k).pc = 30 := by rw [he.pc k]; exact phi_siteA (by omega)
  obtain ⟨hwk, h0⟩ := hI.fresh_t k hpa
  have ht : (c.cpu k).l "t" = (a.cpu k).l "t" := (he.locOut k hns (by decide)).symm
  rw [ht]
  refine ⟨by unfold Scheduler.Loop.isWorker at hwk; omega, (hB.t k).1, fun hm => ?_⟩
  exact (h2 _).2 (Or.inr (Or.inr hm)) h0

/-! ## The steps argued one by one -/

/-- The test of the wake's compare-and-swap: the two programs read
different values where the thread was on a wake list, and take the
same branch. -/
theorem ans_26 (he : E c a) (hO : O c a) (hS : S c a L) (h2 : J2 c a Q L) (hLQ : LQ c Q L)
    (hq : Qrel c k Q Q') (hl : Lrel c k L L') (hp : (c.cpu k).pc = 26) : Ans c a k v Q' L' := by
  have hpa : (a.cpu k).pc = 26 := by rw [he.pc k, hp]; rfl
  have h1 : ¬ inScan (c.cpu k).pc := by unfold inScan; omega
  have hins : prog[(c.cpu k).pc]? = some (.br (.eq (.var "old") (.lit 0)) 68) := by
    rw [hp, prog_eq]; rfl
  have hA : Scheduler.Loop.prog[(a.cpu k).pc]? = some (.br (.eq (.var "old") (.lit 0)) 33) := by
    rw [hpa, Scheduler.Loop.prog_eq]; rfl
  have hpc' : ((step prog c k v).cpu k).pc = 27 ∨ ((step prog c k v).cpu k).pc = 68 := by
    have := step_pc_succs (v := v) hins rfl
    simpa [Instr.succs, hp] using this
  have h2' : ¬ inScan ((step prog c k v).cpu k).pc := by unfold inScan; omega
  have hE : E (step prog c k v) (step Scheduler.Loop.prog a k v) := by
    unfold E
    rw [mask_step c k v h1 h2']
    refine br_rel rm he (by rw [mask_pc]; exact hins) hA ?_ (by rw [mask_pc, hp]; decide) (by decide)
    have e : (mask c).cpu k = c.cpu k := maskC_out h1
    rw [e]
    simp only [Cond.eval, Expr.eval]
    rw [Bool.eq_iff_iff]
    simpa using hO k hp
  exact ans_frame (vs := [v]) hO hS h2 hLQ hq hl (by omega) hE (by omega)
    (popped_out_iff h1 h2') (linkedB_out_iff (by unfold lbP; omega) (by unfold lbP; omega))
    (step_word_frame hins (fun r hr => by simp [Instr.wref?] at hr))
    (step_word_frame hA (fun r hr => by simp [Instr.wref?] at hr))
    (step_word_frame hA (fun r hr => by simp [Instr.wref?] at hr))

/-- The context's preparation, made by both. -/
theorem ans_28 (he : E c a) (hO : O c a) (hS : S c a L) (h2 : J2 c a Q L) (hLQ : LQ c Q L)
    (hq : Qrel c k Q Q') (hl : Lrel c k L L') (hp : (c.cpu k).pc = 28) : Ans c a k v Q' L' := by
  have hpa : (a.cpu k).pc = 28 := by rw [he.pc k, hp]; rfl
  have h1 : ¬ inScan (c.cpu k).pc := by unfold inScan; omega
  have hins : prog[(c.cpu k).pc]? = some (.ctxinit (.var "t") 193) := by rw [hp, prog_eq]; rfl
  have hA : Scheduler.Loop.prog[(a.cpu k).pc]? = some (.ctxinit (.var "t") 91) := by
    rw [hpa, Scheduler.Loop.prog_eq]; rfl
  have hpc' : ((step prog c k v).cpu k).pc = 29 := by
    step_simp hp prog_eq with [progL]
    simp
  have h2' : ¬ inScan ((step prog c k v).cpu k).pc := by unfold inScan; omega
  have hE : E (step prog c k v) (step Scheduler.Loop.prog a k v) := by
    unfold E
    rw [mask_step c k v h1 h2']
    exact ctxinit_rel rm he (by rw [mask_pc]; exact hins) hA (by decide) (by decide)
      (by rw [mask_pc, hp]; decide)
  exact ans_frame (vs := [v]) hO hS h2 hLQ hq hl (by omega) hE (by omega)
    (popped_out_iff h1 h2') (linkedB_out_iff (by unfold lbP; omega) (by unfold lbP; omega))
    (step_word_frame hins (fun r hr => by simp [Instr.wref?] at hr))
    (step_word_frame hA (fun r hr => by simp [Instr.wref?] at hr))
    (step_word_frame hA (fun r hr => by simp [Instr.wref?] at hr))

/-- The switch, made by both. -/
theorem ans_170 (he : E c a) (hO : O c a) (hJ : JQ c Q) (hS : S c a L) (h2 : J2 c a Q L)
    (hLQ : LQ c Q L) (hI : Scheduler.Loop.Inv a) (hq : Qrel c k Q Q') (hl : Lrel c k L L')
    (hp : (c.cpu k).pc = 192) : Ans c a k v Q' L' := by
  have hpa : (a.cpu k).pc = 90 := by rw [he.pc k, hp]; rfl
  have h1 : ¬ inScan (c.cpu k).pc := by unfold inScan; omega
  have hins : prog[(c.cpu k).pc]? = some (.switch (.var "cur") (.var "next")) := by
    rw [hp, prog_eq]; rfl
  have hA : Scheduler.Loop.prog[(a.cpu k).pc]? = some (.switch (.var "cur") (.var "next")) := by
    rw [hpa, Scheduler.Loop.prog_eq]; rfl
  have hjr : ¬ jreg ((step prog c k v).cpu k).pc := by
    step_simp hp prog_eq with [progL]
    simp only [upd_same]
    by_cases e : (c.cpu k).l "next" = (c.cpu k).l "cur"
    · simp [e, jreg]
    · simp only [upd_ne _ _ _ _ e]
      exact hJ.ctx ((c.cpu k).l "next")
  have h2' : ¬ inScan ((step prog c k v).cpu k).pc := fun hs =>
    hjr (by unfold jreg; unfold inScan at hs; omega)
  have hE : E (step prog c k v) (step Scheduler.Loop.prog a k v) := by
    unfold E
    rw [mask_step c k v h1 h2']
    exact switch_rel rm he (by rw [mask_pc]; exact hins) hA (by decide) (by decide)
      (by rw [mask_pc, hp]; decide)
  have h26 : ((step prog c k v).cpu k).pc ≠ 26 := by
    intro h26
    have := hE.pc k
    rw [h26, hI.switch_lands k v hpa] at this
    exact absurd this (by decide)
  exact ans_frame (vs := [v]) hO hS h2 hLQ hq hl (by omega) hE h26
    (popped_out_iff h1 h2') (linkedB_out_iff (by unfold lbP; omega)
      (fun hh => hjr (by unfold jreg; unfold lbP at hh; omega)))
    (step_word_frame hins (fun r hr => by simp [Instr.wref?] at hr))
    (step_word_frame hA (fun r hr => by simp [Instr.wref?] at hr))
    (step_word_frame hA (fun r hr => by simp [Instr.wref?] at hr))

/-- The membership word after a link store's abstract answer. -/
theorem J2.link {c' a' : Sys n} (h : J2 c a Q L) {x m : Nat} (hm : m ≠ 0)
    (hg : ∀ τ, a'.g "inq" τ = if τ = x then m else a.g "inq" τ)
    (hQ : ∀ τ, onQ Q' τ ↔ (onQ Q τ ∨ τ = x))
    (hpop : ∀ j τ, popped (c'.cpu j) τ ↔ popped (c.cpu j) τ)
    (hL : ∀ τ, L'.mem τ ↔ L.mem τ) : J2 c' a' Q' L' := by
  intro τ
  rw [hg τ, hQ τ, hL τ]
  by_cases e : τ = x
  · simp [e, hm]
  · simp only [e, ↓reduceIte, or_false]
    rw [h τ]
    constructor
    · rintro (hq | ⟨j, hj⟩ | hm)
      · exact Or.inl hq
      · exact Or.inr (Or.inl ⟨j, (hpop j τ).2 hj⟩)
      · exact Or.inr (Or.inr hm)
    · rintro (hq | ⟨j, hj⟩ | hm)
      · exact Or.inl hq
      · exact Or.inr (Or.inl ⟨j, (hpop j τ).1 hj⟩)
      · exact Or.inr (Or.inr hm)

/-- A link store of a thread on no wake list. -/
theorem LQ.link {c' : Sys n} (h : LQ c Q L) {x : Nat} (hx : ¬ L.mem x)
    (hQ : ∀ τ, onQ Q' τ ↔ (onQ Q τ ∨ τ = x))
    (hpop : ∀ j τ, popped (c'.cpu j) τ ↔ popped (c.cpu j) τ)
    (hlb : ∀ j τ, linkedB (c'.cpu j) τ ↔ linkedB (c.cpu j) τ)
    (hL : ∀ τ, L'.mem τ ↔ L.mem τ) : LQ c' Q' L' := by
  intro τ hm
  have hm0 := (hL τ).1 hm
  obtain ⟨hw, hnp, hq⟩ := h τ hm0
  refine ⟨hw, fun j hj => hnp j ((hpop j τ).1 hj), fun hon => ?_⟩
  rcases (hQ τ).1 hon with hon | e
  · obtain ⟨j, hj⟩ := hq hon
    exact ⟨j, (hlb j τ).2 hj⟩
  · exact absurd (e ▸ hm0) hx

/-- The arrival's link store is the abstract membership store. -/
theorem ans_linkA (he : E c a) (hO : O c a) (hJ : JQ c Q) (hS : S c a L) (h2 : J2 c a Q L)
    (hLQ : LQ c Q L) (hI : Scheduler.Loop.Inv a) (hq : Qrel c k Q Q') (hl : Lrel c k L L')
    (hp : (c.cpu k).pc = 51 ∨ (c.cpu k).pc = 55) : Ans c a k v Q' L' := by
  have hpa : (a.cpu k).pc = 30 := by rw [he.pc k]; exact phi_siteA (by omega)
  have h1 : ¬ inScan (c.cpu k).pc := by unfold inScan; omega
  have het : (c.cpu k).l "et" = (a.cpu k).l "t" := by
    rw [(hJ.cpu k).etA (by omega)]; exact (he.locOut k h1 (by decide)).symm
  obtain ⟨-, h0⟩ := hI.fresh_t k hpa
  have hnm : ¬ L.mem ((a.cpu k).l "t") := fun hm => (h2 _).2 (Or.inr (Or.inr hm)) h0
  have hc : (c.cpu k).pc = 51 ∨ (c.cpu k).pc = 55 ∨ (c.cpu k).pc = 100 ∨ (c.cpu k).pc = 104 ∨
      (c.cpu k).pc = 226 ∨ (c.cpu k).pc = 230 := by omega
  have hQ' : ∀ τ, onQ Q' τ ↔ (onQ Q τ ∨ τ = (a.cpu k).l "t") := by
    unfold Qrel at hq
    simp only [hc, ↓reduceIte] at hq
    intro τ; rw [← het]; exact hq τ
  have hL := hl.mem_same (by omega)
  have hA : Scheduler.Loop.prog[(a.cpu k).pc]? =
      some (.store (Ref.at "inq" (.var "t")) (.add (.var "me") (.lit 1))) := by
    rw [hpa, Scheduler.Loop.prog_eq]; rfl
  have hga : ∀ τ, (step Scheduler.Loop.prog a k v).g "inq" τ =
      if τ = (a.cpu k).l "t" then (a.cpu k).l "me" + 1 else a.g "inq" τ := by
    intro τ
    step_simp hpa Scheduler.Loop.prog_eq with [Scheduler.Loop.inqOf]
    simp [Store.set_def]
  have hpc' : ((step prog c k v).cpu k).pc = (c.cpu k).pc + 1 := by
    rcases hp with hp | hp <;> (step_simp hp prog_eq with [progL]; simp [hp])
  have h2' : ¬ inScan ((step prog c k v).cpu k).pc := by rw [hpc']; unfold inScan; omega
  have hst : (step prog c k v).g "state" = c.g "state" := by
    rcases hp with hp | hp <;>
      (funext τ; step_simp hp prog_eq with [progL]; simp [Store.set_def])
  have hpop := same_step (R := popped) c k v (popped_out_iff h1 h2')
  have hlb := same_step (R := linkedB) c k v
    (linkedB_out_iff (by unfold lbP; omega) (by rw [hpc']; unfold lbP; omega))
  refine ⟨[v], ?_, ?_, ?_, ?_, ?_⟩
  · show rm.absS (mask (step prog c k v)) = rm.projS (step Scheduler.Loop.prog a k v)
    rw [mask_step c k v h1 h2']
    rcases hp with hp | hp
    · exact invis_rel rm he (ins := .store (Ref.at "qhead" (.var "ei")) (.var "et"))
        (by rw [mask_pc, hp, prog_eq]; rfl) (by decide) hA (by decide)
        (fun _ _ h => by cases h) (fun _ h => by cases h)
        (by rw [mask_pc, hp]; intro q hq; simp [Instr.succs] at hq; subst hq; decide)
    · exact invis_rel rm he (ins := .store (Ref.at "qnext" (.var "el")) (.var "et"))
        (by rw [mask_pc, hp, prog_eq]; rfl) (by decide) hA (by decide)
        (fun _ _ h => by cases h) (fun _ h => by cases h)
        (by rw [mask_pc, hp]; intro q hq; simp [Instr.succs] at hq; subst hq; decide)
  · exact hO.frame (fun j hj => step_cpu_other _ _ _ _ _ hj)
      (fun j hj => step_cpu_other _ _ _ _ _ hj) (by rw [hpc']; omega)
  · exact hS.frame hst
      (step_word_frame hA (fun r hr => by simp [Instr.wref?] at hr; subst hr; decide)) hL
  · exact h2.link (Nat.succ_ne_zero _) hga hQ' hpop hL
  · exact hLQ.link hnm hQ' hpop hlb hL

/-- The yielder's link store is the abstract membership store. -/
theorem ans_linkC (he : E c a) (hO : O c a) (hJ : JQ c Q) (hS : S c a L) (h2 : J2 c a Q L)
    (hLQ : LQ c Q L) (hI : Scheduler.Loop.Inv a) (hq : Qrel c k Q Q') (hl : Lrel c k L L')
    (hp : (c.cpu k).pc = 226 ∨ (c.cpu k).pc = 230) : Ans c a k v Q' L' := by
  have hpa : (a.cpu k).pc = 105 := by rw [he.pc k]; exact phi_siteC (by omega)
  have h1 : ¬ inScan (c.cpu k).pc := by unfold inScan; omega
  have het : (c.cpu k).l "et" = (a.cpu k).l "p" := by
    rw [(hJ.cpu k).etC (by omega)]; exact (he.locOut k h1 (by decide)).symm
  obtain ⟨-, h0⟩ := hI.fresh_p k hpa
  have hnm : ¬ L.mem ((a.cpu k).l "p") := fun hm => (h2 _).2 (Or.inr (Or.inr hm)) h0
  have hc : (c.cpu k).pc = 51 ∨ (c.cpu k).pc = 55 ∨ (c.cpu k).pc = 100 ∨ (c.cpu k).pc = 104 ∨
      (c.cpu k).pc = 226 ∨ (c.cpu k).pc = 230 := by omega
  have hQ' : ∀ τ, onQ Q' τ ↔ (onQ Q τ ∨ τ = (a.cpu k).l "p") := by
    unfold Qrel at hq
    simp only [hc, ↓reduceIte] at hq
    intro τ; rw [← het]; exact hq τ
  have hL := hl.mem_same (by omega)
  have hA : Scheduler.Loop.prog[(a.cpu k).pc]? =
      some (.store (Ref.at "inq" (.var "p")) (.add (.var "me") (.lit 1))) := by
    rw [hpa, Scheduler.Loop.prog_eq]; rfl
  have hga : ∀ τ, (step Scheduler.Loop.prog a k v).g "inq" τ =
      if τ = (a.cpu k).l "p" then (a.cpu k).l "me" + 1 else a.g "inq" τ := by
    intro τ
    step_simp hpa Scheduler.Loop.prog_eq with [Scheduler.Loop.inqOf]
    simp [Store.set_def]
  have hpc' : ((step prog c k v).cpu k).pc = (c.cpu k).pc + 1 := by
    rcases hp with hp | hp <;> (step_simp hp prog_eq with [progL]; simp [hp])
  have h2' : ¬ inScan ((step prog c k v).cpu k).pc := by rw [hpc']; unfold inScan; omega
  have hst : (step prog c k v).g "state" = c.g "state" := by
    rcases hp with hp | hp <;>
      (funext τ; step_simp hp prog_eq with [progL]; simp [Store.set_def])
  have hpop := same_step (R := popped) c k v (popped_out_iff h1 h2')
  have hlb := same_step (R := linkedB) c k v
    (linkedB_out_iff (by unfold lbP; omega) (by rw [hpc']; unfold lbP; omega))
  refine ⟨[v], ?_, ?_, ?_, ?_, ?_⟩
  · show rm.absS (mask (step prog c k v)) = rm.projS (step Scheduler.Loop.prog a k v)
    rw [mask_step c k v h1 h2']
    rcases hp with hp | hp
    · exact invis_rel rm he (ins := .store (Ref.at "qhead" (.var "ei")) (.var "et"))
        (by rw [mask_pc, hp, prog_eq]; rfl) (by decide) hA (by decide)
        (fun _ _ h => by cases h) (fun _ h => by cases h)
        (by rw [mask_pc, hp]; intro q hq; simp [Instr.succs] at hq; subst hq; decide)
    · exact invis_rel rm he (ins := .store (Ref.at "qnext" (.var "el")) (.var "et"))
        (by rw [mask_pc, hp, prog_eq]; rfl) (by decide) hA (by decide)
        (fun _ _ h => by cases h) (fun _ h => by cases h)
        (by rw [mask_pc, hp]; intro q hq; simp [Instr.succs] at hq; subst hq; decide)
  · exact hO.frame (fun j hj => step_cpu_other _ _ _ _ _ hj)
      (fun j hj => step_cpu_other _ _ _ _ _ hj) (by rw [hpc']; omega)
  · exact hS.frame hst
      (step_word_frame hA (fun r hr => by simp [Instr.wref?] at hr; subst hr; decide)) hL
  · exact h2.link (Nat.succ_ne_zero _) hga hQ' hpop hL
  · exact hLQ.link hnm hQ' hpop hlb hL

/-- The arrival's state store, made by both: neither is of a thread on
a wake list (that thread is WAKING there, and would be RUNNABLE). -/
theorem ans_stateA (he : E c a) (hO : O c a) (hJ : JQ c Q) (hS : S c a L) (h2 : J2 c a Q L)
    (hLQ : LQ c Q L) (hI : Scheduler.Loop.Inv a) (hq : Qrel c k Q Q') (hl : Lrel c k L L')
    (hp : (c.cpu k).pc = 59) : Ans c a k v Q' L' := by
  have hpa : (a.cpu k).pc = 31 := by rw [he.pc k, hp]; rfl
  have h1 : ¬ inScan (c.cpu k).pc := by unfold inScan; omega
  have het : (c.cpu k).l "et" = (a.cpu k).l "t" := by
    rw [(hJ.cpu k).etA (by omega)]; exact (he.locOut k h1 (by decide)).symm
  have hnm : ¬ L.mem ((a.cpu k).l "t") := by
    intro hm
    have hw := hI.crS k _ ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
    rw [((hS _).1 hm).2] at hw
    simp [RUNNABLE, WAKING] at hw
  have hins : prog[(c.cpu k).pc]? = some (.store (Ref.at "state" (.var "et")) (.lit 2)) := by
    rw [hp, prog_eq]; rfl
  have hA : Scheduler.Loop.prog[(a.cpu k).pc]? =
      some (.store (Ref.at "state" (.var "t")) (.lit 2)) := by
    rw [hpa, Scheduler.Loop.prog_eq]; rfl
  have hpc' : ((step prog c k v).cpu k).pc = 59 + 1 := by
    step_simp hp prog_eq with [progL]
    simp
  have h2' : ¬ inScan ((step prog c k v).cpu k).pc := by rw [hpc']; unfold inScan; omega
  have hcs : ∀ τ, (step prog c k v).g "state" τ =
      if τ = (a.cpu k).l "t" then 2 else c.g "state" τ := by
    intro τ
    step_simp hp prog_eq with [progL]
    simp [Store.set_def, het]
  have has : ∀ τ, (step Scheduler.Loop.prog a k v).g "state" τ =
      if τ = (a.cpu k).l "t" then 2 else a.g "state" τ := by
    intro τ
    step_simp hpa Scheduler.Loop.prog_eq with [Scheduler.Loop.stateOf]
    simp [Store.set_def]
  have hL := hl.mem_same (by omega)
  have hQ := hq.same (by omega)
  subst hQ
  have hpop := same_step (R := popped) c k v (popped_out_iff h1 h2')
  have hlb := same_step (R := linkedB) c k v
    (linkedB_out_iff (by unfold lbP; omega) (by rw [hpc']; unfold lbP; omega))
  refine ⟨[v], ?_, ?_, ?_, ?_, ?_⟩
  · show rm.absS (mask (step prog c k v)) = rm.projS (step Scheduler.Loop.prog a k v)
    rw [mask_step c k v h1 h2']
    exact invis_rel rm he (ins := .store (Ref.at "state" (.var "et")) (.lit 2))
      (by rw [mask_pc]; exact hins) (by decide) hA (by decide)
      (fun _ _ h => by cases h) (fun _ h => by cases h)
      (by rw [mask_pc, hp]; intro q hq; simp [Instr.succs] at hq; subst hq; decide)
  · exact hO.frame (fun j hj => step_cpu_other _ _ _ _ _ hj)
      (fun j hj => step_cpu_other _ _ _ _ _ hj) (by rw [hpc']; omega)
  · exact hS.store hcs has hnm hL
  · exact h2.frame
      (step_word_frame hA (fun r hr => by simp [Instr.wref?] at hr; subst hr; decide)) hpop hL
  · exact hLQ.frame hpop hlb hL

/-- The yielder's state store, made by both. -/
theorem ans_stateC (he : E c a) (hO : O c a) (hJ : JQ c Q) (hS : S c a L) (h2 : J2 c a Q L)
    (hLQ : LQ c Q L) (hI : Scheduler.Loop.Inv a) (hq : Qrel c k Q Q') (hl : Lrel c k L L')
    (hp : (c.cpu k).pc = 234) : Ans c a k v Q' L' := by
  have hpa : (a.cpu k).pc = 106 := by rw [he.pc k, hp]; rfl
  have h1 : ¬ inScan (c.cpu k).pc := by unfold inScan; omega
  have het : (c.cpu k).l "et" = (a.cpu k).l "p" := by
    rw [(hJ.cpu k).etC (by omega)]; exact (he.locOut k h1 (by decide)).symm
  have hnm : ¬ L.mem ((a.cpu k).l "p") := by
    intro hm
    have hpl := (hI.cpu k).pLoc (by omega)
    have hw := (hI.cpu k).prevWorker (by omega)
    have hrun := hI.ownS k _ (hpl ▸ hw) (Or.inr (Or.inr ⟨hpl.symm, by omega, by omega, by omega⟩))
    rw [((hS _).1 hm).2] at hrun
    simp [RUNNABLE, RUNNING] at hrun
  have hins : prog[(c.cpu k).pc]? = some (.store (Ref.at "state" (.var "et")) (.lit 2)) := by
    rw [hp, prog_eq]; rfl
  have hA : Scheduler.Loop.prog[(a.cpu k).pc]? =
      some (.store (Ref.at "state" (.var "p")) (.lit 2)) := by
    rw [hpa, Scheduler.Loop.prog_eq]; rfl
  have hpc' : ((step prog c k v).cpu k).pc = 234 + 1 := by
    step_simp hp prog_eq with [progL]
    simp
  have h2' : ¬ inScan ((step prog c k v).cpu k).pc := by rw [hpc']; unfold inScan; omega
  have hcs : ∀ τ, (step prog c k v).g "state" τ =
      if τ = (a.cpu k).l "p" then 2 else c.g "state" τ := by
    intro τ
    step_simp hp prog_eq with [progL]
    simp [Store.set_def, het]
  have has : ∀ τ, (step Scheduler.Loop.prog a k v).g "state" τ =
      if τ = (a.cpu k).l "p" then 2 else a.g "state" τ := by
    intro τ
    step_simp hpa Scheduler.Loop.prog_eq with [Scheduler.Loop.stateOf]
    simp [Store.set_def]
  have hL := hl.mem_same (by omega)
  have hQ := hq.same (by omega)
  subst hQ
  have hpop := same_step (R := popped) c k v (popped_out_iff h1 h2')
  have hlb := same_step (R := linkedB) c k v
    (linkedB_out_iff (by unfold lbP; omega) (by rw [hpc']; unfold lbP; omega))
  refine ⟨[v], ?_, ?_, ?_, ?_, ?_⟩
  · show rm.absS (mask (step prog c k v)) = rm.projS (step Scheduler.Loop.prog a k v)
    rw [mask_step c k v h1 h2']
    exact invis_rel rm he (ins := .store (Ref.at "state" (.var "et")) (.lit 2))
      (by rw [mask_pc]; exact hins) (by decide) hA (by decide)
      (fun _ _ h => by cases h) (fun _ h => by cases h)
      (by rw [mask_pc, hp]; intro q hq; simp [Instr.succs] at hq; subst hq; decide)
  · exact hO.frame (fun j hj => step_cpu_other _ _ _ _ _ hj)
      (fun j hj => step_cpu_other _ _ _ _ _ hj) (by rw [hpc']; omega)
  · exact hS.store hcs has hnm hL
  · exact h2.frame
      (step_word_frame hA (fun r hr => by simp [Instr.wref?] at hr; subst hr; decide)) hpop hL
  · exact hLQ.frame hpop hlb hL

/-- The step at the scan's door, on the relation. Since Linear
PEB-726 the real instruction there chooses the pick's limit, a local
the abstract program has not, and clears nothing; the abstract one
is its pick's `next = THREAD_NONE`. They answer each other: from
this pc on the mask holds the real `next` at 0. In a lemma of its
own for scheduler/whole3_rf.lean, which takes the same step beside
a source. -/
theorem E_limit (he : E c a) (hp : (c.cpu k).pc = 137) :
    prog[(c.cpu k).pc]? = some (.choose "lw" (.lit 4)) ∧
    Scheduler.Loop.prog[(a.cpu k).pc]? = some (.assign "next" (.sym "THREAD_NONE" 0)) ∧
    E (step prog c k v) (step Scheduler.Loop.prog a k v) := by
  have hpa : (a.cpu k).pc = 46 := by rw [he.pc k, hp]; rfl
  have hins : prog[(c.cpu k).pc]? = some (.choose "lw" (.lit 4)) := by
    rw [hp, prog_eq]; rfl
  have hA : Scheduler.Loop.prog[(a.cpu k).pc]? =
      some (.assign "next" (.sym "THREAD_NONE" 0)) := by
    rw [hpa, Scheduler.Loop.prog_eq]; rfl
  refine ⟨hins, hA, ?_⟩
  have hk0 : maskC (c.cpu k) = c.cpu k := maskC_out (by unfold inScan; omega)
  have hloc : rm.locals (c.cpu k).l = rm.locals (a.cpu k).l := by
    have := rel_locals rm he k
    simpa [mapCpu, hk0] using this.symm
  have hg : rm.store c.g = rm.store a.g := rel_g rm (c := mask c) he
  have hcpu : ∀ j, rm.abs (maskC (c.cpu j)) = rm.proj (a.cpu j) := fun j => rel_cpu rm (c := mask c) he j
  have hctx : ∀ t, rm.absT (c.ctx t) = rm.projT (a.ctx t) := fun t => rel_ctx rm (c := mask c) he t
  unfold E
  rw [step_plain hins rfl, step_plain hA rfl]
  refine Sys.ext' ?_ ?_ ?_
  · simpa [RMap.absS, RMap.projS, mapCpu, execInstr] using hg
  · funext j
    by_cases hj : j = k
    · subst hj
      refine Cpu.ext' ?_ ?_ ?_
      · simp [RMap.absS, RMap.projS, RMap.abs, RMap.proj, mapCpu, maskC, execInstr, upd_same, hp, hpa,
          inScan]
        decide
      · simp [RMap.absS, RMap.projS, RMap.abs, RMap.proj, mapCpu, maskC, execInstr, upd_same, hp, inScan]
        exact (he.id j).symm
      · funext x
        have hx := congrFun hloc x
        by_cases hn : x = "next"
        · subst hn
          simp [RMap.absS, RMap.projS, RMap.abs, RMap.proj, RMap.locals, mapCpu, maskC, execInstr,
            upd_same, hp, inScan, upd, Expr.eval]
        · by_cases hw : x = "lw"
          · subst hw
            simp [RMap.absS, RMap.projS, RMap.abs, RMap.proj, RMap.locals, mapCpu, maskC, execInstr,
              upd_same, hp, inScan, rm, keptL]
          · simp only [RMap.locals] at hx
            simp [RMap.absS, RMap.projS, RMap.abs, RMap.proj, RMap.locals, mapCpu, maskC, execInstr,
              upd_same, hp, inScan, upd, hn, hw, hx]
    · simpa [RMap.absS, RMap.projS, mapCpu, upd_ne _ _ _ _ hj] using hcpu j
  · exact funext hctx

/-- The abstract pick's `next = THREAD_NONE`, and the scan begins:
from here the real `next` is the cursor (`E_limit`). -/
theorem ans_119 (he : E c a) (hO : O c a) (hS : S c a L) (h2 : J2 c a Q L) (hLQ : LQ c Q L)
    (hq : Qrel c k Q Q') (hl : Lrel c k L L') (hp : (c.cpu k).pc = 137) : Ans c a k v Q' L' := by
  obtain ⟨hins, hA, hE⟩ := E_limit (v := v) he hp
  have hpc' : ((step prog c k v).cpu k).pc = 138 := by
    step_simp hp prog_eq with [progL]
    simp
  exact ans_frame (vs := [v]) hO hS h2 hLQ hq hl (by omega) hE (by omega)
    (fun τ => by constructor <;> intro h <;> unfold popped at h <;> omega)
    (linkedB_out_iff (by unfold lbP; omega) (by unfold lbP; omega))
    (step_word_frame hins (fun r hr => by simp [Instr.wref?] at hr))
    (step_word_frame hA (fun r hr => by simp [Instr.wref?] at hr))
    (step_word_frame hA (fun r hr => by simp [Instr.wref?] at hr))

/-! ## The drain's enqueue -/

/-- The drain's link store: no abstract step. The thread was queued
abstractly at its push; it is now on a real FIFO as well, linked by
its drainer. -/
theorem ans_linkB (he : E c a) (hO : O c a) (hJ : JQ c Q) (hW : JW c L) (hS : S c a L)
    (h2 : J2 c a Q L) (hLQ : LQ c Q L) (hq : Qrel c k Q Q') (hl : Lrel c k L L')
    (hp : (c.cpu k).pc = 100 ∨ (c.cpu k).pc = 104) : Ans c a k v Q' L' := by
  obtain ⟨ins, hins, hchk⟩ := allAt_mem tblS (p := (c.cpu k).pc)
    (by rcases hp with hp | hp <;> rw [hp] <;> decide)
  obtain ⟨he', h1, h2', h26⟩ := E_stutter he k v hins hchk
  have het : (c.cpu k).l "et" = (c.cpu k).l "wc" := (hJ.cpu k).etB (by omega)
  have hwm : L.mem ((c.cpu k).l "wc") := Or.inr ⟨k, hW.wc_mem k (by omega)⟩
  have hc : (c.cpu k).pc = 51 ∨ (c.cpu k).pc = 55 ∨ (c.cpu k).pc = 100 ∨ (c.cpu k).pc = 104 ∨
      (c.cpu k).pc = 226 ∨ (c.cpu k).pc = 230 := by omega
  have hQ' : ∀ τ, onQ Q' τ ↔ (onQ Q τ ∨ τ = (c.cpu k).l "wc") := by
    unfold Qrel at hq
    simp only [hc, ↓reduceIte] at hq
    intro τ; rw [← het]; exact hq τ
  have hL := hl.mem_same (by omega)
  have hpc' : ((step prog c k v).cpu k).pc = (c.cpu k).pc + 1 := by
    rcases hp with hp | hp <;> (step_simp hp prog_eq with [progL]; simp [hp])
  have hetk : ((step prog c k v).cpu k).l "et" = (c.cpu k).l "et" := by
    rcases hp with hp | hp <;> (step_simp hp prog_eq with [progL]; simp)
  have hst : (step prog c k v).g "state" = c.g "state" := by
    rcases hp with hp | hp <;>
      (funext τ; step_simp hp prog_eq with [progL]; simp [Store.set_def])
  have hpop := same_step (R := popped) c k v (popped_out_iff h1 h2')
  refine ⟨[], he', hO.frame (fun j hj => step_cpu_other _ _ _ _ _ hj) (fun _ _ => rfl) h26,
    hS.frame hst rfl hL, ?_, ?_⟩
  · intro τ
    show a.g "inq" τ ≠ 0 ↔ _
    rw [h2 τ, hQ' τ, hL τ]
    constructor
    · rintro (hq | ⟨j, hj⟩ | hm)
      · exact Or.inl (Or.inl hq)
      · exact Or.inr (Or.inl ⟨j, (hpop j τ).2 hj⟩)
      · exact Or.inr (Or.inr hm)
    · rintro ((hq | e) | ⟨j, hj⟩ | hm)
      · exact Or.inl hq
      · exact Or.inr (Or.inr (e ▸ hwm))
      · exact Or.inr (Or.inl ⟨j, (hpop j τ).1 hj⟩)
      · exact Or.inr (Or.inr hm)
  · intro τ hm
    have hm0 := (hL τ).1 hm
    obtain ⟨hw, hnp, hq0⟩ := hLQ τ hm0
    refine ⟨hw, fun j hj => hnp j ((hpop j τ).1 hj), fun hon => ?_⟩
    rcases (hQ' τ).1 hon with hon | e
    · obtain ⟨j, hj⟩ := hq0 hon
      have hjp : (c.cpu j).pc = 101 ∨ (105 ≤ (c.cpu j).pc ∧ (c.cpu j).pc ≤ 108) := hj.2
      have hjk : j ≠ k := by rintro rfl; omega
      exact ⟨j, by rw [step_cpu_other _ _ _ _ _ hjk]; exact hj⟩
    · exact ⟨k, by rw [e]; exact ⟨hetk.trans het, by rw [hpc']; omega⟩⟩

/-- Between the drain's link store and its state store. -/
theorem ans_midB (he : E c a) (hO : O c a) (hS : S c a L) (h2 : J2 c a Q L) (hLQ : LQ c Q L)
    (hq : Qrel c k Q Q') (hl : Lrel c k L L')
    (hp : (c.cpu k).pc = 101 ∨ (c.cpu k).pc = 105 ∨ (c.cpu k).pc = 106 ∨ (c.cpu k).pc = 107) :
    Ans c a k v Q' L' := by
  obtain ⟨ins, hins, hchk⟩ := allAt_mem tblS (p := (c.cpu k).pc)
    (by rcases hp with hp | hp | hp | hp <;> rw [hp] <;> decide)
  obtain ⟨he', h1, h2', h26⟩ := E_stutter he k v hins hchk
  have hlbk : ∀ τ, linkedB ((step prog c k v).cpu k) τ ↔ linkedB (c.cpu k) τ := by
    rcases hp with hp | hp | hp | hp <;>
      (intro τ; step_simp hp prog_eq with [progL]; simp [linkedB, hp])
  have hst : (step prog c k v).g "state" = c.g "state" := by
    rcases hp with hp | hp | hp | hp <;>
      (funext τ; step_simp hp prog_eq with [progL]; try simp [Store.set_def])
  exact ans_frame (vs := []) hO hS h2 hLQ hq hl (by omega) he' h26 (popped_out_iff h1 h2') hlbk
    hst rfl rfl

/-- The drain's state store: no abstract step. The thread leaves the
drainer's chain RUNNABLE, which is what it has been abstractly since
its push. -/
theorem ans_stateB (he : E c a) (hO : O c a) (hJ : JQ c Q) (hW : JW c L) (hS : S c a L)
    (h2 : J2 c a Q L) (hLQ : LQ c Q L) (hq : Qrel c k Q Q') (hl : Lrel c k L L')
    (hp : (c.cpu k).pc = 108) : Ans c a k v Q' L' := by
  obtain ⟨ins, hins, hchk⟩ := allAt_mem tblS (p := (c.cpu k).pc) (by rw [hp]; decide)
  obtain ⟨he', h1, h2', h26⟩ := E_stutter he k v hins hchk
  have het : (c.cpu k).l "et" = (c.cpu k).l "wc" := (hJ.cpu k).etB (by omega)
  have hwm : L.mem ((c.cpu k).l "wc") := Or.inr ⟨k, hW.wc_mem k (by omega)⟩
  have hlast := (hJ.cpu k).last (by omega)
  have honq : onQ Q ((c.cpu k).l "wc") := ⟨_, het ▸ mem_of_getLast? hlast⟩
  have hQ := hq.same (by omega)
  subst hQ
  have hL' : ∀ τ, L'.mem τ ↔ (L.mem τ ∧ τ ≠ (c.cpu k).l "wc") := by
    have h' := hl
    unfold Lrel at h'
    simp only [hp, show ¬ (108 : Nat) = 65 from by decide, ↓reduceIte] at h'
    exact h'
  have hcs : ∀ τ, (step prog c k v).g "state" τ =
      if τ = (c.cpu k).l "wc" then 2 else c.g "state" τ := by
    intro τ
    step_simp hp prog_eq with [progL]
    simp [Store.set_def, het]
  have hpop := same_step (R := popped) c k v (popped_out_iff h1 h2')
  refine ⟨[], he', hO.frame (fun j hj => step_cpu_other _ _ _ _ _ hj) (fun _ _ => rfl) h26,
    ?_, ?_, ?_⟩
  · intro τ
    by_cases e : τ = (c.cpu k).l "wc"
    · have hc1 : (step prog c k v).g "state" τ = 2 := by rw [hcs τ]; simp [e]
      rw [hc1]
      exact ⟨fun hm => absurd e ((hL' τ).1 hm).2, fun _ => by rw [e]; exact ((hS _).1 hwm).2⟩
    · have hc1 : (step prog c k v).g "state" τ = c.g "state" τ := by rw [hcs τ]; simp [e]
      rw [hc1]
      exact ⟨fun hm => (hS τ).1 ((hL' τ).1 hm).1,
        fun hm => (hS τ).2 (fun hm' => hm ((hL' τ).2 ⟨hm', e⟩))⟩
  · intro τ
    show a.g "inq" τ ≠ 0 ↔ _
    rw [h2 τ, hL' τ]
    constructor
    · rintro (hq | ⟨j, hj⟩ | hm)
      · exact Or.inl hq
      · exact Or.inr (Or.inl ⟨j, (hpop j τ).2 hj⟩)
      · by_cases e : τ = (c.cpu k).l "wc"
        · exact Or.inl (e ▸ honq)
        · exact Or.inr (Or.inr ⟨hm, e⟩)
    · rintro (hq | ⟨j, hj⟩ | ⟨hm, -⟩)
      · exact Or.inl hq
      · exact Or.inr (Or.inl ⟨j, (hpop j τ).1 hj⟩)
      · exact Or.inr (Or.inr hm)
  · intro τ hm
    obtain ⟨hm0, hne⟩ := (hL' τ).1 hm
    obtain ⟨hw, hnp, hq0⟩ := hLQ τ hm0
    refine ⟨hw, fun j hj => hnp j ((hpop j τ).1 hj), fun hon => ?_⟩
    obtain ⟨j, hj⟩ := hq0 hon
    have hjk : j ≠ k := by rintro rfl; exact hne (hj.1.symm.trans het)
    exact ⟨j, by rw [step_cpu_other _ _ _ _ _ hjk]; exact hj⟩

/-! ## The push -/

theorem S.push {c' a' : Sys n} (h : S c a L) {x : Nat} (hc : c'.g "state" = c.g "state")
    (ha : ∀ τ, a'.g "state" τ = if τ = x then RUNNABLE else a.g "state" τ)
    (hcx : c.g "state" x = WAKING) (hL : ∀ τ, L'.mem τ ↔ (L.mem τ ∨ τ = x)) : S c' a' L' := by
  intro τ
  rw [hc]
  by_cases e : τ = x
  · have ha' : a'.g "state" τ = RUNNABLE := by rw [ha τ]; simp [e]
    rw [ha']
    exact ⟨fun _ => ⟨e ▸ hcx, rfl⟩, fun hm => absurd ((hL τ).2 (Or.inr e)) hm⟩
  · have ha' : a'.g "state" τ = a.g "state" τ := by rw [ha τ]; simp [e]
    rw [ha']
    exact ⟨fun hm => (h τ).1 (((hL τ).1 hm).resolve_right e),
      fun hm => (h τ).2 (fun hm' => hm ((hL τ).2 (Or.inl hm')))⟩

theorem J2.push {c' a' : Sys n} (h : J2 c a Q L) {x m : Nat} (hm : m ≠ 0)
    (hg : ∀ τ, a'.g "inq" τ = if τ = x then m else a.g "inq" τ)
    (hpop : ∀ j τ, popped (c'.cpu j) τ ↔ popped (c.cpu j) τ)
    (hL : ∀ τ, L'.mem τ ↔ (L.mem τ ∨ τ = x)) : J2 c' a' Q L' := by
  intro τ
  rw [hg τ, hL τ]
  by_cases e : τ = x
  · simp [e, hm]
  · simp only [e, ↓reduceIte, or_false]
    rw [h τ]
    constructor
    · rintro (hq | ⟨j, hj⟩ | hm)
      · exact Or.inl hq
      · exact Or.inr (Or.inl ⟨j, (hpop j τ).2 hj⟩)
      · exact Or.inr (Or.inr hm)
    · rintro (hq | ⟨j, hj⟩ | hm)
      · exact Or.inl hq
      · exact Or.inr (Or.inl ⟨j, (hpop j τ).1 hj⟩)
      · exact Or.inr (Or.inr hm)

theorem LQ.push {c' : Sys n} (h : LQ c Q L) {x : Nat} (hx : Scheduler.Loop.isWorker x)
    (hnp : ∀ j, ¬ popped (c.cpu j) x) (hnq : ¬ onQ Q x)
    (hpop : ∀ j τ, popped (c'.cpu j) τ ↔ popped (c.cpu j) τ)
    (hlb : ∀ j τ, linkedB (c'.cpu j) τ ↔ linkedB (c.cpu j) τ)
    (hL : ∀ τ, L'.mem τ ↔ (L.mem τ ∨ τ = x)) : LQ c' Q L' := by
  intro τ hm
  rcases (hL τ).1 hm with hm0 | e
  · obtain ⟨hw, hnp0, hq⟩ := h τ hm0
    refine ⟨hw, fun j hj => hnp0 j ((hpop j τ).1 hj), fun hon => ?_⟩
    obtain ⟨j, hj⟩ := hq hon
    exact ⟨j, (hlb j τ).2 hj⟩
  · rw [e]
    exact ⟨hx, fun j hj => hnp j ((hpop j x).1 hj), fun hon => absurd hon hnq⟩

/-- The push's exchange is the abstract enqueue, both stores: from
here the thread is queued and RUNNABLE to the abstract loop, WAKING
and on a wake list here. -/
theorem ans_61 (he : E c a) (hO : O c a) (hS : S c a L) (h2 : J2 c a Q L) (hLQ : LQ c Q L)
    (hI : Scheduler.Loop.Inv a) (hq : Qrel c k Q Q') (hl : Lrel c k L L')
    (hp : (c.cpu k).pc = 65) : Ans c a k v Q' L' := by
  have hpa : (a.cpu k).pc = 30 := by rw [he.pc k, hp]; rfl
  have h1 : ¬ inScan (c.cpu k).pc := by unfold inScan; omega
  have ht : (c.cpu k).l "t" = (a.cpu k).l "t" := (he.locOut k h1 (by decide)).symm
  obtain ⟨hwk, h0⟩ := hI.fresh_t k hpa
  have hnq : ¬ onQ Q ((a.cpu k).l "t") := fun hon => (h2 _).2 (Or.inl hon) h0
  have hnp : ∀ j, ¬ popped (c.cpu j) ((a.cpu k).l "t") := fun j hj =>
    (h2 _).2 (Or.inr (Or.inl ⟨j, hj⟩)) h0
  have hnm : ¬ L.mem ((a.cpu k).l "t") := fun hm => (h2 _).2 (Or.inr (Or.inr hm)) h0
  have hwak : a.g "state" ((a.cpu k).l "t") = WAKING := hI.crS k _ ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
  have hcw : c.g "state" ((a.cpu k).l "t") = WAKING := by rw [← (hS _).2 hnm]; exact hwak
  have hQ := hq.same (by omega)
  subst hQ
  have hL' : ∀ τ, L'.mem τ ↔ (L.mem τ ∨ τ = (a.cpu k).l "t") := by
    unfold Lrel at hl
    simp only [hp, ↓reduceIte] at hl
    intro τ; rw [← ht]; exact hl τ
  have hrun := abs_push a k hpa
  have hpc' : ((step prog c k v).cpu k).pc = 66 := by
    step_simp hp prog_eq with [progL]
    simp
  have hpopk : ∀ τ, popped ((step prog c k v).cpu k) τ ↔ popped (c.cpu k) τ := by
    intro τ
    step_simp hp prog_eq with [progL]
    simp [popped, hp]
  have hlbk : ∀ τ, linkedB ((step prog c k v).cpu k) τ ↔ linkedB (c.cpu k) τ := by
    intro τ
    step_simp hp prog_eq with [progL]
    simp [linkedB, hp]
  have hpop := same_step (R := popped) c k v hpopk
  have hlb := same_step (R := linkedB) c k v hlbk
  have hcst : (step prog c k v).g "state" = c.g "state" := by
    funext τ
    step_simp hp prog_eq with [progL]
    simp [Store.set_def]
  refine ⟨[0, 0], ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrun]
    step_simp hp prog_eq with [progL]
    refine he.step_k k _ _ _ _ ?_ rfl (he.id k) ?_
    · intro w hw i
      have e1 : w ≠ "whead" := by rintro rfl; exact absurd hw (by decide)
      have e2 : w ≠ "inq" := by rintro rfl; exact absurd hw (by decide)
      have e3 : w ≠ "state" := by rintro rfl; exact absurd hw (by decide)
      simp [Store.set_def, e1, e2, e3, he.word hw i]
    · intro x hx
      have hwp : x ≠ "wp" := by rintro rfl; exact absurd hx (by decide)
      rw [maskC_out (by simp [inScan])]
      simp only [upd_apply, hwp, ↓reduceIte]
      exact he.locOut k h1 hx
  · rw [hrun]
    exact hO.frame (fun j hj => step_cpu_other _ _ _ _ _ hj) (fun j hj => by simp [upd_ne _ _ _ _ hj])
      (by rw [hpc']; omega)
  · rw [hrun]
    exact hS.push hcst (fun τ => by simp [Store.set_def, RUNNABLE]) hcw hL'
  · rw [hrun]
    exact h2.push (m := (a.cpu k).l "me" + 1) (Nat.succ_ne_zero _) (fun τ => by simp [Store.set_def])
      hpop hL'
  · exact hLQ.push hwk hnp hnq hpop hlb hL'

/-! ## The loop's own stores to the state word -/

/-- Init's store of RUNNING to this CPU's idle thread, made by both;
an idle thread is on no wake list. -/
theorem ans_3 (he : E c a) (hO : O c a) (hS : S c a L) (h2 : J2 c a Q L) (hLQ : LQ c Q L)
    (hI : Scheduler.Loop.Inv a) (hq : Qrel c k Q Q') (hl : Lrel c k L L')
    (hp : (c.cpu k).pc = 3) : Ans c a k v Q' L' := by
  have hpa : (a.cpu k).pc = 3 := by rw [he.pc k, hp]; rfl
  obtain ⟨ins, hins, hchk⟩ := allAt_mem tblM (p := (c.cpu k).pc) (by rw [hp]; decide)
  obtain ⟨he', hinq, h1, h2', h3, h4⟩ := E_match he k v hins hchk
  have hself : (c.cpu k).l "self" = (a.cpu k).l "self" := (he.locOut k h1 (by decide)).symm
  have hnm : ¬ L.mem ((a.cpu k).l "self") := by
    intro hm
    have hw := (hLQ _ hm).1
    have hs := (hI.cpu k).initSelf (by omega)
    have := hI.small; have := hI.ids k; have := k.isLt
    unfold Scheduler.Loop.isWorker Scheduler.Loop.NCPU at *
    omega
  have hcs : ∀ τ, (step prog c k v).g "state" τ =
      if τ = (a.cpu k).l "self" then 1 else c.g "state" τ := by
    intro τ
    step_simp hp prog_eq with [progL]
    simp [Store.set_def, hself]
  have has : ∀ τ, (step Scheduler.Loop.prog a k v).g "state" τ =
      if τ = (a.cpu k).l "self" then 1 else a.g "state" τ := by
    intro τ
    step_simp hpa Scheduler.Loop.prog_eq with [Scheduler.Loop.stateOf]
    simp [Store.set_def]
  have hpc' : ((step prog c k v).cpu k).pc = 4 := by
    step_simp hp prog_eq with [progL]
    simp
  have hQ := hq.same (by omega)
  subst hQ
  have hL := hl.mem_same (by omega)
  have hpop := same_step (R := popped) c k v (popped_out_iff h1 h2')
  have hlb := same_step (R := linkedB) c k v (linkedB_out_iff h3 h4)
  exact ⟨[v], he', hO.frame (fun j hj => step_cpu_other _ _ _ _ _ hj)
      (fun j hj => step_cpu_other _ _ _ _ _ hj) (by rw [hpc']; omega),
    hS.store hcs has hnm hL, h2.frame hinq hpop hL, hLQ.frame hpop hlb hL⟩

/-- The block's store of BLOCKED to the thread switched from, made by
both; that thread is RUNNING, so on no wake list. -/
theorem ans_213 (he : E c a) (hO : O c a) (hS : S c a L) (h2 : J2 c a Q L) (hLQ : LQ c Q L)
    (hI : Scheduler.Loop.Inv a) (hq : Qrel c k Q Q') (hl : Lrel c k L L')
    (hp : (c.cpu k).pc = 239) : Ans c a k v Q' L' := by
  have hpa : (a.cpu k).pc = 109 := by rw [he.pc k, hp]; rfl
  obtain ⟨ins, hins, hchk⟩ := allAt_mem tblM (p := (c.cpu k).pc) (by rw [hp]; decide)
  obtain ⟨he', hinq, h1, h2', h3, h4⟩ := E_match he k v hins hchk
  have hpl' : (c.cpu k).l "p" = (a.cpu k).l "p" := (he.locOut k h1 (by decide)).symm
  have hnm : ¬ L.mem ((a.cpu k).l "p") := by
    intro hm
    have hpl := (hI.cpu k).pLoc (by omega)
    have hw := (hI.cpu k).prevWorker (by omega)
    have hrun := hI.ownS k _ (hpl ▸ hw) (Or.inr (Or.inr ⟨hpl.symm, by omega, by omega, by omega⟩))
    rw [((hS _).1 hm).2] at hrun
    simp [RUNNABLE, RUNNING] at hrun
  have hcs : ∀ τ, (step prog c k v).g "state" τ =
      if τ = (a.cpu k).l "p" then 0 else c.g "state" τ := by
    intro τ
    step_simp hp prog_eq with [progL]
    simp [Store.set_def, hpl']
  have has : ∀ τ, (step Scheduler.Loop.prog a k v).g "state" τ =
      if τ = (a.cpu k).l "p" then 0 else a.g "state" τ := by
    intro τ
    step_simp hpa Scheduler.Loop.prog_eq with [Scheduler.Loop.stateOf, Scheduler.Loop.cBLOCKED]
    simp [Store.set_def]
  have hpc' : ((step prog c k v).cpu k).pc = 240 := by
    step_simp hp prog_eq with [progL]
    simp
  have hQ := hq.same (by omega)
  subst hQ
  have hL := hl.mem_same (by omega)
  have hpop := same_step (R := popped) c k v (popped_out_iff h1 h2')
  have hlb := same_step (R := linkedB) c k v (linkedB_out_iff h3 h4)
  exact ⟨[v], he', hO.frame (fun j hj => step_cpu_other _ _ _ _ _ hj)
      (fun j hj => step_cpu_other _ _ _ _ _ hj) (by rw [hpc']; omega),
    hS.store hcs has hnm hL, h2.frame hinq hpop hL, hLQ.frame hpop hlb hL⟩

/-- The wake's compare-and-swap, made by both. Of a thread on a wake
list it fails on both sides, reading WAKING here and RUNNABLE there;
of any other thread the two state words are equal and so are the
outcomes. -/
theorem ans_25 (he : E c a) (hO : O c a) (hS : S c a L) (h2 : J2 c a Q L) (hLQ : LQ c Q L)
    (hq : Qrel c k Q Q') (hl : Lrel c k L L') (hp : (c.cpu k).pc = 25) : Ans c a k v Q' L' := by
  have hpa : (a.cpu k).pc = 25 := by rw [he.pc k, hp]; rfl
  obtain ⟨ins, hins, hchk⟩ := allAt_mem tblM (p := (c.cpu k).pc) (by rw [hp]; decide)
  obtain ⟨he', hinq, h1, h2', h3, h4⟩ := E_match he k v hins hchk
  have ht : (c.cpu k).l "t" = (a.cpu k).l "t" := (he.locOut k h1 (by decide)).symm
  have hcs : ∀ τ, (step prog c k v).g "state" τ =
      if c.g "state" ((a.cpu k).l "t") = 0 then (if τ = (a.cpu k).l "t" then 3 else c.g "state" τ)
      else c.g "state" τ := by
    intro τ
    rw [← ht]
    step_simp hp prog_eq with [progL]
    by_cases hz : c.g "state" ((c.cpu k).l "t") = 0 <;> simp [hz, Store.set_def]
  have hco : ((step prog c k v).cpu k).l "old" = c.g "state" ((a.cpu k).l "t") := by
    step_simp hp prog_eq with [progL]
    simp [upd_apply, ht]
  have has : ∀ τ, (step Scheduler.Loop.prog a k v).g "state" τ =
      if a.g "state" ((a.cpu k).l "t") = 0 then (if τ = (a.cpu k).l "t" then 3 else a.g "state" τ)
      else a.g "state" τ := by
    intro τ
    step_simp hpa Scheduler.Loop.prog_eq with [Scheduler.Loop.stateOf]
    by_cases hz : a.g "state" ((a.cpu k).l "t") = 0 <;> simp [hz, Store.set_def]
  have hao : ((step Scheduler.Loop.prog a k v).cpu k).l "old" = a.g "state" ((a.cpu k).l "t") := by
    step_simp hpa Scheduler.Loop.prog_eq with [Scheduler.Loop.stateOf]
    simp [upd_apply]
  have hQ := hq.same (by omega)
  subst hQ
  have hL := hl.mem_same (by omega)
  have hpop := same_step (R := popped) c k v (popped_out_iff h1 h2')
  have hlb := same_step (R := linkedB) c k v (linkedB_out_iff h3 h4)
  refine ⟨[v], he', ?_, ?_, h2.frame hinq hpop hL, hLQ.frame hpop hlb hL⟩
  · intro j hj
    show _ ↔ ((step Scheduler.Loop.prog a k v).cpu j).l "old" = 0
    by_cases e : j = k
    · rw [e, hco, hao]
      by_cases hm : L.mem ((a.cpu k).l "t")
      · have := (hS _).1 hm
        rw [this.1, this.2]; simp [WAKING, RUNNABLE]
      · rw [(hS _).2 hm]
    · rw [step_cpu_other _ _ _ _ _ e] at hj ⊢
      rw [step_cpu_other _ _ _ _ _ e]
      exact hO j hj
  · by_cases hm : L.mem ((a.cpu k).l "t")
    · have hw := (hS _).1 hm
      refine hS.frame ?_ ?_ hL
      · funext τ; rw [hcs τ, hw.1]; simp [WAKING]
      · funext τ
        show (step Scheduler.Loop.prog a k v).g "state" τ = _
        rw [has τ, hw.2]; simp [RUNNABLE]
    · have heq := (hS _).2 hm
      by_cases hz : c.g "state" ((a.cpu k).l "t") = 0
      · exact hS.store (i := (a.cpu k).l "t") (x := 3) (fun τ => by rw [hcs τ]; simp [hz])
          (fun τ => by
            show (step Scheduler.Loop.prog a k v).g "state" τ = _
            rw [has τ, heq]; simp [hz]) hm hL
      · refine hS.frame ?_ ?_ hL
        · funext τ; rw [hcs τ]; simp [hz]
        · funext τ
          show (step Scheduler.Loop.prog a k v).g "state" τ = _
          rw [has τ, heq]; simp [hz]

/-! ## The scan -/

set_option maxHeartbeats 1000000 in
/-- Before the pop, and at the jump after it, a scan step leaves the
CPU's popped thread as it was. -/
theorem popped_scan_k (c : Sys n) (k : Fin n) (v : Nat)
    (hr : (138 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 148) ∨ (150 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 154)) :
    ∀ τ, popped ((step prog c k v).cpu k) τ ↔ popped (c.cpu k) τ := by
  intro τ
  pc_cases (c.cpu k).pc : 138 .. 155 with hp
  · omega
  · by_cases hc : (c.cpu k).l "pp" < 4 <;>   -- 138
    by_cases hw : (c.cpu k).l "pp" < (c.cpu k).l "lw" + 1 <;>
      (step_simp hp prog_eq with [progL]; simp [popped, hp, hc, hw])
  · step_simp hp prog_eq with [progL]; simp [popped, hp]   -- 139
  · step_simp hp prog_eq with [progL]; simp [popped, hp]   -- 140
  · by_cases hc : (c.cpu k).l "next" = 0 <;>   -- 141
      (step_simp hp prog_eq with [progL]; simp [popped, hp, hc])
  · step_simp hp prog_eq with [progL]; simp [popped, hp]   -- 142
  · step_simp hp prog_eq with [progL]; simp [popped, hp]   -- 143
  · step_simp hp prog_eq with [progL]; simp [popped, hp]   -- 144
  · step_simp hp prog_eq with [progL]; simp [popped, hp]   -- 145
  · step_simp hp prog_eq with [progL]; simp [popped, hp]   -- 146
  · by_cases hc : (c.cpu k).l "next" = 0 <;>   -- 147
      (step_simp hp prog_eq with [progL]; simp [popped, hp, hc]) <;> omega
  · step_simp hp prog_eq with [progL]; simp [popped, hp]   -- 148
  · omega   -- 149
  · by_cases hc : (c.cpu k).l "nx" = 0 <;>   -- 150
      (step_simp hp prog_eq with [progL]; simp [popped, hp, hc])
  · step_simp hp prog_eq with [progL]; simp [popped, hp]   -- 151
  · step_simp hp prog_eq with [progL]; simp [popped, hp]   -- 152
  · step_simp hp prog_eq with [progL]; simp [popped, hp]   -- 153
  · step_simp hp prog_eq with [progL]; simp [popped, hp]   -- 154
  · omega

/-- The scan: no abstract step. At the pop the thread leaves its FIFO
and is this CPU's popped thread, so the membership word still stands
for it; it was on no wake list, for a thread on both is one its
drainer has linked and still holds the queue's lock for. -/
theorem ans_Sc (he : E c a) (hO : O c a) (hJ : JQ c Q) (hS : S c a L) (h2 : J2 c a Q L)
    (hLQ : LQ c Q L) (hq : Qrel c k Q Q') (hl : Lrel c k L L')
    (hmem : (c.cpu k).pc ∈ Scpcs) : Ans c a k v Q' L' := by
  obtain ⟨ins, hins, hchk⟩ := allAt_mem tblSc hmem
  obtain ⟨he', hsc', hst⟩ := E_scan he k v hins hchk
  have hr : 138 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 154 := by simp [Scpcs] at hmem; omega
  have h26 : ((step prog c k v).cpu k).pc ≠ 26 := by unfold inScan at hsc'; omega
  have hlbk : ∀ τ, linkedB ((step prog c k v).cpu k) τ ↔ linkedB (c.cpu k) τ :=
    linkedB_out_iff (by unfold lbP; omega) (by unfold lbP; unfold inScan at hsc'; omega)
  by_cases h131 : (c.cpu k).pc = 149
  · have hL := hl.mem_same (by omega)
    have hqr : ∀ τ, onQ Q' τ ↔ (onQ Q τ ∧ τ ≠ (c.cpu k).l "next") := by
      have h' := hq
      unfold Qrel at h'
      rw [h131] at h'
      simpa using h'
    have hfn := (hJ.cpu k).fnd (Or.inr (Or.inr h131))
    have hk' : ∀ τ, popped ((step prog c k v).cpu k) τ ↔ τ = (c.cpu k).l "next" := by
      intro τ
      have hnz := hfn.1
      step_simp h131 prog_eq with [progL]
      simp only [upd_same, popped]
      constructor
      · rintro ⟨e, -, -⟩; exact e.symm
      · rintro rfl; exact ⟨rfl, hnz, by omega⟩
    have hnl : ¬ L.mem ((c.cpu k).l "next") := by
      intro hm
      obtain ⟨-, -, hon⟩ := hLQ _ hm
      obtain ⟨j, hj⟩ := hon ⟨_, hJ.found_mem hfn⟩
      have hjp : (c.cpu j).pc = 101 ∨ (105 ≤ (c.cpu j).pc ∧ (c.cpu j).pc ≤ 108) := hj.2
      have hjk : j ≠ k := by rintro rfl; omega
      have hla := (hJ.cpu j).last (by omega)
      rw [hj.1] at hla
      exact hJ.cr_ne hjk ((hJ.cpu j).cr_ei (by omega)) (hfn.cr (by omega))
        (hJ.qs.disj _ _ _ (mem_of_getLast? hla) (hJ.found_mem hfn))
    refine ⟨[], he', hO.frame (fun j hj => step_cpu_other _ _ _ _ _ hj) (fun _ _ => rfl) h26,
      hS.frame hst rfl hL, ?_, ?_⟩
    · intro τ
      show a.g "inq" τ ≠ 0 ↔ _
      rw [h2 τ, hqr τ, hL τ]
      constructor
      · rintro (hon | ⟨j, hj⟩ | hm)
        · by_cases e : τ = (c.cpu k).l "next"
          · exact Or.inr (Or.inl ⟨k, (hk' τ).2 e⟩)
          · exact Or.inl ⟨hon, e⟩
        · have hjk : j ≠ k := by rintro rfl; unfold popped at hj; omega
          exact Or.inr (Or.inl ⟨j, by rw [step_cpu_other _ _ _ _ _ hjk]; exact hj⟩)
        · exact Or.inr (Or.inr hm)
      · rintro (⟨hon, -⟩ | ⟨j, hj⟩ | hm)
        · exact Or.inl hon
        · by_cases hjk : j = k
          · rw [hjk] at hj
            rw [(hk' τ).1 hj]
            exact Or.inl ⟨_, hJ.found_mem hfn⟩
          · rw [step_cpu_other _ _ _ _ _ hjk] at hj; exact Or.inr (Or.inl ⟨j, hj⟩)
        · exact Or.inr (Or.inr hm)
    · intro τ hm
      have hm0 := (hL τ).1 hm
      obtain ⟨hw, hnp, hq0⟩ := hLQ τ hm0
      refine ⟨hw, fun j hj => ?_, fun hon => ?_⟩
      · by_cases hjk : j = k
        · rw [hjk] at hj
          exact hnl ((hk' τ).1 hj ▸ hm0)
        · rw [step_cpu_other _ _ _ _ _ hjk] at hj; exact hnp j hj
      · obtain ⟨j, hj⟩ := hq0 ((hqr τ).1 hon).1
        have hjp : (c.cpu j).pc = 101 ∨ (105 ≤ (c.cpu j).pc ∧ (c.cpu j).pc ≤ 108) := hj.2
        have hjk : j ≠ k := by rintro rfl; omega
        exact ⟨j, by rw [step_cpu_other _ _ _ _ _ hjk]; exact hj⟩
  · exact ans_frame (vs := []) hO hS h2 hLQ hq hl (by omega) he' h26
      (popped_scan_k c k v (by omega)) hlbk hst rfl rfl

/-- After the pop, the test before the claim: a thread was popped and
the claim is next, or nothing was found and the abstract pick runs to
its end having chosen an idle thread. -/
theorem ans_133 (he : E c a) (hO : O c a) (hS : S c a L) (h2 : J2 c a Q L) (hLQ : LQ c Q L)
    (hI : Scheduler.Loop.Inv a) (hq : Qrel c k Q Q') (hl : Lrel c k L L')
    (hp : (c.cpu k).pc = 155) : Ans c a k v Q' L' := by
  have hpa : (a.cpu k).pc = 47 := by rw [he.pc k, hp]; rfl
  have hs : inScan (c.cpu k).pc := by unfold inScan; omega
  have hins : prog[(c.cpu k).pc]? = some (.br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 158) := by
    rw [hp, prog_eq]; rfl
  have hst : (step prog c k v).g "state" = c.g "state" :=
    step_word_frame hins (fun r hr => by simp [Instr.wref?] at hr)
  by_cases hc : (c.cpu k).l "next" = 0
  · have hrun := abs_none a k hpa (hI.inqIdle 1 (by decide))
    have hpc' : ((step prog c k v).cpu k).pc = 158 := by
      step_simp hp prog_eq with [progL]
      simp [hc]
    refine ans_frame (vs := [0, 0, 0, 0, 0]) hO hS h2 hLQ hq hl (by omega) ?_ (by omega) ?_
      (linkedB_out_iff (by unfold lbP; omega) (by unfold lbP; omega)) hst (by rw [hrun])
      (by rw [hrun])
    · rw [hrun]
      step_simp hp prog_eq with [progL]
      simp only [hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      refine he.step_k k _ _ _ _ (fun w hw i => (he.word hw i).symm) rfl (he.id k) ?_
      intro x hx
      have e1 : x ≠ "pt" := by rintro rfl; exact absurd hx (by decide)
      have e2 : x ≠ "pq" := by rintro rfl; exact absurd hx (by decide)
      have e3 : x ≠ "mem" := by rintro rfl; exact absurd hx (by decide)
      simp only [upd_apply, e1, e2, e3, ↓reduceIte]
      rw [maskC_out (by simp [inScan]), he.loc k hx]
      by_cases e : x = "next"
      · subst e; rw [maskC_next hs]; exact hc.symm
      · exact maskC_l e
    · intro τ
      step_simp hp prog_eq with [progL]
      simp [popped, hp, hc]
      omega
  · refine ans_frame (vs := []) hO hS h2 hLQ hq hl (by omega) ?_ ?_ ?_
      (linkedB_out_iff (by unfold lbP; omega) ?_) hst rfl rfl
    · show E (step prog c k v) a
      step_simp hp prog_eq with [progL]
      simp only [hc, bne_iff_ne, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      refine he.stay_k k _ _ (fun _ _ _ => rfl) (by rw [hp]; rfl) rfl ?_
      intro x _
      simp [maskC, inScan, hp]
    · step_simp hp prog_eq with [progL]
      simp [hc]
    · intro τ
      step_simp hp prog_eq with [progL]
      simp [popped, hp, hc]
    · step_simp hp prog_eq with [progL]
      simp [hc, lbP]

/-! ## The claim -/

/-- The claim's compare-and-swap is the abstract pick, whole: it
chooses the popped thread and the queue its membership word names,
passes its test, wins its compare-and-swap and clears the word. The
real compare-and-swap wins because the thread is RUNNABLE: it is on
no wake list, so its state word is the abstract one; its membership
word is set, and every window in which a set word goes with another
state is an enqueue that has linked the thread and not yet stored
its state, which would have the thread on a FIFO; it is popped, so
on none. -/
theorem ans_134 (he : E c a) (hO : O c a) (hJ : JQ c Q) (hS : S c a L) (h2 : J2 c a Q L)
    (hLQ : LQ c Q L) (hI : Scheduler.Loop.Inv a) (hB : Scheduler.Loop.Bound a)
    (hq : Qrel c k Q Q') (hl : Lrel c k L L') (hp : (c.cpu k).pc = 156) : Ans c a k v Q' L' := by
  have hpa : (a.cpu k).pc = 47 := by rw [he.pc k, hp]; rfl
  have hQ := hq.same (by omega)
  subst hQ
  have hL := hl.mem_same (by omega)
  have hnz : (c.cpu k).l "next" ≠ 0 := (hJ.cpu k).nz (by omega)
  have hpk : popped (c.cpu k) ((c.cpu k).l "next") := ⟨rfl, hnz, by omega⟩
  have hinq : a.g "inq" ((c.cpu k).l "next") ≠ 0 := (h2 _).2 (Or.inr (Or.inl ⟨k, hpk⟩))
  have hnl : ¬ L.mem ((c.cpu k).l "next") := fun hm => (hLQ _ hm).2.1 k hpk
  have hw : Scheduler.Loop.isWorker ((c.cpu k).l "next") := by
    unfold Scheduler.Loop.isWorker
    exact Nat.lt_of_not_le fun hle => hinq (hI.inqIdle _ hle)
  have hrun : a.g "state" ((c.cpu k).l "next") = RUNNABLE := by
    rcases hI.inqS _ hw hinq with h | ⟨j, (⟨ht, hpc⟩ | ⟨ht, hpc⟩) | ⟨hpp, hpc⟩⟩
    · exact h
    · exfalso
      have hjp := phi_eq_31 ((he.pc j).symm.trans hpc)
      have hns : ¬ inScan (c.cpu j).pc := by unfold inScan; omega
      have het : (c.cpu j).l "et" = (c.cpu k).l "next" := by
        rw [(hJ.cpu j).etA (by omega), ← he.locOut j hns (by decide)]; exact ht
      have hla := (hJ.cpu j).last (by omega)
      rw [het] at hla
      exact hJ.off k _ hpk _ (mem_of_getLast? hla)
    · exfalso
      have := phi_ne_53 (c.cpu j).pc
      rw [← he.pc j] at this
      rcases hpc with h | ⟨h, -⟩ <;> omega
    · exfalso
      have hjp := phi_eq_106 ((he.pc j).symm.trans hpc)
      have hns : ¬ inScan (c.cpu j).pc := by unfold inScan; omega
      have het : (c.cpu j).l "et" = (c.cpu k).l "next" := by
        rw [(hJ.cpu j).etC (by omega), ← he.locOut j hns (by decide)]; exact hpp
      have hla := (hJ.cpu j).last (by omega)
      rw [het] at hla
      exact hJ.off k _ hpk _ (mem_of_getLast? hla)
  have hstc : c.g "state" ((c.cpu k).l "next") = 2 := by
    rw [← (hS _).2 hnl]; exact hrun
  have hτ : (c.cpu k).l "next" ≤ 12 := hB.st _ (by rw [hrun]; decide)
  have hm : a.g "inq" ((c.cpu k).l "next") ≤ 4 := hB.inq _
  obtain ⟨t', ht'⟩ : ∃ t', (c.cpu k).l "next" = t' + 1 := ⟨(c.cpu k).l "next" - 1, by omega⟩
  rw [ht'] at hinq hrun hstc hτ hm hpk hnl
  obtain ⟨m', hm'⟩ : ∃ m', a.g "inq" (t' + 1) = m' + 1 := ⟨a.g "inq" (t' + 1) - 1, by omega⟩
  have hrunA : stepsK Scheduler.Loop.prog k a [t', 0, m', 0, 0, 0, 0, 0, 0, 0, 0] = _ :=
    abs_claim a k t' m' hpa (by omega) (by omega) hm' hrun
  have hpc' : ((step prog c k v).cpu k).pc = 157 := by
    step_simp hp prog_eq with [progL]
    simp
  have hk' : ∀ τ, ¬ popped ((step prog c k v).cpu k) τ := by
    intro τ hh; unfold popped at hh; omega
  have hcs : ∀ τ, (step prog c k v).g "state" τ = if τ = t' + 1 then 1 else c.g "state" τ := by
    intro τ
    step_simp hp prog_eq with [progL]
    simp only [ht', hstc, ↓reduceIte]
    simp [Store.set_def]
  have hlb := same_step (R := linkedB) c k v
    (linkedB_out_iff (by unfold lbP; omega) (by rw [hpc']; unfold lbP; omega))
  refine ⟨[t', 0, m', 0, 0, 0, 0, 0, 0, 0, 0], ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrunA]
    step_simp hp prog_eq with [progL]
    simp only [ht', hstc, ↓reduceIte]
    refine he.step_k k _ _ _ _ ?_ rfl (he.id k) ?_
    · intro w hw i
      have e1 : w ≠ "inq" := by rintro rfl; exact absurd hw (by decide)
      have e2 : w ≠ "state" := by rintro rfl; exact absurd hw (by decide)
      simp [Store.set_def, e1, e2, he.word hw i]
    · intro x hx
      have h1 : x ≠ "pt" := by rintro rfl; exact absurd hx (by decide)
      have h3 : x ≠ "pq" := by rintro rfl; exact absurd hx (by decide)
      have h4 : x ≠ "mem" := by rintro rfl; exact absurd hx (by decide)
      have h5 : x ≠ "old" := by rintro rfl; exact absurd hx (by decide)
      rw [maskC_out (by simp [inScan])]
      by_cases e1 : x = "next"
      · subst e1; simp [upd_apply, ht']
      · simp only [upd_apply, e1, h1, h3, h4, h5, ↓reduceIte]
        exact he.locNe k hx e1
  · rw [hrunA]
    exact hO.frame (fun j hj => step_cpu_other _ _ _ _ _ hj) (fun j hj => by simp [upd_ne _ _ _ _ hj])
      (by rw [hpc']; omega)
  · rw [hrunA]
    exact hS.store (i := t' + 1) (x := 1) hcs (fun τ => by simp [Store.set_def]) hnl hL
  · rw [hrunA]
    intro τ
    show ((a.g.set "state" (t' + 1) 1).set "inq" (t' + 1) 0) "inq" τ ≠ 0 ↔ _
    rw [hL τ]
    by_cases e : τ = t' + 1
    · rw [e]
      have e0 : ((a.g.set "state" (t' + 1) 1).set "inq" (t' + 1) 0) "inq" (t' + 1) = 0 := by
        simp [Store.set_def]
      rw [e0]
      constructor
      · intro h; exact absurd rfl h
      · rintro (⟨i, hi⟩ | ⟨j, hj⟩ | hm)
        · exact absurd hi (hJ.off k _ hpk i)
        · exfalso
          by_cases hjk : j = k
          · rw [hjk] at hj; exact hk' _ hj
          · rw [step_cpu_other _ _ _ _ _ hjk] at hj
            exact hjk (hJ.one j k _ hj hpk)
        · exact absurd hm hnl
    · have e' : ((a.g.set "state" (t' + 1) 1).set "inq" (t' + 1) 0) "inq" τ = a.g "inq" τ := by
        simp [Store.set_def, e]
      rw [e', h2 τ]
      constructor
      · rintro (hon | ⟨j, hj⟩ | hm)
        · exact Or.inl hon
        · have hjk : j ≠ k := by rintro rfl; exact e (hj.1.symm.trans ht')
          exact Or.inr (Or.inl ⟨j, by rw [step_cpu_other _ _ _ _ _ hjk]; exact hj⟩)
        · exact Or.inr (Or.inr hm)
      · rintro (hon | ⟨j, hj⟩ | hm)
        · exact Or.inl hon
        · by_cases hjk : j = k
          · rw [hjk] at hj; exact absurd hj (hk' _)
          · rw [step_cpu_other _ _ _ _ _ hjk] at hj; exact Or.inr (Or.inl ⟨j, hj⟩)
        · exact Or.inr (Or.inr hm)
  · intro τ hm
    obtain ⟨hw', hnp, hq0⟩ := hLQ τ ((hL τ).1 hm)
    refine ⟨hw', fun j hj => ?_, fun hon => ?_⟩
    · by_cases hjk : j = k
      · rw [hjk] at hj; exact hk' _ hj
      · rw [step_cpu_other _ _ _ _ _ hjk] at hj; exact hnp j hj
    · obtain ⟨j, hj⟩ := hq0 hon
      exact ⟨j, (hlb j τ).2 hj⟩

/-! ## The simulation -/

theorem E_init : E (init n) (init n) := by
  unfold E
  refine Sys.ext' rfl ?_ rfl
  funext j
  show rm.abs (maskC ((init n).cpu j)) = rm.proj ((init n).cpu j)
  rw [maskC_out (by simp [init, inScan])]
  rfl

theorem rel_init : Rel (init n) (init n) :=
  ⟨E_init, fun k h => by simp [init] at h, fun _ => [], { LH := fun _ => [], LD := fun _ => [] },
   JQ_init, JW_init, fun τ => ⟨fun hm => by simp [Lists.mem] at hm, fun _ => rfl⟩,
   fun τ => by simp [init, onQ, popped, Lists.mem], fun τ hm => by simp [Lists.mem] at hm⟩

/-- Every real step is answered by abstract steps of the same CPU
that keep the relation. -/
theorem rel_step (hn : n ≤ Scheduler.Loop.NCPU) (c a : Sys n) (k : Fin n) (v : Nat)
    (ha : Reach Scheduler.Loop.prog (init n) a) (hr : Rel c a) :
    ∃ a', Reach Scheduler.Loop.prog (init n) a' ∧ Rel (step prog c k v) a' := by
  obtain ⟨he, hO, Q, L, hJ, hW, hS, h2, hLQ⟩ := hr
  obtain ⟨hI, hB⟩ := Scheduler.Loop.bound_reach hn ha
  obtain ⟨Q', hJ', hq⟩ := JQ_step hJ (fresh_of he hJ hW h2 hLQ hI) k v
  obtain ⟨L', hW', hl⟩ := JW_step hW (freshW_of he h2 hI hB) k v
  have key : Ans c a k v Q' L' := by
    by_cases hlt : (c.cpu k).pc < 249
    · rcases cover _ hlt with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · rcases Spcs_sub _ h with hs | hs | hs | hs | hs | hs
        · exact ans_Sp he hO hS h2 hLQ hq hl hs h
        · exact ans_linkB he hO hJ hW hS h2 hLQ hq hl (Or.inl hs)
        · exact ans_midB he hO hS h2 hLQ hq hl (Or.inl hs)
        · exact ans_linkB he hO hJ hW hS h2 hLQ hq hl (Or.inr hs)
        · exact ans_midB he hO hS h2 hLQ hq hl (Or.inr hs)
        · exact ans_stateB he hO hJ hW hS h2 hLQ hq hl hs
      · rcases Mpcs_sub _ h with hs | hs | hs | hs
        · exact ans_Mp he hO hS h2 hLQ hq hl hs h
        · exact ans_3 he hO hS h2 hLQ hI hq hl hs
        · exact ans_25 he hO hS h2 hLQ hq hl hs
        · exact ans_213 he hO hS h2 hLQ hI hq hl hs
      · exact ans_Sc he hO hJ hS h2 hLQ hq hl h
      · exact ans_26 he hO hS h2 hLQ hq hl h
      · exact ans_28 he hO hS h2 hLQ hq hl h
      · exact ans_170 he hO hJ hS h2 hLQ hI hq hl h
      · exact ans_linkA he hO hJ hS h2 hLQ hI hq hl (Or.inl h)
      · exact ans_linkA he hO hJ hS h2 hLQ hI hq hl (Or.inr h)
      · exact ans_linkC he hO hJ hS h2 hLQ hI hq hl (Or.inl h)
      · exact ans_linkC he hO hJ hS h2 hLQ hI hq hl (Or.inr h)
      · exact ans_stateA he hO hJ hS h2 hLQ hI hq hl h
      · exact ans_stateC he hO hJ hS h2 hLQ hI hq hl h
      · exact ans_61 he hO hS h2 hLQ hI hq hl h
      · exact ans_119 he hO hS h2 hLQ hq hl h
      · exact ans_133 he hO hS h2 hLQ hI hq hl h
      · exact ans_134 he hO hJ hS h2 hLQ hI hB hq hl h
    · have hnone : prog[(c.cpu k).pc]? = none := by
        apply List.getElem?_eq_none; rw [prog_length]; omega
      have hs : step prog c k v = c := by simp only [step, hnone]
      have hQ := hq.same (by omega)
      subst hQ
      have hL := hl.mem_same (by omega)
      unfold Ans
      rw [hs]
      exact ⟨[], he, hO, hS.frame rfl rfl hL, h2.frame rfl (fun _ _ => Iff.rfl) hL,
        hLQ.frame (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) hL⟩
  obtain ⟨vs, he', hO', hS', h2', hLQ'⟩ := key
  exact ⟨stepsK Scheduler.Loop.prog k a vs, ha.stepsK k vs, he', hO', Q', L', hJ', hW', hS', h2',
    hLQ'⟩

/-- PLAN.md, 7b. Every state the scheduler loop reaches with the real
run queue and the real wake list in its calls is related to a state
that scheduler/loop.lean's abstract program reaches: the loop's
words, pcs, locals and contexts agree; the real queue words are
FIFOs and the real list words wake lists; the state words agree
except of a thread on a wake list, WAKING here and RUNNABLE there;
and the abstract membership word is set exactly of the threads on a
FIFO, popped from one, or on a wake list. -/
theorem rel_reach (hn : n ≤ Scheduler.Loop.NCPU) {c : Sys n} (h : Reach prog (init n) c) :
    ∃ a, Reach Scheduler.Loop.prog (init n) a ∧ Rel c a :=
  sim_reach rel_init (fun c a k v _ ha hr => rel_step hn c a k v ha hr) h

/-! No `sorry` beneath the theorem. -/

/-- info: 'Scheduler.Whole3.rel_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rel_reach

end Scheduler.Whole3
