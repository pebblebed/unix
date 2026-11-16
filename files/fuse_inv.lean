-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fuse
import model.Cut
import model.TSO

/-!
# files/fuse_inv.lean

The FUSE connection's program (files/fuse.lean): its invariant and
the lemmas a step is proved by. The step theorem and what the
invariant says of a run are files/fuse_step.lean's.

## The roles

* `Tk c`: the sender holds a ticket, from its draw from `ctr` to its
  last instruction; `c.l "u"` is the ticket.
* `Hold c`: the CPU has slot `c.l "i"` to itself and knows its word
  exactly: the sender filling it (`HoldF`), the sender that has seen
  it answered or aborted (`SeenDone`), the reader copying it out
  (`ROwn`), the writer copying a reply in (`WOwn`). These are the
  CPUs that may touch the request's fields.
* `SOwn c`: the sender of a request that expects a reply, from its
  queueing to its freeing the slot: the word is its unique id plus
  one of the six phases a request in flight has (`InS`).
* `OwesR c`, `OwesS c x`: the CPU has changed a word a reader, or
  slot `x`'s sender, may be asleep on, and has not yet counted the
  wait word up.
* `Cover g c x`: on an aborted connection, the CPU will see to slot
  `x` if its word is still queued or with the daemon: the abort's
  scan before it has passed `x`, or the sender or reader that put
  the word there and has yet to look at the abort word.

## The invariant

`Inv`: each CPU's facts at its pc (`CpuOKc`); two ticket holders
with one ticket are one CPU (`tdist`); two holders of one slot are
one CPU (`hexcl`); on an aborted connection every slot queued or
with the daemon is covered (`ab`); and no request is an orphan: a
word in FILL has the sender filling it (`orphF`), a word in READN
the reader copying it out (`orphN`), and a word of a request that
expects a reply, in any phase, its sender (`orphS`). Those are the
CPUs that free the slot; a word in PENDN has none, and is freed by
whichever reader or abort takes it.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Fuse
open Model

variable {n : Nat}

/-- The pcs no instruction leads to. -/
def deadPc (p : Nat) : Prop :=
  p = 8 ∨ p = 25 ∨ p = 30 ∨ p = 47 ∨ p = 69 ∨ p = 89 ∨ p = 96 ∨ p = 114 ∨ p = 122 ∨ p = 139 ∨
    p = 144 ∨ p = 155 ∨ p = 160 ∨ p = 165 ∨ p = 175

def Tk (c : Cpu) : Prop := 10 ≤ c.pc ∧ c.pc ≤ 81

def HoldF (c : Cpu) : Prop :=
  (c.pc = 15 ∧ c.l "old" = 0) ∨ c.pc = 16 ∨
    (c.l "got" ≠ 0 ∧ (c.pc = 11 ∨ c.pc = 13 ∨ c.pc = 17 ∨ c.pc = 19 ∨ c.pc = 20 ∨ c.pc = 32)) ∨
    (33 ≤ c.pc ∧ c.pc ≤ 35) ∨ c.pc = 37

/-- The word the sender loaded is its request answered or aborted. -/
def IsDone (c : Cpu) : Prop := c.l "st" = c.l "uq" + 512 ∨ c.l "st" = c.l "uq" + 576

def SeenDone (c : Cpu) : Prop :=
  ((c.pc = 55 ∨ c.pc = 59) ∧ IsDone c) ∨ (56 ≤ c.pc ∧ c.pc ≤ 58) ∨ (60 ≤ c.pc ∧ c.pc ≤ 62) ∨
    (c.l "fin" ≠ 0 ∧ (c.pc = 80 ∨ c.pc = 52)) ∨ c.pc = 81

def ROwn (c : Cpu) : Prop :=
  ((c.pc = 102 ∨ c.pc = 118) ∧ c.l "old" = c.l "st") ∨ c.pc = 103 ∨ c.pc = 119

def WOwn (c : Cpu) : Prop :=
  (c.pc = 162 ∧ c.l "old" = c.l "uq" + 384) ∨ c.pc = 166 ∨ c.pc = 167

def Hold (c : Cpu) : Prop := HoldF c ∨ SeenDone c ∨ ROwn c ∨ WOwn c

def SOwn (c : Cpu) : Prop :=
  (38 ≤ c.pc ∧ c.pc ≤ 40 ∧ c.l "nr" = 0) ∨ (48 ≤ c.pc ∧ c.pc ≤ 65) ∨
    (c.pc = 66 ∧ c.l "old" ≠ c.l "st") ∨ (70 ≤ c.pc ∧ c.pc ≤ 81)

/-- The word `w` is the request `uq` in flight: queued, being read,
with the daemon, being answered, answered or aborted. -/
def InS (w uq : Nat) : Prop :=
  w = uq + 128 ∨ w = uq + 256 ∨ w = uq + 384 ∨ w = uq + 448 ∨ w = uq + 512 ∨ w = uq + 576

/-- Slot `x`'s word `w` is queued (PEND or PENDN). -/
def Pend (w x : Nat) : Prop := w % 1024 = 128 + x ∨ w % 1024 = 192 + x

/-- Slot `x`'s word `w` is queued or with the daemon. -/
def Pend3 (w x : Nat) : Prop := w % 1024 = 128 + x ∨ w % 1024 = 192 + x ∨ w % 1024 = 384 + x

/-- Slot `x`'s word `w` is a request in flight with a sender waiting:
PEND, READ, SENT, ANSW, DONE or DONEA. -/
def SPh (w x : Nat) : Prop :=
  w % 1024 = 128 + x ∨ w % 1024 = 256 + x ∨ w % 1024 = 384 + x ∨ w % 1024 = 448 + x ∨
    w % 1024 = 512 + x ∨ w % 1024 = 576 + x

/-- A holder's word: FILL, READ, READN, ANSW, DONE or DONEA. -/
def HoldPh (w x : Nat) : Prop :=
  w % 1024 = 64 + x ∨ w % 1024 = 256 + x ∨ w % 1024 = 320 + x ∨ w % 1024 = 448 + x ∨
    w % 1024 = 512 + x ∨ w % 1024 = 576 + x

def OwesR (c : Cpu) : Prop := c.pc = 36 ∨ c.pc = 38 ∨ c.pc = 172

def OwesS (c : Cpu) (x : Nat) : Prop :=
  c.l "i" = x ∧
    ((c.pc = 102 ∧ c.l "old" = c.l "st") ∨ c.pc = 103 ∨ c.pc = 104 ∨
     (c.pc = 108 ∧ c.l "old" = c.l "st" + 256) ∨ c.pc = 109 ∨
     (c.pc = 162 ∧ c.l "old" = c.l "uq" + 384) ∨ c.pc = 166 ∨ c.pc = 167 ∨ c.pc = 168 ∨
     (c.pc = 181 ∧ c.l "old" = c.l "st") ∨ c.pc = 182 ∨
     (c.pc = 187 ∧ c.l "old" = c.l "st") ∨ c.pc = 188)

def Cover (g : Store) (c : Cpu) (x : Nat) : Prop :=
  ((c.pc = 172 ∨ c.pc = 173 ∨ c.pc = 176) ∧ c.l "old" = 0) ∨
  ((c.pc = 177 ∨ c.pc = 178 ∨ c.pc = 195) ∧ c.l "i" ≤ x) ∨
  (179 ≤ c.pc ∧ c.pc ≤ 194 ∧ c.l "i" < x) ∨
  ((c.pc = 179 ∨ c.pc = 180 ∨ c.pc = 185 ∨ c.pc = 186 ∨ c.pc = 191 ∨ c.pc = 192) ∧
     c.l "i" = x ∧ g "state" x = c.l "st") ∨
  (c.l "i" = x ∧ c.l "nr" ≠ 0 ∧ g "state" x = c.l "uq" + 192 ∧
     (c.pc = 36 ∨ c.pc = 38 ∨ c.pc = 39 ∨ (c.l "ab" ≠ 0 ∧ 40 ≤ c.pc ∧ c.pc ≤ 44))) ∨
  (c.l "i" = x ∧ c.l "nr" = 0 ∧ g "state" x = c.l "uq" + 128 ∧
     (c.pc = 38 ∨ c.pc = 39 ∨ (c.l "ab" ≠ 0 ∧ (c.pc = 40 ∨ c.pc = 48 ∨ c.pc = 49)))) ∨
  (c.l "i" = x ∧ g "state" x = c.l "st" + 256 ∧
     (c.pc = 104 ∨ c.pc = 105 ∨ (c.l "ab" ≠ 0 ∧ (c.pc = 106 ∨ c.pc = 107))))

/-- While slot `i`'s wait word is still `sq`, its word is still `st`
or a wake of the slot is owed. -/
structure SLS (g : Store) (ow : Prop) (i sq st : Nat) : Prop where
  h : g "seq" i = sq → g "state" i = st ∨ ow

/-- While the readers' wait word is still `sq`, `P` or a wake of the
readers is owed. -/
structure SLR (g : Store) (ow : Prop) (sq : Nat) (P : Prop) : Prop where
  h : g "rseq" 0 = sq → P ∨ ow

/-- No slot below `i` is queued. (These three are structures so that
a closer's `intro` does not open them.) -/
structure NPB (g : Store) (i : Nat) : Prop where
  h : ∀ x, x < i → x < 64 → ¬ Pend (g "state" x) x

/-- A CPU's facts at its pc. -/
structure CpuOKc (g : Store) (owR : Prop) (owS : Nat → Prop) (c : Cpu) : Prop where
  dead : deadPc c.pc → False
  tkt  : 10 ≤ c.pc ∧ c.pc ≤ 81 → c.l "u" < g "ctr" 0
  g0   : c.pc = 12 ∨ c.pc = 14 ∨ c.pc = 15 ∨ c.pc = 18 ∨ (21 ≤ c.pc ∧ c.pc ≤ 31) → c.l "got" = 0
  ilt  : c.pc = 14 ∨ c.pc = 15 → c.l "i" < 64
  fillv : HoldF c → c.l "i" < 64 ∧ g "state" (c.l "i") = c.l "u" * 1024 + 1024 + c.l "i" + 64
  uqv  : 34 ≤ c.pc ∧ c.pc ≤ 81 → c.l "uq" = c.l "u" * 1024 + 1024 + c.l "i" ∧ c.l "i" < 64
  nrn  : c.pc = 35 ∨ c.pc = 36 ∨ (41 ≤ c.pc ∧ c.pc ≤ 46) → c.l "nr" ≠ 0
  nrz  : c.pc = 37 ∨ (48 ≤ c.pc ∧ c.pc ≤ 81) → c.l "nr" = 0
  sown : SOwn c → InS (g "state" (c.l "i")) (c.l "uq")
  done : SeenDone c → g "state" (c.l "i") = c.l "st" ∧ IsDone c
  fz   : (53 ≤ c.pc ∧ c.pc ≤ 55) ∨ c.pc = 59 ∨ (63 ≤ c.pc ∧ c.pc ≤ 79) → c.l "fin" = 0
  st5  : c.pc = 59 → c.l "st" ≠ c.l "uq" + 512
  stnd : 63 ≤ c.pc ∧ c.pc ≤ 79 → ¬ IsDone c
  sab  : c.pc = 65 → c.l "st" = c.l "uq" + 128 ∨ c.l "st" = c.l "uq" + 384
  sqleS : 54 ≤ c.pc ∧ c.pc ≤ 79 → c.l "sq" ≤ g "seq" (c.l "i")
  slS  : c.pc = 55 ∨ c.pc = 59 ∨ (63 ≤ c.pc ∧ c.pc ≤ 65) ∨ (71 ≤ c.pc ∧ c.pc ≤ 79) →
           SLS g (owS (c.l "i")) (c.l "i") (c.l "sq") (c.l "st")
  rilt : 99 ≤ c.pc ∧ c.pc ≤ 124 → c.l "i" < 64
  rpe  : 101 ≤ c.pc ∧ c.pc ≤ 115 → c.l "st" % 1024 = 128 + c.l "i"
  rpn  : 117 ≤ c.pc ∧ c.pc ≤ 123 → c.l "st" % 1024 = 192 + c.l "i"
  rnp  : c.pc = 116 → c.l "st" % 1024 ≠ 128 + c.l "i"
  rown : ROwn c → g "state" (c.l "i") = c.l "st" + 128
  ige  : 126 ≤ c.pc ∧ c.pc ≤ 135 → 64 ≤ c.l "i"
  arm  : 127 ≤ c.pc ∧ c.pc ≤ 135 → c.l "armed" ≠ 0
  sqleR : c.pc = 147 ∨ (91 ≤ c.pc ∧ c.pc ≤ 140) → c.l "armed" ≠ 0 → c.l "sq" ≤ g "rseq" 0
  slRa0 : c.pc = 93 → c.l "armed" ≠ 0 ∧ c.l "ab" = 0 → SLR g owR (c.l "sq") (g "abort" 0 = 0)
  slRa : (97 ≤ c.pc ∧ c.pc ≤ 102) ∨ (115 ≤ c.pc ∧ c.pc ≤ 118) ∨ (123 ≤ c.pc ∧ c.pc ≤ 135) →
           c.l "armed" ≠ 0 → SLR g owR (c.l "sq") (g "abort" 0 = 0)
  slRs : (98 ≤ c.pc ∧ c.pc ≤ 101) ∨ (115 ≤ c.pc ∧ c.pc ≤ 117) ∨ (123 ≤ c.pc ∧ c.pc ≤ 135) →
           c.l "armed" ≠ 0 → SLR g owR (c.l "sq") (NPB g (c.l "i"))
  slRsF : c.pc = 102 ∨ c.pc = 118 → c.l "armed" ≠ 0 ∧ c.l "old" ≠ c.l "st" →
           SLR g owR (c.l "sq") (NPB g (c.l "i"))
  slR3 : c.pc = 100 ∨ c.pc = 101 ∨ c.pc = 116 ∨ c.pc = 117 → c.l "armed" ≠ 0 →
           SLR g owR (c.l "sq")
             (¬ Pend (g "state" (c.l "i")) (c.l "i") ∨ g "state" (c.l "i") = c.l "st")
  slR2F : c.pc = 102 ∨ c.pc = 118 → c.l "armed" ≠ 0 ∧ c.l "old" ≠ c.l "st" →
           SLR g owR (c.l "sq") (¬ Pend (g "state" (c.l "i")) (c.l "i"))
  slR2 : c.pc = 115 ∨ c.pc = 123 ∨ c.pc = 124 → c.l "armed" ≠ 0 →
           SLR g owR (c.l "sq") (¬ Pend (g "state" (c.l "i")) (c.l "i"))
  wi   : c.pc = 157 → c.l "i" < 64
  wv   : 161 ≤ c.pc ∧ c.pc ≤ 168 → c.l "i" < 64 ∧ c.l "uq" % 1024 = c.l "i"
  wown : WOwn c → g "state" (c.l "i") = c.l "uq" + 448
  ailt : 178 ≤ c.pc ∧ c.pc ≤ 194 → c.l "i" < 64
  ape  : 180 ≤ c.pc ∧ c.pc ≤ 184 → c.l "st" % 1024 = 128 + c.l "i"
  ase  : 186 ≤ c.pc ∧ c.pc ≤ 190 → c.l "st" % 1024 = 384 + c.l "i"
  apn  : 192 ≤ c.pc ∧ c.pc ≤ 193 → c.l "st" % 1024 = 192 + c.l "i"
  anp  : c.pc = 185 ∨ c.pc = 191 → c.l "st" % 1024 ≠ 128 + c.l "i"
  ans  : c.pc = 191 → c.l "st" % 1024 ≠ 384 + c.l "i"

/-- Some CPU owes the readers a wake; some CPU owes slot `x`'s
sender one. -/
def owedR (s : Sys n) : Prop := ∃ j, OwesR (s.cpu j)
def owedS (s : Sys n) (x : Nat) : Prop := ∃ j, OwesS (s.cpu j) x

structure Inv (s : Sys n) : Prop where
  cpu   : ∀ k, CpuOKc s.g (owedR s) (owedS s) (s.cpu k)
  tdist : ∀ j k, Tk (s.cpu j) → Tk (s.cpu k) → (s.cpu j).l "u" = (s.cpu k).l "u" → j = k
  hexcl : ∀ j k, Hold (s.cpu j) → Hold (s.cpu k) → (s.cpu j).l "i" = (s.cpu k).l "i" → j = k
  ab    : s.g "abort" 0 ≠ 0 → ∀ x, x < 64 → Pend3 (s.g "state" x) x → ∃ j, Cover s.g (s.cpu j) x
  orphS : ∀ x, x < 64 → SPh (s.g "state" x) x → ∃ j, SOwn (s.cpu j) ∧ (s.cpu j).l "i" = x
  orphF : ∀ x, x < 64 → s.g "state" x % 1024 = 64 + x → ∃ j, HoldF (s.cpu j) ∧ (s.cpu j).l "i" = x
  orphN : ∀ x, x < 64 → s.g "state" x % 1024 = 320 + x → ∃ j, ROwn (s.cpu j) ∧ (s.cpu j).l "i" = x

/-! ## What a CPU's facts say of its slot's word -/

theorem sown_tk {c : Cpu} (h : SOwn c) : 34 ≤ c.pc ∧ c.pc ≤ 81 := by
  unfold SOwn at h; omega

theorem seen_tk {c : Cpu} (h : SeenDone c) : 34 ≤ c.pc ∧ c.pc ≤ 81 := by
  unfold SeenDone at h; omega

theorem slS_sown {c : Cpu}
    (h : c.pc = 55 ∨ c.pc = 59 ∨ (63 ≤ c.pc ∧ c.pc ≤ 65) ∨ (71 ≤ c.pc ∧ c.pc ≤ 79)) : SOwn c := by
  unfold SOwn; omega

/-- A holder's word has a holder's phase. -/
theorem CpuOKc.hold_ph {g : Store} {owR : Prop} {owS : Nat → Prop} {c : Cpu}
    (hc : CpuOKc g owR owS c) (hh : Hold c) : HoldPh (g "state" (c.l "i")) (c.l "i") := by
  unfold HoldPh
  rcases hh with hf | hd | hr | hw
  · obtain ⟨hi, hv⟩ := hc.fillv hf
    rw [hv]; omega
  · obtain ⟨hv, hd'⟩ := hc.done hd
    obtain ⟨hu, hi⟩ := hc.uqv (seen_tk hd)
    unfold IsDone at hd'
    rw [hv]; omega
  · have hv := hc.rown hr
    unfold ROwn at hr
    have hi := hc.rilt (by omega)
    rw [hv]
    by_cases hp : c.pc = 102 ∨ c.pc = 103
    · have := hc.rpe (by omega); omega
    · have := hc.rpn (by omega); omega
  · have hv := hc.wown hw
    unfold WOwn at hw
    obtain ⟨hi, hu⟩ := hc.wv (by omega)
    rw [hv]; omega

theorem seen_sown {c : Cpu} (h : SeenDone c) : SOwn c := by
  unfold SeenDone at h; unfold SOwn; omega

/-- A holder that has not seen its request done has a word in FILL,
READ, READN or ANSW. -/
theorem CpuOKc.hold_ph' {g : Store} {owR : Prop} {owS : Nat → Prop} {c : Cpu}
    (hc : CpuOKc g owR owS c) (hh : Hold c) :
    SeenDone c ∨ g "state" (c.l "i") % 1024 = 64 + c.l "i" ∨
      g "state" (c.l "i") % 1024 = 256 + c.l "i" ∨ g "state" (c.l "i") % 1024 = 320 + c.l "i" ∨
      g "state" (c.l "i") % 1024 = 448 + c.l "i" := by
  rcases hh with hf | hd | hr | hw
  · obtain ⟨hi, hv⟩ := hc.fillv hf
    rw [hv]; omega
  · exact Or.inl hd
  · have hv := hc.rown hr
    unfold ROwn at hr
    have hi := hc.rilt (by omega)
    rw [hv]
    by_cases hp : c.pc = 102 ∨ c.pc = 103
    · have := hc.rpe (by omega); omega
    · have := hc.rpn (by omega); omega
  · have hv := hc.wown hw
    unfold WOwn at hw
    obtain ⟨hi, hu⟩ := hc.wv (by omega)
    rw [hv]; omega

/-- An owner's word is its unique id in flight; the id's low digits
are the slot. -/
theorem CpuOKc.sown_uq {g : Store} {owR : Prop} {owS : Nat → Prop} {c : Cpu}
    (hc : CpuOKc g owR owS c) (hs : SOwn c) :
    c.l "uq" % 1024 = c.l "i" ∧ c.l "i" < 64 ∧ InS (g "state" (c.l "i")) (c.l "uq") := by
  obtain ⟨hu, hi⟩ := hc.uqv (sown_tk hs)
  exact ⟨by omega, hi, hc.sown hs⟩

/-- Two requests in flight in one slot with one word are one
request. -/
theorem InS.uq_eq {w a b x : Nat} (ha : InS w a) (hb : InS w b)
    (hax : a % 1024 = x) (hbx : b % 1024 = x) : a = b := by
  unfold InS at ha hb; omega

/-! ## A CPU's facts across another's step -/

/-- Across a write of slot `x`'s word to `b`. -/
theorem CpuOKc.frame {g g' : Store} {owR owR' : Prop} {owS owS' : Nat → Prop} {c : Cpu}
    (hc : CpuOKc g owR owS c) (x b : Nat)
    (hg : ∀ w i, (w = "state" ∧ i = x → False) → g' w i = g w i)
    (hb : g' "state" x = b)
    (h1 : Hold c → c.l "i" ≠ x)
    (h2 : SOwn c → c.l "i" = x → InS b (c.l "uq") ∧ owS' x)
    (h3 : ¬ Pend b x ∨ owR')
    (hR : owR → owR') (hS : ∀ y, owS y → owS' y) :
    CpuOKc g' owR' owS' c := by
  have hst : ∀ i, i ≠ x → g' "state" i = g "state" i := fun i hi => hg _ _ (fun h => hi h.2)
  have hctr : g' "ctr" 0 = g "ctr" 0 := hg _ _ (fun h => absurd h.1 (by decide))
  have hseq : ∀ i, g' "seq" i = g "seq" i := fun i => hg _ _ (fun h => absurd h.1 (by decide))
  have hrs : g' "rseq" 0 = g "rseq" 0 := hg _ _ (fun h => absurd h.1 (by decide))
  have hab : g' "abort" 0 = g "abort" 0 := hg _ _ (fun h => absurd h.1 (by decide))
  have npb : ∀ i, SLR g owR (c.l "sq") (NPB g i) → SLR g' owR' (c.l "sq") (NPB g' i) := by
    intro i h
    refine ⟨fun hq => ?_⟩
    rw [hrs] at hq
    rcases h.h hq with h | h
    · rcases h3 with h3 | h3
      · left; refine ⟨fun y hy hy' => ?_⟩
        by_cases hyx : y = x
        · rw [hyx, hb]; exact h3
        · rw [hst y hyx]; exact h.h y hy hy'
      · exact Or.inr h3
    · exact Or.inr (hR h)
  have cur3 : ∀ st, SLR g owR (c.l "sq")
        (¬ Pend (g "state" (c.l "i")) (c.l "i") ∨ g "state" (c.l "i") = st) →
      SLR g' owR' (c.l "sq")
        (¬ Pend (g' "state" (c.l "i")) (c.l "i") ∨ g' "state" (c.l "i") = st) := by
    intro st h
    refine ⟨fun hq => ?_⟩
    rw [hrs] at hq
    by_cases hix : c.l "i" = x
    · rcases h3 with h3 | h3
      · left; left; rw [hix, hb]; exact h3
      · exact Or.inr h3
    · rw [hst _ hix]; exact (h.h hq).imp id hR
  have cur2 : SLR g owR (c.l "sq") (¬ Pend (g "state" (c.l "i")) (c.l "i")) →
      SLR g' owR' (c.l "sq") (¬ Pend (g' "state" (c.l "i")) (c.l "i")) := by
    intro h
    refine ⟨fun hq => ?_⟩
    rw [hrs] at hq
    by_cases hix : c.l "i" = x
    · rcases h3 with h3 | h3
      · left; rw [hix, hb]; exact h3
      · exact Or.inr h3
    · rw [hst _ hix]; exact (h.h hq).imp id hR
  have sla : SLR g owR (c.l "sq") (g "abort" 0 = 0) → SLR g' owR' (c.l "sq") (g' "abort" 0 = 0) := by
    intro h
    refine ⟨fun hq => ?_⟩
    rw [hrs] at hq; rw [hab]; exact (h.h hq).imp id hR
  exact
    { dead := hc.dead
      tkt := fun hp => by rw [hctr]; exact hc.tkt hp
      g0 := hc.g0
      ilt := hc.ilt
      fillv := fun hh => by rw [hst _ (h1 (Or.inl hh))]; exact hc.fillv hh
      uqv := hc.uqv
      nrn := hc.nrn
      nrz := hc.nrz
      sown := fun hs => by
        by_cases hix : c.l "i" = x
        · rw [hix, hb]; exact (h2 hs hix).1
        · rw [hst _ hix]; exact hc.sown hs
      done := fun hd => by rw [hst _ (h1 (Or.inr (Or.inl hd)))]; exact hc.done hd
      fz := hc.fz
      st5 := hc.st5
      stnd := hc.stnd
      sab := hc.sab
      sqleS := fun hp => by rw [hseq]; exact hc.sqleS hp
      slS := fun hp => ⟨fun hq => by
        rw [hseq] at hq
        by_cases hix : c.l "i" = x
        · exact Or.inr (hix ▸ (h2 (slS_sown hp) hix).2)
        · rw [hst _ hix]; exact ((hc.slS hp).h hq).imp id (hS _)⟩
      rilt := hc.rilt
      rpe := hc.rpe
      rpn := hc.rpn
      rnp := hc.rnp
      rown := fun hr => by
        rw [hst _ (h1 (Or.inr (Or.inr (Or.inl hr))))]; exact hc.rown hr
      ige := hc.ige
      arm := hc.arm
      sqleR := fun hp ha => by rw [hrs]; exact hc.sqleR hp ha
      slRa0 := fun hp ha => sla (hc.slRa0 hp ha)
      slRa := fun hp ha => sla (hc.slRa hp ha)
      slRs := fun hp ha => npb _ (hc.slRs hp ha)
      slRsF := fun hp ha => npb _ (hc.slRsF hp ha)
      slR3 := fun hp ha => cur3 _ (hc.slR3 hp ha)
      slR2F := fun hp ha => cur2 (hc.slR2F hp ha)
      slR2 := fun hp ha => cur2 (hc.slR2 hp ha)
      wi := hc.wi
      wv := hc.wv
      wown := fun hw => by
        rw [hst _ (h1 (Or.inr (Or.inr (Or.inr hw))))]; exact hc.wown hw
      ailt := hc.ailt
      ape := hc.ape
      ase := hc.ase
      apn := hc.apn
      anp := hc.anp
      ans := hc.ans }

/-- Across a step that writes no slot's word. -/
theorem CpuOKc.other {g g' : Store} {owR owR' : Prop} {owS owS' : Nat → Prop} {c : Cpu}
    (hc : CpuOKc g owR owS c)
    (hst : ∀ i, g' "state" i = g "state" i)
    (hctr : g "ctr" 0 ≤ g' "ctr" 0)
    (hsS : c.l "sq" ≤ g "seq" (c.l "i") → c.l "sq" ≤ g' "seq" (c.l "i") ∧
            (g' "seq" (c.l "i") = c.l "sq" →
              g "seq" (c.l "i") = c.l "sq" ∧ (owS (c.l "i") → owS' (c.l "i"))))
    (hsR : c.l "sq" ≤ g "rseq" 0 → c.l "sq" ≤ g' "rseq" 0 ∧
            (g' "rseq" 0 = c.l "sq" →
              g "rseq" 0 = c.l "sq" ∧ (owR → owR') ∧ (g "abort" 0 = 0 → g' "abort" 0 = 0 ∨ owR'))) :
    CpuOKc g' owR' owS' c := by
  have npe : ∀ i, NPB g i → NPB g' i := by
    intro i h; exact ⟨fun y hy hy' => by rw [hst]; exact h.h y hy hy'⟩
  have slr : ∀ (P P' : Prop), (P → P') → c.l "sq" ≤ g "rseq" 0 →
      SLR g owR (c.l "sq") P → SLR g' owR' (c.l "sq") P' := by
    intro P P' hP hle h
    refine ⟨fun hq => ?_⟩
    obtain ⟨hq', hR, _⟩ := (hsR hle).2 hq
    exact (h.h hq').imp hP hR
  have sla : c.l "sq" ≤ g "rseq" 0 →
      SLR g owR (c.l "sq") (g "abort" 0 = 0) → SLR g' owR' (c.l "sq") (g' "abort" 0 = 0) := by
    intro hle h
    refine ⟨fun hq => ?_⟩
    obtain ⟨hq', hR, hA⟩ := (hsR hle).2 hq
    rcases h.h hq' with h0 | h0
    · exact hA h0
    · exact Or.inr (hR h0)
  exact
    { dead := hc.dead
      tkt := fun hp => Nat.lt_of_lt_of_le (hc.tkt hp) hctr
      g0 := hc.g0
      ilt := hc.ilt
      fillv := fun hh => by rw [hst]; exact hc.fillv hh
      uqv := hc.uqv
      nrn := hc.nrn
      nrz := hc.nrz
      sown := fun hs => by rw [hst]; exact hc.sown hs
      done := fun hd => by rw [hst]; exact hc.done hd
      fz := hc.fz
      st5 := hc.st5
      stnd := hc.stnd
      sab := hc.sab
      sqleS := fun hp => (hsS (hc.sqleS hp)).1
      slS := fun hp => ⟨fun hq => by
        obtain ⟨hq', hS⟩ := (hsS (hc.sqleS (by omega))).2 hq
        rw [hst]; exact ((hc.slS hp).h hq').imp id hS⟩
      rilt := hc.rilt
      rpe := hc.rpe
      rpn := hc.rpn
      rnp := hc.rnp
      rown := fun hr => by rw [hst]; exact hc.rown hr
      ige := hc.ige
      arm := hc.arm
      sqleR := fun hp ha => (hsR (hc.sqleR hp ha)).1
      slRa0 := fun hp ha => sla (hc.sqleR (by omega) ha.1) (hc.slRa0 hp ha)
      slRa := fun hp ha => sla (hc.sqleR (by omega) ha) (hc.slRa hp ha)
      slRs := fun hp ha => slr _ _ (npe _) (hc.sqleR (by omega) ha) (hc.slRs hp ha)
      slRsF := fun hp ha => slr _ _ (npe _) (hc.sqleR (by omega) ha.1) (hc.slRsF hp ha)
      slR3 := fun hp ha => by
        rw [hst]; exact slr _ _ id (hc.sqleR (by omega) ha) (hc.slR3 hp ha)
      slR2F := fun hp ha => by
        rw [hst]; exact slr _ _ id (hc.sqleR (by omega) ha.1) (hc.slR2F hp ha)
      slR2 := fun hp ha => by
        rw [hst]; exact slr _ _ id (hc.sqleR (by omega) ha) (hc.slR2 hp ha)
      wi := hc.wi
      wv := hc.wv
      wown := fun hw => by rw [hst]; exact hc.wown hw
      ailt := hc.ailt
      ape := hc.ape
      ase := hc.ase
      apn := hc.apn
      anp := hc.anp
      ans := hc.ans }

/-- With the memory as it was and the debts only grown. -/
theorem CpuOKc.mono {g : Store} {owR owR' : Prop} {owS owS' : Nat → Prop} {c : Cpu}
    (hc : CpuOKc g owR owS c) (hR : owR → owR') (hS : ∀ y, owS y → owS' y) :
    CpuOKc g owR' owS' c :=
  hc.other (fun _ => rfl) (Nat.le_refl _) (fun h => ⟨h, fun hq => ⟨hq, hS _⟩⟩)
    (fun h => ⟨h, fun hq => ⟨hq, hR, Or.inl⟩⟩)

/-- A cover reads only the word of the slot it covers. -/
theorem Cover.frame {g g' : Store} {c : Cpu} {y : Nat} (hy : g' "state" y = g "state" y)
    (h : Cover g c y) : Cover g' c y := by
  unfold Cover at h ⊢; rw [hy]; exact h

/-! ## The debts and the roles of a state with one CPU replaced -/

theorem owedR_upd {s : Sys n} {k : Fin n} {c' : Cpu} (g' : Store)
    (ho : OwesR (s.cpu k) → OwesR c') :
    owedR s → owedR (n := n) { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  rintro ⟨j, hj⟩
  refine ⟨j, ?_⟩
  by_cases hjk : j = k
  · subst hjk; simpa [upd_apply] using ho hj
  · simpa [upd_apply, hjk] using hj

theorem owedS_upd {s : Sys n} {k : Fin n} {c' : Cpu} (g' : Store) (y : Nat)
    (ho : OwesS (s.cpu k) y → OwesS c' y) :
    owedS s y → owedS (n := n) { g := g', cpu := upd s.cpu k c', ctx := s.ctx } y := by
  rintro ⟨j, hj⟩
  refine ⟨j, ?_⟩
  by_cases hjk : j = k
  · subst hjk; simpa [upd_apply] using ho hj
  · simpa [upd_apply, hjk] using hj

theorem owedR_self {s : Sys n} {k : Fin n} {c' : Cpu} (g' : Store) (ho : OwesR c') :
    owedR (n := n) { g := g', cpu := upd s.cpu k c', ctx := s.ctx } :=
  ⟨k, by simpa [upd_apply] using ho⟩

theorem owedS_self {s : Sys n} {k : Fin n} {c' : Cpu} (g' : Store) {x : Nat} (ho : OwesS c' x) :
    owedS (n := n) { g := g', cpu := upd s.cpu k c', ctx := s.ctx } x :=
  ⟨k, by simpa [upd_apply] using ho⟩

/-- The tickets and the holds of a state with one CPU replaced. -/
theorem tdist_upd {s : Sys n} (h : Inv s) {k : Fin n} {c' : Cpu}
    (ht : Tk c' → (Tk (s.cpu k) ∧ c'.l "u" = (s.cpu k).l "u") ∨
            ∀ j, j ≠ k → Tk (s.cpu j) → (s.cpu j).l "u" ≠ c'.l "u") :
    ∀ a b, Tk (upd s.cpu k c' a) → Tk (upd s.cpu k c' b) →
      (upd s.cpu k c' a).l "u" = (upd s.cpu k c' b).l "u" → a = b := by
  intro a b ha hb hu
  by_cases hak : a = k
  · by_cases hbk : b = k
    · rw [hak, hbk]
    · rw [hak] at ha hu
      simp only [upd_same] at ha hu
      simp only [upd_apply, hbk, ite_false] at hb hu
      rcases ht ha with ⟨hk, hku⟩ | hne
      · rw [hak]; exact h.tdist k b hk hb (by rw [← hku]; exact hu)
      · exact absurd hu.symm (hne b hbk hb)
  · simp only [upd_apply, hak, ite_false] at ha hu
    by_cases hbk : b = k
    · rw [hbk] at hb hu
      simp only [upd_same] at hb hu
      rcases ht hb with ⟨hk, hku⟩ | hne
      · rw [hbk]; exact h.tdist a k ha hk (by rw [← hku]; exact hu)
      · exact absurd hu (hne a hak ha)
    · simp only [upd_apply, hbk, ite_false] at hb hu
      exact h.tdist a b ha hb hu

theorem hexcl_upd {s : Sys n} (h : Inv s) {k : Fin n} {c' : Cpu}
    (hh : Hold c' → (Hold (s.cpu k) ∧ c'.l "i" = (s.cpu k).l "i") ∨
            ∀ j, j ≠ k → Hold (s.cpu j) → (s.cpu j).l "i" ≠ c'.l "i") :
    ∀ a b, Hold (upd s.cpu k c' a) → Hold (upd s.cpu k c' b) →
      (upd s.cpu k c' a).l "i" = (upd s.cpu k c' b).l "i" → a = b := by
  intro a b ha hb hu
  by_cases hak : a = k
  · by_cases hbk : b = k
    · rw [hak, hbk]
    · rw [hak] at ha hu
      simp only [upd_same] at ha hu
      simp only [upd_apply, hbk, ite_false] at hb hu
      rcases hh ha with ⟨hk, hki⟩ | hne
      · rw [hak]; exact h.hexcl k b hk hb (by rw [← hki]; exact hu)
      · exact absurd hu.symm (hne b hbk hb)
  · simp only [upd_apply, hak, ite_false] at ha hu
    by_cases hbk : b = k
    · rw [hbk] at hb hu
      simp only [upd_same] at hb hu
      rcases hh hb with ⟨hk, hki⟩ | hne
      · rw [hbk]; exact h.hexcl a k ha hk (by rw [← hki]; exact hu)
      · exact absurd hu (hne a hak ha)
    · simp only [upd_apply, hbk, ite_false] at hb hu
      exact h.hexcl a b ha hb hu

/-- A role's CPU for a slot, in a state with one CPU replaced, when
the replaced CPU keeps the role. -/
theorem role_upd {s : Sys n} {k : Fin n} {c' : Cpu} {R : Cpu → Prop} {x : Nat}
    (hk : R (s.cpu k) → R c' ∧ c'.l "i" = (s.cpu k).l "i") :
    (∃ j, R (s.cpu j) ∧ (s.cpu j).l "i" = x) →
      ∃ j, R (upd s.cpu k c' j) ∧ (upd s.cpu k c' j).l "i" = x := by
  rintro ⟨j, hj, hx⟩
  refine ⟨j, ?_⟩
  by_cases hjk : j = k
  · subst hjk
    obtain ⟨h1, h2⟩ := hk hj
    simp only [upd_same]; exact ⟨h1, by rw [h2]; exact hx⟩
  · simp only [upd_apply, hjk, ite_false]; exact ⟨hj, hx⟩

/-! ## The steps -/

/-- A step that writes no slot's word: the other CPUs' facts are
given (`hoth`), the stepping CPU's in the new memory. -/
theorem Inv.ns {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hst : ∀ i, g' "state" i = s.g "state" i)
    (hoth : ∀ j, j ≠ k →
      CpuOKc g' (owedR (n := n) { g := g', cpu := upd s.cpu k c', ctx := s.ctx })
        (owedS (n := n) { g := g', cpu := upd s.cpu k c', ctx := s.ctx }) (s.cpu j))
    (ht : Tk c' → (Tk (s.cpu k) ∧ c'.l "u" = (s.cpu k).l "u") ∨
            ∀ j, j ≠ k → Tk (s.cpu j) → (s.cpu j).l "u" ≠ c'.l "u")
    (hh : Hold c' → (Hold (s.cpu k) ∧ c'.l "i" = (s.cpu k).l "i") ∨
            ∀ j, j ≠ k → Hold (s.cpu j) → (s.cpu j).l "i" ≠ c'.l "i")
    (hab : g' "abort" 0 ≠ 0 → ∀ y, y < 64 → Pend3 (s.g "state" y) y →
            (s.g "abort" 0 ≠ 0 ∧ (Cover s.g (s.cpu k) y → Cover s.g c' y)) ∨ Cover s.g c' y)
    (hk : CpuOKc g' (owedR (n := n) { g := g', cpu := upd s.cpu k c', ctx := s.ctx })
        (owedS (n := n) { g := g', cpu := upd s.cpu k c', ctx := s.ctx }) c')
    (hkS : SOwn (s.cpu k) → SOwn c' ∧ c'.l "i" = (s.cpu k).l "i")
    (hkF : HoldF (s.cpu k) → HoldF c' ∧ c'.l "i" = (s.cpu k).l "i")
    (hkN : ROwn (s.cpu k) → ROwn c' ∧ c'.l "i" = (s.cpu k).l "i") :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine ⟨fun j => ?_, tdist_upd h ht, hexcl_upd h hh, fun ha y hy hp => ?_,
    fun x hx hp => role_upd hkS (h.orphS x hx (by rw [← hst]; exact hp)),
    fun x hx hp => role_upd hkF (h.orphF x hx (by rw [← hst]; exact hp)),
    fun x hx hp => role_upd hkN (h.orphN x hx (by rw [← hst]; exact hp))⟩
  · by_cases hjk : j = k
    · subst hjk; simp only [upd_same]; exact hk
    · simp only [upd_apply, hjk, ite_false]; exact hoth j hjk
  · dsimp only at ha hp ⊢
    rw [hst] at hp
    rcases hab ha y hy hp with ⟨ha0, hc⟩ | hc
    · obtain ⟨j, hj⟩ := h.ab ha0 y hy hp
      by_cases hjk : j = k
      · subst hjk
        exact ⟨j, by simpa [upd_apply] using Cover.frame (hst y) (hc hj)⟩
      · exact ⟨j, by simpa [upd_apply, hjk] using Cover.frame (hst y) hj⟩
    · exact ⟨k, by simpa [upd_apply] using Cover.frame (hst y) hc⟩

/-- A step that writes no word. -/
theorem Inv.local {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (hoR : OwesR (s.cpu k) → OwesR c')
    (hoS : ∀ y, OwesS (s.cpu k) y → OwesS c' y)
    (ht : Tk c' → Tk (s.cpu k) ∧ c'.l "u" = (s.cpu k).l "u")
    (hh : Hold c' → (Hold (s.cpu k) ∧ c'.l "i" = (s.cpu k).l "i") ∨
            ∀ j, j ≠ k → Hold (s.cpu j) → (s.cpu j).l "i" ≠ c'.l "i")
    (hcov : s.g "abort" 0 ≠ 0 → ∀ y, y < 64 → Pend3 (s.g "state" y) y →
              Cover s.g (s.cpu k) y → Cover s.g c' y)
    (hk : CpuOKc s.g (owedR s) (owedS s) c')
    (hkS : SOwn (s.cpu k) → SOwn c' ∧ c'.l "i" = (s.cpu k).l "i")
    (hkF : HoldF (s.cpu k) → HoldF c' ∧ c'.l "i" = (s.cpu k).l "i")
    (hkN : ROwn (s.cpu k) → ROwn c' ∧ c'.l "i" = (s.cpu k).l "i") :
    Inv { g := s.g, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hR := owedR_upd (s := s) (k := k) s.g hoR
  have hS := fun y => owedS_upd (s := s) (k := k) s.g y (hoS y)
  exact h.ns k c' s.g (fun _ => rfl) (fun j _ => (h.cpu j).mono hR hS) (fun h' => Or.inl (ht h')) hh
    (fun ha y hy hp => Or.inl ⟨ha, hcov ha y hy hp⟩) (hk.mono hR hS) hkS hkF hkN

/-- A wake of slot `x`'s sender: its wait word counted up. -/
theorem Inv.bumpS {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (x : Nat)
    (hoR : OwesR (s.cpu k) → OwesR c')
    (hoS : ∀ y, y ≠ x → OwesS (s.cpu k) y → OwesS c' y)
    (ht : Tk c' → Tk (s.cpu k) ∧ c'.l "u" = (s.cpu k).l "u")
    (hh : Hold c' → Hold (s.cpu k) ∧ c'.l "i" = (s.cpu k).l "i")
    (hcov : ∀ y, Cover s.g (s.cpu k) y → Cover s.g c' y)
    (hk : CpuOKc s.g (owedR s) (owedS s) c')
    (hkS : SOwn (s.cpu k) → SOwn c' ∧ c'.l "i" = (s.cpu k).l "i")
    (hkF : HoldF (s.cpu k) → HoldF c' ∧ c'.l "i" = (s.cpu k).l "i")
    (hkN : ROwn (s.cpu k) → ROwn c' ∧ c'.l "i" = (s.cpu k).l "i") :
    Inv { g := s.g.set "seq" x (s.g "seq" x + 1), cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hR := owedR_upd (s := s) (k := k) (s.g.set "seq" x (s.g "seq" x + 1)) hoR
  have hS := fun y (hy : y ≠ x) =>
    owedS_upd (s := s) (k := k) (s.g.set "seq" x (s.g "seq" x + 1)) y (hoS y hy)
  have hst : ∀ i, (s.g.set "seq" x (s.g "seq" x + 1)) "state" i = s.g "state" i := by
    intro i; simp [Store.set_def]
  have tr : ∀ c, CpuOKc s.g (owedR s) (owedS s) c →
      CpuOKc (s.g.set "seq" x (s.g "seq" x + 1))
        (owedR (n := n) { g := s.g.set "seq" x (s.g "seq" x + 1), cpu := upd s.cpu k c', ctx := s.ctx })
        (owedS (n := n) { g := s.g.set "seq" x (s.g "seq" x + 1), cpu := upd s.cpu k c', ctx := s.ctx })
        c := by
    intro c hc
    refine hc.other hst (by simp [Store.set_def]) (fun hle => ?_) (fun hle => ?_)
    · by_cases hix : c.l "i" = x
      · simp only [Store.set_def, hix, and_self, ite_true]
        rw [hix] at hle
        exact ⟨by omega, fun hq => by omega⟩
      · simp only [Store.set_def, hix, and_false, ite_false]
        exact ⟨hle, fun hq => ⟨hq, hS _ hix⟩⟩
    · simp only [Store.set_def, String.reduceEq, false_and, ite_false]
      exact ⟨hle, fun hq => ⟨hq, hR, Or.inl⟩⟩
  exact h.ns k c' _ hst (fun j _ => tr _ (h.cpu j)) (fun h' => Or.inl (ht h'))
    (fun h' => Or.inl (hh h'))
    (fun ha y hy hp => Or.inl ⟨by simpa [Store.set_def] using ha, hcov y⟩) (tr _ hk) hkS hkF hkN

/-- A wake of the readers: their wait word counted up. -/
theorem Inv.bumpR {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (hoS : ∀ y, OwesS (s.cpu k) y → OwesS c' y)
    (ht : Tk c' → Tk (s.cpu k) ∧ c'.l "u" = (s.cpu k).l "u")
    (hh : Hold c' → Hold (s.cpu k) ∧ c'.l "i" = (s.cpu k).l "i")
    (hcov : ∀ y, Cover s.g (s.cpu k) y → Cover s.g c' y)
    (hk : CpuOKc s.g (owedR s) (owedS s) c')
    (hkS : SOwn (s.cpu k) → SOwn c' ∧ c'.l "i" = (s.cpu k).l "i")
    (hkF : HoldF (s.cpu k) → HoldF c' ∧ c'.l "i" = (s.cpu k).l "i")
    (hkN : ROwn (s.cpu k) → ROwn c' ∧ c'.l "i" = (s.cpu k).l "i") :
    Inv { g := s.g.set "rseq" 0 (s.g "rseq" 0 + 1), cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hS := fun y =>
    owedS_upd (s := s) (k := k) (s.g.set "rseq" 0 (s.g "rseq" 0 + 1)) y (hoS y)
  have hst : ∀ i, (s.g.set "rseq" 0 (s.g "rseq" 0 + 1)) "state" i = s.g "state" i := by
    intro i; simp [Store.set_def]
  have tr : ∀ c, CpuOKc s.g (owedR s) (owedS s) c →
      CpuOKc (s.g.set "rseq" 0 (s.g "rseq" 0 + 1))
        (owedR (n := n) { g := s.g.set "rseq" 0 (s.g "rseq" 0 + 1), cpu := upd s.cpu k c', ctx := s.ctx })
        (owedS (n := n) { g := s.g.set "rseq" 0 (s.g "rseq" 0 + 1), cpu := upd s.cpu k c', ctx := s.ctx })
        c := by
    intro c hc
    refine hc.other hst (by simp [Store.set_def]) (fun hle => ?_) (fun hle => ?_)
    · simp only [Store.set_def, String.reduceEq, false_and, ite_false]
      exact ⟨hle, fun hq => ⟨hq, hS _⟩⟩
    · simp only [Store.set_def, and_self, ite_true]
      exact ⟨by omega, fun hq => by omega⟩
  exact h.ns k c' _ hst (fun j _ => tr _ (h.cpu j)) (fun h' => Or.inl (ht h'))
    (fun h' => Or.inl (hh h'))
    (fun ha y hy hp => Or.inl ⟨by simpa [Store.set_def] using ha, hcov y⟩) (tr _ hk) hkS hkF hkN

/-- The sender's draw of a ticket. -/
theorem Inv.draw {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (hoR : OwesR (s.cpu k) → OwesR c')
    (hoS : ∀ y, OwesS (s.cpu k) y → OwesS c' y)
    (hu : c'.l "u" = s.g "ctr" 0)
    (hh : Hold c' → Hold (s.cpu k) ∧ c'.l "i" = (s.cpu k).l "i")
    (hcov : ∀ y, Cover s.g (s.cpu k) y → Cover s.g c' y)
    (hk : CpuOKc (s.g.set "ctr" 0 (s.g "ctr" 0 + 1)) (owedR s) (owedS s) c')
    (hkS : SOwn (s.cpu k) → SOwn c' ∧ c'.l "i" = (s.cpu k).l "i")
    (hkF : HoldF (s.cpu k) → HoldF c' ∧ c'.l "i" = (s.cpu k).l "i")
    (hkN : ROwn (s.cpu k) → ROwn c' ∧ c'.l "i" = (s.cpu k).l "i") :
    Inv { g := s.g.set "ctr" 0 (s.g "ctr" 0 + 1), cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hR := owedR_upd (s := s) (k := k) (s.g.set "ctr" 0 (s.g "ctr" 0 + 1)) hoR
  have hS := fun y => owedS_upd (s := s) (k := k) (s.g.set "ctr" 0 (s.g "ctr" 0 + 1)) y (hoS y)
  have hst : ∀ i, (s.g.set "ctr" 0 (s.g "ctr" 0 + 1)) "state" i = s.g "state" i := by
    intro i; simp [Store.set_def]
  refine h.ns k c' _ hst (fun j _ => ?_) (fun _ => Or.inr (fun j _ hj hju => ?_))
    (fun h' => Or.inl (hh h'))
    (fun ha y hy hp => Or.inl ⟨by simpa [Store.set_def] using ha, hcov y⟩) (hk.mono hR hS)
    hkS hkF hkN
  · refine (h.cpu j).other hst (by simp [Store.set_def]) (fun hle => ?_) (fun hle => ?_)
    · simp only [Store.set_def, String.reduceEq, false_and, ite_false]
      exact ⟨hle, fun hq => ⟨hq, hS _⟩⟩
    · simp only [Store.set_def, String.reduceEq, false_and, ite_false]
      exact ⟨hle, fun hq => ⟨hq, hR, Or.inl⟩⟩
  · have := (h.cpu j).tkt hj
    omega

/-- The abort's exchange of the abort word for 1. -/
theorem Inv.abortx {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (hoR : OwesR c')
    (hoS : ∀ y, OwesS (s.cpu k) y → OwesS c' y)
    (ht : Tk c' → Tk (s.cpu k) ∧ c'.l "u" = (s.cpu k).l "u")
    (hh : Hold c' → Hold (s.cpu k) ∧ c'.l "i" = (s.cpu k).l "i")
    (hc0 : s.g "abort" 0 = 0 → ∀ y, Cover s.g c' y)
    (hnc : ∀ y, ¬ Cover s.g (s.cpu k) y)
    (hk : CpuOKc (s.g.set "abort" 0 1) (owedR s) (owedS s) c')
    (hkS : SOwn (s.cpu k) → SOwn c' ∧ c'.l "i" = (s.cpu k).l "i")
    (hkF : HoldF (s.cpu k) → HoldF c' ∧ c'.l "i" = (s.cpu k).l "i")
    (hkN : ROwn (s.cpu k) → ROwn c' ∧ c'.l "i" = (s.cpu k).l "i") :
    Inv { g := s.g.set "abort" 0 1, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hR := owedR_self (s := s) (k := k) (s.g.set "abort" 0 1) hoR
  have hS := fun y => owedS_upd (s := s) (k := k) (s.g.set "abort" 0 1) y (hoS y)
  have hst : ∀ i, (s.g.set "abort" 0 1) "state" i = s.g "state" i := by
    intro i; simp [Store.set_def]
  refine h.ns k c' _ hst (fun j _ => ?_) (fun h' => Or.inl (ht h')) (fun h' => Or.inl (hh h'))
    (fun _ y _ _ => ?_) (hk.mono (fun _ => hR) hS) hkS hkF hkN
  · refine (h.cpu j).other hst (by simp [Store.set_def]) (fun hle => ?_) (fun hle => ?_)
    · simp only [Store.set_def, String.reduceEq, false_and, ite_false]
      exact ⟨hle, fun hq => ⟨hq, hS _⟩⟩
    · simp only [Store.set_def, String.reduceEq, false_and, ite_false]
      exact ⟨hle, fun hq => ⟨hq, fun _ => hR, fun _ => Or.inr hR⟩⟩
  · by_cases h0 : s.g "abort" 0 = 0
    · exact Or.inr (hc0 h0 y)
    · exact Or.inl ⟨h0, fun hc => absurd hc (hnc y)⟩

/-- The mount's exchange: a word no fact reads. -/
theorem Inv.mnt {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (v : Nat)
    (hoR : OwesR (s.cpu k) → OwesR c')
    (hoS : ∀ y, OwesS (s.cpu k) y → OwesS c' y)
    (ht : Tk c' → Tk (s.cpu k) ∧ c'.l "u" = (s.cpu k).l "u")
    (hh : Hold c' → Hold (s.cpu k) ∧ c'.l "i" = (s.cpu k).l "i")
    (hcov : ∀ y, Cover s.g (s.cpu k) y → Cover s.g c' y)
    (hk : CpuOKc s.g (owedR s) (owedS s) c')
    (hkS : SOwn (s.cpu k) → SOwn c' ∧ c'.l "i" = (s.cpu k).l "i")
    (hkF : HoldF (s.cpu k) → HoldF c' ∧ c'.l "i" = (s.cpu k).l "i")
    (hkN : ROwn (s.cpu k) → ROwn c' ∧ c'.l "i" = (s.cpu k).l "i") :
    Inv { g := s.g.set "mounted" 0 v, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hR := owedR_upd (s := s) (k := k) (s.g.set "mounted" 0 v) hoR
  have hS := fun y => owedS_upd (s := s) (k := k) (s.g.set "mounted" 0 v) y (hoS y)
  have hst : ∀ i, (s.g.set "mounted" 0 v) "state" i = s.g "state" i := by
    intro i; simp [Store.set_def]
  have tr : ∀ c, CpuOKc s.g (owedR s) (owedS s) c →
      CpuOKc (s.g.set "mounted" 0 v)
        (owedR (n := n) { g := s.g.set "mounted" 0 v, cpu := upd s.cpu k c', ctx := s.ctx })
        (owedS (n := n) { g := s.g.set "mounted" 0 v, cpu := upd s.cpu k c', ctx := s.ctx }) c := by
    intro c hc
    refine hc.other hst (by simp [Store.set_def]) (fun hle => ?_) (fun hle => ?_)
    · simp only [Store.set_def, String.reduceEq, false_and, ite_false]
      exact ⟨hle, fun hq => ⟨hq, hS _⟩⟩
    · simp only [Store.set_def, String.reduceEq, false_and, ite_false]
      exact ⟨hle, fun hq => ⟨hq, hR, Or.inl⟩⟩
  exact h.ns k c' _ hst (fun j _ => tr _ (h.cpu j)) (fun h' => Or.inl (ht h'))
    (fun h' => Or.inl (hh h'))
    (fun ha y hy hp => Or.inl ⟨by simpa [Store.set_def] using ha, hcov y⟩) (tr _ hk) hkS hkF hkN

/-- A write of slot `x`'s word to `b`. -/
theorem Inv.write {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (x b : Nat)
    (h1 : ∀ j, j ≠ k → Hold (s.cpu j) → (s.cpu j).l "i" ≠ x)
    (h2 : ∀ j, j ≠ k → SOwn (s.cpu j) → (s.cpu j).l "i" = x →
            InS b ((s.cpu j).l "uq") ∧ OwesS c' x)
    (h3 : ¬ Pend b x ∨ OwesR c')
    (h4 : Pend3 b x → Cover (s.g.set "state" x b) c' x)
    (h5 : ∀ y, y ≠ x → Cover s.g (s.cpu k) y → Cover s.g c' y)
    (hoR : OwesR (s.cpu k) → OwesR c')
    (hoS : ∀ y, OwesS (s.cpu k) y → OwesS c' y)
    (ht : Tk c' → Tk (s.cpu k) ∧ c'.l "u" = (s.cpu k).l "u")
    (hh : Hold c' → (Hold (s.cpu k) ∧ c'.l "i" = (s.cpu k).l "i") ∨ c'.l "i" = x)
    (hk : CpuOKc (s.g.set "state" x b) (owedR s) (owedS s) c')
    (hxi : (s.cpu k).l "i" = x)
    (hSp : SPh b x → (SPh (s.g "state" x) x ∧
            (SOwn (s.cpu k) → SOwn c' ∧ c'.l "i" = (s.cpu k).l "i")) ∨ (SOwn c' ∧ c'.l "i" = x))
    (hFp : b % 1024 = 64 + x → HoldF c' ∧ c'.l "i" = x)
    (hNp : b % 1024 = 320 + x → ROwn c' ∧ c'.l "i" = x) :
    Inv { g := s.g.set "state" x b, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hbx : (s.g.set "state" x b) "state" x = b := by simp [Store.set_def]
  have other : ∀ (R : Cpu → Prop) (y : Nat), y ≠ x →
      (∃ j, R (s.cpu j) ∧ (s.cpu j).l "i" = y) →
      ∃ j, R (upd s.cpu k c' j) ∧ (upd s.cpu k c' j).l "i" = y := by
    rintro R y hy ⟨j, hj, hjy⟩
    have hjk : j ≠ k := fun e => hy (by rw [← hjy, e, hxi])
    exact ⟨j, by simp only [upd_apply, hjk, ite_false]; exact ⟨hj, hjy⟩⟩
  have hR := owedR_upd (s := s) (k := k) (s.g.set "state" x b) hoR
  have hS := fun y => owedS_upd (s := s) (k := k) (s.g.set "state" x b) y (hoS y)
  have hst : ∀ y, y ≠ x → (s.g.set "state" x b) "state" y = s.g "state" y := by
    intro y hy; simp [Store.set_def, hy]
  refine ⟨fun j => ?_, tdist_upd h (fun h' => Or.inl (ht h')), hexcl_upd h (fun h' => ?_),
    fun ha y hy hp => ?_, fun y hy hp => ?_, fun y hy hp => ?_, fun y hy hp => ?_⟩
  · by_cases hjk : j = k
    · subst hjk; simp only [upd_same]; exact hk.mono hR hS
    · simp only [upd_apply, hjk, ite_false]
      refine (h.cpu j).frame x b (fun w i hwi => ?_) (by simp [Store.set_def]) (h1 j hjk)
        (fun hs hx => ?_) ?_ hR hS
      · simp only [Store.set_def]
        by_cases hw : w = "state" ∧ i = x
        · exact absurd hw hwi
        · simp only [hw, ite_false]
      · obtain ⟨hin, ho⟩ := h2 j hjk hs hx
        exact ⟨hin, owedS_self _ ho⟩
      · exact h3.imp id (fun ho => owedR_self _ ho)
  · rcases hh h' with hk' | hx
    · exact Or.inl hk'
    · exact Or.inr (fun j hjk hj => by rw [hx]; exact h1 j hjk hj)
  · dsimp only at ha hp ⊢
    have ha' : s.g "abort" 0 ≠ 0 := by simpa [Store.set_def] using ha
    by_cases hyx : y = x
    · rw [hyx] at hp ⊢
      have hb : (s.g.set "state" x b) "state" x = b := by simp [Store.set_def]
      rw [hb] at hp
      exact ⟨k, by simpa [upd_apply] using h4 hp⟩
    · rw [hst y hyx] at hp
      obtain ⟨j, hj⟩ := h.ab ha' y hy hp
      by_cases hjk : j = k
      · subst hjk
        exact ⟨j, by simpa [upd_apply] using Cover.frame (hst y hyx) (h5 y hyx hj)⟩
      · exact ⟨j, by simpa [upd_apply, hjk] using Cover.frame (hst y hyx) hj⟩
  · dsimp only at hp ⊢
    by_cases hyx : y = x
    · rw [hyx] at hp ⊢
      rw [hbx] at hp
      rcases hSp hp with ⟨hold, hkeep⟩ | hnew
      · exact role_upd hkeep (h.orphS x (hyx ▸ hy) hold)
      · exact ⟨k, by simpa [upd_apply] using hnew⟩
    · rw [hst y hyx] at hp
      exact other _ y hyx (h.orphS y hy hp)
  · dsimp only at hp ⊢
    by_cases hyx : y = x
    · rw [hyx] at hp ⊢
      rw [hbx] at hp
      exact ⟨k, by simpa [upd_apply] using hFp hp⟩
    · rw [hst y hyx] at hp
      exact other _ y hyx (h.orphF y hy hp)
  · dsimp only at hp ⊢
    by_cases hyx : y = x
    · rw [hyx] at hp ⊢
      rw [hbx] at hp
      exact ⟨k, by simpa [upd_apply] using hNp hp⟩
    · rw [hst y hyx] at hp
      exact other _ y hyx (h.orphN y hy hp)

/-! ## What discharges a write's conditions on the other CPUs -/

/-- No other CPU holds a slot whose word has no holder's phase. -/
theorem h1_of_ph {s : Sys n} (h : Inv s) {k : Fin n} {x : Nat}
    (hnp : ¬ HoldPh (s.g "state" x) x) :
    ∀ j, j ≠ k → Hold (s.cpu j) → (s.cpu j).l "i" ≠ x :=
  fun j _ hj hx => hnp (hx ▸ (h.cpu j).hold_ph hj)

/-- No other CPU holds a slot this one holds. -/
theorem h1_of_hold {s : Sys n} (h : Inv s) {k : Fin n} {x : Nat}
    (hk : Hold (s.cpu k)) (hx : (s.cpu k).l "i" = x) :
    ∀ j, j ≠ k → Hold (s.cpu j) → (s.cpu j).l "i" ≠ x :=
  fun j hjk hj hjx => hjk (h.hexcl j k hj hk (by rw [hjx, hx]))

/-- No other sender owns a slot whose word is no request in flight. -/
theorem h2_none {s : Sys n} (h : Inv s) {k : Fin n} {x b : Nat} {c' : Cpu}
    (hnp : ∀ uq, uq % 1024 = x → ¬ InS (s.g "state" x) uq) :
    ∀ j, j ≠ k → SOwn (s.cpu j) → (s.cpu j).l "i" = x →
      InS b ((s.cpu j).l "uq") ∧ OwesS c' x := by
  intro j _ hs hx
  obtain ⟨hu, _, hin⟩ := (h.cpu j).sown_uq hs
  rw [hx] at hu hin
  exact absurd hin (hnp _ hu)

/-- A move within a request's flight, with the wake owed. -/
theorem h2_trans {s : Sys n} (h : Inv s) {k : Fin n} {x b : Nat} {c' : Cpu}
    (ho : OwesS c' x)
    (htr : ∀ uq, uq % 1024 = x → InS (s.g "state" x) uq → InS b uq) :
    ∀ j, j ≠ k → SOwn (s.cpu j) → (s.cpu j).l "i" = x →
      InS b ((s.cpu j).l "uq") ∧ OwesS c' x := by
  intro j _ hs hx
  obtain ⟨hu, _, hin⟩ := (h.cpu j).sown_uq hs
  rw [hx] at hu hin
  exact ⟨htr _ hu hin, ho⟩

/-- No other sender owns a slot this one owns. -/
theorem h2_selfF {s : Sys n} (h : Inv s) {k : Fin n} {x : Nat}
    (hk : SOwn (s.cpu k)) (hx : (s.cpu k).l "i" = x) :
    ∀ j, j ≠ k → SOwn (s.cpu j) → (s.cpu j).l "i" = x → False := by
  intro j hjk hs hjx
  obtain ⟨hu, hi, hin⟩ := (h.cpu j).sown_uq hs
  obtain ⟨hu', hi', hin'⟩ := (h.cpu k).sown_uq hk
  rw [hjx] at hu hin hi
  rw [hx] at hu' hin'
  have he := hin.uq_eq hin' hu hu'
  obtain ⟨hju, _⟩ := (h.cpu j).uqv (sown_tk hs)
  obtain ⟨hku, _⟩ := (h.cpu k).uqv (sown_tk hk)
  have hjt := sown_tk hs
  have hkt := sown_tk hk
  exact absurd (h.tdist j k ⟨by omega, hjt.2⟩ ⟨by omega, hkt.2⟩ (by omega)) hjk

theorem h2_self {s : Sys n} (h : Inv s) {k : Fin n} {x b : Nat} {c' : Cpu}
    (hk : SOwn (s.cpu k)) (hx : (s.cpu k).l "i" = x) :
    ∀ j, j ≠ k → SOwn (s.cpu j) → (s.cpu j).l "i" = x →
      InS b ((s.cpu j).l "uq") ∧ OwesS c' x :=
  fun j hjk hs hjx => (h2_selfF h hk hx j hjk hs hjx).elim

/-- No other CPU holds the slot of a sender whose request is done. -/
theorem h1_done {s : Sys n} (h : Inv s) {k : Fin n} (hk : SOwn (s.cpu k))
    (hd : s.g "state" ((s.cpu k).l "i") = (s.cpu k).l "uq" + 512 ∨
          s.g "state" ((s.cpu k).l "i") = (s.cpu k).l "uq" + 576) :
    ∀ j, j ≠ k → Hold (s.cpu j) → (s.cpu j).l "i" ≠ (s.cpu k).l "i" := by
  intro j hjk hj hji
  obtain ⟨hu, hi, _⟩ := (h.cpu k).sown_uq hk
  rcases (h.cpu j).hold_ph' hj with hs | hph
  · exact h2_selfF h hk rfl j hjk (seen_sown hs) hji
  · rw [hji] at hph; omega

theorem SLS.of {g : Store} {ow : Prop} {i sq st : Nat} (h : g "state" i = st) : SLS g ow i sq st :=
  ⟨fun _ => Or.inl h⟩

theorem SLR.of {g : Store} {ow : Prop} {sq : Nat} {P : Prop} (h : P) : SLR g ow sq P :=
  ⟨fun _ => Or.inl h⟩

theorem SLR.set_state {g : Store} {ow : Prop} {sq : Nat} {P : Prop} {x b : Nat}
    (h : SLR g ow sq P) : SLR (g.set "state" x b) ow sq P :=
  ⟨fun hq => h.h (by simpa [Store.set_def] using hq)⟩

theorem SLR.imp {g : Store} {ow : Prop} {sq : Nat} {P Q : Prop} (h : SLR g ow sq P) (hPQ : P → Q) :
    SLR g ow sq Q :=
  ⟨fun hq => (h.h hq).imp hPQ id⟩

theorem SLR.and {g : Store} {ow : Prop} {sq : Nat} {P Q : Prop} (h : SLR g ow sq P)
    (h' : SLR g ow sq Q) : SLR g ow sq (P ∧ Q) :=
  ⟨fun hq => (h.h hq).elim (fun hP => (h'.h hq).imp (fun hQ => ⟨hP, hQ⟩) id) Or.inr⟩

theorem NPB.zero {g : Store} : NPB g 0 := ⟨fun x hx _ => absurd hx (Nat.not_lt_zero x)⟩

theorem NPB.succ {g : Store} {i : Nat} (h : NPB g i) (hi : ¬ Pend (g "state" i) i) : NPB g (i + 1) :=
  ⟨fun x hx hx' => by
    by_cases hxi : x = i
    · rw [hxi]; exact hi
    · exact h.h x (by omega) hx'⟩

theorem Inv_init : Inv (init n) := by
  refine ⟨fun k => ?_, fun a b ha _ _ => ?_, fun a b ha _ _ => ?_, fun ha => ?_,
    fun x _ hp => ?_, fun x _ hp => ?_, fun x _ hp => ?_⟩
  · constructor <;>
      simp [init, deadPc, HoldF, SeenDone, ROwn, WOwn, SOwn]
  · simp [init, Tk] at ha
  · simp [init, Hold, HoldF, SeenDone, ROwn, WOwn] at ha
  · simp [init] at ha
  · simp only [init, SPh] at hp; omega
  · simp only [init] at hp; omega
  · simp only [init] at hp; omega

end Files.Fuse
