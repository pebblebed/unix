-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.life2_cache

/-!
# threads/life2_tok.lean

The token of threads/life2.lean's program: a worker's one place at
each moment, made of the program's own words. threads/
thread_wakers.lean keeps a ghost word per thread beside threads/
thread_life.lean's program and assumes of its schedules that an
arrival names an enrolled thread; here the places are the program's
(`born`, the cache's chain, a CPU's locals at its pcs, `enr`, `dead`)
and nothing is assumed.

## The places

A worker is

* unborn: `born` 0;
* cached: on the chain from `chead` through `reap_next`;
* firmly in a CPU's hand (`firm`): the reaper's `ct` from thread_free's
  reset to the push's store of the head (43..52); thread_alloc's `ct`
  from the pop's store of the head to the target's naming (105..136,
  138..147: not at 137, the capped answer, where `ct` is a stale
  value about to be cleared), and `u` once its `born` exchange has
  won (118 with `ub` 0, 119); the
  arrival's target `tg` with `hv` 1 from there to the arrival's
  compare-and-swap (148..221, 222 with `more` 1, 223..225); the
  waker's `wx` once it has read it BLOCKED (156 with `ws` 0, 157,
  158);
* tentatively in a waker's hand (`tent`): `wx` from the enrolment's
  exchange to that read or to the store that gives the enrolment back
  (154 with `wo` 1, 155, 156 with `ws` not 0, 160);
* enrolled: `enr` 1;
* exited: `dead` 1;
* or its own.

## The invariant

`TT`: an unborn, cached or firmly held worker is BLOCKED, has not
exited and is not enrolled (`unborn`, `cached`, `firmQ`); a firmly
held one is born and off the cache; no worker is in two CPUs' hands
(`handU`); the chain from `chead` has no repeat (`chain`, `nodup`);
an enrolled or tentatively held worker is born, has not exited, is
off the cache, and is BLOCKED, or the thread of a CPU armed for a
switch with SCHED_BLOCK recorded, or switched from with SCHED_BLOCK
recorded and being published (`park`).

"Armed" (`armed`) is a predicate of one CPU by pc, from the
assignment of the loop's choice to the switch: `xop` 1 at 207, `op`
1 at 208 and 209, the idle thread loaded at 211, `st` 2 from 214
with the decision's `keep` 0 and `dosw` 1 where it reads them, the
recorded `prevst` 2 at 379..382; no armed CPU is at the idle arm
(212) or on the decision's keep-running path. `TC`, one CPU's
clauses, has that an exiting thread's CPU is armed (`arm`), which is
what the lifetime invariant's step theorem needs at the three
branches that could send an exited thread back to work, and that the
arrival's compare-and-swap is aimed at the target in hand (`hv1`,
`t224`, `t225`).

So only the holder's compare-and-swap at 225 moves a BLOCKED thread
that is unborn, cached, held or enrolled, a thread that begins its
exit is in no hand, and a thread in a hand has not exited: threads/
thread_life.lean's `Allowed`, of every run.

The statement was checked on executions before it was proved
(threads/life2_sim.py, `token`: each clause under its name here).

This module is the statement and the lemmas that carry it across a
step by what the step does; threads/life2_tok_step*.lean is the step
theorem.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Threads.Life2
open Model
open Scheduler.Loop (NCPU isWorker)
open Threads.Life (nx)

variable {n : Nat}

/-! ## What the token reads -/

/-- Where a pc is on the way to the switch: 0 off it; 1 at the
assignment of the loop's choice; 2, 3, 4, 5 the block arm's tests and
its store; 6 the idle arm; 7 in `schedule` with nothing more to say;
8 on the decision's keep-running path; 9 where the decision reads
`keep`; 10 where it reads `dosw`; 11 from the recorded state to the
switch. -/
def awOf (p : Nat) : Nat :=
  if p = 207 then 1 else if p = 208 ∨ p = 209 then 2 else if p = 210 then 3
  else if p = 211 then 4 else if p = 213 then 5 else if p = 212 then 6
  else if 214 ≤ p ∧ p ≤ 378 then
    (if p = 361 ∨ p = 362 ∨ p = 364 ∨ p = 365 ∨ (367 ≤ p ∧ p ≤ 371) then 8
     else if p = 360 ∨ p = 363 ∨ p = 366 then 9
     else if p = 374 ∨ p = 376 then 10 else 7)
  else if 379 ≤ p ∧ p ≤ 382 then 11 else 0

/-- The classes of a pc the token reads. -/
structure PcT where
  hv0 : Bool
  hvR : Bool
  a222 : Bool
  hv1 : Bool
  a269 : Bool
  a224 : Bool
  a225 : Bool
  a147 : Bool
  a158 : Bool
  ctrz : Bool
  xE : Bool
  x202 : Bool
  x204 : Bool
  x205 : Bool
  a206 : Bool
  aw : Nat
  fct : Bool
  rW : Bool
  ctW : Bool
  cN : Bool
  a103 : Bool
  a116 : Bool
  uW : Bool
  a118 : Bool
  a119 : Bool
  a152 : Bool
  wxW : Bool
  a154 : Bool
  a155 : Bool
  a156 : Bool
  f157 : Bool
  a160 : Bool
  tx : Bool
  hH : Bool
  a52 : Bool
  cH : Bool
  a104 : Bool
  pub : Bool
  deriving DecidableEq

def tcls (p : Nat) : PcT :=
  { hv0 := decide (10 ≤ p ∧ p ≤ 147),
    hvR := decide (148 ≤ p ∧ p ≤ 221),
    a222 := decide (p = 222),
    hv1 := decide (223 ≤ p ∧ p ≤ 225),
    a269 := decide (p = 269),
    a224 := decide (p = 224),
    a225 := decide (p = 225),
    a147 := decide (p = 147),
    a158 := decide (p = 158),
    ctrz := decide (39 ≤ p ∧ p ≤ 42),
    xE := decide (190 ≤ p ∧ p ≤ 203),
    x202 := decide (p = 202 ∨ p = 203),
    x204 := decide (204 ≤ p ∧ p ≤ 206),
    x205 := decide (p = 205 ∨ p = 206),
    a206 := decide (p = 206),
    aw := awOf p,
    fct := decide ((43 ≤ p ∧ p ≤ 52) ∨ (105 ≤ p ∧ p ≤ 136) ∨ (138 ≤ p ∧ p ≤ 147)),
    rW := decide (43 ≤ p ∧ p ≤ 52),
    ctW := decide ((105 ≤ p ∧ p ≤ 136) ∨ (138 ≤ p ∧ p ≤ 147)),
    cN := decide (141 ≤ p ∧ p ≤ 147),
    a103 := decide (p = 103),
    a116 := decide (p = 116),
    uW := decide (117 ≤ p ∧ p ≤ 119),
    a118 := decide (p = 118),
    a119 := decide (p = 119),
    a152 := decide (p = 152),
    wxW := decide (153 ≤ p ∧ p ≤ 160),
    a154 := decide (p = 154),
    a155 := decide (p = 155),
    a156 := decide (p = 156),
    f157 := decide (p = 157 ∨ p = 158),
    a160 := decide (p = 160),
    tx := decide (p = 155 ∨ p = 156 ∨ p = 160),
    hH := decide (p = 51 ∨ p = 52),
    a52 := decide (p = 52),
    cH := decide (102 ≤ p ∧ p ≤ 104),
    a104 := decide (p = 104),
    pub := decide ((383 ≤ p ∧ p ≤ 392) ∨ p = 395 ∨ p = 428 ∨ p = 429) }

def tW (w : String) : Bool :=
  w == "state" || w == "born" || w == "dead" || w == "enr" || w == "chead" ||
  w == "reap_next" || w == "prev" || w == "prevst"

def tL (x : String) : Bool :=
  x == "hv" || x == "tg" || x == "more" || x == "t" || x == "ct" || x == "rz" || x == "u" ||
  x == "ub" || x == "wx" || x == "wo" || x == "ws" || x == "xop" || x == "op" || x == "role" ||
  x == "self" || x == "idl" || x == "st" || x == "keep" || x == "dosw" || x == "h"

abbrev TKey := KeyG PcT
abbrev tkey (c : Cpu) : TKey := keyG tcls tL c

/-! ## The hands and the way to the switch -/

/-- `τ` is firmly in the CPU's hand. -/
def firmK (κ : TKey) (τ : Nat) : Prop :=
  (κ.k.fct = true ∧ κ.l "ct" = τ) ∨
  (((κ.k.a118 = true ∧ κ.l "ub" = 0) ∨ κ.k.a119 = true) ∧ κ.l "u" = τ) ∨
  ((κ.k.hvR = true ∨ (κ.k.a222 = true ∧ κ.l "more" = 1) ∨ κ.k.hv1 = true) ∧
    κ.l "hv" = 1 ∧ κ.l "tg" = τ) ∨
  (((κ.k.a156 = true ∧ κ.l "ws" = 0) ∨ κ.k.f157 = true) ∧ κ.l "wx" = τ)

/-- The waker has `τ`'s enrolment and has not read it BLOCKED. -/
def tentK (κ : TKey) (τ : Nat) : Prop :=
  ((κ.k.a154 = true ∧ κ.l "wo" = 1) ∨ κ.k.a155 = true ∨ (κ.k.a156 = true ∧ κ.l "ws" ≠ 0) ∨
    κ.k.a160 = true) ∧ κ.l "wx" = τ

def heldK (κ : TKey) (τ : Nat) : Prop := firmK κ τ ∨ tentK κ τ

/-- Armed for a switch with SCHED_BLOCK recorded. -/
def armedK (G : Store) (κ : TKey) : Prop :=
  (κ.k.aw = 1 ∧ κ.l "xop" = 1) ∨ (κ.k.aw = 2 ∧ κ.l "op" = 1) ∨ κ.k.aw = 3 ∨
  (κ.k.aw = 4 ∧ κ.l "idl" = κ.id + 1) ∨ κ.k.aw = 5 ∨ (κ.k.aw = 7 ∧ κ.l "st" = 2) ∨
  (κ.k.aw = 9 ∧ κ.l "st" = 2 ∧ κ.l "keep" = 0) ∨
  (κ.k.aw = 10 ∧ κ.l "st" = 2 ∧ κ.l "dosw" = 1) ∨
  (κ.k.aw = 11 ∧ G "prevst" κ.id = 2)

/-- The CPU runs `τ` and is past its enrolment, armed. -/
def wayK (G : Store) (κ : TKey) (τ : Nat) : Prop :=
  κ.l "self" = τ ∧ (κ.k.a206 = true ∨ armedK G κ)

/-- The CPU switched from `τ` with SCHED_BLOCK recorded and has not
yet published it. -/
def pubK (G : Store) (κ : TKey) (τ : Nat) : Prop :=
  κ.k.pub = true ∧ G "prev" κ.id = τ ∧ G "prevst" κ.id = 2

/-- The CPU's thread is exiting, by its role. -/
def exitingK (κ : TKey) : Prop := κ.l "role" = 6 ∧ κ.l "self" ≠ κ.id + 1

/-! ## The invariant -/

/-- One CPU's clauses. -/
structure TC (G : Store) (κ : TKey) : Prop where
  hv0 : κ.k.hv0 = true → κ.l "hv" = 0
  hv01 : κ.k.hvR = true → κ.l "hv" ≤ 1
  m222 : κ.k.a222 = true → κ.l "more" = 1 → κ.l "hv" = 1
  m269 : κ.k.a269 = true → κ.l "more" = 0
  hv1 : κ.k.hv1 = true → κ.l "hv" = 1
  t224 : κ.k.a224 = true → κ.l "t" + 5 = κ.l "tg"
  t225 : κ.k.a225 = true → κ.l "t" = κ.l "tg"
  c147 : κ.k.a147 = true → κ.l "tg" = κ.l "ct"
  w158 : κ.k.a158 = true → κ.l "tg" = κ.l "wx"
  ctrz : κ.k.ctrz = true → κ.l "ct" = κ.l "rz"
  /-- In thread_exit the thread is exiting, by its role. -/
  xex : κ.k.xE = true → exitingK κ
  x202 : κ.k.x202 = true → κ.l "xop" = 1
  x204 : κ.k.x204 = true → ¬ exitingK κ
  x205 : κ.k.x205 = true → κ.l "xop" = 1 ∧ κ.l "self" ≠ κ.id + 1
  arm : κ.k.aw ≠ 0 → exitingK κ → armedK G κ
  hHead : κ.k.hH = true → κ.l "h" = G "chead" 0
  lnk52 : κ.k.a52 = true → G "reap_next" (κ.l "ct") = κ.l "h"
  ctHead : κ.k.cH = true → κ.l "ct" = G "chead" 0
  h104 : κ.k.a104 = true → κ.l "ct" ≠ 0 ∧ κ.l "h" = G "reap_next" (κ.l "ct")
  rctW : κ.k.rW = true → 5 ≤ κ.l "ct" ∧ κ.l "ct" ≤ 12
  ctW : κ.k.ctW = true → κ.l "ct" = 0 ∨ (5 ≤ κ.l "ct" ∧ κ.l "ct" ≤ 12)
  ctN : κ.k.cN = true → κ.l "ct" ≠ 0
  nz103 : κ.k.a103 = true → κ.l "ct" ≠ 0
  u116 : κ.k.a116 = true → κ.l "u" < 8
  uW : κ.k.uW = true → 5 ≤ κ.l "u" ∧ κ.l "u" ≤ 12
  wx152 : κ.k.a152 = true → κ.l "wx" < 8
  wxW : κ.k.wxW = true → 5 ≤ κ.l "wx" ∧ κ.l "wx" ≤ 12
  tgW : (κ.k.hvR = true ∨ (κ.k.a222 = true ∧ κ.l "more" = 1) ∨ κ.k.hv1 = true) →
    κ.l "hv" = 1 → 5 ≤ κ.l "tg" ∧ κ.l "tg" ≤ 12
  /-- A waker's tentative hand is not also its arrival's target. -/
  tgwx5 : κ.k.a154 = true → κ.l "wo" = 1 → κ.l "hv" = 1 → κ.l "tg" ≠ κ.l "wx"
  tgwx : κ.k.tx = true → κ.l "hv" = 1 → κ.l "tg" ≠ κ.l "wx"

/-- BLOCKED, not exited, not enrolled, off the cache. -/
def quiet (G : Store) (Lc : List Nat) (τ : Nat) : Prop :=
  G "state" τ = 0 ∧ G "dead" τ = 0 ∧ G "enr" τ = 0 ∧ τ ∉ Lc

/-- One worker's clauses. -/
structure TX (G : Store) (κ : Fin n → TKey) (Lc : List Nat) (τ : Nat) : Prop where
  unborn : G "born" τ = 0 → quiet G Lc τ
  firmQ : ∀ c, firmK (κ c) τ → G "born" τ ≠ 0 ∧ quiet G Lc τ
  handU : ∀ c c', heldK (κ c) τ → heldK (κ c') τ → c = c'
  cached : τ ∈ Lc → G "born" τ ≠ 0 ∧ G "state" τ = 0 ∧ G "dead" τ = 0 ∧ G "enr" τ = 0
  tentE : ∀ c, tentK (κ c) τ → G "enr" τ = 0
  park : (G "enr" τ = 1 ∨ ∃ c, tentK (κ c) τ) → G "born" τ ≠ 0 ∧ G "dead" τ = 0 ∧ τ ∉ Lc ∧
    (G "state" τ = 0 ∨ ∃ c, wayK G (κ c) τ ∨ pubK G (κ c) τ)

/-- The system's clauses, against the cache's list. -/
structure TT (G : Store) (κ : Fin n → TKey) (Lc : List Nat) : Prop where
  bornR : ∀ τ, G "born" τ ≠ 0 → 5 ≤ τ ∧ τ ≤ 12
  enr01 : ∀ τ, G "enr" τ ≤ 1
  dead01 : ∀ τ, G "dead" τ ≤ 1
  chain : Chain (nx G) (G "chead" 0) Lc
  nodup : Lc.Nodup
  mem : ∀ τ, τ ∈ Lc → isWorker τ
  th : ∀ τ, isWorker τ → TX G κ Lc τ

structure TI (G : Store) (κ : Fin n → TKey) : Prop where
  cpu : ∀ c, TC G (κ c)
  glob : ∃ Lc, TT G κ Lc

/-- The token's invariant. -/
def T (s : Sys n) : Prop := TI (gM tW s.g) (fun c => tkey (s.cpu c))

theorem isWorker_iff (τ : Nat) : isWorker τ ↔ 4 < τ := Iff.rfl

/-! ## One CPU's clauses across a change of memory -/

theorem armedK_congr {G G' : Store} {κ : TKey}
    (h : κ.k.aw = 11 → G' "prevst" κ.id = G "prevst" κ.id) : armedK G' κ ↔ armedK G κ := by
  unfold armedK
  by_cases e : κ.k.aw = 11
  · rw [h e]
  · simp [e]

theorem TC.congr {G G' : Store} {κ : TKey} (h : TC G κ)
    (h1 : (κ.k.hH = true ∨ κ.k.cH = true) → G' "chead" 0 = G "chead" 0)
    (h2 : (κ.k.a52 = true ∨ κ.k.a104 = true) →
      G' "reap_next" (κ.l "ct") = G "reap_next" (κ.l "ct"))
    (h3 : κ.k.aw = 11 → G' "prevst" κ.id = G "prevst" κ.id) : TC G' κ :=
  { h with
    arm := fun a b => (armedK_congr h3).2 (h.arm a b)
    hHead := fun a => by rw [h1 (Or.inl a)]; exact h.hHead a
    lnk52 := fun a => by rw [h2 (Or.inl a)]; exact h.lnk52 a
    ctHead := fun a => by rw [h1 (Or.inr a)]; exact h.ctHead a
    h104 := fun a => by rw [h2 (Or.inr a)]; exact h.h104 a }

/-! ## One worker's clauses across a step -/

section frames
variable {G G' : Store} {κ : Fin n → TKey} {k : Fin n} {κ' : TKey} {Lc Lc' : List Nat} {τ : Nat}

theorem wayK_congr {κ₀ : TKey} (h : G' "prevst" κ₀.id = G "prevst" κ₀.id) (hw : wayK G κ₀ τ) :
    wayK G' κ₀ τ :=
  ⟨hw.1, hw.2.imp id (armedK_congr fun _ => h).2⟩

/-- A worker's clauses read memory at its own four words and at the
CPUs' records of the thread switched from. -/
theorem TX.congrG {κ₁ : Fin n → TKey} (h : TX G κ₁ Lc τ) (hb : G' "born" τ = G "born" τ)
    (hs : G' "state" τ = G "state" τ) (hd : G' "dead" τ = G "dead" τ)
    (he : G' "enr" τ = G "enr" τ)
    (hpv : ∀ c, G' "prev" (κ₁ c).id = G "prev" (κ₁ c).id ∧
      G' "prevst" (κ₁ c).id = G "prevst" (κ₁ c).id) : TX G' κ₁ Lc τ := by
  have hq : quiet G Lc τ → quiet G' Lc τ := fun ⟨a, b, c, d⟩ =>
    ⟨by rw [hs]; exact a, by rw [hd]; exact b, by rw [he]; exact c, d⟩
  refine ⟨fun hz => hq (h.unborn (by rw [← hb]; exact hz)),
    fun c hc => ⟨by rw [hb]; exact (h.firmQ c hc).1, hq (h.firmQ c hc).2⟩, h.handU,
    fun hx => ?_, fun c hc => by rw [he]; exact h.tentE c hc, fun ha => ?_⟩
  · obtain ⟨a, b, c, d⟩ := h.cached hx
    exact ⟨by rw [hb]; exact a, by rw [hs]; exact b, by rw [hd]; exact c, by rw [he]; exact d⟩
  · obtain ⟨a, b, d, pk⟩ := h.park (by rw [← he]; exact ha)
    refine ⟨by rw [hb]; exact a, by rw [hd]; exact b, d, ?_⟩
    rcases pk with s0 | ⟨c, wp⟩
    · exact Or.inl (by rw [hs]; exact s0)
    · refine Or.inr ⟨c, ?_⟩
      rcases wp with w | p
      · exact Or.inl (wayK_congr (hpv c).2 w)
      · exact Or.inr ⟨p.1, by rw [(hpv c).1]; exact p.2.1, by rw [(hpv c).2]; exact p.2.2⟩

/-- A worker whose words the step leaves, BLOCKED staying BLOCKED:
the stepping CPU takes no new hand of it but a tentative one made
firm by reading it BLOCKED, and stays on its way if it was. -/
theorem TX.keep (h : TX G κ Lc τ) (hb : G' "born" τ = G "born" τ)
    (hd : G' "dead" τ = G "dead" τ) (he : G' "enr" τ = G "enr" τ)
    (hst : G "state" τ = 0 → G' "state" τ = 0) (hm : τ ∈ Lc' ↔ τ ∈ Lc)
    (hpv : ∀ c, c ≠ k → G' "prev" (κ c).id = G "prev" (κ c).id ∧
      G' "prevst" (κ c).id = G "prevst" (κ c).id)
    (hfirm : firmK κ' τ → firmK (κ k) τ ∨ (tentK (κ k) τ ∧ G "state" τ = 0))
    (htent : tentK κ' τ → tentK (κ k) τ)
    (hwp : wayK G (κ k) τ ∨ pubK G (κ k) τ → (wayK G' κ' τ ∨ pubK G' κ' τ) ∨ G' "state" τ = 0) :
    TX G' (upd κ k κ') Lc' τ := by
  have hq : quiet G Lc τ → quiet G' Lc' τ := fun ⟨a, b, c, d⟩ =>
    ⟨hst a, by rw [hd]; exact b, by rw [he]; exact c, fun x => d (hm.1 x)⟩
  have hheld : ∀ c, heldK (upd κ k κ' c) τ → heldK (κ c) τ := by
    intro c hc
    rcases updK_cases κ k κ' c with ⟨e1, e⟩ | ⟨-, e⟩ <;> rw [e] at hc
    · rw [e1]
      rcases hc with hf | ht
      · exact (hfirm hf).elim Or.inl (fun x => Or.inr x.1)
      · exact Or.inr (htent ht)
    · exact hc
  have htt : ∀ c, tentK (upd κ k κ' c) τ → tentK (κ c) τ := by
    intro c hc
    rcases updK_cases κ k κ' c with ⟨e1, e⟩ | ⟨-, e⟩ <;> rw [e] at hc
    · rw [e1]; exact htent hc
    · exact hc
  refine ⟨fun hz => hq (h.unborn (by rw [← hb]; exact hz)), fun c hc => ?_,
    fun c c' hc hc' => h.handU c c' (hheld c hc) (hheld c' hc'), fun hx => ?_,
    fun c hc => by rw [he]; exact h.tentE c (htt c hc), fun ha => ?_⟩
  · rcases updK_cases κ k κ' c with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hc
    · rcases hfirm hc with hf | ⟨ht, hs⟩
      · obtain ⟨a, b⟩ := h.firmQ k hf
        exact ⟨by rw [hb]; exact a, hq b⟩
      · obtain ⟨a, b, d, -⟩ := h.park (Or.inr ⟨k, ht⟩)
        exact ⟨by rw [hb]; exact a, hq ⟨hs, b, h.tentE k ht, d⟩⟩
    · obtain ⟨a, b⟩ := h.firmQ c hc
      exact ⟨by rw [hb]; exact a, hq b⟩
  · obtain ⟨a, b, c, d⟩ := h.cached (hm.1 hx)
    exact ⟨by rw [hb]; exact a, hst b, by rw [hd]; exact c, by rw [he]; exact d⟩
  · have ha' : G "enr" τ = 1 ∨ ∃ c, tentK (κ c) τ := by
      rcases ha with ha | ⟨c, hc⟩
      · exact Or.inl (by rw [← he]; exact ha)
      · exact Or.inr ⟨c, htt c hc⟩
    obtain ⟨a, b, d, pk⟩ := h.park ha'
    refine ⟨by rw [hb]; exact a, by rw [hd]; exact b, fun x => d (hm.1 x), ?_⟩
    rcases pk with s0 | ⟨c, wp⟩
    · exact Or.inl (hst s0)
    · by_cases hck : c = k
      · rw [hck] at wp
        rcases hwp wp with wp' | s0
        · exact Or.inr ⟨k, by rw [upd_same]; exact wp'⟩
        · exact Or.inl s0
      · refine Or.inr ⟨c, ?_⟩
        rw [upd_ne _ _ _ _ hck]
        rcases wp with w | p
        · exact Or.inl (wayK_congr (hpv c hck).2 w)
        · exact Or.inr ⟨p.1, by rw [(hpv c hck).1]; exact p.2.1, by rw [(hpv c hck).2]; exact p.2.2⟩

/-- No CPU holds `τ` after the step, if none but `k` did and `k`'s
new key holds nothing of it. -/
theorem no_held (hU : ∀ c, heldK (κ c) τ → c = k) (hk : ¬ heldK κ' τ) :
    ∀ c, ¬ heldK (upd κ k κ' c) τ := by
  intro c hc
  rcases updK_cases κ k κ' c with ⟨-, e⟩ | ⟨n1, e⟩ <;> rw [e] at hc
  · exact hk hc
  · exact n1 (hU c hc)

/-- A worker in no hand, not enrolled and off the cache has every
clause but `unborn` for nothing. -/
theorem TX.free (hno : ∀ c, ¬ heldK (upd κ k κ' c) τ) (hu : G' "born" τ = 0 → quiet G' Lc' τ)
    (hm : τ ∉ Lc') (he : G' "enr" τ ≠ 1) : TX G' (upd κ k κ') Lc' τ :=
  ⟨hu, fun c hc => absurd (Or.inl hc) (hno c), fun c _ hc _ => absurd hc (hno c),
    fun hx => absurd hx hm, fun c hc => absurd (Or.inr hc) (hno c),
    fun ha => by
      rcases ha with ha | ⟨c, hc⟩
      · exact absurd ha he
      · exact absurd (Or.inr hc) (hno c)⟩

/-- The arrival's compare-and-swap: the holder moves the thread, and
its hand is empty. -/
theorem TX.woken (h : TX G κ Lc τ) (hf : firmK (κ k) τ) (hk : ¬ heldK κ' τ)
    (hb : G' "born" τ = G "born" τ) (he : G' "enr" τ = G "enr" τ) :
    TX G' (upd κ k κ') Lc τ := by
  obtain ⟨hbn, -, -, hen, hnm⟩ := h.firmQ k hf
  refine TX.free (no_held (fun c hc => h.handU c k hc (Or.inl hf)) hk)
    (fun hz => absurd (by rw [← hb]; exact hz) hbn) hnm (by rw [he, hen]; decide)

/-- thread_unit_new's exchange wins: the record is born into the
CPU's hand. -/
theorem TX.fresh (h : TX G κ Lc τ) (hz : G "born" τ = 0) (hb : G' "born" τ ≠ 0)
    (hs : G' "state" τ = G "state" τ) (hd : G' "dead" τ = G "dead" τ)
    (he : G' "enr" τ = G "enr" τ) (hnt : ¬ tentK κ' τ) : TX G' (upd κ k κ') Lc τ := by
  obtain ⟨a, b, c, d⟩ := h.unborn hz
  have hq : quiet G' Lc τ := ⟨by rw [hs]; exact a, by rw [hd]; exact b, by rw [he]; exact c, d⟩
  have hU : ∀ c, heldK (κ c) τ → c = k := by
    intro c hc
    rcases hc with hf | ht
    · exact absurd hz (h.firmQ c hf).1
    · exact absurd hz (h.park (Or.inr ⟨c, ht⟩)).1
  have hheld : ∀ c, heldK (upd κ k κ' c) τ → c = k := by
    intro c hc
    rcases updK_cases κ k κ' c with ⟨e1, -⟩ | ⟨-, e⟩
    · exact e1
    · rw [e] at hc; exact hU c hc
  have hnt' : ∀ c, ¬ tentK (upd κ k κ' c) τ := by
    intro c hc
    have := hheld c (Or.inr hc)
    rw [this, upd_same] at hc
    exact hnt hc
  exact ⟨fun hz' => absurd hz' hb, fun _ _ => ⟨hb, hq⟩,
    fun c c' hc hc' => (hheld c hc).trans (hheld c' hc').symm, fun hx => absurd hx d,
    fun c hc => absurd hc (hnt' c),
    fun ha => by
      rcases ha with ha | ⟨c, hc⟩
      · rw [he] at ha; omega
      · exact absurd hc (hnt' c)⟩

/-- thread_free's reset: an exited thread, published BLOCKED, becomes
a record in the reaper's hand. -/
theorem TX.reset (h : TX G κ Lc τ) (h01 : G "enr" τ ≤ 1) (hd1 : G "dead" τ = 1)
    (hs0 : G "state" τ = 0) (hb : G' "born" τ = G "born" τ) (hs : G' "state" τ = G "state" τ)
    (hd : G' "dead" τ = 0) (he : G' "enr" τ = G "enr" τ) (hnt : ¬ tentK κ' τ) :
    TX G' (upd κ k κ') Lc τ := by
  have hbn : G "born" τ ≠ 0 := fun hz => by have := (h.unborn hz).2.1; omega
  have hen : G "enr" τ = 0 := by
    have : G "enr" τ ≠ 1 := fun e => by have := (h.park (Or.inl e)).2.1; omega
    omega
  have hnm : τ ∉ Lc := fun hx => by have := (h.cached hx).2.2.1; omega
  have hU : ∀ c, ¬ heldK (κ c) τ := by
    intro c hc
    rcases hc with hf | ht
    · have := (h.firmQ c hf).2.2.1; omega
    · have := (h.park (Or.inr ⟨c, ht⟩)).2.1; omega
  have hheld : ∀ c, heldK (upd κ k κ' c) τ → c = k := by
    intro c hc
    rcases updK_cases κ k κ' c with ⟨e1, -⟩ | ⟨-, e⟩
    · exact e1
    · rw [e] at hc; exact absurd hc (hU c)
  have hnt' : ∀ c, ¬ tentK (upd κ k κ' c) τ := by
    intro c hc
    have := hheld c (Or.inr hc)
    rw [this, upd_same] at hc
    exact hnt hc
  have hq : quiet G' Lc τ := ⟨by rw [hs]; exact hs0, hd, by rw [he]; exact hen, hnm⟩
  exact ⟨fun _ => hq, fun _ _ => ⟨by rw [hb]; exact hbn, hq⟩,
    fun c c' hc hc' => (hheld c hc).trans (hheld c' hc').symm, fun hx => absurd hx hnm,
    fun c hc => absurd hc (hnt' c),
    fun ha => by
      rcases ha with ha | ⟨c, hc⟩
      · rw [he] at ha; omega
      · exact absurd hc (hnt' c)⟩

/-- A worker that is not BLOCKED and that no CPU is on its way to
block or is publishing: in no hand, off the cache, not enrolled. -/
theorem TX.awake (h : TX G κ Lc τ) (hs : G "state" τ ≠ 0)
    (hnw : ∀ c, ¬ (wayK G (κ c) τ ∨ pubK G (κ c) τ)) :
    (∀ c, ¬ heldK (κ c) τ) ∧ τ ∉ Lc ∧ G "enr" τ ≠ 1 ∧ G "born" τ ≠ 0 := by
  have hnp : ¬ (G "enr" τ = 1 ∨ ∃ c, tentK (κ c) τ) := fun ha => by
    rcases (h.park ha).2.2.2 with s0 | ⟨c, wp⟩
    · exact hs s0
    · exact hnw c wp
  refine ⟨fun c hc => ?_, fun hx => hs (h.cached hx).2.1, fun e => hnp (Or.inl e),
    fun hz => hs (h.unborn hz).1⟩
  rcases hc with hf | ht
  · exact hs (h.firmQ c hf).2.1
  · exact hnp (Or.inr ⟨c, ht⟩)

/-- thread_exit's mark, of a running thread. -/
theorem TX.exited (h : TX G κ Lc τ) (hs : G "state" τ ≠ 0)
    (hnw : ∀ c, ¬ (wayK G (κ c) τ ∨ pubK G (κ c) τ))
    (hb : G' "born" τ = G "born" τ) (he : G' "enr" τ = G "enr" τ)
    (hk : heldK κ' τ → heldK (κ k) τ) : TX G' (upd κ k κ') Lc τ := by
  obtain ⟨hU, hnm, hen, hbn⟩ := h.awake hs hnw
  refine TX.free (no_held (fun c hc => absurd hc (hU c)) (fun x => hU k (hk x)))
    (fun hz => absurd (by rw [← hb]; exact hz) hbn) hnm (by rw [he]; exact hen)

/-- The waker's exchange wins: an enrolled thread is tentatively in
its hand. -/
theorem TX.taken (h : TX G κ Lc τ) (he1 : G "enr" τ = 1) (hb : G' "born" τ = G "born" τ)
    (hs : G' "state" τ = G "state" τ) (hd : G' "dead" τ = G "dead" τ) (he : G' "enr" τ = 0)
    (hpv : ∀ c, G' "prev" (κ c).id = G "prev" (κ c).id ∧ G' "prevst" (κ c).id = G "prevst" (κ c).id)
    (hnf : ¬ firmK κ' τ)
    (hwp : wayK G (κ k) τ ∨ pubK G (κ k) τ → wayK G' κ' τ ∨ pubK G' κ' τ) :
    TX G' (upd κ k κ') Lc τ := by
  obtain ⟨hbn, hdn, hnm, pk⟩ := h.park (Or.inl he1)
  have hU : ∀ c, ¬ heldK (κ c) τ := by
    intro c hc
    rcases hc with hf | ht
    · have := (h.firmQ c hf).2.2.2.1; omega
    · have := h.tentE c ht; omega
  have hheld : ∀ c, heldK (upd κ k κ' c) τ → c = k := by
    intro c hc
    rcases updK_cases κ k κ' c with ⟨e1, -⟩ | ⟨-, e⟩
    · exact e1
    · rw [e] at hc; exact absurd hc (hU c)
  refine ⟨fun hz => absurd (by rw [← hb]; exact hz) hbn, fun c hc => ?_,
    fun c c' hc hc' => (hheld c hc).trans (hheld c' hc').symm, fun hx => absurd hx hnm,
    fun _ _ => he, fun _ => ⟨by rw [hb]; exact hbn, by rw [hd]; exact hdn, hnm, ?_⟩⟩
  · have := hheld c (Or.inl hc)
    rw [this, upd_same] at hc
    exact absurd hc hnf
  · rcases pk with s0 | ⟨c, wp⟩
    · exact Or.inl (by rw [hs]; exact s0)
    · by_cases hck : c = k
      · rw [hck] at wp
        exact Or.inr ⟨k, by rw [upd_same]; exact hwp wp⟩
      · refine Or.inr ⟨c, ?_⟩
        rw [upd_ne _ _ _ _ hck]
        rcases wp with w | p
        · exact Or.inl (wayK_congr (hpv c).2 w)
        · exact Or.inr ⟨p.1, by rw [(hpv c).1]; exact p.2.1, by rw [(hpv c).2]; exact p.2.2⟩

/-- The waker gives the enrolment back. -/
theorem TX.given (h : TX G κ Lc τ) (ht : tentK (κ k) τ) (hb : G' "born" τ = G "born" τ)
    (hs : G' "state" τ = G "state" τ) (hd : G' "dead" τ = G "dead" τ)
    (hpv : ∀ c, G' "prev" (κ c).id = G "prev" (κ c).id ∧ G' "prevst" (κ c).id = G "prevst" (κ c).id)
    (hk : ¬ heldK κ' τ)
    (hwp : wayK G (κ k) τ ∨ pubK G (κ k) τ → wayK G' κ' τ ∨ pubK G' κ' τ) :
    TX G' (upd κ k κ') Lc τ := by
  obtain ⟨hbn, hdn, hnm, pk⟩ := h.park (Or.inr ⟨k, ht⟩)
  have hno := no_held (κ' := κ') (fun c hc => h.handU c k hc (Or.inr ht)) hk
  refine ⟨fun hz => absurd (by rw [← hb]; exact hz) hbn, fun c hc => absurd (Or.inl hc) (hno c),
    fun c _ hc _ => absurd hc (hno c), fun hx => absurd hx hnm,
    fun c hc => absurd (Or.inr hc) (hno c),
    fun _ => ⟨by rw [hb]; exact hbn, by rw [hd]; exact hdn, hnm, ?_⟩⟩
  rcases pk with s0 | ⟨c, wp⟩
  · exact Or.inl (by rw [hs]; exact s0)
  · by_cases hck : c = k
    · rw [hck] at wp
      exact Or.inr ⟨k, by rw [upd_same]; exact hwp wp⟩
    · refine Or.inr ⟨c, ?_⟩
      rw [upd_ne _ _ _ _ hck]
      rcases wp with w | p
      · exact Or.inl (wayK_congr (hpv c).2 w)
      · exact Or.inr ⟨p.1, by rw [(hpv c).1]; exact p.2.1, by rw [(hpv c).2]; exact p.2.2⟩

/-- A running thread enrols itself, on its way to block. -/
theorem TX.enrolled (h : TX G κ Lc τ) (hs : G "state" τ ≠ 0) (hdn : G "dead" τ = 0)
    (hnw : ∀ c, ¬ (wayK G (κ c) τ ∨ pubK G (κ c) τ))
    (hb : G' "born" τ = G "born" τ) (hd : G' "dead" τ = G "dead" τ)
    (hk : heldK κ' τ → heldK (κ k) τ) (hw : wayK G' κ' τ) : TX G' (upd κ k κ') Lc τ := by
  obtain ⟨hU, hnm, -, hbn⟩ := h.awake hs hnw
  have hno := no_held (k := k) (κ' := κ') (fun c hc => absurd hc (hU c)) (fun x => hU k (hk x))
  exact ⟨fun hz => absurd (by rw [← hb]; exact hz) hbn, fun c hc => absurd (Or.inl hc) (hno c),
    fun c _ hc _ => absurd hc (hno c), fun hx => absurd hx hnm,
    fun c hc => absurd (Or.inr hc) (hno c),
    fun _ => ⟨by rw [hb]; exact hbn, by rw [hd]; exact hdn, hnm,
      Or.inr ⟨k, Or.inl (by rw [upd_same]; exact hw)⟩⟩⟩

/-- The push's store of the head: the record in the reaper's hand is
cached. -/
theorem TX.pushed (h : TX G κ Lc τ) (hf : firmK (κ k) τ) (hk : ¬ heldK κ' τ) :
    TX G (upd κ k κ') (τ :: Lc) τ := by
  obtain ⟨hbn, hs, hd, he, -⟩ := h.firmQ k hf
  have hno := no_held (κ' := κ') (fun c hc => h.handU c k hc (Or.inl hf)) hk
  exact ⟨fun hz => absurd hz hbn, fun c hc => absurd (Or.inl hc) (hno c),
    fun c _ hc _ => absurd hc (hno c), fun _ => ⟨hbn, hs, hd, he⟩,
    fun c hc => absurd (Or.inr hc) (hno c),
    fun ha => by
      rcases ha with ha | ⟨c, hc⟩
      · omega
      · exact absurd (Or.inr hc) (hno c)⟩

/-- The pop's store of the head: the cache's first record is in the
CPU's hand. -/
theorem TX.popped (h : TX G κ (τ :: Lc') τ) (hnm : τ ∉ Lc') : TX G (upd κ k κ') Lc' τ := by
  obtain ⟨hbn, hs, hd, he⟩ := h.cached List.mem_cons_self
  have hU : ∀ c, ¬ heldK (κ c) τ := by
    intro c hc
    rcases hc with hf | ht
    · exact (h.firmQ c hf).2.2.2.2 List.mem_cons_self
    · exact (h.park (Or.inr ⟨c, ht⟩)).2.2.1 List.mem_cons_self
  have hheld : ∀ c, heldK (upd κ k κ' c) τ → c = k := by
    intro c hc
    rcases updK_cases κ k κ' c with ⟨e1, -⟩ | ⟨-, e⟩
    · exact e1
    · rw [e] at hc; exact absurd hc (hU c)
  exact ⟨fun hz => absurd hz hbn, fun _ _ => ⟨hbn, hs, hd, he, hnm⟩,
    fun c c' hc hc' => (hheld c hc).trans (hheld c' hc').symm, fun hx => absurd hx hnm,
    fun _ _ => he, fun _ => ⟨hbn, hd, hnm, Or.inl hs⟩⟩

end frames

/-! ## The system's clauses across a step -/

section sys
variable {G G' : Store} {κ : Fin n → TKey} {k : Fin n} {κ' : TKey}

theorem tcs (hO : ∀ c, c ≠ k → TC G' (κ c)) (hK : TC G' κ') : ∀ c, TC G' (upd κ k κ' c) := by
  intro c
  rcases updK_cases κ k κ' c with ⟨-, e⟩ | ⟨hck, e⟩ <;> rw [e]
  · exact hK
  · exact hO c hck

/-- A step that leaves every worker's words but may turn a state
word that is not BLOCKED, or make one BLOCKED, and record the thread
switched from. -/
theorem TI.keep (h : TI G κ) (hK : TC G' κ') (hO : ∀ c, c ≠ k → TC G' (κ c))
    (hb : G' "born" = G "born") (hd : G' "dead" = G "dead") (he : G' "enr" = G "enr")
    (hch : G' "chead" = G "chead") (hrn : ∀ Lc, TT G κ Lc → ∀ a, a ∈ Lc →
      G' "reap_next" a = G "reap_next" a)
    (hst : ∀ τ, isWorker τ → G "state" τ = 0 → G' "state" τ = 0)
    (hpv : ∀ c, c ≠ k → G' "prev" (κ c).id = G "prev" (κ c).id ∧
      G' "prevst" (κ c).id = G "prevst" (κ c).id)
    (hfirm : ∀ τ, isWorker τ → firmK κ' τ → firmK (κ k) τ ∨ (tentK (κ k) τ ∧ G "state" τ = 0))
    (htent : ∀ τ, isWorker τ → tentK κ' τ → tentK (κ k) τ)
    (hwp : ∀ τ, isWorker τ → wayK G (κ k) τ ∨ pubK G (κ k) τ →
      (wayK G' κ' τ ∨ pubK G' κ' τ) ∨ G' "state" τ = 0) :
    TI G' (upd κ k κ') := by
  obtain ⟨Lc, hT⟩ := h.glob
  refine ⟨tcs hO hK, Lc, by rw [hb]; exact hT.bornR, by rw [he]; exact hT.enr01,
    by rw [hd]; exact hT.dead01, ?_, hT.nodup,
    hT.mem, fun τ hw => (hT.th τ hw).keep (by rw [hb]) (by rw [hd]) (by rw [he]) (hst τ hw)
      Iff.rfl hpv (hfirm τ hw) (htent τ hw) (hwp τ hw)⟩
  rw [hch]
  refine hT.chain.congr_on fun a ha b => ?_
  simp only [nx, hrn Lc hT a ha]

/-- A step that changes one CPU and no word the token reads. -/
theorem TI.local (h : TI G κ) (hK : TC G κ')
    (hfirm : ∀ τ, isWorker τ → firmK κ' τ → firmK (κ k) τ ∨ (tentK (κ k) τ ∧ G "state" τ = 0))
    (htent : ∀ τ, isWorker τ → tentK κ' τ → tentK (κ k) τ)
    (hwp : ∀ τ, isWorker τ → wayK G (κ k) τ ∨ pubK G (κ k) τ → wayK G κ' τ ∨ pubK G κ' τ) :
    TI G (upd κ k κ') :=
  h.keep hK (fun c _ => h.cpu c) rfl rfl rfl rfl (fun _ _ _ _ => rfl) (fun _ _ hs => hs)
    (fun _ _ => ⟨rfl, rfl⟩) hfirm htent (fun τ hw x => Or.inl (hwp τ hw x))

/-- A step about one worker `x`: every other worker's words are left
(BLOCKED staying BLOCKED), the cache's list is the same, and `x`'s
clauses are given. -/
theorem TI.one (h : TI G κ) (x : Nat) (hK : TC G' κ') (hO : ∀ c, c ≠ k → TC G' (κ c))
    (hbR : G' "born" x ≠ 0 → G "born" x ≠ 0 ∨ (5 ≤ x ∧ x ≤ 12))
    (he01 : G' "enr" x ≤ 1) (hd01 : G' "dead" x ≤ 1)
    (hoth : ∀ τ, τ ≠ x → G' "born" τ = G "born" τ ∧ G' "dead" τ = G "dead" τ ∧
      G' "enr" τ = G "enr" τ ∧ (G "state" τ = 0 → G' "state" τ = 0))
    (hch : G' "chead" = G "chead") (hrn : G' "reap_next" = G "reap_next")
    (hpv : ∀ c, c ≠ k → G' "prev" (κ c).id = G "prev" (κ c).id ∧
      G' "prevst" (κ c).id = G "prevst" (κ c).id)
    (hfirm : ∀ τ, isWorker τ → τ ≠ x → firmK κ' τ →
      firmK (κ k) τ ∨ (tentK (κ k) τ ∧ G "state" τ = 0))
    (htent : ∀ τ, isWorker τ → τ ≠ x → tentK κ' τ → tentK (κ k) τ)
    (hwp : ∀ τ, isWorker τ → τ ≠ x → wayK G (κ k) τ ∨ pubK G (κ k) τ →
      (wayK G' κ' τ ∨ pubK G' κ' τ) ∨ G' "state" τ = 0)
    (hX : ∀ Lc, TT G κ Lc → isWorker x → TX G' (upd κ k κ') Lc x) :
    TI G' (upd κ k κ') := by
  obtain ⟨Lc, hT⟩ := h.glob
  refine ⟨tcs hO hK, Lc, fun τ => ?_, fun τ => ?_, fun τ => ?_, ?_, hT.nodup, hT.mem,
    fun τ hw => ?_⟩
  · by_cases e : τ = x
    · rw [e]; exact fun hb => (hbR hb).elim (hT.bornR x) id
    · rw [(hoth τ e).1]; exact hT.bornR τ
  · by_cases e : τ = x
    · rw [e]; exact he01
    · rw [(hoth τ e).2.2.1]; exact hT.enr01 τ
  · by_cases e : τ = x
    · rw [e]; exact hd01
    · rw [(hoth τ e).2.1]; exact hT.dead01 τ
  · have e : nx G' = nx G := by funext a b; simp only [nx, hrn]
    rw [hch, e]; exact hT.chain
  · by_cases e : τ = x
    · rw [e]; exact hX Lc hT (e ▸ hw)
    · exact (hT.th τ hw).keep (hoth τ e).1 (hoth τ e).2.1 (hoth τ e).2.2.1 (hoth τ e).2.2.2
        Iff.rfl hpv (hfirm τ hw e) (htent τ hw e) (hwp τ hw e)

/-- The push's store of the head. -/
theorem TI.push (h : TI G κ) (x : Nat) (hK : TC (G.set "chead" 0 x) κ')
    (hO : ∀ c, c ≠ k → TC (G.set "chead" 0 x) (κ c)) (hx : isWorker x)
    (hf : firmK (κ k) x) (hlk : G "reap_next" x = G "chead" 0)
    (hk : ∀ τ, ¬ heldK κ' τ)
    (hwp : ∀ τ, isWorker τ → wayK G (κ k) τ ∨ pubK G (κ k) τ → wayK G κ' τ ∨ pubK G κ' τ) :
    TI (G.set "chead" 0 x) (upd κ k κ') := by
  obtain ⟨Lc, hT⟩ := h.glob
  have hq := ((hT.th x hx).firmQ k hf).2
  have e : nx (G.set "chead" 0 x) = nx G := by funext a b; simp [nx, Store.set_def]
  have hw0 : ∀ w, w ≠ "chead" → ∀ i, G.set "chead" 0 x w i = G w i := by
    intro w hw i; simp [Store.set_def, hw]
  have hx0 : x ≠ 0 := by rw [isWorker_iff] at hx; omega
  refine ⟨tcs hO hK, x :: Lc, ?_, ?_, ?_, ?_, List.nodup_cons.2 ⟨hq.2.2.2, hT.nodup⟩, ?_, ?_⟩
  · intro τ; rw [hw0 _ (by decide)]; exact hT.bornR τ
  · intro τ; rw [hw0 _ (by decide)]; exact hT.enr01 τ
  · intro τ; rw [hw0 _ (by decide)]; exact hT.dead01 τ
  · rw [e]
    have : Chain (nx G) x (x :: Lc) := Chain.cons hx0 hlk hT.chain
    simpa [Store.set_def] using this
  · intro τ hτ
    rcases List.mem_cons.1 hτ with e1 | e1
    · rw [e1]; exact hx
    · exact hT.mem τ e1
  · intro τ hw
    have hpv0 : ∀ c, G.set "chead" 0 x "prev" ((upd κ k κ' c).id) = G "prev" (upd κ k κ' c).id ∧
        G.set "chead" 0 x "prevst" ((upd κ k κ' c).id) = G "prevst" (upd κ k κ' c).id :=
      fun c => ⟨hw0 _ (by decide) _, hw0 _ (by decide) _⟩
    refine TX.congrG ?_ (hw0 _ (by decide) _) (hw0 _ (by decide) _) (hw0 _ (by decide) _)
      (hw0 _ (by decide) _) hpv0
    by_cases e1 : τ = x
    · rw [e1]; exact (hT.th x hx).pushed hf (hk x)
    · have hmem : τ ∈ x :: Lc ↔ τ ∈ Lc := by simp [e1]
      exact (hT.th τ hw).keep (G' := G) (k := k) (κ' := κ') rfl rfl rfl (fun hs => hs) hmem
        (fun _ _ => ⟨rfl, rfl⟩) (fun hf' => absurd (Or.inl hf') (hk τ))
        (fun ht => absurd (Or.inr ht) (hk τ)) (fun wp => Or.inl (hwp τ hw wp))

/-- The pop's store of the head. -/
theorem TI.pop (h : TI G κ) (x v : Nat) (hK : TC (G.set "chead" 0 v) κ')
    (hO : ∀ c, c ≠ k → TC (G.set "chead" 0 v) (κ c)) (hx : G "chead" 0 = x) (hx0 : x ≠ 0)
    (hv : v = G "reap_next" x)
    (hfirm : ∀ τ, isWorker τ → τ ≠ x → firmK κ' τ → firmK (κ k) τ)
    (htent : ∀ τ, isWorker τ → τ ≠ x → tentK κ' τ → tentK (κ k) τ)
    (hwp : ∀ τ, isWorker τ → wayK G (κ k) τ ∨ pubK G (κ k) τ → wayK G κ' τ ∨ pubK G κ' τ) :
    TI (G.set "chead" 0 v) (upd κ k κ') := by
  obtain ⟨Lc, hT⟩ := h.glob
  have hc := hT.chain
  rw [hx] at hc
  obtain ⟨h', Lc', rfl, hr, hc'⟩ := hc.uncons hx0
  have hnd := List.nodup_cons.1 hT.nodup
  have e : nx (G.set "chead" 0 v) = nx G := by funext a b; simp [nx, Store.set_def]
  have hw0 : ∀ w, w ≠ "chead" → ∀ i, G.set "chead" 0 v w i = G w i := by
    intro w hw i; simp [Store.set_def, hw]
  refine ⟨tcs hO hK, Lc', ?_, ?_, ?_, ?_, hnd.2,
    fun τ hτ => hT.mem τ (List.mem_cons_of_mem _ hτ), ?_⟩
  · intro τ; rw [hw0 _ (by decide)]; exact hT.bornR τ
  · intro τ; rw [hw0 _ (by decide)]; exact hT.enr01 τ
  · intro τ; rw [hw0 _ (by decide)]; exact hT.dead01 τ
  · rw [e]
    simp only [nx] at hr
    simpa [Store.set_def, hv, hr] using hc'
  · intro τ hw
    have hpv0 : ∀ c, G.set "chead" 0 v "prev" ((upd κ k κ' c).id) = G "prev" (upd κ k κ' c).id ∧
        G.set "chead" 0 v "prevst" ((upd κ k κ' c).id) = G "prevst" (upd κ k κ' c).id :=
      fun c => ⟨hw0 _ (by decide) _, hw0 _ (by decide) _⟩
    refine TX.congrG ?_ (hw0 _ (by decide) _) (hw0 _ (by decide) _) (hw0 _ (by decide) _)
      (hw0 _ (by decide) _) hpv0
    by_cases e1 : τ = x
    · rw [e1]; exact (hT.th x (e1 ▸ hw)).popped hnd.1
    · have hmem : τ ∈ Lc' ↔ τ ∈ x :: Lc' := by simp [e1]
      exact (hT.th τ hw).keep (G' := G) (k := k) (κ' := κ') rfl rfl rfl (fun hs => hs) hmem
        (fun _ _ => ⟨rfl, rfl⟩) (fun hf' => Or.inl (hfirm τ hw e1 hf'))
        (htent τ hw e1) (fun wp => Or.inl (hwp τ hw wp))

end sys

/-! ## The table -/

/-- The pcs whose instruction the token's frame does not cover, by
evaluation. -/
def tLeft : List Nat := leftG (neutralG tcls tW tL)

end Threads.Life2
