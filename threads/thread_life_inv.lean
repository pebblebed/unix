-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.thread_life

/-!
# threads/thread_life_inv.lean

The invariant of threads/thread_life.lean's program, and the lemmas
that carry it across a step, stated of memory and of what the
invariant reads of each CPU with no program in sight.

`Sched` is what is taken from scheduler/loop.lean: the clauses of
its invariant this proof uses, restated of this program's states
(`sched_facts`). `LL` is the invariant: each CPU's own clauses in
thread_reap and in the push (`Priv`), the flag's mutual exclusion,
the two lists and the list in hand at the take as chains without a
repeat whose threads have all exited (`Lists`), the life of an
exited thread (`dead`: on its way out, or switched from and being
published BLOCKED, or BLOCKED), and that no wake is aimed at one
(`aim`). The step lemmas are frames per group of clauses
(`Lists.keep`, `dead_keep`, `aim_keep`, `LL.sched`) and one lemma
for each thing the lists and the flag do.

The link (PLAN.md, X12d). thread_exit publishes its thread by one
exchange of the zombie list's head and stores the thread's link, the
head exchanged out, in the next instruction. So a chain does not go
through the word `reap_next` alone: for a thread whose pusher stands
at the link's store (`lkK`) the link is the head that pusher holds,
`xold`, and for every other thread the word (`nxK`; scheduler/
wakelist.lean's `linkTo` is the same for the wake list). Several
pushers can stand there at once and the reaper can take the list
while they do. The reaper never reads such a link: it loads a
zombie's link having read its state BLOCKED, and a thread at its
link's store is RUNNING (`Lists.detach`'s `hnl`, which the step
theorems discharge from the scheduler's facts).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Threads.Life
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)
open Scheduler.Loop (NCPU isWorker)

variable {n : Nat}

/-! ## What the scheduler's invariant says here

scheduler/loop.lean's roles and the clauses of its invariant this
module uses, stated of this program's states: the pc is `phi` of
the pc, the words and locals are the scheduler's own, which the
abstraction keeps. `sched_facts` reads them off `sched_inv`. -/

/-- The thread whose context a CPU runs (loop.lean's `run`). -/
def ar (c : Cpu) : Nat :=
  if (phi c.pc = 91 ∨ phi c.pc = 92) ∧ c.l "fresh" = 1 then c.l "t" else c.l "self"

/-- loop.lean's `picked`. -/
def pk (c : Cpu) (τ : Nat) : Prop :=
  (c.l "pt" = τ ∧ ((phi c.pc = 53 ∧ c.l "old" = RUNNABLE) ∨ phi c.pc = 54 ∨ phi c.pc = 55)) ∨
  (c.l "next" = τ ∧ 41 ≤ phi c.pc ∧ phi c.pc ≤ 90)

/-- loop.lean's `switched`. -/
def sw (g : Store) (c : Cpu) (τ : Nat) : Prop :=
  g "prev" c.id = τ ∧ 91 ≤ phi c.pc ∧ phi c.pc ≤ 109 ∧ phi c.pc ≠ 107

/-- loop.lean's `owns`. -/
def own (g : Store) (c : Cpu) (τ : Nat) : Prop := ar c = τ ∨ pk c τ ∨ sw g c τ

/-- loop.lean's `creating`: a wake of `τ` won and not yet finished. -/
def cr (c : Cpu) (τ : Nat) : Prop :=
  c.l "t" = τ ∧ ((phi c.pc = 26 ∧ c.l "old" = BLOCKED) ∨ (27 ≤ phi c.pc ∧ phi c.pc ≤ 31))

/-- loop.lean's `inqWindow`. -/
def iqw (c : Cpu) (τ : Nat) : Prop :=
  ((c.l "t" = τ ∧ phi c.pc = 31) ∨
   (c.l "pt" = τ ∧ (phi c.pc = 54 ∨ (phi c.pc = 53 ∧ c.l "old" = RUNNABLE)))) ∨
  (c.l "p" = τ ∧ phi c.pc = 106)

structure Sched (s : Sys n) : Prop where
  ids : ∀ c, (s.cpu c).id = c.val
  small : n ≤ NCPU
  me : ∀ c, ((1 ≤ phi (s.cpu c).pc ∧ phi (s.cpu c).pc ≤ 90) ∨ 96 ≤ phi (s.cpu c).pc) →
    (s.cpu c).l "me" = (s.cpu c).id
  initSelf : ∀ c, (2 ≤ phi (s.cpu c).pc ∧ phi (s.cpu c).pc ≤ 5) →
    (s.cpu c).l "self" = (s.cpu c).id + 1
  runState : ∀ c, 4 ≤ phi (s.cpu c).pc → s.g "state" (ar (s.cpu c)) = RUNNING
  runKind : ∀ c, 2 ≤ phi (s.cpu c).pc →
    (ar (s.cpu c) = (s.cpu c).id + 1 ∨ isWorker (ar (s.cpu c)))
  curRun : ∀ c, (5 ≤ phi (s.cpu c).pc ∧ phi (s.cpu c).pc ≤ 90) →
    s.g "current" (s.cpu c).id = ar (s.cpu c)
  idleSlot : ∀ c, 6 ≤ phi (s.cpu c).pc → s.g "idle" (s.cpu c).id = (s.cpu c).id + 1
  prevSlot : ∀ c, (86 ≤ phi (s.cpu c).pc ∧ phi (s.cpu c).pc ≤ 90) →
    s.g "prev" (s.cpu c).id = (s.cpu c).l "cur"
  curLocal : ∀ c, (20 ≤ phi (s.cpu c).pc ∧ phi (s.cpu c).pc ≤ 90) →
    (s.cpu c).l "cur" = ar (s.cpu c)
  pLoc : ∀ c, (97 ≤ phi (s.cpu c).pc ∧ phi (s.cpu c).pc ≤ 117) →
    (s.cpu c).l "p" = s.g "prev" (s.cpu c).id
  pstLoc : ∀ c, (98 ≤ phi (s.cpu c).pc ∧ phi (s.cpu c).pc ≤ 117) →
    (s.cpu c).l "pst" = s.g "prevst" (s.cpu c).id
  idlLoc : ∀ c, (100 ≤ phi (s.cpu c).pc ∧ phi (s.cpu c).pc ≤ 117) →
    (s.cpu c).l "idl" = s.g "idle" (s.cpu c).id
  prevWorker : ∀ c, (103 ≤ phi (s.cpu c).pc ∧ phi (s.cpu c).pc ≤ 115) →
    isWorker (s.g "prev" (s.cpu c).id)
  ownS : ∀ c τ, isWorker τ → own s.g (s.cpu c) τ → s.g "state" τ = RUNNING
  ownU : ∀ c c' τ, isWorker τ → own s.g (s.cpu c) τ → own s.g (s.cpu c') τ → c = c'
  crS : ∀ c τ, cr (s.cpu c) τ → s.g "state" τ = WAKING
  inqS : ∀ τ, isWorker τ → s.g "inq" τ ≠ 0 →
    s.g "state" τ = RUNNABLE ∨ ∃ c, iqw (s.cpu c) τ
  /-- The context a switch resumes begins at loop.lean's ENTRY. -/
  swEntry : ∀ c, phi (s.cpu c).pc = 90 →
    (s.cpu c).l "next" ≠ (s.cpu c).l "cur" ∧ phi (s.ctx ((s.cpu c).l "next")).pc = 91

set_option hygiene false in
macro "tr " t:term : tactic =>
  `(tactic| (have hh := $t
             simpa [RMap.absS, RMap.abs, RMap.absT, RMap.locals, RMap.store, rm, keepL, keepW,
               Scheduler.Loop.run, Scheduler.Loop.owns, Scheduler.Loop.picked,
               Scheduler.Loop.switched, Scheduler.Loop.creating, Scheduler.Loop.inqWindow,
               Scheduler.Loop.prepared, Scheduler.Loop.ENTRY, ar, pk, sw, own, cr, iqw] using hh))

theorem sched_facts {s : Sys n} (h : Scheduler.Loop.Inv (rm.absS s)) : Sched s where
  ids := fun c => by tr h.ids c
  small := h.small
  me := fun c => by tr (h.cpu c).me
  initSelf := fun c => by tr (h.cpu c).initSelf
  runState := fun c => by tr (h.cpu c).runState
  runKind := fun c => by tr (h.cpu c).runKind
  curRun := fun c hc => by
    have h1 := (h.cpu c).curRun
    have h2 : (5 ≤ phi (s.cpu c).pc ∧ phi (s.cpu c).pc ≤ 90) ∨ phi (s.cpu c).pc = 118 := Or.inl hc
    tr h1 h2
  idleSlot := fun c => by tr (h.cpu c).idleSlot
  prevSlot := fun c => by tr (h.cpu c).prevSlot
  curLocal := fun c => by tr (h.cpu c).curLocal
  pLoc := fun c => by tr (h.cpu c).pLoc
  pstLoc := fun c => by tr (h.cpu c).pstLoc
  idlLoc := fun c => by tr (h.cpu c).idlLoc
  prevWorker := fun c => by tr (h.cpu c).prevWorker
  ownS := fun c τ => by tr h.ownS c τ
  ownU := fun c c' τ => by tr h.ownU c c' τ
  crS := fun c τ => by tr h.crS c τ
  inqS := fun τ => by tr h.inqS τ
  swEntry := fun c hc => by
    have hk := h.cpu c
    have hpc : ((rm.absS s).cpu c).pc = 90 := hc
    have hnz := hk.nextNZ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    have hne := hk.nextNeCur ⟨by omega, by omega⟩
    have hkind := hk.nextKind ⟨by omega, by omega⟩
    have hcl := hk.curLocal ⟨by omega, by omega⟩
    have hne' : ((rm.absS s).cpu c).l "next" ≠ ((rm.absS s).cpu c).l "cur" := by
      rcases hne with e | e
      · exact absurd e hnz
      · exact e
    have hprep : Scheduler.Loop.prepared ((rm.absS s).ctx (((rm.absS s).cpu c).l "next"))
        (((rm.absS s).cpu c).l "next") := by
      rcases hkind with e | e | e
      · exact absurd e hnz
      · rcases h.prepIdle c (by omega) with r | r
        · exact absurd (by rw [e, h.ids c, hcl, r]) hne'
        · rw [e, h.ids c]; exact r
      · refine h.prep _ e (Or.inl (h.ownS c _ e (Or.inr (Or.inl (Or.inr ⟨rfl, by omega, by omega⟩)))))
    refine ⟨by tr hne', ?_⟩
    have := hprep.1
    tr this

/-! ## The invariant

It reads eight words (`readW`) and ten locals (`readL`), and a CPU's
pc only through a few classes (`kpc`): the pc itself inside
thread_reap and the exit's push, and elsewhere whether the CPU is on
the exit path, where on it, whether it is publishing the thread it
switched from, and whether a wake it chose is still to be made. So a
step that writes none of those words and locals and stays in its
classes keeps the invariant by rewriting (`neutral_step`), and that
is 195 of the 271 instructions, checked on the program text. -/

def readW (w : String) : Bool :=
  w == "state" || w == "prev" || w == "prevst" || w == "dead" || w == "zombies" ||
  w == "reap_next" || w == "reaping" || w == "reap_busy"

def readL (x : String) : Bool :=
  x == "self" || x == "xt" || x == "xold" || x == "xseen" || x == "rz" || x == "rn" ||
  x == "rseen" || x == "rb" || x == "st" || x == "t"

/-- The pc inside thread_reap (10..35) and thread_exit's push
(44..58); 0 elsewhere. -/
def rpOf (p : Nat) : Nat := if (10 ≤ p ∧ p ≤ 35) ∨ (44 ≤ p ∧ p ≤ 58) then p else 0
/-- Exiting: from the mark to the final switch, or where the model
puts a thread_exit that returned. -/
def exB (p : Nat) : Bool := decide ((47 ≤ p ∧ p ≤ 132) ∨ (160 ≤ p ∧ p ≤ 162))
def stB (p : Nat) : Bool := decide (56 ≤ p ∧ p ≤ 128)
def pstB (p : Nat) : Bool := decide (129 ≤ p ∧ p ≤ 132)
/-- Publishing a blocker: sched_finish up to its BLOCKED store, the
idle and yield arms left out. -/
def pubB (p : Nat) : Bool :=
  decide ((91 ≤ phi p ∧ phi p ≤ 100) ∨ phi p = 103 ∨ phi p = 108 ∨ phi p = 109)
def a24B (p : Nat) : Bool := decide (phi p = 24)
def a25B (p : Nat) : Bool := decide (phi p = 25)

structure PcK where
  rp : Nat
  ex : Bool
  st : Bool
  pst : Bool
  pub : Bool
  a24 : Bool
  a25 : Bool
  deriving DecidableEq

def kpc (p : Nat) : PcK :=
  { rp := rpOf p, ex := exB p, st := stB p, pst := pstB p, pub := pubB p, a24 := a24B p,
    a25 := a25B p }

/-- What the invariant reads of a CPU. -/
structure Key where
  k : PcK
  id : Nat
  l : String → Nat

def key (c : Cpu) : Key :=
  { k := kpc c.pc, id := c.id, l := fun x => if readL x then c.l x else 0 }

def gR (g : Store) : Store := fun w i => if readW w then g w i else 0

/-! ## The pc map, read backwards -/

theorem phi_91 {p : Nat} (h : phi p = 91) : p = 133 ∨ p = 243 := by
  unfold phi at h
  repeat' split at h
  all_goals omega

/-- On the exit path a CPU runs the thread its `self` names. -/
theorem ar_ex {c : Cpu} (h : exB c.pc = true) : ar c = c.l "self" := by
  simp only [exB, decide_eq_true_eq] at h
  have : phi c.pc ≠ 91 ∧ phi c.pc ≠ 92 := by
    unfold phi
    repeat' split
    all_goals omega
  simp [ar, this.1, this.2]

/-- In the push, too. -/
theorem ar_push {c : Cpu} (h : 44 ≤ c.pc ∧ c.pc ≤ 54) : ar c = c.l "self" := by
  have : phi c.pc = 13 := by
    unfold phi
    repeat' split
    all_goals omega
  simp [ar, this]

theorem rp_pc {p : Nat} (h : rpOf p ≠ 0) : rpOf p = p := by
  unfold rpOf at h ⊢
  split <;> simp_all

theorem pub_sw {g : Store} {c : Cpu} {τ : Nat} (h : pubB c.pc = true) (hp : g "prev" c.id = τ) :
    sw g c τ := by
  simp only [pubB, decide_eq_true_eq] at h
  exact ⟨hp, by omega, by omega, by omega⟩


/-- In thread_reap with the flag taken. -/
def holdK (κ : Key) : Prop :=
  ((κ.k.rp = 10 ∨ κ.k.rp = 11) ∧ κ.l "rb" = 0) ∨ (14 ≤ κ.k.rp ∧ κ.k.rp ≤ 34)
/-- The zombie list taken and not yet stored as `reaping`. -/
def takeK (κ : Key) : Prop := κ.k.rp = 17
/-- A zombie unlinked and about to be recycled: at thread_free. -/
def detK (κ : Key) : Prop := κ.k.rp = 25
/-- An exiting thread marked and not yet on the zombie list: at its
exchange. -/
def preK (κ : Key) : Prop := κ.k.rp = 47
/-- On the zombie list with its link not yet stored: past the
exchange, at the link's store. -/
def lkK (κ : Key) : Prop := κ.k.rp = 48

/-- From the load of the zombie's state to thread_free. -/
def seenK (κ : Key) : Prop := (κ.k.rp = 22 ∧ κ.l "rseen" = 0) ∨ (23 ≤ κ.k.rp ∧ κ.k.rp ≤ 25)

/-- The link's word. -/
abbrev nx (G : Store) : Nat → Nat → Prop := fun a b => G "reap_next" a = b

/-- The link: for a thread whose pusher is at the link's store, the
head that pusher exchanged out; for any other, the word. -/
def nxK (G : Store) (κ : Fin n → Key) (a b : Nat) : Prop :=
  (∃ c, lkK (κ c) ∧ (κ c).l "xt" = a ∧ (κ c).l "xold" = b) ∨
  ((∀ c, lkK (κ c) → (κ c).l "xt" ≠ a) ∧ G "reap_next" a = b)

/-- Of a thread no pusher is storing the link of, the link is the
word. -/
theorem nxK_word {G : Store} {κ : Fin n → Key} {a : Nat}
    (h : ∀ c, lkK (κ c) → (κ c).l "xt" ≠ a) (b : Nat) : nxK G κ a b ↔ G "reap_next" a = b := by
  constructor
  · rintro (⟨c, h1, h2, -⟩ | ⟨-, h2⟩)
    · exact absurd h2 (h c h1)
    · exact h2
  · exact fun h2 => Or.inr ⟨h, h2⟩

/-- The link of a thread is the same in two states that agree on its
word, on who is storing its link, and on the head each such pusher
holds. -/
theorem nxK_congr {G G' : Store} {κ κ2 : Fin n → Key} {a : Nat}
    (hg : G' "reap_next" a = G "reap_next" a)
    (hk : ∀ c, (lkK (κ2 c) ∧ (κ2 c).l "xt" = a) ↔ (lkK (κ c) ∧ (κ c).l "xt" = a))
    (hx : ∀ c, lkK (κ2 c) → (κ2 c).l "xt" = a → (κ2 c).l "xold" = (κ c).l "xold") (b : Nat) :
    nxK G κ a b ↔ nxK G' κ2 a b := by
  constructor
  · rintro (⟨c, h1, h2, h3⟩ | ⟨h1, h2⟩)
    · obtain ⟨h4, h5⟩ := (hk c).2 ⟨h1, h2⟩
      exact Or.inl ⟨c, h4, h5, (hx c h4 h5).trans h3⟩
    · exact Or.inr ⟨fun c hc e => h1 c ((hk c).1 ⟨hc, e⟩).1 ((hk c).1 ⟨hc, e⟩).2, hg.trans h2⟩
  · rintro (⟨c, h1, h2, h3⟩ | ⟨h1, h2⟩)
    · obtain ⟨h4, h5⟩ := (hk c).1 ⟨h1, h2⟩
      exact Or.inl ⟨c, h4, h5, (hx c h1 h2).symm.trans h3⟩
    · exact Or.inr ⟨fun c hc e => h1 c ((hk c).2 ⟨hc, e⟩).1 ((hk c).2 ⟨hc, e⟩).2, hg.symm.trans h2⟩

/-- The link is a function where no two pushers store one thread's. -/
theorem nxK_fun {G : Store} {κ : Fin n → Key}
    (hu : ∀ c c', lkK (κ c) → lkK (κ c') → (κ c).l "xt" = (κ c').l "xt" → c = c')
    (a b b' : Nat) (h1 : nxK G κ a b) (h2 : nxK G κ a b') : b = b' := by
  rcases h1 with ⟨c, c1, c2, c3⟩ | ⟨c1, c2⟩ <;> rcases h2 with ⟨d, d1, d2, d3⟩ | ⟨d1, d2⟩
  · have := hu c d c1 d1 (c2.trans d2.symm)
    subst this; exact c3.symm.trans d3
  · exact absurd c2 (d1 c c1)
  · exact absurd d2 (c1 d d1)
  · exact c2.symm.trans d2

/-- A CPU's own clauses. -/
structure Priv (G : Store) (κ : Key) : Prop where
  rzHead : ((15 ≤ κ.k.rp ∧ κ.k.rp ≤ 24 ∧ κ.k.rp ≠ 17) ∨ (27 ≤ κ.k.rp ∧ κ.k.rp ≤ 29)) →
    κ.l "rz" = G "reaping" 0
  take0 : κ.k.rp = 16 → κ.l "rz" = 0
  rzNZ : (21 ≤ κ.k.rp ∧ κ.k.rp ≤ 25) → κ.l "rz" ≠ 0
  seenB : seenK κ → G "state" (κ.l "rz") = 0
  rnLink : κ.k.rp = 24 → κ.l "rn" = G "reap_next" (κ.l "rz")
  rnHead : (κ.k.rp = 25 ∨ κ.k.rp = 26) → κ.l "rn" = G "reaping" 0
  detDead : κ.k.rp = 25 → G "dead" (κ.l "rz") = 1
  xNotIdle : (44 ≤ κ.k.rp ∧ κ.k.rp ≤ 46) → κ.l "self" ≠ κ.id + 1
  xtSelf : (46 ≤ κ.k.rp ∧ κ.k.rp ≤ 54) → κ.l "xt" = κ.l "self"
  xDead : (47 ≤ κ.k.rp ∧ κ.k.rp ≤ 54) → G "dead" (κ.l "xt") = 1
  xLink : κ.k.rp = 49 → G "reap_next" (κ.l "xt") = κ.l "xold"
  xSt : κ.k.st = true → κ.l "st" = 2
  xPst : κ.k.pst = true → G "prevst" κ.id = 2
  /-- The jump after thread_reap's early return is not reached. -/
  no13 : κ.k.rp ≠ 13

/-- The two lists and the list in a reaper's hand at the take. -/
structure Lists (G : Store) (κ : Fin n → Key) (Lz Lp Lq : List Nat) : Prop where
  cz : Chain (nxK G κ) (G "zombies" 0) Lz
  cp : Chain (nxK G κ) (G "reaping" 0) Lp
  nd : (Lz ++ Lp ++ Lq).Nodup
  md : ∀ τ, τ ∈ Lz ++ Lp ++ Lq → G "dead" τ = 1
  tk : ∀ c, takeK (κ c) → Chain (nxK G κ) ((κ c).l "rz") Lq ∧ Lp = []
  ntk : (∀ c, ¬ takeK (κ c)) → Lq = []
  pre : ∀ c, preK (κ c) → (κ c).l "xt" ∉ Lz ++ Lp ++ Lq
  det : ∀ c, detK (κ c) → (κ c).l "rz" ∉ Lz ++ Lp ++ Lq

structure LL (G : Store) (κ : Fin n → Key) : Prop where
  priv : ∀ c, Priv G (κ c)
  busy01 : G "reap_busy" 0 = 0 ∨ G "reap_busy" 0 = 1
  busyH : G "reap_busy" 0 = 1 ↔ ∃ c, holdK (κ c)
  holdU : ∀ c c', holdK (κ c) → holdK (κ c') → c = c'
  lists : ∃ Lz Lp Lq, Lists G κ Lz Lp Lq
  /-- A thread that has exited and is not yet recycled is on its way
  out, or switched from and being published BLOCKED, or BLOCKED. -/
  dead : ∀ τ, G "dead" τ = 1 → isWorker τ ∧
    ((∃ c, (κ c).k.ex = true ∧ (κ c).l "self" = τ) ∨
     (∃ c, (κ c).k.pub = true ∧ G "prev" (κ c).id = τ ∧ G "prevst" (κ c).id = 2) ∨
     G "state" τ = 0)
  /-- No wake is aimed at such a thread. -/
  aim : ∀ c, ((κ c).k.a24 = true → G "dead" ((κ c).l "t" + 5) = 0) ∧
    ((κ c).k.a25 = true → G "dead" ((κ c).l "t") = 0)

/-- The invariant. -/
def L (s : Sys n) : Prop := LL (gR s.g) (fun c => key (s.cpu c))

/-! ## Steps that touch nothing the invariant reads -/

def wword? : Instr → Option String
  | .store r _ | .fetchAdd _ r _ | .cas _ r _ _ | .xchg _ r _ => some r.name
  | _ => none

def wlocal? : Instr → Option String
  | .assign x _ | .load x _ | .fetchAdd x _ _ | .cas x _ _ _ | .xchg x _ _ | .choose x _ => some x
  | _ => none

def neutral (p : Nat) (ins : Instr) : Bool :=
  ins.plain &&
  (match wword? ins with | some w => !readW w | none => true) &&
  (match wlocal? ins with | some x => !readL x | none => true) &&
  (ins.succs p).all (fun q => decide (kpc q = kpc p))

theorem set_gR {g : Store} {w : String} (hw : readW w = false) (i v : Nat) :
    gR (g.set w i v) = gR g := by
  funext w' i'
  by_cases e : w' = w ∧ i' = i
  · obtain ⟨rfl, rfl⟩ := e; simp [gR, hw]
  · simp [gR, Store.set_def, e]

theorem exec_gR {g : Store} {c : Cpu} {v : Nat} {ins : Instr}
    (h : ∀ w, wword? ins = some w → readW w = false) : gR (execInstr g c v ins).1 = gR g := by
  cases ins <;> simp only [execInstr, wword?, Option.some.injEq, forall_eq'] at h ⊢ <;>
    first
    | rfl
    | exact set_gR h _ _
    | (split
       · exact set_gR h _ _
       · rfl)

theorem upd_key {l : String → Nat} {x : String} (hx : readL x = false) (v : Nat) :
    (fun y => if readL y = true then upd l x v y else 0) =
      (fun y => if readL y = true then l y else 0) := by
  funext y
  by_cases e : y = x
  · subst e; simp [hx]
  · simp [e]

theorem exec_key {g : Store} {c : Cpu} {v : Nat} {ins : Instr} (hp : ins.plain = true)
    (h : ∀ x, wlocal? ins = some x → readL x = false)
    (hs : ∀ q ∈ ins.succs c.pc, kpc q = kpc c.pc) : key (execInstr g c v ins).2 = key c := by
  have hpc := hs _ (exec_pc_succs g c v hp)
  have hl : (fun y => if readL y = true then (execInstr g c v ins).2.l y else 0) =
      (fun y => if readL y = true then c.l y else 0) := by
    cases ins <;> simp only [execInstr, wlocal?, Option.some.injEq, forall_eq'] at h ⊢ <;>
      first
      | rfl
      | exact upd_key h _
  simp only [key, hpc, exec_id, hl]

theorem L_congr {s s' : Sys n} (hg : gR s'.g = gR s.g)
    (hk : ∀ c, key (s'.cpu c) = key (s.cpu c)) (h : L s) : L s' := by
  unfold L at h ⊢
  rw [hg, funext hk]; exact h

/-- A neutral instruction keeps the invariant. -/
theorem neutral_step {s : Sys n} {k : Fin n} {v : Nat} {ins : Instr}
    (hins : prog[(s.cpu k).pc]? = some ins) (hn : neutral (s.cpu k).pc ins = true)
    (h : L s) : L (step prog s k v) := by
  simp only [neutral, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hn
  obtain ⟨⟨⟨hpl, hw⟩, hl⟩, hs⟩ := hn
  rw [step_plain hins hpl]
  refine L_congr ?_ ?_ h
  · refine exec_gR ?_
    intro w e; rw [e] at hw; simpa using hw
  · intro c
    by_cases hck : c = k
    · subst hck
      simp only [upd_same]
      refine exec_key hpl ?_ hs
      intro x e; rw [e] at hl; simpa using hl
    · simp only [upd_ne _ _ _ _ hck]

/-- The pcs argued one by one: thread_reap and the exit's push, and of
the scheduler's instructions those that write the state word, `self`,
`st` or `t`, record the thread switched from, switch, or branch in
sched_finish. -/
def Xpcs : List Nat :=
  [1, 3, 37, 165, 70, 180, 126, 159, 161] ++ List.range' 9 27 ++ List.range' 43 16 ++
  [65, 66, 67, 73, 94, 127, 128, 132, 134, 142, 145, 148, 151] ++
  [175, 176, 177, 183, 204, 237, 238, 242, 244, 252, 255, 258, 261]

def Npcs : List Nat := (List.range 271).filter (fun p => !Xpcs.contains p)

set_option maxRecDepth 100000 in
theorem tblN : allAt neutral Npcs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem coverN : ∀ p, p < 271 → p ∈ Npcs ∨ p ∈ Xpcs := by decide +kernel

/-! ## Steps of one CPU, by what they change -/

theorem key_upd (cpu : Fin n → Cpu) (k : Fin n) (c' : Cpu) :
    (fun c => key (upd cpu k c' c)) = upd (fun c => key (cpu c)) k (key c') := by
  funext c; by_cases h : c = k <;> simp [upd_apply, h]

theorem upd_cases (κ : Fin n → Key) (k : Fin n) (κ' : Key) (c : Fin n) :
    (c = k ∧ upd κ k κ' c = κ') ∨ (c ≠ k ∧ upd κ k κ' c = κ c) := by
  by_cases h : c = k
  · exact Or.inl ⟨h, by simp [h]⟩
  · exact Or.inr ⟨h, by simp [h]⟩

theorem gR_set {g : Store} {w : String} (hw : readW w = true) (i v : Nat) :
    gR (g.set w i v) = (gR g).set w i v := by
  funext w' i'
  by_cases e : w' = w ∧ i' = i
  · obtain ⟨rfl, rfl⟩ := e; simp [gR, hw]
  · simp [gR, Store.set_def, e]

/-- A CPU's own clauses across a change of memory that keeps what
they read. -/
theorem Priv.congr {G G' : Store} {κ : Key} (h : Priv G κ)
    (h1 : holdK κ → G' "reaping" 0 = G "reaping" 0)
    (h2 : seenK κ → G "state" (κ.l "rz") = 0 → G' "state" (κ.l "rz") = 0)
    (h4 : κ.k.rp = 24 → G' "reap_next" (κ.l "rz") = G "reap_next" (κ.l "rz"))
    (h5 : κ.k.rp = 25 → G "dead" (κ.l "rz") = 1 → G' "dead" (κ.l "rz") = 1)
    (h6 : (47 ≤ κ.k.rp ∧ κ.k.rp ≤ 54) → G "dead" (κ.l "xt") = 1 → G' "dead" (κ.l "xt") = 1)
    (h7 : κ.k.rp = 49 → G' "reap_next" (κ.l "xt") = G "reap_next" (κ.l "xt"))
    (h8 : κ.k.pst = true → G' "prevst" κ.id = G "prevst" κ.id) : Priv G' κ where
  rzHead := fun hh => by rw [h1 (Or.inr (by omega))]; exact h.rzHead hh
  take0 := h.take0
  rzNZ := h.rzNZ
  seenB := fun hh => h2 hh (h.seenB hh)
  rnLink := fun hh => by rw [h4 hh]; exact h.rnLink hh
  rnHead := fun hh => by rw [h1 (Or.inr (by omega))]; exact h.rnHead hh
  detDead := fun hh => h5 hh (h.detDead hh)
  xNotIdle := h.xNotIdle
  xtSelf := h.xtSelf
  xDead := fun hh => h6 hh (h.xDead hh)
  xLink := fun hh => by rw [h7 hh]; exact h.xLink hh
  xSt := h.xSt
  xPst := fun hh => by rw [h8 hh]; exact h.xPst hh
  no13 := h.no13

/-- The head of `reaping`, when it is a thread, has exited. -/
theorem Lists.head_dead {G : Store} {κ : Fin n → Key} {Lz Lp Lq : List Nat}
    (h : Lists G κ Lz Lp Lq) (hz : G "reaping" 0 ≠ 0) : G "dead" (G "reaping" 0) = 1 :=
  h.md _ (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr (h.cp.head_mem hz)))))

section frames
variable {G G' : Store} {κ : Fin n → Key} {k : Fin n} {κ' : Key}

/-- From the load of its state to thread_free, the zombie in hand
has exited. -/
theorem LL.seen_dead (h : LL G κ) (c : Fin n) (hs : seenK (κ c)) :
    G "dead" ((κ c).l "rz") = 1 := by
  have hp := h.priv c
  have hz : (κ c).l "rz" ≠ 0 := hp.rzNZ (by unfold seenK at hs; omega)
  by_cases e : (κ c).k.rp = 25
  · exact hp.detDead e
  · have hh : (κ c).l "rz" = G "reaping" 0 :=
      hp.rzHead (Or.inl (by unfold seenK at hs; omega))
    obtain ⟨Lz, Lp, Lq, hl⟩ := h.lists
    rw [hh] at hz ⊢
    exact hl.head_dead hz

theorem privs (hO : ∀ c, c ≠ k → Priv G' (κ c)) (hK : Priv G' κ') :
    ∀ c, Priv G' (upd κ k κ' c) := by
  intro c
  rcases upd_cases κ k κ' c with ⟨-, e⟩ | ⟨hck, e⟩ <;> rw [e]
  · exact hK
  · exact hO c hck

theorem busyH_keep (h : LL G κ) (hb : G' "reap_busy" 0 = G "reap_busy" 0)
    (hhold : holdK κ' ↔ holdK (κ k)) :
    G' "reap_busy" 0 = 1 ↔ ∃ c, holdK (upd κ k κ' c) := by
  rw [hb, h.busyH]
  constructor
  · rintro ⟨c, hc⟩
    by_cases hck : c = k
    · exact ⟨k, by rw [upd_same]; exact hhold.2 (hck ▸ hc)⟩
    · exact ⟨c, by rw [upd_ne _ _ _ _ hck]; exact hc⟩
  · rintro ⟨c, hc⟩
    rcases upd_cases κ k κ' c with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hc
    · exact ⟨k, hhold.1 hc⟩
    · exact ⟨c, hc⟩

theorem holdU_keep (h : LL G κ) (hhold : holdK κ' → holdK (κ k)) :
    ∀ c c', holdK (upd κ k κ' c) → holdK (upd κ k κ' c') → c = c' := by
  intro c c' hc hc'
  refine h.holdU c c' ?_ ?_
  · rcases upd_cases κ k κ' c with ⟨e1, e⟩ | ⟨-, e⟩ <;> rw [e] at hc
    · rw [e1]; exact hhold hc
    · exact hc
  · rcases upd_cases κ k κ' c' with ⟨e1, e⟩ | ⟨-, e⟩ <;> rw [e] at hc'
    · rw [e1]; exact hhold hc'
    · exact hc'

/-- The stepping CPU is storing a link after its step exactly if it
was before, of the same thread, holding the same head. -/
def SameLk (κ : Fin n → Key) (k : Fin n) (κ' : Key) : Prop :=
  (lkK κ' ↔ lkK (κ k)) ∧
  (lkK κ' → κ'.l "xt" = (κ k).l "xt" ∧ κ'.l "xold" = (κ k).l "xold")

/-- A thread's link across a step that keeps its word and the
stepping CPU's hand on it. -/
theorem nxK_upd (hlk : SameLk κ k κ') {a : Nat} (hg : G' "reap_next" a = G "reap_next" a)
    (b : Nat) : nxK G κ a b ↔ nxK G' (upd κ k κ') a b := by
  refine nxK_congr hg (fun c => ?_) (fun c hc _ => ?_) b
  · rcases upd_cases κ k κ' c with ⟨e1, e⟩ | ⟨-, e⟩ <;> rw [e]
    subst e1
    constructor
    · exact fun ⟨h1, h2⟩ => ⟨hlk.1.1 h1, (hlk.2 h1).1.symm.trans h2⟩
    · exact fun ⟨h1, h2⟩ => ⟨hlk.1.2 h1, (hlk.2 (hlk.1.2 h1)).1.trans h2⟩
  · rcases upd_cases κ k κ' c with ⟨e1, e⟩ | ⟨-, e⟩ <;> rw [e] at hc ⊢
    subst e1
    exact (hlk.2 hc).2

/-- The lists across a step that leaves the links and the heads. -/
theorem Lists.keep {Lz Lp Lq : List Nat} (hl : Lists G κ Lz Lp Lq)
    (hnx : ∀ a, a ∈ Lz ++ Lp ++ Lq → G' "reap_next" a = G "reap_next" a)
    (hzb : G' "zombies" 0 = G "zombies" 0) (hrp : G' "reaping" 0 = G "reaping" 0)
    (hd : ∀ τ, τ ∈ Lz ++ Lp ++ Lq → G' "dead" τ = 1)
    (htake : takeK κ' ↔ takeK (κ k))
    (hrz : takeK κ' → κ'.l "rz" = (κ k).l "rz")
    (hpre : preK κ' → κ'.l "xt" ∉ Lz ++ Lp ++ Lq)
    (hdet : detK κ' → κ'.l "rz" ∉ Lz ++ Lp ++ Lq)
    (hlk : SameLk κ k κ') : Lists G' (upd κ k κ') Lz Lp Lq := by
  have e : ∀ {h : Nat} {L : List Nat}, (∀ a, a ∈ L → a ∈ Lz ++ Lp ++ Lq) →
      Chain (nxK G κ) h L → Chain (nxK G' (upd κ k κ')) h L := by
    intro h L hsub hc
    exact hc.congr_on fun a ha b => nxK_upd hlk (hnx a (hsub a ha)) b
  refine ⟨?_, ?_, hl.nd, hd, ?_, ?_, ?_, ?_⟩
  · rw [hzb]; exact e (fun a ha => by simp [ha]) hl.cz
  · rw [hrp]; exact e (fun a ha => by simp [ha]) hl.cp
  · intro c hc
    rcases upd_cases κ k κ' c with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e'] at hc ⊢
    · rw [hrz hc]
      exact ⟨e (fun a ha => by simp [ha]) (hl.tk k (htake.1 hc)).1, (hl.tk k (htake.1 hc)).2⟩
    · exact ⟨e (fun a ha => by simp [ha]) (hl.tk c hc).1, (hl.tk c hc).2⟩
  · intro hno
    refine hl.ntk fun c hc => ?_
    by_cases hck : c = k
    · exact hno k (by rw [upd_same]; exact htake.2 (hck ▸ hc))
    · exact hno c (by rw [upd_ne _ _ _ _ hck]; exact hc)
  · intro c hc
    rcases upd_cases κ k κ' c with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e'] at hc ⊢
    · exact hpre hc
    · exact hl.pre c hc
  · intro c hc
    rcases upd_cases κ k κ' c with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e'] at hc ⊢
    · exact hdet hc
    · exact hl.det c hc

/-- The life of the exited threads across a step. -/
theorem dead_keep (h : LL G κ) (hid : κ'.id = (κ k).id)
    (hd : ∀ τ, G' "dead" τ = 1 →
      G "dead" τ = 1 ∨ (isWorker τ ∧ κ'.k.ex = true ∧ κ'.l "self" = τ))
    (hst : ∀ τ, G "dead" τ = 1 → G "state" τ = 0 → G' "state" τ = 0)
    (hpv : ∀ c, c ≠ k → (κ c).k.pub = true →
      G' "prev" (κ c).id = G "prev" (κ c).id ∧ G' "prevst" (κ c).id = G "prevst" (κ c).id)
    (hex : (κ k).k.ex = true → (κ'.k.ex = true ∧ κ'.l "self" = (κ k).l "self") ∨
      (κ'.k.pub = true ∧ G' "prev" κ'.id = (κ k).l "self" ∧ G' "prevst" κ'.id = 2))
    (hpub : (κ k).k.pub = true → G "dead" (G "prev" (κ k).id) = 1 → G "prevst" (κ k).id = 2 →
      (κ'.k.pub = true ∧ G' "prev" κ'.id = G "prev" (κ k).id ∧ G' "prevst" κ'.id = 2) ∨
      G' "state" (G "prev" (κ k).id) = 0) :
    ∀ τ, G' "dead" τ = 1 → isWorker τ ∧
      ((∃ c, (upd κ k κ' c).k.ex = true ∧ (upd κ k κ' c).l "self" = τ) ∨
       (∃ c, (upd κ k κ' c).k.pub = true ∧ G' "prev" (upd κ k κ' c).id = τ ∧
          G' "prevst" (upd κ k κ' c).id = 2) ∨
       G' "state" τ = 0) := by
  intro τ hτ'
  rcases hd τ hτ' with hτ | ⟨hw, he, hs⟩
  · obtain ⟨hw, hdd⟩ := h.dead τ hτ
    refine ⟨hw, ?_⟩
    rcases hdd with ⟨c, hc, hs⟩ | ⟨c, hc, hp, hps⟩ | hdd
    · by_cases hck : c = k
      · subst hck
        rcases hex hc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
        · exact Or.inl ⟨c, by rw [upd_same]; exact h1, by rw [upd_same, h2]; exact hs⟩
        · exact Or.inr (Or.inl ⟨c, by rw [upd_same]; exact h1, by rw [upd_same, h2]; exact hs,
            by rw [upd_same]; exact h3⟩)
      · exact Or.inl ⟨c, by rw [upd_ne _ _ _ _ hck]; exact hc,
          by rw [upd_ne _ _ _ _ hck]; exact hs⟩
    · by_cases hck : c = k
      · subst hck
        rcases hpub hc (by rw [hp]; exact hτ) hps with ⟨h1, h2, h3⟩ | h1
        · exact Or.inr (Or.inl ⟨c, by rw [upd_same]; exact h1, by rw [upd_same, h2]; exact hp,
            by rw [upd_same]; exact h3⟩)
        · exact Or.inr (Or.inr (by rw [← hp]; exact h1))
      · obtain ⟨e1, e2⟩ := hpv c hck hc
        exact Or.inr (Or.inl ⟨c, by rw [upd_ne _ _ _ _ hck]; exact hc,
          by rw [upd_ne _ _ _ _ hck, e1]; exact hp, by rw [upd_ne _ _ _ _ hck, e2]; exact hps⟩)
    · exact Or.inr (Or.inr (hst τ hτ hdd))
  · exact ⟨hw, Or.inl ⟨k, by rw [upd_same]; exact he, by rw [upd_same]; exact hs⟩⟩

theorem aim_keep (h : LL G κ) (hd : ∀ c, c ≠ k → ∀ τ, G "dead" τ = 0 →
      (((κ c).k.a24 = true ∧ τ = (κ c).l "t" + 5) ∨ ((κ c).k.a25 = true ∧ τ = (κ c).l "t")) →
      G' "dead" τ = 0)
    (ha24 : κ'.k.a24 = true → G' "dead" (κ'.l "t" + 5) = 0)
    (ha25 : κ'.k.a25 = true → G' "dead" (κ'.l "t") = 0) :
    ∀ c, ((upd κ k κ' c).k.a24 = true → G' "dead" ((upd κ k κ' c).l "t" + 5) = 0) ∧
      ((upd κ k κ' c).k.a25 = true → G' "dead" ((upd κ k κ' c).l "t") = 0) := by
  intro c
  rcases upd_cases κ k κ' c with ⟨-, e⟩ | ⟨hck, e⟩ <;> rw [e]
  · exact ⟨ha24, ha25⟩
  · exact ⟨fun ha => hd c hck _ ((h.aim c).1 ha) (Or.inl ⟨ha, rfl⟩),
      fun ha => hd c hck _ ((h.aim c).2 ha) (Or.inr ⟨ha, rfl⟩)⟩

/-- A step that changes one CPU and no word the invariant reads. -/
theorem LL.local (h : LL G κ) (k : Fin n) (κ' : Key)
    (hid : κ'.id = (κ k).id)
    (hpriv : Priv G κ')
    (hhold : holdK κ' ↔ holdK (κ k))
    (htake : takeK κ' ↔ takeK (κ k))
    (hrz : takeK κ' ∨ detK κ' → κ'.l "rz" = (κ k).l "rz")
    (hpre : preK κ' → preK (κ k) ∧ κ'.l "xt" = (κ k).l "xt")
    (hdet : detK κ' → detK (κ k))
    (hex : (κ k).k.ex = true → κ'.k.ex = true ∧ κ'.l "self" = (κ k).l "self")
    (hpub : (κ k).k.pub = true → G "dead" (G "prev" (κ k).id) = 1 → G "prevst" (κ k).id = 2 →
      κ'.k.pub = true)
    (ha24 : κ'.k.a24 = true → G "dead" (κ'.l "t" + 5) = 0)
    (ha25 : κ'.k.a25 = true → G "dead" (κ'.l "t") = 0)
    (hlk : SameLk κ k κ') :
    LL G (upd κ k κ') where
  priv := privs (fun c _ => h.priv c) hpriv
  busy01 := h.busy01
  busyH := busyH_keep h rfl hhold
  holdU := holdU_keep h hhold.1
  lists := by
    obtain ⟨Lz, Lp, Lq, hl⟩ := h.lists
    refine ⟨Lz, Lp, Lq, hl.keep (fun _ _ => rfl) rfl rfl hl.md htake (fun ht => hrz (Or.inl ht))
      ?_ ?_ hlk⟩
    · intro hp; rw [(hpre hp).2]; exact hl.pre k (hpre hp).1
    · intro hd; rw [hrz (Or.inr hd)]; exact hl.det k (hdet hd)
  dead := dead_keep h hid (fun _ hτ => Or.inl hτ) (fun _ _ hs => hs) (fun _ _ _ => ⟨rfl, rfl⟩)
    (fun he => Or.inl (hex he))
    (fun hp hd hs => Or.inl ⟨hpub hp hd hs, by rw [hid], by rw [hid]; exact hs⟩)
  aim := aim_keep h (fun _ _ _ hτ _ => hτ) ha24 ha25

/-! ### The flag -/

theorem busy_acquire (h : LL G κ) (hnh : ¬ holdK (κ k))
    (hh : holdK κ' ↔ G "reap_busy" 0 = 0) :
    (G.set "reap_busy" 0 1 "reap_busy" 0 = 1 ↔ ∃ c, holdK (upd κ k κ' c)) ∧
    (∀ c c', holdK (upd κ k κ' c) → holdK (upd κ k κ' c') → c = c') := by
  have hnone : G "reap_busy" 0 = 0 → ∀ c, ¬ holdK (κ c) := fun e c hc => by
    have := h.busyH.2 ⟨c, hc⟩; omega
  constructor
  · refine ⟨fun _ => ?_, fun _ => by simp [Store.set_def]⟩
    rcases h.busy01 with e | e
    · exact ⟨k, by rw [upd_same]; exact hh.2 e⟩
    · obtain ⟨c, hc⟩ := h.busyH.1 e
      have hck : c ≠ k := fun e' => hnh (e' ▸ hc)
      exact ⟨c, by rw [upd_ne _ _ _ _ hck]; exact hc⟩
  · intro c c' hc hc'
    rcases upd_cases κ k κ' c with ⟨e1, e⟩ | ⟨n1, e⟩ <;> rw [e] at hc <;>
      rcases upd_cases κ k κ' c' with ⟨e1', e'⟩ | ⟨n1', e'⟩ <;> rw [e'] at hc'
    · rw [e1, e1']
    · exact absurd hc' (hnone (hh.1 hc) c')
    · exact absurd hc (hnone (hh.1 hc') c)
    · exact h.holdU c c' hc hc'

theorem busy_release (h : LL G κ) (hh : holdK (κ k)) (hn : ¬ holdK κ') :
    (G.set "reap_busy" 0 0 "reap_busy" 0 = 1 ↔ ∃ c, holdK (upd κ k κ' c)) ∧
    (∀ c c', holdK (upd κ k κ' c) → holdK (upd κ k κ' c') → c = c') := by
  have hnone : ∀ c, ¬ holdK (upd κ k κ' c) := by
    intro c hc
    rcases upd_cases κ k κ' c with ⟨-, e⟩ | ⟨n1, e⟩ <;> rw [e] at hc
    · exact hn hc
    · exact n1 (h.holdU c k hc hh)
  exact ⟨⟨fun e => by simp [Store.set_def] at e, fun ⟨c, hc⟩ => absurd hc (hnone c)⟩,
    fun c _ hc _ => absurd hc (hnone c)⟩

/-! ### The lists -/

/-- thread_reap takes the zombie list: one exchange. -/
theorem Lists.take {Lz Lp Lq : List Nat} (hl : Lists G κ Lz Lp Lq)
    (hr0 : G "reaping" 0 = 0) (hnt : ∀ c, ¬ takeK (κ c)) (ht : takeK κ')
    (hrz : κ'.l "rz" = G "zombies" 0) (hnp : ¬ preK κ') (hnd : ¬ detK κ')
    (hlk : SameLk κ k κ') :
    Lists (G.set "zombies" 0 0) (upd κ k κ') [] [] Lz := by
  have hLp : Lp = [] := by have := hl.cp; rw [hr0] at this; exact this.zero
  have hLq : Lq = [] := hl.ntk hnt
  subst hLp hLq
  have e : nxK (G.set "zombies" 0 0) (upd κ k κ') = nxK G κ := by
    funext a b; exact (propext (nxK_upd hlk (by simp [Store.set_def]) b)).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e]; simpa [Store.set_def] using (Chain.nil : Chain (nxK G κ) 0 [])
  · rw [e]; simpa [Store.set_def] using hl.cp
  · simpa using hl.nd
  · intro τ hτ; have := hl.md τ (by simpa using hτ); simpa [Store.set_def] using this
  · intro c hc
    rcases upd_cases κ k κ' c with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e'] at hc ⊢
    · rw [e, hrz]; exact ⟨hl.cz, rfl⟩
    · exact absurd hc (hnt c)
  · intro hno; exact absurd (by rw [upd_same]; exact ht) (hno k)
  · intro c hc
    rcases upd_cases κ k κ' c with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e'] at hc ⊢
    · exact absurd hc hnp
    · simpa using hl.pre c hc
  · intro c hc
    rcases upd_cases κ k κ' c with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e'] at hc ⊢
    · exact absurd hc hnd
    · simpa using hl.det c hc

/-- The taken list becomes `reaping`. -/
theorem Lists.takeStore {Lz Lp Lq : List Nat} (hl : Lists G κ Lz Lp Lq)
    (ht : takeK (κ k)) (hu : ∀ c, takeK (κ c) → c = k) {x : Nat} (hx : x = (κ k).l "rz")
    (hnt : ¬ takeK κ') (hnp : ¬ preK κ') (hnd : ¬ detK κ') (hlk : SameLk κ k κ') :
    Lists (G.set "reaping" 0 x) (upd κ k κ') Lz Lq [] := by
  obtain ⟨hq, hLp⟩ := hl.tk k ht
  subst hLp hx
  have e : nxK (G.set "reaping" 0 ((κ k).l "rz")) (upd κ k κ') = nxK G κ := by
    funext a b; exact (propext (nxK_upd hlk (by simp [Store.set_def]) b)).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e]; simpa [Store.set_def] using hl.cz
  · rw [e]; simpa [Store.set_def] using hq
  · simpa using hl.nd
  · intro τ hτ; have := hl.md τ (by simpa using hτ); simpa [Store.set_def] using this
  · intro c hc
    rcases upd_cases κ k κ' c with ⟨-, e'⟩ | ⟨n1, e'⟩ <;> rw [e'] at hc
    · exact absurd hc hnt
    · exact absurd (hu c hc) n1
  · intro _; rfl
  · intro c hc
    rcases upd_cases κ k κ' c with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e'] at hc ⊢
    · exact absurd hc hnp
    · simpa using hl.pre c hc
  · intro c hc
    rcases upd_cases κ k κ' c with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e'] at hc ⊢
    · exact absurd hc hnd
    · simpa using hl.det c hc

/-- The head of `reaping` is unlinked: `reaping` becomes its link,
which is its word: no pusher is still storing it (`hnl`). -/
theorem Lists.detach {Lz Lp Lq : List Nat} (hl : Lists G κ Lz Lp Lq)
    (hz : (κ k).l "rz" ≠ 0) (hhd : (κ k).l "rz" = G "reaping" 0)
    {x : Nat} (hx : x = G "reap_next" ((κ k).l "rz"))
    (hnl : ∀ c, lkK (κ c) → (κ c).l "xt" ≠ (κ k).l "rz")
    (hrz : κ'.l "rz" = (κ k).l "rz") (hnt : ¬ takeK κ') (hnp : ¬ preK κ')
    (hlk : SameLk κ k κ') :
    Lists (G.set "reaping" 0 x) (upd κ k κ') Lz Lp.tail Lq := by
  subst hx
  have hcp := hl.cp
  rw [← hhd] at hcp
  obtain ⟨h', Lp', rfl, hr, hc'⟩ := hcp.uncons hz
  replace hr : G "reap_next" ((κ k).l "rz") = h' := (nxK_word hnl h').1 hr
  show Lists _ _ Lz Lp' Lq
  have hnd := hl.nd
  have e : nxK (G.set "reaping" 0 (G "reap_next" ((κ k).l "rz"))) (upd κ k κ') = nxK G κ := by
    funext a b; exact (propext (nxK_upd hlk (by simp [Store.set_def]) b)).symm
  have hnotk : ∀ c, ¬ takeK (κ c) := fun c hc => by
    have := (hl.tk c hc).2; simp at this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e]; simpa [Store.set_def] using hl.cz
  · rw [e]; simpa [Store.set_def, hr] using hc'
  · simp only [List.append_assoc, List.cons_append, List.nodup_append, List.nodup_cons,
      List.mem_append, List.mem_cons] at hnd ⊢
    grind
  · intro τ hτ
    have := hl.md τ (by
      simp only [List.mem_append, List.mem_cons] at hτ ⊢
      rcases hτ with (h1 | h1) | h1 <;> simp [h1])
    simpa [Store.set_def] using this
  · intro c hc
    rcases upd_cases κ k κ' c with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e'] at hc
    · exact absurd hc hnt
    · exact absurd hc (hnotk c)
  · intro _; exact hl.ntk hnotk
  · intro c hc
    rcases upd_cases κ k κ' c with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e'] at hc ⊢
    · exact absurd hc hnp
    · have := hl.pre c hc
      simp only [List.mem_append, List.mem_cons] at this ⊢
      intro hh; apply this; rcases hh with (h1 | h1) | h1 <;> simp [h1]
  · intro c hc
    rcases upd_cases κ k κ' c with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e'] at hc ⊢
    · rw [hrz]
      simp only [List.append_assoc, List.cons_append, List.nodup_append, List.nodup_cons,
        List.mem_append, List.mem_cons] at hnd ⊢
      grind
    · have := hl.det c hc
      simp only [List.mem_append, List.mem_cons] at this ⊢
      intro hh; apply this; rcases hh with (h1 | h1) | h1 <;> simp [h1]

/-- The push: one exchange puts the exiting thread at the head of the
zombie list, its link the head exchanged out, which the pusher holds
until the next instruction stores it. -/
theorem Lists.push {Lz Lp Lq : List Nat} (hl : Lists G κ Lz Lp Lq) (hp : preK (κ k))
    (hx0 : (κ k).l "xt" ≠ 0)
    (hdd : G "dead" ((κ k).l "xt") = 1)
    (hne : ∀ c, c ≠ k → preK (κ c) → (κ c).l "xt" ≠ (κ k).l "xt")
    (hdn : ∀ c, detK (κ c) → (κ c).l "rz" ≠ (κ k).l "xt")
    {x : Nat} (hxx : x = (κ k).l "xt")
    (htake : takeK κ' ↔ takeK (κ k)) (hrz : takeK κ' → κ'.l "rz" = (κ k).l "rz")
    (hnp : ¬ preK κ') (hnd : ¬ detK κ')
    (hl' : lkK κ') (hxt : κ'.l "xt" = (κ k).l "xt") (hxo : κ'.l "xold" = G "zombies" 0) :
    Lists (G.set "zombies" 0 x) (upd κ k κ') (x :: Lz) Lp Lq := by
  subst hxx
  have hx := hl.pre k hp
  have hnl : ¬ lkK (κ k) := by unfold preK at hp; unfold lkK; omega
  have e : ∀ {h : Nat} {L : List Nat}, (∀ a, a ∈ L → a ∈ Lz ++ Lp ++ Lq) →
      Chain (nxK G κ) h L → Chain (nxK (G.set "zombies" 0 ((κ k).l "xt")) (upd κ k κ')) h L := by
    intro h L hsub hc
    refine hc.congr_on fun a ha b => ?_
    have hax : a ≠ (κ k).l "xt" := fun e => hx (e ▸ hsub a ha)
    refine nxK_congr (by simp [Store.set_def]) (fun c => ?_) (fun c hc hca => ?_) b
    · rcases upd_cases κ k κ' c with ⟨e1, e⟩ | ⟨-, e⟩ <;> rw [e]
      subst e1
      exact ⟨fun h1 => absurd (hxt.symm.trans h1.2) (Ne.symm hax), fun h1 => absurd h1.1 hnl⟩
    · rcases upd_cases κ k κ' c with ⟨e1, e⟩ | ⟨-, e⟩ <;> rw [e] at hc hca ⊢
      subst e1
      exact absurd (hxt.symm.trans hca) (Ne.symm hax)
  have hhead : nxK (G.set "zombies" 0 ((κ k).l "xt")) (upd κ k κ') ((κ k).l "xt") (G "zombies" 0) :=
    Or.inl ⟨k, by rw [upd_same]; exact hl', by rw [upd_same]; exact hxt,
      by rw [upd_same]; exact hxo⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := Chain.cons hx0 hhead (e (fun a ha => by simp [ha]) hl.cz)
    simpa [Store.set_def] using this
  · have := e (fun a ha => by simp [ha]) hl.cp
    simpa [Store.set_def] using this
  · have := hl.nd
    simp only [List.append_assoc, List.cons_append, List.nodup_cons, List.mem_append] at hx ⊢
    exact ⟨hx, by simpa using this⟩
  · intro τ hτ
    simp only [List.append_assoc, List.cons_append, List.mem_cons] at hτ
    rcases hτ with rfl | hτ
    · simpa [Store.set_def] using hdd
    · have := hl.md τ (by simpa using hτ); simpa [Store.set_def] using this
  · intro c hc
    rcases upd_cases κ k κ' c with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e'] at hc ⊢
    · rw [hrz hc]
      exact ⟨e (fun a ha => by simp [ha]) (hl.tk k (htake.1 hc)).1, (hl.tk k (htake.1 hc)).2⟩
    · exact ⟨e (fun a ha => by simp [ha]) (hl.tk c hc).1, (hl.tk c hc).2⟩
  · intro hno
    refine hl.ntk fun c hc => ?_
    by_cases hck : c = k
    · exact hno k (by rw [upd_same]; exact htake.2 (hck ▸ hc))
    · exact hno c (by rw [upd_ne _ _ _ _ hck]; exact hc)
  · intro c hc
    rcases upd_cases κ k κ' c with ⟨-, e'⟩ | ⟨n1, e'⟩ <;> rw [e'] at hc ⊢
    · exact absurd hc hnp
    · have h1 := hl.pre c hc
      have h2 := hne c n1 hc
      simp only [List.append_assoc, List.cons_append, List.mem_cons, not_or]
      exact ⟨h2, by simpa using h1⟩
  · intro c hc
    rcases upd_cases κ k κ' c with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e'] at hc ⊢
    · exact absurd hc hnd
    · have h1 := hl.det c hc
      have h2 := hdn c hc
      simp only [List.append_assoc, List.cons_append, List.mem_cons, not_or]
      exact ⟨h2, by simpa using h1⟩

/-- The pusher stores its thread's link, the head it exchanged out:
the link is the word from here, and the lists are what they were. -/
theorem Lists.link {Lz Lp Lq : List Nat} (hl : Lists G κ Lz Lp Lq) (hp : lkK (κ k))
    (hu : ∀ c, c ≠ k → lkK (κ c) → (κ c).l "xt" ≠ (κ k).l "xt")
    {x v : Nat} (hxx : x = (κ k).l "xt") (hv : v = (κ k).l "xold")
    (htake : takeK κ' ↔ takeK (κ k)) (hrz : takeK κ' → κ'.l "rz" = (κ k).l "rz")
    (hnl : ¬ lkK κ') (hnp : ¬ preK κ') (hnd : ¬ detK κ') :
    Lists (G.set "reap_next" x v) (upd κ k κ') Lz Lp Lq := by
  subst hxx hv
  have e : nxK (G.set "reap_next" ((κ k).l "xt") ((κ k).l "xold")) (upd κ k κ') = nxK G κ := by
    funext a b
    refine (propext ?_).symm
    by_cases hax : a = (κ k).l "xt"
    · subst hax
      have h2 : ∀ c, lkK (upd κ k κ' c) → (upd κ k κ' c).l "xt" ≠ (κ k).l "xt" := by
        intro c hc
        rcases upd_cases κ k κ' c with ⟨-, e'⟩ | ⟨n1, e'⟩ <;> rw [e'] at hc ⊢
        · exact absurd hc hnl
        · exact hu c n1 hc
      rw [nxK_word h2]
      constructor
      · rintro (⟨c, h3, h4, h5⟩ | ⟨h3, -⟩)
        · have hck : c = k := Classical.byContradiction fun hck => hu c hck h3 h4
          subst hck; simpa [Store.set_def] using h5
        · exact absurd rfl (h3 k hp)
      · intro h3
        exact Or.inl ⟨k, hp, rfl, by simpa [Store.set_def] using h3⟩
    · refine nxK_congr (by simp [Store.set_def, hax]) (fun c => ?_) (fun c hc hca => ?_) b
      · rcases upd_cases κ k κ' c with ⟨e1, e'⟩ | ⟨-, e'⟩ <;> rw [e']
        subst e1
        exact ⟨fun h1 => absurd h1.1 hnl, fun h1 => absurd h1.2.symm hax⟩
      · rcases upd_cases κ k κ' c with ⟨e1, e'⟩ | ⟨-, e'⟩ <;> rw [e'] at hc hca ⊢
        subst e1
        exact absurd hc hnl
  refine ⟨?_, ?_, hl.nd, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e]; simpa [Store.set_def] using hl.cz
  · rw [e]; simpa [Store.set_def] using hl.cp
  · intro τ hτ; have := hl.md τ hτ; simpa [Store.set_def] using this
  · intro c hc
    rcases upd_cases κ k κ' c with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e'] at hc ⊢ <;> rw [e]
    · rw [hrz hc]; exact hl.tk k (htake.1 hc)
    · exact hl.tk c hc
  · intro hno
    refine hl.ntk fun c hc => ?_
    by_cases hck : c = k
    · exact hno k (by rw [upd_same]; exact htake.2 (hck ▸ hc))
    · exact hno c (by rw [upd_ne _ _ _ _ hck]; exact hc)
  · intro c hc
    rcases upd_cases κ k κ' c with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e'] at hc ⊢
    · exact absurd hc hnp
    · exact hl.pre c hc
  · intro c hc
    rcases upd_cases κ k κ' c with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e'] at hc ⊢
    · exact absurd hc hnd
    · exact hl.det c hc

/-- A step of the scheduler's: it may write the state word, keeping
a BLOCKED zombie BLOCKED, and the stepping CPU's own `prev` and
`prevst`, and it may hand the CPU's exiting thread over to its
publication (the switch). -/
theorem LL.sched (h : LL G κ) (k : Fin n) (κ' : Key)
    (hid : κ'.id = (κ k).id)
    (hsame : ∀ w, readW w = true → w ≠ "state" → w ≠ "prev" → w ≠ "prevst" → G' w = G w)
    (hst : ∀ τ, G "dead" τ = 1 → G "state" τ = 0 → G' "state" τ = 0)
    (hpv : ∀ c, c ≠ k → G' "prev" (κ c).id = G "prev" (κ c).id ∧
      G' "prevst" (κ c).id = G "prevst" (κ c).id)
    (hpriv : Priv G' κ')
    (hhold : holdK κ' ↔ holdK (κ k))
    (htake : takeK κ' ↔ takeK (κ k))
    (hrz : takeK κ' ∨ detK κ' → κ'.l "rz" = (κ k).l "rz")
    (hpre : preK κ' → preK (κ k) ∧ κ'.l "xt" = (κ k).l "xt")
    (hdet : detK κ' → detK (κ k))
    (hex : (κ k).k.ex = true → (κ'.k.ex = true ∧ κ'.l "self" = (κ k).l "self") ∨
      (κ'.k.pub = true ∧ G' "prev" κ'.id = (κ k).l "self" ∧ G' "prevst" κ'.id = 2))
    (hpub : (κ k).k.pub = true → G "dead" (G "prev" (κ k).id) = 1 → G "prevst" (κ k).id = 2 →
      (κ'.k.pub = true ∧ G' "prev" κ'.id = G "prev" (κ k).id ∧ G' "prevst" κ'.id = 2) ∨
      G' "state" (G "prev" (κ k).id) = 0)
    (ha24 : κ'.k.a24 = true → G "dead" (κ'.l "t" + 5) = 0)
    (ha25 : κ'.k.a25 = true → G "dead" (κ'.l "t") = 0)
    (hlk : SameLk κ k κ') :
    LL G' (upd κ k κ') := by
  have e1 : G' "reaping" = G "reaping" := hsame _ rfl (by decide) (by decide) (by decide)
  have e2 : G' "zombies" = G "zombies" := hsame _ rfl (by decide) (by decide) (by decide)
  have e3 : G' "reap_next" = G "reap_next" := hsame _ rfl (by decide) (by decide) (by decide)
  have e4 : G' "dead" = G "dead" := hsame _ rfl (by decide) (by decide) (by decide)
  have e5 : G' "reap_busy" = G "reap_busy" := hsame _ rfl (by decide) (by decide) (by decide)
  refine ⟨privs (fun c hck => ?_) hpriv, by rw [e5]; exact h.busy01,
    busyH_keep h (by rw [e5]) hhold, holdU_keep h hhold.1, ?_, ?_, ?_⟩
  · refine (h.priv c).congr (fun _ => by rw [e1]) (fun hs hz => hst _ (h.seen_dead c hs) hz)
      (fun _ => by rw [e3]) (fun _ hd => by rw [e4]; exact hd) (fun _ hd => by rw [e4]; exact hd)
      (fun _ => by rw [e3]) (fun _ => (hpv c hck).2)
  · obtain ⟨Lz, Lp, Lq, hl⟩ := h.lists
    refine ⟨Lz, Lp, Lq, hl.keep (fun _ _ => by rw [e3]) (by rw [e2]) (by rw [e1])
      (fun τ hτ => by rw [e4]; exact hl.md τ hτ) htake (fun ht => hrz (Or.inl ht)) ?_ ?_ hlk⟩
    · intro hp; rw [(hpre hp).2]; exact hl.pre k (hpre hp).1
    · intro hd; rw [hrz (Or.inr hd)]; exact hl.det k (hdet hd)
  · exact dead_keep h hid (fun τ hτ => Or.inl (by rw [e4] at hτ; exact hτ)) hst
      (fun c hck _ => hpv c hck) hex hpub
  · exact aim_keep h (fun _ _ _ hτ _ => by rw [e4]; exact hτ) (by rw [e4]; exact ha24)
      (by rw [e4]; exact ha25)

end frames

end Threads.Life
