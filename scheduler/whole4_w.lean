-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_r
import model.Tactics
import model.Sim
import model.Lag

/-!
# scheduler/whole4_w.lean

scheduler/whole3_w.lean over the running text (scheduler/whole4.lean,
the loop with the kernel's enqueue; Linear PEB-1171): what the wake
list's words say in every state, as an invariant `JW` of a state
and a witness, kept by every step of the loop's program. It is IN
STEP FORM and of any state: `JW_step_fn` takes `JW s L` and the
hypothesis `FreshW s L` and gives `JW` of the next state with the
witness `Lstep s k L`. Nothing here is of a reachable state, and
the lenders are not here: scheduler/whole4_lg.lean joins it to
them and to the run queues' relation.

The definitions and proofs are whole3_w.lean's at this program's
pcs: scheduler/whole4_renum.py's map, then by hand.

CARRIED OVER BY THE MAP ALONE (numbers changed, nothing else): every
definition (`wreg` 77, 78, 79, 84..138; `droot`; `WC`'s seven
clauses; `JW`'s twelve; `FreshW`; `Lrel`; `Lstep`) and every step
lemma: `destStep` 76, `pendStep` 77, `xchgPushStep` 78, `linkStep`
79, `takeRestStep` 83, `xchgDrainStep` 85, `advanceStep` 132,
`leaveStep` 138, `outStep`, `switchStep` 231, `ctxinitStep` 28.

FINISHED BY HAND:
  - the mark's value 65, which the map took for whole3's pc 65 at
    two places: the value `pendStep` stores, and the test's case
    split at 91;
  - `JW_step_D`'s case list, 84 to 138, written from whole4's
    listing: the branches at 84, 89, 91, 96, 103, 110, 113 and 123
    with their conditions; 85, 132 and 138 the three steps that
    move a chain or drop a thread; every other pc a step that
    writes no wake word. whole3's pcs 82 and 107 have no twin, and
    whole4's 100 to 131 are the kernel's enqueue, 35 instructions
    for whole3's 30;
  - `Woutpcs`, the pcs outside the push and the drain: every pc
    below 299 but 28, 231, 76 to 79 and 83 to 138. whole3's 33, 58,
    223 and 248 have no twin.

A mismatch between the two listings could not hide in this: every
step lemma is proved against whole4's own instruction at its pc
(`step_simp`), and `tblW` and `coverW` are decided of whole4's
listing. Until now the
fourth family read these facts across its refinement to the third
(scheduler/whole4_r.lean), which is of the loop alone; with
lenders beside it there is no refinement to read across, so the
invariant is proved of this program directly.

Each CPU's list is the chain from its head word through the link
word, and so is the remainder its last pass left, at the head word
`whead[cpu + MAX_CPUS]`. A CPU draining holds a private chain, the
remainder or the list it exchanged out, from the thread it is at;
when the batch is done it stores what is left as its remainder. A
thread exchanged in whose link still reads PENDING has as successor
the old head its pusher holds (`linkTo`), so the chains are chains
at every instant. No thread is on two chains or twice on one. A
thread leaves the witness at its enqueue's RUNNABLE store (132).

What the list cannot know is a hypothesis: `FreshW`, a thread being
pushed is a thread id on no list, and the CPUs' ids are their
indices. scheduler/whole4_lg.lean discharges it from the run
queues' relation.

The push is 76..79 (the destination's choice 76, the PENDING store
77, the exchange 78, the link's store 79); the drain is 83..138:
the remainder's exchange 83, the list's 85, the loop 89..137 with
its test of the link at 91 and its enqueue of each thread at
100..134, the remainder's store 138.

THE WAIT ON A PENDING LINK. A drain at 91..93 re-reads a link that
reads PENDING until its pusher has stored it. This file says the
chains are chains throughout; it does NOT say the wait ends. That
is scheduler/wakebatch_irq.lean's (`spin_awaits`: the link's pusher
is a CPU that can move) under the discipline scheduler/INVARIANTS.md
states as "Stub wake is safe and bounded", where the model's
fairness stands in for the machine; nothing here rests on more.
The drain's masked wait on a store made with interrupts on is
filed as Linear PEB-1174.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option autoImplicit false
-- The listing is 299 instructions: a simp that walks it to a pc needs more than the default depth.
set_option maxRecDepth 2000

namespace Scheduler.Whole4W
open Model Scheduler.Whole4

variable {n : Nat} {s : Sys n}

/-! ## The checks over the program text -/

/-- `f` holds of every listed pc's instruction. -/
def allAt (f : Nat → Instr → Bool) (ps : List Nat) : Bool :=
  ps.all fun p => match progL[p]? with
    | some i => f p i
    | none => false

theorem allAt_mem {f : Nat → Instr → Bool} {ps : List Nat} (h : allAt f ps = true) {p : Nat}
    (hp : p ∈ ps) : ∃ ins, prog[p]? = some ins ∧ f p ins = true := by
  have := List.all_eq_true.1 h p hp
  rw [prog_eq]
  cases hi : progL[p]? with
  | none => rw [hi] at this; simp at this
  | some i => rw [hi] at this; exact ⟨i, rfl, this⟩

/-! ## The lists -/

/-- The link value of a thread exchanged in and not yet linked. -/
abbrev PENDING : Nat := 65

/-- The pcs at which a clause of `JW` speaks of the CPU there. -/
def wreg (p : Nat) : Prop := p = 77 ∨ p = 78 ∨ p = 79 ∨ (84 ≤ p ∧ p ≤ 138)

/-- Exchanged `τ` in, its link not yet written. -/
def linking (c : Cpu) (τ : Nat) : Prop := c.l "t" = τ ∧ c.pc = 79
/-- About to link `τ` to `b`. -/
def linkTo (c : Cpu) (τ b : Nat) : Prop := linking c τ ∧ c.l "wp" = b

/-- The root of a drainer's private chain: the remainder it found,
until that is `wc`; the thread it is at; or the next one between that
thread's state store and the advance. -/
def droot (c : Cpu) : Nat :=
  if c.pc = 84 ∨ c.pc = 87 then c.l "wr"
  else if c.pc = 86 ∨ (88 ≤ c.pc ∧ c.pc ≤ 132) ∨ (136 ≤ c.pc ∧ c.pc ≤ 138) then c.l "wc"
  else if 133 ≤ c.pc ∧ c.pc ≤ 135 then c.l "wn" else 0

/-- The successor on a wake chain: the link word, or, while it reads
PENDING, what its pusher is about to store. -/
def WSucc (s : Sys n) (a b : Nat) : Prop :=
  (s.g "wnext" a ≠ PENDING ∧ s.g "wnext" a = b) ∨
  (s.g "wnext" a = PENDING ∧ ∃ c, linkTo (s.cpu c) a b)

/-- The witness: the list at each head, each CPU's private chain. -/
structure Lists (n : Nat) where
  LH : Nat → List Nat
  LD : Fin n → List Nat

/-- On a wake list or a drainer's chain. -/
def Lists.mem (L : Lists n) (τ : Nat) : Prop := (∃ d, τ ∈ L.LH d) ∨ (∃ c, τ ∈ L.LD c)

/-- The witness after a push's exchange, a drain's exchange and a
drain's advance. -/
def Lists.push (L : Lists n) (d t : Nat) : Lists n := { LH := upd L.LH d (t :: L.LH d), LD := L.LD }
def Lists.take (L : Lists n) (k : Fin n) (d : Nat) : Lists n :=
  { LH := upd L.LH d [], LD := upd L.LD k (L.LH d) }
def Lists.drop (L : Lists n) (k : Fin n) : Lists n := { LH := L.LH, LD := upd L.LD k (L.LD k).tail }
/-- The witness after a drain stores its remainder at head word `d`. -/
def Lists.leave (L : Lists n) (k : Fin n) (d : Nat) : Lists n :=
  { LH := upd L.LH d (L.LD k), LD := upd L.LD k [] }

/-- One CPU's locals in a push or a drain, against the link word. -/
structure WC (g : Store) (c : Cpu) : Prop where
  pend : c.pc = 78 → g "wnext" (c.l "t") = PENDING
  lnk  : c.pc = 79 → g "wnext" (c.l "t") = PENDING ∧ c.l "wp" ≤ 12
  wcNZ : (90 ≤ c.pc ∧ c.pc ≤ 132) → c.l "wc" ≠ 0
  wnR  : (c.pc = 91 ∨ c.pc = 93) → (c.l "wn" = PENDING ∨ g "wnext" (c.l "wc") = c.l "wn")
  wnOK : (94 ≤ c.pc ∧ c.pc ≤ 132) → (c.l "wn" ≠ PENDING ∧ g "wnext" (c.l "wc") = c.l "wn")
  /-- A push's destination is a CPU's list. -/
  dlt  : (c.pc = 77 ∨ c.pc = 78) → c.l "d" < 4
  /-- Inside its drain, a CPU's remainder's word is empty. -/
  rz   : (84 ≤ c.pc ∧ c.pc ≤ 138) → g "whead" (c.id + 8) = 0

/-- The wake list words of every reachable state, against a witness. -/
structure JW (s : Sys n) (L : Lists n) : Prop where
  chH  : ∀ d, Chain (WSucc s) (s.g "whead" d) (L.LH d)
  chD  : ∀ c, Chain (WSucc s) (droot (s.cpu c)) (L.LD c)
  nodH : ∀ d, (L.LH d).Nodup
  nodD : ∀ c, (L.LD c).Nodup
  HH   : ∀ d d' τ, τ ∈ L.LH d → τ ∈ L.LH d' → d = d'
  DD   : ∀ c c' τ, τ ∈ L.LD c → τ ∈ L.LD c' → c = c'
  HD   : ∀ d c τ, τ ∈ L.LH d → τ ∉ L.LD c
  bnd  : ∀ τ, L.mem τ → τ ≤ 12
  cpu  : ∀ c, WC s.g (s.cpu c)
  /-- A thread has one linker, and is on a list while it has one. -/
  lnk1 : ∀ c c' τ, linking (s.cpu c) τ → linking (s.cpu c') τ → c = c'
  lnkM : ∀ c τ, linking (s.cpu c) τ → L.mem τ
  /-- No saved context is inside a push or a drain. -/
  ctx  : ∀ t, ¬ wreg (s.ctx t).pc

/-- What the list needs of its callers: the CPUs' ids are their
indices, and a thread being pushed, up to its exchange, is a thread
id on no list. -/
def FreshW (s : Sys n) (L : Lists n) : Prop :=
  (∀ k, (s.cpu k).id = k.val) ∧
  ∀ k, ((s.cpu k).pc = 77 ∨ (s.cpu k).pc = 78) →
    (s.cpu k).l "t" ≠ 0 ∧ (s.cpu k).l "t" ≤ 12 ∧ ¬ L.mem ((s.cpu k).l "t")

/-- The witness's members after a step of CPU `k`: the push's exchange
adds its thread, the drain's enqueue drops the one it stored RUNNABLE,
nothing else changes them. -/
def Lrel (s : Sys n) (k : Fin n) (L L' : Lists n) : Prop :=
  if (s.cpu k).pc = 78 then ∀ τ, L'.mem τ ↔ (L.mem τ ∨ τ = (s.cpu k).l "t")
  else if (s.cpu k).pc = 132 then ∀ τ, L'.mem τ ↔ (L.mem τ ∧ τ ≠ (s.cpu k).l "wc")
  else ∀ τ, L'.mem τ ↔ L.mem τ

/-- The witness after a step of CPU `k`, as a function of the state
before: what the five instructions that move a thread or a chain do
to it. -/
def Lstep (s : Sys n) (k : Fin n) (L : Lists n) : Lists n :=
  if (s.cpu k).pc = 78 then L.push ((s.cpu k).l "d") ((s.cpu k).l "t")
  else if (s.cpu k).pc = 83 then L.take k ((s.cpu k).id + 8)
  else if (s.cpu k).pc = 85 then L.take k (s.cpu k).id
  else if (s.cpu k).pc = 132 then L.drop k
  else if (s.cpu k).pc = 138 then L.leave k ((s.cpu k).id + 8)
  else L

theorem Lstep_same {k : Fin n} {L : Lists n}
    (hne : (s.cpu k).pc ≠ 78 ∧ (s.cpu k).pc ≠ 83 ∧ (s.cpu k).pc ≠ 85 ∧ (s.cpu k).pc ≠ 132 ∧
      (s.cpu k).pc ≠ 138) : Lstep s k L = L := by
  unfold Lstep
  simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2]

/-! ## Basic facts -/

theorem droot_out {c : Cpu} (h : ¬ wreg c.pc) : droot c = 0 := by
  unfold wreg at h; unfold droot
  split
  · omega
  · split
    · omega
    · split
      · omega
      · rfl

theorem not_linking_out {c : Cpu} (h : ¬ wreg c.pc) (τ : Nat) : ¬ linking c τ := by
  intro hl; unfold linking at hl; unfold wreg at h; omega

theorem WC.of_out {g : Store} {c : Cpu} (h : ¬ wreg c.pc) : WC g c := by
  unfold wreg at h
  constructor <;> intro hh <;> omega

theorem WC.congr {g g' : Store} {c : Cpu} (h : WC g c) (hn : ∀ a, g' "wnext" a = g "wnext" a)
    (hz : g' "whead" (c.id + 8) = g "whead" (c.id + 8) ∨ g' "whead" (c.id + 8) = 0) :
    WC g' c :=
  ⟨fun hp => by rw [hn]; exact h.pend hp, fun hp => by rw [hn]; exact h.lnk hp, h.wcNZ,
   fun hp => by rw [hn]; exact h.wnR hp, fun hp => by rw [hn]; exact h.wnOK hp, h.dlt,
   fun hp => hz.elim (fun e => by rw [e]; exact h.rz hp) id⟩

/-- The successor of `a` after a step of `k` that leaves `a`'s link
word and `k`'s linking of `a` as they were. -/
theorem WSucc_congr {k : Fin n} {c' : Cpu} {g' : Store} {ctx' : Nat → Ctxt} (a : Nat)
    (hnext : g' "wnext" a = s.g "wnext" a)
    (hlink : ∀ b, linkTo c' a b ↔ linkTo (s.cpu k) a b) (b : Nat) :
    WSucc ({ g := g', cpu := upd s.cpu k c', ctx := ctx' } : Sys n) a b ↔ WSucc s a b := by
  have hl : (∃ c, linkTo (upd s.cpu k c' c) a b) ↔ (∃ c, linkTo (s.cpu c) a b) := by
    constructor
    · rintro ⟨c, hc⟩; by_cases hck : c = k
      · subst hck; exact ⟨c, (hlink b).1 (by simpa [upd_apply] using hc)⟩
      · exact ⟨c, by simpa [upd_apply, hck] using hc⟩
    · rintro ⟨c, hc⟩; by_cases hck : c = k
      · subst hck; exact ⟨c, by simpa [upd_apply] using (hlink b).2 hc⟩
      · exact ⟨c, by simpa [upd_apply, hck] using hc⟩
  simp only [WSucc, hnext]
  rw [hl]

/-- A chain after such a step. -/
theorem chain_step {k : Fin n} {c' : Cpu} {g' : Store} {ctx' : Nat → Ctxt} {r : Nat}
    {M : List Nat} (hc : Chain (WSucc s) r M)
    (hn : ∀ a, a ∈ M → g' "wnext" a = s.g "wnext" a)
    (hl : ∀ a, a ∈ M → ∀ b, linkTo c' a b ↔ linkTo (s.cpu k) a b) :
    Chain (WSucc ({ g := g', cpu := upd s.cpu k c', ctx := ctx' } : Sys n)) r M :=
  hc.congr_on (fun a ha b => (WSucc_congr a (hn a ha) (hl a ha) b).symm)

theorem chain_root {R : Nat → Nat → Prop} {r r' : Nat} {M : List Nat} (h : Chain R r M)
    (e : r' = r) : Chain R r' M := e ▸ h

/-- The successor is a function. -/
theorem JW.succ_fun {L : Lists n} (h : JW s L) {a b b' : Nat}
    (h1 : WSucc s a b) (h2 : WSucc s a b') : b = b' := by
  rcases h1 with ⟨hn, e⟩ | ⟨hn, c, hc, e⟩ <;> rcases h2 with ⟨hn', e'⟩ | ⟨hn', c', hc', e'⟩
  · exact e.symm.trans e'
  · exact absurd hn' hn
  · exact absurd hn hn'
  · have := h.lnk1 c c' a hc hc'; subst this; exact e.symm.trans e'

/-- A drainer's thread is on its chain. -/
theorem JW.wc_mem {L : Lists n} (h : JW s L) (c : Fin n)
    (hp : 90 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 132) : (s.cpu c).l "wc" ∈ L.LD c := by
  have hd := h.chD c
  have hr : droot (s.cpu c) = (s.cpu c).l "wc" := by
    unfold droot; split
    · omega
    · split
      · rfl
      · omega
  rw [hr] at hd
  exact hd.head_mem ((h.cpu c).wcNZ hp)

/-! ## Steps that leave the lists alone -/

/-- A step of CPU `k` alone that writes no list word and keeps `k`'s
root and its linking. -/
theorem JW.local {L : Lists n} (h : JW s L) (k : Fin n) (c' : Cpu) (g' : Store)
    (ctx' : Nat → Ctxt)
    (hn : ∀ a, g' "wnext" a = s.g "wnext" a) (hh : ∀ d, g' "whead" d = s.g "whead" d)
    (hctx : ∀ t, ¬ wreg (ctx' t).pc)
    (hroot : droot c' = droot (s.cpu k))
    (hlink : ∀ a b, linkTo c' a b ↔ linkTo (s.cpu k) a b)
    (hcpu : WC g' c') :
    JW ({ g := g', cpu := upd s.cpu k c', ctx := ctx' } : Sys n) L := by
  have hlk : ∀ τ, linking c' τ ↔ linking (s.cpu k) τ := fun τ =>
    ⟨fun hl => ((hlink τ _).1 ⟨hl, rfl⟩).1, fun hl => ((hlink τ _).2 ⟨hl, rfl⟩).1⟩
  refine ⟨fun d => ?_, fun c => ?_, h.nodH, h.nodD, h.HH, h.DD, h.HD, h.bnd, fun c => ?_,
    fun c c'' τ h1 h2 => ?_, fun c τ hc => ?_, hctx⟩
  · show Chain _ (g' "whead" d) _
    rw [hh]
    exact chain_step (h.chH d) (fun a _ => hn a) (fun a _ b => hlink a b)
  · have e : droot (upd s.cpu k c' c) = droot (s.cpu c) := by
      by_cases hck : c = k
      · subst hck; simp only [upd_same]; exact hroot
      · simp only [upd_ne _ _ _ _ hck]
    show Chain _ (droot (upd s.cpu k c' c)) _
    rw [e]
    exact chain_step (h.chD c) (fun a _ => hn a) (fun a _ b => hlink a b)
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hcpu
    · simp only [upd_ne _ _ _ _ hck]; exact (h.cpu c).congr hn (Or.inl (hh _))
  · by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact hck.trans hck'.symm
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at h1 h2
      exact h.lnk1 _ _ τ ((hlk τ).1 h1) h2
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at h1 h2
      exact h.lnk1 _ _ τ h1 ((hlk τ).1 h2)
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at h1 h2; exact h.lnk1 _ _ τ h1 h2
  · by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc; exact h.lnkM c τ ((hlk τ).1 hc)
    · simp only [upd_ne _ _ _ _ hck] at hc; exact h.lnkM c τ hc

/-- A step from outside the push and the drain to outside them. -/
theorem JW.frame {L : Lists n} (h : JW s L) (k : Fin n) (c' : Cpu) (g' : Store)
    (ctx' : Nat → Ctxt)
    (hn : ∀ a, g' "wnext" a = s.g "wnext" a) (hh : ∀ d, g' "whead" d = s.g "whead" d)
    (hctx : ∀ t, ¬ wreg (ctx' t).pc) (hk : ¬ wreg (s.cpu k).pc) (hk' : ¬ wreg c'.pc) :
    JW ({ g := g', cpu := upd s.cpu k c', ctx := ctx' } : Sys n) L :=
  h.local k c' g' ctx' hn hh hctx (by rw [droot_out hk, droot_out hk'])
    (fun a b => ⟨fun hl => absurd hl.1 (not_linking_out hk' a),
      fun hl => absurd hl.1 (not_linking_out hk a)⟩)
    (WC.of_out hk')

/-! ## The steps that change a list -/

/-- The constructor, with CPU `k` apart from the others. -/
theorem JW.mkK {L L' : Lists n} (h : JW s L) (k : Fin n) (c' : Cpu) (g' : Store)
    (hchH : ∀ d, Chain (WSucc ({ g := g', cpu := upd s.cpu k c', ctx := s.ctx } : Sys n))
      (g' "whead" d) (L'.LH d))
    (hchDo : ∀ c, c ≠ k → Chain (WSucc ({ g := g', cpu := upd s.cpu k c', ctx := s.ctx } : Sys n))
      (droot (s.cpu c)) (L'.LD c))
    (hchDk : Chain (WSucc ({ g := g', cpu := upd s.cpu k c', ctx := s.ctx } : Sys n))
      (droot c') (L'.LD k))
    (hnodH : ∀ d, (L'.LH d).Nodup) (hnodD : ∀ c, (L'.LD c).Nodup)
    (hHH : ∀ d d' τ, τ ∈ L'.LH d → τ ∈ L'.LH d' → d = d')
    (hDD : ∀ c c' τ, τ ∈ L'.LD c → τ ∈ L'.LD c' → c = c')
    (hHD : ∀ d c τ, τ ∈ L'.LH d → τ ∉ L'.LD c)
    (hbnd : ∀ τ, L'.mem τ → τ ≤ 12)
    (hoth : ∀ c, c ≠ k → WC g' (s.cpu c)) (hk : WC g' c')
    (hl1 : ∀ τ, linking c' τ → ∀ c, c ≠ k → ¬ linking (s.cpu c) τ)
    (hlMk : ∀ τ, linking c' τ → L'.mem τ)
    (hlMo : ∀ c τ, c ≠ k → linking (s.cpu c) τ → L'.mem τ) :
    JW ({ g := g', cpu := upd s.cpu k c', ctx := s.ctx } : Sys n) L' := by
  refine ⟨hchH, fun c => ?_, hnodH, hnodD, hHH, hDD, hHD, hbnd, fun c => ?_,
    fun c c'' τ h1 h2 => ?_, fun c τ hc => ?_, h.ctx⟩
  · by_cases hck : c = k
    · subst hck; show Chain _ (droot (upd s.cpu c c' c)) _; simp only [upd_same]; exact hchDk
    · show Chain _ (droot (upd s.cpu k c' c)) _; simp only [upd_ne _ _ _ _ hck]; exact hchDo c hck
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hk
    · simp only [upd_ne _ _ _ _ hck]; exact hoth c hck
  · by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact hck.trans hck'.symm
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at h1 h2
      exact absurd h2 (hl1 τ h1 c'' hck')
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at h1 h2
      exact absurd h1 (hl1 τ h2 c hck)
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at h1 h2; exact h.lnk1 _ _ τ h1 h2
  · by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc; exact hlMk τ hc
    · simp only [upd_ne _ _ _ _ hck] at hc; exact hlMo c τ hck hc

/-- `wnext[t] = PENDING`: the push's first store, to a thread on no
list. -/
theorem JW.pendStep {L : Lists n} (h : JW s L) (hf : FreshW s L) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 77) : ∃ L', JW (step prog s k v) L' ∧ Lrel s k L L' ∧ L' = Lstep s k L := by
  obtain ⟨-, -, hnm⟩ := hf.2 k (Or.inl hp)
  step_simp hp prog_eq with [progL]
  refine ⟨L, ?_, by simp [Lrel, hp], by simp [Lstep, hp]⟩
  have hn : ∀ a, L.mem a → (s.g.set "wnext" ((s.cpu k).l "t") 65) "wnext" a = s.g "wnext" a := by
    intro a ha
    have hne : a ≠ (s.cpu k).l "t" := fun e => hnm (e ▸ ha)
    simp [Store.set_def, hne]
  have hl : ∀ a b, linkTo ({ pc := 77 + 1, id := (s.cpu k).id, l := (s.cpu k).l } : Cpu) a b ↔
      linkTo (s.cpu k) a b := by
    intro a b; simp [linkTo, linking, hp]
  refine JW.mkK h k _ _ (fun d => ?_) (fun c _ => ?_) ?_ h.nodH h.nodD h.HH h.DD h.HD h.bnd
    (fun c hck => ?_) ?_ (fun τ hc => ?_) (fun τ hc => ?_) (fun c τ _ hc => h.lnkM c τ hc)
  · exact chain_step (h.chH d) (fun a ha => hn a (Or.inl ⟨d, ha⟩)) (fun a _ b => hl a b)
  · exact chain_step (h.chD c) (fun a ha => hn a (Or.inr ⟨c, ha⟩)) (fun a _ b => hl a b)
  · exact chain_root (chain_step (h.chD k) (fun a ha => hn a (Or.inr ⟨k, ha⟩)) (fun a _ b => hl a b))
      (by simp [droot, hp])
  · have hc := h.cpu c
    have hwc : (90 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 132) → (s.cpu c).l "wc" ≠ (s.cpu k).l "t" :=
      fun hr e => hnm (e ▸ Or.inr ⟨c, h.wc_mem c hr⟩)
    refine ⟨fun hr => ?_, fun hr => ⟨?_, (hc.lnk hr).2⟩, hc.wcNZ, fun hr => ?_, fun hr => ?_, hc.dlt,
      fun hr => by simpa [Store.set_def] using hc.rz hr⟩
    · have := hc.pend hr
      by_cases e : (s.cpu c).l "t" = (s.cpu k).l "t" <;> simp [Store.set_def, e, this]
    · have := (hc.lnk hr).1
      by_cases e : (s.cpu c).l "t" = (s.cpu k).l "t" <;> simp [Store.set_def, e, this]
    · have := hwc (by omega); simpa [Store.set_def, this] using hc.wnR hr
    · have := hwc (by omega); simpa [Store.set_def, this] using hc.wnOK hr
  · refine ⟨fun _ => by simp [Store.set_def], fun hh => ?_, fun hh => ?_, fun hh => ?_, fun hh => ?_,
      fun _ => (h.cpu k).dlt (Or.inl hp), fun hh => ?_⟩ <;> simp at hh
  · simp [linking] at hc
  · simp [linking] at hc

/-- The push's exchange: `t` goes onto CPU `d`'s list, in front, its
successor the old head its pusher now holds. -/
theorem JW.xchgPushStep {L : Lists n} (h : JW s L) (hf : FreshW s L) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 78) : ∃ L', JW (step prog s k v) L' ∧ Lrel s k L L' ∧ L' = Lstep s k L := by
  obtain ⟨ht0, ht12, hnm⟩ := hf.2 k (Or.inr hp)
  have hpend := (h.cpu k).pend hp
  have hd4 := (h.cpu k).dlt (Or.inr hp)
  have hzc : ∀ c : Fin n, (s.g.set "whead" ((s.cpu k).l "d") ((s.cpu k).l "t")) "whead" ((s.cpu c).id + 8) =
      s.g "whead" ((s.cpu c).id + 8) := by
    intro c
    simp only [Store.set_def]
    split
    · rename_i hh; have := hh.2; omega
    · rfl
  have hhead : s.g "whead" ((s.cpu k).l "d") ≤ 12 := by
    rcases (h.chH ((s.cpu k).l "d")).head_cases with e | hm
    · rw [e]; exact Nat.zero_le _
    · exact h.bnd _ (Or.inl ⟨_, hm⟩)
  have hmem' : ∀ τ, (L.push ((s.cpu k).l "d") ((s.cpu k).l "t")).mem τ ↔
      (L.mem τ ∨ τ = (s.cpu k).l "t") := by
    intro τ; constructor
    · rintro (⟨d, hd⟩ | ⟨c, hc⟩)
      · by_cases e : d = (s.cpu k).l "d"
        · subst e; simp only [Lists.push, upd_same] at hd
          rcases List.mem_cons.1 hd with e | hd
          · exact Or.inr e
          · exact Or.inl (Or.inl ⟨_, hd⟩)
        · simp only [Lists.push, upd_ne _ _ _ _ e] at hd; exact Or.inl (Or.inl ⟨d, hd⟩)
      · exact Or.inl (Or.inr ⟨c, hc⟩)
    · rintro ((⟨d, hd⟩ | ⟨c, hc⟩) | e)
      · by_cases e : d = (s.cpu k).l "d"
        · subst e
          exact Or.inl ⟨(s.cpu k).l "d", by simp only [Lists.push, upd_same]; exact List.mem_cons_of_mem _ hd⟩
        · exact Or.inl ⟨d, by simp only [Lists.push, upd_ne _ _ _ _ e]; exact hd⟩
      · exact Or.inr ⟨c, hc⟩
      · exact Or.inl ⟨(s.cpu k).l "d", by simp only [Lists.push, upd_same]; rw [e]; exact List.mem_cons_self⟩
  step_simp hp prog_eq with [progL]
  refine ⟨L.push ((s.cpu k).l "d") ((s.cpu k).l "t"), ?_, by simp [Lrel, hp]; exact hmem', by simp [Lstep, hp]⟩
  have hn : ∀ a, (s.g.set "whead" ((s.cpu k).l "d") ((s.cpu k).l "t")) "wnext" a = s.g "wnext" a := by
    intro a; simp [Store.set_def]
  have hl : ∀ a, L.mem a → ∀ b,
      linkTo ({ pc := 78 + 1, id := (s.cpu k).id, l := upd (s.cpu k).l "wp" (s.g "whead" ((s.cpu k).l "d")) } : Cpu) a b ↔
      linkTo (s.cpu k) a b := by
    intro a ha b
    have hne : (s.cpu k).l "t" ≠ a := fun e => hnm (e ▸ ha)
    simp [linkTo, linking, hp, upd_apply, hne]
  refine JW.mkK h k _ _ (fun d => ?_) (fun c _ => ?_) ?_ (fun d => ?_) h.nodD
    (fun d d' τ hd hd' => ?_) h.DD (fun d c τ hd => ?_) (fun τ hm => ?_)
    (fun c _ => (h.cpu c).congr hn (Or.inl (hzc c))) ?_ (fun τ hc c hck hc' => ?_) (fun τ hc => ?_)
    (fun c τ _ hc => (hmem' τ).2 (Or.inl (h.lnkM c τ hc)))
  · by_cases e : d = (s.cpu k).l "d"
    · subst e
      have eh : (s.g.set "whead" ((s.cpu k).l "d") ((s.cpu k).l "t")) "whead" ((s.cpu k).l "d") =
          (s.cpu k).l "t" := by simp [Store.set_def]
      rw [eh]; simp only [Lists.push, upd_same]
      refine .cons ht0 (Or.inr ⟨(hn _).trans hpend, k, ?_⟩)
        (chain_step (h.chH _) (fun a _ => hn a) (fun a ha b => hl a (Or.inl ⟨_, ha⟩) b))
      simp [linkTo, linking, upd_apply]
    · have eh : (s.g.set "whead" ((s.cpu k).l "d") ((s.cpu k).l "t")) "whead" d = s.g "whead" d := by
        simp [Store.set_def, e]
      rw [eh]; simp only [Lists.push, upd_ne _ _ _ _ e]
      exact chain_step (h.chH d) (fun a _ => hn a) (fun a ha b => hl a (Or.inl ⟨_, ha⟩) b)
  · exact chain_step (h.chD c) (fun a _ => hn a) (fun a ha b => hl a (Or.inr ⟨_, ha⟩) b)
  · exact chain_root (chain_step (h.chD k) (fun a _ => hn a) (fun a ha b => hl a (Or.inr ⟨_, ha⟩) b))
      (by simp [droot, hp])
  · by_cases e : d = (s.cpu k).l "d"
    · subst e; simp only [Lists.push, upd_same]
      exact List.nodup_cons.2 ⟨fun hm => hnm (Or.inl ⟨_, hm⟩), h.nodH _⟩
    · simp only [Lists.push, upd_ne _ _ _ _ e]; exact h.nodH d
  · have key : ∀ {d}, τ ∈ (L.push ((s.cpu k).l "d") ((s.cpu k).l "t")).LH d →
        (τ = (s.cpu k).l "t" ∧ d = (s.cpu k).l "d") ∨ τ ∈ L.LH d := by
      intro d hx
      by_cases e : d = (s.cpu k).l "d"
      · subst e; simp only [Lists.push, upd_same] at hx
        rcases List.mem_cons.1 hx with e | hx
        · exact Or.inl ⟨e, rfl⟩
        · exact Or.inr hx
      · simp only [Lists.push, upd_ne _ _ _ _ e] at hx; exact Or.inr hx
    rcases key hd with ⟨e1, e2⟩ | h1 <;> rcases key hd' with ⟨e1', e2'⟩ | h1'
    · rw [e2, e2']
    · exact absurd (Or.inl ⟨_, e1 ▸ h1'⟩) hnm
    · exact absurd (Or.inl ⟨_, e1' ▸ h1⟩) hnm
    · exact h.HH d d' τ h1 h1'
  · by_cases e : d = (s.cpu k).l "d"
    · subst e; simp only [Lists.push, upd_same] at hd
      rcases List.mem_cons.1 hd with e | hd
      · exact fun hc => hnm (e ▸ Or.inr ⟨c, hc⟩)
      · exact h.HD _ c τ hd
    · simp only [Lists.push, upd_ne _ _ _ _ e] at hd; exact h.HD d c τ hd
  · rcases (hmem' τ).1 hm with hm | e
    · exact h.bnd τ hm
    · rw [e]; exact ht12
  · refine ⟨fun hh => by simp at hh, fun _ => ⟨by rw [hn]; simpa [upd_apply] using hpend, by simpa [upd_apply] using hhead⟩,
      fun hh => by simp at hh, fun hh => by simp at hh, fun hh => by simp at hh,
      fun hh => by simp at hh, fun hh => by simp at hh⟩
  · have e : τ = (s.cpu k).l "t" := by simp [linking, upd_apply] at hc; exact hc.symm
    exact hnm (e ▸ h.lnkM c τ hc')
  · have e : τ = (s.cpu k).l "t" := by simp [linking, upd_apply] at hc; exact hc.symm
    exact (hmem' τ).2 (Or.inr e)

/-- The successor relation across the push's link store: the thread's
successor was what its pusher held, and is now what its link says. -/
theorem JW.succ_link {L : Lists n} (h : JW s L) (k : Fin n) (hp : (s.cpu k).pc = 79) (c' : Cpu)
    (hc' : c'.pc ≠ 79) (ctx' : Nat → Ctxt) (a b : Nat) :
    WSucc ({ g := s.g.set "wnext" ((s.cpu k).l "t") ((s.cpu k).l "wp"), cpu := upd s.cpu k c',
             ctx := ctx' } : Sys n) a b ↔ WSucc s a b := by
  obtain ⟨hlk, hwp⟩ := (h.cpu k).lnk hp
  have hkl : linking (s.cpu k) ((s.cpu k).l "t") := ⟨rfl, hp⟩
  have hnl : ∀ τ b, ¬ linkTo c' τ b := fun τ b hl => hc' hl.1.2
  by_cases e : a = (s.cpu k).l "t"
  · subst e
    constructor
    · rintro (⟨_, e2⟩ | ⟨e2, _⟩)
      · have e3 : (s.cpu k).l "wp" = b := by simpa [Store.set_def] using e2
        exact Or.inr ⟨hlk, k, hkl, e3⟩
      · have e3 : (s.cpu k).l "wp" = PENDING := by simpa [Store.set_def] using e2
        unfold PENDING at e3; omega
    · rintro (⟨hne, _⟩ | ⟨_, c, hc, e2⟩)
      · exact absurd hlk hne
      · have := h.lnk1 c k _ hc hkl
        subst this
        refine Or.inl ⟨?_, ?_⟩
        · have e3 : (s.g.set "wnext" ((s.cpu c).l "t") ((s.cpu c).l "wp")) "wnext" ((s.cpu c).l "t") =
              (s.cpu c).l "wp" := by simp [Store.set_def]
          show (s.g.set "wnext" ((s.cpu c).l "t") ((s.cpu c).l "wp")) "wnext" ((s.cpu c).l "t") ≠ PENDING
          rw [e3]; unfold PENDING; omega
        · show (s.g.set "wnext" ((s.cpu c).l "t") ((s.cpu c).l "wp")) "wnext" ((s.cpu c).l "t") = b
          simp [Store.set_def]; exact e2
  · refine WSucc_congr a (by simp [Store.set_def, e]) (fun b => ?_) b
    constructor
    · intro hl; exact absurd hl (hnl a b)
    · intro hl; exact absurd (hl.1.1) (fun e' => e e'.symm)

/-- `wnext[t] = wp`: the push's link store. -/
theorem JW.linkStep {L : Lists n} (h : JW s L) (hf : FreshW s L) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 79) : ∃ L', JW (step prog s k v) L' ∧ Lrel s k L L' ∧ L' = Lstep s k L := by
  obtain ⟨hlk, hwp⟩ := (h.cpu k).lnk hp
  have hkl : linking (s.cpu k) ((s.cpu k).l "t") := ⟨rfl, hp⟩
  have htm := h.lnkM k _ hkl
  step_simp hp prog_eq with [progL]
  refine ⟨L, ?_, by simp [Lrel, hp], by simp [Lstep, hp]⟩
  refine JW.mkK h k _ _ (fun d => ?_) (fun c _ => ?_) ?_ h.nodH h.nodD h.HH h.DD h.HD h.bnd
    (fun c hck => ?_) (WC.of_out (by simp [wreg])) (fun τ hc => ?_) (fun τ hc => ?_)
    (fun c τ _ hc => h.lnkM c τ hc)
  · have eh : (s.g.set "wnext" ((s.cpu k).l "t") ((s.cpu k).l "wp")) "whead" d = s.g "whead" d := by
      simp [Store.set_def]
    rw [eh]
    exact (h.chH d).congr_on (fun a _ b => (h.succ_link k hp _ (by simp) _ a b).symm)
  · exact (h.chD c).congr_on (fun a _ b => (h.succ_link k hp _ (by simp) _ a b).symm)
  · exact chain_root ((h.chD k).congr_on (fun a _ b => (h.succ_link k hp _ (by simp) _ a b).symm))
      (by simp [droot, hp])
  · have hc := h.cpu c
    refine ⟨fun hr => ?_, fun hr => ?_, hc.wcNZ, fun hr => ?_, fun hr => ?_, hc.dlt,
      fun hr => by simpa [Store.set_def] using hc.rz hr⟩
    · have hne : (s.cpu c).l "t" ≠ (s.cpu k).l "t" := fun e => (hf.2 c (Or.inr hr)).2.2 (e ▸ htm)
      simpa [Store.set_def, hne] using hc.pend hr
    · have hne : (s.cpu c).l "t" ≠ (s.cpu k).l "t" := fun e => hck (h.lnk1 c k _ ⟨e, hr⟩ hkl)
      simpa [Store.set_def, hne] using hc.lnk hr
    · by_cases e : (s.cpu c).l "wc" = (s.cpu k).l "t"
      · left
        rcases hc.wnR hr with h1 | h1
        · exact h1
        · rw [e, hlk] at h1; exact h1.symm
      · simpa [Store.set_def, e] using hc.wnR hr
    · have hne : (s.cpu c).l "wc" ≠ (s.cpu k).l "t" := fun e => by
        have := hc.wnOK hr
        rw [e, hlk] at this
        exact this.1 this.2.symm
      simpa [Store.set_def, hne] using hc.wnOK hr
  · simp [linking] at hc
  · simp [linking] at hc

/-- The push's destination chosen (76): a CPU's list. -/
theorem JW.destStep {L : Lists n} (h : JW s L) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 76) : ∃ L', JW (step prog s k v) L' ∧ Lrel s k L L' ∧ L' = Lstep s k L := by
  step_simp hp prog_eq with [progL]
  refine ⟨L, ?_, by simp [Lrel, hp], by simp [Lstep, hp]⟩
  refine JW.local h k _ _ _ (fun _ => rfl) (fun _ => rfl) h.ctx (by simp [droot, hp])
    (fun a b => by simp [linkTo, linking, hp]) ?_
  refine ⟨fun hh => by simp at hh, fun hh => by simp at hh, fun hh => by simp at hh,
    fun hh => by simp at hh, fun hh => by simp at hh, fun _ => ?_, fun hh => by simp at hh⟩
  by_cases hv : v < 4 <;> simp [upd_apply, hv]

/-- The remainder's exchange: what the last pass left becomes the
CPU's private chain, and its remainder's word is empty. -/
theorem JW.takeRestStep {L : Lists n} (h : JW s L) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 83) : ∃ L', JW (step prog s k v) L' ∧ Lrel s k L L' ∧ L' = Lstep s k L := by
  have hLD0 : L.LD k = [] := by
    have := h.chD k
    rw [show droot (s.cpu k) = 0 from by simp [droot, hp]] at this
    exact this.zero
  have hmem' : ∀ τ, (L.take k ((s.cpu k).id + 8)).mem τ ↔ L.mem τ := by
    intro τ; constructor
    · rintro (⟨d, hd⟩ | ⟨c, hc⟩)
      · by_cases e : d = ((s.cpu k).id + 8)
        · subst e; simp [Lists.take] at hd
        · simp only [Lists.take, upd_ne _ _ _ _ e] at hd; exact Or.inl ⟨d, hd⟩
      · by_cases e : c = k
        · subst e; simp only [Lists.take, upd_same] at hc; exact Or.inl ⟨_, hc⟩
        · simp only [Lists.take, upd_ne _ _ _ _ e] at hc; exact Or.inr ⟨c, hc⟩
    · rintro (⟨d, hd⟩ | ⟨c, hc⟩)
      · by_cases e : d = ((s.cpu k).id + 8)
        · subst e; exact Or.inr ⟨k, by simp only [Lists.take, upd_same]; exact hd⟩
        · exact Or.inl ⟨d, by simp only [Lists.take, upd_ne _ _ _ _ e]; exact hd⟩
      · have e : c ≠ k := fun e => by rw [e, hLD0] at hc; simp at hc
        exact Or.inr ⟨c, by simp only [Lists.take, upd_ne _ _ _ _ e]; exact hc⟩
  step_simp hp prog_eq with [progL]
  refine ⟨L.take k ((s.cpu k).id + 8), ?_, by simp [Lrel, hp]; exact hmem', by simp [Lstep, hp]⟩
  have hn : ∀ a, (s.g.set "whead" ((s.cpu k).id + 8) 0) "wnext" a = s.g "wnext" a := by
    intro a; simp [Store.set_def]
  have hl : ∀ a b,
      linkTo ({ pc := 83 + 1, id := (s.cpu k).id, l := upd (s.cpu k).l "wr" (s.g "whead" ((s.cpu k).id + 8)) } : Cpu) a b ↔
      linkTo (s.cpu k) a b := by
    intro a b; simp [linkTo, linking, hp]
  refine JW.mkK h k _ _ (fun d => ?_) (fun c hck => ?_) ?_ (fun d => ?_) (fun c => ?_)
    (fun d d' τ hd hd' => ?_) (fun c c' τ hc hc' => ?_) (fun d c τ hd => ?_)
    (fun τ hm => h.bnd τ ((hmem' τ).1 hm))
    (fun c _ => (h.cpu c).congr hn (by simp only [Store.set_def]; split <;> simp)) ?_
    (fun τ hc => ?_) (fun τ hc => ?_) (fun c τ _ hc => (hmem' τ).2 (h.lnkM c τ hc))
  · by_cases e : d = ((s.cpu k).id + 8)
    · subst e
      have eh : (s.g.set "whead" ((s.cpu k).id + 8) 0) "whead" ((s.cpu k).id + 8) = 0 := by simp [Store.set_def]
      rw [eh]; simp only [Lists.take, upd_same]; exact .nil
    · have eh : (s.g.set "whead" ((s.cpu k).id + 8) 0) "whead" d = s.g "whead" d := by
        simp [Store.set_def, e]
      rw [eh]; simp only [Lists.take, upd_ne _ _ _ _ e]
      exact chain_step (h.chH d) (fun a _ => hn a) (fun a _ b => hl a b)
  · simp only [Lists.take, upd_ne _ _ _ _ hck]
    exact chain_step (h.chD c) (fun a _ => hn a) (fun a _ b => hl a b)
  · simp only [Lists.take, upd_same]
    exact chain_root (chain_step (h.chH _) (fun a _ => hn a) (fun a _ b => hl a b))
      (by simp [droot, upd_apply])
  · by_cases e : d = ((s.cpu k).id + 8)
    · subst e; simp [Lists.take]
    · simp only [Lists.take, upd_ne _ _ _ _ e]; exact h.nodH d
  · by_cases e : c = k
    · subst e; simp only [Lists.take, upd_same]; exact h.nodH _
    · simp only [Lists.take, upd_ne _ _ _ _ e]; exact h.nodD c
  · by_cases e : d = ((s.cpu k).id + 8)
    · subst e; simp [Lists.take] at hd
    · by_cases e' : d' = ((s.cpu k).id + 8)
      · subst e'; simp [Lists.take] at hd'
      · simp only [Lists.take, upd_ne _ _ _ _ e] at hd
        simp only [Lists.take, upd_ne _ _ _ _ e'] at hd'
        exact h.HH d d' τ hd hd'
  · by_cases e : c = k <;> by_cases e' : c' = k
    · rw [e, e']
    · subst e
      simp only [Lists.take, upd_same] at hc; simp only [Lists.take, upd_ne _ _ _ _ e'] at hc'
      exact absurd hc' (h.HD _ c' τ hc)
    · subst e'
      simp only [Lists.take, upd_same] at hc'; simp only [Lists.take, upd_ne _ _ _ _ e] at hc
      exact absurd hc (h.HD _ c τ hc')
    · simp only [Lists.take, upd_ne _ _ _ _ e] at hc
      simp only [Lists.take, upd_ne _ _ _ _ e'] at hc'
      exact h.DD c c' τ hc hc'
  · by_cases e : d = ((s.cpu k).id + 8)
    · subst e; simp [Lists.take] at hd
    · simp only [Lists.take, upd_ne _ _ _ _ e] at hd
      by_cases e' : c = k
      · subst e'; simp only [Lists.take, upd_same]
        exact fun hm => e (h.HH d _ τ hd hm)
      · simp only [Lists.take, upd_ne _ _ _ _ e']; exact h.HD d c τ hd
  · exact ⟨fun hh => by simp at hh, fun hh => by simp at hh, fun hh => by simp at hh,
      fun hh => by simp at hh, fun hh => by simp at hh, fun hh => by simp at hh, fun _ => by simp [Store.set_def]⟩
  · simp [linking] at hc
  · simp [linking] at hc

/-- The list's exchange, when no remainder was found: the CPU's whole
list becomes its private chain. -/
theorem JW.xchgDrainStep {L : Lists n} (h : JW s L) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 85) : ∃ L', JW (step prog s k v) L' ∧ Lrel s k L L' ∧ L' = Lstep s k L := by
  have hLD0 : L.LD k = [] := by
    have := h.chD k
    rw [show droot (s.cpu k) = 0 from by simp [droot, hp]] at this
    exact this.zero
  have hmem' : ∀ τ, (L.take k (s.cpu k).id).mem τ ↔ L.mem τ := by
    intro τ; constructor
    · rintro (⟨d, hd⟩ | ⟨c, hc⟩)
      · by_cases e : d = (s.cpu k).id
        · subst e; simp [Lists.take] at hd
        · simp only [Lists.take, upd_ne _ _ _ _ e] at hd; exact Or.inl ⟨d, hd⟩
      · by_cases e : c = k
        · subst e; simp only [Lists.take, upd_same] at hc; exact Or.inl ⟨_, hc⟩
        · simp only [Lists.take, upd_ne _ _ _ _ e] at hc; exact Or.inr ⟨c, hc⟩
    · rintro (⟨d, hd⟩ | ⟨c, hc⟩)
      · by_cases e : d = (s.cpu k).id
        · subst e; exact Or.inr ⟨k, by simp only [Lists.take, upd_same]; exact hd⟩
        · exact Or.inl ⟨d, by simp only [Lists.take, upd_ne _ _ _ _ e]; exact hd⟩
      · have e : c ≠ k := fun e => by rw [e, hLD0] at hc; simp at hc
        exact Or.inr ⟨c, by simp only [Lists.take, upd_ne _ _ _ _ e]; exact hc⟩
  step_simp hp prog_eq with [progL]
  refine ⟨L.take k (s.cpu k).id, ?_, by simp [Lrel, hp]; exact hmem', by simp [Lstep, hp]⟩
  have hn : ∀ a, (s.g.set "whead" (s.cpu k).id 0) "wnext" a = s.g "wnext" a := by
    intro a; simp [Store.set_def]
  have hl : ∀ a b,
      linkTo ({ pc := 85 + 1, id := (s.cpu k).id, l := upd (s.cpu k).l "wc" (s.g "whead" (s.cpu k).id) } : Cpu) a b ↔
      linkTo (s.cpu k) a b := by
    intro a b; simp [linkTo, linking, hp]
  refine JW.mkK h k _ _ (fun d => ?_) (fun c hck => ?_) ?_ (fun d => ?_) (fun c => ?_)
    (fun d d' τ hd hd' => ?_) (fun c c' τ hc hc' => ?_) (fun d c τ hd => ?_)
    (fun τ hm => h.bnd τ ((hmem' τ).1 hm))
    (fun c _ => (h.cpu c).congr hn (by simp only [Store.set_def]; split <;> simp)) ?_
    (fun τ hc => ?_) (fun τ hc => ?_) (fun c τ _ hc => (hmem' τ).2 (h.lnkM c τ hc))
  · by_cases e : d = (s.cpu k).id
    · subst e
      have eh : (s.g.set "whead" (s.cpu k).id 0) "whead" (s.cpu k).id = 0 := by simp [Store.set_def]
      rw [eh]; simp only [Lists.take, upd_same]; exact .nil
    · have eh : (s.g.set "whead" (s.cpu k).id 0) "whead" d = s.g "whead" d := by
        simp [Store.set_def, e]
      rw [eh]; simp only [Lists.take, upd_ne _ _ _ _ e]
      exact chain_step (h.chH d) (fun a _ => hn a) (fun a _ b => hl a b)
  · simp only [Lists.take, upd_ne _ _ _ _ hck]
    exact chain_step (h.chD c) (fun a _ => hn a) (fun a _ b => hl a b)
  · simp only [Lists.take, upd_same]
    exact chain_root (chain_step (h.chH _) (fun a _ => hn a) (fun a _ b => hl a b))
      (by simp [droot, upd_apply])
  · by_cases e : d = (s.cpu k).id
    · subst e; simp [Lists.take]
    · simp only [Lists.take, upd_ne _ _ _ _ e]; exact h.nodH d
  · by_cases e : c = k
    · subst e; simp only [Lists.take, upd_same]; exact h.nodH _
    · simp only [Lists.take, upd_ne _ _ _ _ e]; exact h.nodD c
  · by_cases e : d = (s.cpu k).id
    · subst e; simp [Lists.take] at hd
    · by_cases e' : d' = (s.cpu k).id
      · subst e'; simp [Lists.take] at hd'
      · simp only [Lists.take, upd_ne _ _ _ _ e] at hd
        simp only [Lists.take, upd_ne _ _ _ _ e'] at hd'
        exact h.HH d d' τ hd hd'
  · by_cases e : c = k <;> by_cases e' : c' = k
    · rw [e, e']
    · subst e
      simp only [Lists.take, upd_same] at hc; simp only [Lists.take, upd_ne _ _ _ _ e'] at hc'
      exact absurd hc' (h.HD _ c' τ hc)
    · subst e'
      simp only [Lists.take, upd_same] at hc'; simp only [Lists.take, upd_ne _ _ _ _ e] at hc
      exact absurd hc (h.HD _ c τ hc')
    · simp only [Lists.take, upd_ne _ _ _ _ e] at hc
      simp only [Lists.take, upd_ne _ _ _ _ e'] at hc'
      exact h.DD c c' τ hc hc'
  · by_cases e : d = (s.cpu k).id
    · subst e; simp [Lists.take] at hd
    · simp only [Lists.take, upd_ne _ _ _ _ e] at hd
      by_cases e' : c = k
      · subst e'; simp only [Lists.take, upd_same]
        exact fun hm => e (h.HH d _ τ hd hm)
      · simp only [Lists.take, upd_ne _ _ _ _ e']; exact h.HD d c τ hd
  · exact ⟨fun hh => by simp at hh, fun hh => by simp at hh, fun hh => by simp at hh,
      fun hh => by simp at hh, fun hh => by simp at hh, fun hh => by simp at hh, fun _ => by simpa [Store.set_def] using (h.cpu k).rz (by omega)⟩
  · simp [linking] at hc
  · simp [linking] at hc

/-- The remainder's store: what is left of the CPU's private chain
becomes the list at its remainder's word, which was empty. -/
theorem JW.leaveStep {L : Lists n} (h : JW s L) (hf : FreshW s L) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 138) : ∃ L', JW (step prog s k v) L' ∧ Lrel s k L L' ∧ L' = Lstep s k L := by
  have hz := (h.cpu k).rz (by omega)
  have hH0 : L.LH ((s.cpu k).id + 8) = [] := by
    have := h.chH ((s.cpu k).id + 8)
    rw [hz] at this
    exact this.zero
  have hr : droot (s.cpu k) = (s.cpu k).l "wc" := by simp [droot, hp]
  have hmem' : ∀ τ, (L.leave k ((s.cpu k).id + 8)).mem τ ↔ L.mem τ := by
    intro τ; constructor
    · rintro (⟨d, hd⟩ | ⟨c, hc⟩)
      · by_cases e : d = (s.cpu k).id + 8
        · subst e; simp only [Lists.leave, upd_same] at hd; exact Or.inr ⟨k, hd⟩
        · simp only [Lists.leave, upd_ne _ _ _ _ e] at hd; exact Or.inl ⟨d, hd⟩
      · by_cases e : c = k
        · subst e; simp [Lists.leave] at hc
        · simp only [Lists.leave, upd_ne _ _ _ _ e] at hc; exact Or.inr ⟨c, hc⟩
    · rintro (⟨d, hd⟩ | ⟨c, hc⟩)
      · have e : d ≠ (s.cpu k).id + 8 := fun e => by rw [e, hH0] at hd; simp at hd
        exact Or.inl ⟨d, by simp only [Lists.leave, upd_ne _ _ _ _ e]; exact hd⟩
      · by_cases e : c = k
        · subst e; exact Or.inl ⟨(s.cpu c).id + 8, by simp only [Lists.leave, upd_same]; exact hc⟩
        · exact Or.inr ⟨c, by simp only [Lists.leave, upd_ne _ _ _ _ e]; exact hc⟩
  have hzc : ∀ c : Fin n, c ≠ k →
      (s.g.set "whead" ((s.cpu k).id + 8) ((s.cpu k).l "wc")) "whead" ((s.cpu c).id + 8) =
        s.g "whead" ((s.cpu c).id + 8) := by
    intro c hck
    have h1 := hf.1 c; have h2 := hf.1 k
    have h3 : c.val ≠ k.val := fun e => hck (Fin.ext e)
    simp only [Store.set_def]
    split
    · rename_i hh; have := hh.2; omega
    · rfl
  step_simp hp prog_eq with [progL]
  refine ⟨L.leave k ((s.cpu k).id + 8), ?_, by simp [Lrel, hp]; exact hmem', by simp [Lstep, hp]⟩
  have hn : ∀ a, (s.g.set "whead" ((s.cpu k).id + 8) ((s.cpu k).l "wc")) "wnext" a = s.g "wnext" a := by
    intro a; simp [Store.set_def]
  have hl : ∀ a b,
      linkTo ({ pc := 138 + 1, id := (s.cpu k).id, l := upd (s.cpu k).l "_" (s.g "whead" ((s.cpu k).id + 8)) } : Cpu) a b ↔
      linkTo (s.cpu k) a b := by
    intro a b; simp [linkTo, linking, hp]
  refine JW.mkK h k _ _ (fun d => ?_) (fun c hck => ?_) ?_ (fun d => ?_) (fun c => ?_)
    (fun d d' τ hd hd' => ?_) (fun c c' τ hc hc' => ?_) (fun d c τ hd => ?_)
    (fun τ hm => h.bnd τ ((hmem' τ).1 hm)) (fun c hck => (h.cpu c).congr hn (Or.inl (hzc c hck))) ?_
    (fun τ hc => ?_) (fun τ hc => ?_) (fun c τ _ hc => (hmem' τ).2 (h.lnkM c τ hc))
  · by_cases e : d = (s.cpu k).id + 8
    · subst e
      have eh : (s.g.set "whead" ((s.cpu k).id + 8) ((s.cpu k).l "wc")) "whead" ((s.cpu k).id + 8) =
          (s.cpu k).l "wc" := by simp [Store.set_def]
      rw [eh]; simp only [Lists.leave, upd_same]
      have hd := h.chD k
      rw [hr] at hd
      exact chain_step hd (fun a _ => hn a) (fun a _ b => hl a b)
    · have eh : (s.g.set "whead" ((s.cpu k).id + 8) ((s.cpu k).l "wc")) "whead" d = s.g "whead" d := by
        simp [Store.set_def, e]
      rw [eh]; simp only [Lists.leave, upd_ne _ _ _ _ e]
      exact chain_step (h.chH d) (fun a _ => hn a) (fun a _ b => hl a b)
  · simp only [Lists.leave, upd_ne _ _ _ _ hck]
    exact chain_step (h.chD c) (fun a _ => hn a) (fun a _ b => hl a b)
  · simp only [Lists.leave, upd_same]
    exact chain_root .nil (by simp [droot])
  · by_cases e : d = (s.cpu k).id + 8
    · subst e; simp only [Lists.leave, upd_same]; exact h.nodD k
    · simp only [Lists.leave, upd_ne _ _ _ _ e]; exact h.nodH d
  · by_cases e : c = k
    · subst e; simp [Lists.leave]
    · simp only [Lists.leave, upd_ne _ _ _ _ e]; exact h.nodD c
  · by_cases e : d = (s.cpu k).id + 8 <;> by_cases e' : d' = (s.cpu k).id + 8
    · rw [e, e']
    · subst e
      simp only [Lists.leave, upd_same] at hd; simp only [Lists.leave, upd_ne _ _ _ _ e'] at hd'
      exact absurd hd (h.HD d' k τ hd')
    · subst e'
      simp only [Lists.leave, upd_same] at hd'; simp only [Lists.leave, upd_ne _ _ _ _ e] at hd
      exact absurd hd' (h.HD d k τ hd)
    · simp only [Lists.leave, upd_ne _ _ _ _ e] at hd
      simp only [Lists.leave, upd_ne _ _ _ _ e'] at hd'
      exact h.HH d d' τ hd hd'
  · by_cases e : c = k
    · subst e; simp [Lists.leave] at hc
    · by_cases e' : c' = k
      · subst e'; simp [Lists.leave] at hc'
      · simp only [Lists.leave, upd_ne _ _ _ _ e] at hc
        simp only [Lists.leave, upd_ne _ _ _ _ e'] at hc'
        exact h.DD c c' τ hc hc'
  · by_cases e' : c = k
    · subst e'; simp [Lists.leave]
    · simp only [Lists.leave, upd_ne _ _ _ _ e']
      by_cases e : d = (s.cpu k).id + 8
      · subst e; simp only [Lists.leave, upd_same] at hd
        exact fun hm => e' (h.DD c k τ hm hd)
      · simp only [Lists.leave, upd_ne _ _ _ _ e] at hd; exact h.HD d c τ hd
  · constructor <;> intro hh <;> simp at hh
  · simp [linking] at hc
  · simp [linking] at hc

/-- The drain leaves a thread behind: at its enqueue's state store the
chain's root moves to the next thread. -/
theorem JW.advanceStep {L : Lists n} (h : JW s L) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 132) : ∃ L', JW (step prog s k v) L' ∧ Lrel s k L L' ∧ L' = Lstep s k L := by
  obtain ⟨hwn, hnx⟩ := (h.cpu k).wnOK (by omega)
  have hwc0 := (h.cpu k).wcNZ (by omega)
  have hr : droot (s.cpu k) = (s.cpu k).l "wc" := by simp [droot, hp]
  have hd := h.chD k
  rw [hr] at hd
  obtain ⟨h', M, hLk, hs, hd'⟩ := hd.uncons hwc0
  have hh' : h' = (s.cpu k).l "wn" := h.succ_fun hs (Or.inl ⟨by rw [hnx]; exact hwn, hnx⟩)
  subst hh'
  have hnd := h.nodD k
  rw [hLk] at hnd
  have hcM : (s.cpu k).l "wc" ∉ M := (List.nodup_cons.1 hnd).1
  have memD : ∀ {c τ}, τ ∈ (L.drop k).LD c → τ ∈ L.LD c := by
    intro c τ hc
    by_cases e : c = k
    · subst e; simp only [Lists.drop, upd_same] at hc; exact List.mem_of_mem_tail hc
    · simp only [Lists.drop, upd_ne _ _ _ _ e] at hc; exact hc
  have hmem' : ∀ τ, (L.drop k).mem τ ↔ (L.mem τ ∧ τ ≠ (s.cpu k).l "wc") := by
    intro τ; constructor
    · rintro (⟨d, hd⟩ | ⟨c, hc⟩)
      · exact ⟨Or.inl ⟨d, hd⟩, fun e => h.HD d k τ hd (by rw [hLk, e]; exact List.mem_cons_self)⟩
      · by_cases e : c = k
        · subst e; simp only [Lists.drop, upd_same, hLk, List.tail_cons] at hc
          exact ⟨Or.inr ⟨c, by rw [hLk]; exact List.mem_cons_of_mem _ hc⟩, fun e => hcM (e ▸ hc)⟩
        · simp only [Lists.drop, upd_ne _ _ _ _ e] at hc
          exact ⟨Or.inr ⟨c, hc⟩,
            fun e2 => e (h.DD c k τ hc (by rw [hLk, e2]; exact List.mem_cons_self))⟩
    · rintro ⟨(⟨d, hd⟩ | ⟨c, hc⟩), hne⟩
      · exact Or.inl ⟨d, hd⟩
      · by_cases e : c = k
        · subst e; rw [hLk] at hc
          rcases List.mem_cons.1 hc with e2 | hc
          · exact absurd e2 hne
          · exact Or.inr ⟨c, by simp only [Lists.drop, upd_same, hLk, List.tail_cons]; exact hc⟩
        · exact Or.inr ⟨c, by simp only [Lists.drop, upd_ne _ _ _ _ e]; exact hc⟩
  step_simp hp prog_eq with [progL]
  refine ⟨L.drop k, ?_, by simp [Lrel, hp]; exact hmem', by simp [Lstep, hp]⟩
  have hn : ∀ a, (s.g.set "state" ((s.cpu k).l "et") 2) "wnext" a = s.g "wnext" a := by
    intro a; simp [Store.set_def]
  have hl : ∀ a b, linkTo ({ pc := 132 + 1, id := (s.cpu k).id, l := (s.cpu k).l } : Cpu) a b ↔
      linkTo (s.cpu k) a b := by
    intro a b; simp [linkTo, linking, hp]
  refine JW.mkK h k _ _ (fun d => ?_) (fun c hck => ?_) ?_ h.nodH (fun c => ?_) h.HH
    (fun c c' τ hc hc' => h.DD c c' τ (memD hc) (memD hc')) (fun d c τ hd hc => h.HD d c τ hd (memD hc))
    (fun τ hm => h.bnd τ ((hmem' τ).1 hm).1)
    (fun c _ => (h.cpu c).congr hn (Or.inl (by simp [Store.set_def]))) ?_
    (fun τ hc => ?_) (fun τ hc => ?_) (fun c τ hck hc => ?_)
  · have eh : (s.g.set "state" ((s.cpu k).l "et") 2) "whead" d = s.g "whead" d := by
      simp [Store.set_def]
    rw [eh]
    exact chain_step (h.chH d) (fun a _ => hn a) (fun a _ b => hl a b)
  · simp only [Lists.drop, upd_ne _ _ _ _ hck]
    exact chain_step (h.chD c) (fun a _ => hn a) (fun a _ b => hl a b)
  · simp only [Lists.drop, upd_same, hLk, List.tail_cons]
    exact chain_root (chain_step hd' (fun a _ => hn a) (fun a _ b => hl a b)) (by simp [droot])
  · by_cases e : c = k
    · subst e; simp only [Lists.drop, upd_same, hLk, List.tail_cons]; exact (List.nodup_cons.1 hnd).2
    · simp only [Lists.drop, upd_ne _ _ _ _ e]; exact h.nodD c
  · exact ⟨fun hh => by simp at hh, fun hh => by simp at hh, fun hh => by simp at hh,
      fun hh => by simp at hh, fun hh => by simp at hh, fun hh => by simp at hh,
      fun _ => by simpa [Store.set_def] using (h.cpu k).rz (by omega)⟩
  · simp [linking] at hc
  · simp [linking] at hc
  · refine (hmem' τ).2 ⟨h.lnkM c τ hc, fun e => ?_⟩
    have := ((h.cpu c).lnk hc.2).1
    rw [hc.1, e, hnx] at this
    exact hwn this

/-! ## The other steps -/

set_option hygiene false in
/-- `k`'s own clauses after a step, from its clauses before. -/
macro "w2c_k " hp:ident : tactic =>
  `(tactic| (have hq := h.cpu k
             cases hq
             constructor <;> intro hh <;>
               simp only [$hp:ident, upd_apply, Store.set_def, PENDING] at * <;>
               simp_all <;> omega))

set_option hygiene false in
macro "w2_rest " hp:ident : tactic =>
  `(tactic| (refine ⟨L, ?_, by simp [Lrel, $hp:ident], by simp [Lstep, $hp:ident]⟩
             refine JW.local h k _ _ _ (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
               h.ctx ?_ ?_ ?_
             · (simp [droot, $hp:ident, upd_apply]) <;> omega
             · intro a b; simp [linkTo, linking, $hp:ident, upd_apply]
             · w2c_k $hp))

set_option hygiene false in
/-- A step of the drain that writes no list word. -/
macro "w2_local " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [progL]
             w2_rest $hp))

set_option hygiene false in
macro "w2_branch2 " hp:ident hc:ident hb:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [progL]
             simp only [$hc:ident, $hb:ident, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
                        decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
                        decide_true, decide_false, bne_self_eq_false, Bool.false_eq_true,
                        Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
                        Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or]
             w2_rest $hp))

set_option hygiene false in
macro "w2_branch " hp:ident hc:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [progL]
             simp only [$hc:ident, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
                        decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
                        decide_true, decide_false, bne_self_eq_false, Bool.false_eq_true]
             w2_rest $hp))

set_option maxHeartbeats 4000000 in
/-- The drain: its walk, and its enqueue of each thread. -/
theorem JW_step_D {L : Lists n} (h : JW s L) (hf : FreshW s L) (k : Fin n) (v : Nat)
    (hr : 84 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 138) :
    ∃ L', JW (step prog s k v) L' ∧ Lrel s k L L' ∧ L' = Lstep s k L := by
  pc_cases (s.cpu k).pc : 84 .. 139 with hp
  · omega
  · by_cases hc : (s.cpu k).l "wr" = 0   -- 84
    · w2_branch hp hc
    · w2_branch hp hc
  · exact h.xchgDrainStep k v hp   -- 85
  · w2_local hp   -- 86
  · w2_local hp   -- 87
  · w2_local hp   -- 88
  · by_cases hc : (s.cpu k).l "wc" = 0   -- 89
    · w2_branch hp hc
    · by_cases hb : (s.cpu k).l "wi" < 2
      · w2_branch2 hp hc hb
      · w2_branch2 hp hc hb
  · w2_local hp   -- 90
  · by_cases hc : (s.cpu k).l "wn" = 65   -- 91
    · w2_branch hp hc
    · w2_branch hp hc
  · w2_local hp   -- 92
  · w2_local hp   -- 93
  · w2_local hp   -- 94
  · w2_local hp   -- 95
  · by_cases hc : (s.cpu k).l "pin" = 1   -- 96
    · w2_branch hp hc
    · w2_branch hp hc
  · w2_local hp   -- 97
  · w2_local hp   -- 98
  · w2_local hp   -- 99
  · w2_local hp   -- 100
  · w2_local hp   -- 101
  · w2_local hp   -- 102
  · by_cases hc : (s.cpu k).l "es" = (s.cpu k).l "ek"   -- 103
    · w2_branch hp hc
    · w2_branch hp hc
  · w2_local hp   -- 104
  · w2_local hp   -- 105
  · w2_local hp   -- 106
  · w2_local hp   -- 107
  · w2_local hp   -- 108
  · w2_local hp   -- 109
  · by_cases hc : (s.cpu k).l "esq" < (s.cpu k).l "ebs"   -- 110
    · w2_branch hp hc
    · w2_branch hp hc
  · w2_local hp   -- 111
  · w2_local hp   -- 112
  · by_cases hc : (s.cpu k).l "ebk" = (s.cpu k).l "eln"   -- 113
    · w2_branch hp hc
    · w2_branch hp hc
  · w2_local hp   -- 114
  · w2_local hp   -- 115
  · w2_local hp   -- 116
  · w2_local hp   -- 117
  · w2_local hp   -- 118
  · w2_local hp   -- 119
  · w2_local hp   -- 120
  · w2_local hp   -- 121
  · w2_local hp   -- 122
  · by_cases hc : (s.cpu k).l "eh" = 0   -- 123
    · w2_branch hp hc
    · w2_branch hp hc
  · w2_local hp   -- 124
  · w2_local hp   -- 125
  · w2_local hp   -- 126
  · w2_local hp   -- 127
  · w2_local hp   -- 128
  · w2_local hp   -- 129
  · w2_local hp   -- 130
  · w2_local hp   -- 131
  · exact h.advanceStep k v hp   -- 132
  · w2_local hp   -- 133
  · w2_local hp   -- 134
  · w2_local hp   -- 135
  · w2_local hp   -- 136
  · w2_local hp   -- 137
  · exact h.leaveStep hf k v hp   -- 138
  · omega

def wregB (p : Nat) : Bool := p == 77 || p == 78 || p == 79 || (decide (84 ≤ p) && decide (p ≤ 138))

theorem wregB_iff (p : Nat) : wregB p = true ↔ wreg p := by simp [wregB, wreg, or_assoc]

/-- The instruction is outside the push and the drain, stays outside,
and writes no list word. -/
def chkWout (p : Nat) (ins : Instr) : Bool :=
  ins.plain &&
  (match ins.wref? with
   | some r => !(r.name == "wnext" || r.name == "whead")
   | none => true) &&
  !wregB p && (ins.succs p).all (fun q => !wregB q)

def Woutpcs : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
   26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
   50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72,
   73, 74, 75, 80, 81, 82, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153,
   154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167,
   168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186,
   187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205,
   206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224,
   225, 226, 227, 228, 229, 230, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244,
   245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263,
   264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282,
   283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298]

set_option maxRecDepth 100000 in
theorem tblW : allAt chkWout Woutpcs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem Woutpcs_ne : ∀ p ∈ Woutpcs, p ≠ 78 ∧ p ≠ 132 := by decide +kernel
set_option maxRecDepth 100000 in
theorem Woutpcs_ne' : ∀ p ∈ Woutpcs, p ≠ 78 ∧ p ≠ 83 ∧ p ≠ 85 ∧ p ≠ 132 ∧ p ≠ 138 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem coverW : ∀ p, p < 299 →
    p ∈ Woutpcs ∨ p = 28 ∨ p = 231 ∨ p = 76 ∨ p = 77 ∨ p = 78 ∨ p = 79 ∨ p = 83 ∨
      (84 ≤ p ∧ p ≤ 138) := by
  decide +kernel

theorem Lrel.same {k : Fin n} {L : Lists n} (hne : (s.cpu k).pc ≠ 78 ∧ (s.cpu k).pc ≠ 132) :
    Lrel s k L L := by
  unfold Lrel
  split
  · omega
  · split
    · omega
    · exact fun _ => Iff.rfl

/-- An instruction outside the push and the drain. -/
theorem JW.outStep {L : Lists n} (h : JW s L) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : prog[(s.cpu k).pc]? = some ins) (hchk : chkWout (s.cpu k).pc ins = true) :
    JW (step prog s k v) L := by
  simp only [chkWout, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hchk
  obtain ⟨⟨⟨hpl, hw⟩, hns⟩, hsucc⟩ := hchk
  have h1 : ¬ wreg (s.cpu k).pc := fun hh => by
    rw [(wregB_iff _).2 hh] at hns; exact absurd hns (by decide)
  have h2 : ¬ wreg ((step prog s k v).cpu k).pc := fun hh => by
    have := hsucc _ (step_pc_succs (v := v) hins hpl)
    rw [(wregB_iff _).2 hh] at this; exact absurd this (by decide)
  have hg : ∀ w, (w = "wnext" ∨ w = "whead") → ∀ a, (step prog s k v).g w a = s.g w a := by
    intro w hw' a
    refine step_g_frame prog s k v hins (fun r hr hrx => ?_)
    rw [hr] at hw
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hw
    rcases hw' with e | e
    · exact hw.1 (by rw [← hrx.1, e])
    · exact hw.2 (by rw [← hrx.1, e])
  rw [step_shape prog s k v]
  exact h.frame k _ _ _ (hg "wnext" (Or.inl rfl)) (hg "whead" (Or.inr rfl))
    (by rw [step_ctx_plain hins hpl]; exact h.ctx) h1 h2

/-- The switch: the saved context resumes after it, outside the push
and the drain, and so does the one switched to. -/
theorem JW.switchStep {L : Lists n} (h : JW s L) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 231) : JW (step prog s k v) L := by
  step_simp hp prog_eq with [progL]
  have hc' : ∀ t, ¬ wreg (upd s.ctx ((s.cpu k).l "cur") { pc := 231 + 1, l := (s.cpu k).l } t).pc := by
    intro t
    by_cases e : t = (s.cpu k).l "cur"
    · rw [e]; simp [wreg]
    · simp only [upd_ne _ _ _ _ e]; exact h.ctx t
  exact h.frame k _ _ _ (fun _ => rfl) (fun _ => rfl) hc' (by simp [wreg, hp]) (hc' _)

/-- A context prepared at ENTRY. -/
theorem JW.ctxinitStep {L : Lists n} (h : JW s L) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 28) : JW (step prog s k v) L := by
  step_simp hp prog_eq with [progL]
  have hc' : ∀ t, ¬ wreg (upd s.ctx ((s.cpu k).l "t") { pc := 232, l := (s.cpu k).l } t).pc := by
    intro t
    by_cases e : t = (s.cpu k).l "t"
    · rw [e]; simp [wreg]
    · simp only [upd_ne _ _ _ _ e]; exact h.ctx t
  exact h.frame k _ _ _ (fun _ => rfl) (fun _ => rfl) hc' (by simp [wreg, hp]) (by simp [wreg])

/-- Every step keeps the wake list invariant, given callers that push
only what is on no list; `Lrel` says what the step did to the
witness's members, and the witness is `Lstep`'s. -/
theorem JW_stepL {L : Lists n} (h : JW s L) (hf : FreshW s L) (k : Fin n) (v : Nat) :
    ∃ L', JW (step prog s k v) L' ∧ Lrel s k L L' ∧ L' = Lstep s k L := by
  by_cases hlt : (s.cpu k).pc < 299
  · rcases coverW _ hlt with hm | hp | hp | hp | hp | hp | hp | hp | hr
    · obtain ⟨ins, hins, hchk⟩ := allAt_mem tblW hm
      exact ⟨L, h.outStep k v hins hchk, Lrel.same (Woutpcs_ne _ hm),
        (Lstep_same (Woutpcs_ne' _ hm)).symm⟩
    · exact ⟨L, h.ctxinitStep k v hp, Lrel.same (by omega), (Lstep_same (by omega)).symm⟩
    · exact ⟨L, h.switchStep k v hp, Lrel.same (by omega), (Lstep_same (by omega)).symm⟩
    · exact h.destStep k v hp
    · exact h.pendStep hf k v hp
    · exact h.xchgPushStep hf k v hp
    · exact h.linkStep hf k v hp
    · exact h.takeRestStep k v hp
    · exact JW_step_D h hf k v hr
  · have hnone : prog[(s.cpu k).pc]? = none := by
      apply List.getElem?_eq_none; rw [prog_length]; omega
    exact ⟨L, by simp only [step, hnone]; exact h, Lrel.same (by omega),
      (Lstep_same (by omega)).symm⟩

theorem JW_step {L : Lists n} (h : JW s L) (hf : FreshW s L) (k : Fin n) (v : Nat) :
    ∃ L', JW (step prog s k v) L' ∧ Lrel s k L L' := by
  obtain ⟨L', h1, h2, -⟩ := JW_stepL h hf k v
  exact ⟨L', h1, h2⟩

/-- The same, with the witness named. -/
theorem JW_step_fn {L : Lists n} (h : JW s L) (hf : FreshW s L) (k : Fin n) (v : Nat) :
    JW (step prog s k v) (Lstep s k L) := by
  obtain ⟨L', h1, -, e⟩ := JW_stepL h hf k v
  exact e ▸ h1

/-- The state determines the witness: chains from a root are unique. -/
theorem JW.unique {L L' : Lists n} (h : JW s L) (h' : JW s L') : L = L' := by
  have hH : L.LH = L'.LH := funext fun d =>
    Chain.unique (R := WSucc s) (fun _ _ _ h1 h2 => h.succ_fun h1 h2) (h.chH d) (h'.chH d)
  have hD : L.LD = L'.LD := funext fun c =>
    Chain.unique (R := WSucc s) (fun _ _ _ h1 h2 => h.succ_fun h1 h2) (h.chD c) (h'.chD c)
  cases L; cases L'; simp_all

/-- The invariant holds initially, of the empty lists. -/
theorem JW_init : JW (init n) { LH := fun _ => [], LD := fun _ => [] } where
  chH := fun _ => .nil
  chD := fun c => by rw [droot_out (by simp [init, wreg])]; exact .nil
  nodH := fun _ => List.nodup_nil
  nodD := fun _ => List.nodup_nil
  HH := fun _ _ _ hm => by simp at hm
  DD := fun _ _ _ hm => by simp at hm
  HD := fun _ _ _ hm => by simp at hm
  bnd := fun τ hm => by simp [Lists.mem] at hm
  cpu := fun c => WC.of_out (by simp [init, wreg])
  lnk1 := fun c c' τ hc => by simp [init, linking] at hc
  lnkM := fun c τ hc => by simp [init, linking] at hc
  ctx := fun t => by simp [init, wreg]

/-! No `sorry` beneath the theorems. -/

/-- info: 'Scheduler.Whole4W.JW_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms JW_step
/-- info: 'Scheduler.Whole4W.JW_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms JW_init

end Scheduler.Whole4W
