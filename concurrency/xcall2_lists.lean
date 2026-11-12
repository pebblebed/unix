-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.xcall2_irq
import model.Refine

/-!
# concurrency/xcall2_lists.lean

The lists of the second family's cross-call as a function of the
state (PLAN.md, "In flight", row C2, grain C2.4b; the decision is
"Cross-calls, realised", the owner's of 2026-11-12).

xcall.lean's invariant says of every reachable state that some lists
exist (`Inv.lists : ∃ L, ListsOK s L`): the chain hanging off each
mailbox and each draining agent's private chain. A ranking that walks
a chain (grain C2.4c) needs more: which lists, and how a step moves
them. This module says both, over xcall2.lean's program, by the trap
of HACKING.md that turnstile_fifo.lean is the example of: the lists
are a function of the state, because a chain from a root over a
functional successor is unique (`lists_unique`), so the lists after a
step are computed from those before (`Lstep`) and the invariant of the
next state has no others (`lists_step`).

`Lstep s a L`, for a step of agent `a` (pcs are xcall2.lean's):

* the push's exchange (pc 22) conses the request (`r`) onto the
  target's (`t`) list;
* a drain's exchange (pc 34, the wait's poll, or 55, the stub) moves
  its mailbox's (`m`) list to the agent's chain and leaves the mailbox
  empty;
* the handler's run (pc 44 or 65, the store of `owe` that stands for
  it) drops the chain's head;
* every other step leaves the lists as they are.

Changed from the brief, which named "the advance" as the step that
drops the head: in xcall.lean's roles a private chain's root is `cur`
up to the handler's run and `nxt` from there to the advance
(`droot`), so the head leaves the chain at the run, two instructions
before `cur = nxt`. The advance keeps the lists: it only renames the
root.

And no CPU's own request is on its mailbox (`not_own`: the word
`owe[(m + 2) * 4096 + m]` is never 1, since the issue skips its own
CPU), and under the interrupt discipline a request on a mailbox is a
thread level's (`on_thr`: a stub issues nothing), so each of the
lists holds at most one request per other initiator (`len_le`: at most
`n - 1` on n CPUs).

## How it is proved

On xcall.lean's program first (`LstepO`, the same function at
xcall.lean's pcs), then carried to xcall2.lean's by the stutter
refinement of xcall2.lean (`oldS`, model/Refine.lean's `absS` with
everything kept): an instruction of xcall2.lean that is not one of the
two new primitives is xcall.lean's at its mapped pc (`step_old`, from
`matchOK` checked by `decide` at every such pc), and the primitives
leave the abstract state as it was (`step_fresh`).

On xcall.lean's program, the step of the chains only: `Chains s L` is
the two chain fields of `ListsOK`, and `Chains.eq` says a state's
chains are the lists of any `ListsOK` of it. So it is enough to show
that `LstepO`'s lists are chains of the next state (`chains_step`, by
cases on the pc: a frame lemma for the instructions that write neither
a head nor a link and keep the agent's root, `chains_frame`, and one
lemma each for the pending mark, the push, the link, the drain's
exchange and the run, their chain parts read off xcall.lean's
`Inv.pendStore`, `Inv.push`, `Inv.linkStore`, `Inv.take` and
`Inv.run`); xcall.lean's `Inv.step` gives a `ListsOK` of the next
state, and it is `LstepO`'s. The fact about own requests is a small
invariant of its own (`OwnOK`, by cases on the pc).

Assumptions: xcall.lean's and xcall2.lean's, unchanged; at most 4096
agents. SC; the TSO form of what this module reads is grain C2.5's.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.XCall2
open Model
open Concurrency.XCall (Lists ListsOK Succ Succ_congr Succ_functional linkTo droot mb Inv
  chain_nil_root thr stub)

variable {N : Nat}

/-! ## The lists after a step -/

/-- A push's exchange: request `ρ` in front of mailbox `m`'s list. -/
def lpush (L : Lists N) (m ρ : Nat) : Lists N :=
  { LH := fun x => if x = m then ρ :: L.LH x else L.LH x, LD := L.LD }

/-- A drain's exchange by agent `k` of mailbox `m`: the list becomes
`k`'s chain, the mailbox empty. -/
def ltake (L : Lists N) (k : Fin N) (m : Nat) : Lists N :=
  { LH := fun x => if x = m then [] else L.LH x, LD := fun c => if c = k then L.LH m else L.LD c }

/-- A handler's run by agent `k`: its chain without its head. -/
def ldrop (L : Lists N) (k : Fin N) : Lists N :=
  { LH := L.LH, LD := fun c => if c = k then (L.LD c).tail else L.LD c }

/-- The lists after a step of agent `k` of xcall.lean's program. -/
def LstepO (s : Sys N) (k : Fin N) (L : Lists N) : Lists N :=
  if (s.cpu k).pc = 22 then lpush L ((s.cpu k).l "t") ((s.cpu k).l "r")
  else if (s.cpu k).pc = 33 ∨ (s.cpu k).pc = 53 then ltake L k ((s.cpu k).l "m")
  else if (s.cpu k).pc = 43 ∨ (s.cpu k).pc = 63 then ldrop L k
  else L

/-- **The lists after a step of agent `k`** of xcall2.lean's program,
as a function of the state before. -/
def Lstep (s : Sys N) (k : Fin N) (L : Lists N) : Lists N :=
  if (s.cpu k).pc = 22 then lpush L ((s.cpu k).l "t") ((s.cpu k).l "r")
  else if (s.cpu k).pc = 34 ∨ (s.cpu k).pc = 55 then ltake L k ((s.cpu k).l "m")
  else if (s.cpu k).pc = 44 ∨ (s.cpu k).pc = 65 then ldrop L k
  else L

/-! ## The chains determine the lists -/

/-- The chain fields of xcall.lean's `ListsOK`. -/
structure Chains (s : Sys N) (L : Lists N) : Prop where
  chH : ∀ m, Chain (Succ s m) (s.g "head" m) (L.LH m)
  chD : ∀ c, Chain (Succ s (mb (s.cpu c))) (droot (s.cpu c)) (L.LD c)

theorem lists_chains {s : Sys N} {L : Lists N} (h : ListsOK s L) : Chains s L := ⟨h.chH, h.chD⟩

/-- Under the invariant, a state's chains are its lists. -/
theorem Chains.eq {s : Sys N} {L M : Lists N} (h : Inv s) (hL : ListsOK s L) (hM : Chains s M) :
    M = L := by
  have hf : ∀ m a b b', Succ s m a b → Succ s m a b' → b = b' :=
    fun _ _ _ _ h1 h2 => Succ_functional h h1 h2
  have e1 : M.LH = L.LH := funext fun m => Chain.unique (hf m) (hM.chH m) (hL.chH m)
  have e2 : M.LD = L.LD := funext fun c => Chain.unique (hf _) (hM.chD c) (hL.chD c)
  cases M; cases L; simp_all

/-! ## Frames -/

/-- A step of agent `k` that keeps the heads, the successor of every
request on a mailbox, and the agent's root and mailbox: the lists are
chains of the next state as they were. -/
theorem chains_same {s : Sys N} {L : Lists N} (hL : ListsOK s L) (k : Fin N) (c' : Cpu) (g' : Store)
    (hhead : ∀ m, g' "head" m = s.g "head" m)
    (hsucc : ∀ ρ m, L.on s ρ m → ∀ b,
      Succ { s with g := g', cpu := upd s.cpu k c' } m ρ b ↔ Succ s m ρ b)
    (hroot : droot c' = droot (s.cpu k))
    (hmb : mb c' = mb (s.cpu k) ∨ droot (s.cpu k) = 0) :
    Chains { s with g := g', cpu := upd s.cpu k c' } L := by
  have hmbs : ∀ c, mb (upd s.cpu k c' c) = mb (s.cpu c) ∨ L.LD c = [] := by
    intro c; by_cases hck : c = k
    · subst hck; simp only [upd_same]
      exact hmb.imp id (fun h0 => by have := hL.chD c; rw [h0] at this; exact this.zero)
    · exact Or.inl (by simp [upd_apply, hck])
  refine ⟨fun m => ?_, fun c => ?_⟩
  · show Chain (Succ _ m) (g' "head" m) (L.LH m); rw [hhead]
    exact (hL.chH m).congr_on fun a ha b => (hsucc a m (Or.inl ha) b).symm
  · show Chain (Succ _ (mb (upd s.cpu k c' c))) (droot (upd s.cpu k c' c)) (L.LD c)
    have hr : droot (upd s.cpu k c' c) = droot (s.cpu c) := by
      by_cases hck : c = k
      · subst hck; simp only [upd_same, hroot]
      · simp [upd_apply, hck]
    rw [hr]
    rcases hmbs c with e | e
    · rw [e]; exact (hL.chD c).congr_on fun a ha b => (hsucc a _ (Or.inr ⟨c, rfl, ha⟩) b).symm
    · have hc := hL.chD c
      rw [e] at hc ⊢
      rw [chain_nil_root hc]; exact .nil

/-- The same for a step that writes no head and no link word and
leaves the agent's linking as it was. -/
theorem chains_frame {s : Sys N} {L : Lists N} (hL : ListsOK s L) (k : Fin N) (c' : Cpu) (g' : Store)
    (hhead : ∀ m, g' "head" m = s.g "head" m)
    (hnext : ∀ i, g' "next" i = s.g "next" i)
    (hlink : ∀ ρ m b, linkTo c' ρ m b ↔ linkTo (s.cpu k) ρ m b)
    (hroot : droot c' = droot (s.cpu k))
    (hmb : mb c' = mb (s.cpu k) ∨ droot (s.cpu k) = 0) :
    Chains { s with g := g', cpu := upd s.cpu k c' } L :=
  chains_same hL k c' g' hhead (fun ρ m _ b => Succ_congr m ρ (hnext _) (hlink ρ m) b) hroot hmb

/-! ## The five instructions that move a list or a successor -/

/-- The pending mark (pc 21): the request is on no list of the target
yet, so no chain reads the word. -/
theorem chains_pend {s : Sys N} {L : Lists N} (h : Inv s) (hL : ListsOK s L) (k : Fin N)
    (hp : (s.cpu k).pc = 21) :
    Chains { s with g := s.g.set "next" ((s.cpu k).l "r" * 4096 + (s.cpu k).l "t") 1,
                    cpu := upd s.cpu k { s.cpu k with pc := 21 + 1 } } L := by
  have hi := h.ini k
  have hr : (s.cpu k).l "r" = (s.cpu k).id + 2 := hi.self (by omega)
  have ht : (s.cpu k).l "t" < 4096 := by have := hi.onl (by omega); have := hi.tlt (by omega); omega
  have hnon : ∀ ρ m, L.on s ρ m → ¬ ρ * 4096 + m = (s.cpu k).l "r" * 4096 + (s.cpu k).l "t" := by
    intro ρ m ho e
    have hm := (hL.memB ρ m ho).2.2
    have e1 : ρ = (s.cpu k).l "r" := by omega
    have e2 : m = (s.cpu k).l "t" := by omega
    exact hL.memP ρ m k ho ⟨by omega, by omega, e1.symm, e2.symm⟩
  exact chains_same hL k _ _ (fun m => by simp [Store.set_def])
    (fun ρ m ho b => Succ_congr m ρ (by simp [Store.set_def, hnon ρ m ho])
      (fun b => by simp [linkTo, hp]) b)
    (by simp [droot, XCall.dq, hp]) (Or.inl rfl)

/-- The push's exchange (pc 22): the request in front of the target's
list, its successor the old head, read through the linker. -/
theorem chains_push {s : Sys N} {L : Lists N} (h : Inv s) (hL : ListsOK s L) (k : Fin N)
    (hp : (s.cpu k).pc = 22) (c' : Cpu) (g' : Store)
    (hc' : c' = { s.cpu k with pc := 22 + 1, l := upd (s.cpu k).l "old" (s.g "head" ((s.cpu k).l "t")) })
    (hg' : g' = s.g.set "head" ((s.cpu k).l "t") ((s.cpu k).l "r")) :
    Chains { s with g := g', cpu := upd s.cpu k c' } (lpush L ((s.cpu k).l "t") ((s.cpu k).l "r")) := by
  have hi := h.ini k
  have hr : (s.cpu k).l "r" = (s.cpu k).id + 2 := hi.self (by omega)
  have hpend := hi.pend (Or.inl hp)
  have hpc : c'.pc = 23 := by rw [hc']
  have hq : XCall.dq (s.cpu k) = 0 := by simp [XCall.dq, hp]
  have hq' : XCall.dq c' = 0 := by simp [XCall.dq, hpc]
  have hlr : c'.l "r" = (s.cpu k).id + 2 := by rw [hc']; simp [upd_apply, hr]
  have hlt : c'.l "t" = (s.cpu k).l "t" := by rw [hc']; simp [upd_apply]
  have hlo : c'.l "old" = s.g "head" ((s.cpu k).l "t") := by rw [hc']; simp [upd_apply]
  have hm' : mb c' = mb (s.cpu k) := by rw [hc']; simp [mb, upd_apply]
  have hnon : ¬ L.on s ((s.cpu k).id + 2) ((s.cpu k).l "t") := fun ho =>
    hL.memP _ _ k ho ⟨by omega, by omega, hr, rfl⟩
  have hmbs : ∀ c, mb (upd s.cpu k c' c) = mb (s.cpu c) := by
    intro c; by_cases hck : c = k
    · subst hck; simp only [upd_same, hm']
    · rw [upd_ne _ _ _ _ hck]
  have hroots : ∀ c, droot (upd s.cpu k c' c) = droot (s.cpu c) := by
    intro c; by_cases hck : c = k
    · subst hck; simp [droot, hq, hq']
    · rw [upd_ne _ _ _ _ hck]
  have hsucc : ∀ m a, L.on s a m → ∀ b,
      Succ { s with g := g', cpu := upd s.cpu k c' } m a b ↔ Succ s m a b := by
    intro m a ho b
    refine Succ_congr m a (by rw [hg']; simp [Store.set_def]) (fun b => ?_) b
    simp only [linkTo, hpc, hp, hlr, hlt]
    constructor
    · rintro ⟨_, e1, e2, _⟩; exact absurd (e1 ▸ e2 ▸ ho) hnon
    · intro hc; omega
  have hnew : Succ { s with g := g', cpu := upd s.cpu k c' } ((s.cpu k).l "t") ((s.cpu k).id + 2)
      (s.g "head" ((s.cpu k).l "t")) := by
    refine Or.inr ⟨by show g' "next" _ = 1; rw [hg']; simp [Store.set_def]; exact hpend, k, ?_⟩
    show linkTo (upd s.cpu k c' k) _ _ _
    rw [upd_same]; exact ⟨hpc, hlr, hlt, hlo⟩
  refine ⟨fun x => ?_, fun c => ?_⟩
  · show Chain (Succ _ x) (g' "head" x) ((lpush L ((s.cpu k).l "t") ((s.cpu k).l "r")).LH x)
    by_cases hx : x = (s.cpu k).l "t"
    · subst hx
      have : g' "head" ((s.cpu k).l "t") = (s.cpu k).id + 2 := by rw [hg']; simp [Store.set_def, hr]
      simp only [lpush, ite_true, this, hr]
      refine Chain.cons (by omega) hnew ?_
      exact (hL.chH _).congr_on fun a ha b => (hsucc _ a (Or.inl ha) b).symm
    · have : g' "head" x = s.g "head" x := by rw [hg']; simp [Store.set_def, hx]
      simp only [lpush, hx, ite_false, this]
      exact (hL.chH x).congr_on fun a ha b => (hsucc x a (Or.inl ha) b).symm
  · show Chain (Succ _ (mb (upd s.cpu k c' c))) (droot (upd s.cpu k c' c))
      ((lpush L ((s.cpu k).l "t") ((s.cpu k).l "r")).LD c)
    simp only [lpush]
    rw [hmbs c, hroots c]
    exact (hL.chD c).congr_on fun a ha b => (hsucc _ a (Or.inr ⟨c, rfl, ha⟩) b).symm

/-- The link (pc 23): the successor read through the linker is now
read from the word. -/
theorem chains_link {s : Sys N} {L : Lists N} (h : Inv s) (hL : ListsOK s L) (k : Fin N)
    (hp : (s.cpu k).pc = 23) :
    Chains { s with g := s.g.set "next" ((s.cpu k).l "r" * 4096 + (s.cpu k).l "t") ((s.cpu k).l "old"),
                    cpu := upd s.cpu k { s.cpu k with pc := 23 + 1 } } L := by
  have hi := h.ini k
  have hr : (s.cpu k).l "r" = (s.cpu k).id + 2 := hi.self (by omega)
  have ht : (s.cpu k).l "t" < 4096 := by have := hi.onl (by omega); have := hi.tlt (by omega); omega
  have hpend := hi.pend (Or.inr hp)
  have hold1 := hi.oldne hp
  rw [hr]
  refine chains_same hL k _ _ (fun m => by simp [Store.set_def]) (fun ρ m ho b => ?_)
    (by simp [droot, XCall.dq, hp]) (Or.inl rfl)
  have hm := (hL.memB ρ m ho).2.2
  by_cases hx : ρ * 4096 + m = ((s.cpu k).id + 2) * 4096 + (s.cpu k).l "t"
  · have e1 : ρ = (s.cpu k).id + 2 := by omega
    have e2 : m = (s.cpu k).l "t" := by omega
    subst e1 e2
    constructor
    · rintro (⟨_, e⟩ | ⟨e, _⟩)
      · simp [Store.set_def] at e
        exact Or.inr ⟨hpend, k, hp, hr, rfl, e⟩
      · simp [Store.set_def] at e; exact absurd e hold1
    · rintro (⟨e, _⟩ | ⟨_, c, hc⟩)
      · exact absurd hpend e
      · have : c = k := h.link_unique hc ⟨hp, hr, rfl, rfl⟩
        subst this
        exact Or.inl ⟨by simp [Store.set_def]; exact hold1, by simp [Store.set_def]; exact hc.2.2.2⟩
  · refine Succ_congr m ρ (by simp [Store.set_def, hx]) (fun b => ?_) b
    simp only [linkTo, hp]
    constructor
    · intro hc; omega
    · rintro ⟨_, e1, e2, _⟩; exact absurd (by rw [← e1, ← e2, hr]) hx

/-- A drain's exchange (pcs 33 and 53): the mailbox's list becomes the
agent's chain. -/
theorem chains_take {s : Sys N} {L : Lists N} (hL : ListsOK s L) (k : Fin N) (p : Nat)
    (hp : (s.cpu k).pc = p) (hpp : p = 33 ∨ p = 53) (c' : Cpu) (g' : Store)
    (hc' : c' = { s.cpu k with pc := p + 1, l := upd (s.cpu k).l "cur" (s.g "head" ((s.cpu k).l "m")) })
    (hg' : g' = s.g.set "head" ((s.cpu k).l "m") 0) :
    Chains { s with g := g', cpu := upd s.cpu k c' } (ltake L k ((s.cpu k).l "m")) := by
  have hpc : c'.pc = p + 1 := by rw [hc']
  have hq' : XCall.dq c' = 34 := by rcases hpp with e | e <;> simp [XCall.dq, hpc, e]
  have hm' : mb c' = mb (s.cpu k) := by rw [hc']; simp [mb, upd_apply]
  have hr' : droot c' = s.g "head" ((s.cpu k).l "m") := by
    have : droot c' = c'.l "cur" := by simp [droot, hq']
    rw [this, hc']; simp [upd_apply]
  have hmbs : ∀ c, mb (upd s.cpu k c' c) = mb (s.cpu c) := by
    intro c; by_cases hck : c = k
    · subst hck; simp only [upd_same, hm']
    · rw [upd_ne _ _ _ _ hck]
  have hsucc : ∀ m a b, Succ { s with g := g', cpu := upd s.cpu k c' } m a b ↔ Succ s m a b :=
    fun m a b => Succ_congr m a (by rw [hg']; simp [Store.set_def])
      (fun b => by rcases hpp with e | e <;> simp [linkTo, hpc, hp, e]) b
  refine ⟨fun x => ?_, fun c => ?_⟩
  · show Chain (Succ _ x) (g' "head" x) ((ltake L k ((s.cpu k).l "m")).LH x)
    by_cases hx : x = (s.cpu k).l "m"
    · subst hx; simp only [ltake, ite_true, hg', Store.set_def, and_self]; exact .nil
    · have : g' "head" x = s.g "head" x := by rw [hg']; simp [Store.set_def, hx]
      simp only [ltake, hx, ite_false, this]
      exact (hL.chH x).congr_on fun a _ b => (hsucc x a b).symm
  · show Chain (Succ _ (mb (upd s.cpu k c' c))) (droot (upd s.cpu k c' c))
      ((ltake L k ((s.cpu k).l "m")).LD c)
    rw [hmbs c]
    by_cases hck : c = k
    · subst hck; simp only [ltake, ite_true, upd_same, hr']
      exact (hL.chH _).congr_on fun a _ b => (hsucc _ a b).symm
    · simp only [ltake, hck, ite_false, upd_ne _ _ _ _ hck]
      exact (hL.chD c).congr_on fun a _ b => (hsucc _ a b).symm

/-- The handler's run (pcs 43 and 63): the head leaves the agent's
chain; the root is now `nxt`, its successor. -/
theorem chains_run {s : Sys N} {L : Lists N} (h : Inv s) (hL : ListsOK s L) (k : Fin N) (p : Nat)
    (hp : (s.cpu k).pc = p) (hpp : p = 43 ∨ p = 63) (c' : Cpu) (g' : Store)
    (hc' : c' = { s.cpu k with pc := p + 1 })
    (hg' : g' = s.g.set "owe" ((s.cpu k).l "cur" * 4096 + (s.cpu k).l "m") 0) :
    Chains { s with g := g', cpu := upd s.cpu k c' } (ldrop L k) := by
  have hq : XCall.dq (s.cpu k) = 43 := by rcases hpp with e | e <;> simp [XCall.dq, hp, e]
  have hpc : c'.pc = p + 1 := by rw [hc']
  have hl : c'.l = (s.cpu k).l := by rw [hc']
  have hq' : XCall.dq c' = 44 := by rcases hpp with e | e <;> simp [XCall.dq, hpc, e]
  have hm' : mb c' = mb (s.cpu k) := by simp [mb, hl]
  have hd := h.drn k
  have hcur0 := hd.cur0 (by omega)
  obtain ⟨hnx1, hnx⟩ := hd.nx2 (by omega)
  have hr0 : droot (s.cpu k) = (s.cpu k).l "cur" := by simp [droot, hq]
  have hr' : droot c' = (s.cpu k).l "nxt" := by simp [droot, hq', hl]
  have hch := hL.chD k
  rw [hr0] at hch
  obtain ⟨h', T, hT, hs', hcT⟩ := hch.uncons hcur0
  have hsn : Succ s (mb (s.cpu k)) ((s.cpu k).l "cur") ((s.cpu k).l "nxt") :=
    Or.inl ⟨by rw [mb, hnx]; exact hnx1, hnx⟩
  have he : h' = (s.cpu k).l "nxt" := Succ_functional h hs' hsn
  subst he
  have hmbs : ∀ c, mb (upd s.cpu k c' c) = mb (s.cpu c) := by
    intro c; by_cases hck : c = k
    · subst hck; simp only [upd_same, hm']
    · rw [upd_ne _ _ _ _ hck]
  have hsucc : ∀ m a b, Succ { s with g := g', cpu := upd s.cpu k c' } m a b ↔ Succ s m a b :=
    fun m a b => Succ_congr m a (by rw [hg']; simp [Store.set_def])
      (fun b => by rcases hpp with e | e <;> simp [linkTo, hpc, hp, e]) b
  refine ⟨fun x => ?_, fun c => ?_⟩
  · show Chain (Succ _ x) (g' "head" x) ((ldrop L k).LH x)
    have : g' "head" x = s.g "head" x := by rw [hg']; simp [Store.set_def]
    rw [this]
    exact (hL.chH x).congr_on fun a _ b => (hsucc x a b).symm
  · show Chain (Succ _ (mb (upd s.cpu k c' c))) (droot (upd s.cpu k c' c)) ((ldrop L k).LD c)
    rw [hmbs c]
    by_cases hck : c = k
    · subst hck; simp only [ldrop, ite_true, upd_same, hr', hT, List.tail_cons]
      exact hcT.congr_on fun a _ b => (hsucc _ a b).symm
    · simp only [ldrop, hck, ite_false, upd_ne _ _ _ _ hck]
      exact (hL.chD c).congr_on fun a _ b => (hsucc _ a b).symm

/-! ## The step of the chains -/

set_option hygiene false in
/-- A step that writes no head and no link, its lists unchanged. -/
macro "lfr " hp:ident : tactic => `(tactic| (
  rw [show LstepO s k L = L by simp [LstepO, $hp:ident]]
  step_simp $hp XCall.prog_eq
  exact chains_frame hL k _ _ (fun _ => by simp) (fun _ => by simp)
    (fun _ _ _ => by simp [linkTo, $hp:ident]) (by simp [droot, XCall.dq, $hp:ident, upd_apply])
    (by simp [mb, droot, XCall.dq, $hp:ident, upd_apply])))

set_option hygiene false in
/-- A branch: both ways. -/
macro "lbr " hp:ident : tactic => `(tactic| (
  rw [show LstepO s k L = L by simp [LstepO, $hp:ident]]
  step_simp $hp XCall.prog_eq
  split <;> rename_i hc <;> (try simp at hc) <;>
  exact chains_frame hL k _ _ (fun _ => by simp) (fun _ => by simp)
    (fun _ _ _ => by simp [linkTo, $hp:ident]) (by simp [droot, XCall.dq, $hp:ident, upd_apply, hc])
    (by simp [mb, droot, XCall.dq, $hp:ident, upd_apply, hc])))

set_option maxHeartbeats 4000000 in
/-- **`LstepO`'s lists are chains of the next state**, on xcall.lean's
program. -/
theorem chains_step {s : Sys N} {L : Lists N} (h : Inv s) (hL : ListsOK s L) (k : Fin N) (v : Nat) :
    Chains (Model.step XCall.prog s k v) (LstepO s k L) := by
  pc_cases (s.cpu k).pc : 68 with hp
  · lfr hp   -- 0
  · lfr hp   -- 1
  · lbr hp   -- 2
  · lfr hp   -- 3
  · lfr hp   -- 4
  · lfr hp   -- 5
  · lfr hp   -- 6
  · lfr hp   -- 7
  · lfr hp   -- 8
  · lfr hp   -- 9
  · lfr hp   -- 10
  · lfr hp   -- 11
  · lfr hp   -- 12
  · lfr hp   -- 13
  · lfr hp   -- 14
  · lbr hp   -- 15
  · lfr hp   -- 16
  · lbr hp   -- 17
  · lfr hp   -- 18
  · lfr hp   -- 19
  · lfr hp   -- 20
  · rw [show LstepO s k L = L by simp [LstepO, hp]]
    step_simp hp XCall.prog_eq; exact chains_pend h hL k hp   -- 21
  · rw [show LstepO s k L = lpush L ((s.cpu k).l "t") ((s.cpu k).l "r") by simp [LstepO, hp]]
    step_simp hp XCall.prog_eq; exact chains_push h hL k hp _ _ rfl rfl   -- 22
  · rw [show LstepO s k L = L by simp [LstepO, hp]]
    step_simp hp XCall.prog_eq; exact chains_link h hL k hp   -- 23
  · lfr hp   -- 24
  · lfr hp   -- 25
  · lfr hp   -- 26
  · lfr hp   -- 27
  · lfr hp   -- 28
  · lfr hp   -- 29
  · lfr hp   -- 30
  · lbr hp   -- 31
  · lfr hp   -- 32
  · rw [show LstepO s k L = ltake L k ((s.cpu k).l "m") by simp [LstepO, hp]]
    step_simp hp XCall.prog_eq; exact chains_take hL k 33 hp (Or.inl rfl) _ _ rfl rfl   -- 33
  · lbr hp   -- 34
  · lfr hp   -- 35
  · lbr hp   -- 36
  · lfr hp   -- 37
  · lfr hp   -- 38
  · lfr hp   -- 39
  · lfr hp   -- 40
  · lfr hp   -- 41
  · lfr hp   -- 42
  · rw [show LstepO s k L = ldrop L k by simp [LstepO, hp]]
    step_simp hp XCall.prog_eq; exact chains_run h hL k 43 hp (Or.inl rfl) _ _ rfl rfl   -- 43
  · lfr hp   -- 44
  · lfr hp   -- 45
  · lfr hp   -- 46
  · lfr hp   -- 47
  · lfr hp   -- 48
  · lfr hp   -- 49
  · lfr hp   -- 50
  · lfr hp   -- 51
  · lfr hp   -- 52
  · rw [show LstepO s k L = ltake L k ((s.cpu k).l "m") by simp [LstepO, hp]]
    step_simp hp XCall.prog_eq; exact chains_take hL k 53 hp (Or.inr rfl) _ _ rfl rfl   -- 53
  · lbr hp   -- 54
  · lfr hp   -- 55
  · lbr hp   -- 56
  · lfr hp   -- 57
  · lfr hp   -- 58
  · lfr hp   -- 59
  · lfr hp   -- 60
  · lfr hp   -- 61
  · lfr hp   -- 62
  · rw [show LstepO s k L = ldrop L k by simp [LstepO, hp]]
    step_simp hp XCall.prog_eq; exact chains_run h hL k 63 hp (Or.inr rfl) _ _ rfl rfl   -- 63
  · lfr hp   -- 64
  · lfr hp   -- 65
  · lfr hp   -- 66
  · lfr hp   -- 67
  · have hnone : XCall.prog[(s.cpu k).pc]? = none := by
      rw [XCall.prog_eq]; apply List.getElem?_eq_none; simp; omega
    rw [show LstepO s k L = L by simp [LstepO, show (s.cpu k).pc ≠ 22 by omega,
      show (s.cpu k).pc ≠ 33 by omega, show (s.cpu k).pc ≠ 53 by omega,
      show (s.cpu k).pc ≠ 43 by omega, show (s.cpu k).pc ≠ 63 by omega]]
    simp only [step, hnone]; exact lists_chains hL

/-- **The lists after a step**, on xcall.lean's program: the lists of
the next state are `LstepO`'s. -/
theorem lists_stepO (hn : N ≤ 4096) {s : Sys N} {L : Lists N} (h : Inv s) (hL : ListsOK s L)
    (k : Fin N) (v : Nat) : ListsOK (Model.step XCall.prog s k v) (LstepO s k L) := by
  have h' := XCall.Inv.step hn s k v h
  obtain ⟨L', hL'⟩ := h'.lists
  rw [Chains.eq h' hL' (chains_step h hL k v)]; exact hL'

/-! ## No agent's own request on its own mailbox -/

/-- An agent about to count a mailbox is not counting its own (the
issue's test at pc 17), and no agent's request is owed by its own
mailbox. -/
structure OwnOK (s : Sys N) : Prop where
  at18 : ∀ c : Fin N, (s.cpu c).pc = 18 → (s.cpu c).l "t" ≠ c.val
  owe  : ∀ c : Fin N, s.g "owe" ((c.val + 2) * 4096 + c.val) ≠ 1

theorem OwnOK.frame {s : Sys N} (h : OwnOK s) (k : Fin N) (c' : Cpu) (g' : Store)
    (h18 : c'.pc = 18 → c'.l "t" ≠ k.val)
    (howe : ∀ c : Fin N, g' "owe" ((c.val + 2) * 4096 + c.val) ≠ 1) :
    OwnOK { s with g := g', cpu := upd s.cpu k c' } := by
  refine ⟨fun c hc => ?_, howe⟩
  by_cases hck : c = k
  · subst hck; simp only [upd_same] at hc ⊢; exact h18 hc
  · simp only [upd_ne _ _ _ _ hck] at hc ⊢; exact h.at18 c hc

/-- The count (pc 18): the mailbox counted is not the agent's own. -/
theorem own_count {s : Sys N} (h : Inv s) (ho : OwnOK s) (k : Fin N) (hp : (s.cpu k).pc = 18)
    (hn : N ≤ 4096) :
    OwnOK { s with g := s.g.set "owe" ((s.cpu k).l "r" * 4096 + (s.cpu k).l "t") 1,
                   cpu := upd s.cpu k { s.cpu k with pc := 18 + 1 } } := by
  have hi := h.ini k
  have hr : (s.cpu k).l "r" = (s.cpu k).id + 2 := hi.self (by omega)
  have ht : (s.cpu k).l "t" < 4096 := by have := hi.onl (by omega); have := hi.tlt (by omega); omega
  have hidk := h.ids k
  have hne := ho.at18 k hp
  refine ho.frame k _ _ (fun e => by simp at e) (fun c => ?_)
  have hc := c.isLt
  have hx : ¬ (c.val + 2) * 4096 + c.val = (s.cpu k).l "r" * 4096 + (s.cpu k).l "t" := by
    intro e; rw [hr, hidk] at e
    have : c.val = k.val := by omega
    have : c.val = (s.cpu k).l "t" := by omega
    omega
  simp [Store.set_def, hx]; exact ho.owe c

set_option hygiene false in
macro "ofr " hp:ident : tactic => `(tactic| (
  step_simp $hp XCall.prog_eq
  exact ho.frame k _ _ (fun e => by simp at e) (fun c => by simpa using ho.owe c)))

set_option hygiene false in
macro "ofr_br " hp:ident : tactic => `(tactic| (
  step_simp $hp XCall.prog_eq
  split <;> exact ho.frame k _ _ (fun e => by simp at e) (fun c => by simpa using ho.owe c)))

set_option maxHeartbeats 4000000 in
theorem own_step (hn : N ≤ 4096) {s : Sys N} (h : Inv s) (ho : OwnOK s) (k : Fin N) (v : Nat) :
    OwnOK (Model.step XCall.prog s k v) := by
  have hidk := h.ids k
  pc_cases (s.cpu k).pc : 68 with hp
  · ofr_br hp   -- 0
  · ofr hp   -- 1
  · ofr_br hp   -- 2
  · ofr hp   -- 3
  · ofr hp   -- 4
  · ofr hp   -- 5
  · ofr hp   -- 6
  · ofr hp   -- 7
  · ofr hp   -- 8
  · ofr hp   -- 9
  · ofr hp   -- 10
  · ofr hp   -- 11
  · ofr hp   -- 12
  · ofr hp   -- 13
  · ofr hp   -- 14
  · ofr_br hp   -- 15
  · ofr hp   -- 16
  · step_simp hp XCall.prog_eq
    split <;> rename_i hc <;> (try simp at hc)
    · exact ho.frame k _ _ (fun _ => by simpa [hidk] using hc.1) (fun c => by simpa using ho.owe c)
    · exact ho.frame k _ _ (fun e => by simp at e) (fun c => by simpa using ho.owe c)   -- 17
  · step_simp hp XCall.prog_eq; exact own_count h ho k hp hn   -- 18
  · ofr hp   -- 19
  · ofr hp   -- 20
  · ofr hp   -- 21
  · ofr hp   -- 22
  · ofr hp   -- 23
  · ofr hp   -- 24
  · ofr hp   -- 25
  · ofr hp   -- 26
  · ofr hp   -- 27
  · ofr hp   -- 28
  · ofr hp   -- 29
  · ofr hp   -- 30
  · ofr_br hp   -- 31
  · ofr hp   -- 32
  · ofr hp   -- 33
  · ofr_br hp   -- 34
  · ofr hp   -- 35
  · ofr_br hp   -- 36
  · ofr hp   -- 37
  · ofr hp   -- 38
  · ofr hp   -- 39
  · ofr hp   -- 40
  · ofr hp   -- 41
  · ofr hp   -- 42
  · step_simp hp XCall.prog_eq
    exact ho.frame k _ _ (fun e => by simp at e) (fun c => by have := ho.owe c; simp only [Store.set_def]; split <;> simp_all)   -- 43
  · ofr hp   -- 44
  · ofr hp   -- 45
  · ofr hp   -- 46
  · ofr hp   -- 47
  · ofr hp   -- 48
  · ofr hp   -- 49
  · ofr hp   -- 50
  · ofr hp   -- 51
  · ofr hp   -- 52
  · ofr hp   -- 53
  · ofr_br hp   -- 54
  · ofr hp   -- 55
  · ofr_br hp   -- 56
  · ofr hp   -- 57
  · ofr hp   -- 58
  · ofr hp   -- 59
  · ofr hp   -- 60
  · ofr hp   -- 61
  · ofr hp   -- 62
  · step_simp hp XCall.prog_eq
    exact ho.frame k _ _ (fun e => by simp at e) (fun c => by have := ho.owe c; simp only [Store.set_def]; split <;> simp_all)   -- 63
  · ofr hp   -- 64
  · ofr hp   -- 65
  · ofr hp   -- 66
  · ofr hp   -- 67
  · have hnone : XCall.prog[(s.cpu k).pc]? = none := by
      rw [XCall.prog_eq]; apply List.getElem?_eq_none; simp; omega
    simp only [step, hnone]; exact ho

theorem own_init : OwnOK (init N) :=
  ⟨fun c hc => by simp [Model.init] at hc, fun c => by simp [Model.init]⟩

/-- `OwnOK` in every state xcall.lean's program reaches. -/
theorem own_reach (hn : N ≤ 4096) {s : Sys N} (h : Reach XCall.prog (init N) s) : OwnOK s :=
  (Reach.inv (P := fun s => Inv s ∧ OwnOK s) ⟨XCall.Inv.init N, own_init⟩
    (fun s i v hs => ⟨XCall.Inv.step hn s i v hs.1, own_step hn hs.1 hs.2 i v⟩) h).2

/-! ## Over xcall2.lean's program -/

/-- A state of xcall2.lean's program seen as xcall.lean's: every word
and local kept, each pc mapped by `new2old` (model/Refine.lean's
`absS` under xcall2.lean's `rmap`). -/
abbrev oldS (s : Sys N) : Sys N := rmap.absS s

theorem projS_rmap (s : Sys N) : rmap.projS s = s := by
  refine Sys.ext' ?_ ?_ ?_
  · funext w i; simp [RMap.projS, RMap.store, rmap]
  · funext c; simp only [RMap.projS]; generalize s.cpu c = x; cases x
    simp only [RMap.proj]; congr 1
  · funext t; simp only [RMap.projS]; generalize s.ctx t = x; cases x
    simp only [RMap.projT]; congr 1

theorem oldS_l (s : Sys N) (k : Fin N) (x : String) : ((oldS s).cpu k).l x = (s.cpu k).l x := by
  simp [RMap.absS, RMap.abs, RMap.locals, rmap]

theorem oldS_pc (s : Sys N) (k : Fin N) : ((oldS s).cpu k).pc = new2old (s.cpu k).pc := rfl

/-- Every state xcall2.lean's program reaches is, seen so, one
xcall.lean's reaches. -/
theorem reach_oldS {s : Sys N} (h : Reach prog (init N) s) : Reach XCall.prog (init N) (oldS s) := by
  obtain ⟨s', hr, he⟩ := Reach_refines rmap resp sim rfl h
  rw [show oldS s = s' from he.trans (projS_rmap s')]; exact hr

set_option maxRecDepth 8000 in
/-- Every instruction but the two new primitives is xcall.lean's at
its mapped pc, by `matchOK`. -/
theorem matchAll : (List.range 70).all (fun p => p == 33 || p == 48 ||
    match prog[p]? with
    | some ins => matchOK rmap XCall.prog p ins
    | none => false) = true := by
  rw [prog_eq, XCall.prog_eq]; decide +kernel

/-- A step at a pc of xcall.lean's is xcall.lean's step. -/
theorem step_oldS {s : Sys N} (k : Fin N) (v : Nat) (hlt : (s.cpu k).pc < 70)
    (h33 : (s.cpu k).pc ≠ 33) (h48 : (s.cpu k).pc ≠ 48) :
    oldS (Model.step prog s k v) = Model.step XCall.prog (oldS s) k v := by
  have hm := List.all_eq_true.1 matchAll _ (List.mem_range.2 hlt)
  have hl : (s.cpu k).pc < prog.length := by rw [prog_length]; exact hlt
  have hi : prog[(s.cpu k).pc]? = some prog[(s.cpu k).pc] := List.getElem?_eq_getElem hl
  rw [hi] at hm
  have hm' : matchOK rmap XCall.prog (s.cpu k).pc prog[(s.cpu k).pc] = true := by
    simpa [h33, h48] using hm
  exact (match_sound rmap hi hm').trans (projS_rmap _)

/-- The two new primitives stutter. -/
theorem step_fresh {s : Sys N} (k : Fin N) (v : Nat) (hf : (s.cpu k).pc = 33 ∨ (s.cpu k).pc = 48) :
    oldS (Model.step prog s k v) = oldS s := by
  rcases hf with hp | hp
  · exact stutter_sound rmap (by rw [hp]; exact fresh_are.1) (by rw [hp]; decide)
  · exact stutter_sound rmap (by rw [hp]; exact fresh_are.2) (by rw [hp]; decide)

theorem step_halt {s : Sys N} (k : Fin N) (v : Nat) (hp : 70 ≤ (s.cpu k).pc) :
    Model.step prog s k v = s :=
  step_none (List.getElem?_eq_none (by rw [prog_length]; exact hp))

theorem Lstep_same {s : Sys N} {k : Fin N} {L : Lists N}
    (hne : (s.cpu k).pc ≠ 22 ∧ (s.cpu k).pc ≠ 34 ∧ (s.cpu k).pc ≠ 55 ∧
      (s.cpu k).pc ≠ 44 ∧ (s.cpu k).pc ≠ 65) : Lstep s k L = L := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hne
  simp [Lstep, h1, h2, h3, h4, h5]

/-- At a pc of xcall.lean's, `Lstep` is `LstepO` of the state seen so. -/
theorem Lstep_oldS {s : Sys N} {k : Fin N} {L : Lists N}
    (h33 : (s.cpu k).pc ≠ 33) (h48 : (s.cpu k).pc ≠ 48) : Lstep s k L = LstepO (oldS s) k L := by
  have f1 : new2old (s.cpu k).pc = 22 ↔ (s.cpu k).pc = 22 := by
    simp only [new2old]; (repeat' split) <;> omega
  have f2 : (new2old (s.cpu k).pc = 33 ∨ new2old (s.cpu k).pc = 53) ↔
      ((s.cpu k).pc = 34 ∨ (s.cpu k).pc = 55) := by
    simp only [new2old]; (repeat' split) <;> omega
  have f3 : (new2old (s.cpu k).pc = 43 ∨ new2old (s.cpu k).pc = 63) ↔
      ((s.cpu k).pc = 44 ∨ (s.cpu k).pc = 65) := by
    simp only [new2old]; (repeat' split) <;> omega
  simp only [Lstep, LstepO, oldS_pc, oldS_l, f1, f2, f3]

/-- **The lists after a step are `Lstep`'s.** On every state
xcall2.lean's program reaches, with at most 4096 agents: if `L` is the
state's lists, `Lstep s k L` is the next state's. -/
theorem lists_step (hn : N ≤ 4096) {s : Sys N} (h : Reach prog (init N) s) {L : Lists N}
    (hL : ListsOK (oldS s) L) (k : Fin N) (v : Nat) :
    ListsOK (oldS (Model.step prog s k v)) (Lstep s k L) := by
  by_cases hlt : (s.cpu k).pc < 70
  · by_cases hf : (s.cpu k).pc = 33 ∨ (s.cpu k).pc = 48
    · rw [step_fresh k v hf, Lstep_same (by omega)]; exact hL
    · rw [step_oldS k v hlt (by omega) (by omega), Lstep_oldS (by omega) (by omega)]
      exact lists_stepO hn (XCall.reach_inv hn (reach_oldS h)) hL k v
  · rw [step_halt k v (by omega), Lstep_same (by omega)]; exact hL

/-- A state's lists exist (xcall.lean's `Inv.lists`) ... -/
theorem lists_exist (hn : N ≤ 4096) {s : Sys N} (h : Reach prog (init N) s) :
    ∃ L, ListsOK (oldS s) L :=
  (XCall.reach_inv hn (reach_oldS h)).lists

/-- ... and are a function of the state. -/
theorem lists_unique (hn : N ≤ 4096) {s : Sys N} (h : Reach prog (init N) s) {L L' : Lists N}
    (hL : ListsOK (oldS s) L) (hL' : ListsOK (oldS s) L') : L = L' :=
  Chains.eq (XCall.reach_inv hn (reach_oldS h)) hL' (lists_chains hL)

/-- The empty lists, at the start. -/
def L0 : Lists N := { LH := fun _ => [], LD := fun _ => [] }

theorem lists_init (hn : N ≤ 4096) : ListsOK (oldS (init N)) (L0 (N := N)) := by
  obtain ⟨L, hL⟩ := lists_exist hn (.refl : Reach prog (init N) (init N))
  have hc : Chains (oldS (init N)) (L0 (N := N)) := by
    refine ⟨fun m => ?_, fun c => ?_⟩
    · have : (oldS (init N)).g "head" m = 0 := by simp [RMap.absS, RMap.store, rmap, Model.init]
      rw [this]; exact .nil
    · have : droot ((oldS (init N)).cpu c) = 0 := by
        simp [droot, XCall.dq, RMap.absS, RMap.abs, rmap, new2old, Model.init]
      rw [this]; exact .nil
  rw [Chains.eq (XCall.reach_inv hn (reach_oldS .refl)) hL hc]; exact hL

/-- On the `n + n` agents of the interrupt discipline (xcall2_irq.lean),
the same: a disciplined run is a run. -/
theorem lists_step_irq {n : Nat} {M : Nat → Prop} (hn : n + n ≤ 4096) {s : Sys (n + n)}
    (h : IReach M s) {L : Lists (n + n)} (hL : ListsOK (oldS s) L) (a : Fin (n + n)) (v : Nat) :
    ListsOK (oldS (Model.step prog s a v)) (Lstep s a L) :=
  lists_step hn h.reach hL a v

/-! ## At most one request per other initiator -/

/-- **No CPU's own request is on its mailbox**: of every list, the
mailbox's and those of the chains drained from it. -/
theorem not_own (hn : N ≤ 4096) {s : Sys N} (h : Reach prog (init N) s) {L : Lists N}
    (hL : ListsOK (oldS s) L) {ρ m : Nat} (ho : L.on (oldS s) ρ m) : ρ ≠ m + 2 := by
  intro e
  have hown := own_reach hn (reach_oldS h)
  obtain ⟨_, hlt, _⟩ := hL.memB ρ m ho
  have h1 := hL.memO ρ m ho
  have h2 := hown.owe ⟨m, by omega⟩
  simp only at h2
  rw [e] at h1; exact h2 h1

/-- **Under the interrupt discipline a request on a mailbox is another
CPU's thread level's**: a stub issues nothing, and no CPU's own
request is on its mailbox. -/
theorem on_thr {n : Nat} {M : Nat → Prop} (hn : n + n ≤ 4096) {s : Sys (n + n)} (h : IReach M s)
    {L : Lists (n + n)} (hL : ListsOK (oldS s) L) {ρ m : Nat} (ho : L.on (oldS s) ρ m) :
    ∃ c : Fin n, ρ = c.val + 2 ∧ c.val ≠ m := by
  have hno := not_own hn h.reach hL ho
  obtain ⟨h2, hlt, hm⟩ := hL.memB ρ m ho
  by_cases hρ : ρ < n + 2
  · exact ⟨⟨ρ - 2, by omega⟩, by simp; omega, by simp; omega⟩
  · exfalso
    have hI := XCall.reach_inv hn (reach_oldS h.reach)
    let c : Fin n := ⟨ρ - 2 - n, by omega⟩
    have hst := h.stubAt c
    have hid := hI.ids (stub c)
    have hcl := (hI.ini (stub c)).clean (by
      simp only [StubAt] at hst
      rw [oldS_pc]; simp only [new2old]; (repeat' split) <;> omega)
    have hz := XCall.owed_zero hcl.1 m hm
    have he : ((oldS s).cpu (stub c)).id + 2 = ρ := by
      rw [hid]; simp [stub, c]; omega
    rw [he] at hz
    exact hz (hL.memO ρ m ho)

/-- A list without repeats inside another has at most its length. -/
theorem nodup_len_le : ∀ (l S : List Nat), l.Nodup → (∀ x ∈ l, x ∈ S) → l.length ≤ S.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, S, hnd, hs => by
    have ha : a ∈ S := hs a List.mem_cons_self
    have hnd' := List.nodup_cons.1 hnd
    have ih := nodup_len_le t (S.erase a) hnd'.2 (fun x hx =>
      (List.mem_erase_of_ne (fun e => hnd'.1 (by rw [← e]; exact hx))).2 (hs x (List.mem_cons_of_mem _ hx)))
    have hlen := List.length_erase_of_mem ha
    have hpos := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

/-- **Each list holds at most one request per other initiator**: on
n CPUs under the discipline, a CPU's mailbox list and each chain drained
from its mailbox hold at most `n - 1` requests. -/
theorem len_le {n : Nat} {M : Nat → Prop} (hn : n + n ≤ 4096) {s : Sys (n + n)} (h : IReach M s)
    {L : Lists (n + n)} (hL : ListsOK (oldS s) L) (m : Fin n) :
    (L.LH m.val).length ≤ n - 1 ∧
      ∀ a, mb ((oldS s).cpu a) = m.val → (L.LD a).length ≤ n - 1 := by
  let S : List Nat := ((List.range n).erase m.val).map (· + 2)
  have hS : S.length = n - 1 := by
    simp only [S, List.length_map]
    rw [List.length_erase_of_mem (List.mem_range.2 m.isLt), List.length_range]
  have hin : ∀ ρ, L.on (oldS s) ρ m.val → ρ ∈ S := by
    intro ρ ho
    obtain ⟨c, e, hne⟩ := on_thr hn h hL ho
    exact List.mem_map.2 ⟨c.val, (List.mem_erase_of_ne hne).2 (List.mem_range.2 c.isLt), e.symm⟩
  refine ⟨?_, fun a ha => ?_⟩
  · rw [← hS]; exact nodup_len_le _ _ (hL.nodH _) (fun x hx => hin x (Or.inl hx))
  · rw [← hS]; exact nodup_len_le _ _ (hL.nodD _) (fun x hx => hin x (Or.inr ⟨a, ha, hx⟩))

/-! No `sorry` beneath the theorems. -/

/-- info: 'Concurrency.XCall2.lists_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lists_step
/-- info: 'Concurrency.XCall2.lists_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lists_unique
/-- info: 'Concurrency.XCall2.lists_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lists_init
/-- info: 'Concurrency.XCall2.not_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms not_own
/-- info: 'Concurrency.XCall2.on_thr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms on_thr
/-- info: 'Concurrency.XCall2.len_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms len_le

end Concurrency.XCall2
