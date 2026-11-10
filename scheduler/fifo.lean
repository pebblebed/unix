-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Chain
import model.Sem

/-!
# scheduler/fifo.lean

The run queues' FIFOs as memory, apart from any program: what the
head, link and tail words say against a witness, and what each of the
five stores the queue code makes does to it (PLAN.md, 7b, part C: the
contract of the queue's steps).

scheduler/runqueue.lean proves `sched_enqueue` and `sched_pick` in a
test of its own, and its invariant is stated over that test's pcs. A
second program that runs the same bodies (scheduler/whole.lean: the
scheduler loop with the bodies in its calls) cannot use those lemmas
as they stand. What the two programs share is this module: the
structure `QS` over a store alone, and one lemma per store, with what
the store's caller must know as hypotheses. A program's invariant
then says where its CPUs are in the code and discharges those
hypotheses; the lists are not re-proved.

`QS g Q st`: `Q i` is the chain from `qhead[i]` through `qnext` to 0;
the lists have no thread twice, within one or across two; and
`qtail[i]` is the last of a non-empty `Q i` unless `st i` says an
insert into `i` is between its link and its tail store.
-/

set_option warningAsError true

namespace Scheduler.Fifo
open Model

variable {g : Store} {Q : Nat → List Nat} {st : Nat → Prop}

/-- The FIFO successor: the link word. -/
def Nx (g : Store) (a b : Nat) : Prop := g "qnext" a = b

theorem Nx_functional {a b b' : Nat} (h1 : Nx g a b) (h2 : Nx g a b') : b = b' :=
  h1.symm.trans h2

/-- The FIFO words against the witness `Q`, indexed by queue and
level; `st i`: FIFO `i`'s tail word is behind its chain. -/
structure QS (g : Store) (Q : Nat → List Nat) (st : Nat → Prop) : Prop where
  chain : ∀ i, Chain (Nx g) (g "qhead" i) (Q i)
  nodup : ∀ i, (Q i).Nodup
  disj  : ∀ i i' τ, τ ∈ Q i → τ ∈ Q i' → i = i'
  tail  : ∀ i a, (Q i).getLast? = some a → ¬ st i → g "qtail" i = a

/-- The structure reads three words. -/
theorem QS.congr {g' : Store} {st' : Nat → Prop} (h : QS g Q st)
    (hh : ∀ i, g' "qhead" i = g "qhead" i) (hn : ∀ a, g' "qnext" a = g "qnext" a)
    (ht : ∀ i, g' "qtail" i = g "qtail" i) (hs : ∀ i, st i → st' i) : QS g' Q st' where
  chain i := by
    rw [hh]
    exact (h.chain i).congr_on (fun a _ b => by simp only [Nx, hn])
  nodup := h.nodup
  disj := h.disj
  tail i a hl hst := by rw [ht]; exact h.tail i a hl (fun hs' => hst (hs i hs'))

/-- An empty FIFO has head 0, and conversely. -/
theorem QS.head_zero (h : QS g Q st) {i : Nat} (hh : g "qhead" i = 0) : Q i = [] := by
  have := h.chain i
  rw [hh] at this
  exact this.zero

theorem QS.head_ne (h : QS g Q st) {i : Nat} (hh : g "qhead" i ≠ 0) :
    ∃ L, Q i = g "qhead" i :: L := by
  obtain ⟨_, L, e, _, _⟩ := (h.chain i).uncons hh
  exact ⟨L, e⟩

theorem QS.mem_ne_zero (h : QS g Q st) {i τ : Nat} (hm : τ ∈ Q i) : τ ≠ 0 :=
  (h.chain i).mem_ne_zero hm

/-- `qnext[τ] = 0` for a thread on no FIFO: the insert's first store. -/
theorem QS.link0 (h : QS g Q st) {τ : Nat} (hτ : ∀ i, τ ∉ Q i) :
    QS (g.set "qnext" τ 0) Q st where
  chain i := by
    have e : (g.set "qnext" τ 0) "qhead" i = g "qhead" i := by simp
    rw [e]
    refine (h.chain i).congr_on (fun a ha b => ?_)
    have hne : a ≠ τ := fun e => hτ i (e ▸ ha)
    simp [Nx, hne]
  nodup := h.nodup
  disj := h.disj
  tail i a hl hst := by
    have e : (g.set "qnext" τ 0) "qtail" i = g "qtail" i := by simp
    rw [e]; exact h.tail i a hl hst

/-- `qhead[i] = τ` into an empty FIFO. The tail word is stale until
the tail store. -/
theorem QS.headStore (h : QS g Q st) {i τ : Nat} (hn : g "qnext" τ = 0) (h0 : τ ≠ 0)
    (hτ : ∀ j, τ ∉ Q j) :
    QS (g.set "qhead" i τ) (upd Q i [τ]) (fun j => st j ∨ j = i) where
  chain j := by
    by_cases hj : j = i
    · subst hj
      have e : (g.set "qhead" j τ) "qhead" j = τ := by simp
      rw [e, upd_same]
      exact .cons h0 (by simp [Nx, hn]) .nil
    · have e : (g.set "qhead" i τ) "qhead" j = g "qhead" j := by simp [hj]
      rw [e, upd_ne _ _ _ _ hj]
      exact (h.chain j).congr_on (fun a _ b => by simp [Nx])
  nodup j := by
    by_cases hj : j = i
    · subst hj; rw [upd_same]; simp
    · rw [upd_ne _ _ _ _ hj]; exact h.nodup j
  disj j j' x hx hx' := by
    by_cases hj : j = i <;> by_cases hj' : j' = i
    · rw [hj, hj']
    · subst hj
      rw [upd_same] at hx; rw [upd_ne _ _ _ _ hj'] at hx'
      have e : x = τ := by simpa using hx
      exact absurd (e ▸ hx') (hτ j')
    · subst hj'
      rw [upd_same] at hx'; rw [upd_ne _ _ _ _ hj] at hx
      have e : x = τ := by simpa using hx'
      exact absurd (e ▸ hx) (hτ j)
    · rw [upd_ne _ _ _ _ hj] at hx; rw [upd_ne _ _ _ _ hj'] at hx'
      exact h.disj j j' x hx hx'
  tail j a hl hst := by
    have hj : j ≠ i := fun e => hst (Or.inr e)
    rw [upd_ne _ _ _ _ hj] at hl
    have e : (g.set "qhead" i τ) "qtail" j = g "qtail" j := by simp
    rw [e]; exact h.tail j a hl (fun hs => hst (Or.inl hs))

/-- `qnext[a] = τ` at the last node `a` of a non-empty FIFO. The tail
word is stale until the tail store. -/
theorem QS.tailLink (h : QS g Q st) {i τ a : Nat} (hl : (Q i).getLast? = some a)
    (hn : g "qnext" τ = 0) (h0 : τ ≠ 0) (hτ : ∀ j, τ ∉ Q j) :
    QS (g.set "qnext" a τ) (upd Q i (Q i ++ [τ])) (fun j => st j ∨ j = i) where
  chain j := by
    have e : (g.set "qnext" a τ) "qhead" j = g "qhead" j := by simp
    rw [e]
    have hai : a ∈ Q i := mem_of_getLast? hl
    have hτa : τ ≠ a := fun e => hτ i (e ▸ hai)
    by_cases hj : j = i
    · subst hj
      rw [upd_same]
      exact (h.chain j).append_last (h.nodup j) hl (fun x _ hxa b => by simp [Nx, hxa])
        (by simp [Nx]) h0 (by simp [Nx, hτa, hn])
    · rw [upd_ne _ _ _ _ hj]
      refine (h.chain j).congr_on (fun x hx b => ?_)
      have hxa : x ≠ a := fun e => hj (h.disj j i x hx (e ▸ hai))
      simp [Nx, hxa]
  nodup j := by
    by_cases hj : j = i
    · subst hj
      rw [upd_same]
      refine List.nodup_append.2 ⟨h.nodup j, by simp, ?_⟩
      intro x hx y hy
      have e : y = τ := by simpa using hy
      exact fun exy => hτ j (e ▸ exy ▸ hx)
    · rw [upd_ne _ _ _ _ hj]; exact h.nodup j
  disj j j' x hx hx' := by
    have mem_i : ∀ {y}, y ∈ Q i ++ [τ] → y ∈ Q i ∨ y = τ := fun hy => by
      simpa using hy
    by_cases hj : j = i <;> by_cases hj' : j' = i
    · rw [hj, hj']
    · subst hj
      rw [upd_same] at hx; rw [upd_ne _ _ _ _ hj'] at hx'
      rcases mem_i hx with hx | e
      · exact h.disj j j' x hx hx'
      · exact absurd (e ▸ hx') (hτ j')
    · subst hj'
      rw [upd_same] at hx'; rw [upd_ne _ _ _ _ hj] at hx
      rcases mem_i hx' with hx' | e
      · exact h.disj j j' x hx hx'
      · exact absurd (e ▸ hx) (hτ j)
    · rw [upd_ne _ _ _ _ hj] at hx; rw [upd_ne _ _ _ _ hj'] at hx'
      exact h.disj j j' x hx hx'
  tail j b hlb hst := by
    have hj : j ≠ i := fun e => hst (Or.inr e)
    rw [upd_ne _ _ _ _ hj] at hlb
    have e : (g.set "qnext" a τ) "qtail" j = g "qtail" j := by simp
    rw [e]; exact h.tail j b hlb (fun hs => hst (Or.inl hs))

/-- `qtail[i] = τ` where `τ` is the last of `Q i`: FIFO `i`'s tail
word is current again. -/
theorem QS.tailStore {st' : Nat → Prop} (h : QS g Q st) {i τ : Nat}
    (hl : (Q i).getLast? = some τ) (hs : ∀ j, j ≠ i → st j → st' j) :
    QS (g.set "qtail" i τ) Q st' where
  chain j := by
    have e : (g.set "qtail" i τ) "qhead" j = g "qhead" j := by simp
    rw [e]
    exact (h.chain j).congr_on (fun a _ b => by simp [Nx])
  nodup := h.nodup
  disj := h.disj
  tail j a hla hst := by
    by_cases hj : j = i
    · subst hj
      have e : (g.set "qtail" j τ) "qtail" j = τ := by simp
      rw [e]
      rw [hl] at hla
      exact Option.some.inj hla
    · have e : (g.set "qtail" i τ) "qtail" j = g "qtail" j := by simp [hj]
      rw [e]; exact h.tail j a hla (fun hs' => hst (hs j hj hs'))

/-- `qhead[i] = qnext[x]` where `x` is the head: the pop. -/
theorem QS.pop (h : QS g Q st) {i x : Nat} (hh : g "qhead" i = x) (h0 : x ≠ 0) :
    QS (g.set "qhead" i (g "qnext" x)) (upd Q i (Q i).tail) st := by
  obtain ⟨h', L, eL, hr, hc⟩ := (h.chain i).uncons (hh ▸ h0)
  rw [hh] at eL hr
  have hnx : g "qnext" x = h' := hr
  refine ⟨fun j => ?_, fun j => ?_, fun j j' y hy hy' => ?_, fun j a hla hst => ?_⟩
  · by_cases hj : j = i
    · subst hj
      have e : (g.set "qhead" j (g "qnext" x)) "qhead" j = h' := by simp [hnx]
      rw [e, upd_same, eL]
      exact hc.congr_on (fun a _ b => by simp [Nx])
    · have e : (g.set "qhead" i (g "qnext" x)) "qhead" j = g "qhead" j := by simp [hj]
      rw [e, upd_ne _ _ _ _ hj]
      exact (h.chain j).congr_on (fun a _ b => by simp [Nx])
  · by_cases hj : j = i
    · subst hj; rw [upd_same]; exact (h.nodup j).sublist (List.tail_sublist _)
    · rw [upd_ne _ _ _ _ hj]; exact h.nodup j
  · have mem : ∀ {k z}, z ∈ upd Q i (Q i).tail k → z ∈ Q k := fun {k z} hz => by
      by_cases hk : k = i
      · subst hk; rw [upd_same] at hz; exact List.mem_of_mem_tail hz
      · rw [upd_ne _ _ _ _ hk] at hz; exact hz
    exact h.disj j j' y (mem hy) (mem hy')
  · have e : (g.set "qhead" i (g "qnext" x)) "qtail" j = g "qtail" j := by simp
    rw [e]
    refine h.tail j a ?_ hst
    by_cases hj : j = i
    · subst hj
      rw [upd_same, eL] at hla
      rw [eL]
      cases L with
      | nil => simp at hla
      | cons y ys => rw [List.getLast?_cons_cons]; exact hla
    · rw [upd_ne _ _ _ _ hj] at hla; exact hla

/-! No `sorry` beneath the lemmas. -/

/-- info: 'Scheduler.Fifo.QS.tailLink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms QS.tailLink
/-- info: 'Scheduler.Fifo.QS.pop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms QS.pop

end Scheduler.Fifo
