-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Tactics
import proc.proc_tree_run

/-!
# proc/proc_tree_inv.lean

The parentage tree's invariant, with no program in sight: what holds
of memory and the CPUs' views outside every section of proc_lock
(`Stable`), and what each body's change of memory does to it.
proc/proc_tree_sim.py checks the same clauses on executions; PLAN.md's
proof backlog has why the list clause is stated without the CPUs.

`Stable` is four parts, each reading its own words, so a body that
writes the words of one carries the others by congruence:

* `TabOK`: the table (proc/proc_table_inv.lean's clauses);
* `FamOK`: states, the children's lists against the parent words, a
  parent live and of the lower pid, a zombie with a parent, init;
* `ThrOK`: a group's list of threads is exactly the threads created
  in it whose `trun` is not 0 and that are in no CPU's hand, its
  count the list's length plus the creators that have counted and
  not listed, and it is live exactly while the count is not 0;
* `HandOK`: a record in a CPU's hand is off the table.

A CPU's view: the group it has counted a thread for and not yet
listed it (`owes`), the group record in its hand (`hand`) and the
thread record in its hand (`thand`), each 0 for none.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Proc.Tree
open Model
open VM.KvaRegion (Seg)
open Proc.Table (Nal)

/-! ## Views and sums over them -/

structure View where
  owes  : Nat
  hand  : Nat
  thand : Nat

/-- The sum over the CPUs of `f` of each one's view. -/
def vsum {n : Nat} (V : Fin n → View) (f : View → Nat) : Nat :=
  ((List.finRange n).map (fun c => f (V c))).sum

theorem sum_map_updV {n : Nat} (V : Fin n → View) (k : Fin n) (v' : View) (f : View → Nat) :
    ∀ (L : List (Fin n)), L.Nodup →
      (L.map (fun c => f (upd V k v' c))).sum + (if k ∈ L then f (V k) else 0) =
      (L.map (fun c => f (V c))).sum + (if k ∈ L then f v' else 0)
  | [], _ => by simp
  | a :: L, hnd => by
    have ih := sum_map_updV V k v' f L (List.nodup_cons.1 hnd).2
    have hna := (List.nodup_cons.1 hnd).1
    by_cases hak : a = k
    · subst hak
      have hk : ¬ a ∈ L := hna
      simp only [hk, ite_false, Nat.add_zero] at ih
      simp only [List.map_cons, List.sum_cons, List.mem_cons, true_or, ite_true, upd_same]
      omega
    · have hu : upd V k v' a = V a := upd_ne _ _ _ _ hak
      have hmem : (k ∈ a :: L) ↔ (k ∈ L) := by
        simp only [List.mem_cons]; exact ⟨fun h => h.resolve_left (fun e => hak e.symm), Or.inr⟩
      simp only [List.map_cons, List.sum_cons, hu]
      by_cases hk : k ∈ L
      · simp only [hmem, hk, ite_true] at ih ⊢; omega
      · simp only [hmem, hk, ite_false, Nat.add_zero] at ih ⊢; omega

/-- One CPU's view changing moves the sum by the difference. -/
theorem vsum_upd {n : Nat} (V : Fin n → View) (k : Fin n) (v' : View) (f : View → Nat) :
    vsum (upd V k v') f + f (V k) = vsum V f + f v' := by
  have := sum_map_updV V k v' f (List.finRange n) (List.nodup_finRange n)
  simp only [List.mem_finRange, ite_true] at this
  exact this

/-- The creators that have counted a thread of `p` and not listed it. -/
def owing {n : Nat} (V : Fin n → View) (p : Nat) : Nat :=
  vsum V (fun v => if v.owes = p then 1 else 0)

/-! ## The four parts -/

/-- The table. -/
structure TabOK (g : Store) (T : List Nat) : Prop where
  ch     : Chain (Nal g) (g "all" 0) T
  nd     : T.Nodup
  rng    : ∀ p, p ∈ T → p ≤ Table.NPROC
  pidle  : ∀ p, p ∈ T → 1 ≤ g "pid" p ∧ g "pid" p ≤ g "npid" 0
  pidinj : ∀ p q, p ∈ T → q ∈ T → g "pid" p = g "pid" q → p = q

/-- States and the tree. -/
structure FamOK (g : Store) (T : List Nat) : Prop where
  st    : ∀ p, p ∈ T → g "st" p = 1 ∨ g "st" p = 2
  kids  : ∀ p, p ∈ T → ∃ K, Chain (Lnk g "sib") (g "kids" p) K ∧ K.Nodup ∧
            ∀ c, c ∈ K ↔ (c ∈ T ∧ g "par" c = p)
  par   : ∀ c, c ∈ T → g "par" c ≠ 0 →
            g "par" c ∈ T ∧ g "st" (g "par" c) = 1 ∧ g "pid" (g "par" c) < g "pid" c
  zpar  : ∀ z, z ∈ T → g "st" z = 2 → g "par" z ≠ 0
  init1 : g "initp" 0 ≠ 0 → g "initp" 0 ∈ T ∧ g "st" (g "initp" 0) = 1 ∧ g "pid" (g "initp" 0) = 1 ∧
            g "par" (g "initp" 0) = 0 ∧ ∀ c, c ∈ T → c ≠ g "initp" 0 → g "par" c ≠ 0
  init0 : g "initp" 0 = 0 → ∀ p, p ∈ T → ¬ (g "pid" p = 1 ∧ g "st" p = 1)

/-- A thread that counts: created, not ended, in no CPU's hand. -/
def Alive {n : Nat} (g : Store) (V : Fin n → View) (m : Nat) : Prop :=
  m ≠ 0 ∧ g "trun" m ≠ 0 ∧ ∀ c, (V c).thand ≠ m

/-- The groups' threads. -/
structure ThrOK {n : Nat} (g : Store) (V : Fin n → View) (T : List Nat) : Prop where
  thr   : ∀ p, p ∈ T → ∃ L, Chain (Lnk g "gnext") (g "thr" p) L ∧ L.Nodup ∧
            (∀ m, m ∈ L ↔ (Alive g V m ∧ g "tgrp" m = p)) ∧
            g "nthr" p = L.length + owing V p
  live  : ∀ p, p ∈ T → (g "st" p = 1 ↔ g "nthr" p ≠ 0)
  home  : ∀ m, Alive g V m → g "tgrp" m ∈ T
  owes  : ∀ c, (V c).owes ≠ 0 → (V c).owes ∈ T

/-- The hands. -/
def HandOK {n : Nat} (V : Fin n → View) (T : List Nat) : Prop :=
  ∀ c, (V c).hand ≠ 0 → (V c).hand ∉ T

/-- Everything in order outside the sections. -/
structure TreeOK {n : Nat} (g : Store) (V : Fin n → View) (T : List Nat) : Prop where
  tab  : TabOK g T
  fam  : FamOK g T
  thr  : ThrOK g V T
  hand : HandOK V T

def Stable {n : Nat} (g : Store) (V : Fin n → View) : Prop := ∃ T, TreeOK g V T

/-! ## Each part reads its own words -/

theorem lnk_chain_frame {g g' : Store} {link : String} {h : Nat} {L : List Nat}
    (hc : Chain (Lnk g link) h L) (he : ∀ a, a ∈ L → g' link a = g link a) :
    Chain (Lnk g' link) h L :=
  hc.congr_on fun a ha b => by simp [Lnk, he a ha]

theorem TabOK.congr {g g' : Store} {T : List Nat} (h : TabOK g T)
    (e1 : g' "all" 0 = g "all" 0) (e2 : ∀ a, g' "nall" a = g "nall" a)
    (e3 : ∀ a, g' "pid" a = g "pid" a) (e4 : g' "npid" 0 = g "npid" 0) : TabOK g' T := by
  refine ⟨?_, h.nd, h.rng, ?_, ?_⟩
  · rw [e1]; exact Table.chain_frame h.ch fun a _ => e2 a
  · intro p hp; rw [e3, e4]; exact h.pidle p hp
  · intro p q hp hq; rw [e3, e3]; exact h.pidinj p q hp hq

theorem FamOK.congr {g g' : Store} {T : List Nat} (h : FamOK g T)
    (e1 : ∀ a, g' "st" a = g "st" a) (e2 : ∀ a, g' "kids" a = g "kids" a)
    (e3 : ∀ a, g' "sib" a = g "sib" a) (e4 : ∀ a, g' "par" a = g "par" a)
    (e5 : ∀ a, g' "pid" a = g "pid" a) (e6 : g' "initp" 0 = g "initp" 0) : FamOK g' T := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; rw [e1]; exact h.st p hp
  · intro p hp
    obtain ⟨K, hc, hnd, hm⟩ := h.kids p hp
    exact ⟨K, by rw [e2]; exact lnk_chain_frame hc fun a _ => e3 a, hnd, fun c => by rw [e4]; exact hm c⟩
  · intro c hc; simp only [e1, e4, e5]; exact h.par c hc
  · intro z hz; rw [e1, e4]; exact h.zpar z hz
  · simp only [e1, e4, e5, e6]; exact h.init1
  · simp only [e1, e5, e6]; exact h.init0

theorem Alive.congr {n : Nat} {g g' : Store} {V : Fin n → View} {m : Nat}
    (e : (g' "trun" m ≠ 0) ↔ (g "trun" m ≠ 0)) : Alive g' V m ↔ Alive g V m := by
  unfold Alive; rw [e]

theorem ThrOK.congr {n : Nat} {g g' : Store} {V : Fin n → View} {T : List Nat} (h : ThrOK g V T)
    (e1 : ∀ a, g' "thr" a = g "thr" a) (e2 : ∀ a, g' "gnext" a = g "gnext" a)
    (e3 : ∀ a, g' "nthr" a = g "nthr" a) (e4 : ∀ a, g' "st" a = g "st" a)
    (e5 : ∀ a, g' "tgrp" a = g "tgrp" a) (e6 : ∀ a, (g' "trun" a ≠ 0) ↔ (g "trun" a ≠ 0)) :
    ThrOK g' V T := by
  have ea : ∀ m, Alive g' V m ↔ Alive g V m := fun m => Alive.congr (e6 m)
  refine ⟨?_, ?_, ?_, h.owes⟩
  · intro p hp
    obtain ⟨L, hc, hnd, hm, hn⟩ := h.thr p hp
    exact ⟨L, by rw [e1]; exact lnk_chain_frame hc fun a _ => e2 a, hnd,
      fun m => by rw [ea, e5]; exact hm m, by rw [e3]; exact hn⟩
  · intro p hp; rw [e4, e3]; exact h.live p hp
  · intro m hm; rw [e5]; exact h.home m ((ea m).1 hm)

/-- Zeroed memory, every view empty: nothing on the table. -/
theorem TreeOK.init (n : Nat) : TreeOK (n := n) (fun _ _ => 0) (fun _ => ⟨0, 0, 0⟩) [] where
  tab := ⟨.nil, List.nodup_nil, by simp, by simp, by simp⟩
  fam := ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
  thr := ⟨by simp, by simp, fun m hm => absurd rfl hm.2.1, by simp⟩
  hand := fun c hc => absurd rfl hc

end Proc.Tree
