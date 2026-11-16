-- Copyright 2026 Pebblebed Management Company, LLC.
import files.sock
import model.Cut
import model.Count

/-!
# files/sock_inv.lean

The socket table's slots (files/sock.lean's program): who may write
what, and the theorems that a notification reaches only the socket
it names. files/sock_sim.py checks the same clauses on executions
(`pins`, `excl`, `id`, `claim`, `quiet`, `held`, `k1` and the rest).

The roles, by pc:

* `Inside c`: a notification that has counted `pin[i]` up and not
  yet `pout[i]`; `Checked c`: one of those that has read `st[i]` and
  found the id it names.
* `OwnC c`: a creator that has claimed slot `i` and not yet
  published or given it back; `Quiet c`: one of those that has read
  `pout[i]` and `pin[i]` and found them equal.
* `held c`: the id whose slot the CPU is the holder of, from its
  publication to its free; 0 for none. `owns c` is the slot either
  way, plus one.

The invariant `PInv`:

* `pins`: `pin[i]` is `pout[i]` plus the notifications inside slot
  `i` (a count over the CPUs, model/Count.lean);
* `excl`: two CPUs do not own one slot;
* `idok`: a published id's low digits are its slot and its ticket
  is at most the counter;
* each CPU's facts at its pc (`POK`), of which: a claimed slot's
  `st` is SOCK_CLAIM (`claim`); a held id is in its slot (`heldc`);
  while a creator is quiet no notification is checked for its slot
  (`quiet`); a checked notification's slot holds the id it names, or
  is free, or is claimed (`k1`).

Proved of every reachable state (`PInv_reach`), whence:

* `notify_exact`: a notification at its exchange of `word[i]` has
  `st[i]` the id it names, or 0, or SOCK_CLAIM with the claimer not
  yet quiet: it never writes the word of a socket with another id,
  and never after that socket's creator has reset the word. That is
  the pins' whole purpose, and files/sock_sim.py's `nopin` is the
  program without them;
* `one_owner`: at most one CPU is the creator or the holder of a
  slot;
* `holder_named`: the holder of an id finds it in its slot: nobody
  else frees or reuses a slot that is held;
* `id_slot`, `id_ticket`: a published id's slot digits are its slot,
  and its ticket has been drawn;
* `draw_fresh`: the ticket a creator draws is above every published
  id's, so an id is published once and an old id names no later
  socket: a notification for it is refused at `st[i]`.

The words here are never stored plainly (files/sock_wake.lean,
`sock_tso`), so each theorem holds of x86-TSO runs.

Assumed: a count does not wrap (2^64 notifications of one slot, 2^54
sockets of one table); fewer notifications are inside a slot at once
than a word holds.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Sock
open Model

variable {n : Nat}

/-- A notification between its count of `pin` and its count of
`pout`. -/
def Inside (c : Cpu) : Prop :=
  (45 ≤ c.pc ∧ c.pc ≤ 47) ∨ (51 ≤ c.pc ∧ c.pc ≤ 59) ∨ c.pc = 63 ∨ c.pc = 64 ∨ c.pc = 67

instance (c : Cpu) : Decidable (Inside c) := by unfold Inside; infer_instance

/-- 1 for a notification inside slot `i`. -/
def insN (i : Nat) (c : Cpu) : Nat := if Inside c ∧ c.l "i" = i then 1 else 0

/-- A notification that read the id it names in `st[i]`. -/
def Checked (c : Cpu) : Prop :=
  (c.pc = 46 ∧ c.l "t" = c.l "id") ∨ (51 ≤ c.pc ∧ c.pc ≤ 59) ∨ c.pc = 63 ∨ c.pc = 64 ∨ c.pc = 67

/-- A creator with slot `i` claimed. -/
def OwnC (c : Cpu) : Prop := (c.pc = 8 ∧ c.l "old" = 0) ∨ (9 ≤ c.pc ∧ c.pc ≤ 17) ∨ c.pc = 25

instance (c : Cpu) : Decidable (OwnC c) := by unfold OwnC; infer_instance

/-- A creator that found the pins equal. -/
def Quiet (c : Cpu) : Prop := (c.pc = 11 ∧ c.l "pi" = c.l "po") ∨ (12 ≤ c.pc ∧ c.pc ≤ 17)

/-- The id the CPU holds the slot of, 0 for none. -/
def held (c : Cpu) : Nat :=
  if (18 ≤ c.pc ∧ c.pc ≤ 23) ∨ c.pc = 29 then c.l "r"
  else if c.pc = 32 then c.l "id"
  else if c.pc = 33 ∨ (4 ≤ c.pc ∧ c.pc ≤ 28) then 0
  else c.l "mine"

/-- The slot the CPU owns, plus one; 0 for none. -/
def owns (c : Cpu) : Nat :=
  if OwnC c then c.l "i" + 1 else if held c ≠ 0 then held c % 1024 + 1 else 0

/-- A CPU's facts at its pc, over the memory and the slots a
notification is checked for. -/
structure POK (g : Store) (chk : Nat → Prop) (c : Cpu) : Prop where
  unr   : c.pc ≠ 24 ∧ c.pc ≠ 42 ∧ c.pc ≠ 50 ∧ c.pc ≠ 62
  ilt   : (7 ≤ c.pc ∧ c.pc ≤ 23) ∨ (25 ≤ c.pc ∧ c.pc ≤ 26) → c.l "i" < 1024
  claim : OwnC c → g "st" (c.l "i") = 1
  pole  : 10 ≤ c.pc ∧ c.pc ≤ 11 → c.l "po" ≤ g "pout" (c.l "i")
  quiet : Quiet c → ¬ chk (c.l "i")
  heldc : held c ≠ 0 → g "st" (held c % 1024) = held c ∧ 1024 ≤ held c
  mine0 : 4 ≤ c.pc ∧ c.pc ≤ 28 → c.l "mine" = 0
  r0    : (5 ≤ c.pc ∧ c.pc ≤ 16) ∨ (25 ≤ c.pc ∧ c.pc ≤ 28) → c.l "r" = 0
  tk15  : c.pc = 15 → c.l "t" < g "ctr" 0
  tk    : 16 ≤ c.pc ∧ c.pc ≤ 17 → 1 ≤ c.l "t" ∧ c.l "t" ≤ g "ctr" 0
  rid   : c.pc = 17 → c.l "r" = c.l "t" * 1024 + c.l "i"
  m31   : c.pc = 31 → c.l "mine" ≠ 0
  id32  : c.pc = 32 → c.l "id" ≠ 0
  idge  : 43 ≤ c.pc ∧ c.pc ≤ 67 → 1024 ≤ c.l "id"
  islot : 44 ≤ c.pc ∧ c.pc ≤ 67 → c.l "i" = c.l "id" % 1024
  k1    : Checked c →
            g "st" (c.l "i") = c.l "id" ∨ g "st" (c.l "i") = 0 ∨ g "st" (c.l "i") = 1

/-- Some notification is checked for slot `i`. -/
def chkOf (s : Sys n) (i : Nat) : Prop := ∃ c, Checked (s.cpu c) ∧ (s.cpu c).l "i" = i

structure PInv (s : Sys n) : Prop where
  cpu  : ∀ k, POK s.g (chkOf s) (s.cpu k)
  pins : ∀ i, s.g "pin" i = s.g "pout" i + cpuSum s.cpu (insN i)
  excl : ∀ a b, a ≠ b → owns (s.cpu a) ≠ 0 → owns (s.cpu a) ≠ owns (s.cpu b)
  idok : ∀ i, 1024 ≤ s.g "st" i → s.g "st" i % 1024 = i ∧ s.g "st" i / 1024 ≤ s.g "ctr" 0

theorem quiet_ownc {c : Cpu} (h : Quiet c) : OwnC c := by
  unfold Quiet at h; unfold OwnC; omega

theorem quiet_not_checked {c : Cpu} (h : Quiet c) : ¬ Checked c := by
  unfold Quiet at h; unfold Checked; omega

theorem held_not_ownc {c : Cpu} (h : held c ≠ 0) : ¬ OwnC c := by
  intro ho
  unfold OwnC at ho
  have h1 : ¬ ((18 ≤ c.pc ∧ c.pc ≤ 23) ∨ c.pc = 29) := by omega
  have h2 : ¬ (c.pc = 32) := by omega
  have h3 : c.pc = 33 ∨ (4 ≤ c.pc ∧ c.pc ≤ 28) := by omega
  simp [held, h1, h2, h3] at h

theorem owns_ownc {c : Cpu} (h : OwnC c) : owns c = c.l "i" + 1 := by simp [owns, h]

theorem owns_held {c : Cpu} (h : held c ≠ 0) : owns c = held c % 1024 + 1 := by
  simp [owns, held_not_ownc h, h]

/-- An owned slot is not free. -/
theorem POK.owner_st {g : Store} {chk : Nat → Prop} {c : Cpu} (hc : POK g chk c) {x : Nat}
    (ho : owns c = x + 1) : g "st" x ≠ 0 := by
  by_cases h1 : OwnC c
  · rw [owns_ownc h1] at ho
    have := hc.claim h1
    have hx : c.l "i" = x := by omega
    rw [hx] at this; omega
  · by_cases h2 : held c ≠ 0
    · rw [owns_held h2] at ho
      have := hc.heldc h2
      have hx : held c % 1024 = x := by omega
      rw [hx] at this; omega
    · simp [owns, h1, h2] at ho

/-- Another CPU's facts across a step. -/
theorem POK.other {g g' : Store} {chk chk' : Nat → Prop} {c : Cpu} (hc : POK g chk c)
    (hcl : OwnC c → g' "st" (c.l "i") = g "st" (c.l "i"))
    (hpo : g "pout" (c.l "i") ≤ g' "pout" (c.l "i"))
    (hq : Quiet c → ¬ chk (c.l "i") → ¬ chk' (c.l "i"))
    (hh : held c ≠ 0 → g' "st" (held c % 1024) = g "st" (held c % 1024))
    (hctr : g "ctr" 0 ≤ g' "ctr" 0)
    (hk1 : Checked c →
      (g "st" (c.l "i") = c.l "id" ∨ g "st" (c.l "i") = 0 ∨ g "st" (c.l "i") = 1) →
      (g' "st" (c.l "i") = c.l "id" ∨ g' "st" (c.l "i") = 0 ∨ g' "st" (c.l "i") = 1)) :
    POK g' chk' c where
  unr := hc.unr
  ilt := hc.ilt
  claim := fun h => by rw [hcl h]; exact hc.claim h
  pole := fun h => Nat.le_trans (hc.pole h) hpo
  quiet := fun h => hq h (hc.quiet h)
  heldc := fun h => by rw [hh h]; exact hc.heldc h
  mine0 := hc.mine0
  r0 := hc.r0
  tk15 := fun h => Nat.lt_of_lt_of_le (hc.tk15 h) hctr
  tk := fun h => ⟨(hc.tk h).1, Nat.le_trans (hc.tk h).2 hctr⟩
  rid := hc.rid
  m31 := hc.m31
  id32 := hc.id32
  idge := hc.idge
  islot := hc.islot
  k1 := fun h => hk1 h (hc.k1 h)

/-- No other CPU owns a slot that is free. -/
theorem PInv.nox_free {s : Sys n} (h : PInv s) {x : Nat} (hx : s.g "st" x = 0) (k : Fin n) :
    ∀ j, j ≠ k → owns (s.cpu j) ≠ x + 1 :=
  fun j _ e => (h.cpu j).owner_st e hx

/-- No other CPU owns a slot that CPU `k` owns. -/
theorem PInv.nox_own {s : Sys n} (h : PInv s) {x : Nat} (k : Fin n) (hk : owns (s.cpu k) = x + 1) :
    ∀ j, j ≠ k → owns (s.cpu j) ≠ x + 1 :=
  fun j hj e => h.excl k j (Ne.symm hj) (by omega) (hk.trans e.symm)

/-- A step of CPU `k`: `st` changes at slot `x` at most. -/
theorem PInv.frame {s : Sys n} (h : PInv s) (k : Fin n) (c' : Cpu) (g' : Store) (x : Nat)
    (hst : ∀ i, i ≠ x → g' "st" i = s.g "st" i)
    (hpout : ∀ i, s.g "pout" i ≤ g' "pout" i)
    (hctr : s.g "ctr" 0 ≤ g' "ctr" 0)
    (hpins : ∀ i, g' "pin" i + s.g "pout" i + insN i (s.cpu k) =
      s.g "pin" i + g' "pout" i + insN i c')
    (hox : g' "st" x ≠ s.g "st" x → ∀ j, j ≠ k → owns (s.cpu j) ≠ x + 1)
    (hk1 : g' "st" x ≠ s.g "st" x → g' "st" x = 0 ∨ g' "st" x = 1 ∨ ¬ chkOf s x)
    (hchk : Checked c' →
      (Checked (s.cpu k) ∧ (s.cpu k).l "i" = c'.l "i") ∨ 1024 ≤ s.g "st" (c'.l "i"))
    (hown : owns c' = owns (s.cpu k) ∨ owns c' = 0 ∨ (owns c' = x + 1 ∧ s.g "st" x = 0))
    (hid : 1024 ≤ g' "st" x →
      g' "st" x = s.g "st" x ∨ (g' "st" x % 1024 = x ∧ g' "st" x / 1024 ≤ g' "ctr" 0))
    (hk : POK g' (chkOf s) c') :
    PInv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  -- a slot whose `st` is as it was, or that nobody else owns
  have hsame : ∀ j, j ≠ k → ∀ y, owns (s.cpu j) = y + 1 → g' "st" y = s.g "st" y := by
    intro j hj y ho
    by_cases hy : y = x
    · subst hy
      by_cases he : g' "st" y = s.g "st" y
      · exact he
      · exact absurd ho (hox he j hj)
    · exact hst y hy
  -- what is checked afterwards was checked, or is the stepping CPU's
  have hsub : ∀ i, chkOf (n := n) { g := g', cpu := upd s.cpu k c', ctx := s.ctx } i →
      chkOf s i ∨ (Checked c' ∧ c'.l "i" = i) := by
    rintro i ⟨j, hj⟩
    by_cases hjk : j = k
    · subst hjk; right; simpa [upd_apply] using hj
    · left; exact ⟨j, by simpa [upd_apply, hjk] using hj⟩
  refine ⟨fun j => ?_, fun i => ?_, ?_, fun i hi => ?_⟩
  · by_cases hjk : j = k
    · subst hjk
      simp only [upd_same]
      refine hk.other (fun _ => rfl) (Nat.le_refl _) (fun hq hn hc => ?_) (fun _ => rfl)
        (Nat.le_refl _) (fun _ h1 => h1)
      rcases hsub _ hc with h1 | h1
      · exact hn h1
      · exact quiet_not_checked hq h1.1
    · simp only [upd_apply, hjk, ite_false]
      have hj := h.cpu j
      refine hj.other (fun ho => hsame j hjk _ (owns_ownc ho)) (hpout _) (fun hq hn hc => ?_)
        (fun hh => hsame j hjk _ (owns_held hh)) hctr (fun hc h1 => ?_)
      · rcases hsub _ hc with h1 | h1
        · exact hn h1
        · have hcl := hj.claim (quiet_ownc hq)
          rcases hchk h1.1 with h2 | h2
          · exact hn ⟨k, h2.1, h2.2.trans h1.2⟩
          · rw [h1.2, hcl] at h2; omega
      · by_cases hy : (s.cpu j).l "i" = x
        · by_cases he : g' "st" x = s.g "st" x
          · rw [hy, he]; rw [hy] at h1; exact h1
          · rw [hy]
            rcases hk1 he with h2 | h2 | h2
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr h2)
            · exact absurd ⟨j, hc, hy⟩ h2
        · rw [hst _ hy]; exact h1
  · have h1 := h.pins i
    have h2 := cpuSum_upd s.cpu k c' (insN i)
    have h3 := hpins i
    have h4 := cpuSum_ge s.cpu (insN i) k
    show g' "pin" i = g' "pout" i + cpuSum (upd s.cpu k c') (insN i)
    omega
  · refine pair_upd (P := fun _ _ ca cb => owns ca ≠ 0 → owns ca ≠ owns cb) h.excl
      (fun b hb h0 e => ?_) (fun a ha h0 e => ?_)
    · rcases hown with h1 | h1 | h1
      · exact h.excl k b (Ne.symm hb) (by omega) (h1.symm.trans e)
      · exact h0 h1
      · exact (h.cpu b).owner_st (e.symm.trans h1.1) h1.2
    · rcases hown with h1 | h1 | h1
      · exact h.excl a k ha h0 (e.trans h1)
      · exact h0 (e.trans h1)
      · exact (h.cpu a).owner_st (e.trans h1.1) h1.2
  · show g' "st" i % 1024 = i ∧ g' "st" i / 1024 ≤ g' "ctr" 0
    have hi' : 1024 ≤ g' "st" i := hi
    by_cases hy : i = x
    · subst hy
      rcases hid hi' with h1 | h1
      · rw [h1] at hi' ⊢
        have := h.idok i hi'
        exact ⟨this.1, Nat.le_trans this.2 hctr⟩
      · exact h1
    · rw [hst i hy] at hi' ⊢
      have := h.idok i hi'
      exact ⟨this.1, Nat.le_trans this.2 hctr⟩

theorem cpuSum_init (i : Nat) : cpuSum (init n).cpu (insN i) = 0 :=
  cpuSum_eq_zero (fun c => by simp [init, insN, Inside])

theorem PInv_init : PInv (init n) := by
  refine ⟨fun k => ?_, fun i => ?_, fun a b _ h0 => ?_, fun i hi => ?_⟩
  · constructor <;> simp [init, OwnC, Quiet, Checked, held]
  · rw [cpuSum_init]; simp [init]
  · simp [init, owns, OwnC, held] at h0
  · simp [init] at hi

end Files.Sock
