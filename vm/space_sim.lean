-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.space_step
import concurrency.adaptive_call
import vm.tlb_untouched

/-!
# vm/space_sim.lean

The second half of the proof of vm/space.lean: the link to the TLB
machine of vm/tlb.lean (`Abs`, the simulation `sim`, `creachC_sim`) and
the headlines read off the program as the C has it (`unmap_clean_c`,
`destroy_clean_c`, `narrow_clean_c`). vm/space.lean holds the program,
its invariant and the step theorem over it; the two are separate
modules so that neither re-elaborates the other and neither holds the
other's proof terms in memory (HACKING.md, "Build times"). Read
vm/space.lean's docstring first: the words, the primitives, the test
program and the assumptions are there.

The permission of an entry is the second half of its word: `prm[v]`
is the HAL's `SPACE_PROT_*` code of the permission, and the machine's
`perm` array reads it by `permOfProt` (vm/space_prot.lean), so the
relation of the code `space_word` encodes to `Perm` is a theorem
there (`permOfWord_wordOf`). `space_map` writes the permission half
of its word, `prot`, while the entry is empty (pc 28, a stutter: `Abs`
reads the permission of a mapped entry only, and the machine's
permission of an empty entry is nobody's) and then the frame half (pc
29), which is the machine's `map` with `permOfProt prot` (`map_step`):
the map's own `prot` is the permission the machine maps with. The
narrowing is `narrow`, to read-only, to copy-on-write (read-only to
the machine) or to none, under the batch protocol, then, if the page
is to gain a right, `widen`; a change that only gives rights is
`widen` alone, copy-on-write to writable among them.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Space
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec
open Classical
open VM.Prot (permOfProt)

variable {n : Nat} {s : Sys n}

/-! ## The link to the TLB machine

A program state, read as a state of vm/tlb.lean. The pages are the
kernel root, which has no entries here (the kernel half's mappings are
kva.lean's business and this module never touches them), each space's
root with one table below it at index 0 (standing for the whole of the
space's user-half paging structures, which the HAL makes under the
space's lock and stage C frees), and the frames. The split is 1, so
page `v` of space `S` is the path `[0, v]`: a user path, owned by the
space. Which space a page belongs to is read off its number, as the
test program numbers them. -/

inductive KPage where
  | kroot
  | uroot (S : Nat)
  | utab (S : Nat)
  | frame (f : Nat)

/-! No `DecidableEq` for `KPage`: tlb.lean decides equality of pages
classically, and the `if`s this file states must carry the same
instance to be the machine's. -/

/-- Space `S` exists: the kernel space always; a CPU's own space from
its `space_create` (the step at pc 4) until its `space_half_free` (the
step at pc 114) sets `dead`. -/
def liveOf (s : Sys n) (S : Nat) : Prop :=
  S = 0 ∨ ∃ c : Fin n, (s.cpu c).id + 1 = S ∧ 4 < (s.cpu c).pc ∧ (s.cpu c).l "dead" = 0

theorem liveOf_congr {s s' : Sys n} (hid : ∀ c, (s'.cpu c).id = (s.cpu c).id)
    (hpc : ∀ c, 4 < (s'.cpu c).pc ↔ 4 < (s.cpu c).pc) (hdead : ∀ c, (s'.cpu c).l "dead" = (s.cpu c).l "dead")
    (S : Nat) : liveOf s' S ↔ liveOf s S := by simp [liveOf, hid, hpc, hdead]

/-- A step by `k` that keeps its id, its side of pc 4 and its `dead`
changes no space's existence. -/
theorem liveOf_upd {s : Sys n} {g' : Store} {k : Fin n} {c' : Cpu}
    (hid : c'.id = (s.cpu k).id) (hpc : 4 < c'.pc ↔ 4 < (s.cpu k).pc) (hdead : c'.l "dead" = (s.cpu k).l "dead")
    (S : Nat) : liveOf { s with g := g', cpu := upd s.cpu k c' } S ↔ liveOf s S := by
  refine liveOf_congr (fun c => ?_) (fun c => ?_) (fun c => ?_) S <;> simp only <;> by_cases hck : c = k
  all_goals first | (subst hck; simp [upd_same, hid, hpc, hdead]) | simp [upd_ne _ _ _ _ hck]

/-- Space `S`'s table is below its root: the kernel space's always;
a CPU's own while its space exists and its ghost `gone` is zero
(vm/space.lean, `trim`: 2 from the trim's detach to its cross-call's
return, 1 from there until a reserve makes a table again). -/
def tabOf (s : Sys n) (S : Nat) : Prop :=
  S = 0 ∨ ∃ c : Fin n, (s.cpu c).id + 1 = S ∧ 4 < (s.cpu c).pc ∧ (s.cpu c).l "dead" = 0 ∧ (s.cpu c).l "gone" = 0

/-- Space `S`'s table is detached by a trim in flight. -/
def detOf (s : Sys n) (S : Nat) : Prop :=
  ∃ c : Fin n, (s.cpu c).id + 1 = S ∧ 4 < (s.cpu c).pc ∧ (s.cpu c).l "dead" = 0 ∧ (s.cpu c).l "gone" = 2

theorem tabOf.live {s : Sys n} {S : Nat} (h : tabOf s S) : liveOf s S := by
  rcases h with h0 | ⟨c, hc, hpc, hd, -⟩
  · exact Or.inl h0
  · exact Or.inr ⟨c, hc, hpc, hd⟩

theorem detOf.live {s : Sys n} {S : Nat} (h : detOf s S) : liveOf s S := by
  obtain ⟨c, hc, hpc, hd, -⟩ := h
  exact Or.inr ⟨c, hc, hpc, hd⟩

/-- The spaces and their tables are the same in two states. -/
abbrev Same (s s' : Sys n) : Prop :=
  ∀ S, (liveOf s' S ↔ liveOf s S) ∧ (tabOf s' S ↔ tabOf s S) ∧ (detOf s' S ↔ detOf s S)

theorem same_congr {s s' : Sys n} (hid : ∀ c, (s'.cpu c).id = (s.cpu c).id)
    (hpc : ∀ c, 4 < (s'.cpu c).pc ↔ 4 < (s.cpu c).pc) (hdead : ∀ c, (s'.cpu c).l "dead" = (s.cpu c).l "dead")
    (hgone : ∀ c, (s'.cpu c).l "gone" = (s.cpu c).l "gone") : Same s s' :=
  fun S => ⟨liveOf_congr hid hpc hdead S, by simp [tabOf, hid, hpc, hdead, hgone], by simp [detOf, hid, hpc, hdead, hgone]⟩

/-- A step by `k` that keeps its id, its side of pc 4, its `dead` and
its `gone` changes no space's existence and no table's state. -/
theorem same_upd {s : Sys n} {g' : Store} {k : Fin n} {c' : Cpu}
    (hid : c'.id = (s.cpu k).id) (hpc : 4 < c'.pc ↔ 4 < (s.cpu k).pc) (hdead : c'.l "dead" = (s.cpu k).l "dead")
    (hgone : c'.l "gone" = (s.cpu k).l "gone") : Same s { s with g := g', cpu := upd s.cpu k c' } := by
  refine same_congr (fun c => ?_) (fun c => ?_) (fun c => ?_) (fun c => ?_) <;> simp only <;> by_cases hck : c = k
  all_goals first | (subst hck; simp [upd_same, hid, hpc, hdead, hgone]) | simp [upd_ne _ _ _ _ hck]

set_option hygiene false in
/-- Which spaces exist, and which have their tables, after a plain
step by `k`: the same. For either goal: the three together (`Same`),
or one space's existence. -/
macro "sp_hl " hp:ident : tactic =>
  `(tactic| first
     | (refine same_upd ?_ ?_ ?_ ?_
        · rfl
        · (try split) <;> simp [$hp:ident]
        · simp [upd_apply]
        · simp [upd_apply])
     | ((try intro S)
        refine liveOf_upd ?_ ?_ ?_ _
        · rfl
        · (try split) <;> simp [$hp:ident]
        · simp [upd_apply]))

/-- The tables: an existing space's root names its table at index 0
while the table is there (`tabOf`);
the table's entry `v` names the frame `pte[v]` when `v` is the space's
page and there is one. A space that does not exist has no table and
its root no entries; nor has the root of a space whose table a trim
has detached or freed. -/
noncomputable def memOf (s : Sys n) : KPage → Nat → Option KPage
  | .uroot S, i => if i = 0 ∧ tabOf s S then some (.utab S) else none
  | .utab S, v => if liveOf s S ∧ spaceOf v = S ∧ s.g "pte" v ≠ 0 then some (.frame (s.g "pte" v)) else none
  | _, _ => none

/-- `pte[v] = f` for some entry of an existing space: `f` is reachable. -/
def mappedIn (s : Sys n) (f : Nat) : Prop := f ≠ 0 ∧ ∃ v, liveOf s (spaceOf v) ∧ s.g "pte" v = f

/-- The record of the frame's space names it (a slot below the count
and below the record's capacity). -/
def inRec (s : Sys n) (f : Nat) : Prop :=
  ∃ i, i < s.g "opn" (spaceOf f) ∧ i < 16 ∧ s.g "opframe" (spaceOf f * 16 + i) = f

/-- The status: a frame is reachable when some entry names it, detached
by its space's user half when the space's record does and no entry,
free otherwise; a space's root is reachable while the space exists
and free after; its table is reachable while it is below the root,
detached by the space's user half from a trim's detach to its
completion, and free otherwise. -/
noncomputable def statusOf (s : Sys n) : KPage → Status Nat
  | .frame f => if mappedIn s f then .reachable
                else if f ≠ 0 ∧ inRec s f then .detached (.user (spaceOf f)) else .free
  | .uroot S => if liveOf s S then .reachable else .free
  | .utab S => if tabOf s S then .reachable else if detOf s S then .detached (.user S) else .free
  | .kroot => .reachable

/-- The space CPU `c` is joining, off its ghost word: none when the
word is empty or names the space it has loaded (the switch's second
store has happened or the switch was to the loaded space). -/
def joinedSp (s : Sys n) (c : Fin n) : Option Nat :=
  if s.g "joined" c.val = 0 ∨ s.g "joined" c.val = s.g "cr3" c.val + 1 then none
  else some (s.g "joined" c.val - 1)

/-- The entries a batch has cleared so far, from the pc and the loop
counter of its CPU. -/
def clearedOf (c : Cpu) : Nat :=
  if (54 ≤ c.pc ∧ c.pc ≤ 63) ∨ c.pc = 67 ∨ (68 ≤ c.pc ∧ c.pc ≤ 70) then c.l "i"
  else if 64 ≤ c.pc ∧ c.pc ≤ 66 then c.l "i" + 1 else 0

/-- The phase of the batch, from the pc of its CPU: 1 (written) from
the first clear to the cross-call, 3 (every member has acknowledged)
after it, 0 when no entry is cleared yet or the batch is done. The
cross-call is the snapshot and the acknowledgements at once. A
narrowing is a batch of one entry: written from its store (pc 178) to
the cross-call (pc 180), acknowledged at pc 181 where it is done. A
trim is a batch of one entry too, the root's: written from its
detach (pc 215) to the cross-call (pc 217), acknowledged at pc 218
where it is done. -/
def phaseOf (c : Cpu) : Nat :=
  if 54 ≤ c.pc ∧ c.pc ≤ 69 then (if clearedOf c = 0 then 0 else 1)
  else if c.pc = 70 then 3
  else if 179 ≤ c.pc ∧ c.pc ≤ 180 then 1
  else if c.pc = 181 then 3
  else if 216 ≤ c.pc ∧ c.pc ≤ 217 then 1
  else if c.pc = 218 then 3 else 0

/-- The paths of the batch: the cleared pages of the run, in order; the
narrowed page's for a narrowing; the table's for a trim. -/
def pathsOf (c : Cpu) : List Path :=
  if 179 ≤ c.pc ∧ c.pc ≤ 181 then [[0, pg c.id 0]]
  else if 216 ≤ c.pc ∧ c.pc ≤ 218 then [[0]]
  else (List.range (clearedOf c)).map (fun j => [0, pg c.id j])

/-- The owner's operation, for the CPU that owns the space, agrees
with the program. -/
def OpsOK (c : Cpu) (o : Option (Op (Fin n))) : Prop :=
  (o = none ∧ phaseOf c = 0) ∨
  (phaseOf c = 1 ∧ o = some { paths := pathsOf c, phase := .written }) ∨
  (∃ r, phaseOf c = 3 ∧ (∀ c', ¬ r c') ∧ o = some { paths := pathsOf c, phase := .flushing r })

/-- `st` is the program state `s` with some TLB contents. -/
structure Abs (s : Sys n) (st : St KPage Nat (Fin n)) : Prop where
  split : st.split = 1
  root : ∀ S, st.root S = .uroot S
  kroot : st.kroot = .kroot
  mem : st.mem = memOf s
  cr3 : ∀ c, st.cr3 c = s.g "cr3" c.val
  joined : ∀ c, st.joined c = joinedSp s c
  cpuset : ∀ S c, st.cpuset S c ↔ (st.cr3 c = S ∨ st.joined c = some S)
  status : st.status = statusOf s
  opsKern : st.ops .kern = none
  opsUser : ∀ c : Fin n, OpsOK (s.cpu c) (st.ops (.user ((s.cpu c).id + 1)))
  opsOther : ∀ S, (∀ c : Fin n, S ≠ (s.cpu c).id + 1) → st.ops (.user S) = none
  live : ∀ S, st.live S ↔ liveOf s S
  /-- The permission word of entry `v` is the entry's permission:
`prm[v]`, the HAL's `SPACE_PROT_*` code, read by `permOfProt`
(vm/space_prot.lean), while the entry is mapped: `space_map` writes
the permission half of an empty entry's word before the frame half,
and the machine's permission of an empty entry is nobody's. -/
  perm : ∀ v, s.g "pte" v ≠ 0 → st.perm (.utab (spaceOf v)) v = permOfProt (s.g "prm" v)

/-- The TLB machine's state for `s` with TLB contents `t`, no
operation in flight. -/
noncomputable def absOf (s : Sys n) (t : Fin n → Path → KPage → Perm → Prop) : St KPage Nat (Fin n) :=
  { split := 1, root := fun S => .uroot S, kroot := .kroot, mem := memOf s, cr3 := fun c => s.g "cr3" c.val,
    joined := fun c => joinedSp s c, cache := t,
    perm := fun P v => match P with | .utab _ => permOfProt (s.g "prm" v) | _ => Perm.ro,
    cpuset := fun S c => s.g "cr3" c.val = S ∨ joinedSp s c = some S,
    status := statusOf s, ops := fun _ => none, live := liveOf s }

theorem absOf_abs (hno : ∀ c, phaseOf (s.cpu c) = 0) (t : Fin n → Path → KPage → Perm → Prop) : Abs s (absOf s t) where
  split := rfl
  root := fun _ => rfl
  kroot := rfl
  mem := rfl
  cr3 := fun _ => rfl
  joined := fun _ => rfl
  cpuset := fun _ _ => Iff.rfl
  status := rfl
  opsKern := rfl
  opsUser := fun c => Or.inl ⟨rfl, hno c⟩
  opsOther := fun _ _ => rfl
  live := fun _ => Iff.rfl
  perm := fun _ _ => rfl

theorem inRec_init (f : Nat) : ¬ inRec (init n) f := fun ⟨_, h, _, _⟩ => by simp [init] at h

/-- Initially the kernel space alone exists. -/
theorem liveOf_init (S : Nat) : liveOf (init n) S ↔ S = 0 := by simp [liveOf, init]

/-- The machine's invariant holds of the initial program state with an
empty TLB: the kernel space exists, its root naming its empty table,
every other root and table is free, every CPU has the kernel space
loaded, every frame is free. -/
theorem abs_init_inv : VM.Inv (absOf (init n) (fun _ _ _ _ => False)) := by
  have hl0 : ∀ S, liveOf (init n) S ↔ S = 0 := liveOf_init
  have ht0 : ∀ S, tabOf (init n) S ↔ S = 0 := fun S => by simp [tabOf, init]
  have hdt0 : ∀ S, ¬ detOf (init n) S := fun S => by simp [detOf, init]
  have hm : ∀ f, ¬ mappedIn (init n) f := fun f ⟨a, _, _, b⟩ => a b.symm
  have hd : ∀ f, ¬ (f ≠ 0 ∧ inRec (init n) f) := fun f ⟨_, b⟩ => inRec_init f b
  have hfr : ∀ f, statusOf (init n) (.frame f) = .free := fun f => by simp only [statusOf, hm, hd, ite_false]
  have hsr : ∀ S, statusOf (init n) (.uroot S) = if S = 0 then .reachable else .free :=
    fun S => by simp only [statusOf, hl0]
  have hst : ∀ S, statusOf (init n) (.utab S) = if S = 0 then .reachable else .free :=
    fun S => by simp only [statusOf, ht0, hdt0, ite_false]
  have hmr : ∀ S i, memOf (init n) (.uroot S) i = if i = 0 ∧ S = 0 then some (.utab S) else none :=
    fun S i => by simp only [memOf, ht0]
  have hmt : ∀ S v, memOf (init n) (.utab S) v = none := fun S v => by simp [memOf, init]
  have hmo : ∀ P i x, memOf (init n) P i = some x → ∃ S, P = .uroot S ∧ i = 0 ∧ S = 0 ∧ x = .utab S := by
    intro P i x hP
    cases P with
    | uroot S =>
      rw [hmr] at hP
      split at hP
      · cases hP; rename_i hc; exact ⟨S, rfl, hc.1, hc.2, rfl⟩
      · cases hP
    | utab S => rw [hmt] at hP; cases hP
    | kroot => simp [memOf] at hP
    | frame f => simp [memOf] at hP
  have hnd : ∀ P o, statusOf (init n) P ≠ .detached o := by
    intro P o hP
    cases P with
    | frame f => rw [hfr] at hP; cases hP
    | kroot => simp [statusOf] at hP
    | uroot S => rw [hsr] at hP; split at hP <;> cases hP
    | utab S => rw [hst] at hP; split at hP <;> cases hP
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 20
  · intro c p x w h; exact h.elim
  · intro c p x h; exact absurd h (fun ⟨_, hw⟩ => hw)
  · intro c; exact Or.inl rfl
  · intro c S' h; exact Or.inr h
  · intro S c h
    rcases h with h | h
    · show liveOf (init n) S; rw [hl0]; exact h.symm
    · exfalso; simp [joinedSp, init] at h
  · intro S hl; show statusOf (init n) (.uroot S) = _; rw [hsr, ite_eq_left ((hl0 S).1 hl)]
  · rfl
  · intro P i x hP hx
    obtain ⟨S, rfl, -, hS, rfl⟩ := hmo P i x hx
    show statusOf (init n) (.utab S) = _; rw [hst, ite_eq_left hS]
  · intro P i x o hP hx; exact absurd hP (hnd P o)
  · intro P i x o hx ho; exact absurd ho (hnd x o)
  · intro x hx P i hP
    obtain ⟨S, rfl, -, hS, rfl⟩ := hmo P i x hP
    change statusOf (init n) (.utab S) = _ at hx
    rw [hst, ite_eq_left hS] at hx; cases hx
  · intro x hx i
    cases x with
    | kroot => simp [absOf, statusOf] at hx
    | uroot S =>
      change statusOf (init n) (.uroot S) = _ at hx
      rw [hsr] at hx
      split at hx
      · cases hx
      · rename_i hS; show memOf (init n) (.uroot S) i = none; rw [hmr]; simp [hS]
    | utab S => exact hmt S i
    | frame f => rfl
  · intro P i P' i' x hP hP'
    obtain ⟨S, rfl, rfl, hS, rfl⟩ := hmo P i x hP
    obtain ⟨S', hP'1, rfl, hS', hx⟩ := hmo P' i' _ hP'
    rw [hP'1]; subst hS; subst hS'; exact ⟨rfl, rfl⟩
  · intro S _ P i hP; obtain ⟨S', -, -, -, hx⟩ := hmo P i _ hP; cases hx
  · intro P i hP; obtain ⟨S', -, -, -, hx⟩ := hmo P i _ hP; cases hx
  · intro S S' _ _ h; simp only [absOf, KPage.uroot.injEq] at h; exact h
  · intro S _; simp [absOf]
  · intro op h; simp [absOf] at h
  · intro S op h; simp [absOf] at h
  · intro S op h; simp [absOf] at h
  · intro c p x w h; exact h.elim

/-! ### Stutters -/

theorem mappedIn_same {s s' : Sys n} (hg : ∀ v, s'.g "pte" v = s.g "pte" v) (hl : ∀ S, liveOf s' S ↔ liveOf s S)
    (f : Nat) : mappedIn s' f ↔ mappedIn s f := by simp [mappedIn, hg, hl]

theorem inRec_same {s s' : Sys n} (hopn : ∀ S, s'.g "opn" S = s.g "opn" S) (hopf : ∀ j, s'.g "opframe" j = s.g "opframe" j)
    (f : Nat) : inRec s' f ↔ inRec s f := by simp [inRec, hopn, hopf]

theorem memOf_same {s s' : Sys n} (hg : ∀ v, s'.g "pte" v = s.g "pte" v) (hl : Same s s') :
    memOf s' = memOf s := by
  funext pg i; cases pg <;> simp [memOf, hg, hl]

theorem statusOf_same {s s' : Sys n} (hg : ∀ v, s'.g "pte" v = s.g "pte" v) (hl : Same s s')
    (hopn : ∀ S, s'.g "opn" S = s.g "opn" S) (hopf : ∀ j, s'.g "opframe" j = s.g "opframe" j) :
    statusOf s' = statusOf s := by
  funext pg; cases pg with
  | frame f =>
    by_cases hmm : mappedIn s f
    · simp only [statusOf, hmm, (mappedIn_same hg (fun S => (hl S).1) f).2 hmm, ite_true]
    · simp only [statusOf, hmm, mt (mappedIn_same hg (fun S => (hl S).1) f).1 hmm, ite_false, inRec_same hopn hopf f]
  | kroot => rfl
  | uroot S => simp only [statusOf, hl]
  | utab S => simp only [statusOf, hl]

theorem joinedSp_same {s s' : Sys n} (hcr3 : ∀ c, s'.g "cr3" c = s.g "cr3" c) (hj : ∀ c, s'.g "joined" c = s.g "joined" c)
    (c : Fin n) : joinedSp s' c = joinedSp s c := by unfold joinedSp; rw [hcr3 c.val, hj c.val]

/-- `OpsOK` depends on the phase, the cleared count and the id alone. -/
theorem OpsOK.same {c c' : Cpu} {o : Option (Op (Fin n))} (h : OpsOK c o)
    (hph : phaseOf c' = phaseOf c) (hpa : pathsOf c' = pathsOf c) : OpsOK c' o := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨r, h1, h2, h3⟩
  · exact Or.inl ⟨h1, hph.trans h2⟩
  · exact Or.inr (Or.inl ⟨hph.trans h1, by rw [h2, hpa]⟩)
  · exact Or.inr (Or.inr ⟨r, hph.trans h1, h2, by rw [h3, hpa]⟩)

/-- The machine's state is unchanged by a program step that leaves the
entries, the records, every CPU's loaded and joined space, and every
CPU's phase and paths alone. -/
theorem Abs.stutter {s s' : Sys n} {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hpte : ∀ v, s'.g "pte" v = s.g "pte" v) (hprm : ∀ v, s.g "pte" v ≠ 0 → s'.g "prm" v = s.g "prm" v)
    (hopn : ∀ S, s'.g "opn" S = s.g "opn" S)
    (hopf : ∀ j, s'.g "opframe" j = s.g "opframe" j)
    (hcr3 : ∀ c, s'.g "cr3" c = s.g "cr3" c) (hjoined : ∀ c : Fin n, joinedSp s' c = joinedSp s c)
    (hl : Same s s')
    (hid : ∀ c, (s'.cpu c).id = (s.cpu c).id)
    (hph : ∀ c, phaseOf (s'.cpu c) = phaseOf (s.cpu c)) (hpa : ∀ c, pathsOf (s'.cpu c) = pathsOf (s.cpu c)) :
    Abs s' st :=
  ⟨hA.split, hA.root, hA.kroot, hA.mem.trans (memOf_same hpte hl).symm, fun c => (hA.cr3 c).trans (hcr3 c.val).symm,
   fun c => (hA.joined c).trans (hjoined c).symm, hA.cpuset,
   hA.status.trans (statusOf_same hpte hl hopn hopf).symm, hA.opsKern,
   fun c => by rw [hid]; exact (hA.opsUser c).same (hph c) (hpa c),
   fun S hS => hA.opsOther S (fun c => by rw [← hid]; exact hS c),
   fun S => (hA.live S).trans (hl S).1.symm,
   fun v hv => by
     have hv' : s.g "pte" v ≠ 0 := by rw [← hpte v]; exact hv
     exact (hA.perm v hv').trans (by rw [hprm v hv'])⟩

/-- The permission words unchanged, and no entry newly mapped: the
machine's permissions are the new state's. -/
theorem Abs.perm_same {s s' : Sys n} {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hprm : ∀ v, s'.g "prm" v = s.g "prm" v)
    (hpte : ∀ v, s.g "pte" v = 0 → s'.g "pte" v = 0 := by intro v hz; simp [Store.set_def, hz]) :
    ∀ v, s'.g "pte" v ≠ 0 → st.perm (.utab (spaceOf v)) v = permOfProt (s'.g "prm" v) :=
  fun v hv => (hA.perm v (fun hz => hv (hpte v hz))).trans (by rw [hprm v])

theorem pathsOf_same {c c' : Cpu} (hid : c'.id = c.id) (hcl : clearedOf c' = clearedOf c)
    (hw : ((179 ≤ c'.pc ∧ c'.pc ≤ 181) ↔ (179 ≤ c.pc ∧ c.pc ≤ 181)) ∧
          ((216 ≤ c'.pc ∧ c'.pc ≤ 218) ↔ (216 ≤ c.pc ∧ c.pc ≤ 218))) :
    pathsOf c' = pathsOf c := by
  unfold pathsOf
  by_cases h1 : 179 ≤ c'.pc ∧ c'.pc ≤ 181
  · have h2 := hw.1.1 h1
    simp only [h1, h2, hid, and_self, ite_true]
  · have h2 : ¬ (179 ≤ c.pc ∧ c.pc ≤ 181) := fun h => h1 (hw.1.2 h)
    by_cases h3 : 216 ≤ c'.pc ∧ c'.pc ≤ 218
    · have h4 := hw.2.1 h3
      simp only [h1, h2, h3, h4, and_self, ite_true, ite_false]
    · have h4 : ¬ (216 ≤ c.pc ∧ c.pc ≤ 218) := fun h => h3 (hw.2.2 h)
      simp only [h1, h2, h3, h4, hid, hcl, ite_false]

theorem phaseOf_same {c c' : Cpu} (hcl : clearedOf c' = clearedOf c)
    (h : (54 ≤ c'.pc ∧ c'.pc ≤ 69 ∧ 54 ≤ c.pc ∧ c.pc ≤ 69) ∨
         (¬ (54 ≤ c'.pc ∧ c'.pc ≤ 70) ∧ ¬ (54 ≤ c.pc ∧ c.pc ≤ 70) ∧
          ¬ (179 ≤ c'.pc ∧ c'.pc ≤ 181) ∧ ¬ (179 ≤ c.pc ∧ c.pc ≤ 181) ∧
          ¬ (216 ≤ c'.pc ∧ c'.pc ≤ 218) ∧ ¬ (216 ≤ c.pc ∧ c.pc ≤ 218)) ∨
         (c.pc = 53 ∧ c'.pc = 54 ∧ clearedOf c' = 0) ∨
         (179 ≤ c'.pc ∧ c'.pc ≤ 180 ∧ 179 ≤ c.pc ∧ c.pc ≤ 180) ∨
         (216 ≤ c'.pc ∧ c'.pc ≤ 217 ∧ 216 ≤ c.pc ∧ c.pc ≤ 217)) :
    phaseOf c' = phaseOf c := by
  unfold phaseOf
  rw [hcl]
  rcases h with ⟨a, b, d, e⟩ | ⟨a, b, d, e, f, g⟩ | ⟨a, b, d⟩ | ⟨a, b, d, e⟩ | ⟨a, b, d, e⟩
  · simp only [a, b, d, e, and_self, ite_true]
  · (repeat' split) <;> omega
  · rw [hcl] at d; rw [a, b]; simp [d]
  · (repeat' split) <;> omega
  · (repeat' split) <;> omega

/-- An `if` in function position, applied. -/
theorem sp_ite_app {α β : Type} {P : Prop} [Decidable P] (f g : α → β) (a : α) :
    (if P then f else g) a = if P then f a else g a := by split <;> rfl

set_option hygiene false in
/-- The cleared count and the phase after a plain step: by the pc. -/
macro "sp_cl " hpc:ident : tactic =>
  `(tactic| ((try simp only [clearedOf, upd_apply, String.reduceEq, ite_true, ite_false, $hpc:ident, Nat.reduceLeDiff,
                             Nat.reduceEqDiff, true_and, and_true, false_and, and_false, true_or, or_true, false_or,
                             or_false, ↓reduceIte, Nat.reduceAdd, not_true_eq_false, not_false_eq_true, ne_eq]) <;> omega))

set_option hygiene false in
/-- Close a stutter goal after `step_simp`: the post-state's entries,
records, switch words, phases and paths are the old ones. -/
macro "sp_stutter_with " hpc:ident tac:tactic : tactic =>
  `(tactic| (refine hA.stutter ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun c => ?_) (fun c => ?_)
             · intro v; first | (simp only [sp_ite_app]; simp [Store.set_def]) | simp [Store.set_def]
             · intro v; $tac
             · intro S; first | (simp only [sp_ite_app]; simp [Store.set_def]) | simp [Store.set_def]
             · intro j; first | (simp only [sp_ite_app]; simp [Store.set_def]) | simp [Store.set_def]
             · intro c; first | (simp only [sp_ite_app]; simp [Store.set_def]) | simp [Store.set_def]
             · intro c; apply joinedSp_same <;> intro c' <;>
                 first | (simp only [sp_ite_app]; simp [Store.set_def]) | simp [Store.set_def]
             · sp_hl $hpc
             · intro c; by_cases hck : c = k
               · subst hck; simp
               · simp [upd_ne _ _ _ _ hck]
             · by_cases hck : c = k
               · subst hck; simp only [upd_same]
                 (try split) <;> (apply phaseOf_same <;> sp_cl $hpc)
               · simp [upd_ne _ _ _ _ hck]
             · by_cases hck : c = k
               · subst hck; simp only [upd_same]
                 (try split) <;> (refine pathsOf_same rfl ?_ ⟨?_, ?_⟩ <;> sp_cl $hpc)
               · simp [upd_ne _ _ _ _ hck]))

set_option hygiene false in
/-- The same where the permission words are untouched too. -/
macro "sp_stutter " hpc:ident : tactic =>
  `(tactic| sp_stutter_with $hpc (first | (simp only [sp_ite_app]; simp [Store.set_def]) | simp [Store.set_def]))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
/-- A step by `k` from a pc that is none of the protocol's (the create
at 4, the entry write at 29, the record's writes at 61 and 62, the
clear at 63, the cross-call at 69, the done at 70, a switch's
exchanges at 80, 81 and 82 and, in the handler, at 148, 149 and 150,
the destroy at 114, the narrowing's store at 178, its cross-call at
180 and its done at 181, the widening's store at 186, the trim's detach at 215, its
cross-call at 217, its done at 218, the reserve at 225) is a stutter of
the machine; so is the store at 28, below. The rounds of a space's
thread and the eviction write `own` and `owe`, which the machine does
not see. -/
theorem stutter_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc ≠ 4 ∧ (s.cpu k).pc ≠ 28 ∧ (s.cpu k).pc ≠ 29 ∧ (s.cpu k).pc ≠ 61 ∧ (s.cpu k).pc ≠ 62 ∧ (s.cpu k).pc ≠ 63 ∧
          (s.cpu k).pc ≠ 69 ∧ (s.cpu k).pc ≠ 70 ∧ (s.cpu k).pc ≠ 80 ∧ (s.cpu k).pc ≠ 81 ∧ (s.cpu k).pc ≠ 82 ∧
          (s.cpu k).pc ≠ 114 ∧ (s.cpu k).pc ≠ 178 ∧ (s.cpu k).pc ≠ 180 ∧ (s.cpu k).pc ≠ 181 ∧
          (s.cpu k).pc ≠ 186 ∧ (s.cpu k).pc ≠ 148 ∧ (s.cpu k).pc ≠ 149 ∧ (s.cpu k).pc ≠ 150 ∧
          (s.cpu k).pc ≠ 215 ∧ (s.cpu k).pc ≠ 217 ∧ (s.cpu k).pc ≠ 218 ∧ (s.cpu k).pc ≠ 225) :
    Abs (step progA s k v) st := by
  have hk := h.cpu k
  by_cases h99 : 229 ≤ (s.cpu k).pc
  · have hnone : progA[(s.cpu k).pc]? = none := by
      rw [progA_eq]; apply List.getElem?_eq_none; simp; omega
    simp only [step, hnone]; exact hA
  -- the CAS pcs: the lock word's write is to an irrelevant word either way
  by_cases hcas : (s.cpu k).pc = 17 ∨ (s.cpu k).pc = 47 ∨ (s.cpu k).pc = 108 ∨ (s.cpu k).pc = 164 ∨ (s.cpu k).pc = 200
  · rcases hcas with hpc | hpc | hpc | hpc | hpc
    all_goals
      step_simp hpc progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
      by_cases e : s.g "owner" ((s.cpu k).l "l") = 0
      · simp only [e, eq_self_iff_true, ite_true]
        sp_stutter hpc
      · simp only [e, ite_false]
        sp_stutter hpc
  -- the two compare-and-swaps of a space's thread: `own` either way
  by_cases hcas : (s.cpu k).pc = 86 ∨ (s.cpu k).pc = 122
  · rcases hcas with hpc | hpc
    all_goals
      step_simp hpc progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
      by_cases e : s.g "own" ((s.cpu k).l "S") = 0
      · simp only [e, eq_self_iff_true, ite_true]
        sp_stutter hpc
      · simp only [e, ite_false]
        sp_stutter hpc
  pc_cases (s.cpu k).pc : 229 with hpc
  all_goals first
    | omega
    | (have hdead := hk.dead; omega)
    | (have hdead := hk.dead2; omega)
    | (have hdead := hk.dead3; omega)
    | (step_simp hpc progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
       sp_stutter hpc)

/-- pc 28, the permission half of the word `space_map` is about to
store: the entry is empty, so the machine, which gives an empty entry
no permission anyone reads, does not move. -/
theorem prm_map_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 28) : Abs (step progA s k v) st := by
  have hk := h.cpu k
  have he := hk.mapE (by omega)
  have hi := hk.mapI (by omega)
  have hpte : s.g "pte" (pg (s.cpu k).id ((s.cpu k).l "i")) = 0 := (hk.mapHi (by omega)).h _ (Nat.le_refl _) hi
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  simp only [he]
  sp_stutter_with hp (intro hv
                      have hne : v ≠ pg (s.cpu k).id ((s.cpu k).l "i") := fun e => hv (e ▸ hpte)
                      simp [Store.set_def, hne])

/-! ### The protocol's steps -/

/-- Not mapped when its own entry is empty. -/
theorem Inv.not_mapped (h : Inv s) (f : Nat) (hf : s.g "pte" f = 0) : ¬ mappedIn s f := by
  rintro ⟨hf0, v, -, hv⟩
  have := h.pte_unique v f hv hf0
  subst this; rw [hf] at hv; exact hf0 hv.symm

/-- This CPU's space exists while it is past its create with `dead` clear. -/
theorem Inv.live_own (_ : Inv s) (k : Fin n) (hpc : 4 < (s.cpu k).pc) (hd : (s.cpu k).l "dead" = 0) :
    liveOf s ((s.cpu k).id + 1) := Or.inr ⟨k, rfl, hpc, hd⟩

/-- This CPU's space has its table while `gone` is zero. -/
theorem Inv.tab_own (_ : Inv s) (k : Fin n) (hpc : 4 < (s.cpu k).pc) (hd : (s.cpu k).l "dead" = 0)
    (hg : (s.cpu k).l "gone" = 0) : tabOf s ((s.cpu k).id + 1) := Or.inr ⟨k, rfl, hpc, hd, hg⟩

/-- A space is one CPU's. -/
theorem Inv.own_cpu (h : Inv s) {c k : Fin n} (hc : (s.cpu c).id + 1 = (s.cpu k).id + 1) : c = k :=
  Fin.ext (by rw [← h.ids c, ← h.ids k]; omega)

theorem Inv.not_det (h : Inv s) (k : Fin n) (hg : (s.cpu k).l "gone" ≠ 2) : ¬ detOf s ((s.cpu k).id + 1) := by
  rintro ⟨c, hc, -, -, hg2⟩
  have := h.own_cpu hc; subst this; exact hg hg2

theorem Inv.not_tab (h : Inv s) (k : Fin n) (hg : (s.cpu k).l "gone" ≠ 0) : ¬ tabOf s ((s.cpu k).id + 1) := by
  rintro (h0 | ⟨c, hc, -, -, hg0⟩)
  · omega
  · have := h.own_cpu hc; subst this; exact hg hg0

/-- The table of this CPU's space is there wherever its run is mapped. -/
theorem Inv.tab_mapped (h : Inv s) (k : Fin n) (hpc : 4 < (s.cpu k).pc) (hd : (s.cpu k).l "dead" = 0)
    (hheld : (s.cpu k).l "held" = 0) : tabOf s ((s.cpu k).id + 1) :=
  h.tab_own k hpc hd (by have := (h.cpu k).goneHeld; omega)

/-- The walk to a space's table while it is there, and the owner of a path below it. -/
theorem parent_utab {st : St KPage Nat (Fin n)} (hA : Abs s st) (S j : Nat) (ht : tabOf s S) :
    st.parent S [0] j = some (.utab S) := by
  simp [St.parent, VM.hd, St.base, hA.split, hA.root, hA.mem, walkFrom, memOf, ht]

theorem ownerOf_user {st : St KPage Nat (Fin n)} (hA : Abs s st) (S j : Nat) :
    st.ownerOf S [0, j] = .user S := by
  simp [St.ownerOf, hA.split]

/-- A frame's subtree is itself. -/
theorem inSub_frame (m : KPage → Nat → Option KPage) (hm : ∀ f i, m (.frame f) i = none) (f : Nat) (y : KPage) :
    inSub m (.frame f) y ↔ y = .frame f := by
  constructor
  · rintro ⟨r, hr⟩
    cases r with
    | nil => simp [walkFrom] at hr; exact hr.symm
    | cons i r' => simp [walkFrom, hm] at hr
  · rintro rfl; exact ⟨[], rfl⟩

/-! The tables and statuses after each write, stated on any `s'` whose
words are the old ones but for the write. -/

theorem mappedIn_set {s s' : Sys n} (a w : Nat) (hg : ∀ v, s'.g "pte" v = if v = a then w else s.g "pte" v)
    (hl : ∀ S, liveOf s' S ↔ liveOf s S) (hla : liveOf s (spaceOf a))
    (f : Nat) : mappedIn s' f ↔ f ≠ 0 ∧ (f = w ∨ ∃ v, v ≠ a ∧ liveOf s (spaceOf v) ∧ s.g "pte" v = f) := by
  constructor
  · rintro ⟨hf, v, hlv, hv⟩
    rw [hg] at hv
    rw [hl] at hlv
    refine ⟨hf, ?_⟩
    by_cases hva : v = a
    · left; simp only [hva, ite_true] at hv; exact hv.symm
    · right; simp only [hva, ite_false] at hv; exact ⟨v, hva, hlv, hv⟩
  · rintro ⟨hf, hw | ⟨v, hva, hlv, hv⟩⟩
    · exact ⟨hf, a, (hl _).2 hla, by rw [hg]; simp [hw]⟩
    · exact ⟨hf, v, (hl _).2 hlv, by rw [hg]; simp [hva, hv]⟩

/-- After `map`: entry `a` of its space's table names frame `a`. -/
theorem memOf_map {s s' : Sys n} (a : Nat) (ha : a ≠ 0) (hg : ∀ v, s'.g "pte" v = if v = a then a else s.g "pte" v)
    (hl : Same s s') (hla : liveOf s (spaceOf a)) :
    memOf s' = fun pg i => if pg = .utab (spaceOf a) ∧ i = a then some (.frame a) else memOf s pg i := by
  funext pg i
  cases pg with
  | utab S =>
    simp only [memOf, hg, hl]
    by_cases hi : i = a
    · subst hi
      by_cases hS : spaceOf i = S
      · subst hS; simp [ha, hla]
      · simp [hS, Ne.symm hS]
    · simp [hi]
  | uroot S => simp [memOf, hl]
  | kroot => simp [memOf]
  | frame f => simp [memOf]

theorem statusOf_map {s s' : Sys n} (a : Nat) (ha : a ≠ 0) (hpte : s.g "pte" a = 0)
    (hg : ∀ v, s'.g "pte" v = if v = a then a else s.g "pte" v)
    (hl : Same s s') (hla : liveOf s (spaceOf a))
    (hopn : ∀ S, s'.g "opn" S = s.g "opn" S) (hopf : ∀ j, s'.g "opframe" j = s.g "opframe" j)
    (y : KPage) : statusOf s' y = if y = .frame a then .reachable else statusOf s y := by
  cases y with
  | frame f =>
    by_cases hf : f = a
    · subst hf
      have hm : mappedIn s' f := (mappedIn_set f f hg (fun S => (hl S).1) hla f).2 ⟨ha, Or.inl rfl⟩
      simp [statusOf, hm]
    · have hm : mappedIn s' f ↔ mappedIn s f := by
        rw [mappedIn_set a a hg (fun S => (hl S).1) hla f]
        constructor
        · rintro ⟨hf0, hfa | ⟨v, _, hlv, hv⟩⟩
          · exact absurd hfa hf
          · exact ⟨hf0, v, hlv, hv⟩
        · rintro ⟨hf0, v, hlv, hv⟩
          refine ⟨hf0, Or.inr ⟨v, ?_, hlv, hv⟩⟩
          rintro rfl; rw [hpte] at hv; exact hf0 hv.symm
      simp only [KPage.frame.injEq, hf, ite_false, statusOf, inRec_same hopn hopf f]
      by_cases hmm : mappedIn s f
      · simp only [hmm, hm.2 hmm, ite_true]
      · simp only [hmm, mt hm.1 hmm, ite_false]
  | kroot => simp [statusOf]
  | uroot S => simp [statusOf, hl]
  | utab S => simp [statusOf, hl]

/-- After the clear: entry `a` of its space's table is empty. -/
theorem memOf_unmap {s s' : Sys n} (a : Nat) (hg : ∀ v, s'.g "pte" v = if v = a then 0 else s.g "pte" v)
    (hl : Same s s') :
    memOf s' = fun pg i => if pg = .utab (spaceOf a) ∧ i = a then none else memOf s pg i := by
  funext pg i
  cases pg with
  | utab S =>
    simp only [memOf, hg, hl]
    by_cases hi : i = a
    · subst hi
      by_cases hS : spaceOf i = S
      · subst hS; simp
      · simp [hS, Ne.symm hS]
    · simp [hi]
  | uroot S => simp [memOf, hl]
  | kroot => simp [memOf]
  | frame f => simp [memOf]

/-- After the clear of page `a`, which its space's record names: `a`
is detached by that space, nothing else changes. -/
theorem statusOf_unmap {s s' : Sys n} (h : Inv s) (a : Nat) (ha : a ≠ 0) (hpte : s.g "pte" a = a)
    (hg : ∀ v, s'.g "pte" v = if v = a then 0 else s.g "pte" v)
    (hl : Same s s') (hla : liveOf s (spaceOf a))
    (hopn : ∀ S, s'.g "opn" S = s.g "opn" S) (hopf : ∀ j, s'.g "opframe" j = s.g "opframe" j)
    (hrec : inRec s a) (y : KPage) :
    statusOf s' y = if y = .frame a then .detached (.user (spaceOf a)) else statusOf s y := by
  cases y with
  | frame f =>
    by_cases hf : f = a
    · subst hf
      have hm : ¬ mappedIn s' f := by
        rw [mappedIn_set f 0 hg (fun S => (hl S).1) hla f]
        rintro ⟨hf0, h0 | ⟨v, hvf, -, hv⟩⟩
        · exact hf0 h0
        · exact hvf (h.pte_unique v f hv hf0)
      have hr : inRec s' f := (inRec_same hopn hopf f).2 hrec
      simp [statusOf, hm, hr, ha]
    · have hm : mappedIn s' f ↔ mappedIn s f := by
        rw [mappedIn_set a 0 hg (fun S => (hl S).1) hla f]
        constructor
        · rintro ⟨hf0, h0 | ⟨v, _, hlv, hv⟩⟩
          · exact absurd h0 hf0
          · exact ⟨hf0, v, hlv, hv⟩
        · rintro ⟨hf0, v, hlv, hv⟩
          refine ⟨hf0, Or.inr ⟨v, ?_, hlv, hv⟩⟩
          rintro rfl; rw [hpte] at hv; exact hf hv.symm
      simp only [KPage.frame.injEq, hf, ite_false, statusOf, inRec_same hopn hopf f]
      by_cases hmm : mappedIn s f
      · simp only [hmm, hm.2 hmm, ite_true]
      · simp only [hmm, mt hm.1 hmm, ite_false]
  | kroot => simp [statusOf]
  | uroot S => simp [statusOf, hl]
  | utab S => simp [statusOf, hl]

/-- A write to a slot of space `S`'s record at or beyond its count
changes no status. -/
theorem statusOf_slot {s s' : Sys n} (S i w : Nat) (hi : s.g "opn" S ≤ i) (hi16 : i < 16)
    (hg : ∀ v, s'.g "pte" v = s.g "pte" v) (hl : Same s s')
    (hopn : ∀ S', s'.g "opn" S' = s.g "opn" S')
    (hopf : ∀ j, s'.g "opframe" j = if j = S * 16 + i then w else s.g "opframe" j) : statusOf s' = statusOf s := by
  have hr : ∀ f, inRec s' f ↔ inRec s f := by
    intro f; unfold inRec; simp only [hopn]
    constructor
    · rintro ⟨j, hj, hj16, hjf⟩; rw [hopf] at hjf
      have : spaceOf f * 16 + j ≠ S * 16 + i := by
        intro e
        have h1 : spaceOf f = S := by omega
        have h2 : j = i := by omega
        subst h1 h2; omega
      simp only [this, ite_false] at hjf; exact ⟨j, hj, hj16, hjf⟩
    · rintro ⟨j, hj, hj16, hjf⟩; refine ⟨j, hj, hj16, ?_⟩; rw [hopf]
      have : spaceOf f * 16 + j ≠ S * 16 + i := by
        intro e
        have h1 : spaceOf f = S := by omega
        have h2 : j = i := by omega
        subst h1 h2; omega
      simp only [this, ite_false]; exact hjf
  funext y
  cases y with
  | frame f =>
    have hm := mappedIn_same hg (fun S => (hl S).1) f
    simp only [statusOf, hr f]
    by_cases hmm : mappedIn s f
    · simp only [hmm, hm.2 hmm, ite_true]
    · simp only [hmm, mt hm.1 hmm, ite_false]
  | kroot => rfl
  | uroot S => simp only [statusOf, hl]
  | utab S => simp only [statusOf, hl]

/-- Space `S`'s count grows by a slot whose frame is still mapped: no
status changes. -/
theorem statusOf_grow {s s' : Sys n} (S i a : Nat) (hcnt : s.g "opn" S = i) (hslot : s.g "opframe" (S * 16 + i) = a)
    (ha : a ≠ 0) (hpte : s.g "pte" a = a) (hla : liveOf s (spaceOf a))
    (hg : ∀ v, s'.g "pte" v = s.g "pte" v) (hl : Same s s')
    (hopn : ∀ S', s'.g "opn" S' = if S' = S then i + 1 else s.g "opn" S')
    (hopf : ∀ j, s'.g "opframe" j = s.g "opframe" j) : statusOf s' = statusOf s := by
  funext y
  cases y with
  | frame f =>
    have hm := mappedIn_same hg (fun S => (hl S).1) f
    simp only [statusOf]
    by_cases hmm : mappedIn s f
    · simp only [hmm, hm.2 hmm, ite_true]
    · have hfa : f ≠ a := fun e => hmm (by rw [e]; exact ⟨ha, a, hla, hpte⟩)
      have hr : inRec s' f ↔ inRec s f := by
        unfold inRec; simp only [hopn, hopf]
        by_cases hS : spaceOf f = S
        · simp only [hS, ite_true, hcnt]
          constructor
          · rintro ⟨j, hj, hj16, hjf⟩
            have : j ≠ i := fun e => hfa (by rw [← hjf, e, hslot])
            exact ⟨j, by omega, hj16, hjf⟩
          · rintro ⟨j, hj, hj16, hjf⟩; exact ⟨j, by omega, hj16, hjf⟩
        · simp only [hS, ite_false]
      simp only [hmm, mt hm.1 hmm, ite_false, hr]
  | kroot => rfl
  | uroot S => simp only [statusOf, hl]
  | utab S => simp only [statusOf, hl]

/-- After space `S`'s `done`: its detached frames are free; the machine
also clears the detached pages' entries, of which a frame has none. -/
theorem statusOf_done {s s' : Sys n} (S : Nat) (hg : ∀ v, s'.g "pte" v = s.g "pte" v)
    (hl : Same s s')
    (hopn : ∀ S', s'.g "opn" S' = if S' = S then 0 else s.g "opn" S') (hopf : ∀ j, s'.g "opframe" j = s.g "opframe" j)
    (hnd : ¬ detOf s S) :
    statusOf s' = fun y => if statusOf s y = .detached (.user S) then .free else statusOf s y := by
  funext y
  cases y with
  | frame f =>
    have hm := mappedIn_same hg (fun S => (hl S).1) f
    by_cases hmm : mappedIn s f
    · simp [statusOf, hmm, hm.2 hmm]
    · simp only [statusOf, hmm, mt hm.1 hmm, ite_false]
      by_cases hS : spaceOf f = S
      · have h2 : ¬ (f ≠ 0 ∧ inRec s' f) := fun ⟨_, j, hj, _, _⟩ => by rw [hopn, hS] at hj; simp at hj
        simp only [h2, ite_false]
        by_cases hd : f ≠ 0 ∧ inRec s f
        · simp [hd, hS]
        · simp [hd]
      · have hr : inRec s' f ↔ inRec s f := by unfold inRec; simp [hopn, hopf, hS]
        simp only [hr]
        by_cases hd : f ≠ 0 ∧ inRec s f
        · simp [hd, hS]
        · simp [hd]
  | kroot => simp [statusOf]
  | uroot S' => simp only [statusOf, hl]; split <;> simp
  | utab S' =>
    simp only [statusOf, hl]
    by_cases ht : tabOf s S'
    · simp [ht]
    · by_cases hd : detOf s S'
      · have hne : S' ≠ S := fun e => hnd (e ▸ hd)
        simp [ht, hd, hne]
      · simp [ht, hd]

theorem memOf_done {s s' : Sys n} (S : Nat) (hg : ∀ v, s'.g "pte" v = s.g "pte" v)
    (hl : Same s s') (hnd : ¬ detOf s S) :
    (fun pg i => if statusOf s pg = .detached (.user S) then none else memOf s pg i) = memOf s' := by
  funext pg i
  rw [memOf_same hg hl]
  cases pg with
  | frame f => simp [memOf]
  | kroot => simp [statusOf]
  | uroot S' => simp only [statusOf]; split <;> simp
  | utab S' =>
    simp only [statusOf]
    by_cases ht : tabOf s S'
    · simp [ht]
    · by_cases hd : detOf s S'
      · have hne : S' ≠ S := fun e => hnd (e ▸ hd)
        simp [ht, hd, hne]
      · simp [ht, hd]

theorem ids_same (s : Sys n) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id) :
    ∀ c, (upd s.cpu k c' c).id = (s.cpu c).id := by
  intro c
  by_cases hck : c = k
  · subst hck; simp [upd_same, hid]
  · simp [upd_ne _ _ _ _ hck]

/-- The operations after a step by `k` that leaves its phase and
paths alone, stated for the record's fields. -/
theorem ops_same {s s' : Sys n} {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hid : ∀ c, (s'.cpu c).id = (s.cpu c).id)
    (hph : ∀ c, phaseOf (s'.cpu c) = phaseOf (s.cpu c)) (hpa : ∀ c, pathsOf (s'.cpu c) = pathsOf (s.cpu c)) :
    (∀ c : Fin n, OpsOK (s'.cpu c) (st.ops (.user ((s'.cpu c).id + 1)))) ∧
    (∀ S, (∀ c : Fin n, S ≠ (s'.cpu c).id + 1) → st.ops (.user S) = none) :=
  ⟨fun c => by rw [hid]; exact (hA.opsUser c).same (hph c) (hpa c),
   fun S hS => hA.opsOther S (fun c => by rw [← hid]; exact hS c)⟩

/-- pc 29, the entry write: tlb.lean's `map`. -/
theorem map_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 29) : ∃ st', VM.Step st st' ∧ Abs (step progA s k v) st' := by
  have hk := h.cpu k
  have he := hk.mapE (by omega)
  have hw := hk.mapW (Or.inr hp)
  have hi := hk.mapI (by omega)
  have hpte : s.g "pte" (pg (s.cpu k).id ((s.cpu k).l "i")) = 0 := (hk.mapHi (by omega)).h _ (Nat.le_refl _) hi
  have hop0 : s.g "opn" ((s.cpu k).id + 1) = 0 := hk.opnZero (by omega)
  have hnm := h.not_mapped _ hpte
  have hsp := spaceOf_pg (s.cpu k).id ((s.cpu k).l "i") hi
  have hlive := h.live_own k (by omega) (hk.dead0 (by omega))
  have hfree : st.status (.frame (pg (s.cpu k).id ((s.cpu k).l "i"))) = .free := by
    have h2 : ¬ (pg (s.cpu k).id ((s.cpu k).l "i") ≠ 0 ∧ inRec s (pg (s.cpu k).id ((s.cpu k).l "i"))) :=
      fun ⟨_, j, hj, _, _⟩ => by rw [hsp, hop0] at hj; omega
    rw [hA.status]; simp only [statusOf, hnm, h2, ite_false]
  refine ⟨_, VM.Step.map ((s.cpu k).id + 1) [0] (pg (s.cpu k).id ((s.cpu k).l "i")) (.utab ((s.cpu k).id + 1))
            (.frame (pg (s.cpu k).id ((s.cpu k).l "i"))) (permOfProt (s.g "prm" (pg (s.cpu k).id ((s.cpu k).l "i"))))
            (parent_utab hA _ _ (h.tab_own k (by omega) (hk.dead0 (by omega)) (hk.mapGone (by omega)))) ?_ hfree
            (fun h => by cases h)
            ((hA.live _).2 hlive), ?_⟩
  · rw [hA.mem]; simp [memOf, hpte]
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  simp only [he, hw]
  refine ⟨hA.split, hA.root, hA.kroot, ?_, hA.cr3, hA.joined, hA.cpuset, ?_, hA.opsKern, ?_, ?_, ?_, ?_⟩
  · rw [hA.mem, ← hsp]
    refine (memOf_map (pg (s.cpu k).id ((s.cpu k).l "i")) (pg_pos _ _) (fun v => by simp [Store.set_def]) ?_
      (hsp ▸ hlive)).symm
    sp_hl hp
  · funext y
    rw [hA.status]
    refine (statusOf_map (pg (s.cpu k).id ((s.cpu k).l "i")) (pg_pos _ _) hpte ?_ ?_ (hsp ▸ hlive) ?_ ?_ y).symm
    · intro v; simp [Store.set_def]
    · sp_hl hp
    · intro S; simp [Store.set_def]
    · intro j; simp [Store.set_def]
  rotate_left 2
  · intro S; refine (hA.live S).trans (Iff.symm ?_); sp_hl hp
  · intro v hv
    by_cases hc : v = pg (s.cpu k).id ((s.cpu k).l "i")
    · subst hc
      show (if KPage.utab (spaceOf (pg (s.cpu k).id ((s.cpu k).l "i"))) = KPage.utab ((s.cpu k).id + 1) ∧
              pg (s.cpu k).id ((s.cpu k).l "i") = pg (s.cpu k).id ((s.cpu k).l "i")
            then permOfProt (s.g "prm" (pg (s.cpu k).id ((s.cpu k).l "i"))) else _) = _
      rw [ite_eq_left ⟨by rw [hsp], rfl⟩]
      simp [Store.set_def]
    · show (if KPage.utab (spaceOf v) = KPage.utab ((s.cpu k).id + 1) ∧ v = pg (s.cpu k).id ((s.cpu k).l "i")
            then permOfProt (s.g "prm" (pg (s.cpu k).id ((s.cpu k).l "i"))) else st.perm (.utab (spaceOf v)) v) = _
      rw [ite_eq_right (fun hh => hc hh.2)]
      have hv0 : s.g "pte" v ≠ 0 := by simpa [Store.set_def, hc] using hv
      exact (hA.perm v hv0).trans (by simp [Store.set_def])
  all_goals
    first
    | refine (ops_same hA (fun c => ?_) (fun c => ?_) (fun c => ?_)).1
    | refine (ops_same hA (fun c => ?_) (fun c => ?_) (fun c => ?_)).2
  all_goals
    by_cases hck : c = k
    · subst hck
      first
      | (simp only [upd_same]; done)
      | (simp only [upd_same]; apply phaseOf_same <;> simp [clearedOf, hp])
      | (simp only [upd_same]; refine pathsOf_same rfl ?_ ?_ <;> simp [clearedOf, hp])
    · simp [upd_ne _ _ _ _ hck]

/-- A space of no CPU, read through the updated CPUs and the old. -/
theorem ne_ids_upd {s : Sys n} {k : Fin n} {c' : Cpu} {S : Nat}
    (hS : ∀ c : Fin n, S ≠ (upd s.cpu k c' c).id + 1) (hid : c'.id = (s.cpu k).id) : ∀ c : Fin n, S ≠ (s.cpu c).id + 1 := by
  intro c; have := hS c
  by_cases hck : c = k
  · subst hck; simp only [upd_same, hid] at this; exact this
  · simp only [upd_ne _ _ _ _ hck] at this; exact this

set_option hygiene false in
/-- The operations after a step by `k` at a pc that leaves its phase
and paths alone (the two obligations of `Abs` about `ops`). -/
macro "sp_ops " hp:ident : tactic =>
  `(tactic| (all_goals
               first
               | refine (ops_same hA (fun c => ?_) (fun c => ?_) (fun c => ?_)).1
               | refine (ops_same hA (fun c => ?_) (fun c => ?_) (fun c => ?_)).2
             all_goals
               by_cases hck : c = k
               · subst hck
                 first
                 | (simp only [upd_same]; done)
                 | (simp only [upd_same]; apply phaseOf_same <;> simp [clearedOf, $hp:ident])
                 | (simp only [upd_same]; refine pathsOf_same rfl ?_ ⟨?_, ?_⟩ <;> simp [clearedOf, $hp:ident])
               · simp [upd_ne _ _ _ _ hck]))

/-- pc 61, the slot's store: a stutter; the slot is beyond the count. -/
theorem opset_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 61) : Abs (step progA s k v) st := by
  have hk := h.cpu k
  have hf := hk.unF (by omega)
  have hS := hk.sp (by omega)
  have hi := hk.unI (by omega)
  have hopn := hk.unOpn (by omega)
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  simp only [hf, hS]
  refine ⟨hA.split, hA.root, hA.kroot, ?_, hA.cr3, hA.joined, hA.cpuset, ?_, hA.opsKern, ?_, ?_, ?_,
          hA.perm_same (fun v => by simp [Store.set_def])⟩
  · rw [hA.mem]; refine (memOf_same ?_ ?_).symm
    · intro v; simp [Store.set_def]
    · sp_hl hp
  · rw [hA.status]
    refine (statusOf_slot ((s.cpu k).id + 1) ((s.cpu k).l "i") (pg (s.cpu k).id ((s.cpu k).l "i"))
              (Nat.le_of_eq hopn) (by omega) ?_ ?_ ?_ ?_).symm
    · intro v; simp [Store.set_def]
    · sp_hl hp
    · intro S; simp [Store.set_def]
    · intro j; simp [Store.set_def]
  rotate_left 2
  · intro S; refine (hA.live S).trans (Iff.symm ?_); sp_hl hp
  sp_ops hp

/-- pc 62, the count's store: a stutter; the slot's frame is still mapped. -/
theorem opgrow_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 62) : Abs (step progA s k v) st := by
  have hk := h.cpu k
  have hS := hk.sp (by omega)
  have hi := hk.unI (by omega)
  have hopn := hk.unOpn (by omega)
  have hslot : s.g "opframe" (((s.cpu k).id + 1) * 16 + (s.cpu k).l "i") = pg (s.cpu k).id ((s.cpu k).l "i") :=
    (hk.unRec' (by omega)).h _ (by omega)
  have hpte : s.g "pte" (pg (s.cpu k).id ((s.cpu k).l "i")) = pg (s.cpu k).id ((s.cpu k).l "i") :=
    (hk.unHi (by omega)).h _ (Nat.le_refl _) hi
  have hlive := h.live_own k (by omega) (hk.dead0 (by omega))
  have hsp := spaceOf_pg (s.cpu k).id ((s.cpu k).l "i") hi
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  simp only [hS]
  refine ⟨hA.split, hA.root, hA.kroot, ?_, hA.cr3, hA.joined, hA.cpuset, ?_, hA.opsKern, ?_, ?_, ?_,
          hA.perm_same (fun v => by simp [Store.set_def])⟩
  · rw [hA.mem]; refine (memOf_same ?_ ?_).symm
    · intro v; simp [Store.set_def]
    · sp_hl hp
  · rw [hA.status]
    refine (statusOf_grow ((s.cpu k).id + 1) ((s.cpu k).l "i") _ hopn hslot (pg_pos _ _) hpte (hsp ▸ hlive)
      ?_ ?_ ?_ ?_).symm
    · intro v; simp [Store.set_def]
    · sp_hl hp
    · intro S; simp [Store.set_def]
    · intro j; simp [Store.set_def]
  rotate_left 2
  · intro S; refine (hA.live S).trans (Iff.symm ?_); sp_hl hp
  sp_ops hp

/-- The paths after one more clear. -/
theorem pathsOf_succ (id i : Nat) :
    (List.range (i + 1)).map (fun j => [0, pg id j]) = (List.range i).map (fun j => [0, pg id j]) ++ [[0, pg id i]] := by
  rw [List.range_succ, List.map_append]; rfl

/-- pc 63, the clear: tlb.lean's `unmap` by the space's user half,
opening the batch at its first clear and growing it after. -/
theorem unmap_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 63) : ∃ st', VM.Step st st' ∧ Abs (step progA s k v) st' := by
  have hk := h.cpu k
  have he := hk.unE (by omega)
  have hi := hk.unI (by omega)
  have hopn := hk.unOpn' (by omega)
  have hsp := spaceOf_pg (s.cpu k).id ((s.cpu k).l "i") hi
  have hpte : s.g "pte" (pg (s.cpu k).id ((s.cpu k).l "i")) = pg (s.cpu k).id ((s.cpu k).l "i") :=
    (hk.unHi (by omega)).h _ (Nat.le_refl _) hi
  have hslot : s.g "opframe" (((s.cpu k).id + 1) * 16 + (s.cpu k).l "i") = pg (s.cpu k).id ((s.cpu k).l "i") :=
    (hk.unRec' (by omega)).h _ (by omega)
  have hrec : inRec s (pg (s.cpu k).id ((s.cpu k).l "i")) :=
    ⟨(s.cpu k).l "i", by rw [hsp, hopn]; omega, by omega, by rw [hsp]; exact hslot⟩
  have hcl : clearedOf (s.cpu k) = (s.cpu k).l "i" := by simp [clearedOf, hp]
  have hmf : ∀ f i, st.mem (.frame f) i = none := fun f i => by rw [hA.mem]; rfl
  have hlive := h.live_own k (by omega) (hk.dead0 (by omega))
  have hops := hA.opsUser k
  -- the owner's operation before: none at the first clear, written after
  have hprev : (st.ops (st.ownerOf ((s.cpu k).id + 1) ([0] ++ [pg (s.cpu k).id ((s.cpu k).l "i")])) = none ∧
                  pathsOf (s.cpu k) = []) ∨
      st.ops (st.ownerOf ((s.cpu k).id + 1) ([0] ++ [pg (s.cpu k).id ((s.cpu k).l "i")])) =
        some { paths := pathsOf (s.cpu k), phase := .written } := by
    simp only [List.cons_append, List.nil_append, ownerOf_user hA]
    rcases hops with ⟨ho, hph⟩ | ⟨hph, ho⟩ | ⟨r, hph, -, -⟩
    · left; refine ⟨ho, ?_⟩
      have : clearedOf (s.cpu k) = 0 := by
        unfold phaseOf at hph; simp only [hp, Nat.reduceLeDiff, and_self, ite_true] at hph
        split at hph <;> omega
      simp [pathsOf, this, hp]
    · exact Or.inr ho
    · exfalso; unfold phaseOf at hph; simp only [hp, Nat.reduceLeDiff, and_self, ite_true] at hph
      split at hph <;> omega
  refine ⟨_, VM.Step.unmap ((s.cpu k).id + 1) [0] (pg (s.cpu k).id ((s.cpu k).l "i")) (.utab ((s.cpu k).id + 1))
            (.frame (pg (s.cpu k).id ((s.cpu k).l "i"))) (pathsOf (s.cpu k))
            (parent_utab hA _ _ (h.tab_mapped k (by omega) (hk.dead0 (by omega)) (hk.unHeld0 (by omega)))) ?_ hprev
            (fun h => by cases h) ((hA.live _).2 hlive), ?_⟩
  · rw [hA.mem]; simp [memOf, hpte, hsp, pg_pos, hlive]
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  simp only [he]
  refine ⟨hA.split, hA.root, hA.kroot, ?_, hA.cr3, hA.joined, hA.cpuset, ?_, ?_, ?_, ?_, ?_,
          hA.perm_same (fun v => by simp [Store.set_def])⟩
  · rw [hA.mem, ← hsp]
    refine (memOf_unmap (pg (s.cpu k).id ((s.cpu k).l "i")) (fun v => by simp [Store.set_def]) ?_).symm
    sp_hl hp
  · funext y
    simp only [hA.status, List.cons_append, List.nil_append, ownerOf_user hA, inSub_frame st.mem hmf]
    rw [← hsp]
    refine (statusOf_unmap h (pg (s.cpu k).id ((s.cpu k).l "i")) (pg_pos _ _) hpte ?_ ?_ (hsp ▸ hlive) ?_ ?_ hrec y).symm
    · intro v; simp [Store.set_def]
    · sp_hl hp
    · intro S; simp [Store.set_def]
    · intro j; simp [Store.set_def]
  rotate_left 3
  · intro S; refine (hA.live S).trans (Iff.symm ?_); sp_hl hp
  · simp [List.cons_append, List.nil_append, ownerOf_user hA, hA.opsKern]
  · intro c
    by_cases hck : c = k
    · subst hck
      simp only [upd_same, List.cons_append, List.nil_append, ownerOf_user hA, ite_true]
      refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · simp [phaseOf, clearedOf, hp]
      · congr 2
        simp only [pathsOf, clearedOf, hp, Nat.reduceLeDiff, Nat.reduceEqDiff, and_self, and_true, true_and, true_or,
                   or_true, false_or, or_false, ite_true, ite_false, Nat.reduceAdd]
        rw [pathsOf_succ]
    · simp only [upd_ne _ _ _ _ hck, List.cons_append, List.nil_append, ownerOf_user hA]
      have hne : (s.cpu c).id + 1 ≠ (s.cpu k).id + 1 := by have := h.id_ne hck; omega
      have : Owner.user ((s.cpu c).id + 1) ≠ Owner.user ((s.cpu k).id + 1) := fun e => hne (Owner.user.inj e)
      simp only [this, ite_false]
      exact hA.opsUser c
  · intro S hS
    simp only [List.cons_append, List.nil_append, ownerOf_user hA]
    have : Owner.user S ≠ Owner.user ((s.cpu k).id + 1) := fun e => by
      have := hS k; simp only [upd_same] at this; exact this (Owner.user.inj e)
    simp only [this, ite_false]
    exact hA.opsOther S (ne_ids_upd hS rfl)

/-- Reach composes. -/
theorem reach_trans {a b c : St KPage Nat (Fin n)} (h1 : VM.Reach a b) (h2 : VM.Reach b c) : VM.Reach a c := by
  induction h2 with
  | refl => exact h1
  | step _ hs ih => exact VM.Reach.step ih hs

/-- Every CPU of a list acknowledges an owner's operation in turn: the
operation's pending set loses the list, and nothing but the TLBs and
that operation changes. -/
theorem acks (o : Owner Nat) (st : St KPage Nat (Fin n)) (paths : List Path) (r : Fin n → Prop)
    (hop : st.ops o = some { paths := paths, phase := .flushing r }) :
    ∀ (L : List (Fin n)), L.Nodup → (∀ c ∈ L, r c) →
    ∃ st', VM.Reach st st' ∧ st'.split = st.split ∧ st'.root = st.root ∧ st'.kroot = st.kroot ∧
      st'.mem = st.mem ∧ st'.cr3 = st.cr3 ∧ st'.joined = st.joined ∧ st'.cpuset = st.cpuset ∧
      st'.status = st.status ∧ (∀ o', o' ≠ o → st'.ops o' = st.ops o') ∧
      st'.ops o = some { paths := paths, phase := .flushing (fun c => r c ∧ c ∉ L) } ∧
      st'.live = st.live ∧ st'.perm = st.perm := by
  intro L
  induction L generalizing st r with
  | nil =>
    intro _ _
    refine ⟨st, VM.Reach.refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, ?_, rfl, rfl⟩
    rw [hop]
    have : (fun c => r c ∧ c ∉ ([] : List (Fin n))) = r :=
      funext fun c => propext ⟨fun h => h.1, fun h => ⟨h, by simp⟩⟩
    rw [this]
  | cons c L' ih =>
    intro hnd hr
    have hc : r c := hr c (List.mem_cons.2 (Or.inl rfl))
    have hnd' : L'.Nodup := (List.nodup_cons.1 hnd).2
    have hcL : c ∉ L' := (List.nodup_cons.1 hnd).1
    let st1 : St KPage Nat (Fin n) :=
      { st with cache := fun c' p x w => st.cache c' p x w ∧ ¬ (c' = c ∧ Op.touches { paths := paths, phase := .flushing r } p),
                ops := fun o' => if o' = o
                  then some { paths := paths, phase := .flushing (fun c' => r c' ∧ c' ≠ c) }
                  else st.ops o' }
    have hs1 : VM.Step st st1 := VM.Step.ack o { paths := paths, phase := .flushing r } r c hop rfl hc
    have hop1 : st1.ops o = some { paths := paths, phase := .flushing (fun c' => r c' ∧ c' ≠ c) } := by
      simp [st1]
    obtain ⟨st', hre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
      ih st1 (fun c' => r c' ∧ c' ≠ c) hop1 hnd'
        (fun c' hc' => ⟨hr c' (List.mem_cons.2 (Or.inr hc')), fun e => hcL (e ▸ hc')⟩)
    refine ⟨st', reach_trans (VM.Reach.step VM.Reach.refl hs1) hre,
            h1, h2, h3, h4, h5, h6, h7, h8, fun o' ho' => (h9 o' ho').trans (by simp [st1, ho']), ?_, h11, h12⟩
    rw [h10]
    have hfun : (fun c' => (r c' ∧ c' ≠ c) ∧ c' ∉ L') = fun c' => r c' ∧ c' ∉ c :: L' := by
      funext c'
      apply propext
      constructor
      · rintro ⟨⟨hr', hne⟩, hnm⟩
        refine ⟨hr', fun hm => ?_⟩
        rcases List.mem_cons.1 hm with e | e
        · exact hne e
        · exact hnm e
      · rintro ⟨hr', hnm⟩
        exact ⟨⟨hr', fun e => hnm (List.mem_cons.2 (Or.inl e))⟩, fun hm => hnm (List.mem_cons.2 (Or.inr hm))⟩
    rw [hfun]

/-- pc 69, the cross-call: tlb.lean's `snapshot` of the space's set,
then every member's `ack`. On return every member of the snapshot has
flushed. -/
theorem flush_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 69) : ∃ st', VM.Reach st st' ∧ Abs (step progA s k v) st' := by
  have hk := h.cpu k
  have hi4 := hk.unIEnd (by omega)
  have hph : phaseOf (s.cpu k) = 1 := by simp [phaseOf, clearedOf, hp, hi4]
  rcases hA.opsUser k with ⟨-, hw⟩ | ⟨-, ho⟩ | ⟨r, hw, -, -⟩
  all_goals try (exfalso; omega)
  -- the snapshot
  let S := (s.cpu k).id + 1
  let st1 : St KPage Nat (Fin n) :=
    { st with ops := fun o' => if o' = .user S
                      then some { paths := pathsOf (s.cpu k), phase := .flushing (st.members (.user S)) } else st.ops o' }
  have hs1 : VM.Step st st1 := VM.Step.snapshot (.user S) _ ho rfl
  have hop1 : st1.ops (.user S) = some { paths := pathsOf (s.cpu k), phase := .flushing (st.members (.user S)) } := by
    simp [st1]
  -- the members acknowledge: the CPUs in the space's set
  let L : List (Fin n) := (List.finRange n).filter (fun c => decide (st.cpuset S c))
  have hLnd : L.Nodup := (List.nodup_finRange n).filter _
  have hmemL : ∀ c, c ∈ L ↔ st.cpuset S c := by
    intro c
    simp only [L, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  have hmembers : ∀ c, st.members (.user S) c ↔ st.cpuset S c := fun c => Iff.rfl
  obtain ⟨st', hre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    acks (.user S) st1 (pathsOf (s.cpu k)) (st.members (.user S)) hop1 L hLnd (fun c hc => (hmemL c).1 hc)
  refine ⟨st', reach_trans (VM.Reach.step VM.Reach.refl hs1) hre, ?_⟩
  have hst1 : st1.split = st.split ∧ st1.root = st.root ∧ st1.kroot = st.kroot ∧ st1.mem = st.mem ∧ st1.cr3 = st.cr3 ∧
      st1.joined = st.joined ∧ st1.cpuset = st.cpuset ∧ st1.status = st.status ∧ st1.ops .kern = st.ops .kern ∧
      st1.live = st.live :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [st1], rfl⟩
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  refine ⟨h1.trans (hst1.1.trans hA.split), fun S' => (congrFun h2 S').trans (congrFun hst1.2.1 S' ▸ hA.root S'),
          h3.trans (hst1.2.2.1.trans hA.kroot), ?_,
          fun c => (congrFun h5 c).trans (congrFun hst1.2.2.2.2.1 c ▸ hA.cr3 c),
          fun c => (congrFun h6 c).trans (congrFun hst1.2.2.2.2.2.1 c ▸ hA.joined c),
          fun S' c => by rw [h7, hst1.2.2.2.2.2.2.1, h5, hst1.2.2.2.2.1, h6, hst1.2.2.2.2.2.1]; exact hA.cpuset S' c,
          ?_, ?_, ?_, ?_, ?_, fun v => by rw [h12]; exact hA.perm_same (fun v => rfl) (fun _ hz => hz) v⟩
  · rw [h4, hst1.2.2.2.1, hA.mem]; refine (memOf_same ?_ ?_).symm
    · intro v; rfl
    · sp_hl hp
  · rw [h8, hst1.2.2.2.2.2.2.2.1, hA.status]; refine (statusOf_same ?_ ?_ ?_ ?_).symm
    · intro v; rfl
    · sp_hl hp
    · intro S'; rfl
    · intro j; rfl
  rotate_left 3
  · intro S'; rw [h11, hst1.2.2.2.2.2.2.2.2.2]; refine (hA.live S').trans (Iff.symm ?_); sp_hl hp
  · rw [h9 .kern (by simp), hst1.2.2.2.2.2.2.2.2.1]; exact hA.opsKern
  · intro c
    by_cases hck : c = k
    · subst hck
      simp only [upd_same]
      refine Or.inr (Or.inr ⟨fun c => st.members (.user S) c ∧ c ∉ L, ?_, ?_, ?_⟩)
      · simp [phaseOf]
      · intro c' hc'; exact hc'.2 ((hmemL c').2 ((hmembers c').1 hc'.1))
      · rw [h10]; congr 2; simp [pathsOf, clearedOf, hp]
    · simp only [upd_ne _ _ _ _ hck]
      have hne : Owner.user ((s.cpu c).id + 1) ≠ Owner.user S := fun e => by
        have := h.id_ne hck; have := Owner.user.inj e; omega
      rw [h9 _ hne]; simp only [st1, hne, ite_false]; exact hA.opsUser c
  · intro S' hS'
    have hne : Owner.user S' ≠ Owner.user S := fun e => by
      have := hS' k; simp only [upd_same] at this; exact this (Owner.user.inj e)
    rw [h9 _ hne]; simp only [st1, hne, ite_false]
    exact hA.opsOther S' (ne_ids_upd hS' rfl)

/-- pc 70, the record's clear: tlb.lean's `done` for the space's user half. -/
theorem done_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 70) : ∃ st', VM.Step st st' ∧ Abs (step progA s k v) st' := by
  have hk := h.cpu k
  have hS := hk.sp (by omega)
  have hnd : ¬ detOf s ((s.cpu k).id + 1) := h.not_det k (by have := hk.gone2R; omega)
  have hph : phaseOf (s.cpu k) = 3 := by simp [phaseOf, hp]
  rcases hA.opsUser k with ⟨-, hw⟩ | ⟨hw, -⟩ | ⟨r, -, hr, ho⟩
  all_goals try (exfalso; omega)
  refine ⟨_, VM.Step.done (.user ((s.cpu k).id + 1)) _ r ho rfl hr, ?_⟩
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  simp only [hS]
  refine ⟨hA.split, hA.root, hA.kroot, ?_, hA.cr3, hA.joined, hA.cpuset, ?_, ?_, ?_, ?_, ?_,
          hA.perm_same (fun v => by simp [Store.set_def])⟩
  · rw [hA.status, hA.mem]; refine memOf_done _ ?_ ?_ hnd
    · intro v; simp [Store.set_def]
    · sp_hl hp
  · rw [hA.status]
    refine (statusOf_done ((s.cpu k).id + 1) ?_ ?_ ?_ ?_ hnd).symm
    · intro v; simp [Store.set_def]
    · sp_hl hp
    · intro S'; simp [Store.set_def]
    · intro j; simp [Store.set_def]
  rotate_left 3
  · intro S'; refine (hA.live S').trans (Iff.symm ?_); sp_hl hp
  · simp [hA.opsKern]
  · intro c
    by_cases hck : c = k
    · subst hck; simp only [upd_same, ite_true]; exact Or.inl ⟨rfl, by simp [phaseOf]⟩
    · simp only [upd_ne _ _ _ _ hck]
      have hne : Owner.user ((s.cpu c).id + 1) ≠ Owner.user ((s.cpu k).id + 1) := fun e => by
        have := h.id_ne hck; have := Owner.user.inj e; omega
      simp only [hne, ite_false]; exact hA.opsUser c
  · intro S' hS'
    have hne : Owner.user S' ≠ Owner.user ((s.cpu k).id + 1) := fun e => by
      have := hS' k; simp only [upd_same] at this; exact this (Owner.user.inj e)
    simp only [hne, ite_false]
    exact hA.opsOther S' (ne_ids_upd hS' rfl)

/-- pc 180, the narrowing's cross-call: the same snapshot and acks as
pc 69's, over the one path of the narrowed page. -/
theorem flush_one_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 180) : ∃ st', VM.Reach st st' ∧ Abs (step progA s k v) st' := by
  have hk := h.cpu k
  have hph : phaseOf (s.cpu k) = 1 := by simp [phaseOf, hp]
  rcases hA.opsUser k with ⟨-, hw⟩ | ⟨-, ho⟩ | ⟨r, hw, -, -⟩
  all_goals try (exfalso; omega)
  -- the snapshot
  let S := (s.cpu k).id + 1
  let st1 : St KPage Nat (Fin n) :=
    { st with ops := fun o' => if o' = .user S
                      then some { paths := pathsOf (s.cpu k), phase := .flushing (st.members (.user S)) } else st.ops o' }
  have hs1 : VM.Step st st1 := VM.Step.snapshot (.user S) _ ho rfl
  have hop1 : st1.ops (.user S) = some { paths := pathsOf (s.cpu k), phase := .flushing (st.members (.user S)) } := by
    simp [st1]
  -- the members acknowledge: the CPUs in the space's set
  let L : List (Fin n) := (List.finRange n).filter (fun c => decide (st.cpuset S c))
  have hLnd : L.Nodup := (List.nodup_finRange n).filter _
  have hmemL : ∀ c, c ∈ L ↔ st.cpuset S c := by
    intro c
    simp only [L, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  have hmembers : ∀ c, st.members (.user S) c ↔ st.cpuset S c := fun c => Iff.rfl
  obtain ⟨st', hre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    acks (.user S) st1 (pathsOf (s.cpu k)) (st.members (.user S)) hop1 L hLnd (fun c hc => (hmemL c).1 hc)
  refine ⟨st', reach_trans (VM.Reach.step VM.Reach.refl hs1) hre, ?_⟩
  have hst1 : st1.split = st.split ∧ st1.root = st.root ∧ st1.kroot = st.kroot ∧ st1.mem = st.mem ∧ st1.cr3 = st.cr3 ∧
      st1.joined = st.joined ∧ st1.cpuset = st.cpuset ∧ st1.status = st.status ∧ st1.ops .kern = st.ops .kern ∧
      st1.live = st.live :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [st1], rfl⟩
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  refine ⟨h1.trans (hst1.1.trans hA.split), fun S' => (congrFun h2 S').trans (congrFun hst1.2.1 S' ▸ hA.root S'),
          h3.trans (hst1.2.2.1.trans hA.kroot), ?_,
          fun c => (congrFun h5 c).trans (congrFun hst1.2.2.2.2.1 c ▸ hA.cr3 c),
          fun c => (congrFun h6 c).trans (congrFun hst1.2.2.2.2.2.1 c ▸ hA.joined c),
          fun S' c => by rw [h7, hst1.2.2.2.2.2.2.1, h5, hst1.2.2.2.2.1, h6, hst1.2.2.2.2.2.1]; exact hA.cpuset S' c,
          ?_, ?_, ?_, ?_, ?_, fun v => by rw [h12]; exact hA.perm_same (fun v => rfl) (fun _ hz => hz) v⟩
  · rw [h4, hst1.2.2.2.1, hA.mem]; refine (memOf_same ?_ ?_).symm
    · intro v; rfl
    · sp_hl hp
  · rw [h8, hst1.2.2.2.2.2.2.2.1, hA.status]; refine (statusOf_same ?_ ?_ ?_ ?_).symm
    · intro v; rfl
    · sp_hl hp
    · intro S'; rfl
    · intro j; rfl
  rotate_left 3
  · intro S'; rw [h11, hst1.2.2.2.2.2.2.2.2.2]; refine (hA.live S').trans (Iff.symm ?_); sp_hl hp
  · rw [h9 .kern (by simp), hst1.2.2.2.2.2.2.2.2.1]; exact hA.opsKern
  · intro c
    by_cases hck : c = k
    · subst hck
      simp only [upd_same]
      refine Or.inr (Or.inr ⟨fun c => st.members (.user S) c ∧ c ∉ L, ?_, ?_, ?_⟩)
      · simp [phaseOf]
      · intro c' hc'; exact hc'.2 ((hmemL c').2 ((hmembers c').1 hc'.1))
      · rw [h10]; congr 2; simp [pathsOf, hp]
    · simp only [upd_ne _ _ _ _ hck]
      have hne : Owner.user ((s.cpu c).id + 1) ≠ Owner.user S := fun e => by
        have := h.id_ne hck; have := Owner.user.inj e; omega
      rw [h9 _ hne]; simp only [st1, hne, ite_false]; exact hA.opsUser c
  · intro S' hS'
    have hne : Owner.user S' ≠ Owner.user S := fun e => by
      have := hS' k; simp only [upd_same] at this; exact this (Owner.user.inj e)
    rw [h9 _ hne]; simp only [st1, hne, ite_false]
    exact hA.opsOther S' (ne_ids_upd hS' rfl)

/-- pc 178, the narrowing's store: tlb.lean's `narrow` of the run's first
page to read-only, which opens the batch of one entry. The page is mapped
(the run is, outside the map and unmap windows), the space exists, and
no batch of the space's is in flight. -/
theorem narrow_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 178) : ∃ st', VM.Step st st' ∧ Abs (step progA s k v) st' := by
  have hk := h.cpu k
  have he := hk.pE (by omega)
  have hw := hk.pWord1 hp
  have hpl := hk.pLive (by omega)
  have hprot := hk.protC
  have hold0 := hk.pOld0 (by omega)
  have hold1 := hk.pOld1 (by omega)
  have hcode : VM.Prot.Code ((s.cpu k).l "old") := by
    have := hk.pPrm0; rw [hold1] at this; exact this
  have hperm : st.perm (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0) = permOfProt ((s.cpu k).l "old") := by
    have := hA.perm (pg (s.cpu k).id 0) (by
      rw [(hk.ownM (by omega) (by omega) (by omega) hpl.1).h 0 (Nat.le_refl _) (by omega)]; exact pg_pos _ _)
    rw [spaceOf_pg (s.cpu k).id 0 (by omega), hold1] at this; exact this
  have hpte : s.g "pte" (pg (s.cpu k).id 0) = pg (s.cpu k).id 0 :=
    (hk.ownM (by omega) (by omega) (by omega) hpl.1).h 0 (Nat.le_refl _) (by omega)
  have hsp := spaceOf_pg (s.cpu k).id 0 (by omega)
  have hlive := h.live_own k (by omega) hpl.2
  have hmem : st.mem (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0) = some (.frame (pg (s.cpu k).id 0)) := by
    rw [hA.mem]; simp [memOf, hpte, hsp, pg_pos, hlive]
  have hprev : (st.ops (st.ownerOf ((s.cpu k).id + 1) ([0] ++ [pg (s.cpu k).id 0])) = none ∧ ([] : List Path) = []) ∨
      st.ops (st.ownerOf ((s.cpu k).id + 1) ([0] ++ [pg (s.cpu k).id 0])) = some { paths := [], phase := .written } := by
    left
    simp only [List.cons_append, List.nil_append, ownerOf_user hA]
    rcases hA.opsUser k with ⟨ho, -⟩ | ⟨hph, -⟩ | ⟨r, hph, -, -⟩
    · exact ⟨ho, trivial⟩
    all_goals (exfalso; simp [phaseOf, hp] at hph)
  refine ⟨_, VM.Step.narrow ((s.cpu k).id + 1) [0] (pg (s.cpu k).id 0) (.utab ((s.cpu k).id + 1))
            (.frame (pg (s.cpu k).id 0)) (permOfProt ((s.cpu k).l "prot" - (s.cpu k).l "prot" % 4)) []
            (parent_utab hA _ _ (h.tab_mapped k (by omega) hpl.2 hpl.1)) hmem
            (hperm ▸ VM.Prot.floor_le' _ _ hcode hprot hold0) hprev
            (fun h => by cases h) ((hA.live _).2 hlive), ?_⟩
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  simp only [he, hw]
  refine ⟨hA.split, hA.root, hA.kroot, ?_, hA.cr3, hA.joined, hA.cpuset, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA.mem]; refine (memOf_same ?_ ?_).symm
    · intro v; simp [Store.set_def]
    · sp_hl hp
  · rw [hA.status]; refine (statusOf_same ?_ ?_ ?_ ?_).symm
    · intro v; simp [Store.set_def]
    · sp_hl hp
    · intro S; simp [Store.set_def]
    · intro j; simp [Store.set_def]
  · simp [List.cons_append, List.nil_append, ownerOf_user hA, hA.opsKern]
  · intro c
    by_cases hck : c = k
    · subst hck
      simp only [upd_same, List.cons_append, List.nil_append, ownerOf_user hA, ite_true]
      refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · simp [phaseOf, hp]
      · congr 2 <;> simp [pathsOf, hp]
    · simp only [upd_ne _ _ _ _ hck, List.cons_append, List.nil_append, ownerOf_user hA]
      have hne : (s.cpu c).id + 1 ≠ (s.cpu k).id + 1 := by have := h.id_ne hck; omega
      have : Owner.user ((s.cpu c).id + 1) ≠ Owner.user ((s.cpu k).id + 1) := fun e => hne (Owner.user.inj e)
      simp only [this, ite_false]
      exact hA.opsUser c
  · intro S hS
    simp only [List.cons_append, List.nil_append, ownerOf_user hA]
    have : Owner.user S ≠ Owner.user ((s.cpu k).id + 1) := fun e => by
      have := hS k; simp only [upd_same] at this; exact this (Owner.user.inj e)
    simp only [this, ite_false]
    exact hA.opsOther S (ne_ids_upd hS rfl)
  · intro S; refine (hA.live S).trans (Iff.symm ?_); sp_hl hp
  · intro v' hv'
    by_cases hc : v' = pg (s.cpu k).id 0
    · subst hc
      show (if KPage.utab (spaceOf (pg (s.cpu k).id 0)) = KPage.utab ((s.cpu k).id + 1) ∧
              pg (s.cpu k).id 0 = pg (s.cpu k).id 0
            then permOfProt ((s.cpu k).l "prot" - (s.cpu k).l "prot" % 4) else _) = _
      rw [ite_eq_left ⟨by rw [hsp], rfl⟩]
      simp [Store.set_def]
    · show (if KPage.utab (spaceOf v') = KPage.utab ((s.cpu k).id + 1) ∧ v' = pg (s.cpu k).id 0
            then permOfProt ((s.cpu k).l "prot" - (s.cpu k).l "prot" % 4) else st.perm (.utab (spaceOf v')) v') = _
      rw [ite_eq_right (fun hh => hc hh.2)]
      exact (hA.perm v' (by simpa [Store.set_def] using hv')).trans (by simp [Store.set_def, hc])

/-- No page is detached by the space's user half when its record is empty. -/
theorem statusOf_no_detached (S : Nat) (hop : s.g "opn" S = 0) (hnd : ¬ detOf s S) (y : KPage) :
    statusOf s y ≠ .detached (.user S) := by
  cases y with
  | frame f =>
    simp only [statusOf]
    split
    · intro h; cases h
    · split
      · rename_i hr
        intro h
        obtain ⟨-, i, hi, -⟩ := hr
        have := Owner.user.inj (Status.detached.inj h)
        rw [this, hop] at hi; omega
      · intro h; cases h
  | kroot => simp [statusOf]
  | uroot S' => simp only [statusOf]; split <;> intro h <;> cases h
  | utab S' =>
    simp only [statusOf]
    split
    · intro h; cases h
    · split
      · rename_i hd
        intro h
        exact hnd (Owner.user.inj (Status.detached.inj h) ▸ hd)
      · intro h; cases h

/-- pc 181, the narrowing's completion: tlb.lean's `done`; the record is
empty, so nothing is detached and no page is freed. -/
theorem done_one_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 181) : ∃ st', VM.Step st st' ∧ Abs (step progA s k v) st' := by
  have hk := h.cpu k
  have hop0 : s.g "opn" ((s.cpu k).id + 1) = 0 := hk.opnZero (by omega)
  have hph : phaseOf (s.cpu k) = 3 := by simp [phaseOf, hp]
  have hno := statusOf_no_detached (s := s) ((s.cpu k).id + 1) hop0
    (h.not_det k (by have := hk.gone2R; omega))
  rcases hA.opsUser k with ⟨-, hw⟩ | ⟨hw, -⟩ | ⟨r, -, hr, ho⟩
  all_goals try (exfalso; omega)
  refine ⟨_, VM.Step.done (.user ((s.cpu k).id + 1)) _ r ho rfl hr, ?_⟩
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  refine ⟨hA.split, hA.root, hA.kroot, ?_, hA.cr3, hA.joined, hA.cpuset, ?_, ?_, ?_, ?_, ?_,
          hA.perm_same (fun v => by simp [Store.set_def])⟩
  · funext pg i
    dsimp only
    rw [hA.status, ite_eq_right (hno pg), hA.mem]
    exact (congrFun (congrFun (memOf_same (fun v => by simp [Store.set_def]) (by sp_hl hp)) pg) i).symm
  · funext y
    dsimp only
    rw [hA.status, ite_eq_right (hno y)]
    exact (congrFun (statusOf_same (fun v => by simp [Store.set_def]) (by sp_hl hp) (fun S => by simp [Store.set_def])
      (fun j => by simp [Store.set_def])) y).symm
  rotate_left 3
  · intro S'; refine (hA.live S').trans (Iff.symm ?_); sp_hl hp
  · simp [hA.opsKern]
  · intro c
    by_cases hck : c = k
    · subst hck; simp only [upd_same, ite_true]; exact Or.inl ⟨rfl, by simp [phaseOf, hp]⟩
    · simp only [upd_ne _ _ _ _ hck]
      have hne : Owner.user ((s.cpu c).id + 1) ≠ Owner.user ((s.cpu k).id + 1) := fun e => by
        have := h.id_ne hck; have := Owner.user.inj e; omega
      simp only [hne, ite_false]; exact hA.opsUser c
  · intro S' hS'
    have hne : Owner.user S' ≠ Owner.user ((s.cpu k).id + 1) := fun e => by
      have := hS' k; simp only [upd_same] at this; exact this (Owner.user.inj e)
    simp only [hne, ite_false]
    exact hA.opsOther S' (ne_ids_upd hS' rfl)

/-- pc 186, the widening's store: tlb.lean's `widen` of the run's first
page from read-only to `prot`, with no operation and no flush. -/
theorem widen_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 186) : ∃ st', VM.Step st st' ∧ Abs (step progA s k v) st' := by
  have hk := h.cpu k
  have he := hk.pE (by omega)
  have hw := hk.pWord2 hp
  have hpl := hk.pLive (by omega)
  have hprot := hk.protC
  have hprm : s.g "prm" (pg (s.cpu k).id 0) = 4 ∨
      ((s.g "prm" (pg (s.cpu k).id 0) = 0 ∨ s.g "prm" (pg (s.cpu k).id 0) = 8) ∧ (s.cpu k).l "prot" ≠ 4) := by
    have h1 := hk.pOld3 (by omega); have h2 := hk.pOld6 (by omega); omega
  have hpte : s.g "pte" (pg (s.cpu k).id 0) = pg (s.cpu k).id 0 :=
    (hk.ownM (by omega) (by omega) (by omega) hpl.1).h 0 (Nat.le_refl _) (by omega)
  have hsp := spaceOf_pg (s.cpu k).id 0 (by omega)
  have hlive := h.live_own k (by omega) hpl.2
  have hmem : st.mem (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0) = some (.frame (pg (s.cpu k).id 0)) := by
    rw [hA.mem]; simp [memOf, hpte, hsp, pg_pos, hlive]
  have hle : Perm.le (st.perm (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0)) (permOfProt ((s.cpu k).l "prot")) := by
    have := hA.perm (pg (s.cpu k).id 0) (by rw [hpte]; exact pg_pos _ _)
    rw [hsp] at this; rw [this]
    rcases hprm with h4 | ⟨h0 | h8, hne⟩
    · rw [h4]; exact Perm.none_le _
    · rw [h0]; exact VM.Prot.ro_le_prot _ hprot hne
    · rw [h8]; exact VM.Prot.ro_le_prot _ hprot hne
  refine ⟨_, VM.Step.widen (.utab ((s.cpu k).id + 1)) (.frame (pg (s.cpu k).id 0)) (pg (s.cpu k).id 0)
            (permOfProt ((s.cpu k).l "prot")) hmem hle, ?_⟩
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  simp only [he, hw]
  refine ⟨hA.split, hA.root, hA.kroot, ?_, hA.cr3, hA.joined, hA.cpuset, ?_, hA.opsKern, ?_, ?_, ?_, ?_⟩
  · rw [hA.mem]; refine (memOf_same ?_ ?_).symm
    · intro v; simp [Store.set_def]
    · sp_hl hp
  · rw [hA.status]; refine (statusOf_same ?_ ?_ ?_ ?_).symm
    · intro v; simp [Store.set_def]
    · sp_hl hp
    · intro S; simp [Store.set_def]
    · intro j; simp [Store.set_def]
  rotate_left 2
  · intro S; refine (hA.live S).trans (Iff.symm ?_); sp_hl hp
  · intro v' hv'
    by_cases hc : v' = pg (s.cpu k).id 0
    · subst hc
      show (if KPage.utab (spaceOf (pg (s.cpu k).id 0)) = KPage.utab ((s.cpu k).id + 1) ∧
              pg (s.cpu k).id 0 = pg (s.cpu k).id 0 then permOfProt ((s.cpu k).l "prot") else _) = _
      rw [ite_eq_left ⟨by rw [hsp], rfl⟩]
      simp [Store.set_def]
    · show (if KPage.utab (spaceOf v') = KPage.utab ((s.cpu k).id + 1) ∧ v' = pg (s.cpu k).id 0
            then permOfProt ((s.cpu k).l "prot") else st.perm (.utab (spaceOf v')) v') = _
      rw [ite_eq_right (fun hh => hc hh.2)]
      exact (hA.perm v' (by simpa [Store.set_def] using hv')).trans (by simp [Store.set_def, hc])
  sp_ops hp

/-! ### The switch -/

/-- The machine's state under a step by `k` that changes only its own
switch words in ways the abstraction does not see: the loaded space
word rewritten with its value, the joined word rewritten to one the
abstraction reads the same. -/
theorem Abs.switch_stutter {s s' : Sys n} {st : St KPage Nat (Fin n)} (hA : Abs s st) (k : Fin n)
    (hpte : ∀ v, s'.g "pte" v = s.g "pte" v) (hprm : ∀ v, s'.g "prm" v = s.g "prm" v) (hopn : ∀ S, s'.g "opn" S = s.g "opn" S)
    (hopf : ∀ j, s'.g "opframe" j = s.g "opframe" j)
    (hcr3 : ∀ c, s'.g "cr3" c = s.g "cr3" c) (hjoined : ∀ c : Fin n, joinedSp s' c = joinedSp s c)
    (hl : Same s s')
    (hcpu : ∀ c, c ≠ k → s'.cpu c = s.cpu c) (hid : (s'.cpu k).id = (s.cpu k).id)
    (hph : phaseOf (s'.cpu k) = phaseOf (s.cpu k)) (hpa : pathsOf (s'.cpu k) = pathsOf (s.cpu k)) :
    Abs s' st := by
  have hid' : ∀ c, (s'.cpu c).id = (s.cpu c).id := fun c => by
    by_cases hck : c = k
    · subst hck; exact hid
    · rw [hcpu c hck]
  refine hA.stutter hpte (fun v _ => hprm v) hopn hopf hcr3 hjoined hl hid' (fun c => ?_) (fun c => ?_)
  · by_cases hck : c = k
    · subst hck; exact hph
    · rw [hcpu c hck]
  · by_cases hck : c = k
    · subst hck; exact hpa
    · rw [hcpu c hck]

/-- Another CPU's index is not this CPU's. -/
theorem val_ne_of_ne (h : Inv s) {c k : Fin n} (hck : c ≠ k) : c.val ≠ (s.cpu k).id := fun e =>
  hck (Fin.ext (by rw [e, h.ids k]))

/-- A space whose thread is in the hands of a CPU that has not
destroyed its own space exists: a thread is lent by its space's owner
after the create, and a destroyer takes its space's thread first and
keeps it. -/
theorem Inv.live_held (h : Inv s) (k : Fin n) {X : Nat} (hX : s.g "own" X = (s.cpu k).id + 1)
    (hd : (s.cpu k).l "dead" = 0) : liveOf s X := by
  obtain ⟨c, rfl⟩ := h.ownCpu X (by omega)
  have hcc := h.cpu c
  have hidc := h.ids c
  refine Or.inr ⟨c, by rw [hidc], ?_, ?_⟩
  · apply Classical.byContradiction; intro hn
    have := hcc.own0 (by omega); rw [hidc] at this; omega
  · rcases hcc.deadVal with h0 | h1
    · exact h0
    · have := hcc.ownD (Or.inr (Or.inr h1)); rw [hidc] at this
      have e : c = k := Fin.ext (by rw [← h.ids k]; omega)
      rw [e] at h1; omega

/-- pcs 80 and 148, a switch's first exchange: tlb.lean's `join` when
the target differs from the loaded space, a stutter when it is the
same. The target exists: the kernel space, or the space whose thread
this CPU has (`Inv.live_held`). The `if`s on CPUs below are the
machine's, decided classically, so the fields are proved in place
rather than through stated lemmas. -/
theorem join_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 80 ∨ (s.cpu k).pc = 148) : ∃ st', VM.Reach st st' ∧ Abs (step progA s k v) st' := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hj0 := hk.joined0 (by omega)
  have hjn : st.joined k = none := by rw [hA.joined]; simp [joinedSp, ← hidk, hj0]
  have hlT : st.live ((s.cpu k).l "T") := by
    rw [hA.live]
    by_cases hT0 : (s.cpu k).l "T" = 0
    · rw [hT0]; exact Or.inl rfl
    · have h80 : (s.cpu k).pc = 80 := by
        rcases hp with hp | hp
        · exact hp
        · exact absurd (hk.tL (by omega)) hT0
      exact h.live_held k (hk.tHoldO (by omega) hT0) (hk.dead0 (by omega))
  rcases hp with hp | hp
  all_goals
    by_cases hT : (s.cpu k).l "T" = s.g "cr3" (s.cpu k).id
    · -- the same space: nothing the machine sees
      refine ⟨st, VM.Reach.refl, ?_⟩
      step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
      refine hA.switch_stutter k (fun v => by simp [Store.set_def]) (fun v => by simp [Store.set_def]) (fun S => by simp [Store.set_def])
        (fun j => by simp [Store.set_def]) (fun c => by simp [Store.set_def]) (fun c => ?_) (by sp_hl hp)
        (fun c hck => by simp [upd_ne _ _ _ _ hck]) (by simp) (by simp [phaseOf, hp]) (by simp [pathsOf, clearedOf, hp])
      by_cases hck : c = k
      · rw [hck]; simp only [joinedSp, Store.set_def, String.reduceEq, false_and, ite_false, true_and, ← hidk, ite_true, hT, hj0]
        simp
      · have hc := val_ne_of_ne h hck
        simp only [joinedSp, Store.set_def, String.reduceEq, false_and, ite_false, true_and, hc]
    · refine ⟨_, VM.Reach.step VM.Reach.refl (VM.Step.join k ((s.cpu k).l "T") hjn hlT), ?_⟩
      step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
      refine ⟨hA.split, hA.root, hA.kroot, ?_, fun c => by rw [hA.cr3]; simp [Store.set_def], ?_, ?_, ?_, hA.opsKern, ?_, ?_,
              fun S => by refine (hA.live S).trans (Iff.symm ?_); sp_hl hp, hA.perm_same (fun v => by simp [Store.set_def])⟩
      · rw [hA.mem]; refine (memOf_same ?_ ?_).symm
        · intro v; simp [Store.set_def]
        · sp_hl hp
      · intro c
        by_cases hck : c = k
        · rw [hck]
          simp only [eq_self_iff_true, ↓reduceIte, joinedSp, Store.set_def, String.reduceEq, false_and, true_and,
                     ite_false, ← hidk]
          have h1 : ¬ ((s.cpu k).l "T" + 1 = 0 ∨ (s.cpu k).l "T" + 1 = s.g "cr3" (s.cpu k).id + 1) := by omega
          simp only [h1, ite_false, Nat.add_sub_cancel]
        · have hc := val_ne_of_ne h hck
          simp only [hck, ↓reduceIte, joinedSp, Store.set_def, String.reduceEq, false_and, true_and, hc, ite_false]
          rw [hA.joined]; rfl
      · intro S c
        dsimp only
        rw [hA.cpuset]
        by_cases hck : c = k
        · rw [hck, hjn]
          simp only [eq_self_iff_true, ↓reduceIte, and_true, Option.some.injEq, reduceCtorEq, or_false]
          constructor
          · rintro (h | h)
            · exact Or.inl h
            · first | exact Or.inr h | exact Or.inr h.symm
          · rintro (h | h)
            · exact Or.inl h
            · first | exact Or.inr h | exact Or.inr h.symm
        · simp only [hck, ↓reduceIte, and_false, or_false]
      · rw [hA.status]; refine (statusOf_same ?_ ?_ ?_ ?_).symm
        · intro v; simp [Store.set_def]
        · sp_hl hp
        · intro S; simp [Store.set_def]
        · intro j; simp [Store.set_def]
      sp_ops hp

/-- pcs 81 and 149, a switch's second exchange: tlb.lean's `load`
when the target differs from the loaded space, a stutter when it is
the same. -/
theorem load_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 81 ∨ (s.cpu k).pc = 149) : ∃ st', VM.Reach st st' ∧ Abs (step progA s k v) st' := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hjT := hk.joinedT (by omega)
  rcases hp with hp | hp
  all_goals
    by_cases hT : (s.cpu k).l "T" = s.g "cr3" (s.cpu k).id
    · -- the same space: the loaded word keeps its value
      refine ⟨st, VM.Reach.refl, ?_⟩
      step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
      refine hA.switch_stutter k (fun v => by simp [Store.set_def]) (fun v => by simp [Store.set_def]) (fun S => by simp [Store.set_def])
        (fun j => by simp [Store.set_def]) (fun c => ?_) (fun c => ?_) (by sp_hl hp)
        (fun c hck => by simp [upd_ne _ _ _ _ hck]) (by simp) (by simp [phaseOf, hp]) (by simp [pathsOf, clearedOf, hp])
      · simp only [Store.set_def, true_and]
        by_cases hc : c = (s.cpu k).id
        · simp [hc, hT]
        · simp [hc]
      · by_cases hck : c = k
        · rw [hck]; simp only [joinedSp, Store.set_def, String.reduceEq, false_and, ite_false, true_and, ← hidk, ite_true, hT]
        · have hc := val_ne_of_ne h hck
          simp only [joinedSp, Store.set_def, String.reduceEq, false_and, ite_false, true_and, hc]
    · have hjs : st.joined k = some ((s.cpu k).l "T") := by
        rw [hA.joined]; simp only [joinedSp, ← hidk, hjT]
        have h1 : ¬ ((s.cpu k).l "T" + 1 = 0 ∨ (s.cpu k).l "T" + 1 = s.g "cr3" (s.cpu k).id + 1) := by omega
        simp [h1, hT]
      refine ⟨_, VM.Reach.step VM.Reach.refl (VM.Step.load k ((s.cpu k).l "T") hjs), ?_⟩
      step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
      refine ⟨hA.split, hA.root, hA.kroot, ?_, ?_, ?_, ?_, ?_, hA.opsKern, ?_, ?_,
              fun S => by refine (hA.live S).trans (Iff.symm ?_); sp_hl hp, hA.perm_same (fun v => by simp [Store.set_def])⟩
      · rw [hA.mem]; refine (memOf_same ?_ ?_).symm
        · intro v; simp [Store.set_def]
        · sp_hl hp
      · intro c
        by_cases hck : c = k
        · rw [hck]; simp only [eq_self_iff_true, ↓reduceIte, Store.set_def, true_and, ← hidk]
        · have hc := val_ne_of_ne h hck
          simp only [hck, ↓reduceIte, Store.set_def, true_and, hc, ite_false]; exact hA.cr3 c
      · intro c
        by_cases hck : c = k
        · rw [hck]
          simp only [eq_self_iff_true, ↓reduceIte, joinedSp, Store.set_def, String.reduceEq, false_and, true_and,
                     ite_false, ← hidk, hjT]
          simp
        · have hc := val_ne_of_ne h hck
          simp only [hck, ↓reduceIte, joinedSp, Store.set_def, String.reduceEq, false_and, true_and, hc, ite_false]
          rw [hA.joined]; rfl
      · intro S c
        dsimp only
        rw [hA.cpuset]
        by_cases hck : c = k
        · rw [hck, hjs]
          simp only [eq_self_iff_true, ↓reduceIte, true_and, Option.some.injEq, reduceCtorEq, or_false, ne_eq]
          constructor
          · rintro ⟨h | h, hn⟩
            · by_cases hST : S = (s.cpu k).l "T"
              · first | exact hST | exact hST.symm
              · exact absurd ⟨h.symm, hST⟩ hn
            · first | exact h | exact h.symm
          · intro hTS
            refine ⟨Or.inr ?_, fun ⟨_, hne⟩ => hne ?_⟩
            · first | exact hTS | exact hTS.symm
            · first | exact hTS | exact hTS.symm
        · simp only [hck, ↓reduceIte, false_and, not_false_eq_true, and_true]
      · rw [hA.status]; refine (statusOf_same ?_ ?_ ?_ ?_).symm
        · intro v; simp [Store.set_def]
        · sp_hl hp
        · intro S; simp [Store.set_def]
        · intro j; simp [Store.set_def]
      sp_ops hp

/-- pcs 82 and 150, a switch's third exchange: the joined word is
cleared, which the abstraction already read as none, since it named
the loaded space. -/
theorem unjoin_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 82 ∨ (s.cpu k).pc = 150) : Abs (step progA s k v) st := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hjT := hk.joinedT (by omega)
  have hcT := hk.cr3T hp
  rcases hp with hp | hp
  all_goals
    step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
    refine hA.switch_stutter k (fun v => by simp [Store.set_def]) (fun v => by simp [Store.set_def]) (fun S => by simp [Store.set_def])
      (fun j => by simp [Store.set_def]) (fun c => by simp [Store.set_def]) (fun c => ?_) (by sp_hl hp)
      (fun c hck => by simp [upd_ne _ _ _ _ hck]) (by simp) (by simp [phaseOf, hp]) (by simp [pathsOf, clearedOf, hp])
    by_cases hck : c = k
    · rw [hck]; simp only [joinedSp, Store.set_def, String.reduceEq, false_and, ite_false, true_and, ← hidk, ite_true, hjT, hcT]
      simp
    · have hc := val_ne_of_ne h hck
      simp only [joinedSp, Store.set_def, String.reduceEq, false_and, ite_false, true_and, hc]

/-! ### Create and destroy -/

/-- Which spaces exist after `k`'s step from pc 4 to pc 5: its own too. -/
theorem liveOf_create {s : Sys n} {g' : Store} {k : Fin n} {c' : Cpu}
    (hid : c'.id = (s.cpu k).id) (hpc : (s.cpu k).pc = 4) (hpc' : c'.pc = 5) (hdead : c'.l "dead" = 0)
    (S' : Nat) : liveOf { s with g := g', cpu := upd s.cpu k c' } S' ↔ (S' = (s.cpu k).id + 1 ∨ liveOf s S') := by
  simp only [liveOf]
  constructor
  · rintro (h0 | ⟨c, hc, hpc4, hdc⟩)
    · exact Or.inr (Or.inl h0)
    · by_cases hck : c = k
      · subst hck; simp only [upd_same, hid] at hc; exact Or.inl hc.symm
      · simp only [upd_ne _ _ _ _ hck] at hc hpc4 hdc; exact Or.inr (Or.inr ⟨c, hc, hpc4, hdc⟩)
  · rintro (hS | h0 | ⟨c, hc, hpc4, hdc⟩)
    · exact Or.inr ⟨k, by simp [upd_same, hid, hS], by simp [upd_same, hpc'], by simp [upd_same, hdead]⟩
    · exact Or.inl h0
    · have hck : c ≠ k := fun e => by subst e; omega
      exact Or.inr ⟨c, by simp [upd_ne _ _ _ _ hck, hc], by simp [upd_ne _ _ _ _ hck, hpc4],
                    by simp [upd_ne _ _ _ _ hck, hdc]⟩

/-- Which spaces have their tables after the create: this CPU's too. -/
theorem tabOf_create {s : Sys n} {g' : Store} {k : Fin n} {c' : Cpu}
    (hid : c'.id = (s.cpu k).id) (hpc : (s.cpu k).pc = 4) (hpc' : c'.pc = 5) (hdead : c'.l "dead" = 0)
    (hgone : c'.l "gone" = 0)
    (S' : Nat) : tabOf { s with g := g', cpu := upd s.cpu k c' } S' ↔ (S' = (s.cpu k).id + 1 ∨ tabOf s S') := by
  simp only [tabOf]
  constructor
  · rintro (h0 | ⟨c, hc, hpc4, hdc, hgc⟩)
    · exact Or.inr (Or.inl h0)
    · by_cases hck : c = k
      · subst hck; simp only [upd_same, hid] at hc; exact Or.inl hc.symm
      · simp only [upd_ne _ _ _ _ hck] at hc hpc4 hdc hgc; exact Or.inr (Or.inr ⟨c, hc, hpc4, hdc, hgc⟩)
  · rintro (hS | h0 | ⟨c, hc, hpc4, hdc, hgc⟩)
    · exact Or.inr ⟨k, by simp [upd_same, hid, hS], by simp [upd_same, hpc'], by simp [upd_same, hdead],
                    by simp [upd_same, hgone]⟩
    · exact Or.inl h0
    · have hck : c ≠ k := fun e => by subst e; omega
      exact Or.inr ⟨c, by simp [upd_ne _ _ _ _ hck, hc], by simp [upd_ne _ _ _ _ hck, hpc4],
                    by simp [upd_ne _ _ _ _ hck, hdc], by simp [upd_ne _ _ _ _ hck, hgc]⟩

/-- No table is detached by the create. -/
theorem detOf_create {s : Sys n} {g' : Store} {k : Fin n} {c' : Cpu}
    (hpc : (s.cpu k).pc = 4) (hgone : c'.l "gone" = 0)
    (S' : Nat) : detOf { s with g := g', cpu := upd s.cpu k c' } S' ↔ detOf s S' := by
  simp only [detOf]
  constructor
  · rintro ⟨c, hc, hpc4, hdc, hgc⟩
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hgc; omega
    · simp only [upd_ne _ _ _ _ hck] at hc hpc4 hdc hgc; exact ⟨c, hc, hpc4, hdc, hgc⟩
  · rintro ⟨c, hc, hpc4, hdc, hgc⟩
    have hck : c ≠ k := fun e => by subst e; omega
    exact ⟨c, by simp [upd_ne _ _ _ _ hck, hc], by simp [upd_ne _ _ _ _ hck, hpc4],
           by simp [upd_ne _ _ _ _ hck, hdc], by simp [upd_ne _ _ _ _ hck, hgc]⟩

/-- Which spaces exist after `k`'s step that sets `dead`: its own no more. -/
theorem liveOf_destroy {s : Sys n} {g' : Store} {k : Fin n} {c' : Cpu} (h : Inv s)
    (hid : c'.id = (s.cpu k).id) (hdead : c'.l "dead" = 1)
    (S' : Nat) : liveOf { s with g := g', cpu := upd s.cpu k c' } S' ↔ (liveOf s S' ∧ S' ≠ (s.cpu k).id + 1) := by
  simp only [liveOf]
  constructor
  · rintro (h0 | ⟨c, hc, hpc4, hdc⟩)
    · exact ⟨Or.inl h0, by omega⟩
    · by_cases hck : c = k
      · subst hck; simp only [upd_same, hdead] at hdc; cases hdc
      · simp only [upd_ne _ _ _ _ hck] at hc hpc4 hdc
        exact ⟨Or.inr ⟨c, hc, hpc4, hdc⟩, fun e => h.id_ne hck (by omega)⟩
  · rintro ⟨h0 | ⟨c, hc, hpc4, hdc⟩, hne⟩
    · exact Or.inl h0
    · have hck : c ≠ k := fun e => by subst e; exact hne hc.symm
      exact Or.inr ⟨c, by simp [upd_ne _ _ _ _ hck, hc], by simp [upd_ne _ _ _ _ hck, hpc4],
                    by simp [upd_ne _ _ _ _ hck, hdc]⟩

/-- Which spaces have their tables after the destroy: this CPU's no more. -/
theorem tabOf_destroy {s : Sys n} {g' : Store} {k : Fin n} {c' : Cpu} (h : Inv s)
    (hid : c'.id = (s.cpu k).id) (hdead : c'.l "dead" = 1)
    (S' : Nat) : tabOf { s with g := g', cpu := upd s.cpu k c' } S' ↔ (tabOf s S' ∧ S' ≠ (s.cpu k).id + 1) := by
  have _ := hid
  simp only [tabOf]
  constructor
  · rintro (h0 | ⟨c, hc, hpc4, hdc, hgc⟩)
    · exact ⟨Or.inl h0, by omega⟩
    · by_cases hck : c = k
      · subst hck; simp only [upd_same, hdead] at hdc; cases hdc
      · simp only [upd_ne _ _ _ _ hck] at hc hpc4 hdc hgc
        exact ⟨Or.inr ⟨c, hc, hpc4, hdc, hgc⟩, fun e => h.id_ne hck (by omega)⟩
  · rintro ⟨h0 | ⟨c, hc, hpc4, hdc, hgc⟩, hne⟩
    · exact Or.inl h0
    · have hck : c ≠ k := fun e => by subst e; exact hne hc.symm
      exact Or.inr ⟨c, by simp [upd_ne _ _ _ _ hck, hc], by simp [upd_ne _ _ _ _ hck, hpc4],
                    by simp [upd_ne _ _ _ _ hck, hdc], by simp [upd_ne _ _ _ _ hck, hgc]⟩

theorem detOf_destroy {s : Sys n} {g' : Store} {k : Fin n} {c' : Cpu} (h : Inv s)
    (hid : c'.id = (s.cpu k).id) (hdead : c'.l "dead" = 1)
    (S' : Nat) : detOf { s with g := g', cpu := upd s.cpu k c' } S' ↔ (detOf s S' ∧ S' ≠ (s.cpu k).id + 1) := by
  have _ := hid
  simp only [detOf]
  constructor
  · rintro ⟨c, hc, hpc4, hdc, hgc⟩
    by_cases hck : c = k
    · subst hck; simp only [upd_same, hdead] at hdc; cases hdc
    · simp only [upd_ne _ _ _ _ hck] at hc hpc4 hdc hgc
      exact ⟨⟨c, hc, hpc4, hdc, hgc⟩, fun e => h.id_ne hck (by omega)⟩
  · rintro ⟨⟨c, hc, hpc4, hdc, hgc⟩, hne⟩
    have hck : c ≠ k := fun e => by subst e; exact hne hc.symm
    exact ⟨c, by simp [upd_ne _ _ _ _ hck, hc], by simp [upd_ne _ _ _ _ hck, hpc4],
           by simp [upd_ne _ _ _ _ hck, hdc], by simp [upd_ne _ _ _ _ hck, hgc]⟩

/-- A page of this CPU's space is empty before the create: the pages
with entries are some CPU's run, and this CPU's run is clear. -/
theorem Inv.pte_space_zero (h : Inv s) (k : Fin n) (hclear : clearedFrom (s.g "pte") (s.cpu k).id 0)
    (v : Nat) (hv : spaceOf v = (s.cpu k).id + 1) : s.g "pte" v = 0 := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨c, j, hj, rfl⟩ := h.pteCpu v hne
  rw [spaceOf_pg _ _ hj] at hv
  have hck : c = k := Fin.ext (by have := h.ids k; omega)
  subst hck
  rw [h.ids c] at hclear
  exact hne (hclear.h j (Nat.zero_le _) hj)

/-- The abstraction after the create, for any program state whose
words are the old ones, whose spaces are the old ones and this CPU's,
and whose CPUs' ids, phases and paths are the old ones. -/
theorem create_abs {s s' : Sys n} {st : St KPage Nat (Fin n)} (h : Inv s) (hA : Abs s st) (k : Fin n)
    (hnl : ¬ liveOf s ((s.cpu k).id + 1))
    (hz : ∀ v, spaceOf v = (s.cpu k).id + 1 → s.g "pte" v = 0)
    (hg : s'.g = s.g) (hl' : ∀ S', liveOf s' S' ↔ (S' = (s.cpu k).id + 1 ∨ liveOf s S'))
    (ht' : ∀ S', tabOf s' S' ↔ (S' = (s.cpu k).id + 1 ∨ tabOf s S')) (hd' : ∀ S', detOf s' S' ↔ detOf s S')
    (hid : ∀ c, (s'.cpu c).id = (s.cpu c).id)
    (hph : ∀ c, phaseOf (s'.cpu c) = phaseOf (s.cpu c)) (hpa : ∀ c, pathsOf (s'.cpu c) = pathsOf (s.cpu c)) :
    Abs s' { st with
      live := fun S' => S' = (s.cpu k).id + 1 ∨ st.live S',
      root := fun S' => @ite _ (S' = (s.cpu k).id + 1) (Classical.propDecidable _)
                          (KPage.uroot ((s.cpu k).id + 1)) (st.root S'),
      mem := fun pg i => if pg = .uroot ((s.cpu k).id + 1) ∧ i = 0 then some (.utab ((s.cpu k).id + 1))
                         else st.mem pg i,
      perm := fun pg i => if pg = .uroot ((s.cpu k).id + 1) ∧ i = 0 then Perm.rw else st.perm pg i,
      status := fun y => if y = .utab ((s.cpu k).id + 1) then .reachable
                         else if y = .uroot ((s.cpu k).id + 1) then .reachable else st.status y } := by
  have _ := h
  have hlk : liveOf s' ((s.cpu k).id + 1) := (hl' _).2 (Or.inl rfl)
  have htk : tabOf s' ((s.cpu k).id + 1) := (ht' _).2 (Or.inl rfl)
  have hjs : ∀ c, joinedSp s' c = joinedSp s c := fun c => by simp [joinedSp, hg]
  refine ⟨hA.split, ?_, hA.kroot, ?_, fun c => by rw [hg]; exact hA.cr3 c, fun c => by rw [hjs]; exact hA.joined c,
          hA.cpuset, ?_, hA.opsKern, (ops_same hA hid hph hpa).1, (ops_same hA hid hph hpa).2, ?_,
          fun v => by simp only [KPage.utab.injEq, reduceCtorEq, false_and, ite_false]; rw [hg]; exact hA.perm v⟩
  · intro S'
    simp only
    split
    · rename_i e; rw [e]
    · exact hA.root S'
  · funext pg i
    simp only
    rw [hA.mem]
    cases pg with
    | uroot S' =>
      by_cases hS : S' = (s.cpu k).id + 1
      · subst hS
        by_cases hi : i = 0
        · subst hi; simp [memOf, htk]
        · simp [memOf, hi]
      · have : ¬ (KPage.uroot S' = KPage.uroot ((s.cpu k).id + 1) ∧ i = 0) := fun e => hS (KPage.uroot.inj e.1)
        simp only [this, ite_false, memOf, ht', hS, false_or]
    | utab S' =>
      simp only [KPage.utab.injEq, reduceCtorEq, false_and, ite_false, memOf, hl', hg]
      by_cases hS : S' = (s.cpu k).id + 1
      · subst hS
        simp only [true_or, true_and]
        by_cases hv : spaceOf i = (s.cpu k).id + 1
        · simp [hv, hz i hv, hnl]
        · simp [hv]
      · simp [hS]
    | kroot => simp [memOf]
    | frame f => simp [memOf]
  · funext y
    simp only
    rw [hA.status]
    cases y with
    | frame f =>
      simp only [reduceCtorEq, ite_false, statusOf]
      have hm : mappedIn s' f ↔ mappedIn s f := by
        simp only [mappedIn, hl', hg]
        constructor
        · rintro ⟨hf, v, hS | hlv, hv⟩
          · exact absurd hv (by rw [hz v hS]; exact Ne.symm hf)
          · exact ⟨hf, v, hlv, hv⟩
        · rintro ⟨hf, v, hlv, hv⟩; exact ⟨hf, v, Or.inr hlv, hv⟩
      have hr : inRec s' f ↔ inRec s f := by simp [inRec, hg]
      simp only [hm, hr]
    | kroot => simp [statusOf]
    | uroot S' =>
      simp only [reduceCtorEq, ite_false, KPage.uroot.injEq, statusOf, hl']
      by_cases hS : S' = (s.cpu k).id + 1
      · simp [hS]
      · simp [hS]
    | utab S' =>
      simp only [KPage.utab.injEq, reduceCtorEq, ite_false, statusOf, ht', hd']
      by_cases hS : S' = (s.cpu k).id + 1
      · simp [hS]
      · simp [hS]
  · intro S'
    simp only
    rw [hA.live, hl']

/-- pc 4, `space_create`: tlb.lean's `create` of this CPU's space on
its root page, then the `map` of the space's one table below the
root. The space did not exist (this CPU is at its create and the space
is its own), so its root and table were free and the root empty; its
pages are clear, so the table comes up empty too. -/
theorem create_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 4) : ∃ st', VM.Reach st st' ∧ Abs (step progA s k v) st' := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hd0 := hk.dead0 (by omega)
  have hclear := hk.pteUnborn (by omega)
  have hnl : ¬ liveOf s ((s.cpu k).id + 1) := by
    rintro (h0 | ⟨c, hc, hpc, -⟩)
    · omega
    · have : c = k := Fin.ext (by rw [← h.ids c, ← h.ids k]; omega)
      subst this; omega
  have hz : ∀ v, spaceOf v = (s.cpu k).id + 1 → s.g "pte" v = 0 := h.pte_space_zero k hclear
  have hg0 := hk.goneInit (by omega)
  have hnt : ¬ tabOf s ((s.cpu k).id + 1) := fun e => hnl e.live
  have hndt : ¬ detOf s ((s.cpu k).id + 1) := fun e => hnl e.live
  have hfree_root : st.status (.uroot ((s.cpu k).id + 1)) = .free := by rw [hA.status]; simp [statusOf, hnl]
  have hfree_tab : st.status (.utab ((s.cpu k).id + 1)) = .free := by rw [hA.status]; simp [statusOf, hnt, hndt]
  have hmem0 : st.mem (.uroot ((s.cpu k).id + 1)) 0 = none := by rw [hA.mem]; simp [memOf, hnt]
  let st1 : St KPage Nat (Fin n) :=
    { st with live := fun S' => S' = (s.cpu k).id + 1 ∨ st.live S',
              -- the machine's `if` on spaces is classical (tlb.lean knows no equality on them)
              root := fun S' => @ite _ (S' = (s.cpu k).id + 1) (Classical.propDecidable _)
                                  (KPage.uroot ((s.cpu k).id + 1)) (st.root S'),
              status := fun y => if y = KPage.uroot ((s.cpu k).id + 1) then Status.reachable else st.status y }
  have hs1 : VM.Step st st1 :=
    VM.Step.create ((s.cpu k).id + 1) (KPage.uroot ((s.cpu k).id + 1)) (by rw [hA.live]; exact hnl) hfree_root
  have hpar : st1.parent ((s.cpu k).id + 1) [] 0 = some (.uroot ((s.cpu k).id + 1)) := by
    simp [St.parent, VM.hd, St.base, st1, hA.split, walkFrom]
  have hfree1 : st1.status (.utab ((s.cpu k).id + 1)) = .free := by
    show (if KPage.utab ((s.cpu k).id + 1) = KPage.uroot ((s.cpu k).id + 1) then Status.reachable
          else st.status (.utab ((s.cpu k).id + 1))) = .free
    rw [ite_eq_right (by simp), hfree_tab]
  let st2 : St KPage Nat (Fin n) :=
    { st1 with mem := fun pg i => if pg = KPage.uroot ((s.cpu k).id + 1) ∧ i = 0
                                  then some (KPage.utab ((s.cpu k).id + 1)) else st1.mem pg i,
               perm := fun pg i => if pg = KPage.uroot ((s.cpu k).id + 1) ∧ i = 0
                                   then Perm.rw else st1.perm pg i,
               status := fun y => if y = KPage.utab ((s.cpu k).id + 1) then Status.reachable else st1.status y }
  have hs2 : VM.Step st1 st2 :=
    VM.Step.map ((s.cpu k).id + 1) [] 0 (KPage.uroot ((s.cpu k).id + 1)) (KPage.utab ((s.cpu k).id + 1)) Perm.rw hpar hmem0 hfree1
      (fun _ => by show 0 < st.split; rw [hA.split]; decide) (Or.inl rfl)
  refine ⟨st2, VM.Reach.step (VM.Reach.step VM.Reach.refl hs1) hs2, ?_⟩
  refine create_abs h hA k hnl hz ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  all_goals first
    | rfl
    | (refine liveOf_create ?_ hp ?_ ?_ <;> first | rfl | simp [upd_apply, hd0])
    | (refine tabOf_create ?_ hp ?_ ?_ ?_ <;> first | rfl | simp [upd_apply, hd0, hg0])
    | (refine detOf_create hp ?_ <;> simp [upd_apply, hg0])
    | (intro c; by_cases hck : c = k
       · subst hck; simp only [upd_same]
         first | done | (apply phaseOf_same <;> simp [clearedOf, hp]) | (refine pathsOf_same rfl ?_ ⟨?_, ?_⟩ <;> simp [clearedOf, hp])
       · simp [upd_ne _ _ _ _ hck])

/-- The subtree of an existing space's root: the root, its table
while it is there, and the frames the table names (none when the
table is not there: its pages are then unmapped). -/
theorem inSub_uroot {st : St KPage Nat (Fin n)} (hA : Abs s st) (S : Nat) (hlive : liveOf s S)
    (hz : ¬ tabOf s S → ∀ v, spaceOf v = S → s.g "pte" v = 0) (y : KPage) :
    inSub st.mem (st.root S) y ↔
      (y = .uroot S ∨ (tabOf s S ∧ y = .utab S) ∨ ∃ v, spaceOf v = S ∧ s.g "pte" v ≠ 0 ∧ y = .frame (s.g "pte" v)) := by
  rw [hA.root, hA.mem]
  constructor
  · rintro ⟨r, hr⟩
    cases r with
    | nil => simp [walkFrom] at hr; exact Or.inl hr.symm
    | cons i r' =>
      simp only [walkFrom] at hr
      by_cases hi : i = 0
      · subst hi
        by_cases ht : tabOf s S
        rotate_left
        · simp [memOf, ht] at hr
        simp only [memOf, ht, and_self, ite_true] at hr
        cases r' with
        | nil => simp [walkFrom] at hr; exact Or.inr (Or.inl ⟨ht, hr.symm⟩)
        | cons v r'' =>
          simp only [walkFrom] at hr
          by_cases hv : spaceOf v = S ∧ s.g "pte" v ≠ 0
          · obtain ⟨hv1, hv2⟩ := hv
            have hm : memOf s (.utab S) v = some (.frame (s.g "pte" v)) := by simp [memOf, hlive, hv1, hv2]
            rw [hm] at hr
            cases r'' with
            | nil => simp [walkFrom] at hr; exact Or.inr (Or.inr ⟨v, hv1, hv2, hr.symm⟩)
            | cons _ _ => simp [walkFrom, memOf] at hr
          · have hm : memOf s (.utab S) v = none := by simp only [memOf]; rw [ite_eq_right]; exact fun e => hv e.2
            rw [hm] at hr; simp at hr
      · simp [memOf, hi] at hr
  · rintro (rfl | ⟨ht, rfl⟩ | ⟨v, hv, hp, rfl⟩)
    · exact ⟨[], rfl⟩
    · exact ⟨[0], by simp [walkFrom, memOf, ht]⟩
    · have ht : tabOf s S := Classical.byContradiction fun hn => hp (hz hn v hv)
      exact ⟨[0, v], by simp [walkFrom, memOf, hlive, ht, hv, hp]⟩

/-- The abstraction after the destroy, for any program state whose
words are the old ones, whose spaces are the old ones but this CPU's,
and whose CPUs' ids, phases and paths are the old ones: every page of
the root's subtree is free, the root and table because the space no
longer exists, the frames because no existing space's entry names
them and the record is empty. -/
theorem destroy_abs {s s' : Sys n} {st : St KPage Nat (Fin n)} (h : Inv s) (hA : Abs s st) (k : Fin n)
    (hlive : liveOf s ((s.cpu k).id + 1)) (hop0 : s.g "opn" ((s.cpu k).id + 1) = 0)
    (hg : s'.g = s.g) (hl' : ∀ S', liveOf s' S' ↔ (liveOf s S' ∧ S' ≠ (s.cpu k).id + 1))
    (ht' : ∀ S', tabOf s' S' ↔ (tabOf s S' ∧ S' ≠ (s.cpu k).id + 1))
    (hd' : ∀ S', detOf s' S' ↔ (detOf s S' ∧ S' ≠ (s.cpu k).id + 1))
    (hndet : ¬ detOf s ((s.cpu k).id + 1))
    (hz : ¬ tabOf s ((s.cpu k).id + 1) → ∀ v, spaceOf v = (s.cpu k).id + 1 → s.g "pte" v = 0)
    (hid : ∀ c, (s'.cpu c).id = (s.cpu c).id)
    (hph : ∀ c, phaseOf (s'.cpu c) = phaseOf (s.cpu c)) (hpa : ∀ c, pathsOf (s'.cpu c) = pathsOf (s.cpu c)) :
    Abs s' { st with
      live := fun S' => st.live S' ∧ S' ≠ (s.cpu k).id + 1,
      status := fun y => if inSub st.mem (st.root ((s.cpu k).id + 1)) y then .free else st.status y,
      mem := fun pg i => if inSub st.mem (st.root ((s.cpu k).id + 1)) pg then none else st.mem pg i } := by
  have hsub := inSub_uroot hA ((s.cpu k).id + 1) hlive hz
  have hnl : ¬ liveOf s' ((s.cpu k).id + 1) := fun e => ((hl' _).1 e).2 rfl
  have hnt' : ¬ tabOf s' ((s.cpu k).id + 1) := fun e => ((ht' _).1 e).2 rfl
  have hjs : ∀ c, joinedSp s' c = joinedSp s c := fun c => by simp [joinedSp, hg]
  -- a frame of this space is named by no entry of an existing space afterwards
  have hfr : ∀ f, (∃ v, spaceOf v = (s.cpu k).id + 1 ∧ s.g "pte" v ≠ 0 ∧ f = s.g "pte" v) → ¬ mappedIn s' f := by
    rintro f ⟨v, hv, hpv, hf⟩ ⟨-, v', hlv', hv'⟩
    rw [hg] at hv'
    have e1 : v = f := h.pte_unique v f hf.symm (by rw [hf]; exact hpv)
    have e2 : v' = f := h.pte_unique v' f hv' (by rw [hf]; exact hpv)
    rw [hl'] at hlv'
    exact hlv'.2 (by rw [e2, ← e1]; exact hv)
  refine ⟨hA.split, hA.root, hA.kroot, ?_, fun c => by rw [hg]; exact hA.cr3 c, fun c => by rw [hjs]; exact hA.joined c,
          hA.cpuset, ?_, hA.opsKern, (ops_same hA hid hph hpa).1, (ops_same hA hid hph hpa).2, ?_,
          fun v => by rw [hg]; exact hA.perm v⟩
  · funext pg i
    simp only
    rw [hsub pg, hA.mem]
    cases pg with
    | uroot S' =>
      by_cases hS : S' = (s.cpu k).id + 1
      · subst hS; simp [memOf, hnt']
      · have : ¬ (KPage.uroot S' = KPage.uroot ((s.cpu k).id + 1) ∨
            (tabOf s ((s.cpu k).id + 1) ∧ KPage.uroot S' = KPage.utab ((s.cpu k).id + 1)) ∨
            ∃ v, spaceOf v = (s.cpu k).id + 1 ∧ s.g "pte" v ≠ 0 ∧ KPage.uroot S' = KPage.frame (s.g "pte" v)) := by
          rintro (e | ⟨-, e⟩ | ⟨_, _, _, e⟩) <;> first | exact hS (KPage.uroot.inj e) | cases e
        simp only [this, ite_false, memOf, ht', hS, ne_eq, not_false_eq_true, and_true]
    | utab S' =>
      by_cases hS : S' = (s.cpu k).id + 1
      · subst hS
        have hr : memOf s' (.utab ((s.cpu k).id + 1)) i = none := by simp [memOf, hnl]
        rw [hr]
        by_cases ht : tabOf s ((s.cpu k).id + 1)
        · simp [ht]
        · have hm : memOf s (.utab ((s.cpu k).id + 1)) i = none := by
            simp only [memOf]; rw [ite_eq_right]; intro e; exact absurd (hz ht i e.2.1) e.2.2
          simp [ht, hm]
      · have : ¬ (KPage.utab S' = KPage.uroot ((s.cpu k).id + 1) ∨
            (tabOf s ((s.cpu k).id + 1) ∧ KPage.utab S' = KPage.utab ((s.cpu k).id + 1)) ∨
            ∃ v, spaceOf v = (s.cpu k).id + 1 ∧ s.g "pte" v ≠ 0 ∧ KPage.utab S' = KPage.frame (s.g "pte" v)) := by
          rintro (e | ⟨-, e⟩ | ⟨_, _, _, e⟩) <;> first | exact hS (KPage.utab.inj e) | cases e
        simp only [this, ite_false, memOf, hl', hS, ne_eq, not_false_eq_true, and_true, hg]
    | kroot => simp [memOf]
    | frame f => simp [memOf]
  · funext y
    simp only
    rw [hsub y, hA.status]
    cases y with
    | frame f =>
      simp only [reduceCtorEq, KPage.frame.injEq, false_or, and_false, statusOf]
      have hr : inRec s' f ↔ inRec s f := by simp [inRec, hg]
      by_cases hin : ∃ v, spaceOf v = (s.cpu k).id + 1 ∧ s.g "pte" v ≠ 0 ∧ f = s.g "pte" v
      · rw [ite_eq_left hin]
        have hnr : ¬ (f ≠ 0 ∧ inRec s f) := by
          obtain ⟨v, hv, hpv, hf⟩ := hin
          rintro ⟨-, j, hj, -, -⟩
          have e : v = f := h.pte_unique v f hf.symm (by rw [hf]; exact hpv)
          rw [← e, hv, hop0] at hj; omega
        simp only [hfr f hin, hr, hnr, ite_false]
      · rw [ite_eq_right hin]
        have hm : mappedIn s' f ↔ mappedIn s f := by
          simp only [mappedIn, hl', hg]
          constructor
          · rintro ⟨hf, v, ⟨hlv, -⟩, hv⟩; exact ⟨hf, v, hlv, hv⟩
          · rintro ⟨hf, v, hlv, hv⟩
            refine ⟨hf, v, ⟨hlv, fun e => hin ⟨v, e, by rw [hv]; exact hf, hv.symm⟩⟩, hv⟩
        simp only [hm, hr]
    | kroot => simp [statusOf]
    | uroot S' =>
      simp only [KPage.uroot.injEq, reduceCtorEq, false_or, or_false, and_false, statusOf, hl']
      by_cases hS : S' = (s.cpu k).id + 1
      · simp [hS]
      · simp [hS]
    | utab S' =>
      simp only [KPage.utab.injEq, reduceCtorEq, false_or, or_false, statusOf, ht', hd']
      by_cases hS : S' = (s.cpu k).id + 1
      · subst hS
        by_cases ht : tabOf s ((s.cpu k).id + 1) <;> simp [ht, hndet]
      · simp [hS]
  · intro S'
    simp only
    rw [hA.live, hl']

/-- pc 114, `space_half_free`: tlb.lean's `destroy` of this CPU's
space. The space exists, its set is empty and no batch of its is in
flight (the record is empty outside the batch window). The set is
empty by the eviction: a CPU with the space loaded was pushed to
(`Inv.ev`) and the wait saw it owe nothing (`wtC`), which it does
only after its handler has left; and no CPU is joining the space,
whose thread the destroyer took before the eviction and has kept
(`ownD`, against the joiner's `tHoldO`). Every page of
the root's subtree is free after: the root and table because the
space no longer exists, the frames because no existing space's entry
names them and the record is empty. -/
theorem destroy_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 114) : ∃ st', VM.Step st st' ∧ Abs (step progA s k v) st' := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hd0 := hk.dead0 (by omega)
  have hop0 : s.g "opn" ((s.cpu k).id + 1) = 0 := hk.opnZero (by omega)
  have hlive : liveOf s ((s.cpu k).id + 1) := h.live_own k (by omega) hd0
  have hl : st.live ((s.cpu k).id + 1) := (hA.live _).2 hlive
  have hown : s.g "own" ((s.cpu k).id + 1) = (s.cpu k).id + 1 := hk.ownD (Or.inr (Or.inl (by omega)))
  have hwt := hk.wtC (by omega)
  have hset : ∀ c, ¬ st.cpuset ((s.cpu k).id + 1) c := by
    intro c hc
    rw [hA.cpuset, hA.cr3, hA.joined] at hc
    have hcc := h.cpu c
    have hid := h.ids c
    rcases hc with hc | hc
    · -- loaded: the eviction pushed to it, and the wait saw it owe nothing
      have hc4 : (s.cpu c).id < 4096 := hcc.cr3Lt (by rw [hid, hc]; omega)
      have hev := h.ev k c (by simp [evR, hp]) hc
      simp [rdF, hp] at hev
      rcases hev with h1 | h1
      · omega
      · have := hwt.h c.val (by omega) (by omega); omega
    · -- joining: the space's thread is the destroyer's, which is not in a switch
      simp only [joinedSp, ← hid] at hc
      split at hc
      · cases hc
      · rename_i hnz
        have hpc : (s.cpu c).pc = 81 ∨ (s.cpu c).pc = 82 ∨ (s.cpu c).pc = 149 ∨ (s.cpu c).pc = 150 :=
          Classical.byContradiction fun hn => hnz (Or.inl (hcc.joined0 hn))
        have hjT := hcc.joinedT hpc
        have hc' := Option.some.inj hc
        have hT : (s.cpu c).l "T" = (s.cpu k).id + 1 := by omega
        by_cases h149 : (s.cpu c).pc = 149 ∨ (s.cpu c).pc = 150
        · have := hcc.tL (by omega); omega
        · have ho := hcc.tHoldO (by omega) (by omega)
          rw [hT, hown] at ho
          have e : c = k := Fin.ext (by rw [← h.ids c, ← h.ids k]; omega)
          rw [e] at hpc; omega
  have hops : st.ops (.user ((s.cpu k).id + 1)) = none := by
    rcases hA.opsUser k with ⟨ho, -⟩ | ⟨hph, -⟩ | ⟨r, hph, -, -⟩
    · exact ho
    all_goals (exfalso; simp [phaseOf, hp] at hph)
  have hndet : ¬ detOf s ((s.cpu k).id + 1) := h.not_det k (by have := hk.gone2R; omega)
  have hz : ¬ tabOf s ((s.cpu k).id + 1) → ∀ v, spaceOf v = (s.cpu k).id + 1 → s.g "pte" v = 0 := fun hnt =>
    h.pte_space_zero k (hk.ownC (by omega) (by omega) (by omega) (by
      have := hk.goneHeld
      have : (s.cpu k).l "gone" ≠ 0 := fun e => hnt (h.tab_own k (by omega) hd0 e)
      omega))
  refine ⟨_, VM.Step.destroy ((s.cpu k).id + 1) hl hset hops, ?_⟩
  refine destroy_abs h hA k hlive hop0 ?_ ?_ ?_ ?_ hndet hz ?_ ?_ ?_
  all_goals step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  all_goals first
    | rfl
    | (refine liveOf_destroy h ?_ ?_ <;> first | rfl | simp [upd_apply])
    | (refine tabOf_destroy h ?_ ?_ <;> first | rfl | simp [upd_apply])
    | (refine detOf_destroy h ?_ ?_ <;> first | rfl | simp [upd_apply])
    | (intro c; by_cases hck : c = k
       · subst hck; simp only [upd_same]
         first | done | (apply phaseOf_same <;> simp [clearedOf, hp]) | (refine pathsOf_same rfl ?_ ⟨?_, ?_⟩ <;> simp [clearedOf, hp])
       · simp [upd_ne _ _ _ _ hck])

/-! ### The trim (PLAN.md, m3b)

The table of a space is detached by `unmap` of the root's entry (the
ghost `gone` goes to 2 at pc 215), flushed from the space's set by
the cross-call at pc 217, freed by `done` (`gone` to 1 at pc 218),
and made again by `map` (the reserve, `gone` to 0 at pc 225). -/

/-- A table with no entries is its own subtree. -/
theorem inSub_utab_empty (m : KPage → Nat → Option KPage) (S : Nat) (hm : ∀ i, m (.utab S) i = none) (y : KPage) :
    inSub m (.utab S) y ↔ y = .utab S := by
  constructor
  · rintro ⟨r, hr⟩
    cases r with
    | nil => simp [walkFrom] at hr; exact hr.symm
    | cons i r' => simp [walkFrom, hm] at hr
  · rintro rfl; exact ⟨[], rfl⟩

/-- Which spaces have their tables after a step by `k` that moves its
own: the others' as they were. -/
theorem tabOf_move {s : Sys n} {g' : Store} {k : Fin n} {c' : Cpu} (h : Inv s)
    (hid : c'.id = (s.cpu k).id) (hpc : 4 < c'.pc) (hdead : c'.l "dead" = 0)
    (S' : Nat) : tabOf { s with g := g', cpu := upd s.cpu k c' } S' ↔
      ((S' = (s.cpu k).id + 1 ∧ c'.l "gone" = 0) ∨ (S' ≠ (s.cpu k).id + 1 ∧ tabOf s S')) := by
  simp only [tabOf]
  constructor
  · rintro (h0 | ⟨c, hc, hpc4, hdc, hgc⟩)
    · exact Or.inr ⟨by omega, Or.inl h0⟩
    · by_cases hck : c = k
      · subst hck; simp only [upd_same] at hc hgc; exact Or.inl ⟨by rw [← hc, hid], hgc⟩
      · simp only [upd_ne _ _ _ _ hck] at hc hpc4 hdc hgc
        exact Or.inr ⟨fun e => h.id_ne hck (by omega), Or.inr ⟨c, hc, hpc4, hdc, hgc⟩⟩
  · rintro (⟨hS, hg⟩ | ⟨hS, h0 | ⟨c, hc, hpc4, hdc, hgc⟩⟩)
    · exact Or.inr ⟨k, by simp [upd_same, hid, hS], by simp [upd_same, hpc], by simp [upd_same, hdead],
                    by simp [upd_same, hg]⟩
    · exact Or.inl h0
    · have hck : c ≠ k := fun e => by subst e; exact hS hc.symm
      exact Or.inr ⟨c, by simp [upd_ne _ _ _ _ hck, hc], by simp [upd_ne _ _ _ _ hck, hpc4],
                    by simp [upd_ne _ _ _ _ hck, hdc], by simp [upd_ne _ _ _ _ hck, hgc]⟩

theorem detOf_move {s : Sys n} {g' : Store} {k : Fin n} {c' : Cpu} (h : Inv s)
    (hid : c'.id = (s.cpu k).id) (hpc : 4 < c'.pc) (hdead : c'.l "dead" = 0)
    (S' : Nat) : detOf { s with g := g', cpu := upd s.cpu k c' } S' ↔
      ((S' = (s.cpu k).id + 1 ∧ c'.l "gone" = 2) ∨ (S' ≠ (s.cpu k).id + 1 ∧ detOf s S')) := by
  simp only [detOf]
  constructor
  · rintro ⟨c, hc, hpc4, hdc, hgc⟩
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc hgc; exact Or.inl ⟨by rw [← hc, hid], hgc⟩
    · simp only [upd_ne _ _ _ _ hck] at hc hpc4 hdc hgc
      exact Or.inr ⟨fun e => h.id_ne hck (by omega), ⟨c, hc, hpc4, hdc, hgc⟩⟩
  · rintro (⟨hS, hg⟩ | ⟨hS, ⟨c, hc, hpc4, hdc, hgc⟩⟩)
    · exact ⟨k, by simp [upd_same, hid, hS], by simp [upd_same, hpc], by simp [upd_same, hdead], by simp [upd_same, hg]⟩
    · have hck : c ≠ k := fun e => by subst e; exact hS hc.symm
      exact ⟨c, by simp [upd_ne _ _ _ _ hck, hc], by simp [upd_ne _ _ _ _ hck, hpc4],
             by simp [upd_ne _ _ _ _ hck, hdc], by simp [upd_ne _ _ _ _ hck, hgc]⟩

/-- The tables after space `S`'s table has moved, the entries and the
other spaces' tables as they were: the root's entry alone may differ. -/
theorem memOf_tab {s s' : Sys n} (S : Nat) (hg : ∀ v, s'.g "pte" v = s.g "pte" v)
    (hl : ∀ S', liveOf s' S' ↔ liveOf s S') (ht : ∀ S', S' ≠ S → (tabOf s' S' ↔ tabOf s S')) :
    memOf s' = fun pg i => if pg = .uroot S ∧ i = 0 then (if tabOf s' S then some (.utab S) else none)
                           else memOf s pg i := by
  funext pg i
  cases pg with
  | uroot S' =>
    by_cases hS : S' = S
    · subst hS
      by_cases hi : i = 0
      · subst hi; simp [memOf]
      · simp [memOf, hi]
    · have : ¬ (KPage.uroot S' = KPage.uroot S ∧ i = 0) := fun e => hS (KPage.uroot.inj e.1)
      simp only [this, ite_false, memOf, ht S' hS]
  | utab S' => simp [memOf, hg, hl]
  | kroot => simp [memOf]
  | frame f => simp [memOf]

/-- The statuses after space `S`'s table has moved: the table's alone
may differ. -/
theorem statusOf_tab {s s' : Sys n} (S : Nat) (hg : ∀ v, s'.g "pte" v = s.g "pte" v)
    (hl : ∀ S', liveOf s' S' ↔ liveOf s S')
    (hopn : ∀ S', s'.g "opn" S' = s.g "opn" S') (hopf : ∀ j, s'.g "opframe" j = s.g "opframe" j)
    (ht : ∀ S', S' ≠ S → (tabOf s' S' ↔ tabOf s S')) (hd : ∀ S', S' ≠ S → (detOf s' S' ↔ detOf s S')) (y : KPage) :
    statusOf s' y = if y = .utab S then statusOf s' (.utab S) else statusOf s y := by
  cases y with
  | frame f =>
    have hm := mappedIn_same hg hl f
    simp only [reduceCtorEq, ite_false, statusOf, inRec_same hopn hopf f]
    by_cases hmm : mappedIn s f
    · simp only [hmm, hm.2 hmm, ite_true]
    · simp only [hmm, mt hm.1 hmm, ite_false]
  | kroot => simp [statusOf]
  | uroot S' => simp [statusOf, hl]
  | utab S' =>
    by_cases hS : S' = S
    · subst hS; simp
    · have : KPage.utab S' ≠ KPage.utab S := fun e => hS (KPage.utab.inj e)
      simp only [this, ite_false, statusOf, ht S' hS, hd S' hS]

/-- The tables after a step by `k`, past its create with its space
alive before and after, that may move its space's table: the root's
entry is as the new `gone` says. -/
theorem memOf_move {s : Sys n} {g' : Store} {k : Fin n} {c' : Cpu} (h : Inv s)
    (hid : c'.id = (s.cpu k).id) (hpc' : 4 < c'.pc) (hpc : 4 < (s.cpu k).pc)
    (hdead' : c'.l "dead" = 0) (hdead : (s.cpu k).l "dead" = 0)
    (hg : ∀ v, g' "pte" v = s.g "pte" v) :
    memOf { s with g := g', cpu := upd s.cpu k c' } = fun pg i =>
      if pg = .uroot ((s.cpu k).id + 1) ∧ i = 0
      then (if c'.l "gone" = 0 then some (.utab ((s.cpu k).id + 1)) else none)
      else memOf s pg i := by
  have hl : ∀ S', liveOf { s with g := g', cpu := upd s.cpu k c' } S' ↔ liveOf s S' :=
    fun S' => liveOf_upd hid (by simp [hpc', hpc]) (by rw [hdead', hdead]) S'
  rw [memOf_tab ((s.cpu k).id + 1) hg hl (fun S' hS => by rw [tabOf_move h hid hpc' hdead']; simp [hS])]
  funext pg i
  by_cases hc : pg = .uroot ((s.cpu k).id + 1) ∧ i = 0
  · simp [hc, tabOf_move h hid hpc' hdead']
  · simp only [hc, ite_false]

/-- The statuses after such a step: the table's is as the new `gone`
says. -/
theorem statusOf_move {s : Sys n} {g' : Store} {k : Fin n} {c' : Cpu} (h : Inv s)
    (hid : c'.id = (s.cpu k).id) (hpc' : 4 < c'.pc) (hpc : 4 < (s.cpu k).pc)
    (hdead' : c'.l "dead" = 0) (hdead : (s.cpu k).l "dead" = 0)
    (hg : ∀ v, g' "pte" v = s.g "pte" v)
    (hopn : ∀ S', g' "opn" S' = s.g "opn" S') (hopf : ∀ j, g' "opframe" j = s.g "opframe" j) (y : KPage) :
    statusOf { s with g := g', cpu := upd s.cpu k c' } y =
      if y = .utab ((s.cpu k).id + 1)
      then (if c'.l "gone" = 0 then .reachable
            else if c'.l "gone" = 2 then .detached (.user ((s.cpu k).id + 1)) else .free)
      else statusOf s y := by
  have hl : ∀ S', liveOf { s with g := g', cpu := upd s.cpu k c' } S' ↔ liveOf s S' :=
    fun S' => liveOf_upd hid (by simp [hpc', hpc]) (by rw [hdead', hdead]) S'
  rw [statusOf_tab ((s.cpu k).id + 1) hg hl hopn hopf
        (fun S' hS => by rw [tabOf_move h hid hpc' hdead']; simp [hS])
        (fun S' hS => by rw [detOf_move h hid hpc' hdead']; simp [hS]) y]
  by_cases hy : y = .utab ((s.cpu k).id + 1)
  · simp [hy, statusOf, tabOf_move h hid hpc' hdead', detOf_move h hid hpc' hdead']
  · simp only [hy, ite_false]

/-- The entries of a space whose run is unmapped are zero. -/
theorem Inv.run_clear (h : Inv s) (k : Fin n) (hpc : 5 ≤ (s.cpu k).pc) (hm : ¬ (10 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 33))
    (hu : ¬ (54 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 72)) (hheld : (s.cpu k).l "held" = 1) :
    ∀ v, spaceOf v = (s.cpu k).id + 1 → s.g "pte" v = 0 :=
  h.pte_space_zero k ((h.cpu k).ownC hpc hm hu (by omega))

/-- pc 215, the trim's detach: tlb.lean's `unmap` of the root's entry
for the space's table, which opens the operation. The table is there
and empty (the scan answered nonzero, so the run is unmapped), and no
batch of the space's is in flight. -/
theorem trim_detach_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 215) : ∃ st', VM.Step st st' ∧ Abs (step progA s k v) st' := by
  have hk := h.cpu k
  have hd0 := hk.tLive (by omega)
  have hg0 := hk.tGone0 (by omega)
  have hz := h.run_clear k (by omega) (by omega) (by omega) (hk.tHeld (by omega))
  have hlive := h.live_own k (by omega) hd0
  have htab := h.tab_own k (by omega) hd0 hg0
  have hph : phaseOf (s.cpu k) = 0 := by simp [phaseOf, hp]
  have hops : st.ops (.user ((s.cpu k).id + 1)) = none := by
    rcases hA.opsUser k with ⟨ho, -⟩ | ⟨hph', -⟩ | ⟨r, hph', -, -⟩
    · exact ho
    all_goals (exfalso; omega)
  have hpar : st.parent ((s.cpu k).id + 1) [] 0 = some (.uroot ((s.cpu k).id + 1)) := by
    simp [St.parent, VM.hd, St.base, hA.split, hA.root, walkFrom]
  have hmem : st.mem (.uroot ((s.cpu k).id + 1)) 0 = some (.utab ((s.cpu k).id + 1)) := by
    rw [hA.mem]; simp [memOf, htab]
  have hown : st.ownerOf ((s.cpu k).id + 1) ([] ++ [0]) = .user ((s.cpu k).id + 1) := by
    simp [St.ownerOf, hA.split]
  have hmt : ∀ i, st.mem (.utab ((s.cpu k).id + 1)) i = none := fun i => by
    rw [hA.mem]; simp only [memOf]; rw [ite_eq_right]; intro e; exact absurd (hz i e.2.1) e.2.2
  refine ⟨_, VM.Step.unmap ((s.cpu k).id + 1) [] 0 (.uroot ((s.cpu k).id + 1)) (.utab ((s.cpu k).id + 1)) []
            hpar hmem (Or.inl ⟨by rw [hown]; exact hops, rfl⟩) (fun _ => by rw [hA.split]; decide)
            ((hA.live _).2 hlive), ?_⟩
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  refine ⟨hA.split, hA.root, hA.kroot, ?_, hA.cr3, hA.joined, hA.cpuset, ?_, ?_, ?_, ?_, ?_,
          hA.perm_same (fun v => rfl) (fun _ hz => hz)⟩
  · rw [hA.mem]
    refine ((memOf_move h ?_ ?_ ?_ ?_ hd0 (fun v => rfl)).trans ?_).symm
    · rfl
    · simp
    · omega
    · simp [upd_apply, hd0]
    · funext pg i; simp [upd_apply]
  · funext y
    simp only [hown, hA.status, inSub_utab_empty st.mem _ hmt]
    refine ((statusOf_move h ?_ ?_ ?_ ?_ hd0 (fun v => rfl) (fun S' => rfl) (fun j => rfl) y).trans ?_).symm
    · rfl
    · simp
    · omega
    · simp [upd_apply, hd0]
    · simp [upd_apply]
  rotate_left 3
  · intro S'; refine (hA.live S').trans (Iff.symm ?_); sp_hl hp
  · have hown' : st.ownerOf ((s.cpu k).id + 1) [0] = .user ((s.cpu k).id + 1) := hown
    simp [hown', hA.opsKern]
  · intro c
    by_cases hck : c = k
    · subst hck
      simp only [upd_same, hown, ite_true]
      refine Or.inr (Or.inl ⟨by simp [phaseOf], ?_⟩)
      simp [pathsOf]
    · simp only [upd_ne _ _ _ _ hck, hown]
      have hne : Owner.user ((s.cpu c).id + 1) ≠ Owner.user ((s.cpu k).id + 1) := fun e => by
        have := h.id_ne hck; have := Owner.user.inj e; omega
      simp only [hne, ite_false]; exact hA.opsUser c
  · intro S' hS'
    have hne : Owner.user S' ≠ Owner.user ((s.cpu k).id + 1) := fun e => by
      have := hS' k; simp only [upd_same] at this; exact this (Owner.user.inj e)
    simp only [hown, hne, ite_false]
    exact hA.opsOther S' (ne_ids_upd hS' rfl)

/-- pc 217, the trim's cross-call: the snapshot and the members'
acknowledgements, as pc 69's and pc 180's, over the table's path:
each member drops every pair at the path, at a prefix of it and
below it. -/
theorem trim_flush_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 217) : ∃ st', VM.Reach st st' ∧ Abs (step progA s k v) st' := by
  have hk := h.cpu k
  have hph : phaseOf (s.cpu k) = 1 := by simp [phaseOf, hp]
  rcases hA.opsUser k with ⟨-, hw⟩ | ⟨-, ho⟩ | ⟨r, hw, -, -⟩
  all_goals try (exfalso; omega)
  -- the snapshot
  let S := (s.cpu k).id + 1
  let st1 : St KPage Nat (Fin n) :=
    { st with ops := fun o' => if o' = .user S
                      then some { paths := pathsOf (s.cpu k), phase := .flushing (st.members (.user S)) } else st.ops o' }
  have hs1 : VM.Step st st1 := VM.Step.snapshot (.user S) _ ho rfl
  have hop1 : st1.ops (.user S) = some { paths := pathsOf (s.cpu k), phase := .flushing (st.members (.user S)) } := by
    simp [st1]
  -- the members acknowledge: the CPUs in the space's set
  let L : List (Fin n) := (List.finRange n).filter (fun c => decide (st.cpuset S c))
  have hLnd : L.Nodup := (List.nodup_finRange n).filter _
  have hmemL : ∀ c, c ∈ L ↔ st.cpuset S c := by
    intro c
    simp only [L, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  have hmembers : ∀ c, st.members (.user S) c ↔ st.cpuset S c := fun c => Iff.rfl
  obtain ⟨st', hre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    acks (.user S) st1 (pathsOf (s.cpu k)) (st.members (.user S)) hop1 L hLnd (fun c hc => (hmemL c).1 hc)
  refine ⟨st', reach_trans (VM.Reach.step VM.Reach.refl hs1) hre, ?_⟩
  have hst1 : st1.split = st.split ∧ st1.root = st.root ∧ st1.kroot = st.kroot ∧ st1.mem = st.mem ∧ st1.cr3 = st.cr3 ∧
      st1.joined = st.joined ∧ st1.cpuset = st.cpuset ∧ st1.status = st.status ∧ st1.ops .kern = st.ops .kern ∧
      st1.live = st.live :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [st1], rfl⟩
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  refine ⟨h1.trans (hst1.1.trans hA.split), fun S' => (congrFun h2 S').trans (congrFun hst1.2.1 S' ▸ hA.root S'),
          h3.trans (hst1.2.2.1.trans hA.kroot), ?_,
          fun c => (congrFun h5 c).trans (congrFun hst1.2.2.2.2.1 c ▸ hA.cr3 c),
          fun c => (congrFun h6 c).trans (congrFun hst1.2.2.2.2.2.1 c ▸ hA.joined c),
          fun S' c => by rw [h7, hst1.2.2.2.2.2.2.1, h5, hst1.2.2.2.2.1, h6, hst1.2.2.2.2.2.1]; exact hA.cpuset S' c,
          ?_, ?_, ?_, ?_, ?_, fun v => by rw [h12]; exact hA.perm_same (fun v => rfl) (fun _ hz => hz) v⟩
  · rw [h4, hst1.2.2.2.1, hA.mem]; refine (memOf_same ?_ ?_).symm
    · intro v; rfl
    · sp_hl hp
  · rw [h8, hst1.2.2.2.2.2.2.2.1, hA.status]; refine (statusOf_same ?_ ?_ ?_ ?_).symm
    · intro v; rfl
    · sp_hl hp
    · intro S'; rfl
    · intro j; rfl
  rotate_left 3
  · intro S'; rw [h11, hst1.2.2.2.2.2.2.2.2.2]; refine (hA.live S').trans (Iff.symm ?_); sp_hl hp
  · rw [h9 .kern (by simp), hst1.2.2.2.2.2.2.2.2.1]; exact hA.opsKern
  · intro c
    by_cases hck : c = k
    · subst hck
      simp only [upd_same]
      refine Or.inr (Or.inr ⟨fun c => st.members (.user S) c ∧ c ∉ L, ?_, ?_, ?_⟩)
      · simp [phaseOf]
      · intro c' hc'; exact hc'.2 ((hmemL c').2 ((hmembers c').1 hc'.1))
      · rw [h10]; congr 2; simp [pathsOf, hp]
    · simp only [upd_ne _ _ _ _ hck]
      have hne : Owner.user ((s.cpu c).id + 1) ≠ Owner.user S := fun e => by
        have := h.id_ne hck; have := Owner.user.inj e; omega
      rw [h9 _ hne]; simp only [st1, hne, ite_false]; exact hA.opsUser c
  · intro S' hS'
    have hne : Owner.user S' ≠ Owner.user S := fun e => by
      have := hS' k; simp only [upd_same] at this; exact this (Owner.user.inj e)
    rw [h9 _ hne]; simp only [st1, hne, ite_false]
    exact hA.opsOther S' (ne_ids_upd hS' rfl)

/-- pc 218, the trim's completion: tlb.lean's `done`. The space's
record is empty, so the one page the operation detached is the
table, and it is free after. -/
theorem trim_done_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 218) : ∃ st', VM.Step st st' ∧ Abs (step progA s k v) st' := by
  have hk := h.cpu k
  have hd0 := hk.tLive (by omega)
  have hg2 := hk.tGone2 (by omega)
  have hz := h.run_clear k (by omega) (by omega) (by omega) (hk.tHeld (by omega))
  have hop0 : s.g "opn" ((s.cpu k).id + 1) = 0 := hk.opnZero (by omega)
  have hph : phaseOf (s.cpu k) = 3 := by simp [phaseOf, hp]
  have hnt0 : ¬ tabOf s ((s.cpu k).id + 1) := h.not_tab k (by omega)
  have hdt0 : detOf s ((s.cpu k).id + 1) := ⟨k, rfl, by omega, hd0, hg2⟩
  -- the pages the operation detached: the table alone
  have hdet : ∀ y, statusOf s y = .detached (.user ((s.cpu k).id + 1)) ↔ y = .utab ((s.cpu k).id + 1) := by
    intro y
    cases y with
    | frame f =>
      simp only [reduceCtorEq, iff_false, statusOf]
      split
      · intro e; cases e
      · split
        · rename_i hr
          intro e
          obtain ⟨-, i, hi, -⟩ := hr
          rw [Owner.user.inj (Status.detached.inj e), hop0] at hi; omega
        · intro e; cases e
    | kroot => simp [statusOf]
    | uroot S' => simp only [reduceCtorEq, iff_false, statusOf]; split <;> intro e <;> cases e
    | utab S' =>
      simp only [KPage.utab.injEq, statusOf]
      constructor
      · intro e
        split at e
        · cases e
        · split at e
          · exact Owner.user.inj (Status.detached.inj e)
          · cases e
      · rintro rfl; simp [hnt0, hdt0]
  rcases hA.opsUser k with ⟨-, hw⟩ | ⟨hw, -⟩ | ⟨r, -, hr, ho⟩
  all_goals try (exfalso; omega)
  refine ⟨_, VM.Step.done (.user ((s.cpu k).id + 1)) _ r ho rfl hr, ?_⟩
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  refine ⟨hA.split, hA.root, hA.kroot, ?_, hA.cr3, hA.joined, hA.cpuset, ?_, ?_, ?_, ?_, ?_,
          hA.perm_same (fun v => rfl) (fun _ hz => hz)⟩
  · funext pg i
    simp only [hA.status, hdet, hA.mem]
    refine ((congrFun (congrFun (memOf_move h ?_ ?_ ?_ ?_ hd0 (fun v => rfl)) pg) i).trans ?_).symm
    · rfl
    · simp
    · omega
    · simp [upd_apply, hd0]
    · by_cases hpg : pg = .utab ((s.cpu k).id + 1)
      · subst hpg
        have hm : memOf s (.utab ((s.cpu k).id + 1)) i = none := by
          simp only [memOf]; rw [ite_eq_right]; intro e; exact absurd (hz i e.2.1) e.2.2
        simp [hm]
      · by_cases hr : pg = .uroot ((s.cpu k).id + 1) ∧ i = 0
        · obtain ⟨rfl, rfl⟩ := hr; simp [upd_apply, memOf, hnt0]
        · simp [hpg, hr]
  · funext y
    simp only [hA.status, hdet]
    refine ((statusOf_move h ?_ ?_ ?_ ?_ hd0 (fun v => rfl) (fun S' => rfl) (fun j => rfl) y).trans ?_).symm
    · rfl
    · simp
    · omega
    · simp [upd_apply, hd0]
    · simp [upd_apply]
  rotate_left 3
  · intro S'; refine (hA.live S').trans (Iff.symm ?_); sp_hl hp
  · simp [hA.opsKern]
  · intro c
    by_cases hck : c = k
    · subst hck; simp only [upd_same, ite_true]; exact Or.inl ⟨rfl, by simp [phaseOf]⟩
    · simp only [upd_ne _ _ _ _ hck]
      have hne : Owner.user ((s.cpu c).id + 1) ≠ Owner.user ((s.cpu k).id + 1) := fun e => by
        have := h.id_ne hck; have := Owner.user.inj e; omega
      simp only [hne, ite_false]; exact hA.opsUser c
  · intro S' hS'
    have hne : Owner.user S' ≠ Owner.user ((s.cpu k).id + 1) := fun e => by
      have := hS' k; simp only [upd_same] at this; exact this (Owner.user.inj e)
    simp only [hne, ite_false]
    exact hA.opsOther S' (ne_ids_upd hS' rfl)

/-- pc 225, the reserve: tlb.lean's `map` of the space's table, a
free page, at the root's entry, which is empty. No flush, as for
any map. -/
theorem reserve_step (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st)
    (hp : (s.cpu k).pc = 225) : ∃ st', VM.Step st st' ∧ Abs (step progA s k v) st' := by
  have hk := h.cpu k
  have hd0 := hk.tLive (by omega)
  have hg2 : (s.cpu k).l "gone" ≠ 2 := by have := hk.gone2R; omega
  have hlive := h.live_own k (by omega) hd0
  have hndt0 : ¬ detOf s ((s.cpu k).id + 1) := h.not_det k hg2
  have hpar : st.parent ((s.cpu k).id + 1) [] 0 = some (.uroot ((s.cpu k).id + 1)) := by
    simp [St.parent, VM.hd, St.base, hA.split, hA.root, walkFrom]
  have hg1 := hk.rGone hp
  have hnt0 : ¬ tabOf s ((s.cpu k).id + 1) := h.not_tab k (by omega)
  have hmem0 : st.mem (.uroot ((s.cpu k).id + 1)) 0 = none := by rw [hA.mem]; simp [memOf, hnt0]
  have hfree : st.status (.utab ((s.cpu k).id + 1)) = .free := by
    rw [hA.status]; simp only [statusOf, hnt0, hndt0, ite_false]
  refine ⟨_, VM.Step.map ((s.cpu k).id + 1) [] 0 (.uroot ((s.cpu k).id + 1)) (.utab ((s.cpu k).id + 1)) Perm.rw
            hpar hmem0 hfree (fun _ => by rw [hA.split]; decide) ((hA.live _).2 hlive), ?_⟩
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  refine ⟨hA.split, hA.root, hA.kroot, ?_, hA.cr3, hA.joined, hA.cpuset, ?_, hA.opsKern, ?_, ?_, ?_, ?_⟩
  · rw [hA.mem]
    refine ((memOf_move h ?_ ?_ ?_ ?_ hd0 (fun v => rfl)).trans ?_).symm
    · rfl
    · simp
    · omega
    · simp [upd_apply, hd0]
    · funext pg i; simp [upd_apply]
  · funext y
    rw [hA.status]
    refine ((statusOf_move h ?_ ?_ ?_ ?_ hd0 (fun v => rfl) (fun S' => rfl) (fun j => rfl) y).trans ?_).symm
    · rfl
    · simp
    · omega
    · simp [upd_apply, hd0]
    · simp [upd_apply]
  rotate_left 2
  · intro S'; refine (hA.live S').trans (Iff.symm ?_); sp_hl hp
  · intro v hv
    simp only [reduceCtorEq, false_and, ite_false]
    exact hA.perm v hv
  sp_ops hp

/-- Every step of the program is a run of the machine. -/
theorem sim (k : Fin n) (v : Nat) (h : Inv s) {st : St KPage Nat (Fin n)} (hA : Abs s st) :
    ∃ st', VM.Reach st st' ∧ Abs (step progA s k v) st' := by
  by_cases h4 : (s.cpu k).pc = 4
  · exact create_step k v h hA h4
  by_cases h28' : (s.cpu k).pc = 28
  · exact ⟨st, VM.Reach.refl, prm_map_step k v h hA h28'⟩
  by_cases h28 : (s.cpu k).pc = 29
  · obtain ⟨st', hs, hA'⟩ := map_step k v h hA h28; exact ⟨st', VM.Reach.step VM.Reach.refl hs, hA'⟩
  by_cases h60 : (s.cpu k).pc = 61
  · exact ⟨st, VM.Reach.refl, opset_step k v h hA h60⟩
  by_cases h61 : (s.cpu k).pc = 62
  · exact ⟨st, VM.Reach.refl, opgrow_step k v h hA h61⟩
  by_cases h62 : (s.cpu k).pc = 63
  · obtain ⟨st', hs, hA'⟩ := unmap_step k v h hA h62; exact ⟨st', VM.Reach.step VM.Reach.refl hs, hA'⟩
  by_cases h68 : (s.cpu k).pc = 69
  · exact flush_step k v h hA h68
  by_cases h69 : (s.cpu k).pc = 70
  · obtain ⟨st', hs, hA'⟩ := done_step k v h hA h69; exact ⟨st', VM.Reach.step VM.Reach.refl hs, hA'⟩
  by_cases h79 : (s.cpu k).pc = 80
  · exact join_step k v h hA (Or.inl h79)
  by_cases h80 : (s.cpu k).pc = 81
  · exact load_step k v h hA (Or.inl h80)
  by_cases h81 : (s.cpu k).pc = 82
  · exact ⟨st, VM.Reach.refl, unjoin_step k v h hA (Or.inl h81)⟩
  by_cases h148 : (s.cpu k).pc = 148
  · exact join_step k v h hA (Or.inr h148)
  by_cases h149 : (s.cpu k).pc = 149
  · exact load_step k v h hA (Or.inr h149)
  by_cases h150 : (s.cpu k).pc = 150
  · exact ⟨st, VM.Reach.refl, unjoin_step k v h hA (Or.inr h150)⟩
  by_cases h94 : (s.cpu k).pc = 114
  · obtain ⟨st', hs, hA'⟩ := destroy_step k v h hA h94; exact ⟨st', VM.Reach.step VM.Reach.refl hs, hA'⟩
  by_cases h121 : (s.cpu k).pc = 178
  · obtain ⟨st', hs, hA'⟩ := narrow_step k v h hA h121; exact ⟨st', VM.Reach.step VM.Reach.refl hs, hA'⟩
  by_cases h123 : (s.cpu k).pc = 180
  · exact flush_one_step k v h hA h123
  by_cases h124 : (s.cpu k).pc = 181
  · obtain ⟨st', hs, hA'⟩ := done_one_step k v h hA h124; exact ⟨st', VM.Reach.step VM.Reach.refl hs, hA'⟩
  by_cases h129 : (s.cpu k).pc = 186
  · obtain ⟨st', hs, hA'⟩ := widen_step k v h hA h129; exact ⟨st', VM.Reach.step VM.Reach.refl hs, hA'⟩
  by_cases h215 : (s.cpu k).pc = 215
  · obtain ⟨st', hs, hA'⟩ := trim_detach_step k v h hA h215; exact ⟨st', VM.Reach.step VM.Reach.refl hs, hA'⟩
  by_cases h217 : (s.cpu k).pc = 217
  · exact trim_flush_step k v h hA h217
  by_cases h218 : (s.cpu k).pc = 218
  · obtain ⟨st', hs, hA'⟩ := trim_done_step k v h hA h218; exact ⟨st', VM.Reach.step VM.Reach.refl hs, hA'⟩
  by_cases h225 : (s.cpu k).pc = 225
  · obtain ⟨st', hs, hA'⟩ := reserve_step k v h hA h225; exact ⟨st', VM.Reach.step VM.Reach.refl hs, hA'⟩
  exact ⟨st, VM.Reach.refl, stutter_step k v h hA ⟨h4, h28', h28, h60, h61, h62, h68, h69, h79, h80, h81, h94, h121, h123, h124, h129, h148, h149, h150, h215, h217, h218, h225⟩⟩

/-! ## The kernel and the hardware together -/

inductive CReach : Sys n → St KPage Nat (Fin n) → Prop
  | start : CReach (init n) (absOf (init n) (fun _ _ _ _ => False))
  | soft {s : Sys n} {st st' : St KPage Nat (Fin n)} (k : Fin n) (v : Nat) :
      CReach s st → VM.Reach st st' → Abs (step progA s k v) st' → CReach (step progA s k v) st'
  | fill {s : Sys n} {st : St KPage Nat (Fin n)} (c : Fin n) (p : Path) (x : KPage) (w : Perm) (hd : st.derivable c p x)
      (hw : st.mapsAt x w) (hr : w.r = true) :
      CReach s st → CReach s { st with cache := fun c' p' x' w' => st.cache c' p' x' w' ∨ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) }
  | evict {s : Sys n} {st : St KPage Nat (Fin n)} (c : Fin n) (p : Path) (x : KPage) (w : Perm) :
      CReach s st → CReach s { st with cache := fun c' p' x' w' => st.cache c' p' x' w' ∧ ¬ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) }

/-- `Abs` says nothing about the TLBs. -/
theorem Abs.tlb {s : Sys n} {st : St KPage Nat (Fin n)} (hA : Abs s st) (t : Fin n → Path → KPage → Perm → Prop) :
    Abs s { st with cache := t } :=
  ⟨hA.split, hA.root, hA.kroot, hA.mem, hA.cr3, hA.joined, hA.cpuset, hA.status, hA.opsKern, hA.opsUser, hA.opsOther,
   hA.live, hA.perm⟩

theorem phaseOf_init (c : Fin n) : phaseOf ((init n).cpu c) = 0 := by simp [phaseOf, init]

/-- Along every combined trace the program is reachable, the machine's
state is the program's, and the machine's invariant holds. -/
theorem creach_inv {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReach s st) :
    Model.Reach progA (init n) s ∧ Abs s st ∧ VM.Inv st := by
  induction h with
  | start => exact ⟨Model.Reach.refl, absOf_abs phaseOf_init _, abs_init_inv⟩
  | soft k v _ hre hA ih => exact ⟨Model.Reach.next k v ih.1, hA, VM.inv_reach hre ih.2.2⟩
  | fill c p x w hd hw hr _ ih => exact ⟨ih.1, ih.2.1.tlb _, VM.inv_step (VM.Step.fill c p x w hd hw hr) ih.2.2⟩
  | evict c p x w _ ih => exact ⟨ih.1, ih.2.1.tlb _, VM.inv_step (VM.Step.evict c p x w) ih.2.2⟩

/-- The program never asks the machine for a step it forbids. -/
theorem creach_sim {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReach s st) (k : Fin n) (v : Nat) :
    ∃ st', CReach (step progA s k v) st' := by
  obtain ⟨hr, hA, -⟩ := creach_inv h
  obtain ⟨st', hre, hA'⟩ := sim k v (inv_reach hr) hA
  exact ⟨st', CReach.soft k v h hre hA'⟩

/-! ## The chain -/

/-- The frames reached from `f` through `next` in at most `m` links,
stopping at the null frame. -/
def chainOf (g : Store) (f : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => if f = 0 then [] else f :: chainOf g (g "next" f) m

/-- The run's frames from `j` down. -/
def runDown (id : Nat) : Nat → List Nat
  | 0 => []
  | j + 1 => pg id j :: runDown id j

theorem chain_run {g : Store} {id : Nat} (hc : chainBelow (g "next") id 4) :
    ∀ m, m ≤ 4 → chainOf g (prevOf id m) m = runDown id m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    simp only [chainOf, prevOf, runDown, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    have hp : pg id j ≠ 0 := pg_pos id j
    simp only [hp, ite_false]
    congr 1
    rw [hc.h j (by omega)]
    exact ih (by omega)

/-! ## The theorems -/

/-- At pc 72, where `space_unmap_run` returns: each frame of the run is
free to the machine, so in no CPU's TLB and in no table (tlb.lean,
free_uncached, free_unreferenced), and the chain from `head` is the
run's frames. -/
theorem clean_of_abs {s : Sys n} {st : St KPage Nat (Fin n)} (h : Inv s) (hA : Abs s st) (hI : VM.Inv st)
    (k : Fin n) (hp : (s.cpu k).pc = 72) :
    (∀ j, j < (s.cpu k).l "n" →
      (∀ c p, ¬ st.tlb c p (.frame ((s.cpu k).l "va" + j))) ∧
      (∀ P i, st.mem P i ≠ some (.frame ((s.cpu k).l "va" + j)))) ∧
    chainOf s.g ((s.cpu k).l "head") ((s.cpu k).l "n") = runDown (s.cpu k).id ((s.cpu k).l "n") := by
  have hk := h.cpu k
  have hn := hk.unN (by omega)
  have hva := hk.unVa (by omega)
  have hall := hk.unAll hp
  have hi4 := hk.unIEnd (by omega)
  have hhead := hk.unHead (by omega)
  have hchain := hk.unChain (by omega)
  have hop0 := hk.opnZero (by omega)
  refine ⟨fun j hj => ?_, ?_⟩
  · have hpg : (s.cpu k).l "va" + j = pg (s.cpu k).id j := by rw [hva]; rfl
    rw [hpg]
    have hpte : s.g "pte" (pg (s.cpu k).id j) = 0 := hall.h j (Nat.zero_le _) (by omega)
    have hnm := h.not_mapped _ hpte
    have hnr : ¬ inRec s (pg (s.cpu k).id j) := by
      rintro ⟨j', hj', -, -⟩
      rw [spaceOf_pg _ _ (by omega), hop0] at hj'; omega
    have hfree : st.status (.frame (pg (s.cpu k).id j)) = .free := by
      rw [hA.status]
      have h2 : ¬ (pg (s.cpu k).id j ≠ 0 ∧ inRec s (pg (s.cpu k).id j)) := fun ⟨_, hr⟩ => hnr hr
      simp only [statusOf, hnm, h2, ite_false]
    exact ⟨fun c p => VM.free_uncached hI _ hfree c p, fun P i => VM.free_unreferenced hI _ hfree P i⟩
  · rw [hn, hhead, hi4]
    exact chain_run (by rw [← hi4]; exact hchain) 4 (Nat.le_refl _)

theorem unmap_clean {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReach s st) (k : Fin n) (hp : (s.cpu k).pc = 72) :
    (∀ j, j < (s.cpu k).l "n" →
      (∀ c p, ¬ st.tlb c p (.frame ((s.cpu k).l "va" + j))) ∧
      (∀ P i, st.mem P i ≠ some (.frame ((s.cpu k).l "va" + j)))) ∧
    chainOf s.g ((s.cpu k).l "head") ((s.cpu k).l "n") = runDown (s.cpu k).id ((s.cpu k).l "n") := by
  obtain ⟨hr, hA, hI⟩ := creach_inv h
  exact clean_of_abs (inv_reach hr) hA hI k hp

/-! ## The trim's headline -/

/-- Along every combined trace, a pair is stale only under the
operation of its path's owner in the CPU's loaded space
(vm/tlb_untouched.lean, `Own`): the trim's steps are the machine's,
so they keep it. -/
theorem creach_own {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReach s st) : VM.Own st := by
  induction h with
  | start => exact VM.own_of_empty (fun _ _ _ _ hc => hc)
  | soft k v hc hre _ ih => exact VM.own_reach hre (creach_inv hc).2.2 ih
  | fill c p x w hd hw hr hc ih => exact VM.own_step (creach_inv hc).2.2 ih (VM.Step.fill c p x w hd hw hr)
  | evict c p x w hc ih => exact VM.own_step (creach_inv hc).2.2 ih (VM.Step.evict c p x w)

/-- At pc 219, where the cross-call of `space_trim` has returned and
`space_tables_free` is about to give the table's frame back: the
table is free to the machine, so no CPU holds a pair for it at any
path (a paging-structure entry is the pair at the table's own path),
and no table names it (tlb.lean, free_uncached, free_unreferenced). -/
theorem trim_clean_of_abs {s : Sys n} {st : St KPage Nat (Fin n)} (h : Inv s) (hA : Abs s st) (hI : VM.Inv st)
    (k : Fin n) (hp : (s.cpu k).pc = 219) :
    (∀ c p, ¬ st.tlb c p (.utab ((s.cpu k).id + 1))) ∧ (∀ P i, st.mem P i ≠ some (.utab ((s.cpu k).id + 1))) := by
  have hk := h.cpu k
  have hg1 := hk.tGone1 (by omega)
  have hnt := h.not_tab k (by omega)
  have hnd := h.not_det k (by omega)
  have hfree : st.status (.utab ((s.cpu k).id + 1)) = .free := by
    rw [hA.status]; simp only [statusOf, hnt, hnd, ite_false]
  exact ⟨fun c p => VM.free_uncached hI _ hfree c p, fun P i => VM.free_unreferenced hI _ hfree P i⟩

theorem trim_clean {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReach s st) (k : Fin n) (hp : (s.cpu k).pc = 219) :
    (∀ c p, ¬ st.tlb c p (.utab ((s.cpu k).id + 1))) ∧ (∀ P i, st.mem P i ≠ some (.utab ((s.cpu k).id + 1))) := by
  obtain ⟨hr, hA, hI⟩ := creach_inv h
  exact trim_clean_of_abs (inv_reach hr) hA hI k hp

/-- While a space's table is gone and no trim of it is in flight, no
CPU that has the space loaded holds any pair of its user half: the
reserve's `map` of a new table (pc 225) is of an entry cached
nowhere, and a mapper that finds the root's entry empty and makes a
table there owes no flush (vm/tlb_untouched.lean,
`untouched_uncached`, which needs `Own`). -/
theorem trim_gone_uncached {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReach s st) (k : Fin n)
    (hg : (s.cpu k).l "gone" = 1)
    (c : Fin n) (hc : st.cr3 c = (s.cpu k).id + 1) (r : Path) (x : KPage) : ¬ st.tlb c ([0] ++ r) x := by
  obtain ⟨hr, hA, hI⟩ := creach_inv h
  have hinv := inv_reach hr
  have hk := hinv.cpu k
  have hnt := hinv.not_tab k (by omega)
  have hph : phaseOf (s.cpu k) = 0 := by
    have h2 : ¬ (216 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 218) := fun e => by have := hk.tGone2 e; omega
    have h54 : ¬ (54 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 70) := fun e => by
      have := hk.unHeld0 (by omega); have := hk.goneHeld; omega
    have h179 : ¬ (179 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 181) := fun e => by
      have := (hk.pLive (by omega)).1; have := hk.goneHeld; omega
    unfold phaseOf; (repeat' split) <;> omega
  have hops : st.ops (.user ((s.cpu k).id + 1)) = none := by
    rcases hA.opsUser k with ⟨ho, -⟩ | ⟨hph', -⟩ | ⟨r, hph', -, -⟩
    · exact ho
    all_goals (exfalso; omega)
  have hpar : st.parent ((s.cpu k).id + 1) [] 0 = some (.uroot ((s.cpu k).id + 1)) := by
    simp [St.parent, VM.hd, St.base, hA.split, hA.root, walkFrom]
  have hmem0 : st.mem (.uroot ((s.cpu k).id + 1)) 0 = none := by rw [hA.mem]; simp [memOf, hnt]
  exact VM.untouched_uncached (creach_own h) ((s.cpu k).id + 1) [] 0 _ hpar hmem0
    (by simp [VM.hd, hA.split]) hops c hc r x

/-! ## The destroy's headline -/

/-- At pc 115, where `space_half_free` has returned: the space's root,
its table and every frame of its run (mapped or not when the space was
destroyed) are free to the machine, so in no CPU's TLB and in no
table, with no flush having been done. -/
theorem destroy_clean_of_abs {s : Sys n} {st : St KPage Nat (Fin n)} (h : Inv s) (hA : Abs s st) (hI : VM.Inv st)
    (k : Fin n) (hp : (s.cpu k).pc = 115) :
    ((∀ c p, ¬ st.tlb c p (.uroot ((s.cpu k).id + 1))) ∧ (∀ P i, st.mem P i ≠ some (.uroot ((s.cpu k).id + 1)))) ∧
    ((∀ c p, ¬ st.tlb c p (.utab ((s.cpu k).id + 1))) ∧ (∀ P i, st.mem P i ≠ some (.utab ((s.cpu k).id + 1)))) ∧
    ∀ j, j < 4 →
      (∀ c p, ¬ st.tlb c p (.frame (pg (s.cpu k).id j))) ∧ (∀ P i, st.mem P i ≠ some (.frame (pg (s.cpu k).id j))) := by
  have hk := h.cpu k
  have hd1 := hk.dead1 (by omega)
  have hop0 := hk.opnZero (by omega)
  have hnl : ¬ liveOf s ((s.cpu k).id + 1) := by
    rintro (h0 | ⟨c, hc, -, hdc⟩)
    · omega
    · have : c = k := Fin.ext (by rw [← h.ids c, ← h.ids k]; omega)
      subst this; omega
  have clean : ∀ y, st.status y = .free → (∀ c p, ¬ st.tlb c p y) ∧ (∀ P i, st.mem P i ≠ some y) :=
    fun y hy => ⟨fun c p => VM.free_uncached hI y hy c p, fun P i => VM.free_unreferenced hI y hy P i⟩
  have hnt : ¬ tabOf s ((s.cpu k).id + 1) := fun e => hnl e.live
  have hndt : ¬ detOf s ((s.cpu k).id + 1) := fun e => hnl e.live
  refine ⟨clean _ ?_, clean _ ?_, fun j hj => clean _ ?_⟩
  · rw [hA.status]; simp [statusOf, hnl]
  · rw [hA.status]; simp [statusOf, hnt, hndt]
  · rw [hA.status]
    have hnm : ¬ mappedIn s (pg (s.cpu k).id j) := by
      rintro ⟨hf, v, hlv, hv⟩
      rw [h.pte_unique v _ hv hf, spaceOf_pg _ _ hj] at hlv
      exact hnl hlv
    have hnr : ¬ (pg (s.cpu k).id j ≠ 0 ∧ inRec s (pg (s.cpu k).id j)) := by
      rintro ⟨-, j', hj', -, -⟩
      rw [spaceOf_pg _ _ hj, hop0] at hj'; omega
    simp only [statusOf, hnm, hnr, ite_false]

/-! ## The narrowing's headline -/

/-- At pc 182, where the narrowing of the run's first page has completed
(`done`): the table still holds the narrowed word, the page mapped with
read-only, and no CPU that owns a path through the space's user half
holds a pair for the page with a permission read-only does not allow:
none that can write and none that can execute. This is tlb.lean's
`narrow_done_clean` read off the program: the operation is done, so
`permOK` leaves only the table's word to grant a cached permission,
and the table's word is the narrowed one. -/
theorem narrow_clean_of_abs {s : Sys n} {st : St KPage Nat (Fin n)} (h : Inv s) (hA : Abs s st) (hI : VM.Inv st)
    (k : Fin n) (hp : (s.cpu k).pc = 182) :
    st.mem (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0) = some (.frame (pg (s.cpu k).id 0)) ∧
    (st.perm (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0) = Perm.ro ∨
     st.perm (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0) = Perm.none) ∧
    (∀ c p, st.ownerOf (st.cr3 c) p = .user ((s.cpu k).id + 1) →
      ∀ w, ¬ Perm.le w (st.perm (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0)) →
        ¬ st.cache c p (.frame (pg (s.cpu k).id 0)) w) ∧
    (st.perm (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0) = Perm.none →
      ∀ c p, st.ownerOf (st.cr3 c) p = .user ((s.cpu k).id + 1) →
        ∀ w, ¬ st.cache c p (.frame (pg (s.cpu k).id 0)) w) := by
  have hk := h.cpu k
  have hpl := hk.pLive (by omega)
  have hprot := hk.protC
  have hprm : s.g "prm" (pg (s.cpu k).id 0) = 0 ∨ s.g "prm" (pg (s.cpu k).id 0) = 4 ∨
      s.g "prm" (pg (s.cpu k).id 0) = 8 := by
    have := hk.pOld2 (by omega); have := VM.Prot.floor_code _ hprot; omega
  have hpte : s.g "pte" (pg (s.cpu k).id 0) = pg (s.cpu k).id 0 :=
    (hk.ownM (by omega) (by omega) (by omega) hpl.1).h 0 (Nat.le_refl _) (by omega)
  have hsp := spaceOf_pg (s.cpu k).id 0 (by omega)
  have hlive := h.live_own k (by omega) hpl.2
  have hmem : st.mem (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0) = some (.frame (pg (s.cpu k).id 0)) := by
    rw [hA.mem]; simp [memOf, hpte, hsp, pg_pos, hlive]
  have hperm : st.perm (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0) = Perm.ro ∨
      st.perm (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0) = Perm.none := by
    have := hA.perm (pg (s.cpu k).id 0) (by rw [hpte]; exact pg_pos _ _)
    rw [hsp] at this; rw [this]
    rcases hprm with h0 | h4 | h8
    · left; rw [h0]; rfl
    · right; rw [h4]; rfl
    · left; rw [h8]; rfl
  have hops : st.ops (.user ((s.cpu k).id + 1)) = none := by
    rcases hA.opsUser k with ⟨ho, -⟩ | ⟨hph, -⟩ | ⟨r, hph, -, -⟩
    · exact ho
    all_goals (exfalso; simp [phaseOf, hp] at hph)
  have hclean : ∀ c p, st.ownerOf (st.cr3 c) p = .user ((s.cpu k).id + 1) →
      ∀ w, ¬ Perm.le w (st.perm (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0)) →
        ¬ st.cache c p (.frame (pg (s.cpu k).id 0)) w := by
    intro c p hown w hw hc
    rcases hI.permOK c p _ w hc with ⟨P1, j1, hm1, hle⟩ | ⟨op, hop, -, -⟩
    · obtain ⟨hP, hj⟩ := hI.uniqParent P1 j1 _ _ _ hm1 hmem
      subst hP; subst hj
      exact hw hle
    · rw [hown, hops] at hop; cases hop
  refine ⟨hmem, hperm, hclean, fun hnone c p hown w hc => ?_⟩
  exact hclean c p hown w (hnone ▸ Perm.not_le_none (hI.cacheR c p _ w hc)) hc

theorem narrow_clean {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReach s st) (k : Fin n) (hp : (s.cpu k).pc = 182) :
    st.mem (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0) = some (.frame (pg (s.cpu k).id 0)) ∧
    (st.perm (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0) = Perm.ro ∨
     st.perm (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0) = Perm.none) ∧
    (∀ c p, st.ownerOf (st.cr3 c) p = .user ((s.cpu k).id + 1) →
      ∀ w, ¬ Perm.le w (st.perm (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0)) →
        ¬ st.cache c p (.frame (pg (s.cpu k).id 0)) w) ∧
    (st.perm (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0) = Perm.none →
      ∀ c p, st.ownerOf (st.cr3 c) p = .user ((s.cpu k).id + 1) →
        ∀ w, ¬ st.cache c p (.frame (pg (s.cpu k).id 0)) w) := by
  obtain ⟨hr, hA, hI⟩ := creach_inv h
  exact narrow_clean_of_abs (inv_reach hr) hA hI k hp

theorem destroy_clean {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReach s st) (k : Fin n) (hp : (s.cpu k).pc = 115) :
    ((∀ c p, ¬ st.tlb c p (.uroot ((s.cpu k).id + 1))) ∧ (∀ P i, st.mem P i ≠ some (.uroot ((s.cpu k).id + 1)))) ∧
    ((∀ c p, ¬ st.tlb c p (.utab ((s.cpu k).id + 1))) ∧ (∀ P i, st.mem P i ≠ some (.utab ((s.cpu k).id + 1)))) ∧
    ∀ j, j < 4 →
      (∀ c p, ¬ st.tlb c p (.frame (pg (s.cpu k).id j))) ∧ (∀ P i, st.mem P i ≠ some (.frame (pg (s.cpu k).id j))) := by
  obtain ⟨hr, hA, hI⟩ := creach_inv h
  exact destroy_clean_of_abs (inv_reach hr) hA hI k hp

/-! ## The same, read off the concrete program

The pc map is constructed from the test's statement (model/Call.lean,
`Contract.phiT`): the space's own instructions go to themselves, moved
by the bodies' sizes, and the lock's bodies by their maps
(concurrency/adaptive_call.lean). Concrete 14..51, 104..141, 227..264
and 344..381 (the protection's) are `acquire`, and the `release`s
follow each. -/
def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "owner" || w == "pte" || w == "opframe" || w == "opn" ||
                      w == "next" || w == "cr3" || w == "joined" || w == "prm" || w == "own" || w == "owe"
    keepL := fun x => x == "l" || x == "me" || x == "self" || x == "old" || x == "va" || x == "f" || x == "e" ||
                      x == "x" || x == "word" || x == "op" || x == "held" || x == "run" ||
                      x == "i" || x == "n" || x == "head" || x == "S" || x == "T" || x == "dead" ||
                      x == "pr" || x == "prot" || x == "pdone" ||
                      x == "tc" || x == "y" || x == "d" || x == "o" || x == "to" || x == "X" || x == "att" ||
                      x == "h" || x == "q" || x == "arg" || x == "cur" ||
                      x == "gone" || x == "k" || x == "j" || x == "tr"
    φ := lockContract.phiT (test absAcquire absRelease) }

theorem respects_ok : respects rmap progA = true := by decide +kernel
/-- The test's instructions read nothing that is the lock's own:
the pass over the abstract program that the lock's contract asks
(concurrency/adaptive_call.lean, `lockContract`). -/
theorem respects_lock : respects (lockContract.rmap (test absAcquire absRelease)) progA = true := by
  decide +kernel
/-- The program with the real bodies is the abstract one with each
call of the lock made the call of its real body. -/
theorem test_inline : lockContract.inline (test absAcquire absRelease) = test acquire release := by
  decide +kernel
/-- The program with the real lock refines the one over its
specification: by the lock's contract (model/Call.lean,
`Contract.simOK_inline_of`), with no check of the 534 instructions
that inline the real bodies. -/
theorem sim_ok : simOK rmap progC progA = true := by
  have h := lockContract.simOK_inline_of lockContract_ok (test absAcquire absRelease) rmap
    (lockContract.phiT_eq lockContract_ok _ (by decide)) (by decide) respects_lock respects_ok
  rwa [test_inline] at h

/-- `Abs` reads the entries, the records, the switch words, the pcs,
the loop counters, the `dead` flags and the ids: what the projection
keeps. -/
theorem Abs.congr {s s' : Sys n} {st : St KPage Nat (Fin n)}
    (hpte : ∀ v, s'.g "pte" v = s.g "pte" v) (hprm : ∀ v, s'.g "prm" v = s.g "prm" v) (hopn : ∀ S, s'.g "opn" S = s.g "opn" S)
    (hopf : ∀ j, s'.g "opframe" j = s.g "opframe" j)
    (hcr3 : ∀ c, s'.g "cr3" c = s.g "cr3" c) (hjoined : ∀ c, s'.g "joined" c = s.g "joined" c)
    (hpc : ∀ c, (s'.cpu c).pc = (s.cpu c).pc) (hid : ∀ c, (s'.cpu c).id = (s.cpu c).id)
    (hi : ∀ c, (s'.cpu c).l "i" = (s.cpu c).l "i") (hdead : ∀ c, (s'.cpu c).l "dead" = (s.cpu c).l "dead")
    (hgone : ∀ c, (s'.cpu c).l "gone" = (s.cpu c).l "gone") :
    Abs s' st ↔ Abs s st := by
  have hl : Same s s' := same_congr hid (fun c => by rw [hpc]) hdead hgone
  have hmem := memOf_same hpte hl
  have hst := statusOf_same hpte hl hopn hopf
  have hcl : ∀ c, clearedOf (s'.cpu c) = clearedOf (s.cpu c) := fun c => by simp [clearedOf, hpc, hi]
  have hph : ∀ c, phaseOf (s'.cpu c) = phaseOf (s.cpu c) := fun c => by simp [phaseOf, hpc, hcl]
  have hpa : ∀ c, pathsOf (s'.cpu c) = pathsOf (s.cpu c) := fun c => by simp [pathsOf, hcl, hid, hpc]
  have hj : ∀ c : Fin n, joinedSp s' c = joinedSp s c := joinedSp_same hcr3 hjoined
  constructor
  · intro hA
    exact ⟨hA.split, hA.root, hA.kroot, hA.mem.trans hmem, fun c => (hA.cr3 c).trans (hcr3 c.val),
           fun c => (hA.joined c).trans (hj c), hA.cpuset, hA.status.trans hst, hA.opsKern,
           fun c => by rw [← hid]; exact (hA.opsUser c).same (hph c).symm (hpa c).symm,
           fun S hS => hA.opsOther S (fun c => by rw [hid]; exact hS c),
           fun S => (hA.live S).trans (hl S).1,
           fun v hv => (hA.perm v (by first | (rw [← hpte v]; exact hv) | (rw [hpte v]; exact hv))).trans (by rw [hprm v])⟩
  · intro hA
    exact ⟨hA.split, hA.root, hA.kroot, hA.mem.trans hmem.symm, fun c => (hA.cr3 c).trans (hcr3 c.val).symm,
           fun c => (hA.joined c).trans (hj c).symm, hA.cpuset, hA.status.trans hst.symm, hA.opsKern,
           fun c => by rw [hid]; exact (hA.opsUser c).same (hph c) (hpa c),
           fun S hS => hA.opsOther S (fun c => by rw [← hid]; exact hS c),
           fun S => (hA.live S).trans (hl S).1.symm,
           fun v hv => (hA.perm v (by first | (rw [hpte v]; exact hv) | (rw [← hpte v]; exact hv))).trans (by rw [hprm v])⟩

theorem Abs.proj {s : Sys n} {st : St KPage Nat (Fin n)} : Abs (rmap.projS s) st ↔ Abs s st :=
  Abs.congr (fun v => by simp [RMap.projS, RMap.store, rmap]) (fun v => by simp [RMap.projS, RMap.store, rmap])
    (fun S => by simp [RMap.projS, RMap.store, rmap])
    (fun j => by simp [RMap.projS, RMap.store, rmap]) (fun c => by simp [RMap.projS, RMap.store, rmap])
    (fun c => by simp [RMap.projS, RMap.store, rmap]) (fun c => rfl) (fun c => rfl)
    (fun c => by simp [RMap.projS, RMap.proj, RMap.locals, rmap])
    (fun c => by simp [RMap.projS, RMap.proj, RMap.locals, rmap])
    (fun c => by simp [RMap.projS, RMap.proj, RMap.locals, rmap])

inductive CReachC : Sys n → St KPage Nat (Fin n) → Prop
  | start : CReachC (init n) (absOf (init n) (fun _ _ _ _ => False))
  | soft {s : Sys n} {st st' : St KPage Nat (Fin n)} (k : Fin n) (v : Nat) :
      CReachC s st → VM.Reach st st' → Abs (rmap.absS (step progC s k v)) st' → CReachC (step progC s k v) st'
  | fill {s : Sys n} {st : St KPage Nat (Fin n)} (c : Fin n) (p : Path) (x : KPage) (w : Perm) (hd : st.derivable c p x)
      (hw : st.mapsAt x w) (hr : w.r = true) :
      CReachC s st → CReachC s { st with cache := fun c' p' x' w' => st.cache c' p' x' w' ∨ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) }
  | evict {s : Sys n} {st : St KPage Nat (Fin n)} (c : Fin n) (p : Path) (x : KPage) (w : Perm) :
      CReachC s st → CReachC s { st with cache := fun c' p' x' w' => st.cache c' p' x' w' ∧ ¬ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) }

theorem phi_zero : rmap.φ 0 = 0 := by decide

theorem absS_init : rmap.absS (init n) = init n := by
  have hl : rmap.locals (fun _ => 0) = fun _ => 0 := by funext x; simp [RMap.locals]
  apply Sys.ext'
  · funext w i; simp [RMap.absS, RMap.store, init]
  · funext c; simp only [RMap.absS, RMap.abs, init, phi_zero, hl]
  · funext t; simp only [RMap.absS, RMap.absT, init, phi_zero, hl]

theorem creachC_inv {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReachC s st) :
    Model.Reach progC (init n) s ∧ Abs (rmap.absS s) st ∧ VM.Inv st := by
  induction h with
  | start =>
    refine ⟨Model.Reach.refl, ?_, abs_init_inv⟩
    rw [absS_init]; exact absOf_abs phaseOf_init _
  | soft k v _ hre hA ih => exact ⟨Model.Reach.next k v ih.1, hA, VM.inv_reach hre ih.2.2⟩
  | fill c p x w hd hw hr _ ih => exact ⟨ih.1, ih.2.1.tlb _, VM.inv_step (VM.Step.fill c p x w hd hw hr) ih.2.2⟩
  | evict c p x w _ ih => exact ⟨ih.1, ih.2.1.tlb _, VM.inv_step (VM.Step.evict c p x w) ih.2.2⟩

/-- Every step of the concrete program, the one the C has, has its run
of the machine. -/
theorem creachC_sim {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReachC s st) (k : Fin n) (v : Nat) :
    ∃ st', CReachC (step progC s k v) st' := by
  obtain ⟨hr, hA, -⟩ := creachC_inv h
  obtain ⟨s', hr', he⟩ := Reach_refines rmap respects_ok sim_ok phi_zero hr
  rcases sim_step rmap sim_ok s k v with h1 | h2
  · exact ⟨st, CReachC.soft k v h VM.Reach.refl (by rw [h1]; exact hA)⟩
  · rw [he] at hA
    obtain ⟨st', hre, hA'⟩ := sim k v (inv_reach hr') (Abs.proj.1 hA)
    refine ⟨st', CReachC.soft k v h hre ?_⟩
    rw [h2, he, ← projS_step rmap respects_ok]
    exact Abs.proj.2 hA'

/-- A kept word reads the same in the concrete state and its abstraction. -/
theorem refines_word {s s' : Sys n} (he : rmap.absS s = rmap.projS s') {w : String} (hw : rmap.keepW w = true) (i : Nat) :
    s.g w i = s'.g w i := by
  have := congrArg (fun t => t.g w i) he
  simpa [RMap.absS, RMap.projS, RMap.store, hw] using this

theorem chainOf_congr {g g' : Store} (hn : ∀ f, g' "next" f = g "next" f) (f : Nat) :
    ∀ m, chainOf g' f m = chainOf g f m := by
  intro m
  induction m generalizing f with
  | zero => rfl
  | succ m ih => simp only [chainOf, hn]; split <;> simp [ih]

/-- The theorem the C has: when `space_unmap_run` is about to return
`head` (concrete pc 194, after the release), each of the `n` frames of
the run from `va` is in no CPU's TLB and in no table, and the chain
from `head` through `vnext` is those frames, last first. -/
theorem unmap_clean_c {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReachC s st) (k : Fin n)
    (hp : (s.cpu k).pc = 194) :
    (∀ j, j < (s.cpu k).l "n" →
      (∀ c p, ¬ st.tlb c p (.frame ((s.cpu k).l "va" + j))) ∧
      (∀ P i, st.mem P i ≠ some (.frame ((s.cpu k).l "va" + j)))) ∧
    chainOf s.g ((s.cpu k).l "head") ((s.cpu k).l "n") = runDown (s.cpu k).id ((s.cpu k).l "n") := by
  obtain ⟨hr, hA, hI⟩ := creachC_inv h
  obtain ⟨s', hr', he⟩ := Reach_refines rmap respects_ok sim_ok phi_zero hr
  rw [he] at hA
  have hpc : (s'.cpu k).pc = 72 := by rw [← refines_pc rmap he k, hp]; decide
  have hva : (s'.cpu k).l "va" = (s.cpu k).l "va" := (refines_local rmap he k (by decide)).symm
  have hn : (s'.cpu k).l "n" = (s.cpu k).l "n" := (refines_local rmap he k (by decide)).symm
  have hhead : (s'.cpu k).l "head" = (s.cpu k).l "head" := (refines_local rmap he k (by decide)).symm
  have hid : (s'.cpu k).id = (s.cpu k).id := by
    have := congrArg (fun t => (t.cpu k).id) he; simpa [RMap.absS, RMap.projS, RMap.abs, RMap.proj] using this.symm
  have hnext : ∀ f, s.g "next" f = s'.g "next" f := fun f => refines_word he (by decide) f
  rw [← hva, ← hn, ← hhead, ← hid, chainOf_congr hnext]
  exact clean_of_abs (inv_reach hr') (Abs.proj.1 hA) hI k hpc

/-- The theorem the C has for the destroy: when `space_destroy` has
freed the user half (concrete pc 267, after `space_half_free`), the
space's root, its table and every frame of its run are in no CPU's
TLB and in no table, and no flush was done. -/
theorem destroy_clean_c {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReachC s st) (k : Fin n)
    (hp : (s.cpu k).pc = 267) :
    ((∀ c p, ¬ st.tlb c p (.uroot ((s.cpu k).id + 1))) ∧ (∀ P i, st.mem P i ≠ some (.uroot ((s.cpu k).id + 1)))) ∧
    ((∀ c p, ¬ st.tlb c p (.utab ((s.cpu k).id + 1))) ∧ (∀ P i, st.mem P i ≠ some (.utab ((s.cpu k).id + 1)))) ∧
    ∀ j, j < 4 →
      (∀ c p, ¬ st.tlb c p (.frame (pg (s.cpu k).id j))) ∧ (∀ P i, st.mem P i ≠ some (.frame (pg (s.cpu k).id j))) := by
  obtain ⟨hr, hA, hI⟩ := creachC_inv h
  obtain ⟨s', hr', he⟩ := Reach_refines rmap respects_ok sim_ok phi_zero hr
  rw [he] at hA
  have hpc : (s'.cpu k).pc = 115 := by rw [← refines_pc rmap he k, hp]; decide
  have hid : (s'.cpu k).id = (s.cpu k).id := by
    have := congrArg (fun t => (t.cpu k).id) he; simpa [RMap.absS, RMap.projS, RMap.abs, RMap.proj] using this.symm
  rw [← hid]
  exact destroy_clean_of_abs (inv_reach hr') (Abs.proj.1 hA) hI k hpc

set_option maxRecDepth 8000 in
/-- The theorem the C has for the trim: when `space_trim`'s
cross-call has returned (concrete pc 493, the call of
`space_tables_free` that gives the frame back), the table is in no
CPU's TLB at any path, its own among them (the paging-structure
entry), and no table names it. tlb.lean's `done_clean`, read off the
program through the lock's refinement map. -/
theorem trim_clean_c {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReachC s st) (k : Fin n)
    (hp : (s.cpu k).pc = 493) :
    (∀ c p, ¬ st.tlb c p (.utab ((s.cpu k).id + 1))) ∧ (∀ P i, st.mem P i ≠ some (.utab ((s.cpu k).id + 1))) := by
  obtain ⟨hr, hA, hI⟩ := creachC_inv h
  obtain ⟨s', hr', he⟩ := Reach_refines rmap respects_ok sim_ok phi_zero hr
  rw [he] at hA
  have hpc : (s'.cpu k).pc = 219 := by rw [← refines_pc rmap he k, hp]; decide
  have hid : (s'.cpu k).id = (s.cpu k).id := by
    have := congrArg (fun t => (t.cpu k).id) he; simpa [RMap.absS, RMap.projS, RMap.abs, RMap.proj] using this.symm
  rw [← hid]
  exact trim_clean_of_abs (inv_reach hr') (Abs.proj.1 hA) hI k hpc

/-- info: 'VM.Space.trim_clean_c' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms trim_clean_c

/-- info: 'VM.Space.trim_gone_uncached' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms trim_gone_uncached

/-- info: 'VM.Space.unmap_clean' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms unmap_clean

/-- info: 'VM.Space.destroy_clean' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms destroy_clean

/-- info: 'VM.Space.destroy_clean_c' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms destroy_clean_c

/-- info: 'VM.Space.unmap_clean_c' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms unmap_clean_c

/-- info: 'VM.Space.creachC_sim' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms creachC_sim

/-- The theorem the C has for the narrowing: when `space_protect` has
narrowed the run's first page and the cross-call has returned and the
operation is done (concrete pc 395, the assignment of `old` after the
flush), the table holds the page's frame with the narrowed permission,
read-only or none, and no CPU that owns a path through the space's user
half holds a pair for the page with a right that permission lacks; for
none, no pair at all (every cached pair is readable, tlb.lean's
`cacheR`): the old permission is gone from every TLB before the
widening, if any, and before `space_protect` returns. tlb.lean's `narrow_done_clean`, read off the
program through the lock's refinement map. -/
theorem narrow_clean_c {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReachC s st) (k : Fin n)
    (hp : (s.cpu k).pc = 395) :
    st.mem (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0) = some (.frame (pg (s.cpu k).id 0)) ∧
    (st.perm (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0) = Perm.ro ∨
     st.perm (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0) = Perm.none) ∧
    (∀ c p, st.ownerOf (st.cr3 c) p = .user ((s.cpu k).id + 1) →
      ∀ w, ¬ Perm.le w (st.perm (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0)) →
        ¬ st.cache c p (.frame (pg (s.cpu k).id 0)) w) ∧
    (st.perm (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0) = Perm.none →
      ∀ c p, st.ownerOf (st.cr3 c) p = .user ((s.cpu k).id + 1) →
        ∀ w, ¬ st.cache c p (.frame (pg (s.cpu k).id 0)) w) := by
  obtain ⟨hr, hA, hI⟩ := creachC_inv h
  obtain ⟨s', hr', he⟩ := Reach_refines rmap respects_ok sim_ok phi_zero hr
  rw [he] at hA
  have hpc : (s'.cpu k).pc = 182 := by rw [← refines_pc rmap he k, hp]; decide
  have hid : (s'.cpu k).id = (s.cpu k).id := by
    have := congrArg (fun t => (t.cpu k).id) he; simpa [RMap.absS, RMap.projS, RMap.abs, RMap.proj] using this.symm
  rw [← hid]
  exact narrow_clean_of_abs (inv_reach hr') (Abs.proj.1 hA) hI k hpc

/-- info: 'VM.Space.narrow_clean_c' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms narrow_clean_c

end VM.Space
