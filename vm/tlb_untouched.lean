-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.tlb

/-!
# vm/tlb_untouched.lean

An entry the hardware never found present is in no CPU's cache, so
replacing it needs no shootdown. Proof-only, over vm/tlb.lean's
machine as it stands: no step is added and none changed.

The kernel keeps an untouched page of private anonymous memory behind
a word the walker finds not present (vm/space.c, "Untouched pages";
PLAN.md, m5b), and at the page's first touch stores a present word
over it with no fence, no flush and no cross-call. To the machine the
untouched word is an empty entry, `mem P j = none`, and the first
touch is the step `map`. What has to be true for that to be sound is
that no CPU holds a pair at the entry's path or below it when the
store is made.

## Why `Inv` alone does not say it

`Inv.tlbOK` lets a pair be stale under any owner's operation that
covers its path and still owes the CPU a flush. Paths are lists of
indices from a root, the same lists in every space, and a CPU joins a
space's set before it loads the space's root (`join`, then `load`).
So `Inv` does not exclude a CPU with `S` loaded, joining `S'`,
holding a pair at a user path that an operation of `S'` covers:
the operation owes it a flush (it is in `S'`'s set) and the path
matches. The machine never reaches such a state. A `load` drops
every non-global pair, so what a CPU holds at a user path it derived
from the root it has loaded now, and only an operation on that
space's user half can have made it stale. `Own` is that statement,
`tlbOK` with the operation named: the one of the owner of the path
in the CPU's loaded space, as `Inv.permOK` already names it for
permissions. `own_step`: every step keeps it, given `Inv`. The
cases, as the existing theorems treat them: `load` keeps only global
pairs, whose owner is the kernel half in every space; `join` only
adds to a set; `ack` only removes pairs and pending CPUs together;
the flush's `done` frees what the operation detached, and a pair it
excused is gone since nothing was pending; `unmap` is the one step
that makes a reachable page detached, and a pair for such a page
reached it by the one walk the forest allows, which is through the
cleared entry of the unmapping space.

## The theorems

* `untouched_uncached`: in a state with `Own`, if the
  entry `(P, j)` at `q ++ [j]` in the user half of `S` is empty and
  `S`'s user half has no operation in flight, then no CPU that has
  `S` loaded holds a pair at `q ++ [j]` or at any path below it,
  for any page. (A CPU that has another space loaded holds, at that
  list of indices, a pair of its own space's tables: another page's
  translation.)
* `map_noflush`: the step `map` at such an entry changes no cache
  and no operation, and the invariant holds after it. With the
  above: the store that gives an untouched page its frame is `map`,
  and there was nothing to flush.
* `unreadable_uncached`: the same for an entry that names a page but
  lacks `r` (`Perm.none`: a page kept behind a not-present word,
  mprotect's PROT_NONE), from `Inv` alone, since `permOK` is keyed
  by the owner already: no CPU holds a pair for the page at all
  while `S`'s user half has no operation in flight. So
  the unmap of a run of entries none of which is present owes no
  CPU a flush either (vm/space.c, unmap_shared_run).
* `untouched_reach`, `own_reach`: `Own` holds of every state reached
  from one in which it holds, and it holds where no CPU has cached
  anything (`own_of_empty`: boot), so `untouched_uncached` is of
  every state the machine reaches from there.

## What it rests on

`fill` caches only what a walk from the loaded root, or from a pair
already held, finds in the tables: an empty entry yields nothing.
On x86_64 that is the processor caching no translation and no
paging-structure entry for a walk that met an entry with P clear
(arch/x86_64/INVARIANTS.md, "A not-present entry is never cached").
The premise "no operation in flight" is the kernel's: every store to
a space's user entries, and every batch's flush, is inside one
section of the space's lock.
-/

set_option warningAsError true
set_option autoImplicit false

open Classical

noncomputable section

namespace VM

variable {Page Space Cpu : Type}

/-- `tlbOK` with the operation named: a pair a CPU holds is what its
loaded tables say, or is stale under the in-flight operation of the
owner of the pair's path in the CPU's loaded space, which still owes
the CPU a flush and detached the pair's page. -/
def Own (st : St Page Space Cpu) : Prop :=
  ∀ c p x, st.tlb c p x →
    st.walk (st.cr3 c) p = some x ∨
    ∃ op, st.ops (st.ownerOf (st.cr3 c) p) = some op ∧ op.covers p ∧
      st.pending (st.ownerOf (st.cr3 c) p) op c ∧
      st.status x = .detached (st.ownerOf (st.cr3 c) p)

/-- No CPU has cached anything: boot. -/
theorem own_of_empty {st : St Page Space Cpu} (h : ∀ c p x w, ¬ st.cache c p x w) : Own st := by
  intro c p x ⟨w, hw⟩
  exact absurd hw (h c p x w)

/-- The owner of a path depends on the split alone. -/
theorem ownerOf_split (st st' : St Page Space Cpu) (h : st'.split = st.split) (S : Space) (p : Path) :
    st'.ownerOf S p = st.ownerOf S p := by
  cases p <;> simp [St.ownerOf, h]

/-- A nonempty path's owner is its extensions'. -/
theorem ownerOf_append (st : St Page Space Cpu) (S : Space) (i : Nat) (q r : Path) :
    st.ownerOf S ((i :: q) ++ r) = st.ownerOf S (i :: q) := by
  simp [St.ownerOf]

/-- Under `Own`, a pair whose page is detached is detached by the
owner of the pair's path in the CPU's loaded space. -/
theorem Own.owner {st : St Page Space Cpu} (I : Inv st) (O : Own st) (c : Cpu) (p : Path) (x : Page)
    (o : Owner Space) (ht : st.tlb c p x) (hs : st.status x = .detached o) :
    o = st.ownerOf (st.cr3 c) p := by
  rcases O c p x ht with hw | ⟨_, _, _, _, hd⟩
  · rw [I.walk_reach _ (I.cr3_live c) _ _ hw] at hs; cases hs
  · rw [hd] at hs; exact (Status.detached.inj hs).symm

/-- The walk through an entry: to the entry's page, the entry, and on
from what it names. -/
theorem walk_through (st : St Page Space Cpu) (S : Space) (q : Path) (j : Nat) (r : Path) :
    st.walk S (q ++ [j] ++ r) =
      ((st.parent S q j).bind (fun P => st.mem P j)).bind (fun t => walkFrom st.mem t r) := by
  have hstep : ∀ pg : Page, walkFrom st.mem pg (j :: r) =
      (st.mem pg j).bind (fun t => walkFrom st.mem t r) := by
    intro pg
    simp only [walkFrom]
    cases st.mem pg j <;> rfl
  cases q with
  | nil =>
    simp only [List.nil_append, List.cons_append, St.walk, St.parent, hd, walkFrom, Option.bind_some]
    exact hstep _
  | cons i q' =>
    have happ : (i :: q') ++ [j] ++ r = (i :: q') ++ (j :: r) := by simp
    rw [happ]
    show walkFrom st.mem (st.base S i) ((i :: q') ++ (j :: r)) = _
    rw [walkFrom_append]
    simp only [St.parent, hd]
    cases walkFrom st.mem (st.base S i) (i :: q') with
    | none => rfl
    | some pg => simp only [Option.bind_some]; exact hstep pg

/-- Every step keeps `Own`, given the invariant. -/
theorem own_step {st st' : St Page Space Cpu} (I : Inv st) (O : Own st) (h : Step st st') :
    Own st' := by
  have I' := inv_step h I
  intro c p x ht
  rcases I'.tlbOK c p x ht with hw | ⟨o, op, ho, hcov, hpend, hst⟩
  · exact Or.inl hw
  right
  suffices hown : o = st'.ownerOf (st'.cr3 c) p by
    subst hown; exact ⟨op, ho, hcov, hpend, hst⟩
  clear ho hcov hpend I'
  cases h with
  | fill c0 p0 x0 w0 hd hw hr =>
    obtain ⟨w, hc⟩ := ht
    rcases hc with hc | ⟨rfl, rfl, rfl, rfl⟩
    · exact O.owner I c p x o ⟨w, hc⟩ hst
    · rcases hd with hwalk | ⟨q, pg, r, htq, rfl, hwr⟩
      · have hs : st.status x = .reachable := I.walk_reach _ (I.cr3_live c) _ _ hwalk
        rw [hs] at hst; cases hst
      · obtain ⟨i, q', rfl⟩ := I.tlb_cons c q pg htq
        rcases O c (i :: q') pg htq with hwq | ⟨_, _, _, _, hdq⟩
        · have hs : st.status x = .reachable :=
            I.walk_reach _ (I.cr3_live c) _ _ (st.walk_append _ _ _ _ _ hwq hwr)
          rw [hs] at hst; cases hst
        · have hs := I.walkFrom_det pg r x _ hdq hwr
          rw [hs] at hst
          show o = st.ownerOf (st.cr3 c) ((i :: q') ++ r)
          rw [ownerOf_append]
          exact (Status.detached.inj hst).symm
  | evict c0 p0 x0 w0 =>
    obtain ⟨w, hc, _⟩ := ht
    exact O.owner I c p x o ⟨w, hc⟩ hst
  | join c0 S' hj hl =>
    exact O.owner I c p x o ht hst
  | load c0 S' hj =>
    obtain ⟨w, hc, hg⟩ := ht
    by_cases hc0 : c = c0
    · have hglob : st.isGlobal p := hg hc0
      have h1 := O.owner I c p x o ⟨w, hc⟩ hst
      rw [st.ownerOf_global _ _ hglob] at h1
      show o = st.ownerOf (if c = c0 then S' else st.cr3 c) p
      rw [st.ownerOf_global _ _ hglob]
      exact h1
    · have h1 := O.owner I c p x o ⟨w, hc⟩ hst
      show o = st.ownerOf (if c = c0 then S' else st.cr3 c) p
      rw [ite_eq_right hc0]; exact h1
  | map S q j P x0 w hP he hx htop hl =>
    have hst' : (if x = x0 then Status.reachable else st.status x) = .detached o := hst
    by_cases hx0 : x = x0
    · rw [ite_eq_left hx0] at hst'; cases hst'
    · rw [ite_eq_right hx0] at hst'
      exact O.owner I c p x o ht hst'
  | unmap S q j P t prev hP he ho htop hl =>
    have hst' : (if inSub st.mem t x then Status.detached (st.ownerOf S (q ++ [j]))
        else st.status x) = .detached o := hst
    have ht0 : st.tlb c p x := ht
    by_cases hin : inSub st.mem t x
    · rw [ite_eq_left hin] at hst'
      have ho' : o = st.ownerOf S (q ++ [j]) := (Status.detached.inj hst').symm
      have hPr : st.status P = .reachable :=
        I.walkFrom_reach _ _ _ (I.base_reach S hl _) hP
      have htr : st.status t = .reachable := I.childReach P j t hPr he
      obtain ⟨r, hr⟩ := hin
      have hxr : st.status x = .reachable := I.walkFrom_reach t r x htr hr
      rcases O c p x ht0 with hw | ⟨_, _, _, _, hd⟩
      · -- the one walk to x: through the cleared entry
        have hwS : st.walk S (q ++ [j] ++ r) = some x := by
          rw [walk_through, hP]; simp only [Option.bind_some, he]; exact hr
        obtain ⟨i, p', rfl⟩ := I.tlb_cons c p x ht0
        obtain ⟨q2, hq2⟩ := append_single_cons q j
        have hq3 : q ++ [j] ++ r = hd q j :: (q2 ++ r) := by rw [hq2]; rfl
        rw [hq3] at hwS
        simp only [St.walk] at hw hwS
        obtain ⟨hb, hpe⟩ := walk_unique st.mem I.uniqParent _ _
          (fun P' k' => I.base_noParent _ (I.cr3_live c) _ P' k')
          (fun P' k' => I.base_noParent _ hl _ P' k') _ _ _ x rfl hw hwS
        obtain ⟨rfl, rfl⟩ := List.cons.inj hpe
        show o = st.ownerOf (st.cr3 c) (hd q j :: (q2 ++ r))
        rw [ho', hq2]
        by_cases hk : st.split ≤ hd q j
        · simp [St.ownerOf, hk]
        · obtain ⟨hS, _⟩ := I.base_inj _ _ (I.cr3_live c) hl _ _ hb hk
          simp [St.ownerOf, hk, hS]
      · rw [hd] at hxr; cases hxr
    · rw [ite_eq_right hin] at hst'
      exact O.owner I c p x o ht0 hst'
  | narrow S q j P t w' prev hP he hle ho htop hl =>
    exact O.owner I c p x o ht hst
  | widen P t j w' he hle =>
    exact O.owner I c p x o ht hst
  | snapshot o0 op0 h0 hw0 =>
    exact O.owner I c p x o ht hst
  | ack o0 op0 r0 c0 h0 hp0 hc0 =>
    obtain ⟨w, hc, _⟩ := ht
    exact O.owner I c p x o ⟨w, hc⟩ hst
  | done o0 op0 r0 h0 hp0 hr0 =>
    have hst' : (if st.status x = .detached o0 then Status.free else st.status x) = .detached o := hst
    by_cases hx0 : st.status x = .detached o0
    · rw [ite_eq_left hx0] at hst'; cases hst'
    · rw [ite_eq_right hx0] at hst'
      exact O.owner I c p x o ht hst'
  | create S x0 hl hx =>
    have hst' : (if x = x0 then Status.reachable else st.status x) = .detached o := hst
    by_cases hx0 : x = x0
    · rw [ite_eq_left hx0] at hst'; cases hst'
    · rw [ite_eq_right hx0] at hst'
      exact O.owner I c p x o ht hst'
  | destroy S hl hc ho =>
    have hst' : (if inSub st.mem (st.root S) x then Status.free else st.status x) = .detached o := hst
    by_cases hx0 : inSub st.mem (st.root S) x
    · rw [ite_eq_left hx0] at hst'; cases hst'
    · rw [ite_eq_right hx0] at hst'
      exact O.owner I c p x o ht hst'

theorem own_reach {st st' : St Page Space Cpu} (h : Reach st st') (I : Inv st) (O : Own st) :
    Own st' := by
  induction h with
  | refl => exact O
  | step hr hs ih => exact own_step (inv_reach hr I) ih hs

/-- An empty entry of a space's user half, with no operation in
flight on that half, is in no cache of a CPU that has the space
loaded: no pair at the entry's path or below it, for any page. -/
theorem untouched_uncached {st : St Page Space Cpu} (O : Own st) (S : Space)
    (q : Path) (j : Nat) (P : Page) (hP : st.parent S q j = some P) (he : st.mem P j = none)
    (hu : ¬ st.split ≤ hd q j) (ho : st.ops (.user S) = none)
    (c : Cpu) (hc : st.cr3 c = S) (r : Path) (x : Page) : ¬ st.tlb c (q ++ [j] ++ r) x := by
  intro ht
  rcases O c _ x ht with hw | ⟨op, hop, _, _, _⟩
  · rw [hc, walk_through, hP] at hw
    simp [he] at hw
  · have hown : st.ownerOf (st.cr3 c) (q ++ [j] ++ r) = .user S := by
      obtain ⟨q2, hq2⟩ := append_single_cons q j
      rw [hq2, hc]
      show st.ownerOf S (hd q j :: (q2 ++ r)) = .user S
      simp only [St.ownerOf]
      rw [ite_eq_right hu]
    rw [hown, ho] at hop
    cases hop

/-- The first touch's store is `map`, and `map` needs no flush: the
step changes no cache and no operation, the entry names the new page
with its permission, and the invariant holds. -/
theorem map_noflush {st : St Page Space Cpu} (I : Inv st) (S : Space) (q : Path) (j : Nat)
    (P x : Page) (w : Perm) (hP : st.parent S q j = some P) (he : st.mem P j = none)
    (hx : st.status x = .free) (htop : q = [] → j < st.split) (hl : st.live S) :
    let st' : St Page Space Cpu :=
      { st with mem := fun pg i => if pg = P ∧ i = j then some x else st.mem pg i,
                perm := fun pg i => if pg = P ∧ i = j then w else st.perm pg i,
                status := fun y => if y = x then .reachable else st.status y }
    Inv st' ∧ st'.cache = st.cache ∧ st'.ops = st.ops ∧ st'.mem P j = some x ∧ st'.perm P j = w := by
  intro st'
  refine ⟨inv_step (Step.map S q j P x w hP he hx htop hl) I, rfl, rfl, ?_, ?_⟩
  · show (if P = P ∧ j = j then some x else st.mem P j) = some x
    rw [ite_eq_left ⟨rfl, rfl⟩]
  · show (if P = P ∧ j = j then w else st.perm P j) = w
    rw [ite_eq_left ⟨rfl, rfl⟩]

/-- An entry of a space's user half that names a page and is not
readable, with no operation in flight on that half: no CPU holds a
pair for the page, at any path, with any permission. From the
invariant alone. -/
theorem unreadable_uncached {st : St Page Space Cpu} (I : Inv st) (S : Space) (hl : st.live S)
    (q : Path) (j : Nat) (P t : Page) (hP : st.parent S q j = some P) (he : st.mem P j = some t)
    (hr : (st.perm P j).r = false) (hu : ¬ st.split ≤ hd q j) (ho : st.ops (.user S) = none)
    (c : Cpu) (p : Path) (w : Perm) : ¬ st.cache c p t w := by
  intro hca
  have hwr : w.r = true := I.cacheR c p t w hca
  rcases I.permOK c p t w hca with ⟨P', j', hm, hle⟩ | ⟨op, hop, _, _⟩
  · obtain ⟨rfl, rfl⟩ := I.uniqParent P' j' P j t hm he
    have := hle.2.2 hwr
    rw [hr] at this; cases this
  · -- the pair's path is the entry's: the page is reachable, so the pair is what the tables say
    have hPr : st.status P = .reachable := I.walkFrom_reach _ _ _ (I.base_reach S hl _) hP
    have htr : st.status t = .reachable := I.childReach P j t hPr he
    have hwalk := reachable_agrees I c p t ⟨w, hca⟩ htr
    obtain ⟨hpe, hown, _⟩ := I.entry_path S hl q j P t hP he c p hwalk
    rw [hown, st.ownerOf_append_user S q j hu, ho] at hop
    cases hop

/-- `untouched_uncached` of every state reached from one that has the
invariant and `Own`: from boot, where no CPU has cached anything. -/
theorem untouched_reach {st0 st : St Page Space Cpu} (h : Reach st0 st) (I0 : Inv st0)
    (O0 : Own st0) (S : Space) (q : Path) (j : Nat) (P : Page)
    (hP : st.parent S q j = some P) (he : st.mem P j = none)
    (hu : ¬ st.split ≤ hd q j) (ho : st.ops (.user S) = none)
    (c : Cpu) (hc : st.cr3 c = S) (r : Path) (x : Page) : ¬ st.tlb c (q ++ [j] ++ r) x :=
  untouched_uncached (own_reach h I0 O0) S q j P hP he hu ho c hc r x

/-- info: 'VM.own_step' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms own_step
/-- info: 'VM.untouched_reach' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms untouched_reach
/-- info: 'VM.map_noflush' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms map_noflush
/-- info: 'VM.unreadable_uncached' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms unreadable_uncached

end VM
