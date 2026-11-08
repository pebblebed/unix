-- Copyright 2026 Pebblebed Management Company, LLC.

/-!
# vm/tlb.lean

Generalized TLBs and the shootdown protocol, as an abstract machine.
Theory first (PLAN.md, item 9): this file is the specification the
HAL's TLB primitives are implemented against (trusted C under
arch/x86_64/hal/) and the specification the arch-independent vm code
is proved against. Nothing here emits C.

## The machine

Pages are both page-table pages and data frames; `mem` is the entry
array of every page. A data frame's `mem` is constantly `none`: the
hardware never interprets a data page as a table because paths are
bounded by the depth of the paging hierarchy, which this file elides.

An address space `S` has a root page `root S` for its user half; the
kernel half is one page `kroot` shared by every space, whose top-level
entries are fixed at boot and never written (the HAL loads a root
whose kernel-half entries equal `kroot`'s). A path is the list of
indices of a walk; its head decides which half it is in (`split`).
Spaces are made and unmade: `live S` says `S` exists, `create` makes
one on a free page (a root with no parent and no entries) and
`destroy` unmakes one whose set is empty and whose user half has no
operation in flight, freeing every page of its root's subtree at
once. The kernel space is never unmade: its set is never empty.

Each CPU has a generalized TLB: a set of (path, page, permission)
entries, leaf and paging-structure entries alike. The hardware fills it from the
tables at any time (`fill`), by walking from the root the CPU has
loaded (`cr3`) or from any structure entry it already holds, stale or
not; this is the x86 rule that a CPU whose CR3 names a table may cache
any translation reachable through it, together with the
paging-structure caches (Intel SDM vol. 3, 4.10). A table entry is a page and a permission (`Perm`: writable, executable;
every mapping is readable); the hardware caches both together.
Entries leave the
TLB only by a flush (`ack`, the protocol's flush of one CPU at a
range), by a CR3 load (`load`, which drops every non-global entry),
or by eviction (`evict`, at any time).

## The protocol

Software maintains, per space, the set of CPUs that may hold its
non-global entries (`cpuset`): a CPU joins before it loads the root
and leaves after it has loaded another. The kernel half's set is
every CPU. Unmapping the entry at a path is an operation `Op` on the
half's owner (`Owner`): write the entry, snapshot the set, flush each
CPU in the snapshot (local flush or cross-call), and when every one
has acknowledged, free the detached subtree. Statuses are ghost
state: a page is reachable (in some table), detached (unmapped by an
in-flight operation, not yet flushed everywhere) or free.

## Permissions

The frame and the permission of an entry are stored apart: `mem` names
the page as before and `perm` the word's permission, so the walks and
every lemma about them are untouched. A cached pair is a triple, the
field `cache`; `St.tlb c p x` (some permission) is the frame-only view
and is what `tlbOK`, `free_uncached` and the headlines below say. The
permission of a pair is that of the entry that maps its page (every page
has one parent, `uniqParent`), so the model needs no walk of
permissions: `grants x w` says the table entry mapping `x` allows at
least `w`. `permOK` is the second half of the invariant: a cached
permission is granted, or is stale under the in-flight operation of the
owner of the path that still owes the CPU a flush.

Narrowing an entry (`narrow`, a smaller permission, the same page) is
the unmap protocol on a page that stays mapped: the written phase, the
snapshot, each member's `ack`, `done`. The pairs the narrowing makes
stale are exactly those at the entry's own path, and `narrow_done_clean`
says that after `done` none is left on any CPU that owns the path.
Widening (`widen`) leaves every pair granted and needs no flush
(`widen_noflush`): a CPU holding the smaller permission faults and
refills. A change that removes one right and adds another is a
narrowing followed by a widening.

## The theorems

`inv_step`: `Inv` is preserved by every step. `free_uncached`: a free
page is in no TLB. `free_unreferenced`: a free page is the target of
no table entry. `done_clean`: the pages an operation detached become
free when it completes, hence (by the two above) are then reachable
through no translation on any CPU and through no table. This is the
TLB half of "no PTE or TLB reaches a frame without a reference holding
it" (PLAN.md, "Frame ownership"). `destroy_clean`: the same for every
page of an unmade space's subtree, with no flush: a CPU leaving a
space drops its non-global pairs (`load`), so a space with an empty
set has no pair of its subtree in any TLB, and its tables and frames
can be freed as they stand.

## What the HAL owes (arch/x86_64/INVARIANTS.md)

`tlb_flush_local(range)` is `ack` for the calling CPU; `space_switch`
is `join` then `load`, with the membership store visible before any
fill from the new root (a serializing CR3 load on x86); the initiator's
entry write is visible before it reads the set (a fence). The model is
sequentially consistent; those two orderings are what TSO must supply.
-/

set_option warningAsError true
set_option autoImplicit false
set_option linter.unusedSimpArgs false

open Classical

noncomputable section

namespace VM

abbrev Path := List Nat

/-- Who owns a table entry: the shared kernel half or a space's user half. -/
inductive Owner (Space : Type) where
  | kern : Owner Space
  | user : Space → Owner Space

/-- What a mapping allows: writing, executing, and reading at all
(`r`; an entry with `r` clear keeps its page but allows nothing, the
model of a present frame behind a not-present word, mprotect's
PROT_NONE; PLAN.md decision 14). The hardware never caches such an
entry (`fill` asks `r`), which is what lets a later widening need no
flush. -/
structure Perm where
  w : Bool
  x : Bool
  r : Bool

namespace Perm
/-- `le a b`: `a` allows nothing `b` does not. -/
def le (a b : Perm) : Prop :=
  (a.w = true → b.w = true) ∧ (a.x = true → b.x = true) ∧ (a.r = true → b.r = true)
theorem le_refl (a : Perm) : le a a := ⟨id, id, id⟩
theorem le_trans {a b c : Perm} (h1 : le a b) (h2 : le b c) : le a c :=
  ⟨fun h => h2.1 (h1.1 h), fun h => h2.2.1 (h1.2.1 h), fun h => h2.2.2 (h1.2.2 h)⟩
def none : Perm := ⟨false, false, false⟩
def ro : Perm := ⟨false, false, true⟩
def rw : Perm := ⟨true, false, true⟩
def rx : Perm := ⟨false, true, true⟩
theorem none_le (a : Perm) : le none a :=
  ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
/-- A readable permission is not below `none`: the test a narrowing
to `none` makes every cached pair stale by. -/
theorem not_le_none {a : Perm} (h : a.r = true) : ¬ le a none := fun hle => by
  have := hle.2.2 h; simp [none] at this
end Perm

/-- Ghost status of a page. -/
inductive Status (Space : Type) where
  | reachable : Status Space
  | detached : Owner Space → Status Space
  | free : Status Space

/-- Phase of an unmap: the entry is written and the set not yet read,
or the set has been read and these CPUs have not yet flushed. -/
inductive Phase (Cpu : Type) where
  | written : Phase Cpu
  | flushing : (Cpu → Prop) → Phase Cpu

structure Op (Cpu : Type) where
  /-- The entries cleared so far, each a path to one: a batch grows
  while the phase is `written` and is flushed as one. -/
  paths : List Path
  phase : Phase Cpu

structure St (Page Space Cpu : Type) where
  split  : Nat
  root   : Space → Page
  kroot  : Page
  mem    : Page → Nat → Option Page
  /-- The permission of the word at each entry, meaningful where `mem`
  is some. -/
  perm   : Page → Nat → Perm
  cr3    : Cpu → Space
  joined : Cpu → Option Space
  /-- The cached pairs of each CPU: path, page, permission. -/
  cache  : Cpu → Path → Page → Perm → Prop
  cpuset : Space → Cpu → Prop
  status : Page → Status Space
  ops    : Owner Space → Option (Op Cpu)
  /-- The spaces that exist. -/
  live   : Space → Prop

variable {Page Space Cpu : Type}

/-! ## Walks -/

def walkFrom (mem : Page → Nat → Option Page) : Page → Path → Option Page
  | pg, [] => some pg
  | pg, i :: r =>
    match mem pg i with
    | none => none
    | some pg' => walkFrom mem pg' r

theorem walkFrom_append (mem : Page → Nat → Option Page) (b : Page) (p q : Path) :
    walkFrom mem b (p ++ q) = (walkFrom mem b p).bind (fun pg => walkFrom mem pg q) := by
  induction p generalizing b with
  | nil => simp [walkFrom]
  | cons i r ih =>
    simp only [List.cons_append, walkFrom]
    cases mem b i <;> simp [ih]

/-- A predicate closed under entries is closed under walks. -/
theorem walkFrom_closed (mem : Page → Nat → Option Page) (Q : Page → Prop)
    (hQ : ∀ P i x, Q P → mem P i = some x → Q x) :
    ∀ (b : Page) (p : Path) (x : Page), Q b → walkFrom mem b p = some x → Q x := by
  intro b p
  induction p generalizing b with
  | nil => intro x hb h; simp [walkFrom] at h; subst h; exact hb
  | cons i r ih =>
    intro x hb h
    simp only [walkFrom] at h
    cases hm : mem b i with
    | none => simp [hm] at h
    | some pg' => simp [hm] at h; exact ih pg' x (hQ b i pg' hb hm) h

/-- Adding entries only adds walks. -/
theorem walkFrom_mono (m m' : Page → Nat → Option Page)
    (h : ∀ pg i y, m pg i = some y → m' pg i = some y) :
    ∀ (b : Page) (p : Path) (x : Page), walkFrom m b p = some x → walkFrom m' b p = some x := by
  intro b p
  induction p generalizing b with
  | nil => intro x hx; simpa [walkFrom] using hx
  | cons i r ih =>
    intro x hx
    simp only [walkFrom] at hx ⊢
    cases hm : m b i with
    | none => simp [hm] at hx
    | some pg' => simp [hm] at hx; simp [h b i pg' hm]; exact ih pg' x hx

/-- Walks on two entry arrays that agree on a closed predicate agree
from a base satisfying it. -/
theorem walkFrom_agree (m m' : Page → Nat → Option Page) (Q : Page → Prop)
    (hQ : ∀ P i x, Q P → m P i = some x → Q x)
    (h : ∀ pg i, Q pg → m' pg i = m pg i) :
    ∀ (b : Page) (p : Path) (x : Page), Q b → walkFrom m b p = some x → walkFrom m' b p = some x := by
  intro b p
  induction p generalizing b with
  | nil => intro x _ hx; simpa [walkFrom] using hx
  | cons i r ih =>
    intro x hb hx
    simp only [walkFrom] at hx ⊢
    cases hm : m b i with
    | none => simp [hm] at hx
    | some pg' =>
      simp [hm] at hx
      rw [h b i hb, hm]
      simp
      exact ih pg' x (hQ b i pg' hb hm) hx

/-- Clearing the entry `(P, j)`, which held `t`: a walk that survives is
unchanged, and one that does not passed through `(P, j)` and then
walked within `t`'s subtree. -/
theorem walkFrom_clear (m : Page → Nat → Option Page) (P : Page) (j : Nat) (t : Page)
    (ht : m P j = some t) :
    ∀ (b : Page) (p : Path) (x : Page), walkFrom m b p = some x →
      walkFrom (fun pg i => if pg = P ∧ i = j then none else m pg i) b p = some x ∨
      ∃ p1 p2, p = p1 ++ j :: p2 ∧ walkFrom m b p1 = some P ∧ walkFrom m t p2 = some x := by
  intro b p
  induction p generalizing b with
  | nil => intro x hx; left; simpa [walkFrom] using hx
  | cons i r ih =>
    intro x hx
    simp only [walkFrom] at hx
    cases hm : m b i with
    | none => simp [hm] at hx
    | some pg' =>
      simp [hm] at hx
      by_cases hbi : b = P ∧ i = j
      · obtain ⟨rfl, rfl⟩ := hbi
        right
        refine ⟨[], r, rfl, by simp [walkFrom], ?_⟩
        rw [ht] at hm
        cases hm
        exact hx
      · rcases ih pg' x hx with h | ⟨p1, p2, hp, h1, h2⟩
        · left
          simp only [walkFrom]
          simp [hbi, hm]
          exact h
        · right
          refine ⟨i :: p1, p2, by simp [hp], ?_, h2⟩
          simp only [walkFrom]
          simp [hm]
          exact h1

/-- A page reached by a nonempty walk has a parent entry. -/
theorem walkFrom_cons_parent (m : Page → Nat → Option Page) :
    ∀ (b : Page) (i : Nat) (r : Path) (x : Page), walkFrom m b (i :: r) = some x →
      ∃ y k, m y k = some x := by
  intro b i r
  induction r generalizing b i with
  | nil =>
    intro x hx
    simp only [walkFrom] at hx
    cases hm : m b i with
    | none => simp [hm] at hx
    | some pg' => simp [hm] at hx; subst hx; exact ⟨b, i, hm⟩
  | cons i' r' ih =>
    intro x hx
    simp only [walkFrom] at hx
    cases hm : m b i with
    | none => simp [hm] at hx
    | some pg' => simp [hm] at hx; exact ih pg' i' x hx

/-- In a forest (every page has at most one parent, bases have none)
a page is reached from one base by one path. -/
theorem walk_unique (m : Page → Nat → Option Page)
    (hU : ∀ P i P' i' x, m P i = some x → m P' i' = some x → P = P' ∧ i = i')
    (b1 b2 : Page) (hb1 : ∀ P i, m P i ≠ some b1) (hb2 : ∀ P i, m P i ≠ some b2) :
    ∀ (n : Nat) (p1 p2 : Path) (x : Page), p1.length = n →
      walkFrom m b1 p1 = some x → walkFrom m b2 p2 = some x → b1 = b2 ∧ p1 = p2 := by
  intro n
  induction n with
  | zero =>
    intro p1 p2 x hn h1 h2
    have hp1 : p1 = [] := List.eq_nil_of_length_eq_zero hn
    subst hp1
    simp [walkFrom] at h1
    subst h1
    cases p2 with
    | nil => simp [walkFrom] at h2; exact ⟨h2.symm, rfl⟩
    | cons i r =>
      obtain ⟨y, k, hy⟩ := walkFrom_cons_parent m b2 i r b1 h2
      exact absurd hy (hb1 y k)
  | succ n ih =>
    intro p1 p2 x hn h1 h2
    rcases List.eq_nil_or_concat p1 with hp1 | ⟨p1', k, hp1⟩
    · subst hp1; simp at hn
    subst hp1
    simp only [List.concat_eq_append] at h1 hn
    rw [walkFrom_append] at h1
    cases hw1 : walkFrom m b1 p1' with
    | none => simp [hw1] at h1
    | some P1 =>
      simp [hw1, walkFrom] at h1
      cases hm1 : m P1 k with
      | none => simp [hm1] at h1
      | some x1 =>
        simp [hm1] at h1
        subst h1
        rcases List.eq_nil_or_concat p2 with hp2 | ⟨p2', k', hp2⟩
        · subst hp2
          simp [walkFrom] at h2
          subst h2
          exact absurd hm1 (hb2 P1 k)
        subst hp2
        simp only [List.concat_eq_append] at h2
        rw [walkFrom_append] at h2
        cases hw2 : walkFrom m b2 p2' with
        | none => simp [hw2] at h2
        | some P2 =>
          simp [hw2, walkFrom] at h2
          cases hm2 : m P2 k' with
          | none => simp [hm2] at h2
          | some x2 =>
            simp [hm2] at h2
            subst h2
            obtain ⟨hP, hk⟩ := hU P1 k P2 k' _ hm1 hm2
            subst hP; subst hk
            have hlen : p1'.length = n := by simpa using hn
            obtain ⟨hb, hp⟩ := ih p1' p2' P1 hlen hw1 hw2
            exact ⟨hb, by rw [hp]⟩

theorem walkFrom_single (mem : Page → Nat → Option Page) (pg : Page) (j : Nat) :
    walkFrom mem pg [j] = mem pg j := by
  simp only [walkFrom]
  cases hm : mem pg j <;> simp [hm, walkFrom]

/-! ## The state's derived notions -/

/-- Head of `q ++ [j]`. -/
def hd : Path → Nat → Nat
  | [], j => j
  | i :: _, _ => i

theorem hd_append_cons (q : Path) (j : Nat) (p2 : Path) (i : Nat) (r : Path)
    (h : q ++ j :: p2 = i :: r) : hd q j = i := by
  cases q with
  | nil => simp at h; simpa [hd] using h.1
  | cons i0 q' => simp at h; simp [hd, h.1]

theorem append_single_cons (q : Path) (j : Nat) :
    ∃ r, q ++ [j] = hd q j :: r := by
  cases q with
  | nil => exact ⟨[], rfl⟩
  | cons i q' => exact ⟨q' ++ [j], rfl⟩

/-- A page is in the subtree of `t`. -/
def inSub (mem : Page → Nat → Option Page) (t x : Page) : Prop :=
  ∃ r, walkFrom mem t r = some x

/-- A flush at `q` removes every entry whose walk goes through `q`'s
walk: those at prefixes of `q` (the structure entries leading to it)
and those extending it. -/
def touches (q p : Path) : Prop := q <+: p ∨ p <+: q

/-- Some path of the operation is a prefix of `p`: the pair at `p` may
be stale under it. -/
def Op.covers (op : Op Cpu) (p : Path) : Prop := ∃ q ∈ op.paths, q <+: p

/-- A flush of the operation, one per path, removes the pair at `p`. -/
def Op.touches (op : Op Cpu) (p : Path) : Prop := ∃ q ∈ op.paths, VM.touches q p

/-- A covered path's extensions are covered. -/
theorem Op.covers_append (op : Op Cpu) (q r : Path) (h : op.covers q) : op.covers (q ++ r) :=
  let ⟨q', hq', hpre⟩ := h
  ⟨q', hq', hpre.trans (List.prefix_append q r)⟩

/-- The CPUs that may hold an owner's non-global entries: every CPU
for the kernel half, the space's set for a user half. -/
def membersWith (cs : Space → Cpu → Prop) : Owner Space → Cpu → Prop
  | .kern => fun _ => True
  | .user S => cs S

/-- The CPUs an operation still owes a flush to. -/
def pendingWith (cs : Space → Cpu → Prop) (o : Owner Space) (op : Op Cpu) : Cpu → Prop :=
  match op.phase with
  | .written => membersWith cs o
  | .flushing r => r

theorem pendingWith_written (cs : Space → Cpu → Prop) (o : Owner Space) (op : Op Cpu) (c : Cpu)
    (h : op.phase = .written) : pendingWith cs o op c ↔ membersWith cs o c := by
  unfold pendingWith; rw [h]

theorem pendingWith_flushing (cs : Space → Cpu → Prop) (o : Owner Space) (op : Op Cpu)
    (r : Cpu → Prop) (c : Cpu) (h : op.phase = .flushing r) : pendingWith cs o op c ↔ r c := by
  unfold pendingWith; rw [h]

theorem membersWith_user (cs : Space → Cpu → Prop) (S : Space) (c : Cpu) :
    membersWith cs (.user S) c ↔ cs S c := Iff.rfl

theorem membersWith_kern (cs : Space → Cpu → Prop) (c : Cpu) : membersWith cs .kern c := trivial

/-- What is pending at `c` stays pending when the sets keep `c` in every
user space the owner names. -/
theorem pendingWith_mono (cs cs' : Space → Cpu → Prop) (o : Owner Space) (op : Op Cpu) (c : Cpu)
    (h : ∀ S, o = .user S → cs S c → cs' S c) (hp : pendingWith cs o op c) :
    pendingWith cs' o op c := by
  cases hph : op.phase with
  | written =>
    rw [pendingWith_written _ _ _ _ hph] at hp ⊢
    cases o with
    | kern => trivial
    | user S => exact h S rfl hp
  | flushing r =>
    rw [pendingWith_flushing _ _ _ _ _ hph] at hp ⊢; exact hp

namespace St
variable (st : St Page Space Cpu)

def base (S : Space) (i : Nat) : Page := if st.split ≤ i then st.kroot else st.root S

def walk (S : Space) : Path → Option Page
  | [] => none
  | i :: r => walkFrom st.mem (st.base S i) (i :: r)

def ownerOf (S : Space) : Path → Owner Space
  | [] => .user S
  | i :: _ => if st.split ≤ i then .kern else .user S

def isGlobal : Path → Prop
  | [] => False
  | i :: _ => st.split ≤ i

def members : Owner Space → Cpu → Prop := membersWith st.cpuset

def pending (o : Owner Space) (op : Op Cpu) : Cpu → Prop := pendingWith st.cpuset o op

/-- The page holding the entry at `q ++ [j]` in space `S`. -/
def parent (S : Space) (q : Path) (j : Nat) : Option Page :=
  walkFrom st.mem (st.base S (hd q j)) q

/-- CPU `c` caches a pair for page `x` at `p`, with some permission. -/
def tlb (c : Cpu) (p : Path) (x : Page) : Prop := ∃ w, st.cache c p x w

/-- The table entry that maps `x` allows at least `w`. -/
def grants (x : Page) (w : Perm) : Prop := ∃ P j, st.mem P j = some x ∧ Perm.le w (st.perm P j)

/-- The table entry that maps `x` allows exactly `w`. -/
def mapsAt (x : Page) (w : Perm) : Prop := ∃ P j, st.mem P j = some x ∧ st.perm P j = w

/-- What the hardware may add to CPU `c`'s TLB (the page; its
permission is `mapsAt`). -/
def derivable (c : Cpu) (p : Path) (x : Page) : Prop :=
  st.walk (st.cr3 c) p = some x ∨
  ∃ q pg r, st.tlb c q pg ∧ p = q ++ r ∧ walkFrom st.mem pg r = some x

theorem ownerOf_global (S : Space) (p : Path) (h : st.isGlobal p) : st.ownerOf S p = .kern := by
  cases p with
  | nil => exact absurd h id
  | cons i r => simp [ownerOf, isGlobal] at h ⊢; simp [h]

theorem ownerOf_append_kern (S : Space) (q : Path) (j : Nat) (h : st.split ≤ hd q j) :
    st.ownerOf S (q ++ [j]) = .kern := by
  cases q <;> simp [ownerOf, hd] at h ⊢ <;> simp [h]

theorem ownerOf_append_user (S : Space) (q : Path) (j : Nat) (h : ¬ st.split ≤ hd q j) :
    st.ownerOf S (q ++ [j]) = .user S := by
  cases q <;> simp [ownerOf, hd] at h ⊢ <;> simp [h]

theorem walk_append (S : Space) (q r : Path) (pg x : Page)
    (h1 : st.walk S q = some pg) (h2 : walkFrom st.mem pg r = some x) :
    st.walk S (q ++ r) = some x := by
  cases q with
  | nil => simp [walk] at h1
  | cons i q' =>
    simp only [walk, List.cons_append] at h1 ⊢
    have := walkFrom_append st.mem (st.base S i) (i :: q') r
    simp only [List.cons_append] at this
    rw [this, h1]
    simpa using h2

theorem walk_global (S S' : Space) (p : Path) (h : st.isGlobal p) :
    st.walk S p = st.walk S' p := by
  cases p with
  | nil => exact absurd h id
  | cons i r => simp [walk, base, isGlobal] at h ⊢; simp [h]

theorem walk_append_single (S : Space) (q : Path) (j : Nat) :
    st.walk S (q ++ [j]) = walkFrom st.mem (st.base S (hd q j)) (q ++ [j]) := by
  cases q <;> simp [walk, hd]

/-- A walk depends on the tables alone. -/
theorem walk_congr (st' : St Page Space Cpu) (hm : st'.mem = st.mem) (hs : st'.split = st.split)
    (hr : st'.root = st.root) (hk : st'.kroot = st.kroot) (S : Space) (p : Path) :
    st'.walk S p = st.walk S p := by
  cases p <;> simp [walk, base, hm, hs, hr, hk]

/-- The owner of a path in `S` is the kernel half or `S`'s own. -/
theorem ownerOf_user_inj (S S' : Space) (p : Path) (h : st.ownerOf S p = .user S') : S' = S := by
  cases p with
  | nil => exact (Owner.user.inj h).symm
  | cons i r =>
    simp only [ownerOf] at h
    split at h
    · cases h
    · exact (Owner.user.inj h).symm

end St

/-! ## Steps -/

inductive Step (st : St Page Space Cpu) : St Page Space Cpu → Prop
  /-- Hardware: a CPU caches any translation it can derive. -/
  | fill (c : Cpu) (p : Path) (x : Page) (w : Perm) (h : st.derivable c p x) (hw : st.mapsAt x w)
      (hr : w.r = true) :
      Step st { st with cache := fun c' p' x' w' =>
                  st.cache c' p' x' w' ∨ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) }
  /-- Hardware: a CPU drops any entry. -/
  | evict (c : Cpu) (p : Path) (x : Page) (w : Perm) :
      Step st { st with cache := fun c' p' x' w' =>
                  st.cache c' p' x' w' ∧ ¬ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) }
  /-- Switch, first half: the CPU publishes that it may hold `S'`'s entries. -/
  | join (c : Cpu) (S' : Space) (h : st.joined c = none) (hl : st.live S') :
      Step st { st with joined := fun c' => if c' = c then some S' else st.joined c',
                        cpuset := fun S c' => st.cpuset S c' ∨ (S = S' ∧ c' = c) }
  /-- Switch, second half: the CPU loads the root it joined, which
  drops its non-global entries, and leaves the space it came from. -/
  | load (c : Cpu) (S' : Space) (h : st.joined c = some S') :
      Step st { st with cr3 := fun c' => if c' = c then S' else st.cr3 c',
                        joined := fun c' => if c' = c then none else st.joined c',
                        cache := fun c' p x w => st.cache c' p x w ∧ (c' = c → st.isGlobal p),
                        cpuset := fun S c' => st.cpuset S c' ∧ ¬ (c' = c ∧ S = st.cr3 c ∧ S ≠ S') }
  /-- Software: map a free page, with a permission, at an empty entry
  below an existing parent. -/
  | map (S : Space) (q : Path) (j : Nat) (P x : Page) (w : Perm)
        (hP : st.parent S q j = some P) (he : st.mem P j = none) (hx : st.status x = .free)
        (_htop : q = [] → j < st.split) (hl : st.live S) :
      Step st { st with mem := fun pg i => if pg = P ∧ i = j then some x else st.mem pg i,
                        perm := fun pg i => if pg = P ∧ i = j then w else st.perm pg i,
                        status := fun y => if y = x then .reachable else st.status y }
  /-- Software: clear an entry; its subtree is detached and owned by
  the operation. The operation is new (`prev = []`) or the owner's
  operation still in its written phase, which grows by the path: a
  batch. One operation per owner. -/
  | unmap (S : Space) (q : Path) (j : Nat) (P t : Page) (prev : List Path)
        (hP : st.parent S q j = some P) (he : st.mem P j = some t)
        (ho : (st.ops (st.ownerOf S (q ++ [j])) = none ∧ prev = []) ∨
              st.ops (st.ownerOf S (q ++ [j])) = some { paths := prev, phase := .written })
        (_htop : q = [] → j < st.split) (hl : st.live S) :
      Step st { st with
        mem := fun pg i => if pg = P ∧ i = j then none else st.mem pg i,
        status := fun y => if inSub st.mem t y then .detached (st.ownerOf S (q ++ [j])) else st.status y,
        ops := fun o => if o = st.ownerOf S (q ++ [j])
                        then some { paths := prev ++ [q ++ [j]], phase := .written } else st.ops o }
  /-- Software: narrow an entry, keeping its page: write the word with
  a smaller permission. The protocol is the unmap's: the operation is
  new or the owner's, still in its written phase, and grows by the
  entry's path; the pairs at that path may hold the old permission
  until every member has flushed. -/
  | narrow (S : Space) (q : Path) (j : Nat) (P t : Page) (w' : Perm) (prev : List Path)
        (hP : st.parent S q j = some P) (he : st.mem P j = some t)
        (hle : Perm.le w' (st.perm P j))
        (ho : (st.ops (st.ownerOf S (q ++ [j])) = none ∧ prev = []) ∨
              st.ops (st.ownerOf S (q ++ [j])) = some { paths := prev, phase := .written })
        (_htop : q = [] → j < st.split) (hl : st.live S) :
      Step st { st with
        perm := fun pg i => if pg = P ∧ i = j then w' else st.perm pg i,
        ops := fun o => if o = st.ownerOf S (q ++ [j])
                        then some { paths := prev ++ [q ++ [j]], phase := .written } else st.ops o }
  /-- Software: widen an entry, keeping its page: write the word with a
  larger permission. No operation and no flush: every cached pair is
  still granted (`widen_noflush`). -/
  | widen (P t : Page) (j : Nat) (w' : Perm) (he : st.mem P j = some t)
        (hle : Perm.le (st.perm P j) w') :
      Step st { st with perm := fun pg i => if pg = P ∧ i = j then w' else st.perm pg i }
  /-- Software: read the owner's CPU set. -/
  | snapshot (o : Owner Space) (op : Op Cpu) (h : st.ops o = some op) (hw : op.phase = .written) :
      Step st { st with ops := fun o' => if o' = o
                        then some { op with phase := .flushing (st.members o) } else st.ops o' }
  /-- A pending CPU flushes at the operation's path and acknowledges:
  the initiator's own flush, or a cross-call target's. -/
  | ack (o : Owner Space) (op : Op Cpu) (r : Cpu → Prop) (c : Cpu)
        (h : st.ops o = some op) (hp : op.phase = .flushing r) (hc : r c) :
      Step st { st with cache := fun c' p x w => st.cache c' p x w ∧ ¬ (c' = c ∧ op.touches p),
                        ops := fun o' => if o' = o
                          then some { op with phase := .flushing (fun c' => r c' ∧ c' ≠ c) }
                          else st.ops o' }
  /-- Every pending CPU has acknowledged: the detached pages are free,
  with no entries (the trusted C zeroes a table page before handing it
  back). -/
  | done (o : Owner Space) (op : Op Cpu) (r : Cpu → Prop)
        (h : st.ops o = some op) (hp : op.phase = .flushing r) (hr : ∀ c, ¬ r c) :
      Step st { st with ops := fun o' => if o' = o then none else st.ops o',
                        status := fun y => if st.status y = .detached o then .free else st.status y,
                        mem := fun pg i => if st.status pg = .detached o then none else st.mem pg i }
  /-- Software: a new space on a free page, its root: no parent and no
  entries (`freeNoParent`, `freeEmpty`), so its user half is empty. -/
  | create (S : Space) (x : Page) (hl : ¬ st.live S) (hx : st.status x = .free) :
      Step st { st with live := fun S' => S' = S ∨ st.live S',
                        root := fun S' => if S' = S then x else st.root S',
                        status := fun y => if y = x then .reachable else st.status y }
  /-- Software: a space whose set is empty and whose user half has no
  operation in flight is unmade: every page of its root's subtree is
  free, with no entries (the trusted C frees the tables and frames as
  they stand). No flush: no CPU holds a pair of the subtree
  (`destroy_clean`). -/
  | destroy (S : Space) (hl : st.live S) (hc : ∀ c, ¬ st.cpuset S c) (ho : st.ops (.user S) = none) :
      Step st { st with live := fun S' => st.live S' ∧ S' ≠ S,
                        status := fun y => if inSub st.mem (st.root S) y then .free else st.status y,
                        mem := fun pg i => if inSub st.mem (st.root S) pg then none else st.mem pg i }

/-- Reflexive-transitive closure. -/
inductive Reach (st : St Page Space Cpu) : St Page Space Cpu → Prop
  | refl : Reach st st
  | step {st' st'' : St Page Space Cpu} : Reach st st' → Step st' st'' → Reach st st''

/-! ## The invariant -/

structure Inv (st : St Page Space Cpu) : Prop where
  /-- Every TLB entry is what the CPU's loaded tables say, or is stale
  under an in-flight operation that still owes this CPU a flush and
  whose detached subtree holds the target. -/
  tlbOK : ∀ c p x, st.tlb c p x →
    st.walk (st.cr3 c) p = some x ∨
    ∃ o op, st.ops o = some op ∧ op.covers p ∧ st.pending o op c ∧ st.status x = .detached o
  member : ∀ c, st.cpuset (st.cr3 c) c
  joinedOK : ∀ c S', st.joined c = some S' → st.cpuset S' c
  /-- A space with a member exists; so a CPU's loaded and joined spaces do. -/
  setLive : ∀ S c, st.cpuset S c → st.live S
  rootReach : ∀ S, st.live S → st.status (st.root S) = .reachable
  krootReach : st.status st.kroot = .reachable
  childReach : ∀ P i x, st.status P = .reachable → st.mem P i = some x → st.status x = .reachable
  childDet : ∀ P i x o, st.status P = .detached o → st.mem P i = some x → st.status x = .detached o
  parentDet : ∀ P i x o, st.mem P i = some x → st.status x = .detached o → st.status P = .detached o
  freeNoParent : ∀ x, st.status x = .free → ∀ P i, st.mem P i ≠ some x
  freeEmpty : ∀ x, st.status x = .free → ∀ i, st.mem x i = none
  uniqParent : ∀ P i P' i' x, st.mem P i = some x → st.mem P' i' = some x → P = P' ∧ i = i'
  rootNoParent : ∀ S, st.live S → ∀ P i, st.mem P i ≠ some (st.root S)
  krootNoParent : ∀ P i, st.mem P i ≠ some st.kroot
  rootInj : ∀ S S', st.live S → st.live S' → st.root S = st.root S' → S = S'
  rootNeKroot : ∀ S, st.live S → st.root S ≠ st.kroot
  opKern : ∀ op, st.ops .kern = some op → ∀ p ∈ op.paths, ∃ i r, p = i :: r ∧ st.split ≤ i
  opUser : ∀ S op, st.ops (.user S) = some op → ∀ p ∈ op.paths, ∃ i r, p = i :: r ∧ i < st.split
  /-- An operation on a user half is on an existing space. -/
  opLive : ∀ S op, st.ops (.user S) = some op → st.live S
  /-- Every cached permission is granted by the table entry that maps
  the page, or is stale under the in-flight operation of the owner of
  the path (in the CPU's loaded space), which still owes this CPU a
  flush. Staleness in the frame is `tlbOK`'s; this is the permission's,
  and a narrowing's pairs are stale in this alone. -/
  permOK : ∀ c p x w, st.cache c p x w → st.grants x w ∨
    ∃ op, st.ops (st.ownerOf (st.cr3 c) p) = some op ∧ op.covers p ∧
      st.pending (st.ownerOf (st.cr3 c) p) op c
  /-- Every cached pair is readable: the hardware caches no
  not-present entry (`fill`). -/
  cacheR : ∀ c p x w, st.cache c p x w → w.r = true

namespace Inv
variable {st : St Page Space Cpu} (I : Inv st)
include I

theorem cr3_live (c : Cpu) : st.live (st.cr3 c) := I.setLive _ _ (I.member c)

theorem joined_live (c : Cpu) (S : Space) (h : st.joined c = some S) : st.live S :=
  I.setLive _ _ (I.joinedOK c S h)

theorem base_noParent (S : Space) (hl : st.live S) (i : Nat) (P : Page) (k : Nat) :
    st.mem P k ≠ some (st.base S i) := by
  unfold St.base
  split
  · exact I.krootNoParent P k
  · exact I.rootNoParent S hl P k

theorem base_reach (S : Space) (hl : st.live S) (i : Nat) : st.status (st.base S i) = .reachable := by
  unfold St.base
  split
  · exact I.krootReach
  · exact I.rootReach S hl

theorem walkFrom_reach (pg : Page) (r : Path) (x : Page)
    (h : st.status pg = .reachable) (hw : walkFrom st.mem pg r = some x) :
    st.status x = .reachable :=
  walkFrom_closed st.mem (fun y => st.status y = .reachable) I.childReach pg r x h hw

theorem walkFrom_det (pg : Page) (r : Path) (x : Page) (o : Owner Space)
    (h : st.status pg = .detached o) (hw : walkFrom st.mem pg r = some x) :
    st.status x = .detached o :=
  walkFrom_closed st.mem (fun y => st.status y = .detached o)
    (fun P i x hP hm => I.childDet P i x o hP hm) pg r x h hw

theorem walk_reach (S : Space) (hl : st.live S) (p : Path) (x : Page) (h : st.walk S p = some x) :
    st.status x = .reachable := by
  cases p with
  | nil => simp [St.walk] at h
  | cons i r => exact I.walkFrom_reach _ _ _ (I.base_reach S hl i) h

theorem op_cons (o : Owner Space) (op : Op Cpu) (h : st.ops o = some op) (p : Path) (hp : p ∈ op.paths) :
    ∃ i r, p = i :: r := by
  cases o with
  | kern => obtain ⟨i, r, h, _⟩ := I.opKern op h p hp; exact ⟨i, r, h⟩
  | user S => obtain ⟨i, r, h, _⟩ := I.opUser S op h p hp; exact ⟨i, r, h⟩

theorem tlb_cons (c : Cpu) (p : Path) (x : Page) (h : st.tlb c p x) : ∃ i r, p = i :: r := by
  cases p with
  | cons i r => exact ⟨i, r, rfl⟩
  | nil =>
    exfalso
    rcases I.tlbOK c [] x h with hw | ⟨o, op, ho, ⟨q, hq, hpre⟩, _, _⟩
    · simp [St.walk] at hw
    · obtain ⟨i, r, hp⟩ := I.op_cons o op ho q hq
      rw [hp] at hpre
      obtain ⟨t, ht⟩ := hpre
      simp at ht

theorem base_inj (S S' : Space) (hl : st.live S) (hl' : st.live S') (i i' : Nat)
    (h : st.base S i = st.base S' i') (hi : ¬ st.split ≤ i) : S = S' ∧ ¬ st.split ≤ i' := by
  unfold St.base at h
  rw [ite_eq_right hi] at h
  by_cases hi' : st.split ≤ i'
  · rw [ite_eq_left hi'] at h; exact absurd h (I.rootNeKroot S hl)
  · rw [ite_eq_right hi'] at h; exact ⟨I.rootInj S S' hl hl' h, hi'⟩

/-- The one entry that maps a page that a CPU's loaded tables reach by a
walk: if it is the entry `(P, j)` below `q` in `S`, the walk is `q ++ [j]`,
and the CPU is a member of the owner of that path. -/
theorem entry_path (S : Space) (hl : st.live S) (q : Path) (j : Nat) (P t : Page)
    (hP : st.parent S q j = some P) (he : st.mem P j = some t) (c : Cpu) (p : Path)
    (hw : st.walk (st.cr3 c) p = some t) :
    p = q ++ [j] ∧ st.ownerOf (st.cr3 c) p = st.ownerOf S (q ++ [j]) ∧
      st.members (st.ownerOf S (q ++ [j])) c := by
  rcases List.eq_nil_or_concat p with hp | ⟨p', k, hp⟩
  · subst hp; simp [St.walk] at hw
  subst hp
  simp only [List.concat_eq_append] at hw ⊢
  obtain ⟨r, hir⟩ := append_single_cons p' k
  rw [hir] at hw
  simp only [St.walk] at hw
  rw [← hir, walkFrom_append] at hw
  cases hw1 : walkFrom st.mem (st.base (st.cr3 c) (hd p' k)) p' with
  | none => simp [hw1] at hw
  | some P1 =>
    simp only [hw1, Option.bind_some, walkFrom_single] at hw
    obtain ⟨hPe, hke⟩ := I.uniqParent P1 k P j t hw he
    subst hPe; subst hke
    have hP' : walkFrom st.mem (st.base S (hd q k)) q = some P1 := hP
    obtain ⟨hb, hp1⟩ := walk_unique st.mem I.uniqParent _ _
      (fun P' k' => I.base_noParent _ (I.cr3_live c) _ P' k')
      (fun P' k' => I.base_noParent _ hl _ P' k') p'.length p' q P1 rfl hw1 hP'
    subst hp1
    refine ⟨rfl, ?_, ?_⟩
    · by_cases hk : st.split ≤ hd p' k
      · rw [st.ownerOf_append_kern _ _ _ hk, st.ownerOf_append_kern _ _ _ hk]
      · obtain ⟨hS, _⟩ := I.base_inj _ _ (I.cr3_live c) hl _ _ hb hk
        rw [st.ownerOf_append_user _ _ _ hk, st.ownerOf_append_user _ _ _ hk, hS]
    · by_cases hk : st.split ≤ hd p' k
      · rw [st.ownerOf_append_kern _ _ _ hk]; exact membersWith_kern _ _
      · obtain ⟨hS, _⟩ := I.base_inj _ _ (I.cr3_live c) hl _ _ hb hk
        rw [st.ownerOf_append_user _ _ _ hk, St.members, membersWith_user, ← hS]
        exact I.member c

end Inv

/-! ## Preservation -/

section Preservation
variable {st : St Page Space Cpu} (I : Inv st)
include I

theorem inv_fill (c : Cpu) (p : Path) (x : Page) (w : Perm) (h : st.derivable c p x)
    (hw : st.mapsAt x w) (hr : w.r = true) :
    Inv { st with cache := fun c' p' x' w' =>
                    st.cache c' p' x' w' ∨ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) } := by
  refine { I with tlbOK := ?_, permOK := ?_, cacheR := ?_ }
  · intro c' p' x' hx
    obtain ⟨w', hx⟩ := hx
    rcases hx with hx | ⟨rfl, rfl, rfl, rfl⟩
    · exact I.tlbOK c' p' x' ⟨w', hx⟩
    · rcases h with hw | ⟨q, pg, r, hq, rfl, hr⟩
      · exact Or.inl hw
      · rcases I.tlbOK c' q pg hq with hw | ⟨o, op, ho, hpre, hpend, hdet⟩
        · exact Or.inl (st.walk_append _ q r pg x' hw hr)
        · exact Or.inr ⟨o, op, ho, op.covers_append q r hpre, hpend, I.walkFrom_det pg r x' o hdet hr⟩
  · intro c' p' x' w' hx
    rcases hx with hx | ⟨rfl, rfl, rfl, rfl⟩
    · exact I.permOK c' p' x' w' hx
    · obtain ⟨P, j, hm, hpe⟩ := hw
      exact Or.inl ⟨P, j, hm, hpe ▸ Perm.le_refl _⟩
  · intro c' p' x' w' hx
    rcases hx with hx | ⟨rfl, rfl, rfl, rfl⟩
    · exact I.cacheR c' p' x' w' hx
    · exact hr

theorem inv_evict (c : Cpu) (p : Path) (x : Page) (w : Perm) :
    Inv { st with cache := fun c' p' x' w' =>
                    st.cache c' p' x' w' ∧ ¬ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) } := by
  refine { I with tlbOK := ?_, permOK := ?_, cacheR := ?_ }
  · intro c' p' x' hx
    obtain ⟨w', hx, _⟩ := hx
    exact I.tlbOK c' p' x' ⟨w', hx⟩
  · intro c' p' x' w' hx
    exact I.permOK c' p' x' w' hx.1
  · intro c' p' x' w' hx
    exact I.cacheR c' p' x' w' hx.1

theorem inv_join (c : Cpu) (S' : Space) (h : st.joined c = none) (hl : st.live S') :
    Inv { st with joined := fun c' => if c' = c then some S' else st.joined c',
                  cpuset := fun S c' => st.cpuset S c' ∨ (S = S' ∧ c' = c) } := by
  refine { I with tlbOK := ?_, permOK := ?_, member := ?_, joinedOK := ?_, setLive := ?_ }
  · intro c' p x hx
    rcases I.tlbOK c' p x hx with hw | ⟨o, op, ho, hpre, hpend, hdet⟩
    · exact Or.inl hw
    · refine Or.inr ⟨o, op, ho, hpre, ?_, hdet⟩
      simp only [St.pending] at hpend ⊢
      cases hph : op.phase with
      | written =>
        rw [pendingWith_written _ _ _ _ hph] at hpend ⊢
        cases o with
        | kern => trivial
        | user S => exact Or.inl hpend
      | flushing r =>
        rw [pendingWith_flushing _ _ _ _ _ hph] at hpend ⊢
        exact hpend
  · intro c'; exact Or.inl (I.member c')
  · intro c' S'' hj
    simp only at hj
    by_cases hc : c' = c
    · subst hc; simp at hj; subst hj; exact Or.inr ⟨rfl, rfl⟩
    · simp [hc] at hj; exact Or.inl (I.joinedOK c' S'' hj)
  · intro S c' hc'
    rcases hc' with hc' | ⟨rfl, _⟩
    · exact I.setLive S c' hc'
    · exact hl
  · intro c' p x w hx
    rcases I.permOK c' p x w hx with hg | ⟨op, ho, hpre, hpend⟩
    · exact Or.inl hg
    · exact Or.inr ⟨op, ho, hpre, pendingWith_mono st.cpuset _ _ _ _ (fun S _ h => Or.inl h) hpend⟩

theorem inv_load (c : Cpu) (S' : Space) (h : st.joined c = some S') :
    Inv { st with cr3 := fun c' => if c' = c then S' else st.cr3 c',
                  joined := fun c' => if c' = c then none else st.joined c',
                  cache := fun c' p x w => st.cache c' p x w ∧ (c' = c → st.isGlobal p),
                  cpuset := fun S c' => st.cpuset S c' ∧ ¬ (c' = c ∧ S = st.cr3 c ∧ S ≠ S') } := by
  refine { I with tlbOK := ?_, permOK := ?_, member := ?_, joinedOK := ?_, setLive := ?_, cacheR := ?_ }
  · intro c' p x hx
    obtain ⟨w, hx, hg⟩ := hx
    rcases I.tlbOK c' p x ⟨w, hx⟩ with hw | ⟨o, op, ho, hpre, hpend, hdet⟩
    · left
      show st.walk (if c' = c then S' else st.cr3 c') p = some x
      by_cases hc : c' = c
      · rw [ite_eq_left hc, ← st.walk_global (st.cr3 c') S' p (hg hc)]
        exact hw
      · rw [ite_eq_right hc]; exact hw
    · refine Or.inr ⟨o, op, ho, hpre, ?_, hdet⟩
      simp only [St.pending] at hpend ⊢
      cases hph : op.phase with
      | written =>
        rw [pendingWith_written _ _ _ _ hph] at hpend ⊢
        cases o with
        | kern => trivial
        | user S =>
          refine ⟨hpend, ?_⟩
          rintro ⟨rfl, _, _⟩
          obtain ⟨q, hq, hpre⟩ := hpre
          obtain ⟨i, r, hpath, hi⟩ := I.opUser S op ho q hq
          obtain ⟨t, ht⟩ := hpre
          rw [hpath] at ht
          have hg' := hg rfl
          rw [← ht] at hg'
          simp [St.isGlobal] at hg'
          omega
      | flushing r =>
        rw [pendingWith_flushing _ _ _ _ _ hph] at hpend ⊢
        exact hpend
  · intro c'
    by_cases hc : c' = c
    · subst hc
      have hcc : (if c' = c' then S' else st.cr3 c') = S' := by simp
      simp only [hcc]
      exact ⟨I.joinedOK c' S' h, fun h' => h'.2.2 rfl⟩
    · simp only [ite_eq_right hc]
      exact ⟨I.member c', fun h' => hc h'.1⟩
  · intro c' S'' hj
    simp only at hj
    by_cases hc : c' = c
    · subst hc; simp at hj
    · simp [hc] at hj
      exact ⟨I.joinedOK c' S'' hj, fun h' => hc h'.1⟩
  · intro S c' hc'; exact I.setLive S c' hc'.1
  · intro c' p x w hx
    obtain ⟨hx, hg⟩ := hx
    rcases I.permOK c' p x w hx with hgr | ⟨op, ho, hpre, hpend⟩
    · exact Or.inl hgr
    · right
      by_cases hc : c' = c
      · subst hc
        have hk1 : st.ownerOf (st.cr3 c') p = .kern := st.ownerOf_global _ p (hg rfl)
        have hk2 : st.ownerOf S' p = .kern := st.ownerOf_global _ p (hg rfl)
        have hcr : (if c' = c' then S' else st.cr3 c') = S' := ite_eq_left rfl
        refine ⟨op, ?_, hpre, ?_⟩
        · show st.ops (st.ownerOf (if c' = c' then S' else st.cr3 c') p) = some op
          rw [hcr, hk2]; rw [hk1] at ho; exact ho
        · show pendingWith (fun S c'' => st.cpuset S c'' ∧ ¬(c'' = c' ∧ S = st.cr3 c' ∧ S ≠ S'))
            (st.ownerOf (if c' = c' then S' else st.cr3 c') p) op c'
          rw [hcr, hk2]; rw [hk1] at hpend
          exact pendingWith_mono _ _ _ _ _ (fun S hS _ => by cases hS) hpend
      · have hcr : (if c' = c then S' else st.cr3 c') = st.cr3 c' := ite_eq_right hc
        refine ⟨op, ?_, hpre, ?_⟩
        · show st.ops (st.ownerOf (if c' = c then S' else st.cr3 c') p) = some op
          rw [hcr]; exact ho
        · show pendingWith (fun S c'' => st.cpuset S c'' ∧ ¬(c'' = c ∧ S = st.cr3 c ∧ S ≠ S'))
            (st.ownerOf (if c' = c then S' else st.cr3 c') p) op c'
          rw [hcr]
          exact pendingWith_mono _ _ _ _ _ (fun S _ h => ⟨h, fun h' => hc h'.1⟩) hpend
  · intro c' p x w hx
    exact I.cacheR c' p x w hx.1


theorem inv_map (S : Space) (q : Path) (j : Nat) (P x : Page) (w : Perm)
    (hP : st.parent S q j = some P) (he : st.mem P j = none) (hx : st.status x = .free)
    (_htop : q = [] → j < st.split) (hl : st.live S) :
    Inv { st with mem := fun pg i => if pg = P ∧ i = j then some x else st.mem pg i,
                  perm := fun pg i => if pg = P ∧ i = j then w else st.perm pg i,
                  status := fun y => if y = x then .reachable else st.status y } := by
  have hPr : st.status P = .reachable := I.walkFrom_reach _ q P (I.base_reach S hl (hd q j)) hP
  have hxP : x ≠ P := fun h => by rw [h, hPr] at hx; cases hx
  -- the new tables
  have hmem' : ∀ pg i y, (if pg = P ∧ i = j then some x else st.mem pg i) = some y →
      (pg = P ∧ i = j ∧ y = x) ∨ (¬ (pg = P ∧ i = j) ∧ st.mem pg i = some y) := by
    intro pg i y hy
    by_cases hc : pg = P ∧ i = j
    · rw [ite_eq_left hc] at hy; cases hy; exact Or.inl ⟨hc.1, hc.2, rfl⟩
    · rw [ite_eq_right hc] at hy; exact Or.inr ⟨hc, hy⟩
  have hmono : ∀ pg i y, st.mem pg i = some y →
      (if pg = P ∧ i = j then some x else st.mem pg i) = some y := by
    intro pg i y hy
    by_cases hc : pg = P ∧ i = j
    · obtain ⟨rfl, rfl⟩ := hc; rw [he] at hy; cases hy
    · rw [ite_eq_right hc]; exact hy
  -- the new statuses
  have hst : ∀ y, y ≠ x → (if y = x then Status.reachable else st.status y) = st.status y :=
    fun y hy => ite_eq_right hy
  have hnotx : ∀ y s, st.status y = s → s ≠ .free → y ≠ x := by
    intro y s hs hne hyx; subst hyx; exact hne (hs ▸ hx)
  refine {
    tlbOK := ?_, permOK := ?_, cacheR := I.cacheR, member := I.member, joinedOK := I.joinedOK, setLive := I.setLive,
    rootReach := ?_, krootReach := ?_, childReach := ?_, childDet := ?_, parentDet := ?_,
    freeNoParent := ?_, freeEmpty := ?_, uniqParent := ?_, rootNoParent := ?_,
    krootNoParent := ?_, rootInj := I.rootInj, rootNeKroot := I.rootNeKroot,
    opKern := I.opKern, opUser := I.opUser, opLive := I.opLive }
  · intro c p y hy
    rcases I.tlbOK c p y hy with hw | ⟨o, op, ho, hpre, hpend, hdet⟩
    · left
      cases p with
      | nil => simp [St.walk] at hw
      | cons i r =>
        simp only [St.walk, St.base] at hw ⊢
        exact walkFrom_mono st.mem _ hmono _ _ _ hw
    · right
      refine ⟨o, op, ho, hpre, hpend, ?_⟩
      simp only
      rw [hst y (hnotx y _ hdet (by simp))]
      exact hdet
  · intro S' hl'; simp only; split <;> simp [I.rootReach S' hl']
  · simp only; split <;> simp [I.krootReach]
  · intro P' i y hP' hy
    simp only at hP' hy ⊢
    rcases hmem' P' i y hy with ⟨_, _, hyx⟩ | ⟨_, hy'⟩
    · rw [hyx]; simp
    · by_cases hyx : y = x
      · simp [hyx]
      · rw [hst y hyx]
        by_cases hP'x : P' = x
        · rw [hP'x, I.freeEmpty x hx i] at hy'; cases hy'
        · rw [hst P' hP'x] at hP'
          exact I.childReach P' i y hP' hy'
  · intro P' i y o hP' hy
    simp only at hP' hy ⊢
    have hP'x : P' ≠ x := by intro h; subst h; simp at hP'
    rw [hst P' hP'x] at hP'
    rcases hmem' P' i y hy with ⟨hP'P, _, _⟩ | ⟨hc, hy⟩
    · rw [hP'P, hPr] at hP'; cases hP'
    · have := I.childDet P' i y o hP' hy
      rw [hst y (hnotx y _ this (by simp))]
      exact this
  · intro P' i y o hy hdet
    simp only at hy hdet ⊢
    have hyx : y ≠ x := by intro h; subst h; simp at hdet
    rw [hst y hyx] at hdet
    rcases hmem' P' i y hy with ⟨_, _, hyx'⟩ | ⟨hc, hy⟩
    · exact absurd hyx' hyx
    · have := I.parentDet P' i y o hy hdet
      rw [hst P' (hnotx P' _ this (by simp))]
      exact this
  · intro y hy P' i hm
    simp only at hy hm
    have hyx : y ≠ x := by intro h; subst h; simp at hy
    rw [hst y hyx] at hy
    rcases hmem' P' i y hm with ⟨_, _, hyx'⟩ | ⟨hc, hm⟩
    · exact hyx hyx'
    · exact I.freeNoParent y hy P' i hm
  · intro y hy i
    simp only at hy ⊢
    have hyx : y ≠ x := by intro h; subst h; simp at hy
    rw [hst y hyx] at hy
    have hyP : ¬ (y = P ∧ i = j) := fun h => by rw [h.1, hPr] at hy; cases hy
    rw [ite_eq_right hyP]
    exact I.freeEmpty y hy i
  · intro P1 i1 P2 i2 y h1 h2
    simp only at h1 h2
    rcases hmem' P1 i1 y h1 with ⟨hP1, hi1, hyx⟩ | ⟨hc1, h1⟩
    · rcases hmem' P2 i2 y h2 with ⟨hP2, hi2, _⟩ | ⟨hc2, h2⟩
      · rw [hP1, hi1, hP2, hi2]; exact ⟨rfl, rfl⟩
      · rw [hyx] at h2; exact absurd h2 (I.freeNoParent _ hx _ _)
    · rcases hmem' P2 i2 y h2 with ⟨hP2, hi2, hyx⟩ | ⟨hc2, h2⟩
      · rw [hyx] at h1; exact absurd h1 (I.freeNoParent _ hx _ _)
      · exact I.uniqParent P1 i1 P2 i2 y h1 h2
  · intro S' hl' P' i hm
    simp only at hm
    rcases hmem' P' i _ hm with ⟨_, _, hxr⟩ | ⟨_, hm⟩
    · rw [← hxr, I.rootReach S' hl'] at hx; cases hx
    · exact I.rootNoParent S' hl' P' i hm
  · intro P' i hm
    simp only at hm
    rcases hmem' P' i _ hm with ⟨_, _, hxr⟩ | ⟨_, hm⟩
    · rw [← hxr, I.krootReach] at hx; cases hx
    · exact I.krootNoParent P' i hm
  · intro c p y w' hy
    rcases I.permOK c p y w' hy with ⟨P1, j1, hm1, hle⟩ | hs
    · left
      have hne : ¬ (P1 = P ∧ j1 = j) := by
        rintro ⟨rfl, rfl⟩; rw [he] at hm1; cases hm1
      exact ⟨P1, j1, by simp only; rw [ite_eq_right hne]; exact hm1,
        by simp only; rw [ite_eq_right hne]; exact hle⟩
    · exact Or.inr hs

theorem inv_unmap (S : Space) (q : Path) (j : Nat) (P t : Page) (prev : List Path)
    (hP : st.parent S q j = some P) (he : st.mem P j = some t)
    (ho : (st.ops (st.ownerOf S (q ++ [j])) = none ∧ prev = []) ∨
          st.ops (st.ownerOf S (q ++ [j])) = some { paths := prev, phase := .written })
    (_htop : q = [] → j < st.split) (hl : st.live S) :
    Inv { st with
      mem := fun pg i => if pg = P ∧ i = j then none else st.mem pg i,
      status := fun y => if inSub st.mem t y then .detached (st.ownerOf S (q ++ [j])) else st.status y,
      ops := fun o => if o = st.ownerOf S (q ++ [j])
                      then some { paths := prev ++ [q ++ [j]], phase := .written } else st.ops o } := by
  obtain ⟨o, ho_def⟩ : ∃ o, o = st.ownerOf S (q ++ [j]) := ⟨_, rfl⟩
  rw [← ho_def] at ho ⊢
  /- The owner's operation, if any, is in its written phase with paths `prev`. -/
  have hprev : ∀ op', st.ops o = some op' → op' = { paths := prev, phase := .written } := by
    intro op' h'
    rcases ho with ⟨h0, _⟩ | h0
    · rw [h0] at h'; cases h'
    · rw [h0] at h'; exact (Option.some.inj h').symm
  have hprev_kern : o = .kern → ∀ p ∈ prev, ∃ i r, p = i :: r ∧ st.split ≤ i := by
    intro hk p hp
    rcases ho with ⟨_, h0⟩ | h0
    · rw [h0] at hp; cases hp
    · exact I.opKern _ (hk ▸ h0) p hp
  have hprev_user : ∀ S', o = .user S' → ∀ p ∈ prev, ∃ i r, p = i :: r ∧ i < st.split := by
    intro S' hu p hp
    rcases ho with ⟨_, h0⟩ | h0
    · rw [h0] at hp; cases hp
    · exact I.opUser S' _ (hu ▸ h0) p hp
  have hPr : st.status P = .reachable := I.walkFrom_reach _ q P (I.base_reach S hl (hd q j)) hP
  have htr : st.status t = .reachable := I.childReach P j t hPr he
  have hsub_reach : ∀ y, inSub st.mem t y → st.status y = .reachable :=
    fun y ⟨r, hr⟩ => I.walkFrom_reach t r y htr hr
  have hsub_parent : ∀ y z k, inSub st.mem t y → st.mem z k = some y →
      (y = t ∧ z = P ∧ k = j) ∨ inSub st.mem t z := by
    intro y z k ⟨r, hr⟩ hz
    rcases List.eq_nil_or_concat r with hr0 | ⟨r', k', hr'⟩
    · subst hr0
      simp [walkFrom] at hr
      subst hr
      obtain ⟨h1, h2⟩ := I.uniqParent z k P j _ hz he
      exact Or.inl ⟨rfl, h1, h2⟩
    · subst hr'
      simp only [List.concat_eq_append] at hr
      rw [walkFrom_append] at hr
      cases hw : walkFrom st.mem t r' with
      | none => simp [hw] at hr
      | some z' =>
        simp [hw, walkFrom_single] at hr
        obtain ⟨h1, h2⟩ := I.uniqParent z k z' k' y hz hr
        rw [h1]
        exact Or.inr ⟨r', hw⟩
  have hsub_child : ∀ y z k, inSub st.mem t y → st.mem y k = some z → inSub st.mem t z := by
    intro y z k ⟨r, hr⟩ hz
    refine ⟨r ++ [k], ?_⟩
    rw [walkFrom_append, hr]
    simp [walkFrom_single, hz]
  have hsub_hasParent : ∀ y, inSub st.mem t y → ∃ z k, st.mem z k = some y := by
    intro y ⟨r, hr⟩
    cases r with
    | nil => simp [walkFrom] at hr; subst hr; exact ⟨P, j, he⟩
    | cons i r' => exact walkFrom_cons_parent st.mem t i r' y hr
  have hmem' : ∀ pg i y, (if pg = P ∧ i = j then none else st.mem pg i) = some y →
      ¬ (pg = P ∧ i = j) ∧ st.mem pg i = some y := by
    intro pg i y hy
    by_cases hc : pg = P ∧ i = j
    · rw [ite_eq_left hc] at hy; cases hy
    · rw [ite_eq_right hc] at hy; exact ⟨hc, hy⟩
  have hst_in : ∀ y, inSub st.mem t y →
      (if inSub st.mem t y then Status.detached o else st.status y) = .detached o :=
    fun y hy => ite_eq_left hy
  have hst_out : ∀ y, ¬ inSub st.mem t y →
      (if inSub st.mem t y then Status.detached o else st.status y) = st.status y :=
    fun y hy => ite_eq_right hy
  have hdet_out : ∀ y o', st.status y = .detached o' → ¬ inSub st.mem t y := by
    intro y o' hy hin; rw [hsub_reach y hin] at hy; cases hy
  have hroot_out : ∀ S', st.live S' → ¬ inSub st.mem t (st.root S') := by
    intro S' hl' hin; obtain ⟨z, k, hz⟩ := hsub_hasParent _ hin; exact I.rootNoParent S' hl' z k hz
  have hkroot_out : ¬ inSub st.mem t st.kroot := by
    intro hin; obtain ⟨z, k, hz⟩ := hsub_hasParent _ hin; exact I.krootNoParent z k hz
  have hops' : ∀ o' op',
      (if o' = o then some { paths := prev ++ [q ++ [j]], phase := .written } else st.ops o') = some op' →
      (o' = o ∧ op' = { paths := prev ++ [q ++ [j]], phase := .written }) ∨ (o' ≠ o ∧ st.ops o' = some op') := by
    intro o' op' h
    by_cases hc : o' = o
    · rw [ite_eq_left hc] at h; cases h; exact Or.inl ⟨hc, rfl⟩
    · rw [ite_eq_right hc] at h; exact Or.inr ⟨hc, h⟩
  refine {
    tlbOK := ?_, cacheR := I.cacheR, member := I.member, joinedOK := I.joinedOK, setLive := I.setLive,
    rootReach := ?_, krootReach := ?_, childReach := ?_, childDet := ?_, parentDet := ?_,
    freeNoParent := ?_, freeEmpty := ?_, uniqParent := ?_, rootNoParent := ?_,
    krootNoParent := ?_, rootInj := I.rootInj, rootNeKroot := I.rootNeKroot,
    opKern := ?_, opUser := ?_, opLive := ?_, permOK := ?_ }
  · intro c p y hy
    rcases I.tlbOK c p y hy with hw | ⟨o', op', ho', hpre, hpend, hdet⟩
    · cases p with
      | nil => simp [St.walk] at hw
      | cons i r =>
        simp only [St.walk] at hw
        rcases walkFrom_clear st.mem P j t he _ _ _ hw with hw' | ⟨p1, p2, hp, h1, h2⟩
        · left
          simp only [St.walk, St.base] at hw' ⊢
          exact hw'
        · right
          obtain ⟨hb, hp1⟩ := walk_unique st.mem I.uniqParent _ _ (I.base_noParent _ (I.cr3_live c) _)
            (I.base_noParent _ hl _) p1.length p1 q P rfl h1 hP
          rw [hp1] at hp
          refine ⟨o, { paths := prev ++ [q ++ [j]], phase := .written }, ?_, ?_, ?_, ?_⟩
          · simp
          · exact ⟨q ++ [j], by simp, p2, by rw [hp]; simp⟩
          · simp only [St.pending]
            rw [pendingWith_written _ _ _ _ rfl]
            by_cases hk : st.split ≤ hd q j
            · rw [ho_def, st.ownerOf_append_kern S q j hk]; exact membersWith_kern _ _
            · rw [ho_def, st.ownerOf_append_user S q j hk, membersWith_user]
              have hi : hd q j = i := hd_append_cons q j p2 i r hp.symm
              rw [hi] at hk hb
              obtain ⟨hS, _⟩ := I.base_inj _ _ (I.cr3_live c) hl _ _ hb hk
              rw [← hS]; exact I.member c
          · simp only; exact hst_in y ⟨p2, h2⟩
    · right
      by_cases hne : o' = o
      · /- A pair stale under the owner's earlier clears stays stale
        under the grown operation: still written, so still pending to
        every member; the path list only grows. -/
        subst hne
        have hop' := hprev op' ho'
        subst hop'
        refine ⟨o', { paths := prev ++ [q ++ [j]], phase := .written }, ?_, ?_, ?_, ?_⟩
        · simp
        · obtain ⟨q', hq', hpre'⟩ := hpre
          exact ⟨q', List.mem_append_left _ hq', hpre'⟩
        · simp only [St.pending] at hpend ⊢
          rw [pendingWith_written _ _ _ _ rfl]
          rw [pendingWith_written _ _ _ _ rfl] at hpend
          exact hpend
        · simp only; rw [hst_out y (hdet_out y o' hdet)]; exact hdet
      · refine ⟨o', op', ?_, hpre, hpend, ?_⟩
        · simp only; rw [ite_eq_right hne]; exact ho'
        · simp only; rw [hst_out y (hdet_out y o' hdet)]; exact hdet
  · intro S' hl'; simp only; rw [hst_out _ (hroot_out S' hl')]; exact I.rootReach S' hl'
  · simp only; rw [hst_out _ hkroot_out]; exact I.krootReach
  · intro P' i y hP' hy
    simp only at hP' hy ⊢
    obtain ⟨hc, hy⟩ := hmem' P' i y hy
    have hP'out : ¬ inSub st.mem t P' := by
      intro hin; rw [hst_in P' hin] at hP'; cases hP'
    rw [hst_out P' hP'out] at hP'
    have hyout : ¬ inSub st.mem t y := by
      intro hin
      rcases hsub_parent y P' i hin hy with ⟨_, h1, h2⟩ | hin'
      · exact hc ⟨h1, h2⟩
      · exact hP'out hin'
    rw [hst_out y hyout]
    exact I.childReach P' i y hP' hy
  · intro P' i y o' hP' hy
    simp only at hP' hy ⊢
    obtain ⟨hc, hy⟩ := hmem' P' i y hy
    by_cases hin : inSub st.mem t P'
    · rw [hst_in P' hin] at hP'
      have hyin : inSub st.mem t y := hsub_child P' y i hin hy
      rw [hst_in y hyin]; exact hP'
    · rw [hst_out P' hin] at hP'
      have := I.childDet P' i y o' hP' hy
      rw [hst_out y (hdet_out y o' this)]; exact this
  · intro P' i y o' hy hdet
    simp only at hy hdet ⊢
    obtain ⟨hc, hy⟩ := hmem' P' i y hy
    by_cases hin : inSub st.mem t y
    · rw [hst_in y hin] at hdet
      rcases hsub_parent y P' i hin hy with ⟨_, h1, h2⟩ | hin'
      · exact absurd ⟨h1, h2⟩ hc
      · rw [hst_in P' hin']; exact hdet
    · rw [hst_out y hin] at hdet
      have := I.parentDet P' i y o' hy hdet
      rw [hst_out P' (hdet_out P' o' this)]; exact this
  · intro y hy P' i hm
    simp only at hy hm
    obtain ⟨_, hm⟩ := hmem' P' i y hm
    have hyout : ¬ inSub st.mem t y := by
      intro hin; rw [hst_in y hin] at hy; cases hy
    rw [hst_out y hyout] at hy
    exact I.freeNoParent y hy P' i hm
  · intro y hy i
    simp only at hy ⊢
    have hyout : ¬ inSub st.mem t y := by
      intro hin; rw [hst_in y hin] at hy; cases hy
    rw [hst_out y hyout] at hy
    by_cases hc : y = P ∧ i = j
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]; exact I.freeEmpty y hy i
  · intro P1 i1 P2 i2 y h1 h2
    simp only at h1 h2
    exact I.uniqParent P1 i1 P2 i2 y (hmem' _ _ _ h1).2 (hmem' _ _ _ h2).2
  · intro S' hl' P' i hm; simp only at hm; exact I.rootNoParent S' hl' P' i (hmem' _ _ _ hm).2
  · intro P' i hm; simp only at hm; exact I.krootNoParent P' i (hmem' _ _ _ hm).2
  · intro op' h p hp
    simp only at h
    rcases hops' _ _ h with ⟨hk, hop⟩ | ⟨_, h⟩
    · rw [hop] at hp
      rcases List.mem_append.1 hp with hp | hp
      · exact hprev_kern hk.symm p hp
      · rw [List.mem_singleton.1 hp]
        obtain ⟨r, hr⟩ := append_single_cons q j
        refine ⟨hd q j, r, hr, ?_⟩
        refine Classical.byContradiction fun hlt => ?_
        rw [ho_def, st.ownerOf_append_user S q j hlt] at hk
        cases hk
    · exact I.opKern op' h p hp
  · intro S' op' h p hp
    simp only at h
    rcases hops' _ _ h with ⟨hk, hop⟩ | ⟨_, h⟩
    · rw [hop] at hp
      rcases List.mem_append.1 hp with hp | hp
      · exact hprev_user S' hk.symm p hp
      · rw [List.mem_singleton.1 hp]
        obtain ⟨r, hr⟩ := append_single_cons q j
        refine ⟨hd q j, r, hr, ?_⟩
        refine Classical.byContradiction fun hge => ?_
        rw [ho_def, st.ownerOf_append_kern S q j (Nat.not_lt.mp hge)] at hk
        cases hk
    · exact I.opUser S' op' h p hp
  · intro S' op' h
    simp only at h
    rcases hops' _ _ h with ⟨hk, _⟩ | ⟨_, h⟩
    · rw [st.ownerOf_user_inj S S' _ (hk.trans ho_def).symm]; exact hl
    · exact I.opLive S' op' h
  · intro c p y w hy
    rcases I.permOK c p y w hy with ⟨P1, j1, hm1, hle⟩ | ⟨op', ho', hpre, hpend⟩
    · by_cases hc : P1 = P ∧ j1 = j
      · /- The cleared entry: its page is `t`, whose pairs the unmap makes
        stale; they are at the entry's own path. -/
        obtain ⟨hPe, hje⟩ := hc
        rw [hPe, hje, he] at hm1
        have hyt : y = t := (Option.some.inj hm1).symm
        subst hyt
        rcases I.tlbOK c p _ ⟨w, hy⟩ with hw | ⟨o'', op'', _, _, _, hdet⟩
        · obtain ⟨hp_eq, hown, hmem⟩ := I.entry_path S hl q j P _ hP he c p hw
          have hown' : st.ownerOf (st.cr3 c) p = o := hown.trans ho_def.symm
          have hmem' : st.members o c := ho_def ▸ hmem
          right
          refine ⟨{ paths := prev ++ [q ++ [j]], phase := .written }, ?_, ?_, ?_⟩
          · show (if st.ownerOf (st.cr3 c) p = o then _ else _) = _
            rw [ite_eq_left hown']
          · exact ⟨q ++ [j], by simp, by rw [hp_eq]; exact List.prefix_refl _⟩
          · show pendingWith st.cpuset (st.ownerOf (st.cr3 c) p) _ c
            rw [hown', pendingWith_written _ _ _ _ rfl]
            exact hmem'
        · exfalso; rw [htr] at hdet; cases hdet
      · left
        exact ⟨P1, j1, by simp only; rw [ite_eq_right hc]; exact hm1, hle⟩
    · right
      by_cases hne : st.ownerOf (st.cr3 c) p = o
      · have ho'' : st.ops o = some op' := hne ▸ ho'
        have hop' := hprev op' ho''
        subst hop'
        refine ⟨{ paths := prev ++ [q ++ [j]], phase := .written }, ?_, ?_, ?_⟩
        · show (if st.ownerOf (st.cr3 c) p = o then _ else _) = _
          rw [ite_eq_left hne]
        · obtain ⟨q', hq', hpre'⟩ := hpre
          exact ⟨q', List.mem_append_left _ hq', hpre'⟩
        · show pendingWith st.cpuset (st.ownerOf (st.cr3 c) p) _ c
          unfold St.pending at hpend
          rw [hne] at hpend ⊢
          rw [pendingWith_written _ _ _ _ rfl] at hpend ⊢
          exact hpend
      · refine ⟨op', ?_, hpre, hpend⟩
        show (if st.ownerOf (st.cr3 c) p = o then _ else _) = _
        rw [ite_eq_right hne]; exact ho'

theorem inv_snapshot (o : Owner Space) (op : Op Cpu) (h : st.ops o = some op)
    (hw : op.phase = .written) :
    Inv { st with ops := fun o' => if o' = o
                  then some { op with phase := .flushing (st.members o) } else st.ops o' } := by
  refine { I with tlbOK := ?_, opKern := ?_, opUser := ?_, opLive := ?_, permOK := ?_ }
  · intro c p x hx
    rcases I.tlbOK c p x hx with hw' | ⟨o', op', ho', hpre, hpend, hdet⟩
    · exact Or.inl hw'
    · right
      by_cases hoo : o' = o
      · rw [hoo] at ho' hpend hdet
        have hop : op' = op := by rw [h] at ho'; exact (Option.some.inj ho').symm
        rw [hop] at hpre hpend
        refine ⟨o, { op with phase := .flushing (st.members o) }, ?_, hpre, ?_, hdet⟩
        · simp
        · simp only [St.pending] at hpend ⊢
          rw [pendingWith_flushing _ _ _ _ _ rfl]
          rw [pendingWith_written _ _ _ _ hw] at hpend
          exact hpend
      · refine ⟨o', op', ?_, hpre, hpend, hdet⟩
        simp only; rw [ite_eq_right hoo]; exact ho'
  · intro op' h'
    simp only at h'
    by_cases hoo : Owner.kern = o
    · rw [ite_eq_left hoo] at h'
      have hop : op' = { op with phase := .flushing (st.members o) } := (Option.some.inj h').symm
      rw [hop]
      exact I.opKern op (hoo ▸ h)
    · rw [ite_eq_right hoo] at h'; exact I.opKern op' h'
  · intro S op' h'
    simp only at h'
    by_cases hoo : Owner.user S = o
    · rw [ite_eq_left hoo] at h'
      have hop : op' = { op with phase := .flushing (st.members o) } := (Option.some.inj h').symm
      rw [hop]
      exact I.opUser S op (hoo ▸ h)
    · rw [ite_eq_right hoo] at h'; exact I.opUser S op' h'
  · intro S op' h'
    simp only at h'
    by_cases hoo : Owner.user S = o
    · exact I.opLive S op (hoo ▸ h)
    · rw [ite_eq_right hoo] at h'; exact I.opLive S op' h'
  · intro c p x w hx
    rcases I.permOK c p x w hx with hg | ⟨op', ho', hpre, hpend⟩
    · exact Or.inl hg
    · right
      by_cases hoo : st.ownerOf (st.cr3 c) p = o
      · rw [hoo] at ho' hpend
        have hop : op' = op := by rw [h] at ho'; exact (Option.some.inj ho').symm
        rw [hop] at hpre hpend
        refine ⟨{ op with phase := .flushing (st.members o) }, ?_, hpre, ?_⟩
        · show (if st.ownerOf (st.cr3 c) p = o then _ else _) = _
          rw [ite_eq_left hoo]
        · show pendingWith st.cpuset (st.ownerOf (st.cr3 c) p) _ c
          rw [hoo, pendingWith_flushing _ _ _ _ _ rfl]
          unfold St.pending at hpend
          rw [pendingWith_written _ _ _ _ hw] at hpend
          exact hpend
      · refine ⟨op', ?_, hpre, hpend⟩
        show (if st.ownerOf (st.cr3 c) p = o then _ else _) = _
        rw [ite_eq_right hoo]; exact ho'

theorem inv_ack (o : Owner Space) (op : Op Cpu) (r : Cpu → Prop) (c : Cpu)
    (h : st.ops o = some op) (hp : op.phase = .flushing r) (_hc : r c) :
    Inv { st with cache := fun c' p x w => st.cache c' p x w ∧ ¬ (c' = c ∧ op.touches p),
                  ops := fun o' => if o' = o
                    then some { op with phase := .flushing (fun c' => r c' ∧ c' ≠ c) }
                    else st.ops o' } := by
  refine { I with tlbOK := ?_, opKern := ?_, opUser := ?_, opLive := ?_, permOK := ?_, cacheR := ?_ }
  · intro c' p x hx
    obtain ⟨w, hx, hnt⟩ := hx
    rcases I.tlbOK c' p x ⟨w, hx⟩ with hw' | ⟨o', op', ho', hpre, hpend, hdet⟩
    · exact Or.inl hw'
    · right
      by_cases hoo : o' = o
      · rw [hoo] at ho' hpend hdet
        have hop : op' = op := by rw [h] at ho'; exact (Option.some.inj ho').symm
        rw [hop] at hpre hpend
        refine ⟨o, { op with phase := .flushing (fun c' => r c' ∧ c' ≠ c) }, ?_, hpre, ?_, hdet⟩
        · simp
        · simp only [St.pending] at hpend ⊢
          rw [pendingWith_flushing _ _ _ _ _ rfl]
          rw [pendingWith_flushing _ _ _ _ _ hp] at hpend
          refine ⟨hpend, ?_⟩
          intro hcc
          obtain ⟨q, hq, hpre⟩ := hpre
          exact hnt ⟨hcc, q, hq, Or.inl hpre⟩
      · refine ⟨o', op', ?_, hpre, hpend, hdet⟩
        simp only; rw [ite_eq_right hoo]; exact ho'
  · intro op' h'
    simp only at h'
    by_cases hoo : Owner.kern = o
    · rw [ite_eq_left hoo] at h'
      have hop : op' = { op with phase := .flushing (fun c' => r c' ∧ c' ≠ c) } :=
        (Option.some.inj h').symm
      rw [hop]
      exact I.opKern op (hoo ▸ h)
    · rw [ite_eq_right hoo] at h'; exact I.opKern op' h'
  · intro S op' h'
    simp only at h'
    by_cases hoo : Owner.user S = o
    · rw [ite_eq_left hoo] at h'
      have hop : op' = { op with phase := .flushing (fun c' => r c' ∧ c' ≠ c) } :=
        (Option.some.inj h').symm
      rw [hop]
      exact I.opUser S op (hoo ▸ h)
    · rw [ite_eq_right hoo] at h'; exact I.opUser S op' h'
  · intro S op' h'
    simp only at h'
    by_cases hoo : Owner.user S = o
    · exact I.opLive S op (hoo ▸ h)
    · rw [ite_eq_right hoo] at h'; exact I.opLive S op' h'
  · intro c' p x w hx
    obtain ⟨hx, hnt⟩ := hx
    rcases I.permOK c' p x w hx with hg | ⟨op', ho', hpre, hpend⟩
    · exact Or.inl hg
    · right
      by_cases hoo : st.ownerOf (st.cr3 c') p = o
      · rw [hoo] at ho' hpend
        have hop : op' = op := by rw [h] at ho'; exact (Option.some.inj ho').symm
        rw [hop] at hpre hpend
        refine ⟨{ op with phase := .flushing (fun c'' => r c'' ∧ c'' ≠ c) }, ?_, hpre, ?_⟩
        · show (if st.ownerOf (st.cr3 c') p = o then _ else _) = _
          rw [ite_eq_left hoo]
        · show pendingWith st.cpuset (st.ownerOf (st.cr3 c') p) _ c'
          rw [hoo, pendingWith_flushing _ _ _ _ _ rfl]
          unfold St.pending at hpend
          rw [pendingWith_flushing _ _ _ _ _ hp] at hpend
          refine ⟨hpend, ?_⟩
          intro hcc
          obtain ⟨q, hq, hpre'⟩ := hpre
          exact hnt ⟨hcc, q, hq, Or.inl hpre'⟩
      · refine ⟨op', ?_, hpre, hpend⟩
        show (if st.ownerOf (st.cr3 c') p = o then _ else _) = _
        rw [ite_eq_right hoo]; exact ho'
  · intro c' p x w hx
    exact I.cacheR c' p x w hx.1

theorem inv_done (o : Owner Space) (op : Op Cpu) (r : Cpu → Prop)
    (h : st.ops o = some op) (hp : op.phase = .flushing r) (hr : ∀ c, ¬ r c) :
    Inv { st with ops := fun o' => if o' = o then none else st.ops o',
                  status := fun y => if st.status y = .detached o then .free else st.status y,
                  mem := fun pg i => if st.status pg = .detached o then none else st.mem pg i } := by
  have hmem' : ∀ pg i y, (if st.status pg = .detached o then none else st.mem pg i) = some y →
      st.status pg ≠ .detached o ∧ st.mem pg i = some y := by
    intro pg i y hy
    by_cases hc : st.status pg = .detached o
    · rw [ite_eq_left hc] at hy; cases hy
    · rw [ite_eq_right hc] at hy; exact ⟨hc, hy⟩
  have hst_det : ∀ y, st.status y = .detached o →
      (if st.status y = .detached o then Status.free else st.status y) = .free :=
    fun y hy => ite_eq_left hy
  have hst_not : ∀ y, st.status y ≠ .detached o →
      (if st.status y = .detached o then Status.free else st.status y) = st.status y :=
    fun y hy => ite_eq_right hy
  have hreach_not : ∀ y, st.status y = .reachable → st.status y ≠ .detached o := by
    intro y hy h'; rw [hy] at h'; cases h'
  have hagree : ∀ pg i, st.status pg = .reachable →
      (if st.status pg = .detached o then none else st.mem pg i) = st.mem pg i :=
    fun pg i hpg => ite_eq_right (hreach_not pg hpg)
  refine {
    tlbOK := ?_, cacheR := I.cacheR, member := I.member, joinedOK := I.joinedOK, setLive := I.setLive,
    rootReach := ?_, krootReach := ?_, childReach := ?_, childDet := ?_, parentDet := ?_,
    freeNoParent := ?_, freeEmpty := ?_, uniqParent := ?_, rootNoParent := ?_,
    krootNoParent := ?_, rootInj := I.rootInj, rootNeKroot := I.rootNeKroot,
    opKern := ?_, opUser := ?_, opLive := ?_, permOK := ?_ }
  · intro c p x hx
    rcases I.tlbOK c p x hx with hw | ⟨o', op', ho', hpre, hpend, hdet⟩
    · left
      cases p with
      | nil => simp [St.walk] at hw
      | cons i r =>
        simp only [St.walk, St.base] at hw ⊢
        exact walkFrom_agree st.mem _ (fun y => st.status y = .reachable) I.childReach hagree
          _ _ _ (I.base_reach _ (I.cr3_live c) _) hw
    · right
      have hne : o' ≠ o := by
        intro hoo
        rw [hoo] at ho' hpend
        have hop : op' = op := by rw [h] at ho'; exact (Option.some.inj ho').symm
        rw [hop] at hpend
        simp only [St.pending] at hpend
        rw [pendingWith_flushing _ _ _ _ _ hp] at hpend
        exact hr c hpend
      refine ⟨o', op', ?_, hpre, hpend, ?_⟩
      · simp only; rw [ite_eq_right hne]; exact ho'
      · simp only
        have hxn : st.status x ≠ .detached o := by
          intro h'; rw [hdet] at h'; exact hne (Status.detached.inj h')
        rw [hst_not x hxn]; exact hdet
  · intro S hl; simp only; rw [hst_not _ (hreach_not _ (I.rootReach S hl))]; exact I.rootReach S hl
  · simp only; rw [hst_not _ (hreach_not _ I.krootReach)]; exact I.krootReach
  · intro P i y hP hy
    simp only at hP hy ⊢
    obtain ⟨hPn, hy⟩ := hmem' P i y hy
    rw [hst_not P hPn] at hP
    have := I.childReach P i y hP hy
    rw [hst_not y (hreach_not y this)]; exact this
  · intro P i y o' hP hy
    simp only at hP hy ⊢
    obtain ⟨hPn, hy⟩ := hmem' P i y hy
    rw [hst_not P hPn] at hP
    have := I.childDet P i y o' hP hy
    have hne : st.status y ≠ .detached o := by
      intro h'; rw [this] at h'; rw [Status.detached.inj h'] at hP; exact hPn hP
    rw [hst_not y hne]; exact this
  · intro P i y o' hy hdet
    simp only at hy hdet ⊢
    obtain ⟨hPn, hy⟩ := hmem' P i y hy
    have hyn : st.status y ≠ .detached o := by
      intro h'; rw [hst_det y h'] at hdet; cases hdet
    rw [hst_not y hyn] at hdet
    have := I.parentDet P i y o' hy hdet
    rw [hst_not P hPn]; exact this
  · intro y hy P i hm
    simp only at hy hm
    obtain ⟨hPn, hm⟩ := hmem' P i y hm
    by_cases hyd : st.status y = .detached o
    · exact hPn (I.parentDet P i y o hm hyd)
    · rw [hst_not y hyd] at hy
      exact I.freeNoParent y hy P i hm
  · intro y hy i
    simp only at hy ⊢
    by_cases hyd : st.status y = .detached o
    · rw [ite_eq_left hyd]
    · rw [ite_eq_right hyd]; rw [hst_not y hyd] at hy; exact I.freeEmpty y hy i
  · intro P1 i1 P2 i2 y h1 h2
    simp only at h1 h2
    exact I.uniqParent P1 i1 P2 i2 y (hmem' _ _ _ h1).2 (hmem' _ _ _ h2).2
  · intro S hl P i hm; simp only at hm; exact I.rootNoParent S hl P i (hmem' _ _ _ hm).2
  · intro P i hm; simp only at hm; exact I.krootNoParent P i (hmem' _ _ _ hm).2
  · intro op' h'
    simp only at h'
    by_cases hoo : Owner.kern = o
    · rw [ite_eq_left hoo] at h'; cases h'
    · rw [ite_eq_right hoo] at h'; exact I.opKern op' h'
  · intro S op' h'
    simp only at h'
    by_cases hoo : Owner.user S = o
    · rw [ite_eq_left hoo] at h'; cases h'
    · rw [ite_eq_right hoo] at h'; exact I.opUser S op' h'
  · intro S op' h'
    simp only at h'
    by_cases hoo : Owner.user S = o
    · rw [ite_eq_left hoo] at h'; cases h'
    · rw [ite_eq_right hoo] at h'; exact I.opLive S op' h'
  · intro c p y w hy
    rcases I.permOK c p y w hy with ⟨P1, j1, hm1, hle⟩ | ⟨op', ho', hpre, hpend⟩
    · by_cases hP1 : st.status P1 = .detached o
      · exfalso
        have hyd : st.status y = .detached o := I.childDet P1 j1 y o hP1 hm1
        rcases I.tlbOK c p y ⟨w, hy⟩ with hw | ⟨o'', op'', ho'', _, hpend'', hdet''⟩
        · rw [I.walk_reach _ (I.cr3_live c) _ _ hw] at hyd; cases hyd
        · have e : o'' = o := Status.detached.inj (hdet''.symm.trans hyd)
          rw [e] at ho'' hpend''
          have hop : op'' = op := by rw [h] at ho''; exact (Option.some.inj ho'').symm
          rw [hop] at hpend''
          simp only [St.pending] at hpend''
          rw [pendingWith_flushing _ _ _ _ _ hp] at hpend''
          exact hr c hpend''
      · left
        exact ⟨P1, j1, by simp only; rw [ite_eq_right hP1]; exact hm1, hle⟩
    · right
      have hne : st.ownerOf (st.cr3 c) p ≠ o := by
        intro hoo
        rw [hoo] at ho' hpend
        have hop : op' = op := by rw [h] at ho'; exact (Option.some.inj ho').symm
        rw [hop] at hpend
        simp only [St.pending] at hpend
        rw [pendingWith_flushing _ _ _ _ _ hp] at hpend
        exact hr c hpend
      refine ⟨op', ?_, hpre, hpend⟩
      show (if st.ownerOf (st.cr3 c) p = o then _ else _) = _
      rw [ite_eq_right hne]; exact ho'

theorem inv_create (S : Space) (x : Page) (hl : ¬ st.live S) (hx : st.status x = .free) :
    Inv { st with live := fun S' => S' = S ∨ st.live S',
                  root := fun S' => if S' = S then x else st.root S',
                  status := fun y => if y = x then .reachable else st.status y } := by
  have hst : ∀ y, y ≠ x → (if y = x then Status.reachable else st.status y) = st.status y :=
    fun y hy => ite_eq_right hy
  have hnotx : ∀ y s, st.status y = s → s ≠ .free → y ≠ x := by
    intro y s hs hne hyx; subst hyx; exact hne (hs ▸ hx)
  have hxcr : ∀ c, st.cr3 c ≠ S := fun c h => hl (h ▸ I.cr3_live c)
  have hroot' : ∀ S', S' ≠ S → (if S' = S then x else st.root S') = st.root S' :=
    fun S' h => ite_eq_right h
  -- a walk in an existing space is unchanged: its root is
  have hwalk : ∀ S' p, S' ≠ S →
      St.walk { st with live := fun S' => S' = S ∨ st.live S',
                        root := fun S' => if S' = S then x else st.root S',
                        status := fun y => if y = x then .reachable else st.status y } S' p =
      st.walk S' p := by
    intro S' p hne
    cases p <;> simp [St.walk, St.base, hroot' S' hne]
  refine {
    tlbOK := ?_, cacheR := I.cacheR, member := I.member, joinedOK := I.joinedOK, setLive := ?_,
    rootReach := ?_, krootReach := ?_, childReach := ?_, childDet := ?_, parentDet := ?_,
    freeNoParent := ?_, freeEmpty := ?_, uniqParent := I.uniqParent, rootNoParent := ?_,
    krootNoParent := I.krootNoParent, rootInj := ?_, rootNeKroot := ?_,
    opKern := I.opKern, opUser := I.opUser, opLive := ?_, permOK := I.permOK }
  · intro c p y hy
    rcases I.tlbOK c p y hy with hw | ⟨o, op, ho, hpre, hpend, hdet⟩
    · left; exact (hwalk _ p (hxcr c)).trans hw
    · right
      refine ⟨o, op, ho, hpre, hpend, ?_⟩
      simp only; rw [hst y (hnotx y _ hdet (by simp))]; exact hdet
  · intro S' c hc; exact Or.inr (I.setLive S' c hc)
  · intro S' hl'
    simp only
    by_cases h : S' = S
    · rw [ite_eq_left h]; simp
    · rw [ite_eq_right h]
      rcases hl' with h' | hl'
      · exact absurd h' h
      · rw [hst _ (hnotx _ _ (I.rootReach S' hl') (by simp))]; exact I.rootReach S' hl'
  · simp only; rw [hst _ (hnotx _ _ I.krootReach (by simp))]; exact I.krootReach
  · intro P i y hP hy
    simp only at hP hy ⊢
    by_cases hyx : y = x
    · rw [hyx]; simp
    · rw [hst y hyx]
      by_cases hPx : P = x
      · rw [hPx, I.freeEmpty x hx i] at hy; cases hy
      · rw [hst P hPx] at hP; exact I.childReach P i y hP hy
  · intro P i y o hP hy
    simp only at hP hy ⊢
    have hPx : P ≠ x := by intro h; subst h; simp at hP
    rw [hst P hPx] at hP
    have := I.childDet P i y o hP hy
    rw [hst y (hnotx y _ this (by simp))]; exact this
  · intro P i y o hy hdet
    simp only at hy hdet ⊢
    have hyx : y ≠ x := by intro h; subst h; simp at hdet
    rw [hst y hyx] at hdet
    have := I.parentDet P i y o hy hdet
    rw [hst P (hnotx P _ this (by simp))]; exact this
  · intro y hy P i hm
    simp only at hy hm
    have hyx : y ≠ x := by intro h; subst h; simp at hy
    rw [hst y hyx] at hy
    exact I.freeNoParent y hy P i hm
  · intro y hy i
    simp only at hy ⊢
    have hyx : y ≠ x := by intro h; subst h; simp at hy
    rw [hst y hyx] at hy
    exact I.freeEmpty y hy i
  · intro S' hl' P i
    simp only
    by_cases h : S' = S
    · rw [ite_eq_left h]; exact I.freeNoParent x hx P i
    · rw [ite_eq_right h]
      rcases hl' with h' | hl'
      · exact absurd h' h
      · exact I.rootNoParent S' hl' P i
  · intro S1 S2 h1 h2 he
    simp only at he
    by_cases e1 : S1 = S
    · by_cases e2 : S2 = S
      · rw [e1, e2]
      · rw [ite_eq_left e1, ite_eq_right e2] at he
        rcases h2 with h2 | h2
        · exact absurd h2 e2
        · rw [he, I.rootReach S2 h2] at hx; cases hx
    · rw [ite_eq_right e1] at he
      by_cases e2 : S2 = S
      · rw [ite_eq_left e2] at he
        rcases h1 with h1 | h1
        · exact absurd h1 e1
        · rw [← he, I.rootReach S1 h1] at hx; cases hx
      · rw [ite_eq_right e2] at he
        rcases h1 with h1 | h1
        · exact absurd h1 e1
        rcases h2 with h2 | h2
        · exact absurd h2 e2
        exact I.rootInj S1 S2 h1 h2 he
  · intro S' hl'
    simp only
    by_cases h : S' = S
    · rw [ite_eq_left h]; intro hk; rw [hk, I.krootReach] at hx; cases hx
    · rw [ite_eq_right h]
      rcases hl' with h' | hl'
      · exact absurd h' h
      · exact I.rootNeKroot S' hl'
  · intro S' op h; exact Or.inr (I.opLive S' op h)

theorem inv_destroy (S : Space) (hl : st.live S) (hc : ∀ c, ¬ st.cpuset S c)
    (ho : st.ops (.user S) = none) :
    Inv { st with live := fun S' => st.live S' ∧ S' ≠ S,
                  status := fun y => if inSub st.mem (st.root S) y then .free else st.status y,
                  mem := fun pg i => if inSub st.mem (st.root S) pg then none else st.mem pg i } := by
  generalize ht : st.root S = t
  have htr : st.status t = .reachable := ht ▸ I.rootReach S hl
  have htnp : ∀ P i, st.mem P i ≠ some t := fun P i => ht ▸ I.rootNoParent S hl P i
  have hsub_reach : ∀ y, inSub st.mem t y → st.status y = .reachable :=
    fun y ⟨r, hr⟩ => I.walkFrom_reach t r y htr hr
  /- The subtree is closed under parents: a page of it other than the
  root has its one parent in it, and the root has none. -/
  have hsub_parent : ∀ y z k, inSub st.mem t y → st.mem z k = some y → inSub st.mem t z := by
    intro y z k ⟨r, hr⟩ hz
    rcases List.eq_nil_or_concat r with hr0 | ⟨r', k', hr'⟩
    · subst hr0
      simp [walkFrom] at hr
      subst hr
      exact absurd hz (htnp z k)
    · subst hr'
      simp only [List.concat_eq_append] at hr
      rw [walkFrom_append] at hr
      cases hw : walkFrom st.mem t r' with
      | none => simp [hw] at hr
      | some z' =>
        simp [hw, walkFrom_single] at hr
        obtain ⟨h1, _⟩ := I.uniqParent z k z' k' y hz hr
        rw [h1]
        exact ⟨r', hw⟩
  have hclosed : ∀ P i x, ¬ inSub st.mem t P → st.mem P i = some x → ¬ inSub st.mem t x :=
    fun P i x hP hm hx => hP (hsub_parent x P i hx hm)
  have hnoParent_out : ∀ y, (∀ P i, st.mem P i ≠ some y) → inSub st.mem t y → y = t := by
    intro y hnp ⟨r, hr⟩
    cases r with
    | nil => simp [walkFrom] at hr; exact hr.symm
    | cons i r' =>
      obtain ⟨z, k, hz⟩ := walkFrom_cons_parent st.mem t i r' y hr
      exact absurd hz (hnp z k)
  have hroot_out : ∀ S', st.live S' → S' ≠ S → ¬ inSub st.mem t (st.root S') := by
    intro S' hl' hne hin
    have := hnoParent_out _ (I.rootNoParent S' hl') hin
    exact hne (I.rootInj S' S hl' hl (this.trans ht.symm))
  have hkroot_out : ¬ inSub st.mem t st.kroot := by
    intro hin
    have := hnoParent_out _ I.krootNoParent hin
    exact I.rootNeKroot S hl (ht.trans this.symm)
  /- No CPU has the space loaded, so no CPU's walks start in the subtree. -/
  have hbase_out : ∀ c i, ¬ inSub st.mem t (st.base (st.cr3 c) i) := by
    intro c i
    unfold St.base
    split
    · exact hkroot_out
    · refine hroot_out _ (I.cr3_live c) ?_
      intro h; exact hc c (h ▸ I.member c)
  have hmem' : ∀ pg i y, (if inSub st.mem t pg then none else st.mem pg i) = some y →
      ¬ inSub st.mem t pg ∧ st.mem pg i = some y := by
    intro pg i y hy
    by_cases hin : inSub st.mem t pg
    · rw [ite_eq_left hin] at hy; cases hy
    · rw [ite_eq_right hin] at hy; exact ⟨hin, hy⟩
  have hst_out : ∀ y, ¬ inSub st.mem t y →
      (if inSub st.mem t y then Status.free else st.status y) = st.status y :=
    fun y hy => ite_eq_right hy
  have hdet_out : ∀ y o', st.status y = .detached o' → ¬ inSub st.mem t y := by
    intro y o' hy hin; rw [hsub_reach y hin] at hy; cases hy
  have hagree : ∀ pg i, ¬ inSub st.mem t pg →
      (if inSub st.mem t pg then none else st.mem pg i) = st.mem pg i :=
    fun pg i h => ite_eq_right h
  refine {
    tlbOK := ?_, cacheR := I.cacheR, member := I.member, joinedOK := I.joinedOK, setLive := ?_,
    rootReach := ?_, krootReach := ?_, childReach := ?_, childDet := ?_, parentDet := ?_,
    freeNoParent := ?_, freeEmpty := ?_, uniqParent := ?_, rootNoParent := ?_,
    krootNoParent := ?_, rootInj := ?_, rootNeKroot := ?_,
    opKern := I.opKern, opUser := I.opUser, opLive := ?_, permOK := ?_ }
  · intro c p x hx
    rcases I.tlbOK c p x hx with hw | ⟨o', op', ho', hpre, hpend, hdet⟩
    · left
      cases p with
      | nil => simp [St.walk] at hw
      | cons i r =>
        simp only [St.walk, St.base] at hw ⊢
        exact walkFrom_agree st.mem _ (fun y => ¬ inSub st.mem t y) hclosed hagree
          _ _ _ (hbase_out c i) hw
    · right
      refine ⟨o', op', ho', hpre, hpend, ?_⟩
      simp only; rw [hst_out x (hdet_out x o' hdet)]; exact hdet
  · intro S' c hc'; exact ⟨I.setLive S' c hc', fun h => hc c (h ▸ hc')⟩
  · intro S' ⟨hl', hne⟩; simp only; rw [hst_out _ (hroot_out S' hl' hne)]; exact I.rootReach S' hl'
  · simp only; rw [hst_out _ hkroot_out]; exact I.krootReach
  · intro P i y hP hy
    simp only at hP hy ⊢
    obtain ⟨hPo, hy⟩ := hmem' P i y hy
    rw [hst_out P hPo] at hP
    rw [hst_out y (hclosed P i y hPo hy)]
    exact I.childReach P i y hP hy
  · intro P i y o' hP hy
    simp only at hP hy ⊢
    obtain ⟨hPo, hy⟩ := hmem' P i y hy
    rw [hst_out P hPo] at hP
    rw [hst_out y (hclosed P i y hPo hy)]
    exact I.childDet P i y o' hP hy
  · intro P i y o' hy hdet
    simp only at hy hdet ⊢
    obtain ⟨hPo, hy⟩ := hmem' P i y hy
    rw [hst_out y (hclosed P i y hPo hy)] at hdet
    rw [hst_out P hPo]
    exact I.parentDet P i y o' hy hdet
  · intro y hy P i hm
    simp only at hy hm
    obtain ⟨hPo, hm⟩ := hmem' P i y hm
    rw [hst_out y (hclosed P i y hPo hm)] at hy
    exact I.freeNoParent y hy P i hm
  · intro y hy i
    simp only at hy ⊢
    by_cases hin : inSub st.mem t y
    · rw [ite_eq_left hin]
    · rw [ite_eq_right hin]; rw [hst_out y hin] at hy; exact I.freeEmpty y hy i
  · intro P1 i1 P2 i2 y h1 h2
    simp only at h1 h2
    exact I.uniqParent P1 i1 P2 i2 y (hmem' _ _ _ h1).2 (hmem' _ _ _ h2).2
  · intro S' hl' P i hm; simp only at hm; exact I.rootNoParent S' hl'.1 P i (hmem' _ _ _ hm).2
  · intro P i hm; simp only at hm; exact I.krootNoParent P i (hmem' _ _ _ hm).2
  · intro S1 S2 h1 h2 he; exact I.rootInj S1 S2 h1.1 h2.1 he
  · intro S' hl'; exact I.rootNeKroot S' hl'.1
  · intro S' op h
    refine ⟨I.opLive S' op h, ?_⟩
    intro e; rw [e, ho] at h; cases h
  · intro c p y w hy
    rcases I.permOK c p y w hy with ⟨P1, j1, hm1, hle⟩ | hs
    · left
      have hP1 : ¬ inSub st.mem t P1 := by
        intro hin
        have hyin : inSub st.mem t y := by
          obtain ⟨r, hr⟩ := hin
          exact ⟨r ++ [j1], by rw [walkFrom_append, hr]; simp [walkFrom_single, hm1]⟩
        rcases I.tlbOK c p y ⟨w, hy⟩ with hw | ⟨o', op', _, _, _, hdet⟩
        · cases p with
          | nil => simp [St.walk] at hw
          | cons i r =>
            simp only [St.walk] at hw
            exact walkFrom_closed st.mem (fun z => ¬ inSub st.mem t z) hclosed _ _ y
              (hbase_out c i) hw hyin
        · exact hdet_out y o' hdet hyin
      exact ⟨P1, j1, by simp only; rw [ite_eq_right hP1]; exact hm1, hle⟩
    · exact Or.inr hs

theorem inv_narrow (S : Space) (q : Path) (j : Nat) (P t : Page) (w' : Perm) (prev : List Path)
    (hP : st.parent S q j = some P) (he : st.mem P j = some t)
    (_hle : Perm.le w' (st.perm P j))
    (ho : (st.ops (st.ownerOf S (q ++ [j])) = none ∧ prev = []) ∨
          st.ops (st.ownerOf S (q ++ [j])) = some { paths := prev, phase := .written })
    (_htop : q = [] → j < st.split) (hl : st.live S) :
    Inv { st with
      perm := fun pg i => if pg = P ∧ i = j then w' else st.perm pg i,
      ops := fun o => if o = st.ownerOf S (q ++ [j])
                      then some { paths := prev ++ [q ++ [j]], phase := .written } else st.ops o } := by
  obtain ⟨o, ho_def⟩ : ∃ o, o = st.ownerOf S (q ++ [j]) := ⟨_, rfl⟩
  rw [← ho_def] at ho ⊢
  have hprev : ∀ op', st.ops o = some op' → op' = { paths := prev, phase := .written } := by
    intro op' h'
    rcases ho with ⟨h0, _⟩ | h0
    · rw [h0] at h'; cases h'
    · rw [h0] at h'; exact (Option.some.inj h').symm
  have hprev_kern : o = .kern → ∀ p ∈ prev, ∃ i r, p = i :: r ∧ st.split ≤ i := by
    intro hk p hp
    rcases ho with ⟨_, h0⟩ | h0
    · rw [h0] at hp; cases hp
    · exact I.opKern _ (hk ▸ h0) p hp
  have hprev_user : ∀ S', o = .user S' → ∀ p ∈ prev, ∃ i r, p = i :: r ∧ i < st.split := by
    intro S' hu p hp
    rcases ho with ⟨_, h0⟩ | h0
    · rw [h0] at hp; cases hp
    · exact I.opUser S' _ (hu ▸ h0) p hp
  have hPr : st.status P = .reachable := I.walkFrom_reach _ q P (I.base_reach S hl (hd q j)) hP
  have htr : st.status t = .reachable := I.childReach P j t hPr he
  have hops' : ∀ o' op',
      (if o' = o then some { paths := prev ++ [q ++ [j]], phase := .written } else st.ops o') = some op' →
      (o' = o ∧ op' = { paths := prev ++ [q ++ [j]], phase := .written }) ∨ (o' ≠ o ∧ st.ops o' = some op') := by
    intro o' op' h
    by_cases hc : o' = o
    · rw [ite_eq_left hc] at h; cases h; exact Or.inl ⟨hc, rfl⟩
    · rw [ite_eq_right hc] at h; exact Or.inr ⟨hc, h⟩
  refine { I with tlbOK := ?_, opKern := ?_, opUser := ?_, opLive := ?_, permOK := ?_ }
  · intro c p y hy
    rcases I.tlbOK c p y hy with hw | ⟨o', op', ho', hpre, hpend, hdet⟩
    · exact Or.inl hw
    · right
      by_cases hne : o' = o
      · subst hne
        have hop' := hprev op' ho'
        subst hop'
        refine ⟨o', { paths := prev ++ [q ++ [j]], phase := .written }, ?_, ?_, ?_, hdet⟩
        · simp
        · obtain ⟨q', hq', hpre'⟩ := hpre
          exact ⟨q', List.mem_append_left _ hq', hpre'⟩
        · simp only [St.pending] at hpend ⊢
          rw [pendingWith_written _ _ _ _ rfl]
          rw [pendingWith_written _ _ _ _ rfl] at hpend
          exact hpend
      · exact ⟨o', op', by simp only; rw [ite_eq_right hne]; exact ho', hpre, hpend, hdet⟩
  · intro op' h p hp
    simp only at h
    rcases hops' _ _ h with ⟨hk, hop⟩ | ⟨_, h⟩
    · rw [hop] at hp
      rcases List.mem_append.1 hp with hp | hp
      · exact hprev_kern hk.symm p hp
      · rw [List.mem_singleton.1 hp]
        obtain ⟨r, hr⟩ := append_single_cons q j
        refine ⟨hd q j, r, hr, ?_⟩
        refine Classical.byContradiction fun hlt => ?_
        rw [ho_def, st.ownerOf_append_user S q j hlt] at hk
        cases hk
    · exact I.opKern op' h p hp
  · intro S' op' h p hp
    simp only at h
    rcases hops' _ _ h with ⟨hk, hop⟩ | ⟨_, h⟩
    · rw [hop] at hp
      rcases List.mem_append.1 hp with hp | hp
      · exact hprev_user S' hk.symm p hp
      · rw [List.mem_singleton.1 hp]
        obtain ⟨r, hr⟩ := append_single_cons q j
        refine ⟨hd q j, r, hr, ?_⟩
        refine Classical.byContradiction fun hge => ?_
        rw [ho_def, st.ownerOf_append_kern S q j (Nat.not_lt.mp hge)] at hk
        cases hk
    · exact I.opUser S' op' h p hp
  · intro S' op' h
    simp only at h
    rcases hops' _ _ h with ⟨hk, _⟩ | ⟨_, h⟩
    · rw [st.ownerOf_user_inj S S' _ (hk.trans ho_def).symm]; exact hl
    · exact I.opLive S' op' h
  · intro c p y w hy
    rcases I.permOK c p y w hy with ⟨P1, j1, hm1, hle1⟩ | ⟨op', ho', hpre, hpend⟩
    · by_cases hc : P1 = P ∧ j1 = j
      · /- The narrowed entry: its page is `t`, and the pairs for it at
        this CPU's loaded tables are at the entry's own path. -/
        obtain ⟨hPe, hje⟩ := hc
        rw [hPe, hje, he] at hm1
        have hyt : y = t := (Option.some.inj hm1).symm
        subst hyt
        rcases I.tlbOK c p _ ⟨w, hy⟩ with hw | ⟨o'', op'', _, _, _, hdet⟩
        · obtain ⟨hp_eq, hown, hmem⟩ := I.entry_path S hl q j P _ hP he c p hw
          have hown' : st.ownerOf (st.cr3 c) p = o := hown.trans ho_def.symm
          have hmem' : st.members o c := ho_def ▸ hmem
          right
          refine ⟨{ paths := prev ++ [q ++ [j]], phase := .written }, ?_, ?_, ?_⟩
          · show (if st.ownerOf (st.cr3 c) p = o then _ else _) = _
            rw [ite_eq_left hown']
          · exact ⟨q ++ [j], by simp, by rw [hp_eq]; exact List.prefix_refl _⟩
          · show pendingWith st.cpuset (st.ownerOf (st.cr3 c) p) _ c
            rw [hown', pendingWith_written _ _ _ _ rfl]
            exact hmem'
        · exfalso; rw [htr] at hdet; cases hdet
      · left
        refine ⟨P1, j1, hm1, ?_⟩
        show Perm.le w (if P1 = P ∧ j1 = j then w' else st.perm P1 j1)
        rw [ite_eq_right hc]; exact hle1
    · right
      by_cases hne : st.ownerOf (st.cr3 c) p = o
      · have ho'' : st.ops o = some op' := hne ▸ ho'
        have hop' := hprev op' ho''
        subst hop'
        refine ⟨{ paths := prev ++ [q ++ [j]], phase := .written }, ?_, ?_, ?_⟩
        · show (if st.ownerOf (st.cr3 c) p = o then _ else _) = _
          rw [ite_eq_left hne]
        · obtain ⟨q', hq', hpre'⟩ := hpre
          exact ⟨q', List.mem_append_left _ hq', hpre'⟩
        · show pendingWith st.cpuset (st.ownerOf (st.cr3 c) p) _ c
          unfold St.pending at hpend
          rw [hne] at hpend ⊢
          rw [pendingWith_written _ _ _ _ rfl] at hpend ⊢
          exact hpend
      · refine ⟨op', ?_, hpre, hpend⟩
        show (if st.ownerOf (st.cr3 c) p = o then _ else _) = _
        rw [ite_eq_right hne]; exact ho'

theorem inv_widen (P t : Page) (j : Nat) (w' : Perm) (_he : st.mem P j = some t)
    (hle : Perm.le (st.perm P j) w') :
    Inv { st with perm := fun pg i => if pg = P ∧ i = j then w' else st.perm pg i } := by
  refine { I with permOK := ?_ }
  intro c p y w hy
  rcases I.permOK c p y w hy with ⟨P1, j1, hm1, hle1⟩ | hs
  · left
    refine ⟨P1, j1, hm1, ?_⟩
    show Perm.le w (if P1 = P ∧ j1 = j then w' else st.perm P1 j1)
    by_cases hc : P1 = P ∧ j1 = j
    · rw [ite_eq_left hc]
      obtain ⟨rfl, rfl⟩ := hc
      exact Perm.le_trans hle1 hle
    · rw [ite_eq_right hc]; exact hle1
  · exact Or.inr hs

end Preservation

/-! ## The theorems -/

theorem inv_step {st st' : St Page Space Cpu} (h : Step st st') (I : Inv st) : Inv st' := by
  cases h with
  | fill c p x w hd hw hr => exact inv_fill I c p x w hd hw hr
  | evict c p x w => exact inv_evict I c p x w
  | join c S' hj hl => exact inv_join I c S' hj hl
  | load c S' hj => exact inv_load I c S' hj
  | map S q j P x w hP he hx htop hl => exact inv_map I S q j P x w hP he hx htop hl
  | unmap S q j P t prev hP he ho htop hl => exact inv_unmap I S q j P t prev hP he ho htop hl
  | narrow S q j P t w' prev hP he hle ho htop hl =>
    exact inv_narrow I S q j P t w' prev hP he hle ho htop hl
  | widen P t j w' he hle => exact inv_widen I P t j w' he hle
  | snapshot o op h hw => exact inv_snapshot I o op h hw
  | ack o op r c h hp hc => exact inv_ack I o op r c h hp hc
  | done o op r h hp hr => exact inv_done I o op r h hp hr
  | create S x hl hx => exact inv_create I S x hl hx
  | destroy S hl hc ho => exact inv_destroy I S hl hc ho

theorem inv_reach {st st' : St Page Space Cpu} (h : Reach st st') (I : Inv st) : Inv st' := by
  induction h with
  | refl => exact I
  | step _ hs ih => exact inv_step hs ih

/-- A free page is in no CPU's TLB, at any path. -/
theorem free_uncached {st : St Page Space Cpu} (I : Inv st) (x : Page)
    (hx : st.status x = .free) (c : Cpu) (p : Path) : ¬ st.tlb c p x := by
  intro h
  rcases I.tlbOK c p x h with hw | ⟨_, _, _, _, _, hdet⟩
  · rw [I.walk_reach _ (I.cr3_live c) _ _ hw] at hx; cases hx
  · rw [hdet] at hx; cases hx

/-- An entry whose page is reachable is what the loaded tables say:
staleness is confined to detached pages. -/
theorem reachable_agrees {st : St Page Space Cpu} (I : Inv st) (c : Cpu) (p : Path) (x : Page)
    (h : st.tlb c p x) (hx : st.status x = .reachable) : st.walk (st.cr3 c) p = some x := by
  rcases I.tlbOK c p x h with hw | ⟨_, _, _, _, _, hdet⟩
  · exact hw
  · rw [hdet] at hx; cases hx

/-- A free page is the target of no table entry. -/
theorem free_unreferenced {st : St Page Space Cpu} (I : Inv st) (x : Page)
    (hx : st.status x = .free) (P : Page) (i : Nat) : st.mem P i ≠ some x :=
  I.freeNoParent x hx P i

/-- When an operation completes, every page it detached is free, and so
(by the two theorems above) reachable through no TLB entry on any CPU
and through no table entry. -/
theorem done_clean {st : St Page Space Cpu} (I : Inv st) (o : Owner Space) (op : Op Cpu)
    (r : Cpu → Prop) (h : st.ops o = some op) (hp : op.phase = .flushing r) (hr : ∀ c, ¬ r c)
    (y : Page) (hy : st.status y = .detached o) :
    let st' : St Page Space Cpu :=
      { st with ops := fun o' => if o' = o then none else st.ops o',
                status := fun y => if st.status y = .detached o then .free else st.status y,
                mem := fun pg i => if st.status pg = .detached o then none else st.mem pg i }
    st'.status y = .free ∧ (∀ c p, ¬ st'.tlb c p y) ∧ (∀ P i, st'.mem P i ≠ some y) := by
  intro st'
  have I' : Inv st' := inv_done I o op r h hp hr
  have hfree : st'.status y = .free := by
    show (if st.status y = .detached o then Status.free else st.status y) = .free
    rw [ite_eq_left hy]
  exact ⟨hfree, fun c p => free_uncached I' y hfree c p, fun P i => I'.freeNoParent y hfree P i⟩

/-- When a space is unmade, every page of its subtree (its root, its
tables, its frames) is free, and so in no TLB on any CPU and in no
table, with no flush having been done: an empty set is enough. -/
theorem destroy_clean {st : St Page Space Cpu} (I : Inv st) (S : Space) (hl : st.live S)
    (hc : ∀ c, ¬ st.cpuset S c) (ho : st.ops (.user S) = none)
    (y : Page) (hy : inSub st.mem (st.root S) y) :
    let st' : St Page Space Cpu :=
      { st with live := fun S' => st.live S' ∧ S' ≠ S,
                status := fun y => if inSub st.mem (st.root S) y then .free else st.status y,
                mem := fun pg i => if inSub st.mem (st.root S) pg then none else st.mem pg i }
    st'.status y = .free ∧ (∀ c p, ¬ st'.tlb c p y) ∧ (∀ P i, st'.mem P i ≠ some y) := by
  intro st'
  have I' : Inv st' := inv_destroy I S hl hc ho
  have hfree : st'.status y = .free := by
    show (if inSub st.mem (st.root S) y then Status.free else st.status y) = .free
    rw [ite_eq_left hy]
  exact ⟨hfree, fun c p => free_uncached I' y hfree c p, fun P i => I'.freeNoParent y hfree P i⟩

/-- When an operation completes, every pair a CPU holds at a path it
owns through that operation's owner is granted by the tables: no
operation of that owner is left to excuse a stale permission. -/
theorem done_perm_clean {st : St Page Space Cpu} (I : Inv st) (o : Owner Space) (op : Op Cpu)
    (r : Cpu → Prop) (h : st.ops o = some op) (hp : op.phase = .flushing r) (hr : ∀ c, ¬ r c)
    (c : Cpu) (p : Path) (hown : st.ownerOf (st.cr3 c) p = o) :
    let st' : St Page Space Cpu :=
      { st with ops := fun o' => if o' = o then none else st.ops o',
                status := fun y => if st.status y = .detached o then .free else st.status y,
                mem := fun pg i => if st.status pg = .detached o then none else st.mem pg i }
    ∀ x w, st'.cache c p x w → st'.grants x w := by
  intro st' x w hx
  have I' : Inv st' := inv_done I o op r h hp hr
  rcases I'.permOK c p x w hx with hg | ⟨op', ho', _, _⟩
  · exact hg
  · exfalso
    have e : st'.ownerOf (st'.cr3 c) p = o := hown
    rw [e] at ho'
    have : st'.ops o = none := ite_eq_left rfl
    rw [this] at ho'; cases ho'

/-- Narrowing, completed. The entry `(P, j)` maps `t` with `w'`, the
word the narrowing wrote, and its table is still reachable. When the
operation that carries the narrowing completes, the table still holds
that word, and no CPU that owns the entry's path through the operation's
owner holds a pair for `t` there with a permission the new word does not
allow, in particular none with the old permission. -/
theorem narrow_done_clean {st : St Page Space Cpu} (I : Inv st) (o : Owner Space) (op : Op Cpu)
    (r : Cpu → Prop) (h : st.ops o = some op) (hp : op.phase = .flushing r) (hr : ∀ c, ¬ r c)
    (P : Page) (j : Nat) (t : Page) (w' : Perm)
    (hPr : st.status P = .reachable) (he : st.mem P j = some t) (hw : st.perm P j = w')
    (c : Cpu) (p : Path) (hown : st.ownerOf (st.cr3 c) p = o) (wold : Perm) (hnew : ¬ Perm.le wold w') :
    let st' : St Page Space Cpu :=
      { st with ops := fun o' => if o' = o then none else st.ops o',
                status := fun y => if st.status y = .detached o then .free else st.status y,
                mem := fun pg i => if st.status pg = .detached o then none else st.mem pg i }
    st'.mem P j = some t ∧ st'.perm P j = w' ∧ ¬ st'.cache c p t wold := by
  intro st'
  have I' : Inv st' := inv_done I o op r h hp hr
  have hnd : st.status P ≠ .detached o := by rw [hPr]; intro h'; cases h'
  have hm : st'.mem P j = some t := by
    show (if st.status P = .detached o then none else st.mem P j) = some t
    rw [ite_eq_right hnd]; exact he
  refine ⟨hm, hw, fun hc => ?_⟩
  obtain ⟨P1, j1, hm1, hle⟩ := done_perm_clean I o op r h hp hr c p hown t wold hc
  obtain ⟨hP1, hj1⟩ := I'.uniqParent P1 j1 P j t hm1 hm
  subst hP1; subst hj1
  exact hnew (hw ▸ hle)

/-- Widening needs no flush: the step changes no cache and no operation,
the table holds the wider word, and the invariant holds. -/
theorem widen_noflush {st : St Page Space Cpu} (I : Inv st) (P t : Page) (j : Nat) (w' : Perm)
    (he : st.mem P j = some t) (hle : Perm.le (st.perm P j) w') :
    let st' : St Page Space Cpu :=
      { st with perm := fun pg i => if pg = P ∧ i = j then w' else st.perm pg i }
    Inv st' ∧ st'.cache = st.cache ∧ st'.ops = st.ops ∧ st'.mem P j = some t ∧ st'.perm P j = w' := by
  intro st'
  refine ⟨inv_widen I P t j w' he hle, rfl, rfl, he, ?_⟩
  show (if P = P ∧ j = j then w' else st.perm P j) = w'
  rw [ite_eq_left ⟨rfl, rfl⟩]

/-- info: 'VM.inv_reach' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms inv_reach

/-- info: 'VM.free_uncached' depends on axioms: [propext] -/
#guard_msgs in #print axioms free_uncached

/-- info: 'VM.done_clean' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms done_clean

/-- info: 'VM.destroy_clean' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms destroy_clean

/-- info: 'VM.narrow_done_clean' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms narrow_done_clean

/-- info: 'VM.widen_noflush' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms widen_noflush

end VM
