-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.TSO

/-!
# model/DRF.lean

Data-race freedom for x86-TSO: a theorem proved under the SC semantics
of `model/Sem.lean` transfers to `model/TSO.lean`'s machine for a
program whose plain loads and stores are all inside one lock's
critical section. This is the second bridge of "Memory model" in
`model/Sem.lean` and PLAN.md; the first, `ReachT_storeFree`, needs no
plain store at all.

## What is proved

`drf_tso`. Let `prot` name a set of words (every index of a name) and
`H` a set of pcs, with

* `Discipline prog H prot`, a per-pc condition on the program text:
  every access to a protected word, plain load, plain store or
  read-modify-write, is at a pc of `H`; every plain `store` in the
  program is to a protected word; `H` holds no `switch`; and every
  successor of a non-draining instruction at a pc of `H` is in `H`,
  so `H` is left only by a read-modify-write or a `fence`, which
  drain the store buffer; and
* `Exclusive prog H n`, the lock's mutual exclusion over `H` as an SC
  fact: in every SC-reachable state of `n` CPUs at most one is at a
  pc of `H`.

Then for every TSO-reachable state `T` of `n` CPUs:

1. `T.view`, the same CPUs and contexts with memory after every store
   buffer is drained, is SC-reachable. So an SC theorem about pcs,
   locals, contexts and memory transfers to `T.view` (`drf_tso_transfer`),
   and since `T.view.cpu = T.cpu` and `T.view.ctx = T.ctx`, a theorem
   about pcs and locals holds of `T` itself.
2. `T.view` agrees with `T` on every unprotected word
   (`drf_tso_agree`), and equals `T.toSC` when no buffer holds
   anything (`view_eq_toSC`). The protected words differ only by the
   pending stores of the one CPU in `H`.
3. Every buffer is empty at a CPU outside `H` and holds only stores to
   protected words (`BufOK`).

This is the strongest form the machine supports: the SC state is not
`T.toSC`, since the pending stores of the CPU in the section are not
in memory, and a CPU's own load of a protected word returns its
buffered store, which only the drained memory shows.

## How a client uses it

* State `H : Nat → Bool` (the pcs from the acquire's last instruction
  to the release's read-modify-write, inclusive of the release) and
  `prot : String → Bool`. Prove the discipline by `decide`:
  `Discipline.of_check (by rw [prog_eq]; decide)`.
* Discharge `Exclusive` from the module's own SC invariant by
  `Reach.inv`: mutual exclusion there is the statement that no two
  CPUs are at pcs of the critical section, which is `Exclusive` with
  `H` the critical section's pcs (the test below does this for a
  ticket lock).
* Conclude with `drf_tso_transfer` (or `drf_tso` and the SC
  invariant), as `readback_tso` does.

The test program (`Test`) is a ticket lock by fetch-adds around a plain
store and a plain load of the word `data`: mutual exclusion and "a CPU
in the section reads back its own store" are proved under SC in the
style of corelock.lean and carried to TSO; `tso_buffers` shows the
store really is buffered in a reachable TSO state.

## How the locked modules would apply it (not done here)

* vm/kva.lean and vm/space.lean: the plain words are `opframe`,
  `opn` and `next` (the `plain` set of kva_gen.lean and space_gen.lean).
  `H` is the pcs from the instruction after the adaptive lock's
  acquire (its successful `cas`) to the release's `xchg`, inclusive,
  across the whole of the map, the unmap run and the destroy; the
  adaptive lock's slow path, which sleeps, is outside `H`, and the
  `switch`es are there. `Exclusive` is the lock's mutual exclusion,
  which the lock's specification gives its clients (model/Refine.lean,
  concurrency/adaptive_spec.lean). Two things keep it from applying
  as it stands. The `pte` word is stored by a plain `store` in the
  program and read by the page walker, which reads memory, not
  `T.view`: in `prot` the theorem holds of the program but says
  nothing of what the walker sees, which is `T.g`, and the order of
  the entry's store against the shootdown's fence is the TSO form
  PLAN.md owes. And a chain link `next` that its frame's owner writes
  outside the lock would have to move inside it or be argued
  separately.
* concurrency/turnstile.lean: the FIFO words are plain under the chain
  lock, a core lock; `H` is the pcs between that lock's spin exit and
  its serve. With one chain lock instance this applies; the test
  program's chains are indexed, and then which lock guards a word
  depends on a local.

## What it does not cover

* One lock, one pc set. Several locks (a run queue per CPU, a chain
  lock per chain) need the pc discipline to say which lock a CPU
  holds, as a function of its locals, and `Exclusive` per lock. The
  buffer argument is unchanged (one buffer per location is nonempty)
  but the statement is not yet written.
* A plain store outside every section (a statistics counter), or a
  read of a protected word outside the section (an optimistic
  unlocked read), is excluded by the discipline; those are the
  per-module ports of PLAN.md's "Memory model".
* The release must be a read-modify-write or a fence. A release by a
  plain store (a `store` of 0 to a lock word) is a plain store to an
  unprotected word and fails `plain`.
* Only x86-TSO. The C11 orders the emitted code uses and the weaker
  architectures are not modelled; the plain assignments are plain C
  and a compiler may reorder them within the section, which does not
  matter to any other CPU by data-race freedom, but that is a C
  argument, not this one. An interrupt or preemption inside the
  section is outside the model's one-thread-per-CPU.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Model

/-! ## Store buffers, drained -/

theorem upd_self [DecidableEq α] (f : α → β) (a : α) : upd f a (f a) = f := by
  funext x; by_cases h : x = a <;> simp [upd_apply, h]

theorem Store.set_comm (g : Store) (n n' : String) (i i' v v' : Nat) (h : ¬(n = n' ∧ i = i')) :
    (g.set n i v).set n' i' v' = (g.set n' i' v').set n i v := by
  funext a b
  simp only [Store.set_def]
  by_cases h1 : a = n' ∧ b = i' <;> by_cases h2 : a = n ∧ b = i
  · exact absurd ⟨h2.1.symm.trans h1.1, h2.2.symm.trans h1.2⟩ h
  · simp [h1, h2]
    intro e1 e2; exact absurd ⟨h1.1.trans e1, h1.2.trans e2⟩ h2
  · simp [h1, h2]
    intro e1 e2; exact absurd ⟨e1, e2⟩ h
  · simp [h1, h2]

theorem bufDrain_cons (g : Store) (e : String × Nat × Nat) (t : Buf) :
    bufDrain g (e :: t) = bufDrain (g.set e.1 e.2.1 e.2.2) t := rfl

theorem bufDrain_snoc (g : Store) (b : Buf) (e : String × Nat × Nat) :
    bufDrain g (b ++ [e]) = (bufDrain g b).set e.1 e.2.1 e.2.2 := by
  simp [bufDrain, List.foldl_append]

theorem bufRead_eq_bufDrain (b : Buf) (g : Store) (name : String) (i : Nat) :
    bufRead b g name i = bufDrain g b name i := by
  induction b generalizing g with
  | nil => simp
  | cons e t ih =>
    rw [bufDrain_cons, ← ih]
    simp only [bufRead, List.reverse_cons, List.find?_append]
    cases hf : t.reverse.find? (fun e => decide (e.1 = name ∧ e.2.1 = i)) with
    | some x => simp [hf]
    | none =>
      by_cases he : e.1 = name ∧ e.2.1 = i
      · simp [hf, he, Store.set_def]
      · simp [hf, he, Store.set_def]
        intro h1 h2; exact absurd ⟨h1.symm, h2.symm⟩ he

theorem bufDrain_set (b : Buf) (g : Store) (n : String) (i v : Nat)
    (h : ∀ e ∈ b, ¬(e.1 = n ∧ e.2.1 = i)) :
    bufDrain (g.set n i v) b = (bufDrain g b).set n i v := by
  induction b generalizing g with
  | nil => rfl
  | cons e t ih =>
    rw [bufDrain_cons, bufDrain_cons, ← ih _ (fun e' he' => h e' (List.mem_cons_of_mem _ he'))]
    have := h e (List.mem_cons_self ..)
    rw [Store.set_comm g n e.1 i e.2.1 v e.2.2 (fun hh => this ⟨hh.1.symm, hh.2.symm⟩)]

theorem bufDrain_at (b : Buf) (g : Store) (n : String) (i : Nat)
    (h : ∀ e ∈ b, ¬(e.1 = n ∧ e.2.1 = i)) : bufDrain g b n i = g n i := by
  induction b generalizing g with
  | nil => rfl
  | cons e t ih =>
    rw [bufDrain_cons, ih _ (fun e' he' => h e' (List.mem_cons_of_mem _ he'))]
    have := h e (List.mem_cons_self ..)
    have h' : ¬(n = e.1 ∧ i = e.2.1) := fun hh => this ⟨hh.1.symm, hh.2.symm⟩
    simp [Store.set_def, h']

/-- Memory after every CPU's buffer has drained, in CPU order. -/
def drainAll (g : Store) (buf : Fin n → Buf) : Store :=
  (List.finRange n).foldl (fun g j => bufDrain g (buf j)) g

theorem foldl_drain_nil (l : List (Fin n)) (buf : Fin n → Buf) (hb : ∀ j ∈ l, buf j = [])
    (g : Store) : l.foldl (fun g j => bufDrain g (buf j)) g = g := by
  induction l generalizing g with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, hb a (List.mem_cons_self ..), bufDrain_nil]
    exact ih (fun j hj => hb j (List.mem_cons_of_mem _ hj)) g

theorem foldl_drain_single (l : List (Fin n)) (buf : Fin n → Buf) (h : Fin n) (hnd : l.Nodup)
    (hh : h ∈ l) (hb : ∀ j ∈ l, j ≠ h → buf j = []) (g : Store) :
    l.foldl (fun g j => bufDrain g (buf j)) g = bufDrain g (buf h) := by
  induction l generalizing g with
  | nil => cases hh
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    by_cases hah : a = h
    · subst hah
      rw [foldl_drain_nil t buf (fun j hj => hb j (List.mem_cons_of_mem _ hj)
        (fun hjh => hnd.1 (hjh ▸ hj)))]
    · have hba := hb a (List.mem_cons_self ..) hah
      have hht : h ∈ t := by
        rcases List.mem_cons.1 hh with e | e
        · exact absurd e.symm hah
        · exact e
      rw [hba, bufDrain_nil]
      exact ih hnd.2 hht (fun j hj => hb j (List.mem_cons_of_mem _ hj)) g

theorem foldl_drain_set (l : List (Fin n)) (buf : Fin n → Buf) (nm : String) (i v : Nat)
    (hb : ∀ j ∈ l, ∀ e ∈ buf j, ¬(e.1 = nm ∧ e.2.1 = i)) (g : Store) :
    l.foldl (fun g j => bufDrain g (buf j)) (g.set nm i v)
      = (l.foldl (fun g j => bufDrain g (buf j)) g).set nm i v := by
  induction l generalizing g with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [bufDrain_set _ _ _ _ _ (hb a (List.mem_cons_self ..))]
    exact ih (fun j hj => hb j (List.mem_cons_of_mem _ hj)) _

theorem foldl_drain_at (l : List (Fin n)) (buf : Fin n → Buf) (nm : String) (i : Nat)
    (hb : ∀ j ∈ l, ∀ e ∈ buf j, ¬(e.1 = nm ∧ e.2.1 = i)) (g : Store) :
    l.foldl (fun g j => bufDrain g (buf j)) g nm i = g nm i := by
  induction l generalizing g with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (fun j hj => hb j (List.mem_cons_of_mem _ hj)), bufDrain_at _ _ _ _ (hb a (List.mem_cons_self ..))]

theorem drainAll_nil (g : Store) (buf : Fin n → Buf) (hb : ∀ j, buf j = []) :
    drainAll g buf = g := foldl_drain_nil _ _ (fun j _ => hb j) g

theorem drainAll_single (g : Store) (buf : Fin n → Buf) (h : Fin n)
    (hb : ∀ j, j ≠ h → buf j = []) : drainAll g buf = bufDrain g (buf h) :=
  foldl_drain_single _ _ h (List.nodup_finRange n) (List.mem_finRange h) (fun j _ => hb j) g

theorem drainAll_set (g : Store) (buf : Fin n → Buf) (nm : String) (i v : Nat)
    (hb : ∀ j, ∀ e ∈ buf j, ¬(e.1 = nm ∧ e.2.1 = i)) :
    drainAll (g.set nm i v) buf = (drainAll g buf).set nm i v :=
  foldl_drain_set _ _ nm i v (fun j _ => hb j) g

theorem drainAll_at (g : Store) (buf : Fin n → Buf) (nm : String) (i : Nat)
    (hb : ∀ j, ∀ e ∈ buf j, ¬(e.1 = nm ∧ e.2.1 = i)) :
    drainAll g buf nm i = g nm i :=
  foldl_drain_at _ _ nm i (fun j _ => hb j) g

/-! ## The discipline -/

/-- The shared word an instruction reads or writes, if any. -/
def Instr.ref? : Instr → Option Ref
  | .load _ r | .store r _ | .fetchAdd _ r _ | .cas _ r _ _ | .xchg _ r _ => some r
  | _ => none

/-- Executing the instruction drains the CPU's store buffer under TSO:
the read-modify-writes and the fence. -/
def Instr.drains : Instr → Bool
  | .fetchAdd .. | .cas .. | .xchg .. | .fence => true
  | _ => false

/-- The pcs the instruction at `pc` can fall to (`switch` aside, which
goes wherever the saved context says). -/
def Instr.nextPcs : Instr → Nat → List Nat
  | .br _ t, pc => [pc + 1, t]
  | .jmp t, _ => [t]
  | _, pc => [pc + 1]

/-- A set of words `prot` (by name) accessed only while the CPU is at a
pc of `H`, the pcs between a lock's acquire and its release. -/
structure Discipline (prog : List Instr) (H : Nat → Prop) (prot : String → Prop) : Prop where
  /-- Every access to a protected word, load, store or read-modify-write,
  is at a pc of `H`. -/
  access : ∀ (pc : Nat) ins r, prog[pc]? = some ins → ins.ref? = some r → prot r.name → H pc
  /-- Every plain store is to a protected word. -/
  plain : ∀ (pc : Nat) r e, prog[pc]? = some (Instr.store r e) → prot r.name
  /-- No context switch inside `H`. -/
  noSwitch : ∀ (pc : Nat) a b, prog[pc]? = some (Instr.switch a b) → ¬ H pc
  /-- `H` is left only by an instruction that drains the buffer: the
  release's read-modify-write. -/
  exit : ∀ (pc : Nat) ins, prog[pc]? = some ins → H pc → ins.drains = false →
    ∀ pc' ∈ ins.nextPcs pc, H pc'

/-- The lock's mutual exclusion over `H`, in the SC semantics: at most
one CPU is at a pc of `H` in any reachable state. -/
def Exclusive (prog : List Instr) (H : Nat → Prop) (n : Nat) : Prop :=
  ∀ s : Sys n, Reach prog (init n) s → ∀ i j, i ≠ j → H (s.cpu i).pc → ¬ H (s.cpu j).pc

/-- The SC state a TSO state stands for: every buffer drained. -/
def SysT.view (s : SysT n) : Sys n := { g := drainAll s.g s.buf, cpu := s.cpu, ctx := s.ctx }

@[simp] theorem SysT.view_g (s : SysT n) : s.view.g = drainAll s.g s.buf := rfl
@[simp] theorem SysT.view_cpu (s : SysT n) : s.view.cpu = s.cpu := rfl
@[simp] theorem SysT.view_ctx (s : SysT n) : s.view.ctx = s.ctx := rfl

theorem execT_pc_mem (g : Store) (b : Buf) (c : Cpu) (v : Nat) (ins : Instr) :
    (execT g b c v ins).2.2.pc ∈ ins.nextPcs c.pc := by
  cases ins with
  | br cnd t => simp only [execT, Instr.nextPcs]; by_cases h : cnd.eval c = true <;> simp [h]
  | _ => simp [execT, Instr.nextPcs]

/-- Buffers are empty outside `H` and hold only protected words. -/
structure BufOK (H : Nat → Prop) (prot : String → Prop) (s : SysT n) : Prop where
  empty : ∀ j, ¬ H (s.cpu j).pc → s.buf j = []
  prot  : ∀ j e, e ∈ s.buf j → prot e.1

section step
variable {prog : List Instr} {H : Nat → Prop} {prot : String → Prop} {n : Nat}

theorem upd_buf_nil (T : SysT n) (i : Fin n) (h : T.buf i = []) : upd T.buf i [] = T.buf := by
  rw [← h]; exact upd_self _ _

/-- At a pc of `H` every other CPU's buffer is empty. -/
theorem others_empty {T : SysT n} {i : Fin n} (hb : BufOK H prot T)
    (hx : H (T.cpu i).pc → ∀ j, j ≠ i → ¬ H (T.cpu j).pc) (hH : H (T.cpu i).pc) :
    ∀ j, j ≠ i → T.buf j = [] := fun j hj => hb.empty j (hx hH j hj)

/-- What CPU `i` reads of a word its instruction accesses is what the
SC view holds there. -/
theorem read_agree (hd : Discipline prog H prot) {T : SysT n} {i : Fin n} (hb : BufOK H prot T)
    (hx : H (T.cpu i).pc → ∀ j, j ≠ i → ¬ H (T.cpu j).pc) {ins : Instr} {r : Ref}
    (hins : prog[(T.cpu i).pc]? = some ins) (hr : ins.ref? = some r) (k : Nat) :
    bufDrain T.g (T.buf i) r.name k = drainAll T.g T.buf r.name k := by
  by_cases hH : H (T.cpu i).pc
  · rw [drainAll_single _ _ i (others_empty hb hx hH)]
  · have hnp : ¬ prot r.name := fun hp => hH (hd.access _ ins r hins hr hp)
    rw [hb.empty i hH, bufDrain_nil, drainAll_at]
    intro j e he ⟨h1, _⟩
    exact hnp (h1 ▸ hb.prot j e he)

/-- A write by a draining instruction: the drained buffer with the word
updated is the view with the word updated. -/
theorem write_agree (hd : Discipline prog H prot) {T : SysT n} {i : Fin n} (hb : BufOK H prot T)
    (hx : H (T.cpu i).pc → ∀ j, j ≠ i → ¬ H (T.cpu j).pc) {ins : Instr} {r : Ref}
    (hins : prog[(T.cpu i).pc]? = some ins) (hr : ins.ref? = some r) (k val : Nat) :
    drainAll ((bufDrain T.g (T.buf i)).set r.name k val) (upd T.buf i [])
      = (drainAll T.g T.buf).set r.name k val := by
  by_cases hH : H (T.cpu i).pc
  · have h1 : ∀ j, upd T.buf i [] j = [] := fun j => by
      by_cases hj : j = i
      · simp [upd_apply, hj]
      · simp [upd_apply, hj, others_empty hb hx hH j hj]
    rw [drainAll_nil _ _ h1, drainAll_single _ _ i (others_empty hb hx hH)]
  · have hnp : ¬ prot r.name := fun hp => hH (hd.access _ ins r hins hr hp)
    rw [hb.empty i hH, bufDrain_nil, upd_buf_nil T i (hb.empty i hH), drainAll_set]
    intro j e he ⟨h1, _⟩
    exact hnp (h1 ▸ hb.prot j e he)

/-- A drain with no write: the view is unchanged. -/
theorem drain_agree {T : SysT n} {i : Fin n} (hb : BufOK H prot T)
    (hx : H (T.cpu i).pc → ∀ j, j ≠ i → ¬ H (T.cpu j).pc) :
    drainAll (bufDrain T.g (T.buf i)) (upd T.buf i []) = drainAll T.g T.buf := by
  by_cases hH : H (T.cpu i).pc
  · have h1 : ∀ j, upd T.buf i [] j = [] := fun j => by
      by_cases hj : j = i
      · simp [upd_apply, hj]
      · simp [upd_apply, hj, others_empty hb hx hH j hj]
    rw [drainAll_nil _ _ h1, drainAll_single _ _ i (others_empty hb hx hH)]
  · rw [hb.empty i hH, bufDrain_nil, upd_buf_nil T i (hb.empty i hH)]

theorem execT_buf_drains {g : Store} {b : Buf} {c : Cpu} {v : Nat} {ins : Instr}
    (h : ins.drains = true) : (execT g b c v ins).2.1 = [] := by
  cases ins <;> simp_all [Instr.drains, execT]

theorem execT_buf_keep {g : Store} {b : Buf} {c : Cpu} {v : Nat} {ins : Instr}
    (h : ins.drains = false) (hs : ins.isStore = false) : (execT g b c v ins).2.1 = b := by
  cases ins <;> simp_all [Instr.drains, Instr.isStore, execT]

theorem Instr.isStore_eq {ins : Instr} (h : ins.isStore = true) : ∃ r e, ins = Instr.store r e := by
  cases ins <;> simp_all [Instr.isStore]

/-- Any instruction but `switch` and `ctxinit` keeps the buffer
invariant: leaving `H` drains, and a store is to a protected word. -/
theorem bufOK_exec (hd : Discipline prog H prot) {T : SysT n} {i : Fin n} {v : Nat}
    (hb : BufOK H prot T) {ins : Instr} (hins : prog[(T.cpu i).pc]? = some ins) :
    BufOK H prot { T with g := (execT T.g (T.buf i) (T.cpu i) v ins).1,
                          buf := upd T.buf i (execT T.g (T.buf i) (T.cpu i) v ins).2.1,
                          cpu := upd T.cpu i (execT T.g (T.buf i) (T.cpu i) v ins).2.2 } := by
  have hpc := execT_pc_mem T.g (T.buf i) (T.cpu i) v ins
  constructor
  · intro j hj
    by_cases hji : j = i
    · subst hji
      simp only [upd_same] at hj ⊢
      by_cases hdr : ins.drains = true
      · rw [execT_buf_drains hdr]
      · have hd0 : ins.drains = false := by simpa using hdr
        by_cases hH : H (T.cpu j).pc
        · exact absurd (hd.exit _ ins hins hH hd0 _ hpc) hj
        · have hnst : ins.isStore = false := by
            cases hst : ins.isStore
            · rfl
            · obtain ⟨r, e, rfl⟩ := Instr.isStore_eq hst
              exact (hH (hd.access _ _ r hins rfl (hd.plain _ r e hins))).elim
          rw [execT_buf_keep hd0 hnst]; exact hb.empty j hH
    · simp only [upd_ne _ _ _ _ hji] at hj ⊢; exact hb.empty j hj
  · intro j e he
    by_cases hji : j = i
    · subst hji
      simp only [upd_same] at he
      by_cases hst : ins.isStore = true
      · obtain ⟨r, e', rfl⟩ := Instr.isStore_eq hst
        simp only [execT, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact hb.prot _ e he
        · exact hd.plain _ r e' hins
      · have hs0 : ins.isStore = false := by simpa using hst
        by_cases hdr : ins.drains = true
        · rw [execT_buf_drains hdr] at he; cases he
        · rw [execT_buf_keep (by simpa using hdr) hs0] at he
          exact hb.prot _ e he
    · simp only [upd_ne _ _ _ _ hji] at he; exact hb.prot j e he

theorem stepT_view (hd : Discipline prog H prot) (T : SysT n) (i : Fin n) (v : Nat)
    (hb : BufOK H prot T) (hx : H (T.cpu i).pc → ∀ j, j ≠ i → ¬ H (T.cpu j).pc) :
    (stepT prog T i v).view = step prog T.view i v ∧ BufOK H prot (stepT prog T i v) := by
  rcases hins : prog[(T.cpu i).pc]? with _ | ins
  · simp only [stepT, step, SysT.view_cpu, hins]; exact ⟨trivial, hb⟩
  · cases ins with
    | switch a b =>
      have hnH := hd.noSwitch _ a b hins
      refine ⟨?_, ?_⟩
      · simp [stepT, step, hins, SysT.view]
      · constructor
        · intro j hj
          by_cases hji : j = i
          · subst hji; simpa [stepT, hins] using hb.empty j hnH
          · simp only [stepT, hins, upd_ne _ _ _ _ hji] at hj ⊢
            exact hb.empty j hj
        · intro j e he; simp only [stepT, hins] at he; exact hb.prot j e he
    | ctxinit t p =>
      refine ⟨?_, ?_⟩
      · simp [stepT, step, hins, SysT.view]
      · constructor
        · intro j hj
          by_cases hji : j = i
          · subst hji
            have : ¬ H (T.cpu j).pc := fun hH =>
              hj (by simpa [stepT, hins] using hd.exit _ _ hins hH rfl _ (List.mem_singleton_self _))
            simpa [stepT, hins] using hb.empty j this
          · simp only [stepT, hins, upd_ne _ _ _ _ hji] at hj ⊢
            exact hb.empty j hj
        · intro j e he; simp only [stepT, hins] at he; exact hb.prot j e he
    | load x r =>
      refine ⟨?_, ?_⟩
      · simp [stepT, step, hins, execT, execInstr, SysT.view, upd_self, bufRead_eq_bufDrain,
          read_agree hd hb hx hins rfl]
      · simp only [stepT, hins]; exact bufOK_exec hd hb hins
    | store r e =>
      have hH : H (T.cpu i).pc := hd.access _ _ r hins rfl (hd.plain _ r e hins)
      have ho := others_empty hb hx hH
      refine ⟨?_, ?_⟩
      · simp [stepT, step, hins, execT, execInstr, SysT.view]
        rw [drainAll_single _ _ i (fun j hj => by simp [upd_ne _ _ _ _ hj, ho j hj]),
          drainAll_single _ _ i ho]
        simp [bufDrain_snoc]
      · simp only [stepT, hins]; exact bufOK_exec hd hb hins
    | fetchAdd x r e =>
      refine ⟨?_, ?_⟩
      · simp [stepT, step, hins, execT, execInstr, SysT.view, read_agree hd hb hx hins rfl,
          write_agree hd hb hx hins rfl]
      · simp only [stepT, hins]; exact bufOK_exec hd hb hins
    | xchg x r e =>
      refine ⟨?_, ?_⟩
      · simp [stepT, step, hins, execT, execInstr, SysT.view, read_agree hd hb hx hins rfl,
          write_agree hd hb hx hins rfl]
      · simp only [stepT, hins]; exact bufOK_exec hd hb hins
    | cas x r a b =>
      refine ⟨?_, ?_⟩
      · by_cases hc : drainAll T.g T.buf r.name (r.eval (T.cpu i)) = a.eval (T.cpu i)
        · simp [stepT, step, hins, execT, execInstr, SysT.view, read_agree hd hb hx hins rfl,
            write_agree hd hb hx hins rfl, hc]
        · simp [stepT, step, hins, execT, execInstr, SysT.view, read_agree hd hb hx hins rfl,
            drain_agree hb hx, hc]
      · simp only [stepT, hins]; exact bufOK_exec hd hb hins
    | fence =>
      refine ⟨?_, ?_⟩
      · simp [stepT, step, hins, execT, execInstr, SysT.view, drain_agree hb hx]
      · simp only [stepT, hins]; exact bufOK_exec hd hb hins
    | _ =>
      refine ⟨?_, ?_⟩
      · simp [stepT, step, hins, execT, execInstr, SysT.view, upd_self] <;> rfl
      · simp only [stepT, hins]; exact bufOK_exec hd hb hins

theorem flushT_view {T : SysT n} {i : Fin n} (hb : BufOK H prot T)
    (hx : H (T.cpu i).pc → ∀ j, j ≠ i → ¬ H (T.cpu j).pc) :
    (flushT T i).view = T.view ∧ BufOK H prot (flushT T i) := by
  cases hbi : T.buf i with
  | nil => rw [flushT_nil T i hbi]; exact ⟨rfl, hb⟩
  | cons e rest =>
    have hH : H (T.cpu i).pc := by
      by_cases hH : H (T.cpu i).pc
      · exact hH
      · have := hb.empty i hH; rw [hbi] at this; cases this
    have ho := others_empty hb hx hH
    simp only [flushT, hbi]
    refine ⟨?_, ?_, ?_⟩
    · simp only [SysT.view]
      congr 1
      rw [drainAll_single _ _ i (fun j hj => by simp [upd_ne _ _ _ _ hj, ho j hj]),
        drainAll_single _ _ i ho, hbi]
      simp [bufDrain_cons]
    · intro j hj
      by_cases hji : j = i
      · subst hji; exact absurd hH hj
      · simp only [upd_ne _ _ _ _ hji]; exact hb.empty j hj
    · intro j e' he'
      by_cases hji : j = i
      · subst hji
        simp only [upd_same] at he'
        exact hb.prot j e' (by rw [hbi]; exact List.mem_cons_of_mem _ he')
      · simp only [upd_ne _ _ _ _ hji] at he'; exact hb.prot j e' he'

end step

/-! ## The theorem -/

section main
variable {prog : List Instr} {H : Nat → Prop} {prot : String → Prop} {n : Nat}

/-- **Data-race freedom for TSO.** Let `prot` be a set of words (by
name) and `H` a set of pcs such that
* `Discipline`: every access to a protected word is at a pc of `H`;
  every plain store is to a protected word; `H` has no context switch
  and is left only by an instruction that drains the store buffer (a
  read-modify-write or a fence); and
* `Exclusive`: in the SC semantics at most one CPU is at a pc of `H`
  in any reachable state (the lock's mutual exclusion).
Then in every state reachable under x86-TSO,
* the SC state `T.view` -- the same CPUs (pcs and locals) and contexts,
  memory with every store buffer drained -- is SC-reachable, and
* every buffer is empty at a CPU outside `H` and holds only stores to
  protected words (so at most the one CPU in `H` has anything
  pending). -/
theorem drf_tso (hd : Discipline prog H prot) (hx : Exclusive prog H n) {T : SysT n}
    (h : ReachT prog (initT n) T) : Reach prog (init n) T.view ∧ BufOK H prot T := by
  induction h with
  | refl =>
    refine ⟨?_, ⟨fun _ _ => rfl, fun _ _ he => by cases he⟩⟩
    have : (initT n).view = init n := by
      simp only [SysT.view, initT, init]
      rw [drainAll_nil _ _ (fun _ => rfl)]
    rw [this]; exact Reach.refl
  | @exec T' i v _ ih =>
    obtain ⟨hr, hb⟩ := ih
    have hx' : H (T'.cpu i).pc → ∀ j, j ≠ i → ¬ H (T'.cpu j).pc :=
      fun hH j hj => hx _ hr i j (Ne.symm hj) hH
    obtain ⟨he, hb'⟩ := stepT_view hd T' i v hb hx'
    exact ⟨by rw [he]; exact Reach.next i v hr, hb'⟩
  | @flush T' i _ ih =>
    obtain ⟨hr, hb⟩ := ih
    have hx' : H (T'.cpu i).pc → ∀ j, j ≠ i → ¬ H (T'.cpu j).pc :=
      fun hH j hj => hx _ hr i j (Ne.symm hj) hH
    obtain ⟨he, hb'⟩ := flushT_view hb hx'
    exact ⟨by rw [he]; exact hr, hb'⟩

/-- A theorem proved of every SC-reachable state holds of the view of
every TSO-reachable one. -/
theorem drf_tso_transfer (hd : Discipline prog H prot) (hx : Exclusive prog H n)
    {Q : Sys n → Prop} (hq : ∀ s, Reach prog (init n) s → Q s)
    {T : SysT n} (h : ReachT prog (initT n) T) : Q T.view :=
  hq _ (drf_tso hd hx h).1

/-- The SC counterpart agrees with the TSO state on every CPU's pc and
locals, on the contexts, and on every unprotected word. Only the
protected words differ, by the pending stores of the one CPU in `H`. -/
theorem drf_tso_agree (hd : Discipline prog H prot) (hx : Exclusive prog H n)
    {T : SysT n} (h : ReachT prog (initT n) T) :
    ∃ S : Sys n, Reach prog (init n) S ∧ S.cpu = T.cpu ∧ S.ctx = T.ctx ∧
      ∀ x k, ¬ prot x → S.g x k = T.g x k := by
  obtain ⟨hr, hb⟩ := drf_tso hd hx h
  refine ⟨T.view, hr, rfl, rfl, fun x k hx' => ?_⟩
  simp only [SysT.view_g]
  apply drainAll_at
  intro j e he ⟨h1, _⟩
  exact hx' (h1 ▸ hb.prot j e he)

/-- With no store pending the view is the TSO state itself. -/
theorem view_eq_toSC {T : SysT n} (h : ∀ j, T.buf j = []) : T.view = T.toSC := by
  simp only [SysT.view, SysT.toSC]
  rw [drainAll_nil _ _ h]

end main

/-- info: 'Model.drf_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms drf_tso

/-! ## Checking the discipline

A module states `H` and `prot` as Boolean functions and proves the
discipline of its program by `decide` (or `rfl`) on `disciplineCheck`. -/

/-- The discipline, as a computation over the program's instructions. -/
def disciplineCheck (prog : List Instr) (H : Nat → Bool) (prot : String → Bool) : Bool :=
  (List.range prog.length).all fun pc =>
    match prog[pc]? with
    | none => true
    | some ins =>
      (match ins.ref? with | some r => !prot r.name || H pc | none => true) &&
      (match ins with | .store r _ => prot r.name | _ => true) &&
      (match ins with | .switch .. => !H pc | _ => true) &&
      (!H pc || ins.drains || (ins.nextPcs pc).all H)

theorem Discipline.of_check {prog : List Instr} {H : Nat → Bool} {prot : String → Bool}
    (h : disciplineCheck prog H prot = true) :
    Discipline prog (fun pc => H pc = true) (fun x => prot x = true) := by
  have key : ∀ (pc : Nat) ins, prog[pc]? = some ins →
      ((match ins.ref? with | some r => !prot r.name || H pc | none => true) &&
      (match ins with | .store r _ => prot r.name | _ => true) &&
      (match ins with | .switch .. => !H pc | _ => true) &&
      (!H pc || ins.drains || (ins.nextPcs pc).all H)) = true := by
    intro pc ins hins
    have hlt : pc < prog.length := (List.getElem?_eq_some_iff.1 hins).1
    have := List.all_eq_true.1 h pc (List.mem_range.2 hlt)
    simpa [hins] using this
  refine ⟨fun pc ins r hins hr hp => ?_, fun pc r e hins => ?_, fun pc a b hins hH => ?_,
    fun pc ins hins hH hdr pc' hpc' => ?_⟩
  · have := key pc ins hins
    simp [hr] at this
    simp [hp] at this
    simpa using this.1.1.1
  · have := key pc _ hins
    simp only [Bool.and_eq_true] at this
    simpa using this.1.1.2
  · have := key pc _ hins
    simp at this
    simp_all
  · have := key pc ins hins
    simp [hH, hdr] at this
    exact this.2 pc' hpc'

/-! ## Using it: a ticket lock around a plain word

Every CPU loops: take a ticket with a fetch-add, spin until `owner`
reaches it, store `cpu + 1` to the plain word `data`, load it back
into `r`, serve the next ticket with a fetch-add. The shape of
concurrency/corelock.lean's test with a plain word in the critical
section. The program has a plain store, so `ReachT_storeFree` does not
apply and TSO reaches states in which `data` is not yet in memory;
the discipline is that `data` is touched only at pcs 6 to 8, between
the acquire's spin exit and the release's fetch-add.

The SC theorems are proved in the style of corelock.lean: mutual
exclusion, and that a CPU in the section reads back its own store.
`drf_tso` carries both to TSO. -/

namespace Test

def acquire : Stmt :=
  .seq (.fetchAdd "t" (Ref.scalar "next") (.lit 1))
  (.seq (.load "cur" (Ref.scalar "owner"))
        (.«while» (.ne (.var "cur") (.var "t")) (.load "cur" (Ref.scalar "owner"))))

def crit : Stmt :=
  .seq (.store (Ref.scalar "data") (.add .cpu (.lit 1))) (.load "r" (Ref.scalar "data"))

def release : Stmt := .fetchAdd "_" (Ref.scalar "owner") (.lit 1)

def test : Stmt := .«while» .tt (.seq acquire (.seq crit release))

def prog : List Instr := compile test 0

theorem prog_eq : prog =
    [ .br .tt 10,                                         -- 0
      .fetchAdd "t" (Ref.scalar "next") (.lit 1),         -- 1
      .load "cur" (Ref.scalar "owner"),                   -- 2
      .br (.ne (.var "cur") (.var "t")) 6,                -- 3
      .load "cur" (Ref.scalar "owner"),                   -- 4
      .jmp 3,                                             -- 5
      .store (Ref.scalar "data") (.add .cpu (.lit 1)),    -- 6
      .load "r" (Ref.scalar "data"),                      -- 7
      .fetchAdd "_" (Ref.scalar "owner") (.lit 1),        -- 8
      .jmp 0 ] := by                                      -- 9
  decide

/-- The pcs between the spin's exit and the release inclusive. -/
def H (pc : Nat) : Bool := decide (6 ≤ pc ∧ pc ≤ 8)

/-- The plain word. -/
def prot (x : String) : Bool := decide (x = "data")

theorem discipline : Discipline prog (fun pc => H pc = true) (fun x => prot x = true) :=
  Discipline.of_check (by rw [prog_eq]; decide)

/-- The program has a plain store, so the all-RMW reduction is out. -/
theorem not_storeFree : storeFree prog = false := by rw [prog_eq]; decide

/-! ### The SC proofs -/

def holding (pc : Nat) : Prop := 2 ≤ pc ∧ pc ≤ 8
def freshCur (pc : Nat) : Prop := pc = 3 ∨ pc = 5
def inCrit (pc : Nat) : Prop := 6 ≤ pc ∧ pc ≤ 8

def InvCpu (owner next : Nat) (c : Cpu) : Prop :=
  (holding c.pc → owner ≤ c.l "t" ∧ c.l "t" < next) ∧
  (freshCur c.pc → c.l "cur" ≤ owner) ∧
  (inCrit c.pc → c.l "t" = owner)

def Inv (s : Sys n) : Prop :=
  s.g "owner" 0 ≤ s.g "next" 0 ∧
  (∀ i, InvCpu (s.g "owner" 0) (s.g "next" 0) (s.cpu i)) ∧
  (∀ i j, i ≠ j → holding (s.cpu i).pc → holding (s.cpu j).pc →
     (s.cpu i).l "t" ≠ (s.cpu j).l "t")

theorem Inv.mutex {s : Sys n} (h : Inv s) (i j : Fin n) (hij : i ≠ j) :
    ¬ (inCrit (s.cpu i).pc ∧ inCrit (s.cpu j).pc) := by
  obtain ⟨-, h2, h3⟩ := h
  intro ⟨hi, hj⟩
  have hhi : holding (s.cpu i).pc := by unfold holding inCrit at *; omega
  have hhj : holding (s.cpu j).pc := by unfold holding inCrit at *; omega
  have := h3 i j hij hhi hhj
  have := (h2 i).2.2 hi
  have := (h2 j).2.2 hj
  omega

@[simp] theorem cur_ne_t : ("cur" = "t") = False := by decide
@[simp] theorem t_ne_cur : ("t" = "cur") = False := by decide
@[simp] theorem t_ne_us : ("t" = "_") = False := by decide
@[simp] theorem cur_ne_us : ("cur" = "_") = False := by decide
@[simp] theorem t_ne_r : ("t" = "r") = False := by decide
@[simp] theorem r_ne_t : ("r" = "t") = False := by decide
@[simp] theorem cur_ne_r : ("cur" = "r") = False := by decide
@[simp] theorem r_ne_cur : ("r" = "cur") = False := by decide
@[simp] theorem r_ne_us : ("r" = "_") = False := by decide
@[simp] theorem owner_ne_next : ("owner" = "next") = False := by decide
@[simp] theorem next_ne_owner : ("next" = "owner") = False := by decide
@[simp] theorem owner_ne_data : ("owner" = "data") = False := by decide
@[simp] theorem data_ne_owner : ("data" = "owner") = False := by decide
@[simp] theorem next_ne_data : ("next" = "data") = False := by decide
@[simp] theorem data_ne_next : ("data" = "next") = False := by decide

theorem inv_init (n : Nat) : Inv (init n) := by
  refine ⟨Nat.le_refl _, fun i => ?_, fun i j _ hi _ => ?_⟩
  · simp [InvCpu, init, holding, freshCur, inCrit]
  · simp [init, holding] at hi

theorem InvCpu.next_succ {c : Cpu} (h : InvCpu owner next c) :
    InvCpu owner (next + 1) c := by
  obtain ⟨hH, hF, hC⟩ := h
  refine ⟨fun hh => ?_, hF, hC⟩
  have := hH hh; omega

theorem InvCpu.owner_succ {c : Cpu} (h : InvCpu owner next c)
    (hne : holding c.pc → c.l "t" ≠ owner) :
    InvCpu (owner + 1) next c := by
  obtain ⟨hH, hF, hC⟩ := h
  refine ⟨fun hh => ?_, fun hf => ?_, fun hc => ?_⟩
  · have := hH hh; have := hne hh; omega
  · have := hF hf; omega
  · have hh : holding c.pc := by unfold holding inCrit at *; omega
    have := hC hc; have := hne hh; omega

/-- A step that changes CPU `k` to `c'` and memory to `g'`, leaving the
lock's two words alone. -/
theorem Inv.local {s : Sys n} (g' : Store) (k : Fin n) (c' : Cpu) (h : Inv s)
    (hg : g' "owner" 0 = s.g "owner" 0 ∧ g' "next" 0 = s.g "next" 0)
    (hk' : InvCpu (s.g "owner" 0) (s.g "next" 0) c')
    (hold : holding c'.pc → holding (s.cpu k).pc ∧ c'.l "t" = (s.cpu k).l "t") :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun i => ?_, fun i j hij hi hj => ?_⟩
  · show g' "owner" 0 ≤ g' "next" 0
    rw [hg.1, hg.2]; exact h1
  · show InvCpu (g' "owner" 0) (g' "next" 0) (upd s.cpu k c' i)
    rw [hg.1, hg.2]
    by_cases hik : i = k
    · subst hik; simpa [upd_apply] using hk'
    · simpa [upd_apply, hik] using h2 i
  · by_cases hik : i = k <;> by_cases hjk : j = k
    · exact absurd (hik.trans hjk.symm) hij
    · subst hik
      simp [upd_apply, hjk] at hi hj ⊢
      obtain ⟨hh, ht⟩ := hold hi
      rw [ht]; exact h3 _ j hij hh hj
    · subst hjk
      simp [upd_apply, hik] at hi hj ⊢
      obtain ⟨hh, ht⟩ := hold hj
      rw [ht]; exact h3 i _ hij hi hh
    · simp [upd_apply, hik, hjk] at hi hj ⊢
      exact h3 i j hij hi hj

theorem Inv.take {s : Sys n} (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 1) :
    Inv { s with g := s.g.set "next" 0 (s.g "next" 0 + 1),
                 cpu := upd s.cpu k { s.cpu k with pc := 2, l := upd (s.cpu k).l "t" (s.g "next" 0) } } := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun i => ?_, fun i j hij hi hj => ?_⟩
  · simp [upd_apply, Store.set_def]; omega
  · by_cases hik : i = k
    · subst hik
      simp [upd_apply, Store.set_def, InvCpu, holding, freshCur, inCrit]
      omega
    · simpa [upd_apply, Store.set_def, hik] using (h2 i).next_succ
  · by_cases hik : i = k <;> by_cases hjk : j = k
    · exact absurd (hik.trans hjk.symm) hij
    · subst hik
      simp [upd_apply, hjk] at hi hj ⊢
      have := ((h2 j).1 hj).2; omega
    · subst hjk
      simp [upd_apply, hik] at hi hj ⊢
      have := ((h2 i).1 hi).2; omega
    · simp [upd_apply, hik, hjk] at hi hj ⊢
      exact h3 i j hij hi hj

theorem Inv.serve {s : Sys n} (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 8) :
    Inv { s with g := s.g.set "owner" 0 (s.g "owner" 0 + 1),
                 cpu := upd s.cpu k { s.cpu k with pc := 9, l := upd (s.cpu k).l "_" (s.g "owner" 0) } } := by
  obtain ⟨h1, h2, h3⟩ := h
  have hkh : holding (s.cpu k).pc := by unfold holding; omega
  have hkc : (s.cpu k).l "t" = s.g "owner" 0 := (h2 k).2.2 (by unfold inCrit; omega)
  have hkn : (s.cpu k).l "t" < s.g "next" 0 := ((h2 k).1 hkh).2
  refine ⟨?_, fun i => ?_, fun i j hij hi hj => ?_⟩
  · simp [upd_apply, Store.set_def]; omega
  · by_cases hik : i = k
    · subst hik
      simp [upd_apply, Store.set_def, InvCpu, holding, freshCur, inCrit]
    · simp [upd_apply, Store.set_def, hik]
      apply (h2 i).owner_succ
      intro hh heq
      exact h3 i k hik hh hkh (heq.trans hkc.symm)
  · by_cases hik : i = k <;> by_cases hjk : j = k
    · exact absurd (hik.trans hjk.symm) hij
    · subst hik; simp [upd_apply, holding] at hi
    · subst hjk; simp [upd_apply, holding] at hj
    · simp [upd_apply, hik, hjk] at hi hj ⊢
      exact h3 i j hij hi hj

/-! ### The steps, pc by pc -/

section steps
variable {s : Sys n} {k : Fin n} {v : Nat}

theorem step0 (hp : (s.cpu k).pc = 0) :
    step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 1 } } := by
  simp [step, prog_eq, hp, execInstr, Cond.eval]
theorem step1 (hp : (s.cpu k).pc = 1) :
    step prog s k v = { s with g := s.g.set "next" 0 (s.g "next" 0 + 1), cpu := upd s.cpu k { s.cpu k with pc := 2, l := upd (s.cpu k).l "t" (s.g "next" 0) } } := by
  simp [step, prog_eq, hp, execInstr, Expr.eval, Ref.eval, Ref.scalar]
theorem step2 (hp : (s.cpu k).pc = 2) :
    step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 3, l := upd (s.cpu k).l "cur" (s.g "owner" 0) } } := by
  simp [step, prog_eq, hp, execInstr, Ref.eval, Ref.scalar]
theorem step3a (hp : (s.cpu k).pc = 3) (hc : (s.cpu k).l "cur" = (s.cpu k).l "t") :
    step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 6 } } := by
  simp [step, prog_eq, hp, execInstr, Cond.eval, Expr.eval, hc]
theorem step3b (hp : (s.cpu k).pc = 3) (hc : (s.cpu k).l "cur" ≠ (s.cpu k).l "t") :
    step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 4 } } := by
  simp [step, prog_eq, hp, execInstr, Cond.eval, Expr.eval, hc]
theorem step4 (hp : (s.cpu k).pc = 4) :
    step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 5, l := upd (s.cpu k).l "cur" (s.g "owner" 0) } } := by
  simp [step, prog_eq, hp, execInstr, Ref.eval, Ref.scalar]
theorem step5 (hp : (s.cpu k).pc = 5) :
    step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 3 } } := by
  simp [step, prog_eq, hp, execInstr]
theorem step6 (hp : (s.cpu k).pc = 6) :
    step prog s k v = { s with g := s.g.set "data" 0 ((s.cpu k).id + 1), cpu := upd s.cpu k { s.cpu k with pc := 7 } } := by
  simp [step, prog_eq, hp, execInstr, Expr.eval, Ref.eval, Ref.scalar]
theorem step7 (hp : (s.cpu k).pc = 7) :
    step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 8, l := upd (s.cpu k).l "r" (s.g "data" 0) } } := by
  simp [step, prog_eq, hp, execInstr, Ref.eval, Ref.scalar]
theorem step8 (hp : (s.cpu k).pc = 8) :
    step prog s k v = { s with g := s.g.set "owner" 0 (s.g "owner" 0 + 1), cpu := upd s.cpu k { s.cpu k with pc := 9, l := upd (s.cpu k).l "_" (s.g "owner" 0) } } := by
  simp [step, prog_eq, hp, execInstr, Expr.eval, Ref.eval, Ref.scalar]
theorem step9 (hp : (s.cpu k).pc = 9) :
    step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 0 } } := by
  simp [step, prog_eq, hp, execInstr]
theorem step_halt (hp : 10 ≤ (s.cpu k).pc) : step prog s k v = s := by
  have hnone : prog[(s.cpu k).pc]? = none := by
    rw [prog_eq]; apply List.getElem?_eq_none; simp; omega
  simp only [step, hnone]

theorem pc_cases (k : Fin n) (s : Sys n) :
    (s.cpu k).pc = 0 ∨ (s.cpu k).pc = 1 ∨ (s.cpu k).pc = 2 ∨ (s.cpu k).pc = 3 ∨
    (s.cpu k).pc = 4 ∨ (s.cpu k).pc = 5 ∨ (s.cpu k).pc = 6 ∨ (s.cpu k).pc = 7 ∨
    (s.cpu k).pc = 8 ∨ (s.cpu k).pc = 9 ∨ 10 ≤ (s.cpu k).pc := by omega

end steps

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  obtain ⟨hkH, hkF, hkC⟩ := h.2.1 k
  rcases pc_cases k s with hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp
  · rw [step0 hp]
    exact Inv.local s.g k _ h ⟨rfl, rfl⟩ (by simp [InvCpu, holding, freshCur, inCrit])
      (by simp [holding])
  · rw [step1 hp]; exact Inv.take k h hp
  · have hH := hkH (by unfold holding; omega)
    rw [step2 hp]
    refine Inv.local s.g k _ h ⟨rfl, rfl⟩ ?_ ?_
    · simp [InvCpu, holding, freshCur, inCrit, upd_apply]; omega
    · simp [holding, upd_apply] <;> omega
  · have hH := hkH (by unfold holding; omega)
    have hF := hkF (by unfold freshCur; omega)
    by_cases hc : (s.cpu k).l "cur" = (s.cpu k).l "t"
    · rw [step3a hp hc]
      refine Inv.local s.g k _ h ⟨rfl, rfl⟩ ?_ ?_
      · simp [InvCpu, holding, freshCur, inCrit]; omega
      · simp [holding] <;> omega
    · rw [step3b hp hc]
      refine Inv.local s.g k _ h ⟨rfl, rfl⟩ ?_ ?_
      · simp [InvCpu, holding, freshCur, inCrit]; omega
      · simp [holding] <;> omega
  · have hH := hkH (by unfold holding; omega)
    rw [step4 hp]
    refine Inv.local s.g k _ h ⟨rfl, rfl⟩ ?_ ?_
    · simp [InvCpu, holding, freshCur, inCrit, upd_apply]; omega
    · simp [holding, upd_apply] <;> omega
  · have hH := hkH (by unfold holding; omega)
    have hF := hkF (by unfold freshCur; omega)
    rw [step5 hp]
    refine Inv.local s.g k _ h ⟨rfl, rfl⟩ ?_ ?_
    · simp [InvCpu, holding, freshCur, inCrit]; omega
    · simp [holding] <;> omega
  · have hH := hkH (by unfold holding; omega)
    have hC := hkC (by unfold inCrit; omega)
    rw [step6 hp]
    refine Inv.local _ k _ h ⟨by simp [Store.set_def], by simp [Store.set_def]⟩ ?_ ?_
    · simp [InvCpu, holding, freshCur, inCrit]; omega
    · simp [holding] <;> omega
  · have hH := hkH (by unfold holding; omega)
    have hC := hkC (by unfold inCrit; omega)
    rw [step7 hp]
    refine Inv.local s.g k _ h ⟨rfl, rfl⟩ ?_ ?_
    · simp [InvCpu, holding, freshCur, inCrit, upd_apply]; omega
    · simp [holding, upd_apply] <;> omega
  · rw [step8 hp]; exact Inv.serve k h hp
  · rw [step9 hp]
    exact Inv.local s.g k _ h ⟨rfl, rfl⟩ (by simp [InvCpu, holding, freshCur, inCrit])
      (by simp [holding])
  · rw [step_halt hp]; exact h

/-- The data word: while a CPU is in the section after its store, `data`
holds what that CPU stored, and after its load `r` holds it. -/
def D (s : Sys n) : Prop := ∀ i : Fin n, (s.cpu i).id = i.val ∧
  (7 ≤ (s.cpu i).pc → (s.cpu i).pc ≤ 8 → s.g "data" 0 = i.val + 1) ∧
  ((s.cpu i).pc = 8 → (s.cpu i).l "r" = i.val + 1)

theorem D_init (n : Nat) : D (init n) := by
  intro i; simp [init]

theorem D.local {s : Sys n} (g' : Store) (k : Fin n) (c' : Cpu) (h : D s)
    (hg : ∀ i, i ≠ k → 7 ≤ (s.cpu i).pc → (s.cpu i).pc ≤ 8 → g' "data" 0 = s.g "data" 0)
    (hid : c'.id = (s.cpu k).id)
    (h7 : 7 ≤ c'.pc → c'.pc ≤ 8 → g' "data" 0 = k.val + 1)
    (h8 : c'.pc = 8 → c'.l "r" = k.val + 1) :
    D { s with g := g', cpu := upd s.cpu k c' } := by
  intro i
  by_cases hik : i = k
  · subst hik
    refine ⟨?_, ?_, ?_⟩
    · simp [upd_apply, hid, (h i).1]
    · simpa [upd_apply] using h7
    · simpa [upd_apply] using h8
  · obtain ⟨a, b, c⟩ := h i
    refine ⟨?_, ?_, ?_⟩
    · simpa [upd_apply, hik] using a
    · simp only [upd_ne _ _ _ _ hik]
      intro h1 h2
      show g' "data" 0 = _
      rw [hg i hik h1 h2]; exact b h1 h2
    · simpa [upd_apply, hik] using c

theorem D_step (s : Sys n) (k : Fin n) (v : Nat) (hI : Inv s) (h : D s) :
    D (step prog s k v) := by
  have hk := h k
  rcases pc_cases k s with hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp
  · rw [step0 hp]
    exact D.local s.g k _ h (fun _ _ _ _ => rfl) rfl (by simp) (by simp)
  · rw [step1 hp]
    exact D.local _ k _ h (fun _ _ _ _ => by simp [Store.set_def]) rfl (by simp) (by simp)
  · rw [step2 hp]
    exact D.local s.g k _ h (fun _ _ _ _ => rfl) rfl (by simp) (by simp)
  · by_cases hc : (s.cpu k).l "cur" = (s.cpu k).l "t"
    · rw [step3a hp hc]
      exact D.local s.g k _ h (fun _ _ _ _ => rfl) rfl (by simp) (by simp)
    · rw [step3b hp hc]
      exact D.local s.g k _ h (fun _ _ _ _ => rfl) rfl (by simp) (by simp)
  · rw [step4 hp]
    exact D.local s.g k _ h (fun _ _ _ _ => rfl) rfl (by simp) (by simp)
  · rw [step5 hp]
    exact D.local s.g k _ h (fun _ _ _ _ => rfl) rfl (by simp) (by simp)
  · rw [step6 hp]
    refine D.local _ k _ h (fun i hik h1 h2 => ?_) rfl (fun _ _ => ?_) (by simp)
    · exact absurd ⟨(by unfold inCrit; omega : inCrit (s.cpu k).pc),
        (by unfold inCrit; omega : inCrit (s.cpu i).pc)⟩ (hI.mutex k i (Ne.symm hik))
    · simp [Store.set_def, hk.1]
  · rw [step7 hp]
    refine D.local s.g k _ h (fun _ _ _ _ => rfl) rfl (fun _ _ => ?_) (fun _ => ?_)
    · exact hk.2.1 (by omega) (by omega)
    · simpa using hk.2.1 (by omega) (by omega)
  · rw [step8 hp]
    exact D.local _ k _ h (fun _ _ _ _ => by simp [Store.set_def]) rfl (by simp) (by simp)
  · rw [step9 hp]
    exact D.local s.g k _ h (fun _ _ _ _ => rfl) rfl (by simp) (by simp)
  · rw [step_halt hp]; exact h

theorem inv_reach {s : Sys n} (h : Reach prog (init n) s) : Inv s ∧ D s :=
  Reach.inv (P := fun s => Inv s ∧ D s) ⟨inv_init n, D_init n⟩
    (fun s k v hs => ⟨inv_step s k v hs.1, D_step s k v hs.1 hs.2⟩) h

/-- Under SC: no two CPUs in the section. -/
theorem mutual_exclusion {s : Sys n} (h : Reach prog (init n) s) (i j : Fin n) (hij : i ≠ j) :
    ¬ (inCrit (s.cpu i).pc ∧ inCrit (s.cpu j).pc) :=
  (inv_reach h).1.mutex i j hij

/-- The lock's mutual exclusion in the form `drf_tso` takes. -/
theorem exclusive (n : Nat) : Exclusive prog (fun pc => H pc = true) n := by
  intro s hs i j hij hi hj
  apply mutual_exclusion hs i j hij
  simp only [H, decide_eq_true_eq] at hi hj
  exact ⟨hi, hj⟩

/-! ### The same theorems under x86-TSO -/

/-- Mutual exclusion under TSO. -/
theorem mutual_exclusion_tso {T : SysT n} (h : ReachT prog (initT n) T) (i j : Fin n)
    (hij : i ≠ j) : ¬ (inCrit (T.cpu i).pc ∧ inCrit (T.cpu j).pc) :=
  mutual_exclusion (drf_tso discipline (exclusive n) h).1 i j hij

/-- A CPU that has loaded `data` back in the section holds the value it
stored, under TSO: the locals of a TSO state are those of its SC view. -/
theorem readback_tso {T : SysT n} (h : ReachT prog (initT n) T) (i : Fin n)
    (hp : (T.cpu i).pc = 8) : (T.cpu i).l "r" = i.val + 1 :=
  ((inv_reach (drf_tso discipline (exclusive n) h).1).2 i).2.2 hp

/-- The memory word, once the section's buffer drains, holds the value
the CPU in the section stored. (Not the TSO memory itself: the store may
still be in the buffer.) -/
theorem data_tso {T : SysT n} (h : ReachT prog (initT n) T) (i : Fin n)
    (h7 : 7 ≤ (T.cpu i).pc) (h8 : (T.cpu i).pc ≤ 8) :
    drainAll T.g T.buf "data" 0 = i.val + 1 :=
  ((inv_reach (drf_tso discipline (exclusive n) h).1).2 i).2.1 h7 h8

/-- The store is really buffered: a TSO-reachable state with one CPU
past its store, the store in its buffer and `data` still 0 in memory.
(So the SC state `drf_tso` supplies is not the TSO state itself.) -/
theorem tso_buffers : ∃ T : SysT 1, ReachT prog (initT 1) T ∧ T.buf 0 ≠ [] ∧
    T.g "data" 0 = 0 ∧ (T.cpu 0).pc = 7 :=
  ⟨_, ReachT.exec 0 0 (ReachT.exec 0 0 (ReachT.exec 0 0 (ReachT.exec 0 0
        (ReachT.exec 0 0 ReachT.refl)))), by decide, by decide, by decide⟩

/-- info: 'Model.Test.mutual_exclusion_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mutual_exclusion_tso

/-- info: 'Model.Test.readback_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms readback_tso

end Test

end Model
