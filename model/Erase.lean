-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.TSO

/-!
# model/Erase.lean

Plain stores nobody reads, erased: a fourth bridge from SC to x86-TSO
(PLAN.md, "Memory model", grain c23), beside `ReachT_storeFree` (no
plain store at all), model/DRF.lean (plain stores under a lock) and
model/Lag.lean (plain stores read through read-modify-writes). It is
for a program whose plain stores are all to words no instruction
reads: a result handed back through a pointer to the caller's own
word (sys_getcwd's `*len`, files/cwdcall.lean), which the program
that stores it never loads.

## The hypothesis

`deadStores W prog`, a check of the program's text, by `decide`: `W`
names a set of words (every index of a name); every plain `store` of
the program is to a word of `W`, and no `load`, `fetchAdd`, `cas` or
`xchg` names one. The last three are in the check with the load
because each returns the word's old value: "no instruction loads or
compare-and-swaps the word" is read as "no instruction but a plain
store names it".

## What is proved

`erase prog` is the program with each plain store a `label`: the
same pcs, no store (`erase_storeFree`, of any program). With `off W`
a state with the words of `W` read as zero:

* `ReachT_erase`: every state `prog` reaches under x86-TSO is, off
  `W`, a state `erase prog` reaches under SC, and its store buffers
  hold stores to `W` only (`BufW`).
* `Reach_erase_tso`: and every state `erase prog` reaches under SC is
  such a state, of a TSO run that ends with every buffer empty. So
  the two programs reach the same states off `W`, the one under
  x86-TSO and the other under SC; and under x86-TSO too, since
  `erase prog` has no store and `ReachT_storeFree` says its TSO
  states are its SC states (`ReachT_erase_iff`).
* `Reach_off`, `Reach_erase_sc`: the same of `prog` under SC, so
* `ReachT_dead`, the form a client uses, which is
  `drf_tso_agree`'s: for every state `T` that `prog` reaches under
  x86-TSO there is a state `S` it reaches under SC with `T`'s CPUs
  (pcs and locals), `T`'s contexts and `T`'s memory at every word
  not of `W`. So every SC theorem of `prog` about pcs, locals,
  contexts and words outside `W` holds of `T` as stated
  (`ReachT_dead_transfer`): `ReachT_storeFree`'s consequences, for a
  program whose only plain stores are of this kind.

## What differs from the store-free form

`ReachT_storeFree` gives `T.toSC` itself SC-reachable and every
buffer empty. Neither holds here, and the statement above is the
strongest of its shape that does. The buffers are not empty (`BufW`
is what is true of them). And the words of `W` in `T`'s memory are
not those of the SC state: with one CPU, after `d = 1; d = 2` and
one flush, memory has `d = 1` and the CPU is past both stores, which
no SC run shows; with two CPUs the flushes may land in the other
order than the stores were made. So `S` agrees with `T` off `W`
only, and an SC theorem that reads a word of `W` does not transfer
(nor should it: under x86-TSO it is false of memory).

The check is by name, as `prot` is in model/DRF.lean: a name some
instruction loads at one index and another stores at another is not
dead by it.

model/erase_sim.py tried the statement first: three thousand random
programs of two CPUs, their TSO and SC states by exhaustive search,
the three claims held on each; and with a load of the dead word
allowed the second fails at once.
-/

set_option warningAsError true

namespace Model

variable {n : Nat}

/-! ## The check and the erased program -/

/-- An instruction's part of the check: a plain store is to a word of
`W`, and nothing else names one. -/
def Instr.deadOK (W : String → Bool) : Instr → Bool
  | .store r _ => W r.name
  | .load _ r | .fetchAdd _ r _ | .cas _ r _ _ | .xchg _ r _ => !W r.name
  | _ => true

/-- Every plain store of the program is to a word of `W`, and no
other instruction names one. A module proves it of its program by
`decide`. -/
def deadStores (W : String → Bool) (prog : List Instr) : Bool := prog.all (Instr.deadOK W)

/-- A plain store made a `label`: one step to the next pc, nothing
written. -/
def Instr.erase : Instr → Instr
  | .store r _ => .label r.name
  | ins => ins

/-- The program with its plain stores erased. -/
def erase (prog : List Instr) : List Instr := prog.map Instr.erase

theorem erase_storeFree (prog : List Instr) : storeFree (erase prog) = true := by
  simp only [storeFree, erase, List.all_map, List.all_eq_true]
  intro ins _
  cases ins <;> rfl

theorem erase_get (prog : List Instr) (p : Nat) :
    (erase prog)[p]? = (prog[p]?).map Instr.erase := by
  simp [erase]

theorem Instr.erase_of_not_store {ins : Instr} (h : ins.isStore = false) : ins.erase = ins := by
  cases ins <;> simp_all [Instr.isStore, Instr.erase]

/-- Memory with the words of `W` read as zero. -/
def offW (W : String → Bool) (g : Store) : Store := fun x i => if W x = true then 0 else g x i

/-- A state off `W`. -/
def Sys.off (W : String → Bool) (s : Sys n) : Sys n := { s with g := offW W s.g }

/-- Every buffered store is to a word of `W`. -/
def BufW (W : String → Bool) (T : SysT n) : Prop := ∀ j e, e ∈ T.buf j → W e.1 = true

variable {W : String → Bool}

theorem offW_live {x : String} (h : W x = false) (g : Store) (i : Nat) : offW W g x i = g x i := by
  simp [offW, h]

theorem offW_set_dead {x : String} (h : W x = true) (g : Store) (i v : Nat) :
    offW W (g.set x i v) = offW W g := by
  funext y k
  by_cases hy : W y = true
  · simp [offW, hy]
  · have : y ≠ x := fun e => hy (e ▸ h)
    simp [offW, hy, this]

theorem offW_set_live {x : String} (h : W x = false) (g : Store) (i v : Nat) :
    offW W (g.set x i v) = (offW W g).set x i v := by
  funext y k
  by_cases hy : W y = true
  · have : y ≠ x := fun e => by rw [e, h] at hy; cases hy
    simp [offW, hy, this]
  · simp [offW, hy]

theorem offW_bufDrain {b : Buf} (hb : ∀ e ∈ b, W e.1 = true) (g : Store) :
    offW W (bufDrain g b) = offW W g := by
  induction b generalizing g with
  | nil => rfl
  | cons e b ih =>
    show offW W (bufDrain (g.set e.1 e.2.1 e.2.2) b) = offW W g
    rw [ih (fun e' he' => hb e' (List.mem_cons.2 (Or.inr he'))),
      offW_set_dead (hb e (List.mem_cons.2 (Or.inl rfl)))]

/-- A live word after the drain of a buffer of dead stores. -/
theorem drain_live {b : Buf} (hb : ∀ e ∈ b, W e.1 = true) {x : String} (h : W x = false)
    (g : Store) (i : Nat) : bufDrain g b x i = offW W g x i := by
  rw [← offW_live h (bufDrain g b), offW_bufDrain hb]

/-- A live word read over a buffer of dead stores. -/
theorem read_live {b : Buf} (hb : ∀ e ∈ b, W e.1 = true) {x : String} (h : W x = false)
    (g : Store) (i : Nat) : bufRead b g x i = offW W g x i := by
  have hn : b.reverse.find? (fun e => decide (e.1 = x ∧ e.2.1 = i)) = none := by
    rw [List.find?_eq_none]
    intro e he
    have := hb e (List.mem_reverse.1 he)
    simp only [decide_eq_true_eq, not_and]
    intro e1; rw [e1, h] at this; cases this
  simp only [bufRead, hn]
  exact (offW_live h g i).symm

/-! ## One instruction -/

/-- An instruction that is not a plain store, under TSO over a buffer
of dead stores, is the SC instruction on the memory off `W`. -/
theorem execT_dead {ins : Instr} (hd : ins.deadOK W = true) (hs : ins.isStore = false)
    (g : Store) {b : Buf} (c : Cpu) (v : Nat) (hb : ∀ e ∈ b, W e.1 = true) :
    offW W (execT g b c v ins).1 = (execInstr (offW W g) c v ins).1 ∧
    (execT g b c v ins).2.2 = (execInstr (offW W g) c v ins).2 ∧
    ∀ e ∈ (execT g b c v ins).2.1, W e.1 = true := by
  cases ins with
  | store r e => simp [Instr.isStore] at hs
  | load x r =>
    have hw : W r.name = false := by simpa [Instr.deadOK] using hd
    exact ⟨rfl, by simp only [execT, execInstr, read_live hb hw], hb⟩
  | fetchAdd x r e =>
    have hw : W r.name = false := by simpa [Instr.deadOK] using hd
    refine ⟨?_, ?_, by simp [execT]⟩
    · simp only [execT, execInstr]
      rw [offW_set_live hw, offW_bufDrain hb, drain_live hb hw]
    · simp only [execT, execInstr, drain_live hb hw]
  | cas x r a bb =>
    have hw : W r.name = false := by simpa [Instr.deadOK] using hd
    refine ⟨?_, ?_, by simp [execT]⟩
    · simp only [execT, execInstr, drain_live hb hw]
      split
      · rw [offW_set_live hw, offW_bufDrain hb]
      · rw [offW_bufDrain hb]
    · simp only [execT, execInstr, drain_live hb hw]
  | xchg x r e =>
    have hw : W r.name = false := by simpa [Instr.deadOK] using hd
    refine ⟨?_, ?_, by simp [execT]⟩
    · simp only [execT, execInstr]
      rw [offW_set_live hw, offW_bufDrain hb]
    · simp only [execT, execInstr, drain_live hb hw]
  | fence => exact ⟨by simp only [execT, execInstr]; exact offW_bufDrain hb g, rfl, by simp [execT]⟩
  | assign x e => exact ⟨rfl, rfl, hb⟩
  | choose x bd => exact ⟨rfl, rfl, hb⟩
  | br cd t => exact ⟨rfl, rfl, hb⟩
  | jmp t => exact ⟨rfl, rfl, hb⟩
  | label nm => exact ⟨rfl, rfl, hb⟩
  | prim nm => exact ⟨rfl, rfl, hb⟩
  | switch a bb => exact ⟨rfl, rfl, hb⟩
  | ctxinit t p => exact ⟨rfl, rfl, hb⟩

/-- The same of an SC instruction: off `W`, it is itself on the
memory off `W`. -/
theorem execInstr_dead {ins : Instr} (hd : ins.deadOK W = true) (hs : ins.isStore = false)
    (g : Store) (c : Cpu) (v : Nat) :
    offW W (execInstr g c v ins).1 = (execInstr (offW W g) c v ins).1 ∧
    (execInstr g c v ins).2 = (execInstr (offW W g) c v ins).2 := by
  have h := execT_dead hd hs g c v (b := []) (fun _ he => by cases he)
  rw [execT_nil hs] at h
  exact ⟨h.1, h.2.1⟩

/-! ## One step -/

theorem deadStores_get {prog : List Instr} (hd : deadStores W prog = true) {p : Nat} {ins : Instr}
    (h : prog[p]? = some ins) : ins.deadOK W = true :=
  List.all_eq_true.1 hd ins (List.mem_of_getElem? h)

/-- A TSO step of the program is, off `W`, the SC step of the erased
program; the buffers keep to `W`. -/
theorem stepT_off {prog : List Instr} (hd : deadStores W prog = true) (T : SysT n) (i : Fin n)
    (v : Nat) (hb : BufW W T) :
    (stepT prog T i v).toSC.off W = step (erase prog) (T.toSC.off W) i v ∧
    BufW W (stepT prog T i v) := by
  have hE := erase_get prog (T.cpu i).pc
  cases hins : prog[(T.cpu i).pc]? with
  | none =>
    rw [hins] at hE
    exact ⟨by simp [stepT, step, SysT.toSC, Sys.off, hins, hE], by simpa [stepT, hins] using hb⟩
  | some ins =>
    rw [hins] at hE
    have hok := deadStores_get hd hins
    cases ins with
    | switch a b =>
      exact ⟨by simp [stepT, step, SysT.toSC, Sys.off, hins, hE, Instr.erase],
        fun j e he => hb j e (by simpa [stepT, hins] using he)⟩
    | ctxinit t p =>
      exact ⟨by simp [stepT, step, SysT.toSC, Sys.off, hins, hE, Instr.erase],
        fun j e he => hb j e (by simpa [stepT, hins] using he)⟩
    | store r e =>
      have hw : W r.name = true := by simpa [Instr.deadOK] using hok
      refine ⟨by simp [stepT, step, SysT.toSC, Sys.off, hins, hE, Instr.erase, execT, execInstr], ?_⟩
      intro j e' he'
      by_cases hj : j = i
      · subst hj
        simp only [stepT, hins, execT, upd_same, List.mem_append, List.mem_singleton] at he'
        rcases he' with h | rfl
        · exact hb j e' h
        · exact hw
      · simp only [stepT, hins, execT, upd_ne _ _ _ _ hj] at he'
        exact hb j e' he'
    | _ =>
      all_goals
        obtain ⟨h1, h2, h3⟩ := execT_dead hok rfl T.g (T.cpu i) v (hb i)
        refine ⟨?_, ?_⟩
        · simp only [stepT, step, SysT.toSC, Sys.off, hins, hE, Option.map_some, Instr.erase]
          rw [h1, h2]
        · intro j e' he'
          by_cases hj : j = i
          · subst hj
            simp only [stepT, hins, upd_same] at he'
            exact h3 e' he'
          · simp only [stepT, hins, upd_ne _ _ _ _ hj] at he'
            exact hb j e' he'

/-- A flush changes nothing off `W`. -/
theorem flushT_off (T : SysT n) (i : Fin n) (hb : BufW W T) :
    (flushT T i).toSC.off W = T.toSC.off W ∧ BufW W (flushT T i) := by
  cases hbi : T.buf i with
  | nil => rw [flushT_nil T i hbi]; exact ⟨rfl, hb⟩
  | cons e rest =>
    have he : W e.1 = true := hb i e (by rw [hbi]; exact List.mem_cons.2 (Or.inl rfl))
    refine ⟨?_, ?_⟩
    · simp only [flushT, hbi, SysT.toSC, Sys.off, offW_set_dead he]
    · intro j e' he'
      by_cases hj : j = i
      · subst hj
        simp only [flushT, hbi, upd_same] at he'
        exact hb j e' (by rw [hbi]; exact List.mem_cons.2 (Or.inr he'))
      · simp only [flushT, hbi, upd_ne _ _ _ _ hj] at he'
        exact hb j e' he'

/-- An SC step of the program is, off `W`, the SC step of the erased
program. -/
theorem step_off {prog : List Instr} (hd : deadStores W prog = true) (s : Sys n) (i : Fin n)
    (v : Nat) : (step prog s i v).off W = step (erase prog) (s.off W) i v := by
  have hE := erase_get prog (s.cpu i).pc
  cases hins : prog[(s.cpu i).pc]? with
  | none => rw [hins] at hE; simp [step, Sys.off, hins, hE]
  | some ins =>
    rw [hins] at hE
    have hok := deadStores_get hd hins
    cases ins with
    | switch a b => simp [step, Sys.off, hins, hE, Instr.erase]
    | ctxinit t p => simp [step, Sys.off, hins, hE, Instr.erase]
    | store r e =>
      have hw : W r.name = true := by simpa [Instr.deadOK] using hok
      simp [step, Sys.off, hins, hE, Instr.erase, execInstr, offW_set_dead hw]
    | _ =>
      all_goals
        obtain ⟨h1, h2⟩ := execInstr_dead hok rfl s.g (s.cpu i) v
        simp only [step, Sys.off, hins, hE, Option.map_some, Instr.erase]
        rw [h1, h2]

/-! ## The theorems -/

theorem offW_zero : offW W (fun _ _ => 0) = fun _ _ => 0 := by
  funext x k; simp [offW]

theorem init_off : (initT n).toSC.off W = init n := by
  simp [initT, init, SysT.toSC, Sys.off, offW_zero]

theorem init_off_sc : (init n).off W = init n := by
  simp [init, Sys.off, offW_zero]

/-- **Every state the program reaches under x86-TSO is, off `W`, a
state the erased program reaches under SC**, and its buffers hold
stores to `W` only. -/
theorem ReachT_erase {prog : List Instr} (hd : deadStores W prog = true) {T : SysT n}
    (h : ReachT prog (initT n) T) : Reach (erase prog) (init n) (T.toSC.off W) ∧ BufW W T := by
  induction h with
  | refl => exact ⟨by rw [init_off]; exact Reach.refl, fun _ _ he => by cases he⟩
  | exec i v _ ih =>
    obtain ⟨hr, hb⟩ := ih
    obtain ⟨he, hb'⟩ := stepT_off hd _ i v hb
    exact ⟨by rw [he]; exact Reach.next i v hr, hb'⟩
  | flush i _ ih =>
    obtain ⟨hr, hb⟩ := ih
    obtain ⟨he, hb'⟩ := flushT_off _ i hb
    exact ⟨by rw [he]; exact hr, hb'⟩

/-- From empty buffers one instruction buffers at most one store. -/
theorem stepT_buf_nil (prog : List Instr) (T : SysT n) (i : Fin n) (v : Nat)
    (hb : ∀ j, T.buf j = []) :
    (∀ j, j ≠ i → (stepT prog T i v).buf j = []) ∧
    ((stepT prog T i v).buf i = [] ∨ ∃ e, (stepT prog T i v).buf i = [e]) := by
  cases hins : prog[(T.cpu i).pc]? with
  | none => simp [stepT, hins, hb]
  | some ins =>
    cases ins <;> simp [stepT, hins, hb, execT, upd_apply] <;> (intro j hj; simp [hj, hb])

/-- **And nothing else**: every state the erased program reaches
under SC is, off `W`, a state the program reaches under x86-TSO, by
a run that ends with every buffer empty. -/
theorem Reach_erase_tso {prog : List Instr} (hd : deadStores W prog = true) {s : Sys n}
    (h : Reach (erase prog) (init n) s) :
    ∃ T : SysT n, ReachT prog (initT n) T ∧ T.toSC.off W = s ∧ ∀ j, T.buf j = [] := by
  induction h with
  | refl => exact ⟨initT n, ReachT.refl, init_off, fun _ => rfl⟩
  | @next s0 i v _ ih =>
    obtain ⟨T, hr, he, hb⟩ := ih
    have hbw : BufW W T := fun j e h => by rw [hb j] at h; cases h
    obtain ⟨hst, hbw'⟩ := stepT_off hd T i v hbw
    obtain ⟨hoth, hi⟩ := stepT_buf_nil prog T i v hb
    refine ⟨flushT (stepT prog T i v) i, ReachT.flush i (ReachT.exec i v hr), ?_, ?_⟩
    · rw [(flushT_off _ i hbw').1, hst, he]
    · intro j
      by_cases hj : j = i
      · subst hj
        rcases hi with h0 | ⟨e, h1⟩
        · simp [flushT, h0]
        · simp [flushT, h1]
      · rcases hi with h0 | ⟨e, h1⟩
        · simpa [flushT, h0] using hoth j hj
        · simpa [flushT, h1, upd_ne _ _ _ _ hj] using hoth j hj

/-- The two programs reach the same states off `W`, both under
x86-TSO: the erased program's are its SC states with the buffers
empty (`ReachT_storeFree`). -/
theorem ReachT_erase_iff {prog : List Instr} (hd : deadStores W prog = true) (s : Sys n) :
    (∃ T : SysT n, ReachT prog (initT n) T ∧ T.toSC.off W = s) ↔
    (∃ T : SysT n, ReachT (erase prog) (initT n) T ∧ T.toSC = s) := by
  constructor
  · rintro ⟨T, hr, rfl⟩
    have hsc := (ReachT_erase hd hr).1
    clear hr
    generalize T.toSC.off W = s at hsc
    induction hsc with
    | refl => exact ⟨initT n, ReachT.refl, rfl⟩
    | @next s0 i v _ ih =>
      obtain ⟨T', hr', rfl⟩ := ih
      have hb := (ReachT_storeFree (erase_storeFree prog) hr').2
      exact ⟨_, ReachT.exec i v hr', (stepT_nil (erase_storeFree prog) T' i v hb).1⟩
  · rintro ⟨T, hr, rfl⟩
    obtain ⟨T', hr', he, _⟩ := Reach_erase_tso (W := W) hd (ReachT_storeFree (erase_storeFree prog) hr).1
    exact ⟨T', hr', he⟩

/-- Every state the program reaches under SC is, off `W`, a state
the erased program reaches. -/
theorem Reach_off {prog : List Instr} (hd : deadStores W prog = true) {s : Sys n}
    (h : Reach prog (init n) s) : Reach (erase prog) (init n) (s.off W) := by
  induction h with
  | refl => rw [init_off_sc]; exact Reach.refl
  | next i v _ ih => rw [step_off hd]; exact Reach.next i v ih

/-- And every state the erased program reaches is, off `W`, a state
the program reaches under SC. -/
theorem Reach_erase_sc {prog : List Instr} (hd : deadStores W prog = true) {s : Sys n}
    (h : Reach (erase prog) (init n) s) : ∃ S : Sys n, Reach prog (init n) S ∧ S.off W = s := by
  induction h with
  | refl => exact ⟨init n, Reach.refl, init_off_sc⟩
  | next i v _ ih =>
    obtain ⟨S, hr, rfl⟩ := ih
    exact ⟨step prog S i v, Reach.next i v hr, step_off hd S i v⟩

/-- **A program whose only plain stores are dead, under x86-TSO**:
for every state `T` it reaches there is a state `S` it reaches under
SC with `T`'s CPUs, `T`'s contexts and `T`'s memory at every word
not of `W`; and `T`'s buffers hold stores to `W` only. -/
theorem ReachT_dead {prog : List Instr} (hd : deadStores W prog = true) {T : SysT n}
    (h : ReachT prog (initT n) T) :
    ∃ S : Sys n, Reach prog (init n) S ∧ S.cpu = T.cpu ∧ S.ctx = T.ctx ∧
      (∀ x k, W x = false → S.g x k = T.g x k) ∧ BufW W T := by
  obtain ⟨hr, hb⟩ := ReachT_erase hd h
  obtain ⟨S, hS, he⟩ := Reach_erase_sc hd hr
  refine ⟨S, hS, congrArg Sys.cpu he, congrArg Sys.ctx he, fun x k hx => ?_, hb⟩
  have := congrFun (congrFun (congrArg Sys.g he) x) k
  simpa [Sys.off, SysT.toSC, offW, hx] using this

/-- A theorem of every SC-reachable state that reads the CPUs, the
contexts and the words outside `W` only holds of every TSO-reachable
one. -/
theorem ReachT_dead_transfer {prog : List Instr} (hd : deadStores W prog = true)
    {Q : Sys n → Prop} (hq : ∀ s, Reach prog (init n) s → Q s)
    (hQ : ∀ s s' : Sys n, s.cpu = s'.cpu → s.ctx = s'.ctx →
      (∀ x k, W x = false → s.g x k = s'.g x k) → Q s → Q s')
    {T : SysT n} (h : ReachT prog (initT n) T) : Q T.toSC := by
  obtain ⟨S, hS, hc, hx, hg, _⟩ := ReachT_dead hd h
  exact hQ S T.toSC hc hx hg (hq S hS)

/-! ## The statement, on a small program

Each CPU stores twice to the dead word `d`, then exchanges on `a`.
The check passes; one CPU, both stores made and one flushed, is a
TSO state whose memory no SC state has (`stale_not_sc`: the reason
the theorem is stated off `W`), and `ReachT_dead` gives its SC
state off `d`. -/
namespace EraseCheck

def prog : List Instr :=
  [ .store (Ref.scalar "d") (.lit 1),          -- 0
    .store (Ref.scalar "d") (.lit 2),          -- 1
    .xchg "x" (Ref.scalar "a") (.lit 1) ]      -- 2

def D (x : String) : Bool := x == "d"

theorem dead : deadStores D prog = true := by decide

theorem erased : erase prog =
    [ .label "d", .label "d", .xchg "x" (Ref.scalar "a") (.lit 1) ] := by decide

/-- Both stores made, the first flushed. -/
def stale : SysT 1 := flushT (stepT prog (stepT prog (initT 1) 0 0) 0 0) 0

theorem stale_reach : ReachT prog (initT 1) stale :=
  ReachT.flush 0 (ReachT.exec 0 0 (ReachT.exec 0 0 ReachT.refl))

theorem stale_is : (stale.cpu 0).pc = 2 ∧ stale.g "d" 0 = 1 ∧ stale.buf 0 = [("d", 0, 2)] := by
  decide

/-- Under SC a CPU past both stores has `d = 2` in memory. -/
def I (s : Sys 1) : Prop := (s.cpu 0).pc = 0 ∨ (s.cpu 0).pc = 1 ∨ (2 ≤ (s.cpu 0).pc ∧ s.g "d" 0 = 2)

theorem I_step (s : Sys 1) (k : Fin 1) (v : Nat) (h : I s) : I (step prog s k v) := by
  have hk : k = 0 := Fin.ext (by omega)
  subst hk
  rcases h with hp | hp | ⟨hp, hd⟩
  · simp [I, step, prog, hp, execInstr]
  · simp [I, step, prog, hp, execInstr, Ref.scalar, Ref.eval, Expr.eval]
  · by_cases h2 : (s.cpu 0).pc = 2
    · simp [I, step, prog, h2, execInstr, Ref.scalar, Ref.eval, hd]
    · have hn : prog[(s.cpu 0).pc]? = none := by
        rw [List.getElem?_eq_none]; simp only [prog, List.length_cons, List.length_nil]; omega
      simp only [step, hn]; exact Or.inr (Or.inr ⟨hp, hd⟩)

/-- The stale state's memory is no SC state's: `ReachT_storeFree`'s
conclusion is false here. -/
theorem stale_not_sc : ¬ Reach prog (init 1) stale.toSC := by
  intro h
  have hi : I stale.toSC := Reach.inv (Or.inl rfl) I_step h
  have ⟨h1, h2, _⟩ := stale_is
  rcases hi with hp | hp | ⟨_, hd⟩
  · rw [show (stale.toSC.cpu 0).pc = 2 from h1] at hp; cases hp
  · rw [show (stale.toSC.cpu 0).pc = 2 from h1] at hp; cases hp
  · rw [show stale.toSC.g "d" 0 = 1 from h2] at hd; cases hd

/-- Off `d` it is one. -/
theorem stale_dead : ∃ S : Sys 1, Reach prog (init 1) S ∧ S.cpu = stale.cpu ∧
    ∀ x k, x ≠ "d" → S.g x k = stale.g x k := by
  obtain ⟨S, hS, hc, _, hg, _⟩ := ReachT_dead dead stale_reach
  exact ⟨S, hS, hc, fun x k hx => hg x k (by simp [D, hx])⟩

end EraseCheck

/-- info: 'Model.ReachT_dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReachT_dead
/-- info: 'Model.ReachT_erase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReachT_erase
/-- info: 'Model.Reach_erase_tso' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reach_erase_tso
/-- info: 'Model.ReachT_erase_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReachT_erase_iff
/-- info: 'Model.EraseCheck.stale_not_sc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EraseCheck.stale_not_sc

end Model
