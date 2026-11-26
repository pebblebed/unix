-- Copyright 2026 Pebblebed Management Company, LLC.
import memory_management.page_alloc.frame_c
import model.DRF

/-!
# memory_management/page_alloc/frame_tso.lean

The frame allocator's program under x86-TSO (PLAN.md, "Memory model";
model/DRF.lean). frame.lean proves its theorems under the sequentially
consistent semantics; the free list's head, links, owners and count
are plain stores under the allocator's lock. This module applies the
data-race-freedom theorem to the concrete program `progC`, the one
the C has (the adaptive lock's real bodies inlined), so that what is
proved under SC of the program holds of every state the program
reaches under TSO, up to the store buffers.

The pc set `Hc` is the lock's section as the pc map `rmap.φ` of
frame.lean sees it: the concrete pcs that map to the abstract pcs 18
to 28 (the free, through its release) and 43 to 45 and 48 to 53 (the
alloc, through either release). The protected words are the four the
module stores plainly: `fhead`, `fnext`, `fowner` and `nfree`.

One access is outside the section, so the one-lock theorem `drf_tso`
does not apply and the footprint form `drf_tso_foot` does: the test's
birth of a thread's frame, an exchange on `fowner` of the frame
`cpu + 1` at pc 2, as boot marks a frame before it frees it. An
exchange drains the buffer, so it leaves nothing pending; what the
footprint must say is that no other CPU's buffer holds a store to
that word. So the footprint of a CPU in the section is every
protected word but the owner word of a frame whose CPU is not born
yet (`Pend`), and the SC invariant's `unborn` clause is what keeps a
store out of it: a CPU names (`touches`) no frame of an unborn CPU, so
the two owner stores of the section, each to the frame in `f`, are to
no such frame. The lock's mutual exclusion (`Inv.mutex`, through the
refinement) keeps two footprints, and a footprint and a section's
access, apart.

What is proved, for every TSO-reachable state `T` of any number of
CPUs (`frame_tso`, `frame_mutex_tso`, `frame_buffers_tso`,
`frames_tso`, `one_owner_tso`, `freed_once_tso`):

* `T.view`, the state with every store buffer drained, is reachable
  under SC, so every theorem of frame.lean about pcs, locals and
  memory transfers to it; the pcs and locals are `T`'s own.
* No two CPUs of `T` are at pcs of `Hc`; a CPU outside `Hc` has an
  empty buffer, so a CPU that has released the lock, or returned from
  `frame_alloc` with a frame, has nothing pending.
* `frames`, `one_owner` and `freed_once` hold of `T.view`: the free
  list is a chain without repeats whose members have owner 0, a frame
  with a nonzero owner is on no list and is held by exactly the CPU
  its owner names, and the count is the list's length outside the two
  windows.

What it does not cover.

* The frame's other words. `vnext`, the link the kernel virtual area
  threads a batch through (vm/kva.lean, `next`), is that module's,
  under its lock; a frame's contents are its owner's.
* The boot allocator populates the list before the other CPUs run
  (memory_management/boot_alloc.c, trusted): one CPU, nothing to
  race.
* One thread per CPU, no preemption inside a section, and the C
  compiler, as in model/DRF.lean.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace MemoryManagement.Frame
open Model

variable {n : Nat}

/-! ## The section, the words and the per-instruction check -/

/-- The section of `progC`: the pcs whose abstract image is between an
acquire's success and a release's exchange, in the free (abstract 18
to 28) and in the alloc (43 to 45, the empty list's release, and 48 to
53). -/
def Hc (pc : Nat) : Bool :=
  decide ((18 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 28) ∨ (43 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 45) ∨
          (48 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 53))

/-- The words the module stores plainly. -/
def protW (x : String) : Bool :=
  x == "fhead" || x == "fnext" || x == "fowner" || x == "nfree"

/-- The birth's reference: the owner word of the frame `cpu + 1`. -/
def birthRef : Ref := fownerOf (.add .cpu (.lit 1))

/-- The per-instruction discipline: an access to a protected word is
inside the section, or is the birth's exchange at pc 2, or, when it
names the owner word, names `f`'s inside the section; a plain store
is to a protected word inside the section; no `switch`; a section is
left only by a draining instruction; and a CPU past its birth does
not return to it. -/
def insCheck (pc : Nat) (ins : Instr) : Bool :=
  (match ins.ref? with
   | some r => !protW r.name ||
       (Hc pc && (r.name != "fowner" || r == fownerOf (.var "f"))) ||
       (pc == 2 && r == birthRef && ins.drains)
   | none => true) &&
  (match ins with | .store r _ => protW r.name && Hc pc | _ => true) &&
  (match ins with | .switch .. => false | _ => true) &&
  (!Hc pc || ins.drains || (ins.nextPcs pc).all Hc) &&
  (decide (pc ≤ 2) || (ins.nextPcs pc).all (fun p => decide (3 ≤ p)))

def footCheck : Bool :=
  (List.range progC.length).all fun pc =>
    match progC[pc]? with
    | none => true
    | some ins => insCheck pc ins

set_option maxRecDepth 100000 in
theorem foot_check : footCheck = true := by decide +kernel

theorem key (pc : Nat) (ins : Instr) (hins : progC[pc]? = some ins) : insCheck pc ins = true := by
  have hlt : pc < progC.length := (List.getElem?_eq_some_iff.1 hins).1
  have := List.all_eq_true.1 foot_check pc (List.mem_range.2 hlt)
  simpa [hins] using this

/-- An access to a protected word is in the section, where an owner
word is `f`'s, or is the birth's exchange. -/
theorem acc_where {pc : Nat} {ins : Instr} {r : Ref} (hins : progC[pc]? = some ins)
    (hrf : ins.ref? = some r) (hp : protW r.name = true) :
    (Hc pc = true ∧ (r.name = "fowner" → r = fownerOf (.var "f"))) ∨ (pc = 2 ∧ r = birthRef) := by
  have := key pc ins hins
  simp only [insCheck, hrf, hp, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at this
  rcases this.1.1.1.1 with ⟨hH, h⟩ | ⟨⟨h2, hb⟩, -⟩
  · exact Or.inl ⟨hH, fun hn => h.resolve_left (fun hne => hne hn)⟩
  · exact Or.inr ⟨h2, hb⟩

theorem store_prot {pc : Nat} {r : Ref} {e : Expr} (hins : progC[pc]? = some (Instr.store r e)) :
    protW r.name = true ∧ Hc pc = true := by
  have := key pc _ hins
  simp only [insCheck, Bool.and_eq_true] at this
  exact this.1.1.1.2

theorem no_switch {pc : Nat} {a b : Expr} (hins : progC[pc]? = some (Instr.switch a b)) : False := by
  have := key pc _ hins
  simp [insCheck] at this

theorem exit_ok {pc : Nat} {ins : Instr} (hins : progC[pc]? = some ins) (hH : Hc pc = true)
    (hdr : ins.drains = false) : ∀ pc' ∈ ins.nextPcs pc, Hc pc' = true := by
  have := key pc ins hins
  simp only [insCheck, Bool.and_eq_true, Bool.or_eq_true] at this
  rcases this.1.2 with (h | h) | h
  · simp [hH] at h
  · simp [hdr] at h
  · exact List.all_eq_true.1 h

/-- Past its birth a CPU stays past it. -/
theorem born_next {pc : Nat} {ins : Instr} (hins : progC[pc]? = some ins) (hpc : 3 ≤ pc) :
    ∀ pc' ∈ ins.nextPcs pc, 3 ≤ pc' := by
  have := key pc ins hins
  simp only [insCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this.2 with h | h
  · omega
  · intro pc' hm
    have := List.all_eq_true.1 h pc' hm
    simpa using this

/-- The birth is outside the section. -/
theorem Hc_born {pc : Nat} (h : Hc pc = true) : 3 ≤ pc := by
  rcases pc with _ | _ | _ | pc
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · omega

/-! ## The footprint -/

/-- The words CPU `j`'s buffer may hold in state `s`: inside the
section, every protected word but the owner word of a frame whose CPU
is not born yet. -/
def Pend (s : Sys n) (j : Fin n) (w : String) (x : Nat) : Prop :=
  Hc (s.cpu j).pc = true ∧ protW w = true ∧
    (w = "fowner" → ∀ c : Fin n, (s.cpu c).pc ≤ 2 → x ≠ (s.cpu c).id + 1)

/-! ## Facts of the concrete program, through the refinement -/

/-- A concrete CPU's id is its abstraction's. -/
theorem refines_id {s s' : Sys n} (he : rmap.absS s = rmap.projS s') (c : Fin n) :
    (s.cpu c).id = (s'.cpu c).id := by
  have := congrArg (fun t => (t.cpu c).id) he
  simpa [RMap.absS, RMap.projS, RMap.abs, RMap.proj] using this

/-- A CPU in the section holds the lock, in the abstraction. -/
theorem holds_of_Hc {s s' : Sys n} (he : rmap.absS s = rmap.projS s') (c : Fin n)
    (hc : Hc (s.cpu c).pc = true) : holdsL (s'.cpu c) := by
  have hpc := refines_pc rmap he c
  simp only [Hc, decide_eq_true_eq] at hc
  unfold holdsL
  rw [← hpc]
  omega

/-- No two CPUs of a reachable state are in the section: the lock's
mutual exclusion, through the refinement. -/
theorem exclusive {s : Sys n} (hr : Model.Reach progC (init n) s) {i j : Fin n} (hij : i ≠ j)
    (hi : Hc (s.cpu i).pc = true) (hj : Hc (s.cpu j).pc = true) : False := by
  obtain ⟨s', hr', he⟩ := Reach_refines rmap respects_ok sim_ok rfl hr
  exact hij ((inv_reach hr').mutex i j (holds_of_Hc he i hi) (holds_of_Hc he j hj))

/-- The instructions that name `f`'s owner word are at abstract pcs 18
(the free's load), 22 (its clear) and 52 (the alloc's mark). -/
def fownerCheck : Bool :=
  (List.range progC.length).all fun pc =>
    match progC[pc]? with
    | none => true
    | some ins => !(ins.ref? == some (fownerOf (.var "f"))) ||
        (rmap.φ pc == 18 || rmap.φ pc == 22 || rmap.φ pc == 52)

set_option maxRecDepth 100000 in
theorem fowner_check : fownerCheck = true := by decide +kernel

theorem fowner_pcs {pc : Nat} {ins : Instr} (hins : progC[pc]? = some ins)
    (hrf : ins.ref? = some (fownerOf (.var "f"))) :
    rmap.φ pc = 18 ∨ rmap.φ pc = 22 ∨ rmap.φ pc = 52 := by
  have hlt : pc < progC.length := (List.getElem?_eq_some_iff.1 hins).1
  have := List.all_eq_true.1 fowner_check pc (List.mem_range.2 hlt)
  simp only [hins, hrf, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.or_eq_true,
    beq_iff_eq] at this
  rcases this with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- The frame a CPU names in `f`, where it reads or writes an owner
word, is no unborn CPU's. -/
theorem f_born {s : Sys n} (hr : Model.Reach progC (init n) s) (k c : Fin n) {ins : Instr}
    (hins : progC[(s.cpu k).pc]? = some ins) (hrf : ins.ref? = some (fownerOf (.var "f")))
    (hc : (s.cpu c).pc ≤ 2) :
    (s.cpu k).l "f" ≠ (s.cpu c).id + 1 := by
  obtain ⟨s', hr', he⟩ := Reach_refines rmap respects_ok sim_ok rfl hr
  have hI := inv_reach hr'
  obtain ⟨L, hL⟩ := hI.lists
  have hpk := refines_pc rmap he k
  have hpc := refines_pc rmap he c
  have hf : (s.cpu k).l "f" = (s'.cpu k).l "f" := refines_local rmap he k (by decide)
  have hc' : (s'.cpu c).pc ≤ 2 := by
    rw [← hpc]
    have : (s.cpu c).pc = 0 ∨ (s.cpu c).pc = 1 ∨ (s.cpu c).pc = 2 := by omega
    rcases this with h | h | h <;> rw [h] <;> decide
  have hnt := (hL.unborn c hc').2.2 k
  rw [hf, refines_id he c]
  intro heq
  apply hnt
  have hck := hI.cpu k
  -- the owner word is read at abstract 18 and written at 22 and 52
  have hwhere : (s'.cpu k).pc = 18 ∨ (s'.cpu k).pc = 22 ∨ (s'.cpu k).pc = 52 := by
    have hfa := fowner_pcs hins hrf
    rw [hpk] at hfa
    exact hfa
  unfold touches
  rcases hwhere with h | h | h
  · exact Or.inr (Or.inl ⟨by omega, heq⟩)
  · exact Or.inr (Or.inl ⟨by omega, heq⟩)
  · exact Or.inr (Or.inr ⟨by omega, heq, hck.fNZ (by omega)⟩)

/-- A step keeps its CPU's id. -/
theorem step_id (prog : List Instr) (s : Sys n) (k : Fin n) (v : Nat) :
    ((step prog s k v).cpu k).id = (s.cpu k).id := by
  unfold step
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · rfl
  · cases ins <;> simp [execInstr]

/-- A non-draining step from the section stays in it. -/
theorem step_Hc (s : Sys n) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : progC[(s.cpu k).pc]? = some ins) (hH : Hc (s.cpu k).pc = true) (hdr : ins.drains = false) :
    Hc ((step progC s k v).cpu k).pc = true := by
  have hs : ∀ a b, ins ≠ Instr.switch a b := fun a b hh => no_switch (hh ▸ hins)
  exact exit_ok hins hH hdr _ (step_pc_mem s k v hins hs)

/-- A CPU that is unborn after a step was unborn before it. -/
theorem step_unborn (s : Sys n) (k : Fin n) (v : Nat) (h : ((step progC s k v).cpu k).pc ≤ 2) :
    (s.cpu k).pc ≤ 2 := by
  rcases hins : progC[(s.cpu k).pc]? with _ | ins
  · have : step progC s k v = s := by unfold step; rw [hins]
    rw [this] at h; exact h
  · rcases Nat.lt_or_ge (s.cpu k).pc 3 with hlt | hge
    · omega
    · have hs : ∀ a b, ins ≠ Instr.switch a b := fun a b hh => no_switch (hh ▸ hins)
      have := born_next hins hge _ (step_pc_mem s k v hins hs)
      omega

/-- The unborn CPUs of a state after a step are among those before. -/
theorem unborn_mono (s : Sys n) (k c : Fin n) (v : Nat) (h : ((step progC s k v).cpu c).pc ≤ 2) :
    (s.cpu c).pc ≤ 2 ∧ ((step progC s k v).cpu c).id = (s.cpu c).id := by
  by_cases hck : c = k
  · subst hck
    exact ⟨step_unborn s c v h, step_id progC s c v⟩
  · rw [step_cpu_ne (prog := progC) s k c v hck] at h ⊢
    exact ⟨h, rfl⟩

theorem footprint : Footprint (n := n) progC (fun x => protW x = true) Pend where
  plain := fun pc r e h => (store_prot h).1
  pendProt := fun s j w k hp => hp.2.1
  noSwitch := fun s _ k a b h w x _ => no_switch h
  keepOwn := by
    intro s hr k v ins hins hdr w x hp
    refine ⟨step_Hc s k v hins hp.1 hdr, hp.2.1, fun hw c hc => ?_⟩
    obtain ⟨hc', hid⟩ := unborn_mono s k c v hc
    rw [hid]; exact hp.2.2 hw c hc'
  keepOther := by
    intro s hr k j v hjk w x hp
    refine ⟨?_, hp.2.1, fun hw c hc => ?_⟩
    · rw [step_cpu_ne (prog := progC) s k j v hjk]; exact hp.1
    · obtain ⟨hc', hid⟩ := unborn_mono s k c v hc
      rw [hid]; exact hp.2.2 hw c hc'
  stored := by
    intro s hr k v r e hins
    obtain ⟨hp, hH⟩ := store_prot hins
    refine ⟨step_Hc s k v hins hH rfl, hp, fun hw c hc => ?_⟩
    obtain ⟨hc', hid⟩ := unborn_mono s k c v hc
    rw [hid]
    rcases acc_where hins rfl hp with ⟨-, hf⟩ | ⟨h2, -⟩
    · have hr' := hf hw
      subst hr'
      simpa [fownerOf, Ref.eval_at, Expr.eval] using f_born hr k c hins rfl hc'
    · exact absurd (Hc_born hH) (by omega)
  apartPend := by
    intro s hr i j hij w x hi hj
    exact exclusive hr hij hi.1 hj.1
  apartAcc := by
    intro s hr i j hij ins r hins hrf hp hj
    rcases acc_where hins hrf hp with ⟨hH, -⟩ | ⟨h2, hb⟩
    · exact exclusive hr hij hH hj.1
    · subst hb
      exact hj.2.2 rfl i (by omega) (by simp [birthRef, fownerOf, Ref.eval_at, Expr.eval])

/-! ## The theorems under TSO -/

section tso
variable {T : SysT n}

/-- Every TSO-reachable state has an SC-reachable view, and every
buffered store is in its CPU's footprint. -/
theorem frame_tso (h : ReachT progC (initT n) T) :
    Model.Reach progC (init n) T.view ∧ BufIn Pend T :=
  drf_tso_foot footprint h

/-- The allocator lock's mutual exclusion under TSO. -/
theorem frame_mutex_tso (h : ReachT progC (initT n) T) (i j : Fin n) (hij : i ≠ j) :
    ¬ (Hc (T.cpu i).pc = true ∧ Hc (T.cpu j).pc = true) :=
  fun ⟨h1, h2⟩ => exclusive (frame_tso h).1 hij h1 h2

/-- A CPU outside the section has nothing pending: after the release,
and before the acquire, a CPU's stores are in memory. -/
theorem frame_buffers_tso (h : ReachT progC (initT n) T) (j : Fin n)
    (hj : Hc (T.cpu j).pc = false) : T.buf j = [] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro e he
  have hp := (frame_tso h).2 j e he
  have := hp.1
  simp only [SysT.view_cpu] at this
  rw [hj] at this
  exact absurd this (by decide)

/-- `frames` under TSO, of the drained state: the free list is a chain
from the head without repeats whose members have owner 0; a frame with
a nonzero owner is off the list and its owner names exactly the CPU
that holds it; and the count is the list's length when no CPU is
between a head store and the count store after it. -/
theorem frames_tso (h : ReachT progC (initT n) T) :
    ∃ L : List Nat,
      Chain (Nxt T.view.g) (T.view.g "fhead" 0) L ∧ L.Nodup ∧
      (∀ f ∈ L, T.view.g "fowner" f = 0) ∧
      (∀ f, T.view.g "fowner" f ≠ 0 →
        f ∉ L ∧ ∃ c : Fin n, T.view.g "fowner" f = (T.cpu c).id + 1 ∧ ownsF (absCpu (T.cpu c)) f) ∧
      ((∀ c, ¬ cntLow (absCpu (T.cpu c))) → (∀ c, ¬ cntHigh (absCpu (T.cpu c))) →
        T.view.g "nfree" 0 = L.length) :=
  frames (frame_tso h).1

/-- One owner per frame, under TSO. -/
theorem one_owner_tso (h : ReachT progC (initT n) T) (f : Nat) (hf : T.view.g "fowner" f ≠ 0) :
    ∃ c : Fin n, T.view.g "fowner" f = (T.cpu c).id + 1 ∧ ownsF (absCpu (T.cpu c)) f ∧
      ∀ c' : Fin n, T.view.g "fowner" f = (T.cpu c').id + 1 → c' = c :=
  one_owner (frame_tso h).1 f hf

/-- Freed once, under TSO. -/
theorem freed_once_tso (h : ReachT progC (initT n) T) :
    ∃ L : List Nat, Chain (Nxt T.view.g) (T.view.g "fhead" 0) L ∧ L.Nodup ∧
      ∀ f ∈ L, T.view.g "fowner" f = 0 :=
  freed_once (frame_tso h).1

end tso

/-- info: 'MemoryManagement.Frame.frame_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frame_tso

/-- info: 'MemoryManagement.Frame.frames_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frames_tso

end MemoryManagement.Frame
