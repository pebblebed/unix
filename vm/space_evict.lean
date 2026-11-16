-- Copyright 2026 Pebblebed Management Company, LLC.

/-!
# vm/space_evict.lean

The eviction of a space before its destroy, as a protocol of its own:
`space_switch`, `space_evict` and XCALL_SPACE_LEAVE's handler, which
were trusted C when this was written (v7b) and are emitted from
vm/space_switch.lean since 2026-11-16 (PLAN.md, v7c2), where the same
statement is proved of the text an instruction a step. Proof-only;
nothing is emitted from here. It was the statement behind the axiom
line of `space_evict`, which was false until the switch was masked
(PLAN.md, v7b: the panic "space_destroy: a cpu has root ...
loaded"), and it stays as the protocol's short statement and the
two schedules of the unmasked switch (arch/x86_64/INVARIANTS.md,
"vm/space_switch.c", (g)).

Why it was needed. vm/tlb.lean's `load` loads the root and leaves the
old space's set in one step, and vm/space.lean's test program
destroys a space that only its own CPU ever loaded: no model had a
CPU other than the destroyer in the dying space's set, or the
cross-call that takes it out. The C's switch is four instructions
(the locked OR into the new mask, the store of ccb.space, the root
load, the locked AND out of the old mask), and the cross-call's
handler reads ccb.space to decide whether its CPU is to leave.

The machine. `St`: each CPU's `space` (ccb.space), its `cr3`, the
masks, where the CPU is in a switch (`Pc`: outside one, or after the
OR, the store or the load, with the target and the space it came
from), and the eviction of the one space `S` (`Phase`: not begun; the
call, with the mask as it was read and who has acknowledged;
returned). `Step m S`: the switch's four instructions; the call's
read of the mask; a member's handler (if its ccb.space is `S`, the
switch to the kernel space, whole, since the stub runs masked) and
acknowledgement; the return when every member has acknowledged. With
`m = true` a handler runs only on a CPU outside a switch: the switch
is masked. The caller's promise is the guard of `join`: no switch to
`S` begins once the eviction is called (its threads have left, or in
exec the one thread has taken another space).

What is proved.

* `evicted` (masked): in every state reached from a `Base` one in
  which the eviction has returned, `S`'s mask is empty, no CPU has
  `S` in CR3 or as its ccb.space, and no CPU is in a switch to or
  from `S`: nothing will write `S`'s mask again, so the destroy may
  check the mask and free the object.
* `unmasked_refuted` (unmasked): two CPUs and five steps reach a
  returned eviction with a CPU still in `S`'s mask and `S` still its
  CR3. The handler ran between the store and the load. This is the
  schedule of the panic.
* `unmasked_owes` (unmasked): the handler taken one instruction
  earlier, before the store, leaves for the CPU; the eviction
  returns with the mask empty, and the interrupted switch still owes
  `S`'s mask its AND: a write to a freed object, which no check
  sees.

Assumptions. Sequential consistency of the mask words and ccb.space
(the C's are locked instructions, and ccb.space is its own CPU's);
the cross-call's protocol (every member runs the handler once and
the call returns after every acknowledgement: concurrency/xcall2.lean
proves it of the C); one eviction of `S`, by the holder of its last
reference; `S` is not the kernel space.
-/

set_option warningAsError true

namespace VM.Evict

/-- A space; 0 is the kernel's. -/
abbrev Space := Nat

/-- Where a CPU is in `space_switch(T)`, having come from `old`. -/
inductive Pc
  | out
  | joined (T old : Space)
  | stored (T old : Space)
  | loaded (T old : Space)
  deriving DecidableEq

/-- The eviction of the one space. -/
inductive Phase (Cpu : Type)
  | idle
  | calling (snap acked : Cpu → Bool)
  | returned

structure St (Cpu : Type) where
  space : Cpu → Space
  cr3 : Cpu → Space
  mask : Space → Cpu → Bool
  pc : Cpu → Pc
  phase : Phase Cpu

variable {Cpu : Type}

/-- `f` with `c` sent to `v`. -/
def upd [DecidableEq Cpu] {α : Type} (f : Cpu → α) (c : Cpu) (v : α) : Cpu → α :=
  fun c' => if c' = c then v else f c'

/-- The masks with CPU `c`'s bit in `X`'s set to `v`. -/
def setBit [DecidableEq Cpu] (m : Space → Cpu → Bool) (X : Space) (c : Cpu) (v : Bool) : Space → Cpu → Bool :=
  fun X' c' => if X' = X ∧ c' = c then v else m X' c'

/-- The locked OR into the target's mask. -/
def doJoin [DecidableEq Cpu] (s : St Cpu) (c : Cpu) (T : Space) : St Cpu :=
  { s with mask := setBit s.mask T c true, pc := upd s.pc c (.joined T (s.space c)) }

/-- The store of ccb.space. -/
def doStore [DecidableEq Cpu] (s : St Cpu) (c : Cpu) (T old : Space) : St Cpu :=
  { s with space := upd s.space c T, pc := upd s.pc c (.stored T old) }

/-- The root load. -/
def doLoad [DecidableEq Cpu] (s : St Cpu) (c : Cpu) (T old : Space) : St Cpu :=
  { s with cr3 := upd s.cr3 c T, pc := upd s.pc c (.loaded T old) }

/-- The locked AND out of the old mask, unless the switch was to the
space the CPU had. -/
def doLeave [DecidableEq Cpu] (s : St Cpu) (c : Cpu) (T old : Space) : St Cpu :=
  { s with mask := if old = T then s.mask else setBit s.mask old c false, pc := upd s.pc c .out }

/-- XCALL_SPACE_LEAVE on CPU `c`: if ccb.space is `S`, the switch to
the kernel space, whole. -/
def doHandle [DecidableEq Cpu] (s : St Cpu) (S : Space) (c : Cpu) : St Cpu :=
  if s.space c = S then
    { s with space := upd s.space c 0, cr3 := upd s.cr3 c 0,
             mask := setBit (setBit s.mask 0 c true) S c false }
  else s

/-- One step. `m`: the switch is masked. -/
inductive Step [DecidableEq Cpu] (m : Bool) (S : Space) : St Cpu → St Cpu → Prop
  | join (s : St Cpu) (c : Cpu) (T : Space) (hp : s.pc c = .out)
      (hT : T = S → s.phase = .idle) : Step m S s (doJoin s c T)
  | store (s : St Cpu) (c : Cpu) (T old : Space) (hp : s.pc c = .joined T old) :
      Step m S s (doStore s c T old)
  | load (s : St Cpu) (c : Cpu) (T old : Space) (hp : s.pc c = .stored T old) :
      Step m S s (doLoad s c T old)
  | leave (s : St Cpu) (c : Cpu) (T old : Space) (hp : s.pc c = .loaded T old) :
      Step m S s (doLeave s c T old)
  | call (s : St Cpu) (hi : s.phase = .idle) :
      Step m S s { s with phase := .calling (s.mask S) (fun _ => false) }
  | handle (s : St Cpu) (c : Cpu) (snap acked : Cpu → Bool) (hc : s.phase = .calling snap acked)
      (hs : snap c = true) (ha : acked c = false) (hm : m = true → s.pc c = .out) :
      Step m S s { doHandle s S c with phase := .calling snap (upd acked c true) }
  | ret (s : St Cpu) (snap acked : Cpu → Bool) (hc : s.phase = .calling snap acked)
      (hall : ∀ c, snap c = true → acked c = true) :
      Step m S s { s with phase := .returned }

inductive Reach [DecidableEq Cpu] (m : Bool) (S : Space) : St Cpu → St Cpu → Prop
  | refl (s : St Cpu) : Reach m S s s
  | step {s t u : St Cpu} : Reach m S s t → Step m S t u → Reach m S s u

/-- What a CPU's own words say, by where it is in a switch: outside
one, its bit is in exactly the mask of its ccb.space, which is its
CR3; inside one, in the masks of the target and of the space it came
from. -/
def CpuOK (s : St Cpu) (c : Cpu) : Prop :=
  match s.pc c with
  | .out => s.cr3 c = s.space c ∧ ∀ X, s.mask X c = true ↔ X = s.space c
  | .joined T old => s.space c = old ∧ s.cr3 c = old ∧ ∀ X, s.mask X c = true ↔ (X = old ∨ X = T)
  | .stored T old => s.space c = T ∧ s.cr3 c = old ∧ ∀ X, s.mask X c = true ↔ (X = old ∨ X = T)
  | .loaded T old => s.space c = T ∧ s.cr3 c = T ∧ ∀ X, s.mask X c = true ↔ (X = old ∨ X = T)

/-- CPU `c` has to do with `S`: it is in the mask, has the root or
the record, or is in a switch to or from it. -/
def Touches (s : St Cpu) (S : Space) (c : Cpu) : Prop :=
  s.mask S c = true ∨ s.cr3 c = S ∨ s.space c = S ∨
  ∃ T old, (s.pc c = .joined T old ∨ s.pc c = .stored T old ∨ s.pc c = .loaded T old) ∧ (T = S ∨ old = S)

/-- The eviction's own clause: while the call is out, a CPU in `S`'s
mask is a member that has not acknowledged; after it, none is. -/
def PhaseOK (s : St Cpu) (S : Space) : Prop :=
  match s.phase with
  | .idle => True
  | .calling snap acked => ∀ c, s.mask S c = true → snap c = true ∧ acked c = false
  | .returned => ∀ c, s.mask S c = false

structure Inv (s : St Cpu) (S : Space) : Prop where
  cpu : ∀ c, CpuOK s c
  phase : PhaseOK s S

/-- A state to start from: no CPU in a switch, the masks as the
records say, the eviction not begun. -/
structure Base (s : St Cpu) : Prop where
  out : ∀ c, s.pc c = .out
  cr3 : ∀ c, s.cr3 c = s.space c
  mask : ∀ X c, s.mask X c = true ↔ X = s.space c
  idle : s.phase = .idle

theorem inv_base {s : St Cpu} (S : Space) (h : Base s) : Inv s S := by
  refine ⟨fun c => ?_, ?_⟩
  · unfold CpuOK; rw [h.out c]; exact ⟨h.cr3 c, fun X => h.mask X c⟩
  · unfold PhaseOK; rw [h.idle]; trivial

/-- Under `CpuOK`, to touch `S` is to be in its mask. -/
theorem touches_mask {s : St Cpu} {S : Space} {c : Cpu} (h : CpuOK s c) (ht : Touches s S c) :
    s.mask S c = true := by
  unfold CpuOK at h
  rcases ht with ht | ht | ht | ⟨T, old, hp, hS⟩
  · exact ht
  · cases hpc : s.pc c with
    | out => rw [hpc] at h; exact (h.2 S).2 (by rw [← h.1, ht])
    | joined T old => rw [hpc] at h; exact (h.2.2 S).2 (Or.inl (by rw [← ht, h.2.1]))
    | stored T old => rw [hpc] at h; exact (h.2.2 S).2 (Or.inl (by rw [← ht, h.2.1]))
    | loaded T old => rw [hpc] at h; exact (h.2.2 S).2 (Or.inr (by rw [← ht, h.2.1]))
  · cases hpc : s.pc c with
    | out => rw [hpc] at h; exact (h.2 S).2 ht.symm
    | joined T old => rw [hpc] at h; exact (h.2.2 S).2 (Or.inl (by rw [← ht, h.1]))
    | stored T old => rw [hpc] at h; exact (h.2.2 S).2 (Or.inr (by rw [← ht, h.1]))
    | loaded T old => rw [hpc] at h; exact (h.2.2 S).2 (Or.inr (by rw [← ht, h.1]))
  · rcases hp with hp | hp | hp <;> rw [hp] at h <;>
      exact (h.2.2 S).2 (hS.elim (fun e => Or.inr e.symm) (fun e => Or.inl e.symm))

theorem cpuOK_out {s : St Cpu} {c : Cpu} (hp : s.pc c = .out) (h1 : s.cr3 c = s.space c)
    (h2 : ∀ X, s.mask X c = true ↔ X = s.space c) : CpuOK s c := by
  unfold CpuOK; rw [hp]; exact ⟨h1, h2⟩

theorem cpuOK_joined {s : St Cpu} {c : Cpu} {T old : Space} (hp : s.pc c = .joined T old)
    (h1 : s.space c = old) (h2 : s.cr3 c = old) (h3 : ∀ X, s.mask X c = true ↔ (X = old ∨ X = T)) :
    CpuOK s c := by
  unfold CpuOK; rw [hp]; exact ⟨h1, h2, h3⟩

theorem cpuOK_stored {s : St Cpu} {c : Cpu} {T old : Space} (hp : s.pc c = .stored T old)
    (h1 : s.space c = T) (h2 : s.cr3 c = old) (h3 : ∀ X, s.mask X c = true ↔ (X = old ∨ X = T)) :
    CpuOK s c := by
  unfold CpuOK; rw [hp]; exact ⟨h1, h2, h3⟩

theorem cpuOK_loaded {s : St Cpu} {c : Cpu} {T old : Space} (hp : s.pc c = .loaded T old)
    (h1 : s.space c = T) (h2 : s.cr3 c = T) (h3 : ∀ X, s.mask X c = true ↔ (X = old ∨ X = T)) :
    CpuOK s c := by
  unfold CpuOK; rw [hp]; exact ⟨h1, h2, h3⟩

/-- A step on CPU `c` that leaves another CPU's words alone keeps
that CPU's clause. -/
theorem cpuOK_other {s t : St Cpu} {c c' : Cpu} (h : CpuOK s c')
    (hpc : t.pc c' = s.pc c') (hsp : t.space c' = s.space c') (hcr : t.cr3 c' = s.cr3 c')
    (hmk : ∀ X, t.mask X c' = s.mask X c') (_hne : c' ≠ c) : CpuOK t c' := by
  unfold CpuOK at h ⊢
  rw [hpc, hsp, hcr]
  cases hp : s.pc c' <;> rw [hp] at h <;> simp only [hmk] <;> exact h

theorem inv_step [DecidableEq Cpu] {S : Space} (hS : S ≠ 0) {s t : St Cpu} (h : Inv s S) (hst : Step true S s t) :
    Inv t S := by
  cases hst with
  | join c T hp hT =>
    have hc := h.cpu c
    unfold CpuOK at hc; rw [hp] at hc
    refine ⟨fun c' => ?_, ?_⟩
    · by_cases hcc : c' = c
      · subst hcc
        refine cpuOK_joined (T := T) (old := s.space c') (by simp [doJoin, upd]) rfl hc.1 (fun X => ?_)
        by_cases hX : X = T
        · simp [doJoin, setBit, hX]
        · simp [doJoin, setBit, hX, hc.2 X]
      · exact cpuOK_other (c := c) (h.cpu c') (by simp [doJoin, upd, hcc]) rfl rfl
          (fun X => by simp [doJoin, setBit, hcc]) hcc
    · have hph := h.phase
      unfold PhaseOK at hph ⊢
      simp only [doJoin]
      cases hphase : s.phase with
      | idle => trivial
      | calling snap acked =>
        rw [hphase] at hph
        have hTS : T ≠ S := fun e => by have := hT e; rw [hphase] at this; cases this
        intro c' hm
        have hST : S ≠ T := fun e => hTS e.symm
        have : s.mask S c' = true := by simpa [setBit, hST] using hm
        exact hph c' this
      | returned =>
        rw [hphase] at hph
        have hTS : T ≠ S := fun e => by have := hT e; rw [hphase] at this; cases this
        have hST : S ≠ T := fun e => hTS e.symm
        intro c'
        simpa [setBit, hST] using hph c'
  | store c T old hp =>
    have hc := h.cpu c
    unfold CpuOK at hc; rw [hp] at hc
    refine ⟨fun c' => ?_, h.phase⟩
    by_cases hcc : c' = c
    · subst hcc
      exact cpuOK_stored (T := T) (old := old) (by simp [doStore, upd]) (by simp [doStore, upd])
        hc.2.1 hc.2.2
    · exact cpuOK_other (c := c) (h.cpu c') (by simp [doStore, upd, hcc]) (by simp [doStore, upd, hcc])
        rfl (fun _ => rfl) hcc
  | load c T old hp =>
    have hc := h.cpu c
    unfold CpuOK at hc; rw [hp] at hc
    refine ⟨fun c' => ?_, h.phase⟩
    by_cases hcc : c' = c
    · subst hcc
      exact cpuOK_loaded (T := T) (old := old) (by simp [doLoad, upd]) hc.1 (by simp [doLoad, upd])
        hc.2.2
    · exact cpuOK_other (c := c) (h.cpu c') (by simp [doLoad, upd, hcc]) rfl
        (by simp [doLoad, upd, hcc]) (fun _ => rfl) hcc
  | leave c T old hp =>
    have hc := h.cpu c
    unfold CpuOK at hc; rw [hp] at hc
    have hsub : ∀ X c', (doLeave s c T old).mask X c' = true → s.mask X c' = true := by
      intro X c'
      simp only [doLeave]
      by_cases hoT : old = T
      · simp [hoT]
      · simp only [hoT, ite_false, setBit]
        by_cases hXc : X = old ∧ c' = c <;> simp [hXc]
    refine ⟨fun c' => ?_, ?_⟩
    · by_cases hcc : c' = c
      · subst hcc
        refine cpuOK_out (by simp [doLeave, upd]) (hc.2.1.trans hc.1.symm) (fun X => ?_)
        show (doLeave s c' T old).mask X c' = true ↔ X = s.space c'
        rw [hc.1]
        by_cases hoT : old = T
        · simp only [doLeave, hoT, ite_true]; rw [hc.2.2 X, hoT]; simp
        · simp only [doLeave, hoT, ite_false, setBit]
          by_cases hX : X = old
          · subst hX; simp [hoT]
          · simp only [hX, false_and, ite_false]; rw [hc.2.2 X]; simp [hX]
      · refine cpuOK_other (c := c) (h.cpu c') (by simp [doLeave, upd, hcc]) rfl rfl (fun X => ?_) hcc
        simp only [doLeave]
        by_cases hoT : old = T
        · simp [hoT]
        · simp [hoT, setBit, hcc]
    · have hph := h.phase
      unfold PhaseOK at hph ⊢
      cases hphase : s.phase with
      | idle => simp only [doLeave, hphase]
      | calling snap acked =>
        rw [hphase] at hph
        simp only [doLeave, hphase]
        exact fun c' hm => hph c' (hsub S c' hm)
      | returned =>
        rw [hphase] at hph
        simp only [doLeave, hphase]
        intro c'
        cases hb : (doLeave s c T old).mask S c' with
        | false => simpa [doLeave] using hb
        | true => have := hsub S c' hb; rw [hph c'] at this; cases this
  | call hi =>
    refine ⟨fun c' => ?_, ?_⟩
    · have := h.cpu c'; unfold CpuOK at this ⊢; exact this
    · unfold PhaseOK; exact fun c' hm => ⟨hm, rfl⟩
  | handle c snap acked hc hs ha hm =>
    have hout := hm rfl
    have hcpu := h.cpu c
    unfold CpuOK at hcpu; rw [hout] at hcpu
    have hph := h.phase
    unfold PhaseOK at hph; rw [hc] at hph
    by_cases hsp : s.space c = S
    · -- the member leaves: the switch to the kernel space, whole
      refine ⟨fun c' => ?_, ?_⟩
      · by_cases hcc : c' = c
        · subst hcc
          refine cpuOK_out (by simp [doHandle, hsp, hout]) (by simp [doHandle, hsp, upd]) (fun X => ?_)
          simp only [doHandle, hsp, ite_true, upd, setBit, and_true]
          by_cases hXS : X = S
          · simp [hXS, hS]
          · by_cases hX0 : X = 0
            · have h0S : ¬ (0 : Nat) = S := fun e => hS e.symm
              simp [hX0, h0S]
            · simp only [hXS, hX0, ite_false]
              rw [hcpu.2 X, hsp]; simp [hXS]
        · refine cpuOK_other (c := c) (h.cpu c') ?_ ?_ ?_ (fun X => ?_) hcc <;>
            simp [doHandle, hsp, upd, setBit, hcc]
      · unfold PhaseOK
        intro c' hmk
        simp only [doHandle, hsp, ite_true, setBit] at hmk
        by_cases hcc : c' = c
        · simp [hcc] at hmk
        · have : s.mask S c' = true := by simpa [hcc] using hmk
          exact ⟨(hph c' this).1, by simp [upd, hcc, (hph c' this).2]⟩
    · -- it had left already: outside a switch, so out of the mask
      have hno : s.mask S c = false := by
        cases hb : s.mask S c with
        | false => rfl
        | true => exact absurd ((hcpu.2 S).1 hb).symm hsp
      refine ⟨fun c' => ?_, ?_⟩
      · have := h.cpu c'; unfold CpuOK at this ⊢
        simpa [doHandle, hsp] using this
      · unfold PhaseOK
        intro c' hmk
        simp only [doHandle, hsp, ite_false] at hmk
        by_cases hcc : c' = c
        · rw [hcc, hno] at hmk; cases hmk
        · exact ⟨(hph c' hmk).1, by simp [upd, hcc, (hph c' hmk).2]⟩
  | ret snap acked hc hall =>
    have hph := h.phase
    unfold PhaseOK at hph; rw [hc] at hph
    refine ⟨fun c' => ?_, ?_⟩
    · have := h.cpu c'; unfold CpuOK at this ⊢; exact this
    · unfold PhaseOK
      intro c'
      cases hb : s.mask S c' with
      | false => rfl
      | true => have := hph c' hb; rw [hall c' this.1] at this; cases this.2

theorem inv_reach [DecidableEq Cpu] {S : Space} (hS : S ≠ 0) {s t : St Cpu} (h : Inv s S) (hr : Reach true S s t) :
    Inv t S := by
  induction hr with
  | refl => exact h
  | step _ hst ih => exact inv_step hS ih hst

/-- The masked switch: once the eviction of `S` has returned, no CPU
has to do with `S`. Its mask is empty (what space_destroy_check
reads), no CPU has its root loaded or recorded, and no CPU is in a
switch to or from it, so no switch will write its mask again. -/
theorem evicted [DecidableEq Cpu] {S : Space} (hS : S ≠ 0) {s t : St Cpu} (hb : Base s) (hr : Reach true S s t)
    (hret : t.phase = .returned) (c : Cpu) : ¬ Touches t S c := by
  have I := inv_reach hS (inv_base S hb) hr
  intro ht
  have hm := touches_mask (I.cpu c) ht
  have hp := I.phase
  unfold PhaseOK at hp; rw [hret] at hp
  rw [hp c] at hm; cases hm

/-! The switch unmasked: the two schedules. CPU `true` has space 1
loaded and CPU `false` the kernel's; CPU `true` switches to space 2
while the last reference to space 1 is dropped. -/

/-- CPU `true` in space 1, CPU `false` in the kernel space. -/
def start : St Bool where
  space := fun c => if c then 1 else 0
  cr3 := fun c => if c then 1 else 0
  mask := fun X c => decide (X = if c then 1 else 0)
  pc := fun _ => .out
  phase := .idle

theorem start_base : Base start :=
  ⟨fun _ => rfl, fun _ => rfl, fun X c => by simp [start], rfl⟩

/-- The panic's schedule. CPU `true`: the OR into space 2's mask, the
store of ccb.space; the eviction of space 1 reads the mask; CPU
`true`'s handler, between the store and the load, finds ccb.space 2,
leaves nothing and acknowledges; the eviction returns: CPU `true` is
in space 1's mask and space 1's root is its CR3. -/
theorem unmasked_refuted :
    ∃ t : St Bool, Reach false 1 start t ∧ t.phase = .returned ∧ t.mask 1 true = true ∧ t.cr3 true = 1 := by
  let s1 := doJoin start true 2
  let s2 := doStore s1 true 2 1
  let s3 : St Bool := { s2 with phase := .calling (s2.mask 1) (fun _ => false) }
  let s4 : St Bool := { doHandle s3 1 true with phase := .calling (s2.mask 1) (upd (fun _ => false) true true) }
  let s5 : St Bool := { s4 with phase := .returned }
  have h1 : Step false 1 start s1 := .join start true 2 rfl (fun e => absurd e (by decide))
  have h2 : Step false 1 s1 s2 := .store s1 true 2 1 rfl
  have h3 : Step false 1 s2 s3 := .call s2 rfl
  have h4 : Step false 1 s3 s4 :=
    .handle s3 true (s2.mask 1) (fun _ => false) rfl (by decide) rfl (by decide)
  have h5 : Step false 1 s4 s5 :=
    .ret s4 (s2.mask 1) (upd (fun _ => false) true true) rfl (by decide)
  exact ⟨s5, .step (.step (.step (.step (.step (.refl _) h1) h2) h3) h4) h5, rfl, by decide, by decide⟩

/-- The same window one instruction earlier. The handler is taken
after the OR and before the store: it finds ccb.space 1 and leaves
for the CPU; the eviction returns with space 1's mask empty, which
the destroy's check passes, and CPU `true` is still in a switch from
space 1 whose AND will write space 1's mask. -/
theorem unmasked_owes :
    ∃ t : St Bool, Reach false 1 start t ∧ t.phase = .returned ∧ (∀ c, t.mask 1 c = false) ∧
      t.pc true = .joined 2 1 := by
  let s1 := doJoin start true 2
  let s2 : St Bool := { s1 with phase := .calling (s1.mask 1) (fun _ => false) }
  let s3 : St Bool := { doHandle s2 1 true with phase := .calling (s1.mask 1) (upd (fun _ => false) true true) }
  let s4 : St Bool := { s3 with phase := .returned }
  have h1 : Step false 1 start s1 := .join start true 2 rfl (fun e => absurd e (by decide))
  have h2 : Step false 1 s1 s2 := .call s1 rfl
  have h3 : Step false 1 s2 s3 :=
    .handle s2 true (s1.mask 1) (fun _ => false) rfl (by decide) rfl (by decide)
  have h4 : Step false 1 s3 s4 :=
    .ret s3 (s1.mask 1) (upd (fun _ => false) true true) rfl (by decide)
  exact ⟨s4, .step (.step (.step (.step (.refl _) h1) h2) h3) h4, rfl, by decide, rfl⟩

/-- info: 'VM.Evict.evicted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms evicted

end VM.Evict
