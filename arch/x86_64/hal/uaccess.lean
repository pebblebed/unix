-- Copyright 2026 Pebblebed Management Company, LLC.
/-!
# arch/x86_64/hal/uaccess.lean

The user-access sites as a machine: the two raw copies
(`uaccess_copy_in_raw`, `uaccess_copy_out_raw`), the page fault a
copy can take at any byte, and the fix-up that lands it
(`uaccess_fixup`, hal/user.c). hal/uaccess_site.S, the routines and
their table, is printed from `image` below by uaccess_gen.lean. Root
INVARIANTS.md, "Kernel-mode faults", says what the fix-up path must
guarantee; this file is the proof that the code does, for a range
the caller has checked.

## The machine

A `Machine` is what one copy touches: `rcx`, `rsi`, `rdi`, `rdx`,
`rax`, RFLAGS.AC, the instruction pointer as an index into the
image's code, and memory as bytes by address (a `Nat`; both halves).
Three ghosts record what the proof speaks of: `rd` and `wr`, every
address an instruction tried to read or write through a pointer, and
`faults`, the CR2 of every page fault that was landed.

The environment `Env` is what the copy does not control: whether
SMAP is on (`smap_enabled`) and which kernel-half addresses are
mapped (`kmap`). What a user-half access does is left open: `Acc`
lets it succeed (if SMAP is off or AC is set) or page-fault, at
every access, whatever happened at the last one. That covers every
state of the thread's user half, another thread of the space
unmapping under the copy included, and is what "can fault at any
iteration" means here. A kernel-half access succeeds exactly when the
address is mapped and page-faults otherwise; an address in neither
half is not canonical and raises #GP.

`Step` is one instruction, or one iteration of REP MOVSB (the SDM's
unit: an iteration moves one byte, advances `rsi` and `rdi`, drops
`rcx`, and a fault is taken between iterations with the three as the
faulting iteration found them and rip at the instruction). A fault
goes to `trap`: a page fault whose CR2 is below USER_TOP and whose
rip is a site of the table continues at that site's landing, with
every register and AC as they were (the handler's IRETQ); any other
fault is the kernel's end (`panicked`). That is hal/trap.c's
`intr_dispatch` for a vector below 32 at CPL 0, and `fixup` is
`uaccess_fixup`'s loop: the first entry whose site is rip.

## The program

`image` is the code of the two routines, eight instructions each,
and the two entries of `.uaccess_fixup`, here beside the text the
printer gives each instruction (labels as hal/uaccess_site.S has
them, `.Luaccess_<pc>`):

    uaccess_copy_in_raw:               pc 0   (the out copy: 8)
        movq %rdx, %rcx                   0   movRcxRdx
        cmpb $0, smap_enabled(%rip)       1   jnsmap 3
        je .Luaccess_3
        stac                              2   stac
    .Luaccess_3:
        rep movsb                         3   repMovsb   the site
    .Luaccess_4:
        cmpb $0, smap_enabled(%rip)       4   jnsmap 6   the landing
        je .Luaccess_6
        clac                              5   clac
    .Luaccess_6:
        movq %rcx, %rax                   6   movRaxRcx
        ret                               7   ret

        .quad .Luaccess_3, .Luaccess_4        (3, 4)

`Routine I b` says an image has these eight at `b` and that its
table sends a user-address fault at `b + 3` to `b + 4`; everything
below is proved of any image with such a routine, and `routine_in`
and `routine_out` are the two of `image`.

## What is proved

For a call `raw(dst, src, n)` (`Entry`: rdi, rsi, rdx, AC clear)
under `Pre`: each of `[src, src + n)` and `[dst, dst + n)` is inside
the user half (the dispatcher's check, syscall/dispatch.lean) or a
mapped kernel buffer, and the two are apart.

* `copy_safe`: in every state of every run, under every choice of
  faults, the kernel has not panicked, every read through a pointer
  was inside `[src, src + n)`, every write inside `[dst, dst + n)`,
  and memory outside `[dst, dst + n)` is as it was. So a copy in
  takes no byte from outside the checked user range (no kernel word
  is read as user data) and a copy out writes none outside it.
* `copy_returns`: when the routine returns, `rax ≤ n`, the first
  `n - rax` bytes are copied and no other byte changed (`copied`),
  AC is clear, and either `rax = 0` and no fault was taken (the copy
  completed), or `rax ≠ 0` and exactly one fault was landed, at the
  first byte not copied, an address below USER_TOP: the residue, the
  primitive reporting failure.
* `copy_bounded`: a run from the call has at most `n + COPY_STEPS`
  steps, a landed fault included: the fault is not retried.
* `unchecked_reads_kernel` and `unchecked_panics`: what the check is
  for. A copy in whose source is a mapped kernel address returns 0
  having read it, a kernel byte delivered as user data; one whose
  source is not canonical is the kernel's end.

## What is read, not proved

That the printer's text for an instruction is that instruction
(uaccess_gen.lean, `Instr.asm`: seven mnemonics) and the assembler's
encoding of it; that the table is the whole of the section kernel.ld
gathers between `uaccess_fixup_start` and `uaccess_fixup_end` (no
other file adds to `.uaccess_fixup`); that `trap` is
hal/entry.S and hal/trap.c for a fault at CPL 0 (vector 14 to
`uaccess_fixup`, every other exception a panic) and `fixup` is
`uaccess_fixup`; the hardware facts `Step` and `Acc` state (REP
MOVSB's restartable iteration, SMAP and STAC/CLAC, IRETQ restoring
RFLAGS; arch/x86_64/INVARIANTS.md lists them); that the two
instructions that read memory without a pointer argument, the
`cmpb` of `smap_enabled` in the kernel image and `ret` from the
kernel stack, cannot fault (a fault on the kernel half is a broken
invariant, root INVARIANTS.md); and the C around the routines:
`uaccess_copy_in` and `uaccess_copy_out` (hal/user.c) call them with
the same three arguments, preemption off and the calling thread's
space installed, so "the user half" is the thread's own, and each
caller's kernel buffer is its own, mapped and `n` bytes long.
Registers are `Nat`s: with `src + n` and `dst + n` at most 2^64, as
`Pre` gives for a user range and a caller's buffer has, none wraps.
One CPU: the copy's registers are its own, and memory another CPU
writes under the copy is not modelled beyond the faults.
-/

set_option warningAsError true

namespace Arch.Uaccess

/-! ## The machine -/

/-- The first address above the user half (boot/layout.h). -/
def USER_TOP : Nat := 0x0000800000000000
/-- The first address of the kernel half: the canonical upper half. -/
def KERNEL_BASE : Nat := 0xffff800000000000

/-- The instructions of the raw copies. `jnsmap t` is the pair
`cmpb $0, smap_enabled(%rip); je t`. -/
inductive Instr where
  | movRcxRdx
  | jnsmap (t : Nat)
  | stac
  | clac
  | repMovsb
  | movRaxRcx
  | ret
  deriving DecidableEq, Repr

/-- Code by index and the fix-up table: (site, landing) pairs. -/
structure Image where
  code : List Instr
  table : List (Nat × Nat)

/-- What the copy does not control. -/
structure Env where
  smap : Bool
  kmap : Nat → Bool

inductive Status where
  | running
  | returned
  | panicked
  deriving DecidableEq, Repr

structure Machine where
  st : Status
  pc : Nat
  rcx : Nat
  rsi : Nat
  rdi : Nat
  rdx : Nat
  rax : Nat
  ac : Bool
  mem : Nat → Nat
  rd : List Nat
  wr : List Nat
  faults : List Nat

/-- What an access can do. -/
inductive Out where
  | ok
  | pf
  | gp
  deriving DecidableEq, Repr

/-- The outcomes open to an access at `a` at CPL 0. User half: it may
succeed unless SMAP forbids it, and it may always page-fault (the
user mappings are the environment's). Kernel half: mapped or a page
fault. Between the halves: #GP. -/
def Acc (E : Env) (ac : Bool) (a : Nat) : Out → Prop
  | .ok => (a < USER_TOP ∧ (E.smap = true → ac = true)) ∨ (KERNEL_BASE ≤ a ∧ E.kmap a = true)
  | .pf => a < USER_TOP ∨ (KERNEL_BASE ≤ a ∧ E.kmap a = false)
  | .gp => USER_TOP ≤ a ∧ a < KERNEL_BASE

/-- `uaccess_fixup`: no landing for a CR2 at or above USER_TOP;
otherwise the landing of the first entry whose site is rip. -/
def fixup (table : List (Nat × Nat)) (cr2 rip : Nat) : Option Nat :=
  if USER_TOP ≤ cr2 then none else (table.find? (fun e => e.1 == rip)).map (·.2)

/-- A fault at CPL 0: a page fault the table lands continues at the
landing, registers and AC as they were; anything else panics. -/
def trap (I : Image) (o : Out) (cr2 : Nat) (m : Machine) : Machine :=
  match o with
  | .pf =>
    match fixup I.table cr2 m.pc with
    | some l => { m with pc := l, faults := cr2 :: m.faults }
    | none => { m with st := .panicked }
  | _ => { m with st := .panicked }

/-- One instruction, or one iteration of REP MOVSB. -/
inductive Step (E : Env) (I : Image) : Machine → Machine → Prop where
  | mov {m} : m.st = .running → I.code[m.pc]? = some .movRcxRdx →
      Step E I m { m with rcx := m.rdx, pc := m.pc + 1 }
  | jn {m t} : m.st = .running → I.code[m.pc]? = some (.jnsmap t) →
      Step E I m { m with pc := if E.smap = true then m.pc + 1 else t }
  | stac {m} : m.st = .running → I.code[m.pc]? = some .stac →
      Step E I m { m with ac := true, pc := m.pc + 1 }
  | clac {m} : m.st = .running → I.code[m.pc]? = some .clac →
      Step E I m { m with ac := false, pc := m.pc + 1 }
  | rax {m} : m.st = .running → I.code[m.pc]? = some .movRaxRcx →
      Step E I m { m with rax := m.rcx, pc := m.pc + 1 }
  | ret {m} : m.st = .running → I.code[m.pc]? = some .ret →
      Step E I m { m with st := .returned }
  | done {m} : m.st = .running → I.code[m.pc]? = some .repMovsb → m.rcx = 0 →
      Step E I m { m with pc := m.pc + 1 }
  | byte {m} : m.st = .running → I.code[m.pc]? = some .repMovsb → m.rcx ≠ 0 →
      Acc E m.ac m.rsi .ok → Acc E m.ac m.rdi .ok →
      Step E I m { m with mem := fun a => if a = m.rdi then m.mem m.rsi else m.mem a,
                          rsi := m.rsi + 1, rdi := m.rdi + 1, rcx := m.rcx - 1,
                          rd := m.rsi :: m.rd, wr := m.rdi :: m.wr }
  | rfault {m o} : m.st = .running → I.code[m.pc]? = some .repMovsb → m.rcx ≠ 0 →
      o ≠ .ok → Acc E m.ac m.rsi o →
      Step E I m (trap I o m.rsi { m with rd := m.rsi :: m.rd })
  | wfault {m o} : m.st = .running → I.code[m.pc]? = some .repMovsb → m.rcx ≠ 0 →
      o ≠ .ok → Acc E m.ac m.rdi o →
      Step E I m (trap I o m.rdi { m with rd := m.rsi :: m.rd, wr := m.rdi :: m.wr })

/-- A run of `k` steps. -/
inductive Run (E : Env) (I : Image) : Nat → Machine → Machine → Prop where
  | refl (m) : Run E I 0 m m
  | next {k a b c} : Run E I k a b → Step E I b c → Run E I (k + 1) a c

/-- Only a running machine steps. -/
theorem Step.running {E : Env} {I : Image} {m m' : Machine} (h : Step E I m m') :
    m.st = .running := by
  cases h <;> assumption

/-! ## The program -/

/-- The two raw copies and their `.uaccess_fixup`: what
uaccess_gen.lean prints as hal/uaccess_site.S. -/
def image : Image :=
  { code := [.movRcxRdx, .jnsmap 3, .stac, .repMovsb, .jnsmap 6, .clac, .movRaxRcx, .ret,
             .movRcxRdx, .jnsmap 11, .stac, .repMovsb, .jnsmap 14, .clac, .movRaxRcx, .ret],
    table := [(3, 4), (11, 12)] }

/-- `uaccess_copy_in_raw` and `uaccess_copy_out_raw`. -/
def copyIn : Nat := 0
def copyOut : Nat := 8

/-- An image has a raw copy at `b`, and its table lands a user-address
fault at the copy's REP MOVSB on the instruction after it. -/
structure Routine (I : Image) (b : Nat) : Prop where
  i0 : I.code[b]? = some .movRcxRdx
  i1 : I.code[b + 1]? = some (.jnsmap (b + 3))
  i2 : I.code[b + 2]? = some .stac
  i3 : I.code[b + 3]? = some .repMovsb
  i4 : I.code[b + 4]? = some (.jnsmap (b + 6))
  i5 : I.code[b + 5]? = some .clac
  i6 : I.code[b + 6]? = some .movRaxRcx
  i7 : I.code[b + 7]? = some .ret
  fix : ∀ cr2, cr2 < USER_TOP → fixup I.table cr2 (b + 3) = some (b + 4)

theorem routine_in : Routine image copyIn where
  i0 := rfl
  i1 := rfl
  i2 := rfl
  i3 := rfl
  i4 := rfl
  i5 := rfl
  i6 := rfl
  i7 := rfl
  fix := by
    intro cr2 h
    have : ¬ USER_TOP ≤ cr2 := by omega
    simp [fixup, image, copyIn, this]

theorem routine_out : Routine image copyOut where
  i0 := rfl
  i1 := rfl
  i2 := rfl
  i3 := rfl
  i4 := rfl
  i5 := rfl
  i6 := rfl
  i7 := rfl
  fix := by
    intro cr2 h
    have : ¬ USER_TOP ≤ cr2 := by omega
    simp [fixup, image, copyOut, this]

/-! ## The call and its precondition -/

/-- One side of a copy: `[x, x + n)` inside the user half, or a mapped
kernel buffer. -/
def Side (E : Env) (x n : Nat) : Prop :=
  x + n ≤ USER_TOP ∨ (KERNEL_BASE ≤ x ∧ ∀ a, x ≤ a → a < x + n → E.kmap a = true)

/-- What a caller of a raw copy owes: each side a checked user range
or its own mapped buffer, and the two apart. -/
structure Pre (E : Env) (src dst n : Nat) : Prop where
  hsrc : Side E src n
  hdst : Side E dst n
  apart : src + n ≤ dst ∨ dst + n ≤ src

/-- The state at the call `raw(dst, src, n)`: the System V registers,
AC clear (IA32_FMASK at the syscall entry; CLAC at every landing). -/
structure Entry (b n src dst : Nat) (m0 : Nat → Nat) (m : Machine) : Prop where
  st : m.st = .running
  pc : m.pc = b
  rdx : m.rdx = n
  rsi : m.rsi = src
  rdi : m.rdi = dst
  mem : m.mem = m0
  ac : m.ac = false
  rd : m.rd = []
  wr : m.wr = []
  faults : m.faults = []

universe u

theorem ifP {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]
theorem ifN {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-- Memory after the first `d` bytes of the copy. -/
def copied (m0 : Nat → Nat) (src dst d : Nat) : Nat → Nat :=
  fun a => if dst ≤ a ∧ a < dst + d then m0 (src + (a - dst)) else m0 a

theorem copied_zero (m0 : Nat → Nat) (src dst : Nat) : copied m0 src dst 0 = m0 := by
  funext a
  have : ¬ (dst ≤ a ∧ a < dst + 0) := by omega
  simp only [copied]
  rw [ifN this]

/-- A fault on a side of a checked copy is a page fault on a user
address: a mapped kernel buffer does not fault, and no address of
either kind is outside the two halves. -/
theorem Side.fault {E : Env} {x n a : Nat} {ac : Bool} {o : Out} (h : Side E x n)
    (h1 : x ≤ a) (h2 : a < x + n) (ho : o ≠ .ok) (ha : Acc E ac a o) :
    o = .pf ∧ a < USER_TOP := by
  have hk : USER_TOP ≤ KERNEL_BASE := by decide
  cases o with
  | ok => exact absurd rfl ho
  | pf =>
    refine ⟨rfl, ?_⟩
    rcases ha with ha | ⟨ha, hm⟩
    · exact ha
    · rcases h with h | ⟨_, h⟩
      · omega
      · rw [h a h1 h2] at hm; cases hm
  | gp =>
    rcases h with h | ⟨h, _⟩
    · have := ha.1; omega
    · have := ha.2; omega

/-! ## The invariant -/

/-- The copy in progress: `n - rcx` bytes done. -/
structure Mid (n src dst : Nat) (m0 : Nat → Nat) (m : Machine) : Prop where
  le : m.rcx ≤ n
  rsi : m.rsi = src + (n - m.rcx)
  rdi : m.rdi = dst + (n - m.rcx)
  mem : m.mem = copied m0 src dst (n - m.rcx)
  rd : ∀ a ∈ m.rd, src ≤ a ∧ a < src + n
  wr : ∀ a ∈ m.wr, dst ≤ a ∧ a < dst + n

theorem Mid.congr {n src dst : Nat} {m0 : Nat → Nat} {m m' : Machine} (h : Mid n src dst m0 m)
    (h1 : m'.rcx = m.rcx) (h2 : m'.rsi = m.rsi) (h3 : m'.rdi = m.rdi) (h4 : m'.mem = m.mem)
    (h5 : m'.rd = m.rd) (h6 : m'.wr = m.wr) : Mid n src dst m0 m' :=
  ⟨h1 ▸ h.le, by rw [h1, h2]; exact h.rsi, by rw [h1, h3]; exact h.rdi,
   by rw [h1, h4]; exact h.mem, by rw [h5]; exact h.rd, by rw [h6]; exact h.wr⟩

/-- After the site: it fell through with nothing left, or one fault
was landed with bytes left, on a user address, at the byte the
source or the destination pointer names. -/
def Landed (m : Machine) : Prop :=
  (m.faults = [] ∧ m.rcx = 0) ∨
  (∃ a, m.faults = [a] ∧ m.rcx ≠ 0 ∧ a < USER_TOP ∧ (a = m.rsi ∨ a = m.rdi))

theorem Landed.congr {m m' : Machine} (h : Landed m) (h1 : m'.rcx = m.rcx)
    (h2 : m'.rsi = m.rsi) (h3 : m'.rdi = m.rdi) (h4 : m'.faults = m.faults) : Landed m' := by
  unfold Landed
  rw [h1, h2, h3, h4]
  exact h

/-- The invariant of a copy called at `b`, by pc. -/
def Inv (E : Env) (b n src dst : Nat) (m0 : Nat → Nat) (m : Machine) : Prop :=
  match m.st with
  | .panicked => False
  | .returned => Mid n src dst m0 m ∧ Landed m ∧ m.ac = false ∧ m.rax = m.rcx
  | .running =>
    (m.pc = b ∧ m.rdx = n ∧ m.rsi = src ∧ m.rdi = dst ∧ m.mem = m0 ∧ m.ac = false ∧
      m.rd = [] ∧ m.wr = [] ∧ m.faults = []) ∨
    (m.pc = b + 1 ∧ Mid n src dst m0 m ∧ m.rcx = n ∧ m.ac = false ∧ m.faults = []) ∨
    (m.pc = b + 2 ∧ Mid n src dst m0 m ∧ m.rcx = n ∧ m.ac = false ∧ m.faults = [] ∧
      E.smap = true) ∨
    (m.pc = b + 3 ∧ Mid n src dst m0 m ∧ m.ac = E.smap ∧ m.faults = []) ∨
    (m.pc = b + 4 ∧ Mid n src dst m0 m ∧ Landed m ∧ m.ac = E.smap) ∨
    (m.pc = b + 5 ∧ Mid n src dst m0 m ∧ Landed m ∧ E.smap = true) ∨
    (m.pc = b + 6 ∧ Mid n src dst m0 m ∧ Landed m ∧ m.ac = false) ∨
    (m.pc = b + 7 ∧ Mid n src dst m0 m ∧ Landed m ∧ m.ac = false ∧ m.rax = m.rcx)

theorem Entry.inv {E : Env} {b n src dst : Nat} {m0 : Nat → Nat} {m : Machine}
    (h : Entry b n src dst m0 m) : Inv E b n src dst m0 m := by
  simp only [Inv, h.st]
  exact Or.inl ⟨h.pc, h.rdx, h.rsi, h.rdi, h.mem, h.ac, h.rd, h.wr, h.faults⟩

/-- One more byte: the invariant of the copy across an iteration. -/
theorem Mid.byte {E : Env} {n src dst : Nat} {m0 : Nat → Nat} {m : Machine}
    (P : Pre E src dst n) (h : Mid n src dst m0 m) (hc : m.rcx ≠ 0) :
    Mid n src dst m0
      { m with mem := fun a => if a = m.rdi then m.mem m.rsi else m.mem a,
               rsi := m.rsi + 1, rdi := m.rdi + 1, rcx := m.rcx - 1,
               rd := m.rsi :: m.rd, wr := m.rdi :: m.wr } := by
  have hle := h.le
  have hap := P.apart
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show m.rcx - 1 ≤ n
    omega
  · show m.rsi + 1 = src + (n - (m.rcx - 1))
    rw [h.rsi]; omega
  · show m.rdi + 1 = dst + (n - (m.rcx - 1))
    rw [h.rdi]; omega
  · show (fun a => if a = m.rdi then m.mem m.rsi else m.mem a) = copied m0 src dst (n - (m.rcx - 1))
    funext a
    rw [h.mem, h.rsi, h.rdi]
    simp only [copied]
    have hs : ¬ (dst ≤ src + (n - m.rcx) ∧ src + (n - m.rcx) < dst + (n - m.rcx)) := by omega
    rw [ifN hs]
    by_cases ha : a = dst + (n - m.rcx)
    · have hd : dst ≤ a ∧ a < dst + (n - (m.rcx - 1)) := by omega
      rw [ifP ha, ifP hd, ha]
      congr 1
      omega
    · rw [ifN ha]
      by_cases hd : dst ≤ a ∧ a < dst + (n - m.rcx)
      · have hd' : dst ≤ a ∧ a < dst + (n - (m.rcx - 1)) := by omega
        rw [ifP hd, ifP hd']
      · have hd' : ¬ (dst ≤ a ∧ a < dst + (n - (m.rcx - 1))) := by omega
        rw [ifN hd, ifN hd']
  · intro a ha
    rcases List.mem_cons.1 ha with ha | ha
    · rw [ha, h.rsi]; omega
    · exact h.rd a ha
  · intro a ha
    rcases List.mem_cons.1 ha with ha | ha
    · rw [ha, h.rdi]; omega
    · exact h.wr a ha

theorem Mid.start {n src dst : Nat} {m0 : Nat → Nat} {m : Machine} (h1 : m.rcx = n)
    (h2 : m.rsi = src) (h3 : m.rdi = dst) (h4 : m.mem = m0) (h5 : m.rd = []) (h6 : m.wr = []) :
    Mid n src dst m0 m := by
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
  · rw [h4, h1, Nat.sub_self, copied_zero]
  · intro a ha; rw [h5] at ha; cases ha
  · intro a ha; rw [h6] at ha; cases ha

/-- An iteration that faults: the pointers were tried, nothing moved. -/
theorem Mid.touch {n src dst : Nat} {m0 : Nat → Nat} {m m' : Machine} (h : Mid n src dst m0 m)
    (hc : m.rcx ≠ 0) (h1 : m'.rcx = m.rcx) (h2 : m'.rsi = m.rsi) (h3 : m'.rdi = m.rdi)
    (h4 : m'.mem = m.mem) (h5 : ∀ a ∈ m'.rd, a = m.rsi ∨ a ∈ m.rd)
    (h6 : ∀ a ∈ m'.wr, a = m.rdi ∨ a ∈ m.wr) : Mid n src dst m0 m' := by
  have hle := h.le
  refine ⟨h1 ▸ h.le, by rw [h1, h2]; exact h.rsi, by rw [h1, h3]; exact h.rdi,
          by rw [h1, h4]; exact h.mem, ?_, ?_⟩
  · intro a ha
    rcases h5 a ha with ha | ha
    · rw [ha, h.rsi]; omega
    · exact h.rd a ha
  · intro a ha
    rcases h6 a ha with ha | ha
    · rw [ha, h.rdi]; omega
    · exact h.wr a ha

/-- The trap at a routine's site, for a user address: its landing. -/
theorem trap_fix {I : Image} {b a : Nat} {m : Machine} (R : Routine I b) (hp : m.pc = b + 3)
    (ha : a < USER_TOP) :
    trap I .pf a m = { m with pc := b + 4, faults := a :: m.faults } := by
  simp only [trap, hp, R.fix a ha]

set_option hygiene false in
/-- Close the cases whose pc holds another instruction: `hc` is the
step's instruction, `hp` the case's pc. -/
macro "kill" : tactic =>
  `(tactic| (rw [hp] at hc
             simp only [R.i0, R.i1, R.i2, R.i3, R.i4, R.i5, R.i6, R.i7, Option.some.injEq,
                        reduceCtorEq, Instr.jnsmap.injEq] at hc))

/-- Every step of a checked copy keeps the invariant. -/
theorem inv_step {E : Env} {I : Image} {b n src dst : Nat} {m0 : Nat → Nat} {m m' : Machine}
    (R : Routine I b) (P : Pre E src dst n) (hi : Inv E b n src dst m0 m)
    (hs : Step E I m m') : Inv E b n src dst m0 m' := by
  cases hs with
  | mov hr hc =>
    simp only [Inv, hr] at hi ⊢
    rcases hi with ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ <;> kill
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    exact Or.inr (Or.inl ⟨by rw [hp], Mid.start h1 h2 h3 h4 h6 h7, h1, h5, h8⟩)
  | jn hr hc =>
    simp only [Inv, hr] at hi ⊢
    rcases hi with ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ <;> kill
    · obtain ⟨h1, h2, h3, h4⟩ := h
      subst hc
      by_cases hsm : E.smap = true
      · rw [ifP hsm]
        exact Or.inr (Or.inr (Or.inl ⟨by rw [hp], h1.congr rfl rfl rfl rfl rfl rfl, h2, h3, h4, hsm⟩))
      · rw [ifN hsm]
        have hf : E.smap = false := by simpa using hsm
        exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨rfl, h1.congr rfl rfl rfl rfl rfl rfl, by rw [hf]; exact h3, h4⟩)))
    · obtain ⟨h1, h2, h3⟩ := h
      subst hc
      by_cases hsm : E.smap = true
      · rw [ifP hsm]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by rw [hp], h1.congr rfl rfl rfl rfl rfl rfl, h2.congr rfl rfl rfl rfl, hsm⟩)))))
      · rw [ifN hsm]
        have hf : E.smap = false := by simpa using hsm
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨rfl, h1.congr rfl rfl rfl rfl rfl rfl, h2.congr rfl rfl rfl rfl,
           by rw [← hf]; exact h3⟩))))))
  | stac hr hc =>
    simp only [Inv, hr] at hi ⊢
    rcases hi with ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ <;> kill
    obtain ⟨h1, _, _, h4, h5⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by rw [hp], h1.congr rfl rfl rfl rfl rfl rfl, h5.symm, h4⟩)))
  | clac hr hc =>
    simp only [Inv, hr] at hi ⊢
    rcases hi with ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ <;> kill
    obtain ⟨h1, h2, _⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by rw [hp], h1.congr rfl rfl rfl rfl rfl rfl, h2.congr rfl rfl rfl rfl, trivial⟩))))))
  | rax hr hc =>
    simp only [Inv, hr] at hi ⊢
    rcases hi with ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ <;> kill
    obtain ⟨h1, h2, h3⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨by rw [hp], h1.congr rfl rfl rfl rfl rfl rfl, h2.congr rfl rfl rfl rfl, h3, trivial⟩))))))
  | ret hr hc =>
    simp only [Inv, hr] at hi
    simp only [Inv]
    rcases hi with ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ <;> kill
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h1.congr rfl rfl rfl rfl rfl rfl, h2.congr rfl rfl rfl rfl, h3, h4⟩
  | done hr hc h0 =>
    simp only [Inv, hr] at hi ⊢
    rcases hi with ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ <;> kill
    obtain ⟨h1, h2, h3⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by rw [hp], h1.congr rfl rfl rfl rfl rfl rfl, Or.inl ⟨h3, h0⟩, h2⟩))))
  | byte hr hc h0 _ _ =>
    simp only [Inv, hr] at hi ⊢
    rcases hi with ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ <;> kill
    obtain ⟨h1, h2, h3⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, (h1.byte P h0).congr rfl rfl rfl rfl rfl rfl, h2, h3⟩)))
  | rfault hr hc h0 ho ha =>
    simp only [Inv, hr] at hi
    rcases hi with ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ <;> kill
    obtain ⟨h1, h2, h3⟩ := h
    have hle := h1.le
    obtain ⟨rfl, hlt⟩ := P.hsrc.fault (a := m.rsi) (by rw [h1.rsi]; omega)
      (by rw [h1.rsi]; omega) ho ha
    rw [trap_fix R (show ({ m with rd := m.rsi :: m.rd } : Machine).pc = b + 3 from hp) hlt]
    simp only [Inv, hr]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨trivial, h1.touch h0 rfl rfl rfl rfl (fun a ha => List.mem_cons.1 ha) (fun a ha => Or.inr ha),
       Or.inr ⟨m.rsi, by rw [h3], h0, hlt, Or.inl rfl⟩, h2⟩))))
  | wfault hr hc h0 ho ha =>
    simp only [Inv, hr] at hi
    rcases hi with ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ <;> kill
    obtain ⟨h1, h2, h3⟩ := h
    have hle := h1.le
    obtain ⟨rfl, hlt⟩ := P.hdst.fault (a := m.rdi) (by rw [h1.rdi]; omega)
      (by rw [h1.rdi]; omega) ho ha
    rw [trap_fix R (show ({ m with rd := m.rsi :: m.rd, wr := m.rdi :: m.wr } : Machine).pc = b + 3
      from hp) hlt]
    simp only [Inv, hr]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨trivial, h1.touch h0 rfl rfl rfl rfl (fun a ha => List.mem_cons.1 ha)
         (fun a ha => List.mem_cons.1 ha),
       Or.inr ⟨m.rdi, by rw [h3], h0, hlt, Or.inr rfl⟩, h2⟩))))

/-! ## The bound -/

/-- The fixed part of a copy's step count: the seven instructions
around the bytes and the site's last look at `rcx`. -/
def COPY_STEPS : Nat := 8

/-- Steps left, at most: a ranking every step lowers. -/
def fuel (b n : Nat) (m : Machine) : Nat :=
  match m.st with
  | .running =>
    if m.pc = b then n + 8 else if m.pc = b + 1 then n + 7 else if m.pc = b + 2 then n + 6
    else if m.pc = b + 3 then m.rcx + 5 else b + 8 - m.pc
  | _ => 0

set_option hygiene false in
/-- The ranking at the case's pc against the step's result. -/
macro "burn" : tactic =>
  `(tactic| (simp only [fuel, hr, hp]
             repeat' split
             all_goals first | omega | simp_all))

/-- Every step of a checked copy lowers the ranking: a landed fault
goes on to the return, never back to the site. -/
theorem fuel_step {E : Env} {I : Image} {b n src dst : Nat} {m0 : Nat → Nat} {m m' : Machine}
    (R : Routine I b) (P : Pre E src dst n) (hi : Inv E b n src dst m0 m)
    (hs : Step E I m m') : fuel b n m' < fuel b n m := by
  cases hs with
  | mov hr hc | stac hr hc | clac hr hc | rax hr hc | ret hr hc =>
    simp only [Inv, hr] at hi
    rcases hi with ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ <;> kill
    all_goals burn
  | jn hr hc =>
    simp only [Inv, hr] at hi
    rcases hi with ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ <;> kill
    all_goals (have hle := h.1.le; subst hc; burn)
  | done hr hc h0 | byte hr hc h0 _ _ =>
    simp only [Inv, hr] at hi
    rcases hi with ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ <;> kill
    all_goals burn
  | rfault hr hc h0 ho ha =>
    simp only [Inv, hr] at hi
    rcases hi with ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ <;> kill
    have hle := h.1.le
    obtain ⟨rfl, hlt⟩ := P.hsrc.fault (a := m.rsi) (by rw [h.1.rsi]; omega)
      (by rw [h.1.rsi]; omega) ho ha
    rw [trap_fix R (show ({ m with rd := m.rsi :: m.rd } : Machine).pc = b + 3 from hp) hlt]
    burn
  | wfault hr hc h0 ho ha =>
    simp only [Inv, hr] at hi
    rcases hi with ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ <;> kill
    have hle := h.1.le
    obtain ⟨rfl, hlt⟩ := P.hdst.fault (a := m.rdi) (by rw [h.1.rdi]; omega)
      (by rw [h.1.rdi]; omega) ho ha
    rw [trap_fix R (show ({ m with rd := m.rsi :: m.rd, wr := m.rdi :: m.wr } : Machine).pc = b + 3
      from hp) hlt]
    burn

/-- The invariant and the ranking along a run. -/
theorem run_inv {E : Env} {I : Image} {b n src dst k : Nat} {m0 : Nat → Nat} {m m' : Machine}
    (R : Routine I b) (P : Pre E src dst n) (hi : Inv E b n src dst m0 m)
    (hr : Run E I k m m') : Inv E b n src dst m0 m' ∧ k + fuel b n m' ≤ fuel b n m := by
  induction hr with
  | refl => exact ⟨hi, by omega⟩
  | next _ hs ih =>
    have ih := ih hi
    have := fuel_step R P ih.1 hs
    exact ⟨inv_step R P ih.1 hs, by omega⟩

/-! ## The theorems -/

/-- What the invariant says of every state: no panic, and the copy
not begun or in progress. -/
theorem Inv.split {E : Env} {b n src dst : Nat} {m0 : Nat → Nat} {m : Machine}
    (h : Inv E b n src dst m0 m) :
    m.st ≠ .panicked ∧ ((m.mem = m0 ∧ m.rd = [] ∧ m.wr = []) ∨ Mid n src dst m0 m) := by
  unfold Inv at h
  split at h
  · exact h.elim
  · rename_i hst
    exact ⟨by rw [hst]; decide, Or.inr h.1⟩
  · rename_i hst
    refine ⟨by rw [hst]; decide, ?_⟩
    rcases h with h | h | h | h | h | h | h | h
    · exact Or.inl ⟨h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
    all_goals exact Or.inr h.2.1

/-- A checked copy is safe at every step, whatever faults: the kernel
does not panic; every read through a pointer is in `[src, src + n)`
and every write in `[dst, dst + n)`; memory outside `[dst, dst + n)`
is untouched. With the user side below USER_TOP (`Pre`), a copy in
reads no kernel byte as user data and a copy out writes no kernel
byte but none at all outside the range. -/
theorem copy_safe {E : Env} {I : Image} {b n src dst k : Nat} {m0 : Nat → Nat} {m m' : Machine}
    (R : Routine I b) (P : Pre E src dst n) (he : Entry b n src dst m0 m)
    (hr : Run E I k m m') :
    m'.st ≠ .panicked ∧ (∀ a ∈ m'.rd, src ≤ a ∧ a < src + n) ∧
    (∀ a ∈ m'.wr, dst ≤ a ∧ a < dst + n) ∧
    (∀ a, ¬ (dst ≤ a ∧ a < dst + n) → m'.mem a = m0 a) := by
  obtain ⟨hst, h | h⟩ := (run_inv R P he.inv hr).1.split
  · refine ⟨hst, ?_, ?_, ?_⟩
    · intro a ha; rw [h.2.1] at ha; cases ha
    · intro a ha; rw [h.2.2] at ha; cases ha
    · intro a _; rw [h.1]
  · refine ⟨hst, h.rd, h.wr, ?_⟩
    intro a ha
    have hle := h.le
    have : ¬ (dst ≤ a ∧ a < dst + (n - m'.rcx)) := by omega
    rw [h.mem]
    simp only [copied]
    rw [ifN this]

/-- A checked copy that returns has completed or reports its residue:
`rax` is the count not copied, the first `n - rax` bytes are copied
and nothing else changed, AC is clear, and `rax` is 0 with no fault
taken or not 0 with one fault landed, a page fault on a user address
at the first byte not copied. -/
theorem copy_returns {E : Env} {I : Image} {b n src dst k : Nat} {m0 : Nat → Nat}
    {m m' : Machine} (R : Routine I b) (P : Pre E src dst n) (he : Entry b n src dst m0 m)
    (hr : Run E I k m m') (hret : m'.st = .returned) :
    m'.rax ≤ n ∧ m'.mem = copied m0 src dst (n - m'.rax) ∧ m'.ac = false ∧
    ((m'.rax = 0 ∧ m'.faults = []) ∨
     (m'.rax ≠ 0 ∧ ∃ a, m'.faults = [a] ∧ a < USER_TOP ∧
        (a = src + (n - m'.rax) ∨ a = dst + (n - m'.rax)))) := by
  have hi := (run_inv R P he.inv hr).1
  simp only [Inv, hret] at hi
  obtain ⟨hm, hl, hac, hrax⟩ := hi
  rw [hrax]
  refine ⟨hm.le, hm.mem, hac, ?_⟩
  rcases hl with ⟨hf, h0⟩ | ⟨a, hf, h0, hlt, ha⟩
  · exact Or.inl ⟨h0, hf⟩
  · refine Or.inr ⟨h0, a, hf, hlt, ?_⟩
    rw [← hm.rsi, ← hm.rdi]
    exact ha

/-- A checked copy ends within `n + COPY_STEPS` steps. -/
theorem copy_bounded {E : Env} {I : Image} {b n src dst k : Nat} {m0 : Nat → Nat}
    {m m' : Machine} (R : Routine I b) (P : Pre E src dst n) (he : Entry b n src dst m0 m)
    (hr : Run E I k m m') : k ≤ n + COPY_STEPS := by
  have h := (run_inv R P he.inv hr).2
  have h0 : fuel b n m = n + 8 := by simp [fuel, he.st, he.pc]
  rw [h0] at h
  unfold COPY_STEPS
  omega

/-- info: 'Arch.Uaccess.copy_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms copy_safe
/-- info: 'Arch.Uaccess.copy_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms copy_returns
/-- info: 'Arch.Uaccess.copy_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms copy_bounded

/-! ## What the check is for

The same routine called with a source the caller did not check. -/

/-- The machine at a call: the three arguments, the rest clear. -/
def call (b n src dst : Nat) (m0 : Nat → Nat) : Machine :=
  { st := .running, pc := b, rcx := 0, rsi := src, rdi := dst, rdx := n, rax := 0, ac := false,
    mem := m0, rd := [], wr := [], faults := [] }

theorem call_entry (b n src dst : Nat) (m0 : Nat → Nat) :
    Entry b n src dst m0 (call b n src dst m0) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Step.jn_on {E : Env} {I : Image} {m : Machine} {t : Nat} (hs : E.smap = true)
    (hr : m.st = .running) (hc : I.code[m.pc]? = some (.jnsmap t)) :
    Step E I m { m with pc := m.pc + 1 } := by
  have h := Step.jn (E := E) hr hc
  rw [ifP hs] at h
  exact h

theorem Step.jn_off {E : Env} {I : Image} {m : Machine} {t : Nat} (hs : E.smap = false)
    (hr : m.st = .running) (hc : I.code[m.pc]? = some (.jnsmap t)) :
    Step E I m { m with pc := t } := by
  have h := Step.jn (E := E) hr hc
  rw [ifN (by rw [hs]; decide)] at h
  exact h

/-- Unchecked, a source between the halves: the first byte raises
#GP at CPL 0, which no table lands. A user program could stop the
kernel with one pointer. -/
theorem unchecked_panics (E : Env) {n src dst : Nat} (m0 : Nat → Nat) (hn : n ≠ 0)
    (h1 : USER_TOP ≤ src) (h2 : src < KERNEL_BASE) :
    ∃ k m', Run E image k (call copyIn n src dst m0) m' ∧ m'.st = .panicked := by
  cases hs : E.smap
  · exact ⟨_, _, .next (.next (.next (.refl _) (.mov rfl rfl)) (.jn_off hs rfl rfl))
      (.rfault (o := .gp) rfl rfl hn (by decide) ⟨h1, h2⟩), rfl⟩
  · exact ⟨_, _, .next (.next (.next (.next (.refl _) (.mov rfl rfl)) (.jn_on hs rfl rfl))
      (.stac rfl rfl)) (.rfault (o := .gp) rfl rfl hn (by decide) ⟨h1, h2⟩), rfl⟩

/-- Unchecked, a source in the kernel half that is mapped: the copy
in completes, returns 0, and the byte it delivered as user data is a
kernel byte. No fault, so nothing but the check stands in the way. -/
theorem unchecked_reads_kernel (E : Env) {src dst : Nat} (m0 : Nat → Nat)
    (hs1 : KERNEL_BASE ≤ src) (hs2 : E.kmap src = true)
    (hd1 : KERNEL_BASE ≤ dst) (hd2 : E.kmap dst = true) :
    ∃ k m', Run E image k (call copyIn 1 src dst m0) m' ∧ m'.st = .returned ∧ m'.rax = 0 ∧
      m'.rd = [src] ∧ m'.mem dst = m0 src := by
  cases hs : E.smap
  · exact ⟨_, _, .next (.next (.next (.next (.next (.next (.next (.refl _)
      (.mov rfl rfl)) (.jn_off hs rfl rfl))
      (.byte rfl rfl (show (1 : Nat) ≠ 0 by decide) (.inr ⟨hs1, hs2⟩) (.inr ⟨hd1, hd2⟩)))
      (.done rfl rfl rfl)) (.jn_off hs rfl rfl)) (.rax rfl rfl)) (.ret rfl rfl),
      rfl, rfl, rfl, ifP rfl⟩
  · exact ⟨_, _, .next (.next (.next (.next (.next (.next (.next (.next (.next (.refl _)
      (.mov rfl rfl)) (.jn_on hs rfl rfl)) (.stac rfl rfl))
      (.byte rfl rfl (show (1 : Nat) ≠ 0 by decide) (.inr ⟨hs1, hs2⟩) (.inr ⟨hd1, hd2⟩)))
      (.done rfl rfl rfl)) (.jn_on hs rfl rfl)) (.clac rfl rfl)) (.rax rfl rfl)) (.ret rfl rfl),
      rfl, rfl, rfl, ifP rfl⟩

end Arch.Uaccess
