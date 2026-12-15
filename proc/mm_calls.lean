-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Tactics
import concurrency.adaptive_spec

/-!
# proc/mm_calls.lean

The memory calls' discipline on a space that several thread groups
share (PLAN.md, m6 and x-space-entry-kinds, piece (b)): one mm lock a
space, held from a call's lookup to the vm call that relies on it.

An entry of a space's user half is of three kinds: none, untouched
(a word that is not zero and names no frame; PLAN.md, m5b) and
mapped (on a frame). The emitted `space_unmap_run` and
`space_protect` (vm/space.lean) know two: they panic on none and
take any other word to name a frame, so run on an untouched entry
they free or map a frame that is not the page's. The trusted
`space_map_zero` panics on an entry that is not none. Each takes its
caller's word, from a lookup in an earlier section of the space's
lock, for the kind of the entry. vm/space.lean proves its bad paths
dead of a test in which one CPU maps and unmaps a space's pages; in
the kernel the callers are proc/sys.c's calls, any number of threads
at once, and what keeps a lookup true until its call is the lock
they hold across both. Until m6 that lock was a thread group's, and
clone with CLONE_VM and without CLONE_THREAD puts two groups on one
space. This module is the callers as a program, proved with one
lock; proc/mm_calls_two.lean refutes it with two, and
proc/mm_calls_c.lean carries it to the lock's real bodies.

The program (`client`). `pte[v]` is the entry of page `v`: 0 none, 1
untouched, anything else mapped (the program stores 2). Every CPU,
forever, picks a page and one of five things. Four are memory calls
(`mmCall`): under the mm lock, the lookup (a section of the space's
lock that loads the entry into `x`: space_lookup, unmap_kind, the
walks of sys_mprotect and mmap_own), then by the call and by `x`:
* a map (map_zero_pages), where the lookup read none: a section
  that loads the entry again and stores untouched, or is at
  `space_bad_map` if the entry is not none (space_map_zero);
* an unmap (space_unmap_pages): where the lookup read untouched, a
  section that reads again and clears whatever is there
  (unmap_shared_run); where it read mapped, the emitted batch,
  which is at `space_bad_unmap` on none, at
  `space_bad_unmap_untouched` on untouched, and else clears;
* a protect (space_protect_user), where the lookup read anything
  but none: a first section that gives an untouched entry its
  permission in place, and, unless that section read untouched, the
  emitted `space_protect` in a second, which is at
  `space_bad_protect` on none, at `space_bad_protect_untouched` on
  untouched, and else stores the mapped word;
* a MADV_DONTNEED (space_zero_run), where the lookup read mapped: a
  section that reads again and makes a mapped entry untouched.
The fifth is a fault, under the space's lock alone and no mm lock,
as the kernel's is (space_fault): it makes an untouched entry
mapped and leaves a mapped one mapped and none none. The locks are
the adaptive lock's specification (concurrency/adaptive_spec.lean,
`absAcquire` and `absRelease`): the space's is lock 1 of the model
and the mm's lock 2.

`prog` is the program with one mm lock, the kernel since m6
(proc/mm.h: the lock is the mm's, and a space has one mm).
`progC` is `prog` with the lock's real bodies for its specification.
`progTwo` is the same text with the mm lock chosen by the CPU's
parity, a lock a group, the kernel before m6.

The invariant (`CpuOK`, `Inv`; `inv_step`, four windows). Beside
the locks' clauses: from a call's lookup to the load of its vm
call's first section, `x` is none exactly if the entry is, and the
entry is mapped if `x` is (`xok`, `xmap`); it is not "untouched if
`x` is": a fault may have touched it, which is why the calls that
looked up untouched read again in their section, as the kernel's
do. In a protect, from the first section's load to the second's,
`y` is not none and the entry is mapped unless `y` is untouched
(`ynz`, `ymapd`). What each test of a local leaves known of it
(`xeq0` to `zne1`) is a table by pc, computed from the program's
branches. The bad pcs and the dead jumps of the lock's
specification are not reached (`nobad`). A store by a memory call
is by the one holder of the mm lock, so no other CPU relies on a
lookup then; a fault's store keeps none none and mapped mapped.
Tried on executions before the proof (PLAN.md): 1500 runs of 3000
steps on two to four CPUs, every clause after every step; with two
locks `xok` fails within a run.

Proved here, for any number of CPUs:
* `one_lock_never_bad`: no reachable state of `prog` has a CPU at
  one of the kernel's three panics.
* `one_lock_never_untouched`: none has a CPU where the emitted
  `space_unmap_run` or `space_protect` is run on an untouched
  entry.
* `lookup_stands`: from a call's lookup to its vm call's load the
  entry is none exactly if the lookup read none, and mapped if the
  lookup read mapped.
In proc/mm_calls_c.lean, the first two of `progC`
(`one_lock_never_bad_c`, `one_lock_never_untouched_c`); in
proc/mm_calls_two.lean, of `progTwo` on two CPUs, a panic reached
(`two_locks_bad`) and `space_protect` run on an untouched entry
(`two_locks_untouched`, the schedule of main's third fault).

What this is and is not. A model of trusted C, bound to it by
reading (arch/x86_64/INVARIANTS.md, "proc/mm.c"): that every memory
call of proc/sys.c holds its mm's lock from its first lookup to its
last vm call, that the fork's walk holds it too, that the calls and
the fault are the only code that changes an entry's kind in a space
with a thread (exec and fork build theirs before any thread has
it), and that they change it as the program does, is read, not
proved; the program is not emitted and nothing of proc/sys.c is.
The calls of the model are one page each, where the kernel's are
runs; MAP_FIXED's replace (space_remap_zero) is the map and the
DONTNEED of the model in one call and is not a call of its own
here. The bookkeeping (the break, the mmap area's next address,
the reservations), which m6 moved to the mm with the lock so that
two groups do not hand out one address twice, is not in the model:
the lookup stands for it. Neither are the page tables
(vm/space_trim_sim.py has the trim and the fork's walk under the
one lock, on executions), the TLB (vm/space.lean) or the mm's
count (PLAN.md, p7). The semantics is sequential consistency
(model/Sem.lean). For x86-TSO the argument is model/DRF.lean's
shape and is not made a theorem here: every entry is stored inside
a section of a lock whose release is an exchange, which empties
the releasing CPU's store buffer before another CPU's section
begins. The emitted calls themselves still take an untouched word
to name a frame (x-space-entry-kinds, piece (a)): this module says
no caller under one lock gets there.
-/

set_option warningAsError true

namespace Proc.MmCalls
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

def SP : Expr := .sym "SPACE" 1
def MM : Expr := .sym "MM" 2
def NPAGES : Nat := 4
def pteOf (v : Expr) : Ref := Ref.at "pte" v

/-- A section of the space's lock that reads the entry into `x` and acts. -/
def section_ (acq rel : Stmt) (x : String) (body : Stmt) : Stmt :=
  .seq (.assign "l" SP)
  (.seq (.call "adaptive_acquire(l)" acq)
  (.seq (.load x (pteOf (.var "v")))
  (.seq body (.call "adaptive_release(l)" rel))))

/-- space_map_zero: panics on an entry that is not none; else the
untouched word. -/
def mapBody : Stmt :=
  .ite (.ne (.var "y") (.lit 0)) (.label "space_bad_map") (.store (pteOf (.var "v")) (.lit 1))
/-- unmap_shared_run, for an entry looked up untouched: reads again,
clears whatever is there. -/
def handBody : Stmt :=
  .ite (.ne (.var "y") (.lit 0)) (.store (pteOf (.var "v")) (.lit 0)) .skip
/-- space_unmap_run, for an entry looked up mapped: panics on none
today; on untouched it would take a frame that is not the page's. -/
def batchBody : Stmt :=
  .ite (.eq (.var "y") (.lit 0)) (.label "space_bad_unmap")
    (.ite (.eq (.var "y") (.lit 1)) (.label "space_bad_unmap_untouched") (.store (pteOf (.var "v")) (.lit 0)))
/-- space_protect_user's first section: an untouched entry takes the
permission in its word. -/
def protectUserBody : Stmt :=
  .ite (.eq (.var "y") (.lit 1)) (.store (pteOf (.var "v")) (.lit 1)) .skip
/-- space_protect: panics on none today; on untouched it would map a
frame that is not the page's. -/
def protectBody : Stmt :=
  .ite (.eq (.var "z") (.lit 0)) (.label "space_bad_protect")
    (.ite (.eq (.var "z") (.lit 1)) (.label "space_bad_protect_untouched") (.store (pteOf (.var "v")) (.lit 2)))
/-- space_zero_run (MADV_DONTNEED): a mapped entry untouched again;
reads again, leaves anything else. -/
def dontneedBody : Stmt :=
  .ite (.ne (.var "y") (.lit 0))
    (.ite (.ne (.var "y") (.lit 1)) (.store (pteOf (.var "v")) (.lit 1)) .skip) .skip
/-- space_fault: an untouched entry mapped, a mapped one mapped. -/
def faultBody : Stmt :=
  .ite (.ne (.var "y") (.lit 0)) (.store (pteOf (.var "v")) (.lit 2)) .skip

/-- A memory call: under the mm lock `mm`, the lookup and then, by
the call and by what the lookup read, the vm call. -/
def mmCall (acq rel : Stmt) (mm : Expr) : Stmt :=
  .seq (.assign "l" mm) (.seq (.call "adaptive_acquire(l)" acq)
  (.seq (section_ acq rel "x" .skip)
  (.seq (.ite (.eq (.var "op") (.lit 0))
          (.ite (.eq (.var "x") (.lit 0)) (section_ acq rel "y" mapBody) .skip)
          (.ite (.eq (.var "op") (.lit 1))
            (.ite (.ne (.var "x") (.lit 0))
              (.ite (.eq (.var "x") (.lit 1)) (section_ acq rel "y" handBody) (section_ acq rel "y" batchBody))
              .skip)
            (.ite (.eq (.var "op") (.lit 2))
              (.ite (.ne (.var "x") (.lit 0))
                (.seq (section_ acq rel "y" protectUserBody)
                      (.ite (.ne (.var "y") (.lit 1)) (section_ acq rel "z" protectBody) .skip))
                .skip)
              (.ite (.ne (.var "x") (.lit 0))
                (.ite (.ne (.var "x") (.lit 1)) (section_ acq rel "y" dontneedBody) .skip)
                .skip))))
  (.seq (.assign "l" mm) (.call "adaptive_release(l)" rel)))))

def client (acq rel : Stmt) (mm : Expr) : Stmt :=
  .seq initCpu
    (.«while» .tt
      (.seq (.choose "op" (.lit 5))
      (.seq (.choose "v" (.lit NPAGES))
            (.ite (.ne (.var "op") (.lit 4)) (mmCall acq rel mm) (section_ acq rel "y" faultBody)))))

/-- One mm lock a space, the locks by their specification. -/
def prog : List Instr := compile (client absAcquire absRelease MM) 0
/-- A lock a group: the mm lock is 2 or 3 by the CPU's parity. -/
def progTwo : List Instr := compile (client absAcquire absRelease (.add (.lit 2) (.mod .cpu (.lit 2)))) 0

set_option maxRecDepth 8000 in
theorem prog_eq : prog =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 159,   -- 2
      .choose "op" (.lit 5),   -- 3
      .choose "v" (.lit 4),   -- 4
      .br (.ne (.var "op") (.lit 4)) 144,   -- 5
      .assign "l" (.sym "MM" 2),   -- 6
      .assign "me" .cpu,   -- 7
      .load "self" (Ref.at "current" (.var "me")),   -- 8
      .br .tt 15,   -- 9
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 10
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 14,   -- 11
      .jmp 15,   -- 12
      .jmp 14,   -- 13
      .jmp 9,   -- 14
      .assign "l" (.sym "SPACE" 1),   -- 15
      .assign "me" .cpu,   -- 16
      .load "self" (Ref.at "current" (.var "me")),   -- 17
      .br .tt 24,   -- 18
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 19
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 23,   -- 20
      .jmp 24,   -- 21
      .jmp 23,   -- 22
      .jmp 18,   -- 23
      .load "x" (Ref.at "pte" (.var "v")),   -- 24
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 25
      .br (.eq (.var "op") (.lit 0)) 45,   -- 26
      .br (.eq (.var "x") (.lit 0)) 44,   -- 27
      .assign "l" (.sym "SPACE" 1),   -- 28
      .assign "me" .cpu,   -- 29
      .load "self" (Ref.at "current" (.var "me")),   -- 30
      .br .tt 37,   -- 31
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 32
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 36,   -- 33
      .jmp 37,   -- 34
      .jmp 36,   -- 35
      .jmp 31,   -- 36
      .load "y" (Ref.at "pte" (.var "v")),   -- 37
      .br (.ne (.var "y") (.lit 0)) 41,   -- 38
      .label "space_bad_map",   -- 39
      .jmp 42,   -- 40
      .store (Ref.at "pte" (.var "v")) (.lit 1),   -- 41
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 42
      .jmp 44,   -- 43
      .jmp 141,   -- 44
      .br (.eq (.var "op") (.lit 1)) 83,   -- 45
      .br (.ne (.var "x") (.lit 0)) 82,   -- 46
      .br (.eq (.var "x") (.lit 1)) 63,   -- 47
      .assign "l" (.sym "SPACE" 1),   -- 48
      .assign "me" .cpu,   -- 49
      .load "self" (Ref.at "current" (.var "me")),   -- 50
      .br .tt 57,   -- 51
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 52
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 56,   -- 53
      .jmp 57,   -- 54
      .jmp 56,   -- 55
      .jmp 51,   -- 56
      .load "y" (Ref.at "pte" (.var "v")),   -- 57
      .br (.ne (.var "y") (.lit 0)) 61,   -- 58
      .store (Ref.at "pte" (.var "v")) (.lit 0),   -- 59
      .jmp 61,   -- 60
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 61
      .jmp 81,   -- 62
      .assign "l" (.sym "SPACE" 1),   -- 63
      .assign "me" .cpu,   -- 64
      .load "self" (Ref.at "current" (.var "me")),   -- 65
      .br .tt 72,   -- 66
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 67
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 71,   -- 68
      .jmp 72,   -- 69
      .jmp 71,   -- 70
      .jmp 66,   -- 71
      .load "y" (Ref.at "pte" (.var "v")),   -- 72
      .br (.eq (.var "y") (.lit 0)) 76,   -- 73
      .label "space_bad_unmap",   -- 74
      .jmp 80,   -- 75
      .br (.eq (.var "y") (.lit 1)) 79,   -- 76
      .label "space_bad_unmap_untouched",   -- 77
      .jmp 80,   -- 78
      .store (Ref.at "pte" (.var "v")) (.lit 0),   -- 79
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 80
      .jmp 82,   -- 81
      .jmp 141,   -- 82
      .br (.eq (.var "op") (.lit 2)) 121,   -- 83
      .br (.ne (.var "x") (.lit 0)) 120,   -- 84
      .assign "l" (.sym "SPACE" 1),   -- 85
      .assign "me" .cpu,   -- 86
      .load "self" (Ref.at "current" (.var "me")),   -- 87
      .br .tt 94,   -- 88
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 89
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 93,   -- 90
      .jmp 94,   -- 91
      .jmp 93,   -- 92
      .jmp 88,   -- 93
      .load "y" (Ref.at "pte" (.var "v")),   -- 94
      .br (.eq (.var "y") (.lit 1)) 98,   -- 95
      .store (Ref.at "pte" (.var "v")) (.lit 1),   -- 96
      .jmp 98,   -- 97
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 98
      .br (.ne (.var "y") (.lit 1)) 119,   -- 99
      .assign "l" (.sym "SPACE" 1),   -- 100
      .assign "me" .cpu,   -- 101
      .load "self" (Ref.at "current" (.var "me")),   -- 102
      .br .tt 109,   -- 103
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 104
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 108,   -- 105
      .jmp 109,   -- 106
      .jmp 108,   -- 107
      .jmp 103,   -- 108
      .load "z" (Ref.at "pte" (.var "v")),   -- 109
      .br (.eq (.var "z") (.lit 0)) 113,   -- 110
      .label "space_bad_protect",   -- 111
      .jmp 117,   -- 112
      .br (.eq (.var "z") (.lit 1)) 116,   -- 113
      .label "space_bad_protect_untouched",   -- 114
      .jmp 117,   -- 115
      .store (Ref.at "pte" (.var "v")) (.lit 2),   -- 116
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 117
      .jmp 119,   -- 118
      .jmp 120,   -- 119
      .jmp 141,   -- 120
      .br (.ne (.var "x") (.lit 0)) 141,   -- 121
      .br (.ne (.var "x") (.lit 1)) 140,   -- 122
      .assign "l" (.sym "SPACE" 1),   -- 123
      .assign "me" .cpu,   -- 124
      .load "self" (Ref.at "current" (.var "me")),   -- 125
      .br .tt 132,   -- 126
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 127
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 131,   -- 128
      .jmp 132,   -- 129
      .jmp 131,   -- 130
      .jmp 126,   -- 131
      .load "y" (Ref.at "pte" (.var "v")),   -- 132
      .br (.ne (.var "y") (.lit 0)) 138,   -- 133
      .br (.ne (.var "y") (.lit 1)) 137,   -- 134
      .store (Ref.at "pte" (.var "v")) (.lit 1),   -- 135
      .jmp 137,   -- 136
      .jmp 138,   -- 137
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 138
      .jmp 140,   -- 139
      .jmp 141,   -- 140
      .assign "l" (.sym "MM" 2),   -- 141
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 142
      .jmp 158,   -- 143
      .assign "l" (.sym "SPACE" 1),   -- 144
      .assign "me" .cpu,   -- 145
      .load "self" (Ref.at "current" (.var "me")),   -- 146
      .br .tt 153,   -- 147
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 148
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 152,   -- 149
      .jmp 153,   -- 150
      .jmp 152,   -- 151
      .jmp 147,   -- 152
      .load "y" (Ref.at "pte" (.var "v")),   -- 153
      .br (.ne (.var "y") (.lit 0)) 157,   -- 154
      .store (Ref.at "pte" (.var "v")) (.lit 2),   -- 155
      .jmp 157,   -- 156
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 157
      .jmp 2   -- 158
    ] := by
  decide

variable {n m : Nat} {s : Sys n}

/-- The CPU's thread owns the mm lock. -/
def holdsMM (c : Cpu) : Prop :=
  (c.pc = 11 ∧ c.l "old" = 0) ∨ c.pc = 12 ∨ (15 ≤ c.pc ∧ c.pc ≤ 142)

/-- The CPU's thread owns the space's lock. -/
def holdsSP (c : Cpu) : Prop :=
  ((c.pc = 20 ∨ c.pc = 33 ∨ c.pc = 53 ∨ c.pc = 68 ∨ c.pc = 90 ∨ c.pc = 105 ∨ c.pc = 128 ∨ c.pc = 149) ∧ c.l "old" = 0) ∨
  c.pc = 21 ∨ c.pc = 34 ∨ c.pc = 54 ∨ c.pc = 69 ∨ c.pc = 91 ∨ c.pc = 106 ∨ c.pc = 129 ∨ c.pc = 150 ∨
  (24 ≤ c.pc ∧ c.pc ≤ 25) ∨ (37 ≤ c.pc ∧ c.pc ≤ 42) ∨ (57 ≤ c.pc ∧ c.pc ≤ 61) ∨ (72 ≤ c.pc ∧ c.pc ≤ 80) ∨ (94 ≤ c.pc ∧ c.pc ≤ 98) ∨ (109 ≤ c.pc ∧ c.pc ≤ 117) ∨ (132 ≤ c.pc ∧ c.pc ≤ 138) ∨ (153 ≤ c.pc ∧ c.pc ≤ 157)

/-- The pcs at which `l` names the space's lock. -/
def inSP (p : Nat) : Prop :=
  (16 ≤ p ∧ p ≤ 25) ∨ (29 ≤ p ∧ p ≤ 42) ∨ (49 ≤ p ∧ p ≤ 61) ∨ (64 ≤ p ∧ p ≤ 80) ∨ (86 ≤ p ∧ p ≤ 98) ∨ (101 ≤ p ∧ p ≤ 117) ∨ (124 ≤ p ∧ p ≤ 138) ∨ (145 ≤ p ∧ p ≤ 157)

/-- From the lookup's load to the load of the vm call's first section:
the caller relies on `x`. -/
def relies (p : Nat) : Prop :=
  (25 ≤ p ∧ p ≤ 34) ∨ (36 ≤ p ∧ p ≤ 37) ∨ (45 ≤ p ∧ p ≤ 54) ∨ (56 ≤ p ∧ p ≤ 57) ∨ (63 ≤ p ∧ p ≤ 69) ∨ (71 ≤ p ∧ p ≤ 72) ∨ (83 ≤ p ∧ p ≤ 91) ∨ (93 ≤ p ∧ p ≤ 94) ∨ (121 ≤ p ∧ p ≤ 129) ∨ (131 ≤ p ∧ p ≤ 132)

/-- A protect, from its first section's load to its second's: the
caller relies on `y`. -/
def reliesY (p : Nat) : Prop :=
  (95 ≤ p ∧ p ≤ 106) ∨ (108 ≤ p ∧ p ≤ 109)

/-- An entry on a frame: neither none (0) nor untouched (1). -/
def mapped (w : Nat) : Prop := w ≠ 0 ∧ w ≠ 1

structure CpuOK (g : Store) (c : Cpu) : Prop where
  cur  : 1 ≤ c.pc → g "current" c.id = c.id + 1
  me   : c.pc = 8 ∨ c.pc = 17 ∨ c.pc = 30 ∨ c.pc = 50 ∨ c.pc = 65 ∨ c.pc = 87 ∨ c.pc = 102 ∨ c.pc = 125 ∨ c.pc = 146 → c.l "me" = c.id
  self : (9 ≤ c.pc ∧ c.pc ≤ 143) ∨ (147 ≤ c.pc ∧ c.pc ≤ 158) → c.l "self" = c.id + 1
  lmm  : (7 ≤ c.pc ∧ c.pc ≤ 14) ∨ c.pc = 142 → c.l "l" = 2
  lsp  : inSP c.pc → c.l "l" = 1
  hmm  : holdsMM c → g "owner" 2 = c.id + 1
  hsp  : holdsSP c → g "owner" 1 = c.id + 1
  xok  : relies c.pc → (c.l "x" = 0 ↔ g "pte" (c.l "v") = 0)
  xmap : relies c.pc → c.l "x" ≠ 0 → c.l "x" ≠ 1 → g "pte" (c.l "v") ≠ 0 ∧ g "pte" (c.l "v") ≠ 1
  ynz  : reliesY c.pc → c.l "y" ≠ 0
  ymapd : reliesY c.pc → c.l "y" ≠ 1 → g "pte" (c.l "v") ≠ 0 ∧ g "pte" (c.l "v") ≠ 1
  xeq0 : (28 ≤ c.pc ∧ c.pc ≤ 34) ∨ (36 ≤ c.pc ∧ c.pc ≤ 43) → c.l "x" = 0
  xeq1 : (48 ≤ c.pc ∧ c.pc ≤ 54) ∨ (56 ≤ c.pc ∧ c.pc ≤ 62) → c.l "x" = 1
  xne0 : c.pc = 47 ∨ (63 ≤ c.pc ∧ c.pc ≤ 69) ∨ (71 ≤ c.pc ∧ c.pc ≤ 81) ∨ (85 ≤ c.pc ∧ c.pc ≤ 91) ∨ (93 ≤ c.pc ∧ c.pc ≤ 106) ∨ (108 ≤ c.pc ∧ c.pc ≤ 119) ∨ (122 ≤ c.pc ∧ c.pc ≤ 129) ∨ (131 ≤ c.pc ∧ c.pc ≤ 140) → c.l "x" ≠ 0
  xne1 : (63 ≤ c.pc ∧ c.pc ≤ 69) ∨ (71 ≤ c.pc ∧ c.pc ≤ 80) ∨ (123 ≤ c.pc ∧ c.pc ≤ 129) ∨ (131 ≤ c.pc ∧ c.pc ≤ 139) → c.l "x" ≠ 1
  yeq0 : c.pc = 41 ∨ (74 ≤ c.pc ∧ c.pc ≤ 75) → c.l "y" = 0
  yeq1 : (77 ≤ c.pc ∧ c.pc ≤ 78) ∨ (96 ≤ c.pc ∧ c.pc ≤ 97) → c.l "y" = 1
  yne0 : (39 ≤ c.pc ∧ c.pc ≤ 40) ∨ (59 ≤ c.pc ∧ c.pc ≤ 60) ∨ c.pc = 76 ∨ c.pc = 79 ∨ (134 ≤ c.pc ∧ c.pc ≤ 137) ∨ (155 ≤ c.pc ∧ c.pc ≤ 156) → c.l "y" ≠ 0
  yne1 : c.pc = 79 ∨ (100 ≤ c.pc ∧ c.pc ≤ 106) ∨ (108 ≤ c.pc ∧ c.pc ≤ 118) ∨ (135 ≤ c.pc ∧ c.pc ≤ 136) → c.l "y" ≠ 1
  zeq0 : (111 ≤ c.pc ∧ c.pc ≤ 112) → c.l "z" = 0
  zeq1 : (114 ≤ c.pc ∧ c.pc ≤ 115) → c.l "z" = 1
  zne0 : c.pc = 113 ∨ c.pc = 116 → c.l "z" ≠ 0
  zne1 : c.pc = 116 → c.l "z" ≠ 1
  ymap : c.pc = 38 → c.l "y" = 0
  ybat : c.pc = 73 ∨ c.pc = 76 → c.l "y" ≠ 0 ∧ c.l "y" ≠ 1
  zpb  : c.pc = 110 ∨ c.pc = 113 → c.l "z" ≠ 0 ∧ c.l "z" ≠ 1
  yf   : c.pc = 154 → c.l "y" = g "pte" (c.l "v")
  yfs  : c.pc = 155 → g "pte" (c.l "v") ≠ 0
  nobad : c.pc ≠ 13 ∧ c.pc ≠ 22 ∧ c.pc ≠ 35 ∧ c.pc ≠ 39 ∧ c.pc ≠ 40 ∧ c.pc ≠ 55 ∧ c.pc ≠ 70 ∧ c.pc ≠ 74 ∧ c.pc ≠ 75 ∧ c.pc ≠ 77 ∧ c.pc ≠ 78 ∧ c.pc ≠ 92 ∧ c.pc ≠ 107 ∧ c.pc ≠ 111 ∧ c.pc ≠ 112 ∧ c.pc ≠ 114 ∧ c.pc ≠ 115 ∧ c.pc ≠ 130 ∧ c.pc ≠ 151


structure Inv (s : Sys n) : Prop where
  ids : ∀ c, (s.cpu c).id = c.val
  cpu : ∀ c, CpuOK s.g (s.cpu c)

theorem inv_init : Inv (init n) where
  ids := fun _ => rfl
  cpu := fun c => by constructor <;> simp [init, holdsMM, holdsSP, inSP, relies, reliesY]

/-- Another CPU's step keeps this CPU's clauses if it leaves alone
this CPU's `current` word, the owner words it holds, whether the
entry it relies on is none, that the entry is mapped if it was, and,
inside a fault's section, the entry itself. -/
theorem CpuOK.frame {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (hcur : g' "current" c.id = g "current" c.id)
    (hmm : holdsMM c → g' "owner" 2 = g "owner" 2)
    (hsp : holdsSP c → g' "owner" 1 = g "owner" 1)
    (hz : relies c.pc ∨ c.pc = 155 → (g' "pte" (c.l "v") = 0 ↔ g "pte" (c.l "v") = 0))
    (hm : relies c.pc ∨ reliesY c.pc → g "pte" (c.l "v") ≠ 0 ∧ g "pte" (c.l "v") ≠ 1 →
      g' "pte" (c.l "v") ≠ 0 ∧ g' "pte" (c.l "v") ≠ 1)
    (hy : c.pc = 154 → g' "pte" (c.l "v") = g "pte" (c.l "v")) : CpuOK g' c where
  cur := fun hp => by rw [hcur]; exact h.cur hp
  hmm := fun hh => by rw [hmm hh]; exact h.hmm hh
  hsp := fun hh => by rw [hsp hh]; exact h.hsp hh
  xok := fun hh => by rw [hz (Or.inl hh)]; exact h.xok hh
  xmap := fun hh h0 h1 => hm (Or.inl hh) (h.xmap hh h0 h1)
  ymapd := fun hh h1 => hm (Or.inr hh) (h.ymapd hh h1)
  yf := fun hh => by rw [hy hh]; exact h.yf hh
  yfs := fun hh => by rw [Ne, hz (Or.inr hh)]; exact h.yfs hh
  me := h.me
  self := h.self
  lmm := h.lmm
  lsp := h.lsp
  ynz := h.ynz
  xeq0 := h.xeq0
  xeq1 := h.xeq1
  xne0 := h.xne0
  xne1 := h.xne1
  yeq0 := h.yeq0
  yeq1 := h.yeq1
  yne0 := h.yne0
  yne1 := h.yne1
  zeq0 := h.zeq0
  zeq1 := h.zeq1
  zne0 := h.zne0
  zne1 := h.zne1
  ymap := h.ymap
  ybat := h.ybat
  zpb := h.zpb
  nobad := h.nobad

theorem ids_upd' (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id) :
    ∀ c, (upd s.cpu k c' c).id = c.val := by
  intro c; by_cases hck : c = k
  · subst hck; simp [upd_same, hid, h.ids]
  · simp [upd_ne _ _ _ _ hck, h.ids]

theorem id_ne (h : Inv s) {c k : Fin n} (hck : c ≠ k) : (s.cpu c).id ≠ (s.cpu k).id := by
  rw [h.ids, h.ids]; exact fun e => hck (Fin.ext e)

/-- Two holders of the mm lock are one CPU. -/
theorem mutex_mm (h : Inv s) {c k : Fin n} (hc : holdsMM (s.cpu c)) (hk : holdsMM (s.cpu k)) : c = k := by
  have h1 := (h.cpu c).hmm hc
  have h2 := (h.cpu k).hmm hk
  rw [h2, h.ids, h.ids] at h1
  exact Fin.ext (by omega)

/-- Two holders of the space's lock are one CPU. -/
theorem mutex_sp (h : Inv s) {c k : Fin n} (hc : holdsSP (s.cpu c)) (hk : holdsSP (s.cpu k)) : c = k := by
  have h1 := (h.cpu c).hsp hc
  have h2 := (h.cpu k).hsp hk
  rw [h2, h.ids, h.ids] at h1
  exact Fin.ext (by omega)

set_option hygiene false in
/-- The mover's own clauses at a pc, by arithmetic. -/
macro "own_clauses " hp:ident : tactic =>
  `(tactic| (have ⟨kcur, kme, kself, klmm, klsp, khmm, khsp, kxok, kxmap, kynz, kymapd, kxeq0, kxeq1, kxne0, kxne1, kyeq0, kyeq1, kyne0, kyne1, kzeq0, kzeq1, kzne0, kzne1, kymap, kybat, kzpb, kyf, kyfs, knobad⟩ := hk
             constructor <;>
               (try simp only [$hp:ident, holdsMM, holdsSP, inSP, relies, reliesY, upd_apply, Store.set_def,
                          String.reduceEq, ↓reduceIte, ite_true, ite_false, true_and, and_true, false_and,
                          and_false, false_or, or_false, ne_eq, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, NPAGES]
                 at kcur kme kself klmm klsp khmm khsp kxok kxmap kynz kymapd kxeq0 kxeq1 kxne0 kxne1 kyeq0 kyeq1 kyne0 kyne1 kzeq0 kzeq1 kzne0 kzne1 kymap kybat kzpb kyf kyfs knobad ⊢) <;>
               (try intros) <;> (try simp_all) <;> (try omega)))

set_option hygiene false in
/-- A pc that stores to no shared word the invariant reads. -/
macro "plain " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [curOf, ownerOf, pteOf, stateOf, cNONE]
             refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
             by_cases hck : c = k
             · rw [hck]; simp only [upd_same]
               own_clauses $hp
             · simp only [upd_ne _ _ _ _ hck]
               exact (h.cpu c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
                 (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
                 (fun _ hh => by simpa [Store.set_def] using hh) (fun _ => by simp [Store.set_def])))

set_option hygiene false in
/-- pc 0: this CPU's `current` word. -/
macro "cur_case " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [curOf, ownerOf, pteOf, stateOf, cNONE]
             refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
             by_cases hck : c = k
             · rw [hck]; simp only [upd_same]
               constructor <;>
                 first
                   | (intro hh; simp [$hp:ident, holdsMM, holdsSP, inSP, relies, reliesY, upd_apply, Store.set_def] at hh ⊢)
                   | simp [$hp:ident]
             · simp only [upd_ne _ _ _ _ hck]
               exact (h.cpu c).frame (by simp [Store.set_def, id_ne h hck]) (fun _ => by simp [Store.set_def])
                 (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
                 (fun _ hh => by simpa [Store.set_def] using hh) (fun _ => by simp [Store.set_def])))

set_option hygiene false in
/-- A lock's CAS; `$lk` is the clause that says which lock `l` names. -/
macro "cas_case " hp:ident lk:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [curOf, ownerOf, pteOf, stateOf, cNONE]
             have kself := hk.self (by omega)
             have kl := hk.$lk (by first | omega | (simp only [inSP]; omega))
             simp only [kl] at ⊢
             by_cases e : s.g "owner" ((s.cpu k).l "l") = 0
             all_goals (
               rw [kl] at e
               simp only [e, ite_true, ite_false]
               refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
               by_cases hck : c = k
               · rw [hck]; simp only [upd_same]
                 own_clauses $hp
               · simp only [upd_ne _ _ _ _ hck]
                 refine (h.cpu c).frame (by simp [Store.set_def]) (fun hh => ?_) (fun hh => ?_)
                   (fun _ => by simp [Store.set_def]) (fun _ hh => by simpa [Store.set_def] using hh)
                   (fun _ => by simp [Store.set_def])
                 · have hc := (h.cpu c).hmm hh
                   simp [Store.set_def] <;> omega
                 · have hc := (h.cpu c).hsp hh
                   simp [Store.set_def] <;> omega)))

set_option hygiene false in
/-- The release of the space's lock. -/
macro "rel_sp " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [curOf, ownerOf, pteOf, stateOf, cNONE]
             have kl := hk.lsp (by simp only [inSP]; omega)
             have ksp := hk.hsp (by simp only [holdsSP]; omega)
             simp only [kl] at ⊢
             refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
             by_cases hck : c = k
             · rw [hck]; simp only [upd_same]
               own_clauses $hp
             · simp only [upd_ne _ _ _ _ hck]
               have hne := id_ne h hck
               refine (h.cpu c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (fun hh => ?_)
                 (fun _ => by simp [Store.set_def]) (fun _ hh => by simpa [Store.set_def] using hh)
                 (fun _ => by simp [Store.set_def])
               have hc := (h.cpu c).hsp hh
               omega))

set_option hygiene false in
/-- The release of the mm lock. -/
macro "rel_mm " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [curOf, ownerOf, pteOf, stateOf, cNONE]
             have kl := hk.lmm (by omega)
             have kmm := hk.hmm (by simp only [holdsMM]; omega)
             simp only [kl] at ⊢
             refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
             by_cases hck : c = k
             · rw [hck]; simp only [upd_same]
               own_clauses $hp
             · simp only [upd_ne _ _ _ _ hck]
               have hne := id_ne h hck
               refine (h.cpu c).frame (by simp [Store.set_def]) (fun hh => ?_) (fun _ => by simp [Store.set_def])
                 (fun _ => by simp [Store.set_def]) (fun _ hh => by simpa [Store.set_def] using hh)
                 (fun _ => by simp [Store.set_def])
               have hc := (h.cpu c).hmm hh
               omega))

set_option hygiene false in
/-- A memory call's store of an entry: its CPU holds the mm lock and
the space's, so no other CPU relies on a lookup or is in a section. -/
macro "store_case " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [curOf, ownerOf, pteOf, stateOf, cNONE]
             have kmm : holdsMM (s.cpu k) := by simp only [holdsMM]; omega
             have ksp : holdsSP (s.cpu k) := by simp only [holdsSP]; omega
             refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
             by_cases hck : c = k
             · rw [hck]; simp only [upd_same]
               own_clauses $hp
             · simp only [upd_ne _ _ _ _ hck]
               refine (h.cpu c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
                 (fun _ => by simp [Store.set_def]) (fun hh => ?_) (fun hh => ?_) (fun hh => ?_)
               · rcases hh with hh | hh
                 · exact absurd (mutex_mm h (by simp only [holdsMM, relies] at hh ⊢; omega) kmm) hck
                 · exact absurd (mutex_sp h (by simp only [holdsSP]; omega) ksp) hck
               · exact absurd (mutex_mm h (by simp only [holdsMM, relies, reliesY] at hh ⊢; omega) kmm) hck
               · exact absurd (mutex_sp h (by simp only [holdsSP]; omega) ksp) hck))

set_option hygiene false in
/-- A fault's store, under the space's lock alone: over an entry that
is not none, the mapped word. -/
macro "fault_case " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [curOf, ownerOf, pteOf, stateOf, cNONE]
             have ksp : holdsSP (s.cpu k) := by simp only [holdsSP]; omega
             have knz := hk.yfs $hp
             refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
             by_cases hck : c = k
             · rw [hck]; simp only [upd_same]
               own_clauses $hp
             · simp only [upd_ne _ _ _ _ hck]
               refine (h.cpu c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
                 (fun _ => by simp [Store.set_def]) (fun _ => ?_) (fun _ hh => ?_) (fun hh => ?_)
               · by_cases hv : (s.cpu c).l "v" = (s.cpu k).l "v"
                 · simp [Store.set_def, hv, knz]
                 · simp [Store.set_def, hv]
               · by_cases hv : (s.cpu c).l "v" = (s.cpu k).l "v"
                 · simp [Store.set_def, hv]
                 · simpa [Store.set_def, hv] using hh
               · exact absurd (mutex_sp h (by simp only [holdsSP]; omega) ksp) hck))

set_option maxHeartbeats 8000000 in
theorem inv_step_a (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 0 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 40) : Inv (step prog s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  pc_cases (s.cpu k).pc : 0 .. 40 with hp
  · omega
  · cur_case hp   -- 0
  · plain hp   -- 1
  · plain hp   -- 2
  · plain hp   -- 3
  · plain hp   -- 4
  · by_cases e : (s.cpu k).l "op" = 4 <;> plain hp   -- 5
  · plain hp   -- 6
  · plain hp   -- 7
  · plain hp   -- 8
  · plain hp   -- 9
  · cas_case hp lmm   -- 10
  · by_cases e : (s.cpu k).l "old" = 0 <;> plain hp   -- 11
  · plain hp   -- 12
  · plain hp   -- 13
  · plain hp   -- 14
  · plain hp   -- 15
  · plain hp   -- 16
  · plain hp   -- 17
  · plain hp   -- 18
  · cas_case hp lsp   -- 19
  · by_cases e : (s.cpu k).l "old" = 0 <;> plain hp   -- 20
  · plain hp   -- 21
  · plain hp   -- 22
  · plain hp   -- 23
  · plain hp   -- 24
  · rel_sp hp   -- 25
  · by_cases e : (s.cpu k).l "op" = 0 <;> plain hp   -- 26
  · by_cases e : (s.cpu k).l "x" = 0 <;> plain hp   -- 27
  · plain hp   -- 28
  · plain hp   -- 29
  · plain hp   -- 30
  · plain hp   -- 31
  · cas_case hp lsp   -- 32
  · by_cases e : (s.cpu k).l "old" = 0 <;> plain hp   -- 33
  · plain hp   -- 34
  · plain hp   -- 35
  · plain hp   -- 36
  · plain hp   -- 37
  · by_cases e : (s.cpu k).l "y" = 0 <;> plain hp   -- 38
  · plain hp   -- 39
  · omega

set_option maxHeartbeats 8000000 in
theorem inv_step_b (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 40 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 80) : Inv (step prog s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  pc_cases (s.cpu k).pc : 40 .. 80 with hp
  · omega
  · plain hp   -- 40
  · store_case hp   -- 41
  · rel_sp hp   -- 42
  · plain hp   -- 43
  · plain hp   -- 44
  · by_cases e : (s.cpu k).l "op" = 1 <;> plain hp   -- 45
  · by_cases e : (s.cpu k).l "x" = 0 <;> plain hp   -- 46
  · by_cases e : (s.cpu k).l "x" = 1 <;> plain hp   -- 47
  · plain hp   -- 48
  · plain hp   -- 49
  · plain hp   -- 50
  · plain hp   -- 51
  · cas_case hp lsp   -- 52
  · by_cases e : (s.cpu k).l "old" = 0 <;> plain hp   -- 53
  · plain hp   -- 54
  · plain hp   -- 55
  · plain hp   -- 56
  · plain hp   -- 57
  · by_cases e : (s.cpu k).l "y" = 0 <;> plain hp   -- 58
  · store_case hp   -- 59
  · plain hp   -- 60
  · rel_sp hp   -- 61
  · plain hp   -- 62
  · plain hp   -- 63
  · plain hp   -- 64
  · plain hp   -- 65
  · plain hp   -- 66
  · cas_case hp lsp   -- 67
  · by_cases e : (s.cpu k).l "old" = 0 <;> plain hp   -- 68
  · plain hp   -- 69
  · plain hp   -- 70
  · plain hp   -- 71
  · plain hp   -- 72
  · by_cases e : (s.cpu k).l "y" = 0 <;> plain hp   -- 73
  · plain hp   -- 74
  · plain hp   -- 75
  · by_cases e : (s.cpu k).l "y" = 1 <;> plain hp   -- 76
  · plain hp   -- 77
  · plain hp   -- 78
  · store_case hp   -- 79
  · omega

set_option maxHeartbeats 8000000 in
theorem inv_step_c (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 80 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 120) : Inv (step prog s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  pc_cases (s.cpu k).pc : 80 .. 120 with hp
  · omega
  · rel_sp hp   -- 80
  · plain hp   -- 81
  · plain hp   -- 82
  · by_cases e : (s.cpu k).l "op" = 2 <;> plain hp   -- 83
  · by_cases e : (s.cpu k).l "x" = 0 <;> plain hp   -- 84
  · plain hp   -- 85
  · plain hp   -- 86
  · plain hp   -- 87
  · plain hp   -- 88
  · cas_case hp lsp   -- 89
  · by_cases e : (s.cpu k).l "old" = 0 <;> plain hp   -- 90
  · plain hp   -- 91
  · plain hp   -- 92
  · plain hp   -- 93
  · plain hp   -- 94
  · by_cases e : (s.cpu k).l "y" = 1 <;> plain hp   -- 95
  · store_case hp   -- 96
  · plain hp   -- 97
  · rel_sp hp   -- 98
  · by_cases e : (s.cpu k).l "y" = 1 <;> plain hp   -- 99
  · plain hp   -- 100
  · plain hp   -- 101
  · plain hp   -- 102
  · plain hp   -- 103
  · cas_case hp lsp   -- 104
  · by_cases e : (s.cpu k).l "old" = 0 <;> plain hp   -- 105
  · plain hp   -- 106
  · plain hp   -- 107
  · plain hp   -- 108
  · plain hp   -- 109
  · by_cases e : (s.cpu k).l "z" = 0 <;> plain hp   -- 110
  · plain hp   -- 111
  · plain hp   -- 112
  · by_cases e : (s.cpu k).l "z" = 1 <;> plain hp   -- 113
  · plain hp   -- 114
  · plain hp   -- 115
  · store_case hp   -- 116
  · rel_sp hp   -- 117
  · plain hp   -- 118
  · plain hp   -- 119
  · omega

set_option maxHeartbeats 8000000 in
theorem inv_step_d (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 120 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 159) : Inv (step prog s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  pc_cases (s.cpu k).pc : 120 .. 159 with hp
  · omega
  · plain hp   -- 120
  · by_cases e : (s.cpu k).l "x" = 0 <;> plain hp   -- 121
  · by_cases e : (s.cpu k).l "x" = 1 <;> plain hp   -- 122
  · plain hp   -- 123
  · plain hp   -- 124
  · plain hp   -- 125
  · plain hp   -- 126
  · cas_case hp lsp   -- 127
  · by_cases e : (s.cpu k).l "old" = 0 <;> plain hp   -- 128
  · plain hp   -- 129
  · plain hp   -- 130
  · plain hp   -- 131
  · plain hp   -- 132
  · by_cases e : (s.cpu k).l "y" = 0 <;> plain hp   -- 133
  · by_cases e : (s.cpu k).l "y" = 1 <;> plain hp   -- 134
  · store_case hp   -- 135
  · plain hp   -- 136
  · plain hp   -- 137
  · rel_sp hp   -- 138
  · plain hp   -- 139
  · plain hp   -- 140
  · plain hp   -- 141
  · rel_mm hp   -- 142
  · plain hp   -- 143
  · plain hp   -- 144
  · plain hp   -- 145
  · plain hp   -- 146
  · plain hp   -- 147
  · cas_case hp lsp   -- 148
  · by_cases e : (s.cpu k).l "old" = 0 <;> plain hp   -- 149
  · plain hp   -- 150
  · plain hp   -- 151
  · plain hp   -- 152
  · plain hp   -- 153
  · by_cases e : (s.cpu k).l "y" = 0 <;> plain hp   -- 154
  · fault_case hp   -- 155
  · plain hp   -- 156
  · rel_sp hp   -- 157
  · plain hp   -- 158
  · omega

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  by_cases hN : 159 ≤ (s.cpu k).pc
  · step_halted prog prog_eq h (s.cpu k).pc
  by_cases h40 : (s.cpu k).pc < 40
  · exact inv_step_a s k v h (by omega) h40
  by_cases h80 : (s.cpu k).pc < 80
  · exact inv_step_b s k v h (by omega) h80
  by_cases h120 : (s.cpu k).pc < 120
  · exact inv_step_c s k v h (by omega) h120
  · exact inv_step_d s k v h (by omega) (by omega)

theorem inv_reach {s : Sys n} (h : Reach prog (init n) s) : Inv s :=
  Reach.inv inv_init (fun s k v hs => inv_step s k v hs) h

/-- A CPU is at one of the three panics the kernel has: `space_map_zero`
found the page not none, `space_unmap_run` or `space_protect` found it
none. -/
def atBad (c : Cpu) : Prop := c.pc = 39 ∨ c.pc = 74 ∨ c.pc = 111

/-- A CPU is where `space_unmap_run` or `space_protect` is run on an
untouched entry: no panic of the kernel's today, but a frame that is
not the page's freed or mapped (PLAN.md, m6, "THE THIRD FAULT"). -/
def atUntouched (c : Cpu) : Prop := c.pc = 77 ∨ c.pc = 114

/-- With one mm lock a space, no call of any CPU reaches a panic:
what a call looked up is what its vm call finds. -/
theorem one_lock_never_bad {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) : ¬ atBad (s.cpu c) := by
  have hb := ((inv_reach h).cpu c).nobad
  simp only [atBad]; omega

/-- With one mm lock a space, no call of any CPU runs `space_unmap_run`
or `space_protect` on an untouched entry. -/
theorem one_lock_never_untouched {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    ¬ atUntouched (s.cpu c) := by
  have hb := ((inv_reach h).cpu c).nobad
  simp only [atUntouched]; omega

/-- Between a call's lookup and its vm call the entry is none exactly
if the lookup read none, and mapped if the lookup read mapped (an
untouched one may have been touched meanwhile), on every CPU at
once. -/
theorem lookup_stands {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) (hp : relies (s.cpu c).pc) :
    ((s.cpu c).l "x" = 0 ↔ s.g "pte" ((s.cpu c).l "v") = 0) ∧
    (mapped ((s.cpu c).l "x") → mapped (s.g "pte" ((s.cpu c).l "v"))) :=
  ⟨((inv_reach h).cpu c).xok hp, fun hm => ((inv_reach h).cpu c).xmap hp hm.1 hm.2⟩

/-- info: 'Proc.MmCalls.one_lock_never_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one_lock_never_bad
/-- info: 'Proc.MmCalls.one_lock_never_untouched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one_lock_never_untouched

/-- A file fill reserves tables and publishes in the same mm
    section. A different caller cannot trim in that interval. -/
theorem fill_excludes_trim (h : Inv s) {c k : Fin n}
    (fill : holdsMM (s.cpu c)) (other : k ≠ c) : ¬ holdsMM (s.cpu k) :=
  fun trim => other (mutex_mm h trim fill)

end Proc.MmCalls
