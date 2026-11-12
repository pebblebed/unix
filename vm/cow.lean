-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import model.Count
import model.Tactics
import concurrency.adaptive_spec
import memory_management.page_alloc.share

/-!
# vm/cow.lean

Copy-on-write's steps as a program (PLAN.md, item 9): a checkpoint.
What vm/space.c runs by hand today, each one section of a space's
lock, with the share count of memory_management/page_alloc/share.lean
inlined by `call`:

    space_share(S, va)      fork's step for a page: a writable entry
                            is narrowed to copy-on-write (the store,
                            the fence, the flush), and the frame takes
                            one more reference, in one section; the
                            caller maps the frame in the child.
    space_cow(S, va)        a write fault on a copy-on-write page: the
                            sole holder's entry is made writable; a
                            sharer gets a fresh frame, the old entry
                            cleared and flushed first, and drops its
                            reference to the old frame after the
                            section.
    space_unmap_one(S, va)  the unmap of a page whose frame may be
                            shared: cleared, flushed, the reference
                            dropped after the section.

The test program: a CPU joins one of `NS` spaces for good, so several
CPUs share a space and its lock; at random it maps a fresh frame at a
page, shares a page out to a box (the parent's side of a fork: one
box for each code a shared page can have, read-only and
copy-on-write), maps what a box holds at an empty page (the child's
side), write-faults a page, or unmaps one. A frame is thus mapped in
several spaces, shared and dropped by CPUs of different spaces at
once, and a fault's question "am I the sole holder" races the other
spaces' drops.

## What is here, and what is owed

Here: the three bodies, the test, and the flat program the proofs
are about (`progA_eq`, the lock's specification inlined, 196
instructions). vm/cow_prog_sim.py reads that literal out of this file
and runs it, several CPUs on random interleavings with stalls,
checking after every step the statements vm/cow_thm.lean proves of
every reachable state, for any number of CPUs:

    count_mappings   shared[f] + live[f] = dropped[f] + the entries
                     that name f + the boxes that name f + the
                     references in CPUs' hands
    writable_single  an entry that maps f writable is f's only
                     reference
    mapped_live      a mapped frame is live: none is freed while
                     mapped
    lock             a space's entries are written by its lock's
                     holder alone

In: the invariant (vm/cow_inv.lean: the count as an equation of sums
over the entries, the boxes and the CPUs, model/Count.lean, with
share.lean's clauses for a dropper and a sole reader); its step
theorem (vm/cow_step.lean, with vm/cow_lem.lean's lemmas); the four
statements under SC (vm/cow_thm.lean) and under x86-TSO by
`drf_tso_foot` (vm/cow_tso.lean: a lock per space; the count's words
are moved by locked instructions only); the refinement to the
lock's real bodies (vm/cow_ref.lean, SC); the link of each step to
vm/tlb.lean's `map`, `unmap`, `narrow`, `widen` and the cross-call's
three, a leaf of the machine being a mapping (vm/cow_tlb.lean, SC:
`sim`, and `share_clean`, no write through a stale entry once the
protect has returned). Owed, in order: the concrete program's
x86-TSO form and the link carried to it; then the printer, which
replaces the trusted steps of vm/space.c. Nothing is emitted from
this module yet.

The contents of a frame are not in this model: that a fault's copy
holds the old frame's bytes, and that no write crosses spaces, are
statements about a machine with data and translations together, which
vm/cow_sim.py checks on executions and no module proves.
-/

set_option warningAsError true

namespace VM.Cow
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-- No frame. -/
def fNONE : Expr := .sym "FRAME_NONE" 0
def pR : Expr := .sym "SPACE_PROT_R" 0
def pW : Expr := .sym "SPACE_PROT_W" 1
def pCOW : Expr := .sym "SPACE_PROT_COW" 8
/-- Pages of a space, spaces and frames in the test. -/
def NP : Nat := 2
def NS : Nat := 2
def NF : Nat := 4

def pteOf (e : Expr) : Ref := Ref.at "pte" e
def prmOf (e : Expr) : Ref := Ref.at "prm" e
def liveOf (f : Expr) : Ref := Ref.at "live" f
def boxOf (k : Expr) : Ref := Ref.at "box" k

def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

def lockCall : Stmt := .call "l = &S->lock" (.assign "l" (.var "S"))
def acquireCall (acq : Stmt) : Stmt := .call "adaptive_acquire(l)" acq
def releaseCall (rel : Stmt) : Stmt := .call "adaptive_release(l)" rel
def upte : Stmt := .call "e = mmu_upte(S, va)" (.assign "e" (.add (.mul (.var "S") (.lit NP)) (.var "va")))
def flush : Stmt := .seq (.call "tlb_unmap_fence()" .fence) (.prim "space_flush_one")
def allocCall (x : String) : Stmt :=
  .seq (.choose x (.lit (NF + 1)))
       (.ite (.ne (.var x) fNONE)
         (.seq (.cas "al" (liveOf (.var x)) (.lit 0) (.lit 1))
               (.ite (.eq (.var "al") (.lit 0)) .skip (.assign x fNONE)))
         .skip)

/-- `f = space_share(S, va)`: fork's step for a page. -/
def shareStep (acq rel : Stmt) : Stmt := seqs [
  lockCall, acquireCall acq, upte,
  .load "x" (pteOf (.var "e")),
  .ite (.eq (.var "x") (.lit 0))
    (.assign "f" fNONE)
    (seqs [.call "f = space_frame(x)" (.assign "f" (.var "x")),
           .call "prot = space_prot(x)" (.load "prot" (prmOf (.var "e"))),
           .ite (.eq (.var "prot") pW)
             (seqs [.assign "prot" pCOW,
                    .call "word = space_word(f, prot)" (.assign "word" (.var "prot")),
                    .store (prmOf (.var "e")) (.var "word"),
                    flush])
             .skip,
           .call "frame_share(f)" MM.Share.share]),
  releaseCall rel]

/-- `space_cow(S, va)`: a write fault on a copy-on-write page. -/
def cowStep (acq rel : Stmt) : Stmt := seqs [
  .assign "g" fNONE,
  lockCall, acquireCall acq, upte,
  .load "x" (pteOf (.var "e")),
  .ite (.ne (.var "x") (.lit 0))
    (seqs [.call "prot = space_prot(x)" (.load "prot" (prmOf (.var "e"))),
           .ite (.eq (.var "prot") pCOW)
             (seqs [.call "f = space_frame(x)" (.assign "f" (.var "x")),
                    .call "sole = frame_sole(f)" MM.Share.sole,
                    .ite (.eq (.var "s") (.var "d"))
                      (.seq (.call "word = space_word(f, SPACE_PROT_W)" (.assign "word" pW))
                            (.store (prmOf (.var "e")) (.var "word")))
                      (seqs [.call "n = frame_alloc(FRAME_OWNER_USER)" (allocCall "n"),
                             .ite (.ne (.var "n") fNONE)
                               (seqs [.prim "space_copy",
                                      .store (pteOf (.var "e")) (.lit 0),
                                      flush,
                                      .call "word = space_word(n, SPACE_PROT_W)"
                                        (.seq (.assign "word" (.var "n")) (.store (prmOf (.var "e")) pW)),
                                      .store (pteOf (.var "e")) (.var "word"),
                                      .assign "g" (.var "f")])
                               .skip])])
             .skip])
    .skip,
  releaseCall rel,
  .ite (.ne (.var "g") fNONE) (seqs [.assign "f" (.var "g"), .call "frame_drop(f)" MM.Share.drop]) .skip]

/-- `space_unmap_one(S, va)`: the unmap of a page whose frame may be shared. -/
def unmapStep (acq rel : Stmt) : Stmt := seqs [
  lockCall, acquireCall acq, upte,
  .load "x" (pteOf (.var "e")),
  .ite (.ne (.var "x") (.lit 0))
    (seqs [.call "f = space_frame(x)" (.assign "f" (.var "x")),
           .store (pteOf (.var "e")) (.lit 0),
           flush])
    (.assign "f" fNONE),
  releaseCall rel,
  .ite (.ne (.var "f") fNONE) (.call "frame_drop(f)" MM.Share.drop) .skip]

/-- The test: a CPU joins a space once, then at random maps a fresh
frame at a page of it, shares a page out to a box (fork's parent
side), maps what a box holds (the child's side), write-faults a page,
or unmaps one. -/
def test (acq rel : Stmt) : Stmt := seqs [
  initCpu,
  .choose "S" (.lit NS),
  .assign "S" (.add (.var "S") (.lit 1)),
  .«while» .tt (seqs [
    .choose "op" (.lit 5),
    .choose "va" (.lit NP),
    .ite (.eq (.var "op") (.lit 0))
      (seqs [allocCall "n",
             .ite (.ne (.var "n") fNONE)
               (seqs [.choose "prot" (.lit 2),
                      lockCall, acquireCall acq, upte,
                      .load "x" (pteOf (.var "e")),
                      .ite (.eq (.var "x") (.lit 0))
                        (seqs [.store (prmOf (.var "e")) (.var "prot"),
                               .store (pteOf (.var "e")) (.var "n"),
                               .assign "n" fNONE])
                        .skip,
                      releaseCall rel,
                      .ite (.ne (.var "n") fNONE)
                        (seqs [.assign "f" (.var "n"), .call "frame_drop(f)" MM.Share.drop]) .skip])
               .skip])
    (.ite (.eq (.var "op") (.lit 1))
      (seqs [.call "f = space_share(S, va)" (shareStep acq rel),
             .ite (.ne (.var "f") fNONE)
               (seqs [.xchg "f" (boxOf (.mod (.var "prot") (.lit 7))) (.var "f"),
                      .ite (.ne (.var "f") fNONE) (.call "frame_drop(f)" MM.Share.drop) .skip])
               .skip])
    (.ite (.eq (.var "op") (.lit 2))
      (seqs [.choose "k" (.lit 2),
             .xchg "n" (boxOf (.var "k")) fNONE,
             .ite (.ne (.var "n") fNONE)
               (seqs [lockCall, acquireCall acq, upte,
                      .load "x" (pteOf (.var "e")),
                      .ite (.eq (.var "x") (.lit 0))
                        (seqs [.store (prmOf (.var "e")) (.mul (.var "k") (.lit 8)),
                               .store (pteOf (.var "e")) (.var "n"),
                               .assign "n" fNONE])
                        .skip,
                      releaseCall rel,
                      .ite (.ne (.var "n") fNONE)
                        (seqs [.assign "f" (.var "n"), .call "frame_drop(f)" MM.Share.drop]) .skip])
               .skip])
    (.ite (.eq (.var "op") (.lit 3))
      (.call "space_cow(S, va)" (cowStep acq rel))
      (.call "space_unmap_one(S, va)" (unmapStep acq rel)))))])]

def progA : List Instr := compile (test absAcquire absRelease) 0

set_option maxRecDepth 16000 in
theorem progA_eq : progA =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .choose "S" (.lit 2),   -- 2
      .assign "S" (.add (.var "S") (.lit 1)),   -- 3
      .br .tt 196,   -- 4
      .choose "op" (.lit 5),   -- 5
      .choose "va" (.lit 2),   -- 6
      .br (.eq (.var "op") (.lit 0)) 45,   -- 7
      .choose "n" (.lit 5),   -- 8
      .br (.ne (.var "n") (.sym "FRAME_NONE" 0)) 15,   -- 9
      .cas "al" (Ref.at "live" (.var "n")) (.lit 0) (.lit 1),   -- 10
      .br (.eq (.var "al") (.lit 0)) 13,   -- 11
      .jmp 14,   -- 12
      .assign "n" (.sym "FRAME_NONE" 0),   -- 13
      .jmp 15,   -- 14
      .br (.ne (.var "n") (.sym "FRAME_NONE" 0)) 44,   -- 15
      .choose "prot" (.lit 2),   -- 16
      .assign "l" (.var "S"),   -- 17
      .assign "me" .cpu,   -- 18
      .load "self" (Ref.at "current" (.var "me")),   -- 19
      .br .tt 26,   -- 20
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 21
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 25,   -- 22
      .jmp 26,   -- 23
      .jmp 25,   -- 24
      .jmp 20,   -- 25
      .assign "e" (.add (.mul (.var "S") (.lit 2)) (.var "va")),   -- 26
      .load "x" (Ref.at "pte" (.var "e")),   -- 27
      .br (.eq (.var "x") (.lit 0)) 33,   -- 28
      .store (Ref.at "prm" (.var "e")) (.var "prot"),   -- 29
      .store (Ref.at "pte" (.var "e")) (.var "n"),   -- 30
      .assign "n" (.sym "FRAME_NONE" 0),   -- 31
      .jmp 33,   -- 32
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 33
      .br (.ne (.var "n") (.sym "FRAME_NONE" 0)) 43,   -- 34
      .assign "f" (.var "n"),   -- 35
      .fetchAdd "d" (Ref.at "dropped" (.var "f")) (.lit 1),   -- 36
      .load "s" (Ref.at "shared" (.var "f")),   -- 37
      .br (.eq (.var "s") (.var "d")) 42,   -- 38
      .fetchAdd "_" (Ref.at "shared" (.var "f")) (.lit 1),   -- 39
      .xchg "_" (Ref.at "live" (.var "f")) (.lit 0),   -- 40
      .jmp 42,   -- 41
      .jmp 43,   -- 42
      .jmp 44,   -- 43
      .jmp 195,   -- 44
      .br (.eq (.var "op") (.lit 1)) 83,   -- 45
      .assign "l" (.var "S"),   -- 46
      .assign "me" .cpu,   -- 47
      .load "self" (Ref.at "current" (.var "me")),   -- 48
      .br .tt 55,   -- 49
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 50
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 54,   -- 51
      .jmp 55,   -- 52
      .jmp 54,   -- 53
      .jmp 49,   -- 54
      .assign "e" (.add (.mul (.var "S") (.lit 2)) (.var "va")),   -- 55
      .load "x" (Ref.at "pte" (.var "e")),   -- 56
      .br (.eq (.var "x") (.lit 0)) 60,   -- 57
      .assign "f" (.sym "FRAME_NONE" 0),   -- 58
      .jmp 70,   -- 59
      .assign "f" (.var "x"),   -- 60
      .load "prot" (Ref.at "prm" (.var "e")),   -- 61
      .br (.eq (.var "prot") (.sym "SPACE_PROT_W" 1)) 69,   -- 62
      .assign "prot" (.sym "SPACE_PROT_COW" 8),   -- 63
      .assign "word" (.var "prot"),   -- 64
      .store (Ref.at "prm" (.var "e")) (.var "word"),   -- 65
      .fence,   -- 66
      .prim "space_flush_one",   -- 67
      .jmp 69,   -- 68
      .fetchAdd "_" (Ref.at "shared" (.var "f")) (.lit 1),   -- 69
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 70
      .br (.ne (.var "f") (.sym "FRAME_NONE" 0)) 82,   -- 71
      .xchg "f" (Ref.at "box" (.mod (.var "prot") (.lit 7))) (.var "f"),   -- 72
      .br (.ne (.var "f") (.sym "FRAME_NONE" 0)) 81,   -- 73
      .fetchAdd "d" (Ref.at "dropped" (.var "f")) (.lit 1),   -- 74
      .load "s" (Ref.at "shared" (.var "f")),   -- 75
      .br (.eq (.var "s") (.var "d")) 80,   -- 76
      .fetchAdd "_" (Ref.at "shared" (.var "f")) (.lit 1),   -- 77
      .xchg "_" (Ref.at "live" (.var "f")) (.lit 0),   -- 78
      .jmp 80,   -- 79
      .jmp 81,   -- 80
      .jmp 82,   -- 81
      .jmp 195,   -- 82
      .br (.eq (.var "op") (.lit 2)) 115,   -- 83
      .choose "k" (.lit 2),   -- 84
      .xchg "n" (Ref.at "box" (.var "k")) (.sym "FRAME_NONE" 0),   -- 85
      .br (.ne (.var "n") (.sym "FRAME_NONE" 0)) 114,   -- 86
      .assign "l" (.var "S"),   -- 87
      .assign "me" .cpu,   -- 88
      .load "self" (Ref.at "current" (.var "me")),   -- 89
      .br .tt 96,   -- 90
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 91
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 95,   -- 92
      .jmp 96,   -- 93
      .jmp 95,   -- 94
      .jmp 90,   -- 95
      .assign "e" (.add (.mul (.var "S") (.lit 2)) (.var "va")),   -- 96
      .load "x" (Ref.at "pte" (.var "e")),   -- 97
      .br (.eq (.var "x") (.lit 0)) 103,   -- 98
      .store (Ref.at "prm" (.var "e")) (.mul (.var "k") (.lit 8)),   -- 99
      .store (Ref.at "pte" (.var "e")) (.var "n"),   -- 100
      .assign "n" (.sym "FRAME_NONE" 0),   -- 101
      .jmp 103,   -- 102
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 103
      .br (.ne (.var "n") (.sym "FRAME_NONE" 0)) 113,   -- 104
      .assign "f" (.var "n"),   -- 105
      .fetchAdd "d" (Ref.at "dropped" (.var "f")) (.lit 1),   -- 106
      .load "s" (Ref.at "shared" (.var "f")),   -- 107
      .br (.eq (.var "s") (.var "d")) 112,   -- 108
      .fetchAdd "_" (Ref.at "shared" (.var "f")) (.lit 1),   -- 109
      .xchg "_" (Ref.at "live" (.var "f")) (.lit 0),   -- 110
      .jmp 112,   -- 111
      .jmp 113,   -- 112
      .jmp 114,   -- 113
      .jmp 195,   -- 114
      .br (.eq (.var "op") (.lit 3)) 168,   -- 115
      .assign "g" (.sym "FRAME_NONE" 0),   -- 116
      .assign "l" (.var "S"),   -- 117
      .assign "me" .cpu,   -- 118
      .load "self" (Ref.at "current" (.var "me")),   -- 119
      .br .tt 126,   -- 120
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 121
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 125,   -- 122
      .jmp 126,   -- 123
      .jmp 125,   -- 124
      .jmp 120,   -- 125
      .assign "e" (.add (.mul (.var "S") (.lit 2)) (.var "va")),   -- 126
      .load "x" (Ref.at "pte" (.var "e")),   -- 127
      .br (.ne (.var "x") (.lit 0)) 157,   -- 128
      .load "prot" (Ref.at "prm" (.var "e")),   -- 129
      .br (.eq (.var "prot") (.sym "SPACE_PROT_COW" 8)) 156,   -- 130
      .assign "f" (.var "x"),   -- 131
      .load "d" (Ref.at "dropped" (.var "f")),   -- 132
      .load "s" (Ref.at "shared" (.var "f")),   -- 133
      .br (.eq (.var "s") (.var "d")) 138,   -- 134
      .assign "word" (.sym "SPACE_PROT_W" 1),   -- 135
      .store (Ref.at "prm" (.var "e")) (.var "word"),   -- 136
      .jmp 155,   -- 137
      .choose "n" (.lit 5),   -- 138
      .br (.ne (.var "n") (.sym "FRAME_NONE" 0)) 145,   -- 139
      .cas "al" (Ref.at "live" (.var "n")) (.lit 0) (.lit 1),   -- 140
      .br (.eq (.var "al") (.lit 0)) 143,   -- 141
      .jmp 144,   -- 142
      .assign "n" (.sym "FRAME_NONE" 0),   -- 143
      .jmp 145,   -- 144
      .br (.ne (.var "n") (.sym "FRAME_NONE" 0)) 155,   -- 145
      .prim "space_copy",   -- 146
      .store (Ref.at "pte" (.var "e")) (.lit 0),   -- 147
      .fence,   -- 148
      .prim "space_flush_one",   -- 149
      .assign "word" (.var "n"),   -- 150
      .store (Ref.at "prm" (.var "e")) (.sym "SPACE_PROT_W" 1),   -- 151
      .store (Ref.at "pte" (.var "e")) (.var "word"),   -- 152
      .assign "g" (.var "f"),   -- 153
      .jmp 155,   -- 154
      .jmp 156,   -- 155
      .jmp 157,   -- 156
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 157
      .br (.ne (.var "g") (.sym "FRAME_NONE" 0)) 167,   -- 158
      .assign "f" (.var "g"),   -- 159
      .fetchAdd "d" (Ref.at "dropped" (.var "f")) (.lit 1),   -- 160
      .load "s" (Ref.at "shared" (.var "f")),   -- 161
      .br (.eq (.var "s") (.var "d")) 166,   -- 162
      .fetchAdd "_" (Ref.at "shared" (.var "f")) (.lit 1),   -- 163
      .xchg "_" (Ref.at "live" (.var "f")) (.lit 0),   -- 164
      .jmp 166,   -- 165
      .jmp 167,   -- 166
      .jmp 195,   -- 167
      .assign "l" (.var "S"),   -- 168
      .assign "me" .cpu,   -- 169
      .load "self" (Ref.at "current" (.var "me")),   -- 170
      .br .tt 177,   -- 171
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 172
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 176,   -- 173
      .jmp 177,   -- 174
      .jmp 176,   -- 175
      .jmp 171,   -- 176
      .assign "e" (.add (.mul (.var "S") (.lit 2)) (.var "va")),   -- 177
      .load "x" (Ref.at "pte" (.var "e")),   -- 178
      .br (.ne (.var "x") (.lit 0)) 185,   -- 179
      .assign "f" (.var "x"),   -- 180
      .store (Ref.at "pte" (.var "e")) (.lit 0),   -- 181
      .fence,   -- 182
      .prim "space_flush_one",   -- 183
      .jmp 186,   -- 184
      .assign "f" (.sym "FRAME_NONE" 0),   -- 185
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 186
      .br (.ne (.var "f") (.sym "FRAME_NONE" 0)) 195,   -- 187
      .fetchAdd "d" (Ref.at "dropped" (.var "f")) (.lit 1),   -- 188
      .load "s" (Ref.at "shared" (.var "f")),   -- 189
      .br (.eq (.var "s") (.var "d")) 194,   -- 190
      .fetchAdd "_" (Ref.at "shared" (.var "f")) (.lit 1),   -- 191
      .xchg "_" (Ref.at "live" (.var "f")) (.lit 0),   -- 192
      .jmp 194,   -- 193
      .jmp 195,   -- 194
      .jmp 4   -- 195
    ] := by
  decide

end VM.Cow
