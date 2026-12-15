-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import model.Seq
import model.Tactics
import concurrency.adaptive_spec
import vm.tlb
import vm.space_prot

/-!
# vm/mremap.lean

Proved-boundary page-table move/rebind primitives for `mremap(2)`, emitted to
`vm/mremap.c` by `vm/mremap_gen.lean`.

Two emitted functions:

1. `space_move_run(S, old_va, new_va, n)`:
   Moves a batch of `n ≤ SPACE_RUN_MAX` leaf entries from `[old_va, old_va + n)`
   to `[new_va, new_va + n)` within space `S` under `S->lock`:
   - Reads and clears each source entry into `S->move_saved[i]`.
   - Tracks whether any cleared entry was hardware-present (`PTE_P`).
   - If any cleared entry was present, runs `tlb_unmap_fence()` and
     `space_move_flush(S, old_va, n)` (`XCALL_TLB_FLUSH` across `S->cpus`)
     BEFORE writing any destination entry.
   - Publishes each nonzero saved word verbatim into its empty destination
     entry (panicking via `space_bad_move_dst` if occupied — proved dead).

   Proved in two layers:
   - Concurrent n-CPU invariant over `progA` (with the adaptive lock's
     specification inlined; carried to the kernel's hand-off lock `progLend`
     in `vm/mremap_lend.lean`):
     - `bad_paths_dead`: neither `space_bad_move_run` nor `space_bad_move_dst`
       is ever reached.
     - `word_conserved`: at every reachable state, every slot's original PTE
       word (carrying exact frame identity and `VM.Prot` permission code,
       including `SPACE_PROT_COW`, `SPACE_PROT_W`, `SPACE_PROT_X`,
       `SPACE_PROT_NONE`, or `PTE_LAZY`) lives in exactly one of
       `{pte[old_va + j], move_saved[S, j], pte[new_va + j]}`, conserving
       frame ownership and COW reference counts 1-for-1 and preserving W^X.
   - Forward simulation to the generalized TLB machine of `vm/tlb.lean`
     (`CReach`, `creach_inv`):
     - `move_run_shootdown_clean`: at loop 2 entry and at `space_move_run`
       return, no CPU in the system holds any cached TLB pair for any
       `old_va + j` (`j < n`), for any assignment of CPUs to spaces.

2. `space_move_pages(S, old_va, new_va, npages)`:
   Moves all mapped/untouched entries across an arbitrary range of `npages`
   pages in batches of at most `SPACE_RUN_MAX`, seeking past empty spans and
   reserving destination page tables per batch. If a destination reservation
   fails mid-move (OOM), rolls back every already-moved batch from `new_va`
   back to `old_va` (shooting down `new_va` first) and trims empty destination
   tables. Proved via `model/Seq.lean` (`movePages_correct`) for arbitrary
   `npages`, arbitrary disjoint ranges, arbitrary initial PTEs, and an
   arbitrary OOM oracle `rsv`.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Mremap
open Model Model.Seq Concurrency.Adaptive Concurrency.Adaptive.Spec
open Classical

/-! ## PTE word encoding, W^X, and COW preservation -/

/-- Valid model PTE word:
* `0`: empty entry (no frame, not present);
* `1`: untouched lazy page (`PTE_LAZY`, no frame, not present);
* `w ≥ 16` with `VM.Prot.Code (w % 16)`: mapped frame `w / 16 ≥ 1` with
  permission code `w % 16` (`R=0`, `W=1`, `X=2`, `NONE=4`, `COW=8`). -/
def ValidWord (w : Nat) : Prop :=
  w = 0 ∨ w = 1 ∨ (16 ≤ w ∧ VM.Prot.Code (w % 16))

/-- Hardware-present entry: mapped frame and not `SPACE_PROT_NONE`. -/
def isPresent (w : Nat) : Prop :=
  16 ≤ w ∧ w % 16 ≠ VM.Prot.PROT_NONE

/-- Hardware permission of a model PTE word. -/
def wordPerm (w : Nat) : VM.Perm :=
  if 16 ≤ w then VM.Prot.permOfProt (w % 16) else VM.Perm.none

theorem validWord_wx {w : Nat} (h : ValidWord w) :
    ¬ ((wordPerm w).w = true ∧ (wordPerm w).x = true) := by
  rcases h with rfl | rfl | ⟨hge, hc⟩
  · simp [wordPerm, VM.Perm.none]
  · simp [wordPerm, VM.Perm.none]
  · simp only [wordPerm, hge, ite_true]
    exact VM.Prot.wx (w % 16) hc

theorem validWord_present_iff {w : Nat} (h : ValidWord w) :
    (wordPerm w).r = true ↔ isPresent w := by
  rcases h with rfl | rfl | ⟨hge, hc⟩
  · simp [wordPerm, VM.Perm.none, isPresent]
  · simp [wordPerm, VM.Perm.none, isPresent]
  · simp only [wordPerm, hge, ite_true, isPresent, true_and]
    exact VM.Prot.r_iff (w % 16) hc

theorem validWord_cow_ro {w : Nat} (h : ValidWord w) (hcow : w % 16 = VM.Prot.PROT_COW) :
    wordPerm w = VM.Perm.ro ∧ isPresent w := by
  rcases h with rfl | rfl | ⟨hge, _⟩
  · simp [VM.Prot.PROT_COW] at hcow
  · simp [VM.Prot.PROT_COW] at hcow
  · refine ⟨?_, hge, by rw [hcow]; decide⟩
    simp [wordPerm, hge, hcow, VM.Prot.permOfProt_cow]

/-! ## Emitted statement 1: `space_move_run` -/

def runMax : Expr := .sym "SPACE_RUN_MAX" 16

def pteOf (e : Expr) : Ref := Ref.at "pte" e
def savedAt (S i : Expr) : Ref := Ref.at "move_saved" (.add (.mul S runMax) i)
def tlbOf (e : Expr) : Ref := Ref.at "tlb" e

/-- Model body of `p = space_pte_present(x)`: 1 iff `isPresent x`. -/
def ptePresentBody : Stmt :=
  .ite (.and (.lt (.lit 15) (.var "x")) (.ne (.mod (.var "x") (.lit 16)) (.lit 4)))
    (.assign "p" (.lit 1))
    (.assign "p" (.lit 0))

/-- `space_move_run(S, old_va, new_va, n)`:
1. Detach `[old_va, old_va + n)` into `S->move_saved[0..n)`, clearing old PTEs.
2. If any cleared entry was present, fence and shoot down `[old_va, old_va + n)`.
3. Publish each nonzero saved word verbatim into `[new_va, new_va + n)`. -/
def moveRun (acq rel : Stmt) : Stmt :=
  .seq (.ite (.lt runMax (.var "n")) (.prim "space_bad_move_run") .skip)
  (.seq (.ghost (.assign "l" (.var "S")))
  (.seq (.call "adaptive_acquire(&S->lock)" acq)
  (.seq (.assign "flush" (.lit 0))
  (.seq (.assign "i" (.lit 0))
  (.seq (.«while» (.lt (.var "i") (.var "n"))
          (.seq (.call "e = space_pte_at(S, old_va, i)" (.assign "e" (.add (.var "old_va") (.var "i"))))
          (.seq (.ite (.ne (.var "e") (.sym "NULL" 0))
                  (.load "x" (pteOf (.var "e")))
                  (.assign "x" (.lit 0)))
          (.seq (.store (savedAt (.var "S") (.var "i")) (.var "x"))
          (.seq (.ite (.ne (.var "x") (.lit 0))
                  (.seq (.store (pteOf (.var "e")) (.lit 0))
                  (.seq (.call "p = space_pte_present(x)" ptePresentBody)
                        (.ite (.ne (.var "p") (.lit 0)) (.assign "flush" (.lit 1)) .skip)))
                  .skip)
                (.assign "i" (.add (.var "i") (.lit 1))))))))
  (.seq (.ite (.ne (.var "flush") (.lit 0))
          (.seq (.prim "tlb_unmap_fence") (.prim "space_move_flush"))
          .skip)
  (.seq (.assign "i" (.lit 0))
  (.seq (.«while» (.lt (.var "i") (.var "n"))
          (.seq (.load "x" (savedAt (.var "S") (.var "i")))
          (.seq (.store (savedAt (.var "S") (.var "i")) (.lit 0))
          (.seq (.ite (.ne (.var "x") (.lit 0))
                  (.seq (.call "d = space_pte_dst(S, new_va, i)" (.assign "d" (.add (.var "new_va") (.var "i"))))
                  (.seq (.load "y" (pteOf (.var "d")))
                        (.ite (.ne (.var "y") (.lit 0))
                          (.prim "space_bad_move_dst")
                          (.store (pteOf (.var "d")) (.var "x")))))
                  .skip)
                (.assign "i" (.add (.var "i") (.lit 1)))))))
        (.call "adaptive_release(&S->lock)" rel)))))))))

/-! ## Concurrent test harness for `space_move_run` -/

/-- Choose any valid PTE word (empty, lazy, R, W, X, NONE, or COW) for frame `f`. -/
def chooseWord (w : String) (f : Expr) : Stmt :=
  .seq (.choose "pk" (.lit 7))
  (.ite (.eq (.var "pk") (.lit 0)) (.assign w (.lit 0))
  (.ite (.eq (.var "pk") (.lit 1)) (.assign w (.lit 1))
  (.ite (.eq (.var "pk") (.lit 2)) (.assign w (.mul f (.lit 16)))
  (.ite (.eq (.var "pk") (.lit 3)) (.assign w (.add (.mul f (.lit 16)) (.lit 1)))
  (.ite (.eq (.var "pk") (.lit 4)) (.assign w (.add (.mul f (.lit 16)) (.lit 2)))
  (.ite (.eq (.var "pk") (.lit 5)) (.assign w (.add (.mul f (.lit 16)) (.lit 4)))
                                   (.assign w (.add (.mul f (.lit 16)) (.lit 8)))))))))

/-- Each CPU `c` owns space `S = c + 1` and two disjoint 2-page runs
`[4*c+2, 4*c+4)` and `[4*c+4, 4*c+6)`. It initializes run A with arbitrary
valid PTE words (any combination of empty, lazy, R, W, X, NONE, COW) and
repeatedly moves them back and forth via `moveRun`. -/
def testRun (acq rel : Stmt) : Stmt :=
  .seq initCpu
  (.seq (.assign "S" (.add .cpu (.lit 1)))
  (.seq (.assign "base" (.add (.mul .cpu (.lit 4)) (.lit 2)))
  (.seq (.assign "dir" (.lit 0))
  (.seq (.assign "n" (.lit 2))
  (.seq (chooseWord "w0" (.add (.mul .cpu (.lit 2)) (.lit 1)))
  (.seq (chooseWord "w1" (.add (.mul .cpu (.lit 2)) (.lit 2)))
  (.seq (.store (pteOf (.var "base")) (.var "w0"))
  (.seq (.store (pteOf (.add (.var "base") (.lit 1))) (.var "w1"))
  (.«while» .tt
    (.seq (.ite (.eq (.var "dir") (.lit 0))
            (.seq (.assign "old_va" (.var "base"))
                  (.assign "new_va" (.add (.var "base") (.lit 2))))
            (.seq (.assign "old_va" (.add (.var "base") (.lit 2)))
                  (.assign "new_va" (.var "base"))))
    (.seq (moveRun acq rel)
          (.assign "dir" (.sub (.lit 1) (.var "dir"))))))))))))))

def progA : List Instr := compile (testRun absAcquire absRelease) 0

set_option maxRecDepth 8000 in
theorem progA_eq : progA =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .assign "S" (.add .cpu (.lit 1)),   -- 2
      .assign "base" (.add (.mul .cpu (.lit 4)) (.lit 2)),   -- 3
      .assign "dir" (.lit 0),   -- 4
      .assign "n" (.lit 2),   -- 5
      .choose "pk" (.lit 7),   -- 6
      .br (.eq (.var "pk") (.lit 0)) 10,   -- 7
      .assign "w0" (.lit 0),   -- 8
      .jmp 26,   -- 9
      .br (.eq (.var "pk") (.lit 1)) 13,   -- 10
      .assign "w0" (.lit 1),   -- 11
      .jmp 26,   -- 12
      .br (.eq (.var "pk") (.lit 2)) 16,   -- 13
      .assign "w0" (.mul (.add (.mul .cpu (.lit 2)) (.lit 1)) (.lit 16)),   -- 14
      .jmp 26,   -- 15
      .br (.eq (.var "pk") (.lit 3)) 19,   -- 16
      .assign "w0" (.add (.mul (.add (.mul .cpu (.lit 2)) (.lit 1)) (.lit 16)) (.lit 1)),   -- 17
      .jmp 26,   -- 18
      .br (.eq (.var "pk") (.lit 4)) 22,   -- 19
      .assign "w0" (.add (.mul (.add (.mul .cpu (.lit 2)) (.lit 1)) (.lit 16)) (.lit 2)),   -- 20
      .jmp 26,   -- 21
      .br (.eq (.var "pk") (.lit 5)) 25,   -- 22
      .assign "w0" (.add (.mul (.add (.mul .cpu (.lit 2)) (.lit 1)) (.lit 16)) (.lit 4)),   -- 23
      .jmp 26,   -- 24
      .assign "w0" (.add (.mul (.add (.mul .cpu (.lit 2)) (.lit 1)) (.lit 16)) (.lit 8)),   -- 25
      .choose "pk" (.lit 7),   -- 26
      .br (.eq (.var "pk") (.lit 0)) 30,   -- 27
      .assign "w1" (.lit 0),   -- 28
      .jmp 46,   -- 29
      .br (.eq (.var "pk") (.lit 1)) 33,   -- 30
      .assign "w1" (.lit 1),   -- 31
      .jmp 46,   -- 32
      .br (.eq (.var "pk") (.lit 2)) 36,   -- 33
      .assign "w1" (.mul (.add (.mul .cpu (.lit 2)) (.lit 2)) (.lit 16)),   -- 34
      .jmp 46,   -- 35
      .br (.eq (.var "pk") (.lit 3)) 39,   -- 36
      .assign "w1" (.add (.mul (.add (.mul .cpu (.lit 2)) (.lit 2)) (.lit 16)) (.lit 1)),   -- 37
      .jmp 46,   -- 38
      .br (.eq (.var "pk") (.lit 4)) 42,   -- 39
      .assign "w1" (.add (.mul (.add (.mul .cpu (.lit 2)) (.lit 2)) (.lit 16)) (.lit 2)),   -- 40
      .jmp 46,   -- 41
      .br (.eq (.var "pk") (.lit 5)) 45,   -- 42
      .assign "w1" (.add (.mul (.add (.mul .cpu (.lit 2)) (.lit 2)) (.lit 16)) (.lit 4)),   -- 43
      .jmp 46,   -- 44
      .assign "w1" (.add (.mul (.add (.mul .cpu (.lit 2)) (.lit 2)) (.lit 16)) (.lit 8)),   -- 45
      .store (Ref.at "pte" (.var "base")) (.var "w0"),   -- 46
      .store (Ref.at "pte" (.add (.var "base") (.lit 1))) (.var "w1"),   -- 47
      .br .tt 109,   -- 48
      .br (.eq (.var "dir") (.lit 0)) 53,   -- 49
      .assign "old_va" (.var "base"),   -- 50
      .assign "new_va" (.add (.var "base") (.lit 2)),   -- 51
      .jmp 55,   -- 52
      .assign "old_va" (.add (.var "base") (.lit 2)),   -- 53
      .assign "new_va" (.var "base"),   -- 54
      .br (.lt (.sym "SPACE_RUN_MAX" 16) (.var "n")) 58,   -- 55
      .prim "space_bad_move_run",   -- 56
      .jmp 58,   -- 57
      .assign "l" (.var "S"),   -- 58
      .assign "me" .cpu,   -- 59
      .load "self" (Ref.at "current" (.var "me")),   -- 60
      .br .tt 67,   -- 61
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 62
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 66,   -- 63
      .jmp 67,   -- 64
      .jmp 66,   -- 65
      .jmp 61,   -- 66
      .assign "flush" (.lit 0),   -- 67
      .assign "i" (.lit 0),   -- 68
      .br (.lt (.var "i") (.var "n")) 88,   -- 69
      .assign "e" (.add (.var "old_va") (.var "i")),   -- 70
      .br (.ne (.var "e") (.sym "NULL" 0)) 74,   -- 71
      .load "x" (Ref.at "pte" (.var "e")),   -- 72
      .jmp 75,   -- 73
      .assign "x" (.lit 0),   -- 74
      .store (Ref.at "move_saved" (.add (.mul (.var "S") (.sym "SPACE_RUN_MAX" 16)) (.var "i"))) (.var "x"),   -- 75
      .br (.ne (.var "x") (.lit 0)) 86,   -- 76
      .store (Ref.at "pte" (.var "e")) (.lit 0),   -- 77
      .br (.and (.lt (.lit 15) (.var "x")) (.ne (.mod (.var "x") (.lit 16)) (.lit 4))) 81,   -- 78
      .assign "p" (.lit 1),   -- 79
      .jmp 82,   -- 80
      .assign "p" (.lit 0),   -- 81
      .br (.ne (.var "p") (.lit 0)) 85,   -- 82
      .assign "flush" (.lit 1),   -- 83
      .jmp 85,   -- 84
      .jmp 86,   -- 85
      .assign "i" (.add (.var "i") (.lit 1)),   -- 86
      .jmp 69,   -- 87
      .br (.ne (.var "flush") (.lit 0)) 92,   -- 88
      .prim "tlb_unmap_fence",   -- 89
      .prim "space_move_flush",   -- 90
      .jmp 92,   -- 91
      .assign "i" (.lit 0),   -- 92
      .br (.lt (.var "i") (.var "n")) 106,   -- 93
      .load "x" (Ref.at "move_saved" (.add (.mul (.var "S") (.sym "SPACE_RUN_MAX" 16)) (.var "i"))),   -- 94
      .store (Ref.at "move_saved" (.add (.mul (.var "S") (.sym "SPACE_RUN_MAX" 16)) (.var "i"))) (.lit 0),   -- 95
      .br (.ne (.var "x") (.lit 0)) 104,   -- 96
      .assign "d" (.add (.var "new_va") (.var "i")),   -- 97
      .load "y" (Ref.at "pte" (.var "d")),   -- 98
      .br (.ne (.var "y") (.lit 0)) 102,   -- 99
      .prim "space_bad_move_dst",   -- 100
      .jmp 103,   -- 101
      .store (Ref.at "pte" (.var "d")) (.var "x"),   -- 102
      .jmp 104,   -- 103
      .assign "i" (.add (.var "i") (.lit 1)),   -- 104
      .jmp 93,   -- 105
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 106
      .assign "dir" (.sub (.lit 1) (.var "dir")),   -- 107
      .jmp 48   -- 108
    ] := by
  decide

/-! ## Emitted statement 2: `space_move_pages` -/

/-- Model body of `cur = space_move_seek(S, base_va, cur, lim)`:
advances `cur` to the first page index in `[cur, lim)` with `pte[base_va + cur] ≠ 0`,
or `lim` if all are empty. -/
def seekBody : Stmt :=
  .seq (.assign "scan" (.lit 1))
  (.«while» (.and (.lt (.var "cur") (.var "lim")) (.ne (.var "scan") (.lit 0)))
    (.seq (.load "z" (pteOf (.add (.var "base_va") (.var "cur"))))
          (.ite (.eq (.var "z") (.lit 0))
            (.assign "cur" (.add (.var "cur") (.lit 1)))
            (.assign "scan" (.lit 0)))))

/-- Model body of `space_move_batch(S, src_va, dst_va, cur, cnt)`:
atomic summary of our proved `space_move_run` over `[cur, cur + cnt)`:
moves each nonzero PTE verbatim and flushes its source TLB slot. -/
def batchSpec : Stmt :=
  .seq (.assign "bi" (.lit 0))
  (.«while» (.lt (.var "bi") (.var "cnt"))
    (.seq (.load "bx" (pteOf (.add (.add (.var "src_va") (.var "cur")) (.var "bi"))))
    (.seq (.ite (.ne (.var "bx") (.lit 0))
            (.seq (.store (pteOf (.add (.add (.var "src_va") (.var "cur")) (.var "bi"))) (.lit 0))
            (.seq (.store (tlbOf (.add (.add (.var "src_va") (.var "cur")) (.var "bi"))) (.lit 0))
                  (.store (pteOf (.add (.add (.var "dst_va") (.var "cur")) (.var "bi"))) (.var "bx"))))
            .skip)
          (.assign "bi" (.add (.var "bi") (.lit 1))))))

/-- `space_move_pages(S, old_va, new_va, npages)`:
Moves all mapped/untouched pages across `npages` in batches of at most
`SPACE_RUN_MAX`, reserving destination page tables per mapped batch.
On OOM mid-move (`space_move_reserve == 0`), rolls back every already-moved
batch from `new_va` back to `old_va` (with TLB shootdown of `new_va`) and
trims empty destination tables, returning `0`. Returns `1` on full success. -/
def movePages : Stmt :=
  .seq (.assign "off" (.lit 0))
  (.seq (.assign "ok" (.lit 1))
  (.seq (.«while» (.and (.lt (.var "off") (.var "npages")) (.ne (.var "ok") (.lit 0)))
          (.seq (.assign "base_va" (.var "old_va"))
          (.seq (.assign "cur" (.var "off"))
          (.seq (.assign "lim" (.var "npages"))
          (.seq (.call "cur = space_move_seek(S, base_va, cur, lim)" seekBody)
          (.seq (.assign "off" (.var "cur"))
          (.ite (.lt (.var "off") (.var "npages"))
            (.seq (.assign "k" (.sub (.var "npages") (.var "off")))
            (.seq (.ite (.lt runMax (.var "k")) (.assign "k" runMax) .skip)
            (.seq (.call "ok = space_move_reserve(S, new_va, off, k)"
                    (.load "ok" (Ref.at "rsv" (.var "off"))))
            (.ite (.ne (.var "ok") (.lit 0))
              (.seq (.assign "src_va" (.var "old_va"))
              (.seq (.assign "dst_va" (.var "new_va"))
              (.seq (.assign "cur" (.var "off"))
              (.seq (.assign "cnt" (.var "k"))
              (.seq (.call "space_move_batch(S, src_va, dst_va, cur, cnt)" batchSpec)
                    (.assign "off" (.add (.var "off") (.var "k"))))))))
              .skip))))
            .skip)))))))
  (.ite (.eq (.var "ok") (.lit 0))
    (.seq (.assign "r" (.lit 0))
    (.seq (.«while» (.lt (.var "r") (.var "off"))
            (.seq (.assign "base_va" (.var "new_va"))
            (.seq (.assign "cur" (.var "r"))
            (.seq (.assign "lim" (.var "off"))
            (.seq (.call "cur = space_move_seek(S, base_va, cur, lim)" seekBody)
            (.seq (.assign "r" (.var "cur"))
            (.ite (.lt (.var "r") (.var "off"))
              (.seq (.assign "rk" (.sub (.var "off") (.var "r")))
              (.seq (.ite (.lt runMax (.var "rk")) (.assign "rk" runMax) .skip)
              (.seq (.assign "src_va" (.var "new_va"))
              (.seq (.assign "dst_va" (.var "old_va"))
              (.seq (.assign "cur" (.var "r"))
              (.seq (.assign "cnt" (.var "rk"))
              (.seq (.call "space_move_batch(S, src_va, dst_va, cur, cnt)" batchSpec)
                    (.assign "r" (.add (.var "r") (.var "rk"))))))))))
              .skip)))))))
          (.prim "space_move_trim")))
    .skip)))

def progPages : List Instr := compile movePages 0

/-! ## Proof of `space_move_pages` (multi-batch move + mid-move OOM rollback) -/

private def noBounds : Bounds := fun _ _ => none

/-- `seekBody` advances `cur` to `cur' ∈ [cur, lim]` skipping only empty `pte` slots,
leaving all memory and all other locals untouched. -/
theorem seek_tr (id : Nat) (g0 : Store) (l0 : Loc)
    (hle : l0 "cur" ≤ l0 "lim") :
    Tr noBounds id ((5 + 2) * (l0 "lim" - l0 "cur" + 1) + 2)
      (fun g l => g = g0 ∧ l = l0)
      seekBody
      (fun g l =>
        g = g0 ∧
        l0 "cur" ≤ l "cur" ∧ l "cur" ≤ l0 "lim" ∧
        (∀ j, l0 "cur" ≤ j → j < l "cur" → g "pte" (l0 "base_va" + j) = 0) ∧
        (l "cur" < l0 "lim" → g "pte" (l0 "base_va" + l "cur") ≠ 0) ∧
        (∀ x, x ≠ "cur" → x ≠ "scan" → x ≠ "z" → l x = l0 x)) := by
  unfold seekBody
  let P (g : Store) (l : Loc) : Prop :=
    g = g0 ∧
    l0 "cur" ≤ l "cur" ∧ l "cur" ≤ l0 "lim" ∧
    (∀ j, l0 "cur" ≤ j → j < l "cur" → g "pte" (l0 "base_va" + j) = 0) ∧
    (l "scan" = 0 → l "cur" < l0 "lim" ∧ g "pte" (l0 "base_va" + l "cur") ≠ 0) ∧
    (∀ x, x ≠ "cur" → x ≠ "scan" → x ≠ "z" → l x = l0 x)
  let V (_ : Store) (l : Loc) : Nat := (l0 "lim" - l "cur") + (if l "scan" ≠ 0 then 1 else 0)
  have hinit : Tr noBounds id 1 (fun g l => g = g0 ∧ l = l0) (.assign "scan" (.lit 1))
      (fun g l => P g l ∧ V g l ≤ l0 "lim" - l0 "cur" + 1) :=
    Tr.wp (fun g l ⟨hg, hl⟩ => by
      subst g l
      simp [wp, Expr.eval, upd, P, V, hle]
      exact ⟨fun j h1 h2 => by omega, fun x _ h2 _ hx => absurd hx h2⟩)
  have hbody : ∀ v, Tr noBounds id 5
      (fun g l => P g l ∧ (Cond.and (.lt (.var "cur") (.var "lim")) (.ne (.var "scan") (.lit 0))).eval ⟨0, id, l⟩ = true ∧ V g l = v)
      (.seq (.load "z" (pteOf (.add (.var "base_va") (.var "cur"))))
            (.ite (.eq (.var "z") (.lit 0))
              (.assign "cur" (.add (.var "cur") (.lit 1)))
              (.assign "scan" (.lit 0))))
      (fun g l => P g l ∧ V g l < v) := by
    intro v
    refine Tr.wp (fun g l ⟨hP, hcond, hv⟩ => ?_)
    have hbc : l "cur" < l "lim" ∧ l "scan" ≠ 0 := by
      simp [Cond.eval, Expr.eval] at hcond
      exact ⟨of_decide_eq_true hcond.1, hcond.2⟩
    have hlim : l "lim" = l0 "lim" := hP.2.2.2.2.2 "lim" (by decide) (by decide) (by decide)
    have hbase : l "base_va" = l0 "base_va" := hP.2.2.2.2.2 "base_va" (by decide) (by decide) (by decide)
    simp only [wp, Cond.eval, Expr.eval, Ref.eval, pteOf, Ref.at, inB, noBounds, upd]
    refine ⟨trivial, ?_, ?_⟩
    · intro hz
      have hz' : g "pte" (l0 "base_va" + l "cur") = 0 := by
        simpa [hbase] using hz
      refine ⟨⟨hP.1, by simp; omega, by simp; omega, ?_, ?_, ?_⟩, ?_⟩
      · intro j hj1 hj2
        simp at hj2
        by_cases hje : j = l "cur"
        · subst hje; exact hz'
        · exact hP.2.2.2.1 j hj1 (by omega)
      · intro hs; exfalso; simp at hs; exact hbc.2 hs
      · intro x hx1 hx2 hx3
        simp [hx1, hx3]; exact hP.2.2.2.2.2 x hx1 hx2 hx3
      · dsimp only [V] at hv ⊢; simp [hbc.2] at hv ⊢; omega
    · intro hz
      have hz' : g "pte" (l0 "base_va" + l "cur") ≠ 0 := by
        simpa [hbase] using hz
      refine ⟨⟨hP.1, by simp; exact hP.2.1, by simp; exact hP.2.2.1, by simp; exact hP.2.2.2.1, ?_, ?_⟩, ?_⟩
      · intro _; simp; exact ⟨by omega, hz'⟩
      · intro x hx1 hx2 hx3
        simp [hx2, hx3]; exact hP.2.2.2.2.2 x hx1 hx2 hx3
      · dsimp only [V] at hv ⊢; simp [hbc.2] at hv ⊢; omega
  have hloop := Tr.while hbody (l0 "lim" - l0 "cur" + 1)
  refine Tr.conseq (Tr.seq hinit hloop) (by omega) (fun _ _ h => h) ?_
  intro g l ⟨hP, hnc⟩
  have hlim : l "lim" = l0 "lim" := hP.2.2.2.2.2 "lim" (by decide) (by decide) (by decide)
  have hnc' : ¬ (l "cur" < l "lim" ∧ l "scan" ≠ 0) := by
    simp [Cond.eval, Expr.eval] at hnc
    intro ⟨h1, h2⟩; exact h2 (hnc (decide_eq_true h1))
  refine ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, ?_, hP.2.2.2.2.2⟩
  intro hlt
  by_cases hs : l "scan" = 0
  · exact (hP.2.2.2.2.1 hs).2
  · exfalso; exact hnc' ⟨by omega, hs⟩

/-- `batchSpec` moves every nonzero PTE in `[src_va + cur, src_va + cur + cnt)`
to `[dst_va + cur, dst_va + cur + cnt)`, clearing each source PTE and its TLB
slot, assuming the two windows are disjoint and destination starts empty. -/
theorem batch_tr (id : Nat) (g0 : Store) (l0 : Loc)
    (hdisj : l0 "src_va" + l0 "cur" + l0 "cnt" ≤ l0 "dst_va" + l0 "cur" ∨
             l0 "dst_va" + l0 "cur" + l0 "cnt" ≤ l0 "src_va" + l0 "cur")
    (hempty : ∀ j, j < l0 "cnt" → g0 "pte" (l0 "dst_va" + l0 "cur" + j) = 0) :
    Tr noBounds id ((8 + 2) * l0 "cnt" + 2)
      (fun g l => g = g0 ∧ l = l0)
      batchSpec
      (fun g l =>
        (∀ j, j < l0 "cnt" →
          g "pte" (l0 "src_va" + l0 "cur" + j) = 0 ∧
          g "pte" (l0 "dst_va" + l0 "cur" + j) = g0 "pte" (l0 "src_va" + l0 "cur" + j) ∧
          (g0 "pte" (l0 "src_va" + l0 "cur" + j) ≠ 0 →
            g "tlb" (l0 "src_va" + l0 "cur" + j) = 0)) ∧
        (∀ a, ¬ (l0 "src_va" + l0 "cur" ≤ a ∧ a < l0 "src_va" + l0 "cur" + l0 "cnt") →
              ¬ (l0 "dst_va" + l0 "cur" ≤ a ∧ a < l0 "dst_va" + l0 "cur" + l0 "cnt") →
              g "pte" a = g0 "pte" a) ∧
        (∀ a, ¬ (l0 "src_va" + l0 "cur" ≤ a ∧ a < l0 "src_va" + l0 "cur" + l0 "cnt") →
              g "tlb" a = g0 "tlb" a) ∧
        (∀ a, g "rsv" a = g0 "rsv" a) ∧
        (∀ x, x ≠ "bi" → x ≠ "bx" → l x = l0 x)) := by
  unfold batchSpec
  let src := l0 "src_va" + l0 "cur"
  let dst := l0 "dst_va" + l0 "cur"
  let cnt := l0 "cnt"
  let P (g : Store) (l : Loc) : Prop :=
    l "bi" ≤ cnt ∧
    (∀ j, j < l "bi" →
      g "pte" (src + j) = 0 ∧
      g "pte" (dst + j) = g0 "pte" (src + j) ∧
      (g0 "pte" (src + j) ≠ 0 → g "tlb" (src + j) = 0)) ∧
    (∀ j, l "bi" ≤ j → j < cnt →
      g "pte" (src + j) = g0 "pte" (src + j) ∧
      g "pte" (dst + j) = 0) ∧
    (∀ a, ¬ (src ≤ a ∧ a < src + cnt) → ¬ (dst ≤ a ∧ a < dst + cnt) → g "pte" a = g0 "pte" a) ∧
    (∀ a, ¬ (src ≤ a ∧ a < src + cnt) → g "tlb" a = g0 "tlb" a) ∧
    (∀ a, g "rsv" a = g0 "rsv" a) ∧
    (∀ x, x ≠ "bi" → x ≠ "bx" → l x = l0 x)
  let V (_ : Store) (l : Loc) : Nat := cnt - l "bi"
  have hinit : Tr noBounds id 1 (fun g l => g = g0 ∧ l = l0) (.assign "bi" (.lit 0))
      (fun g l => P g l ∧ V g l ≤ cnt) :=
    Tr.wp (fun g l ⟨hg, hl⟩ => by
      subst g l
      simp [wp, Expr.eval, upd, P, V]
      exact ⟨fun j hj => hempty j hj, fun x h1 _ hx => absurd hx h1⟩)
  have hbody : ∀ v, Tr noBounds id 8
      (fun g l => P g l ∧ (Cond.lt (.var "bi") (.var "cnt")).eval ⟨0, id, l⟩ = true ∧ V g l = v)
      (.seq (.load "bx" (pteOf (.add (.add (.var "src_va") (.var "cur")) (.var "bi"))))
      (.seq (.ite (.ne (.var "bx") (.lit 0))
              (.seq (.store (pteOf (.add (.add (.var "src_va") (.var "cur")) (.var "bi"))) (.lit 0))
              (.seq (.store (tlbOf (.add (.add (.var "src_va") (.var "cur")) (.var "bi"))) (.lit 0))
                    (.store (pteOf (.add (.add (.var "dst_va") (.var "cur")) (.var "bi"))) (.var "bx"))))
              .skip)
            (.assign "bi" (.add (.var "bi") (.lit 1)))))
      (fun g l => P g l ∧ V g l < v) := by
    intro v
    refine Tr.conseq (Tr.wp (fun g l ⟨hP, hcond, hv⟩ => ?_)) (by decide) (fun _ _ h => h) (fun _ _ h => h)
    have hcnt : l "cnt" = cnt := hP.2.2.2.2.2.2 "cnt" (by decide) (by decide)
    have hsrc : l "src_va" + l "cur" = src := by
      rw [hP.2.2.2.2.2.2 "src_va" (by decide) (by decide),
          hP.2.2.2.2.2.2 "cur" (by decide) (by decide)]
    have hdst : l "dst_va" + l "cur" = dst := by
      rw [hP.2.2.2.2.2.2 "dst_va" (by decide) (by decide),
          hP.2.2.2.2.2.2 "cur" (by decide) (by decide)]
    have hlt : l "bi" < cnt := by simpa [Cond.eval, Expr.eval, hcnt] using hcond
    have hcur : g "pte" (src + l "bi") = g0 "pte" (src + l "bi") :=
      (hP.2.2.1 (l "bi") (Nat.le_refl _) hlt).1
    simp only [wp, Cond.eval, Expr.eval, Ref.eval, pteOf, tlbOf, Ref.at, inB, noBounds, upd,
               hsrc, hdst, hcur]
    refine ⟨trivial, ?_, ?_⟩
    · intro hnz
      have hnz' : g0 "pte" (src + l "bi") ≠ 0 := by simpa using hnz
      refine ⟨trivial, trivial, trivial, ?_, by dsimp only [V] at hv ⊢; simp at hv ⊢; omega⟩
      refine ⟨by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj
        simp at hj
        by_cases hje : j = l "bi"
        · subst hje
          refine ⟨?_, ?_, ?_⟩
          · simp [Store.set, hsrc, hdst]; omega
          · simp [Store.set, hsrc, hdst]
          · intro _; simp [Store.set, hsrc, hdst]
        · have hprev := hP.2.1 j (by omega)
          refine ⟨?_, ?_, ?_⟩
          · simp [Store.set, hsrc, hdst]
            split
            · exfalso; omega
            · exact hprev.1
          · simp [Store.set, hsrc, hdst]
            split
            · exfalso; omega
            · split
              · exfalso; omega
              · exact hprev.2.1
          · intro h0; simp [Store.set, hsrc, hdst]
            intro _; exact hprev.2.2 h0
      · intro j hj1 hj2
        simp at hj1
        have hprev := hP.2.2.1 j (by omega) hj2
        refine ⟨?_, ?_⟩
        · simp [Store.set, hsrc, hdst]
          split
          · exfalso; omega
          · split
            · exfalso; omega
            · exact hprev.1
        · simp [Store.set, hsrc, hdst]
          split
          · exfalso; omega
          · split
            · exfalso; omega
            · exact hprev.2
      · intro a ha1 ha2
        simp [Store.set, hsrc, hdst]; split <;> try omega
        split <;> try omega
        exact hP.2.2.2.1 a ha1 ha2
      · intro a ha
        simp [Store.set, hsrc, hdst]; split <;> try omega
        exact hP.2.2.2.2.1 a ha
      · intro a; simp [Store.set]; exact hP.2.2.2.2.2.1 a
      · intro x hx1 hx2; simp [hx1, hx2]; exact hP.2.2.2.2.2.2 x hx1 hx2
    · intro hz
      have hz' : g0 "pte" (src + l "bi") = 0 := by simpa using hz
      refine ⟨⟨by simp; omega, ?_, ?_, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1, ?_⟩,
              by dsimp only [V] at hv ⊢; simp at hv ⊢; omega⟩
      · intro j hj
        simp at hj
        by_cases hje : j = l "bi"
        · subst hje
          exact ⟨by rw [hcur, hz'], by rw [(hP.2.2.1 _ (Nat.le_refl _) hlt).2, hz'], fun hc => absurd hz' hc⟩
        · exact hP.2.1 j (by omega)
      · intro j hj1 hj2; simp at hj1; exact hP.2.2.1 j (by omega) hj2
      · intro x hx1 hx2; simp [hx1, hx2]; exact hP.2.2.2.2.2.2 x hx1 hx2
  have hloop := Tr.while hbody cnt
  refine Tr.conseq (Tr.seq hinit hloop) (by omega) (fun _ _ h => h) ?_
  intro g l ⟨hP, hnc⟩
  have hcnt : l "cnt" = cnt := hP.2.2.2.2.2.2 "cnt" (by decide) (by decide)
  have hge : ¬ (l "bi" < cnt) := by simpa [Cond.eval, Expr.eval, hcnt] using hnc
  refine ⟨fun j hj => hP.2.1 j (by omega), hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2⟩

/-- Main sequential theorem for `space_move_pages`:
For arbitrary `npages`, disjoint `[old_va, old_va + npages)` and
`[new_va, new_va + npages)`, empty destination, arbitrary initial source PTEs
`orig`, and an arbitrary OOM oracle `rsv`:
* On success (`ok ≠ 0`): every source PTE is moved verbatim to `new_va`, every
  source PTE is cleared, and every moved source page's TLB slot is flushed.
* On mid-move OOM (`ok = 0`): every already-moved PTE is cleanly rolled back
  verbatim to `old_va`, every destination PTE is `0`, and every temporarily
  moved destination page's TLB slot is flushed.
* No PTE outside `[old_va, old_va + npages) ∪ [new_va, new_va + npages)` is
  ever modified. -/
theorem movePages_correct (id : Nat) (g0 : Store) (l0 : Loc)
    (hdisj : l0 "old_va" + l0 "npages" ≤ l0 "new_va" ∨
             l0 "new_va" + l0 "npages" ≤ l0 "old_va")
    (hempty : ∀ j, j < l0 "npages" → g0 "pte" (l0 "new_va" + j) = 0) :
    ∃ N, Tr noBounds id N
      (fun g l => g = g0 ∧ l = l0)
      movePages
      (fun g l =>
        (l "ok" ≠ 0 →
          ∀ j, j < l0 "npages" →
            g "pte" (l0 "new_va" + j) = g0 "pte" (l0 "old_va" + j) ∧
            g "pte" (l0 "old_va" + j) = 0 ∧
            (g0 "pte" (l0 "old_va" + j) ≠ 0 → g "tlb" (l0 "old_va" + j) = 0)) ∧
        (l "ok" = 0 →
          ∀ j, j < l0 "npages" →
            g "pte" (l0 "old_va" + j) = g0 "pte" (l0 "old_va" + j) ∧
            g "pte" (l0 "new_va" + j) = 0 ∧
            (j < l "off" → g0 "pte" (l0 "old_va" + j) ≠ 0 →
              g "tlb" (l0 "new_va" + j) = 0)) ∧
        (∀ a, ¬ (l0 "old_va" ≤ a ∧ a < l0 "old_va" + l0 "npages") →
              ¬ (l0 "new_va" ≤ a ∧ a < l0 "new_va" + l0 "npages") →
              g "pte" a = g0 "pte" a)) := by
  let oldV := l0 "old_va"
  let newV := l0 "new_va"
  let np := l0 "npages"
  let Bstep := 7 * (np + 1) + 220
  let FInv (g : Store) (l : Loc) : Prop :=
    l "old_va" = oldV ∧ l "new_va" = newV ∧ l "npages" = np ∧ l "S" = l0 "S" ∧
    l "off" ≤ np ∧
    (∀ j, j < l "off" →
      g "pte" (oldV + j) = 0 ∧
      g "pte" (newV + j) = g0 "pte" (oldV + j) ∧
      (g0 "pte" (oldV + j) ≠ 0 → g "tlb" (oldV + j) = 0)) ∧
    (∀ j, l "off" ≤ j → j < np →
      g "pte" (oldV + j) = g0 "pte" (oldV + j) ∧
      g "pte" (newV + j) = 0) ∧
    (∀ a, ¬ (oldV ≤ a ∧ a < oldV + np) → ¬ (newV ≤ a ∧ a < newV + np) →
      g "pte" a = g0 "pte" a) ∧
    (∀ a, g "rsv" a = g0 "rsv" a)
  let FV (_ : Store) (l : Loc) : Nat := (np - l "off") + (if l "ok" ≠ 0 then 1 else 0)
  let RInv (wm : Nat) (g : Store) (l : Loc) : Prop :=
    l "old_va" = oldV ∧ l "new_va" = newV ∧ l "npages" = np ∧ l "S" = l0 "S" ∧
    l "ok" = 0 ∧ l "off" = wm ∧ l "r" ≤ wm ∧ wm ≤ np ∧
    (∀ j, j < l "r" →
      g "pte" (oldV + j) = g0 "pte" (oldV + j) ∧
      g "pte" (newV + j) = 0 ∧
      (g0 "pte" (oldV + j) ≠ 0 → g "tlb" (newV + j) = 0)) ∧
    (∀ j, l "r" ≤ j → j < wm →
      g "pte" (oldV + j) = 0 ∧
      g "pte" (newV + j) = g0 "pte" (oldV + j)) ∧
    (∀ j, wm ≤ j → j < np →
      g "pte" (oldV + j) = g0 "pte" (oldV + j) ∧
      g "pte" (newV + j) = 0) ∧
    (∀ a, ¬ (oldV ≤ a ∧ a < oldV + np) → ¬ (newV ≤ a ∧ a < newV + np) →
      g "pte" a = g0 "pte" a)
  let RV (wm : Nat) (_ : Store) (l : Loc) : Nat := wm - l "r"
  -- Forward loop step
  have hFbody : ∀ v, Tr noBounds id Bstep
      (fun g l => FInv g l ∧ (Cond.and (.lt (.var "off") (.var "npages")) (.ne (.var "ok") (.lit 0))).eval ⟨0, id, l⟩ = true ∧ FV g l = v)
      (.seq (.assign "base_va" (.var "old_va"))
      (.seq (.assign "cur" (.var "off"))
      (.seq (.assign "lim" (.var "npages"))
      (.seq (.call "cur = space_move_seek(S, base_va, cur, lim)" seekBody)
      (.seq (.assign "off" (.var "cur"))
      (.ite (.lt (.var "off") (.var "npages"))
        (.seq (.assign "k" (.sub (.var "npages") (.var "off")))
        (.seq (.ite (.lt runMax (.var "k")) (.assign "k" runMax) .skip)
        (.seq (.call "ok = space_move_reserve(S, new_va, off, k)"
                (.load "ok" (Ref.at "rsv" (.var "off"))))
        (.ite (.ne (.var "ok") (.lit 0))
          (.seq (.assign "src_va" (.var "old_va"))
          (.seq (.assign "dst_va" (.var "new_va"))
          (.seq (.assign "cur" (.var "off"))
          (.seq (.assign "cnt" (.var "k"))
          (.seq (.call "space_move_batch(S, src_va, dst_va, cur, cnt)" batchSpec)
                (.assign "off" (.add (.var "off") (.var "k"))))))))
          .skip))))
        .skip))))))
      (fun g l => FInv g l ∧ FV g l < v) := by
    intro v g l ⟨hF, hcond, hv⟩
    obtain ⟨hold, hnew, hnp, hS, hoffle, hdone, hrem, hout, hrsv⟩ := hF
    have hlt : l "off" < np ∧ l "ok" ≠ 0 := by
      simpa [Cond.eval, Expr.eval, hnp] using hcond
    let l1a := upd l "base_va" oldV
    let l1b := upd l1a "cur" (l "off")
    let l1 := upd l1b "lim" np
    have hpre1 : Tr noBounds id 1 (fun g' l' => g' = g ∧ l' = l) (.assign "base_va" (.var "old_va"))
        (fun g' l' => g' = g ∧ l' = l1a) :=
      Tr.wp (fun _ _ ⟨hg, hl⟩ => by subst hg hl; simp [wp, Expr.eval, l1a, hold])
    have hpre2 : Tr noBounds id 1 (fun g' l' => g' = g ∧ l' = l1a) (.assign "cur" (.var "off"))
        (fun g' l' => g' = g ∧ l' = l1b) :=
      Tr.wp (fun _ _ ⟨hg, hl⟩ => by subst hg hl; simp [wp, Expr.eval, l1b, l1a, upd])
    have hpre3 : Tr noBounds id 1 (fun g' l' => g' = g ∧ l' = l1b) (.assign "lim" (.var "npages"))
        (fun g' l' => g' = g ∧ l' = l1) :=
      Tr.wp (fun _ _ ⟨hg, hl⟩ => by subst hg hl; simp [wp, Expr.eval, l1, l1b, l1a, upd, hnp])
    have hsk := Tr.call (t := "cur = space_move_seek(S, base_va, cur, lim)")
      (seek_tr id g l1 (by simp [l1, l1b, l1a, upd, hoffle]))
    have hpost : Tr noBounds id 200
        (fun g' l' =>
          g' = g ∧ l1 "cur" ≤ l' "cur" ∧ l' "cur" ≤ l1 "lim" ∧
          (∀ j, l1 "cur" ≤ j → j < l' "cur" → g' "pte" (l1 "base_va" + j) = 0) ∧
          (l' "cur" < l1 "lim" → g' "pte" (l1 "base_va" + l' "cur") ≠ 0) ∧
          (∀ x, x ≠ "cur" → x ≠ "scan" → x ≠ "z" → l' x = l1 x))
        (.seq (.assign "off" (.var "cur"))
        (.ite (.lt (.var "off") (.var "npages"))
          (.seq (.assign "k" (.sub (.var "npages") (.var "off")))
          (.seq (.ite (.lt runMax (.var "k")) (.assign "k" runMax) .skip)
          (.seq (.call "ok = space_move_reserve(S, new_va, off, k)"
                  (.load "ok" (Ref.at "rsv" (.var "off"))))
          (.ite (.ne (.var "ok") (.lit 0))
            (.seq (.assign "src_va" (.var "old_va"))
            (.seq (.assign "dst_va" (.var "new_va"))
            (.seq (.assign "cur" (.var "off"))
            (.seq (.assign "cnt" (.var "k"))
            (.seq (.call "space_move_batch(S, src_va, dst_va, cur, cnt)" batchSpec)
                  (.assign "off" (.add (.var "off") (.var "k"))))))))
            .skip))))
          .skip))
        (fun g' l' => FInv g' l' ∧ FV g' l' < v) := by
      intro g1 l2 ⟨hg, hc1, hc2, hskip, hhit, hloc⟩
      subst g1
      have hc1' : l "off" ≤ l2 "cur" := by simpa [l1, l1b, l1a, upd] using hc1
      have hc2' : l2 "cur" ≤ np := by simpa [l1, l1b, l1a, upd] using hc2
      have hskip' : ∀ j, l "off" ≤ j → j < l2 "cur" → g "pte" (oldV + j) = 0 := by
        simpa [l1, l1b, l1a, upd] using hskip
      have hold2 : l2 "old_va" = oldV := by rw [hloc "old_va" (by decide) (by decide) (by decide)]; simp [l1, l1b, l1a, upd, hold]
      have hnew2 : l2 "new_va" = newV := by rw [hloc "new_va" (by decide) (by decide) (by decide)]; simp [l1, l1b, l1a, upd, hnew]
      have hnp2 : l2 "npages" = np := by rw [hloc "npages" (by decide) (by decide) (by decide)]; simp [l1, l1b, l1a, upd, hnp]
      have hS2 : l2 "S" = l0 "S" := by rw [hloc "S" (by decide) (by decide) (by decide)]; simp [l1, l1b, l1a, upd, hS]
      have hok2 : l2 "ok" = l "ok" := by rw [hloc "ok" (by decide) (by decide) (by decide)]; simp [l1, l1b, l1a, upd]
      have hFskip : ∀ j, j < l2 "cur" →
          g "pte" (oldV + j) = 0 ∧ g "pte" (newV + j) = g0 "pte" (oldV + j) ∧
          (g0 "pte" (oldV + j) ≠ 0 → g "tlb" (oldV + j) = 0) := by
        intro j hj
        by_cases hjo : j < l "off"
        · exact hdone j hjo
        · have hzr := hskip' j (by omega) hj
          have hrm := hrem j (by omega) (by omega)
          have h0 : g0 "pte" (oldV + j) = 0 := by omega
          exact ⟨hzr, by rw [hrm.2, h0], fun hc => absurd h0 hc⟩
      let off' := l2 "cur"
      let l2a := upd l2 "off" off'
      have hstep_off : Tr noBounds id 1 (fun g' l' => g' = g ∧ l' = l2)
          (.assign "off" (.var "cur")) (fun g' l' => g' = g ∧ l' = l2a) :=
        Tr.wp (fun _ _ ⟨hg, hl⟩ => by subst hg hl; exact ⟨rfl, rfl⟩)
      by_cases hcurlt : off' < np
      · let kval := if 16 < np - off' then 16 else np - off'
        have hkpos : 0 < kval := by dsimp [kval]; split <;> omega
        have hkle : kval ≤ 16 := by dsimp [kval]; split <;> omega
        have hkbound : off' + kval ≤ np := by dsimp [kval]; split <;> omega
        let l2b := upd (upd l2a "k" kval) "ok" (g "rsv" off')
        have hstep_mid1 : Tr noBounds id 1 (fun g' l' => g' = g ∧ l' = l2a)
            (.assign "k" (.sub (.var "npages") (.var "off")))
            (fun g' l' => g' = g ∧ l' = upd l2a "k" (np - off')) :=
          Tr.wp (fun _ _ ⟨hg, hl⟩ => by subst hg hl; simp [wp, Expr.eval, l2a, upd, hnp2])
        have hstep_mid2 : Tr noBounds id 4 (fun g' l' => g' = g ∧ l' = upd l2a "k" (np - off'))
            (.ite (.lt runMax (.var "k")) (.assign "k" runMax) .skip)
            (fun g' l' => g' = g ∧ l' = upd l2a "k" kval) :=
          Tr.conseq (Tr.wp (fun g' l' ⟨hg, hl⟩ => by
            subst g' l'
            simp only [wp, Cond.eval, Expr.eval, runMax, upd]
            constructor
            · intro hc
              have hc' : 16 < np - off' := by simpa using hc
              refine ⟨trivial, ?_⟩; funext x; by_cases hx : x = "k" <;> simp [hx, kval, hc']
            · intro hc
              have hc' : ¬ (16 < np - off') := by simpa using hc
              refine ⟨trivial, ?_⟩; funext x; by_cases hx : x = "k" <;> simp [hx, kval, hc']))
            (by decide) (fun _ _ h => h) (fun _ _ h => h)
        have hstep_mid3 : Tr noBounds id 1 (fun g' l' => g' = g ∧ l' = upd l2a "k" kval)
            (.call "ok = space_move_reserve(S, new_va, off, k)" (.load "ok" (Ref.at "rsv" (.var "off"))))
            (fun g' l' => g' = g ∧ l' = l2b) :=
          Tr.wp (fun _ _ ⟨hg, hl⟩ => by subst hg hl; simp [wp, Expr.eval, Ref.eval, Ref.at, inB, noBounds, l2b, l2a, upd])
        have hthen : Tr noBounds id 180 (fun g' l' => g' = g ∧ l' = l2b)
            (.ite (.ne (.var "ok") (.lit 0))
              (.seq (.assign "src_va" (.var "old_va"))
              (.seq (.assign "dst_va" (.var "new_va"))
              (.seq (.assign "cur" (.var "off"))
              (.seq (.assign "cnt" (.var "k"))
              (.seq (.call "space_move_batch(S, src_va, dst_va, cur, cnt)" batchSpec)
                    (.assign "off" (.add (.var "off") (.var "k"))))))))
              .skip)
            (fun g' l' => FInv g' l' ∧ FV g' l' < v) := by
          by_cases hrsv0 : g "rsv" off' = 0
          · refine Tr.conseq (Tr.ite_false (fun g' l' ⟨hg, hl⟩ => by subst g' l'; simp [Cond.eval, Expr.eval, l2b, upd, hrsv0])
              (Tr.wp (fun g' l' ⟨hg, hl⟩ => by
                subst g' l'
                refine ⟨⟨by simp [l2b, l2a, upd, hold2], by simp [l2b, l2a, upd, hnew2],
                         by simp [l2b, l2a, upd, hnp2], by simp [l2b, l2a, upd, hS2],
                         by simp [l2b, l2a, upd]; exact hc2',
                         by simp [l2b, l2a, upd]; exact hFskip,
                         by simp [l2b, l2a, upd]; exact fun j hj1 hj2 => hrem j (by omega) hj2,
                         hout, hrsv⟩, ?_⟩
                dsimp only [FV] at hv ⊢; simp [l2b, l2a, upd, hrsv0, hlt.2] at hv ⊢; omega)))
              (by simp [Stmt.size]) (fun _ _ h => h) (fun _ _ h => h)
          · let l3a := upd l2b "src_va" oldV
            let l3b := upd l3a "dst_va" newV
            let l3c := upd l3b "cur" off'
            let l3 := upd l3c "cnt" kval
            have hstep_s1 : Tr noBounds id 1 (fun g' l' => g' = g ∧ l' = l2b) (.assign "src_va" (.var "old_va"))
                (fun g' l' => g' = g ∧ l' = l3a) :=
              Tr.wp (fun _ _ ⟨hg, hl⟩ => by subst hg hl; simp [wp, Expr.eval, l3a, l2b, l2a, upd, hold2])
            have hstep_s2 : Tr noBounds id 1 (fun g' l' => g' = g ∧ l' = l3a) (.assign "dst_va" (.var "new_va"))
                (fun g' l' => g' = g ∧ l' = l3b) :=
              Tr.wp (fun _ _ ⟨hg, hl⟩ => by subst hg hl; simp [wp, Expr.eval, l3b, l3a, l2b, l2a, upd, hnew2])
            have hstep_s3 : Tr noBounds id 1 (fun g' l' => g' = g ∧ l' = l3b) (.assign "cur" (.var "off"))
                (fun g' l' => g' = g ∧ l' = l3c) :=
              Tr.wp (fun _ _ ⟨hg, hl⟩ => by subst hg hl; simp [wp, Expr.eval, l3c, l3b, l3a, l2b, l2a, upd])
            have hstep_s4 : Tr noBounds id 1 (fun g' l' => g' = g ∧ l' = l3c) (.assign "cnt" (.var "k"))
                (fun g' l' => g' = g ∧ l' = l3) :=
              Tr.wp (fun _ _ ⟨hg, hl⟩ => by subst hg hl; simp [wp, Expr.eval, l3, l3c, l3b, l3a, l2b, l2a, upd])
            have hbat := Tr.call (t := "space_move_batch(S, src_va, dst_va, cur, cnt)")
              (batch_tr id g l3
                (by simp [l3, l3c, l3b, l3a, upd]; omega)
                (fun j hj => by
                  simp [l3, l3c, l3b, l3a, upd] at hj ⊢
                  rw [Nat.add_assoc]
                  exact (hrem (off' + j) (by omega) (by omega)).2))
            have hbat' : Tr noBounds id 162 (fun g' l' => g' = g ∧ l' = l3)
                (.call "space_move_batch(S, src_va, dst_va, cur, cnt)" batchSpec)
                (fun g' l' =>
                  (∀ j, j < kval →
                    g' "pte" (oldV + off' + j) = 0 ∧
                    g' "pte" (newV + off' + j) = g "pte" (oldV + off' + j) ∧
                    (g "pte" (oldV + off' + j) ≠ 0 → g' "tlb" (oldV + off' + j) = 0)) ∧
                  (∀ a, ¬ (oldV + off' ≤ a ∧ a < oldV + off' + kval) →
                        ¬ (newV + off' ≤ a ∧ a < newV + off' + kval) →
                        g' "pte" a = g "pte" a) ∧
                  (∀ a, ¬ (oldV + off' ≤ a ∧ a < oldV + off' + kval) → g' "tlb" a = g "tlb" a) ∧
                  (∀ a, g' "rsv" a = g "rsv" a) ∧
                  (∀ x, x ≠ "bi" → x ≠ "bx" → l' x = l3 x)) :=
              Tr.conseq hbat (by have hc : l3 "cnt" = kval := by simp [l3, upd]
                                 rw [hc]; omega)
                (fun _ _ h => h) (fun g' l' h => by simpa [l3, l3c, l3b, l3a, upd] using h)
            have hstep_adv : Tr noBounds id 1
                (fun g' l' =>
                  (∀ j, j < kval →
                    g' "pte" (oldV + off' + j) = 0 ∧
                    g' "pte" (newV + off' + j) = g "pte" (oldV + off' + j) ∧
                    (g "pte" (oldV + off' + j) ≠ 0 → g' "tlb" (oldV + off' + j) = 0)) ∧
                  (∀ a, ¬ (oldV + off' ≤ a ∧ a < oldV + off' + kval) →
                        ¬ (newV + off' ≤ a ∧ a < newV + off' + kval) →
                        g' "pte" a = g "pte" a) ∧
                  (∀ a, ¬ (oldV + off' ≤ a ∧ a < oldV + off' + kval) → g' "tlb" a = g "tlb" a) ∧
                  (∀ a, g' "rsv" a = g "rsv" a) ∧
                  (∀ x, x ≠ "bi" → x ≠ "bx" → l' x = l3 x))
                (.assign "off" (.add (.var "off") (.var "k")))
                (fun g' l' => FInv g' l' ∧ FV g' l' < v) :=
              Tr.wp (fun g' l' ⟨hb1, hb2, hb3, hb4, hb5⟩ => by
                have hl_old : l' "old_va" = oldV := by rw [hb5 "old_va" (by decide) (by decide)]; simp [l3, l3c, l3b, l3a, l2b, l2a, upd, hold2]
                have hl_new : l' "new_va" = newV := by rw [hb5 "new_va" (by decide) (by decide)]; simp [l3, l3c, l3b, l3a, l2b, l2a, upd, hnew2]
                have hl_np : l' "npages" = np := by rw [hb5 "npages" (by decide) (by decide)]; simp [l3, l3c, l3b, l3a, l2b, l2a, upd, hnp2]
                have hl_S : l' "S" = l0 "S" := by rw [hb5 "S" (by decide) (by decide)]; simp [l3, l3c, l3b, l3a, l2b, l2a, upd, hS2]
                have hl_off : l' "off" = off' := by rw [hb5 "off" (by decide) (by decide)]; simp [l3, l3c, l3b, l3a, l2b, l2a, upd]
                have hl_k : l' "k" = kval := by rw [hb5 "k" (by decide) (by decide)]; simp [l3, l3c, l3b, l3a, l2b, l2a, upd]
                have hl_ok : l' "ok" = g "rsv" off' := by rw [hb5 "ok" (by decide) (by decide)]; simp [l3, l3c, l3b, l3a, l2b, l2a, upd]
                simp only [wp, Expr.eval, upd, hl_old, hl_new, hl_np, hl_S, hl_off, hl_k, hl_ok]
                refine ⟨⟨by simp [hl_old], by simp [hl_new], by simp [hl_np], by simp [hl_S],
                         by simp; exact hkbound, ?_, ?_, ?_, fun a => (hb4 a).trans (hrsv a)⟩, ?_⟩
                · intro j hj; simp at hj
                  by_cases hjl : j < off'
                  · have hfs := hFskip j hjl
                    have ho := hb2 (oldV + j) (by omega) (by omega)
                    have hn := hb2 (newV + j) (by omega) (by omega)
                    have ht := hb3 (oldV + j) (by omega)
                    exact ⟨ho.trans hfs.1, hn.trans hfs.2.1, fun h0 => ht.trans (hfs.2.2 h0)⟩
                  · have hbj := hb1 (j - off') (by omega)
                    have hrm := (hrem j (by omega) (by omega)).1
                    have he1 : oldV + off' + (j - off') = oldV + j := by omega
                    have he2 : newV + off' + (j - off') = newV + j := by omega
                    rw [he1, he2, hrm] at hbj
                    exact hbj
                · intro j hj1 hj2; simp at hj1
                  have ho := hb2 (oldV + j) (by omega) (by omega)
                  have hn := hb2 (newV + j) (by omega) (by omega)
                  have hrm := hrem j (by omega) hj2
                  exact ⟨ho.trans hrm.1, hn.trans hrm.2⟩
                · intro a ha1 ha2
                  exact (hb2 a (by omega) (by omega)).trans (hout a ha1 ha2)
                · dsimp only [FV] at hv ⊢; simp [hl_ok, hrsv0, hlt.2] at hv ⊢; omega)
            refine Tr.conseq (Tr.ite_true (fun g' l' ⟨hg, hl⟩ => by subst g' l'; simp [Cond.eval, Expr.eval, l2b, upd, hrsv0])
              (Tr.seq hstep_s1 (Tr.seq hstep_s2 (Tr.seq hstep_s3 (Tr.seq hstep_s4 (Tr.seq hbat' hstep_adv))))))
              (by omega) (fun _ _ h => h) (fun _ _ h => h)
        have hinner : Tr noBounds id 195 (fun g' l' => g' = g ∧ l' = l2a)
            (.ite (.lt (.var "off") (.var "npages"))
              (.seq (.assign "k" (.sub (.var "npages") (.var "off")))
              (.seq (.ite (.lt runMax (.var "k")) (.assign "k" runMax) .skip)
              (.seq (.call "ok = space_move_reserve(S, new_va, off, k)"
                      (.load "ok" (Ref.at "rsv" (.var "off"))))
              (.ite (.ne (.var "ok") (.lit 0))
                (.seq (.assign "src_va" (.var "old_va"))
                (.seq (.assign "dst_va" (.var "new_va"))
                (.seq (.assign "cur" (.var "off"))
                (.seq (.assign "cnt" (.var "k"))
                (.seq (.call "space_move_batch(S, src_va, dst_va, cur, cnt)" batchSpec)
                      (.assign "off" (.add (.var "off") (.var "k"))))))))
                .skip))))
              .skip)
            (fun g' l' => FInv g' l' ∧ FV g' l' < v) :=
          Tr.conseq (Tr.ite_true (fun g' l' ⟨hg, hl⟩ => by subst g' l'; simp [Cond.eval, Expr.eval, l2a, upd, hnp2, hcurlt])
            (Tr.seq hstep_mid1 (Tr.seq hstep_mid2 (Tr.seq hstep_mid3 hthen))))
            (by omega) (fun _ _ h => h) (fun _ _ h => h)
        exact Tr.conseq (Tr.seq hstep_off hinner) (by omega) (fun _ _ h => h) (fun _ _ h => h) g l2 ⟨rfl, rfl⟩
      · have hcureq : off' = np := by omega
        have hinner : Tr noBounds id 195 (fun g' l' => g' = g ∧ l' = l2a)
            (.ite (.lt (.var "off") (.var "npages"))
              (.seq (.assign "k" (.sub (.var "npages") (.var "off")))
              (.seq (.ite (.lt runMax (.var "k")) (.assign "k" runMax) .skip)
              (.seq (.call "ok = space_move_reserve(S, new_va, off, k)"
                      (.load "ok" (Ref.at "rsv" (.var "off"))))
              (.ite (.ne (.var "ok") (.lit 0))
                (.seq (.assign "src_va" (.var "old_va"))
                (.seq (.assign "dst_va" (.var "new_va"))
                (.seq (.assign "cur" (.var "off"))
                (.seq (.assign "cnt" (.var "k"))
                (.seq (.call "space_move_batch(S, src_va, dst_va, cur, cnt)" batchSpec)
                      (.assign "off" (.add (.var "off") (.var "k"))))))))
                .skip))))
              .skip)
            (fun g' l' => FInv g' l' ∧ FV g' l' < v) :=
          Tr.conseq (Tr.ite_false (fun g' l' ⟨hg, hl⟩ => by subst g' l'; simp [Cond.eval, Expr.eval, l2a, upd, hnp2, hcureq])
            (Tr.wp (fun g' l' ⟨hg, hl⟩ => by
              subst g' l'
              refine ⟨⟨by simp [l2a, upd, hold2], by simp [l2a, upd, hnew2],
                       by simp [l2a, upd, hnp2], by simp [l2a, upd, hS2],
                       by simp [l2a, upd, hcureq],
                       by simp [l2a, upd]; exact hFskip,
                       by simp [l2a, upd, hcureq]; omega, hout, hrsv⟩, ?_⟩
              dsimp only [FV] at hv ⊢; simp [l2a, upd, hok2, hlt.2, hcureq] at hv ⊢; omega)))
            (by simp [Stmt.size]) (fun _ _ h => h) (fun _ _ h => h)
        exact Tr.conseq (Tr.seq hstep_off hinner) (by omega) (fun _ _ h => h) (fun _ _ h => h) g l2 ⟨rfl, rfl⟩
    refine Tr.conseq (Tr.seq hpre1 (Tr.seq hpre2 (Tr.seq hpre3 (Tr.seq hsk hpost)))) ?_ (fun _ _ h => h) (fun _ _ h => h) g l ⟨rfl, rfl⟩
    have hl1 : l1 "lim" - l1 "cur" ≤ np := by simp [l1, l1b, l1a, upd]
    omega
  -- Rollback loop step
  have hRbody : ∀ wm, wm ≤ np → ∀ v, Tr noBounds id Bstep
      (fun g l => RInv wm g l ∧ (Cond.lt (.var "r") (.var "off")).eval ⟨0, id, l⟩ = true ∧ RV wm g l = v)
      (.seq (.assign "base_va" (.var "new_va"))
      (.seq (.assign "cur" (.var "r"))
      (.seq (.assign "lim" (.var "off"))
      (.seq (.call "cur = space_move_seek(S, base_va, cur, lim)" seekBody)
      (.seq (.assign "r" (.var "cur"))
      (.ite (.lt (.var "r") (.var "off"))
        (.seq (.assign "rk" (.sub (.var "off") (.var "r")))
        (.seq (.ite (.lt runMax (.var "rk")) (.assign "rk" runMax) .skip)
        (.seq (.assign "src_va" (.var "new_va"))
        (.seq (.assign "dst_va" (.var "old_va"))
        (.seq (.assign "cur" (.var "r"))
        (.seq (.assign "cnt" (.var "rk"))
        (.seq (.call "space_move_batch(S, src_va, dst_va, cur, cnt)" batchSpec)
              (.assign "r" (.add (.var "r") (.var "rk"))))))))))
        .skip))))))
      (fun g l => RInv wm g l ∧ RV wm g l < v) := by
    intro wm hwm v g l ⟨hR, hcond, hv⟩
    obtain ⟨hold, hnew, hnp, hS, hok0, hoffwm, hrle, _, hrb, hmid, htail, hout⟩ := hR
    have hrlt : l "r" < wm := by simpa [Cond.eval, Expr.eval, hoffwm] using hcond
    let l1a := upd l "base_va" newV
    let l1b := upd l1a "cur" (l "r")
    let l1 := upd l1b "lim" wm
    have hpre1 : Tr noBounds id 1 (fun g' l' => g' = g ∧ l' = l) (.assign "base_va" (.var "new_va"))
        (fun g' l' => g' = g ∧ l' = l1a) :=
      Tr.wp (fun _ _ ⟨hg, hl⟩ => by subst hg hl; simp [wp, Expr.eval, l1a, hnew])
    have hpre2 : Tr noBounds id 1 (fun g' l' => g' = g ∧ l' = l1a) (.assign "cur" (.var "r"))
        (fun g' l' => g' = g ∧ l' = l1b) :=
      Tr.wp (fun _ _ ⟨hg, hl⟩ => by subst hg hl; simp [wp, Expr.eval, l1b, l1a, upd])
    have hpre3 : Tr noBounds id 1 (fun g' l' => g' = g ∧ l' = l1b) (.assign "lim" (.var "off"))
        (fun g' l' => g' = g ∧ l' = l1) :=
      Tr.wp (fun _ _ ⟨hg, hl⟩ => by subst hg hl; simp [wp, Expr.eval, l1, l1b, l1a, upd, hoffwm])
    have hsk := Tr.call (t := "cur = space_move_seek(S, base_va, cur, lim)")
      (seek_tr id g l1 (by simp [l1, l1b, l1a, upd, Nat.le_of_lt hrlt]))
    have hpost : Tr noBounds id 200
        (fun g' l' =>
          g' = g ∧ l1 "cur" ≤ l' "cur" ∧ l' "cur" ≤ l1 "lim" ∧
          (∀ j, l1 "cur" ≤ j → j < l' "cur" → g' "pte" (l1 "base_va" + j) = 0) ∧
          (l' "cur" < l1 "lim" → g' "pte" (l1 "base_va" + l' "cur") ≠ 0) ∧
          (∀ x, x ≠ "cur" → x ≠ "scan" → x ≠ "z" → l' x = l1 x))
        (.seq (.assign "r" (.var "cur"))
        (.ite (.lt (.var "r") (.var "off"))
          (.seq (.assign "rk" (.sub (.var "off") (.var "r")))
          (.seq (.ite (.lt runMax (.var "rk")) (.assign "rk" runMax) .skip)
          (.seq (.assign "src_va" (.var "new_va"))
          (.seq (.assign "dst_va" (.var "old_va"))
          (.seq (.assign "cur" (.var "r"))
          (.seq (.assign "cnt" (.var "rk"))
          (.seq (.call "space_move_batch(S, src_va, dst_va, cur, cnt)" batchSpec)
                (.assign "r" (.add (.var "r") (.var "rk"))))))))))
          .skip))
        (fun g' l' => RInv wm g' l' ∧ RV wm g' l' < v) := by
      intro g1 l2 ⟨hg, hc1, hc2, hskip, _, hloc⟩
      subst g1
      have hc1' : l "r" ≤ l2 "cur" := by simpa [l1, l1b, l1a, upd] using hc1
      have hc2' : l2 "cur" ≤ wm := by simpa [l1, l1b, l1a, upd] using hc2
      have hskip' : ∀ j, l "r" ≤ j → j < l2 "cur" → g "pte" (newV + j) = 0 := by
        simpa [l1, l1b, l1a, upd] using hskip
      have hold2 : l2 "old_va" = oldV := by rw [hloc "old_va" (by decide) (by decide) (by decide)]; simp [l1, l1b, l1a, upd, hold]
      have hnew2 : l2 "new_va" = newV := by rw [hloc "new_va" (by decide) (by decide) (by decide)]; simp [l1, l1b, l1a, upd, hnew]
      have hnp2 : l2 "npages" = np := by rw [hloc "npages" (by decide) (by decide) (by decide)]; simp [l1, l1b, l1a, upd, hnp]
      have hS2 : l2 "S" = l0 "S" := by rw [hloc "S" (by decide) (by decide) (by decide)]; simp [l1, l1b, l1a, upd, hS]
      have hok2 : l2 "ok" = 0 := by rw [hloc "ok" (by decide) (by decide) (by decide)]; simp [l1, l1b, l1a, upd, hok0]
      have hoff2 : l2 "off" = wm := by rw [hloc "off" (by decide) (by decide) (by decide)]; simp [l1, l1b, l1a, upd, hoffwm]
      have hRskip : ∀ j, j < l2 "cur" →
          g "pte" (oldV + j) = g0 "pte" (oldV + j) ∧ g "pte" (newV + j) = 0 ∧
          (g0 "pte" (oldV + j) ≠ 0 → g "tlb" (newV + j) = 0) := by
        intro j hj
        by_cases hjr : j < l "r"
        · exact hrb j hjr
        · have hzr := hskip' j (by omega) hj
          have hm := hmid j (by omega) (by omega)
          have h0 : g0 "pte" (oldV + j) = 0 := by omega
          exact ⟨by rw [hm.1, h0], hzr, fun hc => absurd h0 hc⟩
      let r' := l2 "cur"
      let l2a := upd l2 "r" r'
      have hstep_r : Tr noBounds id 1 (fun g' l' => g' = g ∧ l' = l2)
          (.assign "r" (.var "cur")) (fun g' l' => g' = g ∧ l' = l2a) :=
        Tr.wp (fun _ _ ⟨hg, hl⟩ => by subst hg hl; exact ⟨rfl, rfl⟩)
      by_cases hcurlt : r' < wm
      · let rkval := if 16 < wm - r' then 16 else wm - r'
        have hrkpos : 0 < rkval := by dsimp [rkval]; split <;> omega
        have hrkle : rkval ≤ 16 := by dsimp [rkval]; split <;> omega
        have hrkbound : r' + rkval ≤ wm := by dsimp [rkval]; split <;> omega
        let l2k := upd l2a "rk" rkval
        let l3a := upd l2k "src_va" newV
        let l3b := upd l3a "dst_va" oldV
        let l3c := upd l3b "cur" r'
        let l3 := upd l3c "cnt" rkval
        have hstep_s0 : Tr noBounds id 1 (fun g' l' => g' = g ∧ l' = l2a)
            (.assign "rk" (.sub (.var "off") (.var "r")))
            (fun g' l' => g' = g ∧ l' = upd l2a "rk" (wm - r')) :=
          Tr.wp (fun _ _ ⟨hg, hl⟩ => by subst hg hl; simp [wp, Expr.eval, l2a, upd, hoff2])
        have hstep_s1 : Tr noBounds id 4 (fun g' l' => g' = g ∧ l' = upd l2a "rk" (wm - r'))
            (.ite (.lt runMax (.var "rk")) (.assign "rk" runMax) .skip)
            (fun g' l' => g' = g ∧ l' = l2k) :=
          Tr.conseq (Tr.wp (fun g' l' ⟨hg, hl⟩ => by
            subst g' l'
            simp only [wp, Cond.eval, Expr.eval, runMax, upd]
            constructor
            · intro hc
              have hc' : 16 < wm - r' := by simpa using hc
              refine ⟨trivial, ?_⟩; funext x; by_cases hx : x = "rk" <;> simp [hx, l2k, rkval, hc']
            · intro hc
              have hc' : ¬ (16 < wm - r') := by simpa using hc
              refine ⟨trivial, ?_⟩; funext x; by_cases hx : x = "rk" <;> simp [hx, l2k, rkval, hc']))
            (by decide) (fun _ _ h => h) (fun _ _ h => h)
        have hstep_s2 : Tr noBounds id 1 (fun g' l' => g' = g ∧ l' = l2k) (.assign "src_va" (.var "new_va"))
            (fun g' l' => g' = g ∧ l' = l3a) :=
          Tr.wp (fun _ _ ⟨hg, hl⟩ => by subst hg hl; simp [wp, Expr.eval, l3a, l2k, l2a, upd, hnew2])
        have hstep_s3 : Tr noBounds id 1 (fun g' l' => g' = g ∧ l' = l3a) (.assign "dst_va" (.var "old_va"))
            (fun g' l' => g' = g ∧ l' = l3b) :=
          Tr.wp (fun _ _ ⟨hg, hl⟩ => by subst hg hl; simp [wp, Expr.eval, l3b, l3a, l2k, l2a, upd, hold2])
        have hstep_s4 : Tr noBounds id 1 (fun g' l' => g' = g ∧ l' = l3b) (.assign "cur" (.var "r"))
            (fun g' l' => g' = g ∧ l' = l3c) :=
          Tr.wp (fun _ _ ⟨hg, hl⟩ => by subst hg hl; simp [wp, Expr.eval, l3c, l3b, l3a, l2k, l2a, upd])
        have hstep_s5 : Tr noBounds id 1 (fun g' l' => g' = g ∧ l' = l3c) (.assign "cnt" (.var "rk"))
            (fun g' l' => g' = g ∧ l' = l3) :=
          Tr.wp (fun _ _ ⟨hg, hl⟩ => by subst hg hl; simp [wp, Expr.eval, l3, l3c, l3b, l3a, l2k, l2a, upd])
        have hbat := Tr.call (t := "space_move_batch(S, src_va, dst_va, cur, cnt)")
          (batch_tr id g l3
            (by simp [l3, l3c, l3b, l3a, l2k, upd]; omega)
            (fun j hj => by
              simp [l3, l3c, l3b, l3a, l2k, upd] at hj ⊢
              rw [Nat.add_assoc]
              exact (hmid (r' + j) (by omega) (by omega)).1))
        have hbat' : Tr noBounds id 162 (fun g' l' => g' = g ∧ l' = l3)
            (.call "space_move_batch(S, src_va, dst_va, cur, cnt)" batchSpec)
            (fun g' l' =>
              (∀ j, j < rkval →
                g' "pte" (newV + r' + j) = 0 ∧
                g' "pte" (oldV + r' + j) = g "pte" (newV + r' + j) ∧
                (g "pte" (newV + r' + j) ≠ 0 → g' "tlb" (newV + r' + j) = 0)) ∧
              (∀ a, ¬ (newV + r' ≤ a ∧ a < newV + r' + rkval) →
                    ¬ (oldV + r' ≤ a ∧ a < oldV + r' + rkval) →
                    g' "pte" a = g "pte" a) ∧
              (∀ a, ¬ (newV + r' ≤ a ∧ a < newV + r' + rkval) → g' "tlb" a = g "tlb" a) ∧
              (∀ a, g' "rsv" a = g "rsv" a) ∧
              (∀ x, x ≠ "bi" → x ≠ "bx" → l' x = l3 x)) :=
          Tr.conseq hbat (by have hc : l3 "cnt" = rkval := by simp [l3, upd]
                             rw [hc]; omega)
            (fun _ _ h => h) (fun g' l' h => by simpa [l3, l3c, l3b, l3a, l2k, upd] using h)
        have hstep_adv : Tr noBounds id 1
            (fun g' l' =>
              (∀ j, j < rkval →
                g' "pte" (newV + r' + j) = 0 ∧
                g' "pte" (oldV + r' + j) = g "pte" (newV + r' + j) ∧
                (g "pte" (newV + r' + j) ≠ 0 → g' "tlb" (newV + r' + j) = 0)) ∧
              (∀ a, ¬ (newV + r' ≤ a ∧ a < newV + r' + rkval) →
                    ¬ (oldV + r' ≤ a ∧ a < oldV + r' + rkval) →
                    g' "pte" a = g "pte" a) ∧
              (∀ a, ¬ (newV + r' ≤ a ∧ a < newV + r' + rkval) → g' "tlb" a = g "tlb" a) ∧
              (∀ a, g' "rsv" a = g "rsv" a) ∧
              (∀ x, x ≠ "bi" → x ≠ "bx" → l' x = l3 x))
            (.assign "r" (.add (.var "r") (.var "rk")))
            (fun g' l' => RInv wm g' l' ∧ RV wm g' l' < v) :=
          Tr.wp (fun g' l' ⟨hb1, hb2, hb3, _, hb5⟩ => by
            have hl_old : l' "old_va" = oldV := by rw [hb5 "old_va" (by decide) (by decide)]; simp [l3, l3c, l3b, l3a, l2k, l2a, upd, hold2]
            have hl_new : l' "new_va" = newV := by rw [hb5 "new_va" (by decide) (by decide)]; simp [l3, l3c, l3b, l3a, l2k, l2a, upd, hnew2]
            have hl_np : l' "npages" = np := by rw [hb5 "npages" (by decide) (by decide)]; simp [l3, l3c, l3b, l3a, l2k, l2a, upd, hnp2]
            have hl_S : l' "S" = l0 "S" := by rw [hb5 "S" (by decide) (by decide)]; simp [l3, l3c, l3b, l3a, l2k, l2a, upd, hS2]
            have hl_ok : l' "ok" = 0 := by rw [hb5 "ok" (by decide) (by decide)]; simp [l3, l3c, l3b, l3a, l2k, l2a, upd, hok2]
            have hl_off : l' "off" = wm := by rw [hb5 "off" (by decide) (by decide)]; simp [l3, l3c, l3b, l3a, l2k, l2a, upd, hoff2]
            have hl_r : l' "r" = r' := by rw [hb5 "r" (by decide) (by decide)]; simp [l3, l3c, l3b, l3a, l2k, l2a, upd]
            have hl_rk : l' "rk" = rkval := by rw [hb5 "rk" (by decide) (by decide)]; simp [l3, l3c, l3b, l3a, l2k, l2a, upd]
            simp only [wp, Expr.eval, upd, hl_old, hl_new, hl_np, hl_S, hl_ok, hl_off, hl_r, hl_rk]
            refine ⟨⟨by simp [hl_old], by simp [hl_new], by simp [hl_np], by simp [hl_S],
                     by simp [hl_ok], by simp [hl_off], by simp; exact hrkbound, hwm,
                     ?_, ?_, ?_, ?_⟩, ?_⟩
            · intro j hj; simp at hj
              by_cases hjl : j < r'
              · have hrs := hRskip j hjl
                have ho := hb2 (oldV + j) (by omega) (by omega)
                have hn := hb2 (newV + j) (by omega) (by omega)
                have ht := hb3 (newV + j) (by omega)
                exact ⟨ho.trans hrs.1, hn.trans hrs.2.1, fun h0 => ht.trans (hrs.2.2 h0)⟩
              · have hbj := hb1 (j - r') (by omega)
                have hm := (hmid j (by omega) (by omega)).2
                have he1 : newV + r' + (j - r') = newV + j := by omega
                have he2 : oldV + r' + (j - r') = oldV + j := by omega
                rw [he1, he2, hm] at hbj
                exact ⟨hbj.2.1, hbj.1, hbj.2.2⟩
            · intro j hj1 hj2; simp at hj1
              have ho := hb2 (oldV + j) (by omega) (by omega)
              have hn := hb2 (newV + j) (by omega) (by omega)
              have hm := hmid j (by omega) hj2
              exact ⟨ho.trans hm.1, hn.trans hm.2⟩
            · intro j hj1 hj2
              have ho := hb2 (oldV + j) (by omega) (by omega)
              have hn := hb2 (newV + j) (by omega) (by omega)
              have ht := htail j hj1 hj2
              exact ⟨ho.trans ht.1, hn.trans ht.2⟩
            · intro a ha1 ha2
              exact (hb2 a (by omega) (by omega)).trans (hout a ha1 ha2)
            · dsimp only [RV] at hv ⊢; simp at hv ⊢; omega)
        have hinner : Tr noBounds id 195 (fun g' l' => g' = g ∧ l' = l2a)
            (.ite (.lt (.var "r") (.var "off"))
              (.seq (.assign "rk" (.sub (.var "off") (.var "r")))
              (.seq (.ite (.lt runMax (.var "rk")) (.assign "rk" runMax) .skip)
              (.seq (.assign "src_va" (.var "new_va"))
              (.seq (.assign "dst_va" (.var "old_va"))
              (.seq (.assign "cur" (.var "r"))
              (.seq (.assign "cnt" (.var "rk"))
              (.seq (.call "space_move_batch(S, src_va, dst_va, cur, cnt)" batchSpec)
                    (.assign "r" (.add (.var "r") (.var "rk"))))))))))
              .skip)
            (fun g' l' => RInv wm g' l' ∧ RV wm g' l' < v) :=
          Tr.conseq (Tr.ite_true (fun g' l' ⟨hg, hl⟩ => by subst g' l'; simp [Cond.eval, Expr.eval, l2a, upd, hoff2, hcurlt])
            (Tr.seq hstep_s0 (Tr.seq hstep_s1 (Tr.seq hstep_s2 (Tr.seq hstep_s3 (Tr.seq hstep_s4 (Tr.seq hstep_s5 (Tr.seq hbat' hstep_adv))))))))
            (by omega) (fun _ _ h => h) (fun _ _ h => h)
        exact Tr.conseq (Tr.seq hstep_r hinner) (by omega) (fun _ _ h => h) (fun _ _ h => h) g l2 ⟨rfl, rfl⟩
      · have hcureq : r' = wm := by omega
        have hinner : Tr noBounds id 195 (fun g' l' => g' = g ∧ l' = l2a)
            (.ite (.lt (.var "r") (.var "off"))
              (.seq (.assign "rk" (.sub (.var "off") (.var "r")))
              (.seq (.ite (.lt runMax (.var "rk")) (.assign "rk" runMax) .skip)
              (.seq (.assign "src_va" (.var "new_va"))
              (.seq (.assign "dst_va" (.var "old_va"))
              (.seq (.assign "cur" (.var "r"))
              (.seq (.assign "cnt" (.var "rk"))
              (.seq (.call "space_move_batch(S, src_va, dst_va, cur, cnt)" batchSpec)
                    (.assign "r" (.add (.var "r") (.var "rk"))))))))))
              .skip)
            (fun g' l' => RInv wm g' l' ∧ RV wm g' l' < v) :=
          Tr.conseq (Tr.ite_false (fun g' l' ⟨hg, hl⟩ => by subst g' l'; simp [Cond.eval, Expr.eval, l2a, upd, hoff2, hcureq])
            (Tr.wp (fun g' l' ⟨hg, hl⟩ => by
              subst g' l'
              refine ⟨⟨by simp [l2a, upd, hold2], by simp [l2a, upd, hnew2],
                       by simp [l2a, upd, hnp2], by simp [l2a, upd, hS2],
                       by simp [l2a, upd, hok2], by simp [l2a, upd, hoff2],
                       by simp [l2a, upd, hcureq], hwm,
                       by simp [l2a, upd]; exact hRskip,
                       by simp [l2a, upd, hcureq]; omega, htail, hout⟩, ?_⟩
              dsimp only [RV] at hv ⊢; simp [l2a, upd, hcureq] at hv ⊢; omega)))
            (by simp [Stmt.size]) (fun _ _ h => h) (fun _ _ h => h)
        exact Tr.conseq (Tr.seq hstep_r hinner) (by omega) (fun _ _ h => h) (fun _ _ h => h) g l2 ⟨rfl, rfl⟩
    refine Tr.conseq (Tr.seq hpre1 (Tr.seq hpre2 (Tr.seq hpre3 (Tr.seq hsk hpost)))) ?_ (fun _ _ h => h) (fun _ _ h => h) g l ⟨rfl, rfl⟩
    have hl1 : l1 "lim" - l1 "cur" ≤ np := by simp [l1, l1b, l1a, upd]; omega
    omega
  -- Assemble movePages
  let NRB := (Bstep + 2) * np + 4
  refine ⟨1 + 1 + ((Bstep + 2) * (np + 1) + 1) + (NRB + 2), ?_⟩
  unfold movePages
  have hinit1 : Tr noBounds id 1 (fun g l => g = g0 ∧ l = l0) (.assign "off" (.lit 0))
      (fun g l => g = g0 ∧ l = upd l0 "off" 0) :=
    Tr.wp (fun g l ⟨hg, hl⟩ => by subst g l; exact ⟨rfl, rfl⟩)
  have hinit2 : Tr noBounds id 1 (fun g l => g = g0 ∧ l = upd l0 "off" 0) (.assign "ok" (.lit 1))
      (fun g l => FInv g l ∧ FV g l ≤ np + 1) :=
    Tr.wp (fun g l ⟨hg, hl⟩ => by
      subst g l
      simp [wp, Expr.eval, upd, FInv, FV]
      exact ⟨rfl, rfl, rfl, fun j hj => hempty j hj⟩)
  have hFloop : Tr noBounds id ((Bstep + 2) * (np + 1) + 1)
      (fun g l => FInv g l ∧ FV g l ≤ np + 1)
      (.«while» (.and (.lt (.var "off") (.var "npages")) (.ne (.var "ok") (.lit 0)))
        (.seq (.assign "base_va" (.var "old_va"))
        (.seq (.assign "cur" (.var "off"))
        (.seq (.assign "lim" (.var "npages"))
        (.seq (.call "cur = space_move_seek(S, base_va, cur, lim)" seekBody)
        (.seq (.assign "off" (.var "cur"))
        (.ite (.lt (.var "off") (.var "npages"))
          (.seq (.assign "k" (.sub (.var "npages") (.var "off")))
          (.seq (.ite (.lt runMax (.var "k")) (.assign "k" runMax) .skip)
          (.seq (.call "ok = space_move_reserve(S, new_va, off, k)"
                  (.load "ok" (Ref.at "rsv" (.var "off"))))
          (.ite (.ne (.var "ok") (.lit 0))
            (.seq (.assign "src_va" (.var "old_va"))
            (.seq (.assign "dst_va" (.var "new_va"))
            (.seq (.assign "cur" (.var "off"))
            (.seq (.assign "cnt" (.var "k"))
            (.seq (.call "space_move_batch(S, src_va, dst_va, cur, cnt)" batchSpec)
                  (.assign "off" (.add (.var "off") (.var "k"))))))))
            .skip))))
          .skip)))))))
      (fun g l => FInv g l ∧ ¬ (l "off" < np ∧ l "ok" ≠ 0)) :=
    Tr.conseq (Tr.while hFbody (np + 1)) (Nat.le_refl _) (fun _ _ h => h)
      (fun g l ⟨hF, hnc⟩ => ⟨hF, by
        simp [Cond.eval, Expr.eval, hF.2.2.1] at hnc
        intro ⟨h1, h2⟩; exact h2 (hnc h1)⟩)
  have hRB : Tr noBounds id (NRB + 2)
      (fun g l => FInv g l ∧ ¬ (l "off" < np ∧ l "ok" ≠ 0))
      (.ite (.eq (.var "ok") (.lit 0))
        (.seq (.assign "r" (.lit 0))
        (.seq (.«while» (.lt (.var "r") (.var "off"))
                (.seq (.assign "base_va" (.var "new_va"))
                (.seq (.assign "cur" (.var "r"))
                (.seq (.assign "lim" (.var "off"))
                (.seq (.call "cur = space_move_seek(S, base_va, cur, lim)" seekBody)
                (.seq (.assign "r" (.var "cur"))
                (.ite (.lt (.var "r") (.var "off"))
                  (.seq (.assign "rk" (.sub (.var "off") (.var "r")))
                  (.seq (.ite (.lt runMax (.var "rk")) (.assign "rk" runMax) .skip)
                  (.seq (.assign "src_va" (.var "new_va"))
                  (.seq (.assign "dst_va" (.var "old_va"))
                  (.seq (.assign "cur" (.var "r"))
                  (.seq (.assign "cnt" (.var "rk"))
                  (.seq (.call "space_move_batch(S, src_va, dst_va, cur, cnt)" batchSpec)
                        (.assign "r" (.add (.var "r") (.var "rk"))))))))))
                  .skip)))))))
              (.prim "space_move_trim")))
        .skip)
      (fun g l =>
        (l "ok" ≠ 0 →
          ∀ j, j < np →
            g "pte" (newV + j) = g0 "pte" (oldV + j) ∧
            g "pte" (oldV + j) = 0 ∧
            (g0 "pte" (oldV + j) ≠ 0 → g "tlb" (oldV + j) = 0)) ∧
        (l "ok" = 0 →
          ∀ j, j < np →
            g "pte" (oldV + j) = g0 "pte" (oldV + j) ∧
            g "pte" (newV + j) = 0 ∧
            (j < l "off" → g0 "pte" (oldV + j) ≠ 0 → g "tlb" (newV + j) = 0)) ∧
        (∀ a, ¬ (oldV ≤ a ∧ a < oldV + np) → ¬ (newV ≤ a ∧ a < newV + np) → g "pte" a = g0 "pte" a)) := by
    refine Tr.ite (N := NRB) ?_ ?_
    · intro g l ⟨⟨hF, _⟩, hokc⟩
      have hok0 : l "ok" = 0 := by simpa [Cond.eval, Expr.eval] using hokc
      obtain ⟨hold, hnew, hnp, hS, hoffle, hdone, hrem, hout, _⟩ := hF
      let wm := l "off"
      have hrinit : Tr noBounds id 1 (fun g' l' => g' = g ∧ l' = l) (.assign "r" (.lit 0))
          (fun g' l' => RInv wm g' l' ∧ RV wm g' l' ≤ wm) :=
        Tr.wp (fun _ _ ⟨hg, hl⟩ => by
          subst hg hl
          simp [wp, Expr.eval, upd, RInv, RV, hold, hnew, hnp, hS, hok0, hoffle]
          exact ⟨rfl, hoffle, fun j hj => ⟨(hdone j hj).1, (hdone j hj).2.1⟩, hrem,
                 fun a h1 h2 => hout a (by omega) (by omega)⟩)
      have hrloop : Tr noBounds id ((Bstep + 2) * wm + 1)
          (fun g' l' => RInv wm g' l' ∧ RV wm g' l' ≤ wm)
          (.«while» (.lt (.var "r") (.var "off"))
            (.seq (.assign "base_va" (.var "new_va"))
            (.seq (.assign "cur" (.var "r"))
            (.seq (.assign "lim" (.var "off"))
            (.seq (.call "cur = space_move_seek(S, base_va, cur, lim)" seekBody)
            (.seq (.assign "r" (.var "cur"))
            (.ite (.lt (.var "r") (.var "off"))
              (.seq (.assign "rk" (.sub (.var "off") (.var "r")))
              (.seq (.ite (.lt runMax (.var "rk")) (.assign "rk" runMax) .skip)
              (.seq (.assign "src_va" (.var "new_va"))
              (.seq (.assign "dst_va" (.var "old_va"))
              (.seq (.assign "cur" (.var "r"))
              (.seq (.assign "cnt" (.var "rk"))
              (.seq (.call "space_move_batch(S, src_va, dst_va, cur, cnt)" batchSpec)
                    (.assign "r" (.add (.var "r") (.var "rk"))))))))))
              .skip)))))))
          (fun g' l' => RInv wm g' l' ∧ l' "r" = wm) :=
        Tr.conseq (Tr.while (hRbody wm hoffle) wm) (Nat.le_refl _) (fun _ _ h => h)
          (fun g' l' ⟨hR, hnc⟩ => by
            have hge : ¬ (l' "r" < wm) := by simpa [Cond.eval, Expr.eval, hR.2.2.2.2.2.1] using hnc
            exact ⟨hR, by have := hR.2.2.2.2.2.2.1; omega⟩)
      have htrim : Tr noBounds id 1 (fun g' l' => RInv wm g' l' ∧ l' "r" = wm)
          (.prim "space_move_trim")
          (fun g' l' =>
            (l' "ok" ≠ 0 →
              ∀ j, j < np →
                g' "pte" (newV + j) = g0 "pte" (oldV + j) ∧
                g' "pte" (oldV + j) = 0 ∧
                (g0 "pte" (oldV + j) ≠ 0 → g' "tlb" (oldV + j) = 0)) ∧
            (l' "ok" = 0 →
              ∀ j, j < np →
                g' "pte" (oldV + j) = g0 "pte" (oldV + j) ∧
                g' "pte" (newV + j) = 0 ∧
                (j < l' "off" → g0 "pte" (oldV + j) ≠ 0 → g' "tlb" (newV + j) = 0)) ∧
            (∀ a, ¬ (oldV ≤ a ∧ a < oldV + np) → ¬ (newV ≤ a ∧ a < newV + np) → g' "pte" a = g0 "pte" a)) :=
        Tr.wp (fun g' l' ⟨hR, hreq⟩ => by
          obtain ⟨_, _, _, _, hok', hoff', _, _, hrb, _, htail, hout'⟩ := hR
          refine ⟨fun hc => absurd hok' hc, fun _ j hj => ?_, hout'⟩
          by_cases hjw : j < wm
          · have h := hrb j (by omega)
            exact ⟨h.1, h.2.1, fun _ h0 => h.2.2 h0⟩
          · have h := htail j (by omega) hj
            exact ⟨h.1, h.2, fun hlt _ => by omega⟩)
      have hbound : 1 + ((Bstep + 2) * wm + 1 + 1) ≤ NRB := by
        have hmul : (Bstep + 2) * wm ≤ (Bstep + 2) * np := Nat.mul_le_mul_left (Bstep + 2) hoffle
        dsimp only [NRB]; omega
      exact Tr.conseq (Tr.seq hrinit (Tr.seq hrloop htrim)) hbound (fun _ _ h => h) (fun _ _ h => h) g l ⟨rfl, rfl⟩
    · refine Tr.conseq (Tr.wp (fun g l ⟨⟨hF, hnc⟩, hokc⟩ => ?_)) (by simp [Stmt.size, NRB]) (fun _ _ h => h) (fun _ _ h => h)
      have hoknz : l "ok" ≠ 0 := by simpa [Cond.eval, Expr.eval] using hokc
      obtain ⟨_, _, _, _, hoffle, hdone, _, hout, _⟩ := hF
      have hoffeq : l "off" = np := by omega
      refine ⟨fun _ j hj => ?_, fun h0 => absurd h0 hoknz, hout⟩
      have h := hdone j (by omega)
      exact ⟨h.2.1, h.1, h.2.2⟩
  exact Tr.conseq (Tr.seq hinit1 (Tr.seq hinit2 (Tr.seq hFloop hRB))) (by omega) (fun _ _ h => h) (fun _ _ h => h)

/-- info: 'VM.Mremap.movePages_correct' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms movePages_correct

/-- info: 'VM.Mremap.validWord_wx' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms validWord_wx

/-- info: 'VM.Mremap.validWord_cow_ro' depends on axioms: [propext] -/
#guard_msgs in #print axioms validWord_cow_ro

end VM.Mremap
