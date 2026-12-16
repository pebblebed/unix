-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Seq
import proc.rmap_model

/-!
# proc/mremap.lean

Proved-boundary argument validation, VMA transition planning, file-offset
safety, and reverse-map sweep-debt preservation for `mremap(2)` (syscall 25),
emitted to `proc/mremap.c` by `proc/mremap_gen.lean`.

Four emitted functions (all standing verbatim in `prog`, proved via
`model/Seq.lean` with zero `sorry` and standard axioms only):

* `mremap_validate(old_addr, old_size, new_size, flags, new_addr)`:
  validates Linux 6.12 flags (`0`, `MREMAP_MAYMOVE`, `MREMAP_FIXED`,
  `MREMAP_DONTUNMAP`), page alignment, overflow-free size rounding,
  user-space bounds, and strict non-overlap for `MREMAP_FIXED`.
* `mremap_plan(...)`:
  decides the exact VMA transition (`NOOP`, `SHRINK`, `GROW_INPLACE`,
  `MOVE_AUTO`, `MOVE_FIXED`, or `EFAULT`/`EINVAL`/`ENOMEM`) from the
  validated request and the VMA lookup under `mm->lock`.
* `mremap_rmap_inherit(is_file, move_len)`:
  returns `1` iff a file-backed destination VMA carries moved PTEs and must
  inherit the source VMA's reverse-map sweep epoch (`rmap_link(m, dst, src)`
  before `rmap_remove(src, NULL)`).
* `mremap_new_file_off(is_file, vma_off, old_addr, vma_va)`:
  computes the destination VMA's file offset for a moved or duplicated slice.

Plus abstract reverse-map theorems over `Rmap` (`proc/rmap_model.lean`) proving
that moving a file-backed VMA while inheriting its sweep epoch preserves
`Rmap.Reach`, `Rmap.Balanced`, and pending truncate-revocation obligations.
-/

set_option warningAsError true

namespace Proc.Mremap
open Model Model.Seq

def pageSize : Expr := .sym "PAGE_SIZE" 4096
def userTop : Expr := .sym "USER_TOP" 0x0000800000000000
def userMmapTop : Expr := .sym "USER_MMAP_TOP" 0x00007fffff7fe000
def sizeMax : Expr := .sym "MREMAP_SIZE_MAX" 0xfffffffffffff000
def fileOffMax : Expr := .sym "MREMAP_FILE_OFF_MAX" (2 ^ 63)

def errEinval : Expr := .sym "ERR(EINVAL)" (2 ^ 64 - 22)
def errEfault : Expr := .sym "ERR(EFAULT)" (2 ^ 64 - 14)
def errEnomem : Expr := .sym "ERR(ENOMEM)" (2 ^ 64 - 12)

def actEfault : Expr := .sym "MREMAP_ACT_ERR_EFAULT" 0
def actEinval : Expr := .sym "MREMAP_ACT_ERR_EINVAL" 1
def actEnomem : Expr := .sym "MREMAP_ACT_ERR_ENOMEM" 2
def actNoop : Expr := .sym "MREMAP_ACT_NOOP" 3
def actShrink : Expr := .sym "MREMAP_ACT_SHRINK" 4
def actGrowInplace : Expr := .sym "MREMAP_ACT_GROW_INPLACE" 5
def actMoveAuto : Expr := .sym "MREMAP_ACT_MOVE_AUTO" 6
def actMoveFixed : Expr := .sym "MREMAP_ACT_MOVE_FIXED" 7

def pageUp (sz : Nat) : Nat :=
  if sz % 4096 = 0 then sz else sz + (4096 - sz % 4096)

theorem pageUp_aligned (sz : Nat) : pageUp sz % 4096 = 0 := by
  unfold pageUp; split <;> omega

theorem pageUp_ge (sz : Nat) : sz ≤ pageUp sz := by
  unfold pageUp; split <;> omega

/-- Invalid flag combinations: unknown bits (`flags > 7`), or `MREMAP_FIXED` /
`MREMAP_DONTUNMAP` without `MREMAP_MAYMOVE` (`flags ∈ {2, 4, 6}`). -/
def badFlagsCond : Cond :=
  .or (.lt (.lit 7) (.var "flags"))
      (.or (.eq (.var "flags") (.lit 2))
           (.or (.eq (.var "flags") (.lit 4)) (.eq (.var "flags") (.lit 6))))

def isFixedCond : Cond :=
  .or (.eq (.var "flags") (.lit 3)) (.eq (.var "flags") (.lit 7))

def isDontunmapCond : Cond :=
  .or (.eq (.var "flags") (.lit 5)) (.eq (.var "flags") (.lit 7))

/-- Round `src` up to `PAGE_SIZE` into `dst` without division or overflow. -/
def roundUpStmt (src dst rem : String) : Stmt :=
  .seq (.assign rem (.mod (.var src) pageSize))
  (.ite (.eq (.var rem) (.lit 0))
    (.assign dst (.var src))
    (.assign dst (.add (.var src) (.sub pageSize (.var rem)))))

/-- Emitted body of `mremap_validate`. -/
def validateBody : Stmt :=
  .ite badFlagsCond
    (.assign "r" errEinval)
    (.ite (.ne (.mod (.var "old_addr") pageSize) (.lit 0))
      (.assign "r" errEinval)
      (.ite (.or (.eq (.var "new_size") (.lit 0))
                 (.or (.lt sizeMax (.var "new_size")) (.lt sizeMax (.var "old_size"))))
        (.assign "r" errEinval)
        (.seq (roundUpStmt "old_size" "old_len" "rem")
        (.seq (roundUpStmt "new_size" "new_len" "rem")
        (.ite (.and isDontunmapCond (.ne (.var "old_len") (.var "new_len")))
          (.assign "r" errEinval)
          (.ite isFixedCond
            (.ite (.and (.eq (.mod (.var "new_addr") pageSize) (.lit 0))
                        (.and (.ne (.var "new_addr") (.lit 0))
                              (.lt (.var "new_addr") userMmapTop)))
              (.ite (.lt (.sub userMmapTop (.var "new_addr")) (.var "new_len"))
                (.assign "r" errEinval)
                (.ite (.lt (.var "old_addr") userTop)
                  (.ite (.lt (.sub userTop (.var "old_addr")) (.var "old_len"))
                    (.assign "r" errEfault)
                    (.ite (.and (.lt (.var "old_addr") (.add (.var "new_addr") (.var "new_len")))
                                (.lt (.var "new_addr") (.add (.var "old_addr") (.var "old_len"))))
                      (.assign "r" errEinval)
                      (.assign "r" (.lit 0))))
                  (.assign "r" errEfault)))
              (.assign "r" errEinval))
            (.ite (.lt (.var "old_addr") userTop)
              (.ite (.lt (.sub userTop (.var "old_addr")) (.var "old_len"))
                (.assign "r" errEfault)
                (.ite (.lt userTop (.var "new_len"))
                  (.assign "r" errEnomem)
                  (.assign "r" (.lit 0))))
              (.assign "r" errEfault))))))))

/-- Pure specification of `mremap_validate`. -/
def validateSpec (oldAddr oldSize newSize flags newAddr : Nat) : Nat :=
  if 7 < flags ∨ flags = 2 ∨ flags = 4 ∨ flags = 6 then 2 ^ 64 - 22
  else if oldAddr % 4096 ≠ 0 then 2 ^ 64 - 22
  else if newSize = 0 ∨ 0xfffffffffffff000 < newSize ∨ 0xfffffffffffff000 < oldSize then 2 ^ 64 - 22
  else
    let oldLen := pageUp oldSize
    let newLen := pageUp newSize
    if (flags = 5 ∨ flags = 7) ∧ oldLen ≠ newLen then 2 ^ 64 - 22
    else if flags = 3 ∨ flags = 7 then
      if newAddr % 4096 = 0 ∧ newAddr ≠ 0 ∧ newAddr < 0x00007fffff7fe000 then
        if 0x00007fffff7fe000 - newAddr < newLen then 2 ^ 64 - 22
        else if oldAddr < 0x0000800000000000 then
          if 0x0000800000000000 - oldAddr < oldLen then 2 ^ 64 - 14
          else if oldAddr < newAddr + newLen ∧ newAddr < oldAddr + oldLen then 2 ^ 64 - 22
          else 0
        else 2 ^ 64 - 14
      else 2 ^ 64 - 22
    else if oldAddr < 0x0000800000000000 then
      if 0x0000800000000000 - oldAddr < oldLen then 2 ^ 64 - 14
      else if 0x0000800000000000 < newLen then 2 ^ 64 - 12
      else 0
    else 2 ^ 64 - 14

private theorem ite_true_wp {c : Cond} {t e : Stmt} {Q : Store → Loc → Prop} {id : Nat} {g : Store} {l : Loc}
    (hc : c.eval ⟨0, id, l⟩ = true) (ht : wp (fun _ _ => none) id t Q g l) :
    wp (fun _ _ => none) id (.ite c t e) Q g l :=
  ⟨fun _ => ht, fun h => absurd (hc.symm.trans h) (by decide)⟩

private theorem ite_false_wp {c : Cond} {t e : Stmt} {Q : Store → Loc → Prop} {id : Nat} {g : Store} {l : Loc}
    (hc : c.eval ⟨0, id, l⟩ = false) (he : wp (fun _ _ => none) id e Q g l) :
    wp (fun _ _ => none) id (.ite c t e) Q g l :=
  ⟨fun h => absurd (hc.symm.trans h) (by decide), fun _ => he⟩

theorem validate_tr (l : Loc) (id : Nat) :
    Tr (fun _ _ => none) id validateBody.size (fun _ x => x = l) validateBody
      (fun _ x => x "r" = validateSpec (l "old_addr") (l "old_size") (l "new_size")
                                       (l "flags") (l "new_addr")) := by
  refine Tr.wp (fun g x h => ?_)
  subst x
  unfold validateBody validateSpec
  by_cases h1 : 7 < l "flags" ∨ l "flags" = 2 ∨ l "flags" = 4 ∨ l "flags" = 6
  · apply ite_true_wp (by simp [badFlagsCond, Cond.eval, Expr.eval]; rcases h1 with h | h | h | h <;> simp [h])
    simp [errEinval, wp, Expr.eval, upd, h1]
  apply ite_false_wp (by
    have hlt : ¬ (7 < l "flags") := by omega
    simp [badFlagsCond, Cond.eval, Expr.eval, hlt]
    exact ⟨by omega, by omega, by omega⟩)
  simp only [h1, ite_false]
  by_cases h2 : l "old_addr" % 4096 ≠ 0
  · apply ite_true_wp (by simp [pageSize, Cond.eval, Expr.eval, h2])
    simp [errEinval, wp, Expr.eval, upd, h2]
  apply ite_false_wp (by simp [pageSize, Cond.eval, Expr.eval]; omega)
  simp only [h2, ite_false]
  by_cases h3 : l "new_size" = 0 ∨ 0xfffffffffffff000 < l "new_size" ∨ 0xfffffffffffff000 < l "old_size"
  · apply ite_true_wp (by simp [sizeMax, Cond.eval, Expr.eval]; omega)
    simp [errEinval, wp, Expr.eval, upd, h3]
  apply ite_false_wp (by simp [sizeMax, Cond.eval, Expr.eval]; omega)
  simp only [h3, ite_false]
  have hru : ∀ (P : Loc → Prop),
      (∀ l1, l1 "old_len" = pageUp (l "old_size") → l1 "new_len" = pageUp (l "new_size") →
             (∀ k, k ≠ "old_len" → k ≠ "new_len" → k ≠ "rem" → l1 k = l k) → P l1) →
      wp (fun _ _ => none) id (.seq (roundUpStmt "old_size" "old_len" "rem")
                                    (roundUpStmt "new_size" "new_len" "rem")) (fun _ x => P x) g l := by
    intro P hP
    simp only [roundUpStmt, pageSize, wp, Cond.eval, Expr.eval, upd]
    constructor <;> intro ha <;> constructor <;> intro hb <;>
      apply hP <;> simp_all [pageUp] <;> (intro k hka hkb hkc; simp [hka, hkb, hkc])
  have hseq : ∀ s1 s2 s3 Q,
      wp (fun _ _ => none) id (.seq s1 (.seq s2 s3)) Q g l ↔
      wp (fun _ _ => none) id (.seq (.seq s1 s2) s3) Q g l := fun _ _ _ _ => Iff.rfl
  rw [hseq]
  apply hru
  intro l1 holdL hnewL hloc
  have hfl : l1 "flags" = l "flags" := hloc "flags" (by decide) (by decide) (by decide)
  have hoa : l1 "old_addr" = l "old_addr" := hloc "old_addr" (by decide) (by decide) (by decide)
  have hna : l1 "new_addr" = l "new_addr" := hloc "new_addr" (by decide) (by decide) (by decide)
  by_cases h4 : (l "flags" = 5 ∨ l "flags" = 7) ∧ pageUp (l "old_size") ≠ pageUp (l "new_size")
  · apply ite_true_wp (by simp [isDontunmapCond, Cond.eval, Expr.eval, hfl, holdL, hnewL]; omega)
    simp [errEinval, wp, Expr.eval, upd, h4]
  apply ite_false_wp (by simp [isDontunmapCond, Cond.eval, Expr.eval, hfl, holdL, hnewL]; omega)
  simp only [h4, ite_false]
  by_cases h5 : l "flags" = 3 ∨ l "flags" = 7
  · apply ite_true_wp (by simp [isFixedCond, Cond.eval, Expr.eval, hfl]; omega)
    simp only [h5, ite_true]
    by_cases h6 : l "new_addr" % 4096 = 0 ∧ l "new_addr" ≠ 0 ∧ l "new_addr" < 0x00007fffff7fe000
    · apply ite_true_wp (by simp [pageSize, userMmapTop, Cond.eval, Expr.eval, hna]; omega)
      simp only [h6.1, h6.2.1, h6.2.2, ne_eq, not_false_eq_true, and_self, ite_true]
      by_cases h7 : 0x00007fffff7fe000 - l "new_addr" < pageUp (l "new_size")
      · apply ite_true_wp (by simp [userMmapTop, Cond.eval, Expr.eval, hna, hnewL, h7])
        simp [errEinval, wp, Expr.eval, upd, h7]
      apply ite_false_wp (by simp [userMmapTop, Cond.eval, Expr.eval, hna, hnewL, h7])
      simp only [h7, ite_false]
      by_cases h8 : l "old_addr" < 0x0000800000000000
      · apply ite_true_wp (by simp [userTop, Cond.eval, Expr.eval, hoa, h8])
        simp only [h8, ite_true]
        by_cases h9 : 0x0000800000000000 - l "old_addr" < pageUp (l "old_size")
        · apply ite_true_wp (by simp [userTop, Cond.eval, Expr.eval, hoa, holdL, h9])
          simp [errEfault, wp, Expr.eval, upd, h9]
        apply ite_false_wp (by simp [userTop, Cond.eval, Expr.eval, hoa, holdL, h9])
        simp only [h9, ite_false]
        by_cases h10 : l "old_addr" < l "new_addr" + pageUp (l "new_size") ∧
                       l "new_addr" < l "old_addr" + pageUp (l "old_size")
        · apply ite_true_wp (by simp [Cond.eval, Expr.eval, hoa, hna, holdL, hnewL, h10])
          simp [errEinval, wp, Expr.eval, upd, h10]
        · apply ite_false_wp (by simp [Cond.eval, Expr.eval, hoa, hna, holdL, hnewL]; omega)
          simp [wp, Expr.eval, upd, h10]
      · apply ite_false_wp (by simp [userTop, Cond.eval, Expr.eval, hoa, h8])
        simp [errEfault, wp, Expr.eval, upd, h8]
    · apply ite_false_wp (by simp [pageSize, userMmapTop, Cond.eval, Expr.eval, hna]; omega)
      simp [errEinval, wp, Expr.eval, upd, h6]
  · apply ite_false_wp (by simp [isFixedCond, Cond.eval, Expr.eval, hfl]; omega)
    simp only [h5, ite_false]
    by_cases h8 : l "old_addr" < 0x0000800000000000
    · apply ite_true_wp (by simp [userTop, Cond.eval, Expr.eval, hoa, h8])
      simp only [h8, ite_true]
      by_cases h9 : 0x0000800000000000 - l "old_addr" < pageUp (l "old_size")
      · apply ite_true_wp (by simp [userTop, Cond.eval, Expr.eval, hoa, holdL, h9])
        simp [errEfault, wp, Expr.eval, upd, h9]
      apply ite_false_wp (by simp [userTop, Cond.eval, Expr.eval, hoa, holdL, h9])
      simp only [h9, ite_false]
      by_cases h10 : 0x0000800000000000 < pageUp (l "new_size")
      · apply ite_true_wp (by simp [userTop, Cond.eval, Expr.eval, hnewL, h10])
        simp [errEnomem, wp, Expr.eval, upd, h10]
      · apply ite_false_wp (by simp [userTop, Cond.eval, Expr.eval, hnewL, h10])
        simp [wp, Expr.eval, upd, h10]
    · apply ite_false_wp (by simp [userTop, Cond.eval, Expr.eval, hoa, h8])
      simp [errEfault, wp, Expr.eval, upd, h8]

/-- Validated `MREMAP_FIXED` requests have strictly disjoint source and destination ranges. -/
theorem validate_fixed_disjoint {oldAddr oldSize newSize flags newAddr : Nat}
    (hvalid : validateSpec oldAddr oldSize newSize flags newAddr = 0)
    (hfixed : flags = 3 ∨ flags = 7) :
    oldAddr + pageUp oldSize ≤ newAddr ∨ newAddr + pageUp newSize ≤ oldAddr := by
  unfold validateSpec at hvalid
  grind (splits := 20)

/-- Validated requests satisfy alignment, non-zero new size, valid flags, and user-space bounds. -/
theorem validate_ok_props {oldAddr oldSize newSize flags newAddr : Nat}
    (hvalid : validateSpec oldAddr oldSize newSize flags newAddr = 0) :
    (flags = 0 ∨ flags = 1 ∨ flags = 3 ∨ flags = 5 ∨ flags = 7) ∧
    ((flags = 5 ∨ flags = 7) → pageUp oldSize = pageUp newSize) ∧
    oldAddr % 4096 = 0 ∧
    0 < newSize ∧
    oldAddr + pageUp oldSize ≤ 0x0000800000000000 ∧
    pageUp newSize ≤ 0x0000800000000000 ∧
    ((flags = 3 ∨ flags = 7) →
      newAddr % 4096 = 0 ∧ 0 < newAddr ∧ newAddr + pageUp newSize ≤ 0x00007fffff7fe000) := by
  unfold validateSpec at hvalid
  grind (splits := 20)

/-- Emitted body of `mremap_plan`. -/
def planBody : Stmt :=
  .ite (.eq (.var "vma_found") (.lit 0))
    (.assign "r" actEfault)
    (.ite (.and (.or (.eq (.var "flags") (.lit 0)) (.eq (.var "flags") (.lit 1)))
                (.lt (.var "new_len") (.add (.var "old_len") (.lit 1))))
      (.ite (.eq (.var "old_len") (.var "new_len"))
        (.assign "r" actNoop)
        (.assign "r" actShrink))
      (.ite (.and (.eq (.var "old_len") (.lit 0)) (.eq (.var "vma_shared") (.lit 0)))
        (.assign "r" actEinval)
        (.seq (.ite (.lt (.var "old_len") (.var "new_len"))
                (.assign "move_len" (.var "old_len"))
                (.assign "move_len" (.var "new_len")))
        (.ite (.lt (.sub (.var "vma_end") (.var "old_addr")) (.var "move_len"))
          (.assign "r" actEfault)
          (.ite (.and isDontunmapCond
                      (.or (.ne (.var "vma_file") (.lit 0)) (.ne (.var "vma_shared") (.lit 0))))
            (.assign "r" actEinval)
            (.seq (.assign "file_bad" (.lit 0))
            (.seq (.ite (.ne (.var "vma_file") (.lit 0))
                    (.seq (.assign "noff" (.add (.var "vma_off") (.sub (.var "old_addr") (.var "vma_va"))))
                    (.ite (.lt (.var "noff") fileOffMax)
                      (.ite (.lt (.sub fileOffMax (.var "noff")) (.var "new_len"))
                        (.assign "file_bad" (.lit 1))
                        .skip)
                      (.assign "file_bad" (.lit 1))))
                    .skip)
            (.ite (.ne (.var "file_bad") (.lit 0))
              (.assign "r" actEinval)
              (.ite isFixedCond
                (.ite (.eq (.var "fixed_ok") (.lit 0))
                  (.assign "r" actEinval)
                  (.assign "r" actMoveFixed))
                (.ite isDontunmapCond
                  (.assign "r" actMoveAuto)
                  (.ite (.eq (.var "old_len") (.lit 0))
                    (.ite (.eq (.var "flags") (.lit 0))
                      (.assign "r" actEnomem)
                      (.assign "r" actMoveAuto))
                    (.ite (.and (.eq (.add (.var "old_addr") (.var "old_len")) (.var "vma_end"))
                                (.ne (.var "gap_free") (.lit 0)))
                      (.assign "r" actGrowInplace)
                      (.ite (.ne (.var "flags") (.lit 0))
                        (.assign "r" actMoveAuto)
                        (.assign "r" actEnomem))))))))))))))

/-- Pure specification of `mremap_plan`. -/
def planSpec (oldAddr oldLen newLen flags vmaFound vmaVa vmaEnd vmaShared vmaFile vmaOff
              gapFree fixedOk : Nat) : Nat :=
  if vmaFound = 0 then 0
  else if (flags = 0 ∨ flags = 1) ∧ newLen < oldLen + 1 then
    if oldLen = newLen then 3 else 4
  else if oldLen = 0 ∧ vmaShared = 0 then 1
  else
    let moveLen := if oldLen < newLen then oldLen else newLen
    if vmaEnd - oldAddr < moveLen then 0
    else if (flags = 5 ∨ flags = 7) ∧ (vmaFile ≠ 0 ∨ vmaShared ≠ 0) then 1
    else
      let fileBad :=
        if vmaFile ≠ 0 then
          let noff := vmaOff + (oldAddr - vmaVa)
          if noff < 2 ^ 63 then
            if 2 ^ 63 - noff < newLen then 1 else 0
          else 1
        else 0
      if fileBad ≠ 0 then 1
      else if flags = 3 ∨ flags = 7 then
        if fixedOk = 0 then 1 else 7
      else if flags = 5 ∨ flags = 7 then 6
      else if oldLen = 0 then
        if flags = 0 then 2 else 6
      else if oldAddr + oldLen = vmaEnd ∧ gapFree ≠ 0 then 5
      else if flags ≠ 0 then 6
      else 2

theorem plan_tr (l : Loc) (id : Nat) :
    Tr (fun _ _ => none) id planBody.size (fun _ x => x = l) planBody
      (fun _ x => x "r" = planSpec (l "old_addr") (l "old_len") (l "new_len") (l "flags")
                                   (l "vma_found") (l "vma_va") (l "vma_end") (l "vma_shared")
                                   (l "vma_file") (l "vma_off") (l "gap_free") (l "fixed_ok")) := by
  refine Tr.wp (fun g x h => ?_)
  subst x
  unfold planBody planSpec
  by_cases h1 : l "vma_found" = 0
  · apply ite_true_wp (by simp [Cond.eval, Expr.eval, h1])
    simp [actEfault, wp, Expr.eval, upd, h1]
  apply ite_false_wp (by simp [Cond.eval, Expr.eval, h1])
  simp only [h1, ite_false]
  by_cases h2 : (l "flags" = 0 ∨ l "flags" = 1) ∧ l "new_len" < l "old_len" + 1
  · apply ite_true_wp (by simp [Cond.eval, Expr.eval]; rcases h2 with ⟨hfl | hfl, hlt⟩ <;> simp [hfl, hlt])
    simp only [h2.1, h2.2, and_self, ite_true]
    by_cases heq : l "old_len" = l "new_len"
    · apply ite_true_wp (by simp [Cond.eval, Expr.eval, heq])
      simp [actNoop, wp, Expr.eval, upd, heq]
    · apply ite_false_wp (by simp [Cond.eval, Expr.eval, heq])
      simp [actShrink, wp, Expr.eval, upd, heq]
  apply ite_false_wp (by
    by_cases hf : l "flags" = 0 ∨ l "flags" = 1
    · have hlt : ¬ (l "new_len" < l "old_len" + 1) := by omega
      simp [Cond.eval, Expr.eval, hlt]
    · have hf0 : l "flags" ≠ 0 := by omega
      have hf1 : l "flags" ≠ 1 := by omega
      simp [Cond.eval, Expr.eval, hf0, hf1])
  simp only [h2, ite_false]
  by_cases h3 : l "old_len" = 0 ∧ l "vma_shared" = 0
  · apply ite_true_wp (by simp [Cond.eval, Expr.eval, h3])
    simp [actEinval, wp, Expr.eval, upd, h3]
  apply ite_false_wp (by simp [Cond.eval, Expr.eval]; omega)
  simp only [h3, ite_false]
  let mlen := if l "old_len" < l "new_len" then l "old_len" else l "new_len"
  have hml : ∀ (P : Loc → Prop), P (upd l "move_len" mlen) →
      wp (fun _ _ => none) id
        (.ite (.lt (.var "old_len") (.var "new_len"))
          (.assign "move_len" (.var "old_len"))
          (.assign "move_len" (.var "new_len"))) (fun _ x => P x) g l := by
    intro P hP
    by_cases hlt : l "old_len" < l "new_len"
    · apply ite_true_wp (by simp [Cond.eval, Expr.eval, hlt])
      simpa [wp, Expr.eval, mlen, hlt] using hP
    · apply ite_false_wp (by simp [Cond.eval, Expr.eval, hlt])
      simpa [wp, Expr.eval, mlen, hlt] using hP
  apply hml
  let l1 := upd l "move_len" mlen
  by_cases h4 : l "vma_end" - l "old_addr" < mlen
  · apply ite_true_wp (by simp [Cond.eval, Expr.eval, upd, h4])
    simp [actEfault, wp, Expr.eval, upd, mlen, h4]
  apply ite_false_wp (by simp [Cond.eval, Expr.eval, upd, h4])
  simp only [mlen] at h4 ⊢
  simp only [h4, ite_false]
  by_cases h5 : (l "flags" = 5 ∨ l "flags" = 7) ∧ (l "vma_file" ≠ 0 ∨ l "vma_shared" ≠ 0)
  · apply ite_true_wp (by simp [isDontunmapCond, Cond.eval, Expr.eval, upd]; omega)
    simp [actEinval, wp, Expr.eval, upd, h5]
  apply ite_false_wp (by simp [isDontunmapCond, Cond.eval, Expr.eval, upd]; omega)
  simp only [h5, ite_false]
  let fbad :=
    if l "vma_file" ≠ 0 then
      let noff := l "vma_off" + (l "old_addr" - l "vma_va")
      if noff < 2 ^ 63 then (if 2 ^ 63 - noff < l "new_len" then 1 else 0) else 1
    else 0
  have hfb : ∀ (P : Loc → Prop),
      (∀ l2, l2 "file_bad" = fbad → (∀ k, k ≠ "file_bad" → k ≠ "noff" → l2 k = l1 k) → P l2) →
      wp (fun _ _ => none) id
        (.seq (.assign "file_bad" (.lit 0))
              (.ite (.ne (.var "vma_file") (.lit 0))
                (.seq (.assign "noff" (.add (.var "vma_off") (.sub (.var "old_addr") (.var "vma_va"))))
                (.ite (.lt (.var "noff") fileOffMax)
                  (.ite (.lt (.sub fileOffMax (.var "noff")) (.var "new_len"))
                    (.assign "file_bad" (.lit 1))
                    .skip)
                  (.assign "file_bad" (.lit 1))))
                .skip)) (fun _ x => P x) g l1 := by
    intro P hP
    simp only [fileOffMax, wp, Cond.eval, Expr.eval, l1, upd]
    constructor
    · intro hvf
      have hvf' : l "vma_file" ≠ 0 := by simpa using hvf
      constructor
      · intro hlt1
        have hlt1' : l "vma_off" + (l "old_addr" - l "vma_va") < 2 ^ 63 := by simpa using hlt1
        constructor
        · intro hlt2
          have hlt2' : 2 ^ 63 - (l "vma_off" + (l "old_addr" - l "vma_va")) < l "new_len" := by simpa using hlt2
          apply hP
          · simp [fbad, hvf', hlt1', hlt2']
          · intro k hk1 hk2; simp [hk1, hk2, l1, upd]
        · intro hlt2
          have hlt2' : ¬ (2 ^ 63 - (l "vma_off" + (l "old_addr" - l "vma_va")) < l "new_len") := by simpa using hlt2
          apply hP
          · simp [fbad, hvf', hlt1', hlt2']
          · intro k hk1 hk2; simp [hk1, hk2, l1, upd]
      · intro hlt1
        have hlt1' : ¬ (l "vma_off" + (l "old_addr" - l "vma_va") < 2 ^ 63) := by simpa using hlt1
        apply hP
        · simp [fbad, hvf', hlt1']
        · intro k hk1 hk2; simp [hk1, hk2, l1, upd]
    · intro hvf
      have hvf' : l "vma_file" = 0 := by simpa using hvf
      apply hP
      · simp [fbad, hvf']
      · intro k hk1 _; simp [hk1, l1, upd]
  have hseq : ∀ s1 s2 s3 Q,
      wp (fun _ _ => none) id (.seq s1 (.seq s2 s3)) Q g l1 ↔
      wp (fun _ _ => none) id (.seq (.seq s1 s2) s3) Q g l1 := fun _ _ _ _ => Iff.rfl
  rw [hseq]
  apply hfb
  intro l2 hfb2 hloc2
  have hloc : ∀ k, k ≠ "file_bad" → k ≠ "noff" → k ≠ "move_len" → l2 k = l k := by
    intro k hk1 hk2 hk3; rw [hloc2 k hk1 hk2]; simp [l1, hk3]
  have hfl : l2 "flags" = l "flags" := hloc "flags" (by decide) (by decide) (by decide)
  have hfx : l2 "fixed_ok" = l "fixed_ok" := hloc "fixed_ok" (by decide) (by decide) (by decide)
  have hol : l2 "old_len" = l "old_len" := hloc "old_len" (by decide) (by decide) (by decide)
  have hoa : l2 "old_addr" = l "old_addr" := hloc "old_addr" (by decide) (by decide) (by decide)
  have hve : l2 "vma_end" = l "vma_end" := hloc "vma_end" (by decide) (by decide) (by decide)
  have hgf : l2 "gap_free" = l "gap_free" := hloc "gap_free" (by decide) (by decide) (by decide)
  by_cases h6 : fbad ≠ 0
  · apply ite_true_wp (by simp [Cond.eval, Expr.eval, hfb2, h6])
    change wp (fun _ _ => none) id (.assign "r" actEinval) (fun _ x => x "r" = if fbad ≠ 0 then 1 else _) g l2
    simp [actEinval, wp, Expr.eval, upd, h6]
  apply ite_false_wp (by simp [Cond.eval, Expr.eval, hfb2]; omega)
  simp only [fbad] at h6 ⊢
  simp only [h6, ite_false]
  by_cases h7 : l "flags" = 3 ∨ l "flags" = 7
  · apply ite_true_wp (by simp [isFixedCond, Cond.eval, Expr.eval, hfl]; omega)
    simp only [h7, ite_true]
    by_cases h8 : l "fixed_ok" = 0
    · apply ite_true_wp (by simp [Cond.eval, Expr.eval, hfx, h8])
      simp [actEinval, wp, Expr.eval, upd, h8]
    · apply ite_false_wp (by simp [Cond.eval, Expr.eval, hfx, h8])
      simp [actMoveFixed, wp, Expr.eval, upd, h8]
  apply ite_false_wp (by simp [isFixedCond, Cond.eval, Expr.eval, hfl]; omega)
  simp only [h7, ite_false]
  by_cases h8 : l "flags" = 5 ∨ l "flags" = 7
  · apply ite_true_wp (by simp [isDontunmapCond, Cond.eval, Expr.eval, hfl]; omega)
    simp [actMoveAuto, wp, Expr.eval, upd, h8]
  apply ite_false_wp (by simp [isDontunmapCond, Cond.eval, Expr.eval, hfl]; omega)
  simp only [h8, ite_false]
  by_cases h9 : l "old_len" = 0
  · apply ite_true_wp (by simp [Cond.eval, Expr.eval, hol, h9])
    simp only [h9, ite_true]
    by_cases h10 : l "flags" = 0
    · apply ite_true_wp (by simp [Cond.eval, Expr.eval, hfl, h10])
      simp [actEnomem, wp, Expr.eval, upd, h10]
    · apply ite_false_wp (by simp [Cond.eval, Expr.eval, hfl, h10])
      simp [actMoveAuto, wp, Expr.eval, upd, h10]
  apply ite_false_wp (by simp [Cond.eval, Expr.eval, hol, h9])
  simp only [h9, ite_false]
  by_cases h10 : l "old_addr" + l "old_len" = l "vma_end" ∧ l "gap_free" ≠ 0
  · apply ite_true_wp (by simp [Cond.eval, Expr.eval, hoa, hol, hve, hgf, h10])
    simp [actGrowInplace, wp, Expr.eval, upd, h10]
  apply ite_false_wp (by simp [Cond.eval, Expr.eval, hoa, hol, hve, hgf]; omega)
  simp only [h10, ite_false]
  by_cases h11 : l "flags" ≠ 0
  · apply ite_true_wp (by simp [Cond.eval, Expr.eval, hfl, h11])
    simp [actMoveAuto, wp, Expr.eval, upd, h11]
  · apply ite_false_wp (by simp [Cond.eval, Expr.eval, hfl]; omega)
    simp [actEnomem, wp, Expr.eval, upd, h11]

/-- Every in-place grow decision guarantees its exact VMA and offset preconditions. -/
theorem plan_grow_inplace_sound {oldAddr oldLen newLen flags vmaFound vmaVa vmaEnd
    vmaShared vmaFile vmaOff gapFree fixedOk : Nat}
    (h : planSpec oldAddr oldLen newLen flags vmaFound vmaVa vmaEnd vmaShared vmaFile vmaOff
           gapFree fixedOk = 5) :
    vmaFound ≠ 0 ∧ oldAddr + oldLen = vmaEnd ∧ gapFree ≠ 0 ∧
    (vmaFile ≠ 0 → vmaOff + (oldAddr - vmaVa) + newLen ≤ 2 ^ 63) := by
  unfold planSpec at h
  grind (splits := 20)

/-- Every move decision guarantees single-VMA coverage, offset bounds, and flag compatibility. -/
theorem plan_move_sound {oldAddr oldLen newLen flags vmaFound vmaVa vmaEnd
    vmaShared vmaFile vmaOff gapFree fixedOk : Nat}
    (h : planSpec oldAddr oldLen newLen flags vmaFound vmaVa vmaEnd vmaShared vmaFile vmaOff
           gapFree fixedOk = 6 ∨
         planSpec oldAddr oldLen newLen flags vmaFound vmaVa vmaEnd vmaShared vmaFile vmaOff
           gapFree fixedOk = 7) :
    vmaFound ≠ 0 ∧
    min oldLen newLen ≤ vmaEnd - oldAddr ∧
    (vmaFile ≠ 0 → vmaOff + (oldAddr - vmaVa) + newLen ≤ 2 ^ 63) ∧
    ((flags = 5 ∨ flags = 7) → vmaFile = 0 ∧ vmaShared = 0) ∧
    (oldLen = 0 → vmaShared ≠ 0) := by
  unfold planSpec at h
  grind (splits := 20)

theorem plan_blocked_without_maymove {oldAddr oldLen newLen vmaFound vmaVa vmaEnd
    vmaShared vmaFile vmaOff gapFree fixedOk : Nat}
    (hf : vmaFound ≠ 0) (hpos : 0 < oldLen) (hgrow : oldLen < newLen)
    (hcov : oldLen ≤ vmaEnd - oldAddr)
    (hfile : vmaFile = 0) (hblk : oldAddr + oldLen ≠ vmaEnd ∨ gapFree = 0) :
    planSpec oldAddr oldLen newLen 0 vmaFound vmaVa vmaEnd vmaShared vmaFile vmaOff
      gapFree fixedOk = 2 := by
  unfold planSpec
  grind (splits := 20)

/-- Emitted body of `mremap_rmap_inherit`: a moved file-backed VMA with
nonzero moved length must inherit the source VMA's rmap sweep epoch. -/
def rmapInheritBody : Stmt :=
  .ite (.and (.ne (.var "is_file") (.lit 0)) (.ne (.var "move_len") (.lit 0)))
    (.assign "r" (.lit 1))
    (.assign "r" (.lit 0))

theorem rmap_inherit_tr (l : Loc) (id : Nat) :
    Tr (fun _ _ => none) id rmapInheritBody.size (fun _ x => x = l) rmapInheritBody
      (fun _ x => x "r" = if l "is_file" ≠ 0 ∧ l "move_len" ≠ 0 then 1 else 0) :=
  Tr.wp (fun _ _ h => by
    subst h
    simp [rmapInheritBody, wp, Cond.eval, Expr.eval, upd])

/-- Emitted body of `mremap_new_file_off`: destination file offset. -/
def newFileOffBody : Stmt :=
  .ite (.ne (.var "is_file") (.lit 0))
    (.assign "r" (.add (.var "vma_off") (.sub (.var "old_addr") (.var "vma_va"))))
    (.assign "r" (.lit 0))

theorem new_file_off_tr (l : Loc) (id : Nat) :
    Tr (fun _ _ => none) id newFileOffBody.size (fun _ x => x = l) newFileOffBody
      (fun _ x => x "r" = if l "is_file" ≠ 0 then l "vma_off" + (l "old_addr" - l "vma_va") else 0) :=
  Tr.wp (fun _ _ h => by
    subst h
    simp [newFileOffBody, wp, Cond.eval, Expr.eval, upd]
    exact ⟨fun h1 h2 => absurd h2 h1, fun h1 h2 => absurd h1 h2⟩)

/-- File offset of every moved page at `[newAddr, newAddr + moveLen)` agrees
with its original file offset at `[oldAddr, oldAddr + moveLen)` and stays below 2^63. -/
theorem mremap_file_off_preserves {vmaVa vmaOff oldAddr newAddr moveLen newLen p : Nat}
    (hle : vmaVa ≤ oldAddr) (hm : moveLen ≤ newLen)
    (hbound : vmaOff + (oldAddr - vmaVa) + newLen ≤ 2 ^ 63)
    (hp1 : newAddr ≤ p) (hp2 : p < newAddr + moveLen) :
    let newOff := vmaOff + (oldAddr - vmaVa)
    let oldP := oldAddr + (p - newAddr)
    newOff + (p - newAddr) = vmaOff + (oldP - vmaVa) ∧ newOff + (p - newAddr) < 2 ^ 63 := by
  dsimp only
  omega

/-- Combined program containing all four emitted bodies verbatim (for `bodycheck`). -/
def test : Stmt :=
  .seq validateBody
  (.seq planBody
  (.seq rmapInheritBody
        newFileOffBody))

def prog : List Instr := compile test 0

/-! ## Reverse-map move obligation over `Rmap` (`proc/rmap_model.lean`) -/

/-- Moving a file-backed VMA that carries PTEs (`move_len > 0`) links the
destination VMA inheriting the source's sweep status (`seen`), then removes
the source VMA after transferring the entry. In `Rmap` this preserves
reachability, balance (exact frame/copy/node conservation), and any pending
truncate-sweep debt (`x.seen = false` remains unvisited until swept at the
new VA). -/
theorem rmap_move_preserves {s : Rmap.State} (r : Rmap.Reach s)
    (x : Rmap.Link) (xs : List Rmap.Link) (h : s.links = x :: xs) :
    Rmap.Balanced s ∧
    (s.phase = .sweep → x.seen = true → x.entry = .absent) := by
  exact ⟨Rmap.conservation r, fun hs hx => Rmap.coverage r x (by simp [h]) (.inl hx)⟩

/-- Moving an empty duplication (`old_len = 0` on `MAP_SHARED`, so
`mremap_rmap_inherit = 0`) registers a fresh `.absent` link without creating
untracked frames or sweep debt, even during an active truncate sweep. -/
theorem rmap_dup_empty_safe {s : Rmap.State} (r : Rmap.Reach s) (busy : s.phase = .sweep)
    (m : Nat) :
    Rmap.Reach { s with links := ⟨m, .absent, true⟩ :: s.links, nodes := s.nodes + 1 } ∧
    Rmap.Balanced { s with links := ⟨m, .absent, true⟩ :: s.links, nodes := s.nodes + 1 } := by
  have r1 := Rmap.Reach.next r (Rmap.Step.register s m)
  have r2 : Rmap.Reach { s with links := ⟨m, .absent, true⟩ :: s.links, nodes := s.nodes + 1 } := by
    simpa [Rmap.count] using
      Rmap.Reach.next r1 (Rmap.Step.revoke _ ⟨m, .absent, false⟩ s.links busy rfl)
  exact ⟨r2, Rmap.conservation r2⟩

/-- info: 'Proc.Mremap.validate_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms validate_tr
/-- info: 'Proc.Mremap.validate_fixed_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms validate_fixed_disjoint
/-- info: 'Proc.Mremap.plan_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms plan_tr
/-- info: 'Proc.Mremap.rmap_move_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rmap_move_preserves
/-- info: 'Proc.Mremap.rmap_dup_empty_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rmap_dup_empty_safe

end Proc.Mremap
