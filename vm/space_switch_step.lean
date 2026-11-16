-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.space_switch_mem

/-!
# vm/space_switch_step.lean

The step theorem of vm/space_switch.lean's program under the
interrupt discipline (PLAN.md, v7c, step 2): `inv_step`, a step the
discipline allows keeps vm/space_switch_inv.lean's invariant, and
`IReach.inv`, the invariant of every state a disciplined run
reaches. One case an instruction, in windows by level (`thr_a` to
`thr_e`, `stub_a`, `stub_b`): a store is its theorem of
vm/space_switch_mem.lean, anything else `thr_fin` or `stub_fin`,
with a named fact where the cut leaves a clause (the switch's
offsets, the loops' new index, the wait's last look). The cases are
written from the listing, an instruction's kind the template.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VM.Switch
open Model

variable {n : Nat}

theorem thr_a (hn : n ≤ 4096) {s : Sys (n + n)} (h : Inv s) (k : Fin n) (v : Nat)
    (hidle : (s.cpu (stub k)).pc = 0) (hv : (s.cpu (thr k)).pc = 1 → v = 0)
    (hlo : 0 ≤ (s.cpu (thr k)).pc) (hhi : (s.cpu (thr k)).pc < 27) :
    Inv (Model.step prog s (thr k) v) := by
  pc_cases (s.cpu (thr k)).pc : 0 .. 27 with hp
  · omega
  · step_simp hp prog_eq; thr_fin hp   -- 0  .br .tt 119
  · have hv0 := hv hp; subst hv0; step_simp hp prog_eq; thr_fin hp   -- 1  .choose "do" (.lit 2)
  · by_cases hc0 : (s.cpu (thr k)).l "do" = 0   -- 2  .br (.eq (.var "do") (.lit 0)) 98
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp
  · step_simp hp prog_eq; thr_fin hp   -- 3  .assign "me" .cpu
  · step_simp hp prog_eq; thr_fin hp   -- 4  .choose "op" (.lit 4)
  · by_cases hc0 : (s.cpu (thr k)).l "op" = 0   -- 5  .br (.eq (.var "op") (.lit 0)) 15
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp
  · by_cases hc0 : (s.cpu (thr k)).l "att" = 0   -- 6  .br (.eq (.var "att") (.lit 0)) 14
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp
  · step_simp hp prog_eq; thr_fin hp   -- 7  .choose "X" (.lit 4096)
  · step_simp hp prog_eq; thr_fin hp   -- 8  .assign "X" (.add (.var "X") (.lit 2))
  · exact mem9 hn h k v hidle hp   -- 9  .cas "o" (Ref.at "own" (.var "X")) (.lit 0) (.add (.var "me"
  · by_cases hc0 : (s.cpu (thr k)).l "o" = 0   -- 10  .br (.eq (.var "o") (.lit 0)) 13
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp
  · step_simp hp prog_eq; thr_fin hp   -- 11  .assign "att" (.var "X")
  · step_simp hp prog_eq; thr_fin hp   -- 12  .jmp 13
  · step_simp hp prog_eq; thr_fin hp   -- 13  .jmp 14
  · step_simp hp prog_eq; thr_fin hp   -- 14  .jmp 97
  · by_cases hc0 : (s.cpu (thr k)).l "op" = 1   -- 15  .br (.eq (.var "op") (.lit 1)) 22
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp
  · by_cases hc0 : (s.cpu (thr k)).l "att" = 0   -- 16  .br (.ne (.var "att") (.lit 0)) 21
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp
  · step_simp hp prog_eq; thr_fin hp   -- 17  .assign "h" (.var "att")
  · step_simp hp prog_eq; thr_fin hp   -- 18  .assign "att" (.lit 0)
  · exact mem19 hn h k v hidle hp   -- 19  .store (Ref.at "own" (.var "h")) (.lit 0)
  · step_simp hp prog_eq; thr_fin hp   -- 20  .jmp 21
  · step_simp hp prog_eq; thr_fin hp   -- 21  .jmp 97
  · by_cases hc0 : (s.cpu (thr k)).l "op" = 2   -- 22  .br (.eq (.var "op") (.lit 2)) 40
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp
  · by_cases hc0 : (s.cpu (thr k)).l "att" = 0   -- 23  .br (.ne (.var "att") (.lit 0)) 39
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp
  · step_simp hp prog_eq; thr_fin hp   -- 24  .load "cur" (Ref.at "space" (.var "me"))
  · by_cases hc0 : (s.cpu (thr k)).l "cur" = (s.cpu (thr k)).l "att"   -- 25  .br (.ne (.var "cur") (.var "att")) 38
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp
  · step_simp hp prog_eq; thr_fin hp   -- 26  .assign "T" (.var "att")
  · omega

theorem thr_b (hn : n ≤ 4096) {s : Sys (n + n)} (h : Inv s) (k : Fin n) (v : Nat)
    (hidle : (s.cpu (stub k)).pc = 0) (hv : (s.cpu (thr k)).pc = 1 → v = 0)
    (hlo : 27 ≤ (s.cpu (thr k)).pc) (hhi : (s.cpu (thr k)).pc < 45) :
    Inv (Model.step prog s (thr k) v) := by
  pc_cases (s.cpu (thr k)).pc : 27 .. 45 with hp
  · omega
  · step_simp hp prog_eq; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokE | exact SwAt.to7 kokE hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 27  .prim "intr_off"
  · step_simp hp prog_eq; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokE | exact SwAt.to7 kokE hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 28  .load "old" (Ref.at "space" (.var "me"))
  · step_simp hp prog_eq; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokE | exact SwAt.to7 kokE hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 29  .prim "join_kernel"
  · exact mem30 hn h k v hidle hp   -- 30  .xchg "_" (Ref.at "cpus" (.add (.mul (.var "T") (.sym "MAX_C
  · exact mem31 hn h k v hidle hp   -- 31  .store (Ref.at "space" (.var "me")) (.var "T")
  · exact mem32 hn h k v hidle hp   -- 32  .store (Ref.at "cr3" (.var "me")) (.var "T")
  · have hsw := (h.thrs k).okE; simp only [hp, Nat.reduceSub] at hsw
    by_cases hc0 : (s.cpu (thr k)).l "old" = 0   -- 33  .br (.and (.ne (.var "old") (.lit 0)) (.ne (.var "old") (.va
    · by_cases hc1 : (s.cpu (thr k)).l "old" = (s.cpu (thr k)).l "T"
      · step_simp hp prog_eq; br_simp [hc0, hc1]; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokE | exact SwAt.to7 kokE hc0 hc1 | exact SwAt.out6 hsw (by omega))
      · step_simp hp prog_eq; br_simp [hc0, hc1]; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokE | exact SwAt.to7 kokE hc0 hc1 | exact SwAt.out6 hsw (by omega))
    · by_cases hc1 : (s.cpu (thr k)).l "old" = (s.cpu (thr k)).l "T"
      · step_simp hp prog_eq; br_simp [hc0, hc1]; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokE | exact SwAt.to7 kokE hc0 hc1 | exact SwAt.out6 hsw (by omega))
      · step_simp hp prog_eq; br_simp [hc0, hc1]; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokE | exact SwAt.to7 kokE hc0 hc1 | exact SwAt.out6 hsw (by omega))
  · exact mem34 hn h k v hidle hp   -- 34  .xchg "_" (Ref.at "cpus" (.add (.mul (.var "old") (.sym "MAX
  · step_simp hp prog_eq; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokE | exact SwAt.to7 kokE hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 35  .jmp 36
  · step_simp hp prog_eq; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokE | exact SwAt.to7 kokE hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 36  .prim "intr_on"
  · step_simp hp prog_eq; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokE | exact SwAt.to7 kokE hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 37  .jmp 38
  · step_simp hp prog_eq; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokE | exact SwAt.to7 kokE hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 38  .jmp 39
  · step_simp hp prog_eq; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokE | exact SwAt.to7 kokE hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 39  .jmp 97
  · by_cases hc0 : (s.cpu (thr k)).l "att" = 0   -- 40  .br (.ne (.var "att") (.lit 0)) 97
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokE | exact SwAt.to7 kokE hc0 hc1 | exact SwAt.out6 hsw (by omega))
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokE | exact SwAt.to7 kokE hc0 hc1 | exact SwAt.out6 hsw (by omega))
  · step_simp hp prog_eq; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokE | exact SwAt.to7 kokE hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 41  .assign "S" (.var "att")
  · step_simp hp prog_eq; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokE | exact SwAt.to7 kokE hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 42  .assign "att" (.lit 0)
  · step_simp hp prog_eq; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokE | exact SwAt.to7 kokE hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 43  .choose "n" (.lit 3)
  · by_cases hc0 : (s.cpu (thr k)).l "n" = 1   -- 44  .br (.eq (.var "n") (.lit 1)) 96
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokE | exact SwAt.to7 kokE hc0 hc1 | exact SwAt.out6 hsw (by omega))
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokE | exact SwAt.to7 kokE hc0 hc1 | exact SwAt.out6 hsw (by omega))
  · omega

theorem thr_c (hn : n ≤ 4096) {s : Sys (n + n)} (h : Inv s) (k : Fin n) (v : Nat)
    (hidle : (s.cpu (stub k)).pc = 0) (hv : (s.cpu (thr k)).pc = 1 → v = 0)
    (hlo : 45 ≤ (s.cpu (thr k)).pc) (hhi : (s.cpu (thr k)).pc < 60) :
    Inv (Model.step prog s (thr k) v) := by
  pc_cases (s.cpu (thr k)).pc : 45 .. 60 with hp
  · omega
  · step_simp hp prog_eq; thr_fin hp with (first | (have z := h.zc ((s.cpu (thr k)).l "S") ((s.cpu (thr k)).l "t"); omega) | (rename_i d hd hc; by_cases hdt : d = (s.cpu (thr k)).l "t"; (· subst hdt; have q1 := krd _ hd hc; omega); (· have q2 := kpu d hd hc; omega)))   -- 45  .assign "t" (.lit 0)
  · by_cases hc0 : (s.cpu (thr k)).l "t" < 4096   -- 46  .br (.lt (.var "t") (.sym "MAX_CPUS" 4096)) 51
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp with (first | (have z := h.zc ((s.cpu (thr k)).l "S") ((s.cpu (thr k)).l "t"); omega) | (rename_i d hd hc; by_cases hdt : d = (s.cpu (thr k)).l "t"; (· subst hdt; have q1 := krd _ hd hc; omega); (· have q2 := kpu d hd hc; omega)))
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp with (first | (have z := h.zc ((s.cpu (thr k)).l "S") ((s.cpu (thr k)).l "t"); omega) | (rename_i d hd hc; by_cases hdt : d = (s.cpu (thr k)).l "t"; (· subst hdt; have q1 := krd _ hd hc; omega); (· have q2 := kpu d hd hc; omega)))
  · step_simp hp prog_eq; thr_fin hp with (first | (have z := h.zc ((s.cpu (thr k)).l "S") ((s.cpu (thr k)).l "t"); omega) | (rename_i d hd hc; by_cases hdt : d = (s.cpu (thr k)).l "t"; (· subst hdt; have q1 := krd _ hd hc; omega); (· have q2 := kpu d hd hc; omega)))   -- 47  .load "x" (Ref.at "cpus" (.add (.mul (.var "S") (.sym "MAX_C
  · exact mem48 hn h k v hidle hp   -- 48  .store (Ref.at "members" (.add (.mul (.var "me") (.sym "MAX_
  · step_simp hp prog_eq; thr_fin hp with (first | (have z := h.zc ((s.cpu (thr k)).l "S") ((s.cpu (thr k)).l "t"); omega) | (rename_i d hd hc; by_cases hdt : d = (s.cpu (thr k)).l "t"; (· subst hdt; have q1 := krd _ hd hc; omega); (· have q2 := kpu d hd hc; omega)))   -- 49  .assign "t" (.add (.var "t") (.lit 1))
  · step_simp hp prog_eq; thr_fin hp with (first | (have z := h.zc ((s.cpu (thr k)).l "S") ((s.cpu (thr k)).l "t"); omega) | (rename_i d hd hc; by_cases hdt : d = (s.cpu (thr k)).l "t"; (· subst hdt; have q1 := krd _ hd hc; omega); (· have q2 := kpu d hd hc; omega)))   -- 50  .jmp 46
  · step_simp hp prog_eq; thr_fin hp with (first | (have z := h.zc ((s.cpu (thr k)).l "S") ((s.cpu (thr k)).l "t"); omega) | (rename_i d hd hc; by_cases hdt : d = (s.cpu (thr k)).l "t"; (· subst hdt; have q1 := krd _ hd hc; omega); (· have q2 := kpu d hd hc; omega)))   -- 51  .assign "t" (.lit 0)
  · by_cases hc0 : (s.cpu (thr k)).l "t" < 4096   -- 52  .br (.lt (.var "t") (.sym "MAX_CPUS" 4096)) 59
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp with (first | (have z := h.zc ((s.cpu (thr k)).l "S") ((s.cpu (thr k)).l "t"); omega) | (rename_i d hd hc; by_cases hdt : d = (s.cpu (thr k)).l "t"; (· subst hdt; have q1 := krd _ hd hc; omega); (· have q2 := kpu d hd hc; omega)))
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp with (first | (have z := h.zc ((s.cpu (thr k)).l "S") ((s.cpu (thr k)).l "t"); omega) | (rename_i d hd hc; by_cases hdt : d = (s.cpu (thr k)).l "t"; (· subst hdt; have q1 := krd _ hd hc; omega); (· have q2 := kpu d hd hc; omega)))
  · step_simp hp prog_eq; thr_fin hp with (first | (have z := h.zc ((s.cpu (thr k)).l "S") ((s.cpu (thr k)).l "t"); omega) | (rename_i d hd hc; by_cases hdt : d = (s.cpu (thr k)).l "t"; (· subst hdt; have q1 := krd _ hd hc; omega); (· have q2 := kpu d hd hc; omega)))   -- 53  .load "x" (Ref.at "members" (.add (.mul (.var "me") (.sym "M
  · by_cases hc0 : (s.cpu (thr k)).l "t" = (s.cpu (thr k)).l "me"   -- 54  .br (.and (.ne (.var "t") (.var "me")) (.ne (.var "x") (.lit
    · by_cases hc1 : (s.cpu (thr k)).l "x" = 0
      · step_simp hp prog_eq; br_simp [hc0, hc1]; thr_fin hp with (first | (have z := h.zc ((s.cpu (thr k)).l "S") ((s.cpu (thr k)).l "t"); omega) | (rename_i d hd hc; by_cases hdt : d = (s.cpu (thr k)).l "t"; (· subst hdt; have q1 := krd _ hd hc; omega); (· have q2 := kpu d hd hc; omega)))
      · step_simp hp prog_eq; br_simp [hc0, hc1]; thr_fin hp with (first | (have z := h.zc ((s.cpu (thr k)).l "S") ((s.cpu (thr k)).l "t"); omega) | (rename_i d hd hc; by_cases hdt : d = (s.cpu (thr k)).l "t"; (· subst hdt; have q1 := krd _ hd hc; omega); (· have q2 := kpu d hd hc; omega)))
    · by_cases hc1 : (s.cpu (thr k)).l "x" = 0
      · step_simp hp prog_eq; br_simp [hc0, hc1]; thr_fin hp with (first | (have z := h.zc ((s.cpu (thr k)).l "S") ((s.cpu (thr k)).l "t"); omega) | (rename_i d hd hc; by_cases hdt : d = (s.cpu (thr k)).l "t"; (· subst hdt; have q1 := krd _ hd hc; omega); (· have q2 := kpu d hd hc; omega)))
      · step_simp hp prog_eq; br_simp [hc0, hc1]; thr_fin hp with (first | (have z := h.zc ((s.cpu (thr k)).l "S") ((s.cpu (thr k)).l "t"); omega) | (rename_i d hd hc; by_cases hdt : d = (s.cpu (thr k)).l "t"; (· subst hdt; have q1 := krd _ hd hc; omega); (· have q2 := kpu d hd hc; omega)))
  · exact mem55 hn h k v hidle hp   -- 55  .store (Ref.at "owe" (.add (.mul (.var "me") (.sym "MAX_CPUS
  · step_simp hp prog_eq; thr_fin hp with (first | (have z := h.zc ((s.cpu (thr k)).l "S") ((s.cpu (thr k)).l "t"); omega) | (rename_i d hd hc; by_cases hdt : d = (s.cpu (thr k)).l "t"; (· subst hdt; have q1 := krd _ hd hc; omega); (· have q2 := kpu d hd hc; omega)))   -- 56  .jmp 57
  · step_simp hp prog_eq; thr_fin hp with (first | (have z := h.zc ((s.cpu (thr k)).l "S") ((s.cpu (thr k)).l "t"); omega) | (rename_i d hd hc; by_cases hdt : d = (s.cpu (thr k)).l "t"; (· subst hdt; have q1 := krd _ hd hc; omega); (· have q2 := kpu d hd hc; omega)))   -- 57  .assign "t" (.add (.var "t") (.lit 1))
  · step_simp hp prog_eq; thr_fin hp with (first | (have z := h.zc ((s.cpu (thr k)).l "S") ((s.cpu (thr k)).l "t"); omega) | (rename_i d hd hc; by_cases hdt : d = (s.cpu (thr k)).l "t"; (· subst hdt; have q1 := krd _ hd hc; omega); (· have q2 := kpu d hd hc; omega)))   -- 58  .jmp 52
  · step_simp hp prog_eq; thr_fin hp with (first | (have z := h.zc ((s.cpu (thr k)).l "S") ((s.cpu (thr k)).l "t"); omega) | (rename_i d hd hc; by_cases hdt : d = (s.cpu (thr k)).l "t"; (· subst hdt; have q1 := krd _ hd hc; omega); (· have q2 := kpu d hd hc; omega)))   -- 59  .load "x" (Ref.at "members" (.add (.mul (.var "me") (.sym "M
  · omega

theorem thr_d (hn : n ≤ 4096) {s : Sys (n + n)} (h : Inv s) (k : Fin n) (v : Nat)
    (hidle : (s.cpu (stub k)).pc = 0) (hv : (s.cpu (thr k)).pc = 1 → v = 0)
    (hlo : 60 ≤ (s.cpu (thr k)).pc) (hhi : (s.cpu (thr k)).pc < 78) :
    Inv (Model.step prog s (thr k) v) := by
  pc_cases (s.cpu (thr k)).pc : 60 .. 78 with hp
  · omega
  · by_cases hc0 : (s.cpu (thr k)).l "x" = 0   -- 60  .br (.ne (.var "x") (.lit 0)) 77
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp with (first | (have q1 := krd k.val k.isLt; omega))
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp with (first | (have q1 := krd k.val k.isLt; omega))
  · step_simp hp prog_eq; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokS | exact SwAt.to7 kokS hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 61  .assign "arg" (.var "S")
  · step_simp hp prog_eq; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokS | exact SwAt.to7 kokS hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 62  .load "cur" (Ref.at "space" (.var "me"))
  · by_cases hc0 : (s.cpu (thr k)).l "cur" = (s.cpu (thr k)).l "arg"   -- 63  .br (.eq (.var "cur") (.var "arg")) 76
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokS | exact SwAt.to7 kokS hc0 hc1 | exact SwAt.out6 hsw (by omega))
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokS | exact SwAt.to7 kokS hc0 hc1 | exact SwAt.out6 hsw (by omega))
  · step_simp hp prog_eq; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokS | exact SwAt.to7 kokS hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 64  .assign "T" (.sym "&kernel_space" 1)
  · step_simp hp prog_eq; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokS | exact SwAt.to7 kokS hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 65  .prim "intr_off"
  · step_simp hp prog_eq; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokS | exact SwAt.to7 kokS hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 66  .load "old" (Ref.at "space" (.var "me"))
  · step_simp hp prog_eq; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokS | exact SwAt.to7 kokS hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 67  .prim "join_kernel"
  · exact mem68 hn h k v hidle hp   -- 68  .xchg "_" (Ref.at "cpus" (.add (.mul (.var "T") (.sym "MAX_C
  · exact mem69 hn h k v hidle hp   -- 69  .store (Ref.at "space" (.var "me")) (.var "T")
  · exact mem70 hn h k v hidle hp   -- 70  .store (Ref.at "cr3" (.var "me")) (.var "T")
  · have hsw := (h.thrs k).okS; simp only [hp, Nat.reduceSub] at hsw
    by_cases hc0 : (s.cpu (thr k)).l "old" = 0   -- 71  .br (.and (.ne (.var "old") (.lit 0)) (.ne (.var "old") (.va
    · by_cases hc1 : (s.cpu (thr k)).l "old" = (s.cpu (thr k)).l "T"
      · step_simp hp prog_eq; br_simp [hc0, hc1]; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokS | exact SwAt.to7 kokS hc0 hc1 | exact SwAt.out6 hsw (by omega))
      · step_simp hp prog_eq; br_simp [hc0, hc1]; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokS | exact SwAt.to7 kokS hc0 hc1 | exact SwAt.out6 hsw (by omega))
    · by_cases hc1 : (s.cpu (thr k)).l "old" = (s.cpu (thr k)).l "T"
      · step_simp hp prog_eq; br_simp [hc0, hc1]; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokS | exact SwAt.to7 kokS hc0 hc1 | exact SwAt.out6 hsw (by omega))
      · step_simp hp prog_eq; br_simp [hc0, hc1]; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokS | exact SwAt.to7 kokS hc0 hc1 | exact SwAt.out6 hsw (by omega))
  · exact mem72 hn h k v hidle hp   -- 72  .xchg "_" (Ref.at "cpus" (.add (.mul (.var "old") (.sym "MAX
  · step_simp hp prog_eq; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokS | exact SwAt.to7 kokS hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 73  .jmp 74
  · step_simp hp prog_eq; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokS | exact SwAt.to7 kokS hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 74  .prim "intr_on"
  · step_simp hp prog_eq; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokS | exact SwAt.to7 kokS hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 75  .jmp 76
  · step_simp hp prog_eq; thr_fin hp with (exact sf76 h k hidle hp)   -- 76  .jmp 77
  · step_simp hp prog_eq; thr_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokS | exact SwAt.to7 kokS hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 77  .assign "t" (.lit 0)
  · omega

theorem thr_e (hn : n ≤ 4096) {s : Sys (n + n)} (h : Inv s) (k : Fin n) (v : Nat)
    (hidle : (s.cpu (stub k)).pc = 0) (hv : (s.cpu (thr k)).pc = 1 → v = 0)
    (hlo : 78 ≤ (s.cpu (thr k)).pc) (hhi : (s.cpu (thr k)).pc < 98) :
    Inv (Model.step prog s (thr k) v) := by
  pc_cases (s.cpu (thr k)).pc : 78 .. 98 with hp
  · omega
  · by_cases hc0 : (s.cpu (thr k)).l "t" < 4096   -- 78  .br (.lt (.var "t") (.sym "MAX_CPUS" 4096)) 86
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp
  · step_simp hp prog_eq; thr_fin hp   -- 79  .load "d" (Ref.at "owe" (.add (.mul (.var "me") (.sym "MAX_C
  · by_cases hc0 : (s.cpu (thr k)).l "d" = 0   -- 80  .br (.ne (.var "d") (.lit 0)) 84
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp with (first | (rename_i d hd hw; by_cases hdt : d = (s.cpu (thr k)).l "t"; (· subst hdt; exact kwd hc0); (· exact kwt d hd (by omega))) | (have kwd := (h.evs k).wd (Or.inl hp) hc0; by_cases hdt : d = (s.cpu (thr k)).l "t"; (· subst hdt; omega); (· omega)))
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp with (first | (rename_i d hd hw; by_cases hdt : d = (s.cpu (thr k)).l "t"; (· subst hdt; exact kwd hc0); (· exact kwt d hd (by omega))) | (have kwd := (h.evs k).wd (Or.inl hp) hc0; by_cases hdt : d = (s.cpu (thr k)).l "t"; (· subst hdt; omega); (· omega)))
  · step_simp hp prog_eq; thr_fin hp   -- 81  .prim "pause"
  · step_simp hp prog_eq; thr_fin hp   -- 82  .load "d" (Ref.at "owe" (.add (.mul (.var "me") (.sym "MAX_C
  · step_simp hp prog_eq; thr_fin hp   -- 83  .jmp 80
  · step_simp hp prog_eq; thr_fin hp   -- 84  .assign "t" (.add (.var "t") (.lit 1))
  · step_simp hp prog_eq; thr_fin hp   -- 85  .jmp 78
  · step_simp hp prog_eq; thr_fin hp   -- 86  .assign "t" (.lit 0)
  · by_cases hc0 : (s.cpu (thr k)).l "t" < 4096   -- 87  .br (.lt (.var "t") (.sym "MAX_CPUS" 4096)) 94
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp
  · step_simp hp prog_eq; thr_fin hp with ((have hS := (h.thrs k).sN (by omega) (by omega); by_cases htn : (s.cpu (thr k)).l "t" < n; (· have q2 := kpu _ htn; have q3 := kwt _ htn (by omega); by_cases htk : (s.cpu (thr k)).l "t" = k.val; (· rw [htk]; exact ksf); (· omega)); (· exact h.zc _ _ (by omega) ktlt)))   -- 88  .load "x" (Ref.at "cpus" (.add (.mul (.var "S") (.sym "MAX_C
  · by_cases hc0 : (s.cpu (thr k)).l "x" = 0   -- 89  .br (.ne (.var "x") (.lit 0)) 92
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp
    · step_simp hp prog_eq; br_simp [hc0]; thr_fin hp
  · step_simp hp prog_eq; thr_fin hp   -- 90  .prim "space_bad_set"
  · step_simp hp prog_eq; thr_fin hp   -- 91  .jmp 92
  · step_simp hp prog_eq; thr_fin hp   -- 92  .assign "t" (.add (.var "t") (.lit 1))
  · step_simp hp prog_eq; thr_fin hp   -- 93  .jmp 87
  · exact mem94 hn h k v hidle hp   -- 94  .store (Ref.at "gone" (.var "S")) (.lit 1)
  · step_simp hp prog_eq; thr_fin hp   -- 95  .jmp 96
  · step_simp hp prog_eq; thr_fin hp   -- 96  .jmp 97
  · step_simp hp prog_eq; thr_fin hp   -- 97  .jmp 118
  · omega

theorem stub_a (hn : n ≤ 4096) {s : Sys (n + n)} (h : Inv s) (k : Fin n) (v : Nat)
    (hst : (s.cpu (stub k)).pc = 0 → ¬ masked (s.cpu (thr k)).pc)
    (hv : (s.cpu (stub k)).pc = 1 → v = 1) (hme : (s.cpu (stub k)).pc = 98 → v = k.val)
    (hlo : 0 ≤ (s.cpu (stub k)).pc) (hhi : (s.cpu (stub k)).pc < 3) :
    Inv (Model.step prog s (stub k) v) := by
  pc_cases (s.cpu (stub k)).pc : 0 .. 3 with hp
  · omega
  · step_simp hp prog_eq; stub_fin hp   -- 0  .br .tt 119
  · have hv1 := hv hp; subst hv1; step_simp hp prog_eq; stub_fin hp   -- 1  .choose "do" (.lit 2)
  · by_cases hc0 : (s.cpu (stub k)).l "do" = 0   -- 2  .br (.eq (.var "do") (.lit 0)) 98
    · step_simp hp prog_eq; br_simp [hc0]; stub_fin hp
    · step_simp hp prog_eq; br_simp [hc0]; stub_fin hp
  · omega

theorem stub_b (hn : n ≤ 4096) {s : Sys (n + n)} (h : Inv s) (k : Fin n) (v : Nat)
    (hst : (s.cpu (stub k)).pc = 0 → ¬ masked (s.cpu (thr k)).pc)
    (hv : (s.cpu (stub k)).pc = 1 → v = 1) (hme : (s.cpu (stub k)).pc = 98 → v = k.val)
    (hlo : 98 ≤ (s.cpu (stub k)).pc) (hhi : (s.cpu (stub k)).pc < 119) :
    Inv (Model.step prog s (stub k) v) := by
  pc_cases (s.cpu (stub k)).pc : 98 .. 119 with hp
  · omega
  · have hv1 := hme hp; subst hv1; step_simp hp prog_eq; stub_fin hp with (have hk4 : k.val < 4096 := (by omega); simp only [hk4, ↓reduceIte])   -- 98  .choose "me" (.lit 4096)
  · step_simp hp prog_eq; stub_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokI | exact SwAt.to7 kokI hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 99  .choose "q" (.lit 4096)
  · step_simp hp prog_eq; stub_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokI | exact SwAt.to7 kokI hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 100  .load "arg" (Ref.at "owe" (.add (.mul (.var "q") (.sym "MAX_
  · by_cases hc0 : (s.cpu (stub k)).l "arg" = 0   -- 101  .br (.ne (.var "arg") (.lit 0)) 118
    · step_simp hp prog_eq; br_simp [hc0]; stub_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokI | exact SwAt.to7 kokI hc0 hc1 | exact SwAt.out6 hsw (by omega))
    · step_simp hp prog_eq; br_simp [hc0]; stub_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokI | exact SwAt.to7 kokI hc0 hc1 | exact SwAt.out6 hsw (by omega))
  · step_simp hp prog_eq; stub_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokI | exact SwAt.to7 kokI hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 102  .load "cur" (Ref.at "space" (.var "me"))
  · by_cases hc0 : (s.cpu (stub k)).l "cur" = (s.cpu (stub k)).l "arg"   -- 103  .br (.eq (.var "cur") (.var "arg")) 116
    · step_simp hp prog_eq; br_simp [hc0]; stub_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokI | exact SwAt.to7 kokI hc0 hc1 | exact SwAt.out6 hsw (by omega))
    · step_simp hp prog_eq; br_simp [hc0]; stub_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokI | exact SwAt.to7 kokI hc0 hc1 | exact SwAt.out6 hsw (by omega))
  · step_simp hp prog_eq; stub_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokI | exact SwAt.to7 kokI hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 104  .assign "T" (.sym "&kernel_space" 1)
  · step_simp hp prog_eq; stub_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokI | exact SwAt.to7 kokI hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 105  .prim "intr_off"
  · step_simp hp prog_eq; stub_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokI | exact SwAt.to7 kokI hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 106  .load "old" (Ref.at "space" (.var "me"))
  · step_simp hp prog_eq; stub_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokI | exact SwAt.to7 kokI hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 107  .prim "join_kernel"
  · exact mem108 hn h k v hp   -- 108  .xchg "_" (Ref.at "cpus" (.add (.mul (.var "T") (.sym "MAX_C
  · exact mem109 hn h k v hp   -- 109  .store (Ref.at "space" (.var "me")) (.var "T")
  · exact mem110 hn h k v hp   -- 110  .store (Ref.at "cr3" (.var "me")) (.var "T")
  · have hsw := (h.stubs k).okI; simp only [hp, Nat.reduceSub] at hsw
    by_cases hc0 : (s.cpu (stub k)).l "old" = 0   -- 111  .br (.and (.ne (.var "old") (.lit 0)) (.ne (.var "old") (.va
    · by_cases hc1 : (s.cpu (stub k)).l "old" = (s.cpu (stub k)).l "T"
      · step_simp hp prog_eq; br_simp [hc0, hc1]; stub_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokI | exact SwAt.to7 kokI hc0 hc1 | exact SwAt.out6 hsw (by omega))
      · step_simp hp prog_eq; br_simp [hc0, hc1]; stub_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokI | exact SwAt.to7 kokI hc0 hc1 | exact SwAt.out6 hsw (by omega))
    · by_cases hc1 : (s.cpu (stub k)).l "old" = (s.cpu (stub k)).l "T"
      · step_simp hp prog_eq; br_simp [hc0, hc1]; stub_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokI | exact SwAt.to7 kokI hc0 hc1 | exact SwAt.out6 hsw (by omega))
      · step_simp hp prog_eq; br_simp [hc0, hc1]; stub_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokI | exact SwAt.to7 kokI hc0 hc1 | exact SwAt.out6 hsw (by omega))
  · exact mem112 hn h k v hp   -- 112  .xchg "_" (Ref.at "cpus" (.add (.mul (.var "old") (.sym "MAX
  · step_simp hp prog_eq; stub_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokI | exact SwAt.to7 kokI hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 113  .jmp 114
  · step_simp hp prog_eq; stub_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokI | exact SwAt.to7 kokI hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 114  .prim "intr_on"
  · step_simp hp prog_eq; stub_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokI | exact SwAt.to7 kokI hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 115  .jmp 116
  · exact mem116 hn h k v hp   -- 116  .store (Ref.at "owe" (.add (.mul (.var "q") (.sym "MAX_CPUS"
  · step_simp hp prog_eq; stub_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokI | exact SwAt.to7 kokI hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 117  .jmp 118
  · step_simp hp prog_eq; stub_fin hp with (first | exact SwAt.mk2 rfl | exact SwAt.to3 kokI | exact SwAt.to7 kokI hc0 hc1 | exact SwAt.out6 hsw (by omega))   -- 118  .jmp 0
  · omega


/-- A step the discipline allows keeps the invariant. -/
theorem inv_step (hn : n ≤ 4096) {s : Sys (n + n)} (h : Inv s) (a : Fin (n + n)) (v : Nat)
    (hal : Allowed masked s a v) : Inv (Model.step prog s a v) := by
  rcases hal with ⟨k, rfl, hidle, hv⟩ | ⟨k, rfl, hst, hv, hme⟩
  · have hat := (h.thrs k).at_
    by_cases h1 : (s.cpu (thr k)).pc < 27
    · exact thr_a hn h k v hidle hv (Nat.zero_le _) h1
    by_cases h2 : (s.cpu (thr k)).pc < 45
    · exact thr_b hn h k v hidle hv (by omega) h2
    by_cases h3 : (s.cpu (thr k)).pc < 60
    · exact thr_c hn h k v hidle hv (by omega) h3
    by_cases h4 : (s.cpu (thr k)).pc < 78
    · exact thr_d hn h k v hidle hv (by omega) h4
    by_cases h5 : (s.cpu (thr k)).pc < 98
    · exact thr_e hn h k v hidle hv (by omega) h5
    · have hp : (s.cpu (thr k)).pc = 118 := by omega
      step_simp hp prog_eq; thr_fin hp
  · have hat := (h.stubs k).at_
    by_cases h1 : (s.cpu (stub k)).pc < 3
    · exact stub_a hn h k v hst hv hme (Nat.zero_le _) h1
    by_cases h2 : (s.cpu (stub k)).pc < 119
    · exact stub_b hn h k v hst hv hme (by omega) h2
    · have hnone : prog[(s.cpu (stub k)).pc]? = none := by
        rw [prog_eq]; apply List.getElem?_eq_none; simp; omega
      simp only [Model.step, hnone]; exact h

/-- The invariant of every state a disciplined run reaches. -/
theorem IReach.inv (hn : n ≤ 4096) {s : Sys (n + n)} (h : IReach masked s) : Inv s := by
  induction h with
  | init => exact inv_init
  | next a v _ hal ih => exact inv_step hn ih a v hal

end VM.Switch
