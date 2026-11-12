-- Copyright 2026 Pebblebed Management Company, LLC.
import proc.proc_tree

/-!
# proc/proc_tree_at.lean

The parentage tree's program an instruction at a time: `at_N` is the
instruction at pc `N`, for the step theorem's simp set. The lines are
`prog_eq`'s (proc/proc_tree.lean), copied by a script; each is checked
against the program by `rfl`.
-/

set_option warningAsError true
set_option maxRecDepth 16000

namespace Proc.Tree
open Model

theorem prog_len : prog.length = 377 := by rw [prog_eq]; rfl

@[simp] theorem at_0 : prog[0]? = some (.xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1))) := by rw [prog_eq]; rfl
@[simp] theorem at_1 : prog[1]? = some (.xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_2 : prog[2]? = some (.br .tt 377) := by rw [prog_eq]; rfl
@[simp] theorem at_3 : prog[3]? = some (.choose "op" (.lit 5)) := by rw [prog_eq]; rfl
@[simp] theorem at_4 : prog[4]? = some (.br (.eq (.var "th") (.sym "THREAD_NONE" 0)) 85) := by rw [prog_eq]; rfl
@[simp] theorem at_5 : prog[5]? = some (.br (.and (.eq .cpu (.lit 0)) (.eq (.var "bt") (.lit 0))) 77) := by rw [prog_eq]; rfl
@[simp] theorem at_6 : prog[6]? = some (.assign "bt" (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_7 : prog[7]? = some (.assign "parent" (.sym "NULL" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_8 : prog[8]? = some (.choose "nth" (.lit 4)) := by rw [prog_eq]; rfl
@[simp] theorem at_9 : prog[9]? = some (.assign "nth" (.add (.var "nth") (.lit 1))) := by rw [prog_eq]; rfl
@[simp] theorem at_10 : prog[10]? = some (.cas "old" (Ref.at "tused" (.var "nth")) (.lit 0) (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_11 : prog[11]? = some (.br (.ne (.var "old") (.lit 0)) 14) := by rw [prog_eq]; rfl
@[simp] theorem at_12 : prog[12]? = some (.assign "nth" (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_13 : prog[13]? = some (.jmp 14) := by rw [prog_eq]; rfl
@[simp] theorem at_14 : prog[14]? = some (.br (.ne (.var "nth") (.sym "THREAD_NONE" 0)) 76) := by rw [prog_eq]; rfl
@[simp] theorem at_15 : prog[15]? = some (.choose "np" (.lit 4)) := by rw [prog_eq]; rfl
@[simp] theorem at_16 : prog[16]? = some (.assign "np" (.add (.var "np") (.lit 1))) := by rw [prog_eq]; rfl
@[simp] theorem at_17 : prog[17]? = some (.cas "old" (Ref.at "used" (.var "np")) (.lit 0) (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_18 : prog[18]? = some (.br (.ne (.var "old") (.lit 0)) 21) := by rw [prog_eq]; rfl
@[simp] theorem at_19 : prog[19]? = some (.assign "np" (.sym "NULL" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_20 : prog[20]? = some (.jmp 21) := by rw [prog_eq]; rfl
@[simp] theorem at_21 : prog[21]? = some (.br (.ne (.var "np") (.sym "NULL" 0)) 73) := by rw [prog_eq]; rfl
@[simp] theorem at_22 : prog[22]? = some (.assign "p" (.var "np")) := by rw [prog_eq]; rfl
@[simp] theorem at_23 : prog[23]? = some (.assign "l" (.sym "&proc_lock" 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_24 : prog[24]? = some (.assign "me" .cpu) := by rw [prog_eq]; rfl
@[simp] theorem at_25 : prog[25]? = some (.load "self" (Ref.at "current" (.var "me"))) := by rw [prog_eq]; rfl
@[simp] theorem at_26 : prog[26]? = some (.br .tt 32) := by rw [prog_eq]; rfl
@[simp] theorem at_27 : prog[27]? = some (.cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self")) := by rw [prog_eq]; rfl
@[simp] theorem at_28 : prog[28]? = some (.br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 31) := by rw [prog_eq]; rfl
@[simp] theorem at_29 : prog[29]? = some (.jmp 32) := by rw [prog_eq]; rfl
@[simp] theorem at_30 : prog[30]? = some (.jmp 31) := by rw [prog_eq]; rfl
@[simp] theorem at_31 : prog[31]? = some (.jmp 26) := by rw [prog_eq]; rfl
@[simp] theorem at_32 : prog[32]? = some (.load "id" (Ref.scalar "npid")) := by rw [prog_eq]; rfl
@[simp] theorem at_33 : prog[33]? = some (.assign "id" (.add (.var "id") (.lit 1))) := by rw [prog_eq]; rfl
@[simp] theorem at_34 : prog[34]? = some (.store (Ref.scalar "npid") (.var "id")) := by rw [prog_eq]; rfl
@[simp] theorem at_35 : prog[35]? = some (.store (Ref.at "pid" (.var "p")) (.var "id")) := by rw [prog_eq]; rfl
@[simp] theorem at_36 : prog[36]? = some (.load "h" (Ref.scalar "all")) := by rw [prog_eq]; rfl
@[simp] theorem at_37 : prog[37]? = some (.store (Ref.at "nall" (.var "p")) (.var "h")) := by rw [prog_eq]; rfl
@[simp] theorem at_38 : prog[38]? = some (.store (Ref.scalar "all") (.var "p")) := by rw [prog_eq]; rfl
@[simp] theorem at_39 : prog[39]? = some (.store (Ref.at "st" (.var "p")) (.sym "PROC_LIVE" 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_40 : prog[40]? = some (.store (Ref.at "nthr" (.var "p")) (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_41 : prog[41]? = some (.store (Ref.at "thr" (.var "p")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_42 : prog[42]? = some (.store (Ref.at "kids" (.var "p")) (.sym "NULL" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_43 : prog[43]? = some (.store (Ref.at "par" (.var "p")) (.var "parent")) := by rw [prog_eq]; rfl
@[simp] theorem at_44 : prog[44]? = some (.br (.ne (.var "parent") (.sym "NULL" 0)) 49) := by rw [prog_eq]; rfl
@[simp] theorem at_45 : prog[45]? = some (.load "h" (Ref.at "kids" (.var "parent"))) := by rw [prog_eq]; rfl
@[simp] theorem at_46 : prog[46]? = some (.store (Ref.at "sib" (.var "p")) (.var "h")) := by rw [prog_eq]; rfl
@[simp] theorem at_47 : prog[47]? = some (.store (Ref.at "kids" (.var "parent")) (.var "p")) := by rw [prog_eq]; rfl
@[simp] theorem at_48 : prog[48]? = some (.jmp 50) := by rw [prog_eq]; rfl
@[simp] theorem at_49 : prog[49]? = some (.store (Ref.at "sib" (.var "p")) (.sym "NULL" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_50 : prog[50]? = some (.br (.eq (.var "id") (.sym "INIT_PID" 1)) 53) := by rw [prog_eq]; rfl
@[simp] theorem at_51 : prog[51]? = some (.store (Ref.scalar "initp") (.var "p")) := by rw [prog_eq]; rfl
@[simp] theorem at_52 : prog[52]? = some (.jmp 53) := by rw [prog_eq]; rfl
@[simp] theorem at_53 : prog[53]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_54 : prog[54]? = some (.assign "np" (.sym "NULL" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_55 : prog[55]? = some (.assign "tj" (.var "nth")) := by rw [prog_eq]; rfl
@[simp] theorem at_56 : prog[56]? = some (.assign "l" (.sym "&proc_lock" 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_57 : prog[57]? = some (.assign "me" .cpu) := by rw [prog_eq]; rfl
@[simp] theorem at_58 : prog[58]? = some (.load "self" (Ref.at "current" (.var "me"))) := by rw [prog_eq]; rfl
@[simp] theorem at_59 : prog[59]? = some (.br .tt 65) := by rw [prog_eq]; rfl
@[simp] theorem at_60 : prog[60]? = some (.cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self")) := by rw [prog_eq]; rfl
@[simp] theorem at_61 : prog[61]? = some (.br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 64) := by rw [prog_eq]; rfl
@[simp] theorem at_62 : prog[62]? = some (.jmp 65) := by rw [prog_eq]; rfl
@[simp] theorem at_63 : prog[63]? = some (.jmp 64) := by rw [prog_eq]; rfl
@[simp] theorem at_64 : prog[64]? = some (.jmp 59) := by rw [prog_eq]; rfl
@[simp] theorem at_65 : prog[65]? = some (.xchg "_" (Ref.at "tgrp" (.var "tj")) (.var "p")) := by rw [prog_eq]; rfl
@[simp] theorem at_66 : prog[66]? = some (.xchg "_" (Ref.at "trun" (.var "tj")) (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_67 : prog[67]? = some (.load "tf" (Ref.at "thr" (.var "p"))) := by rw [prog_eq]; rfl
@[simp] theorem at_68 : prog[68]? = some (.store (Ref.at "gnext" (.var "tj")) (.var "tf")) := by rw [prog_eq]; rfl
@[simp] theorem at_69 : prog[69]? = some (.store (Ref.at "thr" (.var "p")) (.var "tj")) := by rw [prog_eq]; rfl
@[simp] theorem at_70 : prog[70]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_71 : prog[71]? = some (.assign "nth" (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_72 : prog[72]? = some (.jmp 75) := by rw [prog_eq]; rfl
@[simp] theorem at_73 : prog[73]? = some (.xchg "_" (Ref.at "tused" (.var "nth")) (.lit 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_74 : prog[74]? = some (.assign "nth" (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_75 : prog[75]? = some (.jmp 76) := by rw [prog_eq]; rfl
@[simp] theorem at_76 : prog[76]? = some (.jmp 84) := by rw [prog_eq]; rfl
@[simp] theorem at_77 : prog[77]? = some (.choose "a" (.lit 4)) := by rw [prog_eq]; rfl
@[simp] theorem at_78 : prog[78]? = some (.assign "a" (.add (.var "a") (.lit 1))) := by rw [prog_eq]; rfl
@[simp] theorem at_79 : prog[79]? = some (.cas "old" (Ref.at "trun" (.var "a")) (.lit 1) (.lit 2)) := by rw [prog_eq]; rfl
@[simp] theorem at_80 : prog[80]? = some (.br (.eq (.var "old") (.lit 1)) 84) := by rw [prog_eq]; rfl
@[simp] theorem at_81 : prog[81]? = some (.load "grp" (Ref.at "tgrp" (.var "a"))) := by rw [prog_eq]; rfl
@[simp] theorem at_82 : prog[82]? = some (.assign "th" (.var "a")) := by rw [prog_eq]; rfl
@[simp] theorem at_83 : prog[83]? = some (.jmp 84) := by rw [prog_eq]; rfl
@[simp] theorem at_84 : prog[84]? = some (.jmp 376) := by rw [prog_eq]; rfl
@[simp] theorem at_85 : prog[85]? = some (.br (.eq (.var "op") (.lit 0)) 156) := by rw [prog_eq]; rfl
@[simp] theorem at_86 : prog[86]? = some (.assign "parent" (.var "grp")) := by rw [prog_eq]; rfl
@[simp] theorem at_87 : prog[87]? = some (.choose "nth" (.lit 4)) := by rw [prog_eq]; rfl
@[simp] theorem at_88 : prog[88]? = some (.assign "nth" (.add (.var "nth") (.lit 1))) := by rw [prog_eq]; rfl
@[simp] theorem at_89 : prog[89]? = some (.cas "old" (Ref.at "tused" (.var "nth")) (.lit 0) (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_90 : prog[90]? = some (.br (.ne (.var "old") (.lit 0)) 93) := by rw [prog_eq]; rfl
@[simp] theorem at_91 : prog[91]? = some (.assign "nth" (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_92 : prog[92]? = some (.jmp 93) := by rw [prog_eq]; rfl
@[simp] theorem at_93 : prog[93]? = some (.br (.ne (.var "nth") (.sym "THREAD_NONE" 0)) 155) := by rw [prog_eq]; rfl
@[simp] theorem at_94 : prog[94]? = some (.choose "np" (.lit 4)) := by rw [prog_eq]; rfl
@[simp] theorem at_95 : prog[95]? = some (.assign "np" (.add (.var "np") (.lit 1))) := by rw [prog_eq]; rfl
@[simp] theorem at_96 : prog[96]? = some (.cas "old" (Ref.at "used" (.var "np")) (.lit 0) (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_97 : prog[97]? = some (.br (.ne (.var "old") (.lit 0)) 100) := by rw [prog_eq]; rfl
@[simp] theorem at_98 : prog[98]? = some (.assign "np" (.sym "NULL" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_99 : prog[99]? = some (.jmp 100) := by rw [prog_eq]; rfl
@[simp] theorem at_100 : prog[100]? = some (.br (.ne (.var "np") (.sym "NULL" 0)) 152) := by rw [prog_eq]; rfl
@[simp] theorem at_101 : prog[101]? = some (.assign "p" (.var "np")) := by rw [prog_eq]; rfl
@[simp] theorem at_102 : prog[102]? = some (.assign "l" (.sym "&proc_lock" 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_103 : prog[103]? = some (.assign "me" .cpu) := by rw [prog_eq]; rfl
@[simp] theorem at_104 : prog[104]? = some (.load "self" (Ref.at "current" (.var "me"))) := by rw [prog_eq]; rfl
@[simp] theorem at_105 : prog[105]? = some (.br .tt 111) := by rw [prog_eq]; rfl
@[simp] theorem at_106 : prog[106]? = some (.cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self")) := by rw [prog_eq]; rfl
@[simp] theorem at_107 : prog[107]? = some (.br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 110) := by rw [prog_eq]; rfl
@[simp] theorem at_108 : prog[108]? = some (.jmp 111) := by rw [prog_eq]; rfl
@[simp] theorem at_109 : prog[109]? = some (.jmp 110) := by rw [prog_eq]; rfl
@[simp] theorem at_110 : prog[110]? = some (.jmp 105) := by rw [prog_eq]; rfl
@[simp] theorem at_111 : prog[111]? = some (.load "id" (Ref.scalar "npid")) := by rw [prog_eq]; rfl
@[simp] theorem at_112 : prog[112]? = some (.assign "id" (.add (.var "id") (.lit 1))) := by rw [prog_eq]; rfl
@[simp] theorem at_113 : prog[113]? = some (.store (Ref.scalar "npid") (.var "id")) := by rw [prog_eq]; rfl
@[simp] theorem at_114 : prog[114]? = some (.store (Ref.at "pid" (.var "p")) (.var "id")) := by rw [prog_eq]; rfl
@[simp] theorem at_115 : prog[115]? = some (.load "h" (Ref.scalar "all")) := by rw [prog_eq]; rfl
@[simp] theorem at_116 : prog[116]? = some (.store (Ref.at "nall" (.var "p")) (.var "h")) := by rw [prog_eq]; rfl
@[simp] theorem at_117 : prog[117]? = some (.store (Ref.scalar "all") (.var "p")) := by rw [prog_eq]; rfl
@[simp] theorem at_118 : prog[118]? = some (.store (Ref.at "st" (.var "p")) (.sym "PROC_LIVE" 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_119 : prog[119]? = some (.store (Ref.at "nthr" (.var "p")) (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_120 : prog[120]? = some (.store (Ref.at "thr" (.var "p")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_121 : prog[121]? = some (.store (Ref.at "kids" (.var "p")) (.sym "NULL" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_122 : prog[122]? = some (.store (Ref.at "par" (.var "p")) (.var "parent")) := by rw [prog_eq]; rfl
@[simp] theorem at_123 : prog[123]? = some (.br (.ne (.var "parent") (.sym "NULL" 0)) 128) := by rw [prog_eq]; rfl
@[simp] theorem at_124 : prog[124]? = some (.load "h" (Ref.at "kids" (.var "parent"))) := by rw [prog_eq]; rfl
@[simp] theorem at_125 : prog[125]? = some (.store (Ref.at "sib" (.var "p")) (.var "h")) := by rw [prog_eq]; rfl
@[simp] theorem at_126 : prog[126]? = some (.store (Ref.at "kids" (.var "parent")) (.var "p")) := by rw [prog_eq]; rfl
@[simp] theorem at_127 : prog[127]? = some (.jmp 129) := by rw [prog_eq]; rfl
@[simp] theorem at_128 : prog[128]? = some (.store (Ref.at "sib" (.var "p")) (.sym "NULL" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_129 : prog[129]? = some (.br (.eq (.var "id") (.sym "INIT_PID" 1)) 132) := by rw [prog_eq]; rfl
@[simp] theorem at_130 : prog[130]? = some (.store (Ref.scalar "initp") (.var "p")) := by rw [prog_eq]; rfl
@[simp] theorem at_131 : prog[131]? = some (.jmp 132) := by rw [prog_eq]; rfl
@[simp] theorem at_132 : prog[132]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_133 : prog[133]? = some (.assign "np" (.sym "NULL" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_134 : prog[134]? = some (.assign "tj" (.var "nth")) := by rw [prog_eq]; rfl
@[simp] theorem at_135 : prog[135]? = some (.assign "l" (.sym "&proc_lock" 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_136 : prog[136]? = some (.assign "me" .cpu) := by rw [prog_eq]; rfl
@[simp] theorem at_137 : prog[137]? = some (.load "self" (Ref.at "current" (.var "me"))) := by rw [prog_eq]; rfl
@[simp] theorem at_138 : prog[138]? = some (.br .tt 144) := by rw [prog_eq]; rfl
@[simp] theorem at_139 : prog[139]? = some (.cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self")) := by rw [prog_eq]; rfl
@[simp] theorem at_140 : prog[140]? = some (.br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 143) := by rw [prog_eq]; rfl
@[simp] theorem at_141 : prog[141]? = some (.jmp 144) := by rw [prog_eq]; rfl
@[simp] theorem at_142 : prog[142]? = some (.jmp 143) := by rw [prog_eq]; rfl
@[simp] theorem at_143 : prog[143]? = some (.jmp 138) := by rw [prog_eq]; rfl
@[simp] theorem at_144 : prog[144]? = some (.xchg "_" (Ref.at "tgrp" (.var "tj")) (.var "p")) := by rw [prog_eq]; rfl
@[simp] theorem at_145 : prog[145]? = some (.xchg "_" (Ref.at "trun" (.var "tj")) (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_146 : prog[146]? = some (.load "tf" (Ref.at "thr" (.var "p"))) := by rw [prog_eq]; rfl
@[simp] theorem at_147 : prog[147]? = some (.store (Ref.at "gnext" (.var "tj")) (.var "tf")) := by rw [prog_eq]; rfl
@[simp] theorem at_148 : prog[148]? = some (.store (Ref.at "thr" (.var "p")) (.var "tj")) := by rw [prog_eq]; rfl
@[simp] theorem at_149 : prog[149]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_150 : prog[150]? = some (.assign "nth" (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_151 : prog[151]? = some (.jmp 154) := by rw [prog_eq]; rfl
@[simp] theorem at_152 : prog[152]? = some (.xchg "_" (Ref.at "tused" (.var "nth")) (.lit 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_153 : prog[153]? = some (.assign "nth" (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_154 : prog[154]? = some (.jmp 155) := by rw [prog_eq]; rfl
@[simp] theorem at_155 : prog[155]? = some (.jmp 376) := by rw [prog_eq]; rfl
@[simp] theorem at_156 : prog[156]? = some (.br (.eq (.var "op") (.lit 1)) 199) := by rw [prog_eq]; rfl
@[simp] theorem at_157 : prog[157]? = some (.choose "nth" (.lit 4)) := by rw [prog_eq]; rfl
@[simp] theorem at_158 : prog[158]? = some (.assign "nth" (.add (.var "nth") (.lit 1))) := by rw [prog_eq]; rfl
@[simp] theorem at_159 : prog[159]? = some (.cas "old" (Ref.at "tused" (.var "nth")) (.lit 0) (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_160 : prog[160]? = some (.br (.ne (.var "old") (.lit 0)) 163) := by rw [prog_eq]; rfl
@[simp] theorem at_161 : prog[161]? = some (.assign "nth" (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_162 : prog[162]? = some (.jmp 163) := by rw [prog_eq]; rfl
@[simp] theorem at_163 : prog[163]? = some (.br (.ne (.var "nth") (.sym "THREAD_NONE" 0)) 198) := by rw [prog_eq]; rfl
@[simp] theorem at_164 : prog[164]? = some (.assign "p" (.var "grp")) := by rw [prog_eq]; rfl
@[simp] theorem at_165 : prog[165]? = some (.assign "l" (.sym "&proc_lock" 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_166 : prog[166]? = some (.assign "me" .cpu) := by rw [prog_eq]; rfl
@[simp] theorem at_167 : prog[167]? = some (.load "self" (Ref.at "current" (.var "me"))) := by rw [prog_eq]; rfl
@[simp] theorem at_168 : prog[168]? = some (.br .tt 174) := by rw [prog_eq]; rfl
@[simp] theorem at_169 : prog[169]? = some (.cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self")) := by rw [prog_eq]; rfl
@[simp] theorem at_170 : prog[170]? = some (.br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 173) := by rw [prog_eq]; rfl
@[simp] theorem at_171 : prog[171]? = some (.jmp 174) := by rw [prog_eq]; rfl
@[simp] theorem at_172 : prog[172]? = some (.jmp 173) := by rw [prog_eq]; rfl
@[simp] theorem at_173 : prog[173]? = some (.jmp 168) := by rw [prog_eq]; rfl
@[simp] theorem at_174 : prog[174]? = some (.load "nt" (Ref.at "nthr" (.var "p"))) := by rw [prog_eq]; rfl
@[simp] theorem at_175 : prog[175]? = some (.store (Ref.at "nthr" (.var "p")) (.add (.var "nt") (.lit 1))) := by rw [prog_eq]; rfl
@[simp] theorem at_176 : prog[176]? = some (.load "id" (Ref.scalar "npid")) := by rw [prog_eq]; rfl
@[simp] theorem at_177 : prog[177]? = some (.assign "id" (.add (.var "id") (.lit 1))) := by rw [prog_eq]; rfl
@[simp] theorem at_178 : prog[178]? = some (.store (Ref.scalar "npid") (.var "id")) := by rw [prog_eq]; rfl
@[simp] theorem at_179 : prog[179]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_180 : prog[180]? = some (.assign "tj" (.var "nth")) := by rw [prog_eq]; rfl
@[simp] theorem at_181 : prog[181]? = some (.assign "l" (.sym "&proc_lock" 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_182 : prog[182]? = some (.assign "me" .cpu) := by rw [prog_eq]; rfl
@[simp] theorem at_183 : prog[183]? = some (.load "self" (Ref.at "current" (.var "me"))) := by rw [prog_eq]; rfl
@[simp] theorem at_184 : prog[184]? = some (.br .tt 190) := by rw [prog_eq]; rfl
@[simp] theorem at_185 : prog[185]? = some (.cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self")) := by rw [prog_eq]; rfl
@[simp] theorem at_186 : prog[186]? = some (.br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 189) := by rw [prog_eq]; rfl
@[simp] theorem at_187 : prog[187]? = some (.jmp 190) := by rw [prog_eq]; rfl
@[simp] theorem at_188 : prog[188]? = some (.jmp 189) := by rw [prog_eq]; rfl
@[simp] theorem at_189 : prog[189]? = some (.jmp 184) := by rw [prog_eq]; rfl
@[simp] theorem at_190 : prog[190]? = some (.xchg "_" (Ref.at "tgrp" (.var "tj")) (.var "p")) := by rw [prog_eq]; rfl
@[simp] theorem at_191 : prog[191]? = some (.xchg "_" (Ref.at "trun" (.var "tj")) (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_192 : prog[192]? = some (.load "tf" (Ref.at "thr" (.var "p"))) := by rw [prog_eq]; rfl
@[simp] theorem at_193 : prog[193]? = some (.store (Ref.at "gnext" (.var "tj")) (.var "tf")) := by rw [prog_eq]; rfl
@[simp] theorem at_194 : prog[194]? = some (.store (Ref.at "thr" (.var "p")) (.var "tj")) := by rw [prog_eq]; rfl
@[simp] theorem at_195 : prog[195]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_196 : prog[196]? = some (.assign "nth" (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_197 : prog[197]? = some (.jmp 198) := by rw [prog_eq]; rfl
@[simp] theorem at_198 : prog[198]? = some (.jmp 376) := by rw [prog_eq]; rfl
@[simp] theorem at_199 : prog[199]? = some (.br (.eq (.var "op") (.lit 2)) 297) := by rw [prog_eq]; rfl
@[simp] theorem at_200 : prog[200]? = some (.assign "p" (.var "grp")) := by rw [prog_eq]; rfl
@[simp] theorem at_201 : prog[201]? = some (.assign "parent" (.var "grp")) := by rw [prog_eq]; rfl
@[simp] theorem at_202 : prog[202]? = some (.assign "tj" (.var "th")) := by rw [prog_eq]; rfl
@[simp] theorem at_203 : prog[203]? = some (.assign "l" (.sym "&proc_lock" 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_204 : prog[204]? = some (.assign "me" .cpu) := by rw [prog_eq]; rfl
@[simp] theorem at_205 : prog[205]? = some (.load "self" (Ref.at "current" (.var "me"))) := by rw [prog_eq]; rfl
@[simp] theorem at_206 : prog[206]? = some (.br .tt 212) := by rw [prog_eq]; rfl
@[simp] theorem at_207 : prog[207]? = some (.cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self")) := by rw [prog_eq]; rfl
@[simp] theorem at_208 : prog[208]? = some (.br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 211) := by rw [prog_eq]; rfl
@[simp] theorem at_209 : prog[209]? = some (.jmp 212) := by rw [prog_eq]; rfl
@[simp] theorem at_210 : prog[210]? = some (.jmp 211) := by rw [prog_eq]; rfl
@[simp] theorem at_211 : prog[211]? = some (.jmp 206) := by rw [prog_eq]; rfl
@[simp] theorem at_212 : prog[212]? = some (.load "nt" (Ref.at "nthr" (.var "p"))) := by rw [prog_eq]; rfl
@[simp] theorem at_213 : prog[213]? = some (.assign "nt" (.sub (.var "nt") (.lit 1))) := by rw [prog_eq]; rfl
@[simp] theorem at_214 : prog[214]? = some (.store (Ref.at "nthr" (.var "p")) (.var "nt")) := by rw [prog_eq]; rfl
@[simp] theorem at_215 : prog[215]? = some (.load "tn" (Ref.at "gnext" (.var "tj"))) := by rw [prog_eq]; rfl
@[simp] theorem at_216 : prog[216]? = some (.assign "tprev" (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_217 : prog[217]? = some (.load "tq" (Ref.at "thr" (.var "p"))) := by rw [prog_eq]; rfl
@[simp] theorem at_218 : prog[218]? = some (.br (.and (.ne (.var "tq") (.sym "THREAD_NONE" 0)) (.ne (.var "tq") (.var "tj"))) 222) := by rw [prog_eq]; rfl
@[simp] theorem at_219 : prog[219]? = some (.assign "tprev" (.var "tq")) := by rw [prog_eq]; rfl
@[simp] theorem at_220 : prog[220]? = some (.load "tq" (Ref.at "gnext" (.var "tq"))) := by rw [prog_eq]; rfl
@[simp] theorem at_221 : prog[221]? = some (.jmp 218) := by rw [prog_eq]; rfl
@[simp] theorem at_222 : prog[222]? = some (.br (.eq (.var "tq") (.sym "THREAD_NONE" 0)) 225) := by rw [prog_eq]; rfl
@[simp] theorem at_223 : prog[223]? = some (.prim "proc_tree_bad_thread") := by rw [prog_eq]; rfl
@[simp] theorem at_224 : prog[224]? = some (.jmp 229) := by rw [prog_eq]; rfl
@[simp] theorem at_225 : prog[225]? = some (.br (.eq (.var "tprev") (.sym "THREAD_NONE" 0)) 228) := by rw [prog_eq]; rfl
@[simp] theorem at_226 : prog[226]? = some (.store (Ref.at "thr" (.var "p")) (.var "tn")) := by rw [prog_eq]; rfl
@[simp] theorem at_227 : prog[227]? = some (.jmp 229) := by rw [prog_eq]; rfl
@[simp] theorem at_228 : prog[228]? = some (.store (Ref.at "gnext" (.var "tprev")) (.var "tn")) := by rw [prog_eq]; rfl
@[simp] theorem at_229 : prog[229]? = some (.store (Ref.at "gnext" (.var "tj")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_230 : prog[230]? = some (.br (.eq (.var "nt") (.lit 0)) 288) := by rw [prog_eq]; rfl
@[simp] theorem at_231 : prog[231]? = some (.store (Ref.at "st" (.var "p")) (.sym "PROC_ZOMBIE" 2)) := by rw [prog_eq]; rfl
@[simp] theorem at_232 : prog[232]? = some (.load "ip" (Ref.scalar "initp")) := by rw [prog_eq]; rfl
@[simp] theorem at_233 : prog[233]? = some (.load "c" (Ref.at "kids" (.var "p"))) := by rw [prog_eq]; rfl
@[simp] theorem at_234 : prog[234]? = some (.store (Ref.at "kids" (.var "p")) (.sym "NULL" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_235 : prog[235]? = some (.br (.ne (.var "c") (.sym "NULL" 0)) 266) := by rw [prog_eq]; rfl
@[simp] theorem at_236 : prog[236]? = some (.load "nx" (Ref.at "sib" (.var "c"))) := by rw [prog_eq]; rfl
@[simp] theorem at_237 : prog[237]? = some (.br (.and (.ne (.var "ip") (.sym "NULL" 0)) (.ne (.var "ip") (.var "p"))) 244) := by rw [prog_eq]; rfl
@[simp] theorem at_238 : prog[238]? = some (.store (Ref.at "par" (.var "c")) (.var "ip")) := by rw [prog_eq]; rfl
@[simp] theorem at_239 : prog[239]? = some (.load "h" (Ref.at "kids" (.var "ip"))) := by rw [prog_eq]; rfl
@[simp] theorem at_240 : prog[240]? = some (.store (Ref.at "sib" (.var "c")) (.var "h")) := by rw [prog_eq]; rfl
@[simp] theorem at_241 : prog[241]? = some (.store (Ref.at "kids" (.var "ip")) (.var "c")) := by rw [prog_eq]; rfl
@[simp] theorem at_242 : prog[242]? = some (.prim "proc_tree_orphaned") := by rw [prog_eq]; rfl
@[simp] theorem at_243 : prog[243]? = some (.jmp 264) := by rw [prog_eq]; rfl
@[simp] theorem at_244 : prog[244]? = some (.store (Ref.at "par" (.var "c")) (.sym "NULL" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_245 : prog[245]? = some (.load "cs" (Ref.at "st" (.var "c"))) := by rw [prog_eq]; rfl
@[simp] theorem at_246 : prog[246]? = some (.br (.eq (.var "cs") (.sym "PROC_ZOMBIE" 2)) 264) := by rw [prog_eq]; rfl
@[simp] theorem at_247 : prog[247]? = some (.assign "z" (.var "c")) := by rw [prog_eq]; rfl
@[simp] theorem at_248 : prog[248]? = some (.load "zn" (Ref.at "nall" (.var "z"))) := by rw [prog_eq]; rfl
@[simp] theorem at_249 : prog[249]? = some (.assign "prev" (.sym "NULL" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_250 : prog[250]? = some (.load "q" (Ref.scalar "all")) := by rw [prog_eq]; rfl
@[simp] theorem at_251 : prog[251]? = some (.br (.and (.ne (.var "q") (.sym "NULL" 0)) (.ne (.var "q") (.var "z"))) 255) := by rw [prog_eq]; rfl
@[simp] theorem at_252 : prog[252]? = some (.assign "prev" (.var "q")) := by rw [prog_eq]; rfl
@[simp] theorem at_253 : prog[253]? = some (.load "q" (Ref.at "nall" (.var "q"))) := by rw [prog_eq]; rfl
@[simp] theorem at_254 : prog[254]? = some (.jmp 251) := by rw [prog_eq]; rfl
@[simp] theorem at_255 : prog[255]? = some (.br (.eq (.var "q") (.sym "NULL" 0)) 258) := by rw [prog_eq]; rfl
@[simp] theorem at_256 : prog[256]? = some (.prim "proc_table_bad_remove") := by rw [prog_eq]; rfl
@[simp] theorem at_257 : prog[257]? = some (.jmp 262) := by rw [prog_eq]; rfl
@[simp] theorem at_258 : prog[258]? = some (.br (.eq (.var "prev") (.sym "NULL" 0)) 261) := by rw [prog_eq]; rfl
@[simp] theorem at_259 : prog[259]? = some (.store (Ref.scalar "all") (.var "zn")) := by rw [prog_eq]; rfl
@[simp] theorem at_260 : prog[260]? = some (.jmp 262) := by rw [prog_eq]; rfl
@[simp] theorem at_261 : prog[261]? = some (.store (Ref.at "nall" (.var "prev")) (.var "zn")) := by rw [prog_eq]; rfl
@[simp] theorem at_262 : prog[262]? = some (.xchg "_" (Ref.at "used" (.var "c")) (.lit 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_263 : prog[263]? = some (.jmp 264) := by rw [prog_eq]; rfl
@[simp] theorem at_264 : prog[264]? = some (.assign "c" (.var "nx")) := by rw [prog_eq]; rfl
@[simp] theorem at_265 : prog[265]? = some (.jmp 235) := by rw [prog_eq]; rfl
@[simp] theorem at_266 : prog[266]? = some (.load "parent" (Ref.at "par" (.var "p"))) := by rw [prog_eq]; rfl
@[simp] theorem at_267 : prog[267]? = some (.br (.eq (.var "ip") (.var "p")) 270) := by rw [prog_eq]; rfl
@[simp] theorem at_268 : prog[268]? = some (.store (Ref.scalar "initp") (.sym "NULL" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_269 : prog[269]? = some (.jmp 270) := by rw [prog_eq]; rfl
@[simp] theorem at_270 : prog[270]? = some (.br (.eq (.var "parent") (.sym "NULL" 0)) 287) := by rw [prog_eq]; rfl
@[simp] theorem at_271 : prog[271]? = some (.assign "z" (.var "p")) := by rw [prog_eq]; rfl
@[simp] theorem at_272 : prog[272]? = some (.load "zn" (Ref.at "nall" (.var "z"))) := by rw [prog_eq]; rfl
@[simp] theorem at_273 : prog[273]? = some (.assign "prev" (.sym "NULL" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_274 : prog[274]? = some (.load "q" (Ref.scalar "all")) := by rw [prog_eq]; rfl
@[simp] theorem at_275 : prog[275]? = some (.br (.and (.ne (.var "q") (.sym "NULL" 0)) (.ne (.var "q") (.var "z"))) 279) := by rw [prog_eq]; rfl
@[simp] theorem at_276 : prog[276]? = some (.assign "prev" (.var "q")) := by rw [prog_eq]; rfl
@[simp] theorem at_277 : prog[277]? = some (.load "q" (Ref.at "nall" (.var "q"))) := by rw [prog_eq]; rfl
@[simp] theorem at_278 : prog[278]? = some (.jmp 275) := by rw [prog_eq]; rfl
@[simp] theorem at_279 : prog[279]? = some (.br (.eq (.var "q") (.sym "NULL" 0)) 282) := by rw [prog_eq]; rfl
@[simp] theorem at_280 : prog[280]? = some (.prim "proc_table_bad_remove") := by rw [prog_eq]; rfl
@[simp] theorem at_281 : prog[281]? = some (.jmp 286) := by rw [prog_eq]; rfl
@[simp] theorem at_282 : prog[282]? = some (.br (.eq (.var "prev") (.sym "NULL" 0)) 285) := by rw [prog_eq]; rfl
@[simp] theorem at_283 : prog[283]? = some (.store (Ref.scalar "all") (.var "zn")) := by rw [prog_eq]; rfl
@[simp] theorem at_284 : prog[284]? = some (.jmp 286) := by rw [prog_eq]; rfl
@[simp] theorem at_285 : prog[285]? = some (.store (Ref.at "nall" (.var "prev")) (.var "zn")) := by rw [prog_eq]; rfl
@[simp] theorem at_286 : prog[286]? = some (.jmp 287) := by rw [prog_eq]; rfl
@[simp] theorem at_287 : prog[287]? = some (.jmp 288) := by rw [prog_eq]; rfl
@[simp] theorem at_288 : prog[288]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_289 : prog[289]? = some (.xchg "_" (Ref.at "trun" (.var "th")) (.lit 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_290 : prog[290]? = some (.xchg "_" (Ref.at "tused" (.var "th")) (.lit 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_291 : prog[291]? = some (.br (.eq (.var "parent") (.sym "NULL" 0)) 294) := by rw [prog_eq]; rfl
@[simp] theorem at_292 : prog[292]? = some (.xchg "_" (Ref.at "used" (.var "p")) (.lit 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_293 : prog[293]? = some (.jmp 294) := by rw [prog_eq]; rfl
@[simp] theorem at_294 : prog[294]? = some (.assign "grp" (.sym "NULL" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_295 : prog[295]? = some (.assign "th" (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_296 : prog[296]? = some (.jmp 376) := by rw [prog_eq]; rfl
@[simp] theorem at_297 : prog[297]? = some (.br (.eq (.var "op") (.lit 3)) 355) := by rw [prog_eq]; rfl
@[simp] theorem at_298 : prog[298]? = some (.assign "p" (.var "grp")) := by rw [prog_eq]; rfl
@[simp] theorem at_299 : prog[299]? = some (.choose "w" (.lit 5)) := by rw [prog_eq]; rfl
@[simp] theorem at_300 : prog[300]? = some (.assign "l" (.sym "&proc_lock" 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_301 : prog[301]? = some (.assign "me" .cpu) := by rw [prog_eq]; rfl
@[simp] theorem at_302 : prog[302]? = some (.load "self" (Ref.at "current" (.var "me"))) := by rw [prog_eq]; rfl
@[simp] theorem at_303 : prog[303]? = some (.br .tt 309) := by rw [prog_eq]; rfl
@[simp] theorem at_304 : prog[304]? = some (.cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self")) := by rw [prog_eq]; rfl
@[simp] theorem at_305 : prog[305]? = some (.br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 308) := by rw [prog_eq]; rfl
@[simp] theorem at_306 : prog[306]? = some (.jmp 309) := by rw [prog_eq]; rfl
@[simp] theorem at_307 : prog[307]? = some (.jmp 308) := by rw [prog_eq]; rfl
@[simp] theorem at_308 : prog[308]? = some (.jmp 303) := by rw [prog_eq]; rfl
@[simp] theorem at_309 : prog[309]? = some (.assign "z" (.sym "NULL" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_310 : prog[310]? = some (.load "c" (Ref.at "kids" (.var "p"))) := by rw [prog_eq]; rfl
@[simp] theorem at_311 : prog[311]? = some (.br (.ne (.var "c") (.sym "NULL" 0)) 319) := by rw [prog_eq]; rfl
@[simp] theorem at_312 : prog[312]? = some (.load "cs" (Ref.at "st" (.var "c"))) := by rw [prog_eq]; rfl
@[simp] theorem at_313 : prog[313]? = some (.br (.and (.eq (.var "cs") (.sym "PROC_ZOMBIE" 2)) (.or (.eq (.var "w") (.sym "NULL" 0)) (.eq (.var "c") (.var "w")))) 317) := by rw [prog_eq]; rfl
@[simp] theorem at_314 : prog[314]? = some (.assign "z" (.var "c")) := by rw [prog_eq]; rfl
@[simp] theorem at_315 : prog[315]? = some (.assign "c" (.sym "NULL" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_316 : prog[316]? = some (.jmp 318) := by rw [prog_eq]; rfl
@[simp] theorem at_317 : prog[317]? = some (.load "c" (Ref.at "sib" (.var "c"))) := by rw [prog_eq]; rfl
@[simp] theorem at_318 : prog[318]? = some (.jmp 311) := by rw [prog_eq]; rfl
@[simp] theorem at_319 : prog[319]? = some (.br (.ne (.var "z") (.sym "NULL" 0)) 349) := by rw [prog_eq]; rfl
@[simp] theorem at_320 : prog[320]? = some (.load "zn" (Ref.at "sib" (.var "z"))) := by rw [prog_eq]; rfl
@[simp] theorem at_321 : prog[321]? = some (.assign "prev" (.sym "NULL" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_322 : prog[322]? = some (.load "q" (Ref.at "kids" (.var "p"))) := by rw [prog_eq]; rfl
@[simp] theorem at_323 : prog[323]? = some (.br (.and (.ne (.var "q") (.sym "NULL" 0)) (.ne (.var "q") (.var "z"))) 327) := by rw [prog_eq]; rfl
@[simp] theorem at_324 : prog[324]? = some (.assign "prev" (.var "q")) := by rw [prog_eq]; rfl
@[simp] theorem at_325 : prog[325]? = some (.load "q" (Ref.at "sib" (.var "q"))) := by rw [prog_eq]; rfl
@[simp] theorem at_326 : prog[326]? = some (.jmp 323) := by rw [prog_eq]; rfl
@[simp] theorem at_327 : prog[327]? = some (.br (.eq (.var "q") (.sym "NULL" 0)) 330) := by rw [prog_eq]; rfl
@[simp] theorem at_328 : prog[328]? = some (.prim "proc_tree_bad_child") := by rw [prog_eq]; rfl
@[simp] theorem at_329 : prog[329]? = some (.jmp 334) := by rw [prog_eq]; rfl
@[simp] theorem at_330 : prog[330]? = some (.br (.eq (.var "prev") (.sym "NULL" 0)) 333) := by rw [prog_eq]; rfl
@[simp] theorem at_331 : prog[331]? = some (.store (Ref.at "kids" (.var "p")) (.var "zn")) := by rw [prog_eq]; rfl
@[simp] theorem at_332 : prog[332]? = some (.jmp 334) := by rw [prog_eq]; rfl
@[simp] theorem at_333 : prog[333]? = some (.store (Ref.at "sib" (.var "prev")) (.var "zn")) := by rw [prog_eq]; rfl
@[simp] theorem at_334 : prog[334]? = some (.load "zn" (Ref.at "nall" (.var "z"))) := by rw [prog_eq]; rfl
@[simp] theorem at_335 : prog[335]? = some (.assign "prev" (.sym "NULL" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_336 : prog[336]? = some (.load "q" (Ref.scalar "all")) := by rw [prog_eq]; rfl
@[simp] theorem at_337 : prog[337]? = some (.br (.and (.ne (.var "q") (.sym "NULL" 0)) (.ne (.var "q") (.var "z"))) 341) := by rw [prog_eq]; rfl
@[simp] theorem at_338 : prog[338]? = some (.assign "prev" (.var "q")) := by rw [prog_eq]; rfl
@[simp] theorem at_339 : prog[339]? = some (.load "q" (Ref.at "nall" (.var "q"))) := by rw [prog_eq]; rfl
@[simp] theorem at_340 : prog[340]? = some (.jmp 337) := by rw [prog_eq]; rfl
@[simp] theorem at_341 : prog[341]? = some (.br (.eq (.var "q") (.sym "NULL" 0)) 344) := by rw [prog_eq]; rfl
@[simp] theorem at_342 : prog[342]? = some (.prim "proc_table_bad_remove") := by rw [prog_eq]; rfl
@[simp] theorem at_343 : prog[343]? = some (.jmp 348) := by rw [prog_eq]; rfl
@[simp] theorem at_344 : prog[344]? = some (.br (.eq (.var "prev") (.sym "NULL" 0)) 347) := by rw [prog_eq]; rfl
@[simp] theorem at_345 : prog[345]? = some (.store (Ref.scalar "all") (.var "zn")) := by rw [prog_eq]; rfl
@[simp] theorem at_346 : prog[346]? = some (.jmp 348) := by rw [prog_eq]; rfl
@[simp] theorem at_347 : prog[347]? = some (.store (Ref.at "nall" (.var "prev")) (.var "zn")) := by rw [prog_eq]; rfl
@[simp] theorem at_348 : prog[348]? = some (.jmp 349) := by rw [prog_eq]; rfl
@[simp] theorem at_349 : prog[349]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_350 : prog[350]? = some (.br (.ne (.var "z") (.sym "NULL" 0)) 354) := by rw [prog_eq]; rfl
@[simp] theorem at_351 : prog[351]? = some (.xchg "_" (Ref.at "used" (.var "z")) (.lit 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_352 : prog[352]? = some (.assign "z" (.sym "NULL" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_353 : prog[353]? = some (.jmp 354) := by rw [prog_eq]; rfl
@[simp] theorem at_354 : prog[354]? = some (.jmp 376) := by rw [prog_eq]; rfl
@[simp] theorem at_355 : prog[355]? = some (.choose "want" (.add (.var "wb") (.lit 2))) := by rw [prog_eq]; rfl
@[simp] theorem at_356 : prog[356]? = some (.assign "l" (.sym "&proc_lock" 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_357 : prog[357]? = some (.assign "me" .cpu) := by rw [prog_eq]; rfl
@[simp] theorem at_358 : prog[358]? = some (.load "self" (Ref.at "current" (.var "me"))) := by rw [prog_eq]; rfl
@[simp] theorem at_359 : prog[359]? = some (.br .tt 365) := by rw [prog_eq]; rfl
@[simp] theorem at_360 : prog[360]? = some (.cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self")) := by rw [prog_eq]; rfl
@[simp] theorem at_361 : prog[361]? = some (.br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 364) := by rw [prog_eq]; rfl
@[simp] theorem at_362 : prog[362]? = some (.jmp 365) := by rw [prog_eq]; rfl
@[simp] theorem at_363 : prog[363]? = some (.jmp 364) := by rw [prog_eq]; rfl
@[simp] theorem at_364 : prog[364]? = some (.jmp 359) := by rw [prog_eq]; rfl
@[simp] theorem at_365 : prog[365]? = some (.load "wb" (Ref.scalar "npid")) := by rw [prog_eq]; rfl
@[simp] theorem at_366 : prog[366]? = some (.load "q" (Ref.scalar "all")) := by rw [prog_eq]; rfl
@[simp] theorem at_367 : prog[367]? = some (.br (.ne (.var "q") (.sym "NULL" 0)) 374) := by rw [prog_eq]; rfl
@[simp] theorem at_368 : prog[368]? = some (.load "qp" (Ref.at "pid" (.var "q"))) := by rw [prog_eq]; rfl
@[simp] theorem at_369 : prog[369]? = some (.br (.eq (.var "qp") (.var "want")) 372) := by rw [prog_eq]; rfl
@[simp] theorem at_370 : prog[370]? = some (.jmp 374) := by rw [prog_eq]; rfl
@[simp] theorem at_371 : prog[371]? = some (.jmp 372) := by rw [prog_eq]; rfl
@[simp] theorem at_372 : prog[372]? = some (.load "q" (Ref.at "nall" (.var "q"))) := by rw [prog_eq]; rfl
@[simp] theorem at_373 : prog[373]? = some (.jmp 367) := by rw [prog_eq]; rfl
@[simp] theorem at_374 : prog[374]? = some (.label "found") := by rw [prog_eq]; rfl
@[simp] theorem at_375 : prog[375]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_376 : prog[376]? = some (.jmp 2) := by rw [prog_eq]; rfl

end Proc.Tree
