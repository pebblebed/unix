-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.life2

/-!
# threads/life2_at.lean

threads/life2.lean's program by pc: one lemma per instruction, so a
step looks its instruction up without walking the 400-instruction
listing (generated from `progL`; threads/thread_alloc_inv.lean has
the same for its program), and the step of a CPU at a known pc as a
tactic (`sstep hp N`).
-/

set_option warningAsError true

namespace Threads.Life2
open Model

set_option maxRecDepth 100000

theorem at_0 : prog[0]? = some (.assign "me" .cpu) := by rw [prog_eq]; rfl
theorem at_1 : prog[1]? = some (.assign "self" (.add .cpu (.lit 1))) := by rw [prog_eq]; rfl
theorem at_2 : prog[2]? = some (.assign "fresh" (.lit 0)) := by rw [prog_eq]; rfl
theorem at_3 : prog[3]? = some (.store (Ref.at "state" (.var "self")) (.lit 1)) := by rw [prog_eq]; rfl
theorem at_4 : prog[4]? = some (.store (Ref.at "current" (.var "me")) (.var "self")) := by rw [prog_eq]; rfl
theorem at_5 : prog[5]? = some (.store (Ref.at "idle" (.var "me")) (.var "self")) := by rw [prog_eq]; rfl
theorem at_6 : prog[6]? = some (.br .tt 400) := by rw [prog_eq]; rfl
theorem at_7 : prog[7]? = some (.load "self" (Ref.at "current" .cpu)) := by rw [prog_eq]; rfl
theorem at_8 : prog[8]? = some (.assign "tg" (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
theorem at_9 : prog[9]? = some (.assign "hv" (.lit 0)) := by rw [prog_eq]; rfl
theorem at_10 : prog[10]? = some (.choose "xop" (.lit 2)) := by rw [prog_eq]; rfl
theorem at_11 : prog[11]? = some (.choose "xsq" (.lit 3)) := by rw [prog_eq]; rfl
theorem at_12 : prog[12]? = some (.load "sb" (Ref.at "start" (.var "self"))) := by rw [prog_eq]; rfl
theorem at_13 : prog[13]? = some (.br (.eq (.var "sb") (.lit 1)) 20) := by rw [prog_eq]; rfl
theorem at_14 : prog[14]? = some (.store (Ref.at "fcpu" (.var "self")) (.lit 0)) := by rw [prog_eq]; rfl
theorem at_15 : prog[15]? = some (.load "im" (Ref.at "sblk" (.var "self"))) := by rw [prog_eq]; rfl
theorem at_16 : prog[16]? = some (.store (Ref.at "area" (.var "self")) (.var "im")) := by rw [prog_eq]; rfl
theorem at_17 : prog[17]? = some (.store (Ref.at "val" (.var "self")) (.var "im")) := by rw [prog_eq]; rfl
theorem at_18 : prog[18]? = some (.store (Ref.at "start" (.var "self")) (.lit 0)) := by rw [prog_eq]; rfl
theorem at_19 : prog[19]? = some (.jmp 20) := by rw [prog_eq]; rfl
theorem at_20 : prog[20]? = some (.choose "role" (.lit 7)) := by rw [prog_eq]; rfl
theorem at_21 : prog[21]? = some (.br (.eq (.var "role") (.lit 1)) 68) := by rw [prog_eq]; rfl
theorem at_22 : prog[22]? = some (.xchg "rb" (Ref.scalar "reap_busy") (.lit 1)) := by rw [prog_eq]; rfl
theorem at_23 : prog[23]? = some (.assign "rmore" (.lit 1)) := by rw [prog_eq]; rfl
theorem at_24 : prog[24]? = some (.br (.ne (.var "rb") (.lit 0)) 27) := by rw [prog_eq]; rfl
theorem at_25 : prog[25]? = some (.jmp 67) := by rw [prog_eq]; rfl
theorem at_26 : prog[26]? = some (.jmp 27) := by rw [prog_eq]; rfl
theorem at_27 : prog[27]? = some (.load "rz" (Ref.scalar "reaping")) := by rw [prog_eq]; rfl
theorem at_28 : prog[28]? = some (.br (.eq (.var "rz") (.sym "THREAD_NONE" 0)) 32) := by rw [prog_eq]; rfl
theorem at_29 : prog[29]? = some (.xchg "rz" (Ref.scalar "zombies") (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
theorem at_30 : prog[30]? = some (.store (Ref.scalar "reaping") (.var "rz")) := by rw [prog_eq]; rfl
theorem at_31 : prog[31]? = some (.jmp 32) := by rw [prog_eq]; rfl
theorem at_32 : prog[32]? = some (.assign "rgo" (.lit 1)) := by rw [prog_eq]; rfl
theorem at_33 : prog[33]? = some (.br (.and (.eq (.var "rgo") (.lit 1)) (.ne (.var "rz") (.sym "THREAD_NONE" 0))) 62) := by rw [prog_eq]; rfl
theorem at_34 : prog[34]? = some (.load "rseen" (Ref.at "state" (.var "rz"))) := by rw [prog_eq]; rfl
theorem at_35 : prog[35]? = some (.br (.eq (.var "rseen") (.sym "THREAD_BLOCKED" 0)) 60) := by rw [prog_eq]; rfl
theorem at_36 : prog[36]? = some (.load "rn" (Ref.at "reap_next" (.var "rz"))) := by rw [prog_eq]; rfl
theorem at_37 : prog[37]? = some (.store (Ref.scalar "reaping") (.var "rn")) := by rw [prog_eq]; rfl
theorem at_38 : prog[38]? = some (.assign "ct" (.var "rz")) := by rw [prog_eq]; rfl
theorem at_39 : prog[39]? = some (.store (Ref.at "fcpu" (.var "ct")) (.lit 0)) := by rw [prog_eq]; rfl
theorem at_40 : prog[40]? = some (.store (Ref.at "area" (.var "ct")) (.lit 0)) := by rw [prog_eq]; rfl
theorem at_41 : prog[41]? = some (.store (Ref.at "val" (.var "ct")) (.lit 0)) := by rw [prog_eq]; rfl
theorem at_42 : prog[42]? = some (.store (Ref.at "dead" (.var "ct")) (.lit 0)) := by rw [prog_eq]; rfl
theorem at_43 : prog[43]? = some (.prim "preempt_disable") := by rw [prog_eq]; rfl
theorem at_44 : prog[44]? = some (.fetchAdd "tk" (Ref.scalar "tc_next") (.lit 1)) := by rw [prog_eq]; rfl
theorem at_45 : prog[45]? = some (.load "sv" (Ref.scalar "tc_owner")) := by rw [prog_eq]; rfl
theorem at_46 : prog[46]? = some (.br (.ne (.var "sv") (.var "tk")) 50) := by rw [prog_eq]; rfl
theorem at_47 : prog[47]? = some (.prim "pause") := by rw [prog_eq]; rfl
theorem at_48 : prog[48]? = some (.load "sv" (Ref.scalar "tc_owner")) := by rw [prog_eq]; rfl
theorem at_49 : prog[49]? = some (.jmp 46) := by rw [prog_eq]; rfl
theorem at_50 : prog[50]? = some (.load "h" (Ref.scalar "chead")) := by rw [prog_eq]; rfl
theorem at_51 : prog[51]? = some (.store (Ref.at "reap_next" (.var "ct")) (.var "h")) := by rw [prog_eq]; rfl
theorem at_52 : prog[52]? = some (.store (Ref.scalar "chead") (.var "ct")) := by rw [prog_eq]; rfl
theorem at_53 : prog[53]? = some (.load "nf" (Ref.scalar "cfree")) := by rw [prog_eq]; rfl
theorem at_54 : prog[54]? = some (.store (Ref.scalar "cfree") (.add (.var "nf") (.lit 1))) := by rw [prog_eq]; rfl
theorem at_55 : prog[55]? = some (.fetchAdd "_" (Ref.scalar "tc_owner") (.lit 1)) := by rw [prog_eq]; rfl
theorem at_56 : prog[56]? = some (.prim "preempt_enable") := by rw [prog_eq]; rfl
theorem at_57 : prog[57]? = some (.fetchAdd "_" (Ref.scalar "reaped") (.lit 1)) := by rw [prog_eq]; rfl
theorem at_58 : prog[58]? = some (.assign "rz" (.var "rn")) := by rw [prog_eq]; rfl
theorem at_59 : prog[59]? = some (.jmp 61) := by rw [prog_eq]; rfl
theorem at_60 : prog[60]? = some (.assign "rgo" (.lit 0)) := by rw [prog_eq]; rfl
theorem at_61 : prog[61]? = some (.jmp 33) := by rw [prog_eq]; rfl
theorem at_62 : prog[62]? = some (.assign "rmore" (.lit 0)) := by rw [prog_eq]; rfl
theorem at_63 : prog[63]? = some (.br (.ne (.var "rz") (.sym "THREAD_NONE" 0)) 66) := by rw [prog_eq]; rfl
theorem at_64 : prog[64]? = some (.assign "rmore" (.lit 1)) := by rw [prog_eq]; rfl
theorem at_65 : prog[65]? = some (.jmp 66) := by rw [prog_eq]; rfl
theorem at_66 : prog[66]? = some (.store (Ref.scalar "reap_busy") (.lit 0)) := by rw [prog_eq]; rfl
theorem at_67 : prog[67]? = some (.jmp 68) := by rw [prog_eq]; rfl
theorem at_68 : prog[68]? = some (.br (.eq (.var "role") (.lit 2)) 111) := by rw [prog_eq]; rfl
theorem at_69 : prog[69]? = some (.prim "preempt_disable") := by rw [prog_eq]; rfl
theorem at_70 : prog[70]? = some (.fetchAdd "tk" (Ref.scalar "tc_next") (.lit 1)) := by rw [prog_eq]; rfl
theorem at_71 : prog[71]? = some (.load "sv" (Ref.scalar "tc_owner")) := by rw [prog_eq]; rfl
theorem at_72 : prog[72]? = some (.br (.ne (.var "sv") (.var "tk")) 76) := by rw [prog_eq]; rfl
theorem at_73 : prog[73]? = some (.prim "pause") := by rw [prog_eq]; rfl
theorem at_74 : prog[74]? = some (.load "sv" (Ref.scalar "tc_owner")) := by rw [prog_eq]; rfl
theorem at_75 : prog[75]? = some (.jmp 72) := by rw [prog_eq]; rfl
theorem at_76 : prog[76]? = some (.load "ct" (Ref.scalar "chead")) := by rw [prog_eq]; rfl
theorem at_77 : prog[77]? = some (.br (.ne (.var "ct") (.sym "THREAD_NONE" 0)) 84) := by rw [prog_eq]; rfl
theorem at_78 : prog[78]? = some (.load "h" (Ref.at "reap_next" (.var "ct"))) := by rw [prog_eq]; rfl
theorem at_79 : prog[79]? = some (.store (Ref.scalar "chead") (.var "h")) := by rw [prog_eq]; rfl
theorem at_80 : prog[80]? = some (.store (Ref.at "reap_next" (.var "ct")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
theorem at_81 : prog[81]? = some (.load "nf" (Ref.scalar "cfree")) := by rw [prog_eq]; rfl
theorem at_82 : prog[82]? = some (.store (Ref.scalar "cfree") (.sub (.var "nf") (.lit 1))) := by rw [prog_eq]; rfl
theorem at_83 : prog[83]? = some (.jmp 84) := by rw [prog_eq]; rfl
theorem at_84 : prog[84]? = some (.fetchAdd "_" (Ref.scalar "tc_owner") (.lit 1)) := by rw [prog_eq]; rfl
theorem at_85 : prog[85]? = some (.prim "preempt_enable") := by rw [prog_eq]; rfl
theorem at_86 : prog[86]? = some (.br (.eq (.var "ct") (.sym "THREAD_NONE" 0)) 98) := by rw [prog_eq]; rfl
theorem at_87 : prog[87]? = some (.choose "mb" (.lit 2)) := by rw [prog_eq]; rfl
theorem at_88 : prog[88]? = some (.br (.ne (.var "mb") (.lit 0)) 97) := by rw [prog_eq]; rfl
theorem at_89 : prog[89]? = some (.label "refill") := by rw [prog_eq]; rfl
theorem at_90 : prog[90]? = some (.choose "u" (.lit 8)) := by rw [prog_eq]; rfl
theorem at_91 : prog[91]? = some (.assign "u" (.add (.var "u") (.lit 5))) := by rw [prog_eq]; rfl
theorem at_92 : prog[92]? = some (.cas "ub" (Ref.at "born" (.var "u")) (.lit 0) (.lit 1)) := by rw [prog_eq]; rfl
theorem at_93 : prog[93]? = some (.br (.eq (.var "ub") (.lit 0)) 96) := by rw [prog_eq]; rfl
theorem at_94 : prog[94]? = some (.assign "ct" (.var "u")) := by rw [prog_eq]; rfl
theorem at_95 : prog[95]? = some (.jmp 96) := by rw [prog_eq]; rfl
theorem at_96 : prog[96]? = some (.jmp 97) := by rw [prog_eq]; rfl
theorem at_97 : prog[97]? = some (.jmp 98) := by rw [prog_eq]; rfl
theorem at_98 : prog[98]? = some (.br (.eq (.var "ct") (.sym "THREAD_NONE" 0)) 101) := by rw [prog_eq]; rfl
theorem at_99 : prog[99]? = some (.prim "thread_cache_empty") := by rw [prog_eq]; rfl
theorem at_100 : prog[100]? = some (.jmp 101) := by rw [prog_eq]; rfl
theorem at_101 : prog[101]? = some (.br (.ne (.var "ct") (.sym "THREAD_NONE" 0)) 110) := by rw [prog_eq]; rfl
theorem at_102 : prog[102]? = some (.load "im" (Ref.at "area" (.var "self"))) := by rw [prog_eq]; rfl
theorem at_103 : prog[103]? = some (.store (Ref.at "sblk" (.var "ct")) (.var "im")) := by rw [prog_eq]; rfl
theorem at_104 : prog[104]? = some (.load "gv" (Ref.at "val" (.var "self"))) := by rw [prog_eq]; rfl
theorem at_105 : prog[105]? = some (.store (Ref.at "want" (.var "ct")) (.var "gv")) := by rw [prog_eq]; rfl
theorem at_106 : prog[106]? = some (.store (Ref.at "start" (.var "ct")) (.lit 1)) := by rw [prog_eq]; rfl
theorem at_107 : prog[107]? = some (.assign "tg" (.var "ct")) := by rw [prog_eq]; rfl
theorem at_108 : prog[108]? = some (.assign "hv" (.lit 1)) := by rw [prog_eq]; rfl
theorem at_109 : prog[109]? = some (.jmp 110) := by rw [prog_eq]; rfl
theorem at_110 : prog[110]? = some (.jmp 111) := by rw [prog_eq]; rfl
theorem at_111 : prog[111]? = some (.br (.eq (.var "role") (.lit 3)) 124) := by rw [prog_eq]; rfl
theorem at_112 : prog[112]? = some (.choose "wx" (.lit 8)) := by rw [prog_eq]; rfl
theorem at_113 : prog[113]? = some (.assign "wx" (.add (.var "wx") (.lit 5))) := by rw [prog_eq]; rfl
theorem at_114 : prog[114]? = some (.cas "wo" (Ref.at "enr" (.var "wx")) (.lit 1) (.lit 0)) := by rw [prog_eq]; rfl
theorem at_115 : prog[115]? = some (.br (.eq (.var "wo") (.lit 1)) 123) := by rw [prog_eq]; rfl
theorem at_116 : prog[116]? = some (.load "ws" (Ref.at "state" (.var "wx"))) := by rw [prog_eq]; rfl
theorem at_117 : prog[117]? = some (.br (.eq (.var "ws") (.sym "THREAD_BLOCKED" 0)) 121) := by rw [prog_eq]; rfl
theorem at_118 : prog[118]? = some (.assign "tg" (.var "wx")) := by rw [prog_eq]; rfl
theorem at_119 : prog[119]? = some (.assign "hv" (.lit 1)) := by rw [prog_eq]; rfl
theorem at_120 : prog[120]? = some (.jmp 122) := by rw [prog_eq]; rfl
theorem at_121 : prog[121]? = some (.store (Ref.at "enr" (.var "wx")) (.lit 1)) := by rw [prog_eq]; rfl
theorem at_122 : prog[122]? = some (.jmp 123) := by rw [prog_eq]; rfl
theorem at_123 : prog[123]? = some (.jmp 124) := by rw [prog_eq]; rfl
theorem at_124 : prog[124]? = some (.br (.and (.eq (.var "role") (.lit 4)) (.ne (.var "self") (.add .cpu (.lit 1)))) 130) := by rw [prog_eq]; rfl
theorem at_125 : prog[125]? = some (.choose "v" (.lit 4)) := by rw [prog_eq]; rfl
theorem at_126 : prog[126]? = some (.store (Ref.at "fcpu" (.var "self")) (.lit 0)) := by rw [prog_eq]; rfl
theorem at_127 : prog[127]? = some (.store (Ref.at "area" (.var "self")) (.var "v")) := by rw [prog_eq]; rfl
theorem at_128 : prog[128]? = some (.store (Ref.at "val" (.var "self")) (.var "v")) := by rw [prog_eq]; rfl
theorem at_129 : prog[129]? = some (.jmp 130) := by rw [prog_eq]; rfl
theorem at_130 : prog[130]? = some (.br (.and (.eq (.var "role") (.lit 5)) (.ne (.var "self") (.add .cpu (.lit 1)))) 150) := by rw [prog_eq]; rfl
theorem at_131 : prog[131]? = some (.label "cli") := by rw [prog_eq]; rfl
theorem at_132 : prog[132]? = some (.load "o" (Ref.at "owner" .cpu)) := by rw [prog_eq]; rfl
theorem at_133 : prog[133]? = some (.load "f" (Ref.at "fcpu" (.var "self"))) := by rw [prog_eq]; rfl
theorem at_134 : prog[134]? = some (.br (.and (.eq (.var "o") (.var "self")) (.eq (.var "f") (.add .cpu (.lit 1)))) 138) := by rw [prog_eq]; rfl
theorem at_135 : prog[135]? = some (.label "this CPU's registers are the thread's") := by rw [prog_eq]; rfl
theorem at_136 : prog[136]? = some (.load "a" (Ref.at "area" (.var "self"))) := by rw [prog_eq]; rfl
theorem at_137 : prog[137]? = some (.jmp 142) := by rw [prog_eq]; rfl
theorem at_138 : prog[138]? = some (.store (Ref.at "owner" .cpu) (.var "self")) := by rw [prog_eq]; rfl
theorem at_139 : prog[139]? = some (.load "a" (Ref.at "area" (.var "self"))) := by rw [prog_eq]; rfl
theorem at_140 : prog[140]? = some (.store (Ref.at "reg" (.var "me")) (.var "a")) := by rw [prog_eq]; rfl
theorem at_141 : prog[141]? = some (.store (Ref.at "fcpu" (.var "self")) (.add .cpu (.lit 1))) := by rw [prog_eq]; rfl
theorem at_142 : prog[142]? = some (.label "leave") := by rw [prog_eq]; rfl
theorem at_143 : prog[143]? = some (.choose "v" (.lit 4)) := by rw [prog_eq]; rfl
theorem at_144 : prog[144]? = some (.store (Ref.at "reg" (.var "me")) (.var "v")) := by rw [prog_eq]; rfl
theorem at_145 : prog[145]? = some (.store (Ref.at "val" (.var "self")) (.var "v")) := by rw [prog_eq]; rfl
theorem at_146 : prog[146]? = some (.label "enter") := by rw [prog_eq]; rfl
theorem at_147 : prog[147]? = some (.load "r" (Ref.at "reg" (.var "me"))) := by rw [prog_eq]; rfl
theorem at_148 : prog[148]? = some (.store (Ref.at "area" (.var "self")) (.var "r")) := by rw [prog_eq]; rfl
theorem at_149 : prog[149]? = some (.jmp 150) := by rw [prog_eq]; rfl
theorem at_150 : prog[150]? = some (.br (.and (.eq (.var "role") (.lit 6)) (.ne (.var "self") (.add .cpu (.lit 1)))) 165) := by rw [prog_eq]; rfl
theorem at_151 : prog[151]? = some (.prim "intr_disable") := by rw [prog_eq]; rfl
theorem at_152 : prog[152]? = some (.load "xt" (Ref.at "current" .cpu)) := by rw [prog_eq]; rfl
theorem at_153 : prog[153]? = some (.store (Ref.at "dead" (.var "xt")) (.lit 1)) := by rw [prog_eq]; rfl
theorem at_154 : prog[154]? = some (.load "xold" (Ref.scalar "zombies")) := by rw [prog_eq]; rfl
theorem at_155 : prog[155]? = some (.store (Ref.at "reap_next" (.var "xt")) (.var "xold")) := by rw [prog_eq]; rfl
theorem at_156 : prog[156]? = some (.cas "xseen" (Ref.scalar "zombies") (.var "xold") (.var "xt")) := by rw [prog_eq]; rfl
theorem at_157 : prog[157]? = some (.br (.ne (.var "xseen") (.var "xold")) 162) := by rw [prog_eq]; rfl
theorem at_158 : prog[158]? = some (.assign "xold" (.var "xseen")) := by rw [prog_eq]; rfl
theorem at_159 : prog[159]? = some (.store (Ref.at "reap_next" (.var "xt")) (.var "xold")) := by rw [prog_eq]; rfl
theorem at_160 : prog[160]? = some (.cas "xseen" (Ref.scalar "zombies") (.var "xold") (.var "xt")) := by rw [prog_eq]; rfl
theorem at_161 : prog[161]? = some (.jmp 157) := by rw [prog_eq]; rfl
theorem at_162 : prog[162]? = some (.assign "xop" (.lit 1)) := by rw [prog_eq]; rfl
theorem at_163 : prog[163]? = some (.assign "xsq" (.lit 0)) := by rw [prog_eq]; rfl
theorem at_164 : prog[164]? = some (.jmp 168) := by rw [prog_eq]; rfl
theorem at_165 : prog[165]? = some (.br (.and (.eq (.var "xop") (.lit 1)) (.ne (.var "self") (.add .cpu (.lit 1)))) 168) := by rw [prog_eq]; rfl
theorem at_166 : prog[166]? = some (.store (Ref.at "enr" (.var "self")) (.lit 1)) := by rw [prog_eq]; rfl
theorem at_167 : prog[167]? = some (.jmp 168) := by rw [prog_eq]; rfl
theorem at_168 : prog[168]? = some (.assign "op" (.mod (.var "xop") (.lit 2))) := by rw [prog_eq]; rfl
theorem at_169 : prog[169]? = some (.assign "st" (.lit 1)) := by rw [prog_eq]; rfl
theorem at_170 : prog[170]? = some (.br (.eq (.var "op") (.lit 1)) 178) := by rw [prog_eq]; rfl
theorem at_171 : prog[171]? = some (.load "idl" (Ref.at "idle" .cpu)) := by rw [prog_eq]; rfl
theorem at_172 : prog[172]? = some (.br (.eq (.var "self") (.var "idl")) 174) := by rw [prog_eq]; rfl
theorem at_173 : prog[173]? = some (.jmp 177) := by rw [prog_eq]; rfl
theorem at_174 : prog[174]? = some (.assign "st" (.lit 2)) := by rw [prog_eq]; rfl
theorem at_175 : prog[175]? = some (.assign "sq" (.mod (.var "xsq") (.lit 3))) := by rw [prog_eq]; rfl
theorem at_176 : prog[176]? = some (.store (Ref.at "blk" .cpu) (.var "sq")) := by rw [prog_eq]; rfl
theorem at_177 : prog[177]? = some (.jmp 178) := by rw [prog_eq]; rfl
theorem at_178 : prog[178]? = some (.assign "me" .cpu) := by rw [prog_eq]; rfl
theorem at_179 : prog[179]? = some (.store (Ref.at "pcount" (.var "me")) (.lit 1)) := by rw [prog_eq]; rfl
theorem at_180 : prog[180]? = some (.load "cur" (Ref.at "current" (.var "me"))) := by rw [prog_eq]; rfl
theorem at_181 : prog[181]? = some (.load "idl" (Ref.at "idle" (.var "me"))) := by rw [prog_eq]; rfl
theorem at_182 : prog[182]? = some (.assign "more" (.mod (.var "hv") (.lit 2))) := by rw [prog_eq]; rfl
theorem at_183 : prog[183]? = some (.br (.eq (.var "more") (.lit 1)) 231) := by rw [prog_eq]; rfl
theorem at_184 : prog[184]? = some (.assign "t" (.mod (.sub (.var "tg") (.lit 5)) (.lit 8))) := by rw [prog_eq]; rfl
theorem at_185 : prog[185]? = some (.assign "t" (.add (.var "t") (.lit 5))) := by rw [prog_eq]; rfl
theorem at_186 : prog[186]? = some (.cas "old" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3)) := by rw [prog_eq]; rfl
theorem at_187 : prog[187]? = some (.br (.eq (.var "old") (.lit 0)) 229) := by rw [prog_eq]; rfl
theorem at_188 : prog[188]? = some (.assign "fresh" (.lit 1)) := by rw [prog_eq]; rfl
theorem at_189 : prog[189]? = some (.ctxinit (.var "t") 344) := by rw [prog_eq]; rfl
theorem at_190 : prog[190]? = some (.assign "fresh" (.lit 0)) := by rw [prog_eq]; rfl
theorem at_191 : prog[191]? = some (.choose "kind" (.lit 2)) := by rw [prog_eq]; rfl
theorem at_192 : prog[192]? = some (.br (.eq (.var "kind") (.lit 0)) 224) := by rw [prog_eq]; rfl
theorem at_193 : prog[193]? = some (.assign "et" (.var "t")) := by rw [prog_eq]; rfl
theorem at_194 : prog[194]? = some (.choose "ep" (.lit 4)) := by rw [prog_eq]; rfl
theorem at_195 : prog[195]? = some (.choose "pin" (.lit 2)) := by rw [prog_eq]; rfl
theorem at_196 : prog[196]? = some (.br (.eq (.var "pin") (.lit 1)) 199) := by rw [prog_eq]; rfl
theorem at_197 : prog[197]? = some (.assign "eq" (.add .cpu (.sym "MAX_CPUS" 8))) := by rw [prog_eq]; rfl
theorem at_198 : prog[198]? = some (.jmp 200) := by rw [prog_eq]; rfl
theorem at_199 : prog[199]? = some (.assign "eq" .cpu) := by rw [prog_eq]; rfl
theorem at_200 : prog[200]? = some (.prim "preempt_disable") := by rw [prog_eq]; rfl
theorem at_201 : prog[201]? = some (.fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1)) := by rw [prog_eq]; rfl
theorem at_202 : prog[202]? = some (.load "es" (Ref.at "lk_owner" (.var "eq"))) := by rw [prog_eq]; rfl
theorem at_203 : prog[203]? = some (.br (.ne (.var "es") (.var "ek")) 207) := by rw [prog_eq]; rfl
theorem at_204 : prog[204]? = some (.prim "pause") := by rw [prog_eq]; rfl
theorem at_205 : prog[205]? = some (.load "es" (Ref.at "lk_owner" (.var "eq"))) := by rw [prog_eq]; rfl
theorem at_206 : prog[206]? = some (.jmp 203) := by rw [prog_eq]; rfl
theorem at_207 : prog[207]? = some (.assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep"))) := by rw [prog_eq]; rfl
theorem at_208 : prog[208]? = some (.store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
theorem at_209 : prog[209]? = some (.load "eh" (Ref.at "qhead" (.var "ei"))) := by rw [prog_eq]; rfl
theorem at_210 : prog[210]? = some (.br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 214) := by rw [prog_eq]; rfl
theorem at_211 : prog[211]? = some (.store (Ref.at "qprev" (.var "et")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
theorem at_212 : prog[212]? = some (.store (Ref.at "qhead" (.var "ei")) (.var "et")) := by rw [prog_eq]; rfl
theorem at_213 : prog[213]? = some (.jmp 217) := by rw [prog_eq]; rfl
theorem at_214 : prog[214]? = some (.load "el" (Ref.at "qtail" (.var "ei"))) := by rw [prog_eq]; rfl
theorem at_215 : prog[215]? = some (.store (Ref.at "qprev" (.var "et")) (.var "el")) := by rw [prog_eq]; rfl
theorem at_216 : prog[216]? = some (.store (Ref.at "qnext" (.var "el")) (.var "et")) := by rw [prog_eq]; rfl
theorem at_217 : prog[217]? = some (.store (Ref.at "qtail" (.var "ei")) (.var "et")) := by rw [prog_eq]; rfl
theorem at_218 : prog[218]? = some (.store (Ref.at "qlv" (.var "et")) (.var "ep")) := by rw [prog_eq]; rfl
theorem at_219 : prog[219]? = some (.store (Ref.at "qof" (.var "et")) (.add (.var "eq") (.lit 1))) := by rw [prog_eq]; rfl
theorem at_220 : prog[220]? = some (.store (Ref.at "state" (.var "et")) (.lit 2)) := by rw [prog_eq]; rfl
theorem at_221 : prog[221]? = some (.fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1)) := by rw [prog_eq]; rfl
theorem at_222 : prog[222]? = some (.prim "preempt_enable") := by rw [prog_eq]; rfl
theorem at_223 : prog[223]? = some (.jmp 228) := by rw [prog_eq]; rfl
theorem at_224 : prog[224]? = some (.choose "d" (.lit 4)) := by rw [prog_eq]; rfl
theorem at_225 : prog[225]? = some (.store (Ref.at "wnext" (.var "t")) (.sym "WAKE_LINK_PENDING" 65)) := by rw [prog_eq]; rfl
theorem at_226 : prog[226]? = some (.xchg "wp" (Ref.at "whead" (.var "d")) (.var "t")) := by rw [prog_eq]; rfl
theorem at_227 : prog[227]? = some (.store (Ref.at "wnext" (.var "t")) (.var "wp")) := by rw [prog_eq]; rfl
theorem at_228 : prog[228]? = some (.jmp 229) := by rw [prog_eq]; rfl
theorem at_229 : prog[229]? = some (.assign "more" (.lit 0)) := by rw [prog_eq]; rfl
theorem at_230 : prog[230]? = some (.jmp 183) := by rw [prog_eq]; rfl
theorem at_231 : prog[231]? = some (.xchg "wc" (Ref.at "whead" .cpu) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
theorem at_232 : prog[232]? = some (.br (.ne (.var "wc") (.sym "THREAD_NONE" 0)) 269) := by rw [prog_eq]; rfl
theorem at_233 : prog[233]? = some (.load "wn" (Ref.at "wnext" (.var "wc"))) := by rw [prog_eq]; rfl
theorem at_234 : prog[234]? = some (.br (.eq (.var "wn") (.sym "WAKE_LINK_PENDING" 65)) 237) := by rw [prog_eq]; rfl
theorem at_235 : prog[235]? = some (.load "wn" (Ref.at "wnext" (.var "wc"))) := by rw [prog_eq]; rfl
theorem at_236 : prog[236]? = some (.jmp 234) := by rw [prog_eq]; rfl
theorem at_237 : prog[237]? = some (.assign "et" (.var "wc")) := by rw [prog_eq]; rfl
theorem at_238 : prog[238]? = some (.choose "ep" (.lit 4)) := by rw [prog_eq]; rfl
theorem at_239 : prog[239]? = some (.choose "pin" (.lit 2)) := by rw [prog_eq]; rfl
theorem at_240 : prog[240]? = some (.br (.eq (.var "pin") (.lit 1)) 243) := by rw [prog_eq]; rfl
theorem at_241 : prog[241]? = some (.assign "eq" (.add .cpu (.sym "MAX_CPUS" 8))) := by rw [prog_eq]; rfl
theorem at_242 : prog[242]? = some (.jmp 244) := by rw [prog_eq]; rfl
theorem at_243 : prog[243]? = some (.assign "eq" .cpu) := by rw [prog_eq]; rfl
theorem at_244 : prog[244]? = some (.prim "preempt_disable") := by rw [prog_eq]; rfl
theorem at_245 : prog[245]? = some (.fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1)) := by rw [prog_eq]; rfl
theorem at_246 : prog[246]? = some (.load "es" (Ref.at "lk_owner" (.var "eq"))) := by rw [prog_eq]; rfl
theorem at_247 : prog[247]? = some (.br (.ne (.var "es") (.var "ek")) 251) := by rw [prog_eq]; rfl
theorem at_248 : prog[248]? = some (.prim "pause") := by rw [prog_eq]; rfl
theorem at_249 : prog[249]? = some (.load "es" (Ref.at "lk_owner" (.var "eq"))) := by rw [prog_eq]; rfl
theorem at_250 : prog[250]? = some (.jmp 247) := by rw [prog_eq]; rfl
theorem at_251 : prog[251]? = some (.assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep"))) := by rw [prog_eq]; rfl
theorem at_252 : prog[252]? = some (.store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
theorem at_253 : prog[253]? = some (.load "eh" (Ref.at "qhead" (.var "ei"))) := by rw [prog_eq]; rfl
theorem at_254 : prog[254]? = some (.br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 258) := by rw [prog_eq]; rfl
theorem at_255 : prog[255]? = some (.store (Ref.at "qprev" (.var "et")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
theorem at_256 : prog[256]? = some (.store (Ref.at "qhead" (.var "ei")) (.var "et")) := by rw [prog_eq]; rfl
theorem at_257 : prog[257]? = some (.jmp 261) := by rw [prog_eq]; rfl
theorem at_258 : prog[258]? = some (.load "el" (Ref.at "qtail" (.var "ei"))) := by rw [prog_eq]; rfl
theorem at_259 : prog[259]? = some (.store (Ref.at "qprev" (.var "et")) (.var "el")) := by rw [prog_eq]; rfl
theorem at_260 : prog[260]? = some (.store (Ref.at "qnext" (.var "el")) (.var "et")) := by rw [prog_eq]; rfl
theorem at_261 : prog[261]? = some (.store (Ref.at "qtail" (.var "ei")) (.var "et")) := by rw [prog_eq]; rfl
theorem at_262 : prog[262]? = some (.store (Ref.at "qlv" (.var "et")) (.var "ep")) := by rw [prog_eq]; rfl
theorem at_263 : prog[263]? = some (.store (Ref.at "qof" (.var "et")) (.add (.var "eq") (.lit 1))) := by rw [prog_eq]; rfl
theorem at_264 : prog[264]? = some (.store (Ref.at "state" (.var "et")) (.lit 2)) := by rw [prog_eq]; rfl
theorem at_265 : prog[265]? = some (.fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1)) := by rw [prog_eq]; rfl
theorem at_266 : prog[266]? = some (.prim "preempt_enable") := by rw [prog_eq]; rfl
theorem at_267 : prog[267]? = some (.assign "wc" (.var "wn")) := by rw [prog_eq]; rfl
theorem at_268 : prog[268]? = some (.jmp 232) := by rw [prog_eq]; rfl
theorem at_269 : prog[269]? = some (.choose "nc" (.lit 5)) := by rw [prog_eq]; rfl
theorem at_270 : prog[270]? = some (.assign "lim" (.lit 2)) := by rw [prog_eq]; rfl
theorem at_271 : prog[271]? = some (.br (.eq (.var "cur") (.var "idl")) 274) := by rw [prog_eq]; rfl
theorem at_272 : prog[272]? = some (.assign "lim" (.add (.var "nc") (.lit 1))) := by rw [prog_eq]; rfl
theorem at_273 : prog[273]? = some (.jmp 274) := by rw [prog_eq]; rfl
theorem at_274 : prog[274]? = some (.assign "next" (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
theorem at_275 : prog[275]? = some (.assign "q" (.add (.var "me") (.sym "MAX_CPUS" 8))) := by rw [prog_eq]; rfl
theorem at_276 : prog[276]? = some (.assign "off" (.lit 1)) := by rw [prog_eq]; rfl
theorem at_277 : prog[277]? = some (.assign "rnd" (.lit 0)) := by rw [prog_eq]; rfl
theorem at_278 : prog[278]? = some (.br (.lt (.var "rnd") (.var "lim")) 319) := by rw [prog_eq]; rfl
theorem at_279 : prog[279]? = some (.br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 312) := by rw [prog_eq]; rfl
theorem at_280 : prog[280]? = some (.prim "preempt_disable") := by rw [prog_eq]; rfl
theorem at_281 : prog[281]? = some (.fetchAdd "pk" (Ref.at "lk_next" (.var "q")) (.lit 1)) := by rw [prog_eq]; rfl
theorem at_282 : prog[282]? = some (.load "ps" (Ref.at "lk_owner" (.var "q"))) := by rw [prog_eq]; rfl
theorem at_283 : prog[283]? = some (.br (.ne (.var "ps") (.var "pk")) 287) := by rw [prog_eq]; rfl
theorem at_284 : prog[284]? = some (.prim "pause") := by rw [prog_eq]; rfl
theorem at_285 : prog[285]? = some (.load "ps" (Ref.at "lk_owner" (.var "q"))) := by rw [prog_eq]; rfl
theorem at_286 : prog[286]? = some (.jmp 283) := by rw [prog_eq]; rfl
theorem at_287 : prog[287]? = some (.assign "pp" (.lit 0)) := by rw [prog_eq]; rfl
theorem at_288 : prog[288]? = some (.assign "next" (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
theorem at_289 : prog[289]? = some (.br (.lt (.var "pp") (.lit 4)) 298) := by rw [prog_eq]; rfl
theorem at_290 : prog[290]? = some (.assign "pi" (.add (.mul (.var "q") (.lit 4)) (.var "pp"))) := by rw [prog_eq]; rfl
theorem at_291 : prog[291]? = some (.load "next" (Ref.at "qhead" (.var "pi"))) := by rw [prog_eq]; rfl
theorem at_292 : prog[292]? = some (.br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 296) := by rw [prog_eq]; rfl
theorem at_293 : prog[293]? = some (.assign "lvl" (.var "pp")) := by rw [prog_eq]; rfl
theorem at_294 : prog[294]? = some (.assign "pp" (.lit 4)) := by rw [prog_eq]; rfl
theorem at_295 : prog[295]? = some (.jmp 297) := by rw [prog_eq]; rfl
theorem at_296 : prog[296]? = some (.assign "pp" (.add (.var "pp") (.lit 1))) := by rw [prog_eq]; rfl
theorem at_297 : prog[297]? = some (.jmp 289) := by rw [prog_eq]; rfl
theorem at_298 : prog[298]? = some (.br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 306) := by rw [prog_eq]; rfl
theorem at_299 : prog[299]? = some (.load "nx" (Ref.at "qnext" (.var "next"))) := by rw [prog_eq]; rfl
theorem at_300 : prog[300]? = some (.store (Ref.at "qhead" (.var "pi")) (.var "nx")) := by rw [prog_eq]; rfl
theorem at_301 : prog[301]? = some (.br (.ne (.var "nx") (.sym "THREAD_NONE" 0)) 304) := by rw [prog_eq]; rfl
theorem at_302 : prog[302]? = some (.store (Ref.at "qprev" (.var "nx")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
theorem at_303 : prog[303]? = some (.jmp 304) := by rw [prog_eq]; rfl
theorem at_304 : prog[304]? = some (.store (Ref.at "qof" (.var "next")) (.lit 0)) := by rw [prog_eq]; rfl
theorem at_305 : prog[305]? = some (.jmp 306) := by rw [prog_eq]; rfl
theorem at_306 : prog[306]? = some (.br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 309) := by rw [prog_eq]; rfl
theorem at_307 : prog[307]? = some (.cas "old" (Ref.at "state" (.var "next")) (.lit 2) (.lit 1)) := by rw [prog_eq]; rfl
theorem at_308 : prog[308]? = some (.jmp 309) := by rw [prog_eq]; rfl
theorem at_309 : prog[309]? = some (.fetchAdd "_" (Ref.at "lk_owner" (.var "q")) (.lit 1)) := by rw [prog_eq]; rfl
theorem at_310 : prog[310]? = some (.prim "preempt_enable") := by rw [prog_eq]; rfl
theorem at_311 : prog[311]? = some (.jmp 312) := by rw [prog_eq]; rfl
theorem at_312 : prog[312]? = some (.assign "rnd" (.add (.var "rnd") (.lit 1))) := by rw [prog_eq]; rfl
theorem at_313 : prog[313]? = some (.br (.eq (.var "rnd") (.lit 1)) 316) := by rw [prog_eq]; rfl
theorem at_314 : prog[314]? = some (.assign "q" (.var "me")) := by rw [prog_eq]; rfl
theorem at_315 : prog[315]? = some (.jmp 318) := by rw [prog_eq]; rfl
theorem at_316 : prog[316]? = some (.assign "q" (.mod (.add (.var "me") (.var "off")) (.var "nc"))) := by rw [prog_eq]; rfl
theorem at_317 : prog[317]? = some (.assign "off" (.add (.var "off") (.lit 1))) := by rw [prog_eq]; rfl
theorem at_318 : prog[318]? = some (.jmp 278) := by rw [prog_eq]; rfl
theorem at_319 : prog[319]? = some (.br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 336) := by rw [prog_eq]; rfl
theorem at_320 : prog[320]? = some (.assign "keep" (.lit 0)) := by rw [prog_eq]; rfl
theorem at_321 : prog[321]? = some (.br (.eq (.var "cur") (.var "idl")) 324) := by rw [prog_eq]; rfl
theorem at_322 : prog[322]? = some (.assign "keep" (.lit 1)) := by rw [prog_eq]; rfl
theorem at_323 : prog[323]? = some (.jmp 324) := by rw [prog_eq]; rfl
theorem at_324 : prog[324]? = some (.br (.eq (.var "st") (.sym "SCHED_YIELD" 1)) 327) := by rw [prog_eq]; rfl
theorem at_325 : prog[325]? = some (.assign "keep" (.lit 1)) := by rw [prog_eq]; rfl
theorem at_326 : prog[326]? = some (.jmp 327) := by rw [prog_eq]; rfl
theorem at_327 : prog[327]? = some (.br (.eq (.var "keep") (.lit 1)) 333) := by rw [prog_eq]; rfl
theorem at_328 : prog[328]? = some (.store (Ref.at "need_resched" (.var "me")) (.lit 0)) := by rw [prog_eq]; rfl
theorem at_329 : prog[329]? = some (.store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5)) := by rw [prog_eq]; rfl
theorem at_330 : prog[330]? = some (.store (Ref.at "pcount" (.var "me")) (.lit 0)) := by rw [prog_eq]; rfl
theorem at_331 : prog[331]? = some (.assign "dosw" (.lit 0)) := by rw [prog_eq]; rfl
theorem at_332 : prog[332]? = some (.jmp 335) := by rw [prog_eq]; rfl
theorem at_333 : prog[333]? = some (.assign "next" (.var "idl")) := by rw [prog_eq]; rfl
theorem at_334 : prog[334]? = some (.assign "dosw" (.lit 1)) := by rw [prog_eq]; rfl
theorem at_335 : prog[335]? = some (.jmp 337) := by rw [prog_eq]; rfl
theorem at_336 : prog[336]? = some (.assign "dosw" (.lit 1)) := by rw [prog_eq]; rfl
theorem at_337 : prog[337]? = some (.br (.eq (.var "dosw") (.lit 1)) 399) := by rw [prog_eq]; rfl
theorem at_338 : prog[338]? = some (.store (Ref.at "prev" (.var "me")) (.var "cur")) := by rw [prog_eq]; rfl
theorem at_339 : prog[339]? = some (.store (Ref.at "prevst" (.var "me")) (.var "st")) := by rw [prog_eq]; rfl
theorem at_340 : prog[340]? = some (.store (Ref.at "next" (.var "me")) (.var "next")) := by rw [prog_eq]; rfl
theorem at_341 : prog[341]? = some (.store (Ref.at "need_resched" (.var "me")) (.lit 0)) := by rw [prog_eq]; rfl
theorem at_342 : prog[342]? = some (.store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5)) := by rw [prog_eq]; rfl
theorem at_343 : prog[343]? = some (.switch (.var "cur") (.var "next")) := by rw [prog_eq]; rfl
theorem at_344 : prog[344]? = some (.br (.eq (.var "fresh") (.lit 1)) 348) := by rw [prog_eq]; rfl
theorem at_345 : prog[345]? = some (.assign "self" (.var "t")) := by rw [prog_eq]; rfl
theorem at_346 : prog[346]? = some (.assign "fresh" (.lit 0)) := by rw [prog_eq]; rfl
theorem at_347 : prog[347]? = some (.jmp 348) := by rw [prog_eq]; rfl
theorem at_348 : prog[348]? = some (.assign "me" .cpu) := by rw [prog_eq]; rfl
theorem at_349 : prog[349]? = some (.load "p" (Ref.at "prev" (.var "me"))) := by rw [prog_eq]; rfl
theorem at_350 : prog[350]? = some (.load "pst" (Ref.at "prevst" (.var "me"))) := by rw [prog_eq]; rfl
theorem at_351 : prog[351]? = some (.load "n" (Ref.at "next" (.var "me"))) := by rw [prog_eq]; rfl
theorem at_352 : prog[352]? = some (.load "idl" (Ref.at "idle" (.var "me"))) := by rw [prog_eq]; rfl
theorem at_353 : prog[353]? = some (.br (.eq (.var "p") (.var "idl")) 356) := by rw [prog_eq]; rfl
theorem at_354 : prog[354]? = some (.store (Ref.at "current" (.var "me")) (.var "n")) := by rw [prog_eq]; rfl
theorem at_355 : prog[355]? = some (.jmp 397) := by rw [prog_eq]; rfl
theorem at_356 : prog[356]? = some (.br (.eq (.var "pst") (.sym "SCHED_YIELD" 1)) 389) := by rw [prog_eq]; rfl
theorem at_357 : prog[357]? = some (.store (Ref.at "current" (.var "me")) (.var "n")) := by rw [prog_eq]; rfl
theorem at_358 : prog[358]? = some (.assign "et" (.var "p")) := by rw [prog_eq]; rfl
theorem at_359 : prog[359]? = some (.choose "ep" (.lit 4)) := by rw [prog_eq]; rfl
theorem at_360 : prog[360]? = some (.choose "pin" (.lit 2)) := by rw [prog_eq]; rfl
theorem at_361 : prog[361]? = some (.br (.eq (.var "pin") (.lit 1)) 364) := by rw [prog_eq]; rfl
theorem at_362 : prog[362]? = some (.assign "eq" (.add .cpu (.sym "MAX_CPUS" 8))) := by rw [prog_eq]; rfl
theorem at_363 : prog[363]? = some (.jmp 365) := by rw [prog_eq]; rfl
theorem at_364 : prog[364]? = some (.assign "eq" .cpu) := by rw [prog_eq]; rfl
theorem at_365 : prog[365]? = some (.prim "preempt_disable") := by rw [prog_eq]; rfl
theorem at_366 : prog[366]? = some (.fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1)) := by rw [prog_eq]; rfl
theorem at_367 : prog[367]? = some (.load "es" (Ref.at "lk_owner" (.var "eq"))) := by rw [prog_eq]; rfl
theorem at_368 : prog[368]? = some (.br (.ne (.var "es") (.var "ek")) 372) := by rw [prog_eq]; rfl
theorem at_369 : prog[369]? = some (.prim "pause") := by rw [prog_eq]; rfl
theorem at_370 : prog[370]? = some (.load "es" (Ref.at "lk_owner" (.var "eq"))) := by rw [prog_eq]; rfl
theorem at_371 : prog[371]? = some (.jmp 368) := by rw [prog_eq]; rfl
theorem at_372 : prog[372]? = some (.assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep"))) := by rw [prog_eq]; rfl
theorem at_373 : prog[373]? = some (.store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
theorem at_374 : prog[374]? = some (.load "eh" (Ref.at "qhead" (.var "ei"))) := by rw [prog_eq]; rfl
theorem at_375 : prog[375]? = some (.br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 379) := by rw [prog_eq]; rfl
theorem at_376 : prog[376]? = some (.store (Ref.at "qprev" (.var "et")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
theorem at_377 : prog[377]? = some (.store (Ref.at "qhead" (.var "ei")) (.var "et")) := by rw [prog_eq]; rfl
theorem at_378 : prog[378]? = some (.jmp 382) := by rw [prog_eq]; rfl
theorem at_379 : prog[379]? = some (.load "el" (Ref.at "qtail" (.var "ei"))) := by rw [prog_eq]; rfl
theorem at_380 : prog[380]? = some (.store (Ref.at "qprev" (.var "et")) (.var "el")) := by rw [prog_eq]; rfl
theorem at_381 : prog[381]? = some (.store (Ref.at "qnext" (.var "el")) (.var "et")) := by rw [prog_eq]; rfl
theorem at_382 : prog[382]? = some (.store (Ref.at "qtail" (.var "ei")) (.var "et")) := by rw [prog_eq]; rfl
theorem at_383 : prog[383]? = some (.store (Ref.at "qlv" (.var "et")) (.var "ep")) := by rw [prog_eq]; rfl
theorem at_384 : prog[384]? = some (.store (Ref.at "qof" (.var "et")) (.add (.var "eq") (.lit 1))) := by rw [prog_eq]; rfl
theorem at_385 : prog[385]? = some (.store (Ref.at "state" (.var "et")) (.lit 2)) := by rw [prog_eq]; rfl
theorem at_386 : prog[386]? = some (.fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1)) := by rw [prog_eq]; rfl
theorem at_387 : prog[387]? = some (.prim "preempt_enable") := by rw [prog_eq]; rfl
theorem at_388 : prog[388]? = some (.jmp 397) := by rw [prog_eq]; rfl
theorem at_389 : prog[389]? = some (.store (Ref.at "current" (.var "me")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
theorem at_390 : prog[390]? = some (.store (Ref.at "state" (.var "p")) (.sym "THREAD_BLOCKED" 0)) := by rw [prog_eq]; rfl
theorem at_391 : prog[391]? = some (.store (Ref.at "current" (.var "me")) (.var "n")) := by rw [prog_eq]; rfl
theorem at_392 : prog[392]? = some (.load "lk" (Ref.at "blk" (.var "me"))) := by rw [prog_eq]; rfl
theorem at_393 : prog[393]? = some (.br (.ne (.var "lk") (.lit 0)) 397) := by rw [prog_eq]; rfl
theorem at_394 : prog[394]? = some (.store (Ref.at "blk" (.var "me")) (.lit 0)) := by rw [prog_eq]; rfl
theorem at_395 : prog[395]? = some (.prim "sq_serve") := by rw [prog_eq]; rfl
theorem at_396 : prog[396]? = some (.jmp 397) := by rw [prog_eq]; rfl
theorem at_397 : prog[397]? = some (.store (Ref.at "pcount" (.var "me")) (.lit 0)) := by rw [prog_eq]; rfl
theorem at_398 : prog[398]? = some (.jmp 399) := by rw [prog_eq]; rfl
theorem at_399 : prog[399]? = some (.jmp 6) := by rw [prog_eq]; rfl

/-- `sstep hp N`: rewrite `step prog s k v`, with `hp` the fact that
CPU `k` is at pc `N`, into the explicit post-state. -/
syntax "sstep " ident num : tactic
macro_rules
  | `(tactic| sstep $hp:ident $n:num) => do
    let nm := Lean.mkIdent (Lean.Name.mkSimple ("at_" ++ toString n.getNat))
    `(tactic| simp only [step, $hp:ident, $nm:ident, execInstr, Expr.eval, Cond.eval,
        Ref.eval, Ref.scalar, Ref.at, Ref.eval_scalar, Ref.scalar_name, Ref.eval_at, Ref.at_name])

end Threads.Life2
