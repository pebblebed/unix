/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Generated from arch/x86_64/hal/entry.lean by `lake build
 * entry_gen`. Do not edit. Interrupt and exception entry: the HAL's
 * "entry and exit" guarantee (arch/INVARIANTS.md).
 *
 * Every vector has a stub that pushes a zero where the CPU pushed no
 * error code, then the vector number, and jumps to intr_common,
 * which pushes all general registers and calls intr_dispatch(frame)
 * with a pointer to the resulting struct trap_frame (hal/trap.h). On
 * return the registers are restored from the frame and iretq resumes
 * the context it names.
 *
 * Ring 3. An entry from ring 3 (the frame's cs has RPL 3) swaps GS so
 * %gs is this CPU's CCB, and clears AC when SMAP is on; the CPU took
 * the stack from the TSS's rsp0. The return to ring 3, after
 * sched_irq_exit, calls user_return_prepare with the frame and swaps
 * GS back; hal/user_entry.S's user_enter joins at intr_return_user
 * with a frame it built. Interrupts are masked throughout the exit
 * path.
 *
 * Stack alignment: the CPU aligns rsp to 16 before pushing the 5-word
 * interrupt frame; with the error code that is 48 bytes. Vector (8)
 * plus 15 registers (120) make 128, so rsp is 0 mod 16 at each call.
 *
 * The Lean file holds the model, the proofs (frame_built: the frame
 * at the call; kernel_path, entry_exit, fault_lands, user_path: what
 * a delivery resumes) and entry_gen.lean the printer that produced
 * this text. */

    .section .text

    .align 8
stub_0:
    pushq $0
    pushq $0
    jmp intr_common
    .align 8
stub_1:
    pushq $0
    pushq $1
    jmp intr_common
    .align 8
stub_2:
    pushq $0
    pushq $2
    jmp intr_common
    .align 8
stub_3:
    pushq $0
    pushq $3
    jmp intr_common
    .align 8
stub_4:
    pushq $0
    pushq $4
    jmp intr_common
    .align 8
stub_5:
    pushq $0
    pushq $5
    jmp intr_common
    .align 8
stub_6:
    pushq $0
    pushq $6
    jmp intr_common
    .align 8
stub_7:
    pushq $0
    pushq $7
    jmp intr_common
    .align 8
stub_8:
    pushq $8
    jmp intr_common
    .align 8
stub_9:
    pushq $0
    pushq $9
    jmp intr_common
    .align 8
stub_10:
    pushq $10
    jmp intr_common
    .align 8
stub_11:
    pushq $11
    jmp intr_common
    .align 8
stub_12:
    pushq $12
    jmp intr_common
    .align 8
stub_13:
    pushq $13
    jmp intr_common
    .align 8
stub_14:
    pushq $14
    jmp intr_common
    .align 8
stub_15:
    pushq $0
    pushq $15
    jmp intr_common
    .align 8
stub_16:
    pushq $0
    pushq $16
    jmp intr_common
    .align 8
stub_17:
    pushq $17
    jmp intr_common
    .align 8
stub_18:
    pushq $0
    pushq $18
    jmp intr_common
    .align 8
stub_19:
    pushq $0
    pushq $19
    jmp intr_common
    .align 8
stub_20:
    pushq $0
    pushq $20
    jmp intr_common
    .align 8
stub_21:
    pushq $21
    jmp intr_common
    .align 8
stub_22:
    pushq $0
    pushq $22
    jmp intr_common
    .align 8
stub_23:
    pushq $0
    pushq $23
    jmp intr_common
    .align 8
stub_24:
    pushq $0
    pushq $24
    jmp intr_common
    .align 8
stub_25:
    pushq $0
    pushq $25
    jmp intr_common
    .align 8
stub_26:
    pushq $0
    pushq $26
    jmp intr_common
    .align 8
stub_27:
    pushq $0
    pushq $27
    jmp intr_common
    .align 8
stub_28:
    pushq $0
    pushq $28
    jmp intr_common
    .align 8
stub_29:
    pushq $29
    jmp intr_common
    .align 8
stub_30:
    pushq $30
    jmp intr_common
    .align 8
stub_31:
    pushq $0
    pushq $31
    jmp intr_common
    .align 8
stub_32:
    pushq $0
    pushq $32
    jmp intr_common
    .align 8
stub_33:
    pushq $0
    pushq $33
    jmp intr_common
    .align 8
stub_34:
    pushq $0
    pushq $34
    jmp intr_common
    .align 8
stub_35:
    pushq $0
    pushq $35
    jmp intr_common
    .align 8
stub_36:
    pushq $0
    pushq $36
    jmp intr_common
    .align 8
stub_37:
    pushq $0
    pushq $37
    jmp intr_common
    .align 8
stub_38:
    pushq $0
    pushq $38
    jmp intr_common
    .align 8
stub_39:
    pushq $0
    pushq $39
    jmp intr_common
    .align 8
stub_40:
    pushq $0
    pushq $40
    jmp intr_common
    .align 8
stub_41:
    pushq $0
    pushq $41
    jmp intr_common
    .align 8
stub_42:
    pushq $0
    pushq $42
    jmp intr_common
    .align 8
stub_43:
    pushq $0
    pushq $43
    jmp intr_common
    .align 8
stub_44:
    pushq $0
    pushq $44
    jmp intr_common
    .align 8
stub_45:
    pushq $0
    pushq $45
    jmp intr_common
    .align 8
stub_46:
    pushq $0
    pushq $46
    jmp intr_common
    .align 8
stub_47:
    pushq $0
    pushq $47
    jmp intr_common
    .align 8
stub_48:
    pushq $0
    pushq $48
    jmp intr_common
    .align 8
stub_49:
    pushq $0
    pushq $49
    jmp intr_common
    .align 8
stub_50:
    pushq $0
    pushq $50
    jmp intr_common
    .align 8
stub_51:
    pushq $0
    pushq $51
    jmp intr_common
    .align 8
stub_52:
    pushq $0
    pushq $52
    jmp intr_common
    .align 8
stub_53:
    pushq $0
    pushq $53
    jmp intr_common
    .align 8
stub_54:
    pushq $0
    pushq $54
    jmp intr_common
    .align 8
stub_55:
    pushq $0
    pushq $55
    jmp intr_common
    .align 8
stub_56:
    pushq $0
    pushq $56
    jmp intr_common
    .align 8
stub_57:
    pushq $0
    pushq $57
    jmp intr_common
    .align 8
stub_58:
    pushq $0
    pushq $58
    jmp intr_common
    .align 8
stub_59:
    pushq $0
    pushq $59
    jmp intr_common
    .align 8
stub_60:
    pushq $0
    pushq $60
    jmp intr_common
    .align 8
stub_61:
    pushq $0
    pushq $61
    jmp intr_common
    .align 8
stub_62:
    pushq $0
    pushq $62
    jmp intr_common
    .align 8
stub_63:
    pushq $0
    pushq $63
    jmp intr_common
    .align 8
stub_64:
    pushq $0
    pushq $64
    jmp intr_common
    .align 8
stub_65:
    pushq $0
    pushq $65
    jmp intr_common
    .align 8
stub_66:
    pushq $0
    pushq $66
    jmp intr_common
    .align 8
stub_67:
    pushq $0
    pushq $67
    jmp intr_common
    .align 8
stub_68:
    pushq $0
    pushq $68
    jmp intr_common
    .align 8
stub_69:
    pushq $0
    pushq $69
    jmp intr_common
    .align 8
stub_70:
    pushq $0
    pushq $70
    jmp intr_common
    .align 8
stub_71:
    pushq $0
    pushq $71
    jmp intr_common
    .align 8
stub_72:
    pushq $0
    pushq $72
    jmp intr_common
    .align 8
stub_73:
    pushq $0
    pushq $73
    jmp intr_common
    .align 8
stub_74:
    pushq $0
    pushq $74
    jmp intr_common
    .align 8
stub_75:
    pushq $0
    pushq $75
    jmp intr_common
    .align 8
stub_76:
    pushq $0
    pushq $76
    jmp intr_common
    .align 8
stub_77:
    pushq $0
    pushq $77
    jmp intr_common
    .align 8
stub_78:
    pushq $0
    pushq $78
    jmp intr_common
    .align 8
stub_79:
    pushq $0
    pushq $79
    jmp intr_common
    .align 8
stub_80:
    pushq $0
    pushq $80
    jmp intr_common
    .align 8
stub_81:
    pushq $0
    pushq $81
    jmp intr_common
    .align 8
stub_82:
    pushq $0
    pushq $82
    jmp intr_common
    .align 8
stub_83:
    pushq $0
    pushq $83
    jmp intr_common
    .align 8
stub_84:
    pushq $0
    pushq $84
    jmp intr_common
    .align 8
stub_85:
    pushq $0
    pushq $85
    jmp intr_common
    .align 8
stub_86:
    pushq $0
    pushq $86
    jmp intr_common
    .align 8
stub_87:
    pushq $0
    pushq $87
    jmp intr_common
    .align 8
stub_88:
    pushq $0
    pushq $88
    jmp intr_common
    .align 8
stub_89:
    pushq $0
    pushq $89
    jmp intr_common
    .align 8
stub_90:
    pushq $0
    pushq $90
    jmp intr_common
    .align 8
stub_91:
    pushq $0
    pushq $91
    jmp intr_common
    .align 8
stub_92:
    pushq $0
    pushq $92
    jmp intr_common
    .align 8
stub_93:
    pushq $0
    pushq $93
    jmp intr_common
    .align 8
stub_94:
    pushq $0
    pushq $94
    jmp intr_common
    .align 8
stub_95:
    pushq $0
    pushq $95
    jmp intr_common
    .align 8
stub_96:
    pushq $0
    pushq $96
    jmp intr_common
    .align 8
stub_97:
    pushq $0
    pushq $97
    jmp intr_common
    .align 8
stub_98:
    pushq $0
    pushq $98
    jmp intr_common
    .align 8
stub_99:
    pushq $0
    pushq $99
    jmp intr_common
    .align 8
stub_100:
    pushq $0
    pushq $100
    jmp intr_common
    .align 8
stub_101:
    pushq $0
    pushq $101
    jmp intr_common
    .align 8
stub_102:
    pushq $0
    pushq $102
    jmp intr_common
    .align 8
stub_103:
    pushq $0
    pushq $103
    jmp intr_common
    .align 8
stub_104:
    pushq $0
    pushq $104
    jmp intr_common
    .align 8
stub_105:
    pushq $0
    pushq $105
    jmp intr_common
    .align 8
stub_106:
    pushq $0
    pushq $106
    jmp intr_common
    .align 8
stub_107:
    pushq $0
    pushq $107
    jmp intr_common
    .align 8
stub_108:
    pushq $0
    pushq $108
    jmp intr_common
    .align 8
stub_109:
    pushq $0
    pushq $109
    jmp intr_common
    .align 8
stub_110:
    pushq $0
    pushq $110
    jmp intr_common
    .align 8
stub_111:
    pushq $0
    pushq $111
    jmp intr_common
    .align 8
stub_112:
    pushq $0
    pushq $112
    jmp intr_common
    .align 8
stub_113:
    pushq $0
    pushq $113
    jmp intr_common
    .align 8
stub_114:
    pushq $0
    pushq $114
    jmp intr_common
    .align 8
stub_115:
    pushq $0
    pushq $115
    jmp intr_common
    .align 8
stub_116:
    pushq $0
    pushq $116
    jmp intr_common
    .align 8
stub_117:
    pushq $0
    pushq $117
    jmp intr_common
    .align 8
stub_118:
    pushq $0
    pushq $118
    jmp intr_common
    .align 8
stub_119:
    pushq $0
    pushq $119
    jmp intr_common
    .align 8
stub_120:
    pushq $0
    pushq $120
    jmp intr_common
    .align 8
stub_121:
    pushq $0
    pushq $121
    jmp intr_common
    .align 8
stub_122:
    pushq $0
    pushq $122
    jmp intr_common
    .align 8
stub_123:
    pushq $0
    pushq $123
    jmp intr_common
    .align 8
stub_124:
    pushq $0
    pushq $124
    jmp intr_common
    .align 8
stub_125:
    pushq $0
    pushq $125
    jmp intr_common
    .align 8
stub_126:
    pushq $0
    pushq $126
    jmp intr_common
    .align 8
stub_127:
    pushq $0
    pushq $127
    jmp intr_common
    .align 8
stub_128:
    pushq $0
    pushq $128
    jmp intr_common
    .align 8
stub_129:
    pushq $0
    pushq $129
    jmp intr_common
    .align 8
stub_130:
    pushq $0
    pushq $130
    jmp intr_common
    .align 8
stub_131:
    pushq $0
    pushq $131
    jmp intr_common
    .align 8
stub_132:
    pushq $0
    pushq $132
    jmp intr_common
    .align 8
stub_133:
    pushq $0
    pushq $133
    jmp intr_common
    .align 8
stub_134:
    pushq $0
    pushq $134
    jmp intr_common
    .align 8
stub_135:
    pushq $0
    pushq $135
    jmp intr_common
    .align 8
stub_136:
    pushq $0
    pushq $136
    jmp intr_common
    .align 8
stub_137:
    pushq $0
    pushq $137
    jmp intr_common
    .align 8
stub_138:
    pushq $0
    pushq $138
    jmp intr_common
    .align 8
stub_139:
    pushq $0
    pushq $139
    jmp intr_common
    .align 8
stub_140:
    pushq $0
    pushq $140
    jmp intr_common
    .align 8
stub_141:
    pushq $0
    pushq $141
    jmp intr_common
    .align 8
stub_142:
    pushq $0
    pushq $142
    jmp intr_common
    .align 8
stub_143:
    pushq $0
    pushq $143
    jmp intr_common
    .align 8
stub_144:
    pushq $0
    pushq $144
    jmp intr_common
    .align 8
stub_145:
    pushq $0
    pushq $145
    jmp intr_common
    .align 8
stub_146:
    pushq $0
    pushq $146
    jmp intr_common
    .align 8
stub_147:
    pushq $0
    pushq $147
    jmp intr_common
    .align 8
stub_148:
    pushq $0
    pushq $148
    jmp intr_common
    .align 8
stub_149:
    pushq $0
    pushq $149
    jmp intr_common
    .align 8
stub_150:
    pushq $0
    pushq $150
    jmp intr_common
    .align 8
stub_151:
    pushq $0
    pushq $151
    jmp intr_common
    .align 8
stub_152:
    pushq $0
    pushq $152
    jmp intr_common
    .align 8
stub_153:
    pushq $0
    pushq $153
    jmp intr_common
    .align 8
stub_154:
    pushq $0
    pushq $154
    jmp intr_common
    .align 8
stub_155:
    pushq $0
    pushq $155
    jmp intr_common
    .align 8
stub_156:
    pushq $0
    pushq $156
    jmp intr_common
    .align 8
stub_157:
    pushq $0
    pushq $157
    jmp intr_common
    .align 8
stub_158:
    pushq $0
    pushq $158
    jmp intr_common
    .align 8
stub_159:
    pushq $0
    pushq $159
    jmp intr_common
    .align 8
stub_160:
    pushq $0
    pushq $160
    jmp intr_common
    .align 8
stub_161:
    pushq $0
    pushq $161
    jmp intr_common
    .align 8
stub_162:
    pushq $0
    pushq $162
    jmp intr_common
    .align 8
stub_163:
    pushq $0
    pushq $163
    jmp intr_common
    .align 8
stub_164:
    pushq $0
    pushq $164
    jmp intr_common
    .align 8
stub_165:
    pushq $0
    pushq $165
    jmp intr_common
    .align 8
stub_166:
    pushq $0
    pushq $166
    jmp intr_common
    .align 8
stub_167:
    pushq $0
    pushq $167
    jmp intr_common
    .align 8
stub_168:
    pushq $0
    pushq $168
    jmp intr_common
    .align 8
stub_169:
    pushq $0
    pushq $169
    jmp intr_common
    .align 8
stub_170:
    pushq $0
    pushq $170
    jmp intr_common
    .align 8
stub_171:
    pushq $0
    pushq $171
    jmp intr_common
    .align 8
stub_172:
    pushq $0
    pushq $172
    jmp intr_common
    .align 8
stub_173:
    pushq $0
    pushq $173
    jmp intr_common
    .align 8
stub_174:
    pushq $0
    pushq $174
    jmp intr_common
    .align 8
stub_175:
    pushq $0
    pushq $175
    jmp intr_common
    .align 8
stub_176:
    pushq $0
    pushq $176
    jmp intr_common
    .align 8
stub_177:
    pushq $0
    pushq $177
    jmp intr_common
    .align 8
stub_178:
    pushq $0
    pushq $178
    jmp intr_common
    .align 8
stub_179:
    pushq $0
    pushq $179
    jmp intr_common
    .align 8
stub_180:
    pushq $0
    pushq $180
    jmp intr_common
    .align 8
stub_181:
    pushq $0
    pushq $181
    jmp intr_common
    .align 8
stub_182:
    pushq $0
    pushq $182
    jmp intr_common
    .align 8
stub_183:
    pushq $0
    pushq $183
    jmp intr_common
    .align 8
stub_184:
    pushq $0
    pushq $184
    jmp intr_common
    .align 8
stub_185:
    pushq $0
    pushq $185
    jmp intr_common
    .align 8
stub_186:
    pushq $0
    pushq $186
    jmp intr_common
    .align 8
stub_187:
    pushq $0
    pushq $187
    jmp intr_common
    .align 8
stub_188:
    pushq $0
    pushq $188
    jmp intr_common
    .align 8
stub_189:
    pushq $0
    pushq $189
    jmp intr_common
    .align 8
stub_190:
    pushq $0
    pushq $190
    jmp intr_common
    .align 8
stub_191:
    pushq $0
    pushq $191
    jmp intr_common
    .align 8
stub_192:
    pushq $0
    pushq $192
    jmp intr_common
    .align 8
stub_193:
    pushq $0
    pushq $193
    jmp intr_common
    .align 8
stub_194:
    pushq $0
    pushq $194
    jmp intr_common
    .align 8
stub_195:
    pushq $0
    pushq $195
    jmp intr_common
    .align 8
stub_196:
    pushq $0
    pushq $196
    jmp intr_common
    .align 8
stub_197:
    pushq $0
    pushq $197
    jmp intr_common
    .align 8
stub_198:
    pushq $0
    pushq $198
    jmp intr_common
    .align 8
stub_199:
    pushq $0
    pushq $199
    jmp intr_common
    .align 8
stub_200:
    pushq $0
    pushq $200
    jmp intr_common
    .align 8
stub_201:
    pushq $0
    pushq $201
    jmp intr_common
    .align 8
stub_202:
    pushq $0
    pushq $202
    jmp intr_common
    .align 8
stub_203:
    pushq $0
    pushq $203
    jmp intr_common
    .align 8
stub_204:
    pushq $0
    pushq $204
    jmp intr_common
    .align 8
stub_205:
    pushq $0
    pushq $205
    jmp intr_common
    .align 8
stub_206:
    pushq $0
    pushq $206
    jmp intr_common
    .align 8
stub_207:
    pushq $0
    pushq $207
    jmp intr_common
    .align 8
stub_208:
    pushq $0
    pushq $208
    jmp intr_common
    .align 8
stub_209:
    pushq $0
    pushq $209
    jmp intr_common
    .align 8
stub_210:
    pushq $0
    pushq $210
    jmp intr_common
    .align 8
stub_211:
    pushq $0
    pushq $211
    jmp intr_common
    .align 8
stub_212:
    pushq $0
    pushq $212
    jmp intr_common
    .align 8
stub_213:
    pushq $0
    pushq $213
    jmp intr_common
    .align 8
stub_214:
    pushq $0
    pushq $214
    jmp intr_common
    .align 8
stub_215:
    pushq $0
    pushq $215
    jmp intr_common
    .align 8
stub_216:
    pushq $0
    pushq $216
    jmp intr_common
    .align 8
stub_217:
    pushq $0
    pushq $217
    jmp intr_common
    .align 8
stub_218:
    pushq $0
    pushq $218
    jmp intr_common
    .align 8
stub_219:
    pushq $0
    pushq $219
    jmp intr_common
    .align 8
stub_220:
    pushq $0
    pushq $220
    jmp intr_common
    .align 8
stub_221:
    pushq $0
    pushq $221
    jmp intr_common
    .align 8
stub_222:
    pushq $0
    pushq $222
    jmp intr_common
    .align 8
stub_223:
    pushq $0
    pushq $223
    jmp intr_common
    .align 8
stub_224:
    pushq $0
    pushq $224
    jmp intr_common
    .align 8
stub_225:
    pushq $0
    pushq $225
    jmp intr_common
    .align 8
stub_226:
    pushq $0
    pushq $226
    jmp intr_common
    .align 8
stub_227:
    pushq $0
    pushq $227
    jmp intr_common
    .align 8
stub_228:
    pushq $0
    pushq $228
    jmp intr_common
    .align 8
stub_229:
    pushq $0
    pushq $229
    jmp intr_common
    .align 8
stub_230:
    pushq $0
    pushq $230
    jmp intr_common
    .align 8
stub_231:
    pushq $0
    pushq $231
    jmp intr_common
    .align 8
stub_232:
    pushq $0
    pushq $232
    jmp intr_common
    .align 8
stub_233:
    pushq $0
    pushq $233
    jmp intr_common
    .align 8
stub_234:
    pushq $0
    pushq $234
    jmp intr_common
    .align 8
stub_235:
    pushq $0
    pushq $235
    jmp intr_common
    .align 8
stub_236:
    pushq $0
    pushq $236
    jmp intr_common
    .align 8
stub_237:
    pushq $0
    pushq $237
    jmp intr_common
    .align 8
stub_238:
    pushq $0
    pushq $238
    jmp intr_common
    .align 8
stub_239:
    pushq $0
    pushq $239
    jmp intr_common
    .align 8
stub_240:
    pushq $0
    pushq $240
    jmp intr_common
    .align 8
stub_241:
    pushq $0
    pushq $241
    jmp intr_common
    .align 8
stub_242:
    pushq $0
    pushq $242
    jmp intr_common
    .align 8
stub_243:
    pushq $0
    pushq $243
    jmp intr_common
    .align 8
stub_244:
    pushq $0
    pushq $244
    jmp intr_common
    .align 8
stub_245:
    pushq $0
    pushq $245
    jmp intr_common
    .align 8
stub_246:
    pushq $0
    pushq $246
    jmp intr_common
    .align 8
stub_247:
    pushq $0
    pushq $247
    jmp intr_common
    .align 8
stub_248:
    pushq $0
    pushq $248
    jmp intr_common
    .align 8
stub_249:
    pushq $0
    pushq $249
    jmp intr_common
    .align 8
stub_250:
    pushq $0
    pushq $250
    jmp intr_common
    .align 8
stub_251:
    pushq $0
    pushq $251
    jmp intr_common
    .align 8
stub_252:
    pushq $0
    pushq $252
    jmp intr_common
    .align 8
stub_253:
    pushq $0
    pushq $253
    jmp intr_common
    .align 8
stub_254:
    pushq $0
    pushq $254
    jmp intr_common
    .align 8
stub_255:
    pushq $0
    pushq $255
    jmp intr_common

intr_common:
    testl $3, 24(%rsp)
    jz .Lintr_regs
    swapgs
    cmpb $0, smap_enabled(%rip)
    je .Lintr_regs
    clac
.Lintr_regs:
    pushq %rax
    pushq %rbx
    pushq %rcx
    pushq %rdx
    pushq %rsi
    pushq %rdi
    pushq %rbp
    pushq %r8
    pushq %r9
    pushq %r10
    pushq %r11
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    cld
    movq %rsp, %rdi
    call intr_dispatch
    call sched_irq_exit
    testl $3, 144(%rsp)
    jz intr_return
    movq %rsp, %rdi
    call user_return_prepare
    .globl intr_return_user
intr_return_user:
    swapgs
intr_return:
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %r11
    popq %r10
    popq %r9
    popq %r8
    popq %rbp
    popq %rdi
    popq %rsi
    popq %rdx
    popq %rcx
    popq %rbx
    popq %rax
    addq $16, %rsp
    iretq

/* Table of stub addresses, indexed by vector; idt.c builds gates from it. */
    .section .rodata
    .align 8
    .globl intr_stubs
intr_stubs:
    .quad stub_0
    .quad stub_1
    .quad stub_2
    .quad stub_3
    .quad stub_4
    .quad stub_5
    .quad stub_6
    .quad stub_7
    .quad stub_8
    .quad stub_9
    .quad stub_10
    .quad stub_11
    .quad stub_12
    .quad stub_13
    .quad stub_14
    .quad stub_15
    .quad stub_16
    .quad stub_17
    .quad stub_18
    .quad stub_19
    .quad stub_20
    .quad stub_21
    .quad stub_22
    .quad stub_23
    .quad stub_24
    .quad stub_25
    .quad stub_26
    .quad stub_27
    .quad stub_28
    .quad stub_29
    .quad stub_30
    .quad stub_31
    .quad stub_32
    .quad stub_33
    .quad stub_34
    .quad stub_35
    .quad stub_36
    .quad stub_37
    .quad stub_38
    .quad stub_39
    .quad stub_40
    .quad stub_41
    .quad stub_42
    .quad stub_43
    .quad stub_44
    .quad stub_45
    .quad stub_46
    .quad stub_47
    .quad stub_48
    .quad stub_49
    .quad stub_50
    .quad stub_51
    .quad stub_52
    .quad stub_53
    .quad stub_54
    .quad stub_55
    .quad stub_56
    .quad stub_57
    .quad stub_58
    .quad stub_59
    .quad stub_60
    .quad stub_61
    .quad stub_62
    .quad stub_63
    .quad stub_64
    .quad stub_65
    .quad stub_66
    .quad stub_67
    .quad stub_68
    .quad stub_69
    .quad stub_70
    .quad stub_71
    .quad stub_72
    .quad stub_73
    .quad stub_74
    .quad stub_75
    .quad stub_76
    .quad stub_77
    .quad stub_78
    .quad stub_79
    .quad stub_80
    .quad stub_81
    .quad stub_82
    .quad stub_83
    .quad stub_84
    .quad stub_85
    .quad stub_86
    .quad stub_87
    .quad stub_88
    .quad stub_89
    .quad stub_90
    .quad stub_91
    .quad stub_92
    .quad stub_93
    .quad stub_94
    .quad stub_95
    .quad stub_96
    .quad stub_97
    .quad stub_98
    .quad stub_99
    .quad stub_100
    .quad stub_101
    .quad stub_102
    .quad stub_103
    .quad stub_104
    .quad stub_105
    .quad stub_106
    .quad stub_107
    .quad stub_108
    .quad stub_109
    .quad stub_110
    .quad stub_111
    .quad stub_112
    .quad stub_113
    .quad stub_114
    .quad stub_115
    .quad stub_116
    .quad stub_117
    .quad stub_118
    .quad stub_119
    .quad stub_120
    .quad stub_121
    .quad stub_122
    .quad stub_123
    .quad stub_124
    .quad stub_125
    .quad stub_126
    .quad stub_127
    .quad stub_128
    .quad stub_129
    .quad stub_130
    .quad stub_131
    .quad stub_132
    .quad stub_133
    .quad stub_134
    .quad stub_135
    .quad stub_136
    .quad stub_137
    .quad stub_138
    .quad stub_139
    .quad stub_140
    .quad stub_141
    .quad stub_142
    .quad stub_143
    .quad stub_144
    .quad stub_145
    .quad stub_146
    .quad stub_147
    .quad stub_148
    .quad stub_149
    .quad stub_150
    .quad stub_151
    .quad stub_152
    .quad stub_153
    .quad stub_154
    .quad stub_155
    .quad stub_156
    .quad stub_157
    .quad stub_158
    .quad stub_159
    .quad stub_160
    .quad stub_161
    .quad stub_162
    .quad stub_163
    .quad stub_164
    .quad stub_165
    .quad stub_166
    .quad stub_167
    .quad stub_168
    .quad stub_169
    .quad stub_170
    .quad stub_171
    .quad stub_172
    .quad stub_173
    .quad stub_174
    .quad stub_175
    .quad stub_176
    .quad stub_177
    .quad stub_178
    .quad stub_179
    .quad stub_180
    .quad stub_181
    .quad stub_182
    .quad stub_183
    .quad stub_184
    .quad stub_185
    .quad stub_186
    .quad stub_187
    .quad stub_188
    .quad stub_189
    .quad stub_190
    .quad stub_191
    .quad stub_192
    .quad stub_193
    .quad stub_194
    .quad stub_195
    .quad stub_196
    .quad stub_197
    .quad stub_198
    .quad stub_199
    .quad stub_200
    .quad stub_201
    .quad stub_202
    .quad stub_203
    .quad stub_204
    .quad stub_205
    .quad stub_206
    .quad stub_207
    .quad stub_208
    .quad stub_209
    .quad stub_210
    .quad stub_211
    .quad stub_212
    .quad stub_213
    .quad stub_214
    .quad stub_215
    .quad stub_216
    .quad stub_217
    .quad stub_218
    .quad stub_219
    .quad stub_220
    .quad stub_221
    .quad stub_222
    .quad stub_223
    .quad stub_224
    .quad stub_225
    .quad stub_226
    .quad stub_227
    .quad stub_228
    .quad stub_229
    .quad stub_230
    .quad stub_231
    .quad stub_232
    .quad stub_233
    .quad stub_234
    .quad stub_235
    .quad stub_236
    .quad stub_237
    .quad stub_238
    .quad stub_239
    .quad stub_240
    .quad stub_241
    .quad stub_242
    .quad stub_243
    .quad stub_244
    .quad stub_245
    .quad stub_246
    .quad stub_247
    .quad stub_248
    .quad stub_249
    .quad stub_250
    .quad stub_251
    .quad stub_252
    .quad stub_253
    .quad stub_254
    .quad stub_255
