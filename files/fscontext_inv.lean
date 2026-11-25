-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fscontext_w1
import files.fscontext_w2

/-!
# files/fscontext_inv.lean

The step theorem over files/fscontext.lean's invariant, assembled from
its windows (files/fscontext_w1.lean and fscontext_w2.lean), lifted to
every reachable state of the abstract program, carried to the concrete
program (the adaptive lock's real bodies inlined, as the C has them)
by model/Refine.lean, and the theorems read off it, for any number of
CPUs:

* `vnode_count`: a vnode's count is the contexts' root and
  current-directory words naming it plus the references the CPUs hold
  (in an operation, in the caller's hand, or to drop).
* `freed_unnamed`, `named_live`: at count zero no word names the vnode
  and no CPU holds it; a vnode a word names is not released.
* `never_null`, `locked_set`: an allocated context's root and current
  directory are never NULL but while a CPU is filling or closing it;
  under its lock both are set.
* `get_live`: every vnode_get is of a vnode, not NULL, whose count is
  not zero.
* `context_count`: a context's count is the shares held, and the one
  in the test's box.
* `teardown_alone`: while the last put drops a context's two vnodes
  with no lock, no other CPU holds a share of it or has a stake in it.
-/

set_option warningAsError true

namespace Files.Fsc
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat}

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step progA s k v) := by
  by_cases h0 : (s.cpu k).pc < 30
  · exact inv_step_w0 s k v h h0
  by_cases h1 : (s.cpu k).pc < 60
  · exact inv_step_w1 s k v h (by omega) h1
  by_cases h2 : (s.cpu k).pc < 90
  · exact inv_step_w2 s k v h (by omega) h2
  by_cases h3 : (s.cpu k).pc < 120
  · exact inv_step_w3 s k v h (by omega) h3
  by_cases h4 : (s.cpu k).pc < 150
  · exact inv_step_w4 s k v h (by omega) h4
  by_cases h5 : (s.cpu k).pc < 180
  · exact inv_step_w5 s k v h (by omega) h5
  · exact inv_step_w6 s k v h (by omega)

theorem inv_reach {s : Sys n} (h : Reach progA (init n) s) : Inv s :=
  Reach.inv inv_init (fun s k v hs => inv_step s k v hs) h

/-! ## The concrete program

The pc map is computed from the program's one statement, as
files/fdg_cinv.lean's: the two programs are `test` over the real and the
abstract bodies, walked together; an acquire's or a release's real
body maps by the specification's tables
(concurrency/adaptive_spec.lean), everything else one to one. -/

def phiOf : Stmt → Stmt → Nat → List Nat
  | .seq a b, .seq a' b', p => phiOf a a' p ++ phiOf b b' (p + a'.size)
  | .ite _ t e, .ite _ t' e', p =>
      [p] ++ phiOf t t' (p + 1) ++ [p + 1 + t'.size] ++ phiOf e e' (p + 1 + t'.size + 1)
  | .«while» _ b, .«while» _ b', p => [p] ++ phiOf b b' (p + 1) ++ [p + 1 + b'.size]
  | .call txt b, .call _ b', p =>
      if txt.startsWith "adaptive_acquire" then acquireMap.map (· + p)
      else if txt.startsWith "adaptive_release" then releaseMap.map (· + p)
      else phiOf b b' p
  | .ghost b, .ghost b', p => phiOf b b' p
  | .block b, .block b', p => phiOf b b' p
  | s, _, p => (List.range s.size).map (· + p)

/-- The pc map, printed by `phiOf` (the `#guard` below keeps the two
together); a literal, so `decide` reads it. -/
def phiTable : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
   26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 48, 48,
   48, 48, 48, 43, 44, 44, 44, 44, 44, 44, 44, 44, 45, 46, 46, 46, 48, 48, 48, 48, 48, 48, 48, 48,
   48, 48, 48, 48, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58,
   58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 59, 60,
   61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84,
   85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106,
   108, 108, 108, 108, 108, 108, 103, 104, 104, 104, 104, 104, 104, 104, 104, 105, 106, 106, 106,
   108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 109, 110, 111, 112, 112, 112,
   112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112,
   112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121,
   122, 123, 124, 126, 126, 126, 126, 126, 126, 121, 122, 122, 122, 122, 122, 122, 122, 122, 123,
   124, 124, 124, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 127, 128, 129,
   130, 130, 130, 130, 130, 130, 130, 130, 130, 130, 130, 130, 130, 130, 130, 130, 130, 130, 130,
   130, 130, 130, 130, 130, 130, 130, 130, 130, 130, 130, 130, 130, 131, 132, 133, 134, 135, 136,
   137, 138, 139, 140, 141, 142, 143, 145, 145, 145, 145, 145, 145, 140, 141, 141, 141, 141, 141,
   141, 141, 141, 142, 143, 143, 143, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145,
   145, 146, 147, 148, 149, 149, 149, 149, 149, 149, 149, 149, 149, 149, 149, 149, 149, 149, 149,
   149, 149, 149, 149, 149, 149, 149, 149, 149, 149, 149, 149, 149, 149, 149, 149, 149, 150, 151,
   152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170,
   171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189,
   190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202]

#guard phiOf (test acquire release) (test absAcquire absRelease) 0 == phiTable

/-- The words and locals the abstract program has: the client's, and
the lock's interface (`owner`, `current`, `me`, `self`, `old`). -/
def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "owner" || w == "slot" || w == "umask" || w == "refs" ||
                      w == "vcnt" || w == "clive" || w == "box"
    keepL := fun x => x == "l" || x == "me" || x == "self" || x == "old" || x == "op" || x == "tab" ||
                      x == "nt" || x == "ok" || x == "src" || x == "f" || x == "e" || x == "bx" ||
                      x == "pt" || x == "fc" || x == "root" || x == "hv" || x == "mv" || x == "nv" ||
                      x == "pv" || x == "ov" || x == "sn"
    φ := fun p => phiTable.getD p 203 }

set_option maxRecDepth 16000 in
/-- The concrete program as a literal, so the check below reads it
rather than compiling it at every instruction. -/
def progCL : List Instr :=
  [
    .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
    .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
    .br .tt 447,   -- 2
    .choose "op" (.lit 10),   -- 3
    .br (.eq (.var "op") (.lit 0)) 26,   -- 4
    .br (.and (.eq (.var "tab") (.lit 0)) (.ne (.var "hv") (.lit 0))) 25,   -- 5
    .assign "root" (.var "hv"),   -- 6
    .choose "nt" (.lit 4),   -- 7
    .br (.ne (.var "nt") (.lit 0)) 15,   -- 8
    .cas "ok" (Ref.at "clive" (.var "nt")) (.lit 0) (.lit 1),   -- 9
    .br (.eq (.var "ok") (.lit 0)) 13,   -- 10
    .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 11
    .jmp 14,   -- 12
    .assign "nt" (.lit 0),   -- 13
    .jmp 15,   -- 14
    .br (.eq (.var "nt") (.sym "NULL" 0)) 18,   -- 15
    .jmp 23,   -- 16
    .jmp 18,   -- 17
    .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 18
    .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 0))) (.var "root"),   -- 19
    .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 20
    .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 1))) (.var "root"),   -- 21
    .store (Ref.at "umask" (.var "nt")) (.sym "022" 18),   -- 22
    .assign "tab" (.var "nt"),   -- 23
    .jmp 25,   -- 24
    .jmp 406,   -- 25
    .br (.eq (.var "op") (.lit 1)) 127,   -- 26
    .br (.ne (.var "tab") (.lit 0)) 126,   -- 27
    .assign "src" (.var "tab"),   -- 28
    .choose "nt" (.lit 4),   -- 29
    .br (.ne (.var "nt") (.lit 0)) 37,   -- 30
    .cas "ok" (Ref.at "clive" (.var "nt")) (.lit 0) (.lit 1),   -- 31
    .br (.eq (.var "ok") (.lit 0)) 35,   -- 32
    .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 33
    .jmp 36,   -- 34
    .assign "nt" (.lit 0),   -- 35
    .jmp 37,   -- 36
    .br (.eq (.var "nt") (.sym "NULL" 0)) 40,   -- 37
    .jmp 119,   -- 38
    .jmp 40,   -- 39
    .assign "l" (.var "src"),   -- 40
    .assign "me" .cpu,   -- 41
    .load "self" (Ref.at "current" (.var "me")),   -- 42
    .br .tt 79,   -- 43
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 44
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 48,   -- 45
    .jmp 79,   -- 46
    .jmp 48,   -- 47
    .load "st" (Ref.at "state" (.var "old")),   -- 48
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 52,   -- 49
    .prim "pause",   -- 50
    .jmp 78,   -- 51
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 52
    .prim "preempt_disable",   -- 53
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 54
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 55
    .br (.ne (.var "sv") (.var "tk")) 60,   -- 56
    .prim "pause",   -- 57
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 58
    .jmp 56,   -- 59
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 60
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 61
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 67,   -- 62
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 63
    .prim "preempt_enable",   -- 64
    .jmp 79,   -- 65
    .jmp 78,   -- 66
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 67
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 68
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 69
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 70
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 71
    .load "st2" (Ref.at "state" (.var "self")),   -- 72
    .br (.eq (.var "st2") (.lit 0)) 77,   -- 73
    .prim "pause",   -- 74
    .load "st2" (Ref.at "state" (.var "self")),   -- 75
    .jmp 73,   -- 76
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 77
    .jmp 43,   -- 78
    .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.lit 2)) (.lit 0))),   -- 79
    .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 80
    .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 0))) (.var "f"),   -- 81
    .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.lit 2)) (.lit 1))),   -- 82
    .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 83
    .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 1))) (.var "f"),   -- 84
    .load "e" (Ref.at "umask" (.var "src")),   -- 85
    .store (Ref.at "umask" (.var "nt")) (.var "e"),   -- 86
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 87
    .load "w" (Ref.at "waiters" (.var "l")),   -- 88
    .br (.eq (.var "w") (.lit 0)) 92,   -- 89
    .jmp 119,   -- 90
    .jmp 92,   -- 91
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 92
    .prim "preempt_disable",   -- 93
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 94
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 95
    .br (.ne (.var "sv") (.var "tk")) 100,   -- 96
    .prim "pause",   -- 97
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 98
    .jmp 96,   -- 99
    .choose "more" (.lit 2),   -- 100
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 101
    .br (.eq (.var "cnt") (.lit 0)) 104,   -- 102
    .jmp 114,   -- 103
    .choose "t" (.lit 9),   -- 104
    .load "m" (Ref.at "onts" (.var "t")),   -- 105
    .br (.ne (.var "m") (.var "l")) 110,   -- 106
    .choose "t" (.lit 9),   -- 107
    .load "m" (Ref.at "onts" (.var "t")),   -- 108
    .jmp 106,   -- 109
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 110
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 111
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 112
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 113
    .br (.eq (.var "more") (.lit 0)) 117,   -- 114
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 115
    .jmp 117,   -- 116
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 117
    .prim "preempt_enable",   -- 118
    .br (.ne (.var "nt") (.lit 0)) 125,   -- 119
    .cas "bx" (Ref.scalar "box") (.lit 0) (.var "nt"),   -- 120
    .br (.ne (.var "bx") (.lit 0)) 124,   -- 121
    .assign "pt" (.var "nt"),   -- 122
    .jmp 124,   -- 123
    .jmp 125,   -- 124
    .jmp 126,   -- 125
    .jmp 406,   -- 126
    .br (.eq (.var "op") (.lit 2)) 137,   -- 127
    .br (.ne (.var "tab") (.lit 0)) 136,   -- 128
    .assign "fc" (.var "tab"),   -- 129
    .fetchAdd "_" (Ref.at "refs" (.var "fc")) (.lit 1),   -- 130
    .cas "bx" (Ref.scalar "box") (.lit 0) (.var "tab"),   -- 131
    .br (.ne (.var "bx") (.lit 0)) 135,   -- 132
    .assign "pt" (.var "tab"),   -- 133
    .jmp 135,   -- 134
    .jmp 136,   -- 135
    .jmp 406,   -- 136
    .br (.eq (.var "op") (.lit 3)) 142,   -- 137
    .br (.eq (.var "tab") (.lit 0)) 141,   -- 138
    .xchg "tab" (Ref.scalar "box") (.lit 0),   -- 139
    .jmp 141,   -- 140
    .jmp 406,   -- 141
    .br (.eq (.var "op") (.lit 4)) 148,   -- 142
    .br (.ne (.var "tab") (.lit 0)) 147,   -- 143
    .assign "pt" (.var "tab"),   -- 144
    .assign "tab" (.lit 0),   -- 145
    .jmp 147,   -- 146
    .jmp 406,   -- 147
    .br (.eq (.var "op") (.lit 5)) 158,   -- 148
    .br (.eq (.var "hv") (.lit 0)) 157,   -- 149
    .choose "mv" (.lit 3),   -- 150
    .assign "mv" (.add (.var "mv") (.lit 1)),   -- 151
    .cas "ok" (Ref.at "vcnt" (.var "mv")) (.lit 0) (.lit 1),   -- 152
    .br (.eq (.var "ok") (.lit 0)) 156,   -- 153
    .assign "hv" (.var "mv"),   -- 154
    .jmp 156,   -- 155
    .jmp 157,   -- 156
    .jmp 406,   -- 157
    .br (.eq (.var "op") (.lit 6)) 237,   -- 158
    .br (.and (.ne (.var "tab") (.lit 0)) (.eq (.var "hv") (.lit 0))) 236,   -- 159
    .assign "fc" (.var "tab"),   -- 160
    .assign "l" (.var "fc"),   -- 161
    .assign "me" .cpu,   -- 162
    .load "self" (Ref.at "current" (.var "me")),   -- 163
    .br .tt 200,   -- 164
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 165
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 169,   -- 166
    .jmp 200,   -- 167
    .jmp 169,   -- 168
    .load "st" (Ref.at "state" (.var "old")),   -- 169
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 173,   -- 170
    .prim "pause",   -- 171
    .jmp 199,   -- 172
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 173
    .prim "preempt_disable",   -- 174
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 175
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 176
    .br (.ne (.var "sv") (.var "tk")) 181,   -- 177
    .prim "pause",   -- 178
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 179
    .jmp 177,   -- 180
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 181
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 182
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 188,   -- 183
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 184
    .prim "preempt_enable",   -- 185
    .jmp 200,   -- 186
    .jmp 199,   -- 187
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 188
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 189
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 190
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 191
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 192
    .load "st2" (Ref.at "state" (.var "self")),   -- 193
    .br (.eq (.var "st2") (.lit 0)) 198,   -- 194
    .prim "pause",   -- 195
    .load "st2" (Ref.at "state" (.var "self")),   -- 196
    .jmp 194,   -- 197
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 198
    .jmp 164,   -- 199
    .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))),   -- 200
    .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 201
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 202
    .load "w" (Ref.at "waiters" (.var "l")),   -- 203
    .br (.eq (.var "w") (.lit 0)) 207,   -- 204
    .jmp 234,   -- 205
    .jmp 207,   -- 206
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 207
    .prim "preempt_disable",   -- 208
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 209
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 210
    .br (.ne (.var "sv") (.var "tk")) 215,   -- 211
    .prim "pause",   -- 212
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 213
    .jmp 211,   -- 214
    .choose "more" (.lit 2),   -- 215
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 216
    .br (.eq (.var "cnt") (.lit 0)) 219,   -- 217
    .jmp 229,   -- 218
    .choose "t" (.lit 9),   -- 219
    .load "m" (Ref.at "onts" (.var "t")),   -- 220
    .br (.ne (.var "m") (.var "l")) 225,   -- 221
    .choose "t" (.lit 9),   -- 222
    .load "m" (Ref.at "onts" (.var "t")),   -- 223
    .jmp 221,   -- 224
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 225
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 226
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 227
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 228
    .br (.eq (.var "more") (.lit 0)) 232,   -- 229
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 230
    .jmp 232,   -- 231
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 232
    .prim "preempt_enable",   -- 233
    .assign "hv" (.var "f"),   -- 234
    .jmp 236,   -- 235
    .jmp 406,   -- 236
    .br (.eq (.var "op") (.lit 7)) 316,   -- 237
    .br (.and (.ne (.var "tab") (.lit 0)) (.eq (.var "hv") (.lit 0))) 315,   -- 238
    .assign "fc" (.var "tab"),   -- 239
    .assign "l" (.var "fc"),   -- 240
    .assign "me" .cpu,   -- 241
    .load "self" (Ref.at "current" (.var "me")),   -- 242
    .br .tt 279,   -- 243
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 244
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 248,   -- 245
    .jmp 279,   -- 246
    .jmp 248,   -- 247
    .load "st" (Ref.at "state" (.var "old")),   -- 248
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 252,   -- 249
    .prim "pause",   -- 250
    .jmp 278,   -- 251
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 252
    .prim "preempt_disable",   -- 253
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 254
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 255
    .br (.ne (.var "sv") (.var "tk")) 260,   -- 256
    .prim "pause",   -- 257
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 258
    .jmp 256,   -- 259
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 260
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 261
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 267,   -- 262
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 263
    .prim "preempt_enable",   -- 264
    .jmp 279,   -- 265
    .jmp 278,   -- 266
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 267
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 268
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 269
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 270
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 271
    .load "st2" (Ref.at "state" (.var "self")),   -- 272
    .br (.eq (.var "st2") (.lit 0)) 277,   -- 273
    .prim "pause",   -- 274
    .load "st2" (Ref.at "state" (.var "self")),   -- 275
    .jmp 273,   -- 276
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 277
    .jmp 243,   -- 278
    .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 0))),   -- 279
    .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 280
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 281
    .load "w" (Ref.at "waiters" (.var "l")),   -- 282
    .br (.eq (.var "w") (.lit 0)) 286,   -- 283
    .jmp 313,   -- 284
    .jmp 286,   -- 285
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 286
    .prim "preempt_disable",   -- 287
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 288
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 289
    .br (.ne (.var "sv") (.var "tk")) 294,   -- 290
    .prim "pause",   -- 291
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 292
    .jmp 290,   -- 293
    .choose "more" (.lit 2),   -- 294
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 295
    .br (.eq (.var "cnt") (.lit 0)) 298,   -- 296
    .jmp 308,   -- 297
    .choose "t" (.lit 9),   -- 298
    .load "m" (Ref.at "onts" (.var "t")),   -- 299
    .br (.ne (.var "m") (.var "l")) 304,   -- 300
    .choose "t" (.lit 9),   -- 301
    .load "m" (Ref.at "onts" (.var "t")),   -- 302
    .jmp 300,   -- 303
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 304
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 305
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 306
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 307
    .br (.eq (.var "more") (.lit 0)) 311,   -- 308
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 309
    .jmp 311,   -- 310
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 311
    .prim "preempt_enable",   -- 312
    .assign "hv" (.var "f"),   -- 313
    .jmp 315,   -- 314
    .jmp 406,   -- 315
    .br (.eq (.var "op") (.lit 8)) 402,   -- 316
    .br (.and (.ne (.var "tab") (.lit 0)) (.ne (.var "hv") (.lit 0))) 401,   -- 317
    .assign "fc" (.var "tab"),   -- 318
    .assign "nv" (.var "hv"),   -- 319
    .assign "l" (.var "fc"),   -- 320
    .assign "me" .cpu,   -- 321
    .load "self" (Ref.at "current" (.var "me")),   -- 322
    .br .tt 359,   -- 323
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 324
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 328,   -- 325
    .jmp 359,   -- 326
    .jmp 328,   -- 327
    .load "st" (Ref.at "state" (.var "old")),   -- 328
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 332,   -- 329
    .prim "pause",   -- 330
    .jmp 358,   -- 331
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 332
    .prim "preempt_disable",   -- 333
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 334
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 335
    .br (.ne (.var "sv") (.var "tk")) 340,   -- 336
    .prim "pause",   -- 337
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 338
    .jmp 336,   -- 339
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 340
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 341
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 347,   -- 342
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 343
    .prim "preempt_enable",   -- 344
    .jmp 359,   -- 345
    .jmp 358,   -- 346
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 347
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 348
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 349
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 350
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 351
    .load "st2" (Ref.at "state" (.var "self")),   -- 352
    .br (.eq (.var "st2") (.lit 0)) 357,   -- 353
    .prim "pause",   -- 354
    .load "st2" (Ref.at "state" (.var "self")),   -- 355
    .jmp 353,   -- 356
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 357
    .jmp 323,   -- 358
    .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))),   -- 359
    .store (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))) (.var "nv"),   -- 360
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 361
    .load "w" (Ref.at "waiters" (.var "l")),   -- 362
    .br (.eq (.var "w") (.lit 0)) 366,   -- 363
    .jmp 393,   -- 364
    .jmp 366,   -- 365
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 366
    .prim "preempt_disable",   -- 367
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 368
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 369
    .br (.ne (.var "sv") (.var "tk")) 374,   -- 370
    .prim "pause",   -- 371
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 372
    .jmp 370,   -- 373
    .choose "more" (.lit 2),   -- 374
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 375
    .br (.eq (.var "cnt") (.lit 0)) 378,   -- 376
    .jmp 388,   -- 377
    .choose "t" (.lit 9),   -- 378
    .load "m" (Ref.at "onts" (.var "t")),   -- 379
    .br (.ne (.var "m") (.var "l")) 384,   -- 380
    .choose "t" (.lit 9),   -- 381
    .load "m" (Ref.at "onts" (.var "t")),   -- 382
    .jmp 380,   -- 383
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 384
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 385
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 386
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 387
    .br (.eq (.var "more") (.lit 0)) 391,   -- 388
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 389
    .jmp 391,   -- 390
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 391
    .prim "preempt_enable",   -- 392
    .load "ov" (Ref.at "vcnt" (.var "f")),   -- 393
    .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 394
    .br (.ne (.var "sn") (.var "ov")) 399,   -- 395
    .assign "ov" (.var "sn"),   -- 396
    .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 397
    .jmp 395,   -- 398
    .assign "hv" (.lit 0),   -- 399
    .jmp 401,   -- 400
    .jmp 406,   -- 401
    .br (.ne (.var "hv") (.lit 0)) 406,   -- 402
    .assign "pv" (.var "hv"),   -- 403
    .assign "hv" (.lit 0),   -- 404
    .jmp 406,   -- 405
    .br (.ne (.var "pt") (.lit 0)) 436,   -- 406
    .assign "fc" (.var "pt"),   -- 407
    .load "ov" (Ref.at "refs" (.var "fc")),   -- 408
    .cas "sn" (Ref.at "refs" (.var "fc")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 409
    .br (.ne (.var "sn") (.var "ov")) 414,   -- 410
    .assign "ov" (.var "sn"),   -- 411
    .cas "sn" (Ref.at "refs" (.var "fc")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 412
    .jmp 410,   -- 413
    .br (.ne (.var "ov") (.lit 1)) 417,   -- 414
    .jmp 434,   -- 415
    .jmp 417,   -- 416
    .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 0))),   -- 417
    .store (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 0))) (.sym "NULL" 0),   -- 418
    .load "ov" (Ref.at "vcnt" (.var "f")),   -- 419
    .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 420
    .br (.ne (.var "sn") (.var "ov")) 425,   -- 421
    .assign "ov" (.var "sn"),   -- 422
    .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 423
    .jmp 421,   -- 424
    .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))),   -- 425
    .store (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))) (.sym "NULL" 0),   -- 426
    .load "ov" (Ref.at "vcnt" (.var "f")),   -- 427
    .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 428
    .br (.ne (.var "sn") (.var "ov")) 433,   -- 429
    .assign "ov" (.var "sn"),   -- 430
    .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 431
    .jmp 429,   -- 432
    .xchg "_" (Ref.at "clive" (.var "fc")) (.lit 0),   -- 433
    .assign "pt" (.lit 0),   -- 434
    .jmp 436,   -- 435
    .br (.ne (.var "pv") (.lit 0)) 446,   -- 436
    .assign "f" (.var "pv"),   -- 437
    .load "ov" (Ref.at "vcnt" (.var "f")),   -- 438
    .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 439
    .br (.ne (.var "sn") (.var "ov")) 444,   -- 440
    .assign "ov" (.var "sn"),   -- 441
    .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 442
    .jmp 440,   -- 443
    .assign "pv" (.lit 0),   -- 444
    .jmp 446,   -- 445
    .jmp 2   -- 446
  ]

set_option maxRecDepth 100000 in
theorem progC_eq : progC = progCL := by decide

set_option maxRecDepth 100000 in
theorem respects_ok : respects rmap progA = true := by decide

/-- `simOK`'s test at one concrete pc, over the literals. -/
def simAt (p : Nat) : Bool :=
  match progCL[p]? with
  | some ins => stutterOK rmap p ins || matchOK rmap progAL p ins
  | none => true

/-! The check in chunks of a hundred pcs, each its own kernel
evaluation, so no one of them holds the whole program's terms. -/

set_option maxRecDepth 100000 in
theorem sim_chunk0 : (List.range' 0 100).all simAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk1 : (List.range' 100 100).all simAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk2 : (List.range' 200 100).all simAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk3 : (List.range' 300 100).all simAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk4 : (List.range' 400 47).all simAt = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sim_ok : simOK rmap progC progA = true := by
  rw [progC_eq, progA_eq]
  unfold simOK
  rw [List.all_eq_true]
  intro p hp
  have hp' : p < 447 := by
    have := List.mem_range.1 hp
    have e : progCL.length = 447 := by decide +kernel
    omega
  show simAt p = true
  have hmem : ∀ lo len, lo ≤ p → p < lo + len → p ∈ List.range' lo len := fun lo len h1 h2 =>
    List.mem_range'_1.2 ⟨h1, h2⟩
  by_cases h0 : p < 100
  · exact List.all_eq_true.1 sim_chunk0 p (hmem 0 100 (by omega) (by omega))
  by_cases h1 : p < 200
  · exact List.all_eq_true.1 sim_chunk1 p (hmem 100 100 (by omega) (by omega))
  by_cases h2 : p < 300
  · exact List.all_eq_true.1 sim_chunk2 p (hmem 200 100 (by omega) (by omega))
  by_cases h3 : p < 400
  · exact List.all_eq_true.1 sim_chunk3 p (hmem 300 100 (by omega) (by omega))
  · exact List.all_eq_true.1 sim_chunk4 p (hmem 400 47 (by omega) (by omega))

/-! ## The theorems, read off the concrete program

A concrete CPU is read through the pc map (`rmap.abs`): its role, and so
the references it holds, are those of the abstract pc it stands at. -/

/-- The roles read kept locals only, so the projection does not move
them: by computation (a `simp` would rewrite the conditions and not
their instances). -/
theorem heldV_proj (c : Cpu) : heldV (rmap.proj c) = heldV c := rfl
theorem heldC_proj (c : Cpu) : heldC (rmap.proj c) = heldC c := rfl
theorem stake_proj (c : Cpu) (t : Nat) : stake (rmap.proj c) t ↔ stake c t := Iff.rfl
theorem tearing_proj (c : Cpu) : tearing (rmap.proj c) ↔ tearing c := Iff.rfl

/-- Every state the C reaches is, through the map, one the proof covers. -/
theorem refines {s : Sys n} (h : Reach progC (init n) s) :
    ∃ s', Inv s' ∧ (∀ w i, rmap.keepW w = true → s.g w i = s'.g w i) ∧
      ∀ c, rmap.abs (s.cpu c) = rmap.proj (s'.cpu c) := by
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok rfl h
  exact ⟨s', inv_reach hr, fun w i hw => refines_word rmap he hw i,
    fun c => congrArg (fun t => t.cpu c) he⟩

theorem refines_local' {s s' : Sys n} (hc : ∀ c, rmap.abs (s.cpu c) = rmap.proj (s'.cpu c)) (c : Fin n)
    (x : String) (hx : rmap.keepL x = true) : (s.cpu c).l x = (s'.cpu c).l x := by
  have := congrArg (fun q => q.l x) (hc c)
  simpa [RMap.abs, RMap.proj, RMap.locals, hx] using this

theorem slots_eq {s s' : Sys n} (hw : ∀ w i, rmap.keepW w = true → s.g w i = s'.g w i) (x : Nat) :
    countBelow s.g "slot" x SB = countBelow s'.g "slot" x SB :=
  countBelow_congr SB (fun j _ => hw "slot" j rfl)

/-- The vnode count, as the C has it: a vnode's count is the number
of contexts' root and current-directory words naming it,
plus the references the CPUs hold (in an operation, or the caller's). -/
theorem vnode_count {s : Sys n} (h : Reach progC (init n) s) (x : Nat) (hx : 1 ≤ x) :
    s.g "vcnt" x = countBelow s.g "slot" x SB + cpuSum s.cpu (fun c => (heldV (rmap.abs c)).count x) := by
  obtain ⟨s', hi, hw, hc⟩ := refines h
  rw [hw "vcnt" x rfl, slots_eq hw x, hi.vcount x hx]
  congr 1
  exact (cpuSum_congr (fun c => by simp only [hc c, heldV_proj])).symm

/-- A vnode is released exactly when the last reference goes: with its
count at zero no slot names it and no CPU holds it. -/
theorem freed_unnamed {s : Sys n} (h : Reach progC (init n) s) (x : Nat) (hx : 1 ≤ x)
    (hz : s.g "vcnt" x = 0) :
    (∀ j, j < SB → s.g "slot" j ≠ x) ∧ ∀ c, x ∉ heldV (rmap.abs (s.cpu c)) := by
  have e := vnode_count h x hx
  refine ⟨fun j hj hs => ?_, fun c hm => ?_⟩
  · have := countBelow_pos s.g "slot" x SB j hj hs; omega
  · have h1 := cpuSum_ge s.cpu (fun c => (heldV (rmap.abs c)).count x) c
    have h2 : 1 ≤ (heldV (rmap.abs (s.cpu c))).count x := count_pos_of_mem hm
    omega

/-- While a slot names a vnode, the vnode is not released. -/
theorem named_live {s : Sys n} (h : Reach progC (init n) s) (x : Nat) (hx : 1 ≤ x) (j : Nat) (hj : j < SB)
    (hs : s.g "slot" j = x) : 1 ≤ s.g "vcnt" x := by
  have e := vnode_count h x hx
  have := countBelow_pos s.g "slot" x SB j hj hs; omega

/-- The share count: a context's count is the shares held, and the one in
the test's mailbox. -/
theorem context_count {s : Sys n} (h : Reach progC (init n) s) (t : Nat) (ht : 1 ≤ t) :
    s.g "refs" t = (if s.g "box" 0 = t then 1 else 0) + cpuSum s.cpu (fun c => (heldC (rmap.abs c)).count t) := by
  obtain ⟨s', hi, hw, hc⟩ := refines h
  rw [hw "refs" t rfl, hw "box" 0 rfl, hi.ccount t ht]
  congr 1
  exact (cpuSum_congr (fun c => by simp only [hc c, heldC_proj])).symm

/-- The last put closes the context alone: while a CPU closes it (with no
lock), no other CPU holds a share of it, has a stake in it (its lock, a
fill of it, its allocation), or can take it from the mailbox. -/
theorem teardown_alone {s : Sys n} (h : Reach progC (init n) s) (c : Fin n) (t : Nat)
    (ht : tearing (rmap.abs (s.cpu c))) (et : (s.cpu c).l "fc" = t) :
    s.g "box" 0 ≠ t ∧ ∀ c', c' ≠ c →
      (heldC (rmap.abs (s.cpu c'))).count t = 0 ∧ ¬ stake (rmap.abs (s.cpu c')) t := by
  obtain ⟨s', hi, hw, hc⟩ := refines h
  rw [hc c, tearing_proj] at ht
  have et' : (s'.cpu c).l "fc" = t := by
    have := congrArg (fun q => q.l "fc") (hc c)
    simp [RMap.abs, RMap.proj, RMap.locals, rmap] at this; rw [← this]; exact et
  have h1 : 1 ≤ t := (hi.stake_live c (et' ▸ stake_tear ht)).1
  have r0 := ((hi.glob c).tdTop ht).1
  rw [et'] at r0
  have e := hi.ccount t h1
  refine ⟨fun hb => ?_, fun c' hne => ⟨?_, fun hs => ?_⟩⟩
  · rw [hw "box" 0 rfl] at hb; simp [hb] at e; omega
  · rw [hc c', heldC_proj]
    have := cpuSum_ge s'.cpu (fun c => (heldC c).count t) c'
    omega
  · rw [hc c', stake_proj] at hs
    exact hi.excl c c' t (Ne.symm hne) (et' ▸ stake_tear ht) hs

theorem fillStake_proj (c : Cpu) (t : Nat) : fillStake (rmap.proj c) t ↔ fillStake c t := Iff.rfl
theorem holdsL_proj (c : Cpu) : holdsL (rmap.proj c) ↔ holdsL c := Iff.rfl

/-- An allocated context's root and current directory are never NULL,
but while a CPU is filling it (new, copy) or closing it (the last
put). -/
theorem never_null {s : Sys n} (h : Reach progC (init n) s) (t : Nat) (h1 : 1 ≤ t) (hb : t ≤ NC)
    (hl : s.g "clive" t = 1) :
    (∃ c, fillStake (rmap.abs (s.cpu c)) t) ∨
    (s.g "slot" (t * 2) ≠ 0 ∧ s.g "slot" (t * 2 + 1) ≠ 0) := by
  obtain ⟨s', hi, hw, hc⟩ := refines h
  rcases hi.nz t h1 hb (by rw [← hw "clive" t rfl]; exact hl) with ⟨c, hf⟩ | hf
  · exact Or.inl ⟨c, by rw [hc c, fillStake_proj]; exact hf⟩
  · exact Or.inr ⟨by rw [hw "slot" _ rfl]; exact hf.1, by rw [hw "slot" _ rfl]; exact hf.2⟩

/-- Under a context's lock both its words name a vnode: what the copy,
the two reads and the set find there. -/
theorem locked_set {s : Sys n} (h : Reach progC (init n) s) (c : Fin n)
    (hh : holdsL (rmap.abs (s.cpu c))) :
    s.g "slot" ((s.cpu c).l "l" * 2) ≠ 0 ∧ s.g "slot" ((s.cpu c).l "l" * 2 + 1) ≠ 0 := by
  obtain ⟨s', hi, hw, hc⟩ := refines h
  rw [hc c, holdsL_proj] at hh
  have := hi.locked_full c hh
  rw [refines_local' hc c "l" rfl, hw "slot" _ rfl, hw "slot" _ rfl]
  exact this

/-- Every vnode_get is of a vnode not released: new's two are of the
vnode in the caller's hand; the copy's and the two reads' are of the
vnode the word under the lock names, which is one. -/
theorem get_live {s : Sys n} (h : Reach progC (init n) s) (c : Fin n) :
    (((rmap.abs (s.cpu c)).pc = 18 ∨ (rmap.abs (s.cpu c)).pc = 20) →
      1 ≤ s.g "vcnt" ((s.cpu c).l "root")) ∧
    (((rmap.abs (s.cpu c)).pc = 50 ∨ (rmap.abs (s.cpu c)).pc = 53 ∨ (rmap.abs (s.cpu c)).pc = 110 ∨
        (rmap.abs (s.cpu c)).pc = 128) →
      (s.cpu c).l "f" ≠ 0 ∧ 1 ≤ s.g "vcnt" ((s.cpu c).l "f")) := by
  obtain ⟨s', hi, hw, hc⟩ := refines h
  have hl := hi.loc c
  have hg := hi.glob c
  rw [hc c]
  simp only [RMap.proj]
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · have er : (s.cpu c).l "root" = (s'.cpu c).l "root" := refines_local' hc c "root" rfl
    rw [er, hw "vcnt" _ rfl, hl.rootHv (by omega)]
    have hnz := hl.hvNZ (by omega)
    have hm : 1 ≤ (heldV (s'.cpu c)).count ((s'.cpu c).l "hv") := by
      apply count_pos_of_mem
      have hmv : ¬ ((148 ≤ (s'.cpu c).pc ∧ (s'.cpu c).pc ≤ 155) ∨ (s'.cpu c).pc = 160) := by omega
      simp [heldV, hmv]
    have := hi.vnodes_ge (x := (s'.cpu c).l "hv") (by omega) c
    omega
  · have ef : (s.cpu c).l "f" = (s'.cpu c).l "f" := refines_local' hc c "f" rfl
    have hf := hl.fNZ (by omega)
    rw [ef, hw "vcnt" _ rfl]
    refine ⟨hf, ?_⟩
    have e := hi.vcount ((s'.cpu c).l "f") (by omega)
    have key : ∃ j, j < SB ∧ s'.g "slot" j = (s'.cpu c).l "f" := by
      rcases hp with hp | hp | hp | hp
      · exact ⟨_, by have := hl.bSrc; unfold SB; unfold NC at *; omega, hg.cpS0 hp⟩
      · exact ⟨_, by have := hl.bSrc; unfold SB; unfold NC at *; omega, hg.cpS1 hp⟩
      · exact ⟨_, by have := hl.bFc; unfold SB; unfold NC at *; omega, hg.cwF hp⟩
      · exact ⟨_, by have := hl.bFc; unfold SB; unfold NC at *; omega, hg.rtF hp⟩
    obtain ⟨j, hj, hs⟩ := key
    have := countBelow_pos s'.g "slot" _ SB j hj hs; omega

/-- info: 'Files.Fsc.vnode_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vnode_count
/-- info: 'Files.Fsc.freed_unnamed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms freed_unnamed
/-- info: 'Files.Fsc.context_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms context_count
/-- info: 'Files.Fsc.teardown_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms teardown_alone
/-- info: 'Files.Fsc.get_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms get_live
/-- info: 'Files.Fsc.never_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms never_null
/-- info: 'Files.Fsc.locked_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms locked_set

end Files.Fsc
