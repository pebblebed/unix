-- Copyright 2026 Pebblebed Management Company, LLC.
import files.unixname_inv

/-!
# files/unixname_step.lean

The step theorem of files/unixname.lean's program: `Inv` (files/
unixname_inv.lean) is kept by every instruction of every CPU, and so
holds of every state reached. Written by files/unixname_mkstep.py: a
case an instruction, by the macro of the instruction's kind, and by
hand (the script's CUSTOM) where a record's word or a cell is
written or a fact of the table is first had.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Unixname
open Model

variable {n : Nat}


set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_0 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 0 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 20) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 0 .. 20 with hp
  · omega
  · step_simp hp prog_eq
    refine Inv.lockw h k _ "current" _ _ (Or.inr rfl) rfl ?_ (fun _ => rfl) (fun e => absurd e (by decide)) ?_
    · ecl hp
    · hsame hp      -- 0
  · mloc hp      -- 1
  · mbr hp      -- 2
  · mloc hp      -- 3
  · mbr hp      -- 4
  · mbr hp      -- 5
  · mloc hp      -- 6
  · mloc hp      -- 7
  · mbr hp      -- 8
  · step_simp hp prog_eq
    by_cases hc : s.g "nst" ((s.cpu k).l "r") = 0
    · simp only [hc, ite_true]
      have htok := (h.cpu k).tokv (by omega)
      have hd := h.dead _ hc
      refine Inv.nstw h k _ _ _ rfl (Or.inl ⟨hc, by omega⟩) ?_ ?_
      · ecl hp
      · hsame hp
    · simp only [hc, ite_false]
      mq hp      -- 9
  · mbr hp      -- 10
  · mloc hp      -- 11
  · mloc hp      -- 12
  · mloc hp      -- 13
  · mloc hp      -- 14
  · mloc hp      -- 15
  · mbr hp      -- 16
  · mloc hp      -- 17
  · mloc hp      -- 18
  · mloc hp      -- 19
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_20 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 20 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 40) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 20 .. 40 with hp
  · omega
  · mloc hp      -- 20
  · mloc hp      -- 21
  · mbr hp      -- 22
  · macq hp      -- 23
  · mbr hp      -- 24
  · mloc hp      -- 25
  · mloc hp      -- 26
  · mloc hp      -- 27
  · mloc hp      -- 28
  · mlocw hp (have n1 := noKey.one s.g ((s.cpu k).l "key"))      -- 29
  · mbrw hp (have m1 : (s.cpu k).l "dup" = 0 → ¬ (s.cpu k).l "j" < 65 → noKey s.g ((s.cpu k).l "key") 65 :=
      fun hd hj => ((h.cpu k).bsl (by omega) hd).mono (by omega))      -- 30
  · mloc hp      -- 31
  · mbrw hp (have m1 : (s.cpu k).l "dup" = 0 → ¬ (s.cpu k).l "k2" = (s.cpu k).l "key" →
        noKey s.g ((s.cpu k).l "key") ((s.cpu k).l "j" + 1) :=
      fun hd hk => ((h.cpu k).bsl (by omega) hd).succ (by rw [← (h.cpu k).bk hp]; exact hk))      -- 32
  · mloc hp      -- 33
  · mloc hp      -- 34
  · mloc hp      -- 35
  · mloc hp      -- 36
  · mbr hp      -- 37
  · mloc hp      -- 38
  · mloc hp      -- 39
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_40 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 40 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 60) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 40 .. 60 with hp
  · omega
  · step_simp hp prog_eq
    have ho := ((h.cpu k).own (by simp [ownP, hp]) ((h.cpu k).rnz0 (by omega))).1
    refine Inv.nkw h k _ _ _ rfl (Or.inl (by simp [heldP, hp])) ho (Or.inr ((h.cpu k).b40 hp)) ?_ ?_
    · ecl hp
    · hsame hp      -- 40
  · mloc hp      -- 41
  · mrel hp      -- 42
  · mbr hp      -- 43
  · step_simp hp prog_eq
    have hr := (h.cpu k).rnz0 (by omega)
    have ho := ((h.cpu k).own (by simp [ownP, hp]) hr).1
    have hf := (h.cpu k).fresh (by simp [freshP, hp]) hr
    refine Inv.nstw h k _ _ _ rfl (Or.inr ⟨ho, hf.1, hf.2.1, hf.2.2⟩) ?_ ?_
    · ecl hp
    · hsame hp      -- 44
  · mloc hp      -- 45
  · mloc hp      -- 46
  · mloc hp      -- 47
  · mloc hp      -- 48
  · mloc hp      -- 49
  · mbr hp      -- 50
  · mbr hp      -- 51
  · mloc hp      -- 52
  · mloc hp      -- 53
  · mbr hp      -- 54
  · mloc hp      -- 55
  · mloc hp      -- 56
  · step_simp hp prog_eq
    obtain ⟨e1, e2⟩ := (h.cpu k).rh (by omega)
    have ho := ((h.cpu k).ownh e2).1
    rw [← e1] at ho
    refine Inv.nbw h k _ _ _ rfl ho ?_ ?_
    · ecl hp
    · hsame hp      -- 57
  · mloc hp      -- 58
  · mloc hp      -- 59
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_60 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 60 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 80) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 60 .. 80 with hp
  · omega
  · mbr hp      -- 60
  · mbr hp      -- 61
  · mloc hp      -- 62
  · mloc hp      -- 63
  · mloc hp      -- 64
  · mloc hp      -- 65
  · mloc hp      -- 66
  · mbr hp      -- 67
  · macq hp      -- 68
  · mbr hp      -- 69
  · mloc hp      -- 70
  · mloc hp      -- 71
  · mloc hp      -- 72
  · step_simp hp prog_eq
    have ho := ((h.cpu k).own (by simp [ownP, hp]) ((h.cpu k).crn (by omega))).1
    refine Inv.nkw h k _ _ _ rfl (Or.inl (by simp [heldP, hp])) ho (Or.inl rfl) ?_ ?_
    · ecl hp
    · hsame hp      -- 73
  · step_simp hp prog_eq
    have ho := ((h.cpu k).own (by simp [ownP, hp]) ((h.cpu k).crn (by omega))).1
    refine Inv.nbw h k _ _ _ rfl ho ?_ ?_
    · ecl hp
    · hsame hp      -- 74
  · mrel hp      -- 75
  · mloc hp      -- 76
  · mloc hp      -- 77
  · mlocw hp (have z1 := clearTo.zero s.g ((s.cpu k).l "r"))      -- 78
  · mbrw hp (have m1 : ¬ (s.cpu k).l "j" < 32 → emptyR s.g ((s.cpu k).l "r") :=
      fun hj => ((h.cpu k).dlt (by omega)).all (by omega))      -- 79
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_80 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 80 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 100) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 80 .. 100 with hp
  · omega
  · step_simp hp prog_eq
    have ho := ((h.cpu k).own (by simp [ownP, hp]) ((h.cpu k).crn (by omega))).2
    have hj := (h.cpu k).dj (by omega)
    have hd := ((h.cpu k).dlt (by omega)).step
    refine Inv.qw h k _ _ _ rfl (by omega) (Or.inl rfl) (Or.inl rfl) ?_ ?_
    · ecl hp
    · intro x hx
      by_cases he : s.g "q" ((s.cpu k).l "r" * 32 + (s.cpu k).l "j") = x <;> hcore hp      -- 80
  · mbr hp      -- 81
  · mloc hp      -- 82
  · mloc hp      -- 83
  · mloc hp      -- 84
  · mloc hp      -- 85
  · mbr hp      -- 86
  · mloc hp      -- 87
  · mloc hp      -- 88
  · mcas hp (s.g "refs" ((s.cpu k).l "g") = (s.cpu k).l "ov") ((s.cpu k).l "g")      -- 89
  · mbr hp      -- 90
  · mloc hp      -- 91
  · mcas hp (s.g "refs" ((s.cpu k).l "g") = (s.cpu k).l "ov") ((s.cpu k).l "g")      -- 92
  · mloc hp      -- 93
  · mloc hp      -- 94
  · mlocw hp (have z1 := clearTo.zero s.g ((s.cpu k).l "r"))      -- 95
  · mbrw hp (have m1 : ¬ (s.cpu k).l "j" < 32 → emptyR s.g ((s.cpu k).l "r") :=
      fun hj => ((h.cpu k).dlt (by omega)).all (by omega))      -- 96
  · step_simp hp prog_eq
    have ho := ((h.cpu k).own (by simp [ownP, hp]) ((h.cpu k).crn (by omega))).2
    have hj := (h.cpu k).dj (by omega)
    have hd := ((h.cpu k).dlt (by omega)).step
    refine Inv.qw h k _ _ _ rfl (by omega) (Or.inl rfl) (Or.inl rfl) ?_ ?_
    · ecl hp
    · intro x hx
      by_cases he : s.g "q" ((s.cpu k).l "r" * 32 + (s.cpu k).l "j") = x <;> hcore hp      -- 97
  · mbr hp      -- 98
  · mloc hp      -- 99
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_100 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 100 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 120) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 100 .. 120 with hp
  · omega
  · mloc hp      -- 100
  · mloc hp      -- 101
  · mloc hp      -- 102
  · mloc hp      -- 103
  · step_simp hp prog_eq
    have ho := ((h.cpu k).own (by simp [ownP, hp]) ((h.cpu k).crn (by omega))).1
    refine Inv.nstw h k _ _ _ rfl
      (Or.inr ⟨ho, (h.cpu k).ck0 (by omega), (h.cpu k).cb0 (by omega), (h.cpu k).d104 hp⟩) ?_ ?_
    · ecl hp
    · hsame hp      -- 104
  · mloc hp      -- 105
  · mloc hp      -- 106
  · mbr hp      -- 107
  · mbr hp      -- 108
  · mloc hp      -- 109
  · mbr hp      -- 110
  · mcas hp (s.g "refs" ((s.cpu k).l "p") = 0) ((s.cpu k).l "p")      -- 111
  · mbr hp      -- 112
  · mloc hp      -- 113
  · madd hp ((s.cpu k).l "hp")      -- 114
  · madd hp ((s.cpu k).l "hp")      -- 115
  · mloc hp      -- 116
  · mloc hp      -- 117
  · mloc hp      -- 118
  · mloc hp      -- 119
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_120 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 120 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 140) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 120 .. 140 with hp
  · omega
  · mbr hp      -- 120
  · mbr hp      -- 121
  · mloc hp      -- 122
  · mbr hp      -- 123
  · mloc hp      -- 124
  · mbr hp      -- 125
  · mcas hp (s.g "ext" ((s.cpu k).l "p") = (s.cpu k).l "ev") ((s.cpu k).l "p")      -- 126
  · mbr hp      -- 127
  · mloc hp      -- 128
  · mloc hp      -- 129
  · mloc hp      -- 130
  · mloc hp      -- 131
  · mloc hp      -- 132
  · mloc hp      -- 133
  · mbr hp      -- 134
  · mbr hp      -- 135
  · mloc hp      -- 136
  · mcas hp (s.g "refs" ((s.cpu k).l "hp") = (s.cpu k).l "ov") ((s.cpu k).l "hp")      -- 137
  · mbr hp      -- 138
  · mloc hp      -- 139
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_140 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 140 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 160) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 140 .. 160 with hp
  · omega
  · mcas hp (s.g "refs" ((s.cpu k).l "hp") = (s.cpu k).l "ov") ((s.cpu k).l "hp")      -- 140
  · mloc hp      -- 141
  · mloc hp      -- 142
  · mloc hp      -- 143
  · mloc hp      -- 144
  · mbr hp      -- 145
  · mbr hp      -- 146
  · mloc hp      -- 147
  · mloc hp      -- 148
  · mloc hp      -- 149
  · mloc hp      -- 150
  · mloc hp      -- 151
  · mloc hp      -- 152
  · mbr hp      -- 153
  · macq hp      -- 154
  · mbr hp      -- 155
  · mloc hp      -- 156
  · mloc hp      -- 157
  · mloc hp      -- 158
  · mloc hp      -- 159
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_160 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 160 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 180) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 160 .. 180 with hp
  · omega
  · mloc hp      -- 160
  · mbr hp      -- 161
  · mloc hp      -- 162
  · mbr hp      -- 163
  · mloc hp      -- 164
  · mloc hp      -- 165
  · mloc hp      -- 166
  · mloc hp      -- 167
  · mloc hp      -- 168
  · mbr hp      -- 169
  · mloc hp      -- 170
  · mbr hp      -- 171
  · mloc hp      -- 172
  · mloc hp      -- 173
  · mloc hp      -- 174
  · mloc hp      -- 175
  · mbr hp      -- 176
  · mloc hp      -- 177
  · mbr hp      -- 178
  · mloc hp      -- 179
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_180 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 180 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 200) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 180 .. 200 with hp
  · omega
  · mloc hp      -- 180
  · mbr hp      -- 181
  · mloc hp      -- 182
  · mloc hp      -- 183
  · mloc hp      -- 184
  · mloc hp      -- 185
  · mloc hp      -- 186
  · mloc hp      -- 187
  · mbr hp      -- 188
  · mloc hp      -- 189
  · step_simp hp prog_eq
    refine Inv.quiet h k _ _ rfl ?_ (Or.inr ⟨Or.inl (by simp [heldP, hp]), by simp [scanP]⟩) ?_ ?_
    · efr
    · ecl hp
    · hsame hp      -- 190
  · step_simp hp prog_eq
    have hr := (h.cpu k).rnz (by omega)
    obtain ⟨hkey, hr64⟩ := (h.cpu k).cf (by omega) hr
    have hknz := (h.cpu k).knz (by omega)
    have hfj := (h.cpu k).cfj2 (by omega)
    have hdiv : ((s.cpu k).l "r" * 32 + (s.cpu k).l "fj") / 32 = (s.cpu k).l "r" := by omega
    by_cases hc : s.g "q" ((s.cpu k).l "r" * 32 + (s.cpu k).l "fj") = 0
    · simp only [hc, ite_true]
      refine Inv.qw h k _ _ _ rfl (by omega) (Or.inr (Or.inl (by simp [heldP, hp]))) (Or.inr (by rw [hdiv, hkey]; exact hknz)) ?_ ?_
      · ecl hp
      · intro x hx
        by_cases he : (s.cpu k).l "e" = x <;> hcore hp
    · simp only [hc, ite_false]
      mq hp      -- 191
  · mbr hp      -- 192
  · mloc hp      -- 193
  · mloc hp      -- 194
  · mloc hp      -- 195
  · mloc hp      -- 196
  · mloc hp      -- 197
  · mrel hp      -- 198
  · mbr hp      -- 199
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_200 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 200 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 220) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 200 .. 220 with hp
  · omega
  · mloc hp      -- 200
  · mloc hp      -- 201
  · mbr hp      -- 202
  · mloc hp      -- 203
  · mloc hp      -- 204
  · mloc hp      -- 205
  · mloc hp      -- 206
  · mbr hp      -- 207
  · mlocw hp (have hv : (if v < 65 then v else 0) ≤ 64 := by split <;> omega)      -- 208
  · mloc hp      -- 209
  · mloc hp      -- 210
  · mloc hp      -- 211
  · mbr hp      -- 212
  · macq hp      -- 213
  · mbr hp      -- 214
  · mloc hp      -- 215
  · mloc hp      -- 216
  · mloc hp      -- 217
  · mloc hp      -- 218
  · mloc hp      -- 219
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_220 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 220 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 240) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 220 .. 240 with hp
  · omega
  · mloc hp      -- 220
  · mlocw hp (have z : Best s.g ((s.cpu k).l "r") 0 ((s.cpu k).l "hb") ((s.cpu k).l "bs") :=
      fun _ hj => by omega)      -- 221
  · mbrw hp (have fin : ¬ (s.cpu k).l "j" < 32 → Best s.g ((s.cpu k).l "r") 32 ((s.cpu k).l "hb") ((s.cpu k).l "bs") :=
      fun hj i hi => (h.cpu k).best (by omega) i (by omega))      -- 222
  · mloc hp      -- 223
  · mbrw hp (have empty := fun he : (s.cpu k).l "c" = 0 =>
      ((h.cpu k).best (by omega)).skip (Or.inl ((h.cpu k).readQ hp he)))      -- 224
  · mloc hp      -- 225
  · mbrw hp (
      have stamp := (h.cpu k).readS (by omega)
      have better := fun he : (s.cpu k).l "hb" = 0 ∨ (s.cpu k).l "s" < (s.cpu k).l "bs" =>
        ((h.cpu k).best (by omega)).take (by omega)
      have worse := fun he : ¬ ((s.cpu k).l "hb" = 0 ∨ (s.cpu k).l "s" < (s.cpu k).l "bs") =>
        ((h.cpu k).best (by omega)).skip (Or.inr (by omega))
      rw [← stamp] at better)      -- 226
  · mloc hp      -- 227
  · mloc hp      -- 228
  · mloc hp      -- 229
  · mloc hp      -- 230
  · mloc hp      -- 231
  · mloc hp      -- 232
  · mloc hp      -- 233
  · mloc hp      -- 234
  · mbr hp      -- 235
  · step_simp hp prog_eq
    have hr64 := (h.cpu k).ar (by omega)
    have hbj := (h.cpu k).a228 (by omega)
    refine Inv.qw h k _ _ _ rfl (by omega) (Or.inl rfl) (Or.inl rfl) ?_ ?_
    · ecl hp
    · intro x hx
      by_cases he : s.g "q" ((s.cpu k).l "r" * 32 + (s.cpu k).l "bj") = x <;> hcore hp      -- 236
  · mloc hp      -- 237
  · mrel hp      -- 238
  · mbr hp      -- 239
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_240 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 240 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 245) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 240 .. 245 with hp
  · omega
  · mloc hp      -- 240
  · mloc hp      -- 241
  · mloc hp      -- 242
  · mloc hp      -- 243
  · mloc hp      -- 244
  · omega

set_option maxRecDepth 100000 in
/-- Every instruction keeps the invariant. -/
theorem Inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  by_cases hend : 245 ≤ (s.cpu k).pc
  · step_halted prog prog_eq h (s.cpu k).pc
  by_cases h20 : (s.cpu k).pc < 20
  · exact step_0 s k v h (by omega) h20
  by_cases h40 : (s.cpu k).pc < 40
  · exact step_20 s k v h (by omega) h40
  by_cases h60 : (s.cpu k).pc < 60
  · exact step_40 s k v h (by omega) h60
  by_cases h80 : (s.cpu k).pc < 80
  · exact step_60 s k v h (by omega) h80
  by_cases h100 : (s.cpu k).pc < 100
  · exact step_80 s k v h (by omega) h100
  by_cases h120 : (s.cpu k).pc < 120
  · exact step_100 s k v h (by omega) h120
  by_cases h140 : (s.cpu k).pc < 140
  · exact step_120 s k v h (by omega) h140
  by_cases h160 : (s.cpu k).pc < 160
  · exact step_140 s k v h (by omega) h160
  by_cases h180 : (s.cpu k).pc < 180
  · exact step_160 s k v h (by omega) h180
  by_cases h200 : (s.cpu k).pc < 200
  · exact step_180 s k v h (by omega) h200
  by_cases h220 : (s.cpu k).pc < 220
  · exact step_200 s k v h (by omega) h220
  by_cases h240 : (s.cpu k).pc < 240
  · exact step_220 s k v h (by omega) h240
  by_cases h245 : (s.cpu k).pc < 245
  · exact step_240 s k v h (by omega) h245
  omega

end Files.Unixname
