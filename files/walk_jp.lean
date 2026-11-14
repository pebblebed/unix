-- Copyright 2026 Pebblebed Management Company, LLC.
import files.walk_j

/-!
# files/walk_jp.lean

`Jp`'s arms by pc, each proved once by `rfl` (PLAN.md, X8a): what
files/walk_own.lean rewrites with at a pc where `simp only [Jp]`
opened or refuted the `match` on the pc every time it was asked.
A pc in no arm has `False`. Written from walk_j.lean's TABLE; a
lemma that no longer says what `Jp` says fails its `rfl`.
-/

set_option warningAsError true

namespace Files.Walk
open Model Files.Naming

variable {E : Env} {K : Kc} {G : Gh} {l : L} {P C N En : Nat}

theorem jp0 : Jp E K G 0 l P C N En = (Fx K l) := rfl
theorem jp1 : Jp E K G 1 l P C N En = (Fx K l) := rfl
theorem jp2 : Jp E K G 2 l P C N En = (Fx K l ∧ l "cur" = K.start) := rfl
theorem jp3 : Jp E K G 3 l P C N En = (False) := rfl
theorem jp4 : Jp E K G 4 l P C N En = (False) := rfl
theorem jp5 : Jp E K G 5 l P C N En = (False) := rfl
theorem jp6 : Jp E K G 6 l P C N En = (False) := rfl
theorem jp7 : Jp E K G 7 l P C N En = (False) := rfl
theorem jp8 : Jp E K G 8 l P C N En = (False) := rfl
theorem jp9 : Jp E K G 9 l P C N En = (False) := rfl
theorem jp10 : Jp E K G 10 l P C N En = (False) := rfl
theorem jp11 : Jp E K G 11 l P C N En = (False) := rfl
theorem jp12 : Jp E K G 12 l P C N En = (False) := rfl
theorem jp13 : Jp E K G 13 l P C N En = (False) := rfl
theorem jp14 : Jp E K G 14 l P C N En = (False) := rfl
theorem jp15 : Jp E K G 15 l P C N En = (False) := rfl
theorem jp16 : Jp E K G 16 l P C N En = (False) := rfl
theorem jp17 : Jp E K G 17 l P C N En = (False) := rfl
theorem jp18 : Jp E K G 18 l P C N En = (B18 E K l P) := rfl
theorem jp19 : Jp E K G 19 l P C N En = (B19 E K l P) := rfl
theorem jp20 : Jp E K G 20 l P C N En = (B19 E K l P) := rfl
theorem jp21 : Jp E K G 21 l P C N En = (B19 E K l P) := rfl
theorem jp22 : Jp E K G 22 l P C N En = (B19 E K l P) := rfl
theorem jp23 : Jp E K G 23 l P C N En = (B19 E K l P) := rfl
theorem jp24 : Jp E K G 24 l P C N En = (B19 E K l P) := rfl
theorem jp25 : Jp E K G 25 l P C N En = (B19 E K l P) := rfl
theorem jp26 : Jp E K G 26 l P C N En = (B19 E K l P) := rfl
theorem jp27 : Jp E K G 27 l P C N En = (B19 E K l P) := rfl
theorem jp28 : Jp E K G 28 l P C N En = (B19 E K l P) := rfl
theorem jp29 : Jp E K G 29 l P C N En = (B19 E K l P) := rfl
theorem jp30 : Jp E K G 30 l P C N En = (B19 E K l P ∧ l "cur" = K.root) := rfl
theorem jp31 : Jp E K G 31 l P C N En = (H31 E K G l P) := rfl
theorem jp32 : Jp E K G 32 l P C N En = (H31 E K G l P) := rfl
theorem jp33 : Jp E K G 33 l P C N En = (False) := rfl
theorem jp34 : Jp E K G 34 l P C N En = (False) := rfl
theorem jp35 : Jp E K G 35 l P C N En = (False) := rfl
theorem jp36 : Jp E K G 36 l P C N En = (False) := rfl
theorem jp37 : Jp E K G 37 l P C N En = (False) := rfl
theorem jp38 : Jp E K G 38 l P C N En = (False) := rfl
theorem jp39 : Jp E K G 39 l P C N En = (False) := rfl
theorem jp40 : Jp E K G 40 l P C N En = (False) := rfl
theorem jp41 : Jp E K G 41 l P C N En = (False) := rfl
theorem jp42 : Jp E K G 42 l P C N En = (False) := rfl
theorem jp43 : Jp E K G 43 l P C N En = (False) := rfl
theorem jp44 : Jp E K G 44 l P C N En = (False) := rfl
theorem jp45 : Jp E K G 45 l P C N En = (False) := rfl
theorem jp46 : Jp E K G 46 l P C N En = (False) := rfl
theorem jp47 : Jp E K G 47 l P C N En = (False) := rfl
theorem jp48 : Jp E K G 48 l P C N En = (False) := rfl
theorem jp49 : Jp E K G 49 l P C N En = (False) := rfl
theorem jp50 : Jp E K G 50 l P C N En = (False) := rfl
theorem jp51 : Jp E K G 51 l P C N En = (False) := rfl
theorem jp52 : Jp E K G 52 l P C N En = (False) := rfl
theorem jp53 : Jp E K G 53 l P C N En = (False) := rfl
theorem jp54 : Jp E K G 54 l P C N En = (False) := rfl
theorem jp55 : Jp E K G 55 l P C N En = (False) := rfl
theorem jp56 : Jp E K G 56 l P C N En = (False) := rfl
theorem jp57 : Jp E K G 57 l P C N En = (False) := rfl
theorem jp58 : Jp E K G 58 l P C N En = (False) := rfl
theorem jp59 : Jp E K G 59 l P C N En = (False) := rfl
theorem jp60 : Jp E K G 60 l P C N En = (False) := rfl
theorem jp61 : Jp E K G 61 l P C N En = (False) := rfl
theorem jp62 : Jp E K G 62 l P C N En = (False) := rfl
theorem jp63 : Jp E K G 63 l P C N En = (False) := rfl
theorem jp64 : Jp E K G 64 l P C N En = (False) := rfl
theorem jp65 : Jp E K G 65 l P C N En = (False) := rfl
theorem jp66 : Jp E K G 66 l P C N En = (False) := rfl
theorem jp67 : Jp E K G 67 l P C N En = (False) := rfl
theorem jp68 : Jp E K G 68 l P C N En = (False) := rfl
theorem jp69 : Jp E K G 69 l P C N En = (False) := rfl
theorem jp70 : Jp E K G 70 l P C N En = (False) := rfl
theorem jp71 : Jp E K G 71 l P C N En = (False) := rfl
theorem jp72 : Jp E K G 72 l P C N En = (False) := rfl
theorem jp73 : Jp E K G 73 l P C N En = (False) := rfl
theorem jp74 : Jp E K G 74 l P C N En = (False) := rfl
theorem jp75 : Jp E K G 75 l P C N En = (False) := rfl
theorem jp76 : Jp E K G 76 l P C N En = (False) := rfl
theorem jp77 : Jp E K G 77 l P C N En = (False) := rfl
theorem jp78 : Jp E K G 78 l P C N En = (False) := rfl
theorem jp79 : Jp E K G 79 l P C N En = (False) := rfl
theorem jp80 : Jp E K G 80 l P C N En = (K80 E K G l P C N En) := rfl
theorem jp81 : Jp E K G 81 l P C N En = (Fx K l ∧ l "cur" = G.cur ∧ K.A = .ok G.cur) := rfl
theorem jp82 : Jp E K G 82 l P C N En = (Fx K l ∧ l "w" = G.cur ∧ K.A = .ok G.cur) := rfl
theorem jp83 : Jp E K G 83 l P C N En = (Fx K l ∧ l "w" = G.cur ∧ K.A = .ok G.cur ∧ l "r" = 0) := rfl
theorem jp84 : Jp E K G 84 l P C N En = (False) := rfl
theorem jp85 : Jp E K G 85 l P C N En = (K80 E K G l P C N En ∧ l "wk" ≠ 0) := rfl
theorem jp86 : Jp E K G 86 l P C N En = (Fx K l ∧ K.A = .error .toolong) := rfl
theorem jp87 : Jp E K G 87 l P C N En = (Fx K l ∧ K.A = .error .toolong) := rfl
theorem jp88 : Jp E K G 88 l P C N En = (Fx K l ∧ K.A = .error .toolong) := rfl
theorem jp89 : Jp E K G 89 l P C N En = (Fx K l ∧ K.A = .error .toolong) := rfl
theorem jp90 : Jp E K G 90 l P C N En = (Fx K l ∧ K.A = .error .toolong) := rfl
theorem jp91 : Jp E K G 91 l P C N En = (Fx K l ∧ K.A = .error .toolong) := rfl
theorem jp92 : Jp E K G 92 l P C N En = (Fx K l ∧ K.A = .error .toolong) := rfl
theorem jp93 : Jp E K G 93 l P C N En = (Fx K l ∧ K.A = .error .toolong) := rfl
theorem jp94 : Jp E K G 94 l P C N En = (Fx K l ∧ K.A = .error .toolong) := rfl
theorem jp95 : Jp E K G 95 l P C N En = (Fx K l ∧ K.A = .error .toolong) := rfl
theorem jp96 : Jp E K G 96 l P C N En = (Fx K l ∧ K.A = .error .toolong ∧ l "r" = 36) := rfl
theorem jp97 : Jp E K G 97 l P C N En = (False) := rfl
theorem jp98 : Jp E K G 98 l P C N En = (K80 E K G l P C N En ∧ l "wk" ≠ 0 ∧ l "wk" ≠ 1) := rfl
theorem jp99 : Jp E K G 99 l P C N En = (Fx K l ∧ K.A = .error .notdir) := rfl
theorem jp100 : Jp E K G 100 l P C N En = (Fx K l ∧ K.A = .error .notdir) := rfl
theorem jp101 : Jp E K G 101 l P C N En = (Fx K l ∧ K.A = .error .notdir) := rfl
theorem jp102 : Jp E K G 102 l P C N En = (Fx K l ∧ K.A = .error .notdir) := rfl
theorem jp103 : Jp E K G 103 l P C N En = (Fx K l ∧ K.A = .error .notdir) := rfl
theorem jp104 : Jp E K G 104 l P C N En = (Fx K l ∧ K.A = .error .notdir) := rfl
theorem jp105 : Jp E K G 105 l P C N En = (Fx K l ∧ K.A = .error .notdir) := rfl
theorem jp106 : Jp E K G 106 l P C N En = (Fx K l ∧ K.A = .error .notdir) := rfl
theorem jp107 : Jp E K G 107 l P C N En = (Fx K l ∧ K.A = .error .notdir) := rfl
theorem jp108 : Jp E K G 108 l P C N En = (Fx K l ∧ K.A = .error .notdir) := rfl
theorem jp109 : Jp E K G 109 l P C N En = (Fx K l ∧ K.A = .error .notdir ∧ l "r" = 20) := rfl
theorem jp110 : Jp E K G 110 l P C N En = (False) := rfl
theorem jp111 : Jp E K G 111 l P C N En = (Sc E K G l P C N En ∧ l "cur" = G.cur) := rfl
theorem jp112 : Jp E K G 112 l P C N En = (Sc E K G l P C N En ∧ l "cur" = G.cur ∧ l "name" = G.p) := rfl
theorem jp113 : Jp E K G 113 l P C N En = (Sn E K G l P C N En ∧ l "cur" = G.cur) := rfl
theorem jp114 : Jp E K G 114 l P C N En = (Sn E K G l P C N En ∧ l "dir" = G.cur) := rfl
theorem jp115 : Jp E K G 115 l P C N En = (False) := rfl
theorem jp116 : Jp E K G 116 l P C N En = (False) := rfl
theorem jp117 : Jp E K G 117 l P C N En = (False) := rfl
theorem jp118 : Jp E K G 118 l P C N En = (False) := rfl
theorem jp119 : Jp E K G 119 l P C N En = (False) := rfl
theorem jp120 : Jp E K G 120 l P C N En = (False) := rfl
theorem jp121 : Jp E K G 121 l P C N En = (False) := rfl
theorem jp122 : Jp E K G 122 l P C N En = (False) := rfl
theorem jp123 : Jp E K G 123 l P C N En = (False) := rfl
theorem jp124 : Jp E K G 124 l P C N En = (False) := rfl
theorem jp125 : Jp E K G 125 l P C N En = (False) := rfl
theorem jp126 : Jp E K G 126 l P C N En = (False) := rfl
theorem jp127 : Jp E K G 127 l P C N En = (False) := rfl
theorem jp128 : Jp E K G 128 l P C N En = (False) := rfl
theorem jp129 : Jp E K G 129 l P C N En = (False) := rfl
theorem jp130 : Jp E K G 130 l P C N En = (False) := rfl
theorem jp131 : Jp E K G 131 l P C N En = (False) := rfl
theorem jp132 : Jp E K G 132 l P C N En = (False) := rfl
theorem jp133 : Jp E K G 133 l P C N En = (False) := rfl
theorem jp134 : Jp E K G 134 l P C N En = (False) := rfl
theorem jp135 : Jp E K G 135 l P C N En = (False) := rfl
theorem jp136 : Jp E K G 136 l P C N En = (False) := rfl
theorem jp137 : Jp E K G 137 l P C N En = (False) := rfl
theorem jp138 : Jp E K G 138 l P C N En = (False) := rfl
theorem jp139 : Jp E K G 139 l P C N En = (False) := rfl
theorem jp140 : Jp E K G 140 l P C N En = (Sn E K G l P C N En ∧ l "dir" = G.cur ∧ l "sk" = SK E K G) := rfl
theorem jp141 : Jp E K G 141 l P C N En = (Sc E K G l P C N En ∧ E.g0 "isdir" G.cur = 0) := rfl
theorem jp142 : Jp E K G 142 l P C N En = (Sc E K G l P C N En ∧ E.g0 "isdir" G.cur = 0) := rfl
theorem jp143 : Jp E K G 143 l P C N En = (Sc E K G l P C N En ∧ E.g0 "isdir" G.cur = 0) := rfl
theorem jp144 : Jp E K G 144 l P C N En = (Sc E K G l P C N En ∧ E.g0 "isdir" G.cur = 0) := rfl
theorem jp145 : Jp E K G 145 l P C N En = (Sc E K G l P C N En ∧ E.g0 "isdir" G.cur = 0) := rfl
theorem jp146 : Jp E K G 146 l P C N En = (Sc E K G l P C N En ∧ E.g0 "isdir" G.cur = 0) := rfl
theorem jp147 : Jp E K G 147 l P C N En = (Sc E K G l P C N En ∧ E.g0 "isdir" G.cur = 0) := rfl
theorem jp148 : Jp E K G 148 l P C N En = (Sc E K G l P C N En ∧ E.g0 "isdir" G.cur = 0) := rfl
theorem jp149 : Jp E K G 149 l P C N En = (Sc E K G l P C N En ∧ E.g0 "isdir" G.cur = 0) := rfl
theorem jp150 : Jp E K G 150 l P C N En = (Sc E K G l P C N En ∧ E.g0 "isdir" G.cur = 0) := rfl
theorem jp151 : Jp E K G 151 l P C N En = (Sc E K G l P C N En ∧ E.g0 "isdir" G.cur = 0 ∧ l "r" = 20) := rfl
theorem jp152 : Jp E K G 152 l P C N En = (False) := rfl
theorem jp153 : Jp E K G 153 l P C N En = (Sn E K G l P C N En ∧ l "dir" = G.cur ∧ l "sk" = SK E K G ∧ l "sk" ≠ 0) := rfl
theorem jp154 : Jp E K G 154 l P C N En = (Sc E K G l P C N En ∧ l "dir" = G.cur ∧ ST E K G = .ok G.cur) := rfl
theorem jp155 : Jp E K G 155 l P C N En = (Sc E K G l P C N En ∧ l "w" = G.cur ∧ ST E K G = .ok G.cur) := rfl
theorem jp156 : Jp E K G 156 l P C N En = (Sc E K G l P C N En ∧ l "w" = G.cur ∧ ST E K G = .ok G.cur ∧ l "r" = 0) := rfl
theorem jp157 : Jp E K G 157 l P C N En = (False) := rfl
theorem jp158 : Jp E K G 158 l P C N En = (Sn E K G l P C N En ∧ l "dir" = G.cur ∧ l "sk" = SK E K G ∧ l "sk" ≠ 0 ∧ l "sk" ≠ 1) := rfl
theorem jp159 : Jp E K G 159 l P C N En = (Uc E K G l P C N En ∧ l "dir" = G.cur) := rfl
theorem jp160 : Jp E K G 160 l P C N En = (False) := rfl
theorem jp161 : Jp E K G 161 l P C N En = (False) := rfl
theorem jp162 : Jp E K G 162 l P C N En = (False) := rfl
theorem jp163 : Jp E K G 163 l P C N En = (False) := rfl
theorem jp164 : Jp E K G 164 l P C N En = (False) := rfl
theorem jp165 : Jp E K G 165 l P C N En = (False) := rfl
theorem jp166 : Jp E K G 166 l P C N En = (Uc E K G l P C N En ∧ ((l "dir" = G.cur ∧ l "m" = E.ra G.cur) ∨ (l "dir" = Dd E G ∧ l "m" = 0))) := rfl
theorem jp167 : Jp E K G 167 l P C N En = (U161 E K G l P C N En) := rfl
theorem jp168 : Jp E K G 168 l P C N En = (U161 E K G l P C N En ∧ l "x" = E.g0 "mcov" (l "m")) := rfl
theorem jp169 : Jp E K G 169 l P C N En = (U161 E K G l P C N En ∧ l "x" = E.g0 "mcov" (l "m")) := rfl
theorem jp170 : Jp E K G 170 l P C N En = (U161 E K G l P C N En ∧ l "x" = E.g0 "mcov" (l "m")) := rfl
theorem jp171 : Jp E K G 171 l P C N En = (U161 E K G l P C N En ∧ l "x" = E.g0 "mcov" (l "m")) := rfl
theorem jp172 : Jp E K G 172 l P C N En = (U161 E K G l P C N En ∧ l "c" = E.g0 "mcov" (l "m")) := rfl
theorem jp173 : Jp E K G 173 l P C N En = (U161 E K G l P C N En ∧ l "c" = E.g0 "mcov" (l "m") ∧ l "c" ≠ 0) := rfl
theorem jp174 : Jp E K G 174 l P C N En = (U161 E K G l P C N En ∧ l "c" = E.g0 "mcov" (l "m") ∧ l "c" ≠ 0) := rfl
theorem jp175 : Jp E K G 175 l P C N En = (U161 E K G l P C N En ∧ l "c" = E.g0 "mcov" (l "m") ∧ l "c" ≠ 0) := rfl
theorem jp176 : Jp E K G 176 l P C N En = (U161 E K G l P C N En ∧ l "c" = E.g0 "mcov" (l "m") ∧ l "c" ≠ 0) := rfl
theorem jp177 : Jp E K G 177 l P C N En = (U161 E K G l P C N En ∧ l "c" = E.g0 "mcov" (l "m") ∧ l "c" ≠ 0) := rfl
theorem jp178 : Jp E K G 178 l P C N En = (U161 E K G l P C N En ∧ l "c" = E.g0 "mcov" (l "m") ∧ l "c" ≠ 0) := rfl
theorem jp179 : Jp E K G 179 l P C N En = (U161 E K G l P C N En ∧ l "c" = E.g0 "mcov" (l "m") ∧ l "c" ≠ 0) := rfl
theorem jp180 : Jp E K G 180 l P C N En = (U161 E K G l P C N En ∧ l "c" = E.g0 "mcov" (l "m") ∧ l "c" ≠ 0) := rfl
theorem jp181 : Jp E K G 181 l P C N En = (U161 E K G l P C N En ∧ l "c" = E.g0 "mcov" (l "m") ∧ l "c" ≠ 0) := rfl
theorem jp182 : Jp E K G 182 l P C N En = (U161 E K G l P C N En ∧ l "c" = E.g0 "mcov" (l "m") ∧ l "c" ≠ 0) := rfl
theorem jp183 : Jp E K G 183 l P C N En = (Uc E K G l P C N En ∧ l "dir" = Dd E G ∧ E.ra (Dd E G) = 0) := rfl
theorem jp184 : Jp E K G 184 l P C N En = (False) := rfl
theorem jp185 : Jp E K G 185 l P C N En = (False) := rfl
theorem jp186 : Jp E K G 186 l P C N En = (False) := rfl
theorem jp187 : Jp E K G 187 l P C N En = (False) := rfl
theorem jp188 : Jp E K G 188 l P C N En = (False) := rfl
theorem jp189 : Jp E K G 189 l P C N En = (False) := rfl
theorem jp190 : Jp E K G 190 l P C N En = (Uc E K G l P C N En ∧ l "dir" = Dd E G ∧ l "m" = 0) := rfl
theorem jp191 : Jp E K G 191 l P C N En = (U161 E K G l P C N En ∧ l "c" = E.g0 "mcov" (l "m") ∧ l "c" = 0) := rfl
theorem jp192 : Jp E K G 192 l P C N En = (Uc E K G l P C N En ∧ l "dir" = Dd E G ∧ l "m" = 0) := rfl
theorem jp193 : Jp E K G 193 l P C N En = (Uc E K G l P C N En ∧ l "dir" = Dd E G) := rfl
theorem jp194 : Jp E K G 194 l P C N En = (Lc E K G l P C N En ∧ l "dir" = Dd E G) := rfl
theorem jp195 : Jp E K G 195 l P C N En = (False) := rfl
theorem jp196 : Jp E K G 196 l P C N En = (False) := rfl
theorem jp197 : Jp E K G 197 l P C N En = (False) := rfl
theorem jp198 : Jp E K G 198 l P C N En = (False) := rfl
theorem jp199 : Jp E K G 199 l P C N En = (False) := rfl
theorem jp200 : Jp E K G 200 l P C N En = (False) := rfl
theorem jp201 : Jp E K G 201 l P C N En = (False) := rfl
theorem jp202 : Jp E K G 202 l P C N En = (False) := rfl
theorem jp203 : Jp E K G 203 l P C N En = (False) := rfl
theorem jp204 : Jp E K G 204 l P C N En = (False) := rfl
theorem jp205 : Jp E K G 205 l P C N En = (False) := rfl
theorem jp206 : Jp E K G 206 l P C N En = (False) := rfl
theorem jp207 : Jp E K G 207 l P C N En = (False) := rfl
theorem jp208 : Jp E K G 208 l P C N En = (False) := rfl
theorem jp209 : Jp E K G 209 l P C N En = (False) := rfl
theorem jp210 : Jp E K G 210 l P C N En = (False) := rfl
theorem jp211 : Jp E K G 211 l P C N En = (False) := rfl
theorem jp212 : Jp E K G 212 l P C N En = (False) := rfl
theorem jp213 : Jp E K G 213 l P C N En = (False) := rfl
theorem jp214 : Jp E K G 214 l P C N En = (False) := rfl
theorem jp215 : Jp E K G 215 l P C N En = (False) := rfl
theorem jp216 : Jp E K G 216 l P C N En = (False) := rfl
theorem jp217 : Jp E K G 217 l P C N En = (False) := rfl
theorem jp218 : Jp E K G 218 l P C N En = (False) := rfl
theorem jp219 : Jp E K G 219 l P C N En = (False) := rfl
theorem jp220 : Jp E K G 220 l P C N En = (False) := rfl
theorem jp221 : Jp E K G 221 l P C N En = (False) := rfl
theorem jp222 : Jp E K G 222 l P C N En = (False) := rfl
theorem jp223 : Jp E K G 223 l P C N En = (False) := rfl
theorem jp224 : Jp E K G 224 l P C N En = (False) := rfl
theorem jp225 : Jp E K G 225 l P C N En = (False) := rfl
theorem jp226 : Jp E K G 226 l P C N En = (False) := rfl
theorem jp227 : Jp E K G 227 l P C N En = (L183 E K G l P C N En) := rfl
theorem jp228 : Jp E K G 228 l P C N En = (L183 E K G l P C N En ∧ l "w" ≠ 0) := rfl
theorem jp229 : Jp E K G 229 l P C N En = (L183 E K G l P C N En ∧ l "w" ≠ 0) := rfl
theorem jp230 : Jp E K G 230 l P C N En = (L183 E K G l P C N En ∧ l "w" ≠ 0 ∧ l "r" = 0) := rfl
theorem jp231 : Jp E K G 231 l P C N En = (L183 E K G l P C N En ∧ l "w" = 0) := rfl
theorem jp232 : Jp E K G 232 l P C N En = (L183 E K G l P C N En ∧ ((l "w" ≠ 0 ∧ l "r" = 0) ∨ (l "w" = 0 ∧ l "r" = 2))) := rfl
theorem jp233 : Jp E K G 233 l P C N En = (L183 E K G l P C N En ∧ ((l "w" ≠ 0 ∧ l "r" = 0) ∨ (l "w" = 0 ∧ l "r" = 2))) := rfl
theorem jp234 : Jp E K G 234 l P C N En = (L183 E K G l P C N En ∧ ((l "w" ≠ 0 ∧ l "r" = 0) ∨ (l "w" = 0 ∧ l "r" = 2))) := rfl
theorem jp235 : Jp E K G 235 l P C N En = (L183 E K G l P C N En ∧ ((l "w" ≠ 0 ∧ l "r" = 0) ∨ (l "w" = 0 ∧ l "r" = 2))) := rfl
theorem jp236 : Jp E K G 236 l P C N En = (L183 E K G l P C N En ∧ ((l "w" ≠ 0 ∧ l "r" = 0) ∨ (l "w" = 0 ∧ l "r" = 2))) := rfl
theorem jp237 : Jp E K G 237 l P C N En = (L183 E K G l P C N En ∧ ((l "w" ≠ 0 ∧ l "r" = 0) ∨ (l "w" = 0 ∧ l "r" = 2))) := rfl
theorem jp238 : Jp E K G 238 l P C N En = (L183 E K G l P C N En ∧ ((l "w" ≠ 0 ∧ l "r" = 0) ∨ (l "w" = 0 ∧ l "r" = 2))) := rfl
theorem jp239 : Jp E K G 239 l P C N En = (L183 E K G l P C N En ∧ ((l "w" ≠ 0 ∧ l "r" = 0) ∨ (l "w" = 0 ∧ l "r" = 2))) := rfl
theorem jp240 : Jp E K G 240 l P C N En = (L183 E K G l P C N En ∧ ((l "w" ≠ 0 ∧ l "r" = 0) ∨ (l "w" = 0 ∧ l "r" = 2))) := rfl
theorem jp241 : Jp E K G 241 l P C N En = (L183 E K G l P C N En ∧ ((l "w" ≠ 0 ∧ l "r" = 0) ∨ (l "w" = 0 ∧ l "r" = 2))) := rfl
theorem jp242 : Jp E K G 242 l P C N En = (L183 E K G l P C N En ∧ l "w" = 0 ∧ l "r" = 2) := rfl
theorem jp243 : Jp E K G 243 l P C N En = (False) := rfl
theorem jp244 : Jp E K G 244 l P C N En = (L183 E K G l P C N En ∧ l "w" ≠ 0 ∧ l "r" = 0) := rfl
theorem jp245 : Jp E K G 245 l P C N En = (L183 E K G l P C N En ∧ l "w" ≠ 0 ∧ l "r" = 0 ∧ l "v" = l "w") := rfl
theorem jp246 : Jp E K G 246 l P C N En = (False) := rfl
theorem jp247 : Jp E K G 247 l P C N En = (False) := rfl
theorem jp248 : Jp E K G 248 l P C N En = (False) := rfl
theorem jp249 : Jp E K G 249 l P C N En = (False) := rfl
theorem jp250 : Jp E K G 250 l P C N En = (False) := rfl
theorem jp251 : Jp E K G 251 l P C N En = (False) := rfl
theorem jp252 : Jp E K G 252 l P C N En = (False) := rfl
theorem jp253 : Jp E K G 253 l P C N En = (False) := rfl
theorem jp254 : Jp E K G 254 l P C N En = (False) := rfl
theorem jp255 : Jp E K G 255 l P C N En = (False) := rfl
theorem jp256 : Jp E K G 256 l P C N En = (M201 E K G l P C N En) := rfl
theorem jp257 : Jp E K G 257 l P C N En = (M201 E K G l P C N En ∧ l "m" ≠ 0) := rfl
theorem jp258 : Jp E K G 258 l P C N En = (M201 E K G l P C N En ∧ l "m" ≠ 0 ∧ l "x" = E.g0 "mroot" (l "m")) := rfl
theorem jp259 : Jp E K G 259 l P C N En = (M201 E K G l P C N En ∧ l "m" ≠ 0 ∧ l "x" = E.g0 "mroot" (l "m")) := rfl
theorem jp260 : Jp E K G 260 l P C N En = (M201 E K G l P C N En ∧ l "m" ≠ 0 ∧ l "x" = E.g0 "mroot" (l "m")) := rfl
theorem jp261 : Jp E K G 261 l P C N En = (M201 E K G l P C N En ∧ l "m" ≠ 0 ∧ l "x" = E.g0 "mroot" (l "m")) := rfl
theorem jp262 : Jp E K G 262 l P C N En = (M201 E K G l P C N En ∧ l "m" ≠ 0 ∧ l "c" = E.g0 "mroot" (l "m")) := rfl
theorem jp263 : Jp E K G 263 l P C N En = (M201 E K G l P C N En ∧ l "m" ≠ 0 ∧ l "c" = E.g0 "mroot" (l "m") ∧ l "c" ≠ 0) := rfl
theorem jp264 : Jp E K G 264 l P C N En = (M201 E K G l P C N En ∧ l "m" ≠ 0 ∧ l "c" = E.g0 "mroot" (l "m") ∧ l "c" ≠ 0) := rfl
theorem jp265 : Jp E K G 265 l P C N En = (M201 E K G l P C N En ∧ l "m" ≠ 0 ∧ l "c" = E.g0 "mroot" (l "m") ∧ l "c" ≠ 0) := rfl
theorem jp266 : Jp E K G 266 l P C N En = (M201 E K G l P C N En ∧ l "m" ≠ 0 ∧ l "c" = E.g0 "mroot" (l "m") ∧ l "c" ≠ 0) := rfl
theorem jp267 : Jp E K G 267 l P C N En = (M201 E K G l P C N En ∧ l "m" ≠ 0 ∧ l "c" = E.g0 "mroot" (l "m") ∧ l "c" ≠ 0) := rfl
theorem jp268 : Jp E K G 268 l P C N En = (M201 E K G l P C N En ∧ l "m" ≠ 0 ∧ l "c" = E.g0 "mroot" (l "m") ∧ l "c" ≠ 0) := rfl
theorem jp269 : Jp E K G 269 l P C N En = (M201 E K G l P C N En ∧ l "m" ≠ 0 ∧ l "c" = E.g0 "mroot" (l "m") ∧ l "c" ≠ 0) := rfl
theorem jp270 : Jp E K G 270 l P C N En = (M201 E K G l P C N En ∧ l "m" ≠ 0 ∧ l "c" = E.g0 "mroot" (l "m") ∧ l "c" ≠ 0) := rfl
theorem jp271 : Jp E K G 271 l P C N En = (M201 E K G l P C N En ∧ l "m" ≠ 0 ∧ l "c" = E.g0 "mroot" (l "m") ∧ l "c" ≠ 0) := rfl
theorem jp272 : Jp E K G 272 l P C N En = (M201 E K G l P C N En ∧ l "m" ≠ 0 ∧ l "c" = E.g0 "mroot" (l "m") ∧ l "c" ≠ 0) := rfl
theorem jp273 : Jp E K G 273 l P C N En = (SD E K G l P C N En) := rfl
theorem jp274 : Jp E K G 274 l P C N En = (SD E K G l P C N En) := rfl
theorem jp275 : Jp E K G 275 l P C N En = (SD E K G l P C N En) := rfl
theorem jp276 : Jp E K G 276 l P C N En = (Fx K l ∧ ∃ e, K.A = .error e ∧ l "r" = code e) := rfl
theorem jp277 : Jp E K G 277 l P C N En = (False) := rfl
theorem jp278 : Jp E K G 278 l P C N En = (T223 E K G l P C N En) := rfl
theorem jp279 : Jp E K G 279 l P C N En = (T223 E K G l P C N En ∧ l "wk" = 3) := rfl
theorem jp280 : Jp E K G 280 l P C N En = (False) := rfl
theorem jp281 : Jp E K G 281 l P C N En = (False) := rfl
theorem jp282 : Jp E K G 282 l P C N En = (False) := rfl
theorem jp283 : Jp E K G 283 l P C N En = (False) := rfl
theorem jp284 : Jp E K G 284 l P C N En = (False) := rfl
theorem jp285 : Jp E K G 285 l P C N En = (False) := rfl
theorem jp286 : Jp E K G 286 l P C N En = (T231 E K G l P C N En) := rfl
theorem jp287 : Jp E K G 287 l P C N En = (Fx K l ∧ K.A = .error .notdir) := rfl
theorem jp288 : Jp E K G 288 l P C N En = (Fx K l ∧ K.A = .error .notdir) := rfl
theorem jp289 : Jp E K G 289 l P C N En = (Fx K l ∧ K.A = .error .notdir) := rfl
theorem jp290 : Jp E K G 290 l P C N En = (Fx K l ∧ K.A = .error .notdir) := rfl
theorem jp291 : Jp E K G 291 l P C N En = (Fx K l ∧ K.A = .error .notdir) := rfl
theorem jp292 : Jp E K G 292 l P C N En = (Fx K l ∧ K.A = .error .notdir) := rfl
theorem jp293 : Jp E K G 293 l P C N En = (Fx K l ∧ K.A = .error .notdir) := rfl
theorem jp294 : Jp E K G 294 l P C N En = (Fx K l ∧ K.A = .error .notdir) := rfl
theorem jp295 : Jp E K G 295 l P C N En = (Fx K l ∧ K.A = .error .notdir) := rfl
theorem jp296 : Jp E K G 296 l P C N En = (Fx K l ∧ K.A = .error .notdir) := rfl
theorem jp297 : Jp E K G 297 l P C N En = (Fx K l ∧ K.A = .error .notdir ∧ l "r" = 20) := rfl
theorem jp298 : Jp E K G 298 l P C N En = (False) := rfl
theorem jp299 : Jp E K G 299 l P C N En = (Fx K l ∧ K.A = .ok (l "w") ∧ l "r" = 0) := rfl
theorem jp300 : Jp E K G 300 l P C N En = (False) := rfl
theorem jp301 : Jp E K G 301 l P C N En = (T223 E K G l P C N En ∧ l "wk" = 4) := rfl
theorem jp302 : Jp E K G 302 l P C N En = (Fx K l ∧ Str E.g0 P G.rest ∧ loopA E.W K.root (l "cur") G.rest = K.A) := rfl
theorem jp303 : Jp E K G 303 l P C N En = (Fx K l ∧ Post K l) := rfl
theorem jp304 : Jp E K G 304 l P C N En = (False) := rfl

end Files.Walk
