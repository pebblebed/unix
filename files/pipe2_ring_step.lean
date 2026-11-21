-- Copyright 2026 Pebblebed Management Company, LLC.
import files.pipe2_ring

/-!
# files/pipe2_ring_step.lean

The instructions of files/pipe2_ring.lean's `special3`, a lemma each
(`RI.s10` ...), files/pipe2_bytes.lean puts them together. Those that
write no word of the ring go through `RI.pure`: the CPU's facts opened
at its pc (`ropen`), each fact of the post-state closed by `simp` and
`omega` (`rclose`), or by hand. Those that write one go through
`RI.write`.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Files.Pipe2
open Model Model.Wait Concurrency.Adaptive Concurrency.Adaptive.Spec
variable {n : Nat} {s : Sys n}

/-! ## The words, as the store has them -/

theorem ps_head_eq (g : Store) (P : Nat) : (ps g P).head = g "head" P := rfl
theorem ps_len_eq (g : Store) (P : Nat) : (ps g P).len = g "len" P := rfl
theorem ps_rtot_eq (g : Store) (P : Nat) : (ps g P).rtot = g "rtot" P := rfl
theorem ps_wtot_eq (g : Store) (P : Nat) : (ps g P).wtot = g "wtot" P := rfl
theorem ps_rhead_eq (g : Store) (P : Nat) : (ps g P).rhead = g "rhead" P := rfl
theorem ps_rcnt_eq (g : Store) (P : Nat) : (ps g P).rcnt = g "rcnt" P := rfl
theorem ps_ring_eq (g : Store) (P x : Nat) : (ps g P).ring x = g "ring" (P * 4096 + x % 4096) := rfl
theorem ps_hist_eq (g : Store) (P x : Nat) : (ps g P).hist x = g "hist" (x * 3 + P) := rfl
theorem ps_rlen_eq (g : Store) (P x : Nat) : (ps g P).rlen x = g "rlen" (P * 16 + x % 16) := rfl
theorem ps_rfill_eq (g : Store) (P x : Nat) : (ps g P).rfill x = g "rfill" (P * 16 + x % 16) := rfl
theorem bf_rbuf_eq (g : Store) (id x : Nat) : (bf g id).rbuf x = g "rbuf" (id * 8192 + x % 8192) := rfl
theorem bf_ubuf_eq (g : Store) (id x : Nat) : (bf g id).ubuf x = g "ubuf" (id * 8192 + x % 8192) := rfl
theorem bf_wbuf_eq (g : Store) (id x : Nat) : (bf g id).wbuf x = g "wbuf" (id * 8192 + x % 8192) := rfl

/-! ## The instructions -/

set_option maxRecDepth 100000 in
theorem i10 : prog[10]? = some (.store (Ref.at "head" (.var "np")) (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i11 : prog[11]? = some (.store (Ref.at "len" (.var "np")) (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i12 : prog[12]? = some (.store (Ref.at "rhead" (.var "np")) (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i13 : prog[13]? = some (.store (Ref.at "rcnt" (.var "np")) (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i14 : prog[14]? = some (.load "gt" (Ref.at "wtot" (.var "np"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i15 : prog[15]? = some (.store (Ref.at "rtot" (.var "np")) (.var "gt")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i53 : prog[53]? = some (.br (.eq (.var "re") (.lit 1)) 213) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i54 : prog[54]? = some (.assign "p" (.var "re")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i55 : prog[55]? = some (.choose "n" (.lit 4097)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i56 : prog[56]? = some (.assign "n" (.add (.var "n") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i58 : prog[58]? = some (.choose "kx" (.lit 4)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i59 : prog[59]? = some (.assign "kx" (.add (.var "kx") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i70 : prog[70]? = some (.assign "pos" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i71 : prog[71]? = some (.assign "done" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i73 : prog[73]? = some (.br (.and (.lt (.var "pos") (.var "n")) (.eq (.var "more") (.lit 1))) 210) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i74 : prog[74]? = some (.assign "k" (.sub (.var "n") (.var "pos"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i75 : prog[75]? = some (.br (.lt (.var "kx") (.var "k")) 78) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i76 : prog[76]? = some (.assign "k" (.var "kx")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i78 : prog[78]? = some (.assign "off" (.sub (.var "pos") (.var "done"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i79 : prog[79]? = some (.assign "want" (.sub (.var "n") (.var "done"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i80 : prog[80]? = some (.assign "first" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i81 : prog[81]? = some (.br (.eq (.var "pos") (.lit 0)) 84) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i82 : prog[82]? = some (.assign "first" (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i94 : prog[94]? = some (.load "rc" (Ref.at "rcnt" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i95 : prog[95]? = some (.br (.ne (.var "rc") (.lit 0)) 121) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i96 : prog[96]? = some (.load "rh" (Ref.at "rhead" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i97 : prog[97]? = some (.load "pz" (Ref.at "rlen" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "rh")))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i98 : prog[98]? = some (.br (.lt (.var "want") (.var "pz")) 101) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i99 : prog[99]? = some (.assign "pz" (.var "want")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i101 : prog[101]? = some (.assign "got" (.sub (.var "pz") (.var "off"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i102 : prog[102]? = some (.br (.lt (.var "k") (.var "got")) 105) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i103 : prog[103]? = some (.assign "got" (.var "k")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i105 : prog[105]? = some (.load "hd" (Ref.at "head" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i106 : prog[106]? = some (.assign "i" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i107 : prog[107]? = some (.br (.lt (.var "i") (.var "got")) 112) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i108 : prog[108]? = some (.load "c" (Ref.at "ring" (.add (.mul (.var "p") (.sym "PIPE_SIZE" 4096)) (.mod (.add (.add (.var "hd") (.var "off")) (.var "i")) (.sym "PIPE_SIZE" 4096))))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i109 : prog[109]? = some (.store (Ref.at "rbuf" (.add (.mul .cpu (.lit 8192)) (.var "i"))) (.var "c")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i110 : prog[110]? = some (.assign "i" (.add (.var "i") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i112 : prog[112]? = some (.assign "end" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i113 : prog[113]? = some (.br (.eq (.add (.var "off") (.var "got")) (.var "pz")) 116) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i114 : prog[114]? = some (.assign "end" (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i118 : prog[118]? = some (.assign "r" (.var "got")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i121 : prog[121]? = some (.assign "end" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i123 : prog[123]? = some (.br (.or (.eq (.var "wr") (.lit 0)) (.eq (.var "first") (.lit 0))) 129) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i126 : prog[126]? = some (.assign "r" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i132 : prog[132]? = some (.assign "r" (.sym "ERR(EAGAIN)" 18446744073709551605)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i155 : prog[155]? = some (.jmp 158) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i159 : prog[159]? = some (.assign "r" (.sym "ERR(ERESTARTSYS)" 18446744073709551104)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i163 : prog[163]? = some (.br (.lt (.var "r") (.lit 18446744073709547521)) 208) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i164 : prog[164]? = some (.assign "j" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i165 : prog[165]? = some (.br (.and (.lt (.var "j") (.var "r")) (.lt (.add (.var "pos") (.var "j")) (.var "fl"))) 170) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i166 : prog[166]? = some (.load "c" (Ref.at "rbuf" (.add (.mul .cpu (.lit 8192)) (.var "j")))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i167 : prog[167]? = some (.store (Ref.at "ubuf" (.add (.mul .cpu (.lit 8192)) (.add (.var "pos") (.var "j")))) (.var "c")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i168 : prog[168]? = some (.assign "j" (.add (.var "j") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i170 : prog[170]? = some (.br (.lt (.var "j") (.var "r")) 173) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i173 : prog[173]? = some (.assign "pos" (.add (.var "pos") (.var "r"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i174 : prog[174]? = some (.br (.ne (.var "end") (.lit 0)) 204) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i175 : prog[175]? = some (.assign "m" (.sub (.var "pos") (.var "done"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i185 : prog[185]? = some (.load "rh" (Ref.at "rhead" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i186 : prog[186]? = some (.load "rl" (Ref.at "rlen" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "rh")))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i187 : prog[187]? = some (.load "hd" (Ref.at "head" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i188 : prog[188]? = some (.load "ln" (Ref.at "len" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i189 : prog[189]? = some (.load "gt" (Ref.at "rtot" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i190 : prog[190]? = some (.store (Ref.at "head" (.var "p")) (.mod (.add (.var "hd") (.var "m")) (.sym "PIPE_SIZE" 4096))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i191 : prog[191]? = some (.store (Ref.at "len" (.var "p")) (.sub (.var "ln") (.var "m"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i192 : prog[192]? = some (.store (Ref.at "rlen" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "rh"))) (.sub (.var "rl") (.var "m"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i193 : prog[193]? = some (.store (Ref.at "rtot" (.var "p")) (.add (.var "gt") (.var "m"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i194 : prog[194]? = some (.br (.eq (.var "rl") (.var "m")) 199) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i195 : prog[195]? = some (.load "rc" (Ref.at "rcnt" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i196 : prog[196]? = some (.store (Ref.at "rhead" (.var "p")) (.mod (.add (.var "rh") (.lit 1)) (.sym "PIPE_RECS" 16))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i197 : prog[197]? = some (.store (Ref.at "rcnt" (.var "p")) (.sub (.var "rc") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i202 : prog[202]? = some (.assign "done" (.var "pos")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i217 : prog[217]? = some (.choose "n" (.lit 4098)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i220 : prog[220]? = some (.br (.lt (.var "i") (.var "n")) 225) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i222 : prog[222]? = some (.store (Ref.at "wbuf" (.add (.mul .cpu (.lit 8192)) (.var "i"))) (.var "c")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i225 : prog[225]? = some (.assign "cm" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i226 : prog[226]? = some (.br (.eq (.var "p") (.lit 1)) 229) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i227 : prog[227]? = some (.assign "cm" (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i260 : prog[260]? = some (.load "rc" (Ref.at "rcnt" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i276 : prog[276]? = some (.br (.lt (.var "rc") (.sym "PIPE_RECS" 16)) 288) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i277 : prog[277]? = some (.load "rh" (Ref.at "rhead" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i278 : prog[278]? = some (.assign "ns" (.mod (.add (.var "rh") (.var "rc")) (.sym "PIPE_RECS" 16))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i279 : prog[279]? = some (.store (Ref.at "rlen" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "ns"))) (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i280 : prog[280]? = some (.store (Ref.at "rfill" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "ns"))) (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i281 : prog[281]? = some (.store (Ref.at "rcnt" (.var "p")) (.add (.var "rc") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i327 : prog[327]? = some (.assign "done" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i328 : prog[328]? = some (.br (.lt (.var "done") (.var "n")) 441) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i350 : prog[350]? = some (.load "ln" (Ref.at "len" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i351 : prog[351]? = some (.assign "room" (.sub (.sym "PIPE_SIZE" 4096) (.var "ln"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i352 : prog[352]? = some (.assign "need" (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i353 : prog[353]? = some (.br (.lt (.var "n") (.add (.sym "PIPE_BUF" 4096) (.lit 1))) 356) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i354 : prog[354]? = some (.assign "need" (.var "n")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i356 : prog[356]? = some (.load "rc" (Ref.at "rcnt" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i357 : prog[357]? = some (.assign "mg" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i358 : prog[358]? = some (.br (.and (.lt (.var "n") (.sym "PIPE_BUF" 4096)) (.ne (.var "rc") (.lit 0))) 366) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i359 : prog[359]? = some (.load "rh" (Ref.at "rhead" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i360 : prog[360]? = some (.assign "lt" (.mod (.add (.var "rh") (.sub (.var "rc") (.lit 1))) (.sym "PIPE_RECS" 16))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i361 : prog[361]? = some (.load "lf" (Ref.at "rfill" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "lt")))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i362 : prog[362]? = some (.br (.lt (.add (.var "lf") (.var "n")) (.add (.sym "PIPE_BUF" 4096) (.lit 1))) 365) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i363 : prog[363]? = some (.assign "mg" (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i366 : prog[366]? = some (.br (.or (.lt (.var "room") (.var "need")) (.and (.eq (.var "mg") (.lit 0)) (.eq (.var "rc") (.sym "PIPE_RECS" 16)))) 411) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i411 : prog[411]? = some (.assign "k" (.sub (.var "n") (.var "done"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i412 : prog[412]? = some (.br (.lt (.var "room") (.var "k")) 415) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i413 : prog[413]? = some (.assign "k" (.var "room")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i414 : prog[414]? = some (.jmp 415) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i415 : prog[415]? = some (.load "hd" (Ref.at "head" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i416 : prog[416]? = some (.load "gt" (Ref.at "wtot" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i417 : prog[417]? = some (.assign "i" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i418 : prog[418]? = some (.br (.lt (.var "i") (.var "k")) 424) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i419 : prog[419]? = some (.load "c" (Ref.at "wbuf" (.add (.mul .cpu (.lit 8192)) (.add (.var "done") (.var "i"))))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i420 : prog[420]? = some (.store (Ref.at "ring" (.add (.mul (.var "p") (.sym "PIPE_SIZE" 4096)) (.mod (.add (.add (.var "hd") (.var "ln")) (.var "i")) (.sym "PIPE_SIZE" 4096)))) (.var "c")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i421 : prog[421]? = some (.store (Ref.at "hist" (.add (.mul (.add (.var "gt") (.var "i")) (.lit 3)) (.var "p"))) (.var "c")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i422 : prog[422]? = some (.assign "i" (.add (.var "i") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i424 : prog[424]? = some (.store (Ref.at "len" (.var "p")) (.add (.var "ln") (.var "k"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i425 : prog[425]? = some (.store (Ref.at "wtot" (.var "p")) (.add (.var "gt") (.var "k"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i426 : prog[426]? = some (.br (.ne (.var "mg") (.lit 0)) 431) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i427 : prog[427]? = some (.load "rl" (Ref.at "rlen" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "lt")))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i428 : prog[428]? = some (.store (Ref.at "rlen" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "lt"))) (.add (.var "rl") (.var "k"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i429 : prog[429]? = some (.store (Ref.at "rfill" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "lt"))) (.add (.var "lf") (.var "k"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i431 : prog[431]? = some (.load "rh" (Ref.at "rhead" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i432 : prog[432]? = some (.assign "ns" (.mod (.add (.var "rh") (.var "rc")) (.sym "PIPE_RECS" 16))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i433 : prog[433]? = some (.store (Ref.at "rlen" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "ns"))) (.var "k")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i434 : prog[434]? = some (.store (Ref.at "rfill" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "ns"))) (.var "k")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i435 : prog[435]? = some (.store (Ref.at "rcnt" (.var "p")) (.add (.var "rc") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i436 : prog[436]? = some (.assign "done" (.add (.var "done") (.var "k"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i563 : prog[563]? = some (.br (.eq (.var "re") (.lit 2)) 651) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i564 : prog[564]? = some (.assign "p" (.var "re")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i565 : prog[565]? = some (.choose "n" (.lit 4098)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i581 : prog[581]? = some (.assign "got" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i582 : prog[582]? = some (.load "rc" (Ref.at "rcnt" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i584 : prog[584]? = some (.br (.and (.lt (.var "got") (.var "n")) (.ne (.var "rc") (.lit 0))) 611) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i585 : prog[585]? = some (.load "rh" (Ref.at "rhead" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i586 : prog[586]? = some (.load "rl" (Ref.at "rlen" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "rh")))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i587 : prog[587]? = some (.assign "t" (.var "rl")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i588 : prog[588]? = some (.br (.lt (.sub (.var "n") (.var "got")) (.var "t")) 591) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i589 : prog[589]? = some (.assign "t" (.sub (.var "n") (.var "got"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i591 : prog[591]? = some (.load "hd" (Ref.at "head" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i592 : prog[592]? = some (.load "ln" (Ref.at "len" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i593 : prog[593]? = some (.load "gt" (Ref.at "rtot" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i594 : prog[594]? = some (.assign "i" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i595 : prog[595]? = some (.br (.lt (.var "i") (.var "t")) 600) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i596 : prog[596]? = some (.load "c" (Ref.at "ring" (.add (.mul (.var "p") (.sym "PIPE_SIZE" 4096)) (.mod (.add (.var "hd") (.var "i")) (.sym "PIPE_SIZE" 4096))))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i597 : prog[597]? = some (.store (Ref.at "rbuf" (.add (.mul .cpu (.lit 8192)) (.add (.var "got") (.var "i")))) (.var "c")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i598 : prog[598]? = some (.assign "i" (.add (.var "i") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i600 : prog[600]? = some (.store (Ref.at "head" (.var "p")) (.mod (.add (.var "hd") (.var "t")) (.sym "PIPE_SIZE" 4096))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i601 : prog[601]? = some (.store (Ref.at "len" (.var "p")) (.sub (.var "ln") (.var "t"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i602 : prog[602]? = some (.store (Ref.at "rlen" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "rh"))) (.sub (.var "rl") (.var "t"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i603 : prog[603]? = some (.store (Ref.at "rtot" (.var "p")) (.add (.var "gt") (.var "t"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i604 : prog[604]? = some (.br (.eq (.var "rl") (.var "t")) 609) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i605 : prog[605]? = some (.store (Ref.at "rhead" (.var "p")) (.mod (.add (.var "rh") (.lit 1)) (.sym "PIPE_RECS" 16))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i606 : prog[606]? = some (.store (Ref.at "rcnt" (.var "p")) (.sub (.var "rc") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i607 : prog[607]? = some (.assign "rc" (.sub (.var "rc") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i609 : prog[609]? = some (.assign "got" (.add (.var "got") (.var "t"))) := by rw [prog_eq]; rfl

/-! ## The macros -/

set_option hygiene false in
/-- `k`'s facts at the pc `hp` names, each reduced to what it says
there, its pipe's words as the store has them. -/
macro "ropen " hp:ident : tactic =>
  `(tactic| (
    obtain ⟨
      m1, m2, m3, m4, m5, fr, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f16, f14,
      f15, pf1, pf2, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17,
      k18, k19, k20, k21, k22, a1, a2, a3, a4, a5, o1, o2, o3, o4, o5, o6, e0, e1, e2, c0, c1, c2,
      c15, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, sr, s0, s1, s2, s3, s4, s5, s6, s7,
      s8, s9, s10, s31, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25,
      s26, s27, s28, s29, s30, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14,
      w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32,
      w33, w34, w35, w36, w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, w48, w49, v1, v2,
      v3, v4, v5, v6⟩ := h.sec k
    simp only [$hp:ident, inR, List.any_cons, List.any_nil, Nat.reduceLeDiff, decide_true,
      decide_false, Bool.and_true, Bool.and_false, Bool.or_false, Bool.or_true, Bool.true_and,
      Bool.false_and, Bool.false_or, Bool.true_or, Bool.false_eq_true, true_implies,
      false_implies, Q, QN, B, ps_head_eq, ps_len_eq, ps_rtot_eq, ps_wtot_eq, ps_rhead_eq, ps_rcnt_eq, ps_ring_eq, ps_hist_eq, ps_rlen_eq, ps_rfill_eq, bf_rbuf_eq, bf_ubuf_eq, bf_wbuf_eq] at m1 m2 m3 m4 m5 fr f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f16 f14 f15 pf1 pf2 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15 k16 k17 k18 k19 k20 k21 k22 a1 a2 a3 a4 a5 o1 o2 o3 o4 o5 o6 e0 e1 e2 c0 c1 c2 c15 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 sr s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s31 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 s28 s29 s30 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 w32 w33 w34 w35 w36 w37 w38 w39 w40 w41 w42 w43 w44 w45 w46 w47 w48 w49 v1 v2 v3 v4 v5 v6))

set_option hygiene false in
/-- One fact of the post-state: vacuous, or by `simp` and `omega`. -/
macro "rauto " hp:ident : tactic =>
  `(tactic| first
    | (intro hr; simp [execInstr, $hp:ident, inR] at hr; done)
    | (simp [execInstr, $hp:ident, inR, upd_apply, Expr.eval, Cond.eval, Store.set_def, Q, QN, B,
        ps_head_eq, ps_len_eq, ps_rtot_eq, ps_wtot_eq, ps_rhead_eq, ps_rcnt_eq, ps_ring_eq, ps_hist_eq, ps_rlen_eq, ps_rfill_eq, bf_rbuf_eq, bf_ubuf_eq, bf_wbuf_eq]; done)
    | (simp [execInstr, $hp:ident, inR, upd_apply, Expr.eval, Cond.eval, Store.set_def, Q, QN, B,
        ps_head_eq, ps_len_eq, ps_rtot_eq, ps_wtot_eq, ps_rhead_eq, ps_rcnt_eq, ps_ring_eq, ps_hist_eq, ps_rlen_eq, ps_rfill_eq, bf_rbuf_eq, bf_ubuf_eq, bf_wbuf_eq] <;> omega)
    | (simp [execInstr, $hp:ident, inR, upd_apply, Expr.eval, Cond.eval, Store.set_def, Q, QN, B,
        ps_head_eq, ps_len_eq, ps_rtot_eq, ps_wtot_eq, ps_rhead_eq, ps_rcnt_eq, ps_ring_eq, ps_hist_eq, ps_rlen_eq, ps_rfill_eq, bf_rbuf_eq, bf_ubuf_eq, bf_wbuf_eq] <;> split <;> omega))

set_option hygiene false in
macro "rclose " hp:ident : tactic => `(tactic| (constructor <;> rauto $hp))

set_option hygiene false in
/-- One fact of the post-state, with more rewrites. -/
macro "rautoW " hp:ident a:ident b:ident c:ident : tactic =>
  `(tactic| first
    | (intro hr; simp [execInstr, $hp:ident, inR] at hr; done)
    | (simp [execInstr, $hp:ident, inR, upd_apply, Expr.eval, Cond.eval, Store.set_def, Q, QN, B,
        ps_head_eq, ps_len_eq, ps_rtot_eq, ps_wtot_eq, ps_rhead_eq, ps_rcnt_eq, ps_ring_eq, ps_hist_eq, ps_rlen_eq, ps_rfill_eq, bf_rbuf_eq, bf_ubuf_eq, bf_wbuf_eq, $a:ident, $b:ident, $c:ident]; done)
    | (simp [execInstr, $hp:ident, inR, upd_apply, Expr.eval, Cond.eval, Store.set_def, Q, QN, B,
        ps_head_eq, ps_len_eq, ps_rtot_eq, ps_wtot_eq, ps_rhead_eq, ps_rcnt_eq, ps_ring_eq, ps_hist_eq, ps_rlen_eq, ps_rfill_eq, bf_rbuf_eq, bf_ubuf_eq, bf_wbuf_eq, $a:ident, $b:ident, $c:ident] <;> omega)
    | (simp [execInstr, $hp:ident, inR, upd_apply, Expr.eval, Cond.eval, Store.set_def, Q, QN, B,
        ps_head_eq, ps_len_eq, ps_rtot_eq, ps_wtot_eq, ps_rhead_eq, ps_rcnt_eq, ps_ring_eq, ps_hist_eq, ps_rlen_eq, ps_rfill_eq, bf_rbuf_eq, bf_ubuf_eq, bf_wbuf_eq]; intro x hx; exact $a:ident x (by omega)))

set_option hygiene false in
/-- `rclose`, with up to three more rewrites (repeat one to fill). -/
macro "rcloseW " hp:ident a:ident b:ident c:ident : tactic =>
  `(tactic| (constructor <;> rautoW $hp $a $b $c))

/-- A CPU acting by its pc on its pipe, outside a window: the pipe is
clean, and its oldest record is within len. -/
theorem clean_here (hI : Inv s) (hJ : J s) (h : RI s) (hD : Ids s) (k : Fin n)
    (ha : actPc (s.cpu k).pc = true) (hnd : ¬ dirtyOn (s.cpu k) ((s.cpu k).l "p")) :
    PSOK (ps s.g ((s.cpu k).l "p")) :=
  RI.clean_act hI hJ h hD k (Or.inr ⟨ha, rfl⟩) hnd

set_option hygiene false in
/-- `k`'s pipe clean at the pc `hp` names, its words as the store has
them: `cl1` ... `cl8` the clauses of `PSOK`, `cl9` the oldest record
within len. -/
macro "rclean " hp:ident : tactic =>
  `(tactic| (
    have hcl := clean_here hI hJ h hD k (by rw [$hp:ident]; decide) (by simp [dirtyOn, inR, $hp:ident])
    have cl9 := hcl.first_le
    obtain ⟨cl1, cl2, cl3, cl4, cl5, cl6, cl7, cl8⟩ := hcl
    simp only [ps_head_eq, ps_len_eq, ps_rtot_eq, ps_wtot_eq, ps_rhead_eq, ps_rcnt_eq, ps_ring_eq, ps_hist_eq, ps_rlen_eq, ps_rfill_eq, bf_rbuf_eq, bf_ubuf_eq, bf_wbuf_eq] at cl1 cl2 cl3 cl4 cl5 cl6 cl7 cl8 cl9))

set_option hygiene false in
/-- An instruction that writes none of the ring's words and leaves no
window. -/
macro "rpure " hp:ident pn:ident : tactic =>
  `(tactic| (
    have hinsN := $pn
    rw [← $hp] at hinsN
    rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
    ropen $hp
    refine h.pure k _ _ (by intro w i _; simp [execInstr])
      (by intro q hq; first
        | (simp [dirtyOn, inR, $hp:ident] at hq; done)
        | (simp_all [dirtyOn, inR, execInstr, upd_apply])) ?_))

/-- A store to a word no pipe has keeps a pipe clean that nobody is in a
window on. -/
theorem clean_keep_other (h : RI s) (k : Fin n) {P : Nat} {w : String} {i v : Nat}
    (hw : pipeW w = false) (hk : ¬ dirtyOn (s.cpu k) P) (hz : P ≠ 0) (hle : P ≤ NP)
    (hoth : ∀ c, c ≠ k → ¬ dirtyOn (s.cpu c) P) : PSOK (ps (s.g.set w i v) P) := by
  rw [ps_set_other _ _ _ _ hw]
  exact h.clean P hz hle (fun c => by
    by_cases hck : c = k
    · rw [hck]; exact hk
    · exact hoth c hck)

set_option hygiene false in
/-- A step that writes a cell of pipe `P`: `RI.write`'s goals. -/
macro "rwrite " hp:ident pn:ident P:term : tactic =>
  `(tactic| (
    have hinsN := $pn
    rw [← $hp] at hinsN
    rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
    ropen $hp
    refine RI.write hI hJ h hD k _ _ $P ?hw ?hq ?hown ?hP))

set_option hygiene false in
/-- The cell written is the CPU's own: `hw`, given the cell's
footprint. -/
macro "rfoot " ft:term : tactic =>
  `(tactic| (
    intro w i _ hnf
    refine exec_g_frame _ _ _ v (fun r hr e => hnf ?_)
    cases hr
    rw [e.1, e.2]
    exact $ft))

set_option hygiene false in
/-- Another pipe's cells are not the cell written, nor its window
moved: `hq`, given the cell as a cell of `P`. -/
macro "rother " hp:ident pc:term : tactic =>
  `(tactic| (
    intro q hqP
    refine ⟨fun w i hc => exec_g_frame _ _ _ v (fun r hr e => ?_), fun hd => ?_⟩
    · cases hr
      rw [e.1, e.2] at hc
      exact hqP (pcell_inj hc $pc)
    · first
        | (simp [dirtyOn, inR, $hp:ident] at hd; done)
        | (simp only [dirtyOn, inR, $hp:ident] at hd ⊢
           simp [execInstr] at hd ⊢
           omega)))

set_option hygiene false in
/-- A test: each way. -/
macro "rbranch " cnd:term:max hp:ident : tactic =>
  `(tactic| (
    cases hb : Cond.eval (s.cpu k) $cnd <;> simp only [execInstr, hb, Bool.false_eq_true, ↓reduceIte] <;>
      simp only [Cond.eval, decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_true,
        Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
        beq_eq_false_iff_ne, bne_eq_false_iff_eq, Bool.not_eq_true, Bool.not_eq_false] at hb <;>
      simp only [Expr.eval] at hb <;>
      rclose $hp))

set_option hygiene false in
macro "rchoose " b:term:max hp:ident : tactic =>
  `(tactic| (by_cases hv : v < $b <;> simp only [execInstr, Expr.eval, hv, ↓reduceIte] <;> rclose $hp))

/-! ## The cases -/

theorem RI.s10 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 10) : RI (step prog s k v) := by
  rwrite hp i10 ((s.cpu k).l "np")
  case hw => rfoot Or.inl ⟨_, Or.inl ⟨by rw [hp]; decide, rfl⟩, Or.inl ⟨Or.inl rfl, by simp [Expr.eval]⟩⟩
  case hq => rother hp (Or.inl ⟨Or.inl rfl, by simp [Expr.eval]⟩)
  case hP =>
    intro _ _ _ hnd
    exact absurd (Or.inl ⟨by simp [execInstr], by simp [execInstr, hp, inR]⟩) hnd
  case hown => rclose hp

theorem RI.s11 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 11) : RI (step prog s k v) := by
  rwrite hp i11 ((s.cpu k).l "np")
  case hw => rfoot Or.inl ⟨_, Or.inl ⟨by rw [hp]; decide, rfl⟩, Or.inl ⟨Or.inr (Or.inl rfl), by simp [Expr.eval]⟩⟩
  case hq => rother hp (Or.inl ⟨Or.inr (Or.inl rfl), by simp [Expr.eval]⟩)
  case hP =>
    intro _ _ _ hnd
    exact absurd (Or.inl ⟨by simp [execInstr], by simp [execInstr, hp, inR]⟩) hnd
  case hown => rclose hp

theorem RI.s12 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 12) : RI (step prog s k v) := by
  rwrite hp i12 ((s.cpu k).l "np")
  case hw => rfoot Or.inl ⟨_, Or.inl ⟨by rw [hp]; decide, rfl⟩, Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by simp [Expr.eval]⟩⟩
  case hq => rother hp (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by simp [Expr.eval]⟩)
  case hP =>
    intro _ _ _ hnd
    exact absurd (Or.inl ⟨by simp [execInstr], by simp [execInstr, hp, inR]⟩) hnd
  case hown => rclose hp

theorem RI.s13 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 13) : RI (step prog s k v) := by
  rwrite hp i13 ((s.cpu k).l "np")
  case hw => rfoot Or.inl ⟨_, Or.inl ⟨by rw [hp]; decide, rfl⟩, Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by simp [Expr.eval]⟩⟩
  case hq => rother hp (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by simp [Expr.eval]⟩)
  case hP =>
    intro _ _ _ hnd
    exact absurd (Or.inl ⟨by simp [execInstr], by simp [execInstr, hp, inR]⟩) hnd
  case hown => rclose hp

theorem RI.s14 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 14) : RI (step prog s k v) := by
  rpure hp i14
  rclose hp

theorem RI.s15 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 15) : RI (step prog s k v) := by
  rwrite hp i15 ((s.cpu k).l "np")
  case hw => rfoot Or.inl ⟨_, Or.inl ⟨by rw [hp]; decide, rfl⟩,
    Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [Expr.eval]⟩⟩
  case hq => rother hp (Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [Expr.eval]⟩)
  case hP =>
    intro _ _ _ _
    simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
    rw [ps_set_rtot]
    exact mk_ok m1 m2 m3 m4 m5
  case hown => rclose hp

theorem RI.s53 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 53) : RI (step prog s k v) := by
  rpure hp i53
  rbranch ((.eq (.var "re") (.lit 1))) hp

theorem RI.s54 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 54) : RI (step prog s k v) := by
  rpure hp i54
  rclose hp

theorem RI.s55 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 55) : RI (step prog s k v) := by
  rpure hp i55
  rchoose (4097) hp

theorem RI.s56 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 56) : RI (step prog s k v) := by
  rpure hp i56
  rclose hp

theorem RI.s58 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 58) : RI (step prog s k v) := by
  rpure hp i58
  rchoose (4) hp

theorem RI.s59 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 59) : RI (step prog s k v) := by
  rpure hp i59
  rclose hp

theorem RI.s70 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 70) : RI (step prog s k v) := by
  rpure hp i70
  rclose hp

theorem RI.s71 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 71) : RI (step prog s k v) := by
  rpure hp i71
  rclose hp

theorem RI.s73 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 73) : RI (step prog s k v) := by
  rpure hp i73
  rbranch ((.and (.lt (.var "pos") (.var "n")) (.eq (.var "more") (.lit 1)))) hp

theorem RI.s74 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 74) : RI (step prog s k v) := by
  rpure hp i74
  rclose hp

theorem RI.s75 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 75) : RI (step prog s k v) := by
  rpure hp i75
  rbranch ((.lt (.var "kx") (.var "k"))) hp

theorem RI.s76 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 76) : RI (step prog s k v) := by
  rpure hp i76
  rclose hp

theorem RI.s78 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 78) : RI (step prog s k v) := by
  rpure hp i78
  rclose hp

theorem RI.s79 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 79) : RI (step prog s k v) := by
  rpure hp i79
  rclose hp

theorem RI.s80 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 80) : RI (step prog s k v) := by
  rpure hp i80
  rclose hp

theorem RI.s81 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 81) : RI (step prog s k v) := by
  rpure hp i81
  rbranch ((.eq (.var "pos") (.lit 0))) hp

theorem RI.s82 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 82) : RI (step prog s k v) := by
  rpure hp i82
  rclose hp

theorem RI.s94 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 94) : RI (step prog s k v) := by
  rpure hp i94
  rclose hp

theorem RI.s95 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 95) : RI (step prog s k v) := by
  rpure hp i95
  rbranch ((.ne (.var "rc") (.lit 0))) hp

theorem RI.s96 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 96) : RI (step prog s k v) := by
  rpure hp i96
  rclose hp

theorem RI.s97 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 97) : RI (step prog s k v) := by
  rclean hp
  rpure hp i97
  have hm := Nat.mod_eq_of_lt cl5
  simp only [hm] at pf1
  rcloseW hp hm k3 k3

theorem RI.s98 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 98) : RI (step prog s k v) := by
  rpure hp i98
  rbranch ((.lt (.var "want") (.var "pz"))) hp

theorem RI.s99 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 99) : RI (step prog s k v) := by
  rpure hp i99
  rclose hp

theorem RI.s101 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 101) : RI (step prog s k v) := by
  rpure hp i101
  rclose hp

theorem RI.s102 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 102) : RI (step prog s k v) := by
  rpure hp i102
  rbranch ((.lt (.var "k") (.var "got"))) hp

theorem RI.s103 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 103) : RI (step prog s k v) := by
  rpure hp i103
  rclose hp

theorem RI.s105 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 105) : RI (step prog s k v) := by
  rpure hp i105
  rclose hp

theorem RI.s106 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 106) : RI (step prog s k v) := by
  rpure hp i106
  rclose hp

theorem RI.s107 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 107) : RI (step prog s k v) := by
  rpure hp i107
  rbranch ((.lt (.var "i") (.var "got"))) hp

theorem RI.s108 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 108) : RI (step prog s k v) := by
  rclean hp
  rpure hp i108
  have hb := cl4 ((s.cpu k).l "off" + (s.cpu k).l "i") (by have := cl9 k2; omega)
  rw [show (s.g "head" ((s.cpu k).l "p") + ((s.cpu k).l "off" + (s.cpu k).l "i")) % 4096 % 4096 =
      ((s.cpu k).l "hd" + (s.cpu k).l "off" + (s.cpu k).l "i") % 4096 by omega,
    show s.g "rtot" ((s.cpu k).l "p") + ((s.cpu k).l "off" + (s.cpu k).l "i") =
      s.g "rtot" ((s.cpu k).l "p") + (s.cpu k).l "off" + (s.cpu k).l "i" by omega] at hb
  rcloseW hp hb hb hb

theorem RI.s109 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 109) : RI (step prog s k v) := by
  rwrite hp i109 ((s.cpu k).l "p")
  case hw => rfoot Or.inr ⟨Or.inl rfl, by simp [Expr.eval]; omega⟩
  case hq =>
    intro q hqP
    refine ⟨fun w i hc => exec_g_frame _ _ _ v (fun r hr e => ?_), fun hd => ?_⟩
    · cases hr; rw [e.1] at hc; exact absurd hc (fun hc' => pcell_not_buf hc' (Or.inl rfl))
    · simp [dirtyOn, inR, hp] at hd
  case hP =>
    intro hz hle hoth _
    exact clean_keep_other h k rfl (by simp [dirtyOn, inR, hp]) hz hle hoth
  case hown =>
    have hk13 : ∀ x, x < (s.cpu k).l "i" →
        (if x % 8192 = (s.cpu k).l "i" then (s.cpu k).l "c"
          else s.g "rbuf" ((s.cpu k).id * 8192 + x % 8192)) =
        s.g "hist" ((s.g "rtot" ((s.cpu k).l "p") + (s.cpu k).l "off" + x) * 3 + (s.cpu k).l "p") := by
      intro x hx
      have hne : ¬ (x % 8192 = (s.cpu k).l "i") := by omega
      simp only [hne, ↓reduceIte]
      exact k13 x hx
    have hk15 : (if (s.cpu k).l "i" < 8192 then (s.cpu k).l "c"
          else s.g "rbuf" ((s.cpu k).id * 8192 + (s.cpu k).l "i" % 8192)) =
        s.g "hist" ((s.g "rtot" ((s.cpu k).l "p") + (s.cpu k).l "off" + (s.cpu k).l "i") * 3 +
          (s.cpu k).l "p") := by
      have hlt : (s.cpu k).l "i" < 8192 := by omega
      simp only [hlt, ↓reduceIte]; exact k14
    rcloseW hp hk13 hk15 hk15

theorem RI.s110 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 110) : RI (step prog s k v) := by
  rpure hp i110
  have hn : ∀ x, x < (s.cpu k).l "i" + 1 →
      s.g "rbuf" ((s.cpu k).id * 8192 + x % 8192) =
        s.g "hist" ((s.g "rtot" ((s.cpu k).l "p") + (s.cpu k).l "off" + x) * 3 + (s.cpu k).l "p") := by
    intro x hx
    rcases Nat.lt_or_ge x ((s.cpu k).l "i") with h1 | h1
    · exact k13 x h1
    · rw [show x = (s.cpu k).l "i" by omega]; exact k15
  rcloseW hp hn hn hn

theorem RI.s112 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 112) : RI (step prog s k v) := by
  rpure hp i112
  rclose hp

theorem RI.s113 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 113) : RI (step prog s k v) := by
  rpure hp i113
  rbranch ((.eq (.add (.var "off") (.var "got")) (.var "pz"))) hp

theorem RI.s114 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 114) : RI (step prog s k v) := by
  rpure hp i114
  rclose hp

theorem RI.s118 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 118) : RI (step prog s k v) := by
  rpure hp i118
  have ha2 : (s.cpu k).l "got" < 18446744073709547521 → ∀ x, x < (s.cpu k).l "got" →
      s.g "rbuf" ((s.cpu k).id * 8192 + x % 8192) =
        s.g "hist" ((s.g "rtot" ((s.cpu k).l "p") + (s.cpu k).l "off" + x) * 3 + (s.cpu k).l "p") :=
    fun _ x hx => k13 x (by omega)
  rcloseW hp ha2 ha2 ha2

theorem RI.s121 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 121) : RI (step prog s k v) := by
  rpure hp i121
  rclose hp

theorem RI.s123 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 123) : RI (step prog s k v) := by
  rpure hp i123
  rbranch ((.or (.eq (.var "wr") (.lit 0)) (.eq (.var "first") (.lit 0)))) hp

theorem RI.s126 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 126) : RI (step prog s k v) := by
  rpure hp i126
  rclose hp

theorem RI.s132 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 132) : RI (step prog s k v) := by
  rpure hp i132
  rclose hp

theorem RI.s155 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 155) : RI (step prog s k v) := by
  rpure hp i155
  rclose hp

theorem RI.s159 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 159) : RI (step prog s k v) := by
  rpure hp i159
  rclose hp

theorem RI.s163 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 163) : RI (step prog s k v) := by
  rpure hp i163
  rbranch ((.lt (.var "r") (.lit 18446744073709547521))) hp

theorem RI.s164 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 164) : RI (step prog s k v) := by
  rpure hp i164
  rclose hp

theorem RI.s165 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 165) : RI (step prog s k v) := by
  rpure hp i165
  rbranch ((.and (.lt (.var "j") (.var "r")) (.lt (.add (.var "pos") (.var "j")) (.var "fl")))) hp

theorem RI.s166 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 166) : RI (step prog s k v) := by
  rpure hp i166
  have hc : s.g "rbuf" ((s.cpu k).id * 8192 + (s.cpu k).l "j") =
      s.g "hist" ((s.g "rtot" ((s.cpu k).l "p") + (s.cpu k).l "off" + (s.cpu k).l "j") * 3 +
        (s.cpu k).l "p") := by
    have := a2 a5 _ o2
    rwa [Nat.mod_eq_of_lt (by omega)] at this
  rcloseW hp hc hc hc

theorem RI.s167 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 167) : RI (step prog s k v) := by
  rwrite hp i167 ((s.cpu k).l "p")
  case hw =>
    have := a1 a5
    rfoot Or.inr ⟨Or.inr (Or.inl rfl), by simp [Expr.eval]; omega⟩
  case hq =>
    intro q hqP
    refine ⟨fun w i hc => exec_g_frame _ _ _ v (fun r hr e => ?_), fun hd => ?_⟩
    · cases hr; rw [e.1] at hc; exact absurd hc (fun hc' => pcell_not_buf hc' (Or.inr (Or.inl rfl)))
    · simp [dirtyOn, inR, hp] at hd
  case hP =>
    intro hz hle hoth _
    exact clean_keep_other h k rfl (by simp [dirtyOn, inR, hp]) hz hle hoth
  case hown =>
    have hr := a1 a5
    have hpf : ∀ x, x < (s.cpu k).l "pos" - (s.cpu k).l "done" →
        (if ((s.cpu k).l "done" + x) % 8192 = (s.cpu k).l "pos" + (s.cpu k).l "j" then (s.cpu k).l "c"
          else s.g "ubuf" ((s.cpu k).id * 8192 + ((s.cpu k).l "done" + x) % 8192)) =
        s.g "hist" ((s.g "rtot" ((s.cpu k).l "p") + x) * 3 + (s.cpu k).l "p") := by
      intro x hx
      have hne : ¬ (((s.cpu k).l "done" + x) % 8192 = (s.cpu k).l "pos" + (s.cpu k).l "j") := by omega
      simp only [hne, ↓reduceIte]
      exact pf2 x hx
    have ho3 : ∀ x, x < (s.cpu k).l "j" →
        (if ((s.cpu k).l "pos" + x) % 8192 = (s.cpu k).l "pos" + (s.cpu k).l "j" then (s.cpu k).l "c"
          else s.g "ubuf" ((s.cpu k).id * 8192 + ((s.cpu k).l "pos" + x) % 8192)) =
        s.g "hist" ((s.g "rtot" ((s.cpu k).l "p") + (s.cpu k).l "off" + x) * 3 + (s.cpu k).l "p") := by
      intro x hx
      have hne : ¬ (((s.cpu k).l "pos" + x) % 8192 = (s.cpu k).l "pos" + (s.cpu k).l "j") := by omega
      simp only [hne, ↓reduceIte]
      exact o3 x hx
    have ho5 : (if (s.cpu k).l "pos" + (s.cpu k).l "j" < 8192
          then (s.cpu k).l "c"
          else s.g "ubuf" ((s.cpu k).id * 8192 + ((s.cpu k).l "pos" + (s.cpu k).l "j") % 8192)) =
        s.g "hist" ((s.g "rtot" ((s.cpu k).l "p") + (s.cpu k).l "off" + (s.cpu k).l "j") * 3 +
          (s.cpu k).l "p") := by
      have he : (s.cpu k).l "pos" + (s.cpu k).l "j" < 8192 := by omega
      simp only [he, ↓reduceIte]; exact o4
    rcloseW hp hpf ho3 ho5

theorem RI.s168 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 168) : RI (step prog s k v) := by
  rpure hp i168
  have hn : ∀ x, x < (s.cpu k).l "j" + 1 →
      s.g "ubuf" ((s.cpu k).id * 8192 + ((s.cpu k).l "pos" + x) % 8192) =
        s.g "hist" ((s.g "rtot" ((s.cpu k).l "p") + (s.cpu k).l "off" + x) * 3 + (s.cpu k).l "p") := by
    intro x hx
    rcases Nat.lt_or_ge x ((s.cpu k).l "j") with h1 | h1
    · exact o3 x h1
    · rw [show x = (s.cpu k).l "j" by omega]; exact o5
  rcloseW hp hn hn hn

theorem RI.s170 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 170) : RI (step prog s k v) := by
  rpure hp i170
  rbranch ((.lt (.var "j") (.var "r"))) hp

theorem RI.s173 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 173) : RI (step prog s k v) := by
  rpure hp i173
  have hn : ∀ x, x < (s.cpu k).l "pos" + (s.cpu k).l "r" - (s.cpu k).l "done" →
      s.g "ubuf" ((s.cpu k).id * 8192 + ((s.cpu k).l "done" + x) % 8192) =
        s.g "hist" ((s.g "rtot" ((s.cpu k).l "p") + x) * 3 + (s.cpu k).l "p") := by
    intro x hx
    rcases Nat.lt_or_ge x ((s.cpu k).l "pos" - (s.cpu k).l "done") with h1 | h1
    · exact pf2 x h1
    · have := o3 (x - ((s.cpu k).l "pos" - (s.cpu k).l "done")) (by omega)
      rw [show (s.cpu k).l "pos" + (x - ((s.cpu k).l "pos" - (s.cpu k).l "done")) =
          (s.cpu k).l "done" + x by omega,
        show s.g "rtot" ((s.cpu k).l "p") + (s.cpu k).l "off" +
            (x - ((s.cpu k).l "pos" - (s.cpu k).l "done")) = s.g "rtot" ((s.cpu k).l "p") + x by
          omega] at this
      exact this
  rcloseW hp hn hn hn

theorem RI.s174 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 174) : RI (step prog s k v) := by
  rpure hp i174
  rbranch ((.ne (.var "end") (.lit 0))) hp

theorem RI.s175 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 175) : RI (step prog s k v) := by
  rpure hp i175
  rclose hp

theorem RI.s185 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 185) : RI (step prog s k v) := by
  rpure hp i185
  rclose hp

theorem RI.s186 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 186) : RI (step prog s k v) := by
  rclean hp
  rpure hp i186
  have hm := Nat.mod_eq_of_lt cl5
  simp only [hm] at e2
  rcloseW hp hm c1 c1

theorem RI.s187 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 187) : RI (step prog s k v) := by
  rpure hp i187
  rclose hp

theorem RI.s188 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 188) : RI (step prog s k v) := by
  rpure hp i188
  rclose hp

theorem RI.s189 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 189) : RI (step prog s k v) := by
  rpure hp i189
  rclose hp

theorem RI.s190 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 190) : RI (step prog s k v) := by
  have hcl := clean_here hI hJ h hD k (by rw [hp]; decide) (by simp [dirtyOn, inR, hp])
  rwrite hp i190 ((s.cpu k).l "p")
  case hw => rfoot Or.inl ⟨_, Or.inr ⟨by rw [hp]; decide, rfl⟩, Or.inl ⟨Or.inl rfl, by simp [Expr.eval]⟩⟩
  case hq => rother hp (Or.inl ⟨Or.inl rfl, by simp [Expr.eval]⟩)
  case hP =>
    intro _ _ _ hnd
    exact absurd (Or.inr ⟨by simp [execInstr], by simp [execInstr, hp, inR]⟩) hnd
  case hown =>
    have hT : PSOK (tkP1 (ps (s.g.set "head" ((s.cpu k).l "p") ((((s.cpu k).l "hd") + ((s.cpu k).l "m")) % 4096)) ((s.cpu k).l "p"))
        ((s.cpu k).l "rh") ((s.cpu k).l "rl") ((s.cpu k).l "ln") ((s.cpu k).l "gt") ((s.cpu k).l "m")) := by
      rw [ps_set_head]
      exact tk_start _ hcl (by simp only [ps_rcnt_eq]; omega) c1 (by rw [c1]; exact c2) c3 c4 c5 c6
    constructor
    case c7 => exact fun _ => hT
    all_goals rauto hp

theorem RI.s191 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 191) : RI (step prog s k v) := by
  rwrite hp i191 ((s.cpu k).l "p")
  case hw => rfoot Or.inl ⟨_, Or.inr ⟨by rw [hp]; decide, rfl⟩, Or.inl ⟨Or.inr (Or.inl rfl), by simp [Expr.eval]⟩⟩
  case hq => rother hp (Or.inl ⟨Or.inr (Or.inl rfl), by simp [Expr.eval]⟩)
  case hP =>
    intro _ _ _ hnd
    exact absurd (Or.inr ⟨by simp [execInstr], by simp [execInstr, hp, inR]⟩) hnd
  case hown =>
    have hT : PSOK (tkP2 (ps (s.g.set "len" ((s.cpu k).l "p") (((s.cpu k).l "ln") - ((s.cpu k).l "m"))) ((s.cpu k).l "p"))
        ((s.cpu k).l "rh") ((s.cpu k).l "rl") ((s.cpu k).l "gt") ((s.cpu k).l "m")) := by
      rw [ps_set_len]; exact c7
    constructor
    case c8 => exact fun _ => hT
    all_goals rauto hp

theorem RI.s192 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 192) : RI (step prog s k v) := by
  rwrite hp i192 ((s.cpu k).l "p")
  case hw => rfoot Or.inl ⟨_, Or.inr ⟨by rw [hp]; decide, rfl⟩, Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, by simp [Expr.eval]; omega⟩))⟩
  case hq => rother hp (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, by simp [Expr.eval]; omega⟩)))
  case hP =>
    intro _ _ _ hnd
    exact absurd (Or.inr ⟨by simp [execInstr], by simp [execInstr, hp, inR]⟩) hnd
  case hown =>
    have hT : PSOK (tkP3 (ps (s.g.set "rlen" (((s.cpu k).l "p") * 16 + ((s.cpu k).l "rh")) (((s.cpu k).l "rl") - ((s.cpu k).l "m"))) ((s.cpu k).l "p"))
        ((s.cpu k).l "rh") ((s.cpu k).l "rl") ((s.cpu k).l "gt") ((s.cpu k).l "m")) := by
      rw [ps_set_rlen _ _ _ _ c15]; exact c8
    constructor
    case c9 => exact fun _ => hT
    all_goals rauto hp

theorem RI.s193 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 193) : RI (step prog s k v) := by
  rwrite hp i193 ((s.cpu k).l "p")
  case hw => rfoot Or.inl ⟨_, Or.inr ⟨by rw [hp]; decide, rfl⟩, Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [Expr.eval]⟩⟩
  case hq => rother hp (Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [Expr.eval]⟩)
  case hP =>
    intro _ _ _ hnd
    exact absurd (Or.inr ⟨by simp [execInstr], by simp [execInstr, hp, inR]⟩) hnd
  case hown =>
    have hT : PSOK (tkP4 (ps (s.g.set "rtot" ((s.cpu k).l "p") (((s.cpu k).l "gt") + ((s.cpu k).l "m"))) ((s.cpu k).l "p"))
        ((s.cpu k).l "rh") ((s.cpu k).l "rl") ((s.cpu k).l "m")) := by
      rw [ps_set_rtot]; exact c9
    constructor
    case c10 => exact fun _ => hT
    all_goals rauto hp

theorem RI.s194 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 194) : RI (step prog s k v) := by
  rwrite hp i194 ((s.cpu k).l "p")
  case hw => intro w i _ _; rfl
  case hq =>
    intro q hqP
    refine ⟨fun w i _ => rfl, fun hd => ?_⟩
    simp [dirtyOn, inR, hp] at hd
    exact absurd hd.symm hqP
  case hP =>
    intro _ _ _ hnd
    by_cases e : ((s.cpu k).l "rl") = ((s.cpu k).l "m")
    · exact absurd (Or.inr ⟨by simp [execInstr], by simp [execInstr, Cond.eval, Expr.eval, hp, inR, e]⟩) hnd
    · simp only [tkP4, e, ↓reduceIte] at c10
      exact c10
  case hown =>
    cases hb : Cond.eval (s.cpu k) (.eq (.var "rl") (.var "m")) <;>
      simp only [execInstr, hb, Bool.false_eq_true, ↓reduceIte] <;>
      simp only [Cond.eval, beq_iff_eq, beq_eq_false_iff_ne, ne_eq] at hb <;>
      simp only [Expr.eval] at hb <;>
      (constructor <;> first | exact fun _ => ⟨hb, c10⟩ | rauto hp)

theorem RI.s195 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 195) : RI (step prog s k v) := by
  have hinsN := i195
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  ropen hp
  refine h.pure k _ _ (by intro w i _; simp [execInstr]) (fun q hq => ?_) ?_
  · rcases hq with ⟨-, hr⟩ | ⟨e, -⟩
    · simp [inR, hp] at hr
    · exact Or.inr ⟨by simpa [execInstr, upd_apply] using e, by simp [execInstr, hp, inR]⟩
  · constructor
    case c13 =>
      intro _
      refine ⟨by simp [execInstr, upd_apply, Expr.eval, Q, ps_rcnt_eq], ?_⟩
      simpa [execInstr, upd_apply, Q] using c11.2
    all_goals rautoW hp c11 c11 c11

theorem RI.s196 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 196) : RI (step prog s k v) := by
  rwrite hp i196 ((s.cpu k).l "p")
  case hw => rfoot Or.inl ⟨_, Or.inr ⟨by rw [hp]; decide, rfl⟩, Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by simp [Expr.eval]⟩⟩
  case hq => rother hp (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by simp [Expr.eval]⟩)
  case hP =>
    intro _ _ _ hnd
    exact absurd (Or.inr ⟨by simp [execInstr], by simp [execInstr, hp, inR]⟩) hnd
  case hown =>
    have hT : PSOK (tkP5 (ps (s.g.set "rhead" ((s.cpu k).l "p") ((((s.cpu k).l "rh") + 1) % 16)) ((s.cpu k).l "p")) ((s.cpu k).l "rc")) := by
      rw [ps_set_rhead, c13.1]
      have := c13.2
      simp only [tkP4, c12, ↓reduceIte] at this
      exact this
    constructor
    case c14 => exact fun _ => hT
    all_goals rauto hp

theorem RI.s197 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 197) : RI (step prog s k v) := by
  rwrite hp i197 ((s.cpu k).l "p")
  case hw => rfoot Or.inl ⟨_, Or.inr ⟨by rw [hp]; decide, rfl⟩, Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by simp [Expr.eval]⟩⟩
  case hq => rother hp (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by simp [Expr.eval]⟩)
  case hP =>
    intro _ _ _ _
    simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
    rw [ps_set_rcnt]
    exact c14
  case hown => rclose hp

theorem RI.s202 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 202) : RI (step prog s k v) := by
  rpure hp i202
  rclose hp

theorem RI.s217 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 217) : RI (step prog s k v) := by
  rpure hp i217
  rchoose (4098) hp

theorem RI.s220 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 220) : RI (step prog s k v) := by
  rpure hp i220
  rbranch ((.lt (.var "i") (.var "n"))) hp

theorem RI.s222 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 222) : RI (step prog s k v) := by
  rwrite hp i222 0
  case hw => rfoot Or.inr ⟨Or.inr (Or.inr rfl), by simp [Expr.eval]; omega⟩
  case hq =>
    intro q hqP
    refine ⟨fun w i hc => exec_g_frame _ _ _ v (fun r hr e => ?_), fun hd => ?_⟩
    · cases hr; rw [e.1] at hc; exact pcell_not_buf hc (Or.inr (Or.inr rfl))
    · simp [dirtyOn, inR, hp] at hd
  case hP => intro hz; exact absurd rfl hz
  case hown => rclose hp

theorem RI.s225 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 225) : RI (step prog s k v) := by
  rpure hp i225
  rclose hp

theorem RI.s226 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 226) : RI (step prog s k v) := by
  rpure hp i226
  rbranch ((.eq (.var "p") (.lit 1))) hp

theorem RI.s227 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 227) : RI (step prog s k v) := by
  rpure hp i227
  rclose hp

theorem RI.s260 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 260) : RI (step prog s k v) := by
  rclean hp
  rpure hp i260
  rcloseW hp cl6 cl6 cl6

theorem RI.s276 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 276) : RI (step prog s k v) := by
  rpure hp i276
  rbranch ((.lt (.var "rc") (.sym "PIPE_RECS" 16))) hp

theorem RI.s277 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 277) : RI (step prog s k v) := by
  rpure hp i277
  rclose hp

theorem RI.s278 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 278) : RI (step prog s k v) := by
  rpure hp i278
  rclose hp

theorem RI.s279 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 279) : RI (step prog s k v) := by
  have hcl := clean_here hI hJ h hD k (by rw [hp]; decide) (by simp [dirtyOn, inR, hp])
  rwrite hp i279 ((s.cpu k).l "p")
  case hw => rfoot Or.inl ⟨_, Or.inr ⟨by rw [hp]; decide, rfl⟩,
    Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, by simp [Expr.eval]; omega⟩))⟩
  case hq => rother hp (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, by simp [Expr.eval]; omega⟩)))
  case hP =>
    intro _ _ _ _
    simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
    rw [ps_set_rlen _ _ _ _ (by omega)]
    exact slot_out_rlen hcl _ _ (by intro j hj; simp only [ps_rcnt_eq, ps_rhead_eq] at hj ⊢; omega)
  case hown => rclose hp

theorem RI.s280 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 280) : RI (step prog s k v) := by
  have hcl := clean_here hI hJ h hD k (by rw [hp]; decide) (by simp [dirtyOn, inR, hp])
  rwrite hp i280 ((s.cpu k).l "p")
  case hw => rfoot Or.inl ⟨_, Or.inr ⟨by rw [hp]; decide, rfl⟩,
    Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, by simp [Expr.eval]; omega⟩))⟩
  case hq => rother hp (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, by simp [Expr.eval]; omega⟩)))
  case hP =>
    intro _ _ _ _
    simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
    rw [ps_set_rfill _ _ _ _ (by omega)]
    exact slot_out_rfill hcl _ _ (by intro j hj; simp only [ps_rcnt_eq, ps_rhead_eq] at hj ⊢; omega)
  case hown => rclose hp

theorem RI.s281 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 281) : RI (step prog s k v) := by
  have hcl := clean_here hI hJ h hD k (by rw [hp]; decide) (by simp [dirtyOn, inR, hp])
  rwrite hp i281 ((s.cpu k).l "p")
  case hw => rfoot Or.inl ⟨_, Or.inr ⟨by rw [hp]; decide, rfl⟩,
    Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by simp [Expr.eval]⟩⟩
  case hq => rother hp (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by simp [Expr.eval]⟩)
  case hP =>
    intro _ _ _ _
    simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
    rw [ps_set_rcnt, show (s.cpu k).l "rc" + 1 = (ps s.g ((s.cpu k).l "p")).rcnt + 1 by
      rw [ps_rcnt_eq]; omega]
    have e : (s.g "rhead" ((s.cpu k).l "p") + s.g "rcnt" ((s.cpu k).l "p")) % 16 % 16 =
        (s.cpu k).l "ns" % 16 := by omega
    refine empty_rec hcl (by rw [ps_rcnt_eq]; omega) ?_ ?_
    · rw [ps_rlen_eq, ps_rhead_eq, ps_rcnt_eq, e]; exact v5
    · rw [ps_rfill_eq, ps_rhead_eq, ps_rcnt_eq, e]; exact v6
  case hown => rclose hp

theorem RI.s327 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 327) : RI (step prog s k v) := by
  rpure hp i327
  rclose hp

theorem RI.s328 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 328) : RI (step prog s k v) := by
  rpure hp i328
  rbranch ((.lt (.var "done") (.var "n"))) hp

theorem RI.s350 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 350) : RI (step prog s k v) := by
  rclean hp
  rpure hp i350
  rcloseW hp cl2 cl2 cl2

theorem RI.s351 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 351) : RI (step prog s k v) := by
  rpure hp i351
  rclose hp

theorem RI.s352 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 352) : RI (step prog s k v) := by
  rpure hp i352
  rclose hp

theorem RI.s353 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 353) : RI (step prog s k v) := by
  rpure hp i353
  rbranch ((.lt (.var "n") (.add (.sym "PIPE_BUF" 4096) (.lit 1)))) hp

theorem RI.s354 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 354) : RI (step prog s k v) := by
  rpure hp i354
  rclose hp

theorem RI.s356 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 356) : RI (step prog s k v) := by
  rclean hp
  rpure hp i356
  rcloseW hp cl6 cl6 cl6

theorem RI.s357 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 357) : RI (step prog s k v) := by
  rpure hp i357
  rclose hp

theorem RI.s358 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 358) : RI (step prog s k v) := by
  rpure hp i358
  rbranch ((.and (.lt (.var "n") (.sym "PIPE_BUF" 4096)) (.ne (.var "rc") (.lit 0)))) hp

theorem RI.s359 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 359) : RI (step prog s k v) := by
  rpure hp i359
  rclose hp

theorem RI.s360 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 360) : RI (step prog s k v) := by
  rpure hp i360
  rclose hp

theorem RI.s361 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 361) : RI (step prog s k v) := by
  rpure hp i361
  have hm : (s.cpu k).l "lt" % 16 = (s.cpu k).l "lt" := by omega
  rcloseW hp hm hm hm

theorem RI.s362 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 362) : RI (step prog s k v) := by
  rpure hp i362
  rbranch ((.lt (.add (.var "lf") (.var "n")) (.add (.sym "PIPE_BUF" 4096) (.lit 1)))) hp

theorem RI.s363 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 363) : RI (step prog s k v) := by
  rpure hp i363
  rclose hp

theorem RI.s366 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 366) : RI (step prog s k v) := by
  rpure hp i366
  rbranch ((.or (.lt (.var "room") (.var "need")) (.and (.eq (.var "mg") (.lit 0)) (.eq (.var "rc") (.sym "PIPE_RECS" 16))))) hp

theorem RI.s411 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 411) : RI (step prog s k v) := by
  rpure hp i411
  rclose hp

theorem RI.s412 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 412) : RI (step prog s k v) := by
  rpure hp i412
  rbranch ((.lt (.var "room") (.var "k"))) hp

theorem RI.s413 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 413) : RI (step prog s k v) := by
  rpure hp i413
  rclose hp

theorem RI.s414 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 414) : RI (step prog s k v) := by
  rpure hp i414
  rclose hp

theorem RI.s415 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 415) : RI (step prog s k v) := by
  rpure hp i415
  rclose hp

theorem RI.s416 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 416) : RI (step prog s k v) := by
  rpure hp i416
  rclose hp

theorem RI.s417 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 417) : RI (step prog s k v) := by
  rpure hp i417
  rclose hp

theorem RI.s418 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 418) : RI (step prog s k v) := by
  rpure hp i418
  have wA : ∀ x, x < (s.cpu k).l "i" →
      s.g "ring" ((s.cpu k).l "p" * 4096 + ((s.cpu k).l "hd" + (s.cpu k).l "ln" + x) % 4096) =
        s.g "hist" (((s.cpu k).l "gt" + x) * 3 + (s.cpu k).l "p") := by
    intro x hx; simpa only [Nat.mod_mod] using w32 x hx
  cases hb : Cond.eval (s.cpu k) (.lt (.var "i") (.var "k")) <;>
    simp only [execInstr, hb, Bool.false_eq_true, ↓reduceIte] <;>
    simp only [Cond.eval, decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_true,
        Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
        beq_eq_false_iff_ne, bne_eq_false_iff_eq, Bool.not_eq_true, Bool.not_eq_false] at hb <;>
    simp only [Expr.eval] at hb <;>
    constructor <;> first | rautoW hp wA wA wA | rautoW hp w33 w33 w33

theorem RI.s419 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 419) : RI (step prog s k v) := by
  rpure hp i419
  have wA : ∀ x, x < (s.cpu k).l "i" →
      s.g "ring" ((s.cpu k).l "p" * 4096 + ((s.cpu k).l "hd" + (s.cpu k).l "ln" + x) % 4096) =
        s.g "hist" (((s.cpu k).l "gt" + x) * 3 + (s.cpu k).l "p") := by
    intro x hx; simpa only [Nat.mod_mod] using w32 x hx
  have hm : ((s.cpu k).l "done" + (s.cpu k).l "i") % 8192 = (s.cpu k).l "done" + (s.cpu k).l "i" :=
    Nat.mod_eq_of_lt (by omega)
  constructor <;> first | rautoW hp wA hm hm | rautoW hp w33 hm hm

theorem RI.s420 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 420) : RI (step prog s k v) := by
  have hcl := clean_here hI hJ h hD k (by rw [hp]; decide) (by simp [dirtyOn, inR, hp])
  rwrite hp i420 ((s.cpu k).l "p")
  case hw => rfoot Or.inl ⟨_, Or.inr ⟨by rw [hp]; decide, rfl⟩,
    Or.inr (Or.inl ⟨rfl, by simp [Expr.eval]; omega⟩)⟩
  case hq => rother hp (Or.inr (Or.inl ⟨rfl, by simp [Expr.eval]; omega⟩))
  case hP =>
    intro _ _ _ _
    simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
    rw [ps_set_ring]
    exact ring_beyond hcl _ _ (by intro j hj; simp only [ps_len_eq, ps_head_eq] at hj ⊢; omega)
  case hown =>
    have wA : ∀ x, x < (s.cpu k).l "i" →
        (if ((s.cpu k).l "hd" + (s.cpu k).l "ln" + x) % 4096 =
            ((s.cpu k).l "hd" + (s.cpu k).l "ln" + (s.cpu k).l "i") % 4096 then (s.cpu k).l "c"
          else s.g "ring" ((s.cpu k).l "p" * 4096 + ((s.cpu k).l "hd" + (s.cpu k).l "ln" + x) % 4096)) =
        s.g "hist" (((s.cpu k).l "gt" + x) * 3 + (s.cpu k).l "p") := by
      intro x hx
      have hne : ¬ (((s.cpu k).l "hd" + (s.cpu k).l "ln" + x) % 4096 =
          ((s.cpu k).l "hd" + (s.cpu k).l "ln" + (s.cpu k).l "i") % 4096) := by omega
      simp only [hne, ↓reduceIte]
      simpa only [Nat.mod_mod] using w32 x hx
    constructor <;> first | rautoW hp wA wA wA | rautoW hp w33 w33 w33

theorem RI.s421 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 421) : RI (step prog s k v) := by
  have hcl := clean_here hI hJ h hD k (by rw [hp]; decide) (by simp [dirtyOn, inR, hp])
  have hpl : (s.cpu k).l "p" ≤ 2 := hD.loc k "p" (by simp [idLocals])
  rwrite hp i421 ((s.cpu k).l "p")
  case hw => rfoot Or.inl ⟨_, Or.inr ⟨by rw [hp]; decide, rfl⟩,
    Or.inr (Or.inr (Or.inl ⟨rfl, by simp [Expr.eval]; omega⟩))⟩
  case hq => rother hp (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [Expr.eval]; omega⟩)))
  case hP =>
    intro _ _ _ _
    simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
    rw [ps_set_hist]
    exact hist_beyond hcl _ _ (by rw [ps_wtot_eq]; omega)
  case hown =>
    have wA : ∀ x, x < (s.cpu k).l "i" →
        s.g "ring" ((s.cpu k).l "p" * 4096 + ((s.cpu k).l "hd" + (s.cpu k).l "ln" + x) % 4096) =
        (if ((s.cpu k).l "gt" + x) * 3 = ((s.cpu k).l "gt" + (s.cpu k).l "i") * 3 then (s.cpu k).l "c"
          else s.g "hist" (((s.cpu k).l "gt" + x) * 3 + (s.cpu k).l "p")) := by
      intro x hx
      have hne : ¬ (((s.cpu k).l "gt" + x) * 3 = ((s.cpu k).l "gt" + (s.cpu k).l "i") * 3) := by
        omega
      simp only [hne, ↓reduceIte]
      simpa only [Nat.mod_mod] using w32 x hx
    have wB : ∀ x, x < (s.cpu k).l "i" →
        (if ((s.cpu k).l "gt" + x) * 3 = ((s.cpu k).l "gt" + (s.cpu k).l "i") * 3 then (s.cpu k).l "c"
          else s.g "hist" (((s.cpu k).l "gt" + x) * 3 + (s.cpu k).l "p")) =
        s.g "wbuf" ((s.cpu k).id * 8192 + ((s.cpu k).l "done" + x) % 8192) := by
      intro x hx
      have hne : ¬ (((s.cpu k).l "gt" + x) * 3 = ((s.cpu k).l "gt" + (s.cpu k).l "i") * 3) := by
        omega
      simp only [hne, ↓reduceIte]
      exact w33 x hx
    have h35 := w35.1
    simp only [Nat.mod_mod] at h35
    constructor <;> first | rautoW hp wA wA wA | rautoW hp wB h35 h35

theorem RI.s422 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 422) : RI (step prog s k v) := by
  rpure hp i422
  have wA : ∀ x, x < (s.cpu k).l "i" + 1 →
      s.g "ring" ((s.cpu k).l "p" * 4096 + ((s.cpu k).l "hd" + (s.cpu k).l "ln" + x) % 4096) =
        s.g "hist" (((s.cpu k).l "gt" + x) * 3 + (s.cpu k).l "p") := by
    intro x hx
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx | rfl
    · simpa only [Nat.mod_mod] using w32 x hx
    · simp only [Nat.mod_mod] at w36; rw [w36.1.1, w36.1.2]
  have wB : ∀ x, x < (s.cpu k).l "i" + 1 →
      s.g "hist" (((s.cpu k).l "gt" + x) * 3 + (s.cpu k).l "p") =
        s.g "wbuf" ((s.cpu k).id * 8192 + ((s.cpu k).l "done" + x) % 8192) := by
    intro x hx
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx | rfl
    · exact w33 x hx
    · rw [w36.1.2, w36.2]
  constructor <;> first | rautoW hp wA wA wA | rautoW hp wB wB wB

theorem RI.s424 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 424) : RI (step prog s k v) := by
  have hcl := clean_here hI hJ h hD k (by rw [hp]; decide) (by simp [dirtyOn, inR, hp])
  rwrite hp i424 ((s.cpu k).l "p")
  case hw => rfoot Or.inl ⟨_, Or.inr ⟨by rw [hp]; decide, rfl⟩,
    Or.inl ⟨Or.inr (Or.inl rfl), by simp [Expr.eval]⟩⟩
  case hq => rother hp (Or.inl ⟨Or.inr (Or.inl rfl), by simp [Expr.eval]⟩)
  case hP =>
    intro _ _ _ hnd
    exact absurd (Or.inr ⟨by simp [execInstr], by simp [execInstr, hp, inR]⟩) hnd
  case hown =>
    have hok : PSOK (wrP1 (ps (s.g.set "len" ((s.cpu k).l "p") ((s.cpu k).l "ln" + (s.cpu k).l "k"))
        ((s.cpu k).l "p")) ((s.cpu k).l "mg") ((s.cpu k).l "rc") ((s.cpu k).l "k") ((s.cpu k).l "lt")
        ((s.cpu k).l "lf") ((s.cpu k).l "gt")) := by
      rw [ps_set_len]
      refine wr_start _ hcl w7 w28 w27 (by omega) (fun x hx => w32 x (by omega)) w13.1
        (fun hm => ?_) w22.2
      obtain ⟨⟨⟨-, hrc⟩, hlt⟩, hlf⟩ := w20 hm
      exact ⟨hrc, hlt, w21 hm, by omega⟩
    constructor <;> rautoW hp w33 hok hok

theorem RI.s425 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 425) : RI (step prog s k v) := by
  rwrite hp i425 ((s.cpu k).l "p")
  case hw => rfoot Or.inl ⟨_, Or.inr ⟨by rw [hp]; decide, rfl⟩,
    Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by simp [Expr.eval]⟩⟩
  case hq => rother hp (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by simp [Expr.eval]⟩)
  case hP =>
    intro _ _ _ hnd
    exact absurd (Or.inr ⟨by simp [execInstr], by simp [execInstr, hp, inR]⟩) hnd
  case hown =>
    have hok : PSOK (wrP2 (ps (s.g.set "wtot" ((s.cpu k).l "p") ((s.cpu k).l "gt" + (s.cpu k).l "k"))
        ((s.cpu k).l "p")) ((s.cpu k).l "mg") ((s.cpu k).l "rc") ((s.cpu k).l "k") ((s.cpu k).l "lt")
        ((s.cpu k).l "lf")) := by
      rw [ps_set_wtot]; exact w37
    constructor <;> rautoW hp w33 hok hok

theorem RI.s426 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 426) : RI (step prog s k v) := by
  have hinsN := i426
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  ropen hp
  refine h.pure k _ _ (by intro w i _; simp [execInstr])
    (by
      intro q hq
      simp [dirtyOn, inR, hp] at hq
      simp only [dirtyOn, inR, execInstr]
      split <;> simp [hq, hp]) ?_
  have hw := w39
  cases hb : Cond.eval (s.cpu k) (.ne (.var "mg") (.lit 0)) <;>
    simp only [execInstr, hb, Bool.false_eq_true, ↓reduceIte] <;>
    simp only [Cond.eval, decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_true,
        Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
        beq_eq_false_iff_ne, bne_eq_false_iff_eq, Bool.not_eq_true, Bool.not_eq_false] at hb <;>
    simp only [Expr.eval] at hb <;>
    rcloseW hp hw hw hw

theorem RI.s427 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 427) : RI (step prog s k v) := by
  rpure hp i427
  have hm : (s.cpu k).l "lt" % 16 = (s.cpu k).l "lt" := by have := w20 w40.1; omega
  have hw := w40.2
  simp only [hm] at w21
  rcloseW hp hm hw hw

theorem RI.s428 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 428) : RI (step prog s k v) := by
  rwrite hp i428 ((s.cpu k).l "p")
  case hw => rfoot Or.inl ⟨_, Or.inr ⟨by rw [hp]; decide, rfl⟩,
    Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, by simp [Expr.eval]; have := w20 w41.1.1; omega⟩))⟩
  case hq => rother hp (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl,
    by simp [Expr.eval]; have := w20 w41.1.1; omega⟩)))
  case hP =>
    intro _ _ _ hnd
    exact absurd (Or.inr ⟨by simp [execInstr], by simp [execInstr, hp, inR]⟩) hnd
  case hown =>
    have hok : PSOK (wrP3 (ps (s.g.set "rlen" ((s.cpu k).l "p" * 16 + (s.cpu k).l "lt")
        ((s.cpu k).l "rl" + (s.cpu k).l "k")) ((s.cpu k).l "p")) ((s.cpu k).l "mg") ((s.cpu k).l "rc")
        ((s.cpu k).l "k") ((s.cpu k).l "lt") ((s.cpu k).l "lf")) := by
      rw [ps_set_rlen _ _ _ _ (by have := w20 w41.1.1; omega)]
      have h2 := w41.2
      simp only [wrP2, w41.1.1, ↓reduceIte] at h2
      have e : (ps s.g ((s.cpu k).l "p")).rlen ((s.cpu k).l "lt") = (s.cpu k).l "rl" := w41.1.2.symm
      rw [e] at h2
      exact h2
    constructor <;> rautoW hp w33 hok hok

theorem RI.s429 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 429) : RI (step prog s k v) := by
  rwrite hp i429 ((s.cpu k).l "p")
  case hw => rfoot Or.inl ⟨_, Or.inr ⟨by rw [hp]; decide, rfl⟩,
    Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, by simp [Expr.eval]; have := w20 w42.1; omega⟩))⟩
  case hq => rother hp (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl,
    by simp [Expr.eval]; have := w20 w42.1; omega⟩)))
  case hP =>
    intro _ _ _ _
    simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
    rw [ps_set_rfill _ _ _ _ (by have := w20 w42.1; omega)]
    have h3 := w42.2
    simp only [wrP3, w42.1, ↓reduceIte] at h3
    exact h3
  case hown => constructor <;> rautoW hp w33 w33 w33

theorem RI.s431 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 431) : RI (step prog s k v) := by
  rpure hp i431
  have hw := w43.2
  rcloseW hp hw hw hw

theorem RI.s432 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 432) : RI (step prog s k v) := by
  rpure hp i432
  rclose hp

theorem RI.s433 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 433) : RI (step prog s k v) := by
  rwrite hp i433 ((s.cpu k).l "p")
  case hw => rfoot Or.inl ⟨_, Or.inr ⟨by rw [hp]; decide, rfl⟩,
    Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, by simp [Expr.eval]; omega⟩))⟩
  case hq => rother hp (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, by simp [Expr.eval]; omega⟩)))
  case hP =>
    intro _ _ _ hnd
    exact absurd (Or.inr ⟨by simp [execInstr], by simp [execInstr, hp, inR]⟩) hnd
  case hown =>
    have hok : PSOK (wrP3 (ps (s.g.set "rlen" ((s.cpu k).l "p" * 16 + (s.cpu k).l "ns")
        ((s.cpu k).l "k")) ((s.cpu k).l "p")) ((s.cpu k).l "mg") ((s.cpu k).l "rc")
        ((s.cpu k).l "k") ((s.cpu k).l "lt") ((s.cpu k).l "lf")) := by
      rw [ps_set_rlen _ _ _ _ (by omega)]
      have h2 := w47
      rw [w44.1] at h2 ⊢
      simp only [wrP2, ↓reduceIte] at h2
      rw [show (s.cpu k).l "ns" = ((ps s.g ((s.cpu k).l "p")).rhead + (s.cpu k).l "rc") % 16 by
        rw [ps_rhead_eq]; omega]
      exact h2
    constructor <;> rautoW hp w33 hok hok

theorem RI.s434 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 434) : RI (step prog s k v) := by
  rwrite hp i434 ((s.cpu k).l "p")
  case hw => rfoot Or.inl ⟨_, Or.inr ⟨by rw [hp]; decide, rfl⟩,
    Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, by simp [Expr.eval]; omega⟩))⟩
  case hq => rother hp (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, by simp [Expr.eval]; omega⟩)))
  case hP =>
    intro _ _ _ hnd
    exact absurd (Or.inr ⟨by simp [execInstr], by simp [execInstr, hp, inR]⟩) hnd
  case hown =>
    have hok : PSOK (wrP4 (ps (s.g.set "rfill" ((s.cpu k).l "p" * 16 + (s.cpu k).l "ns")
        ((s.cpu k).l "k")) ((s.cpu k).l "p")) ((s.cpu k).l "rc")) := by
      rw [ps_set_rfill _ _ _ _ (by omega)]
      have h3 := w48
      rw [w44.1] at h3
      simp only [wrP3, ↓reduceIte] at h3
      rw [show (s.cpu k).l "ns" = ((ps s.g ((s.cpu k).l "p")).rhead + (s.cpu k).l "rc") % 16 by
        rw [ps_rhead_eq]; omega]
      exact h3
    constructor <;> rautoW hp w33 hok hok

theorem RI.s435 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 435) : RI (step prog s k v) := by
  rwrite hp i435 ((s.cpu k).l "p")
  case hw => rfoot Or.inl ⟨_, Or.inr ⟨by rw [hp]; decide, rfl⟩,
    Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by simp [Expr.eval]⟩⟩
  case hq => rother hp (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by simp [Expr.eval]⟩)
  case hP =>
    intro _ _ _ _
    simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
    rw [ps_set_rcnt]
    exact w49.2
  case hown => constructor <;> rautoW hp w33 w33 w33

theorem RI.s436 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 436) : RI (step prog s k v) := by
  rpure hp i436
  rclose hp

theorem RI.s563 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 563) : RI (step prog s k v) := by
  rpure hp i563
  rbranch ((.eq (.var "re") (.lit 2))) hp

theorem RI.s564 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 564) : RI (step prog s k v) := by
  rpure hp i564
  rclose hp

theorem RI.s565 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 565) : RI (step prog s k v) := by
  rpure hp i565
  rchoose (4098) hp

theorem RI.s581 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 581) : RI (step prog s k v) := by
  rpure hp i581
  rclose hp

theorem RI.s582 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 582) : RI (step prog s k v) := by
  rpure hp i582
  rclose hp

theorem RI.s584 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 584) : RI (step prog s k v) := by
  rpure hp i584
  rbranch ((.and (.lt (.var "got") (.var "n")) (.ne (.var "rc") (.lit 0)))) hp

theorem RI.s585 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 585) : RI (step prog s k v) := by
  rpure hp i585
  rclose hp

theorem RI.s586 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 586) : RI (step prog s k v) := by
  rclean hp
  rpure hp i586
  have hm : (s.cpu k).l "rh" % 16 = (s.cpu k).l "rh" := Nat.mod_eq_of_lt (by omega)
  rcloseW hp hm hm hm

theorem RI.s587 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 587) : RI (step prog s k v) := by
  rpure hp i587
  rclose hp

theorem RI.s588 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 588) : RI (step prog s k v) := by
  rpure hp i588
  rbranch ((.lt (.sub (.var "n") (.var "got")) (.var "t"))) hp

theorem RI.s589 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 589) : RI (step prog s k v) := by
  rpure hp i589
  rclose hp

theorem RI.s591 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 591) : RI (step prog s k v) := by
  rpure hp i591
  rclose hp

theorem RI.s592 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 592) : RI (step prog s k v) := by
  rpure hp i592
  rclose hp

theorem RI.s593 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 593) : RI (step prog s k v) := by
  rpure hp i593
  rclose hp

theorem RI.s594 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 594) : RI (step prog s k v) := by
  rpure hp i594
  rclose hp

theorem RI.s595 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 595) : RI (step prog s k v) := by
  rpure hp i595
  rbranch ((.lt (.var "i") (.var "t"))) hp

theorem RI.s596 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 596) : RI (step prog s k v) := by
  rclean hp
  rpure hp i596
  have hl : (s.cpu k).l "rl" ≤ s.g "len" ((s.cpu k).l "p") := by
    rw [s10, s9]; exact cl9 (by omega)
  have hb := cl4 ((s.cpu k).l "i") (by omega)
  rw [← s14, ← s16, Nat.mod_mod] at hb
  rcloseW hp hb hb hb

theorem RI.s597 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 597) : RI (step prog s k v) := by
  rwrite hp i597 ((s.cpu k).l "p")
  case hw => rfoot Or.inr ⟨Or.inl rfl, by simp [Expr.eval]; omega⟩
  case hq =>
    intro q hqP
    refine ⟨fun w i hc => exec_g_frame _ _ _ v (fun r hr e => ?_), fun hd => ?_⟩
    · cases hr; rw [e.1] at hc; exact absurd hc (fun hc' => pcell_not_buf hc' (Or.inl rfl))
    · simp [dirtyOn, inR, hp] at hd
  case hP =>
    intro hz hle hoth _
    exact clean_keep_other h k rfl (by simp [dirtyOn, inR, hp]) hz hle hoth
  case hown =>
    constructor <;> first
      | rauto hp
      | (simp [execInstr, hp, inR, upd_apply, Expr.eval, Store.set_def, Q, B, ps_rtot_eq, ps_hist_eq,
          bf_rbuf_eq]
         first
           | (refine ⟨s7.1, fun x hx => ?_⟩
              have hne : ¬ (x % 8192 = (s.cpu k).l "got" + (s.cpu k).l "i") := by omega
              simp only [hne, ↓reduceIte]; exact s7.2 x hx)
           | (intro x hx
              have hne : ¬ (((s.cpu k).l "got" + x) % 8192 = (s.cpu k).l "got" + (s.cpu k).l "i") := by
                omega
              simp only [hne, ↓reduceIte]; exact s20 x hx))

theorem RI.s598 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 598) : RI (step prog s k v) := by
  rpure hp i598
  have a : ∀ x, x < (s.cpu k).l "i" + 1 →
      s.g "rbuf" ((s.cpu k).id * 8192 + ((s.cpu k).l "got" + x) % 8192) =
        s.g "hist" (((s.cpu k).l "gt" + x) * 3 + (s.cpu k).l "p") := by
    intro x hx
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx | hx
    · exact s20 x hx
    · rw [hx]; exact s22
  rcloseW hp a a a

theorem RI.s600 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 600) : RI (step prog s k v) := by
  have hcl := clean_here hI hJ h hD k (by rw [hp]; decide) (by simp [dirtyOn, inR, hp])
  rwrite hp i600 ((s.cpu k).l "p")
  case hw => rfoot Or.inl ⟨_, Or.inr ⟨by rw [hp]; decide, rfl⟩, Or.inl ⟨Or.inl rfl, by simp [Expr.eval]⟩⟩
  case hq => rother hp (Or.inl ⟨Or.inl rfl, by simp [Expr.eval]⟩)
  case hP =>
    intro _ _ _ hnd
    exact absurd (Or.inr ⟨by simp [execInstr], by simp [execInstr, hp, inR]⟩) hnd
  case hown =>
    have hT : PSOK (tkP1 (ps (s.g.set "head" ((s.cpu k).l "p")
        (((s.cpu k).l "hd" + (s.cpu k).l "t") % 4096)) ((s.cpu k).l "p"))
        ((s.cpu k).l "rh") ((s.cpu k).l "rl") ((s.cpu k).l "ln") ((s.cpu k).l "gt") ((s.cpu k).l "t")) := by
      rw [ps_set_head]
      exact tk_start _ hcl (by simp only [ps_rcnt_eq]; omega) s9 s10 s13.1 s14 s15 s16
    constructor
    case s23 => exact fun _ => hT
    all_goals rauto hp

theorem RI.s601 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 601) : RI (step prog s k v) := by
  rwrite hp i601 ((s.cpu k).l "p")
  case hw => rfoot Or.inl ⟨_, Or.inr ⟨by rw [hp]; decide, rfl⟩,
    Or.inl ⟨Or.inr (Or.inl rfl), by simp [Expr.eval]⟩⟩
  case hq => rother hp (Or.inl ⟨Or.inr (Or.inl rfl), by simp [Expr.eval]⟩)
  case hP =>
    intro _ _ _ hnd
    exact absurd (Or.inr ⟨by simp [execInstr], by simp [execInstr, hp, inR]⟩) hnd
  case hown =>
    have hT : PSOK (tkP2 (ps (s.g.set "len" ((s.cpu k).l "p") ((s.cpu k).l "ln" - (s.cpu k).l "t"))
        ((s.cpu k).l "p")) ((s.cpu k).l "rh") ((s.cpu k).l "rl") ((s.cpu k).l "gt") ((s.cpu k).l "t")) := by
      rw [ps_set_len]; exact s23
    constructor
    case s24 => exact fun _ => hT
    all_goals rauto hp

theorem RI.s602 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 602) : RI (step prog s k v) := by
  rwrite hp i602 ((s.cpu k).l "p")
  -- needs a clause `s31 : inR [(587, 602)] c.pc = true → c.l "rh" < 16` (ropen names it s31)
  case hw => rfoot Or.inl ⟨_, Or.inr ⟨by rw [hp]; decide, rfl⟩,
    Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, by simp [Expr.eval]; omega⟩))⟩
  case hq => rother hp (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, by simp [Expr.eval]; omega⟩)))
  case hP =>
    intro _ _ _ hnd
    exact absurd (Or.inr ⟨by simp [execInstr], by simp [execInstr, hp, inR]⟩) hnd
  case hown =>
    have hT : PSOK (tkP3 (ps (s.g.set "rlen" ((s.cpu k).l "p" * 16 + (s.cpu k).l "rh")
        ((s.cpu k).l "rl" - (s.cpu k).l "t")) ((s.cpu k).l "p"))
        ((s.cpu k).l "rh") ((s.cpu k).l "rl") ((s.cpu k).l "gt") ((s.cpu k).l "t")) := by
      rw [ps_set_rlen _ _ _ _ s31]; exact s24
    constructor
    case s25 => exact fun _ => hT
    all_goals rauto hp

theorem RI.s603 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 603) : RI (step prog s k v) := by
  rwrite hp i603 ((s.cpu k).l "p")
  case hw => rfoot Or.inl ⟨_, Or.inr ⟨by rw [hp]; decide, rfl⟩,
    Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [Expr.eval]⟩⟩
  case hq => rother hp (Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [Expr.eval]⟩)
  case hP =>
    intro _ _ _ hnd
    exact absurd (Or.inr ⟨by simp [execInstr], by simp [execInstr, hp, inR]⟩) hnd
  case hown =>
    have hT : PSOK (tkP4 (ps (s.g.set "rtot" ((s.cpu k).l "p") ((s.cpu k).l "gt" + (s.cpu k).l "t"))
        ((s.cpu k).l "p")) ((s.cpu k).l "rh") ((s.cpu k).l "rl") ((s.cpu k).l "t")) := by
      rw [ps_set_rtot]; exact s25
    constructor
    case s26 => exact fun _ => hT
    case s8 =>
      intro _
      simp [execInstr, upd_apply, Expr.eval, Store.set_def, Q, B, ps_rtot_eq, ps_hist_eq, bf_rbuf_eq]
      rw [s16]; exact s7
    all_goals rauto hp

theorem RI.s604 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 604) : RI (step prog s k v) := by
  rwrite hp i604 ((s.cpu k).l "p")
  case hw => intro w i _ _; rfl
  case hq =>
    intro q hqP
    refine ⟨fun w i _ => rfl, fun hd => ?_⟩
    simp [dirtyOn, inR, hp] at hd
    exact absurd hd.symm hqP
  case hP =>
    intro _ _ _ hnd
    by_cases e : (s.cpu k).l "rl" = (s.cpu k).l "t"
    · exact absurd (Or.inr ⟨by simp [execInstr], by simp [execInstr, Cond.eval, Expr.eval, hp, inR, e]⟩) hnd
    · simp only [tkP4, e, ↓reduceIte] at s26
      exact s26
  case hown => rbranch ((.eq (.var "rl") (.var "t"))) hp

theorem RI.s605 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 605) : RI (step prog s k v) := by
  rwrite hp i605 ((s.cpu k).l "p")
  case hw => rfoot Or.inl ⟨_, Or.inr ⟨by rw [hp]; decide, rfl⟩,
    Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by simp [Expr.eval]⟩⟩
  case hq => rother hp (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by simp [Expr.eval]⟩)
  case hP =>
    intro _ _ _ hnd
    exact absurd (Or.inr ⟨by simp [execInstr], by simp [execInstr, hp, inR]⟩) hnd
  case hown =>
    have hT : PSOK (tkP5 (ps (s.g.set "rhead" ((s.cpu k).l "p") (((s.cpu k).l "rh" + 1) % 16))
        ((s.cpu k).l "p")) ((s.cpu k).l "rc")) := by
      rw [ps_set_rhead, s5]
      simp only [tkP4, s28, ↓reduceIte] at s29
      exact s29
    constructor
    case s30 => exact fun _ => hT
    all_goals rauto hp

theorem RI.s606 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 606) : RI (step prog s k v) := by
  rwrite hp i606 ((s.cpu k).l "p")
  case hw => rfoot Or.inl ⟨_, Or.inr ⟨by rw [hp]; decide, rfl⟩,
    Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by simp [Expr.eval]⟩⟩
  case hq => rother hp (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by simp [Expr.eval]⟩)
  case hP =>
    intro _ _ _ _
    simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
    rw [ps_set_rcnt]
    exact s30
  case hown => rclose hp

theorem RI.s607 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 607) : RI (step prog s k v) := by
  rpure hp i607
  rclose hp

theorem RI.s609 (hI : Inv s) (hJ : J s) (hD : Ids s) (h : RI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 609) : RI (step prog s k v) := by
  rpure hp i609
  have hle : (s.cpu k).l "got" + (s.cpu k).l "t" ≤ s.g "rtot" ((s.cpu k).l "p") := by
    have := s8.1; omega
  have a : ∀ x, x < (s.cpu k).l "got" + (s.cpu k).l "t" →
      s.g "rbuf" ((s.cpu k).id * 8192 + x % 8192) =
        s.g "hist" ((s.g "rtot" ((s.cpu k).l "p") - ((s.cpu k).l "got" + (s.cpu k).l "t") + x) * 3 +
          (s.cpu k).l "p") := by
    intro x hx
    by_cases hlt : x < (s.cpu k).l "got"
    · rw [s8.2 x hlt]; congr 2; omega
    · have e := s20 (x - (s.cpu k).l "got") (by omega)
      rw [show (s.cpu k).l "got" + (x - (s.cpu k).l "got") = x by omega] at e
      rw [e]; congr 2; omega
  constructor <;> first
    | rautoW hp hle hle hle
    | (simp [execInstr, hp, inR, upd_apply, Expr.eval, Q, B, ps_rtot_eq, ps_hist_eq, bf_rbuf_eq]
       exact ⟨hle, a⟩)

end Files.Pipe2
