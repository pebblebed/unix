-- Copyright 2026 Pebblebed Management Company, LLC.
import files.pipe2_wake

/-!
# files/pipe2_wake_step.lean

The instructions of files/pipe2_wake.lean's `special4`, a lemma each
(`WI.s11` ...); files/pipe2_wakeup.lean puts them together. Each goes
through `WI.gen`: the CPU's facts opened at its pc (`wopen`), each fact
of the post-state, its own wait, and every sleeper's wait and debt
closed by `simp` and `omega` (`wclose`), or by hand: a store of a word a
wait decides on either keeps a sleeper's condition (a write makes a
writer no less blocked) or leaves its CPU owing the wake.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Files.Pipe2
open Model Model.Wait Concurrency.Adaptive Concurrency.Adaptive.Spec
variable {n : Nat} {s : Sys n}

/-! ## The words, as the store has them -/

theorem wv_rcnt_eq (g : Store) (P : Nat) : (wv g P).rcnt = g "rcnt" P := rfl
theorem wv_len_eq (g : Store) (P : Nat) : (wv g P).len = g "len" P := rfl
theorem wv_readers_eq (g : Store) (P : Nat) : (wv g P).readers = g "readers" P := rfl
theorem wv_writers_eq (g : Store) (P : Nat) : (wv g P).writers = g "writers" P := rfl
theorem wv_rhead_eq (g : Store) (P : Nat) : (wv g P).rhead = g "rhead" P := rfl
theorem wv_rfill_eq (g : Store) (P x : Nat) : (wv g P).rfill x = g "rfill" (P * 16 + x % 16) := rfl


/-! ## A store, as the words a wait decides on see it -/

/-- A store to a word of another pipe. -/
theorem wv_set_ne (g : Store) {w : String} {P Q : Nat} (v : Nat) (hw : w ≠ "rfill") (h : Q ≠ P) :
    wv (g.set w P v) Q = wv g Q := by
  unfold wv
  have hw' : ¬ ("rfill" = w) := fun e => hw e.symm
  simp only [Store.set_def, h, and_false, ↓reduceIte, hw', false_and]

theorem wv_set_rfill_ne (g : Store) {P Q : Nat} (x v : Nat) (hx : x < 16) (h : Q ≠ P) :
    wv (g.set "rfill" (P * 16 + x) v) Q = wv g Q := by
  unfold wv
  congr 1; funext y
  have : ¬ (Q * 16 + y % 16 = P * 16 + x) := by omega
  simp only [Store.set_def, this, and_false, ↓reduceIte]

theorem wv_set_rfill (g : Store) (P x v : Nat) (hx : x < 16) :
    wv (g.set "rfill" (P * 16 + x) v) P = { wv g P with rfill := fupd16 (wv g P).rfill x v } := by
  unfold wv
  congr 1; funext y
  by_cases hy : y % 16 = x % 16
  · rw [fupd16_eq hy]
    have : P * 16 + y % 16 = P * 16 + x := by omega
    simp only [Store.set_def, this, and_self, ↓reduceIte]
  · rw [fupd16_ne hy]
    have : ¬ (P * 16 + y % 16 = P * 16 + x) := by omega
    simp only [Store.set_def, this, and_false, ↓reduceIte]

theorem wv_set_other (g : Store) {w : String} (i v Q : Nat)
    (hw : w ≠ "rcnt" ∧ w ≠ "len" ∧ w ≠ "readers" ∧ w ≠ "writers" ∧ w ≠ "rhead" ∧ w ≠ "rfill") :
    wv (g.set w i v) Q = wv g Q := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw
  unfold wv
  simp only [Store.set_def, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5,
    Ne.symm h6, false_and, ↓reduceIte]

theorem wv_set_len (g : Store) (P v : Nat) : wv (g.set "len" P v) P = { wv g P with len := v } := by
  unfold wv; simp [Store.set_def]
theorem wv_set_rcnt (g : Store) (P v : Nat) : wv (g.set "rcnt" P v) P = { wv g P with rcnt := v } := by
  unfold wv; simp [Store.set_def]
theorem wv_set_readers (g : Store) (P v : Nat) :
    wv (g.set "readers" P v) P = { wv g P with readers := v } := by
  unfold wv; simp [Store.set_def]
theorem wv_set_writers (g : Store) (P v : Nat) :
    wv (g.set "writers" P v) P = { wv g P with writers := v } := by
  unfold wv; simp [Store.set_def]
theorem wv_set_rhead (g : Store) (P v : Nat) :
    wv (g.set "rhead" P v) P = { wv g P with rhead := v } := by
  unfold wv; simp [Store.set_def]

/-- Two CPUs holding pipes' locks hold different pipes'. -/
theorem held_other (hI : Inv s) {c k : Fin n} (hck : c ≠ k) (hc : heldPc (s.cpu c).pc = true)
    (hk : heldPc (s.cpu k).pc = true) : (s.cpu c).l "p" ≠ (s.cpu k).l "p" := fun e =>
  hck (mutex_l hI c k (Or.inl hc) (Or.inl hk)
    (by rw [(hI.cpu c).lp (held_lp hc), (hI.cpu k).lp (held_lp hk), e]))

/-! ## The instructions -/

set_option maxRecDepth 100000 in
theorem j11 : prog[11]? = some (.store (Ref.at "len" (.var "np")) (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j12 : prog[12]? = some (.store (Ref.at "rhead" (.var "np")) (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j13 : prog[13]? = some (.store (Ref.at "rcnt" (.var "np")) (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j16 : prog[16]? = some (.store (Ref.at "readers" (.var "np")) (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j17 : prog[17]? = some (.store (Ref.at "writers" (.var "np")) (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j95 : prog[95]? = some (.br (.ne (.var "rc") (.lit 0)) 121) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j122 : prog[122]? = some (.load "wr" (Ref.at "writers" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j123 : prog[123]? = some (.br (.or (.eq (.var "wr") (.lit 0)) (.eq (.var "first") (.lit 0))) 129) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j135 : prog[135]? = some (.load "sq" (Ref.at "rseq" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j191 : prog[191]? = some (.store (Ref.at "len" (.var "p")) (.sub (.var "ln") (.var "m"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j195 : prog[195]? = some (.load "rc" (Ref.at "rcnt" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j196 : prog[196]? = some (.store (Ref.at "rhead" (.var "p")) (.mod (.add (.var "rh") (.lit 1)) (.sym "PIPE_RECS" 16))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j197 : prog[197]? = some (.store (Ref.at "rcnt" (.var "p")) (.sub (.var "rc") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j201 : prog[201]? = some (.fetchAdd "_" (Ref.at "wseq" (.var "p")) (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j252 : prog[252]? = some (.load "rd" (Ref.at "readers" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j253 : prog[253]? = some (.br (.eq (.var "rd") (.lit 0)) 260) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j260 : prog[260]? = some (.load "rc" (Ref.at "rcnt" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j261 : prog[261]? = some (.assign "mg" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j262 : prog[262]? = some (.br (.and (.lt (.var "n") (.sym "PIPE_BUF" 4096)) (.ne (.var "rc") (.lit 0))) 270) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j263 : prog[263]? = some (.load "rh" (Ref.at "rhead" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j264 : prog[264]? = some (.assign "lt" (.mod (.add (.var "rh") (.sub (.var "rc") (.lit 1))) (.sym "PIPE_RECS" 16))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j265 : prog[265]? = some (.load "lf" (Ref.at "rfill" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "lt")))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j266 : prog[266]? = some (.br (.lt (.add (.var "lf") (.var "n")) (.add (.sym "PIPE_BUF" 4096) (.lit 1))) 269) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j267 : prog[267]? = some (.assign "mg" (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j270 : prog[270]? = some (.br (.ne (.var "mg") (.lit 0)) 276) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j276 : prog[276]? = some (.br (.lt (.var "rc") (.sym "PIPE_RECS" 16)) 288) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j280 : prog[280]? = some (.store (Ref.at "rfill" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "ns"))) (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j281 : prog[281]? = some (.store (Ref.at "rcnt" (.var "p")) (.add (.var "rc") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j284 : prog[284]? = some (.fetchAdd "_" (Ref.at "rseq" (.var "p")) (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j294 : prog[294]? = some (.load "sq" (Ref.at "wseq" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j338 : prog[338]? = some (.load "rd" (Ref.at "readers" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j339 : prog[339]? = some (.br (.eq (.var "rd") (.lit 0)) 350) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j350 : prog[350]? = some (.load "ln" (Ref.at "len" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j351 : prog[351]? = some (.assign "room" (.sub (.sym "PIPE_SIZE" 4096) (.var "ln"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j356 : prog[356]? = some (.load "rc" (Ref.at "rcnt" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j357 : prog[357]? = some (.assign "mg" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j358 : prog[358]? = some (.br (.and (.lt (.var "n") (.sym "PIPE_BUF" 4096)) (.ne (.var "rc") (.lit 0))) 366) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j359 : prog[359]? = some (.load "rh" (Ref.at "rhead" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j360 : prog[360]? = some (.assign "lt" (.mod (.add (.var "rh") (.sub (.var "rc") (.lit 1))) (.sym "PIPE_RECS" 16))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j361 : prog[361]? = some (.load "lf" (Ref.at "rfill" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "lt")))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j362 : prog[362]? = some (.br (.lt (.add (.var "lf") (.var "n")) (.add (.sym "PIPE_BUF" 4096) (.lit 1))) 365) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j363 : prog[363]? = some (.assign "mg" (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j366 : prog[366]? = some (.br (.or (.lt (.var "room") (.var "need")) (.and (.eq (.var "mg") (.lit 0)) (.eq (.var "rc") (.sym "PIPE_RECS" 16)))) 411) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j376 : prog[376]? = some (.load "sq" (Ref.at "wseq" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j424 : prog[424]? = some (.store (Ref.at "len" (.var "p")) (.add (.var "ln") (.var "k"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j429 : prog[429]? = some (.store (Ref.at "rfill" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "lt"))) (.add (.var "lf") (.var "k"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j434 : prog[434]? = some (.store (Ref.at "rfill" (.add (.mul (.var "p") (.sym "PIPE_RECS" 16)) (.var "ns"))) (.var "k")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j435 : prog[435]? = some (.store (Ref.at "rcnt" (.var "p")) (.add (.var "rc") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j439 : prog[439]? = some (.fetchAdd "_" (Ref.at "rseq" (.var "p")) (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j452 : prog[452]? = some (.assign "rdr" (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j462 : prog[462]? = some (.br (.ne (.var "rdr") (.lit 0)) 466) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j464 : prog[464]? = some (.store (Ref.at "readers" (.var "p")) (.sub (.var "e") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j467 : prog[467]? = some (.store (Ref.at "writers" (.var "p")) (.sub (.var "e") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j470 : prog[470]? = some (.br (.ne (.var "rdr") (.lit 0)) 473) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j471 : prog[471]? = some (.fetchAdd "_" (Ref.at "wseq" (.var "p")) (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j473 : prog[473]? = some (.fetchAdd "_" (Ref.at "rseq" (.var "p")) (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j484 : prog[484]? = some (.assign "rdr" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j494 : prog[494]? = some (.br (.ne (.var "rdr") (.lit 0)) 498) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j496 : prog[496]? = some (.store (Ref.at "readers" (.var "p")) (.sub (.var "e") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j499 : prog[499]? = some (.store (Ref.at "writers" (.var "p")) (.sub (.var "e") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j502 : prog[502]? = some (.br (.ne (.var "rdr") (.lit 0)) 505) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j503 : prog[503]? = some (.fetchAdd "_" (Ref.at "wseq" (.var "p")) (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j505 : prog[505]? = some (.fetchAdd "_" (Ref.at "rseq" (.var "p")) (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j524 : prog[524]? = some (.load "rc" (Ref.at "rcnt" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j525 : prog[525]? = some (.load "wr" (Ref.at "writers" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j528 : prog[528]? = some (.assign "ev" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j529 : prog[529]? = some (.br (.ne (.var "rc") (.lit 0)) 532) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j530 : prog[530]? = some (.assign "ev" (.add (.var "ev") (.sym "POLLIN" 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j531 : prog[531]? = some (.jmp 532) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j532 : prog[532]? = some (.br (.eq (.var "wr") (.lit 0)) 535) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j533 : prog[533]? = some (.assign "ev" (.add (.var "ev") (.sym "POLLHUP" 16))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j534 : prog[534]? = some (.jmp 535) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j549 : prog[549]? = some (.load "ln" (Ref.at "len" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j550 : prog[550]? = some (.load "rc" (Ref.at "rcnt" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j551 : prog[551]? = some (.load "rd" (Ref.at "readers" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j554 : prog[554]? = some (.assign "ev" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j555 : prog[555]? = some (.br (.and (.lt (.var "ln") (.sym "PIPE_SIZE" 4096)) (.lt (.var "rc") (.sym "PIPE_RECS" 16))) 558) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j556 : prog[556]? = some (.assign "ev" (.add (.var "ev") (.sym "POLLOUT" 4))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j557 : prog[557]? = some (.jmp 558) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j558 : prog[558]? = some (.br (.eq (.var "rd") (.lit 0)) 561) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j559 : prog[559]? = some (.assign "ev" (.add (.var "ev") (.sym "POLLERR" 8))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j560 : prog[560]? = some (.jmp 561) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j581 : prog[581]? = some (.assign "got" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j583 : prog[583]? = some (.assign "rc0" (.var "rc")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j588 : prog[588]? = some (.br (.lt (.sub (.var "n") (.var "got")) (.var "t")) 591) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j589 : prog[589]? = some (.assign "t" (.sub (.var "n") (.var "got"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j600 : prog[600]? = some (.store (Ref.at "head" (.var "p")) (.mod (.add (.var "hd") (.var "t")) (.sym "PIPE_SIZE" 4096))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j601 : prog[601]? = some (.store (Ref.at "len" (.var "p")) (.sub (.var "ln") (.var "t"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j604 : prog[604]? = some (.br (.eq (.var "rl") (.var "t")) 609) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j605 : prog[605]? = some (.store (Ref.at "rhead" (.var "p")) (.mod (.add (.var "rh") (.lit 1)) (.sym "PIPE_RECS" 16))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j606 : prog[606]? = some (.store (Ref.at "rcnt" (.var "p")) (.sub (.var "rc") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j607 : prog[607]? = some (.assign "rc" (.sub (.var "rc") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j609 : prog[609]? = some (.assign "got" (.add (.var "got") (.var "t"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j610 : prog[610]? = some (.jmp 584) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j611 : prog[611]? = some (.br (.ne (.var "rc0") (.lit 0)) 620) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j614 : prog[614]? = some (.fetchAdd "_" (Ref.at "wseq" (.var "p")) (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j620 : prog[620]? = some (.load "wr" (Ref.at "writers" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j621 : prog[621]? = some (.br (.eq (.var "wr") (.lit 0)) 627) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem j633 : prog[633]? = some (.load "sq" (Ref.at "rseq" (.var "p"))) := by rw [prog_eq]; rfl

/-! ## The macros -/

set_option hygiene false in
/-- `k`'s facts at the pc `hp` names, each reduced to what it says
there, its pipe's words as the store has them. -/
macro "wopen " hp:ident : tactic =>
  `(tactic| (
    obtain ⟨
      pk1, pk2, pk3, pk4, pk5, cm1, sk0, sk1, sk2, sk3, sk9, sk4, sk5, sk6, sk7, sk8, wr1, wr2,
      wr3, wr4, wr7, wr8, wr9, wr10, wr11, wr12, wr13, wr14, wr15, wr5, wr6, wf1, wf2, wf3, wf4,
      wf0, wf9, wf10, wf11, wf12, wf13, wf14, wf5, wf6, wf7, wf8, cl1, cl2, cl3, cl4, pr1, pr2,
      pr3, pr4, pr5, pr6, pr7, pr8, pr9, pw1, pw2, pw3, pw4, pw5, pw6, pw7, pw8, pw9, pw10⟩ := h.cpu k
    simp only [$hp:ident, inR, List.any_cons, List.any_nil, Nat.reduceLeDiff, decide_true,
      decide_false, Bool.and_true, Bool.and_false, Bool.or_false, Bool.or_true, Bool.true_and,
      Bool.false_and, Bool.false_or, Bool.true_or, Bool.false_eq_true, true_implies,
      false_implies, Wc, MG, RB, WB, FB, wv_rcnt_eq, wv_len_eq, wv_readers_eq, wv_writers_eq, wv_rhead_eq, wv_rfill_eq] at pk1 pk2 pk3 pk4 pk5 cm1 sk0 sk1 sk2 sk3 sk9 sk4 sk5 sk6 sk7 sk8 wr1 wr2 wr3 wr4 wr7 wr8 wr9 wr10 wr11 wr12 wr13 wr14 wr15 wr5 wr6 wf1 wf2 wf3 wf4 wf0 wf9 wf10 wf11 wf12 wf13 wf14 wf5 wf6 wf7 wf8 cl1 cl2 cl3 cl4 pr1 pr2 pr3 pr4 pr5 pr6 pr7 pr8 pr9 pw1 pw2 pw3 pw4 pw5 pw6 pw7 pw8 pw9 pw10))

set_option hygiene false in
/-- One fact of the post-state: vacuous, or by `simp` and `omega`. -/
macro "wauto " hp:ident : tactic =>
  `(tactic| first
    | (intro hr; simp [execInstr, $hp:ident, inR] at hr; done)
    | (simp [execInstr, $hp:ident, inR, upd_apply, Expr.eval, Cond.eval, Store.set_def, Wc,
        MG, RB, WB, FB, wv_rcnt_eq, wv_len_eq, wv_readers_eq, wv_writers_eq, wv_rhead_eq, wv_rfill_eq]; done)
    | (simp [execInstr, $hp:ident, inR, upd_apply, Expr.eval, Cond.eval, Store.set_def, Wc,
        MG, RB, WB, FB, wv_rcnt_eq, wv_len_eq, wv_readers_eq, wv_writers_eq, wv_rhead_eq, wv_rfill_eq] <;> omega))

set_option hygiene false in
/-- The step starts no wait of its own (`hkR`, `hkW`, `hkF`). -/
macro "wslp " hp:ident : tactic =>
  `(tactic| (intro hr _; simp [slpR, slpW, slpF, inR, execInstr, $hp:ident] at hr; done))

set_option hygiene false in
/-- A sleeper's condition is as it was, and the CPU owed nothing
(`hoR`, `hoW`, `hoF`). -/
macro "wowe " hp:ident : tactic =>
  `(tactic| (intro _ _ _ _; exact ⟨Or.inl, fun ho => by simp [oweR, oweW, inR, $hp:ident] at ho⟩))

set_option hygiene false in
/-- A wait's start: the CPU is right to sleep by its facts. -/
macro "wstart " hp:ident : tactic =>
  `(tactic| (intro _ _; left; simp [RB, WB, FB, MG, Wc, wv_rcnt_eq, wv_len_eq, wv_readers_eq,
    wv_writers_eq, wv_rhead_eq, wv_rfill_eq, execInstr, upd_apply, Expr.eval]; omega))

set_option hygiene false in
macro "wclose " hp:ident : tactic =>
  `(tactic| (all_goals first | wslp $hp | wowe $hp | (constructor <;> wauto $hp) | wstart $hp))

set_option hygiene false in
/-- `wauto` with one more rewrite. -/
macro "wautoW " hp:ident a:ident : tactic =>
  `(tactic| first
    | (intro hr; simp [execInstr, $hp:ident, inR] at hr; done)
    | (simp [execInstr, $hp:ident, inR, upd_apply, Expr.eval, Cond.eval, Store.set_def, Wc,
        MG, RB, WB, FB, wv_rcnt_eq, wv_len_eq, wv_readers_eq, wv_writers_eq, wv_rhead_eq, wv_rfill_eq, $a:ident]; done)
    | (simp [execInstr, $hp:ident, inR, upd_apply, Expr.eval, Cond.eval, Store.set_def, Wc,
        MG, RB, WB, FB, wv_rcnt_eq, wv_len_eq, wv_readers_eq, wv_writers_eq, wv_rhead_eq, wv_rfill_eq, $a:ident] <;> omega))

set_option hygiene false in
macro "wcloseW " hp:ident a:ident : tactic =>
  `(tactic| (all_goals first | wslp $hp | wowe $hp | (constructor <;> wautoW $hp $a)))

set_option hygiene false in
/-- An instruction that writes none of the words. -/
macro "wpure " hp:ident pn:ident : tactic =>
  `(tactic| (
    have hinsN := $pn
    rw [← $hp] at hinsN
    rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
    wopen $hp
    refine h.gen (fun c => (hI.cpu c).alive) k _ _ (fun c _ _ => rfl)
      (fun P => ⟨Nat.le_refl _, Nat.le_refl _⟩) ?_ ?_ ?_ ?_ ?_ ?_ ?_))

set_option hygiene false in
/-- A test: each way. -/
macro "wbranch " cnd:term:max hp:ident : tactic =>
  `(tactic| (
    all_goals (cases hb : Cond.eval (s.cpu k) $cnd <;>
      (try simp only [execInstr, hb, Bool.false_eq_true, ↓reduceIte]) <;>
      simp only [Cond.eval, decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_true,
        Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
        beq_eq_false_iff_ne, bne_eq_false_iff_eq, Bool.not_eq_true, Bool.not_eq_false] at hb <;>
      simp only [Expr.eval] at hb)
    all_goals first | wslp $hp | wowe $hp | (constructor <;> wauto $hp)))

/-! ## The cases -/

set_option maxRecDepth 100000 in
/-- A sleeper and a holder of a pipe's lock have a stake in its `p`, by
the pc (pipe2_safe.lean's `stkP`), every pc below 660. -/
theorem wA_stk_table : (List.range 660).all (fun pc =>
    !(heldPc pc || slpR pc || slpW pc || slpF pc) || deadPc pc || stkP pc) = true := by
  decide +kernel

theorem wA_stk {pc : Nat} (h : (heldPc pc || slpR pc || slpW pc || slpF pc) = true)
    (hd : deadPc pc = false) : stkP pc = true := by
  have hb : pc < 660 := by
    simp only [heldPc, slpR, slpW, slpF, inR, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  have := List.all_eq_true.1 wA_stk_table pc (List.mem_range.2 hb)
  simpa [h, hd] using this

/-- The maker (10 to 18) is alone with `np`: a sleeper or a lock holder
is on another pipe. -/
theorem wA_mk (hJ : J s) (hal : ∀ c, deadPc (s.cpu c).pc = false) {k c : Fin n} (hck : c ≠ k)
    (hk1 : 10 ≤ (s.cpu k).pc) (hk2 : (s.cpu k).pc ≤ 18)
    (hc : (heldPc (s.cpu c).pc || slpR (s.cpu c).pc || slpW (s.cpu c).pc ||
      slpF (s.cpu c).pc) = true) :
    (s.cpu c).l "p" ≠ (s.cpu k).l "np" := by
  intro e
  have hst := stkP_stake (hJ.loc c) (wA_stk hc (hal c))
  rw [e] at hst
  have h9 : ¬ (inR [(9, 9)] (s.cpu k).pc = true) := by
    simp only [inR, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true,
      decide_eq_true_eq]
    omega
  have h10 : inR [(10, 18)] (s.cpu k).pc = true := by
    simp only [inR, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true,
      decide_eq_true_eq]
    omega
  have hnz : (s.cpu k).l "np" ≠ 0 := (hJ.loc k).npnz (by
    simp only [npnzPc, inR, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true,
      decide_eq_true_eq]
    omega)
  have hmk : (view (s.cpu k)).mkr = (s.cpu k).l "np" := by
    simp only [view, mKd, h9, h10, Bool.false_eq_true, ↓reduceIte, Src.eval]
  exact (hJ.alone k _ hnz (Or.inr hmk)).1 c hck hst

/-- A fetch-and-add of one counts its word up. -/
theorem wA_fa_le (g : Store) (w : String) (i : Nat) (x : String) (P : Nat) :
    g x P ≤ g.set w i (g w i + 1) x P := by
  simp only [Store.set_def]
  split
  · next hh => obtain ⟨rfl, rfl⟩ := hh; omega
  · exact Nat.le_refl _

theorem WI.s11 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 11) : WI (step prog s k v) := by
  have hinsN := j11
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  have hal : ∀ c, deadPc (s.cpu c).pc = false := fun c => (hI.cpu c).alive
  have hmk : ∀ c, c ≠ k → (heldPc (s.cpu c).pc || slpR (s.cpu c).pc || slpW (s.cpu c).pc ||
      slpF (s.cpu c).pc) = true → (s.cpu c).l "p" ≠ (s.cpu k).l "np" :=
    fun c hck hc => wA_mk hJ hal hck (by omega) (by omega) hc
  wopen hp
  simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
  refine h.gen hal k _ _ ?hfr ?hseq ?own ?kR ?kW ?kF ?oR ?oW ?oF
  case hfr =>
    intro c hck hc
    exact wv_set_ne _ _ (by decide) (hmk c hck (by simp [hc]))
  case hseq => intro P; simp [Store.set_def]
  case own => constructor <;> wauto hp
  case kR => wslp hp
  case kW => wslp hp
  case kF => wslp hp
  case oR =>
    intro c hck hs _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweR, inR, hp] at ho⟩
    simp only [Wc]; rw [wv_set_ne _ _ (by decide) (hmk c hck (by simp [hs]))]; exact hc
  case oW =>
    intro c hck hs _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    simp only [Wc]; rw [wv_set_ne _ _ (by decide) (hmk c hck (by simp [hs]))]; exact hc
  case oF =>
    intro c hck hs _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    simp only [Wc]; rw [wv_set_ne _ _ (by decide) (hmk c hck (by simp [hs]))]; exact hc

theorem WI.s12 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 12) : WI (step prog s k v) := by
  have hinsN := j12
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  have hal : ∀ c, deadPc (s.cpu c).pc = false := fun c => (hI.cpu c).alive
  have hmk : ∀ c, c ≠ k → (heldPc (s.cpu c).pc || slpR (s.cpu c).pc || slpW (s.cpu c).pc ||
      slpF (s.cpu c).pc) = true → (s.cpu c).l "p" ≠ (s.cpu k).l "np" :=
    fun c hck hc => wA_mk hJ hal hck (by omega) (by omega) hc
  wopen hp
  simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
  refine h.gen hal k _ _ ?hfr ?hseq ?own ?kR ?kW ?kF ?oR ?oW ?oF
  case hfr =>
    intro c hck hc
    exact wv_set_ne _ _ (by decide) (hmk c hck (by simp [hc]))
  case hseq => intro P; simp [Store.set_def]
  case own => constructor <;> wauto hp
  case kR => wslp hp
  case kW => wslp hp
  case kF => wslp hp
  case oR =>
    intro c hck hs _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweR, inR, hp] at ho⟩
    simp only [Wc]; rw [wv_set_ne _ _ (by decide) (hmk c hck (by simp [hs]))]; exact hc
  case oW =>
    intro c hck hs _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    simp only [Wc]; rw [wv_set_ne _ _ (by decide) (hmk c hck (by simp [hs]))]; exact hc
  case oF =>
    intro c hck hs _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    simp only [Wc]; rw [wv_set_ne _ _ (by decide) (hmk c hck (by simp [hs]))]; exact hc

theorem WI.s13 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 13) : WI (step prog s k v) := by
  have hinsN := j13
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  have hal : ∀ c, deadPc (s.cpu c).pc = false := fun c => (hI.cpu c).alive
  have hmk : ∀ c, c ≠ k → (heldPc (s.cpu c).pc || slpR (s.cpu c).pc || slpW (s.cpu c).pc ||
      slpF (s.cpu c).pc) = true → (s.cpu c).l "p" ≠ (s.cpu k).l "np" :=
    fun c hck hc => wA_mk hJ hal hck (by omega) (by omega) hc
  wopen hp
  simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
  refine h.gen hal k _ _ ?hfr ?hseq ?own ?kR ?kW ?kF ?oR ?oW ?oF
  case hfr =>
    intro c hck hc
    exact wv_set_ne _ _ (by decide) (hmk c hck (by simp [hc]))
  case hseq => intro P; simp [Store.set_def]
  case own => constructor <;> wauto hp
  case kR => wslp hp
  case kW => wslp hp
  case kF => wslp hp
  case oR =>
    intro c hck hs _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweR, inR, hp] at ho⟩
    simp only [Wc]; rw [wv_set_ne _ _ (by decide) (hmk c hck (by simp [hs]))]; exact hc
  case oW =>
    intro c hck hs _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    simp only [Wc]; rw [wv_set_ne _ _ (by decide) (hmk c hck (by simp [hs]))]; exact hc
  case oF =>
    intro c hck hs _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    simp only [Wc]; rw [wv_set_ne _ _ (by decide) (hmk c hck (by simp [hs]))]; exact hc

theorem WI.s16 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 16) : WI (step prog s k v) := by
  have hinsN := j16
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  have hal : ∀ c, deadPc (s.cpu c).pc = false := fun c => (hI.cpu c).alive
  have hmk : ∀ c, c ≠ k → (heldPc (s.cpu c).pc || slpR (s.cpu c).pc || slpW (s.cpu c).pc ||
      slpF (s.cpu c).pc) = true → (s.cpu c).l "p" ≠ (s.cpu k).l "np" :=
    fun c hck hc => wA_mk hJ hal hck (by omega) (by omega) hc
  wopen hp
  simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
  refine h.gen hal k _ _ ?hfr ?hseq ?own ?kR ?kW ?kF ?oR ?oW ?oF
  case hfr =>
    intro c hck hc
    exact wv_set_ne _ _ (by decide) (hmk c hck (by simp [hc]))
  case hseq => intro P; simp [Store.set_def]
  case own => constructor <;> wauto hp
  case kR => wslp hp
  case kW => wslp hp
  case kF => wslp hp
  case oR =>
    intro c hck hs _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweR, inR, hp] at ho⟩
    simp only [Wc]; rw [wv_set_ne _ _ (by decide) (hmk c hck (by simp [hs]))]; exact hc
  case oW =>
    intro c hck hs _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    simp only [Wc]; rw [wv_set_ne _ _ (by decide) (hmk c hck (by simp [hs]))]; exact hc
  case oF =>
    intro c hck hs _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    simp only [Wc]; rw [wv_set_ne _ _ (by decide) (hmk c hck (by simp [hs]))]; exact hc

theorem WI.s17 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 17) : WI (step prog s k v) := by
  have hinsN := j17
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  have hal : ∀ c, deadPc (s.cpu c).pc = false := fun c => (hI.cpu c).alive
  have hmk : ∀ c, c ≠ k → (heldPc (s.cpu c).pc || slpR (s.cpu c).pc || slpW (s.cpu c).pc ||
      slpF (s.cpu c).pc) = true → (s.cpu c).l "p" ≠ (s.cpu k).l "np" :=
    fun c hck hc => wA_mk hJ hal hck (by omega) (by omega) hc
  wopen hp
  simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
  refine h.gen hal k _ _ ?hfr ?hseq ?own ?kR ?kW ?kF ?oR ?oW ?oF
  case hfr =>
    intro c hck hc
    exact wv_set_ne _ _ (by decide) (hmk c hck (by simp [hc]))
  case hseq => intro P; simp [Store.set_def]
  case own => constructor <;> wauto hp
  case kR => wslp hp
  case kW => wslp hp
  case kF => wslp hp
  case oR =>
    intro c hck hs _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweR, inR, hp] at ho⟩
    simp only [Wc]; rw [wv_set_ne _ _ (by decide) (hmk c hck (by simp [hs]))]; exact hc
  case oW =>
    intro c hck hs _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    simp only [Wc]; rw [wv_set_ne _ _ (by decide) (hmk c hck (by simp [hs]))]; exact hc
  case oF =>
    intro c hck hs _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    simp only [Wc]; rw [wv_set_ne _ _ (by decide) (hmk c hck (by simp [hs]))]; exact hc

theorem WI.s95 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 95) : WI (step prog s k v) := by
  have r1 := (hR.sec k).k1 (by rw [hp]; decide)
  simp only [Q, ps_rcnt_eq] at r1
  wpure hp j95
  wbranch ((.ne (.var "rc") (.lit 0))) hp

theorem WI.s122 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 122) : WI (step prog s k v) := by
  wpure hp j122
  wclose hp

theorem WI.s123 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 123) : WI (step prog s k v) := by
  wpure hp j123
  wbranch ((.or (.eq (.var "wr") (.lit 0)) (.eq (.var "first") (.lit 0)))) hp

theorem WI.s135 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 135) : WI (step prog s k v) := by
  wpure hp j135
  wclose hp

theorem WI.s191 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 191) : WI (step prog s k v) := by
  have hinsN := j191
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  wopen hp
  have hheld : heldPc (s.cpu k).pc = true := by rw [hp]; decide
  simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
  refine h.gen (fun c => (hI.cpu c).alive) k _ _ ?hfr ?hseq ?own ?kR ?kW ?kF ?oR ?oW ?oF
  case hfr =>
    intro c hck hc
    exact wv_set_ne _ _ (by decide) (held_other hI hck hc hheld)
  case hseq => intro P; simp [Store.set_def]
  case own => constructor <;> wauto hp
  case kR => wslp hp
  case kW => wslp hp
  case kF => wslp hp
  case oR =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweR, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · simp only [Wc, e] at hc; simp only [Wc, e, wv_set_len]; exact hc
    · simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc
  case oW =>
    intro c hck _ _
    refine ⟨fun hc => ?_, fun ho => ⟨ho.1, Or.inl (by simp [inR, hp])⟩⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · exact Or.inr ⟨e.symm, Or.inl (by simp [inR, hp])⟩
    · left; simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc
  case oF =>
    intro c hck _ _
    refine ⟨fun hc => ?_, fun ho => ⟨ho.1, Or.inl (by simp [inR, hp])⟩⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · exact Or.inr ⟨e.symm, Or.inl (by simp [inR, hp])⟩
    · left; simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc

theorem WI.s195 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 195) : WI (step prog s k v) := by
  wpure hp j195
  all_goals first
    | wslp hp
    | (constructor <;> wauto hp)
    | (intro c hck _ _
       refine ⟨Or.inl, fun ho => ?_⟩
       simp [oweR, oweW, inR, hp, execInstr, Expr.eval, upd_apply] at ho ⊢ <;> omega)

theorem WI.s196 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 196) : WI (step prog s k v) := by
  have hinsN := j196
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  wopen hp
  have hheld : heldPc (s.cpu k).pc = true := by rw [hp]; decide
  simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
  refine h.gen (fun c => (hI.cpu c).alive) k _ _ ?hfr ?hseq ?own ?kR ?kW ?kF ?oR ?oW ?oF
  case hfr =>
    intro c hck hc
    exact wv_set_ne _ _ (by decide) (held_other hI hck hc hheld)
  case hseq => intro P; simp [Store.set_def]
  case own => constructor <;> wauto hp
  case kR => wslp hp
  case kW => wslp hp
  case kF => wslp hp
  case oR =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweR, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · simp only [Wc, e] at hc; simp only [Wc, e, wv_set_rhead]; exact hc
    · simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc
  case oW =>
    intro c hck _ _
    refine ⟨fun hc => ?_, fun ho => ⟨ho.1, Or.inl (by simp [inR, hp])⟩⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · exact Or.inr ⟨e.symm, Or.inl (by simp [inR, hp])⟩
    · left; simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc
  case oF =>
    intro c hck _ _
    refine ⟨fun hc => ?_, fun ho => ⟨ho.1, Or.inl (by simp [inR, hp])⟩⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · exact Or.inr ⟨e.symm, Or.inl (by simp [inR, hp])⟩
    · left; simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc

/-- pc 197 (the commit's store of the count, `rcnt := rc - 1`), given
that `rc` is still the count there: a reader asleep on the pipe with no
record still has none (`rc - 1` is 0 when the count was), a writer is
owed by the commit (191 to 201). Needs a fact at 197 that `rc` is the
count (the ring's c13 has it at 196 only; c14 at 197 does not). -/
theorem wA_s197 (hI : Inv s) (h : WI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 197)
    (hrc : (s.cpu k).l "rc" = s.g "rcnt" ((s.cpu k).l "p")) : WI (step prog s k v) := by
  have hinsN := j197
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  wopen hp
  have hheld : heldPc (s.cpu k).pc = true := by rw [hp]; decide
  simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
  refine h.gen (fun c => (hI.cpu c).alive) k _ _ ?hfr ?hseq ?own ?kR ?kW ?kF ?oR ?oW ?oF
  case hfr =>
    intro c hck hc
    exact wv_set_ne _ _ (by decide) (held_other hI hck hc hheld)
  case hseq => intro P; simp [Store.set_def]
  case own => constructor <;> wauto hp
  case kR => wslp hp
  case kW => wslp hp
  case kF => wslp hp
  case oR =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweR, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · simp only [Wc, e, RB, wv_rcnt_eq, wv_writers_eq] at hc
      simp only [Wc, e, wv_set_rcnt, RB, wv_writers_eq]
      exact ⟨by omega, hc.2⟩
    · simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc
  case oW =>
    intro c hck _ _
    refine ⟨fun hc => ?_, fun ho => ⟨ho.1, Or.inl (by simp [inR, hp])⟩⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · exact Or.inr ⟨e.symm, Or.inl (by simp [inR, hp])⟩
    · left; simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc
  case oF =>
    intro c hck _ _
    refine ⟨fun hc => ?_, fun ho => ⟨ho.1, Or.inl (by simp [inR, hp])⟩⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · exact Or.inr ⟨e.symm, Or.inl (by simp [inR, hp])⟩
    · left; simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc

theorem WI.s197 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 197) : WI (step prog s k v) := by
  have hrc := (h.cpu k).cm1 (by rw [hp]; decide)
  simp only [Wc, wv_rcnt_eq] at hrc
  exact wA_s197 hI h k v hp hrc

theorem WI.s201 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 201) : WI (step prog s k v) := by
  have hinsN := j201
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  wopen hp
  simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
  have hwo : ∀ Q, wv (s.g.set "wseq" ((s.cpu k).l "p") (s.g "wseq" ((s.cpu k).l "p") + 1)) Q =
      wv s.g Q := fun Q => wv_set_other _ _ _ Q (by decide)
  refine h.gen (fun c => (hI.cpu c).alive) k _ _ ?hfr ?hseq ?own ?kR ?kW ?kF ?oR ?oW ?oF
  case hfr => intro c hck hc; exact hwo _
  case hseq => intro P; exact ⟨wA_fa_le _ _ _ _ _, wA_fa_le _ _ _ _ _⟩
  case own => constructor <;> wauto hp
  case kR => wslp hp
  case kW => wslp hp
  case kF => wslp hp
  case oR =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweR, inR, hp] at ho⟩
    simp only [Wc]; rw [hwo]; exact hc
  case oW =>
    intro c hck _ hsq
    refine ⟨fun hc => Or.inl ?_, fun ho => ?_⟩
    · simp only [Wc]; rw [hwo]; exact hc
    · exfalso; rw [← ho.1] at hsq; simp [Store.set_def] at hsq
  case oF =>
    intro c hck _ hsq
    refine ⟨fun hc => Or.inl ?_, fun ho => ?_⟩
    · simp only [Wc]; rw [hwo]; exact hc
    · exfalso; rw [← ho.1] at hsq; simp [Store.set_def] at hsq

theorem WI.s252 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 252) : WI (step prog s k v) := by
  wpure hp j252
  wclose hp

theorem WI.s253 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 253) : WI (step prog s k v) := by
  wpure hp j253
  wbranch ((.eq (.var "rd") (.lit 0))) hp

theorem WI.s260 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 260) : WI (step prog s k v) := by
  wpure hp j260
  wclose hp

theorem WI.s261 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 261) : WI (step prog s k v) := by
  wpure hp j261
  wclose hp

theorem WI.s262 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 262) : WI (step prog s k v) := by
  wpure hp j262
  wbranch ((.and (.lt (.var "n") (.sym "PIPE_BUF" 4096)) (.ne (.var "rc") (.lit 0)))) hp

theorem WI.s263 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 263) : WI (step prog s k v) := by
  wpure hp j263
  wclose hp

theorem WI.s264 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 264) : WI (step prog s k v) := by
  wpure hp j264
  wclose hp

theorem WI.s265 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 265) : WI (step prog s k v) := by
  wpure hp j265
  have hlt : (s.cpu k).l "lt" % 16 = (s.cpu k).l "lt" := by rw [wf12]; exact Nat.mod_mod _ _
  wcloseW hp hlt

theorem WI.s266 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 266) : WI (step prog s k v) := by
  wpure hp j266
  have hlt : (s.cpu k).l "lt" % 16 =
      (s.g "rhead" ((s.cpu k).l "p") + (s.g "rcnt" ((s.cpu k).l "p") - 1)) % 16 := by
    rw [wf12, wf11, wf0, Nat.mod_mod]
  have wf13' := wf13
  rw [hlt] at wf13'
  wbranch ((.lt (.add (.var "lf") (.var "n")) (.add (.sym "PIPE_BUF" 4096) (.lit 1)))) hp

theorem WI.s267 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 267) : WI (step prog s k v) := by
  wpure hp j267
  wclose hp

theorem WI.s270 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 270) : WI (step prog s k v) := by
  wpure hp j270
  wbranch ((.ne (.var "mg") (.lit 0))) hp

theorem WI.s276 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 276) : WI (step prog s k v) := by
  have r1 := (hR.sec k).v1 (by rw [hp]; decide)
  simp only [Q, ps_rcnt_eq] at r1
  wpure hp j276
  wbranch ((.lt (.var "rc") (.sym "PIPE_RECS" 16))) hp

/-- A fill at a slot other than the newest record's leaves the merge test
as it was. -/
theorem wB_mg_fupd (w : WV) (x v m : Nat)
    (hx : w.rcnt ≠ 0 → (w.rhead + (w.rcnt - 1)) % 16 ≠ x % 16) :
    MG { w with rfill := fupd16 w.rfill x v } m ↔ MG w m := by
  unfold MG
  dsimp only
  by_cases h0 : w.rcnt = 0
  · simp [h0]
  · rw [fupd16_ne (hx h0)]

theorem WI.s280 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 280) : WI (step prog s k v) := by
  have r1 := (hR.sec k).v1 (by rw [hp]; decide)
  have r2 := (hR.sec k).v2 (by rw [hp]; decide)
  have r3 := (hR.sec k).v3 (by rw [hp]; decide)
  have r4 := (hR.sec k).v4 (by rw [hp]; decide)
  simp only [Q, ps_rcnt_eq, ps_rhead_eq] at r1 r3
  have hx16 : (s.cpu k).l "ns" < 16 := by rw [r4]; exact Nat.mod_lt _ (by decide)
  have hcond : (wv s.g ((s.cpu k).l "p")).rcnt ≠ 0 →
      ((wv s.g ((s.cpu k).l "p")).rhead + ((wv s.g ((s.cpu k).l "p")).rcnt - 1)) % 16 ≠
        (s.cpu k).l "ns" % 16 := by
    intro h0; simp only [wv_rhead_eq, wv_rcnt_eq] at h0 ⊢; omega
  have hinsN := j280
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  wopen hp
  have hheld : heldPc (s.cpu k).pc = true := by rw [hp]; decide
  simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
  refine h.gen (fun c => (hI.cpu c).alive) k _ _ ?hfr ?hseq ?own ?kR ?kW ?kF ?oR ?oW ?oF
  case hfr =>
    intro c hck hc
    exact wv_set_rfill_ne _ _ _ hx16 (held_other hI hck hc hheld)
  case hseq => intro P; simp [Store.set_def]
  case own =>
    constructor <;> wauto hp
  case kR => wslp hp
  case kW => wslp hp
  case kF => wslp hp
  case oR =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweR, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · simp only [Wc, e] at hc ⊢; rw [wv_set_rfill _ _ _ _ hx16]; exact hc
    · simp only [Wc]; rw [wv_set_rfill_ne _ _ _ hx16 e]; exact hc
  case oW =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · simp only [Wc, e] at hc ⊢
      rw [wv_set_rfill _ _ _ _ hx16]
      unfold WB at hc ⊢
      rw [wB_mg_fupd _ _ _ _ hcond]
      exact hc
    · simp only [Wc]; rw [wv_set_rfill_ne _ _ _ hx16 e]; exact hc
  case oF =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · simp only [Wc, e] at hc ⊢
      rw [wv_set_rfill _ _ _ _ hx16]
      unfold FB at hc ⊢
      rw [wB_mg_fupd _ _ _ _ hcond]
      exact hc
    · simp only [Wc]; rw [wv_set_rfill_ne _ _ _ hx16 e]; exact hc

theorem WI.s281 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 281) : WI (step prog s k v) := by
  have r1 := (hR.sec k).v1 (by rw [hp]; decide)
  have hrc := (hR.sec k).v2 (by rw [hp]; decide)
  simp only [Q, ps_rcnt_eq] at r1
  have hinsN := j281
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  wopen hp
  have hheld : heldPc (s.cpu k).pc = true := by rw [hp]; decide
  simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
  refine h.gen (fun c => (hI.cpu c).alive) k _ _ ?hfr ?hseq ?own ?kR ?kW ?kF ?oR ?oW ?oF
  case hfr =>
    intro c hck hc
    exact wv_set_ne _ _ (by decide) (held_other hI hck hc hheld)
  case hseq => intro P; simp [Store.set_def]
  case own => constructor <;> wauto hp
  case kR => wslp hp
  case kW => wslp hp
  case kF => wslp hp
  case oR =>
    intro c hck _ _
    refine ⟨fun hc => ?_, fun ho => by simp [oweR, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · exact Or.inr ⟨e.symm, by simp [inR, hp]⟩
    · left; simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc
  case oW =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · simp only [Wc, e] at hc ⊢
      rw [wv_set_rcnt]
      unfold WB at hc ⊢
      obtain ⟨h1, h2⟩ := hc
      refine ⟨h1, Or.inl ?_⟩
      rcases h2 with h2 | ⟨_, h2⟩
      · exact h2
      · rw [wv_rcnt_eq] at h2; omega
    · simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc
  case oF =>
    intro c hck _ _
    refine ⟨fun hc => ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · exfalso
      simp only [Wc, e] at hc
      unfold FB at hc
      obtain ⟨_, _, h3⟩ := hc
      rw [wv_rcnt_eq] at h3; omega
    · left; simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc

theorem WI.s284 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 284) : WI (step prog s k v) := by
  have hinsN := j284
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  wopen hp
  simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
  refine h.gen (fun c => (hI.cpu c).alive) k _ _ ?hfr ?hseq ?own ?kR ?kW ?kF ?oR ?oW ?oF
  case hfr => intro c _ _; exact wv_set_other _ _ _ _ (by decide)
  case hseq =>
    intro P
    by_cases hP : P = (s.cpu k).l "p" <;> simp [Store.set_def, hP]
  case own => constructor <;> wauto hp
  case kR => wslp hp
  case kW => wslp hp
  case kF => wslp hp
  case oR =>
    intro c hck _ hq
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · exfalso; rw [e] at hq; simp [Store.set_def] at hq
    · refine ⟨fun hc => Or.inl ?_, fun ho => absurd ho.1.symm e⟩
      simp only [Wc]; rw [wv_set_other _ _ _ _ (by decide)]; exact hc
  case oW =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    simp only [Wc]; rw [wv_set_other _ _ _ _ (by decide)]; exact hc
  case oF =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    simp only [Wc]; rw [wv_set_other _ _ _ _ (by decide)]; exact hc

theorem WI.s294 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 294) : WI (step prog s k v) := by
  wpure hp j294
  wclose hp

theorem WI.s338 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 338) : WI (step prog s k v) := by
  wpure hp j338
  wclose hp

theorem WI.s339 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 339) : WI (step prog s k v) := by
  wpure hp j339
  wbranch ((.eq (.var "rd") (.lit 0))) hp

theorem WI.s350 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 350) : WI (step prog s k v) := by
  wpure hp j350
  wclose hp

theorem WI.s351 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 351) : WI (step prog s k v) := by
  wpure hp j351
  wclose hp

theorem WI.s356 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 356) : WI (step prog s k v) := by
  wpure hp j356
  wclose hp

theorem WI.s357 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 357) : WI (step prog s k v) := by
  wpure hp j357
  wclose hp

theorem WI.s358 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 358) : WI (step prog s k v) := by
  wpure hp j358
  wbranch ((.and (.lt (.var "n") (.sym "PIPE_BUF" 4096)) (.ne (.var "rc") (.lit 0)))) hp

theorem WI.s359 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 359) : WI (step prog s k v) := by
  wpure hp j359
  wclose hp

theorem WI.s360 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 360) : WI (step prog s k v) := by
  wpure hp j360
  wclose hp

theorem WI.s361 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 361) : WI (step prog s k v) := by
  wpure hp j361
  have hlt : (s.cpu k).l "lt" % 16 = (s.cpu k).l "lt" := by rw [wr11]; exact Nat.mod_mod _ _
  wcloseW hp hlt

theorem WI.s362 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 362) : WI (step prog s k v) := by
  wpure hp j362
  have hlt : (s.cpu k).l "lt" % 16 =
      (s.g "rhead" ((s.cpu k).l "p") + (s.g "rcnt" ((s.cpu k).l "p") - 1)) % 16 := by
    rw [wr11, wr10, wr7, Nat.mod_mod]
  have wr12' := wr12
  rw [hlt] at wr12'
  wbranch ((.lt (.add (.var "lf") (.var "n")) (.add (.sym "PIPE_BUF" 4096) (.lit 1)))) hp

theorem WI.s363 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 363) : WI (step prog s k v) := by
  wpure hp j363
  wclose hp

theorem WI.s366 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 366) : WI (step prog s k v) := by
  wpure hp j366
  wbranch ((.or (.lt (.var "room") (.var "need")) (.and (.eq (.var "mg") (.lit 0)) (.eq (.var "rc") (.sym "PIPE_RECS" 16))))) hp

theorem WI.s376 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 376) : WI (step prog s k v) := by
  wpure hp j376
  wclose hp

theorem WI.s424 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 424) : WI (step prog s k v) := by
  have r7 := (hR.sec k).w7 (by rw [hp]; decide)
  simp only [Q, ps_len_eq] at r7
  have hinsN := j424
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  wopen hp
  have hheld : heldPc (s.cpu k).pc = true := by rw [hp]; decide
  simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
  refine h.gen (fun c => (hI.cpu c).alive) k _ _ ?hfr ?hseq ?own ?kR ?kW ?kF ?oR ?oW ?oF
  case hfr =>
    intro c hck hc
    exact wv_set_ne _ _ (by decide) (held_other hI hck hc hheld)
  case hseq => intro P; simp [Store.set_def]
  case own => constructor <;> wauto hp
  case kR => wslp hp
  case kW => wslp hp
  case kF => wslp hp
  case oR =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweR, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · simp only [Wc, e] at hc; simp only [Wc, e, wv_set_len]; exact hc
    · simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc
  case oW =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · simp only [Wc, e] at hc; simp only [Wc, e, wv_set_len]
      unfold WB at hc ⊢
      obtain ⟨h1, h2⟩ := hc
      refine ⟨h1, ?_⟩
      rcases h2 with h2 | h2
      · left; dsimp only; rw [wv_len_eq] at h2; omega
      · right; exact h2
    · simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc
  case oF =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · simp only [Wc, e] at hc; simp only [Wc, e, wv_set_len]; exact hc
    · simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc

/-- A fill of the newest record's slot that does not go down keeps a
merge out if it was. -/
theorem wB_mg_up (g : Store) (P x v m : Nat)
    (hx : g "rcnt" P ≠ 0 → (g "rhead" P + (g "rcnt" P - 1)) % 16 = x % 16)
    (hv : g "rfill" (P * 16 + x % 16) ≤ v) :
    MG { wv g P with rfill := fupd16 (wv g P).rfill x v } m → MG (wv g P) m := by
  unfold MG
  dsimp only
  rintro ⟨h1, h2, h3⟩
  refine ⟨h1, h2, ?_⟩
  rw [wv_rcnt_eq] at h2
  rw [wv_rhead_eq, wv_rcnt_eq, fupd16_eq (hx h2)] at h3
  rw [wv_rfill_eq, wv_rhead_eq, wv_rcnt_eq, hx h2]
  omega

theorem WI.s429 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 429) : WI (step prog s k v) := by
  have r13 := (hR.sec k).w13 (by rw [hp]; decide)
  have r20 := (hR.sec k).w20 (by rw [hp]; decide)
  have r42 := (hR.sec k).w42 (by rw [hp]; decide)
  simp only [Q, ps_rcnt_eq, ps_rhead_eq] at r13 r20
  have hmg := r42.1
  have r20' := r20 hmg
  -- needs pipe2_ring.lean's w21 at 429: (411, 428) -> (411, 429)
  have hlf := (hR.sec k).w21 (by rw [hp]; decide) hmg
  simp only [Q, ps_rfill_eq] at hlf
  have hx16 : (s.cpu k).l "lt" < 16 := by rw [r20'.1.2]; exact Nat.mod_lt _ (by decide)
  have hx : s.g "rcnt" ((s.cpu k).l "p") ≠ 0 →
      (s.g "rhead" ((s.cpu k).l "p") + (s.g "rcnt" ((s.cpu k).l "p") - 1)) % 16 =
        (s.cpu k).l "lt" % 16 := by
    intro _; rw [r20'.1.2, ← r13.1, Nat.mod_mod]
  have hv : s.g "rfill" ((s.cpu k).l "p" * 16 + (s.cpu k).l "lt" % 16) ≤
      (s.cpu k).l "lf" + (s.cpu k).l "k" := by omega
  have hinsN := j429
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  wopen hp
  have hheld : heldPc (s.cpu k).pc = true := by rw [hp]; decide
  simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
  refine h.gen (fun c => (hI.cpu c).alive) k _ _ ?hfr ?hseq ?own ?kR ?kW ?kF ?oR ?oW ?oF
  case hfr =>
    intro c hck hc
    exact wv_set_rfill_ne _ _ _ hx16 (held_other hI hck hc hheld)
  case hseq => intro P; simp [Store.set_def]
  case own => constructor <;> wauto hp
  case kR => wslp hp
  case kW => wslp hp
  case kF => wslp hp
  case oR =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweR, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · simp only [Wc, e] at hc ⊢; rw [wv_set_rfill _ _ _ _ hx16]; exact hc
    · simp only [Wc]; rw [wv_set_rfill_ne _ _ _ hx16 e]; exact hc
  case oW =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · simp only [Wc, e] at hc ⊢
      rw [wv_set_rfill _ _ _ _ hx16]
      unfold WB at hc ⊢
      obtain ⟨h1, h2⟩ := hc
      refine ⟨h1, ?_⟩
      rcases h2 with h2 | ⟨h2, h3⟩
      · exact Or.inl h2
      · exact Or.inr ⟨fun hm => h2 (wB_mg_up _ _ _ _ _ hx hv hm), h3⟩
    · simp only [Wc]; rw [wv_set_rfill_ne _ _ _ hx16 e]; exact hc
  case oF =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · simp only [Wc, e] at hc ⊢
      rw [wv_set_rfill _ _ _ _ hx16]
      unfold FB at hc ⊢
      obtain ⟨h1, h2, h3⟩ := hc
      exact ⟨h1, fun hm => h2 (wB_mg_up _ _ _ _ _ hx hv hm), h3⟩
    · simp only [Wc]; rw [wv_set_rfill_ne _ _ _ hx16 e]; exact hc

theorem WI.s434 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 434) : WI (step prog s k v) := by
  have r13 := (hR.sec k).w13 (by rw [hp]; decide)
  have r22 := (hR.sec k).w22 (by rw [hp]; decide)
  have r44 := (hR.sec k).w44 (by rw [hp]; decide)
  have r46 := (hR.sec k).w46 (by rw [hp]; decide)
  simp only [Q, ps_rcnt_eq, ps_rhead_eq] at r13 r44
  have hrc : (s.cpu k).l "rc" < 16 := r22.2 r44.1
  have w4 := (h.cpu k).wr4 (by rw [hp]; decide)
  have hx16 : (s.cpu k).l "ns" < 16 := by rw [r46]; exact Nat.mod_lt _ (by decide)
  have hcond : (wv s.g ((s.cpu k).l "p")).rcnt ≠ 0 →
      ((wv s.g ((s.cpu k).l "p")).rhead + ((wv s.g ((s.cpu k).l "p")).rcnt - 1)) % 16 ≠
        (s.cpu k).l "ns" % 16 := by
    intro h0; simp only [wv_rhead_eq, wv_rcnt_eq] at h0 ⊢; omega
  have hinsN := j434
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  wopen hp
  have hheld : heldPc (s.cpu k).pc = true := by rw [hp]; decide
  simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
  refine h.gen (fun c => (hI.cpu c).alive) k _ _ ?hfr ?hseq ?own ?kR ?kW ?kF ?oR ?oW ?oF
  case hfr =>
    intro c hck hc
    exact wv_set_rfill_ne _ _ _ hx16 (held_other hI hck hc hheld)
  case hseq => intro P; simp [Store.set_def]
  case own =>
    constructor <;> first
      | wauto hp
      | (intro _ hm hmg
         simp only [Wc] at hmg
         rw [wv_set_rfill _ _ _ _ hx16, wB_mg_fupd _ _ _ _ hcond] at hmg
         exact w4 hm hmg)
  case kR => wslp hp
  case kW => wslp hp
  case kF => wslp hp
  case oR =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweR, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · simp only [Wc, e] at hc ⊢; rw [wv_set_rfill _ _ _ _ hx16]; exact hc
    · simp only [Wc]; rw [wv_set_rfill_ne _ _ _ hx16 e]; exact hc
  case oW =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · simp only [Wc, e] at hc ⊢
      rw [wv_set_rfill _ _ _ _ hx16]
      unfold WB at hc ⊢
      rw [wB_mg_fupd _ _ _ _ hcond]
      exact hc
    · simp only [Wc]; rw [wv_set_rfill_ne _ _ _ hx16 e]; exact hc
  case oF =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · simp only [Wc, e] at hc ⊢
      rw [wv_set_rfill _ _ _ _ hx16]
      unfold FB at hc ⊢
      rw [wB_mg_fupd _ _ _ _ hcond]
      exact hc
    · simp only [Wc]; rw [wv_set_rfill_ne _ _ _ hx16 e]; exact hc

theorem WI.s435 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 435) : WI (step prog s k v) := by
  have r13 := (hR.sec k).w13 (by rw [hp]; decide)
  have r22 := (hR.sec k).w22 (by rw [hp]; decide)
  have r49 := (hR.sec k).w49 (by rw [hp]; decide)
  simp only [Q, ps_rcnt_eq] at r13
  have hrc : (s.cpu k).l "rc" < 16 := r22.2 r49.1
  have hinsN := j435
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  wopen hp
  have hheld : heldPc (s.cpu k).pc = true := by rw [hp]; decide
  simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
  refine h.gen (fun c => (hI.cpu c).alive) k _ _ ?hfr ?hseq ?own ?kR ?kW ?kF ?oR ?oW ?oF
  case hfr =>
    intro c hck hc
    exact wv_set_ne _ _ (by decide) (held_other hI hck hc hheld)
  case hseq => intro P; simp [Store.set_def]
  case own => constructor <;> wauto hp
  case kR => wslp hp
  case kW => wslp hp
  case kF => wslp hp
  case oR =>
    intro c hck _ _
    refine ⟨fun hc => ?_, fun ho => by simp [oweR, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · exact Or.inr ⟨e.symm, by simp [inR, hp]⟩
    · left; simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc
  case oW =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · simp only [Wc, e] at hc ⊢
      rw [wv_set_rcnt]
      unfold WB at hc ⊢
      obtain ⟨h1, h2⟩ := hc
      refine ⟨h1, Or.inl ?_⟩
      rcases h2 with h2 | ⟨_, h2⟩
      · exact h2
      · rw [wv_rcnt_eq] at h2; omega
    · simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc
  case oF =>
    intro c hck _ _
    refine ⟨fun hc => ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · exfalso
      simp only [Wc, e] at hc
      unfold FB at hc
      obtain ⟨_, _, h3⟩ := hc
      rw [wv_rcnt_eq] at h3; omega
    · left; simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc

theorem WI.s439 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 439) : WI (step prog s k v) := by
  have hinsN := j439
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  wopen hp
  simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
  refine h.gen (fun c => (hI.cpu c).alive) k _ _ ?hfr ?hseq ?own ?kR ?kW ?kF ?oR ?oW ?oF
  case hfr => intro c _ _; exact wv_set_other _ _ _ _ (by decide)
  case hseq =>
    intro P
    by_cases hP : P = (s.cpu k).l "p" <;> simp [Store.set_def, hP]
  case own => constructor <;> wauto hp
  case kR => wslp hp
  case kW => wslp hp
  case kF => wslp hp
  case oR =>
    intro c hck _ hq
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · exfalso; rw [e] at hq; simp [Store.set_def] at hq
    · refine ⟨fun hc => Or.inl ?_, fun ho => absurd ho.1.symm e⟩
      simp only [Wc]; rw [wv_set_other _ _ _ _ (by decide)]; exact hc
  case oW =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    simp only [Wc]; rw [wv_set_other _ _ _ _ (by decide)]; exact hc
  case oF =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    simp only [Wc]; rw [wv_set_other _ _ _ _ (by decide)]; exact hc

theorem WI.s452 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 452) : WI (step prog s k v) := by
  wpure hp j452
  wclose hp

theorem WI.s462 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 462) : WI (step prog s k v) := by
  wpure hp j462
  wbranch ((.ne (.var "rdr") (.lit 0))) hp

theorem WI.s464 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 464) : WI (step prog s k v) := by
  have hinsN := j464
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  wopen hp
  have hheld : heldPc (s.cpu k).pc = true := by rw [hp]; decide
  simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
  refine h.gen (fun c => (hI.cpu c).alive) k _ _ ?hfr ?hseq ?own ?kR ?kW ?kF ?oR ?oW ?oF
  case hfr =>
    intro c hck hc
    exact wv_set_ne _ _ (by decide) (held_other hI hck hc hheld)
  case hseq => intro P; simp [Store.set_def]
  case own => constructor <;> wauto hp
  case kR => wslp hp
  case kW => wslp hp
  case kF => wslp hp
  case oR =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweR, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · simp only [Wc, e] at hc; simp only [Wc, e, wv_set_readers]; exact hc
    · simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc
  case oW =>
    intro c hck _ _
    refine ⟨fun hc => ?_, fun ho => ⟨ho.1, Or.inl (by simp [inR, hp])⟩⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · exact Or.inr ⟨e.symm, Or.inl (by simp [inR, hp])⟩
    · left; simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc
  case oF =>
    intro c hck _ _
    refine ⟨fun hc => ?_, fun ho => ⟨ho.1, Or.inl (by simp [inR, hp])⟩⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · exact Or.inr ⟨e.symm, Or.inl (by simp [inR, hp])⟩
    · left; simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc

theorem WI.s467 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 467) : WI (step prog s k v) := by
  have hal := (hJ.loc k).alive2
  rw [hp] at hal
  exact absurd hal (by decide)

theorem WI.s470 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 470) : WI (step prog s k v) := by
  have hr1 : (s.cpu k).l "rdr" = 1 := (h.cpu k).cl1 (by rw [hp]; decide)
  have hb : Cond.eval (s.cpu k) (.ne (.var "rdr") (.lit 0)) = true := by
    simp [Cond.eval, Expr.eval, hr1]
  wpure hp j470
  all_goals simp only [execInstr, hb, ↓reduceIte]
  case refine_1 => constructor <;> wauto hp
  case refine_2 => wslp hp
  case refine_3 => wslp hp
  case refine_4 => wslp hp
  case refine_5 => wowe hp
  case refine_6 =>
    intro c _ _ _; exact ⟨Or.inl, fun ho => ⟨ho.1, Or.inl (by simp [inR, hp])⟩⟩
  case refine_7 =>
    intro c _ _ _; exact ⟨Or.inl, fun ho => ⟨ho.1, Or.inl (by simp [inR, hp])⟩⟩

theorem WI.s471 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 471) : WI (step prog s k v) := by
  have hinsN := j471
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  wopen hp
  simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
  have hwo : ∀ Q, wv (s.g.set "wseq" ((s.cpu k).l "p") (s.g "wseq" ((s.cpu k).l "p") + 1)) Q =
      wv s.g Q := fun Q => wv_set_other _ _ _ Q (by decide)
  refine h.gen (fun c => (hI.cpu c).alive) k _ _ ?hfr ?hseq ?own ?kR ?kW ?kF ?oR ?oW ?oF
  case hfr => intro c hck hc; exact hwo _
  case hseq => intro P; exact ⟨wA_fa_le _ _ _ _ _, wA_fa_le _ _ _ _ _⟩
  case own => constructor <;> wauto hp
  case kR => wslp hp
  case kW => wslp hp
  case kF => wslp hp
  case oR =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweR, inR, hp] at ho⟩
    simp only [Wc]; rw [hwo]; exact hc
  case oW =>
    intro c hck _ hsq
    refine ⟨fun hc => Or.inl ?_, fun ho => ?_⟩
    · simp only [Wc]; rw [hwo]; exact hc
    · exfalso; rw [← ho.1] at hsq; simp [Store.set_def] at hsq
  case oF =>
    intro c hck _ hsq
    refine ⟨fun hc => Or.inl ?_, fun ho => ?_⟩
    · simp only [Wc]; rw [hwo]; exact hc
    · exfalso; rw [← ho.1] at hsq; simp [Store.set_def] at hsq

theorem WI.s473 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 473) : WI (step prog s k v) := by
  have hal := (hJ.loc k).alive2
  rw [hp] at hal
  exact absurd hal (by decide)

theorem WI.s484 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 484) : WI (step prog s k v) := by
  wpure hp j484
  wclose hp

theorem WI.s494 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 494) : WI (step prog s k v) := by
  wpure hp j494
  wbranch ((.ne (.var "rdr") (.lit 0))) hp

theorem WI.s496 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 496) : WI (step prog s k v) := by
  have hal := (hJ.loc k).alive2
  rw [hp] at hal
  exact absurd hal (by decide)

theorem WI.s499 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 499) : WI (step prog s k v) := by
  have hinsN := j499
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  wopen hp
  have hheld : heldPc (s.cpu k).pc = true := by rw [hp]; decide
  simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
  refine h.gen (fun c => (hI.cpu c).alive) k _ _ ?hfr ?hseq ?own ?kR ?kW ?kF ?oR ?oW ?oF
  case hfr =>
    intro c hck hc
    exact wv_set_ne _ _ (by decide) (held_other hI hck hc hheld)
  case hseq => intro P; simp [Store.set_def]
  case own => constructor <;> wauto hp
  case kR => wslp hp
  case kW => wslp hp
  case kF => wslp hp
  case oR =>
    intro c hck _ _
    refine ⟨fun hc => ?_, fun ho => ⟨ho.1, by simp [inR, hp]⟩⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · exact Or.inr ⟨e.symm, by simp [inR, hp]⟩
    · left; simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc
  case oW =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · simp only [Wc, e] at hc; simp only [Wc, e, wv_set_writers]; exact hc
    · simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc
  case oF =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · simp only [Wc, e] at hc; simp only [Wc, e, wv_set_writers]; exact hc
    · simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc

theorem WI.s502 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 502) : WI (step prog s k v) := by
  have hr0 : (s.cpu k).l "rdr" = 0 := (h.cpu k).cl2 (by rw [hp]; decide)
  have hb : Cond.eval (s.cpu k) (.ne (.var "rdr") (.lit 0)) = false := by
    simp [Cond.eval, Expr.eval, hr0]
  wpure hp j502
  all_goals simp only [execInstr, hb, Bool.false_eq_true, ↓reduceIte]
  case refine_1 => constructor <;> wauto hp
  case refine_2 => wslp hp
  case refine_3 => wslp hp
  case refine_4 => wslp hp
  case refine_5 =>
    intro c _ _ _; exact ⟨Or.inl, fun ho => ⟨ho.1, by simp [inR]⟩⟩
  case refine_6 => wowe hp
  case refine_7 => wowe hp

theorem WI.s503 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 503) : WI (step prog s k v) := by
  have hal := (hJ.loc k).alive2
  rw [hp] at hal
  exact absurd hal (by decide)

theorem WI.s505 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 505) : WI (step prog s k v) := by
  have hinsN := j505
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  wopen hp
  simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
  have hwo : ∀ Q, wv (s.g.set "rseq" ((s.cpu k).l "p") (s.g "rseq" ((s.cpu k).l "p") + 1)) Q =
      wv s.g Q := fun Q => wv_set_other _ _ _ Q (by decide)
  refine h.gen (fun c => (hI.cpu c).alive) k _ _ ?hfr ?hseq ?own ?kR ?kW ?kF ?oR ?oW ?oF
  case hfr => intro c hck hc; exact hwo _
  case hseq => intro P; exact ⟨wA_fa_le _ _ _ _ _, wA_fa_le _ _ _ _ _⟩
  case own => constructor <;> wauto hp
  case kR => wslp hp
  case kW => wslp hp
  case kF => wslp hp
  case oR =>
    intro c hck _ hsq
    refine ⟨fun hc => Or.inl ?_, fun ho => ?_⟩
    · simp only [Wc]; rw [hwo]; exact hc
    · exfalso; rw [← ho.1] at hsq; simp [Store.set_def] at hsq
  case oW =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    simp only [Wc]; rw [hwo]; exact hc
  case oF =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    simp only [Wc]; rw [hwo]; exact hc

theorem WI.s524 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 524) : WI (step prog s k v) := by
  wpure hp j524
  wclose hp

theorem WI.s525 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 525) : WI (step prog s k v) := by
  wpure hp j525
  wclose hp

theorem WI.s528 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 528) : WI (step prog s k v) := by
  wpure hp j528
  wclose hp

theorem WI.s529 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 529) : WI (step prog s k v) := by
  wpure hp j529
  wbranch ((.ne (.var "rc") (.lit 0))) hp

theorem WI.s530 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 530) : WI (step prog s k v) := by
  wpure hp j530
  wclose hp

theorem WI.s531 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 531) : WI (step prog s k v) := by
  wpure hp j531
  wclose hp

theorem WI.s532 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 532) : WI (step prog s k v) := by
  wpure hp j532
  wbranch ((.eq (.var "wr") (.lit 0))) hp

theorem WI.s533 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 533) : WI (step prog s k v) := by
  wpure hp j533
  wclose hp

theorem WI.s534 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 534) : WI (step prog s k v) := by
  wpure hp j534
  wclose hp

theorem WI.s549 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 549) : WI (step prog s k v) := by
  wpure hp j549
  wclose hp

theorem WI.s550 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 550) : WI (step prog s k v) := by
  wpure hp j550
  wclose hp

theorem WI.s551 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 551) : WI (step prog s k v) := by
  wpure hp j551
  wclose hp

theorem WI.s554 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 554) : WI (step prog s k v) := by
  wpure hp j554
  wclose hp

theorem WI.s555 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 555) : WI (step prog s k v) := by
  wpure hp j555
  wbranch ((.and (.lt (.var "ln") (.sym "PIPE_SIZE" 4096)) (.lt (.var "rc") (.sym "PIPE_RECS" 16)))) hp

theorem WI.s556 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 556) : WI (step prog s k v) := by
  wpure hp j556
  wclose hp

theorem WI.s557 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 557) : WI (step prog s k v) := by
  wpure hp j557
  wclose hp

theorem WI.s558 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 558) : WI (step prog s k v) := by
  wpure hp j558
  wbranch ((.eq (.var "rd") (.lit 0))) hp

theorem WI.s559 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 559) : WI (step prog s k v) := by
  wpure hp j559
  wclose hp

theorem WI.s560 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 560) : WI (step prog s k v) := by
  wpure hp j560
  wclose hp

theorem WI.s581 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 581) : WI (step prog s k v) := by
  wpure hp j581
  wclose hp

theorem WI.s583 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 583) : WI (step prog s k v) := by
  have r5 := (hR.sec k).s5 (by rw [hp]; decide)
  have r2 := (hR.sec k).s2 (by rw [hp]; decide)
  simp only [Q, ps_rcnt_eq] at r5
  wpure hp j583
  · constructor <;> wauto hp
  all_goals first | wslp hp | wowe hp

theorem WI.s588 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 588) : WI (step prog s k v) := by
  have r11 := (hR.sec k).s11 (by rw [hp]; decide)
  wpure hp j588
  all_goals (cases hb : Cond.eval (s.cpu k) (.lt (.sub (.var "n") (.var "got")) (.var "t")) <;>
    (try simp only [execInstr, hb, Bool.false_eq_true, ↓reduceIte]) <;>
    simp only [Cond.eval, decide_eq_true_eq, decide_eq_false_iff_not] at hb <;>
    simp only [Expr.eval] at hb)
  all_goals first
    | wslp hp
    | (constructor <;> wauto hp)
    | (intro c hck _ _
       refine ⟨Or.inl, fun ho => ?_⟩
       simp [oweR, oweW, inR, hp] at ho ⊢ <;> omega)

theorem WI.s589 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 589) : WI (step prog s k v) := by
  have r3 := (hR.sec k).s3 (by rw [hp]; decide)
  wpure hp j589
  all_goals first
    | wslp hp
    | (constructor <;> wauto hp)
    | (intro c hck _ _
       refine ⟨Or.inl, fun ho => ?_⟩
       simp [oweR, oweW, inR, hp, execInstr, Expr.eval, upd_apply] at ho ⊢ <;> omega)

theorem WI.s600 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 600) : WI (step prog s k v) := by
  wpure hp j600
  all_goals first
    | wslp hp
    | (constructor <;> wauto hp)
    | (intro c hck _ _
       refine ⟨Or.inl, fun ho => ?_⟩
       simp [oweR, oweW, inR, hp, execInstr, Expr.eval, upd_apply] at ho ⊢ <;> omega)

theorem WI.s601 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 601) : WI (step prog s k v) := by
  have hinsN := j601
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  wopen hp
  have hheld : heldPc (s.cpu k).pc = true := by rw [hp]; decide
  simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
  refine h.gen (fun c => (hI.cpu c).alive) k _ _ ?hfr ?hseq ?own ?kR ?kW ?kF ?oR ?oW ?oF
  case hfr =>
    intro c hck hc
    exact wv_set_ne _ _ (by decide) (held_other hI hck hc hheld)
  case hseq => intro P; simp [Store.set_def]
  case own => constructor <;> wauto hp
  case kR => wslp hp
  case kW => wslp hp
  case kF => wslp hp
  case oR =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweR, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · simp only [Wc, e] at hc; simp only [Wc, e, wv_set_len]; exact hc
    · simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc
  case oW =>
    intro c hck _ _
    refine ⟨fun hc => ?_, fun ho => ⟨ho.1, Or.inl (by simp [inR, hp])⟩⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · exact Or.inr ⟨e.symm, Or.inl (by simp [inR, hp])⟩
    · left; simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc
  case oF =>
    intro c hck _ _
    refine ⟨fun hc => ?_, fun ho => ⟨ho.1, Or.inl (by simp [inR, hp])⟩⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · exact Or.inr ⟨e.symm, Or.inl (by simp [inR, hp])⟩
    · left; simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc

theorem WI.s604 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 604) : WI (step prog s k v) := by
  have r4 := (hR.sec k).s4 (by rw [hp]; decide)
  wpure hp j604
  all_goals (cases hb : Cond.eval (s.cpu k) (.eq (.var "rl") (.var "t")) <;>
    (try simp only [execInstr, hb, Bool.false_eq_true, ↓reduceIte]) <;>
    simp only [Cond.eval, beq_iff_eq, beq_eq_false_iff_ne, ne_eq] at hb <;>
    simp only [Expr.eval] at hb)
  all_goals first
    | wslp hp
    | (constructor <;> wauto hp)
    | (intro c hck _ _
       refine ⟨Or.inl, fun ho => ?_⟩
       simp [oweR, oweW, inR, hp] at ho ⊢ <;> omega)

theorem WI.s605 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 605) : WI (step prog s k v) := by
  have hinsN := j605
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  wopen hp
  have hheld : heldPc (s.cpu k).pc = true := by rw [hp]; decide
  simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
  refine h.gen (fun c => (hI.cpu c).alive) k _ _ ?hfr ?hseq ?own ?kR ?kW ?kF ?oR ?oW ?oF
  case hfr =>
    intro c hck hc
    exact wv_set_ne _ _ (by decide) (held_other hI hck hc hheld)
  case hseq => intro P; simp [Store.set_def]
  case own => constructor <;> wauto hp
  case kR => wslp hp
  case kW => wslp hp
  case kF => wslp hp
  case oR =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweR, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · simp only [Wc, e] at hc; simp only [Wc, e, wv_set_rhead]; exact hc
    · simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc
  case oW =>
    intro c hck _ _
    refine ⟨fun hc => ?_, fun ho => ⟨ho.1, Or.inl (by simp [inR, hp])⟩⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · exact Or.inr ⟨e.symm, Or.inl (by simp [inR, hp])⟩
    · left; simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc
  case oF =>
    intro c hck _ _
    refine ⟨fun hc => ?_, fun ho => ⟨ho.1, Or.inl (by simp [inR, hp])⟩⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · exact Or.inr ⟨e.symm, Or.inl (by simp [inR, hp])⟩
    · left; simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc

theorem WI.s606 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 606) : WI (step prog s k v) := by
  have r4 := (hR.sec k).s4 (by rw [hp]; decide)
  have r5 := (hR.sec k).s5 (by rw [hp]; decide)
  simp only [Q, ps_rcnt_eq] at r5
  have hinsN := j606
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  wopen hp
  have hheld : heldPc (s.cpu k).pc = true := by rw [hp]; decide
  simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
  refine h.gen (fun c => (hI.cpu c).alive) k _ _ ?hfr ?hseq ?own ?kR ?kW ?kF ?oR ?oW ?oF
  case hfr =>
    intro c hck hc
    exact wv_set_ne _ _ (by decide) (held_other hI hck hc hheld)
  case hseq => intro P; simp [Store.set_def]
  case own => constructor <;> wauto hp
  case kR => wslp hp
  case kW => wslp hp
  case kF => wslp hp
  case oR =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweR, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · simp only [Wc, e, RB, wv_rcnt_eq] at hc; omega
    · simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc
  case oW =>
    intro c hck _ _
    refine ⟨fun hc => ?_, fun ho => ⟨ho.1, Or.inl (by simp [inR, hp])⟩⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · exact Or.inr ⟨e.symm, Or.inl (by simp [inR, hp])⟩
    · left; simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc
  case oF =>
    intro c hck _ _
    refine ⟨fun hc => ?_, fun ho => ⟨ho.1, Or.inl (by simp [inR, hp])⟩⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · exact Or.inr ⟨e.symm, Or.inl (by simp [inR, hp])⟩
    · left; simp only [Wc]; rw [wv_set_ne _ _ (by decide) e]; exact hc

theorem WI.s607 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 607) : WI (step prog s k v) := by
  have r6 := (hR.sec k).s6 (by rw [hp]; decide)
  simp only [Q, ps_rcnt_eq] at r6
  wpure hp j607
  all_goals first
    | wslp hp
    | (constructor <;> wauto hp)
    | (intro c hck _ _
       refine ⟨Or.inl, fun ho => ?_⟩
       simp [oweR, oweW, inR, hp, execInstr, Expr.eval, upd_apply] at ho ⊢ <;> omega)

theorem WI.s609 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 609) : WI (step prog s k v) := by
  have r5 := (hR.sec k).s5 (by rw [hp]; decide)
  simp only [Q, ps_rcnt_eq] at r5
  wpure hp j609
  all_goals first
    | wslp hp
    | (constructor <;> wauto hp)
    | (intro c hck _ _
       refine ⟨Or.inl, fun ho => ?_⟩
       simp [oweR, oweW, inR, hp, execInstr, Expr.eval, upd_apply] at ho ⊢ <;> omega)

theorem WI.s610 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 610) : WI (step prog s k v) := by
  have r5 := (hR.sec k).s5 (by rw [hp]; decide)
  simp only [Q, ps_rcnt_eq] at r5
  wpure hp j610
  all_goals first
    | wslp hp
    | (constructor <;> wauto hp)
    | (intro c hck _ _
       refine ⟨Or.inl, fun ho => ?_⟩
       simp [oweR, oweW, inR, hp, execInstr, Expr.eval, upd_apply] at ho ⊢ <;> omega)

theorem WI.s611 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 611) : WI (step prog s k v) := by
  wpure hp j611
  all_goals (cases hb : Cond.eval (s.cpu k) (.ne (.var "rc0") (.lit 0)) <;>
    (try simp only [execInstr, hb, Bool.false_eq_true, ↓reduceIte]) <;>
    simp only [Cond.eval, bne_iff_ne, bne_eq_false_iff_eq, ne_eq] at hb <;>
    simp only [Expr.eval] at hb)
  all_goals first
    | wslp hp
    | (constructor <;> wauto hp)
    | (intro c hck _ _
       refine ⟨Or.inl, fun ho => ?_⟩
       simp [oweR, oweW, inR, hp] at ho ⊢ <;> omega)

theorem WI.s614 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 614) : WI (step prog s k v) := by
  have hinsN := j614
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  wopen hp
  simp only [execInstr, Expr.eval, Ref.eval_at, Ref.at_name]
  have hwv : ∀ P, wv (s.g.set "wseq" ((s.cpu k).l "p") (s.g "wseq" ((s.cpu k).l "p") + 1)) P =
      wv s.g P := fun P =>
    wv_set_other _ _ _ _ ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  refine h.gen (fun c => (hI.cpu c).alive) k _ _ ?hfr ?hseq ?own ?kR ?kW ?kF ?oR ?oW ?oF
  case hfr => intro c _ _; exact hwv _
  case hseq =>
    intro P
    constructor
    · simp [Store.set_def]
    · by_cases hP : P = (s.cpu k).l "p"
      · subst hP; simp [Store.set_def]
      · simp [Store.set_def, hP]
  case own => constructor <;> wauto hp
  case kR => wslp hp
  case kW => wslp hp
  case kF => wslp hp
  case oR =>
    intro c hck _ _
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweR, inR, hp] at ho⟩
    simp only [Wc, hwv]; exact hc
  case oW =>
    intro c hck _ hq
    have e : (s.cpu c).l "p" ≠ (s.cpu k).l "p" := by
      intro e; simp only [Store.set_def, e, and_self, ↓reduceIte] at hq; omega
    refine ⟨fun hc => Or.inl ?_, fun ho => absurd ho.1.symm e⟩
    simp only [Wc, hwv]; exact hc
  case oF =>
    intro c hck _ hq
    have e : (s.cpu c).l "p" ≠ (s.cpu k).l "p" := by
      intro e; simp only [Store.set_def, e, and_self, ↓reduceIte] at hq; omega
    refine ⟨fun hc => Or.inl ?_, fun ho => absurd ho.1.symm e⟩
    simp only [Wc, hwv]; exact hc

theorem WI.s620 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 620) : WI (step prog s k v) := by
  wpure hp j620
  wclose hp

theorem WI.s621 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 621) : WI (step prog s k v) := by
  wpure hp j621
  wbranch ((.eq (.var "wr") (.lit 0))) hp

theorem WI.s633 (hI : Inv s) (hJ : J s) (hD : Ids s) (hR : RI s) (h : WI s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 633) : WI (step prog s k v) := by
  wpure hp j633
  wclose hp

end Files.Pipe2
