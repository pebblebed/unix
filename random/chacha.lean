-- Copyright 2026 Pebblebed Management Company, LLC.
import random.wlang

/-!
# random/chacha.lean

ChaCha20's block function, as RFC 8439 defines it (section 2.3), and
the program that random/random.c's `chacha20_block` is printed from
(random/random_gen.lean), with the proof that the program computes the
definition.

The definition (`qr`, `quarterRound`, `innerBlock`, `initState`,
`blockSpec`) is written the way the RFC writes it: the quarter round
of 2.1 on four words; 2.2's QUARTERROUND applying it to four words of
the state; 2.3's inner block, two rounds of four quarter rounds each,
by columns then by diagonals; the state of constants, key, counter
and nonce; ten inner blocks; the input added word by word. The RFC's
test vectors are checked against it by evaluation (`#guard`):
2.1.1's quarter round, 2.2.1's quarter round on a state, 2.3.2's
block, and the first two of A.1's, so that a transcription error in
the definition is caught; they were also checked against OpenSSL's
ChaCha20 on 2026-11-15 when written. The emitted C is run on 2.3.2's
vector at every boot (random/random_glue.c, random_init), which
checks the printer and the compiler on that input.

The program (`blockBody`) is random/wlang.lean's: sixteen words of
`x` set from the constants, the key, the counter and the nonce, kept
in `y`; ten trips of a round of the eight quarter rounds, each the
twelve statements of 2.1 on `x` in place; `out` the sum of `x` and
`y`; both wiped. What is proved (`blockBody_spec`): for every memory,
running the program leaves in `out[0..16)` the words of `blockSpec`
of the key, the counter and the nonce it finds there, and writes no
name but `x`, `y` and `out` (`blockBody_frame`). The step that is not
a matter of unfolding is the quarter round in place: twelve stores
into one array are the four stores of 2.2 because the four indices
are distinct (`qr_place`).

What is not proved here: that the C the printer produces from the
program means what random/wlang.lean says (the printer is trusted, as
model/Print.lean is for model/Lang.lean); and nothing about ChaCha20's
strength, which is cryptography's, not this file's.
-/

set_option warningAsError true

namespace Random.Chacha
open Random.WLang

/-! ## RFC 8439, section 2 -/

/-- "expa", "nd 3", "2-by", "te k" as little-endian words. -/
def C0 : W := 0x61707865
def C1 : W := 0x3320646e
def C2 : W := 0x79622d32
def C3 : W := 0x6b206574

/-- 2.1: the quarter round on four words. -/
def qr (a b c d : W) : W × W × W × W :=
  let a := a + b
  let d := rotl (d ^^^ a) 16
  let c := c + d
  let b := rotl (b ^^^ c) 12
  let a := a + b
  let d := rotl (d ^^^ a) 8
  let c := c + d
  let b := rotl (b ^^^ c) 7
  (a, b, c, d)

/-- A state: sixteen words, as the RFC writes it. -/
abbrev St := List W

/-- Word `i` of a state. -/
def get (s : St) (i : Nat) : W := s.getD i 0

/-- 2.2: QUARTERROUND(x, y, z, w) on the state. -/
def quarterRound (s : St) (x y z w : Nat) : St :=
  match qr (get s x) (get s y) (get s z) (get s w) with
  | (a, b, c, d) => (((s.set x a).set y b).set z c).set w d

/-- 2.3: inner_block, a column round and a diagonal round. -/
def innerBlock (s : St) : St :=
  let s := quarterRound s 0 4 8 12
  let s := quarterRound s 1 5 9 13
  let s := quarterRound s 2 6 10 14
  let s := quarterRound s 3 7 11 15
  let s := quarterRound s 0 5 10 15
  let s := quarterRound s 1 6 11 12
  let s := quarterRound s 2 7 8 13
  quarterRound s 3 4 9 14

/-- 2.3: the state: constants, the key's eight words, the counter, the
nonce's three words (key and nonce as the memory's arrays hold them). -/
def initState (key : Nat → W) (counter : W) (nonce : Nat → W) : St :=
  [C0, C1, C2, C3, key 0, key 1, key 2, key 3, key 4, key 5, key 6, key 7,
   counter, nonce 0, nonce 1, nonce 2]

/-- 2.3: the block: ten inner blocks, the initial state added word by
word; serialized little-endian by `serialize`. -/
def blockSpec (key : Nat → W) (counter : W) (nonce : Nat → W) : List W :=
  let s0 := initState key counter nonce
  List.zipWith (· + ·) (Nat.repeat innerBlock 10 s0) s0

/-- 2.3: serialization, each word little-endian. -/
def serialize (ws : List W) : List UInt8 :=
  ws.flatMap fun (w : W) => [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8]

/-- Words from little-endian bytes (for writing the vectors). -/
def words (bs : List Nat) : Nat → W := fun i =>
  (bs.getD (4 * i) 0 + 256 * bs.getD (4 * i + 1) 0 + 65536 * bs.getD (4 * i + 2) 0
    + 16777216 * bs.getD (4 * i + 3) 0).toUInt32

/-! ## The RFC's test vectors, by evaluation -/

-- 2.1.1
#guard qr 0x11111111 0x01020304 0x9b8d6f43 0x01234567 = (0xea2a92f4, 0xcb1cf8ce, 0x4581472e, 0x5881c4bb)

/-- 2.2.1's state. -/
def st221 : List W :=
  [0x879531e0, 0xc5ecf37d, 0x516461b1, 0xc9a62f8a, 0x44c20ef3, 0x3390af7f, 0xd9fc690b, 0x2a5f714c,
   0x53372767, 0xb00a5631, 0x974c541a, 0x359e9963, 0x5c971061, 0x3d631689, 0x2098d9d6, 0x91dbd320]

-- 2.2.1: QUARTERROUND(2, 7, 8, 13)
#guard quarterRound st221 2 7 8 13 =
  [0x879531e0, 0xc5ecf37d, 0xbdb886dc, 0xc9a62f8a, 0x44c20ef3, 0x3390af7f, 0xd9fc690b, 0xcfacafd2,
   0xe46bea80, 0xb00a5631, 0x974c541a, 0x359e9963, 0x5c971061, 0xccc07c79, 0x2098d9d6, 0x91dbd320]

/-- 2.3.2's key 00:01:..:1f and nonce
00:00:00:09:00:00:00:4a:00:00:00:00. -/
def key232 : Nat → W := words (List.range 32)
def nonce232 : Nat → W := words [0, 0, 0, 9, 0, 0, 0, 0x4a, 0, 0, 0, 0]

-- 2.3.2: the block of counter 1, serialized
#guard (serialize (blockSpec key232 1 nonce232)).map UInt8.toNat =
  [0x10, 0xf1, 0xe7, 0xe4, 0xd1, 0x3b, 0x59, 0x15, 0x50, 0x0f, 0xdd, 0x1f, 0xa3, 0x20, 0x71, 0xc4,
   0xc7, 0xd1, 0xf4, 0xc7, 0x33, 0xc0, 0x68, 0x03, 0x04, 0x22, 0xaa, 0x9a, 0xc3, 0xd4, 0x6c, 0x4e,
   0xd2, 0x82, 0x64, 0x46, 0x07, 0x9f, 0xaa, 0x09, 0x14, 0xc2, 0xd7, 0x05, 0xd9, 0x8b, 0x02, 0xa2,
   0xb5, 0x12, 0x9c, 0xd1, 0xde, 0x16, 0x4e, 0xb9, 0xcb, 0xd0, 0x83, 0xe8, 0xa2, 0x50, 0x3c, 0x4e]

-- A.1, test vector #1: key, nonce and counter zero
#guard (serialize (blockSpec (fun _ => 0) 0 (fun _ => 0))).map UInt8.toNat =
  [0x76, 0xb8, 0xe0, 0xad, 0xa0, 0xf1, 0x3d, 0x90, 0x40, 0x5d, 0x6a, 0xe5, 0x53, 0x86, 0xbd, 0x28,
   0xbd, 0xd2, 0x19, 0xb8, 0xa0, 0x8d, 0xed, 0x1a, 0xa8, 0x36, 0xef, 0xcc, 0x8b, 0x77, 0x0d, 0xc7,
   0xda, 0x41, 0x59, 0x7c, 0x51, 0x57, 0x48, 0x8d, 0x77, 0x24, 0xe0, 0x3f, 0xb8, 0xd8, 0x4a, 0x37,
   0x6a, 0x43, 0xb8, 0xf4, 0x15, 0x18, 0xa1, 0x1c, 0xc3, 0x87, 0xb6, 0x69, 0xb2, 0xee, 0x65, 0x86]

-- A.1, test vector #2: key and nonce zero, counter 1
#guard (serialize (blockSpec (fun _ => 0) 1 (fun _ => 0))).map UInt8.toNat =
  [0x9f, 0x07, 0xe7, 0xbe, 0x55, 0x51, 0x38, 0x7a, 0x98, 0xba, 0x97, 0x7c, 0x73, 0x2d, 0x08, 0x0d,
   0xcb, 0x0f, 0x29, 0xa0, 0x48, 0xe3, 0x65, 0x69, 0x12, 0xc6, 0x53, 0x3e, 0x32, 0xee, 0x7a, 0xed,
   0x29, 0xb7, 0x21, 0x76, 0x9c, 0xe6, 0x4e, 0x43, 0xd5, 0x71, 0x33, 0xb0, 0x74, 0xd8, 0x39, 0xd5,
   0x31, 0xed, 0x1f, 0x28, 0x51, 0x0a, 0xfb, 0x45, 0xac, 0xe1, 0x0a, 0x1f, 0x4b, 0x79, 0x4d, 0x6f]

theorem quarterRound_length (s : St) (x y z w : Nat) : (quarterRound s x y z w).length = s.length := by
  simp [quarterRound]

theorem innerBlock_length (s : St) : (innerBlock s).length = s.length := by
  simp [innerBlock, quarterRound_length]

theorem repeat_length (s : St) (n : Nat) : (Nat.repeat innerBlock n s).length = s.length := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.repeat, innerBlock_length, ih]

theorem blockSpec_length (key : Nat → W) (c : W) (nonce : Nat → W) :
    (blockSpec key c nonce).length = 16 := by
  simp [blockSpec, repeat_length, initState]

/-! ## The program -/

def rx (i : Nat) : E := .rd "x" i

/-- 2.1's twelve statements on `x[a], x[b], x[c], x[d]` in place. -/
def qrS (a b c d : Nat) : List S :=
  [.set "x" a (.add (rx a) (rx b)), .set "x" d (.xor (rx d) (rx a)), .set "x" d (.rotl (rx d) 16),
   .set "x" c (.add (rx c) (rx d)), .set "x" b (.xor (rx b) (rx c)), .set "x" b (.rotl (rx b) 12),
   .set "x" a (.add (rx a) (rx b)), .set "x" d (.xor (rx d) (rx a)), .set "x" d (.rotl (rx d) 8),
   .set "x" c (.add (rx c) (rx d)), .set "x" b (.xor (rx b) (rx c)), .set "x" b (.rotl (rx b) 7)]

/-- One trip of the rounds' loop: inner_block. -/
def roundS : S :=
  sq (qrS 0 4 8 12 ++ qrS 1 5 9 13 ++ qrS 2 6 10 14 ++ qrS 3 7 11 15 ++
      qrS 0 5 10 15 ++ qrS 1 6 11 12 ++ qrS 2 7 8 13 ++ qrS 3 4 9 14)

/-- The state into `x`, from the parameters `key`, `counter` and
`nonce`. -/
def initX : List S :=
  [.set "x" 0 (.lit C0), .set "x" 1 (.lit C1), .set "x" 2 (.lit C2), .set "x" 3 (.lit C3)] ++
  (List.range 8).map (fun i => .set "x" (4 + i) (.rd "key" i)) ++
  [.set "x" 12 (.rd "counter" 0)] ++
  (List.range 3).map (fun i => .set "x" (13 + i) (.rd "nonce" i))

/-- The state kept in `y`. -/
def keepY : List S := (List.range 16).map fun i => .set "y" i (.rd "x" i)

/-- `out` the sum of the rounds' result and the state. -/
def addOut : List S := (List.range 16).map fun i => .set "out" i (.add (.rd "x" i) (.rd "y" i))

/-- `chacha20_block(key, counter, nonce, out)`'s body. -/
def blockBody : S :=
  sq (initX ++ keepY ++ [.rep 10 roundS] ++ addOut ++ [.wipe "x" 16, .wipe "y" 16])

/-- Its steps: 16 + 16 + 10 * (96 + 1) + 1 + 16 + 32. -/
def CHACHA_BLOCK_STEPS : Nat := 1051

theorem blockBody_steps : steps 0 0 blockBody = CHACHA_BLOCK_STEPS := by
  decide +kernel

/-! ## The program is the definition -/

/-- The quarter round in place on an array, as the program does it:
the four words read, the four written. -/
def qrF (t : Nat → W) (x y z w : Nat) : Nat → W :=
  match qr (t x) (t y) (t z) (t w) with
  | (a, b, c, d) => upd (upd (upd (upd t x a) y b) z c) w d

def innerF (t : Nat → W) : Nat → W :=
  let t := qrF t 0 4 8 12
  let t := qrF t 1 5 9 13
  let t := qrF t 2 6 10 14
  let t := qrF t 3 7 11 15
  let t := qrF t 0 5 10 15
  let t := qrF t 1 6 11 12
  let t := qrF t 2 7 8 13
  qrF t 3 4 9 14

theorem upd_get (s : Nat → W) (i k : Nat) (v : W) : upd s i v k = if k = i then v else s k := rfl

/-- 2.1's twelve statements in place are the quarter round on the
array, the four indices being distinct. -/
theorem qr_place (blk) (j : Nat) (m : Mem) (t : Nat → W) (a b c d : Nat)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    exec blk (sq (qrS a b c d)) j (m.withA "x" t) = m.withA "x" (qrF t a b c d) := by
  simp only [qrS, exec, sq, E.eval, rx, set_withA, withA_get]
  congr 1
  funext k
  simp only [qrF, qr, upd_get, hab, hac, had, hbc, hbd, hcd, Ne.symm hab, Ne.symm hac, Ne.symm had,
    Ne.symm hbc, Ne.symm hbd, Ne.symm hcd, ↓reduceIte]
  by_cases ha : k = a <;> by_cases hb : k = b <;> by_cases hc : k = c <;> by_cases hd : k = d <;>
    simp_all

theorem round_place (blk) (j : Nat) (m : Mem) (t : Nat → W) :
    exec blk roundS j (m.withA "x" t) = m.withA "x" (innerF t) := by
  simp only [roundS, exec_sq_append]
  rw [qr_place _ _ _ _ 0 4 8 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    qr_place _ _ _ _ 1 5 9 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    qr_place _ _ _ _ 2 6 10 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    qr_place _ _ _ _ 3 7 11 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    qr_place _ _ _ _ 0 5 10 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    qr_place _ _ _ _ 1 6 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    qr_place _ _ _ _ 2 7 8 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    qr_place _ _ _ _ 3 4 9 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  rfl

theorem rounds_place (blk) (j : Nat) (m : Mem) (t : Nat → W) (n : Nat) :
    Nat.repeat (exec blk roundS j) n (m.withA "x" t) = m.withA "x" (Nat.repeat innerF n t) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.repeat, ih, round_place]

/-- An array and a state that agree on the state's sixteen words. -/
def Agree (t : Nat → W) (s : St) : Prop := s.length = 16 ∧ ∀ k, k < 16 → t k = get s k

theorem get_set (s : St) (i k : Nat) (v : W) (hi : i < s.length) :
    get (s.set i v) k = if k = i then v else get s k := by
  unfold get
  rw [List.getD_eq_getElem?_getD, List.getElem?_set, List.getD_eq_getElem?_getD]
  by_cases h : k = i
  · subst h; simp [hi]
  · simp [Ne.symm h, h]

/-- The quarter round in place agrees with 2.2's. -/
theorem qrF_agree {t : Nat → W} {s : St} (h : Agree t s) (x y z w : Nat)
    (hx : x < 16) (hy : y < 16) (hz : z < 16) (hw : w < 16) :
    Agree (qrF t x y z w) (quarterRound s x y z w) := by
  obtain ⟨hl, ha⟩ := h
  refine ⟨by simp [quarterRound_length, hl], fun k hk => ?_⟩
  simp only [qrF, quarterRound, upd_get, ha x hx, ha y hy, ha z hz, ha w hw]
  rw [get_set _ _ _ _ (by simp [hl, hw]), get_set _ _ _ _ (by simp [hl, hz]),
    get_set _ _ _ _ (by simp [hl, hy]), get_set _ _ _ _ (by simp [hl, hx]), ha k hk]

theorem innerF_agree {t : Nat → W} {s : St} (h : Agree t s) : Agree (innerF t) (innerBlock s) := by
  unfold innerF innerBlock
  repeat apply qrF_agree
  all_goals first | exact h | decide

theorem repeat_agree {t : Nat → W} {s : St} (h : Agree t s) (n : Nat) :
    Agree (Nat.repeat innerF n t) (Nat.repeat innerBlock n s) := by
  induction n with
  | zero => exact h
  | succ n ih => exact innerF_agree ih

/-! ## What the program writes -/

/-- The names a statement may write. -/
def writes : S → List String
  | .skip => []
  | .set a _ _ => [a]
  | .seq s t => writes s ++ writes t
  | .rep _ b => writes b
  | .loop b => writes b
  | .block _ _ _ o _ => [o]
  | .lock => []
  | .unlock => []
  | .wipe a _ => [a]

theorem trips_frame {f : Nat → Mem → Mem} {b : String} (hf : ∀ j mm, f j mm b = mm b) :
    ∀ n j mm, trips f n j mm b = mm b := by
  intro n
  induction n with
  | zero => intro j mm; rfl
  | succ n ih => intro j mm; simp only [trips]; rw [ih, hf]

theorem repeat_frame {f : Mem → Mem} {b : String} (hf : ∀ mm, f mm b = mm b) :
    ∀ n mm, Nat.repeat f n mm b = mm b := by
  intro n
  induction n with
  | zero => intro mm; rfl
  | succ n ih => intro mm; simp only [Nat.repeat]; rw [hf, ih]

/-- A name a statement does not write keeps its words. -/
theorem exec_frame (blk) (s : S) (b : String) (hb : b ∉ writes s) :
    ∀ j mm, exec blk s j mm b = mm b := by
  induction s with
  | skip => intro j mm; rfl
  | set a i e =>
    intro j mm
    have : b ≠ a := by simpa [writes] using hb
    funext k; simp [exec, Mem.set, this]
  | seq s t ihs iht =>
    intro j mm
    simp only [writes, List.mem_append, not_or] at hb
    simp only [exec]; rw [iht hb.2, ihs hb.1]
  | rep n body ih => intro j mm; exact repeat_frame (fun mm => ih hb j mm) n mm
  | loop body ih => intro j mm; exact trips_frame (fun j mm => ih hb j mm) _ _ _
  | block k c n o st =>
    intro j mm
    have : b ≠ o := by simpa [writes] using hb
    funext k'; simp [exec, Mem.put, this]
  | lock => intro j mm; rfl
  | unlock => intro j mm; rfl
  | wipe a n =>
    intro j mm
    have : b ≠ a := by simpa [writes] using hb
    funext k'; simp [exec, Mem.put, this]

theorem blockBody_writes : ∀ b, b ∈ writes blockBody → b = "x" ∨ b = "y" ∨ b = "out" := by
  decide +kernel

/-- The block writes `x`, `y` and `out` and nothing else. -/
theorem blockBody_frame (blk) (j : Nat) (m : Mem) (b : String)
    (hx : b ≠ "x") (hy : b ≠ "y") (ho : b ≠ "out") : exec blk blockBody j m b = m b :=
  exec_frame blk blockBody b (fun h => by
    rcases blockBody_writes b h with h | h | h <;> contradiction) j m

/-! ## The block -/

theorem k16 (k : Nat) (hk : k < 16) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
    k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega

theorem init_x (blk) (j : Nat) (m : Mem) :
    Agree (exec blk (sq (initX ++ keepY)) j m "x") (initState (m "key") (m "counter" 0) (m "nonce")) := by
  refine ⟨rfl, fun k hk => ?_⟩
  rcases k16 k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;>
  simp [initX, keepY, sq, exec, E.eval, set_apply, initState, get, List.range, List.range.loop]

theorem init_y (blk) (j : Nat) (m : Mem) :
    Agree (exec blk (sq (initX ++ keepY)) j m "y") (initState (m "key") (m "counter" 0) (m "nonce")) := by
  refine ⟨rfl, fun k hk => ?_⟩
  rcases k16 k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;>
  simp [initX, keepY, sq, exec, E.eval, set_apply, initState, get, List.range, List.range.loop]

theorem addOut_get (blk) (j : Nat) (m : Mem) (k : Nat) (hk : k < 16) :
    exec blk (sq addOut) j m "out" k = m "x" k + m "y" k := by
  rcases k16 k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;>
  simp [addOut, sq, exec, E.eval, set_apply, List.range, List.range.loop]

theorem zip_get (a b : St) (ha : a.length = 16) (hb : b.length = 16) (k : Nat) (hk : k < 16) :
    (List.zipWith (· + ·) a b).getD k 0 = get a k + get b k := by
  unfold get
  simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith,
    List.getElem?_eq_getElem (show k < a.length by omega),
    List.getElem?_eq_getElem (show k < b.length by omega)]

/-- The program computes RFC 8439's block: `out[k]` is word `k` of
`blockSpec` of the key, counter and nonce the memory held. -/
theorem blockBody_spec (blk) (j : Nat) (m : Mem) (k : Nat) (hk : k < 16) :
    exec blk blockBody j m "out" k = (blockSpec (m "key") (m "counter" 0) (m "nonce")).getD k 0 := by
  have e1 : blockBody = sq ((initX ++ keepY) ++ ([.rep 10 roundS] ++ (addOut ++
      [.wipe "x" 16, .wipe "y" 16]))) := by
    simp only [blockBody, List.append_assoc]
  rw [e1, exec_sq_append, exec_sq_append, exec_sq_append]
  have hx := init_x blk j m
  have hy := init_y blk j m
  generalize exec blk (sq (initX ++ keepY)) j m = m1 at hx hy
  have hr : exec blk (sq [.rep 10 roundS]) j m1 = m1.withA "x" (Nat.repeat innerF 10 (m1 "x")) := by
    show Nat.repeat (exec blk roundS j) 10 m1 = _
    conv => lhs; rw [← withA_self m1 "x"]
    exact rounds_place blk j m1 (m1 "x") 10
  rw [hr]
  have hw : exec blk (sq [.wipe "x" 16, .wipe "y" 16]) j
      (exec blk (sq addOut) j (m1.withA "x" (Nat.repeat innerF 10 (m1 "x")))) "out" =
      exec blk (sq addOut) j (m1.withA "x" (Nat.repeat innerF 10 (m1 "x"))) "out" :=
    exec_frame blk _ "out" (by decide) j _
  rw [hw, addOut_get blk j _ k hk]
  have hyy : (m1.withA "x" (Nat.repeat innerF 10 (m1 "x"))) "y" = m1 "y" := by
    funext i; simp [Mem.withA]
  have hrep := repeat_agree hx 10
  rw [withA_get, hyy, hrep.2 k hk, hy.2 k hk]
  exact (zip_get _ _ hrep.1 hy.1 k hk).symm

/-- info: 'Random.Chacha.blockBody_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms blockBody_spec
/-- info: 'Random.Chacha.blockBody_steps' depends on axioms: [propext] -/
#guard_msgs in #print axioms blockBody_steps

end Random.Chacha
