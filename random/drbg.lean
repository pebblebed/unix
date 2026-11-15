-- Copyright 2026 Pebblebed Management Company, LLC.
import random.chacha

/-!
# random/drbg.lean

The kernel's random generator (random/INVARIANTS.md): ChaCha20 under
fast key erasure, keyed from the CPU's RDSEED. Three functions,
written in random/wlang.lean's language and printed to random/random.c
(random/random_gen.lean) beside `chacha20_block`:

* `random_take(k)`, under the generator's core lock (`random_lock`,
  class random, concurrency/LOCKORDER): the key in force copied to the
  caller's `k`; block 0 of that key computed; its first eight words
  made the new key; the count of requests advanced; the result 1 when
  the count has reached RANDOM_RESEED_REQUESTS. The block's buffer `b`
  is wiped after the release.
* `random_blocks(k, out, m)`, outside the lock: blocks 1 to `m` of the
  key `k` into `out`, sixteen words each; `k` wiped.
* `random_reseed(s)`, under the lock: the key xored with eight seed
  words, the count set to 0.

The glue (random/random_glue.c, trusted) makes a request of `n` bytes,
`n` at most RANDOM_REQUEST_MAX = 256 (the dispatcher's chunk,
SYS_WRITE_MAX), as `random_take`, then `random_blocks` with `m` the
blocks the bytes need, then copies the `n` first bytes of `out`, the
words little-endian as x86 stores them (RFC 8439's serialization),
and wipes `out`; when `random_take` said so it reseeds from RDSEED
(random/INVARIANTS.md has the sources and the boot).

What is proved, of the functions as written here, the block being
RFC 8439's (`blockSpec`, which random/chacha.lean proves
`chacha20_block`'s body computes):

* `take_spec`: the caller is given the key in force; the new key is
  words 0 to 7 of block 0 of the key in force; the count is one more;
  the result says whether it reached RANDOM_RESEED_REQUESTS; the
  buffer `b` is zero after; nothing else is written.
* `blocks_spec`: `out[16 j + i]` is word `i` of block `j + 1` of `k`
  for every `j < m`; `k` is zero after; nothing but `out` and `k` is
  written.
* `request_spec`, the two in sequence as the glue makes them: every
  word of the `n` bytes asked for is a word of a block of the key in
  force at the request (block `p / 64 + 1` for byte `p`); the new key
  is block 0's; so no output block is the key block (`counter_ne`:
  the output blocks' counters are 1 to 4, never 0), and the stored
  state after the request is block 0's words and the count, nothing
  of the output's.
* `take_section`, `reseed_section`: what each function holds the lock
  across, and its length in steps, RANDOM_SECTION_MAX = 1069 for
  `random_take` (eight copies, the block's CHACHA_BLOCK_STEPS = 1051,
  eight copies, the count and the result) and 10 for
  `random_reseed`: no loop with a count not fixed, no other lock.
* `words_locked`: in all three functions the generator's own words,
  the key and the count, are read and written only between the lock
  and its release (the nonce is constant and never written).

The concurrency argument is not a theorem here: the core lock's
mutual exclusion is concurrency/corelock.lean's, and with the words
touched only inside its sections (`words_locked`) each section runs
as one function on them, which is what `take_spec` and
`reseed_spec` are of. model/DRF.lean is the theorem that makes such a
program's x86-TSO runs its sequentially consistent ones; it is not
applied to this program, which is not written in model/Lang.lean.

What is not proved and cannot be here: that the bytes are
unpredictable. That rests on ChaCha20 being a pseudo-random function
of its key and on the seed being unpredictable to user programs,
which is the trusted RDSEED line of arch/x86_64/INVARIANTS.md
(hal/rdseed.c). Fast key erasure is proved as a fact of data flow
(the state after a request is block 0's words, and the output is
other blocks); that an earlier output cannot be recomputed from that
state is the cryptographic claim that block 0 does not reveal the
key that made it, not proved. That the caller's copies on the stack
are gone after the wipe is the compiler's and the printer's barrier
(random/random.h, RANDOM_WIPED), trusted.
-/

set_option warningAsError true

namespace Random.Drbg
open Random.WLang Random.Chacha

def keyN : String := "random_key"
def countN : String := "random_count"
def nonceN : String := "random_nonce"

/-- The requests between reseeds. -/
def RANDOM_RESEED_REQUESTS : W := 4096
/-- The most bytes of one request, and the most blocks. -/
def RANDOM_REQUEST_MAX : Nat := 256
def RANDOM_REQUEST_BLOCKS : Nat := 4

def takeBody : S :=
  sq ([.lock] ++ (List.range 8).map (fun i => .set "k" i (.rd keyN i)) ++
      [.block keyN (.lit 0) nonceN "b" false] ++
      (List.range 8).map (fun i => .set keyN i (.rd "b" i)) ++
      [.set countN 0 (.add (.rd countN 0) (.lit 1)),
       .set "ret" 0 (.ge (.rd countN 0) (.sym "RANDOM_RESEED_REQUESTS" RANDOM_RESEED_REQUESTS)),
       .unlock, .wipe "b" 16])

def reseedBody : S :=
  sq ([.lock] ++ (List.range 8).map (fun i => .set keyN i (.xor (.rd keyN i) (.rd "s" i))) ++
      [.set countN 0 (.lit 0), .unlock])

def blocksBody : S := sq [.loop (.block "k" .ctr nonceN "out" true), .wipe "k" 8]

/-- The block the generator's statements mean. -/
abbrev run (s : S) (m : Mem) : Mem := exec blockSpec s 0 m

/-! ## random_take -/

@[simp] theorem s_k_key : ("k" = keyN) = False := by decide
@[simp] theorem s_key_k : (keyN = "k") = False := by decide
@[simp] theorem s_b_key : ("b" = keyN) = False := by decide
@[simp] theorem s_key_b : (keyN = "b") = False := by decide
@[simp] theorem s_count_key : (countN = keyN) = False := by decide
@[simp] theorem s_key_count : (keyN = countN) = False := by decide
@[simp] theorem s_nonce_key : (nonceN = keyN) = False := by decide
@[simp] theorem s_nonce_k : (nonceN = "k") = False := by decide
@[simp] theorem s_nonce_b : (nonceN = "b") = False := by decide
@[simp] theorem s_nonce_count : (nonceN = countN) = False := by decide
@[simp] theorem s_count_b : (countN = "b") = False := by decide
@[simp] theorem s_count_k : (countN = "k") = False := by decide
@[simp] theorem s_ret_count : ("ret" = countN) = False := by decide
@[simp] theorem s_count_ret : (countN = "ret") = False := by decide
@[simp] theorem s_ret_key : ("ret" = keyN) = False := by decide
@[simp] theorem s_ret_b : ("ret" = "b") = False := by decide
@[simp] theorem s_k_b : ("k" = "b") = False := by decide
@[simp] theorem s_b_k : ("b" = "k") = False := by decide
@[simp] theorem s_ret_k : ("ret" = "k") = False := by decide
@[simp] theorem s_b_ret : ("b" = "ret") = False := by decide
@[simp] theorem s_k_ret : ("k" = "ret") = False := by decide
@[simp] theorem s_key_ret : (keyN = "ret") = False := by decide
@[simp] theorem s_b_count : ("b" = countN) = False := by decide
@[simp] theorem s_k_count : ("k" = countN) = False := by decide

/-- The memory `random_take` leaves, stated. -/
def takePost (m : Mem) : Mem :=
  let B := blockSpec (m keyN) 0 (m nonceN)
  let c := m countN 0 + 1
  fun a i =>
    if a = "k" then (if i < 8 then m keyN i else m a i)
    else if a = keyN then (if i < 8 then B.getD i 0 else m a i)
    else if a = countN then (if i = 0 then c else m a i)
    else if a = "ret" then (if i = 0 then (if RANDOM_RESEED_REQUESTS ≤ c then 1 else 0) else m a i)
    else if a = "b" then (if i < 16 then 0 else m a i)
    else m a i

theorem set_fun (m : Mem) (a b : String) (i : Nat) (v : W) :
    m.set a i v b = fun k => if b = a ∧ k = i then v else m b k := by
  funext k; exact set_apply m a b i k v

theorem put_fun (m : Mem) (a b : String) (off : Nat) (ws : List W) :
    m.put a off ws b = fun k => if b = a ∧ off ≤ k ∧ k < off + ws.length then ws.getD (k - off) 0 else m b k := by
  funext k; exact put_apply m a b off k ws

theorem take_eq (m : Mem) : run takeBody m = takePost m := by
  funext a i
  simp only [run, takeBody, List.range, List.range.loop, List.map, List.cons_append,
    List.nil_append, sq, exec, E.eval]
  simp only [set_fun, put_fun, s_key_k, s_b_key, s_nonce_k, s_count_key, s_count_b, s_count_k,
    false_and, ↓reduceIte, true_and, blockSpec_length, List.length_replicate]
  unfold takePost
  by_cases ha1 : a = "k"
  · subst ha1
    by_cases hi : i < 8
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · simp [hi, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega, show i ≠ 4 by omega, show i ≠ 5 by omega, show i ≠ 6 by omega, show i ≠ 7 by omega]
  · by_cases ha2 : a = keyN
    · subst ha2
      by_cases hi : i < 8
      · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · simp [hi, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega, show i ≠ 4 by omega, show i ≠ 5 by omega, show i ≠ 6 by omega, show i ≠ 7 by omega]
    · by_cases ha3 : a = countN
      · subst ha3; by_cases hi : i = 0 <;> simp [hi]
      · by_cases ha4 : a = "ret"
        · subst ha4; by_cases hi : i = 0 <;> simp [hi]
        · by_cases ha5 : a = "b"
          · subst ha5
            by_cases hi : i < 16
            · rcases k16 i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl <;> simp
            · simp [hi]
          · simp [ha1, ha2, ha3, ha4, ha5]

/-- `random_take`: the caller has the key in force; the new key is
block 0's first eight words; the count is one more; the result is
whether it reached RANDOM_RESEED_REQUESTS; `b` is wiped; nothing else
is written. -/
theorem take_spec (m : Mem) :
    (∀ i, i < 8 → run takeBody m "k" i = m keyN i) ∧
    (∀ i, i < 8 → run takeBody m keyN i = (blockSpec (m keyN) 0 (m nonceN)).getD i 0) ∧
    run takeBody m countN 0 = m countN 0 + 1 ∧
    run takeBody m "ret" 0 = (if RANDOM_RESEED_REQUESTS ≤ m countN 0 + 1 then 1 else 0) ∧
    (∀ i, i < 16 → run takeBody m "b" i = 0) ∧
    (∀ a, a ≠ "k" → a ≠ keyN → a ≠ countN → a ≠ "ret" → a ≠ "b" → run takeBody m a = m a) := by
  rw [take_eq]
  refine ⟨fun i hi => by simp [takePost, hi], fun i hi => by simp [takePost, hi],
    by simp [takePost], by simp [takePost], fun i hi => by simp [takePost, hi], ?_⟩
  intro a h1 h2 h3 h4 h5
  funext i; simp [takePost, h1, h2, h3, h4, h5]

/-! ## random_reseed -/

/-- `random_reseed`: the key xored with the seed, the count 0, nothing
else written. -/
theorem reseed_spec (m : Mem) :
    (∀ i, i < 8 → run reseedBody m keyN i = m keyN i ^^^ m "s" i) ∧
    run reseedBody m countN 0 = 0 ∧
    (∀ a, a ≠ keyN → a ≠ countN → run reseedBody m a = m a) := by
  refine ⟨fun i hi => ?_, ?_, fun a h1 h2 => ?_⟩
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [run, reseedBody, List.range, List.range.loop, sq, exec, E.eval, set_apply]
  · simp [run, reseedBody, List.range, List.range.loop, sq, exec, E.eval, set_apply]
  · funext i
    simp [run, reseedBody, List.range, List.range.loop, sq, exec, E.eval, set_apply, h1, h2]

/-! ## random_blocks -/

def tripF : Nat → Mem → Mem := fun j => exec blockSpec (.block "k" .ctr nonceN "out" true) j

theorem trips_out (n : Nat) : ∀ (j0 : Nat) (mm : Mem),
    (∀ a, a ≠ "out" → trips tripF n j0 mm a = mm a) ∧
    (∀ p, p < 16 * j0 → trips tripF n j0 mm "out" p = mm "out" p) ∧
    (∀ t i, t < n → i < 16 → trips tripF n j0 mm "out" (16 * (j0 + t) + i) =
      (blockSpec (mm "k") (j0 + t + 1).toUInt32 (mm nonceN)).getD i 0) := by
  induction n with
  | zero => intro j0 mm; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun t _ ht => absurd ht (by omega)⟩
  | succ n ih =>
    intro j0 mm
    obtain ⟨h1, h2, h3⟩ := ih (j0 + 1) (tripF j0 mm)
    have hk : tripF j0 mm "k" = mm "k" := by simp [tripF, exec, put_other]
    have hn : tripF j0 mm nonceN = mm nonceN := by
      exact put_other mm "out" nonceN (16 * j0) (blockSpec (mm "k") (j0 + 1).toUInt32 (mm nonceN))
        (by decide)
    refine ⟨fun a ha => ?_, fun p hp => ?_, fun t i ht hi => ?_⟩
    · simp only [trips]; rw [h1 a ha]; simp [tripF, exec, put_other, ha]
    · simp only [trips]; rw [h2 p (by omega)]
      simp [tripF, exec, put_apply]; omega
    · simp only [trips]
      rcases Nat.eq_zero_or_pos t with rfl | htp
      · rw [h2 _ (by omega)]
        show (mm.put "out" (16 * j0) (blockSpec (mm "k") (j0 + 1).toUInt32 (mm nonceN))) "out" _ = _
        rw [put_hit _ _ _ _ _ (by omega) (by rw [blockSpec_length]; omega),
          show 16 * (j0 + 0) + i - 16 * j0 = i by omega]
      · have := h3 (t - 1) i (by omega) hi
        rw [show j0 + 1 + (t - 1) = j0 + t by omega, hk, hn] at this
        rw [this]

/-- `random_blocks`: `out[16 j + i]` is word `i` of block `j + 1` of
`k`, for each of the `m` blocks; `k` wiped; nothing but `out` and `k`
written. -/
theorem blocks_spec (m : Mem) :
    (∀ j i, j < (m "m" 0).toNat → i < 16 →
      run blocksBody m "out" (16 * j + i) = (blockSpec (m "k") (j + 1).toUInt32 (m nonceN)).getD i 0) ∧
    (∀ i, i < 8 → run blocksBody m "k" i = 0) ∧
    (∀ a, a ≠ "out" → a ≠ "k" → run blocksBody m a = m a) := by
  obtain ⟨h1, -, h3⟩ := trips_out (m "m" 0).toNat 0 m
  have e : run blocksBody m = (trips tripF (m "m" 0).toNat 0 m).put "k" 0 (List.replicate 8 0) := rfl
  refine ⟨fun j i hj hi => ?_, fun i hi => ?_, fun a ha hk => ?_⟩
  · rw [e, put_other _ _ _ _ _ (by decide)]
    have := h3 j i hj hi
    rw [Nat.zero_add] at this
    exact this
  · rw [e, put_hit _ _ _ _ _ (by omega) (by simp; omega), getD_replicate]
  · rw [e, put_other _ _ _ _ _ hk, h1 a ha]

/-! ## A request -/

/-- The block reads the key's words 0 to 7 and the nonce's 0 to 2
only. -/
theorem blockSpec_congr (k1 k2 : Nat → W) (c : W) (nonce : Nat → W) (h : ∀ i, i < 8 → k1 i = k2 i) :
    blockSpec k1 c nonce = blockSpec k2 c nonce := by
  simp only [blockSpec, initState, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
    h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

/-- The output blocks' counters are never the key block's. -/
theorem counter_ne (j : Nat) (hj : j < RANDOM_REQUEST_BLOCKS) : (j + 1).toUInt32 ≠ 0 := by
  simp only [RANDOM_REQUEST_BLOCKS] at hj
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- A request of `n` bytes as the glue makes it: `random_take`, then
`random_blocks` with `m` the blocks the bytes need. The word holding
byte `p` is a word of block `p / 64 + 1` of the key in force at the
take, a counter that is not 0, the key block's; the stored key after is
block 0's; the caller's copies `k` and `b` are zero. -/
theorem request_spec (m : Mem) (n : Nat) (hn : n ≤ RANDOM_REQUEST_MAX) :
    let m1 := run takeBody m
    let m2 := run blocksBody (m1.set "m" 0 ((n + 63) / 64).toUInt32)
    (∀ p, p < n → m2 "out" (p / 4) =
      (blockSpec (m keyN) (p / 64 + 1).toUInt32 (m nonceN)).getD (p / 4 % 16) 0 ∧
      p / 64 < RANDOM_REQUEST_BLOCKS ∧ (p / 64 + 1).toUInt32 ≠ 0) ∧
    (∀ i, i < 8 → m2 keyN i = (blockSpec (m keyN) 0 (m nonceN)).getD i 0) ∧
    m2 countN 0 = m countN 0 + 1 ∧
    (∀ i, i < 8 → m2 "k" i = 0) ∧ (∀ i, i < 16 → m2 "b" i = 0) := by
  intro m1 m2
  obtain ⟨t1, t2, t3, -, t5, t6⟩ := take_spec m
  obtain ⟨b1, b2, b3⟩ := blocks_spec (m1.set "m" 0 ((n + 63) / 64).toUInt32)
  simp only [RANDOM_REQUEST_MAX] at hn
  have hm : ((m1.set "m" 0 ((n + 63) / 64).toUInt32) "m" 0).toNat = (n + 63) / 64 := by
    simp only [set_same, Nat.toUInt32, UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have hmm : ∀ a, a ≠ "m" → (m1.set "m" 0 ((n + 63) / 64).toUInt32) a = m1 a :=
    fun a ha => set_other _ _ _ _ _ ha
  have hnon : m1 nonceN = m nonceN := t6 _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hblk : ∀ c, blockSpec (m1 "k") c (m nonceN) = blockSpec (m keyN) c (m nonceN) :=
    fun c => blockSpec_congr _ _ _ _ t1
  refine ⟨fun p hp => ?_, fun i hi => ?_, ?_, fun i hi => b2 i hi, fun i hi => ?_⟩
  · have hj : p / 64 < (n + 63) / 64 := by omega
    have hq : p / 4 % 16 < 16 := Nat.mod_lt _ (by omega)
    have e : p / 4 = 16 * (p / 64) + p / 4 % 16 := by omega
    refine ⟨?_, by simp only [RANDOM_REQUEST_BLOCKS]; omega,
      counter_ne _ (by simp only [RANDOM_REQUEST_BLOCKS]; omega)⟩
    show run blocksBody _ "out" (p / 4) = _
    rw [e, b1 (p / 64) (p / 4 % 16) (by rw [hm]; exact hj) hq, hmm "k" (by decide),
      hmm nonceN (by decide), hnon, hblk, ← e]
  · show run blocksBody _ keyN i = _
    rw [b3 keyN (by decide) (by decide), hmm keyN (by decide)]; exact t2 i hi
  · show run blocksBody _ countN 0 = _
    rw [b3 countN (by decide) (by decide), hmm countN (by decide)]; exact t3
  · show run blocksBody _ "b" i = _
    rw [b3 "b" (by decide) (by decide), hmm "b" (by decide)]; exact t5 i hi

/-! ## The lock's sections -/

/-- The statements strictly between the first `lock` and the `unlock`
after it; `none` when there is no such pair. -/
def inside : List S → Option (List S)
  | [] => none
  | .lock :: ss => some (ss.takeWhile fun s => !(s matches .unlock))
  | _ :: ss => inside ss

/-- The statements outside every section. -/
def outside : Bool → List S → List S
  | _, [] => []
  | _, .lock :: ss => outside true ss
  | _, .unlock :: ss => outside false ss
  | true, _ :: ss => outside true ss
  | false, s :: ss => s :: outside false ss

/-- How many times a statement list takes or releases the lock, and
whether a statement nests anything that does (a loop, a block). -/
def locks : List S → Nat
  | [] => 0
  | .lock :: ss => 1 + locks ss
  | .unlock :: ss => 1 + locks ss
  | _ :: ss => locks ss

def hasLock : S → Bool
  | .lock => true
  | .unlock => true
  | .seq s t => hasLock s || hasLock t
  | .rep _ b => hasLock b
  | .loop b => hasLock b
  | _ => false

/-- A statement of a flattened list that holds a lock operation
inside it: a loop's body. -/
def deep : S → Bool
  | .seq s t => hasLock s || hasLock t
  | .rep _ b => hasLock b
  | .loop b => hasLock b
  | _ => false

/-- The names a statement reads or writes, its block's included. -/
def enames : E → List String
  | .rd a _ => [a]
  | .add e f => enames e ++ enames f
  | .xor e f => enames e ++ enames f
  | .rotl e _ => enames e
  | .ge e f => enames e ++ enames f
  | _ => []

def names : S → List String
  | .set a _ e => a :: enames e
  | .seq s t => names s ++ names t
  | .rep _ b => names b
  | .loop b => names b
  | .block k c n o _ => k :: n :: o :: enames c
  | .wipe a _ => [a]
  | _ => []

/-- The section bound: the steps of `random_take`'s section. -/
def RANDOM_SECTION_MAX : Nat := 8 + CHACHA_BLOCK_STEPS + 8 + 2

/-- `random_take` takes the lock once and releases it once, nests no
lock, and its section is RANDOM_SECTION_MAX steps: no loop, one
block. -/
theorem take_section :
    locks (flat takeBody) = 2 ∧ (flat takeBody).all (fun s => !deep s) ∧
    ∃ sec, inside (flat takeBody) = some sec ∧
      steps CHACHA_BLOCK_STEPS 0 (sq sec) = RANDOM_SECTION_MAX := by
  refine ⟨by decide +kernel, by decide +kernel, _, rfl, by decide +kernel⟩

/-- `random_reseed`'s section is ten steps, within the bound. -/
theorem reseed_section :
    locks (flat reseedBody) = 2 ∧ (flat reseedBody).all (fun s => !deep s) ∧
    ∃ sec, inside (flat reseedBody) = some sec ∧
      steps CHACHA_BLOCK_STEPS 0 (sq sec) = 9 ∧ 9 ≤ RANDOM_SECTION_MAX := by
  refine ⟨by decide +kernel, by decide +kernel, _, rfl, by decide +kernel, by decide⟩

/-- `random_blocks` takes no lock. -/
theorem blocks_unlocked : locks (flat blocksBody) = 0 ∧ (flat blocksBody).all (fun s => !deep s) := by
  decide +kernel

/-- The generator's words, its key and its count, are named only
inside a section, in each of the three functions. -/
theorem words_locked :
    [takeBody, reseedBody, blocksBody].all (fun b =>
      (outside false (flat b)).all (fun s => !(names s).contains keyN && !(names s).contains countN)) := by
  decide +kernel

/-- The block function itself takes no lock and names no word of the
generator: what it reads and writes are its parameters and locals. -/
theorem block_plain :
    (flat blockBody).all (fun s => !hasLock s && !(names s).contains keyN && !(names s).contains countN) := by
  decide +kernel

/-- info: 'Random.Drbg.take_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms take_spec
/-- info: 'Random.Drbg.reseed_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms reseed_spec
/-- info: 'Random.Drbg.blocks_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms blocks_spec
/-- info: 'Random.Drbg.request_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms request_spec
/-- info: 'Random.Drbg.take_section' depends on axioms: [propext] -/
#guard_msgs in #print axioms take_section
/-- info: 'Random.Drbg.reseed_section' depends on axioms: [propext] -/
#guard_msgs in #print axioms reseed_section
/-- info: 'Random.Drbg.words_locked' depends on axioms: [propext] -/
#guard_msgs in #print axioms words_locked

end Random.Drbg
