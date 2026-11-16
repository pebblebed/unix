-- Copyright 2026 Pebblebed Management Company, LLC.
import random.chacha

/-!
# random/drbg.lean

The kernel's random generator (random/INVARIANTS.md): ChaCha20 under
fast key erasure, keyed from the CPU's RDSEED. Two functions, written
in random/wlang.lean's language and printed to random/random.c
(random/random_gen.lean) beside `chacha20_block`:

* `random_request(out, m, q)`, one request, in four parts:
  - the take, under the generator's core lock (`random_lock`, class
    random, concurrency/LOCKORDER): the key in force copied to the
    request's `k`; the request number, a 64-bit count in two words
    (`random_reqlo`, `random_reqhi`), copied to `q[0..2)` and
    advanced; the count of requests since the reseed advanced; the
    result 1 when it has reached RANDOM_RESEED_REQUESTS;
  - the rekey block, with no lock held: block 0 of `k` with the
    request number as its nonce (`q`, its third word 0), into `b`;
  - the put, under the lock: when the key in force is still `k`
    (every word equal), it is replaced by words 0 to 7 of `b`;
    otherwise another request or a reseed has replaced it since the
    take, and it is left as it is;
  - with no lock held: the per-request key `p` is words 8 to 15 of
    `b`; `b` and `k` are wiped; blocks 1 to `m` of `p` (the nonce
    `random_nonce`, zero) into `out`, sixteen words each; `p` wiped.
* `random_reseed(s)`, under the lock: the key xored with eight seed
  words, the count set to 0.

No ChaCha20 block is computed under the lock (`no_block_locked`): the
two sections of a request are fourteen and sixteen statements that
copy, compare and select words, and the reseed's is nine. Until
2026-11-16 (PLAN.md, r1) the take computed block 0 of the key in
force under the lock, 1069 steps; RANDOM_SECTION_MAX is now 16
(`request_sections`).

The glue (random/random_glue.c, trusted) makes a request of `n` bytes,
`n` at most RANDOM_REQUEST_MAX = 256 (the dispatcher's chunk,
SYS_WRITE_MAX), as `random_request` with `m` the blocks the bytes
need, then copies the `n` first bytes of `out`, the words
little-endian as x86 stores them (RFC 8439's serialization), and
wipes `out`; when `random_request` said so it reseeds from RDSEED
(random/INVARIANTS.md has the sources and the boot).

What is proved, of the functions as written here, the block being
RFC 8439's (`blockSpec`, which random/chacha.lean proves
`chacha20_block`'s body computes):

* `request_spec`: for a request of `n` bytes, with any memory change
  between its two sections that writes the generator's words alone
  (`Env`: other CPUs' takes, puts and reseeds; the lock orders them
  and `words_locked` says nobody else names those words), every word
  of the `n` bytes asked for is a word of block `p / 64 + 1` (byte
  `p`, counters 1 to 4, never 0) of the per-request key, which is
  words 8 to 15 of block 0 of the key in force at the take with the
  request number taken as the nonce; the caller is given that number;
  the key in force after the put is words 0 to 7 of the same block
  when the put found the key it took, and otherwise what the put
  found, which is not the key the request took; the request's copies
  `k`, `b` and `p` are zero after. The request has no early return
  (the language has none): every run ends at the wipes, and the
  copy out to the user, which can fault, is the caller's, after the
  request has returned (syscall/ucopy.c, copy_out_random).
* `take_number`, `numbers_kept` and `numbers_distinct`: each take
  gives the request number in force and advances it by one modulo
  2^64, and nothing else writes it; so in any order the lock puts
  sections in, the numbers the takes are given are consecutive and
  pairwise distinct while fewer than 2^64 have been given since
  boot (the number starts at 0 and is never reset). The rekey block
  of a request is then of a (key, nonce) pair no other request's
  is: the nonces differ. What
  two requests that took the same key in force (one took it before
  the other's put) get are blocks of it at two nonces, which ChaCha20
  as a pseudo-random function makes independent; that the two blocks
  differ is cryptography's, not a theorem.
* `request_sections`, `reseed_sections`, `no_block_locked`: the
  request holds the lock twice, for 14 and 16 steps, the reseed once,
  for 9: RANDOM_SECTION_MAX = 16; every statement inside a section is
  a word's store (no block, no loop, no lock).
* `words_locked`: the generator's own words, the key, the count and
  the request number, are read and written only between the lock and
  its release, in both functions (the nonce is constant and never
  written).

What changed from n1g (2026-11-15) and why. There a request took the
key in force and replaced it by block 0 of that key, under the lock,
and computed its output from the key it took, counters 1 to 4. Here
the request's output comes from a per-request key cut from block 0,
and the block is computed outside the lock, so a request between
another's take and put takes the same key in force; the nonce (the
request number) keeps their blocks apart, which is why it is there.
Fast key erasure is kept in this form: once a request's put is done,
the key its output descends from has been replaced in the store, by
that put (with words 0 to 7 of the rekey block) or by a put or reseed
before it, and the output is computed after the put. Before the put the key is still stored while the
request holds it; n1g's request held the lock across that stretch.
The stored state after the request is block words of the keys taken
(`random_key` holds words 0 to 7 of a counter-0 block, or a reseed of
one) and the counts, nothing of any output: output blocks are of
per-request keys at counters 1 to 4.

The concurrency argument is not a theorem here: the core lock's
mutual exclusion is concurrency/corelock.lean's, and with the words
touched only inside its sections (`words_locked`) each section runs
as one function on them; `Env` is what the other sections can do
meanwhile, and `request_spec` holds for every such change.
model/DRF.lean is the theorem that makes such a program's x86-TSO
runs its sequentially consistent ones; it is not applied to this
program, which is not written in model/Lang.lean.

What is not proved and cannot be here: that the bytes are
unpredictable. That rests on ChaCha20 being a pseudo-random function
of its key and on the seed being unpredictable to user programs,
which is the trusted RDSEED line of arch/x86_64/INVARIANTS.md
(hal/rdseed.c). Fast key erasure is proved as a fact of data flow;
that an earlier output cannot be recomputed from a later state is
the cryptographic claim that words 0 to 7 of block 0 do not reveal
the key that made it or words 8 to 15, not proved. That the caller's
copies on the stack are gone after the wipe is the compiler's and the
printer's barrier (random/random.h, RANDOM_WIPED), trusted.
-/

set_option warningAsError true

namespace Random.Drbg
open Random.WLang Random.Chacha

def keyN : String := "random_key"
def countN : String := "random_count"
def nonceN : String := "random_nonce"
/-- The request number's low and high words. -/
def loN : String := "random_reqlo"
def hiN : String := "random_reqhi"

/-- The requests between reseeds. -/
def RANDOM_RESEED_REQUESTS : W := 4096
/-- The most bytes of one request, and the most blocks. -/
def RANDOM_REQUEST_MAX : Nat := 256
def RANDOM_REQUEST_BLOCKS : Nat := 4

/-! ## The program -/

/-- Before the take: the nonce's third word. -/
def preS : List S := [.set "q" 2 (.lit 0)]

/-- The take: the first section. -/
def takeS : List S :=
  [.lock] ++ (List.range 8).map (fun i => .set "k" i (.rd keyN i)) ++
  [.set "q" 0 (.rd loN 0), .set "q" 1 (.rd hiN 0),
   .set hiN 0 (.add (.rd hiN 0) (.ge (.rd loN 0) (.lit 0xffffffff))),
   .set loN 0 (.add (.rd loN 0) (.lit 1)),
   .set countN 0 (.add (.rd countN 0) (.lit 1)),
   .set "ret" 0 (.ge (.rd countN 0) (.sym "RANDOM_RESEED_REQUESTS" RANDOM_RESEED_REQUESTS)),
   .unlock]

/-- The rekey block, no lock held. -/
def rekeyS : List S := [.block "k" (.lit 0) "q" "b" false]

/-- One step of the put's test: `hit` stays 1 while word `t` agrees. -/
def hitStep (t : Nat) : S := .set "hit" 0 (.sel (.rd "hit" 0) (.eq (.rd keyN t) (.rd "k" t)) (.lit 0))

/-- The put's test: `hit` is 1 when the key in force is `k`. -/
def hitS : List S :=
  [.lock, .set "hit" 0 (.eq (.rd keyN 0) (.rd "k" 0))] ++ (List.range 7).map (fun i => hitStep (i + 1))

/-- The put's stores: the key replaced when `hit`. -/
def instS : List S :=
  (List.range 8).map (fun i => .set keyN i (.sel (.rd "hit" 0) (.rd "b" i) (.rd keyN i))) ++
  [.unlock]

def putS : List S := hitS ++ instS

/-- After the put, no lock held: the per-request key, the wipes, the
output blocks. -/
def copyS : List S := (List.range 8).map (fun i => .set "p" i (.rd "b" (8 + i)))

def tailS : List S :=
  copyS ++ [.wipe "b" 16, .wipe "k" 8, .loop (.block "p" .ctr nonceN "out" true), .wipe "p" 8]

def frontS : List S := preS ++ takeS ++ rekeyS
def backS : List S := putS ++ tailS

def requestBody : S := sq (frontS ++ backS)

def reseedBody : S :=
  sq ([.lock] ++ (List.range 8).map (fun i => .set keyN i (.xor (.rd keyN i) (.rd "s" i))) ++
      [.set countN 0 (.lit 0), .unlock])

/-- The block the generator's statements mean. -/
abbrev run (s : S) (m : Mem) : Mem := exec blockSpec s 0 m

/-! ## Memory facts -/

theorem set_fun (m : Mem) (a b : String) (i : Nat) (v : W) :
    m.set a i v b = fun k => if b = a ∧ k = i then v else m b k := by
  funext k; exact set_apply m a b i k v

theorem k8 (i : Nat) (hi : i < 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega

/-- The block reads the key's words 0 to 7 and the nonce's 0 to 2
only. -/
theorem blockSpec_congr (k1 k2 : Nat → W) (c : W) (n1 n2 : Nat → W)
    (hk : ∀ i, i < 8 → k1 i = k2 i) (hn : ∀ i, i < 3 → n1 i = n2 i) :
    blockSpec k1 c n1 = blockSpec k2 c n2 := by
  simp only [blockSpec, initState, hk 0 (by omega), hk 1 (by omega), hk 2 (by omega),
    hk 3 (by omega), hk 4 (by omega), hk 5 (by omega), hk 6 (by omega), hk 7 (by omega),
    hn 0 (by omega), hn 1 (by omega), hn 2 (by omega)]

/-- The rekey block's nonce: the request number's two words, then 0. -/
def Q (m : Mem) : Nat → W := fun i => if i = 0 then m loN 0 else if i = 1 then m hiN 0 else 0

/-- The request number as one count. -/
def seqv (m : Mem) : Nat := (m hiN 0).toNat * 2 ^ 32 + (m loN 0).toNat

/-! ## The take -/

/-- The memory after the nonce's third word and the take. -/
abbrev T (m : Mem) : Mem := run (sq (preS ++ takeS)) m

theorem T_k (m : Mem) (i : Nat) (hi : i < 8) : T m "k" i = m keyN i := by
  rcases k8 i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [T, run, preS, takeS, List.range, List.range.loop, sq, exec, E.eval, set_apply,
      keyN, loN, hiN, countN]

theorem T_q (m : Mem) : T m "q" 0 = m loN 0 ∧ T m "q" 1 = m hiN 0 ∧ T m "q" 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [T, run, preS, takeS, List.range, List.range.loop, sq, exec, E.eval, set_apply,
      keyN, loN, hiN, countN]

theorem T_num (m : Mem) :
    T m loN 0 = m loN 0 + 1 ∧
    T m hiN 0 = m hiN 0 + (if (0xffffffff : W) ≤ m loN 0 then 1 else 0) := by
  refine ⟨?_, ?_⟩ <;>
    (simp [T, run, preS, takeS, List.range, List.range.loop, sq, exec, E.eval, set_apply,
      keyN, loN, hiN, countN] <;> rfl)

theorem T_count (m : Mem) :
    T m countN 0 = m countN 0 + 1 ∧
    T m "ret" 0 = (if RANDOM_RESEED_REQUESTS ≤ m countN 0 + 1 then 1 else 0) := by
  refine ⟨?_, ?_⟩ <;>
    (simp [T, run, preS, takeS, List.range, List.range.loop, sq, exec, E.eval, set_apply,
      keyN, loN, hiN, countN] <;> rfl)

/-- The words the take writes. -/
theorem take_writes : ∀ b, b ∈ writes (sq (preS ++ takeS)) →
    b = "q" ∨ b = "k" ∨ b = hiN ∨ b = loN ∨ b = countN ∨ b = "ret" := by
  decide +kernel

theorem T_frame (m : Mem) (a : String) (h1 : a ≠ "q") (h2 : a ≠ "k") (h3 : a ≠ hiN)
    (h4 : a ≠ loN) (h5 : a ≠ countN) (h6 : a ≠ "ret") : T m a = m a :=
  exec_frame blockSpec _ a (fun hw => by
    rcases take_writes a hw with h | h | h | h | h | h <;> contradiction) 0 m

/-- A take advances the request number by one, modulo 2^64. -/
theorem take_number (m : Mem) : seqv (T m) = (seqv m + 1) % 2 ^ 64 := by
  obtain ⟨hl, hh⟩ := T_num m
  unfold seqv; rw [hl, hh]
  have hlo := (m loN 0).toNat_lt
  have hhi := (m hiN 0).toNat_lt
  by_cases hc : (0xffffffff : W) ≤ m loN 0
  · have e : (m loN 0).toNat = 4294967295 := by
      have := UInt32.le_iff_toNat_le.mp hc; simp at this; omega
    simp only [hc, ↓reduceIte, UInt32.toNat_add, UInt32.toNat_one, e, Nat.reducePow] at hhi ⊢
    omega
  · have e : (m loN 0).toNat < 4294967295 := by
      have := mt UInt32.le_iff_toNat_le.mpr hc; simp at this; omega
    simp only [hc, ↓reduceIte, UInt32.toNat_add, UInt32.toNat_one, UInt32.toNat_zero,
      Nat.reducePow] at hhi hlo ⊢
    omega

/-! ## The rekey block -/

/-- The memory after the front: the take and the rekey block. -/
abbrev F (m : Mem) : Mem := run (sq frontS) m

theorem F_eq (m : Mem) : F m = (T m).put "b" 0 (blockSpec (T m "k") 0 (T m "q")) := by
  simp only [F, frontS, run, exec_sq_append]; rfl

theorem F_b (m : Mem) (i : Nat) (hi : i < 16) :
    F m "b" i = (blockSpec (m keyN) 0 (Q m)).getD i 0 := by
  rw [F_eq, put_hit _ _ _ _ _ (by omega) (by rw [blockSpec_length]; omega), Nat.sub_zero]
  obtain ⟨q0, q1, q2⟩ := T_q m
  rw [blockSpec_congr _ (m keyN) _ _ (Q m) (T_k m) (fun i hi => by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> simp [Q, q0, q1, q2])]

theorem F_other (m : Mem) (a : String) (h : a ≠ "b") : F m a = T m a := by
  rw [F_eq, put_other _ _ _ _ _ h]

/-! ## The put -/

theorem set_set (m : Mem) (a : String) (i : Nat) (v w : W) :
    (m.set a i v).set a i w = m.set a i w := by
  funext b k; unfold Mem.set; by_cases hb : b = a <;> by_cases hk : k = i <;> simp [hb, hk]

/-- The test's value after its steps over the words in `L`, from
`acc`. -/
def hitStepF (mm : Mem) (acc : W) (t : Nat) : W :=
  if acc = 0 then 0 else if mm keyN t = mm "k" t then 1 else 0

theorem hit_chain (mm : Mem) (L : List Nat) : ∀ acc : W,
    exec blockSpec (sq (L.map hitStep)) 0 (mm.set "hit" 0 acc) =
      mm.set "hit" 0 (L.foldl (hitStepF mm) acc) := by
  induction L with
  | nil => intro acc; rfl
  | cons t L ih =>
    intro acc
    rw [List.map_cons, exec_sq_cons]
    have e : exec blockSpec (hitStep t) 0 (mm.set "hit" 0 acc) =
        mm.set "hit" 0 (hitStepF mm acc t) := by
      simp only [hitStep, exec, E.eval, set_same]
      rw [set_set]
      simp only [hitStepF, set_other mm "hit" keyN 0 acc (by decide),
        set_other mm "hit" "k" 0 acc (by decide)]
    rw [e]
    exact ih _

theorem hit_eq (mm : Mem) : run (sq hitS) mm = mm.set "hit" 0
    ((List.range 7).foldl (fun acc i => hitStepF mm acc (i + 1))
      (if mm keyN 0 = mm "k" 0 then 1 else 0)) := by
  have e : hitS = [.lock, .set "hit" 0 (.eq (.rd keyN 0) (.rd "k" 0))] ++
      ((List.range 7).map (· + 1)).map hitStep := by
    simp only [hitS, List.map_map]; rfl
  rw [e]; simp only [run]; rw [exec_sq_append]
  have e0 : exec blockSpec (sq [.lock, .set "hit" 0 (.eq (.rd keyN 0) (.rd "k" 0))]) 0 mm =
      mm.set "hit" 0 (if mm keyN 0 = mm "k" 0 then 1 else 0) := by
    simp only [sq, exec, E.eval]; rfl
  rw [e0, hit_chain, List.foldl_map]

/-- The put's test when the key in force is `k`: `hit` is 1. -/
theorem hit_true (mm : Mem) (h : ∀ t, t < 8 → mm keyN t = mm "k" t) :
    run (sq hitS) mm "hit" 0 = 1 := by
  rw [hit_eq, set_same]
  simp [List.range, List.range.loop, hitStepF, h 0 (by omega), h 1 (by omega), h 2 (by omega),
    h 3 (by omega), h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

/-- The put's test when a word differs: `hit` is 0. -/
theorem hit_false (mm : Mem) (h : ¬ ∀ t, t < 8 → mm keyN t = mm "k" t) :
    run (sq hitS) mm "hit" 0 = 0 := by
  have : ∃ t, t < 8 ∧ mm keyN t ≠ mm "k" t :=
    Classical.byContradiction fun hn => h fun t ht =>
      Classical.byContradiction fun he => hn ⟨t, ht, he⟩
  obtain ⟨t, ht, hne⟩ := this
  rw [hit_eq, set_same]
  rcases k8 t ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [List.range, List.range.loop, hitStepF, hne]

theorem hit_writes : ∀ b, b ∈ writes (sq hitS) → b = "hit" := by decide +kernel

theorem hit_frame (mm : Mem) (a : String) (h : a ≠ "hit") : run (sq hitS) mm a = mm a :=
  exec_frame blockSpec _ a (fun hw => h (hit_writes a hw)) 0 mm

theorem inst_key (mm : Mem) (i : Nat) (hi : i < 8) :
    run (sq instS) mm keyN i = if mm "hit" 0 = 0 then mm keyN i else mm "b" i := by
  rcases k8 i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [run, instS, List.range, List.range.loop, sq, exec, E.eval, set_apply, keyN] <;> rfl)

theorem inst_writes : ∀ b, b ∈ writes (sq instS) → b = keyN := by decide +kernel

theorem inst_frame (mm : Mem) (a : String) (h : a ≠ keyN) : run (sq instS) mm a = mm a :=
  exec_frame blockSpec _ a (fun hw => h (inst_writes a hw)) 0 mm

theorem put_split (mm : Mem) : run (sq putS) mm = run (sq instS) (run (sq hitS) mm) := by
  simp only [putS, run, exec_sq_append]

/-- The put when the key in force is the request's `k`: replaced by
`b`'s words 0 to 7. -/
theorem put_key_hit (mm : Mem) (h : ∀ t, t < 8 → mm keyN t = mm "k" t) (i : Nat) (hi : i < 8) :
    run (sq putS) mm keyN i = mm "b" i := by
  rw [put_split, inst_key _ i hi, hit_true mm h, hit_frame mm "b" (by decide)]
  simp

/-- The put when it is not: left as it is. -/
theorem put_key_miss (mm : Mem) (h : ¬ ∀ t, t < 8 → mm keyN t = mm "k" t) (i : Nat)
    (hi : i < 8) : run (sq putS) mm keyN i = mm keyN i := by
  rw [put_split, inst_key _ i hi, hit_false mm h, hit_frame mm keyN (by decide)]
  simp

theorem put_frame (mm : Mem) (a : String) (h1 : a ≠ keyN) (h2 : a ≠ "hit") :
    run (sq putS) mm a = mm a := by
  rw [put_split, inst_frame _ _ h1, hit_frame _ _ h2]

/-! ## The output -/

def tripF : Nat → Mem → Mem := fun j => exec blockSpec (.block "p" .ctr nonceN "out" true) j

theorem trips_out (n : Nat) : ∀ (j0 : Nat) (mm : Mem),
    (∀ a, a ≠ "out" → trips tripF n j0 mm a = mm a) ∧
    (∀ p, p < 16 * j0 → trips tripF n j0 mm "out" p = mm "out" p) ∧
    (∀ t i, t < n → i < 16 → trips tripF n j0 mm "out" (16 * (j0 + t) + i) =
      (blockSpec (mm "p") (j0 + t + 1).toUInt32 (mm nonceN)).getD i 0) := by
  induction n with
  | zero => intro j0 mm; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun t _ ht => absurd ht (by omega)⟩
  | succ n ih =>
    intro j0 mm
    obtain ⟨h1, h2, h3⟩ := ih (j0 + 1) (tripF j0 mm)
    have hk : tripF j0 mm "p" = mm "p" := by simp [tripF, exec, put_other]
    have hn : tripF j0 mm nonceN = mm nonceN := by
      exact put_other mm "out" nonceN (16 * j0) (blockSpec (mm "p") (j0 + 1).toUInt32 (mm nonceN))
        (by decide)
    refine ⟨fun a ha => ?_, fun p hp => ?_, fun t i ht hi => ?_⟩
    · simp only [trips]; rw [h1 a ha]; simp [tripF, exec, put_other, ha]
    · simp only [trips]; rw [h2 p (by omega)]
      simp [tripF, exec, put_apply]; omega
    · simp only [trips]
      rcases Nat.eq_zero_or_pos t with rfl | htp
      · rw [h2 _ (by omega)]
        show (mm.put "out" (16 * j0) (blockSpec (mm "p") (j0 + 1).toUInt32 (mm nonceN))) "out" _ = _
        rw [put_hit _ _ _ _ _ (by omega) (by rw [blockSpec_length]; omega),
          show 16 * (j0 + 0) + i - 16 * j0 = i by omega]
      · have := h3 (t - 1) i (by omega) hi
        rw [show j0 + 1 + (t - 1) = j0 + t by omega, hk, hn] at this
        rw [this]

/-- The copies of the per-request key. -/
theorem copy_p (mm : Mem) (i : Nat) (hi : i < 8) : run (sq copyS) mm "p" i = mm "b" (8 + i) := by
  rcases k8 i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [run, copyS, List.range, List.range.loop, sq, exec, E.eval, set_apply]

theorem copy_writes : ∀ b, b ∈ writes (sq copyS) → b = "p" := by decide +kernel

theorem copy_frame (mm : Mem) (a : String) (h : a ≠ "p") : run (sq copyS) mm a = mm a :=
  exec_frame blockSpec _ a (fun hw => h (copy_writes a hw)) 0 mm

/-- The tail's memory before its loop: the copies made, `b` and `k`
wiped. -/
def tailMid (mm : Mem) : Mem :=
  ((run (sq copyS) mm).put "b" 0 (List.replicate 16 0)).put "k" 0 (List.replicate 8 0)

/-- After the put: `out[16 j + i]` is word `i` of block `j + 1` of the
per-request key, `b`'s words 8 to 15; `b`, `k` and `p` are zero;
nothing else but `out` is written. -/
theorem tail_spec (mm : Mem) :
    (∀ j i, j < (mm "m" 0).toNat → i < 16 →
      run (sq tailS) mm "out" (16 * j + i) =
        (blockSpec (fun t => mm "b" (8 + t)) (j + 1).toUInt32 (mm nonceN)).getD i 0) ∧
    (∀ i, i < 16 → run (sq tailS) mm "b" i = 0) ∧
    (∀ i, i < 8 → run (sq tailS) mm "k" i = 0) ∧
    (∀ i, i < 8 → run (sq tailS) mm "p" i = 0) ∧
    (∀ a, a ≠ "out" → a ≠ "b" → a ≠ "k" → a ≠ "p" → run (sq tailS) mm a = mm a) := by
  have e : run (sq tailS) mm =
      (trips tripF ((tailMid mm) "m" 0).toNat 0 (tailMid mm)).put "p" 0 (List.replicate 8 0) := by
    simp only [tailS, run, exec_sq_append]; rfl
  obtain ⟨h1, -, h3⟩ := trips_out ((tailMid mm) "m" 0).toNat 0 (tailMid mm)
  have hm2 : ∀ a, a ≠ "b" → a ≠ "k" → tailMid mm a = run (sq copyS) mm a := fun a hb hk => by
    simp only [tailMid]; rw [put_other _ _ _ _ _ hk, put_other _ _ _ _ _ hb]
  have hmm : tailMid mm "m" 0 = mm "m" 0 := by
    rw [hm2 "m" (by decide) (by decide)]; exact congrFun (copy_frame mm "m" (by decide)) 0
  refine ⟨fun j i hj hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun a h1' h2' h3' h4' => ?_⟩
  · rw [e, put_other _ _ _ _ _ (by decide)]
    have := h3 j i (by rw [hmm]; exact hj) hi
    rw [Nat.zero_add] at this
    rw [this, hm2 "p" (by decide) (by decide), hm2 nonceN (by decide) (by decide),
      copy_frame mm nonceN (by decide)]
    rw [blockSpec_congr _ (fun t => mm "b" (8 + t)) _ _ (mm nonceN) (fun t ht => copy_p mm t ht)
      (fun _ _ => rfl)]
  · rw [e, put_other _ _ _ _ _ (by decide), h1 "b" (by decide)]
    simp only [tailMid]; rw [put_other _ _ _ _ _ (by decide),
      put_hit _ _ _ _ _ (by omega) (by simp; omega), getD_replicate]
  · rw [e, put_other _ _ _ _ _ (by decide), h1 "k" (by decide)]
    simp only [tailMid]; rw [put_hit _ _ _ _ _ (by omega) (by simp; omega), getD_replicate]
  · rw [e, put_hit _ _ _ _ _ (by omega) (by simp; omega), getD_replicate]
  · rw [e, put_other _ _ _ _ _ h4', h1 a h1', hm2 a h2' h3', copy_frame mm a h4']

/-! ## A request -/

/-- What other CPUs can do between a request's two sections: their
own sections, which write the generator's words and no word of this
request's (its locals and its caller's arrays). -/
def Env (e : Mem → Mem) : Prop :=
  ∀ mm a, a ≠ keyN → a ≠ countN → a ≠ loN → a ≠ hiN → e mm a = mm a

/-- A request with `e` between its sections; `e = id` is the request
alone. -/
def requestRun (e : Mem → Mem) (m : Mem) : Mem := run (sq backS) (e (run (sq frontS) m))

theorem requestRun_id (m : Mem) : requestRun id m = run requestBody m := by
  simp only [requestRun, requestBody, run, exec_sq_append, id]

/-- The per-request key: words 8 to 15 of block 0 of the key in force
at the take, the request number its nonce. -/
def P (m : Mem) : Nat → W := fun t => (blockSpec (m keyN) 0 (Q m)).getD (8 + t) 0

/-- The output blocks' counters are never the key block's. -/
theorem counter_ne (j : Nat) (hj : j < RANDOM_REQUEST_BLOCKS) : (j + 1).toUInt32 ≠ 0 := by
  simp only [RANDOM_REQUEST_BLOCKS] at hj
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- The memory after the put. -/
def putMem (e : Mem → Mem) (m : Mem) : Mem := run (sq putS) (e (F m))

/-- A request of `n` bytes as the glue makes it, `m` the blocks the
bytes need, with any change `e` of the generator's words between its
two sections. The word holding byte `p` is a word of block
`p / 64 + 1` (not 0) of the per-request key `P`; the caller is given
the request number; the take advanced the count; the put replaced the
key in force by block 0's words 0 to 7 if it found the key the
request took, and left what it found otherwise (which is not that
key); the request's copies `k`, `b` and `p` are zero after. -/
theorem request_spec (m : Mem) (e : Mem → Mem) (he : Env e) (n : Nat)
    (hn : n ≤ RANDOM_REQUEST_MAX) (hm : m "m" 0 = ((n + 63) / 64).toUInt32) :
    (∀ p, p < n → requestRun e m "out" (p / 4) =
      (blockSpec (P m) (p / 64 + 1).toUInt32 (m nonceN)).getD (p / 4 % 16) 0 ∧
      p / 64 < RANDOM_REQUEST_BLOCKS ∧ (p / 64 + 1).toUInt32 ≠ 0) ∧
    (requestRun e m "q" 0 = m loN 0 ∧ requestRun e m "q" 1 = m hiN 0 ∧
      requestRun e m "q" 2 = 0) ∧
    seqv (F m) = (seqv m + 1) % 2 ^ 64 ∧ F m countN 0 = m countN 0 + 1 ∧
    ((∀ t, t < 8 → e (F m) keyN t = m keyN t) →
      ∀ i, i < 8 → requestRun e m keyN i = (blockSpec (m keyN) 0 (Q m)).getD i 0) ∧
    ((¬ ∀ t, t < 8 → e (F m) keyN t = m keyN t) →
      ∀ i, i < 8 → requestRun e m keyN i = e (F m) keyN i) ∧
    (∀ i, i < 8 → requestRun e m "k" i = 0) ∧ (∀ i, i < 16 → requestRun e m "b" i = 0) ∧
    (∀ i, i < 8 → requestRun e m "p" i = 0) := by
  have hE : ∀ a, a ≠ keyN → a ≠ countN → a ≠ loN → a ≠ hiN → e (F m) a = F m a :=
    fun a => he (F m) a
  have hmf : requestRun e m = run (sq tailS) (putMem e m) := by
    simp only [requestRun, backS, putMem, run, exec_sq_append]
  obtain ⟨o1, o2, o3, o4, o5⟩ := tail_spec (putMem e m)
  -- the request's own words, through the environment and the put
  have own : ∀ a, a ≠ keyN → a ≠ countN → a ≠ loN → a ≠ hiN → a ≠ "hit" →
      putMem e m a = F m a := fun a h1 h2 h3 h4 h5 => by
    simp only [putMem]; rw [put_frame _ a h1 h5, hE a h1 h2 h3 h4]
  have hk : ∀ t, t < 8 → e (F m) "k" t = m keyN t := fun t ht => by
    rw [hE "k" (by decide) (by decide) (by decide) (by decide), F_other m "k" (by decide),
      T_k m t ht]
  have hF_num : seqv (F m) = seqv (T m) := by
    simp only [seqv]; rw [F_other m loN (by decide), F_other m hiN (by decide)]
  obtain ⟨c1, -⟩ := T_count m
  refine ⟨fun p hp => ?_, ?_, by rw [hF_num, take_number], by rw [F_other m countN (by decide), c1],
    fun hs i hi => ?_, fun hs i hi => ?_, fun i hi => by rw [hmf]; exact o3 i hi,
    fun i hi => by rw [hmf]; exact o2 i hi, fun i hi => by rw [hmf]; exact o4 i hi⟩
  · simp only [RANDOM_REQUEST_MAX] at hn
    have hmM : (putMem e m "m" 0).toNat = (n + 63) / 64 := by
      rw [own "m" (by decide) (by decide) (by decide) (by decide) (by decide),
        F_other m "m" (by decide), T_frame m "m" (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide), hm]
      simp only [Nat.toUInt32, UInt32.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    have hj : p / 64 < (n + 63) / 64 := by omega
    have hq : p / 4 % 16 < 16 := Nat.mod_lt _ (by omega)
    have e16 : p / 4 = 16 * (p / 64) + p / 4 % 16 := by omega
    refine ⟨?_, by simp only [RANDOM_REQUEST_BLOCKS]; omega,
      counter_ne _ (by simp only [RANDOM_REQUEST_BLOCKS]; omega)⟩
    rw [hmf, e16, o1 (p / 64) (p / 4 % 16) (by rw [hmM]; exact hj) hq, ← e16,
      own nonceN (by decide) (by decide) (by decide) (by decide) (by decide),
      F_other m nonceN (by decide), T_frame m nonceN (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)]
    rw [blockSpec_congr (fun t => putMem e m "b" (8 + t)) (P m) _ (m nonceN) (m nonceN)
      (fun t ht => by
        show putMem e m "b" (8 + t) = P m t
        rw [own "b" (by decide) (by decide) (by decide) (by decide) (by decide),
          F_b m (8 + t) (by omega)]
        rfl)
      (fun _ _ => rfl)]
  · rw [hmf, o5 "q" (by decide) (by decide) (by decide) (by decide),
      own "q" (by decide) (by decide) (by decide) (by decide) (by decide),
      F_other m "q" (by decide)]
    exact T_q m
  · rw [hmf, o5 keyN (by decide) (by decide) (by decide) (by decide)]
    have : ∀ t, t < 8 → e (F m) keyN t = e (F m) "k" t := fun t ht => by
      rw [hk t ht]; exact hs t ht
    simp only [putMem]; rw [put_key_hit _ this i hi]
    rw [hE "b" (by decide) (by decide) (by decide) (by decide), F_b m i (by omega)]
  · rw [hmf, o5 keyN (by decide) (by decide) (by decide) (by decide)]
    have : ¬ ∀ t, t < 8 → e (F m) keyN t = e (F m) "k" t := fun h' =>
      hs fun t ht => by rw [← hk t ht]; exact h' t ht
    simp only [putMem]; rw [put_key_miss _ this i hi]

/-! ## The request numbers -/

/-- What the lock orders, on all CPUs together: a take, or anything
that keeps the request number (a put, a reseed, a request's
statements outside its sections: `numbers_kept`). -/
inductive Op where
  | take
  | keep (f : Mem → Mem) (h : ∀ mm, f mm loN 0 = mm loN 0 ∧ f mm hiN 0 = mm hiN 0)

def Op.apply : Op → Mem → Mem
  | .take, mm => T mm
  | .keep f _, mm => f mm

/-- The numbers the takes of a run are given, in order. -/
def given : List Op → Mem → List Nat
  | [], _ => []
  | .take :: os, mm => seqv mm :: given os (T mm)
  | .keep f _ :: os, mm => given os (f mm)

def takes : List Op → Nat
  | [] => 0
  | .take :: os => takes os + 1
  | .keep _ _ :: os => takes os

theorem seqv_lt (mm : Mem) : seqv mm < 2 ^ 64 := by
  have h1 := (mm hiN 0).toNat_lt
  have h2 := (mm loN 0).toNat_lt
  simp only [seqv, Nat.reducePow] at *
  omega

theorem given_eq (os : List Op) : ∀ mm, seqv mm + takes os ≤ 2 ^ 64 →
    given os mm = List.range' (seqv mm) (takes os) := by
  induction os with
  | nil => intro mm _; rfl
  | cons o os ih =>
    intro mm h
    cases o with
    | take =>
      simp only [takes] at h
      have hT : seqv (T mm) + takes os ≤ 2 ^ 64 := by
        by_cases hz : takes os = 0
        · have := seqv_lt (T mm); omega
        · rw [take_number, Nat.mod_eq_of_lt (by omega)]; omega
      simp only [given, takes, List.range']
      rw [ih (T mm) hT]
      by_cases hz : takes os = 0
      · rw [hz]; simp only [List.range']
      · rw [take_number, Nat.mod_eq_of_lt (by omega)]
    | keep f hf =>
      simp only [takes] at h
      have e : seqv (f mm) = seqv mm := by simp only [seqv, (hf mm).1, (hf mm).2]
      simp only [given, takes]
      rw [ih (f mm) (by rw [e]; omega), e]

/-- In any order the lock puts sections in, the takes are given
pairwise distinct request numbers, consecutive from the number in
force at the start, while fewer than 2^64 numbers have been given
(the number is 0 at boot and never reset). -/
theorem numbers_distinct (os : List Op) (mm : Mem) (h : seqv mm + takes os ≤ 2 ^ 64) :
    (given os mm).Nodup := by
  rw [given_eq os mm h]; exact List.nodup_range'

/-- The put, the reseed, and a request's statements outside its
sections keep the request number. -/
theorem numbers_kept :
    loN ∉ writes (sq putS) ∧ hiN ∉ writes (sq putS) ∧
    loN ∉ writes reseedBody ∧ hiN ∉ writes reseedBody ∧
    loN ∉ writes (sq (preS ++ rekeyS ++ tailS)) ∧ hiN ∉ writes (sq (preS ++ rekeyS ++ tailS)) := by
  decide +kernel

/-! ## random_reseed -/

/-- `random_reseed`: the key xored with the seed, the count 0, nothing
else written. -/
theorem reseed_spec (m : Mem) :
    (∀ i, i < 8 → run reseedBody m keyN i = m keyN i ^^^ m "s" i) ∧
    run reseedBody m countN 0 = 0 ∧
    (∀ a, a ≠ keyN → a ≠ countN → run reseedBody m a = m a) := by
  refine ⟨fun i hi => ?_, ?_, fun a h1 h2 => ?_⟩
  · rcases k8 i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [run, reseedBody, List.range, List.range.loop, sq, exec, E.eval, set_apply, keyN, countN]
  · simp [run, reseedBody, List.range, List.range.loop, sq, exec, E.eval, set_apply, keyN, countN]
  · funext i
    simp [run, reseedBody, List.range, List.range.loop, sq, exec, E.eval, set_apply, h1, h2]

/-! ## The lock's sections -/

/-- The sections of a statement list: what lies between each `lock`
and the `unlock` after it, in order; an unclosed one last. -/
def secs : Option (List S) → List S → List (List S)
  | none, [] => []
  | some cur, [] => [cur.reverse]
  | none, .lock :: ss => secs (some []) ss
  | none, _ :: ss => secs none ss
  | some cur, .unlock :: ss => cur.reverse :: secs none ss
  | some cur, s :: ss => secs (some (s :: cur)) ss

/-- The statements outside every section. -/
def outside : Bool → List S → List S
  | _, [] => []
  | _, .lock :: ss => outside true ss
  | _, .unlock :: ss => outside false ss
  | true, _ :: ss => outside true ss
  | false, s :: ss => s :: outside false ss

/-- How many times a statement list takes or releases the lock. -/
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

/-- A store of one word: no block, no loop, no lock. -/
def plain : S → Bool
  | .set .. => true
  | _ => false

/-- The names a statement reads or writes, its block's included. -/
def enames : E → List String
  | .rd a _ => [a]
  | .add e f => enames e ++ enames f
  | .xor e f => enames e ++ enames f
  | .rotl e _ => enames e
  | .ge e f => enames e ++ enames f
  | .eq e f => enames e ++ enames f
  | .sel c e f => enames c ++ enames e ++ enames f
  | .lit _ => []
  | .sym _ _ => []
  | .ctr => []

def names : S → List String
  | .set a _ e => a :: enames e
  | .seq s t => names s ++ names t
  | .rep _ b => names b
  | .loop b => names b
  | .block k c n o _ => k :: n :: o :: enames c
  | .wipe a _ => [a]
  | _ => []

/-- The section bound: the longest section's steps, the put's. -/
def RANDOM_SECTION_MAX : Nat := 16

/-- A request takes the lock twice and releases it twice, nests no
lock, and its two sections, the take and the put, are 14 and 16
steps, each a store of one word: RANDOM_SECTION_MAX is the longer. -/
theorem request_sections :
    locks (flat requestBody) = 4 ∧ (flat requestBody).all (fun s => !deep s) ∧
    (secs none (flat requestBody)).map (fun sec => steps CHACHA_BLOCK_STEPS 0 (sq sec)) = [14, 16] ∧
    (secs none (flat requestBody)).all (fun sec => sec.all plain) ∧
    16 = RANDOM_SECTION_MAX := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

/-- `random_reseed`'s one section is nine steps, stores of one word. -/
theorem reseed_sections :
    locks (flat reseedBody) = 2 ∧ (flat reseedBody).all (fun s => !deep s) ∧
    (secs none (flat reseedBody)).map (fun sec => steps CHACHA_BLOCK_STEPS 0 (sq sec)) = [9] ∧
    (secs none (flat reseedBody)).all (fun sec => sec.all plain) ∧ 9 ≤ RANDOM_SECTION_MAX := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide⟩

/-- No ChaCha20 block is computed under the generator's lock: no
section of either function holds a block. -/
theorem no_block_locked :
    [requestBody, reseedBody].all (fun b =>
      (secs none (flat b)).all (fun sec => sec.all fun s => !(s matches .block ..))) := by
  decide +kernel

/-- The generator's words, its key, its count and its request
number, are named only inside a section, in both functions. -/
theorem words_locked :
    [requestBody, reseedBody].all (fun b =>
      (outside false (flat b)).all (fun s =>
        !(names s).contains keyN && !(names s).contains countN &&
        !(names s).contains loN && !(names s).contains hiN)) := by
  decide +kernel

/-- The block function itself takes no lock and names no word of the
generator: what it reads and writes are its parameters and locals. -/
theorem block_plain :
    (flat blockBody).all (fun s => !hasLock s && !(names s).contains keyN &&
      !(names s).contains countN && !(names s).contains loN && !(names s).contains hiN) := by
  decide +kernel

/-- info: 'Random.Drbg.request_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms request_spec
/-- info: 'Random.Drbg.numbers_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms numbers_distinct
/-- info: 'Random.Drbg.reseed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reseed_spec
/-- info: 'Random.Drbg.request_sections' depends on axioms: [propext] -/
#guard_msgs in #print axioms request_sections
/-- info: 'Random.Drbg.reseed_sections' depends on axioms: [propext] -/
#guard_msgs in #print axioms reseed_sections
/-- info: 'Random.Drbg.no_block_locked' depends on axioms: [propext] -/
#guard_msgs in #print axioms no_block_locked
/-- info: 'Random.Drbg.words_locked' depends on axioms: [propext] -/
#guard_msgs in #print axioms words_locked

end Random.Drbg
