-- Copyright 2026 Pebblebed Management Company, LLC.

/-!
# random/wlang.lean

A small language of 32-bit words for the random generator
(random/INVARIANTS.md): ChaCha20's block function and the generator's
three functions are written in it (random/chacha.lean,
random/drbg.lean), proved against its semantics here, and printed to
random/random.c by random/random_gen.lean.

Why not model/Lang.lean: its values are natural numbers and its
expressions have `+`, `*`, `%` and `-` and no bitwise operation, and
ChaCha20 is additions modulo 2^32, exclusive ors and rotations of
32-bit words. Here a value is a `UInt32`, Lean's word, whose `+`,
`^^^`, `<<<`, `>>>` and `|||` are C's `+`, `^`, `<<`, `>>` and `|`
on `uint32_t` (the addition wraps modulo 2^32 in both; a shift is
by 1 to 31 here, defined in both); `ge` and `eq` are C's `>=` and
`==`, 1 or 0, and `sel` is C's `c ? e : f`. The one 64-bit quantity,
the request number, is two words with the carry written out
(random/drbg.lean).

Memory is a map from an array's name and an index to a word
(`Mem`). A scalar is an array of one, index 0. The printer knows
which names are the function's parameters, its locals and the
file's static words; the semantics does not need to: a name is a
place.

Statements (`S`):

* `set a i e`: `a[i] = e;`
* `seq s t`, `skip`
* `rep n b`: `for (r = 0; r < n; r++) b` with `b` not reading `r`
* `loop m b`: `for (j = 0; j < m; j++) b`, `m` the scalar named
  `m`, `b` reading `j` through `E.ctr` (`j + 1`) and `block`'s stride
* `block k c n o st`: `chacha20_block(k, c, n, o)`, or
  `o + 16 * j` with `st`; its meaning is the specification's block
  (`blockSpec`, random/chacha.lean proves the emitted function's body
  is that function)
* `lock`, `unlock`: the generator's core lock, taken and released
  (concurrency/corelock.c); no effect on this memory, which is the
  generator's words and the caller's
* `wipe a n`: `a[0..n)` set to zero, then a compiler barrier on `a`
  (the barrier is the printer's; here the words are zero)

What a step is (`steps`): one `set` or `wipe` word is one step, a
loop's test one step a trip and one at the exit, a block the block
function's own steps. That is the unit of the section bound
(random/drbg.lean, `RANDOM_SECTION_MAX`).
-/

set_option warningAsError true

namespace Random.WLang

abbrev W := UInt32

/-- `rotl x k`: x rotated left by k bits, `(x << k) | (x >> (32 - k))`
in C, defined for `0 < k < 32`. -/
def rotl (x : W) (k : Nat) : W := (x <<< k.toUInt32) ||| (x >>> (32 - k).toUInt32)

/-- Memory: an array's name and an index to a word. -/
abbrev Mem := String → Nat → W

/-- One word stored. -/
def Mem.set (m : Mem) (a : String) (i : Nat) (v : W) : Mem :=
  fun b k => if b = a then (if k = i then v else m b k) else m b k

/-- A block of sixteen words stored at `a[off..off + 16)`. -/
def Mem.put (m : Mem) (a : String) (off : Nat) (ws : List W) : Mem :=
  fun b k => if b = a then (if off ≤ k ∧ k < off + ws.length then ws.getD (k - off) 0 else m b k)
    else m b k

inductive E where
  | lit (w : W)
  /-- A named constant: its name in the C, its value here. -/
  | sym (n : String) (w : W)
  | rd (a : String) (i : Nat)
  | add (e f : E)
  | xor (e f : E)
  | rotl (e : E) (k : Nat)
  /-- `j + 1`, the counter of a `loop`'s trip. -/
  | ctr
  /-- `e >= f`, 1 or 0. -/
  | ge (e f : E)
  /-- `e == f`, 1 or 0. -/
  | eq (e f : E)
  /-- `c ? e : f`: `e` when `c` is not 0. -/
  | sel (c e f : E)
  deriving Repr, DecidableEq, Inhabited

def E.eval (m : Mem) (j : Nat) : E → W
  | .lit w => w
  | .sym _ w => w
  | .rd a i => m a i
  | .add e f => e.eval m j + f.eval m j
  | .xor e f => e.eval m j ^^^ f.eval m j
  | .rotl e k => WLang.rotl (e.eval m j) k
  | .ctr => (j + 1).toUInt32
  | .ge e f => if f.eval m j ≤ e.eval m j then 1 else 0
  | .eq e f => if e.eval m j = f.eval m j then 1 else 0
  | .sel c e f => if c.eval m j = 0 then f.eval m j else e.eval m j

inductive S where
  | skip
  | set (a : String) (i : Nat) (e : E)
  | seq (s t : S)
  | rep (n : Nat) (b : S)
  | loop (b : S)
  | block (key : String) (c : E) (nonce out : String) (strided : Bool)
  | lock
  | unlock
  | wipe (a : String) (n : Nat)
  deriving Repr, Inhabited

/-- A list of statements in order. -/
def sq : List S → S
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (sq ss)

/-- `m` trips of `f` from trip `j`. -/
def trips (f : Nat → Mem → Mem) : Nat → Nat → Mem → Mem
  | 0, _, mm => mm
  | n + 1, j, mm => trips f n (j + 1) (f j mm)

/-- The meaning of a statement, given the meaning of a block. The
loop's count is the scalar `m`. -/
def exec (blk : (Nat → W) → W → (Nat → W) → List W) : S → Nat → Mem → Mem
  | .skip, _, mm => mm
  | .set a i e, j, mm => mm.set a i (e.eval mm j)
  | .seq s t, j, mm => exec blk t j (exec blk s j mm)
  | .rep n b, j, mm => Nat.repeat (exec blk b j) n mm
  | .loop b, _, mm => trips (fun j => exec blk b j) (mm "m" 0).toNat 0 mm
  | .block k c n o st, j, mm =>
      mm.put o (if st then 16 * j else 0) (blk (mm k) (c.eval mm j) (mm n))
  | .lock, _, mm => mm
  | .unlock, _, mm => mm
  | .wipe a n, _, mm => mm.put a 0 (List.replicate n 0)

/-- Steps, as the module docstring counts them; a `loop` by its
largest count `M`, a block by `bs`. -/
def steps (bs M : Nat) : S → Nat
  | .skip => 0
  | .set .. => 1
  | .seq s t => steps bs M s + steps bs M t
  | .rep n b => n * (steps bs M b + 1) + 1
  | .loop b => M * (steps bs M b + 1) + 1
  | .block .. => bs
  | .lock => 0
  | .unlock => 0
  | .wipe _ n => n

/-- The statements in order, `seq` flattened. -/
def flat : S → List S
  | .skip => []
  | .seq s t => flat s ++ flat t
  | s => [s]

/-! ## Facts of the memory -/

@[simp] theorem set_same (m : Mem) (a : String) (i : Nat) (v : W) : m.set a i v a i = v := by
  simp [Mem.set]

theorem set_apply (m : Mem) (a b : String) (i k : Nat) (v : W) :
    m.set a i v b k = if b = a ∧ k = i then v else m b k := by
  unfold Mem.set; by_cases h : b = a <;> simp [h]

theorem set_other (m : Mem) (a b : String) (i : Nat) (v : W) (h : b ≠ a) : m.set a i v b = m b := by
  funext k; simp [Mem.set, h]

theorem put_other (m : Mem) (a b : String) (off : Nat) (ws : List W) (h : b ≠ a) :
    m.put a off ws b = m b := by
  funext k; simp [Mem.put, h]

theorem put_apply (m : Mem) (a b : String) (off k : Nat) (ws : List W) :
    m.put a off ws b k = if b = a ∧ off ≤ k ∧ k < off + ws.length then ws.getD (k - off) 0 else m b k := by
  unfold Mem.put; by_cases h : b = a <;> simp [h]

theorem put_hit (m : Mem) (a : String) (off k : Nat) (ws : List W) (h1 : off ≤ k)
    (h2 : k < off + ws.length) : m.put a off ws a k = ws.getD (k - off) 0 := by
  simp [Mem.put, h1, h2]

theorem put_lo (m : Mem) (a : String) (off k : Nat) (ws : List W) (h : k < off) :
    m.put a off ws a k = m a k := by
  simp [Mem.put, show ¬ off ≤ k by omega]

theorem getD_replicate (n i : Nat) : (List.replicate n (0 : W)).getD i 0 = 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem exec_seq (blk) (s t : S) (j : Nat) (mm : Mem) :
    exec blk (.seq s t) j mm = exec blk t j (exec blk s j mm) := rfl

theorem exec_sq_cons (blk) (s : S) (ss : List S) (j : Nat) (mm : Mem) :
    exec blk (sq (s :: ss)) j mm = exec blk (sq ss) j (exec blk s j mm) := by
  cases ss with
  | nil => rfl
  | cons _ _ => rfl

theorem exec_sq_append (blk) (a b : List S) (j : Nat) (mm : Mem) :
    exec blk (sq (a ++ b)) j mm = exec blk (sq b) j (exec blk (sq a) j mm) := by
  induction a generalizing mm with
  | nil => rfl
  | cons s ss ih => rw [List.cons_append, exec_sq_cons, exec_sq_cons, ih]

/-- A word of a state replaced. -/
def upd (s : Nat → W) (i : Nat) (v : W) : Nat → W := fun k => if k = i then v else s k

/-- Array `a` replaced whole. -/
def Mem.withA (m : Mem) (a : String) (s : Nat → W) : Mem := fun b k => if b = a then s k else m b k

theorem withA_self (m : Mem) (a : String) : m.withA a (m a) = m := by
  funext b k; unfold Mem.withA; by_cases h : b = a <;> simp [h]

theorem set_withA (m : Mem) (a : String) (s : Nat → W) (i : Nat) (v : W) :
    (m.withA a s).set a i v = m.withA a (upd s i v) := by
  funext b k; unfold Mem.withA Mem.set upd; by_cases h : b = a <;> simp [h]

@[simp] theorem withA_get (m : Mem) (a : String) (s : Nat → W) : m.withA a s a = s := by
  funext k; simp [Mem.withA]

end Random.WLang
