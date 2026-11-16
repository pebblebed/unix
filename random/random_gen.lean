-- Copyright 2026 Pebblebed Management Company, LLC.
import random.drbg

/-! The printer for random/random.c, kept apart from the proof modules
as model/Print.lean's clients keep theirs (HACKING.md, "Build times").
It imports random/drbg.lean, and through it random/chacha.lean, so no
C is printed from a failed proof.

Emitted: `chacha20_block` (random/chacha.lean, `blockBody`) and
`random_request` and `random_reseed` (random/drbg.lean), each the
text of its statement in random/wlang.lean's language, a statement a
line:

* `set a i e` is `a[i] = e;`, or `a = e;` for a scalar (`counter`,
  `random_count`, `random_reqlo`, `random_reqhi`, `ret`, `hit`,
  `m`); a word expression is C's `uint32_t` arithmetic, `rotl e k`
  printed `(e << k) | (e >> (32 - k))` with the two shifts as
  numerals, `ctr` as `j + 1`, `ge e f` as `(e >= f)` and `eq e f`
  as `(e == f)`, parenthesised because the request number's carry
  is a `ge` under a `+` (C's `>=` binds looser than `+`), and
  `sel c e f` as `c ? e : f` (it appears only as a whole right-hand
  side);
* `rep n b` is `for (r = 0; r < n; r++)`, `loop b` is
  `for (j = 0; j < m; j++)`;
* `block` is the call of `chacha20_block`, with `out + 16 * j` when
  strided;
* `lock` and `unlock` are `corelock_acquire(&random_lock)` and
  `corelock_release(&random_lock)`;
* `wipe a n` is `n` stores of zero and `RANDOM_WIPED(a)`, a compiler
  barrier (random/random.h) that keeps the stores from being dropped
  as dead.

That this text means what random/wlang.lean says is trusted, as
model/Print.lean's correspondence is. -/

namespace Random.Gen
open Random.WLang

def scalars : List String := ["counter", "random_count", "random_reqlo", "random_reqhi", "ret", "hit", "m"]

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'

def hex8 (n : Nat) : String :=
  String.ofList ((List.range 8).reverse.map fun i => hexDigit (n / 16 ^ i % 16))

partial def pe : E → String
  | .lit w => if w.toNat < 10 then s!"{w.toNat}" else s!"0x{hex8 w.toNat}u"
  | .sym n _ => n
  | .rd a i => if scalars.contains a then a else s!"{a}[{i}]"
  | .add e f => s!"{pe e} + {pe f}"
  | .xor e f => s!"{pe e} ^ {pe f}"
  | .rotl e k => s!"({pe e} << {k}) | ({pe e} >> {32 - k})"
  | .ctr => "(j + 1)"
  | .ge e f => s!"({pe e} >= {pe f})"
  | .eq e f => s!"({pe e} == {pe f})"
  | .sel c e f => s!"{pe c} ? {pe e} : {pe f}"

def lhs (a : String) (i : Nat) : String := if scalars.contains a then a else s!"{a}[{i}]"

def pad (n : Nat) : String := String.ofList (List.replicate (4 * n) ' ')

partial def ps (ind : Nat) : S → String
  | .skip => ""
  | .set a i e => s!"{pad ind}{lhs a i} = {pe e};\n"
  | .seq s t => ps ind s ++ ps ind t
  | .rep n b => s!"{pad ind}for (r = 0; r < {n}; r++) \{\n" ++ ps (ind + 1) b ++ s!"{pad ind}}\n"
  | .loop b => s!"{pad ind}for (j = 0; j < m; j++) \{\n" ++ ps (ind + 1) b ++ s!"{pad ind}}\n"
  | .block k c n o st =>
      s!"{pad ind}chacha20_block({k}, {pe c}, {n}, {o}{if st then " + 16 * j" else ""});\n"
  | .lock => s!"{pad ind}corelock_acquire(&random_lock);\n"
  | .unlock => s!"{pad ind}corelock_release(&random_lock);\n"
  | .wipe a n =>
      String.join ((List.range n).map fun i => s!"{pad ind}{a}[{i}] = 0;\n") ++
        s!"{pad ind}RANDOM_WIPED({a});\n"

structure Fn where
  sig : String
  locals : List String
  body : S
  ret : Option String := none

def pf (f : Fn) : String :=
  f.sig ++ "\n{\n" ++ String.join (f.locals.map fun l => s!"    {l};\n") ++ ps 1 f.body ++
    (match f.ret with | some r => s!"    return {r};\n" | none => "") ++ "}\n"

def fns : List Fn :=
  [{ sig := "void chacha20_block(const uint32_t key[8], uint32_t counter, const uint32_t nonce[3], uint32_t out[16])",
     locals := ["uint32_t x[16]", "uint32_t y[16]", "uint32_t r"], body := Chacha.blockBody },
   { sig := "uint32_t random_request(uint32_t *out, uint32_t m, uint32_t q[3])",
     locals := ["uint32_t k[8]", "uint32_t b[16]", "uint32_t p[8]", "uint32_t hit", "uint32_t ret",
       "uint32_t j"],
     body := Drbg.requestBody, ret := some "ret" },
   { sig := "void random_reseed(const uint32_t s[8])", locals := [], body := Drbg.reseedBody }]

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from random/chacha.lean and random/drbg.lean by `lake
 * build random_gen`. Do not edit. chacha20_block is RFC 8439's block
 * function (`blockBody_spec`); random_request and random_reseed are
 * the generator under fast key erasure (`request_spec`,
 * `numbers_distinct`, `reseed_spec`; the lock's sections,
 * `request_sections`, `reseed_sections`, `no_block_locked`). The
 * glue that makes a request and seeds the key is
 * random/random_glue.c (trusted).
 */
#include <stdint.h>
#include \"random/random.h\"
#include \"concurrency/corelock.h\"

/* The generator's lock (class random, concurrency/LOCKORDER) and the
 * words it guards: the key, the count of requests since the last
 * reseed, and the request number (64 bits, low word and high word),
 * which is never reset. The nonce of the output blocks is zero and
 * never written. */
struct corelock random_lock = CORELOCK_INIT;
static uint32_t random_key[8];
static uint32_t random_count;
static uint32_t random_reqlo;
static uint32_t random_reqhi;
static const uint32_t random_nonce[3] = { 0, 0, 0 };
"

/-- The header's numbers are the proofs'. -/
def asserts : String :=
  s!"\n_Static_assert(RANDOM_RESEED_REQUESTS == {Drbg.RANDOM_RESEED_REQUESTS.toNat}u, \"random/drbg.lean\");\n" ++
  s!"_Static_assert(RANDOM_REQUEST_MAX == {Drbg.RANDOM_REQUEST_MAX}, \"random/drbg.lean\");\n" ++
  s!"_Static_assert(RANDOM_REQUEST_BLOCKS == {Drbg.RANDOM_REQUEST_BLOCKS}, \"random/drbg.lean\");\n"

def emit : String := header ++ asserts ++ String.join (fns.map fun f => "\n" ++ pf f)

end Random.Gen

def main : IO Unit := IO.print Random.Gen.emit
