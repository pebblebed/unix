Random invariants.

The kernel's random generator: the bytes getrandom gives. ChaCha20
(RFC 8439) under fast key erasure, keyed from the CPU's RDSEED.
A directory of its own because it is a kernel service with a lock
and state of its own, used by the system call layer, not a routine
of lib/; and because its language (random/wlang.lean: 32-bit
words, exclusive or and rotation) is not model/Lang.lean's.

  wlang.lean       the language, its semantics, the frame lemma
  chacha.lean      RFC 8439's block function as the RFC defines it,
                   its test vectors by evaluation, and the program
                   chacha20_block is printed from, proved to compute
                   it (blockBody_spec)
  drbg.lean        the generator's two functions and their
                   theorems
  random_gen.lean  the printer: random.c
  random.c         emitted; random.h its header
  random_glue.c    trusted: the source chosen at boot, the seed, a
                   request as the emitted function makes it, the
                   byte copy out
  random_smp.c     a host program: random.c run by many threads at
                   once, on a stand-in of the core lock
                   (smp/concurrency/corelock.h); `make -C random
                   smp`


Definitions
-----------

Block: chacha20_block(key, counter, nonce): sixteen 32-bit words,
RFC 8439 section 2.3; the nonce here is always zero.

Key in force: the eight words random_key holds; replaced by a
request's put and mixed by every reseed, under random_lock.

Request number: a 64-bit count in two words (random_reqlo,
random_reqhi), advanced by every take, never reset.

Request: one call of random_bytes(buf, n), n at most
RANDOM_REQUEST_MAX = 256 (the dispatcher's chunk, SYS_WRITE_MAX),
which is one random_request of m = (n + 63) / 64 blocks, at most
RANDOM_REQUEST_BLOCKS = 4. The take, under the lock: the key in force
copied, the request number copied (the request's nonce q, its third
word 0) and advanced, the count of requests advanced. The rekey
block, no lock held: block 0 of the copied key with nonce q. The put,
under the lock: if the key in force is still the copied key, it is
replaced by words 0 to 7 of the rekey block; if not (another
request's put or a reseed came between), it is left. Then, no lock
held: the per-request key, words 8 to 15 of the rekey block; blocks
1 to m of it (nonce zero); the first n bytes of them, each word
little-endian (RFC 8439's serialization); every copy of a key and of
the rekey block wiped. The words of the output are copied to the
thread's chunk buffer and the request returns; the copy to the user,
which may fault, is after (syscall/ucopy.c, copy_out_random).

Reseed: eight words of the source xored into the key in force, the
count set to 0: at boot (random_init), and after a request that
brought the count to RANDOM_RESEED_REQUESTS = 4096.

Source: chosen once at boot (random_init, on the boot CPU before
smp_start): RDSEED when CPUID reports it and it answers; else RDRAND
when CPUID reports it and it answers; else the time stamp counter,
with the boot line "random: WARNING: no RDSEED or RDRAND answered;
getrandom is seeded from the time stamp counter and is not fit for
keys". A reseed asks the chosen source again, RDSEED falling back to
RDRAND where the CPU has it; a source that gives nothing at a reseed
leaves the key as it was and restarts the count. Under the gate's
QEMU (-cpu max, both kernels) the source is RDSEED.

Lock: random_lock, a core lock, class random (concurrency/LOCKORDER,
devices 2), a leaf: nothing is taken under it.


Relies
------

concurrency/INVARIANTS.md, "Core lock": mutual exclusion of
random_lock, preemption off from acquire to release.

arch/x86_64/INVARIANTS.md, hal/rdseed.c: RDSEED's and RDRAND's
carry flag means a valid word, and the word is unpredictable to
user programs; CPUID's bits say whether the instructions exist.

arch/x86_64/INVARIANTS.md, random/random_glue.c and RANDOM_WIPED:
the glue's request and boot as described here; the compiler keeps
the wipes' stores.

The printer: that random/random_gen.lean's text means what
random/wlang.lean says (as model/Print.lean is trusted for
model/Lang.lean), and that C's uint32_t arithmetic is the model's
UInt32: addition modulo 2^32, exclusive or, shifts by 1 to 31.


Guarantees
----------

The block is RFC 8439's. chacha20_block's body leaves in out[0..16)
the words of the RFC's block function of the key, counter and nonce
it was given (random/chacha.lean, blockBody_spec), and writes nothing
else of its caller's (blockBody_frame). The definition it is proved
against is checked by evaluation against the RFC's vectors of 2.1.1,
2.2.1, 2.3.2 and A.1 (#1 and #2); the emitted C is checked against
2.3.2 at every boot (random_init panics on a difference).

A request is given blocks of its own key and never a key's block.
For a request of n bytes, with whatever other CPUs' sections do
between its take and its put (they write the generator's words and
nothing of the request's), every word holding one of the n bytes is
a word of block p / 64 + 1 (byte p, a counter from 1 to 4) of the
per-request key, words 8 to 15 of block 0 of the key in force at the
take with the request number as its nonce; after the put the key in
force is words 0 to 7 of that block if the put found the key the
request took, and otherwise what it found, which is not that key;
the request's copies of the keys and of block 0 are zero when it
returns, on its one path (random/drbg.lean, request_spec). So no
output block is ever the block a key is made from, no output word is
ever stored as a key, and by the time a request's output exists the
key it descends from has been replaced in the store, by its own put
(with words 0 to 7 of its rekey block) or by an earlier put or
reseed (fast key erasure, as data flow; while a request is between
its take and its put the key it took may still be in force, and
another request may take it).

No two requests share a key. Each take is given the request number
and advances it by one modulo 2^64, and nothing else writes it
(take_number, numbers_kept), so in any order the lock serves
sections in, the numbers given are pairwise distinct while there are
at most 2^64 takes (numbers_distinct). A request's rekey block is of
the key in force at its take and its number, a pair no other
request's is. That the blocks of two such pairs differ, and that one
reveals nothing of another, is ChaCha20's (a pseudo-random function
of key and nonce), not a theorem. On the host, random_smp.c runs the
emitted random.c on many threads at once and counts the request
numbers shared, which must be zero, and the requests that had
another's section between their take and put, which must not be.

The lock's sections are bounded, and no block is computed under the
lock. A request holds random_lock twice, for 14 and 16 steps of
random/wlang.lean (the take: eight copies, the number's two copies
and its two-word advance, the count and the result; the put: the
eight comparisons and the eight selects), random_reseed once, for 9;
every statement inside a section is one word's store
(request_sections, reseed_sections, no_block_locked):
RANDOM_SECTION_MAX = 16. It was 1069 until 2026-11-16, when the take
computed block 0 under the lock (PLAN.md, r1). No section loops or
takes another lock. The generator's key, count and request number
are named only inside the sections, in both functions
(words_locked); the block function names none of them
(block_plain).

Not guaranteed, and not provable here: that the bytes are
unpredictable. That rests on ChaCha20 being a pseudo-random function
of its key, and on RDSEED's (or RDRAND's) words being unpredictable
to user programs, the trusted line of arch/x86_64/INVARIANTS.md. With
the time stamp counter as the source, the bytes are predictable from
the boot time, and the boot line says so. That an earlier output
cannot be recomputed from a later state is the claim that block 0
does not reveal the key that made it: cryptography's, not proved.
That the composition under the lock is the sequential function the
theorems are of (each section run as one, by the core lock's
mutual exclusion and words_locked, and what runs between a request's
sections an Env) is argued, not a theorem of one model:
random/wlang.lean has no CPUs.

getrandom over it (syscall/ABI.md): flags checked first (EINVAL for
any but the combinations of GRND_NONBLOCK, GRND_RANDOM and
GRND_INSECURE the reference kernel takes, its upper 32 bits ignored),
then the range (EFAULT), then the bytes in chunks of SYS_WRITE_MAX,
each one request. The generator is seeded before any user program
runs, so no flag waits and none is EAGAIN: the reference kernel's
answer once its pool is ready. With the time stamp counter as the
source the same answers are given and the boot line is the warning
(syscall/ABI.md says why: the dispatcher's arm reads no kernel
state).
