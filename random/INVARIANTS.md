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
  drbg.lean        the generator's three functions and their
                   theorems
  random_gen.lean  the printer: random.c
  random.c         emitted; random.h its header
  random_glue.c    trusted: the source chosen at boot, the seed, a
                   request as the emitted functions make it, the
                   byte copy out


Definitions
-----------

Block: chacha20_block(key, counter, nonce): sixteen 32-bit words,
RFC 8439 section 2.3; the nonce here is always zero.

Key in force: the eight words random_key holds; replaced by every
request and mixed by every reseed, under random_lock.

Request: one call of random_bytes(buf, n), n at most
RANDOM_REQUEST_MAX = 256 (the dispatcher's chunk, SYS_WRITE_MAX):
random_take, under the lock: the key in force copied to the caller,
the key replaced by words 0 to 7 of its block 0, the count of
requests advanced; then, outside the lock, random_blocks: blocks 1
to m of the copied key, m = (n + 63) / 64 at most
RANDOM_REQUEST_BLOCKS = 4; the first n bytes of them, each word
little-endian (RFC 8439's serialization); the copies wiped.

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

A request is given blocks of the key in force and never the key's
block. For a request of n bytes, every word holding one of the n
bytes is a word of block p / 64 + 1 of the key in force at its
random_take (byte p), a counter from 1 to 4; the key after the
request is words 0 to 7 of block 0 of that key; the caller's copies
of the key and of block 0 are zero after (random/drbg.lean,
request_spec, from take_spec and blocks_spec). So no output block is
ever the block a key is made from, and the stored state after a
request is block 0's words and the count, nothing of the output's
(fast key erasure, as data flow).

The lock's sections are bounded. random_take holds random_lock for
RANDOM_SECTION_MAX = 1069 steps of random/wlang.lean (eight copies,
CHACHA_BLOCK_STEPS = 1051 for the block, eight copies, the count and
the result: take_section); random_reseed for 9 (reseed_section);
random_blocks takes no lock (blocks_unlocked). No section loops on a
count it does not fix or takes another lock. The generator's key and
count are named only inside the sections, in all three functions
(words_locked); the block function names neither (block_plain).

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
mutual exclusion and words_locked) is argued, not a theorem of one
model: random/wlang.lean has no CPUs.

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
