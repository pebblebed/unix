-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_move
import concurrency.lendlock_wake
import concurrency.lendlock_trace
import concurrency.lendlock_lends
import concurrency.lendlock_exact
import concurrency.lendlock_bound

/-!
# The lending lock: every layer of the listing in one module

Nothing is proved here. This module imports the two sides of the
listing's proofs together: lendlock_move, _wake and _trace (through
turnstile2_fifo.lean) beside lendlock_lends and _exact (through
turnstile2_tso.lean, by lendlock_tso, _level and _whole), and
lendlock_bound, which stands on both (PLAN.md, G8m). Until
2026-11-16 the two roots each declared a
`Concurrency.Turnstile2.lts_keep` and no module could import both
(PLAN.md, G8g and G8h); turnstile2_fifo.lean's is `lts_keep_level`
now. The build compiles this module so that a second clash of names
between the two sides stops the build at this file, not at the first
proof that wants both.
-/
