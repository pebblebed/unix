-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock2
import concurrency.adaptive_gate2
import concurrency.gatelock2_inv
import concurrency.gatelock2_data
import concurrency.gatelock2_step
import concurrency.gatelock2_gate
import concurrency.gatelock2_view
import concurrency.gatelock2_view_step
import concurrency.gatelock2_scan
import concurrency.gatelock2_lists
import concurrency.gatelock2_flag
import concurrency.gatelock2_sleep
import concurrency.gatelock2_fifo
import concurrency.gatelock2_wake
import concurrency.gatelock2_hold
import concurrency.gatelock2_ws
import concurrency.gatelock2_handed
import concurrency.gatelock2_cand
import concurrency.gatelock2_order
import concurrency.gatelock2_cover
import concurrency.gatelock2_none
import concurrency.gatelock2_count
import concurrency.gatelock2_busy
import concurrency.gatelock2_level
import concurrency.gatelock2_whole
import concurrency.gatelock2_rank
import concurrency.gatelock2_bound
import concurrency.gatelock2_progress
import concurrency.gatelock2_passed
import concurrency.gatelock2_bounded
import concurrency.gatelock2_lost
import concurrency.gatelock2_waive
import concurrency.gatelock2_wacq
import concurrency.gatelock2_lends

/-!
# concurrency/gatelock2_all.lean

Every file of the gate-word lock's twin family (Linear PEB-1144),
imported together, and nothing else. ITS ONE PURPOSE: two files of
the family that declare the same name fail to build here. Without it
such a clash shows only when a later file first imports both
(concurrency/gatelock2_progress.lean and concurrency/gatelock2_ws.lean
each defined `GoodOp`, `NoNest` and `wants`, and the gate passed).
A new file of the family is added to this list in the commit that
lands it.
-/
