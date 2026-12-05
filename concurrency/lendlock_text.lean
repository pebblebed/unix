-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Call
import concurrency.adaptive
import concurrency.lendlock
import concurrency.lendlock2_apart

/-!
# concurrency/lendlock_text.lean

The lending models' acquire and release print the C that
concurrency/adaptive.lean's did (adaptive.c, emitted until the
lending switch of PEB-1099; that lock is a model since and
lendlock2.lean's is the kernel's): `acquire_text` and
`release_text` of concurrency/lendlock.lean and of
concurrency/lendlock2.lean, each in its module's namespace as it
was, and the same of lendlock2's bodies renamed apart
(concurrency/lendlock2_apart.lean), which are what enters the
adaptive lock's contract.

Cut out of the two models (Linear PEB-1098, stage one; PEB-1125's
piece 6). These equations were all that either model read of
concurrency/adaptive.lean, the adaptive lock's real bodies, and for
them every module of both families was on tools/sealcheck.allow.
With the equations here the models import the lock's parts they are
built from (the core lock, the lending record) and nothing of the
present acquire and release: lendlock2 and its family, and the leaf
that puts its bodies behind the contract
(concurrency/adaptive_lending.lean), are off the list, and a change
of the present bodies does not build them again. It is also what
the switch needs: when adaptive.lean's `acquire` is the lending
body, lendlock2.lean cannot import adaptive.lean.
-/

set_option warningAsError true

namespace Concurrency.LendLock
open Model

/-- The lock here is the lock adaptive.c was printed from, but for
what its calls stand for: adaptive.lean's `acquire` and `release`
and this module's differ only inside the bodies of calls (the
chain's function, and the block and the wake, abstract there and
real here), so the two print the same C. -/
theorem acquire_text : textOf acquire = textOf Concurrency.Adaptive.acquire := by
  simp [textOf, acquire, acquireWith, Concurrency.Adaptive.acquire, chainOf, chainAcquire,
    chainRelease, Concurrency.Adaptive.chainOf, Concurrency.Adaptive.chainAcquire,
    Concurrency.Adaptive.chainRelease, ownerOf, stateOf, curOf, waitersOf,
    Concurrency.Adaptive.ownerOf, Concurrency.Adaptive.stateOf, Concurrency.Adaptive.curOf,
    Concurrency.Adaptive.waitersOf, cNONE, cRUNNING, Concurrency.Adaptive.cNONE,
    Concurrency.Adaptive.cRUNNING, RUNNING, Concurrency.Adaptive.RUNNING]
  decide

theorem release_text : textOf release = textOf Concurrency.Adaptive.release := by
  simp [textOf, release, releaseWith, Concurrency.Adaptive.release, chainOf, chainAcquire,
    chainRelease, Concurrency.Adaptive.chainOf, Concurrency.Adaptive.chainAcquire,
    Concurrency.Adaptive.chainRelease, ownerOf, waitersOf, Concurrency.Adaptive.ownerOf,
    Concurrency.Adaptive.waitersOf, cNONE, Concurrency.Adaptive.cNONE]
  decide

end Concurrency.LendLock

namespace Concurrency.LendLock2
open Model

/-- The lock here is the lock adaptive.c was printed from, but for
what its calls stand for: adaptive.lean's `acquire` and `release`
and this module's differ only inside the bodies of calls (the
chain's function, which here counts and names the chain in the
thread's record, and the block and the wake, abstract there and
real here), so the two print the same C. -/
theorem acquire_text : textOf acquire = textOf Concurrency.Adaptive.acquire := by
  simp [textOf, acquire, acquireWith, Concurrency.Adaptive.acquire, chainEnrol, chainAcquire,
    chainRelease, Concurrency.Adaptive.chainOf, Concurrency.Adaptive.chainAcquire,
    Concurrency.Adaptive.chainRelease, ownerOf, stateOf, curOf, waitersOf,
    Concurrency.Adaptive.ownerOf, Concurrency.Adaptive.stateOf, Concurrency.Adaptive.curOf,
    Concurrency.Adaptive.waitersOf, cNONE, cRUNNING, Concurrency.Adaptive.cNONE,
    Concurrency.Adaptive.cRUNNING, RUNNING, Concurrency.Adaptive.RUNNING]
  decide

theorem release_text : textOf release = textOf Concurrency.Adaptive.release := by
  simp [textOf, release, releaseWith, Concurrency.Adaptive.release, chainEnrol, chainAcquire,
    chainRelease, Concurrency.Adaptive.chainOf, Concurrency.Adaptive.chainAcquire,
    Concurrency.Adaptive.chainRelease, ownerOf, waitersOf, Concurrency.Adaptive.ownerOf,
    Concurrency.Adaptive.waitersOf, cNONE, Concurrency.Adaptive.cNONE]
  decide

/-- The bodies renamed apart print the same C again: the renaming
touches no local the lock's own text declares (`me`, `self`, `old`,
`st`, `b`, `w`, `more` are shared or the present private ones) and
no call's text. -/
theorem Apart.acquire_text : textOf Apart.acquire = textOf Concurrency.Adaptive.acquire := by
  decide +kernel

theorem Apart.release_text : textOf Apart.release = textOf Concurrency.Adaptive.release := by
  decide +kernel

end Concurrency.LendLock2
