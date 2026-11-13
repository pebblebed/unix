-- Copyright 2026 Pebblebed Management Company, LLC.
import devices.tty.tty_rw_wait
import model.Progress

/-!
# devices/tty/tty_rw_reach.lean

A reader of tty_rw.lean's program does come to wait. Proof only.

devices/tty/tty_rw_wait.lean's `no_lost_wakeup` is about a reader in
its wait (`RWait.waitPh`); until this module that such a reader exists
in a state the test reaches was the simulator's count
(devices/tty/tty_rw_sim.lean), not a theorem. From zeroed memory the
terminal is raw with VMIN and VTIME 0, where every read is answered at
once, so the run has to change the settings first. Here it is, on two
CPUs, as a schedule (concurrency/adaptive_progress.lean's
`block_reached` is the shape):

* `setCanon`: CPU 1 calls tty_ioctl with TCSETS and settings whose
  ICANON word is 1 and every other word 0: proc's check passes, the
  lock, the settings stored and the mode's fix-up, the release, and
  the wake of readers, which counts the sequence word to 1; CPU 1 is
  back at the loop's top.
* `readWaits`: CPU 0 calls tty_read for one byte: proc's check
  passes, the lock, VMIN and VTIME loaded on the first turn, the
  discipline's call, which in canonical mode with no line does not
  answer; the file is not O_NONBLOCK; the sequence word read under the
  lock, the release, and in the wait the word read again, unchanged,
  with no timeout: pc 362, the wait's test, which goes on waiting.

`reader_waits`: the end state is reached from `init 2`, and in it CPU 0
is in its wait with the word it read equal to the word now
(`cur = sq`), no timeout, the read not one the terminal would answer
(`RWait.rdy` false), the terminal canonical, the lock free, and no
wake on its way (no CPU in `RWait.inWin`). So `no_lost_wakeup` speaks
of states the test reaches, and in this one it holds because the read
could not be answered. Every fact of the end state is `decide
+kernel`. Sequentially consistent, as tty_rw.lean is.
-/

set_option warningAsError true

namespace Devices.Tty.RReach
open Model Devices.Tty.RW

/-- CPU 1: tty_ioctl (`f` = 3) with TCSETS (`req` = 0x5402) and the
ICANON word `s4` = 1, every other choice 0, to the loop's top. -/
def setCanon : Trace 2 :=
  List.replicate 3 (1, 0) ++ [(1, 3)] ++ List.replicate 5 (1, 0) ++ [(1, 0x5402)] ++
    List.replicate 5 (1, 0) ++ [(1, 1)] ++ List.replicate 68 (1, 0)

/-- CPU 0: tty_read of one byte (`f` = 1, `n` = 1), to the wait's test
at pc 362 with the word unchanged and no timeout. -/
def readWaits : Trace 2 :=
  List.replicate 3 (0, 0) ++ [(0, 1), (0, 1)] ++ List.replicate 44 (0, 0)

/-- The state after the two. -/
def sWait : Sys 2 := runTrace progR (init 2) (setCanon ++ readWaits)

/-- CPU 0 waits on the sequence word, and nothing will wake it. -/
structure Waiting (s : Sys 2) : Prop where
  pc0 : (s.cpu 0).pc = 362
  wait : RWait.waitPh (s.cpu 0)
  same : (s.cpu 0).l "cur" = (s.cpu 0).l "sq"
  noTo : (s.cpu 0).l "to" = 0
  seq : s.g "seq" 0 = (s.cpu 0).l "sq"
  n1 : (s.cpu 0).l "n" = 1
  unready : RWait.rdy s.g (RWait.key (s.cpu 0).l) = false
  canon : s.g "lfl" 2 = 1
  free : s.g "owner" 1 = 0
  pc1 : (s.cpu 1).pc = 2
  noWake : ∀ k : Fin 2, ¬ RWait.inWin (s.cpu k)

/-- **A reader comes to wait.** The test reaches a state in which CPU 0
is in tty_read's wait, at its test with the sequence word as it read
it and no timeout, on a canonical terminal that would not answer its
read; the lock is free and no wake is on its way. -/
theorem reader_waits : Reach progR (init 2) sWait ∧ Waiting sWait :=
  ⟨(Reach.refl : Reach progR (init 2) (init 2)).runTrace _,
   { pc0 := by decide +kernel
     wait := ⟨by decide +kernel, by decide +kernel⟩
     same := by decide +kernel
     noTo := by decide +kernel
     seq := by decide +kernel
     n1 := by decide +kernel
     unready := by decide +kernel
     canon := by decide +kernel
     free := by decide +kernel
     pc1 := by decide +kernel
     noWake := by
       have h0 : (sWait.cpu 0).pc = 362 := by decide +kernel
       have h1 : (sWait.cpu 1).pc = 2 := by decide +kernel
       intro k hk
       have hk2 : k = 0 ∨ k = 1 := by omega
       unfold RWait.inWin at hk
       rcases hk2 with rfl | rfl
       · rw [h0] at hk; omega
       · rw [h1] at hk; omega }⟩

/-- info: 'Devices.Tty.RReach.reader_waits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms reader_waits

end Devices.Tty.RReach
