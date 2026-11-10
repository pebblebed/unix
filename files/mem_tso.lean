-- Copyright 2026 Pebblebed Management Company, LLC.
import files.mem
import model.Lag

/-!
# files/mem_tso.lean

The memory devices under x86-TSO. files/mem.lean's one shared store
is /dev/zero's, of a zero into the buffer it was given, and the
program has no load and no read-modify-write: a store can stay in its
CPU's buffer for as long as the CPU runs. The theorem
(`zero_in_bounds`) reads pcs and locals only, so what is needed is
that every TSO-reachable state has an SC-reachable state with the same
CPUs. model/Lag.lean gives it in its simplest form
(`lag_view_noload`): the window is the whole program, and no plain
load is in it.

What it does not say: anything about the buffer's contents across
CPUs. The model's `buf` is one array, where the C's is the calling
thread's own (files/mem.lean's header), so there is nothing there to
claim under either memory model.
-/

set_option warningAsError true

namespace Files.Mem
open Model

/-- The window: every pc, since nothing in the program drains. -/
def Wm (_ : Nat) : Bool := true

theorem windows : windowsCheck prog Wm = true := by decide
theorem noLoad : noLoadCheck prog Wm = true := by decide

/-- Every state the program reaches under TSO has, with its store
buffers drained, a state the program reaches under SC. -/
theorem mem_tso {n : Nat} {T : SysT n} (h : ReachT prog (initT n) T) : Reach prog (init n) T.view :=
  lag_view_noload windows noLoad h

/-- /dev/zero's store under TSO is inside the buffer it was given. -/
theorem zero_in_bounds_tso (n : Nat) {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n)
    (hs : (T.cpu c).pc = siteStore) : (T.cpu c).l "i" < (T.cpu c).l "n" :=
  zero_in_bounds n (mem_tso h) c hs

/-- info: 'Files.Mem.zero_in_bounds_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zero_in_bounds_tso

end Files.Mem
