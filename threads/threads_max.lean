-- Copyright 2026 Pebblebed Management Company, LLC.

/-!
# threads/threads_max.lean

THREADS_MAX, the compile-time maximum of the kernel-wide cap on live
threads (PLAN.md, X11c and t2; arch/x86_64/INVARIANTS.md,
"Constants"; threads/thread.h has the C's `#define`), and the
counting lemmas the theorems that cite it share.

A live thread is a record `thread_alloc` has handed out and
`thread_free` has not taken back. The cap is enforced where a thread
is made (threads/thread_alloc.lean: the count `thread_live` under the
thread cache's lock, compared with the word `thread_cap` that the
boot fixes from memory; threads/thread_alloc_cap.lean: the count is
the live threads and is at most the cap in every reachable state,
whatever the cap, and at most THREADS_MAX where the cap is,
`threads_capped_max`). The boot stores no cap past THREADS_MAX
(threads/thread_alloc_unit.c, thread_cap_init, trusted), so "at
most THREADS_MAX threads are alive" is true of the kernel, and the
modules that bound a list or a count in this name are as they were.
The CPUs' idle threads are not counted: they are not made by
`thread_alloc` (their records are in the CCBs), never sleep, are
never on a wake list, a sleep queue or the zombie list, and arm no
callout.

The value is the owner's to change. No proof reads it but through
this name: the programs that test against it hold it as
`.sym "THREADS_MAX" THREADS_MAX`, and the instances that stand in
for it (twelve threads, NTH, NCO) are compared with it by `decide`
in one lemma each, which a value below an instance's size would
fail, naming the instance to enlarge.

This module imports nothing, so that any module may import it.
-/

set_option warningAsError true

namespace Threads

/-- The most the boot's cap can be, and so the most threads alive at
once, the idle threads apart. -/
def THREADS_MAX : Nat := 1024

/-- The most callouts armed at once: two a thread, its wait's
(`sq_timer`, in its record) and `sleep_ticks`' (on its stack).
time/INVARIANTS.md, "Who arms". -/
def CALLOUTS_MAX : Nat := 2 * THREADS_MAX

/-- A list of distinct numbers from 1 to `N` has at most `N`. -/
theorem nodup_length_le : ∀ (N : Nat) (L : List Nat), L.Nodup → (∀ e, e ∈ L → 1 ≤ e ∧ e ≤ N) →
    L.length ≤ N
  | 0, L, _, hr => by
    cases L with
    | nil => exact Nat.le_refl _
    | cons a L => have := hr a (List.mem_cons_self ..); omega
  | N + 1, L, hnd, hr => by
    by_cases hm : N + 1 ∈ L
    · have h1 : (L.erase (N + 1)).length ≤ N :=
        nodup_length_le N _ (hnd.erase _) fun e he => by
          have hne : e ≠ N + 1 := fun h => by
            subst h; exact (List.Nodup.mem_erase_iff hnd).1 he |>.1 rfl
          have := hr e (List.mem_of_mem_erase he)
          omega
      have := List.length_erase_of_mem hm
      omega
    · have : L.length ≤ N := nodup_length_le N L hnd fun e he => by
        have hne : e ≠ N + 1 := fun h => hm (h ▸ he)
        have := hr e he
        omega
      omega

/-- The same, of a list whose members are nonzero and at most `N`,
under a cap the instance's size is within. -/
theorem nodup_capped {N C : Nat} (hNC : N ≤ C) {L : List Nat} (hnd : L.Nodup)
    (hr : ∀ e, e ∈ L → e ≠ 0 ∧ e ≤ N) : L.length ≤ C :=
  Nat.le_trans (nodup_length_le N L hnd fun e he => ⟨Nat.pos_of_ne_zero (hr e he).1, (hr e he).2⟩) hNC

end Threads
