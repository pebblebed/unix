-- Copyright 2026 Pebblebed Management Company, LLC.
import arch.x86_64.hal.stub_max

/-!
# devices/virtio/net_stub.lean

The network device's stub (devices/virtio/virtio_net.c, `net_stub`;
PLAN.md, n1i) as one program with its callees' bodies in it, and the
theorem that it ends within `STUB_NET_MAX` of its own steps, waiting
on nobody, in the form of the keyboard's
(arch/x86_64/hal/keyboard_stub.lean):

    net_stub
      (void)virtio_net_isr_read();     one load of the device's ISR
                                       status: it lowers the line
      count(&stats.irqs);              one atomic add
      if (net_thread != THREAD_NONE)
          handoff_post(&net_pending, net_thread);
                                       stub_post.lean: post, wake
      apic_eoi();                      one wrmsr

The stub reads no ring and takes no lock: its length does not depend
on the queue's size or on how many used entries wait. The stub's own
lines are trusted C counted by reading, written here as the text has
them; their axiom line is arch/x86_64/INVARIANTS.md's, the stubs'
line under "Constants".

What is proved: `prog_ok` (no way back), `rank_zero` (the longest
path is `STUB_NET_MAX` instructions), `net_stub_bounded`, and
`net_le_max`: the constant is at most `STUB_MAX`
(arch/x86_64/hal/stub_max.lean), so `INTR_OFF_MAX`, which has
`STUB_MAX` as its stub term, stands as it was.
-/

set_option warningAsError true

namespace Devices.Virtio.Stub
open Model Arch.Stub

/-- `net_stub`: the ISR status read, the count, the post if there is
a thread, the EOI. -/
def handler : Stmt :=
  .seq (.seq (.seq (.prim "virtio_net_isr_read()")
      (.fetchAdd "_" (Ref.scalar "stats.irqs") (.lit 1)))
    (.seq (.load "tt" (Ref.scalar "net_thread"))
    (.ite (.ne (.var "tt") (.sym "THREAD_NONE" 0))
      (.seq (.load "t" (Ref.scalar "net_thread"))
        (.call "handoff_post(&net_pending, net_thread)" post))
      .skip)))
    eoi

def prog : List Instr := compile handler 0

theorem calls_eq : callTexts handler =
    ["handoff_post(&net_pending, net_thread)", "(void)sched_stub_wake(t, this_ccb())",
     "thread_wake(t)", "wakelist_push(t, d)", "smp_send_resched(d)", "apic_eoi()"] := by decide

theorem prims_eq : prims handler =
    ["virtio_net_isr_read()", "wrmsr(X2APIC_ICR)", "wrmsr(X2APIC_EOI)"] := by decide

/-- No way back: no loop and no switch. -/
theorem prog_ok : lineOK prog = true := by decide +kernel

/-- The most steps the network device's stub takes, from its first
instruction to its return. -/
def STUB_NET_MAX : Nat := 26

theorem rank_zero : rank prog 0 = STUB_NET_MAX := by decide +kernel

/-- **The network device's stub ends within `STUB_NET_MAX` of its own
steps, waiting on nobody**, whatever happens between them that leaves
its own pc and locals. -/
theorem net_stub_bounded {n : Nat} {k : Fin n} {s s' : Sys n} {c : Nat}
    (hr : Run prog k s s' c) (h0 : (s.cpu k).pc = 0) (hc : STUB_NET_MAX ≤ c) :
    (s'.cpu k).pc = prog.length :=
  ends_within prog_ok hr h0 (by rw [rank_zero]; exact hc)

/-- It is no longer than the longest stub there was. -/
theorem net_le_max : STUB_NET_MAX ≤ STUB_MAX := by decide

/-- info: 'Devices.Virtio.Stub.net_stub_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms net_stub_bounded

/-- A shared line adds one ISR load before the network handler.
The dedicated block line posts to its own pinned worker. -/
def blockHandler (shared : Bool) : Stmt :=
  .seq (.prim "virtio_r8(virtio_blk_pci.isr, 0)")
    (if shared then handler else
      .seq (.seq (.load "t" (Ref.scalar "worker"))
        (.call "handoff_post(&pending, worker)" post)) eoi)

def blockProg (shared : Bool) : List Instr := compile (blockHandler shared) 0

theorem block_ok (shared : Bool) : lineOK (blockProg shared) = true := by
  cases shared <;> decide +kernel

theorem block_rank (shared : Bool) : rank (blockProg shared) 0 ≤ 27 := by
  cases shared <;> decide +kernel

theorem block_le_max : 27 ≤ STUB_MAX := by decide

theorem block_stub_bounded (shared : Bool) {n : Nat} {k : Fin n}
    {s s' : Sys n} {c : Nat} (hr : Run (blockProg shared) k s s' c)
    (h0 : (s.cpu k).pc = 0) (hc : 27 ≤ c) :
    (s'.cpu k).pc = (blockProg shared).length :=
  ends_within (block_ok shared) hr h0 (Nat.le_trans (block_rank shared) hc)

end Devices.Virtio.Stub
