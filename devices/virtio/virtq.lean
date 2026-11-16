-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem

/-!
# devices/virtio/virtq.lean

The driver's side of a virtio split virtqueue (virtio 1.x, 2.7), as a
program, and the machine it is proved on: one driver and a device
that is the environment. Emitted as devices/virtio/virtq.c
(virtq_gen.lean); the driver's own invariant is virtq_inv.lean, the
areas' virtq_step.lean, the step theorem and the theorems
virtq_thm.lean.

The queue. `N` descriptors (`VIRTQ_N`, a power of two below 65536,
so `N` divides 65536; the theorems take `0 < N` and `N ∣ 65536`).
Descriptor `d` has one buffer for good, at address `baddr[d]`; no
chains and no indirect tables are used, so a buffer is one
descriptor and is named by it. Three areas the device also reads or
writes, each a word here per field:

* the descriptor table: `d_addr[d]`, `d_len[d]`, `d_flags[d]`
  (written by the driver, read by the device);
* the available ring: `a_ring[i]` and the index `a_idx` (written by
  the driver, read by the device);
* the used ring: `u_id[i]`, `u_len[i]`, the index `u_idx` and the
  flags `u_flags` (written by the device, read by the driver).

And the driver's own words, which the device has no business with:
`st[d]` (0 free, 1 held by the caller, 2 offered), the stack of free
descriptors `free[0 .. nfree)`, `a_sh` (the available index as last
written: the driver never reads `a_idx` back), `l_used` (the used
index up to which it has reaped) and `r_len` (the length of the last
reaped buffer). `mem[a]` is the buffer at address `a`, one word for
its whole content.

Four functions:

* `virtq_alloc()`: a free descriptor, now held, or `VIRTQ_NONE`.
* `virtq_free(d)`: a held descriptor back to the free stack.
* `virtq_offer(d, len, fl)`: a held descriptor to the device: the
  descriptor's three fields, the ring's entry, then the index, in
  that order (2.7.13: "the driver performs a suitable memory barrier
  to ensure the device sees the updated descriptor table and
  available ring before the next step", which on x86-TSO is the
  order of the stores; then, before the notification decision, a
  barrier that orders the index's store before the load of the
  device's flags, 2.7.13.3: the `fence`). Returns whether the device
  wants a notification (`u_flags` bit 0, VIRTQ_USED_F_NO_NOTIFY,
  clear).
* `virtq_reap()`: the next used entry's descriptor, now held, its
  length in `r_len`; `VIRTQ_NONE` if the device has published none
  past `l_used`; `VIRTQ_BAD` if the entry names no descriptor or one
  that is not offered (a device outside its contract: the entry is
  passed over and nothing of the driver's is changed).

`virtq_offer` and `virtq_free` check their argument (below `N`,
held) and call `virtq_misuse` otherwise, changing nothing: a caller
cannot break the queue's accounting.

Every index a 16-bit word holds (`a_sh`, `a_idx`, `l_used`, `u_idx`)
is a count modulo 65536; a ring's slot is the count modulo `N`.

The machine (`M`, `Step`). The driver is one sequential agent: the
callers serialise the four functions on a queue under its lock
(devices/virtio/INVARIANTS.md, "The queue's lock"), and the test
program is every sequence of calls with every argument: a loop that
chooses a function and its arguments, or lets the caller write the
buffer of a descriptor it holds. Between any two of its instructions
the device may move. The device is not code of ours: it is the
environment, and `Dev` is its contract, the moves it may make:

* `take`: only when its count of entries taken differs from
  `a_idx`, it reads the ring's next entry and that descriptor's
  three fields (*it reads a descriptor only after the available
  index covers it*);
* `write`: it writes the buffer of an entry it has taken and not yet
  returned, if the descriptor said device-writable (*it writes only
  into buffers offered as device-writable*; "at most their length"
  is the bound on the used entry's length, the buffer being one
  word here);
* `fill`: it writes a used entry for an entry it has taken, with a
  length at most the descriptor's, once (*it returns each offered
  head exactly once*);
* `publish`: it raises `u_idx` to cover entries it has written (*it
  writes a used entry before raising the used index*), by any
  number at once;
* `flags`: it sets `u_flags` to anything.

`Hav` is the device outside its contract but inside the machine's
memory protection, which this machine does not have (no IOMMU): any
change to any word but the driver's own. What a device can do beyond
that, to the driver's own words or to any other memory, no theorem
here covers (arch/x86_64/INVARIANTS.md, "devices/virtio/").

The ghost state (`G`: the totals offered and reaped, and for each
descriptor whose it is and where in a ring) is the proof's, updated
beside the driver's instruction that publishes or reaps and beside
the device's moves; `Step` is on `G`, and `erase_step` says that a
run of the machine without the ghosts is a run with them.

Assumptions beyond the model: sequential consistency here.
virtq_tso.lean is the driver under x86-TSO: its run seen through its
store buffer is one of this machine's, and the index's store reaches
memory after every store made before it. The 16-bit and 32-bit
fields of the C hold what the model stores: every stored value is
below 65536
where the field is 16 bits (`a_idx` and the ring entries by the
invariant, a descriptor's flags 0 or 2), and a length is the
caller's, below 2^32.
-/

set_option warningAsError true

namespace Devices.Virtq
open Model

def v (x : String) : Expr := .var x

/-- The queue's size. -/
def qn (N : Nat) : Expr := .sym "VIRTQ_N" N
/-- The modulus of a 16-bit index. -/
def wrap : Expr := .sym "VIRTQ_WRAP" 65536
/-- No descriptor; and a used entry that names none it could. -/
def none' : Expr := .sym "VIRTQ_NONE" 65535
def bad : Expr := .sym "VIRTQ_BAD" 65534
def FREE : Expr := .sym "VIRTQ_FREE" 0
def HELD : Expr := .sym "VIRTQ_HELD" 1
def OFFERED : Expr := .sym "VIRTQ_OFFERED" 2

/-- `d = virtq_alloc()`. -/
def allocS : Stmt :=
  .seq (.load "nf" "nfree")
  (.ite (.eq (v "nf") (.lit 0))
    (.assign "d" none')
    (.seq (.assign "nf" (.sub (v "nf") (.lit 1)))
    (.seq (.load "d" (Ref.at "free" (v "nf")))
    (.seq (.store (Ref.at "st" (v "d")) HELD)
          (.store "nfree" (v "nf"))))))

/-- `virtq_free(d)`. -/
def freeS (N : Nat) : Stmt :=
  .ite (.lt (v "d") (qn N))
    (.seq (.load "s" (Ref.at "st" (v "d")))
    (.ite (.eq (v "s") HELD)
      (.seq (.load "nf" "nfree")
      (.seq (.store (Ref.at "free" (v "nf")) (v "d"))
      (.seq (.store (Ref.at "st" (v "d")) FREE)
            (.store "nfree" (.add (v "nf") (.lit 1))))))
      (.prim "virtq_misuse")))
    (.prim "virtq_misuse")

/-- `kick = virtq_offer(d, len, fl)`. -/
def offerS (N : Nat) : Stmt :=
  .seq (.assign "kick" (.lit 0))
  (.ite (.lt (v "d") (qn N))
    (.seq (.load "s" (Ref.at "st" (v "d")))
    (.ite (.eq (v "s") HELD)
      (.seq (.store (Ref.at "st" (v "d")) OFFERED)
      (.seq (.load "ad" (Ref.at "baddr" (v "d")))
      (.seq (.store (Ref.at "d_addr" (v "d")) (v "ad"))
      (.seq (.store (Ref.at "d_len" (v "d")) (v "len"))
      (.seq (.store (Ref.at "d_flags" (v "d")) (v "fl"))
      (.seq (.load "a" "a_sh")
      (.seq (.store (Ref.at "a_ring" (.mod (v "a") (qn N))) (v "d"))
      (.seq (.assign "a" (.mod (.add (v "a") (.lit 1)) wrap))
      (.seq (.store "a_sh" (v "a"))
      (.seq (.store "a_idx" (v "a"))
      (.seq .fence
      (.seq (.load "uf" "u_flags")
            (.assign "kick" (.sub (.lit 1) (.mod (v "uf") (.lit 2))))))))))))))))
      (.prim "virtq_misuse")))
    (.prim "virtq_misuse"))

/-- `d = virtq_reap()`. -/
def reapS (N : Nat) : Stmt :=
  .seq (.load "u" "u_idx")
  (.seq (.load "l" "l_used")
  (.ite (.eq (v "u") (v "l"))
    (.assign "d" none')
    (.seq (.load "d" (Ref.at "u_id" (.mod (v "l") (qn N))))
    (.seq (.load "ln" (Ref.at "u_len" (.mod (v "l") (qn N))))
    (.seq (.assign "l" (.mod (.add (v "l") (.lit 1)) wrap))
    (.seq (.store "l_used" (v "l"))
    (.ite (.lt (v "d") (qn N))
      (.seq (.load "s" (Ref.at "st" (v "d")))
      (.ite (.eq (v "s") OFFERED)
        (.seq (.store (Ref.at "st" (v "d")) HELD)
              (.store "r_len" (v "ln")))
        (.assign "d" bad)))
      (.assign "d" bad))))))))

/-- The caller, between calls: it writes the buffer of a descriptor
it holds. Test only; the callers' C is devices/virtio/virtio_net.c,
which touches a buffer only between a `virtq_alloc` or `virtq_reap`
that returned its descriptor and the `virtq_offer` or `virtq_free`
that gives it up. -/
def touchS (N : Nat) : Stmt :=
  .seq (.choose "x" wrap)
  (.ite (.lt (v "x") (qn N))
    (.seq (.load "s" (Ref.at "st" (v "x")))
    (.ite (.eq (v "s") HELD)
      (.seq (.load "ad" (Ref.at "baddr" (v "x")))
      (.seq (.choose "val" wrap)
            (.store (Ref.at "mem" (v "ad")) (v "val"))))
      .skip))
    .skip)

/-- Every sequence of calls with every argument. -/
def test (N : Nat) : Stmt :=
  .while .tt
    (.seq (.choose "op" (.lit 5))
    (.ite (.eq (v "op") (.lit 0)) allocS
    (.ite (.eq (v "op") (.lit 1))
      (.seq (.choose "d" wrap) (.seq (.choose "len" wrap) (.seq (.choose "w" (.lit 2))
        (.seq (.assign "fl" (.add (v "w") (v "w"))) (offerS N)))))
    (.ite (.eq (v "op") (.lit 2)) (reapS N)
    (.ite (.eq (v "op") (.lit 3)) (.seq (.choose "d" wrap) (freeS N))
      (touchS N))))))

def prog (N : Nat) : List Instr := compile (test N) 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The listing, for any `N`. -/
theorem prog_eq (N : Nat) : prog N =
    [
          .br .tt 83,   -- 0
          .choose "op" (.lit 5),   -- 1
          .br (.eq (.var "op") (.lit 0)) 12,   -- 2
          .load "nf" (Ref.scalar "nfree"),   -- 3
          .br (.eq (.var "nf") (.lit 0)) 7,   -- 4
          .assign "d" (.sym "VIRTQ_NONE" 65535),   -- 5
          .jmp 11,   -- 6
          .assign "nf" (.sub (.var "nf") (.lit 1)),   -- 7
          .load "d" (Ref.at "free" (.var "nf")),   -- 8
          .store (Ref.at "st" (.var "d")) (.sym "VIRTQ_HELD" 1),   -- 9
          .store (Ref.scalar "nfree") (.var "nf"),   -- 10
          .jmp 82,   -- 11
          .br (.eq (.var "op") (.lit 1)) 39,   -- 12
          .choose "d" (.sym "VIRTQ_WRAP" 65536),   -- 13
          .choose "len" (.sym "VIRTQ_WRAP" 65536),   -- 14
          .choose "w" (.lit 2),   -- 15
          .assign "fl" (.add (.var "w") (.var "w")),   -- 16
          .assign "kick" (.lit 0),   -- 17
          .br (.lt (.var "d") (.sym "VIRTQ_N" N)) 37,   -- 18
          .load "s" (Ref.at "st" (.var "d")),   -- 19
          .br (.eq (.var "s") (.sym "VIRTQ_HELD" 1)) 35,   -- 20
          .store (Ref.at "st" (.var "d")) (.sym "VIRTQ_OFFERED" 2),   -- 21
          .load "ad" (Ref.at "baddr" (.var "d")),   -- 22
          .store (Ref.at "d_addr" (.var "d")) (.var "ad"),   -- 23
          .store (Ref.at "d_len" (.var "d")) (.var "len"),   -- 24
          .store (Ref.at "d_flags" (.var "d")) (.var "fl"),   -- 25
          .load "a" (Ref.scalar "a_sh"),   -- 26
          .store (Ref.at "a_ring" (.mod (.var "a") (.sym "VIRTQ_N" N))) (.var "d"),   -- 27
          .assign "a" (.mod (.add (.var "a") (.lit 1)) (.sym "VIRTQ_WRAP" 65536)),   -- 28
          .store (Ref.scalar "a_sh") (.var "a"),   -- 29
          .store (Ref.scalar "a_idx") (.var "a"),   -- 30
          .fence,   -- 31
          .load "uf" (Ref.scalar "u_flags"),   -- 32
          .assign "kick" (.sub (.lit 1) (.mod (.var "uf") (.lit 2))),   -- 33
          .jmp 36,   -- 34
          .prim "virtq_misuse",   -- 35
          .jmp 38,   -- 36
          .prim "virtq_misuse",   -- 37
          .jmp 82,   -- 38
          .br (.eq (.var "op") (.lit 2)) 59,   -- 39
          .load "u" (Ref.scalar "u_idx"),   -- 40
          .load "l" (Ref.scalar "l_used"),   -- 41
          .br (.eq (.var "u") (.var "l")) 45,   -- 42
          .assign "d" (.sym "VIRTQ_NONE" 65535),   -- 43
          .jmp 58,   -- 44
          .load "d" (Ref.at "u_id" (.mod (.var "l") (.sym "VIRTQ_N" N))),   -- 45
          .load "ln" (Ref.at "u_len" (.mod (.var "l") (.sym "VIRTQ_N" N))),   -- 46
          .assign "l" (.mod (.add (.var "l") (.lit 1)) (.sym "VIRTQ_WRAP" 65536)),   -- 47
          .store (Ref.scalar "l_used") (.var "l"),   -- 48
          .br (.lt (.var "d") (.sym "VIRTQ_N" N)) 57,   -- 49
          .load "s" (Ref.at "st" (.var "d")),   -- 50
          .br (.eq (.var "s") (.sym "VIRTQ_OFFERED" 2)) 55,   -- 51
          .store (Ref.at "st" (.var "d")) (.sym "VIRTQ_HELD" 1),   -- 52
          .store (Ref.scalar "r_len") (.var "ln"),   -- 53
          .jmp 56,   -- 54
          .assign "d" (.sym "VIRTQ_BAD" 65534),   -- 55
          .jmp 58,   -- 56
          .assign "d" (.sym "VIRTQ_BAD" 65534),   -- 57
          .jmp 82,   -- 58
          .br (.eq (.var "op") (.lit 3)) 73,   -- 59
          .choose "d" (.sym "VIRTQ_WRAP" 65536),   -- 60
          .br (.lt (.var "d") (.sym "VIRTQ_N" N)) 71,   -- 61
          .load "s" (Ref.at "st" (.var "d")),   -- 62
          .br (.eq (.var "s") (.sym "VIRTQ_HELD" 1)) 69,   -- 63
          .load "nf" (Ref.scalar "nfree"),   -- 64
          .store (Ref.at "free" (.var "nf")) (.var "d"),   -- 65
          .store (Ref.at "st" (.var "d")) (.sym "VIRTQ_FREE" 0),   -- 66
          .store (Ref.scalar "nfree") (.add (.var "nf") (.lit 1)),   -- 67
          .jmp 70,   -- 68
          .prim "virtq_misuse",   -- 69
          .jmp 72,   -- 70
          .prim "virtq_misuse",   -- 71
          .jmp 82,   -- 72
          .choose "x" (.sym "VIRTQ_WRAP" 65536),   -- 73
          .br (.lt (.var "x") (.sym "VIRTQ_N" N)) 82,   -- 74
          .load "s" (Ref.at "st" (.var "x")),   -- 75
          .br (.eq (.var "s") (.sym "VIRTQ_HELD" 1)) 81,   -- 76
          .load "ad" (Ref.at "baddr" (.var "x")),   -- 77
          .choose "val" (.sym "VIRTQ_WRAP" 65536),   -- 78
          .store (Ref.at "mem" (.var "ad")) (.var "val"),   -- 79
          .jmp 81,   -- 80
          .jmp 82,   -- 81
          .jmp 0   -- 82
        ] := rfl

theorem prog_len (N : Nat) : (prog N).length = 83 := rfl

/-! ## The machine -/

/-- What the device read of a descriptor it took: the head, and the
address, length and flags the table held. -/
structure Ent where
  h : Nat
  a : Nat
  len : Nat
  fl : Nat
  deriving DecidableEq

/-- The driver and the device's own state: how many available
entries it has taken, the entries taken and not yet returned, how
many used entries it has written and how many it has published. -/
structure M where
  g : Store
  c : Cpu
  dl : Nat
  infl : List Ent
  dw : Nat
  du : Nat

/-- The device within its contract. -/
inductive Dev (N : Nat) : M → M → Prop
  | take (m : M) (hne : m.dl % 65536 ≠ m.g "a_idx" 0) :
      Dev N m { m with
        dl := m.dl + 1,
        infl := ⟨m.g "a_ring" (m.dl % N), m.g "d_addr" (m.g "a_ring" (m.dl % N)),
                 m.g "d_len" (m.g "a_ring" (m.dl % N)),
                 m.g "d_flags" (m.g "a_ring" (m.dl % N))⟩ :: m.infl }
  | write (m : M) (pre post : List Ent) (e : Ent) (x : Nat) (hi : m.infl = pre ++ e :: post)
      (hw : e.fl = 2) :
      Dev N m { m with g := m.g.set "mem" e.a x }
  | fill (m : M) (pre post : List Ent) (e : Ent) (w : Nat) (hi : m.infl = pre ++ e :: post)
      (hw : w ≤ e.len) :
      Dev N m { m with
        g := (m.g.set "u_id" (m.dw % N) e.h).set "u_len" (m.dw % N) w,
        infl := pre ++ post, dw := m.dw + 1 }
  | publish (m : M) (k : Nat) (hlo : m.du < k) (hhi : k ≤ m.dw) :
      Dev N m { m with g := m.g.set "u_idx" 0 (k % 65536), du := k }
  | flags (m : M) (f : Nat) :
      Dev N m { m with g := m.g.set "u_flags" 0 f }

/-- The driver's own words. -/
def priv (w : String) : Prop :=
  w = "st" ∨ w = "free" ∨ w = "nfree" ∨ w = "a_sh" ∨ w = "l_used" ∨ w = "r_len" ∨ w = "baddr"

/-- A device outside its contract that still cannot write the
driver's own words: anything else, to any value. -/
def Hav (m m' : M) : Prop :=
  m'.c = m.c ∧ ∀ w i, priv w → m'.g w i = m.g w i

/-- The driver's next instruction. -/
def drv (N : Nat) (m : M) (val : Nat) : M :=
  match (prog N)[m.c.pc]? with
  | none => m
  | some ins => { m with g := (execInstr m.g m.c val ins).1, c := (execInstr m.g m.c val ins).2 }

/-- The machine: the driver's instruction, or the device's move. -/
inductive Step (N : Nat) : M → M → Prop
  | drv (m : M) (val : Nat) : Step N m (drv N m val)
  | dev {m m' : M} : Dev N m m' → Step N m m'

/-- The same with a device held only to the machine's protection. -/
inductive StepH (N : Nat) : M → M → Prop
  | drv (m : M) (val : Nat) : StepH N m (drv N m val)
  | dev {m m' : M} : Hav m m' → StepH N m m'

inductive Reach (N : Nat) (m0 : M) : M → Prop
  | refl : Reach N m0 m0
  | next {m m' : M} : Reach N m0 m → Step N m m' → Reach N m0 m'

inductive ReachH (N : Nat) (m0 : M) : M → Prop
  | refl : ReachH N m0 m0
  | next {m m' : M} : ReachH N m0 m → StepH N m m' → ReachH N m0 m'

/-- A device within its contract writes none of the driver's words. -/
theorem Dev.hav {N : Nat} {m m' : M} (h : Dev N m m') : Hav m m' := by
  cases h <;> refine ⟨rfl, ?_⟩ <;> intro w i hw <;>
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Store.set_def]

theorem Reach.toH {N : Nat} {m0 m : M} (h : Reach N m0 m) : ReachH N m0 m := by
  induction h with
  | refl => exact .refl
  | next _ hs ih =>
    cases hs with
    | drv val => exact .next ih (.drv _ val)
    | dev hd => exact .next ih (.dev hd.hav)

end Devices.Virtq
