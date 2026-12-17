-- Copyright 2026 Pebblebed Management Company, LLC.
import arch.x86_64.hal.stub_max
import devices.virtio.net_stub
import model.Flag
import concurrency.adaptive_present
import concurrency.xcall
import vm.space_switch
import files.tmpfs_dir
import files.tmpfs_dir_rename
import files.tmpfs_pages
import files.mtabd
import files.fuse_node
import files.epoll
import files.pipe2
import files.fscontext_inv
import files.fdg_cinv
import files.vnode
import files.unixname

/-!
# files/unmasked.lean

No lock above the core is touched masked, and nothing that runs in
interrupt context takes one or resolves a file (PLAN.md,
x-tmpfs-busy; the owner, 2026-11-25: "it should be the case that the
lock isn't held with interrupts disabled. Nobody should be resolving
files from the "top half" of the interrupt handlers. (Please prove
and assert this.)"). The tree's words for his "top half" are the
stub and interrupt context (INVARIANTS.md, Definitions).

Two statements, of the programs the tree emits or reads into the
model; proof only, emitting nothing.

**The file side never writes the flag** (`*_unmasked`). The interrupt
flag is written by the primitives of `flagPrims`, the names under
which every module of the tree writes it (`intr_off` and `intr_on`,
printed as `was = intr_disable()` and `intr_set(was)`;
`intr_disable` and `intr_restore`; and `cli()`, `sti()` and `hlt()`
where a module writes the HAL's bodies out). A program none of whose
instructions is one of them is `flagFree`, and along every path of
its own instructions the flag is what it was where the path began
(`never_masks`: `FlagRun` lets an instruction that does write the
flag leave it either way, so the theorem is not of a chosen
semantics of masking). So a CPU that enters one of these programs
unmasked is unmasked at every instruction of it: at each acquire of
its adaptive lock, at every instruction of the section, at the
release. It is stated of the listing each module's invariants are
proved of (`prog`: every operation the module emits, the lock
through its specification) and, where the module has it, of the
listing with the previous lock's real bodies inlined (`progC`;
files/unmasked_lend.lean has the two listings with the kernel's,
the hand-off ones). A lock's own two bodies have it on the lock's
side (concurrency/adaptive_gate2.lean, `gate2_acquire_unmasked`
and `gate2_release_unmasked`, of the kernel's;
concurrency/adaptive_present.lean, `adaptive_acquire_unmasked` and
`adaptive_release_unmasked`, of the previous ones), where it is a
clause of what any bodies owe to stand behind the lock's contract
(`Behind.unmasked`; PLAN.md, "x-seal-lock"); the vocabulary (`flagPrims`, `flagFree`,
`FlagRun`, `never_masks`, `Unmasked`) is model/Flag.lean's, in this
namespace as it was:

    tmpfs_dir      a tmpfs's name lock: the eight directory
                   operations (files/tmpfs_dir.c)
    tmpfs_pages    a tmpfs file's index, run under its node's lock
                   (files/tmpfs_pages.c)
    mtabd          the mount lock (files/mtabd.c)
    fuse_node      a FUSE mount's node table (files/fuse_node.c)
    epoll, pipe2   an epoll's and a pipe's lock (files/epoll.c,
                   files/pipe.c)
    fscontext      a filesystem context's lock (files/fscontext.c)
    fdg            a descriptor table's lock (files/fd.c)
    unixname       the local sockets' names and listeners' queues,
                   under their lock (files/unixname.c; n2f.2)
    vnode          the references and the walk, which take the locks
                   above through their filesystems' operations
                   (files/vnode.c)
    adaptive       the lock itself: the kernel's bodies
                   (concurrency/gatelock2.c) in
                   concurrency/adaptive_gate2.lean, the previous
                   ones in concurrency/adaptive_present.lean

**What runs in interrupt context takes no lock and calls nothing of
the file layer** (`*_clean`). Each stub's program is its whole text
with its callees' bodies (arch/x86_64/hal/stub_line.lean: `calls_eq`
and `prims_eq` are its calls and primitives, by `decide`); `clean`
says none of those texts mentions a lock's operation (`lockWords`:
adaptive_, corelock_, turnstile_, sleepq_) or a name of the file
layer (`fileWords`, the stems of the names files/ exports). The
cross-call's drain and the emitted handler XCALL_SPACE_LEAVE are
here as their statements.

What is not proved here, each said where it is checked or read
(concurrency/INVARIANTS.md, "No lock above the core is touched
masked"): that a CPU enters these programs unmasked (the run-time
assertion, concurrency/lockorder.c, and the system call's entry);
that a trusted primitive a program calls returns with the flag as it
found it (read: a core lock's section and a block restore it,
arch/x86_64/hal/masked_ends.lean); that the trusted C of the file
layer (files/tmpfs.c, calls.c, vfs.c and the rest) writes no flag
(read, and asserted at every acquire); that `fileWords` are all the
file layer's names and that the stubs' C is the programs read here
(tools/stubcheck.py walks the linked kernel's own call graph from
every registered stub and finds no function of an object under
files/, exactly).
-/

set_option warningAsError true

namespace Files.Unmasked
open Model

/-! ## The flag -/

/-! ## The file side -/

/-- A tmpfs's name lock: lookup, insert, remove, next, root, parent
and orphan, each one section of it. -/
theorem tmpfs_dir_unmasked : Unmasked Files.TmpfsDir.prog :=
  unmasked_of_free (by decide +kernel)

theorem tmpfs_rename_unmasked : Unmasked Files.TmpfsDir.Rename.prog :=
  unmasked_of_free (by decide +kernel)

/-- A tmpfs file's index of frames, run under its node's lock. -/
theorem tmpfs_pages_unmasked : Unmasked Files.TmpfsPages.prog :=
  unmasked_of_free (by decide +kernel)

/-- The mount lock: a walk's crossings, a mount's publication, an
unmount's. -/
theorem mtabd_unmasked : Unmasked Files.Mtabd.prog :=
  unmasked_of_free (by decide +kernel)

/-- A FUSE mount's node table. -/
theorem fuse_node_unmasked : Unmasked Files.FuseNode.prog :=
  unmasked_of_free (by decide +kernel)

theorem epoll_unmasked : Unmasked Files.Epoll.prog :=
  unmasked_of_free (by decide +kernel)

theorem pipe2_unmasked : Unmasked Files.Pipe2.prog :=
  unmasked_of_free (by decide +kernel)

/-- A filesystem context's lock: the listing with the lock's
specification and the one with its real bodies. -/
theorem fscontext_unmasked : Unmasked Files.Fsc.progA ∧ Unmasked Files.Fsc.progC :=
  ⟨unmasked_of_free (by decide +kernel), unmasked_of_free (by decide +kernel)⟩

/-- A descriptor table's lock, likewise. -/
theorem fdg_unmasked : Unmasked Files.Fdg.progA ∧ Unmasked Files.Fdg.progC :=
  ⟨unmasked_of_free (by decide +kernel), unmasked_of_free (by decide +kernel)⟩

/-- The local sockets' pool of names and listeners' queues, under
its lock (files/unixname.c). -/
theorem unixname_unmasked : Unmasked Files.Unixname.prog :=
  unmasked_of_free (by decide +kernel)

/-- The references and the path walk (vfs_step, vfs_walk and its
loop, mount_make and the rest of files/vnode.c). -/
theorem vnode_unmasked : Unmasked Files.Vn.prog :=
  unmasked_of_free (by decide +kernel)

/-! ## Interrupt context -/

/-- Whether `w` occurs in `t`, on the characters, by structural
recursion so that `decide` reduces it. -/
def prefixOf : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: p, b :: s => a == b && prefixOf p s

def infixOf (w : List Char) : List Char → Bool
  | [] => w.isEmpty
  | c :: s => prefixOf w (c :: s) || infixOf w s

def mentions (w t : String) : Bool := infixOf w.toList t.toList

/-- A lock's operations, adaptive or core, and the two blocks. -/
def lockWords : List String := ["adaptive_", "corelock_", "turnstile_", "sleepq_"]

/-- The stems of the names the file layer exports (files/*.h). -/
def fileWords : List String :=
  ["vfs_", "vnode_", "file_", "fd_", "fdtable_", "fscontext_", "mount", "tmpfs_", "fuse", "pipe_",
   "epoll_", "eventfd_", "sock", "path_", "walk_", "lookup", "resolve", "initramfs", "netdev_", "blkdev_"]

/-- A call's text or a primitive's name that mentions neither. -/
def cleanText (t : String) : Bool := (lockWords ++ fileWords).all fun w => !mentions w t

/-- A statement none of whose calls and primitives, its callees'
among them, takes a lock or is the file layer's. -/
def clean (s : Stmt) : Bool := (Arch.Stub.callTexts s ++ Arch.Stub.prims s).all cleanText

theorem mentions_checked :
    mentions "adaptive_" "adaptive_acquire(&l)" = true ∧
    mentions "vfs_" "r = vfs_lookup(NULL, path, true, &v)" = true ∧
    cleanText "handoff_post(&c->timer_pending, c->timer_thread)" = true := by decide

/-- The timer's stub: the tick, the callout's hint, the handoff's
post, the wake and its push, the acknowledgement. -/
theorem timer_stub_clean : clean Arch.Stub.Timer.handler = true := by decide +kernel

theorem resched_stub_clean : clean Arch.Stub.Resched.handler = true := by decide +kernel

theorem serial_stub_clean : clean Arch.Stub.Serial.handler = true := by decide +kernel

theorem keyboard_stub_clean : clean Arch.Stub.Keyboard.handler = true := by decide +kernel

theorem spurious_stub_clean : clean Arch.Stub.Spurious.handler = true := by decide

theorem net_stub_clean : clean Devices.Virtio.Stub.handler = true := by decide +kernel

theorem block_stub_clean (shared : Bool) :
    clean (Devices.Virtio.Stub.blockHandler shared) = true := by
  cases shared <;> decide +kernel

/-- The cross-call's stub: its drain of the mailbox, each request's
handler a primitive (concurrency/xcall.h's enumeration). -/
theorem xcall_drain_clean : clean Concurrency.XCall.drain = true := by decide +kernel

/-- XCALL_SPACE_LEAVE's handler, emitted (vm/space_switch.c): it masks
for its own switch and takes no lock. -/
theorem space_leave_clean : clean VM.Switch.leaveOn = true := by decide +kernel

end Files.Unmasked
