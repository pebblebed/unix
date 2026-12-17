-- Copyright 2026 Pebblebed Management Company, LLC.
import memory_management.page_alloc.frame_lend
import memory_management.page_alloc.share
import memory_management.boot_alloc_inv
import memory_management.slab_alloc.slab_lend
import threads.thread_alloc_step
import threads.life2_thm
import threads.life2_tso
import threads.thread_exit_bound
import files.fdg_thm_lend
import files.calls_fdg_inv_lend
import files.calls_fdg_tso
import files.calls_vn_sim
import files.vnode_inv
import files.vnode_path
import files.parent_inv
import files.tmpfs_dir_thm
import files.tmpfs_dir_rename_check
import files.tmpfs_pages_thm
import files.tmpfs_path
import files.tmpfs_held_lend
import files.walk_run
import files.tmpfs_opts_answer
import files.epoll_wake
import proc.mm_lend
import proc.mremap
import proc.exec_load
import vm.space_prot
import vm.space_lend
import vm.mremap_lend
import vm.tlb_untouched
import arch.x86_64.hal.uaccess_table
import arch.x86_64.hal.uaccess_wrap
import arch.x86_64.hal.uaccess_fixup
import arch.x86_64.hal.entry
import arch.x86_64.hal.trap
import arch.x86_64.hal.sigreturn
import syscall.dispatch_step
import syscall.dispatch_copy
import syscall.ucopy_sites
import scheduler.wakebatch_irq
import arch.x86_64.hal.stub_max
import scheduler.runqueue2_thm
import scheduler.whole3_thm
import scheduler.whole4_thm
import scheduler.whole4_lm
import scheduler.whole4_je
import scheduler.runqueue3_thm
import scheduler.sleepq_wakers
import concurrency.xcall2_irq
import concurrency.xcall2_call
import concurrency.xcall2_masked
import arch.x86_64.hal.fpu_masked
import arch.x86_64.hal.intr_off_max
import time.handoff
import devices.tty.ldisc_wait
import files.unmasked
import files.unmasked_lend
import concurrency.unmasked_rest
import concurrency.unmasked_lend

/-!
# Guarantees.lean

The index of the root INVARIANTS.md's Guarantees (PLAN.md, grain X4).

What this file is. For each Guarantee of the root INVARIANTS.md, in
that file's order: the Guarantee's text in a comment; then, for each
theorem of the tree cited as backing a part of it, a theorem here
whose statement is that theorem's statement written out again in
full, hypotheses and instance included, and whose proof is the
theorem's name (or its application to one hypothesis, where said); then
an entry of the table `index`: a status (backed, backed in part, not
backed), the theorems by name, the instance they are of as the Lean
has it, the trusted links, and what is not covered, a sentence each.
A change upstream to a cited statement breaks this file, and the
entry is read again.

What this file is not. It is an index and an audit, not a
composition. Nothing here proves that one module's assumptions are
another module's guarantees, nor that the programs the theorems are
about are the linked kernel. Almost every theorem cited is of a
module's test program: a `while tt` around the module's bodies with
`choose` standing for the callers, over any number of CPUs or a
bounded one, under sequential consistency unless the name says TSO.
The emitted C is printed from the same statements, so the bodies are
the C's; the callers, the trusted C around them and the hardware are
not in the theorem. Bounds count model steps (one instruction of the
model's language, `model/Lang.lean`) of the agents named, not machine
instructions. Where a Guarantee or a clause of one has no theorem, the
entry says so; there is no `sorry`, no axiom and no stand-in theorem
here. Where it was not plain that a theorem backs a clause, the
clause is listed as not covered, with the reason.

The cited theorems are the headline theorems found for each
Guarantee by reading the sub-directories' INVARIANTS.md and then the
Lean; they are not every theorem of the tree that bears on it. An
omission makes this index claim less than the tree proves, never
more.

The build prints the count of each status (`#eval` at the end).
-/

namespace Guarantees

/-- How much of a Guarantee the cited theorems state. -/
inductive Status where
  | backed
  | backedInPart
  | notBacked
  deriving DecidableEq, Repr

/-- One Guarantee's entry, a row of `index`. `theorems` are the cited originals, by
name (a name that no longer resolves breaks the build). -/
structure Row where
  guarantee : String
  status : Status
  theorems : List Lean.Name
  «instance» : List String
  trusted : List String
  notCovered : List String

/-! ## 1. Memory safety

> Memory safety. Every kernel access to memory is to memory the
> accessing module owns, or that is shared with it under a protocol
> named in the owning module's INVARIANTS.md. Every allocation has
> exactly one owner at any moment and is freed exactly once, by its
> owner.
-/

open Model MemoryManagement.Frame in
/-- frame_lend.lean, `one_owner_lend`: of `progLend` (the frame
allocator's test with the hand-off lock's bodies inlined, the
kernel's lock since the hand-off switch), any number of CPUs. -/
theorem frame_one_owner {n : Nat} {s : Sys n} (h : Reach progLend (init n) s) (f : Nat)
    (hf : s.g "fowner" f ≠ 0) :
    ∃ c : Fin n, s.g "fowner" f = (s.cpu c).id + 1 ∧ ownsF (absCpuL (s.cpu c)) f ∧
      ∀ c' : Fin n, s.g "fowner" f = (s.cpu c').id + 1 → c' = c :=
  MemoryManagement.Frame.one_owner_lend h f hf

open Model MemoryManagement.Frame in
/-- frame_lend.lean, `freed_once_lend`: the free list has no repeats
and its members have owner 0. -/
theorem frame_freed_once {n : Nat} {s : Sys n} (h : Reach progLend (init n) s) :
    ∃ L : List Nat, Chain (Nxt s.g) (s.g "fhead" 0) L ∧ L.Nodup ∧ ∀ f ∈ L, s.g "fowner" f = 0 :=
  MemoryManagement.Frame.freed_once_lend h

open Model MM.Share in
/-- share.lean, `count_refs`: a frame's count is its references. -/
theorem share_count_refs {n : Nat} {s : Sys n} (h : Reach prog (init n) s) (x : Nat) (hx : x ≠ 0) :
    s.g "shared" x + s.g "live" x = s.g "dropped" x + cpuSum s.cpu (H x) + B s.g x :=
  MM.Share.count_refs h x hx

open Model MM.Share in
/-- share.lean, `freed_alone`: the CPU at a frame_free (pc 23 or 41)
holds the only reference. -/
theorem share_freed_alone {n : Nat} {s : Sys n} (h : Reach prog (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 23 ∨ (s.cpu k).pc = 41) :
    (∀ c, c ≠ k → H ((s.cpu k).l "f") (s.cpu c) = 0) ∧ H ((s.cpu k).l "f") (s.cpu k) = 1 ∧
      s.g "box" 0 ≠ (s.cpu k).l "f" :=
  MM.Share.freed_alone h k hp

open Model MemoryManagement.Boot in
/-- boot_alloc_inv.lean, `freed_once`: of the boot allocator's
program on one CPU, no page is freed twice. -/
theorem boot_freed_once {s : Sys 1} (h : Reach prog (init 1) s) (q : Nat) : s.g "freed" q ≤ 1 :=
  MemoryManagement.Boot.freed_once h q

open Model MemoryManagement.Slab in
/-- slab_lend.lean, `objects_disjoint_lend`: of the runs the callers'
discipline allows (`DReachL`: of the program with the lending
lock's bodies), no two objects in hands overlap. -/
theorem slab_objects_disjoint {n : Nat} {s : Sys n} (h : DReachL s) {c c' : Fin n} (hcc : c ≠ c')
    {o cl o' cl' : Nat} (ho : HoldsL s c o cl) (ho' : HoldsL s c' o' cl') :
    o + SZ cl ≤ o' ∨ o' + SZ cl' ≤ o :=
  MemoryManagement.Slab.objects_disjoint_lend h hcc ho ho'

open Model Threads.Alloc in
/-- thread_alloc_step.lean, `handed_once`: no thread record is in two
CPUs' hands. -/
theorem thread_handed_once {n cap : Nat} {s : Sys n} (h : Reach (prog cap) (init n) s) {c c' : Fin n}
    (hcc : c ≠ c') {t t' : Nat} (ht : Handed (s.cpu c) t) (ht' : Handed (s.cpu c') t') : t ≠ t' :=
  Threads.Alloc.handed_once h hcc ht ht'

open Model Files.Fdg in
/-- fdg_thm_lend.lean, `freed_unnamed_lend`: an open file whose count
is 0 is in no table slot (of the logical state the program stands
beside, its tables' slots the storages' words) and in no CPU's hands
(the hand-off lock's bodies). -/
theorem fd_freed_unnamed {n : Nat} {s : Sys n} (h : Reach progLend (init n) s) (x : Nat) (hx : 1 ≤ x)
    (hz : s.g "fcnt" x = 0) :
    (∃ a : Sys n, Foot.CI lmap s a ∧ ∀ j, j < SB → a.g "slot" j ≠ x) ∧
      ∀ c, x ∉ heldF (lmap.abs (s.cpu c)) :=
  Files.Fdg.freed_unnamed_lend h x hx hz

open Model Files.Fdg in
/-- fdg_lend.lean, `c_reserved_empty_lend`: a descriptor slot that is
reserved (taken by fd_reserve, not yet committed or given back) names
no file, so it holds no reference: of the table's storage's words. -/
theorem fd_reserved_empty {n : Nat} {s : Sys n} (h : Reach progLend (init n) s) (t j : Nat)
    (h0 : s.g "stor" t ≠ 0) (hj : j < s.g "cap" t) (hj' : j < 1024)
    (hr : s.g "prsv" (s.g "stor" t * 1024 + j) ≠ 0) :
    s.g "pslot" (s.g "stor" t * 1024 + j) = 0 :=
  Files.Fdg.c_reserved_empty_lend h t j h0 hj hj' hr

open Model Files.Fdg in
/-- fdg_thm_lend.lean, `reserved_alone_lend`: a reserved slot is one
CPU's: no other CPU holds it, its holder holds it once, and its mark
is set (in the logical state, whose CPUs hold what this program's
hold). -/
theorem fd_reserved_alone {n : Nat} {s : Sys n} (h : Reach progLend (init n) s) (a : Nat) {c c' : Fin n}
    (hne : c ≠ c') (hc : a ∈ heldR (lmap.abs (s.cpu c))) :
    a ∉ heldR (lmap.abs (s.cpu c')) ∧ (heldR (lmap.abs (s.cpu c))).count a = 1 ∧
      ∃ l : Sys n, Reach progA (init n) l ∧
        (∀ k, heldR (lmap.abs (s.cpu k)) = heldR (l.cpu k)) ∧ l.g "resv" a = 1 :=
  Files.Fdg.reserved_alone_lend h a hne hc

open Model Files.Fdg in
/-- fdg_thm_lend.lean, `size_read_lend`: fd_size, which select cuts its
descriptors to, answers the size the table has at its release
(FD_SMALL or FD_MAX, a table with a storage), its caller holding the
table's lock: a growth on another CPU is wholly before or after. -/
theorem fd_size_read {n : Nat} {s : Sys n} (h : Reach progLend (init n) s) (c : Fin n)
    (hp : (lmap.abs (s.cpu c)).pc = 1247) :
    (s.cpu c).l "r" = s.g "cap" ((s.cpu c).l "fdt") ∧
      ((s.cpu c).l "r" = 64 ∨ (s.cpu c).l "r" = 1024) ∧ s.g "stor" ((s.cpu c).l "fdt") ≠ 0 ∧
      s.g "owner" ((s.cpu c).l "fdt") = (s.cpu c).id + 1 :=
  Files.Fdg.size_read_lend h c hp

open Model Files.CallsFdgL in
/-- calls_fdg_inv_lend.lean, `call_live_lend`: the file a descriptor
call holds, from its test that found one to its put, has a count of
at least one: it is not freed under the call (the hand-off lock's
bodies). -/
theorem calls_call_live {n : Nat} {s : Sys n} (h : Reach progLend (init n) s) (c : Fin n)
    (hp : ml.φ (s.cpu c).pc = 733) : 1 ≤ s.g "fcnt" ((s.cpu c).l "f") :=
  Files.CallsFdgL.call_live_lend h c hp

open Model Files.CallsFdgL in
/-- calls_fdg_inv_lend.lean, `call_holds_hf_lend`: the file sys_dup or sys_fcntl
holds, from its test that found one to its put or to the store that
hands it to a slot, is held by the CPU, is not NULL, and has a count
of at least one: it is not freed under the call. -/
theorem calls_holds_hf {n : Nat} {s : Sys n} (h : Reach progLend (init n) s) (c : Fin n)
    (hp : Files.CallsFdg.holdsHf (ml.φ (s.cpu c).pc) = true) :
    (s.cpu c).l "hf" ∈ Files.Fdg.heldF (ml.abs (s.cpu c)) ∧ (s.cpu c).l "hf" ≠ 0 ∧
      1 ≤ s.g "fcnt" ((s.cpu c).l "hf") :=
  Files.CallsFdgL.call_holds_hf_lend h c hp

open Model Files.CallsFdgL in
/-- calls_fdg_inv_lend.lean, `call_holds_ab_lend`: the two files sys_pipe2 made,
from its first reserve to the first put or the first commit, through
the dispatcher's copy and the call's second half, are held by the
CPU and each has a count of at least one. -/
theorem calls_holds_ab {n : Nat} {s : Sys n} (h : Reach progLend (init n) s) (c : Fin n)
    (hp : Files.CallsFdg.holdsAB (ml.φ (s.cpu c).pc) = true) :
    (s.cpu c).l "fa" ∈ Files.Fdg.heldF (ml.abs (s.cpu c)) ∧
      (s.cpu c).l "fb" ∈ Files.Fdg.heldF (ml.abs (s.cpu c)) ∧
      1 ≤ s.g "fcnt" ((s.cpu c).l "fa") ∧ 1 ≤ s.g "fcnt" ((s.cpu c).l "fb") :=
  Files.CallsFdgL.call_holds_ab_lend h c hp

open Model Files.CallsFdgL in
/-- calls_fdg_inv_lend.lean, `resv_own_at_lend`: at each fd_commit and
fd_unreserve of sys_pipe2's three, at the store that takes the mark
away, the slot named is below FD_MAX, is marked (the table's
storage's word, which the store is to), and is held reserved by this
CPU and by no other (of the logical state the program stands beside). -/
theorem calls_resv_own {n : Nat} {s : Sys n} (h : Reach progLend (init n) s) (c : Fin n)
    (hp : ml.φ (s.cpu c).pc ∈ Files.CallsFdg.markStores) :
    (s.cpu c).l "fd" < 1024 ∧
    s.g "prsv" (s.g "stor" ((s.cpu c).l "fdt") * 1024 + (s.cpu c).l "fd") = 1 ∧
    ∃ a : Sys n, Files.CallsFdg.CJ ml s a ∧
      1 ≤ (Files.Fdg.heldR (a.cpu c)).count ((s.cpu c).l "fdt" * 1024 + (s.cpu c).l "fd") ∧
      ∀ c', c' ≠ c →
        (s.cpu c).l "fdt" * 1024 + (s.cpu c).l "fd" ∉ Files.Fdg.heldR (a.cpu c') :=
  Files.CallsFdgL.resv_own_at_lend h c hp

open Model Files.Vn in
/-- vnode_inv.lean, `freed_unnamed`: a vnode whose count is 0 is named
nowhere. -/
theorem vnode_freed_unnamed {n : Nat} {s : Sys n} (h : Reach prog (init n) s) (x : Nat) (hx : 1 ≤ x)
    (hz : s.g "vcnt" x = 0) :
    s.g "ext" x = 0 ∧ (∀ f, f < FB → s.g "fv" f ≠ x) ∧
    (∀ m, m < MB → s.g "mroot" m ≠ x ∧ s.g "mcov" m ≠ x) ∧ ∀ c, (heldV (s.cpu c)).count x = 0 :=
  Files.Vn.freed_unnamed h x hx hz

open Model Files.Vn Files.CallsVn in
/-- calls_vn_sim.lean, `freed_unnamed`: a vnode whose count is 0 is
named nowhere and held by no CPU, a CPU inside a call that takes a
vnode among them. -/
theorem vn_call_freed_unnamed {n : Nat} {s : Sys n} (h : Reach Files.CallsVn.prog (init n) s) (x : Nat)
    (hx : 1 ≤ x) (hz : s.g "vcnt" x = 0) :
    s.g "ext" x = 0 ∧ (∀ f, f < FB → s.g "fv" f ≠ x) ∧
    (∀ j, j < MB → s.g "mroot" j ≠ x ∧ s.g "mcov" j ≠ x) ∧
    ∀ c, x ∉ heldV (Files.CallsVn.m.abs (s.cpu c)) :=
  Files.CallsVn.freed_unnamed h x hx hz

open Model Files.Vn Files.CallsVn in
/-- calls_vn_sim.lean, `use_live`: the vnode a call is using
(vn_stat, vn_access, vn_readlink) is not NULL, is the one reference
in the CPU's hand, and its count is at least one. -/
theorem vn_call_use_live {n : Nat} {s : Sys n} (h : Reach Files.CallsVn.prog (init n) s) (c : Fin n)
    (hins : Files.CallsVn.progL[(s.cpu c).pc]? = some useI) :
    (s.cpu c).l "cv" ≠ 0 ∧ heldV (Files.CallsVn.m.abs (s.cpu c)) = [(s.cpu c).l "cv"] ∧
      1 ≤ s.g "vcnt" ((s.cpu c).l "cv") :=
  Files.CallsVn.use_live h c hins

open Model Proc.Mm in
/-- A failed build can take the put path before the exec mark. -/
theorem mm_exec_abort {n : Nat} (s : Sys n) (k : Fin n) (h : Inv s)
    (hp : (s.cpu k).pc = 125) :
    Inv { s with cpu := upd s.cpu k { s.cpu k with pc := 134 } } :=
  Proc.Mm.exec_abort s k h hp

open Model Proc.ExecLoad in
theorem exec_ehdr_within (n : Nat) {s : Sys n}
    (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 8) : 64 ≤ (s.cpu c).l "len" :=
  Proc.ExecLoad.ehdr_within n h c hs

open Model Proc.ExecLoad in
theorem exec_phdrs_within (n : Nat) {s : Sys n}
    (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 26) :
    1 ≤ (s.cpu c).l "phnum" ∧ (s.cpu c).l "phnum" ≤ 73 ∧
    (s.cpu c).l "phoff" + (s.cpu c).l "phnum" * 56 ≤
      (s.cpu c).l "len" :=
  Proc.ExecLoad.phdrs_within n h c hs

open Model Proc.ExecLoad in
theorem exec_field_index (n : Nat) {s : Sys n}
    (h : Reach prog (init n) s) (c : Fin n)
    (hs : 34 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 41) :
    (s.cpu c).l "i" < (s.cpu c).l "phnum" ∧ (s.cpu c).l "phnum" ≤ 73 :=
  Proc.ExecLoad.field_index n h c hs

open Model Proc.ExecLoad in
theorem exec_interp_within (n : Nat) {s : Sys n}
    (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 113) :
    let l := (s.cpu c).l
    2 ≤ l "pfsz" ∧ l "pfsz" ≤ 4096 ∧ l "poff" + l "pfsz" ≤ l "len" :=
  Proc.ExecLoad.interp_within n h c hs

open Model Proc.ExecLoad in
theorem exec_segment_interval (n : Nat) {s : Sys n}
    (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 91) :
    let l := (s.cpu c).l
    65536 ≤ l "page" ∧ l "page" = l "pva" - l "pva" % 4096 ∧
    l "page" % 4096 = 0 ∧ l "split" % 4096 = 0 ∧ l "stop" % 4096 = 0 ∧
    l "page" ≤ l "split" ∧ l "split" ≤ l "stop" ∧ l "page" < l "stop" ∧
    l "pva" + l "pmsz" ≤ l "stop" ∧
    l "stop" < l "pva" + l "pmsz" + 4096 ∧
    l "stop" ≤ 140737479958528 ∧
    (l "pfsz" = 0 ↔ l "split" = l "page") ∧
    (0 < l "pfsz" → l "pva" + l "pfsz" ≤ l "split" ∧
      l "split" < l "pva" + l "pfsz" + 4096) ∧
    l "prot" = l "pw" + 2 * l "px" ∧ l "prot" ≤ 2 :=
  Proc.ExecLoad.segment_interval n h c hs

open Model Proc.ExecLoad in
theorem exec_byte_source (n : Nat) {s : Sys n}
    (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 91) (x : Nat)
    (lo : (s.cpu c).l "page" ≤ x) (hi : x < (s.cpu c).l "split") :
    let l := (s.cpu c).l
    l "fo" % 4096 = 0 ∧ l "fo" + (x - l "page") < 18446744073709551616 ∧
    l "fo" + (x - l "page") + l "pva" = l "poff" + x :=
  Proc.ExecLoad.byte_source n h c hs x lo hi

open Model Proc.ExecLoad in
theorem exec_clipped_tail (n : Nat) {s : Sys n}
    (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 91) (x : Nat)
    (lo : (s.cpu c).l "page" ≤ x) (hi : x < (s.cpu c).l "split") :
    let l := (s.cpu c).l
    l "fo" + (x - l "page") < l "limit" ↔
      l "pfsz" = l "pmsz" ∨ x < l "pva" + l "pfsz" :=
  Proc.ExecLoad.clipped_tail n h c hs x lo hi

open Model Proc.ExecLoad in
theorem exec_set_result (n : Nat) {s : Sys n}
    (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 129) :
    (s.cpu c).l "entry" < 140737488355328 ∧
    (s.cpu c).l "end" ≤ 140737479958528 ∧
    (s.cpu c).l "phdr" < 140737479958528 ∧
    1 ≤ (s.cpu c).l "phnum" ∧ (s.cpu c).l "phnum" ≤ 73 :=
  Proc.ExecLoad.set_result n h c hs

open Model Proc.ExecLoad in
theorem exec_no_wrap (n : Nat) {s : Sys n}
    (h : Reach prog (init n) s) (c : Fin n) {ins : Instr}
    (hins : prog[(s.cpu c).pc]? = some ins) :
    InstrFits (s.cpu c) ins :=
  Proc.ExecLoad.no_wrap n h c hins

open Model Proc.Mm in
/-- proc/mm_thm.lean, `freed_clean`: an mm that is not allocated has
no count, is no group's, is in no hand and names no space. -/
theorem mm_freed_clean {n : Nat} {s : Sys n} (h : Reach prog (init n) s) {x : Nat} (hx : 1 ≤ x)
    (hf : s.g "mlive" x = 0) :
    s.g "refs" x = 0 ∧ grpOf s.g x = 0 ∧ sumR s heldM x = 0 ∧ sumR s fillM x = 0 ∧ s.g "mspace" x = 0 :=
  Proc.Mm.freed_clean h hx hf

open Model Proc.Mm in
/-- proc/mm_thm.lean, `last_put_alone`: from the count down that found
one to the free, the mm's count is zero and it is allocated, no group
names it, no hand has it, and this CPU's is the one allocation,
teardown or free of it. -/
theorem mm_last_put_alone {n : Nat} {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hc : 255 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 267) :
    s.g "refs" ((s.cpu c).l "mm") = 0 ∧ s.g "mlive" ((s.cpu c).l "mm") = 1 ∧
    grpOf s.g ((s.cpu c).l "mm") = 0 ∧ sumR s heldM ((s.cpu c).l "mm") = 0 ∧
    sumR s fillM ((s.cpu c).l "mm") = 0 ∧
    sumR s alM ((s.cpu c).l "mm") + sumR s tdA ((s.cpu c).l "mm") + sumR s tdB ((s.cpu c).l "mm") +
      sumR s ffM ((s.cpu c).l "mm") = 1 :=
  Proc.Mm.last_put_alone h c hc

open Model Proc.Mm in
/-- proc/mm_lend.lean, `lock_outlives_lend`: in the program with the
hand-off lock's bodies, a CPU inside a call of the lock (at any
instruction of an inlined adaptive_acquire or adaptive_release;
`inLockL` says it through the pc map, by no number) is at the lock
of an mm that is allocated. -/
theorem mm_lock_outlives_c {n : Nat} {s : Sys n} (h : Reach progLend (init n) s) (c : Fin n)
    (hc : inLockL (s.cpu c).pc = true) : s.g "mlive" ((s.cpu c).l "l") = 1 :=
  Proc.Mm.lock_outlives_lend h c hc

open Model Files.TmpfsDir Files.TmpfsDir.Rename in
/-- From either pair of names, the section leaves the store unchanged
or performs one replacement while preserving the tree. -/
theorem tmpfs_rename_locked (id : Nat) {g : Store} {L : Nat → List Nat}
    (ht : TOK g L) (hf : Forest g) (l : Rename.Loc) :
    Rename.Safe id g L (src l) (dst l) l Rename.locked :=
  Rename.locked_safe id ht hf l

open Model Files.TmpfsDir Files.TmpfsDir.Rename in
/-- The validated rename commit under the name lock. -/
theorem tmpfs_rename_tree (id : Nat) {g : Store} {L : Nat → List Nat} {l : Rename.Loc}
    (ht : TOK g L) (hf : Forest g) (h : Ready g L l) :
    ∃ o M, Model.Run.Ev id Rename.move g l o ∧ o.ret = false ∧ TOK o.g M ∧ Forest o.g ∧
      Replaced g L (src l) (dst l) (l "x") o.g M :=
  Rename.rename_tree id ht hf h

open Model Files.TmpfsHeld in
/-- files/tmpfs_held_thm.lean, `in_use_live`: a tmpfs vnode in use (its
count not zero) has its storage node, counted, allocated and in no
free's window. -/
theorem tmpfs_in_use_live {n : Nat} {s : Sys n} (h : Reach prog (init n) s) {x : Nat} (hx : 1 ≤ x)
    (hv : s.g "vcnt" x ≠ 0) : 1 ≤ s.g "ocnt" x ∧ s.g "nlive" x = 1 ∧ sumR s win x = 0 :=
  Files.TmpfsHeld.in_use_live h hx hv

open Model Files.TmpfsHeld in
/-- files/tmpfs_held_thm.lean, `freed_once`: at each free of a storage
node (the three last puts' and the teardown's) it is allocated, both
its counts are zero, it has no name, no hand has it, and this CPU's is
the one window on it. -/
theorem tmpfs_freed_once {n : Nat} {s : Sys n} (h : Reach prog (init n) s) (k : Fin n) {y : Nat}
    (hy : 1 ≤ y)
    (hw : ((s.cpu k).pc = 230 ∨ (s.cpu k).pc = 253 ∨ (s.cpu k).pc = 274) ∧ (s.cpu k).l "n" = y ∨
      (s.cpu k).pc = 22 ∧ (s.cpu k).l "x" = y) :
    s.g "nlive" y = 1 ∧ s.g "ocnt" y = 0 ∧ s.g "vcnt" y = 0 ∧ s.g "names" y = 0 ∧ sumR s ownH y = 0 ∧
    sumR s win y = 1 :=
  Files.TmpfsHeld.freed_once h k hy hw

open Model Files.TmpfsHeld in
/-- files/tmpfs_held_lend.lean, `name_lock_outlives_lend`: in the
program with the hand-off lock's bodies, a CPU inside a call of the
name lock (at any instruction of an inlined acquire or release of
it; `inNameLockL` says it through the pc map, by no number) is at
the lock of a mount that is there. -/
theorem tmpfs_name_lock_outlives_c {n : Nat} {s : Sys n} (h : Reach progLend (init n) s) (c : Fin n)
    (hc : inNameLockL (s.cpu c).pc) : s.g "mst" 0 ≠ 0 :=
  Files.TmpfsHeld.name_lock_outlives_lend h c hc

def memorySafety : Row where
  guarantee := "Memory safety"
  status := .backedInPart
  theorems := [``MemoryManagement.Frame.one_owner_lend, ``MemoryManagement.Frame.freed_once_lend,
    ``MM.Share.count_refs, ``MM.Share.freed_alone, ``MemoryManagement.Boot.freed_once,
    ``MemoryManagement.Slab.objects_disjoint_lend, ``Threads.Alloc.handed_once,
    ``Files.Fdg.freed_unnamed_lend, ``Files.Fdg.c_reserved_empty_lend, ``Files.Fdg.reserved_alone_lend,
    ``Files.CallsFdgL.freed_unheld_lend, ``Files.CallsFdgL.call_live_lend,
    ``Files.CallsFdgL.call_holds_hf_lend, ``Files.CallsFdgL.call_holds_ab_lend,
    ``Files.CallsFdgL.resv_own_at_lend,
    ``Files.CallsFdgC.freed_unheld_tso, ``Files.CallsFdgC.call_live_tso,
    ``Files.Vn.freed_unnamed, ``Files.CallsVn.freed_unnamed, ``Files.CallsVn.use_live,
    ``Files.CallsVn.freed_unnamed_tso, ``Files.CallsVn.use_live_tso,
    ``Files.CallsVn.path_live, ``Files.CallsVn.path_live_tso,
    ``Files.TmpfsDir.freed_unnamed, ``Files.TmpfsDir.named_live, ``Files.TmpfsDir.get_live,
    ``Files.TmpfsDir.Rename.noreplace, ``Files.TmpfsDir.Rename.same_inode, ``Files.TmpfsDir.Rename.file_counts,
    ``Files.TmpfsDir.Rename.locked_safe, ``Files.TmpfsDir.Rename.rename_tree, ``Files.TmpfsDir.Rename.climb_run,
    ``Files.TmpfsDir.record_once, ``Files.TmpfsDir.freed_unnamed_tso, ``Files.TmpfsDir.get_live_tso,
    ``Files.TmpfsPages.frame_once, ``Files.TmpfsPages.free_clean, ``Files.TmpfsPages.frame_once_tso,
    ``Files.TmpfsPages.free_clean_tso, ``Files.TmpfsPages.charge_le, ``Files.TmpfsPages.charge_le_tso,
    ``Files.TmpfsPages.capacity, ``Files.TmpfsPages.capacity_tso, ``Files.TmpfsPages.resize_reachable,
    ``Files.TmpfsPages.statfs_bounds,
    ``Proc.ExecLoad.ehdr_within, ``Proc.ExecLoad.phdrs_within,
    ``Proc.ExecLoad.field_index, ``Proc.ExecLoad.interp_within, ``Proc.ExecLoad.no_wrap,
    ``Proc.ExecLoad.segment_interval, ``Proc.ExecLoad.byte_source,
    ``Proc.ExecLoad.clipped_tail, ``Proc.ExecLoad.set_result,
    ``Proc.Mm.exec_abort,
    ``Proc.Mm.freed_clean, ``Proc.Mm.last_put_alone, ``Proc.Mm.lock_outlives_lend, ``Proc.Mm.inv_tso,
    ``Files.TmpfsHeld.in_use_live, ``Files.TmpfsHeld.freed_clean, ``Files.TmpfsHeld.freed_once,
    ``Files.TmpfsHeld.leaves_zero, ``Files.TmpfsHeld.handout_from_zero, ``Files.TmpfsHeld.quiet,
    ``Files.TmpfsHeld.teardown_counts, ``Files.TmpfsHeld.name_lock_outlives_lend,
    ``Files.TmpfsHeld.inv_tso, ``Files.TmpfsHeld.quiet_tso]
  «instance» := [
    "frame: frame_lend.lean's progLend (frame.lean's test with the hand-off lock's bodies inlined by its contract: the kernel's lock since the hand-off switch, PEB-1144), any n CPUs, SC; each CPU's thread gets frame cpu+1 at birth, then allocates or frees at random (NFRAMES := 4 is defined, the theorems do not name it)",
    "share: share.lean's prog, any n CPUs, SC, frames 1..NF with NF := 3 in the test",
    "boot: boot_alloc.lean's prog on one CPU (Sys 1), whatever the memory map's entries and the module's range",
    "slab: slab_lend.lean's progLend (slab.lean's test with the hand-off lock's bodies inlined), any n CPUs, NFR := 1024 frames, reachability only by steps `Allowed` admits (DReachL)",
    "thread records: thread_alloc.lean's prog, any n CPUs, any cap on threads, NREC := 64",
    "open files and reserved descriptors: fdg_lend.lean's progLend, fdg.lean's test with the hand-off lock's bodies inlined (the table that grows once from FDSMALL := 64 slots to FDMAX := 1024, its slots the words of a storage the table names; the text fd.c is emitted from), any n CPUs, NT := 3 tables, NS := 4 storages, NF := 3 files; a slot and a mark are said of the storage's words or of the logical state the program stands beside (fdg_vinv.lean's sim, fdg_lend.lean's refines_lend); a CPU holds at most two slots reserved at once, both in its own table",
    "a file inside a descriptor call: calls_fdg_lend.lean's progLend, calls_fdg.lean's test with the hand-off lock's bodies inlined (sys_read, sys_write, sys_getdents64, sys_lseek, sys_fstat, sys_ioctl, sys_close, sys_dup, sys_dup2, sys_dup3, sys_openat, sys_fcntl and sys_pipe2 with its two second halves as emitted, the table's calls and file_put given fdg.lean's bodies, pipe_create the making of two files, file_open_vnode the making of one, the other primitives any answer; with a round of fdg.lean's test), any n CPUs, SC (refined to the test over the lock's specification and composed with calls_fdg_sim.lean's simulation); the two x86-TSO theorems cited (freed_unheld_tso, call_live_tso) are of calls_fdg_inv_tab.lean's progR, the same test over the PREVIOUS lock's bodies (concurrency/adaptive.lean's, which the kernel linked before the lending switch), by fdg_foot.lean's footprint through calls_fdg_tso.lean's check: not of the kernel's lock since the switch (PEB-1125, part 2)",
    "vnodes: vnode.lean's prog, any n CPUs, NV := 3, NF := 3, NM := 2, no lock; its test's lookup is vfs.c's vfs_lookup and vfs_lookup_root by their references and its path operation vfs.c's vfs_path_of by its (read against the C, not emitted); the frames of the symbolic links a walk follows are one local of the CPU, a stack by vfs.c's contract (vnode_prims.h)",
    "a vnode inside a call: calls_vn.lean's prog (sys_stat, sys_faccessat, sys_readlinkat, sys_chdir, sys_openat and sys_getcwd as emitted, resolve and start_dir inside them, made with the test's hands empty; vnode.c's functions, vfs_lookup and vfs_path_of given vnode.lean's test's own operations, fd_file, fd_install, fscontext_set_cwd and fscontext_cwd bodies in that test's vocabulary (descriptors and contexts are the counts fext and ext there), the tests and the uses any answer; with a round of vnode.lean's test), any n CPUs, SC, and x86-TSO as stated (the only plain stores are sys_getcwd's two to the caller's word len, which no instruction reads: model/Erase.lean's ReachT_dead)",
    "a tmpfs's names: tmpfs_dir.lean's prog (lookup, insert, remove, the next record below a cookie, root, parent and orphan as emitted, over the adaptive lock's specification, and a test that calls them with any name and any node), any n CPUs, SC and x86-TSO, NV := 3 nodes, NE := 3 records, NN := 2 names; a name and a directory's parent word each hold a reference to their node, so a node is released only when no name, parent word or other holder references it; the kernel's mkdir, rmdir and final release call the directory paths (w2d)",
    "a tmpfs file's frames: tmpfs_pages.lean's prog (find, make, detach, zero, cut, free and resize as emitted, each node's lock by its specification, and a test over any node and any page), any n CPUs, SC and x86-TSO, NF := 4 frames, NN := 2 nodes, TMPFS_SLOTS symbolic; a frame is in at most one slot, root word or hand, and a freed index leaves none of its frames in a slot. Used, room and private reservations sum to the changing limit, even with concurrent resizes. A one-CPU TSO run grows, charges and shrinks",
    "exec_load.lean walks arbitrary ELF fields on any CPU. The interpreter read fits the file and buffer. The request at pc 91 partitions the rounded segment and selects the file offset and clipping limit. The mm invariant also survives a failed build before the mark (pc 125 to 134).",
    "the mm's record: mm.lean's prog (mm_new, mm_fork, mm_get and mm_put as emitted, the mm's lock by the adaptive lock's specification, and a test that stands for the callers: init, a thread taken up, a memory call, clone of each kind and a clone that fails, exec's switch, the exit), any n CPUs, SC and x86-TSO (the program has no plain store), NM := 3 mms, NS := 3 spaces, NG := 3 groups; lock_outlives_lend is of mm_lend.lean's progLend, the same with the hand-off lock's bodies inlined, SC",
    "tmpfs rename: the sequential section under the name lock (tmpfs_dir_rename_check.lean), from TOK and Forest, the same three-record bound as tmpfs_dir. The exact errno, concurrent reference counts and lock composition are outside this theorem.",
    "a tmpfs's nodes in use: tmpfs_held.lean's prog (tmpfs_hand_out, tmpfs_held_release and tmpfs_held_busy as emitted, the name lock and the mount lock by the adaptive lock's specification, vnode_put of a storage node by its body, and a test that stands for the callers: the mount made and published or refused, a walk's crossing, lookup, create, link, unlink, duplicate, the puts, an unmount to its answer and the teardown), any n CPUs, SC and x86-TSO (the program has no plain store), NV := 3 nodes, one mount at a time; name_lock_outlives_lend is of tmpfs_held_lend.lean's progLend, the same with the hand-off lock's bodies inlined, SC"]
  trusted := [
    "memory_management/page_alloc/frame_prims.h (frame_bad_free panics on a second free)",
    "files: tmpfs.c (the records' and nodes' kmalloc and kfree, the frames' zeroing and freeing, the vnode operations, initial quota, remount serialization, inode accounting and statfs sampling) and the core's paths to a writable filesystem in vfs.c, calls.c and exec.c: arch/x86_64/INVARIANTS.md, \"files/tmpfs.c\"; that release, which frees a node's frames and record, is called at the vnode count's zero and nowhere else is vnode.c's text and tmpfs.c's, read: the tmpfs's count, the vnode module's and the index's are three equations, not one",
    "arch/x86_64/INVARIANTS.md, boot_map.c and boot_alloc_prims.h entries (boot_frame_release is frame_free)",
    "files: fd_alloc.c and the callers (clone, exec, open, close in calls.c and proc.c), trusted per fdg.lean's header",
    "files: vfs.c's vfs_lookup, vfs_lookup_root and vfs_path_of (hand-written; vnode.lean's lkHead and pathOf are their text by its references, read), vfs.c's walk_init, walk_push, walk_pop and walk_drop (the walk's frames: a stack of at most SYMLINK_MAX links, each with the reference its push was given), its walk_link, walk_last and walk_wants_dir (touch no count), and calls.c's tests and uses of a vnode (touch no count: vncall_prims.h, resolve_prims.h, cwdcall_prims.h, opencall_prims.h)",
    "share.lean, Assumptions: frame_alloc and frame_free are modelled as a CAS and an exchange on a ghost `live` word",
    "exec.c supplies the header fields. sys.c splices the VMAs and installs private pages from filesystem reads. The C storage and its correspondence to the model remain trusted.",
    "proc: mm_alloc.c (the record's kmalloc and kfree, the copy of the bookkeeping) and the callers in proc.c, exec.c and sys.c, which are the test of mm.lean by reading: arch/x86_64/INVARIANTS.md, \"proc/mm_alloc.c\"; proc/INVARIANTS.md, \"The mm's count\", lists what each must keep",
    "tmpfs: files/tmpfs.c's operations, files/vfs.c's mount and unmount and the emitted vnode.c and mtabd.c, which are the test of tmpfs_held.lean by reading: arch/x86_64/INVARIANTS.md, \"The count of uses\"; files/INVARIANTS.md, \"A tmpfs's busy answer is a count\", Relies on"]
  notCovered := [
    "The first sentence (every kernel access is to memory the module owns or shares under a named protocol) has no theorem: no module's theorem is about the accesses of the whole kernel, and the trusted C, assembly and the callers are outside every program cited.",
    "A create or an unlink by path on a tmpfs: files/tmpfs_path.lean's create_names and unlink_names join the walk to the parent's answer (files/parent_inv.lean's parent_arrives, PLAN.md's g6, proved) to the directory's insert_sees and remove_sees, each of its own program's run; that files/calls.c hands the one's answer to the other, and decides the empty name, the dots and a slash after the name as the reference kernel does, is trusted C, judged by user/t_tmpfs.c. Cited by no row.",
    "\"Freed exactly once, by its owner\" is stated for frames as a free list without repeats whose members have owner 0; that a second frame_free is refused is the trusted panic in frame_prims.h, and that the freer is the owner is not a conclusion of freed_once.",
    "The slab's theorems hold only of runs its callers' discipline allows (DReachL/Allowed), a hypothesis on the callers that no theorem discharges, and the slab's frames are not joined to frame.lean's program by any proved simulation (memory_management/INVARIANTS.md).",
    "Each allocator is proved of its own test program with `choose` standing for its callers; that the kernel's callers keep each allocator's preconditions (a holder shares, a caller frees only what it holds) is not proved.",
    "The copy-on-write and address-space frame counts (vm/cow*.lean) are of a model not yet emitted (vm/INVARIANTS.md) and are not cited here.",
    "Kernel stacks, the process table's records (proc_table_step's free_owned is over the lock's specification only), page tables and the kernel virtual area's runs are not cited; their theorems, where they exist, are not composed with these.",
    "The theorems are under sequential consistency; TSO forms exist for several (frame_tso, share's _tso, fdg_tso, thread_alloc_tso) and are not cited. Those of a program with the adaptive lock's bodies inlined (frame_tso, fdg_tso, calls_fdg_tso and the like) are of the PREVIOUS lock's bodies, not of the hand-off lock the kernel links since PEB-1144 (nor of the lending lock it linked from PEB-1099): under the hand-off bodies the clients' theorems are sequential consistency only (PEB-1125, part 2)."]

/-! ## 2. Isolation

> Isolation. A user thread can read or write only memory mapped in its
> own address space with the corresponding permission. A user thread
> can affect kernel state only through kernel entries.
-/

open VM.Prot in
/-- space_prot.lean, `permOfWord_wordOf`: the entry a protection code
is encoded as reads back, through the model of the walker's reading,
as that code's permission. -/
theorem prot_word_reads_back (a prot : Nat) (ha : Addr a) (hp : Code prot) :
    permOfWord (wordOf a prot) = permOfProt prot :=
  VM.Prot.permOfWord_wordOf a prot ha hp

open Model VM.Space in
/-- space_lend.lean, `unmap_clean_lend`: when space_unmap_run returns
its run (its pc's image under the hand-off contract's pc map is the
abstract program's 72), each of its frames is in no CPU's TLB and in
no table. -/
theorem space_unmap_clean {n : Nat} {s : Sys n} {st : VM.St KPage Nat (Fin n)} (h : CReachL s st)
    (k : Fin n) (hp : lmap.φ (s.cpu k).pc = 72) :
    (∀ j, j < (s.cpu k).l "n" →
      (∀ c p, ¬ st.tlb c p (.frame ((s.cpu k).l "va" + j))) ∧
      (∀ P i, st.mem P i ≠ some (.frame ((s.cpu k).l "va" + j)))) ∧
    chainOf s.g ((s.cpu k).l "head") ((s.cpu k).l "n") = runDown (s.cpu k).id ((s.cpu k).l "n") :=
  VM.Space.unmap_clean_lend h k hp

open Model VM.Space in
/-- space_lend.lean, `trim_clean_lend`: when space_trim's cross-call has
returned (its pc's image is the abstract program's 219), before the
frame of the page table it detached
goes back to the allocator, the table is in no CPU's TLB at any path
(a paging-structure entry is the pair at the table's own path) and
no table names it (PLAN.md, m3b). -/
theorem space_trim_clean {n : Nat} {s : Sys n} {st : VM.St KPage Nat (Fin n)} (h : CReachL s st)
    (k : Fin n) (hp : lmap.φ (s.cpu k).pc = 219) :
    (∀ c p, ¬ st.tlb c p (.utab ((s.cpu k).id + 1))) ∧ (∀ P i, st.mem P i ≠ some (.utab ((s.cpu k).id + 1))) :=
  VM.Space.trim_clean_lend h k hp

/-- tlb_untouched.lean, `untouched_reach`: an empty entry of a space's
user half, with no operation in flight on that half, is at no path
of the cache of a CPU that has the space loaded, in every state
reached from one with the invariant and `Own`. It is why the first
touch of an untouched page (vm/space.c; PLAN.md, m5b) flushes
nothing. -/
theorem tlb_untouched_uncached {Page Space Cpu : Type} {st0 st : VM.St Page Space Cpu}
    (h : VM.Reach st0 st) (I0 : VM.Inv st0) (O0 : VM.Own st0) (S : Space) (q : VM.Path) (j : Nat)
    (P : Page) (hP : st.parent S q j = some P) (he : st.mem P j = none)
    (hu : ¬ st.split ≤ VM.hd q j) (ho : st.ops (.user S) = none)
    (c : Cpu) (hc : st.cr3 c = S) (r : VM.Path) (x : Page) : ¬ st.tlb c (q ++ [j] ++ r) x :=
  VM.untouched_reach h I0 O0 S q j P hP he hu ho c hc r x

open Model VM.Mremap in
/-- mremap_lend.lean, `move_run_pre_publish_clean_lend`: when `space_move_run`
(with the hand-off lock's bodies inlined) finishes its fence and SMP TLB
shootdown (`lmap.φ (s.cpu k).pc = 92`), before publishing any destination PTE,
every frame of CPU `k`'s run is in no CPU's TLB at any path and in no table. -/
theorem mremap_pre_publish_clean {n : Nat} {s : Sys n} {st : VM.St MPage Nat (Fin n)}
    (h : CReachL s st) (k : Fin n) (hp : lmap.φ (s.cpu k).pc = 92) :
    ∀ j, j < 2 →
      (∀ c p, ¬ st.tlb c p (.frame (frameOf k.val j))) ∧
      (∀ P i, st.mem P i ≠ some (.frame (frameOf k.val j))) :=
  VM.Mremap.move_run_pre_publish_clean_lend h k hp

open Model VM.Mremap in
/-- mremap_lend.lean, `move_run_shootdown_clean_lend`: when `space_move_run`
(with the hand-off lock's bodies inlined) is about to release `S->lock` and
return (`lmap.φ (s.cpu k).pc = 106`), every old PTE and scratch slot is zero,
every new PTE holds the exact conserved valid word (W^X, COW, PROT_NONE, lazy),
and no CPU holds any TLB entry at the old virtual path. -/
theorem mremap_shootdown_clean {n : Nat} {s : Sys n} {st : VM.St MPage Nat (Fin n)}
    (h : CReachL s st) (k : Fin n) (hp : lmap.φ (s.cpu k).pc = 106) :
    ∀ j, j < 2 →
      s.g "pte" ((s.cpu k).l "old_va" + j) = 0 ∧
      s.g "move_saved" (((s.cpu k).id + 1) * 16 + j) = 0 ∧
      s.g "pte" ((s.cpu k).l "new_va" + j) = wordOf (s.cpu k) j ∧
      ValidWord (wordOf (s.cpu k) j) ∧
      (∀ c x, ¬ st.tlb c [0, (s.cpu k).l "old_va" + j] x) ∧
      (isPresent (wordOf (s.cpu k) j) →
        st.mem (.utab (k.val + 1)) ((s.cpu k).l "new_va" + j) = some (.frame (frameOf k.val j)) ∧
        st.perm (.utab (k.val + 1)) ((s.cpu k).l "new_va" + j) = wordPerm (wordOf (s.cpu k) j)) :=
  VM.Mremap.move_run_shootdown_clean_lend h k hp

open Model Model.Seq VM.Mremap in
/-- vm/mremap.lean, `movePages_correct`: `space_move_pages` either moves every
page in `[old_va, old_va + npages)` to `[new_va, new_va + npages)` with old
TLBs flushed, or on mid-move OOM rolls back every moved batch to `old_va` with
destination TLBs flushed and destination empty, touching nothing outside the
two ranges. -/
theorem mremap_pages_correct (id : Nat) (g0 : Store) (l0 : Loc)
    (hdisj : l0 "old_va" + l0 "npages" ≤ l0 "new_va" ∨
             l0 "new_va" + l0 "npages" ≤ l0 "old_va")
    (hempty : ∀ j, j < l0 "npages" → g0 "pte" (l0 "new_va" + j) = 0) :
    ∃ N, Tr (fun _ _ => none) id N
      (fun g l => g = g0 ∧ l = l0)
      movePages
      (fun g l =>
        (l "ok" ≠ 0 →
          ∀ j, j < l0 "npages" →
            g "pte" (l0 "new_va" + j) = g0 "pte" (l0 "old_va" + j) ∧
            g "pte" (l0 "old_va" + j) = 0 ∧
            (g0 "pte" (l0 "old_va" + j) ≠ 0 → g "tlb" (l0 "old_va" + j) = 0)) ∧
        (l "ok" = 0 →
          ∀ j, j < l0 "npages" →
            g "pte" (l0 "old_va" + j) = g0 "pte" (l0 "old_va" + j) ∧
            g "pte" (l0 "new_va" + j) = 0 ∧
            (j < l "off" → g0 "pte" (l0 "old_va" + j) ≠ 0 →
              g "tlb" (l0 "new_va" + j) = 0)) ∧
        (∀ a, ¬ (l0 "old_va" ≤ a ∧ a < l0 "old_va" + l0 "npages") →
              ¬ (l0 "new_va" ≤ a ∧ a < l0 "new_va" + l0 "npages") →
              g "pte" a = g0 "pte" a)) :=
  VM.Mremap.movePages_correct id g0 l0 hdisj hempty

open Proc.Mremap in
/-- proc/mremap.lean, `validate_fixed_disjoint`: every `MREMAP_FIXED` request
accepted by `mremap_validate` has strictly disjoint source and destination
ranges. -/
theorem mremap_fixed_disjoint {oldAddr oldSize newSize flags newAddr : Nat}
    (hvalid : validateSpec oldAddr oldSize newSize flags newAddr = 0)
    (hfixed : flags = 3 ∨ flags = 7) :
    oldAddr + pageUp oldSize ≤ newAddr ∨ newAddr + pageUp newSize ≤ oldAddr :=
  Proc.Mremap.validate_fixed_disjoint hvalid hfixed

open Proc.Mremap in
/-- proc/mremap.lean, `rmap_move_preserves`: moving a file-backed VMA while
inheriting its sweep epoch preserves `Rmap.Balanced` and truncate-sweep
coverage. -/
theorem mremap_rmap_move_preserves {s : Rmap.State} (r : Rmap.Reach s)
    (x : Rmap.Link) (xs : List Rmap.Link) (h : s.links = x :: xs) :
    Rmap.Balanced s ∧
    (s.phase = .sweep → x.seen = true → x.entry = .absent) :=
  Proc.Mremap.rmap_move_preserves r x xs h

def isolation : Row where
  guarantee := "Isolation"
  status := .backedInPart
  theorems := [``VM.Prot.permOfWord_wordOf, ``VM.Space.unmap_clean_lend, ``VM.Space.trim_clean_lend,
               ``VM.untouched_reach, ``VM.Mremap.move_run_pre_publish_clean_lend,
               ``VM.Mremap.move_run_shootdown_clean_lend, ``VM.Mremap.movePages_correct,
               ``Proc.Mremap.validate_fixed_disjoint, ``Proc.Mremap.rmap_move_preserves]
  «instance» := [
    "space_prot: any address a with Addr a and any protection code (Code: 0, 1, 2, 4 or 8)",
    "space_lend: space.lean's test with the hand-off lock's bodies inlined (progLend) joined to vm/tlb.lean's generalized TLB (CReachL), any n CPUs, SC",
    "mremap_lend: vm/mremap.lean's space_move_run test with the hand-off lock's bodies inlined (progLend) joined to vm/tlb.lean's generalized TLB (CReachL), any n CPUs, SC; plus space_move_pages multi-batch + OOM rollback (model/Seq.lean) and proc/mremap.lean argument validation, VMA transition planning, and Rmap sweep-debt preservation",
    "tlb_untouched: vm/tlb.lean's machine alone, any state reached from one with Inv and Own (own_of_empty: no CPU has cached anything); no program is joined to it, the kernel's stores of and over an untouched word being vm/space.c's, by hand"]
  trusted := [
    "arch/x86_64/INVARIANTS.md, hal/mmu.c and hal/page.h entries, and the page-walk lines (vm/tlb.lean's fill, join, load, map, unmap)",
    "arch/x86_64/INVARIANTS.md, vm/mremap_prims.h, and proc/sys.c's sys_mremap glue around the emitted vm/mremap.c and proc/mremap.c",
    "vm/space_prot.lean's header: the bit encoding is hal/mmu.h's and the walker reads it as the architecture does"]
  notCovered := [
    "No theorem states that a user thread's accesses are confined to its own address space: that is the MMU's, through the hardware lines of arch/x86_64/INVARIANTS.md, and the user half's contents are written by trusted vm/space.c steps (copy-on-write, fault-in) besides the emitted runs.",
    "permOfWord does not read the user/supervisor bit (bit 2): no cited theorem says a user mapping has it set or a kernel mapping has it clear, so the split between the halves is not stated.",
    "unmap_clean_lend is about a run being unmapped; that a space's tables name only its own frames, and that another space's frames are never mapped in it, are not stated by a cited theorem.",
    "trim_clean_lend is of the model's one table below a space's root; that the HAL's detach of a page table and of the tables above it (hal/mmu.c, mmu_utables_detach, trusted) is that step at each level, and that its caller holds the space's one mm lock, which keeps the fork's walk and every mapper out whichever group they are of (proc/mm.c's mm_fork, emitted from proc/mm.lean, holds it across the walk; proc/sys.c's calls, trusted), are read, not proved. proc/mm_calls.lean proves of a model of the callers, read from proc/sys.c and not emitted, under sequential consistency, that with that one lock no call reaches a panic or runs space_protect or space_unmap_run on an untouched entry; the emitted two still take an untouched word to name a frame.",
    "\"Affect kernel state only through kernel entries\" has no theorem: it rests on the privilege levels, the IDT and the system-call MSRs, all trusted (arch/x86_64/INVARIANTS.md, hal/idt.c, hal/gdt.c, hal/user.c)."]

/-! ## 3. Privilege

> Privilege. User code never executes at supervisor privilege. The
> kernel never executes instructions fetched from user-mapped memory,
> and dereferences a user-supplied address only at a user-access
> site, after checking that it lies in the user half of the current
> address space.
-/

open Model Arch.Sigreturn in
/-- sigreturn.lean, `restore_user`: the context rt_sigreturn hands to
`sigctx_enter` (pc 26) has rip below USER_TOP, ring 3's selectors, IF
and bit 1 set, IOPL 0, and of the user's flags only FIX_EFLAGS. -/
theorem sigreturn_restore_user (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 26) :
    (s.cpu c).l "rip" < 140737488355328 ∧ (s.cpu c).l "cs" = 35 ∧ (s.cpu c).l "ss" = 27 ∧
    (s.cpu c).l "fl" < 2 ^ 22 ∧
    bit ((s.cpu c).l "fl") 9 = 1 ∧ bit ((s.cpu c).l "fl") 1 = 1 ∧
    bit ((s.cpu c).l "fl") 12 = 0 ∧ bit ((s.cpu c).l "fl") 13 = 0 ∧
    bit ((s.cpu c).l "fl") 17 = 0 ∧
    bit ((s.cpu c).l "fl") 19 = 0 ∧ bit ((s.cpu c).l "fl") 20 = 0 ∧
    bit ((s.cpu c).l "fl") 3 = 0 ∧ bit ((s.cpu c).l "fl") 5 = 0 ∧
    bit ((s.cpu c).l "fl") 15 = 0 ∧
    (∀ k, k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 10 ∨ k = 11 ∨ k = 16 ∨ k = 18 →
      bit ((s.cpu c).l "fl") k = bit ((s.cpu c).l "raw") k) ∧
    bit ((s.cpu c).l "fl") 21 = bit ((s.cpu c).l "cur") 21 ∧
    bit ((s.cpu c).l "fl") 14 = bit ((s.cpu c).l "cur") 14 :=
  Arch.Sigreturn.restore_user n h c hs

open Arch.Uaccess in
/-- uaccess_table.lean, `image_complete`: the fix-up table's sites are
exactly the image's REP MOVSB instructions, each landing on the next. -/
theorem uaccess_image_complete : Complete image :=
  Arch.Uaccess.image_complete

open Arch.Uaccess in
/-- uaccess_table.lean, `touch_is_site`: on a machine whose table is
complete, a step that reads or writes memory is at a site. -/
theorem uaccess_touch_is_site {E : Env} {I : Image} {m m' : Machine} (C : Complete I)
    (hs : Step E I m m') (ht : m'.rd ≠ m.rd ∨ m'.wr ≠ m.wr) : m.pc ∈ I.table.map (·.1) :=
  Arch.Uaccess.touch_is_site C hs ht

open Arch.Uaccess in
/-- uaccess.lean, `copy_safe`: a copy routine entered with a checked
range does not panic, reads only the source range, writes only the
destination range and changes no other byte. -/
theorem uaccess_copy_safe {E : Env} {I : Image} {b n src dst k : Nat} {m0 : Nat → Nat}
    {m m' : Machine} (R : Routine I b) (P : Pre E src dst n) (he : Entry b n src dst m0 m)
    (hr : Run E I k m m') :
    m'.st ≠ .panicked ∧ (∀ a ∈ m'.rd, src ≤ a ∧ a < src + n) ∧
    (∀ a ∈ m'.wr, dst ≤ a ∧ a < dst + n) ∧
    (∀ a, ¬ (dst ≤ a ∧ a < dst + n) → m'.mem a = m0 a) :=
  Arch.Uaccess.copy_safe R P he hr

open Model Syscall.Dispatch in
/-- dispatch.lean, `write_checked`: at write's site the range handed
to the file layer is inside the user half (T = USER_TOP = 2^47). -/
theorem dispatch_write_checked (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = siteWrite) : (s.cpu c).l "p" + (s.cpu c).l "n" ≤ 140737488355328 :=
  Syscall.Dispatch.write_checked n h c hs

open Model Syscall.DispatchCopy in
/-- dispatch_copy.lean, `copies_stay`: at every site of the dispatcher
that hands a user range on, a copy the HAL makes inside it stays in it. -/
theorem dispatch_copies_stay (n : Nat) {s : Sys n} (h : Reach Syscall.Dispatch.prog (init n) s)
    (c : Fin n) {σ : Site} (hσ : σ ∈ sites) (hpc : (s.cpu c).pc = σ.pc) : Stays σ (s.cpu c) :=
  Syscall.DispatchCopy.copies_stay n h c hσ hpc

open Model Arch.Uaccess Syscall in
/-- ucopy_sites.lean, `prim_copy_in`: the emitted copy-in bodies ask
the HAL only for ranges inside the range the dispatcher checked. -/
theorem ucopy_prim_copy_in (n : Nat) {s : Sys n} (h : Reach Syscall.Dispatch.prog (init n) s)
    (c : Fin n) {σ : DispatchCopy.Site} (hσ : σ ∈ DispatchCopy.sites) (hpc : (s.cpu c).pc = σ.pc)
    (hdir : σ.dir = .fromUser)
    (n' : Nat) {r : Sys n'} (hr : Reach Syscall.Ucopy.prog (init n') r) (c' : Fin n')
    {τ : Ucopy.Site} (hτ : τ ∈ Ucopy.sites) (hpc' : (r.cpu c').pc = τ.pc)
    (hb : UcopySites.Bound σ τ (s.cpu c) (r.cpu c')) :
    (σ.base (s.cpu c) ≤ (r.cpu c').l "u" ∧
     (r.cpu c').l "u" + (r.cpu c').l "len" ≤ σ.base (s.cpu c) + σ.len (s.cpu c) ∧
     (r.cpu c').l "u" + (r.cpu c').l "len" ≤ USER_TOP ∧ (r.cpu c').l "len" ≤ τ.cap) ∧
    UcopySites.SafeIn (σ.base (s.cpu c)) (σ.base (s.cpu c) + σ.len (s.cpu c))
      ((r.cpu c').l "u") ((r.cpu c').l "len") :=
  Syscall.UcopySites.prim_copy_in n h c hσ hpc hdir n' hr c' hτ hpc' hb

def privilege : Row where
  guarantee := "Privilege"
  status := .backedInPart
  theorems := [``Arch.Sigreturn.restore_user, ``Arch.Uaccess.image_complete,
    ``Arch.Uaccess.touch_is_site, ``Arch.Uaccess.copy_safe, ``Syscall.Dispatch.write_checked,
    ``Syscall.DispatchCopy.copies_stay, ``Syscall.UcopySites.prim_copy_in]
  «instance» := [
    "sigreturn: sigreturn.lean's prog (signal_frame_restore in a loop), any n CPUs, any frame a user hands back",
    "uaccess: the copy machine of uaccess.lean, one CPU, for the emitted image of uaccess_site.S (16 instructions, two sites); copy_safe for any routine, entry and checked range (Pre)",
    "dispatch: dispatch.lean's prog (the system-call dispatcher in a loop, arguments chosen), any n CPUs, SC",
    "ucopy: ucopy.lean's prog (the emitted copy bodies) beside the dispatcher's, joined by the hypothesis Bound"]
  trusted := [
    "arch/x86_64/INVARIANTS.md, hal/uaccess_site.S, hal/user.c (uaccess_copy_in/out call the routines with the user's own range), hal/entry.S and hal/trap.c entries",
    "arch/x86_64/INVARIANTS.md, hal/signal.c (sigctx_enter writes the four words as given; a ring-3 frame with them is safe to return through)",
    "syscall/dispatch.lean's header: the copy primitives move bytes through a site and return the count not copied; the HAL hands the registers unchanged",
    "syscall/ucopy_sites.lean: Bound (a body runs with the arguments the call text passes) and KBuf (the kernel buffer is the thread's own and mapped), hypotheses",
    "the hardware lines for SMAP, STAC/CLAC and REP MOVSB's restartable iteration (uaccess.lean's Step and Acc)"]
  notCovered := [
    "\"User code never executes at supervisor privilege\" has no theorem: it is the CPU's privilege mechanism and the trusted GDT, IDT and syscall MSR set-up.",
    "Only rt_sigreturn's context is proved to be a ring-3 context; exec's first context, clone's, signal delivery's and the system-call return's (entry.lean's user_path takes ring 3 as a hypothesis) are not stated by a cited theorem.",
    "\"Never executes instructions fetched from user-mapped memory\" has no theorem (SMEP and NX on the kernel side are set by trusted hal/mmu.c).",
    "That no kernel instruction outside the sites touches user memory is proved of the copy machine's own instructions only; for the rest of the kernel it is the dispatcher's lists of call texts (calls_eq, prims_eq, syntactic) and inspection of the trusted callers.",
    "The check is proved of the dispatcher's sites and the emitted copy bodies; trusted system-call bodies in C (proc/sys.c, files/calls.c and the rest) that call the primitives directly are inspected, not proved.",
    "\"The user half of the current address space\" is stated as an address below USER_TOP; that the tables loaded are the current thread's space is trusted (hal/user.c's note in uaccess.lean's header)."]

/-! ## 4. Kernel entries terminate

> Kernel entries terminate. Every kernel entry ends, in a number of
> steps bounded by a constant plus the sizes of the arguments it was
> given, excluding time spent in a named wait state. There is no path
> by which the kernel spins or loops indefinitely at supervisor
> privilege.
-/

open Arch.Uaccess in
/-- uaccess.lean, `copy_bounded`: a copy routine entered with a
checked range of n bytes returns within n + COPY_STEPS (8) steps of
the copy machine. -/
theorem uaccess_copy_bounded {E : Env} {I : Image} {b n src dst k : Nat} {m0 : Nat → Nat}
    {m m' : Machine} (R : Routine I b) (P : Pre E src dst n) (he : Entry b n src dst m0 m)
    (hr : Run E I k m m') : k ≤ n + COPY_STEPS :=
  Arch.Uaccess.copy_bounded R P he hr

open Model Arch.UaccessWrap in
/-- uaccess_wrap.lean, `raw_calls_bounded`: a copy out retries the raw
copy at most UACCESS_COW_TRIES times. -/
theorem wrap_raw_calls_bounded (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    ((s.cpu c).pc = siteRawOut → (s.cpu c).l "calls" ≤ 4) ∧
    ((s.cpu c).pc = siteDone → (s.cpu c).l "calls" ≤ 5) :=
  Arch.UaccessWrap.raw_calls_bounded n h c

open Model Files.Vn in
/-- vnode_path.lean, `up_bounded`: once a reader of the mount table
has answered NULL in the walk up through the mounts (`upRank` not
zero), the CPU takes at most UP_TAIL (6) more steps of its own
before it is out of the loop. -/
theorem vnode_up_bounded {n : Nat} {s0 s : Sys n} (k : Fin n) (hr : Reach Files.Vn.prog s0 s)
    {σ : Trace n} {c : Nat}
    (ha : Awaited Files.Vn.prog (fun s => 0 < upRank (s.cpu k)) (fun _ j => j = k) s σ c) :
    c ≤ UP_TAIL :=
  Files.Vn.up_bounded k hr ha

open Model Arch.UaccessWrap in
/-- uaccess_wrap.lean, `raw_in_calls_bounded`: a copy in, a loop too
since PLAN.md's m5b (a page not yet touched is faulted in and the
copy made again), retries the raw copy at most UACCESS_COW_TRIES
times. -/
theorem wrap_raw_in_calls_bounded (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    ((s.cpu c).pc = siteRawIn → (s.cpu c).l "calls" ≤ 4) ∧
    ((s.cpu c).pc = siteInDone → (s.cpu c).l "calls" ≤ 5) :=
  Arch.UaccessWrap.raw_in_calls_bounded n h c

open Model Files.Walk in
/-- walk_run.lean, `climb_again_needs_mount`: in a run of
files/walk.lean's program on the CPUs of `Wk` and files/mtabd.lean's
on the others, a vnode `d` that a record covers at instant `a` (what
a crossing up answered) is a record's root at a later instant `b`
(what the climb's next pass needs to cross again) only if a step
between is mount_add's store of that root. -/
theorem walk_climb_needs_mount {n : Nat} {Wk : Fin n → Prop} [DecidablePred Wk] {S : Nat → Sys n}
    (hr : IsRunC Wk S) (hI : InvC Wk (S 0)) {a b m1 m2 d : Nat} (hab : a ≤ b) (hd : d ≠ 0)
    (hc : (S a).g "mcov" m1 = d) (hroot : (S b).g "mroot" m2 = d) :
    ∃ t i v, a ≤ t ∧ t < b ∧ ¬ Wk i ∧ ((S t).cpu i).pc = 162 ∧
      S (t + 1) = step Files.Mtabd.prog (S t) i v ∧ (S (t + 1)).g "mroot" m2 = d :=
  Files.Walk.climb_again_needs_mount hr hI hab hd hc hroot

open Model Files.TmpfsOpts in
/-- The tmpfs mount parser has finished by its linear bound and its
return word and output record agree with the byte grammar. -/
theorem tmpfs_options_answer (g : Store) (c : Cpu) (bs : List Nat) (hpc : c.pc = 0)
    (len : c.l "len" = bs.length) (bytes : Bytes g (c.l "s") bs) :
    let r := Files.Path.run prog ((c.l "len" + 2) * optsW + optsC) (g, c, [])
    r.2.1.pc = progN ∧ output r.1 (c.l "o") (r.2.1.l "err") = spec (c.l "src0") bs :=
  Files.TmpfsOpts.opts_answer g c bs hpc len bytes

def kernelEntriesTerminate : Row where
  guarantee := "Kernel entries terminate"
  status := .backedInPart
  theorems := [``Arch.Uaccess.copy_bounded, ``Arch.UaccessWrap.raw_calls_bounded,
    ``Files.Vn.up_bounded, ``Arch.UaccessWrap.raw_in_calls_bounded, ``Files.Walk.climb_again_needs_mount,
    ``Files.TmpfsOpts.opts_answer]
  «instance» := [
    "opts_answer proves the linear bound and exact result of tmpfs_opts.lean on one CPU alone, for any byte string of the supplied length. The reference kernel comparison remains a judge test.",
    "up_bounded: vnode.lean's prog, any n CPUs, any schedule, from any state; vfs_step's loop at \"..\" in the walk's copy and in vfs_path_of's; it counts the CPU's own steps after mount_up or mount_rooted_at answered NULL, not the passes before that",
    "climb_again_needs_mount: walk.lean's progL on the CPUs of Wk and mtabd.lean's prog on the others, one memory, any interleaving, SC, from a state walk_run.lean's InvC holds of (the mount table's invariant less the count's equation; a walker's lock facts); it is of the records' words at two instants, not of the walk's steps",
    "copy_bounded: the copy machine of uaccess.lean, one CPU, any routine of a complete image, any checked range; k counts the machine's steps (one an instruction or one REP MOVSB iteration)",
    "raw_calls_bounded, raw_in_calls_bounded: uaccess_wrap.lean's prog (the two copy wrappers, each a loop, the raw copy's answer chosen), any n CPUs; they count calls, not steps"]
  trusted := [
    "arch/x86_64/INVARIANTS.md, hal/user.c and hal/uaccess_site.S entries; the fault-in between retries (vm) is a call whose own termination is not proved here"]
  notCovered := [
    "No theorem states that a system call, an exception or an interrupt entry ends: dispatch.lean proves its sites checked, not a bound, and the system-call bodies are mostly trusted C.",
    "\"A constant plus the sizes of the arguments\" is stated only for one copy (n + COPY_STEPS); sections and passes elsewhere are bounded by module constants (runqueue2's SECTION_MAX, proc_table's BODY_MAX, the scheduler's SCHED_MAX n) which are not joined into a bound on an entry.",
    "\"Excluding time spent in a named wait state\" has no formal counterpart: no theorem identifies the named wait states or divides an entry's steps at them.",
    "The walk up through the mounts is bounded only from a reader's NULL (up_bounded), of vnode.lean's program, which takes any answer of the table's readers. Of walk.lean's program beside mtabd.lean's (walk_run.lean) a second crossing in one climb needs mount_add to have stored the vnode climbed to as a root (climb_again_needs_mount: of the table's words at two instants; that the next pass's dir is the crossing's answer is the program's text, read), so the passes are at most one more than the mounts that land under the walk; no theorem counts them, and none bounds a crossing's wait for the mount lock (the specification's loop: the adaptive lock's own theorems are not carried) or the retries of a put's compare-and-swap.",
    "\"No path by which the kernel spins or loops indefinitely\" has no theorem of the whole; the bounded waits proved (core-lock tenure, the cross-call) are in awaited steps of the CPUs waited on, under disciplines on schedules.",
    "The bounds are in model steps, not instructions; the copy machine's step is an instruction or one iteration of REP MOVSB."]

/-! ## 5. Invariants survive preemption

> Invariants survive preemption. Every module's Guarantees hold at
> every point at which that module may be preempted or interrupted.
> Where a module must transiently violate a Guarantee, it does so
> with preemption or interrupts disabled, within a window bounded by
> the constant in the next item.
-/

open Model Scheduler.WakeBatch in
/-- wakebatch.lean's `chains_separate` applied through
wakebatch_irq.lean's `IReach.reach`: the wake lists' separation holds
at every state of the two-level machine, where each CPU's thread level
can be interrupted by its stub at any pc outside `M`. -/
theorem wakelist_separate_interrupted {n : Nat} {M : Nat → Prop} {s : Sys (n + n)}
    (h : IReach M s) :
    (∀ d L, Chain (Succ s) (s.g "head" d) L → L.Nodup) ∧
    (∀ c L, Chain (Succ s) (droot (s.cpu c)) L → L.Nodup) ∧
    (∀ d d' L L', Chain (Succ s) (s.g "head" d) L → Chain (Succ s) (s.g "head" d') L' →
       ∀ τ, τ ∈ L → τ ∈ L' → d = d') ∧
    (∀ c c' L L', Chain (Succ s) (droot (s.cpu c)) L → Chain (Succ s) (droot (s.cpu c')) L' →
       ∀ τ, τ ∈ L → τ ∈ L' → c = c') ∧
    (∀ d c L L', Chain (Succ s) (s.g "head" d) L → Chain (Succ s) (droot (s.cpu c)) L' →
       ∀ τ, τ ∈ L → τ ∉ L') :=
  Scheduler.WakeBatch.chains_separate h.reach

open Model Concurrency.XCall2 Concurrency.XCall in
/-- xcall2_irq.lean, `IReach.unmasked`: while a CPU's stub is active,
its thread level is at a pc outside `M`. -/
theorem xcall_stub_only_unmasked {n : Nat} {M : Nat → Prop} {s : Sys (n + n)} (h : Concurrency.XCall2.IReach M s)
    (c : Fin n) (hs : (s.cpu (stub c)).pc ≠ 0) : ¬ M (s.cpu (thr c)).pc :=
  Concurrency.XCall2.IReach.unmasked h c hs

def invariantsSurvivePreemption : Row where
  guarantee := "Invariants survive preemption"
  status := .backedInPart
  theorems := [``Scheduler.WakeBatch.chains_separate, ``Concurrency.XCall2.IReach.unmasked]
  «instance» := [
    "wake list: wakebatch.lean's prog over n + n agents (agent c a CPU's thread level, n + c its stub), schedules restricted by Allowed M, any n and any M",
    "cross-call: xcall2.lean's prog over n + n agents under xcall2_irq.lean's Allowed M"]
  trusted := [
    "wakebatch_irq.lean and xcall2_irq.lean, \"What is read, not proved\": that an x86 interrupt is this discipline on schedules, that intr_disable and intr_set bound the masked stretches as the prims do, and that a stub does only a wake",
    "arch/x86_64/INVARIANTS.md, the interrupt lines (an interrupt is taken only when IF is set; hal/intr.lean's cli, sti, tick)"]
  notCovered := [
    "\"Every module\" is not stated: of the proved modules, two programs are cited where an interrupt is modelled as a second agent under a discipline; the other modules' theorems hold over every interleaving of their CPUs, which covers preemption between CPUs only as concurrency, not a stub on the same CPU.",
    "Preemption by another thread on the same CPU is not modelled: the programs run one thread per CPU, and preempt_disable is a primitive with no effect in the model (concurrency/corelock.lean).",
    "That each transient violation happens with interrupts or preemption disabled is not stated by a theorem: each program's masked set is written by hand (`masked`) and read against its prims, not derived.",
    "\"Within a window bounded by the constant in the next item\" is not covered: INTR_OFF_MAX is unbound and no theorem bounds a window by it.",
    "An interrupt is a discipline on schedules standing for the hardware: that x86's interrupts are that discipline is read, not proved."]

/-! ## 6. Interrupt latency

> Interrupt latency. The kernel never runs with interrupts masked on a
> CPU for longer than INTR_OFF_MAX instructions. This constant is
> bound per architecture in arch/<arch>/INVARIANTS.md. It is the single
> bound from which all responsiveness guarantees in the tree are
> derived: a stub runs within it, and so do the longest spin-lock
> section and a waiting cross-call initiator's masked poll.
-/

open Model Concurrency.XCall2 in
/-- xcall2_masked.lean, `push_bounded`: an agent in the cross-call's
push window (pcs 21 to 24) leaves it within XCALL_PUSH_MAX (4) of its
own steps, the unmask included, whatever the others do. -/
theorem xcall_push_bounded {m : Nat} {s0 s : Sys m} (k : Fin m)
    (hr : Reach Concurrency.XCall2.prog s0 s) (hin : InWin 21 24 k s) {σ : Trace m} {c : Nat}
    (ha : Awaited Concurrency.XCall2.prog (InWin 21 24 k) (fun _ j => j = k) s σ c) :
    c ≤ XCALL_PUSH_MAX :=
  Concurrency.XCall2.push_bounded k hr hin ha

open Model Concurrency.XCall2 Concurrency.XCall in
/-- xcall2_masked.lean, `poll_bounded`: a waiting initiator's masked
poll (pcs 34 to 48) ends within XCALL_POLL_MAX n = POLL n - 4 steps of
the agents AwP names: its own thread level, or the issuer at pc 23
whose pending link it spins on. -/
theorem xcall_poll_bounded {n IPI : Nat} (hn : n + n ≤ 4096) (i : Fin n) {m : Sent n}
    {s : Sys (n + n)}
    (hr : PReach Concurrency.XCall2.prog (arrive IPI) (fun _ => none) (init (n + n)) m s)
    (h34 : (s.cpu (thr i)).pc = 34) {σ : Trace (n + n)} {c : Nat}
    (hd : Paced Concurrency.XCall2.prog (arrive IPI) m s σ)
    (ha : Awaited Concurrency.XCall2.prog (InPoll i) (AwP i) s σ c) : c ≤ XCALL_POLL_MAX n :=
  Concurrency.XCall2.poll_bounded hn i hr h34 hd ha

open Model Concurrency.XCall2 Concurrency.XCall in
/-- xcall2_masked.lean, `stub_bounded`: the cross-call stub, from its
first instruction to its return to pc 0, takes at most XCALL_STUB_MAX n
= 7 + H (n - 1) steps of the agents AwS names. -/
theorem xcall_stub_bounded {n IPI : Nat} (hn : n + n ≤ 4096) (t : Fin n) {m : Sent n}
    {s : Sys (n + n)}
    (hr : PReach Concurrency.XCall2.prog (arrive IPI) (fun _ => none) (init (n + n)) m s)
    (h1 : (s.cpu (stub t)).pc = 1) {σ : Trace (n + n)} {c : Nat}
    (hd : Paced Concurrency.XCall2.prog (arrive IPI) m s σ)
    (ha : Awaited Concurrency.XCall2.prog (InStub t) (AwS t) s σ c) : c + 1 ≤ XCALL_STUB_MAX n :=
  Concurrency.XCall2.stub_bounded hn t hr h1 hd ha

open Concurrency.XCall2 in
/-- xcall2_masked.lean, `masked_max_eq`: the largest of the three is
the stub's, which is the call's POLL n. -/
theorem xcall_masked_max (n : Nat) :
    XCALL_MASKED_MAX n = XCALL_STUB_MAX n ∧ XCALL_MASKED_MAX n = POLL n :=
  Concurrency.XCall2.masked_max_eq n

open Model Arch.FpuDefer in
/-- fpu_masked.lean, `sync_bounded`: fpu_sync's masked stretch, in
each of its four places in the deferred save's program, ends within
FPU_SYNC_MAX (6) of the CPU's own steps. -/
theorem fpu_sync_bounded {n : Nat} {s0 s : Sys n} (k : Fin n)
    (hr : Reach Arch.FpuDefer.prog s0 s) {a : Nat} (ha : a ∈ syncWins)
    (hin : InWin a (a + 5) k s) {σ : Trace n} {c : Nat}
    (hA : Awaited Arch.FpuDefer.prog (InWin a (a + 5) k) (fun _ j => j = k) s σ c) :
    c ≤ FPU_SYNC_MAX :=
  Arch.FpuDefer.sync_bounded k hr ha hin hA

open Model Arch.FpuDefer in
/-- fpu_masked.lean, `self_bounded`: thread_self's masked stretch, one
load in that program, is one step of the CPU. -/
theorem fpu_thread_self_bounded {n : Nat} {s0 s : Sys n} (k : Fin n)
    (hr : Reach Arch.FpuDefer.prog s0 s) (hin : InWin 7 7 k s) {σ : Trace n} {c : Nat}
    (hA : Awaited Arch.FpuDefer.prog (InWin 7 7 k) (fun _ j => j = k) s σ c) :
    c ≤ THREAD_SELF_MAX :=
  Arch.FpuDefer.self_bounded k hr hin hA

open Arch.IntrOff in
/-- intr_off_max.lean, `chain_bounded`: with no hypothesis (the kick's
rounds went when X12a (i) took every kick out of the masked
stretches; the exit's push went when X12d made it an exchange that
cannot lose), the sum of the links' constants along every masked
stretch (a stretch alone; or a head, a pass and a tail) is at most
INTR_OFF_MAX n, in the default build (`Build.checked`: the lock-order
checker's wrappers counted where they run masked). Arithmetic over
the definitions: it composes the constants, not the programs. -/
theorem intr_chain_bounded (n : Nat) (c : Shape) : c.cost Build.checked n ≤ INTR_OFF_MAX n :=
  Arch.IntrOff.chain_bounded n c

open Arch.IntrOff in
/-- intr_off_max.lean, `chain_bounded_of`: the same for any build's
charges (the scheduler's `Costs`, with a tenure's cost a parameter;
the callout lock's; the entry wrappers'). -/
theorem intr_chain_bounded_of (B : Build) (n : Nat) (c : Shape) :
    c.cost B n ≤ INTR_OFF_MAX_OF B n :=
  Arch.IntrOff.chain_bounded_of B n c

open Model Threads.Life in
/-- thread_exit_bound.lean, `exit_bounded`: in the program
thread_life.c is emitted from, a CPU in thread_exit before its call
of `schedule` (pcs 44 to 58) is past it within EXIT_PUSH_MAX (15) of
its own steps, on every schedule: the push is one exchange and a
store, and no instruction goes back. `exit2_bounded` is the same of
life2.lean's program. -/
theorem thread_exit_straight {n : Nat} {s0 s : Sys n} (k : Fin n)
    (hr : Reach Threads.Life.prog s0 s) (hin : InWin 44 58 k s) {σ : Trace n} {c : Nat}
    (ha : Awaited Threads.Life.prog (InWin 44 58 k) (fun _ j => j = k) s σ c) :
    c ≤ Threads.Life.EXIT_PUSH_MAX :=
  Threads.Life.exit_bounded k hr hin ha

open Arch.IntrOff in
/-- intr_off_max.lean, `intr_off_max_4`: the figure at four CPUs, of
the text the kernel runs, lending included (Linear PEB-1165): four
lenders beside the four CPUs at a run-queue lock. -/
theorem intr_off_max_at_4 : INTR_OFF_MAX 4 = 138964 := Arch.IntrOff.intr_off_max_4

open Arch.IntrOff in
/-- intr_off_max.lean, `intr_off_max_alone_4`: the same chain with the
loop alone, no lender. The default burst dominates both builds. -/
theorem intr_off_max_alone_at_4 : INTR_OFF_MAX_OF Build.alone 4 = 138964 :=
  Arch.IntrOff.intr_off_max_alone_4

open Scheduler.Whole4 in
/-- intr_off_max.lean, `pass` (whole4_jh.lean's
`joint_checked_pass_bounded` under the chain's constant): a pass of
the loop the kernel runs, `n` lenders beside its `n` CPUs, from the
drain's first exchange to the return. The parametric rank uses
build-checked wrapper charges and adds FPU_SYNC_MAX and a home enqueue
per drained thread plus one in the finish (pass_eq). -/
theorem intr_pass_bounded {n : Nat} {x : Joint n n} (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    (hr : JReach x) (hp : (x.p.cpu d).pc = 83) {σ : List ((Fin n ⊕ Fin n) × Nat)}
    {base extra : Nat}
    (h : JChecked (fun y => inSched (y.p.cpu d).pc) (JAw d) x σ base extra) :
    base + extra ≤ Arch.IntrOff.PASS_MAX n :=
  Arch.IntrOff.pass hn d hr hp h

open Scheduler.Whole4 in
/-- intr_off_max.lean, `lend_call` (whole4_jh.lean's
`lender_checked_call_bounded`): a lender's requeue, the stretch
`lend`: its call from entry to return, in steps of the lender and of
those it waits on with the checker's source steps at them, and the
build-checked bracket beside it, within the stretch's term. -/
theorem intr_lend_bounded {n : Nat} {x : Joint n n} (hn : n ≤ Scheduler.Loop.NCPU) (j : Fin n)
    (hr : JReach x) (hp : (x.ag j).pc = 3) {σ : List ((Fin n ⊕ Fin n) × Nat)}
    {base extra : Nat} (h : JChecked (fun y => inCall (y.ag j)) (LAw j) x σ base extra) :
    Arch.IntrOff.LEND_BRACKET_MAX + (base + extra) ≤
      (Arch.IntrOff.Alone.lend).cost Arch.IntrOff.Build.checked n :=
  Arch.IntrOff.lend_call hn j hr hp h

open Model Time.Callout in
/-- callout_bound.lean, `set_bounded`: `callout_set`'s masked section,
from its first instruction under the lock to past its unmask, is at
most CALLOUT_SET_MAX = 25 of its CPU's own steps, on every schedule
(22 + 6 * CALLOUTS_MAX until PLAN.md's X12c: it walked the list). -/
theorem callout_set_bounded {n : Nat} {s : Sys n} (k : Fin n)
    (hr : Reach Time.Callout.prog (init n) s) (hp : (s.cpu k).pc = 100) {σ : Trace n} {c : Nat}
    (ha : Awaited Time.Callout.prog (InSeg k) (fun _ j => j = k) s σ c) : c ≤ CALLOUT_SET_MAX :=
  Time.Callout.set_bounded k hr hp ha

open Model Time.Callout in
/-- callout_bound.lean, `cancel_bounded`: a round of
`callout_cancel`'s, at most CALLOUT_CANCEL_MAX = 25 (21 + 5 *
CALLOUTS_MAX until X12c). -/
theorem callout_cancel_bounded {n : Nat} {s : Sys n} (k : Fin n)
    (hr : Reach Time.Callout.prog (init n) s) (hp : (s.cpu k).pc = 143) {σ : Trace n} {c : Nat}
    (ha : Awaited Time.Callout.prog (InSeg k) (fun _ j => j = k) s σ c) :
    c ≤ CALLOUT_CANCEL_MAX :=
  Time.Callout.cancel_bounded k hr hp ha

open Model Time.Callout in
/-- callout_bound.lean, `run_bounded`: one section of
`callout_run_due`, at most CALLOUT_RUN_MAX = 39 + 13 * CALLOUT_BATCH,
to past its unmask: at most CALLOUT_BATCH callouts examined, whatever
the list's length (PLAN.md, X12c); the callout's function is called
after it (X12a (i)). -/
theorem callout_run_bounded {n : Nat} {s : Sys n} (k : Fin n)
    (hr : Reach Time.Callout.prog (init n) s) (hp : (s.cpu k).pc = 27) {σ : Trace n} {c : Nat}
    (ha : Awaited Time.Callout.prog (InSeg k) (fun _ j => j = k) s σ c) : c ≤ CALLOUT_RUN_MAX :=
  Time.Callout.run_bounded k hr hp ha

open Model Time.Callout in
/-- callout_wait.lean, `lock_wait_bounded`: a CPU with a ticket for a
callout lock is inside the section within CALLOUT_WAIT_MAX n = 6 +
(n - 1) * (6 + CALLOUT_SECTION_MAX) steps of the CPUs whose tickets
are served before then: at most n - 1 tenures ahead, the ticket
lock's order, of this lock (PLAN.md, X12c). -/
theorem callout_lock_wait_bounded {n : Nat} {s : Sys n} (k : Fin n)
    (hr : Reach Time.Callout.prog (init n) s) {σ : Trace n} {c : Nat}
    (ha : Awaited Time.Callout.prog (Waiting k) (AwL k) s σ c) : c ≤ CALLOUT_WAIT_MAX n :=
  Time.Callout.lock_wait_bounded k hr ha

open Model Time.Callout in
/-- callout_wait_c.lean, `lock_wait_charged`: the same wait with the
build's record and drop charged, a record and a drop for each tenure
ahead and the waiter's own record at its entry: at most
CALLOUT_WAIT_OF K n = CALLOUT_WAIT_MAX n + record + (n - 1) * (record
+ drop). -/
theorem callout_lock_wait_charged {n : Nat} {s : Sys n} (K : Charges) (k : Fin n)
    (hr : Reach Time.Callout.prog (init n) s) {σ : Trace n} {c : Nat}
    (ha : ChargedW K k s σ c) : c ≤ CALLOUT_WAIT_OF K n :=
  Time.Callout.lock_wait_charged K k hr ha

open Model Arch.Stub Arch.Masked in
/-- masked_ends.lean, `exit_bounded`: `thread_exit`, from its mask to
its switch, ends within EXIT_MAX (12) of its CPU's own steps; whole,
since X12d: its push has no loop. `ends_bounded` is the same of the
eight other ends around a pass, within ENDS_MAX (14). -/
theorem masked_exit_bounded {n : Nat} {k : Fin n} {s s' : Sys n} {c : Nat}
    (hr : Run exitProg k s s' c) (h0 : (s.cpu k).pc = 0) (hc : EXIT_MAX ≤ c) :
    (s'.cpu k).pc = exitProg.length :=
  Arch.Masked.exit_bounded hr h0 hc

def interruptLatency : Row where
  guarantee := "Interrupt latency"
  status := .backedInPart
  theorems := [``Arch.IntrOff.chain_bounded, ``Arch.IntrOff.chain_bounded_of,
    ``Arch.IntrOff.intr_off_max_4, ``Arch.IntrOff.intr_off_max_alone_4,
    ``Arch.IntrOff.pass, ``Arch.IntrOff.pass_of, ``Arch.IntrOff.runnable_work,
    ``Arch.IntrOff.runnable_work_checked, ``Arch.IntrOff.lend_call,
    ``Arch.IntrOff.pass_alone, ``Arch.IntrOff.pass_eq, ``Arch.IntrOff.burst_max_4,
    ``Arch.IntrOff.callout_seg_eq, ``Arch.IntrOff.through_max_4,
    ``Arch.IntrOff.set_masked_4, ``Arch.IntrOff.callout_seg_4,
    ``Concurrency.LockOrder.compiled_covers_model,
    ``Arch.IntrOff.space_switch,
    ``Scheduler.Whole4.joint_checked_pass_bounded, ``Scheduler.Whole4.joint_pass_bounded,
    ``Scheduler.Whole4.joint_checked_work_bounded, ``Scheduler.Whole4.joint_work_bounded,
    ``Scheduler.Whole4.lender_checked_call_bounded, ``Scheduler.Whole4.lender_call_bounded,
    ``Scheduler.Whole4.checked_pass_bounded, ``Scheduler.Whole4.pass_bounded,
    ``Scheduler.Whole4.work_bounded,
    ``Time.Callout.set_bounded, ``Time.Callout.cancel_bounded, ``Time.Callout.run_bounded,
    ``Time.Callout.lock_wait_bounded, ``Time.Callout.lock_wait_charged,
    ``Arch.IntrOff.callout_admission,
    ``Arch.Masked.ends_bounded, ``Arch.Masked.exit_bounded,
    ``Threads.Life.exit_bounded, ``Threads.Life2.exit2_bounded,
    ``Arch.Stub.stubs_bounded, ``Arch.Entry.kernel_path, ``Arch.Entry.user_path,
    ``Concurrency.XCall2.push_bounded, ``Concurrency.XCall2.poll_bounded,
    ``Concurrency.XCall2.stub_bounded, ``Concurrency.XCall2.masked_max_eq,
    ``Arch.FpuDefer.sync_bounded, ``Arch.FpuDefer.self_bounded]
  «instance» := [
    "INTR_OFF_MAX n = max (ALONE_MAX n) (HEAD_MAX n + PASS_MAX n + TAIL_MAX). From each CPU's first unmask after boot, except panic and halt. Units combine model steps of the CPU and those it awaits with build-checked instruction charges.",
    "Lean theorems chain_bounded, through_max_4 and burst_max_4 " ++
      "give the arithmetic for every shape and the four-CPU totals. " ++
      "The default kthread_burst dominates both builds at 660 + 64 " ++
      "* 2 161 = 138 964. The longest scheduler path costs 2 675 " ++
      "(runnable head) + 58 254 (pass) + 416 (syscall tail) " ++
      "= 61 345.",
    "Mechanically build-checked upper bounds (actual <= Lean). tools/intrcheck.py follows linked control flow through callees and reports slack. ENTRY_ASM_MAX 60 covers all vectors, SYSCALL_EDGE_MAX 32 covers four crossings, DISPATCH_MAX 16 and DISPATCH_FAULT_MAX 32 cover routing, USER_FAULT_MAX 28 covers both masked ends, UACCESS_FIX_MAX 64 covers the linked table and USER_RETURN_MAX 280 includes a masked signal round and all return helpers.",
    "Mechanically build-checked upper bounds (<=) for wrappers in concurrency/lockorder_cost.lean. RQ_ADM 384, LENT_ADM 416, CALLOUT_ADM 480, RECORD_MAX 80, NEWEST_DROP 128 and SERVE_MAX 56 price the lock operations. CHECK_MASK 560, RECORD_MASK 24 and DROP_MASK 384 give LOCKORDER_MAX 560 by maximum. Dispatch adds DISPATCH_IN 42 and DISPATCH_BACK 7. Return adds RETURN_WRAP 44. The Lean theorem compiled_covers_model compares these budgets to the source model.",
    "Mechanically build-checked upper bounds (<=) for the other links. SHORT_MAX 32 covers preempt_disable, thread_may_block and the sleeper. RESTORE_MAX 9 covers intr_set through return. ENQUEUE_HOME_MAX 68 includes qback and worse_picks. LEND_BRACKET_MAX 34 covers the lender's bracket. CALLOUT_ENTER_MAX 60 includes plain acquire. SET_BODY_MAX 84 covers nested set outside the wrappers. BURST_BRACKET_MAX 660 covers the surrounding masked loop. BURST_COUNT 64 bounds the C constant in callouts.",
    "Lean theorems for the scheduler (whole4_jl and whole4_jh, n ≤ NCPU = 4). Build.checked uses a lender tenure of 69 before record and drop. At N = n + n parties, pass_eq gives DRAIN_BATCH * (374 + 277 N) + 2356 + 1662 N for the rank at positive n. PASS_EXTRA adds FPU_SYNC_MAX and 17 ENQUEUE_HOME_MAX charges for 16 drain trips and one yield. The runnable head adds one ENQUEUE_HOME_MAX charge to WORK_OF and its masked ends. Build.alone compares the loop without lenders at the same prices.",
    "Lean theorems lend_call, lock_wait_charged and callout_seg_eq bound the lender call, callout wait and segment. With the bracket the lender costs 2 689 at four CPUs. CALLOUT_SEG_MAX 4 = 2 384. SET_MASKED_OF adds SET_BODY_MAX, admission, the wait including record, and drop for sleep_ticks and the burst.",
    "The remaining model costs below are Lean theorems. No latency term relies on a dated hand count. The source correspondence and choice of loop limits remain trusted.",
    "the callout's sections: callout.lean's prog on any n CPUs and any schedule, the CPU's own steps from its ticket's service to past its unmask; CALLOUT_SET_MAX := 25, CALLOUT_CANCEL_MAX := 25, CALLOUT_RUN_MAX := 39 + 13 * CALLOUT_BATCH (a section of the pass, to its unmask; the function is called after it), CALLOUT_BATCH := 16; none has a term in the number of callouts since X12c (the lists doubly linked and in no order, the pass's walk in batches from a cursor); NCO = 4 callouts in the instance",
    "The nine straight-line programs in masked_ends.lean count " ++
      "the pass as one step. ENDS_MAX := 14, EXIT_MAX := 12 " ++
      "(thread_exit whole), IRQ_EXIT_MAX := 6, MAKE_RUNNABLE_MAX := " ++
      "14 with pin binding, PREEMPT_ENABLE_MAX := 13, " ++
      "SLEEP_TICKS_MAX := 10 and THREAD_START_MAX := 4. " ++
      "SPACE_SWITCH_MAX 9 is proved by switch_bounded",
    "thread_exit's straight line: thread_life.lean's prog (pcs 44 to 58) and life2.lean's (190 to 202), any n CPUs, any schedule, the CPU's own steps; EXIT_PUSH_MAX := 15 and 13, the mark and six ghost assignments counted, which are no C",
    "cross-call: xcall2.lean's prog over n + n agents; the push window over any agents and any schedule, XCALL_PUSH_MAX := 4 of the agent's own model steps; the poll and the stub (n + n ≤ 4096) under the pace arrive IPI, XCALL_POLL_MAX n := POLL n - 4 = 3 + 16 (n - 1) and XCALL_STUB_MAX n := 7 + 16 (n - 1), counted in steps of the agents awaited (AwP i, AwS t: the level itself, or the issuer at pc 23 whose pending link it spins on); XCALL_MASKED_MAX n, the largest, is XCALL_STUB_MAX n",
    "fpu_sync and thread_self: fpu_defer.lean's prog over any n CPUs and any schedule; FPU_SYNC_MAX := 6 and THREAD_SELF_MAX := 1 of the CPU's own model steps",
    "The stubs use STUB_MAX := 171 from the Stubs are bounded " ++
      "row. The gate uses entry.lean's kernel_path and user_path " ++
      "(64 fuel in the model, each callee charged separately in the " ++
      "chain)"]
  trusted := [
    "no exception is left (X12d): thread_exit's push was a compare-and-swap in a loop whose losses chain_bounded took as a hypothesis, exit_losses; it is one exchange and the link's store now, the lifetime families re-proved over it (thread_life*.lean, life2*.lean, under x86-TSO too), and the hypothesis, its constant and chain_bounded_at, _free and _but_exit are deleted. Trusted of it, as of the other ends: that thread_life.c's text is the path masked_ends.lean writes (it is emitted from thread_life.lean, whose own program has the straight line as a theorem)",
    "that no masked stretch holds a kick or waits for a sleep-queue lock (the other exception until X12a (i), struck by the code's change and not by a theorem of the kick): a callout's function is called outside the callout lock and unmasked (callout_thm.lean, fn_due, of callout.lean's program), and the only other caller of sleepq_kick, the signal's sender, runs under proc_lock, unmasked (proc/proc.c; by reading, as is that no other masked code takes a sleep-queue lock)",
    "that the masked stretches are the shapes of intr_off_max.lean and no others: PLAN.md's X10 table with the lender and default burst is complete (a grep of the masking sites; nothing enumerates them and the compiler emits no cli of its own); a stretch crosses a switch only into a tail listed; callout_set inside sleep_ticks or kthread_burst does not schedule (need-resched is clear at a release under a mask taken with the preemption count 0 unless the masked code woke a thread)",
    "that a link's steps in its own program are the kernel's: a model step is a bounded number of instructions (the printer and the compiler); a prim or a C callee counted as one step has its own link (schedule, callout_set, sched_enqueue_home, a cross-call handler, fpu_sync, the EOI, ctx_switch)",
    "that steps awaited of other CPUs become time: Fq and IPI_MAX (arch/x86_64/INVARIANTS.md), and the CPUs waited on being themselves in stretches these constants bound",
    "the gate and the flag's facts (arch/x86_64/INVARIANTS.md): an interrupt gate clears IF, iretq and sysretq restore it, sti's shadow; that a stub does only the four things; that no vector arrives but those with handlers",
    "The mapping of linked instructions to modeled links, including masked_ends.lean's C paths, the cuts at unmask and panic, the arguments to intr_set and loop trip limits. The checker counts direct calls and tail jumps transitively except for separately budgeted bodies. The default burst, like sleep_ticks, does not schedule in callout_set. The optional storm exercise's deliberate masked wait is outside the bound.",
    "with lenders (Linear PEB-1165): that the kernel is the joined system at lenders n = n (a CPU is in its pass or lending and never both, so it is counted twice; that a blocked thread's lend runs on its own CPU, masked from lender_enter to lender_leave, is scheduler/lender_prims.h's text, read); that a kernel lender's masked requeue is within the model lender's call (the model's call begins at relevel's choice of a thread and moves a lending count first, which the kernel does before the mask); that a lender's witness is the wrapper's work at that pc of runqueue3's listing",
    "The depth and order theorems bound loop trips in the checker model. The placement of the charges at acquire, record, drop and serve and the mapping to the emitted loops are trusted. A callout segment releases its newest lock because it takes no other lock while masked.",
    "concurrency/xcall2_irq.lean and xcall2_bound.lean, \"What is read, not proved\": that intr_disable and intr_set bound the stretches as the prims do, and that an x86 interrupt is the discipline",
    "arch/x86_64/INVARIANTS.md, xcall_handlers.c: a handler's run is one model step (H counts it once); its body, the TLB handler's at most TLB_FLUSH_RUN_MAX INVLPGs, is outside the count",
    "time/INVARIANTS.md, \"Who arms\": two callouts a thread, by reading, so CALLOUTS_MAX; devices (the UART, the PIT)"]
  notCovered := [
    "INTR_OFF_MAX n bounds the sum of the links' constants along a chain (chain_bounded); that a CPU of the kernel is unmasked within it is not a theorem: the links are theorems of different programs in different units (a CPU's own steps; steps of the CPUs awaited) and what joins them is the trusted list. No composed program has a gate, a stub, a pass and a tail.",
    "The model has no timing theorem for the linked instructions. The build checks control flow with conservative alternatives, including infeasible class lookup branches and repeated waits in the burst.",
    "Not in the theorem: a stretch that never unmasks (panic, the stop stub, the halt); boot before a CPU's first unmask; and the nonreturning unexpected-vector panic.",
    "The pass's theorem is of n ≤ NCPU = 4 CPUs and twelve thread records; the callout's of four callouts; the definition is written for any n.",
    "The pass and enqueue count each CPU twice at a queue lock, once as a lender and once in its pass (PEB-1188).",
    "With lenders the pass's theorem is of the joined system's model lender, which calls again at once and whose every call first moves a lending count (an idle call's too, a count the kernel's idle CPU does not write: scheduler/whole4_jq.lean, a reading). Not carried to the joined system: anything under x86-TSO (PEB-1182); the lending walk's section is bounded with lend_changed one step where the kernel's is that call and a look (PEB-1187; unmasked, no pass waits on it).",
    "The combined bound uses model steps and compiled charges. It gives neither elapsed time nor a count of every hardware instruction.",
    "\"The longest spin-lock section\": the run queue's is inside the pass (SECTION_MAX, tenure_bounded); the callout's is callout_bound.lean's; kvaregion, kstack and tcache are taken unmasked after boot (KVAREGION_MAX and TCACHE_MAX bound their sections, which no masked stretch contains; KVAREGION_MAX = 30 + 7 * KVA_EXTENTS has been 14716 model steps since 2026-11-15, when the record pool was sized from THREADS_MAX so that a free never finds it empty, vm/kva_region_pool.lean's pool_never_empty, and is the largest term CORE_MAX is known to have: arch/x86_64/INVARIANTS.md, \"Constants\"); the console's is the device's.",
    "\"The single bound from which all responsiveness guarantees are derived\" is a statement about the tree's other bounds; no theorem derives any of them from INTR_OFF_MAX."]

/-! ## 7. Preemptible and reentrant by default

> Preemptible and reentrant by default. Any kernel code may be
> preempted by a higher-priority thread, and any kernel entry may be
> entered by many threads at once, unless that code explicitly and
> locally says otherwise. There is no big lock. Each shared datum
> names the lock or discipline that guards it, at its declaration.
> The rules for doing so are in concurrency/INVARIANTS.md.
-/

def preemptibleByDefault : Row where
  guarantee := "Preemptible and reentrant by default"
  status := .notBacked
  theorems := []
  «instance» := []
  trusted := []
  notCovered := [
    "A discipline on how the kernel is written, with no theorem possible in the tree as it stands: no model covers the whole kernel's code, its locks or its declarations.",
    "\"Any kernel code may be preempted by a higher-priority thread\": the scheduler's preemption theorems are of its own programs (scheduler/INVARIANTS.md, \"Preemption is bounded\"); that every other piece of code runs preemptible unless it says otherwise is not stated.",
    "\"No big lock\" and \"each shared datum names its guard at its declaration\" are checked by review; the run-time lock-order check (concurrency/lockorder.h) checks the order of acquisitions on the runs the tests make, not the naming.",
    "That many threads may be in one entry at once is what the proved modules' test programs exercise (any n CPUs in the same bodies), but only for those modules' bodies."]

/-! ## 8. Interrupts are threads

> Interrupts are threads. Everything a device needs done in response
> to an interrupt is done by its interrupt thread, scheduled like any
> other thread. The only code that runs in interrupt context is the
> stub, and a stub does nothing beyond the four actions in its
> definition. Hence all ordering among interrupt handlers is
> scheduler ordering.
-/

open Model Scheduler.WakeBatch in
/-- wakebatch_irq.lean, `stub_never_drains`: in the wake list's
two-level machine an interrupt level is never in the block or the
drain. -/
theorem wakelist_stub_never_drains {n : Nat} {M : Nat → Prop} {s : Sys (n + n)} (h : IReach M s)
    (c : Fin n) :
    let p := (s.cpu (stub c)).pc
    (p = 0 ∨ p = 1 ∨ p = 2 ∨ (7 ≤ p ∧ p ≤ 17) ∨ p = 37) ∧ ¬ (18 ≤ p ∧ p ≤ 36) :=
  Scheduler.WakeBatch.stub_never_drains h c

open Time.Handoff in
/-- handoff.lean, `post_wakes_waiter`: a stub's post to an interrupt
thread blocked outside its handler makes it runnable. -/
theorem handoff_post_wakes_waiter {m : M} (h : Reach m) (hb : m.st = .blocked) (hh : m.inH = false) :
    (post m).st = .runnable :=
  Time.Handoff.post_wakes_waiter h hb hh

open Model Files.Unmasked in
/-- files/unmasked.lean, the `*_clean` theorems: of each stub's
program, its callees' bodies inlined, and of the cross-call's drain
and its emitted handler, no call's text and no primitive's name
mentions an adaptive lock's, a core lock's or a block's operation
(`lockWords`) or a stem of the file layer's names (`fileWords`). -/
theorem stubs_take_no_lock :
    clean Arch.Stub.Timer.handler = true ∧ clean Arch.Stub.Resched.handler = true ∧
    clean Arch.Stub.Serial.handler = true ∧ clean Arch.Stub.Keyboard.handler = true ∧
    clean Arch.Stub.Spurious.handler = true ∧ clean Devices.Virtio.Stub.handler = true ∧
    (∀ shared, clean (Devices.Virtio.Stub.blockHandler shared) = true) ∧
    clean Concurrency.XCall.drain = true ∧ clean VM.Switch.leaveOn = true :=
  ⟨timer_stub_clean, resched_stub_clean, serial_stub_clean, keyboard_stub_clean,
   spurious_stub_clean, net_stub_clean, block_stub_clean, xcall_drain_clean, space_leave_clean⟩

def interruptsAreThreads : Row where
  guarantee := "Interrupts are threads"
  status := .backedInPart
  theorems := [``Scheduler.WakeBatch.stub_never_drains, ``Time.Handoff.post_wakes_waiter,
    ``Arch.Masked.bind_pin, ``Arch.Stub.wake_destination,
    ``Files.Unmasked.timer_stub_clean, ``Files.Unmasked.resched_stub_clean,
    ``Files.Unmasked.serial_stub_clean, ``Files.Unmasked.keyboard_stub_clean,
    ``Files.Unmasked.spurious_stub_clean, ``Files.Unmasked.net_stub_clean,
    ``Files.Unmasked.block_stub_clean,
    ``Files.Unmasked.xcall_drain_clean, ``Files.Unmasked.space_leave_clean]
  «instance» := [
    "wake list: wakebatch.lean's prog over n + n agents under Allowed M, any n, any M",
    "The creation and wake statements evaluated separately " ++
      "with Run.evalS record and select the home CPU. The " ++
      "wake keeps the caller's destination for an unset pin.",
    "handoff: handoff.lean's own machine, one interrupt thread pinned to one CPU with its stub, the stub's post an atomic step",
    "no lock and no file (files/unmasked.lean): the eight stubs' handler statements (arch/x86_64/hal/*_stub.lean, devices/virtio/net_stub.lean), xcall.lean's drain and space_switch.lean's leaveOn, each by its call texts and primitive names (stub_line.lean's callTexts and prims), against two lists of words"]
  trusted := [
    "wakebatch_irq.lean, \"What is read, not proved\": that a stub does only the four things the root INVARIANTS.md lists",
    "time/handoff.lean assumes the interrupt is routed to the " ++
      "pinned CPU, the pin persists through handler sleeps and the " ++
      "stub wake has thread_wake's effect",
    "arch/x86_64/INVARIANTS.md, hal/trap.c (a registered handler for a vector runs on the interrupted stack) and hal/entry.S",
    "files/unmasked.lean, \"What is not proved here\": that the stubs' C is the programs read (tools/stubcheck.py walks the linked kernel's call graph from every function handed to intr_register at each build and finds no adaptive lock's operation, no block and no function of an object under files/); that fileWords are the file layer's names"]
  notCovered := [
    "\"A stub does nothing beyond the four actions\" has no theorem: trap.lean proves intr_dispatch's routing (dispatch_post) with the registered handler fn(f) opaque, and the stubs registered (the tick, the cross-call, the devices') are trusted C. What is proved of their text is narrower: stubs_take_no_lock, that none of its calls or primitives is a lock's operation or the file layer's.",
    "\"Everything a device needs done is done by its interrupt thread\" is not stated: each device's split between stub and thread is trusted C or a device module's own program; no theorem ranges over the devices.",
    "\"Scheduled like any other thread\" and \"all ordering among interrupt handlers is scheduler ordering\" are consequences in prose; no theorem states them.",
    "stub_never_drains is of the wake list's model, where the stub's only move is a wake by the discipline's construction; post_wakes_waiter is of one thread and one CPU."]

/-! ## 9. Stubs are bounded

> Stubs are bounded. A stub runs with interrupts masked and completes
> within INTR_OFF_MAX instructions, cross-call handlers included.
> This, masking core-lock sections, the cross-call's push window
> (three instructions for each target, from the exchange that puts a
> request on a mailbox to the store of its link) and a waiting
> initiator's poll of its own mailbox (from the exchange that takes
> the mailbox's chain to that chain's end: at most one request for
> each other CPU, so on n CPUs n - 1 handler runs, each with its
> request's walk and at most one wait on another CPU's push window,
> H = 16 model steps beside the handler's own bound;
> concurrency/xcall2_irq.lean has why both are masked, and
> concurrency/INVARIANTS.md, "Cross-calls", the count) are the only
> ways interrupts are ever masked. A handler therefore stays code
> that never waits.
-/

open Model Scheduler.WakeBatch in
/-- wakebatch_irq.lean, `stub_ranked`: a started wake stub is back at
pc 0 within STUB_WAKE_MAX (14) of its own steps, reading no link and
leaving its thread level as it was. -/
theorem wakelist_stub_ranked {n : Nat} {M : Nat → Prop} {s : Sys (n + n)} (h : IReach M s)
    (c : Fin n) (v : Nat) (hal : Allowed M s (stub c) v) :
    wakeRank (s.cpu (stub c)).pc ≤ STUB_WAKE_MAX ∧
    (wakeRank (s.cpu (stub c)).pc = 0 ↔ (s.cpu (stub c)).pc = 0) ∧
    (prog[(s.cpu (stub c)).pc]?).any readsLink = false ∧
    ((s.cpu (stub c)).pc ≠ 0 →
      wakeRank ((Model.step prog s (stub c) v).cpu (stub c)).pc < wakeRank (s.cpu (stub c)).pc) ∧
    (Model.step prog s (stub c) v).cpu (thr c) = s.cpu (thr c) :=
  Scheduler.WakeBatch.stub_ranked h c v hal

open Model Concurrency.XCall2 Concurrency.XCall in
/-- xcall2_call.lean, `call_bounded`: a cross-call returns within
CALL IPI n steps of the agents it awaits, the poll's FIN n included. -/
theorem xcall_call_bounded {n IPI : Nat} (hn : n + n ≤ 4096) (i : Fin n) {m : Sent n}
    {s : Sys (n + n)}
    (hr : PReach Concurrency.XCall2.prog (arrive IPI) (fun _ => none) (init (n + n)) m s) (h3 : (s.cpu (thr i)).pc = 3)
    {σ : Trace (n + n)} {c : Nat} (hd : Paced Concurrency.XCall2.prog (arrive IPI) m s σ)
    (ha : Awaited Concurrency.XCall2.prog (InCall i) (AwC i) s σ c) : c ≤ CALL IPI n :=
  Concurrency.XCall2.call_bounded hn i hr h3 hd ha

open Model Arch.Stub in
/-- stub_max.lean, `stubs_bounded`: the timer's, the reschedule
interrupt's, the serial port's, the keyboard's and the spurious
stubs, each one program with its callees' bodies in it, end within
STUB_MAX of their CPU's own steps from their first instruction,
whatever happens between those steps that leaves that CPU's pc and
locals. -/
theorem stubs_bounded_max {n : Nat} {k : Fin n} {s : Sys n} {c : Nat}
    (h0 : (s.cpu k).pc = 0) (hc : STUB_MAX ≤ c) :
    (∀ {s'}, Run Timer.prog k s s' c → (s'.cpu k).pc = Timer.prog.length) ∧
    (∀ {s'}, Run Resched.prog k s s' c → (s'.cpu k).pc = Resched.prog.length) ∧
    (∀ {s'}, Run Serial.prog k s s' c → (s'.cpu k).pc = Serial.prog.length) ∧
    (∀ {s'}, Run Keyboard.prog k s s' c → (s'.cpu k).pc = Keyboard.prog.length) ∧
    (∀ {s'}, Run Spurious.prog k s s' c → (s'.cpu k).pc = Spurious.prog.length) :=
  Arch.Stub.stubs_bounded h0 hc

open Model Files.Unmasked in
/-- files/unmasked.lean, `never_masks`: a program none of whose
instructions writes the interrupt flag ends every path of its
instructions with the flag as it began (`FlagRun`: an instruction
that does write it may leave it either way). -/
theorem flag_never_masks {prog : List Instr} (h : flagFree prog = true) {m m' : Bool}
    {pcs : List Nat} (r : FlagRun prog m pcs m') : m' = m :=
  Files.Unmasked.never_masks h r

open Model Files.Unmasked in
/-- files/unmasked.lean, the `*_unmasked` theorems, with
unmasked_lend.lean's and adaptive_gate2.lean's: entered unmasked,
the hand-off lock's two bodies (the kernel's adaptive lock since the
hand-off switch) and each emitted program of the file layer are
unmasked after any path of their own instructions: at each acquire,
through each section, at each release. -/
theorem locks_never_masked :
    Unmasked (compile Concurrency.Adaptive.Spec.gate2Acquire 0) ∧
    Unmasked (compile Concurrency.Adaptive.Spec.gate2Release 0) ∧
    Unmasked Files.TmpfsDir.prog ∧ Unmasked Files.TmpfsDir.Rename.prog ∧
    Unmasked Files.TmpfsPages.prog ∧ Unmasked Files.Mtabd.prog ∧
    Unmasked Files.FuseNode.prog ∧ Unmasked Files.Epoll.prog ∧ Unmasked Files.Pipe2.prog ∧
    (Unmasked Files.Fsc.progA ∧ Unmasked Files.Fsc.progLend) ∧
    (Unmasked Files.Fdg.progA ∧ Unmasked Files.Fdg.progLend) ∧ Unmasked Files.Unixname.prog ∧
    Unmasked Files.Vn.prog :=
  ⟨Concurrency.Adaptive.Spec.gate2_acquire_unmasked,
   Concurrency.Adaptive.Spec.gate2_release_unmasked, tmpfs_dir_unmasked, tmpfs_rename_unmasked,
   tmpfs_pages_unmasked,
   mtabd_unmasked, fuse_node_unmasked, epoll_unmasked, pipe2_unmasked,
   ⟨fscontext_unmasked.1, fscontext_unmasked_lend⟩,
   ⟨fdg_unmasked.1, fdg_unmasked_lend⟩, unixname_unmasked, vnode_unmasked⟩

open Model Files.Unmasked Concurrency.UnmaskedRest Concurrency.UnmaskedLend in
/-- concurrency/unmasked_rest.lean and concurrency/unmasked_lend.lean
(Linear PEB-1122): the same `Unmasked` theorem (backed by statement-level
`stmtFlagFree` closing the `.call` hole) for proc/mm, the allocators
(frame, slab, kva, boot_alloc, share, kva_region, slot_arena, thread_alloc),
address spaces (space), the remaining emitted adaptive-lock clients
(tmpfs_held, vcount, calls_fdg, walk, tty/ldisc, proc_table, proc_tree,
sigfatal, sigtake), and syscall/dispatch — on both abstract and hand-off
(`progLend`) listings where present. -/
theorem locks_never_masked_rest :
    (Unmasked Proc.Mm.prog ∧ Unmasked Proc.Mm.progLend) ∧
    (Unmasked MemoryManagement.Frame.progA ∧ Unmasked MemoryManagement.Frame.progLend) ∧
    (Unmasked MemoryManagement.Slab.progA ∧ Unmasked MemoryManagement.Slab.progLend) ∧
    (Unmasked VM.Kva.progA ∧ Unmasked VM.Kva.progLend) ∧
    (Unmasked VM.Space.progA ∧ Unmasked VM.Space.progLend) ∧
    (Unmasked Files.TmpfsHeld.prog ∧ Unmasked Files.TmpfsHeld.progLend) ∧
    (Unmasked Devices.Tty.Lock.progA ∧ Unmasked Devices.Tty.Lend.progLend) ∧
    Unmasked Devices.Tty.Io.progT ∧ Unmasked Devices.Tty.RW.progR ∧
    Unmasked Proc.Table.prog ∧ Unmasked Proc.Tree.prog ∧
    Unmasked Proc.Sigfatal.prog ∧ Unmasked Proc.Sigtake.prog ∧
    Unmasked MemoryManagement.Boot.prog ∧ Unmasked MM.Share.prog ∧
    Unmasked VM.KvaRegion.prog ∧
    (∀ A, Unmasked (VM.SlotArena.prog A)) ∧
    (∀ cap, Unmasked (Threads.Alloc.prog cap)) ∧
    Unmasked Syscall.Dispatch.prog :=
  ⟨⟨mm_unmasked, mm_unmasked_lend⟩,
   ⟨frame_unmasked, frame_unmasked_lend⟩,
   ⟨slab_unmasked, slab_unmasked_lend⟩,
   ⟨kva_unmasked, kva_unmasked_lend⟩,
   ⟨space_unmasked, space_unmasked_lend⟩,
   ⟨tmpfs_held_unmasked, tmpfs_held_unmasked_lend⟩,
   ⟨ldisc_lock_unmasked, ldisc_unmasked_lend⟩,
   tty_io_unmasked, tty_rw_unmasked,
   proc_table_unmasked, proc_tree_unmasked, sigfatal_unmasked, sigtake_unmasked,
   boot_alloc_unmasked, share_unmasked, kva_region_unmasked,
   slot_arena_unmasked, thread_alloc_unmasked, dispatch_unmasked⟩

open Model Files.Unmasked Concurrency.UnmaskedRest Concurrency.UnmaskedLend in
/-- concurrency/unmasked_rest.lean and concurrency/unmasked_lend.lean:
the address-space shootdown programs (`kva`, `space`, both abstract and
`progLend`) are unmasked outside their named shootdown pcs, and the two
emitted programs that mask on purpose (`xcall2`, `space_switch`) are
unmasked on their thread arms outside their bounded windows (`Alone.push`,
`Alone.poll`, `Alone.switch` in `INTR_OFF_MAX`). -/
theorem masked_windows_bounded (n : Nat) :
    (∀ {pcs m'}, (∀ pc ∈ pcs, VM.Kva.lmap.φ pc ≠ 67) →
      FlagRunOr kvaXcallPrims VM.Kva.progLend false pcs m' → m' = false) ∧
    (∀ {pcs m'}, (∀ pc ∈ pcs, VM.Space.lmap.φ pc ≠ 69 ∧ VM.Space.lmap.φ pc ≠ 180 ∧ VM.Space.lmap.φ pc ≠ 217) →
      FlagRunOr spaceXcallPrims VM.Space.progLend false pcs m' → m' = false) ∧
    (∀ {pc m}, MaskReach Concurrency.XCall2.prog xcall2ThreadArm 0 false pc m →
      ¬ (21 ≤ pc ∧ pc ≤ 24) → ¬ (34 ≤ pc ∧ pc ≤ 48) → m = false) ∧
    (∀ {pc m}, MaskReach VM.Switch.prog switchThreadArm 0 false pc m →
      ¬ (28 ≤ pc ∧ pc ≤ 36) → ¬ (66 ≤ pc ∧ pc ≤ 74) → m = false) ∧
    (Concurrency.XCall2.XCALL_PUSH_MAX ≤ Arch.IntrOff.INTR_OFF_MAX n ∧
     Concurrency.XCall2.XCALL_POLL_MAX n ≤ Arch.IntrOff.INTR_OFF_MAX n ∧
     VM.Switch.SPACE_SWITCH_MAX ≤ Arch.IntrOff.INTR_OFF_MAX n) :=
  ⟨fun h r => kva_outside_xcall_lend h r,
   fun h r => space_outside_xcall_lend h r,
   fun hr h1 h2 => xcall2_unmasked_outside hr h1 h2,
   fun hr h1 h2 => space_switch_unmasked_outside hr h1 h2,
   ⟨(xcall2_windows_in_intr_off_max n).2.2.1,
    (xcall2_windows_in_intr_off_max n).2.2.2,
    (space_switch_windows_in_intr_off_max n).2⟩⟩

def stubsAreBounded : Row where
  guarantee := "Stubs are bounded"
  status := .backedInPart
  theorems := [``Files.Unmasked.never_masks, ``Files.Unmasked.stmtFlagFree_compile,
    ``Concurrency.Adaptive.Spec.gate2_acquire_unmasked,
    ``Concurrency.Adaptive.Spec.gate2_release_unmasked, ``Files.Unmasked.tmpfs_dir_unmasked,
    ``Files.Unmasked.tmpfs_rename_unmasked, ``Files.Unmasked.tmpfs_pages_unmasked, ``Files.Unmasked.mtabd_unmasked,
    ``Files.Unmasked.fuse_node_unmasked, ``Files.Unmasked.epoll_unmasked,
    ``Files.Unmasked.pipe2_unmasked, ``Files.Unmasked.fscontext_unmasked,
    ``Files.Unmasked.fscontext_unmasked_lend,
    ``Files.Unmasked.fdg_unmasked, ``Files.Unmasked.fdg_unmasked_lend, ``Files.Unmasked.unixname_unmasked,
    ``Files.Unmasked.vnode_unmasked,
    ``Concurrency.UnmaskedRest.mm_unmasked, ``Concurrency.UnmaskedLend.mm_unmasked_lend,
    ``Concurrency.UnmaskedRest.frame_unmasked, ``Concurrency.UnmaskedLend.frame_unmasked_lend,
    ``Concurrency.UnmaskedRest.slab_unmasked, ``Concurrency.UnmaskedLend.slab_unmasked_lend,
    ``Concurrency.UnmaskedRest.kva_unmasked, ``Concurrency.UnmaskedLend.kva_outside_xcall_lend,
    ``Concurrency.UnmaskedRest.space_unmasked, ``Concurrency.UnmaskedLend.space_outside_xcall_lend,
    ``Concurrency.UnmaskedRest.xcall2_unmasked_outside, ``Concurrency.UnmaskedRest.space_switch_unmasked_outside,
    ``Concurrency.UnmaskedRest.tmpfs_held_unmasked, ``Concurrency.UnmaskedLend.tmpfs_held_unmasked_lend,
    ``Concurrency.UnmaskedRest.ldisc_lock_unmasked, ``Concurrency.UnmaskedLend.ldisc_unmasked_lend,
    ``Concurrency.UnmaskedRest.tty_io_unmasked, ``Concurrency.UnmaskedRest.tty_rw_unmasked,
    ``Concurrency.UnmaskedRest.proc_table_unmasked, ``Concurrency.UnmaskedRest.proc_tree_unmasked,
    ``Concurrency.UnmaskedRest.sigfatal_unmasked, ``Concurrency.UnmaskedRest.sigtake_unmasked,
    ``Concurrency.UnmaskedRest.boot_alloc_unmasked, ``Concurrency.UnmaskedRest.share_unmasked,
    ``Concurrency.UnmaskedRest.kva_region_unmasked, ``Concurrency.UnmaskedRest.slot_arena_unmasked,
    ``Concurrency.UnmaskedRest.thread_alloc_unmasked, ``Concurrency.UnmaskedRest.dispatch_unmasked,
    ``Scheduler.WakeBatch.stub_ranked, ``Concurrency.XCall2.call_bounded,
    ``Concurrency.XCall2.stub_bounded, ``Concurrency.XCall2.push_bounded,
    ``Concurrency.XCall2.poll_bounded, ``Concurrency.XCall2.masked_max_eq,
    ``Arch.Stub.stubs_bounded, ``Arch.Stub.Timer.timer_stub_bounded,
    ``Arch.Stub.Resched.resched_stub_bounded, ``Arch.Stub.Serial.serial_stub_bounded,
    ``Arch.Stub.Keyboard.keyboard_stub_bounded, ``Arch.Stub.Spurious.spurious_stub_bounded]
  «instance» := [
    "wake stub: wakebatch.lean's prog over n + n agents under Allowed M; STUB_WAKE_MAX := 14 of the stub's own model steps",
    "The programs in arch/x86_64/hal/*_stub.lean run from pc 0 on " ++
      "any n CPUs. Run preserves the stub CPU's pc and locals " ++
      "between its own steps. The bounds in those steps are " ++
      "STUB_TICK_MAX := 171, STUB_RESCHED_MAX := 5, STUB_SERIAL_MAX " ++
      ":= 24, STUB_KBD_MAX := 24, STUB_SPURIOUS_MAX := 0. STUB_MAX " ++
      "is the largest of these and STUB_WAKE_MAX, attained by the " ++
      "timer",
    "cross-call: xcall2.lean's prog over n + n agents (n + n ≤ 4096) under the pace arrive IPI; CALL IPI n := ISSUE n + (n - 1) * WAIT IPI n + FIN n, H := 16, counted in steps of the agents awaited (AwC i), several CPUs' levels",
    "cross-call stub, push window and poll, each alone (xcall2_masked.lean): XCALL_STUB_MAX n := 7 + 16 (n - 1) and XCALL_POLL_MAX n := POLL n - 4 in steps of the agents awaited (AwS t, AwP i) under arrive IPI; XCALL_PUSH_MAX := 4 of the pusher's own steps on any schedule; XCALL_MASKED_MAX n the largest of the three",
    "never masked (files/unmasked.lean, files/unmasked_lend.lean, concurrency/unmasked_rest.lean, concurrency/unmasked_lend.lean, model/FlagStmt.lean): every emitted adaptive-lock client, allocator, and syscall/dispatch, on both its abstract listing and its hand-off (`progLend`) listing where present, with statement-level `stmtFlagFree` closing `.call` texts; plus shootdown-only `unmasked_outside` for kva and space (via lmap.φ) and `MaskReach` windowed theorems for xcall2 (pcs 21..24, 34..48) and space_switch (pcs 28..36, 66..74) naming Alone.push, Alone.poll, and Alone.switch in INTR_OFF_MAX"]
  trusted := [
    "concurrency/xcall2_irq.lean and xcall2_bound.lean, \"What is read, not proved\": that an x86 interrupt is the discipline, and that the cross-call IPI is delivered within IPI_MAX of the push to an unmasked CPU (arch/x86_64/INVARIANTS.md)",
    "arch/x86_64/INVARIANTS.md, Cross-call handlers: the handlers (TLB flush, stop) and hal/mmu.c, trusted",
    "arch/x86_64/INVARIANTS.md, Constants, STUB_MAX: that the stubs' trusted C (hal/apic.c's handlers, hal/serial.c's and hal/keyboard.c's, sched_tick, sched_resched_stub and sched_stub_wake's tail in scheduler/sched.c, callout_tick_stub in time/callout_glue.c, apic_eoi and smp_send_resched) has the paths the modules write, read; that a model step is a bounded number of instructions, a wrmsr one step",
    "concurrency/xcall_irq.lean: an initiator holds no core lock, a rule on the callers nothing checks"]
  notCovered := [
    "\"Completes within INTR_OFF_MAX\": STUB_MAX and XCALL_STUB_MAX n are terms of INTR_OFF_MAX n (arch/x86_64/hal/intr_off_max.lean, STUB_ANY_MAX in the interrupt's head; stubs_le, xcall_stub_le), so each is at most it by chain_bounded's arithmetic; the bounds are in model steps.",
    "The cross-call handlers' own bodies (TLB flush, stop) have no bound by a theorem: stub_bounded and call_bounded count a handler's run as one step (arch/x86_64/INVARIANTS.md, xcall_handlers.c). The stop stub never returns, by design.",
    "The gate and the exit around each stub (hal/entry.lean's 64 instructions, trap.lean's dispatch) are not in the stubs' programs; intr_off_max.lean adds their constants to the stub's in the interrupt's head (ENTRY_ASM_MAX, DISPATCH_MAX), as arithmetic, not as one program.",
    "The stubs' programs are of their text, not of the C compiled: the trusted bodies are counted by reading, and the fetch-or of handoff_post is one instruction of any result in the model (no fetch-or in model/Lang.lean).",
    "\"The only ways interrupts are ever masked\" has no theorem of the whole kernel: each program's masked pcs are a hand-written `masked` set, and no theorem enumerates the intr_off sites of the kernel. What is proved is one part: the adaptive lock's bodies, every emitted adaptive-lock client, the allocators, and syscall/dispatch have no instruction or `.call` text that writes the flag (`locks_never_masked`, `locks_never_masked_rest`), and `kva`, `space`, `xcall2`, and `space_switch` mask only in named windows inside `INTR_OFF_MAX` (`masked_windows_bounded`); trusted callees that mask internally (cross-calls, `fpu_sync`) and the trusted C around them are read, asserted at every acquire and release (`concurrency/lockorder.c`, permanent), and bring-up sites are pinned statically (`tools/bringupcheck.py`).",
    "The poll's and the stub's bounds alone are in awaited steps of several agents under a pace standing for IPI delivery; only the push window's is of its CPU's own steps on every schedule.",
    "\"A handler stays code that never waits\" is not stated."]

/-! ## 10. Kernel-mode faults

> Kernel-mode faults. A fault taken at supervisor privilege is fatal
> unless the faulting instruction is a user-access site. At a
> user-access site the fault is the faulting thread's own: the handler
> runs as that thread, on its stack, in thread context, and either
> resumes at the site's fix-up with the primitive reporting failure,
> or makes the access possible (...) and resumes the instruction.
> (...) The handler is not a stub: it may take the address space's
> locks, allocate, initiate a cross-call and block. What makes this
> sound is the precondition every copy primitive carries: it is called
> in thread context, with preemption enabled, holding no core lock and
> no lock the fault handler may take (...). A fault on the kernel half
> is fatal everywhere (...). Besides stubs, the only things that can
> enter at an arbitrary kernel instruction are such faults, non-maskable
> interrupts and machine checks; the faults are fatal there, and the
> other two are fatal until a handler written to the stub's rule
> exists for them. (Text abridged at the marks; INVARIANTS.md has it
> whole.)
-/

open Arch.Uaccess in
/-- uaccess_table.lean, `trap_fatal`: on the copy machine with a
complete table, a trap that is not a page fault, or is on the kernel
half, or is not at a REP MOVSB, panics. -/
theorem uaccess_trap_fatal {I : Image} {o : Out} {cr2 : Nat} {m : Machine} (C : Complete I)
    (h : o ≠ .pf ∨ USER_TOP ≤ cr2 ∨ I.code[m.pc]? ≠ some .repMovsb) :
    (trap I o cr2 m).st = .panicked :=
  Arch.Uaccess.trap_fatal C h

open Arch.Uaccess in
/-- uaccess_table.lean, `fault_at_site`: a step that records a fault
is at a site, on a user-half address, and goes on at the next pc. -/
theorem uaccess_fault_at_site {E : Env} {I : Image} {m m' : Machine} (C : Complete I)
    (hs : Step E I m m') (hf : m'.faults ≠ m.faults) :
    I.code[m.pc]? = some .repMovsb ∧ m'.pc = m.pc + 1 ∧
    ∃ a, a < USER_TOP ∧ m'.faults = a :: m.faults :=
  Arch.Uaccess.fault_at_site C hs hf

open Model Arch.Trap in
/-- trap.lean, `kernel_fault`: in intr_dispatch, a kernel-mode
exception with no registered handler that reaches the body's end is a
page fault that uaccess_fixup landed. -/
theorem trap_kernel_fault {n : Nat} {s0 s : Sys n} (h0 : ∀ c, (s0.cpu c).pc = 0)
    (h : Reach prog s0 s) (c : Fin n) (hpc : (s.cpu c).pc = 26) (hk : KX (s.cpu c)) :
    (s.cpu c).l "w" = 3 ∧ (s.cpu c).l "vec" = 14 ∧ (s.cpu c).l "fixed" = 1 :=
  Arch.Trap.kernel_fault h0 h c hpc hk

open Model Arch.Trap in
/-- trap.lean, `panic_held`: a CPU in intr_dispatch's panic (pc 21 to
22) is there for a kernel-mode exception that is not a landed page
fault. -/
theorem trap_panic_held {n : Nat} {s0 s : Sys n} (h0 : ∀ c, (s0.cpu c).pc = 0)
    (h : Reach prog s0 s) (c : Fin n) (hpc : 21 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 22) :
    Panic (s.cpu c) :=
  Arch.Trap.panic_held h0 h c hpc

open Model Arch.UaccessFixup in
/-- uaccess_fixup.lean, `walk_is_fixup`: the emitted table walk answers
as the model's `fixup` does. -/
theorem fixup_walk_is_fixup (G : Store) (table : List (Nat × Nat)) (ht : TableIs G table)
    {c : Cpu} (hp : Post G c) (hn : c.l "n" = table.length) :
    (c.l "ret" = 0 ∧ Arch.Uaccess.fixup table (c.l "cr2") (c.l "rip") = none) ∨
    (c.l "ret" = 1 ∧ Arch.Uaccess.fixup table (c.l "cr2") (c.l "rip") = some (c.l "land")) :=
  Arch.UaccessFixup.walk_is_fixup G table ht hp hn

open Arch.Entry in
/-- entry.lean, `fault_lands`: a ring-0 page fault whose dispatcher
rewrites rip to the landing returns there, on the same stack. -/
theorem entry_fault_lands (E : Env) (e l : Nat) (x : Ctx) (top : Nat) (rest : List Nat)
    (hx : x.cs % 4 = 0) (hd : E.disp (frame x PF e) = frame { x with rip := l } PF e) :
    (run E (code PF) 64 (deliver PF e x top rest)).out = some { x with rip := l } ∧
    (run E (code PF) 64 (deliver PF e x top rest)).stack = rest ∧
    (run E (code PF) 64 (deliver PF e x top rest)).swapped = false :=
  Arch.Entry.fault_lands E e l x top rest hx hd

def kernelModeFaults : Row where
  guarantee := "Kernel-mode faults"
  status := .backedInPart
  theorems := [``Arch.Uaccess.trap_fatal, ``Arch.Uaccess.fault_at_site, ``Arch.Trap.kernel_fault,
    ``Arch.Trap.panic_held, ``Arch.UaccessFixup.walk_is_fixup, ``Arch.Entry.fault_lands]
  «instance» := [
    "uaccess: the copy machine, one CPU, any image with a complete table",
    "trap: trap.lean's prog (intr_dispatch in a loop, the frame's words chosen), any n CPUs, from any state with every pc 0",
    "fixup: the emitted walk's post-state, any table the globals hold (TableIs)",
    "entry: entry.lean's machine for hal/entry.S's stub of vector PF, 64 steps, the dispatcher an environment function"]
  trusted := [
    "arch/x86_64/INVARIANTS.md, hal/entry.S, hal/trap.c, hal/idt.c and hal/user.c entries; the SDM's delivery of an exception (entry.lean's deliver)",
    "trap.lean, \"What is read, not proved\": the call texts (ring = f->cs & 3, fn = intr_handlers[vec]), panic does not return, the frame written only through the three writers",
    "uaccess_fixup.lean: the trap's path calls the walk for a page fault at CPL 0 and resumes through the frame",
    "the copy primitive's precondition (thread context, preemption on, no core lock, no lock the handler takes), vm/INVARIANTS.md, \"Copy-on-write\": a rule on callers"]
  notCovered := [
    "The joins are by hypothesis: entry.lean's fault_lands takes the dispatcher's rewrite of rip as hd, which trap.lean's kernel_fault and uaccess_fixup.lean's walk_is_fixup state of other programs; no theorem composes the three.",
    "A kernel-mode exception with a registered handler (fn ≠ 0) is routed to it before the exception path; KX excludes it, so such a fault's fate is not stated.",
    "\"The handler runs as that thread, on its stack, in thread context\" and \"may take locks, allocate, initiate a cross-call and block\" are not stated by a theorem; that the copy primitives' callers keep the precondition is not proved of the callers.",
    "\"Or makes the access possible and resumes\" is done on x86_64 by the primitive's retry (uaccess_wrap.lean), whose fault-in is vm's and trusted here.",
    "Non-maskable interrupts and machine checks have no theorem.",
    "\"A fault on the kernel half is fatal everywhere\" is stated for the copy machine (trap_fatal, USER_TOP ≤ cr2) and for the dispatch's panic; that a kernel mapping is removed only after its last use is vm's and not cited."]

/-! ## 11. Threads are conserved

> Threads are conserved. Every thread that exists is in exactly one
> of: running on exactly one CPU, runnable on exactly one run queue,
> waking on exactly one CPU's wake list, or blocked in exactly one
> named wait state. A thread is never in two of these at once, and
> never in none of them. Waking is the brief state between a stub's
> wake and the target CPU's scheduler draining its wake list; see
> concurrency/INVARIANTS.md.
-/

open Model Scheduler.Whole4 in
/-- whole4_thm.lean (of the loop the kernel runs), `owner_unique`: a worker thread is owned (run,
picked or switched to) by at most one CPU. -/
theorem whole_owner_unique {n : Nat} {c : Sys n} (hn : n ≤ Scheduler.Loop.NCPU)
    (h : Reach prog (init n) c) (k k' : Fin n) (τ : Nat) (hw : Scheduler.Loop.isWorker τ)
    (h1 : ownsQ c.g (c.cpu k) τ) (h2 : ownsQ c.g (c.cpu k') τ) : k = k' :=
  Scheduler.Whole4.owner_unique hn h k k' τ hw h1 h2

open Model Scheduler.Whole4 Threads in
/-- whole4_thm.lean (of the loop the kernel runs), `runnable_queued`: a RUNNABLE worker is on a run
queue or popped by a CPU. -/
theorem whole_runnable_queued {n : Nat} {c : Sys n} (hn : n ≤ Scheduler.Loop.NCPU)
    (h : Reach Scheduler.Whole4.prog (init n) c) (τ : Nat) (hw : Scheduler.Loop.isWorker τ)
    (hs : c.g "state" τ = RUNNABLE) :
    (∃ i M, Chain (Scheduler.Fifo.Nx c.g) (c.g "qhead" i) M ∧ τ ∈ M) ∨ ∃ k, popped (c.cpu k) τ :=
  Scheduler.Whole4.runnable_queued hn h τ hw hs

open Model Scheduler.Whole4 in
/-- whole4_thm.lean (of the loop the kernel runs), `queues_separate`: a run queue has no repeats and
a thread on two queues' chains is on one queue. -/
theorem whole_queues_separate {n : Nat} {c : Sys n} (hn : n ≤ Scheduler.Loop.NCPU)
    (h : Reach Scheduler.Whole4.prog (init n) c) (i i' : Nat) (M M' : List Nat)
    (hc : Chain (Scheduler.Fifo.Nx c.g) (c.g "qhead" i) M)
    (hc' : Chain (Scheduler.Fifo.Nx c.g) (c.g "qhead" i') M') :
    M.Nodup ∧ ∀ τ, τ ∈ M → τ ∈ M' → i = i' :=
  Scheduler.Whole4.queues_separate hn h i i' M M' hc hc'

open Model Scheduler.Whole4 Threads in
/-- whole4_thm.lean (of the loop the kernel runs), `waking_held`: a WAKING worker is in a waker's
hand, on a wake list or on a CPU's drained chain. -/
theorem whole_waking_held {n : Nat} {c : Sys n} (hn : n ≤ Scheduler.Loop.NCPU)
    (h : Reach Scheduler.Whole4.prog (init n) c) (τ : Nat) (hw : Scheduler.Loop.isWorker τ)
    (hs : c.g "state" τ = WAKING) :
    (∃ k, wakingQ (c.cpu k) τ) ∨ (∃ d M, Chain (WSucc c) (c.g "whead" d) M ∧ τ ∈ M) ∨
    (∃ k M, Chain (WSucc c) (droot (c.cpu k)) M ∧ τ ∈ M) :=
  Scheduler.Whole4.waking_held hn h τ hw hs

open Model Scheduler.Whole4 in
/-- whole4_thm.lean (of the loop the kernel runs), `lists_separate`: a wake list has no repeats, a
thread is on one CPU's list, and not on a drained chain besides. -/
theorem whole_lists_separate {n : Nat} {c : Sys n} (hn : n ≤ Scheduler.Loop.NCPU)
    (h : Reach prog (init n) c) (d d' : Nat) (k : Fin n) (M M' D : List Nat)
    (hc : Chain (WSucc c) (c.g "whead" d) M) (hc' : Chain (WSucc c) (c.g "whead" d') M')
    (hD : Chain (WSucc c) (droot (c.cpu k)) D) :
    M.Nodup ∧ (∀ τ, τ ∈ M → τ ∈ M' → d = d') ∧ ∀ τ, τ ∈ M → τ ∉ D :=
  Scheduler.Whole4.lists_separate hn h d d' k M M' D hc hc' hD

open Model Scheduler.RunQueue3 in
/-- runqueue3_thm.lean, `blocked_nowhere`: of the run queue's own
program, the kernel's enqueue's, a BLOCKED thread is owned by no CPU, moved by none and on no
queue. -/
theorem runqueue_blocked_nowhere {n : Nat} {s : Sys n} (h : Reach prog (init n) s) :
    BlockedNowhere s :=
  Scheduler.RunQueue3.blocked_nowhere h

open Model Threads Threads.Life2 in
/-- life2_thm.lean, `recycle_published`: of the scheduler's program
with creation and exit in it, the record thread_free resets has
exited, is published BLOCKED, is enrolled nowhere, is owned by no CPU
and in no CPU's hand, and one CPU is at a thread_free. -/
theorem life2_recycle_published {n : Nat} {s : Sys n} (hn : n ≤ Scheduler.Loop.NCPU)
    (h : Reach Threads.Life2.prog (init n) s) (k : Fin n)
    (hp : 38 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 42) :
    Scheduler.Loop.isWorker ((s.cpu k).l "rz") ∧
    s.g "dead" ((s.cpu k).l "rz") = 1 ∧
    s.g "state" ((s.cpu k).l "rz") = BLOCKED ∧
    s.g "enr" ((s.cpu k).l "rz") = 0 ∧
    (∀ c, ¬ own2 s.g (s.cpu c) ((s.cpu k).l "rz")) ∧
    (∀ c : Fin n, ¬ firm (s.cpu c) ((s.cpu k).l "rz") ∧ ¬ tent (s.cpu c) ((s.cpu k).l "rz")) ∧
    (∀ c : Fin n, (38 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 42) → c = k) :=
  Threads.Life2.recycle_published hn h k hp

open Model Threads Threads.Life2 in
/-- life2_thm.lean, `zombie_states`: an exited thread, until its
record is recycled, is RUNNING and owned by a CPU, or BLOCKED. -/
theorem life2_zombie_states {n : Nat} {s : Sys n} (hn : n ≤ Scheduler.Loop.NCPU)
    (h : Reach Threads.Life2.prog (init n) s) (τ : Nat) (hd : s.g "dead" τ = 1) :
    Scheduler.Loop.isWorker τ ∧
    ((s.g "state" τ = RUNNING ∧ ∃ c, own2 s.g (s.cpu c) τ) ∨ s.g "state" τ = BLOCKED) :=
  Threads.Life2.zombie_states hn h τ hd

open Model Threads Threads.Life2 in
/-- life2_thm.lean, `arrival_holds`: the thread an arrival's
compare-and-swap is aimed at is the target the work named, a worker,
BLOCKED, not exited and not enrolled. -/
theorem life2_arrival_holds {n : Nat} {s : Sys n} (hn : n ≤ Scheduler.Loop.NCPU)
    (h : Reach Threads.Life2.prog (init n) s) (k : Fin n) (hp : (s.cpu k).pc = 225) :
    (s.cpu k).l "t" = (s.cpu k).l "tg" ∧ Scheduler.Loop.isWorker ((s.cpu k).l "t") ∧
      s.g "state" ((s.cpu k).l "t") = BLOCKED ∧ s.g "dead" ((s.cpu k).l "t") = 0 ∧
      s.g "enr" ((s.cpu k).l "t") = 0 :=
  Threads.Life2.arrival_holds hn h k hp

open Model Threads.Life2 in
/-- life2_thm.lean, `hand_exclusive`: a worker is in at most one
CPU's hand, firmly or tentatively. -/
theorem life2_hand_exclusive {n : Nat} {s : Sys n} (hn : n ≤ Scheduler.Loop.NCPU)
    (h : Reach Threads.Life2.prog (init n) s) {τ : Nat} (hw : Scheduler.Loop.isWorker τ)
    {c c' : Fin n} (hc : firm (s.cpu c) τ ∨ tent (s.cpu c) τ)
    (hc' : firm (s.cpu c') τ ∨ tent (s.cpu c') τ) : c = c' :=
  Threads.Life2.hand_exclusive hn h hw hc hc'

open Model Threads Threads.Life2 in
/-- life2_thm.lean, `firm_blocked`: a worker firmly in a CPU's hand
is born, BLOCKED, not exited and not enrolled. -/
theorem life2_firm_blocked {n : Nat} {s : Sys n} (hn : n ≤ Scheduler.Loop.NCPU)
    (h : Reach Threads.Life2.prog (init n) s) {τ : Nat} (hw : Scheduler.Loop.isWorker τ)
    {c : Fin n} (hc : firm (s.cpu c) τ) :
    s.g "born" τ ≠ 0 ∧ s.g "state" τ = BLOCKED ∧ s.g "dead" τ = 0 ∧ s.g "enr" τ = 0 :=
  Threads.Life2.firm_blocked hn h hw hc

open Model Threads Threads.Life2 in
/-- life2_thm.lean, `enrolled_parked`: an enrolled worker, or one a
waker holds tentatively, is born, has not exited, and is BLOCKED, or
run by a CPU armed for a switch with SCHED_BLOCK recorded, or
switched from so and being published. -/
theorem life2_enrolled_parked {n : Nat} {s : Sys n} (hn : n ≤ Scheduler.Loop.NCPU)
    (h : Reach Threads.Life2.prog (init n) s) {τ : Nat} (hw : Scheduler.Loop.isWorker τ)
    (he : s.g "enr" τ = 1 ∨ ∃ c : Fin n, tent (s.cpu c) τ) :
    s.g "born" τ ≠ 0 ∧ s.g "dead" τ = 0 ∧
      (s.g "state" τ = BLOCKED ∨
        ∃ c : Fin n, onWay s.g (s.cpu c) τ ∨ publishing s.g (s.cpu c) τ) :=
  Threads.Life2.enrolled_parked hn h hw he

open Model Threads Threads.Life2 in
/-- life2_thm.lean, `cache_ok`: the thread cache's chain has no
repeat, and each record on it is a worker's, born, BLOCKED, not
exited, not enrolled and in no CPU's hand. -/
theorem life2_cache_ok {n : Nat} {s : Sys n} (hn : n ≤ Scheduler.Loop.NCPU)
    (h : Reach Threads.Life2.prog (init n) s) {Lx : List Nat}
    (hc : Chain (Threads.Life.nx s.g) (s.g "chead" 0) Lx) :
    Lx.Nodup ∧ ∀ τ, τ ∈ Lx → Scheduler.Loop.isWorker τ ∧ s.g "born" τ ≠ 0 ∧
      s.g "state" τ = BLOCKED ∧ s.g "dead" τ = 0 ∧ s.g "enr" τ = 0 ∧
      ∀ c : Fin n, ¬ firm (s.cpu c) τ ∧ ¬ tent (s.cpu c) τ :=
  Threads.Life2.cache_ok hn h hc

open Scheduler.Whole4 in
/-- whole4_lh.lean, `queues_sound`, of the loop WITH LENDERS beside
it (whole4_la.lean's joined system): every reachable state has a
witness of the run queues' lists for which whole4_lq.lean's six
statements hold (the lists are lists and no thread is on two; the
membership words; a lender about to unlink finds its thread; an
enqueue's thread is fresh; RUNNABLE is on a list, popped or being
moved; one place at the queues). -/
theorem joined_queues_sound {n m : Nat} (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m}
    (hr : JReach x) : QueuesSound x :=
  Scheduler.Whole4.queues_sound hn hr

open Scheduler.Whole4 in
/-- whole4_lm.lean, `one_place_all`, of the same system: with the
six, the wake lists' words (no thread twice on them) and
whole4_lu.lean's four: a thread on the wake lists, in a wake's hand
or held by a CPU is in that place alone, but for the overlaps the
statements name; an idle thread in a CPU's slot is that CPU's. -/
theorem joined_one_place_all {n m : Nat} (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m}
    (hr : JReach x) : OnePlaceAll x :=
  Scheduler.Whole4.one_place_all hn hr

open Scheduler.Whole4 in
/-- whole4_lm.lean, `placed_all`, of the same system: the ten above
and whole4_lu.lean's P5 and P6: a WAKING or RUNNING thread that is
not an idle thread is in one of the places P5 lists, and a BLOCKED
one is in none. -/
theorem joined_placed_all {n m : Nat} (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m}
    (hr : JReach x) : PlacedAll x :=
  Scheduler.Whole4.placed_all hn hr

open Scheduler.Whole4 in
/-- whole4_lm.lean, `held_running`, of the same system: a thread in
one of the slots that name what a CPU runs or has claimed to run is
RUNNING. -/
theorem joined_held_running {n m : Nat} (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m}
    (hr : JReach x) : HeldRunning x :=
  Scheduler.Whole4.held_running hn hr

open Scheduler.Whole4 in
/-- whole4_je.lean, `stated_all`, of the same system: the twelve
above and whole4_jc.lean's three: a thread in a wake's hand or on
the wake lists is WAKING; a thread in an enqueue's hand is WAKING
in a woken thread's enqueue and RUNNING in a yielded thread's; and
P5 without the two places the machine never uses for a RUNNING
thread. -/
theorem joined_stated_all {n m : Nat} (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m}
    (hr : JReach x) : StatedAll x :=
  Scheduler.Whole4.stated_all hn hr

open Scheduler.Whole4 in
/-- whole4_je.lean, `idle_running`, of the same system: the idle
thread of a CPU past its boot's store of that thread's state word
is RUNNING. -/
theorem joined_idle_running {n m : Nat} (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m}
    (hr : JReach x) : IdleRunning x :=
  Scheduler.Whole4.idle_running hn hr

open Scheduler.Whole4 in
/-- whole4_je.lean, `slot_running`, of the same system: every thread
in such a CPU's slot is RUNNING, its idle thread too. -/
theorem joined_slot_running {n m : Nat} (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m}
    (hr : JReach x) : SlotRunning x :=
  Scheduler.Whole4.slot_running hn hr

open Scheduler.Whole4 in
/-- whole4_je.lean, `pop_running`, of the same system: a thread in a
pick's hand past the pick's compare-and-swap is RUNNING. -/
theorem joined_pop_running {n m : Nat} (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m}
    (hr : JReach x) : PopRunning x :=
  Scheduler.Whole4.pop_running hn hr

def threadsAreConserved : Row where
  guarantee := "Threads are conserved"
  status := .backedInPart
  theorems := [``Scheduler.Whole4.owner_unique, ``Scheduler.Whole4.runnable_queued,
    ``Scheduler.Whole4.queues_separate, ``Scheduler.Whole4.waking_held,
    ``Scheduler.Whole4.lists_separate, ``Scheduler.RunQueue3.blocked_nowhere,
    ``Scheduler.Whole4.queues_sound, ``Scheduler.Whole4.one_place_all,
    ``Scheduler.Whole4.placed_all, ``Scheduler.Whole4.held_running,
    ``Scheduler.Whole4.stated_all, ``Scheduler.Whole4.idle_running,
    ``Scheduler.Whole4.slot_running, ``Scheduler.Whole4.pop_running,
    ``Threads.Life2.recycle_published, ``Threads.Life2.zombie_states,
    ``Threads.Life2.arrival_holds, ``Threads.Life2.hand_exclusive, ``Threads.Life2.firm_blocked,
    ``Threads.Life2.enrolled_parked, ``Threads.Life2.cache_ok, ``Threads.Life2.life_tso,
    ``Threads.Life2.life_tso_own,
    ``Threads.Life2.recycle_published_tso, ``Threads.Life2.zombie_states_tso,
    ``Threads.Life2.arrival_holds_tso, ``Threads.Life2.hand_exclusive_tso,
    ``Threads.Life2.firm_blocked_tso, ``Threads.Life2.enrolled_parked_tso,
    ``Threads.Life2.cache_ok_tso]
  «instance» := [
    "whole4: scheduler/whole4.lean's prog, the loop the kernel runs (the scheduler loop with the wake list's bodies, the drain in batches, and runqueue3.lean's enqueue, sched_enqueue_lent, the level read under the queue's lock, at its three sites; 284 instructions), n ≤ NCPU := 4 CPUs, NTHREADS := 12 (NWORK := 8 workers), NPRIO := 4, SC, lending off (no lending count is written), no sched_requeue_lent in the program, where the kernel since the lending switch (PEB-1099, 2026-12-04) lends and requeues beside this loop; the five loop theorems of this row are of it since G8p's L4 (2026-11-28), their statements whole3_thm.lean's at this program's pcs (whole4_thm.lean, read across whole4_r.lean's refinement); whole3's, of the enqueue before 2026-11-16, stand and are cited here only through life2",
    "whole4 with lenders: scheduler/whole4_la.lean's joined system (`Joint n m`, `JReach`): whole4.lean's prog on n ≤ NCPU := 4 CPUs and m lenders, any number, each forever on runqueue3.lean's listing held to the lender's path: it chooses a thread, moves one of that thread's lending counts by an add and calls sched_relevel(t, 0), the requeue (sched_requeue_lent) with its look; on one store and the same queue locks; NWORK := 8 workers, NPRIO := 4, SC; the kernel's instance is m = n, a lender being a CPU inside the lender's bracket (scheduler/lender_prims.h, trusted), and relevel's own-thread arm (a store to need_resched) is a party of no model; queues_sound, one_place_all, placed_all, held_running, stated_all, idle_running, slot_running and pop_running are of it, in its own words (whole4_lq.lean's six statements, whole4_lu.lean's P1 to P7, whole4_jc.lean's P8 to P11), not the five loop theorems' statements",
    "life2: threads/life2.lean's prog (whole3's program with the work at the head of the loop's body: thread_alloc from the thread cache and the first enqueue, a new thread's first act, thread_exit, the reaper's pass with thread_free, a waker that takes an enrolled thread by compare-and-swap; thread_alloc and thread_free the capped ones the C is emitted from, allocCap and freeCap; 449 instructions), n ≤ NCPU := 4 CPUs, 8 workers, SC, no discipline assumed of the run",
    "life2 under x86-TSO (the _tso theorems): model/Switch.lean's store-buffer machine on life2.lean's prog, a switch's save in the buffer, n ≤ NCPU := 4 CPUs; each theorem is of the drained view, which life_tso proves a state threads/life2_tso_prog.lean's comparison program reaches under SC (life2's prog with thread_reap's two stores of `reaping` made at once; until X12d also thread_exit's first read of `zombies` as a read of any value, gone with the exchange push), and life_tso_own a state life2's own prog reaches",
    "runqueue3: runqueue3.lean's own prog (the kernel's enqueue and requeue, the level read under the queue's lock; the pick is runqueue2's text), any n CPUs; blocked_nowhere is runqueue3_thm.lean's, the same statement runqueue2_thm.lean proves of the enqueue before"]
  trusted := [
    "scheduler/loop.lean's Assumptions beyond the model: ctx_switch is what `switch` says (arch/x86_64/INVARIANTS.md, hal/ctx.S); need_resched and slice are hints; schedule entered with the preemption count 0, or 1 holding exactly the sleep-queue lock",
    "with a requeue beside the loop (sched_requeue_lent, which every lender calls since the lending switch, PEB-1099, 2026-12-04): the five loop theorems of this row (owner_unique, runnable_queued, queues_separate, waking_held, lists_separate) are of the loop ALONE, and none of the five is proved, as stated, of the loop with lenders. What is proved of the two together is the joined system's three theorems, which say in that system's words what each of the five says: S5 for runnable_queued (with a third place, a lender moving the thread), S1 for queues_separate, P5's WAKING half for waking_held, the wake words' witness (no thread twice on the wake lists and drainers' chains) for lists_separate, P3 and P4 for owner_unique (of the slots that name a thread a CPU runs or has claimed, not of ownsQ); and P6 for blocked_nowhere, of the composed system. That those words are the five's is read, not proved. whole3_q's family proves the five of the loop before and of sched_requeue (runqueue2.lean's, a model's)",
    "of the joined system, read and not proved: at an enqueue's release (one pc past its RUNNABLE store) the six do not say that no second enqueue, pick or lender has the same thread; the queue's lock excludes it (whole4_lq.lean, \"Changed\")",
    "of the joined system, not proved: more than four CPUs, the kernel's MAX_CPUS being 8 (PEB-1177); x86-TSO (the joined system is SC; PEB-1182)"]
  notCovered := [
    "Of the loop with lenders (placed_all, stated_all): a thread that is not an idle thread is in at least one place unless BLOCKED and, but for the three overlaps whole4_lu.lean names, in at most one; not exactly one. The state word and the place are tied both ways for WAKING and RUNNING (stated_all: a thread in a wake's hand or on the wake lists is WAKING, one in an enqueue's hand is WAKING or RUNNING by whose enqueue it is, and its P5 is without the two places placed_all's P5 names that the machine never uses for a RUNNING thread; held_running; pop_running, a thread in a pick's hand past its claim is RUNNING). An idle thread is in none of these places; of it, the idle thread of a CPU past its boot's store of that word is RUNNING, its CPU running it or a worker (idle_running, slot_running), and nothing is said of a CPU before that store.",
    "\"Blocked in exactly one named wait state\" is not stated of the composed program: whole4 places RUNNING, RUNNABLE and WAKING threads, and BLOCKED ones only by the state word; of the loop with lenders a BLOCKED thread is in no place of the scheduler (placed_all's P6), and no theorem of either says which wait state names it: the sleep queues' placement (sleepq_wakers.lean's listed_in_wait) is of the sleep queue's own program.",
    "\"Never in two of these at once\" across the categories follows only through the one state word per thread, with exceptions in the theorems (queued_runnable's `linked`, popped); no theorem states the partition as one statement.",
    "\"Never in none of them\" is not stated as one theorem; each conclusion above is conditioned on the state word's value.",
    "The instance is fixed: at most 4 CPUs and 12 threads, the 4 idle threads excluded by isWorker. Creation and exit are in life2's program and not in whole4's: the life2 theorems place a worker that is unborn, cached, in a CPU's hand, enrolled or exited. life2 is whole3's program with that work at its head, the loop BEFORE the kernel's enqueue changed: the thread lifetime family is not ported onto whole4 (threads/, not G8p's), so of the running loop this row has the five loop theorems and of creation and exit it has them beside the enqueue before.",
    "In life2 a blocked thread's wait is one stand-in word (`enr`, for a sleep queue's list, a turnstile's FIFO or an armed callout) and its waker a stand-in for theirs; the queues themselves, and the stub's wake of its interrupt thread, are not in that program. A worker that is none of unborn, cached, held, enrolled or exited is \"its own\", and that those six are all the places is not stated as one theorem.",
    "whole4's and runqueue3's theorems are cited under sequential consistency (the loop's x86-TSO forms are scheduler/loop_tso4.lean's, restated in scheduler/Guarantees.lean, Switches publish late). life2's are cited under both; under x86-TSO they are of the drained view, which is a state of the comparison program and is not claimed to be one of life2's own program: thread_exit's first read of `zombies` can return a value no interleaving gives (threads/life2_tso_prog.lean's header)."]

/-! ## 12. No lost wakeups

> No lost wakeups. If a thread blocks waiting for a condition, and the
> condition is later made true, the thread becomes runnable. The
> mechanism by which this is achieved is specified in
> concurrency/INVARIANTS.md; this file only requires that it hold
> system-wide.
-/

open Time.Handoff in
/-- handoff.lean, `blocked_clean`: the interrupt thread is never
blocked outside its handler with the flag set. -/
theorem handoff_blocked_clean {m : M} (h : Reach m) (hb : m.st = .blocked) (hh : m.inH = false) :
    m.flag = false :=
  Time.Handoff.blocked_clean h hb hh

open Model Scheduler.Sleepq Threads in
/-- sleepq_wakers.lean, `wake_takes_one`: a waker at a wake holds a
blocked thread that is in its wait, on no list, and no other waker's. -/
theorem sleepq_wake_takes_one {n : Nat} {s : Sys n} (hn : n ≤ NTH) (h : Reach Scheduler.Sleepq.prog (init n) s)
    (c : Fin n) (hp : atWake (s.cpu c)) :
    (∃ w : Fin n, w.val + 1 = waking (s.cpu c) ∧ (view (s.cpu w)).ph = 4) ∧
    s.g "state" (waking (s.cpu c)) = Scheduler.Sleepq.BLOCKED ∧
    (∀ q l, 1 ≤ q → q ≤ NQ → Chain (Nxt s.g) (s.g "head" q) l → waking (s.cpu c) ∉ l) ∧
    (∀ c', atWake (s.cpu c') → waking (s.cpu c') = waking (s.cpu c) → c' = c) :=
  Scheduler.Sleepq.wake_takes_one hn h c hp

open Model Model.Seq Devices.Tty Concurrency.Adaptive Devices.Tty.Wait in
/-- ldisc_wait.lean, `no_lost_wakeup`: with no CPU in the section, a
reader waiting whose read is ready has its sequence word changed under
it, or some CPU is in the window that will wake it. -/
theorem tty_no_lost_wakeup {N : Nat} {s : Sys N} (h : Reach progW (init N) s)
    (hq : ∀ k : Fin N, Lock.inS (s.cpu k).pc = false) (r : Fin N) (hr : waitPh (s.cpu r))
    (hrd : Spec.ready ((absTio s.g).read ((s.cpu r).l "s18") ((s.cpu r).l "s17")) (absSt s.g)
      (((s.cpu r).l) "n") = true) :
    s.g "seq" 0 ≠ (s.cpu r).l "sq" ∨ ∃ k : Fin N, inWin (s.cpu k) :=
  Devices.Tty.Wait.no_lost_wakeup h hq r hr hrd

open Model in
/-- epoll_wake.lean, `no_lost_wakeup_all`: an epoll waiter blocked
with its sequence unchanged has no slot of its epoll reportable
(level-triggered, armed, or edge-triggered behind its file's
generation) unless some CPU owes a notify. -/
theorem epoll_no_lost_wakeup {n : Nat} {s : Sys n} (h : Reach Files.Epoll.prog (init n) s)
    (k : Fin n) (hp : 211 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 221)
    (hq : s.g "pseq" 0 = (s.cpu k).l "sq") (j : Nat) (hj : j < 64)
    (hrep : Files.Epoll.Rep s.g ((s.cpu k).l "ep") j) : ∃ c, Files.Epoll.OweP (s.cpu c) :=
  Files.Epoll.no_lost_wakeup_all h k hp hq j hj hrep

def noLostWakeups : Row where
  guarantee := "No lost wakeups"
  status := .backedInPart
  theorems := [``Time.Handoff.post_wakes_waiter, ``Time.Handoff.blocked_clean,
    ``Scheduler.Sleepq.wake_takes_one, ``Devices.Tty.Wait.no_lost_wakeup,
    ``Files.Epoll.no_lost_wakeup_all]
  «instance» := [
    "handoff: one interrupt thread and its stub on one CPU (handoff.lean's own machine); post_wakes_waiter is cited under \"Interrupts are threads\" and applies here too",
    "sleepq: sleepq.lean's prog, n ≤ NTH := 4 CPUs, NQ := 2 queues, SC",
    "tty: ldisc_wait.lean's progW (the reader's wait and the writers' wakes, the lock by its specification), any N CPUs, SC",
    "epoll: epoll.lean's prog (the epoll's calls and the files' events, the lock by its specification), any n CPUs, SC and x86-TSO; every slot, edge-triggered and disarmed included (PLAN.md, e2)"]
  trusted := [
    "time/handoff.lean, Assumptions beyond the model: the switched-to thread publishes the block before unmasking; the scheduler's liveness, by which a runnable thread runs",
    "devices/tty/ldisc_wait.lean's header: the sleep queue is its specification to a client, assumed; tty.c is this program around the discipline; no wrap of the sequence word",
    "the futex-shaped wait of concurrency/INVARIANTS.md, \"Sleep queue\", for the clients not cited",
    "files/epoll_wake.lean's header: epoll_block is blockBody (poll_wait and sleepq's wake_blocked, wait_reason, not joined); each file's poll and notify meet the test's events"]
  notCovered := [
    "\"System-wide\" is not stated: each mechanism is proved of its own program (the handoff, the sleep queue, one device's wait), and no theorem composes them or ranges over every wait in the kernel.",
    "\"The thread becomes runnable\" is the conclusion for the handoff alone; the sleep queue's theorem says a woken thread is in its wait and taken by one waker, the tty's says the reader's word changed or a waker is in its window, and that either ends in RUNNABLE is the scheduler's and other modules', not cited.",
    "\"Later made true\" is not a temporal statement in any cited theorem: each is an invariant of reachable states.",
    "Waits whose clients are trusted C (pipes beside pipe2_wakeup.lean, futexes, poll) are not cited; the adaptive lock's progress (the hand-off lock's: gatelock2_ws.lean's W1 to W5', backs_once and lends_bounded, under sequential consistency; LendingOwes has no instance of it, PEB-1192; concurrency/INVARIANTS.md, \"Priority is lent\") and the wake list's drain (whole3_pass.lean's unlisted_runnable and passes_bounded) bear on this and are not cited."]

/-! ## 13. Names

> Names. A path given to the kernel arrives where the reference
> kernel's rules say it names: its components in order from the
> caller's root or from where the caller says, "." and ".." as
> directories have them, mounts crossed, symbolic links followed (at
> most SYMLINK_MAX in one lookup; the last one where the call follows),
> and where it names nothing the reference kernel's error. A call that
> acts on a path's last component arrives at the directory that
> component would be looked up in and is handed the component. The
> rules are files/naming.lean's (Names, ParentOf), written against
> path_resolution(7). Beside a mount or an unmount on another CPU the
> promise is of every world that agrees with the mount table at each of
> the walk's readings (files/INVARIANTS.md, "The mount table after
> boot").
-/

open Files.Naming in
/-- naming.lean, `walk_names`: under `Boot`, the walk as a function of
the texts answers what the path names. -/
theorem path_walk_names {W : World} {root : Nat} (h : Boot W root) (start : Nat) (follow : Bool)
    (s : List Nat) : Names W root start follow s (walkP W root start follow s) :=
  Files.Naming.walk_names h start follow s

open Files.Naming in
/-- naming.lean, `parent_names`: under `Boot`, the walk to the parent
as a function of the texts answers the directory the path's last
component would be looked up in. -/
theorem path_parent_names {W : World} {root : Nat} (h : Boot W root) (start : Nat) (follow : Bool)
    (s : List Nat) : ParentOf W root start s (walkPz true W root start follow s).1 :=
  Files.Naming.parent_names h start follow s

open Model Files.Naming Files.Mtab Files.Walk in
/-- walk_inst.lean, `walk_arrives_mounts`: vnode.c's walk, beside
mounts and unmounts, when it has ended has `walkP`'s answer in every
world that satisfies `Boot` and agrees with the table at each of the
walk's readings. -/
theorem path_walk_arrives {n : Nat} (kids : Nat → List Nat) (tab : List Nat) (lt : Nat → List Nat)
    (ra cv : Nat → Nat) (g0 : Store) (S : Nat → Sys n) (k : Fin n) (text : List Nat) (T : Nat)
    (hr : IsRunE S)
    (hH : Files.Mtabd.Hist (fun t m => (S t).g "mcov" m))
    (htab : Chain (S 0).g ((S 0).g "mounts" 0) tab)
    (hg0 : ∀ w, w ≠ "mcov" → w ≠ "mroot" → g0 w = (S 0).g w)
    (hpc : ((S 0).cpu k).pc = 0)
    (hwl : ((S 0).cpu k).l "want_last" ≠ 0)
    (hS : Str (S 0).g (((S 0).cpu k).l "path") text)
    (hl0 : (S 0).g "islnk" 0 = 0)
    (hlt : ∀ v, (S 0).g "islnk" v ≠ 0 → Str (S 0).g ((S 0).g "vlink" v) (lt v))
    (hX : ∀ j, j ≠ k → ((S 0).cpu j).l "ws" ≠ ((S 0).cpu k).l "ws")
    (htree : ∀ d, Files.Ifs.Sib (S 0).g ((S 0).g "ichild" d) (kids d))
    (hB : Boot (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root"))
    (hag : ∀ t, t < T → ∀ r, reading (S t) (S (t + 1)) k = some r → ∀ t', At S k tab t t' r →
      (envW g0 kids lt ra cv).Agrees (S t').g tab r)
    (hend : ((S T).cpu k).pc = 492) :
    Arrived (walkP (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root") (((S 0).cpu k).l "start")
      (decide (((S 0).cpu k).l "follow" ≠ 0)) text) ((S T).cpu k).l :=
  Files.Walk.walk_arrives_mounts kids tab lt ra cv g0 S k text T hr hH htab hg0 hpc hwl hS hl0 hlt hX htree hB
    hag hend

open Model Files.Naming Files.Mtab Files.Walk in
/-- parent_inv.lean, `parent_arrives` (files/parent.lean's
`ParentArrives`, written out): vnode.c's walk to the parent, beside
mounts and unmounts, when it has ended has the directory `ParentOf`
names and has stored the address of the path's text from its last
component on and that component's length. -/
theorem path_parent_arrives {n : Nat} (kids : Nat → List Nat) (tab : List Nat) (lt : Nat → List Nat)
    (ra cv : Nat → Nat) (g0 : Store) (S : Nat → Sys n) (k : Fin n) (text : List Nat) (T : Nat)
    (hr : IsRunE S)
    (hH : Files.Mtabd.Hist (fun t m => (S t).g "mcov" m))
    (htab : Chain (S 0).g ((S 0).g "mounts" 0) tab)
    (hg0 : ∀ w, w ≠ "mcov" → w ≠ "mroot" → g0 w = (S 0).g w)
    (hpc : ((S 0).cpu k).pc = 0)
    (hwl : ((S 0).cpu k).l "want_last" = 0)
    (hnm : ((S 0).cpu k).l "nmout" ≠ 0)
    (hS : Str (S 0).g (((S 0).cpu k).l "path") text)
    (hl0 : (S 0).g "islnk" 0 = 0)
    (hlt : ∀ v, (S 0).g "islnk" v ≠ 0 → Str (S 0).g ((S 0).g "vlink" v) (lt v))
    (hX : ∀ j, j ≠ k → ((S 0).cpu j).l "ws" ≠ ((S 0).cpu k).l "ws")
    (hNL : ∀ j, j ≠ k → ((S 0).cpu j).l "nmout" ≠ ((S 0).cpu k).l "nmout" ∧
      ((S 0).cpu j).l "nlout" ≠ ((S 0).cpu k).l "nlout")
    (htree : ∀ d, Files.Ifs.Sib (S 0).g ((S 0).g "ichild" d) (kids d))
    (hB : Boot (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root"))
    (hag : ∀ t, t < T → ∀ r, reading (S t) (S (t + 1)) k = some r → ∀ t', At S k tab t t' r →
      (envW g0 kids lt ra cv).Agrees (S t').g tab r)
    (hend : ((S T).cpu k).pc = 492) :
    ∃ A, ParentOf (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root") (((S 0).cpu k).l "start") text A ∧
      match A with
      | .ok d => ((S T).cpu k).l "r" = 0 ∧ ((S T).cpu k).l "w" = d ∧
          Str (S T).g ((S T).g "nmout" (((S T).cpu k).l "nmout")) (lastTail (skip text)) ∧
          (S T).g "nlout" (((S T).cpu k).l "nlout") = (lastName text).length
      | .error e => ((S T).cpu k).l "r" = code e :=
  Files.Walk.parent_arrives kids tab lt ra cv g0 S k text T hr hH htab hg0 hpc hwl hnm hS hl0 hlt hX hNL htree
    hB hag hend

open Model Files.Naming Files.Mtab Files.Walk in
/-- walk_run.lean, `walk_arrives_run`: `walk_arrives_mounts` of a run
in which the environment is files/mtabd.lean's program: the CPUs of
`Wk` run files/walk.lean's program and the others files/mtabd.lean's,
from a state the composed invariant holds of. No hypothesis on the
records' words: their history is proved of the run. -/
theorem path_walk_arrives_run {n : Nat} {Wk : Fin n → Prop} [DecidablePred Wk] (kids : Nat → List Nat)
    (tab : List Nat) (lt : Nat → List Nat) (ra cv : Nat → Nat) (g0 : Store) (S : Nat → Sys n) (k : Fin n)
    (text : List Nat) (T : Nat)
    (hr : IsRunC Wk S) (hk : Wk k) (hI : InvC Wk (S 0))
    (htab : Chain (S 0).g ((S 0).g "mounts" 0) tab)
    (hg0 : ∀ w, w ≠ "mcov" → w ≠ "mroot" → g0 w = (S 0).g w)
    (hpc : ((S 0).cpu k).pc = 0)
    (hwl : ((S 0).cpu k).l "want_last" ≠ 0)
    (hS : Str (S 0).g (((S 0).cpu k).l "path") text)
    (hl0 : (S 0).g "islnk" 0 = 0)
    (hlt : ∀ v, (S 0).g "islnk" v ≠ 0 → Str (S 0).g ((S 0).g "vlink" v) (lt v))
    (hX : ∀ j, j ≠ k → ((S 0).cpu j).l "ws" ≠ ((S 0).cpu k).l "ws")
    (htree : ∀ d, Files.Ifs.Sib (S 0).g ((S 0).g "ichild" d) (kids d))
    (hB : Boot (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root"))
    (hag : ∀ t, t < T → ∀ r, reading (S t) (S (t + 1)) k = some r → ∀ t', At S k tab t t' r →
      (envW g0 kids lt ra cv).Agrees (S t').g tab r)
    (hend : ((S T).cpu k).pc = 492) :
    Arrived (walkP (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root") (((S 0).cpu k).l "start")
      (decide (((S 0).cpu k).l "follow" ≠ 0)) text) ((S T).cpu k).l :=
  Files.Walk.walk_arrives_run kids tab lt ra cv g0 S k text T hr hk hI htab hg0 hpc hwl hS hl0 hlt hX htree hB
    hag hend

open Model Files.Naming Files.Mtab Files.Walk in
/-- walk_run.lean, `parent_arrives_run`: `parent_arrives` of the same
runs. -/
theorem path_parent_arrives_run {n : Nat} {Wk : Fin n → Prop} [DecidablePred Wk] (kids : Nat → List Nat)
    (tab : List Nat) (lt : Nat → List Nat) (ra cv : Nat → Nat) (g0 : Store) (S : Nat → Sys n) (k : Fin n)
    (text : List Nat) (T : Nat)
    (hr : IsRunC Wk S) (hk : Wk k) (hI : InvC Wk (S 0))
    (htab : Chain (S 0).g ((S 0).g "mounts" 0) tab)
    (hg0 : ∀ w, w ≠ "mcov" → w ≠ "mroot" → g0 w = (S 0).g w)
    (hpc : ((S 0).cpu k).pc = 0)
    (hwl : ((S 0).cpu k).l "want_last" = 0)
    (hnm : ((S 0).cpu k).l "nmout" ≠ 0)
    (hS : Str (S 0).g (((S 0).cpu k).l "path") text)
    (hl0 : (S 0).g "islnk" 0 = 0)
    (hlt : ∀ v, (S 0).g "islnk" v ≠ 0 → Str (S 0).g ((S 0).g "vlink" v) (lt v))
    (hX : ∀ j, j ≠ k → ((S 0).cpu j).l "ws" ≠ ((S 0).cpu k).l "ws")
    (hNL : ∀ j, j ≠ k → ((S 0).cpu j).l "nmout" ≠ ((S 0).cpu k).l "nmout" ∧
      ((S 0).cpu j).l "nlout" ≠ ((S 0).cpu k).l "nlout")
    (htree : ∀ d, Files.Ifs.Sib (S 0).g ((S 0).g "ichild" d) (kids d))
    (hB : Boot (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root"))
    (hag : ∀ t, t < T → ∀ r, reading (S t) (S (t + 1)) k = some r → ∀ t', At S k tab t t' r →
      (envW g0 kids lt ra cv).Agrees (S t').g tab r)
    (hend : ((S T).cpu k).pc = 492) :
    ∃ A, ParentOf (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root") (((S 0).cpu k).l "start") text A ∧
      ParentArrived A text (S T).g ((S T).cpu k).l :=
  Files.Walk.parent_arrives_run kids tab lt ra cv g0 S k text T hr hk hI htab hg0 hpc hwl hnm hS hl0 hlt hX hNL
    htree hB hag hend

def names : Row where
  guarantee := "Names"
  status := .backedInPart
  theorems := [``Files.Naming.walk_names, ``Files.Naming.parent_names, ``Files.Walk.walk_arrives_mounts,
    ``Files.Walk.parent_arrives, ``Files.Walk.walk_arrives_run, ``Files.Walk.parent_arrives_run]
  «instance» := [
    "the rules: naming.lean's Names and ParentOf over any World (a tree, links' texts, a mount table) that satisfies Boot; walkP and walkPz are the walk as a function of the texts",
    "the walk: walk.lean's progL (vnode.lean's walkLS, the statement vfs_walk, vfs_walk_run and vfs_step are printed from, with the readers', the lookup's, the mount readers', the two crossings' (mtabd.lean's mount_up and mount_down, the lock through its specification) and the frames' bodies in it: 492 instructions), one walk a CPU, any n CPUs, any interleaving, SC, beside an environment that changes the mount records' two words, and any word the walk's theorem does not read, at will (walk_env.lean's EnvStep); the filesystem is the initramfs (ifs.lean's lookup)",
    "walk_arrives_mounts is of a walk with want_last not zero (vfs_lookup, vfs_lookup_root), parent_arrives of one with want_last zero (vfs_lookup_parent)",
    "walk_arrives_run and parent_arrives_run: the same two of a run in which the environment is mtabd.lean's prog on the CPUs that are not walkers (walk_run.lean's IsRunC), from a state InvC holds of; the records' covered words' history (Hist) is proved of that run (run_histC, by mtabd_free.lean's Inv0_step: the table's invariant without the count's equation), where walk_arrives_mounts and parent_arrives take it as a hypothesis"]
  trusted := [
    "files: vfs.c's walk_init, walk_push, walk_pop, walk_drop, walk_link, walk_last and walk_wants_dir (hand-written; walk.lean has them by transcription, read), and that each call's arguments reach the body walk.lean gives it (walk_inv.lean's walk_calls lists the calls; the bindings are read)",
    "files: vfs.c's vfs_lookup, vfs_lookup_root and vfs_lookup_parent (hand-written: they pass the root, the start, the path, want_last, follow and the out-pointers)",
    "files/initramfs.c: each link's text a NUL-terminated string written once before its vnode is reachable; ifs_lookup; the lookup of \"..\" at a root",
    "concurrency: the adaptive lock, which walk.lean's two crossings and mtabd.lean's four functions take through its specification (adaptive_spec.lean: a compare-and-swap loop on the owner word and an exchange), and that `current` names each CPU's thread",
    "the path's text a NUL-terminated string in memory no CPU writes during the walk (the dispatcher's copy), and each CPU's walk state and out-words its own"]
  notCovered := [
    "\"A path given to the kernel\" is one call of the walk: that each system call hands the walk the path, the root and the start it was given, and acts on what the walk answers, is the callers' (syscall/, files/calls.c), not cited.",
    "The theorems are of a walk that has ended; that the walk ends is a theorem of the function of the texts (walkT_le) and not of the program.",
    "The reference kernel's rules are a transcription of path_resolution(7) and fs/namei.c into Names and ParentOf, judged against the reference kernel on the differential cases (user/t_link.c and user/t_file.c for Names, by files/walk_judge.py; for ParentOf test/parent's table of the reference kernel's answers, read by hand) and not otherwise.",
    "Where the walk's readings of the mount table fit no one world (a mount landed between two of them and the walk could tell), nothing is promised, as on the reference kernel.",
    "One mount crossed at a step: a second mount on a mount's root is refused here where the reference kernel stacks (files/INVARIANTS.md).",
    "Filesystems other than the initramfs (the tmpfs, FUSE): the walk's lookup is ifs.lean's; theirs are fs_ops' contract.",
    "That the directory handed to a call that acts on a name is still the name's parent when the call acts is the caller's, under the directory's lock.",
    "Sequential consistency only: the walk's family has no x86-TSO form."]

/-! ## 14. Text

> Text. Every artifact in this tree that a human must trust -- source,
> specification, proof, build description -- is plain text, readable
> without tools other than an editor.
-/

def text : Row where
  guarantee := "Text"
  status := .notBacked
  theorems := []
  «instance» := []
  trusted := []
  notCovered := [
    "A property of the tree's files, not of the kernel: no theorem is possible in the tree as it stands.",
    "Nothing checks it mechanically; it is kept by review. user/bin/busybox is a checked-in binary (HACKING.md) and the reference Linux image is fetched; neither is trusted text of this tree, and that no trusted artifact is a binary is not checked."]

/-! ## The table -/

def index : List Row :=
  [memorySafety, isolation, privilege, kernelEntriesTerminate, invariantsSurvivePreemption,
   interruptLatency, preemptibleByDefault, interruptsAreThreads, stubsAreBounded,
   kernelModeFaults, threadsAreConserved, noLostWakeups, names, text]

def count (st : Status) : Nat := (index.filter (·.status == st)).length

#eval IO.println s!"guarantees: {index.length}; backed {count .backed}, backed in part {count .backedInPart}, not backed {count .notBacked}"

/-! ## Axioms of the restated theorems -/

/-- info: 'Guarantees.frame_one_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frame_one_owner
/-- info: 'Guarantees.frame_freed_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frame_freed_once
/-- info: 'Guarantees.share_count_refs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms share_count_refs
/-- info: 'Guarantees.share_freed_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms share_freed_alone
/-- info: 'Guarantees.boot_freed_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms boot_freed_once
/-- info: 'Guarantees.slab_objects_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slab_objects_disjoint
/-- info: 'Guarantees.thread_handed_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms thread_handed_once
/-- info: 'Guarantees.fd_freed_unnamed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fd_freed_unnamed
/-- info: 'Guarantees.vnode_freed_unnamed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vnode_freed_unnamed
/-- info: 'Guarantees.prot_word_reads_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms prot_word_reads_back
/-- info: 'Guarantees.space_unmap_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms space_unmap_clean
/-- info: 'Guarantees.mremap_pre_publish_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mremap_pre_publish_clean
/-- info: 'Guarantees.mremap_shootdown_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mremap_shootdown_clean
/-- info: 'Guarantees.mremap_pages_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mremap_pages_correct
/-- info: 'Guarantees.mremap_fixed_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mremap_fixed_disjoint
/-- info: 'Guarantees.mremap_rmap_move_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mremap_rmap_move_preserves
/-- info: 'Guarantees.sigreturn_restore_user' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sigreturn_restore_user
/-- info: 'Guarantees.uaccess_image_complete' depends on axioms: [propext] -/
#guard_msgs in #print axioms uaccess_image_complete
/-- info: 'Guarantees.uaccess_touch_is_site' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms uaccess_touch_is_site
/-- info: 'Guarantees.uaccess_copy_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms uaccess_copy_safe
/-- info: 'Guarantees.dispatch_write_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dispatch_write_checked
/-- info: 'Guarantees.dispatch_copies_stay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dispatch_copies_stay
/-- info: 'Guarantees.ucopy_prim_copy_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ucopy_prim_copy_in
/-- info: 'Guarantees.uaccess_copy_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms uaccess_copy_bounded
/-- info: 'Guarantees.wrap_raw_calls_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wrap_raw_calls_bounded
/-- info: 'Guarantees.wakelist_separate_interrupted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wakelist_separate_interrupted
/-- info: 'Guarantees.xcall_stub_only_unmasked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms xcall_stub_only_unmasked
/-- info: 'Guarantees.wakelist_stub_never_drains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wakelist_stub_never_drains
/-- info: 'Guarantees.handoff_post_wakes_waiter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms handoff_post_wakes_waiter
/-- info: 'Guarantees.stubs_take_no_lock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stubs_take_no_lock
/-- info: 'Guarantees.flag_never_masks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms flag_never_masks
/-- info: 'Guarantees.locks_never_masked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms locks_never_masked
/-- info: 'Guarantees.wakelist_stub_ranked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wakelist_stub_ranked
/-- info: 'Guarantees.xcall_call_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms xcall_call_bounded
/-- info: 'Guarantees.uaccess_trap_fatal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms uaccess_trap_fatal
/-- info: 'Guarantees.uaccess_fault_at_site' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms uaccess_fault_at_site
/-- info: 'Guarantees.trap_kernel_fault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms trap_kernel_fault
/-- info: 'Guarantees.trap_panic_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms trap_panic_held
/-- info: 'Guarantees.fixup_walk_is_fixup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fixup_walk_is_fixup
/-- info: 'Guarantees.entry_fault_lands' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms entry_fault_lands
/-- info: 'Guarantees.whole_owner_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms whole_owner_unique
/-- info: 'Guarantees.whole_runnable_queued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms whole_runnable_queued
/-- info: 'Guarantees.whole_queues_separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms whole_queues_separate
/-- info: 'Guarantees.whole_waking_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms whole_waking_held
/-- info: 'Guarantees.whole_lists_separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms whole_lists_separate
/-- info: 'Guarantees.runqueue_blocked_nowhere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms runqueue_blocked_nowhere
/-- info: 'Guarantees.life2_recycle_published' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms life2_recycle_published
/-- info: 'Guarantees.life2_zombie_states' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms life2_zombie_states
/-- info: 'Guarantees.life2_arrival_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms life2_arrival_holds
/-- info: 'Guarantees.life2_hand_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms life2_hand_exclusive
/-- info: 'Guarantees.life2_firm_blocked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms life2_firm_blocked
/-- info: 'Guarantees.life2_enrolled_parked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms life2_enrolled_parked
/-- info: 'Guarantees.life2_cache_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms life2_cache_ok
/-- info: 'Guarantees.handoff_blocked_clean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms handoff_blocked_clean
/-- info: 'Guarantees.sleepq_wake_takes_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sleepq_wake_takes_one
/-- info: 'Guarantees.tty_no_lost_wakeup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tty_no_lost_wakeup
/-- info: 'Guarantees.epoll_no_lost_wakeup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms epoll_no_lost_wakeup
/-- info: 'Guarantees.path_walk_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms path_walk_names
/-- info: 'Guarantees.path_parent_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms path_parent_names
/-- info: 'Guarantees.path_walk_arrives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms path_walk_arrives
/-- info: 'Guarantees.path_parent_arrives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms path_parent_arrives
/-- info: 'Guarantees.path_walk_arrives_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms path_walk_arrives_run
/-- info: 'Guarantees.path_parent_arrives_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms path_parent_arrives_run
/-- info: 'Guarantees.walk_climb_needs_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms walk_climb_needs_mount
/-- info: 'Guarantees.tmpfs_options_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tmpfs_options_answer
/-- info: 'Guarantees.mm_exec_abort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mm_exec_abort
/-- info: 'Guarantees.exec_ehdr_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exec_ehdr_within
/-- info: 'Guarantees.exec_phdrs_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exec_phdrs_within
/-- info: 'Guarantees.exec_field_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exec_field_index
/-- info: 'Guarantees.exec_interp_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exec_interp_within
/-- info: 'Guarantees.exec_segment_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exec_segment_interval
/-- info: 'Guarantees.exec_byte_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exec_byte_source
/-- info: 'Guarantees.exec_clipped_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exec_clipped_tail
/-- info: 'Guarantees.exec_set_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exec_set_result
/-- info: 'Guarantees.exec_no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exec_no_wrap
end Guarantees
