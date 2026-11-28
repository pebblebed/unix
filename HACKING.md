How to pick this project up from a clean checkout.

Read README.md, INVARIANTS.md and PLAN.md first (CLAUDE.md says in
which order). This file is the rest: the environment, the build, the
shape of a proved module, and the traps already fallen into.


Environment (macOS; Linux differs only in package names)
--------------------------------------------------------

On Linux without elan, the pinned toolchain can be unpacked by hand:
fetch lean-<version>-linux.tar.zst from the lean4 releases, extract it
to ~/.elan/toolchains/<any name>, and symlink its bin/lean and
bin/lake into ~/.elan/bin, which is where mk/flags.mk looks.

    brew install llvm lld qemu          # clang, llvm-objcopy, ld.lld, qemu
    # Debian/Ubuntu: apt install clang lld llvm qemu-system-x86 python3
    curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --no-modify-path --default-toolchain none
    ~/.elan/bin/elan toolchain install $(cat lean-toolchain)

The user programs (user/bin/*.elf) are built, not checked in. Four
of them link musl 1.2.5, static, by clang; the build makes the prefix
(~/src/musl-src/prefix, or MUSL=) on first use by tools/musl-build.sh,
a shallow clone and about ten seconds. For item 12's differential
tests (test/diff, syscall/ABI.md), once:

    tools/busybox-build.sh              # busybox 1.36.1 on it: /bin/sh
    tools/fetch-linux.sh                # the reference Linux 6.12 bzImage

user/bin/busybox is the one binary still checked in: it is rebuilt
only by its script, never by make.

Go programs (PLAN.md, n1a; doc/net-survey.md). The release tarballs'
hosts (go.dev, dl.google.com) are refused by the cloud environment's
network policy; the module proxy is not, and any installed go fetches
a pinned toolchain from it: `GOTOOLCHAIN=go1.27.4 go version`.
user/go/survey.sh OUTDIR builds the probes there static (cgo off),
traces each under strace on the host and writes OUTDIR/go.cpio, an
initramfs of them; boot it with `-initrd OUTDIR/go.cpio -append
init=/bin/NAME` (see the script's head). The probes are not in the
gate; two programs are (PLAN.md, n1f): user/go/t_gohello and
t_gotimers, in test/diff's list, built by user/Makefile with
GOTOOLCHAIN=go1.27.4, cgo off, the standard library only, so no
module is downloaded but the toolchain. A fresh machine needs any go
of 1.21 or later on PATH or in /usr/local/go/bin (Debian/Ubuntu: apt
install golang-go; macOS: brew install go) and the module proxy
reachable once; the toolchain (about 60 MB to fetch, 330 MB in the
module cache) and the build cache are the user's (`go env GOMODCACHE
GOCACHE`), nothing in the tree. Without go, or with the toolchain
unfetchable, `make` stops with one line saying which. Their cost,
2026-11-16 on a cloud container: about 16 s on a first build (the
fetch and the standard library), 0.6 s after an edit, nothing when
up to date; the initramfs grows from 2.3 to 7.6 MB, and a boot under
-m 128M still has 116 MB of frames free. To boot a kernel while the
gate's `make` proves, build one in a separate worktree with `make
NOCHECK=1` (no Lean runs, so the two do not compete). A Go binary
that imports crypto/rand carries a 32 MB .bss (the FIPS DRBG's
buffer), zero pages here since n1c; exec's file pages are bounded at
32 MB, EXEC_MAX_PAGES (8192 since n1k2; it was 4096): netd
(user/go/netd, Nebula and two netstacks) is 4382 of them as Go
builds it, and exec copies each, so a hundred of a 20 MB image take
2 GB (PLAN.md, n1k2).
test/netd/run.sh is netd's judge, outside the gate; it needs root,
/dev/net/tun and the module proxy. Its -linux run loads the reference
kernel's virtio_net and af_packet, modules in Alpine's linux-virt,
from Alpine's netboot initramfs (test/netd/refmods.py; there is no
cpio binary here, so the archive is read in Python).
Go's os/exec waits with wait4 and a rusage, which this kernel
refuses (EINVAL; PLAN.md, n1f's finding): a Go test reaps a child by
syscall.ForkExec and syscall.Wait4 with a nil rusage.

FUSE probes (PLAN.md, u1a; doc/fuse-survey.md). user/fuse/survey.sh
OUTDIR [SCENARIO...] builds minfuse, t_fuse and finit against musl
and two go-fuse daemons, boots the reference kernel on an image of
them and splits the console into each daemon's trace; decode.py
prints a trace's FUSE requests and replies. The reference kernel's
FUSE is a module: user/fuse/refmod.py takes fuse.ko from the same
netboot initramfs, and finit loads it. The reference image has no
strace, so this machine's (glibc, dynamic) goes in with the five
libraries ldd names. On 2026-11-16 this session's policy refused to
run a fetched source tree's build (strace's configure, libfuse's
meson) and `apt-get install`; Go modules through the proxy built.
test/fuse/run.sh is the FUSE judge, outside the gate.
In the gate since u1e (PLAN.md): user/t_fusehello and t_fusebad, in
test/diff's list beside t_fusemount, each with a manifest that
carries build/fuse.ko (fetched once by refmod.py). t_fusehello's
daemon is the survey's gohello, built by user/Makefile into
user/bin/gohello.elf with the gate's pinned toolchain: its two
modules (go-fuse v2.12.1 and golang.org/x/sys, pinned by
user/fuse/go/go.sum) come from the module proxy once and stay in the
user's module cache, so a fresh machine's first `make` needs the
proxy for them as it does for the toolchain. The reference boot of
t_fusehello loads the module, starts a Go program and unmounts in
well under test/diff's settle time on an idle machine; beside a
proof build it has run out of it (the last lines missing on the
reference side): run test/diff with DIFF_SETTLE=30 then.

mk/flags.mk finds every tool by full path (Homebrew's llvm is keg-only
and macOS make 3.81 ignores an exported PATH for simple recipe lines),
so nothing needs to be on PATH. The first `lake build` compiles the
Lean modules from scratch; a minute or so.

Smoke test, which also proves everything and regenerates the C:

    make test
    test/diff/run.sh build/kernel.bin   # the differential tests,
                                        # once the reference kernel
                                        # is fetched

Expected: two QEMU boots, every check "ok", then PASS. `make run`
boots with serial on the terminal (Ctrl-A X quits); `make run-gui`
shows the text-mode display; `make run APPEND=selftest=div0` shows the
exception dump.


What builds what
----------------

    make                      -> build/kernel.bin (and kernel.elf)
      lean (the first step)     tools/lean-roots.py check, which
                                fails naming a lakefile.toml root
                                that no Makefile names; then one
                                `lake build` of every root (each
                                lean_lib but Guarantees, each
                                lean_exe but the *_sim), so every
                                lake line below finds nothing to do
      arch/x86_64/hal/Makefile  proves intr.lean, emits+checks intr.c;
                                proves uaccess.lean and uaccess_table.lean,
                                emits+checks uaccess_site.S (assembly,
                                by uaccess_gen.lean) and entry.S (by
                                entry_gen.lean, from entry.lean);
                                proves fpu.lean,
                                fpu_entry.lean and the proof-only
                                fpu_tso.lean, fpu_lazy.lean and the
                                proof-only fpu_lazy_tso.lean,
                                fpu_loop.lean and fpu_loop_tso.lean,
                                the proof-only fpu_masked.lean
                                (fpu_sync's masked stretch),
                                fpu_defer.lean (with fpu_defer_inv,
                                _step, _thm and _tso: the save
                                deferred to the switch, which
                                fpu_gen.lean and scheduler/
                                loop_gen.lean import),
                                emits+checks fpu.c (by fpu_gen.lean);
                                proves sigframe.lean, emits+checks
                                sigframe.c; proves uaccess_fixup.lean,
                                emits+checks uaccess_fixup.c; proves
                                uaccess_wrap.lean, emits+checks
                                uaccess_wrap.c; proves
                                sigreturn.lean, emits+checks
                                sigreturn.c; proves the proof-only
                                stub bounds (stub_line, stub_post,
                                timer_stub, resched_stub,
                                serial_stub, keyboard_stub,
                                spurious_stub, and stub_max, which
                                imports them, named in its `stubs`
                                lake build line) and, in the same
                                line, intr_off_max (INTR_OFF_MAX and
                                the chain's theorem; it imports
                                masked_ends and the other
                                directories' masked stretches);
                                fpu_image.c is trusted
      concurrency/Makefile      proves corelock.lean, adaptive.lean
                                (and the proof-only adaptive_live.lean,
                                adaptive_bound.lean,
                                adaptive_progress.lean and
                                adaptive_tso.lean, named in its
                                lake build line),
                                turnstile.lean (and the proof-only
                                turnstile_fifo.lean and
                                turnstile_wakers.lean, named likewise,
                                with the turnstile2* family and
                                lendlock.lean, the lock with lending
                                as one program, emitting nothing
                                since G8r: its listing, its first
                                invariant (lendlock_inv, _data,
                                _step) and its queue seen as a run
                                of turnstile2.lean's program
                                (lendlock_view, _view_step, _lists)
                                and the flag's invariant on it
                                (lendlock_flag, named in the lake
                                build line),
                                lend.lean (and the proof-only
                                lend_scan.lean, named likewise, with
                                the walk's lend_walk2_exact.lean, which
                                imports the rest of the lend_walk2
                                family, and lend_walk2_scan_ep.lean)
                                and xcall2.lean (with the proof-only
                                xcall.lean, xcall_irq.lean,
                                xcall_tso.lean and xcall_tso_irq.lean
                                it is read back from, and xcall2_irq,
                                _tso, _tso_irq, _bound, _lists,
                                _bound_t, _owe, _call and _masked (each
                                masked stretch alone, over
                                model/Window.lean), named in its
                                lake build line; the generator imports
                                xcall2_call and xcall2_tso_irq),
                                emits+checks
                                corelock.c, adaptive.c, turnstile.c
                                and xcall.c; xcall_handlers.c is
                                trusted
      threads/Makefile          proves thread.lean and the proof-only
                                thread_tso.lean, emits+checks thread.c;
                                proves thread_life.lean (with
                                thread_life_inv, _step and _thm, over
                                scheduler/loop_step), emits+checks
                                thread_life.c (thread_exit, thread_reap);
                                proves the proof-only life2.lean (a
                                thread's making and its end in
                                scheduler/whole3.lean's program, over
                                thread_alloc.lean's allocCap and
                                freeCap; its listing, life2_at and
                                the map from the 400-instruction
                                program before the cap are written
                                by life2_renum.py) with
                                life2_inv, _sched, _at, _frame, _cache,
                                _tok (with _tok_tac, _tok_w1, _tok_w2,
                                _tok_step), _step (with _step_tac,
                                _step_w1, _step_w2), life2_thm and
                                life2_queue, which imports them all
                                and is named in its lake build line,
                                as is arch/x86_64/hal/fpu_life.lean
                                (fpu_loop.lean's invariant of that
                                program, over life2_thm), and
                                life2_tso.lean (those theorems under
                                x86-TSO, over life2_tso_prog, _thm
                                and _stab: a comparison program, its
                                theorems, its bridge) and arch/x86_64/
                                hal/fpu_life_tso.lean (fpu_life.lean's
                                under x86-TSO, over life2_tso);
                                proves the proof-only thread_wakers
                                (with _step and _thm), named in its
                                lake build line; proves
                                thread_alloc.lean (with _list, _inv,
                                _step, _cap, the cap on live threads
                                over threads_max.lean, and the
                                proof-only _tso, named
                                in its lake build line), emits+checks
                                thread_alloc.c (the thread cache,
                                thread_alloc, thread_free)
      scheduler/Makefile        proves wakelist.lean (kept for its push
                                and whole_defs.lean), wakebatch.lean
                                (the wake list with the drain in
                                batches, X12b) and the proof-only
                                wakebatch_tso.lean, wakebatch_irq.lean
                                and wakebatch_tso_irq.lean,
                                runqueue2.lean with its proof modules
                                (runqueue2_inv to runqueue2_tso),
                                loop.lean with loop_tac, loop_w1..12
                                and loop_step.lean, the
                                proof-only 7b modules (loop_bound,
                                fifo, whole_defs, whole3, whole3_j,
                                whole3_w, whole3_r, whole3_thm),
                                7e's (whole3_live), the passes a
                                listed thread waits (whole3_pass),
                                the loop under x86-TSO (loop_tso3,
                                whole3_live_tso), the tick's
                                (loop_irq3), the root guarantee's
                                (root_live3), the peers'
                                (root_fair3), the reschedule
                                interrupt's (loop_ipi3), the
                                requeue beside the loop (whole3_jf,
                                whole3_rf, whole3_df, whole3_qa,
                                whole3_qp, whole3_qs, whole3_q) and
                                its liveness (whole3_ql, whole3_qt,
                                whole3_qv, whole3_qf, over
                                model/Actors.lean), and
                                sleepq.lean (with sleepq_frame, sleepq_list,
                                sleepq_step, sleepq_w1..3, sleepq_inv,
                                and the proof-only sleepq_tso,
                                sleepq_wakers and sleepq_kick, the
                                kick's rounds), and what the cap on
                                threads bounds (whole3_cap,
                                wakebatch_cap, sleepq_cap, over
                                threads/threads_max.lean),
                                emits+checks wakelist.c (by
                                wakebatch_gen.lean), runqueue.c, loop.c
                                (schedule and sched_finish) and sleepq.c;
                                sched.c is trusted glue
      time/Makefile             proves handoff.lean, emits+checks handoff.c
                                (and callout.lean with callout_cap,
                                the callouts under the cap on threads,
                                and callout_bound, its masked
                                sections' bounds, and callout_wait,
                                the wait for its lock, callout_wait_c,
                                the wait in a checked build, and the
                                proof-only callout_pass_thm, the pass
                                ends and runs what is due, over
                                callout_pass, _rank and _own, and
                                callout_round, a cancel's rounds)
      memory_management/Makefile proves page_alloc/frame.lean and the
                                proof-only frame_tso.lean (named in its
                                lake build line), emits+checks
                                page_alloc/frame.c; proves
                                page_alloc/share.lean, emits+checks
                                page_alloc/share.c; proves
                                slab_alloc/slab.lean (with slab_list,
                                slab_inv, slab_step, slab_thm and
                                slab_tso, which slab_gen imports),
                                emits+checks slab_alloc/slab.c;
                                proves boot_alloc.lean (with
                                boot_alloc_inv), emits+checks
                                boot_alloc.c; boot_map.c,
                                frame_table.c and slab_table.c are
                                trusted
      vm/Makefile               proves kva.lean and space.lean (both import
                                tlb.lean, so the TLB machine is checked
                                too), the proof-only tlb_untouched.lean
                                and the proof-only kva_tso.lean and
                                space_tso.lean (named in its lake build
                                lines), the proof-only
                                space_evict.lean (named likewise),
                                space_switch.lean (with
                                space_switch_inv, _mem, _step, _thm
                                and _masked, which space_switch_gen
                                imports: the switch, the eviction,
                                the put and the handler), and
                                kva_region.lean (with
                                kva_region_list, kva_region_inv,
                                kva_region_step and the proof-only
                                kva_region_tso, kva_region_count and
                                kva_region_pool), and slot_arena.lean
                                (with slot_arena_inv, slot_arena_step
                                and slot_arena_tso, which
                                slot_arena_gen imports),
                                emits+checks kva.c,
                                space_vm.c, space_switch.c,
                                kva_region.c and slot_arena.c;
                                kva_table.c, kva_region_table.c,
                                slot_arena_table.c, kstack.c,
                                space.c and space_switch_prims.h
                                are trusted; its check also runs
                                test/space_kind/run.py (space_prims.h's
                                space_entry on the host against the
                                table of an entry's kinds; no Lean)
      syscall/Makefile          proves dispatch.lean (the second
                                half of its step theorem and the
                                theorems of its runs in
                                dispatch_step.lean) and the proof-only
                                dispatch_copy.lean (named in its lake
                                build line; it imports the user-access
                                site's machine, arch/x86_64/hal/uaccess
                                and uaccess_table), emits+checks
                                dispatch.c; proves ucopy.lean and the
                                proof-only ucopy_sites.lean (named
                                likewise; it imports dispatch_copy and
                                arch/x86_64/hal/sigframe), emits+checks
                                ucopy.c
      files/Makefile            proves rw.lean (with the proof-only
                                rw_ledger.lean, the staged write's
                                frame freed once), mem.lean (with the
                                proof-only mem_tso.lean) and fdg.lean
                                (fd_gen, with fdg_lem, fdg_data,
                                fdg_step, fdg_w1..14, fdg_inv,
                                fdg_view, fdg_vstep, fdg_v1..7,
                                fdg_vinv, fdg_cinv, fdg_tso_data,
                                fdg_tso_chk, fdg_tso_key, fdg_foot,
                                fdg_tso and fdg_thm, proof only,
                                named in its lake build line or
                                imported by those), and
                                fscontext.lean (with fscontext_step,
                                fscontext_w1..2, fscontext_inv and the
                                proof-only fscontext_tso), and
                                vnode.lean (with vnode_step,
                                vnode_w1..8 and vnode_inv), and the
                                proof-only join of the two counts
                                (vcount with vcount_model,
                                vnode_gauge, fscontext_gauge,
                                vcount_step, vcount_inv and vcount_c,
                                named in vnode's lake build line),
                                and path.lean (with path_run and
                                the proof-only naming, alone and
                                walk, walk_text, walk_j, walk_facts,
                                walk_own, walk_inv, named in
                                path_gen's lake build line),
                                and pack.lean (pack_gen), and
                                mtab.lean (mtab_gen, with the
                                proof-only mtab_run and mtab_boot),
                                and mtabd.lean (mtabd_gen, with
                                mtabd_inv, mtabd_step and mtabd_thm
                                and the proof-only mtabd_lin, named
                                in its lake build line: the mount
                                table after boot; the step module is
                                written by mtabd_mkstep.py from
                                mtabd_custom.py),
                                and tmpfs_dir.lean and
                                tmpfs_pages.lean (tmpfs_dir_gen,
                                tmpfs_pages_gen, each with its
                                _inv, _step and _thm, the step
                                module written by its _mkstep.py
                                from its _custom.py; the proof-only
                                tmpfs_path named in the first's
                                lake build line),
                                and tmpfs_held.lean
                                (tmpfs_held_gen, with tmpfs_held_inv,
                                tmpfs_held_step, tmpfs_held_w1 to
                                _w6, tmpfs_held_thm and the
                                proof-only tmpfs_held_c, named in
                                its lake build line; `check` runs
                                tmpfs_held_sim.py's mutants and
                                schedules),
                                and ifs.lean (ifs_gen), and
                                fdcall.lean (fdcall_gen, with the
                                proof-only calls_fdg, calls_fdg_tab,
                                calls_fdg_sim and calls_fdg_ci,
                                descriptor calls joined to fdg.lean's
                                invariant, and calls_fdg_inv_tab and
                                calls_fdg_inv, the same over the
                                lock's real bodies, and calls_fdg_tso,
                                those under x86-TSO, named in its
                                lake build line or imported by it),
                                and
                                vncall.lean (vncall_gen, with the
                                proof-only calls_vn, calls_vn_tab
                                and calls_vn_sim, the calls that
                                take a vnode joined to vnode.lean's
                                invariant, under SC and x86-TSO,
                                named in its lake build line; the
                                literals of calls_vn_tab are
                                written by calls_vn_phi.py; x86-TSO
                                by the proof-only model/Erase.lean,
                                named in the same line),
                                fdtab.lean (fdtab_gen),
                                cwdcall.lean (cwdcall_gen),
                                fcntl.lean (fcntl_gen),
                                opencall.lean (opencall_gen), and
                                pipe2call.lean (pipe2call_gen),
                                eventfd.lean (eventfd_gen, with
                                eventfd_inv, its invariant and
                                x86-TSO form), epoll.lean
                                (epoll_gen, with epoll_inv, and
                                the proof-only epoll_wake_step,
                                epoll_wake and epoll_keep, named
                                in its lake build line),
                                flight.lean (flight_gen, with
                                flight_inv, its invariant, step
                                theorem and x86-TSO form),
                                unixname.lean (unixname_gen, with
                                unixname_inv, its invariant,
                                unixname_step, the step theorem,
                                whose windows unixname_mkstep.py
                                writes, and unixname_thm),
                                fuse.lean (fuse_gen, with fuse_inv,
                                its invariant, and fuse_step, the
                                step theorem, whose windows
                                fuse_mkstep.py writes),
                                emits+checks rw.c, mem.c, fd.c,
                                fscontext.c, vnode.c, path.c, pack.c,
                                mtab.c, mtabd.c, tmpfs_dir.c,
                                tmpfs_pages.c, tmpfs_held.c, ifs.c,
                                fdcall.c,
                                vncall.c,
                                fdtab.c, cwdcall.c, fcntl.c,
                                opencall.c, pipe2call.c, eventfd.c,
                                flight.c, unixname.c, epoll.c and
                                fuse.c;
                                vfs.c, fd_alloc.c, eventfd_alloc.c,
                                epoll_alloc.c, fuse_glue.c,
                                unix_glue.c, sockcall.c,
                                fscontext_alloc.c,
                                initramfs.c, tmpfs.c, memdev.c,
                                consdev.c and calls.c are trusted
      devices/tty/Makefile      proves ldisc.lean (with ldisc_ring,
                                ldisc_input, ldisc_take and
                                ldisc_latch, and the
                                proof-only ldisc_lock, ldisc_real and
                                ldisc_tso, and ldisc_ready and
                                ldisc_wait, no lost wakeup, and
                                ldisc_sig, the ends named in its
                                lake build line), and tty_io.lean
                                (over the proof-only tty_lockA) and
                                tty_rw.lean (over tty_lockF; with the
                                proof-only tty_rw_wait, tty_rw_reach,
                                ldisc_set, new settings as asked,
                                and tty_rw_res, what the calls
                                return, named in its lake build line),
                                emits+checks ldisc.c and tty_io.c
                                (tty_input, tty_read, tty_poll,
                                tty_ioctl); the rest of tty.c is
                                trusted
      devices/console/Makefile  proves printk.lean, emits+checks
                                console_io.c (console_write); printk.c
                                is trusted
      lib/Makefile              proves string.lean (with string_run.lean,
                                which string_gen imports), emits+checks
                                string.c (memcpy, memset, memcmp,
                                strlen, strncmp); strstr.c and panic.c
                                are trusted
      devices/virtio/Makefile   proves virtq.lean (with virtq_inv,
                                virtq_step and virtq_thm: a machine of
                                its own, one driver and the device as
                                the environment) and the proof-only
                                net_stub.lean, virtq_join.lean and
                                virtq_bound.lean (named in its lake
                                build line), emits+checks virtq.c;
                                virtio_pci.c, virtq_glue.c and
                                virtio_net.c are trusted
      tools/mkinitrd.py         writes build/initramfs.cpio from
                                user/initramfs.manifest: the multiboot
                                module the kernel mounts as its root
                                and the reference kernel's initrd
                                (every QEMU run passes -initrd)
      user/Makefile             builds the user programs (static
                                Linux ELF, by the same clang and ld.lld)
      proc/Makefile             proves proc_table.lean (with
                                proc_table_inv and proc_table_step)
                                and the proof-only proc_table_tso.lean
                                and proc_tree.lean (named in its
                                lake build line),
                                emits+checks proc_table.c; proves
                                exec_load.lean and exec_stack.lean,
                                emits+checks exec_load.c
                                (exec_elf_load) and exec_stack.c
                                (exec_stack_build); proves
                                sigmask.lean, emits+checks sigmask.c;
                                proves sigtake.lean with
                                sigtake_step.lean, emits+checks
                                sigtake.c
      proc/proc.c, exec.c, sys.c, signal.c
                                trusted: groups, clone, wait, exec,
                                the user half beyond the image, signals
      threads/thread_alloc_unit.c  trusted: a unit made and reset, the
                                cache's storage and boot fill, the
                                reaper's loop
      Guarantees.lean           the index of the root INVARIANTS.md's
                                Guarantees: each backing theorem's
                                statement written out again, its name
                                the proof, and the table `index`; proves
                                nothing new; built by the root Makefile
                                after the kernel, which prints the count
                                of each status; scheduler/Guarantees.lean
                                is the same for scheduler/INVARIANTS.md,
                                a second root of the same lib
      then clang, ld.lld, llvm-objcopy

The lock order is checked at run time unless a build says
LOCKORDER_CHECK=0 (mk/flags.mk; concurrency/lockorder.h): `make`, and
so the boot and differential tests, have it on, and every test runs
with it on. The link wraps adaptive_acquire, adaptive_release,
thread_exit, user_return_prepare, intr_dispatch, corelock_acquire,
corelock_release, corelock_serve and xcall_issue (ld.lld --wrap)
with concurrency/lockorder.c; the emitted objects are built as
emitted, and kstack.o is linked as a copy under build/lockorder/
with its core lock's symbol made global. A core
lock added at a new address is added to lockorder.c's core_class,
or every boot panics "a core lock at ... in no class".
A change of the value rebuilds every object (a stamp in build/).
A core lock taken holding an adaptive one is checked against
LOCKORDER's layers and ranks (at or before the adaptive class's
panics), but for the scheduler layer's core classes, sleepq and rq
today: they are leaves (LOCKORDER, the owner's ruling of 2026-11-15),
exempt from that check, and any other core lock taken under one of
them panics. No other class is exempt.
A run-queue-class lock taken with more than one core lock held on
the CPU panics ("rq taken holding ..."), and so does a serve of a
lock that is not the one core lock held ("served ... not it alone"):
the scheduler's checked bound counts on both (lockorder.h; PLAN.md,
G8p, the depth assertion). A new path that takes a queue's lock
under two core locks needs the bound restated, not the test raised.
The checker's six boot exercises, kernels that each take a lock out
of order and pass on the panic naming both (and one, a scheduler
class under the demo lock, that must not panic), are kept by the tag
judge/lockorder, where `make lockorder-selftest` builds and boots
them (PLAN.md, Decisions, "One kernel"). A panic "lock order: ..."
names the class taken, the class held, the caller's address
(llvm-addr2line -e build/kernel.elf) and the thread or CPU.

A theorem that fails stops the build before any generated C is
compiled. A hand edit to a generated .c fails its `check` target.
`lake build` alone type-checks all Lean; the lakefile lists every
module, and every root it lists is named in a Makefile: in its
directory's lake build line or among a generator's prerequisites.

Each directory's emit-and-check is one phony target of the root
Makefile (gen-hal, gen-concurrency, ...) with the files it writes
depending on it, so its sub-make runs once under -j. The sub-makes
are .NOTPARALLEL and each waits for the one before it, since they
hold lake lines and lake does not lock its workspace: at most one
lake process runs at a time, first the whole build, then the lines
that find nothing to do, and Guarantees last. `make -jN` is safe
and its N is for the C, the user programs and initramfs; it starts
no Lean process.


Build times
-----------

Lake caches per module: each .lean becomes an .olean, and a module is
re-elaborated only when its own text or a module it imports changed.
Within a module there is no incrementality: one changed line
re-checks the whole file. So the cost of a change is the sum of the
modules downstream of it, and the files that matter are the slow
ones (a full rebuild on 2026-11-01, seconds; the step theorems of
scheduler/loop, vm/space, vm/cow, concurrency/turnstile and
turnstile2, the lend walk's step and count, scheduler/whole2_j (now
whole3_j) and page_alloc/frame have since been made two to ten times faster than
their lines here say: "Slow step theorems", below):

    scheduler/loop_w1 .. w12   58-111 each (inv_step over 119
                                       instructions in twelve windows
                                       of ten pcs, a module each; 1019
                                       in all, 8:40 wall from clean on
                                       two threads, 0.94 GB peak; one
                                       window edited, 1:47. As one
                                       theorem, 2026-11-11: 1183, 19:44
                                       wall, 5.3 GB peak)
    scheduler/loop_tac, loop_step  <1 each (the tactics; the join)
    concurrency/turnstile_step   38
    concurrency/xcall           ~23   (68 instructions; 54 by the
                                       local-step macro, 14 stores by
                                       a lemma each)
    concurrency/xcall_irq        <5   (the discipline; a 65-step
                                       schedule by decide +kernel)
    scheduler/loop               17   (model, invariant, lemmas)
    scheduler/loop_bound         <8
    scheduler/whole3 .. loop_ipi3  the third family, the loop with
                                       the drain in batches (X12b),
                                       timed in a clean `make` on
                                       2026-11-16 (two lean processes
                                       at once, so each a little slow):
                                       whole3 14, _w 16, _j 31, _jf 31,
                                       _r 12, _rf 9, _thm 1, _live 25,
                                       _pass 4, _d, _df, _dw 5 each,
                                       _qa <1, _qp 19, _qs 20, _q 2,
                                       _ql 17, _qt 4, _qv 12, _qf 5,
                                       _cap and _live_tso <1;
                                       loop_irq3 and loop_ipi3 10,
                                       root_live3 34, root_fair3 6,
                                       loop_tso3 4; wakebatch 8, its
                                       _irq, _tso, _tso_irq and _cap
                                       3 or less. The second family
                                       they were ported from, deleted
                                       in X12g, was 280 s of the same
                                       build's 9 851 module-seconds
    scheduler/whole4 .. whole4_pass  the loop the kernel runs (G8p),
                                       2026-11-28, each built alone
                                       on a warm cache: whole4_r 13,
                                       whole4_thm 1, whole4_bound
                                       10, whole4_tickets 25,
                                       whole4_wait 7, whole4_checked
                                       4, whole4_live 26, whole4_pass
                                       2; and its liveness family
                                       (G8p's L3): whole4_fair 5,
                                       loop_irq4 6, loop_mark4 <1,
                                       root_live4 41, loop_ipi4 12,
                                       loop_tso4 6, whole4_live_tso
                                       <1
    memory_management/.../frame  35
    concurrency/turnstile        21
    concurrency/turnstile_fifo   <10  (each lock's FIFO after each
                                       instruction, by the chain's
                                       uniqueness)
    concurrency/turnstile2_thm   ~2   (cloud, two threads: 126 pcs in
                                       four windows, each case one step
                                       lemma applied; the lemmas'
                                       modules, w1 to w6l, 15-35 each)
    concurrency/lend_scan        <5   (a run of the scan, by induction
                                       on the run with what the scan
                                       knows at each of its pcs)
    concurrency/lend             ~14  (55 instructions; a count
                                       equation over the CPUs, one
                                       step lemma for every case)
    concurrency/lendlock         <5   (351 instructions: the listing by
                                       decide, a text check, two
                                       statements equal up to their
                                       calls' bodies; no invariant)
    concurrency/lendlock_view_step ~30 (the listing's queue as a run of
                                       turnstile2.lean's program: 298
                                       of 351 instructions by three
                                       kernel tables, 53 cases over
                                       two step_simps each; cloud
                                       seconds; lendlock_view <5,
                                       lendlock_lists <1)
    concurrency/lendlock_flag    ~10  (a second layer on the view: ten
                                       clauses, their carry a Bool by
                                       hand and one table, 24 cases)
    concurrency/lendlock_level   ~10  (a layer of twenty clauses with a
                                       frame under the chain lock: 295
                                       of 351 by one table, 56 cases,
                                       most one line; 30 cloud seconds)
    concurrency/lend_walk2_step  ~3   (259 instructions in eight
                                       windows, the first family's
                                       cases carried by a pc map)
    concurrency/lend_walk2_cover ~1   (the second invariant; the
                                       two proved together)
    concurrency/lend_walk2_count ~2   (the third)
    concurrency/lend_walk2_level ~1   (the fourth: the scans' loop
                                       invariants, a frame by chain
                                       exclusion; fifty cases by hand,
                                       the rest by two macros)
    concurrency/lend_walk2_hop   ~1   (a fifth, with a witness: a CPU
                                       that will make the clause true;
                                       forty cases by hand)
    concurrency/lend_walk2_epoch <1   (the walk with the enrolment
                                       count: the five carried from
                                       the walk without it by
                                       lend_walk2_view's pc map)
    concurrency/lend_walk2_scan_ep ~3 (the scan's run theorems of
                                       the walk with the count, by
                                       the scan's own argument)
    concurrency/lend_walk2_hopn  <1   (the fifth again, its witness
                                       narrower: lend_walk2_hop's
                                       text, renamed)
    concurrency/lend_walk2_warr_step <1 (a seventh, with three
                                       parameters: 220 of 259
                                       instructions by a table, 39
                                       cases by one frame lemma;
                                       lend_walk2_warr, the lemmas,
                                       and lend_walk2_exact, the
                                       instance for `prog`, seconds)
    concurrency/lend_walk2_lends <1   (a sixth of `prog0`: two tables
                                       of the text, the per-CPU
                                       clauses and the words, 44
                                       cases, most by one of them)
    concurrency/adaptive, a real 281 modules and 6900 s of their
      body changed              time before x-seal-lock (every
                                       client's invariant among them);
                                       84 modules and 1353 s since: the
                                       lock's own nine (296), the
                                       lending family's 39 (592), and
                                       36 that tools/sealcheck.allow
                                       names (464); a carry (frame_c,
                                       kva_c, space_c) is 1 to 4 each
    concurrency/adaptive_step    14
    concurrency/adaptive_live   ~10   (the wake's pipeline: 74 of 82
                                       instructions by one macro)
    concurrency/adaptive_bound  ~60   (the wake's ranking: eight passes
                                       over the 82 instructions, a
                                       macro each)
    concurrency/adaptive_tso     <5   (the bounds over x86-TSO runs:
                                       structural, the program being
                                       free of plain stores)
    concurrency/adaptive_progress ~45 (a second ranking on the first's
                                       lemmas; a 25-step schedule run
                                       by simp from a state's facts,
                                       a 61-step one from the initial
                                       state by decide +kernel)
    scheduler/runqueue2_loc      ~25  (107 pcs, a theorem each, by
                                       evaluation at the pc)
    scheduler/runqueue2_thm      ~60  (the case split over 143 pcs)
    scheduler/runqueue2_bound    ~15
    scheduler/runqueue2_inv, _lem, _lock, _fr, _w, _st, _q, _qs,
      _h, _tso, model/Havoc      <10 each
    threads/thread_life          <10  (271 instructions; the simulation
                                       onto loop.lean by two tables)
    threads/thread_life_step     ~75  (195 instructions by a table of
                                       what they write; 76 a theorem
                                       each, by a dozen macros)
    threads/life2_tok_w1, _w2  ~25, ~40 (the token's step theorem: 90
                                       of 439 pcs a theorem each, by a
                                       frame lemma per kind of step;
                                       the other 349 a check of the
                                       text; cloud seconds ~75, ~110)
    threads/life2_step_w1, _w2 ~10, ~15 (thread_life_step's macros on
                                       this program's key; 68 pcs)
    threads/life2_at, _frame, _sched,
      _cache, _tok, _tok_step,
      _step, _thm, _queue       <10 each (life2_at: the program by pc,
                                       439 lemmas, so a step looks its
                                       instruction up without walking
                                       the listing)
    model/Lag, threads/thread_tso,
      scheduler/runqueue2_tso     <5 each (the simulation is structural;
                                       the clients' checks are decide
                                       +kernel on the program text)
    model/Switch,
      scheduler/loop_tso3         <5 each (Lag.lean's simulation with
                                       saves among the entries; the
                                       client's checks decide +kernel
                                       on the program's instructions,
                                       its facts read across whole3_r's
                                       relation)
    model/Wait,
      scheduler/wakebatch_tso,
      concurrency/xcall_tso      <6 each (the same; the spin's closure
                                       is a case per pc of the spin)
    model/TSOIrq,
      scheduler/wakebatch_tso_irq,
      concurrency/xcall_tso_irq  <2 each (a simulation, structural; the
                                       clients' check is one decide on
                                       the program text)
    vm/kva                       35   (the Lang invariant's step theorem
                                       in four pc windows, the simulation)
    vm/space                     75   (the same shape over a space's user
                                       half, with the switch steps and
                                       the create and destroy; the nine
                                       windows are vm/space_step_a to
                                       _i, modules lake builds side by
                                       side, joined in vm/space_step)
    vm/tlb                       <1   (abstract machine, no decide)
    vm/kva_region_list, _inv,
      _step                     <10 each (the sections run by simp to
                                       an explicit memory; 59 pcs
                                       outside them by a macro each)
    memory_management/boot_alloc_inv <6 (one CPU, an assertion at
                                       each of 204 pcs: 77 clauses,
                                       each step closing every clause
                                       once; seventeen windows of
                                       twelve pcs)
    memory_management/.../slab_list,
      slab_inv, slab_step,
      slab_thm, slab_tso        <15 each (recipe 13 with a section cut
                                       in two where it calls the frame
                                       allocator; 59 pcs outside the
                                       bodies by a macro each; the
                                       refinement to the real lock, 244
                                       instructions, by decide)
    threads/thread_alloc_list,
      _inv, _step, _tso         <20 each (the slab's shape with the core
                                       lock inlined; 62 pcs outside the
                                       sections by a macro each)
    vm/space_tso                 <5   (the TSO discipline over 379
                                       instructions by decide +kernel;
                                       the footprint's facts come
                                       through the refinement map)
    memory_management/.../frame_tso <10 (the same shape over the
                                       allocator's 210 instructions)
    memory_management/.../share  <10  (51 instructions; a count
                                       equation over the CPUs and the
                                       box, lend's shape)
    vm/cow_step                  ~35  (196 instructions, 49 clauses,
                                       five pc windows Lean runs side
                                       by side; cow_inv, cow_lem,
                                       cow_thm and cow_tso <5 together)
    syscall/dispatch           ~170  (1067 instructions, 77 sites, 34
                                       pc windows: 135 on a cloud
                                       container, 2026-11-15; at 1023
                                       there, 235, and 110 with each
                                       window's text cut once and the
                                       steps to quiet pcs by a check)
    syscall/dispatch_copy,
      arch/x86_64/hal/uaccess,
      uaccess_table              <10 each (a sixteen-instruction machine
                                       by cases on its step; the sites'
                                       ranges one simp of the invariant
                                       per site)
    syscall/ucopy, ucopy_sites,
      arch/x86_64/hal/sigframe   <10 each (rw's per-pc invariant over
                                       ninety-three and twenty-four
                                       instructions; the join is
                                       dispatch_copy's theorems applied)
    files/rw                     4   (the chunk loops' per-pc invariant)
    files/fdg_w1 .. fdg_w14    ~43 each (the growing table's step
                                       theorem, the clauses carried:
                                       602 s together on a four-core
                                       cloud container, 2026-11-25;
                                       fdg_lem 22, fdg_data 13)
    files/fdg_v1 .. fdg_v7     ~22 each (the view's simulation; 151 s
                                       together)
    files/fdg_cinv             ~18   (carried to the lock's real
                                       bodies by its contract since
                                       x-seal-lock; ~88 with the check
                                       of the inlined program in
                                       chunks)
    files/fdg_foot, _tso_key   ~28, ~21 (the footprint argument and
                                       its key)
    files/fdg_thm              ~31
    files/calls_fdg_tab        ~90   (the joined program's check)
    files/calls_fdg_inv_tab    ~31   (its refinement to the lock's
                                       real bodies, 5200 instructions,
                                       by the lock's contract; ~185
                                       with the check in chunks)
    files/calls_fdg_tso        ~46
    files/fscontext_w1, w2     ~25 each (203 pcs in seven windows, by
                                       fd's macros ported, the clauses
                                       carried)
    files/fscontext_inv, _tso  <5, ~10 (447 instructions, by the
                                       lock's contract)
    files/vnode_w1 to w8       ~18 each (698 pcs in twenty-four windows,
                                       by fscontext's macros ported,
                                       the clauses carried; no lock, so
                                       no refinement and no _tso
                                       module: the program is
                                       store-free)
    files/vnode_inv            ~20   (the theorems; who writes a word,
                                       a table by decide +kernel)
    files/calls_vn_tab         ~280 on a cloud container (the check
                                       of every instruction of the
                                       joined program against the pc
                                       map, down the listing in chunks
                                       with the map from a trie, and
                                       four facts of regions of its
                                       text, each in chunks: one such
                                       fact as a single decide +kernel
                                       passed 6 GB; calls_vn_sim <10)
    files/vcount               ~20   (803 instructions; that the two
                                       modules' rounds are in it, moved,
                                       and every instruction of a kind
                                       with a case: two decide +kernel)
    files/vcount_step, _inv,
      vnode_gauge, vcount_model  <5 each (no pc is visited: a joined step
                                       is one of four generic cases and
                                       eight instruction shapes)
    files/fscontext_gauge      ~12   (one simp_all over LocOK)
    files/vcount_c             ~5    (by a contract of three calls,
                                       the lock's two and vnode_put's;
                                       ~60 with the check over 1159
                                       instructions in chunks)
    files/path_run             ~40   (four functions run alone: each
                                       straight stretch by simp, each
                                       scan by one loop lemma)
    lib/string_run             ~3    (five routines run alone: each loop
                                       by induction on the bytes left)
    files/naming               <1    (lists and relations; no program)
    files/pack                 <1    (four triples on statements)
    files/mtab, mtab_run,
      mtab_boot, ifs           <1 each
    files/mtabd_step          ~140 on a cloud container (239 pcs in
                                       twelve windows, a macro a kind
                                       of step, 26 cases by hand; the
                                       invariant, its lemmas and the
                                       theorems <5)
    files/tmpfs_dir_step       ~4 on a cloud container (218 pcs in
                                       eleven windows of 20, a macro
                                       a kind of step, the list's
                                       cases by hand; the invariant
                                       ~2, the theorems <1)
    files/tmpfs_pages_step     ~1    (157 pcs in eight windows, the
                                       same form; the invariant ~1)
    files/fdcall               <2    (one triple on each of the two
                                       shapes, for every instance)
    files/vncall               <2    (the same, the vnode's shape)
    files/fdtab                <1    (four triples on statements)
    files/cwdcall              <2    (one triple for each of the two
                                       calls)
    files/fcntl                <1    (one triple, six arms)
    files/opencall             <6    (one triple, by cases on the
                                       answers in the hand-written order)
    files/pipe2call            <3    (one triple, six ways out)
    files/eventfd_inv          ~25   (89 instructions, a macro a kind
                                       of step; cut_clauses)
    files/flight_inv           ~13 on a cloud container (62
                                       instructions; one lemma for
                                       every step, the balance of a
                                       count, and a macro a kind)
    files/unixname_step        ~100 on a cloud container (245
                                       instructions in windows of
                                       20, a macro a kind of step,
                                       cut_clauses; unixname_inv
                                       ~5, unixname_thm ~1)
    files/epoll_inv            ~190 on a cloud container (233
                                       instructions since e4, 35
                                       clauses, one theorem: a window
                                       split is owed)
    files/epoll_wake_step,
      epoll_keep               ~52, ~20 on a cloud container (four
                                       windows each, a closer a pc)
    files/resolve              <1    (two triples on statements; 19
                                       cases for resolve)
    files/walk_own             ~3    (141 pcs, one small theorem each,
                                       and a dispatcher in windows of 25;
                                       `Jp` by walk_jp's table)
    files/walk_inv, walk_j,
      walk_facts, walk_text,
      alone, walk              <2 each
    scheduler/sleepq_w1, w2, w3 ~48 each on a cloud container (350 pcs
                                       in twelve windows, every pc by
                                       its kind's macro, LocOK and
                                       GlobOK carried; 2.5 GB peak)
    scheduler/sleepq_frame, sleepq_list  ~5 each (the steps by the word
                                       they write)
    scheduler/sleepq_tso         <5   (windows and the instruction
                                       table by decide +kernel; who
                                       writes a list word, 44 sites
                                       from the SC invariant)
    devices/tty/ldisc_input,
      ldisc_take                 <15 each (triples on the statement,
                                       model/Seq.lean: a `simp` per
                                       loop-free branch, no pc)
    devices/tty/ldisc_lock,
      ldisc_real, ldisc_tso,
      ldisc_ready, ldisc_wait    <10 each (checks of the program's text
                                       by decide +kernel: the region
                                       closed, the refinement's simOK
                                       over 446 instructions, the TSO
                                       discipline; no pc inside the
                                       section is visited)
    devices/tty/tty_rw           <10  (two hundred instructions outside
                                       six closed regions by one table
                                       of what each writes and where it
                                       goes, a decide +kernel; no pc
                                       argued but three branches;
                                       tty_rw_wait the same with a
                                       second table)
    devices/virtio/virtq_inv,
      virtq_thm                 ~150 each (83 pcs twice: the driver's
                                       own accounting, then the areas';
                                       a theorem a pc in the second, so
                                       an error names its instruction;
                                       virtq_step's lemmas <5)
    proc/mm_w1 .. w4,
      mm_thm, mm_c              27, 25, 47, 37; 7; 14 on a cloud
                                       container (196 instructions, a
                                       theorem each: 155 that write no
                                       shared word by one tactic, 41
                                       by the step lemma and `omega`
                                       over the sums; mm, mm_inv and
                                       mm_step under 3 each; recipe
                                       17)
    files/tmpfs_held_w1 .. w6,
      tmpfs_held_step,
      tmpfs_held_thm,
      tmpfs_held_c              40, 48, 53, 81, 38, 76; 17; 9; 40
                                       seconds on a cloud container
                                       (279 instructions, a theorem
                                       each: w1 to w3 those that
                                       write no shared word, w4 to
                                       w6 the writers; none passes
                                       3.5 GB; tmpfs_held_c is the
                                       refinement's `decide
                                       +kernel` in three; recipe 17)
    everything else together    <15

The cloud containers of 2026-11-11 (four cores, 16 GB) ran Lean at
about a third of this table's speed: scheduler/loop_step took 962 s
before its split, vm/space about twenty minutes at a 4.6 GB peak, a
full `make` from nothing over two hours. Plan a gate by those numbers
there, not these.

Rules that follow:

- A kernel state that is not understood stops the kernel. Where
  code in the core finds one of the kernel's own invariants broken
  (an entry of a kind its caller's lock should have excluded, a
  count that cannot be), it panics or asserts; it does not return
  an error for its caller to carry on with. The owner's rule
  (2026-11-27): "we'd prefer to panic/assert than to try to forge
  boldly forward into misunderstood kernel states." What a user
  program can cause is an error to that program, never a panic;
  a panic is for what only a fault of the kernel's can reach.
- No warning that is free to fix survives. A build's warnings are
  read, not scrolled past: a deprecated name is renamed, an unused
  simp argument removed, an unused binder prefixed with `_`, a
  stale `#guard_msgs` docstring updated. The one exception is a
  module whose generic closer must carry a broad simp set, which
  sets `linter.unusedSimpArgs false` beside `warningAsError true`
  and says so there; everywhere else the linter's word stands.
- A proof module imports model.Lang, model.Sem and the proof modules
  it builds on, never model.Print. The printer's `Ctx`, `Fn`s, header
  and `main` live in the module's `*_gen.lean`, which imports
  model.Print and the step module. An edit to the printer then
  rebuilds the generators alone; an edit to Lang.lean or Sem.lean
  still rebuilds everything, so change them rarely and deliberately.
- Keep slow files stable: put new theorems in a new module that
  imports the slow one (as turnstile_step.lean sits on
  turnstile.lean and loop_step.lean on loop.lean), so iterating on
  the new theorem never re-elaborates the old proof. Split a module
  when its step theorem and its lemmas are both slow, so an edit to
  one half re-checks that half only; Lake builds independent modules
  in parallel.
- A "matches" line says the printed text is the model's text; it
  says nothing of a call's arguments, which are a string the model
  binds by reading (PLAN.md, g6b). Four checks reach them, all in
  the build (PLAN.md, g6d, has what each covers and does not):
  - files/'s check runs test/walk_diff/run.py, files/walk.lean's
    program by model/Sem.lean's step against vnode.c, path.c,
    mtab.c, mtabd.c, ifs.c and vfs.c's walk frames built for the
    host: "walk.lean's program runs as vnode.c: N cases"; a case
    that differs names its path and the first event or word that
    differs.
  - files/'s check runs test/vnode_diff/run.py, files/vnode.lean's
    readings of hand-written vfs.c (lkHead, pathOf, allocF, allocM,
    mount_free's body) by their own step against vfs.c's functions
    copied out unchanged: "vnode.lean's readings of vfs.c run as
    vfs.c: ...". A case that differs names the first call, count
    change or word that differs. A vfs.c function the model reads
    that changes is checked as it lands; one added to the readings
    is a line of its COPIED and a program of Model.lean's.
  - syscall/'s check runs test/copy_len/run.py, dispatch.lean's
    program by its semantics, at each site of dispatch_copy.lean's
    `sites` the range the proof checks against the call text's base
    and length evaluated as C: "dispatch.c's copy texts match
    dispatch.lean's checked ranges: N sites". A new site is checked
    as it lands if its callee has a row in run.py's CALLEES (the
    argument that is the base, the length the callee copies, and
    why); a new callee needs its row. A difference is a kernel copy
    of the wrong size: say so in PLAN at once, do not mend it here.
  - `make` ends with `python3 -I tools/census.py --check` (seconds
    from its cache in build/census/; about three minutes from
    nothing, one lean process a generator, LEAN_THREADS at once,
    under a GB). It fails on an instruction of a class that can let
    a model and its C differ unseen that tools/census.allow does not
    name (a binding by reading, a RISK, a text-only statement, a
    symbol whose macro is not the model's value, a call it cannot
    match), and on an entry there that matches nothing. When it
    fails: if the instruction is meant, add its line as the failure
    prints it to tools/census.allow with the reason under it,
    indented (what the model reads, and why that is the C's), and
    say so in the commit; if it is not, the listing and its C
    differ: write it down in PLAN and mend the listing, never the
    allow-list. A stale entry is deleted, or, where the instruction
    changed, read again and written as it now is. A RISK line is
    allowed only as a `read` entry with its reading.
  - After the census `make` runs `python3 -I tools/stubcheck.py`
    (a second; NOCHECK=1 too: it reads build/kernel.elf and the
    linker's build/kernel.map, no Lean). From every function a C
    file hands to intr_register, and from the scheduler's pass, the
    linked kernel's call graph must reach no adaptive lock's
    acquire or release, no block, and no function of an object
    under files/ (concurrency/INVARIANTS.md, "No lock above the
    core is touched masked"). When it fails it prints the chain of
    callers: a stub that reaches a lock or the file layer is a
    finding, to be written in PLAN and mended in the stub, never in
    tools/stubcheck.allow, whose lines are for an indirect call
    whose targets were read (say which, in the line) and for a
    function that never returns. A new stub needs nothing: its
    registration is found in the C's text.
  - After the stub check `make` runs `python3 -I
    tools/corelocksites.py` (a second; NOCHECK=1 too: it reads
    build/kernel.elf). Every call of corelock_acquire,
    corelock_release or corelock_serve that its function's own text
    masks before, or that a stub or the scheduler's pass reaches,
    must be in a function tools/corelocksites.allow names with the
    link of INTR_OFF_MAX's chain whose bound counts the lock-order
    wrapper's work there (PLAN.md, G8p, Part 2). When it fails it
    names the function: a new masked caller of a core lock needs a
    term in arch/x86_64/hal/intr_off_max.lean first, then its line.
    It proves that much and no more: a row it prints as `called`
    (reached from a call made after a mask in some function's
    listing; -v prints the chain) is to be read, and a row with `-`
    is not shown unmasked. Its line when it passes: "corelocksites:
    177 calls of a core lock in 52 functions; 10 can run masked,
    each in a link named in tools/corelocksites.allow".
- While iterating on one module, build it directly from the root:

      ~/.elan/bin/lake build scheduler.loop_step

  `make` is for the end: it runs one `lake build` of every root,
  the emit-and-check of each generated .c and the C compile. Both
  use the same cache, so nothing is proved twice. A proof-only module
  is checked by being imported from an emitted one (vm/tlb.lean from
  vm/kva.lean), so the root `make` proves it through the emitter;
  one that nothing emitted imports is named in its directory's
  `lake build` line (concurrency/adaptive_live.lean). Every root of
  lakefile.toml is named in a Makefile, on a lake build line or
  among a generator's prerequisites; `make` fails, naming the root,
  when one is not (tools/lean-roots.py).
- Two knobs, two pools. LEAN_THREADS (default 2) is Lean's: how
  many lean processes lake runs and how many threads each uses.
  `make -jN` is make's: the C compile, the generators and the user
  programs; it never adds a lake or lean process. Set both with
  `make -jN LEAN_THREADS=M`. On a four-core 16 GB container, `make
  -j4` with LEAN_THREADS left at 2: the proofs' two lean processes
  fill the cores, each under its 6 GB cap ("Memory"), and -j4 adds
  only clang jobs of seconds. Measured there on 2026-11-14 at
  71f7517, a clean `make` alone on the machine: 58 minutes at
  LEAN_THREADS=2 (6,863 module-seconds, lean's peak 6.2 GB together)
  and 52 minutes at 4 (peak 7.7 GB). Four fits and buys a tenth: the
  cores were full already. On a machine with more cores raise it,
  and budget the largest module's peak for each (vm/cow_step, 3.1
  GB, is the largest now; HACKING, "Slow step theorems").


Memory
------

Proof builds can take the machine down: lake starts a lean process
per core, each lean elaborates a module's theorems on every core,
and a large step theorem holds gigabytes while it runs. Three
sessions building at once on 2026-11-06 exhausted a 36 GB machine.
Three limits now stand between a build and that, in this order:

- LEAN_THREADS (mk/flags.mk, default 2) is exported as
  LEAN_NUM_THREADS, which caps lake's job pool and each lean's task
  pool. Every make-driven build inherits it; outside make, export
  LEAN_NUM_THREADS yourself and give a direct `lean` `-j 2`.
- `weakLeanArgs = ["--memory=6144"]` in lakefile.toml: a lean
  process that passes 6 GB stops with "excessive memory consumption"
  instead of growing. Give a direct `lean` the same `-M 6144`. Treat
  the error as a proof to restructure, not a limit to raise.
- tools/lean-guard.sh, run beside a long build, kills the largest
  lean process when all of them together pass its ceiling (macOS
  enforces no per-process memory rlimit, so `ulimit -v` does not
  help).

Peak resident memory on two threads, 2026-11-06: vm/space 3.8 GB,
vm/kva 2.1 GB, concurrency/turnstile 1.5 GB, syscall/dispatch 1.5
GB. `make -jN` multiplies none of this: Lean runs in one lake
process at a time, capped by LEAN_THREADS ("What builds what").
Run one Lean-running command at a time per session (a `lake build`
beside a `make` is two lake processes in one workspace, which lake
does not guard against), and at most two sessions.


The shape of a proved module
----------------------------

Two kinds exist (and, for code an interrupt can interleave with on
its own CPU, recipe 12; for sequential code under one lock, recipe
13; for two proved modules that share a word, recipe 14).

Single-CPU, own machine: arch/x86_64/hal/intr.lean. A small machine
(the interrupt flag, pending, the STI shadow), a bool-only language,
functions as terms, theorems by `simp`, a printer. time/handoff.lean
is the same shape with a flat program and an environment step (the
stub) that is enabled only when the mask is off: a structured `Stmt`
for the printer, `compile` to a flat list for the semantics, a
`Step` relation with the thread's and the environment's moves, an
invariant by pc. arch/x86_64/hal/uaccess.lean is the own-machine
shape at the instruction level, for code that is assembly because
of what it must do (a fault taken mid-instruction, a table of
instruction addresses): registers, memory, a `Step` relation an
instruction or an iteration at a time, the trap as a function, an
invariant by pc proved by cases on the step, and a printer
(uaccess_gen.lean) that emits the .S from the list of instructions
the theorems are about, checked like generated C.

Shared-memory, n CPUs: model/Lang.lean + model/Sem.lean, used by
concurrency/corelock.lean, threads/thread.lean, scheduler/wakelist.lean
and scheduler/runqueue2.lean. The recipe:

1. Write each C function's body as a `Stmt`. Shared memory only
   through load/store/fetchAdd/cas/xchg on a `Ref`. Opaque calls are
   `prim`. Test-only nondeterminism is `choose`. Proof-only locals
   live in `ghost` statements (compiled, never printed). A constant
   the C reader should see by name is `.sym "SCHED_YIELD" 1`; the
   proofs see the value. Thread id 0 is no thread everywhere (a free
   lock's owner, an empty queue, a CPU with no current thread) and is
   written `.sym "THREAD_NONE" 0`, never `.lit 0`.
2. Write a `test` statement: `while tt` around the bodies inlined,
   with `choose` picking what a CPU does. `prog := compile test 0`.
3. State `prog_eq : prog = [ ... ]` by `decide`, numbering each
   instruction in a comment. The pcs are what the invariant names.
4. Define per-CPU predicates by pc (holding, owns, wakes...) and an
   invariant `Inv`/`J` over the system; prove the theorem you want
   as a consequence of it (`Inv.mutex`, `J.ownU`).
5. Prove preservation with one lemma per interesting instruction
   (take/serve; claim/release/wake/drain) and one `local` lemma for
   steps that change only the stepping CPU, built from
   model/Tactics.lean's `forall_upd`, `exists_upd`, `pair_upd` and
   `unique_upd` so no `by_cases c = k` is written by hand. The step
   theorem is then one line per pc:
       pc_cases (s.cpu k).pc : N with hp
       · local_case hp            -- changes only this CPU
       · by_cases hc : ...; · branch_case hp hc; · branch_case hp hc
       · tstep hp; exact TheLemma k h hp
       · step_halted prog prog_eq h (s.cpu k).pc
   where `tstep` is `step_simp hp prog_eq with [the module's Ref
   abbreviations]`, and `local_case`/`branch_case`/`finish_local` are
   a dozen lines of module macro (threads/thread.lean is the model;
   they need `set_option hygiene false in` to see the theorem's
   variables). thread.lean's step theorem went from 195 lines to 45
   this way.
   The closer of the per-CPU clauses is where a step theorem's
   build time goes: write it with model/Cut.lean's `cut_clauses`
   from the start ("Slow step theorems", below).
6. `Reach.inv` lifts it to every reachable state. Pin the axioms with
   `#guard_msgs in #print axioms`; a `sorry` shows up as `sorryAx`.
7. A `Ctx` names the C spelling of each global and primitive, and
   the C type of each local (`localType`): a value is a `Nat` in the
   model, and a local that holds a thread or a CPU is declared
   `struct thread *` or `struct ccb *` so the compiler tells them from
   counts and from each other; a per-thread word is then spelled
   `t->field`, a per-CPU one `me->field`, and the printer converts
   with `ccb_index`/`ccb_at` only where an index is computed with
   (`wordType`, `indexType`, `Ctx.convert`). `Fn`
   records name, params, return (`returns` for a bool, `retVal` for a
   value), `extraLocals` (assigned by a call's text) and `ghost`
   (proof-only locals, declared unused); `main` prints `emit ...`.
   The `Ctx`, the `Fn`s, the header and `main` go in the module's
   `*_gen.lean` (concurrency/corelock_gen.lean, threads/thread_gen.lean,
   scheduler/loop_gen.lean), which imports model.Print and the proof
   module, or its step module where there is one, so the C is never
   emitted from a failed proof; the proof module itself never imports
   model.Print ("Build times"). Add the module and its _gen to a
   lean_lib's roots and a lean_exe to lakefile.toml, a Makefile next
   to the module (copy concurrency/Makefile), and the objects plus a
   FORCE rule to the root Makefile.
8. To take a proved lock inside a proved module, inline its program
   with `call`: the proof sees the lock's instructions at new pcs and
   re-proves its invariant for them; the printer emits the C call.
   The module says in its docstring that the call text names the
   function whose body is the inlined statement (runqueue2.lean).
9. Or, for a callee that has a contract, call it by the contract
   (model/Call.lean; the adaptive lock's is
   concurrency/adaptive_call.lean's `lockContract`, its page
   concurrency/INVARIANTS.md's "The adaptive lock's contract";
   adaptive_call.lean's counter is the worked example and
   memory_management/page_alloc/frame.lean with frame_c.lean a
   real one). THE LOCK IS SEALED (PLAN.md, "x-seal-lock"), and a
   client is TWO modules for it. The module with the operations,
   the invariant and every theorem over the abstract bodies imports
   concurrency.adaptive_spec, which has nothing of the real lock:
   it cannot say `acquire` or `release`, and it is not built again
   when they change. The carry, a module of its own (`X_c.lean`),
   imports concurrency.adaptive_call and holds `progC`, the three
   theorems below and what is read off through them. `make` fails
   (tools/sealcheck.py) if a module comes to import the real bodies
   and tools/sealcheck.allow does not name it: add the carry there,
   with its kind, and nothing else of yours. A generator passes the
   ABSTRACT bodies (a call prints its text, never its body). In the
   carry and above it, NEVER NAME A PC OF progC BY ITS NUMBER, nor
   its length, in a statement or in a check (PLAN.md, "x-seal-lock-2,
   piece 1"): such a line is true of the present bodies and fails
   when they change, and it can also go on building by accident
   (kva_c's `pc = 192` did, having fallen into a release's tail).
   Two forms, by where the pc stands in the statement. (i) As a
   HYPOTHESIS or a NEGATION ("at such a pc P holds", "no CPU is ever
   at one", a section, a window, "inside a call of the lock"): say
   it by the IMAGE, `rmap.φ pc = a` or the abstract predicate of
   `rmap.φ pc` (kva_tso.lean's `Hc`, mm_c.lean's `inLockC`,
   mm_calls_c.lean's `atBadC`). The map is not one to one: the
   instructions of a real body that stand at the abstract body's
   end have the image of your own instruction after the call, so
   the set is your pc and, after a release, that release's tail;
   the theorem is then the stronger one, and is what the carry
   gives. (ii) As a CONCLUSION or wherever a CPU is said to BE AT or
   to GET TO a pc ("the run ends at the release"), the image would
   be weaker by that same tail: say `pc = lockContract.psi sA a`,
   the forward map (model/CallAt.lean), one pc that moves by itself;
   ldisc_real.lean's `entC` and `exitC` are the example, with what
   it needs of them by evaluation (`phi_exit : rmap.φ exitC = 383`,
   `phi_exit_only`, `exitC_eq : exitC = entC + 1 + 345`, each `by
   decide +kernel`). THE RULE FOR `psi`: wherever a module says
   `psi a` it states `rmap.φ (psi a) = a` for that a beside it, and,
   where its statement needs that pc to be the only one with the
   image, that too (`phi_only`). `psi` means the client's own
   instruction only at an abstract pc that IS the client's own (or
   a call's first); inside a callee's abstract body it is the first
   real pc sent there, or the body's end if none is, and the
   equation is what keeps it from being asked there silently
   (slab_tso.lean's `phi_pStore` is the other use). A range of
   concrete pcs inside a proof (recipe
   13's region) has its ends by `psi` the same way. A length is
   `progC.length`, never a literal. The listing or the map written
   out as a literal is a statement of the present bodies too: keep
   it out of the carry (files/fdg_ctab.lean holds fdg's, for its
   x86-TSO check alone, kind `table` in the allow file; after a
   change of the lock's bodies `python3 -I tools/ctab.py` writes
   the four `table` modules again from the built tree) and prefer
   a check that walks the compiled listing once (fscontext_tso.lean:
   `seqAll ... 0 progC`, `by decide +kernel`). To try a change of
   the bodies against your module before it lands, PLAN's entry has
   the three scratch changes. The contract's statements themselves
   are pinned: after a
   change to adaptive_spec.lean's bodies and names,
   adaptive_outlive.lean, adaptive_contract.lean or model/Call.lean's
   definitions and composition theorem, `make` fails at
   tools/contractpin.py until concurrency/adaptive_contract.pin is
   written again (`--write`) and committed with the PLAN entry that
   decides the change. Write the
   client statement once, parameterised by the bodies it calls,
   each call a `.call text body`: `progA := compile (client
   absAcquire absRelease) 0` is what you prove against, `progC :=
   compile (client acquire release) 0` is what the C has. With `sA`
   for `client absAcquire absRelease`, three theorems carry
   everything of yours to progC, and none of them examines progC:
       respects_lock : respects (lockContract.rmap sA) progA = true
       client_inline : lockContract.inline sA = client acquire release
       sim_ok        : simOK rmap progC progA = true
   The first two are `by decide`: a pass over the abstract program
   (your instructions read no word and no local that is the
   lock's), and an equation of statements. The third is
   `lockContract.simOK_inline lockContract_ok sA respects_lock`
   rewritten by the second, where `rmap` is `lockContract.rmap sA`;
   or, to state your theorems with your own list of kept words and
   locals, give an `RMap` with `φ := lockContract.phiT sA` and use
   `simOK_inline_of` (it asks `respects` of your map too, and that
   your map drops the lock's own: `by decide`; its `hφ` is
   `lockContract.phiT_eq lockContract_ok _ (by decide)`). The pc
   map is constructed from the statement and you write no table.
   `Contract.phi` is the construction, a recursion on the
   statement: one value costs a walk of the client. `phiT` is the
   same map read from a list built in one pass (`phiTab`), with the
   abstract program's end past the list, and `phiT_eq` says it is
   `phi` for a statement that ends in a loop (`tight`, `by
   decide`), as every test does. Where a theorem names a few pcs
   of progC, evaluate the map there (`by decide`;
   `lockContract.phiT_zero lockContract_ok sA (by decide)` is
   `rmap.φ 0 = 0`: write the statement, an underscore there is
   not found by unification). Where it asks the map at EVERY pc
   (which pcs stand inside a call, which pc is sent to 65), do not
   `decide` it pc by pc on a program of thousands of instructions: the
   kernel builds the list again at each pc and keeps every one
   (5254 instructions ran past 6 GB). Ask the list once:
   `lockContract.phiT_all sA (fun p v => ...) n (by decide
   +kernel)` gives `f p (phiT sA p) = true` for every `p < n` from
   one walk (`walkAll`; 2 s at 5254 instructions, table, walk and
   the two side conditions together); devices/tty/ldisc_real.lean's
   `phi_only` is the example (no pc but one has a given image). A
   module whose later modules read the map in the kernel thousands
   of times keeps a trie of the list, in a module of its own
   (model/Trie.lean; files/fdg_cinv.lean has `def phiTable :=
   lockContract.phiTab sA`, files/fdg_ctab.lean the trie, `phiT_ok`
   and `rmap_eq`).
   Then `Reach_refines` plus `refines_pc`,
   `refines_local` and `refines_word` turn the abstract theorem
   into the concrete one, as before. Where `respects_lock` fails,
   `#eval (compile sA 0).filter (fun i => !i.readsKept
   (lockContract.rmap sA))` shows the instructions: one of yours
   reads a private word or a local of the bodies' (privateWords,
   privateLocals), so rename your local; a local the C's two
   functions each have is one name in the model, which has one
   namespace a CPU. A blind write of a private word (initCpu's of
   `state`) passes; a `switch` or a `ctxinit` among your own
   instructions does not. Safety transfers; liveness does not; a
   bound counted in instructions, x86-TSO and emission are of
   progC's listing, each as INVARIANTS's page says. What a caller
   owes beside the pass (it is a thread, it releases what it
   holds, the lock outlives the call) is
   concurrency/adaptive_contract.lean's `Caller`; `counter_caller`
   is the example.
   Mutual exclusion is the lock's theorem, not yours to prove
   over the compare-and-swap loop (adaptive_contract.lean,
   `Sections.owns` and `Sections.mutex`). Declare a `Sections`:
   your calls' pcs in progA (`sites`: each acquire's first pc,
   each release's pc) and, for each acquire, a `Section`: `acq`,
   the releases that end it (`rel`), `held`, the pcs from the
   acquire's return (its sixth instruction, the `ret`'s jump) to
   those releases' exchanges, and `lock`, the lock's name there
   as an expression over your locals (`l` itself, or a constant,
   where one lock is held at a time; where sections nest, the
   local the lock was taken from, `l` being assigned again for
   the inner call). `X.ok progA = true := by decide`; and show two
   facts of your own invariant about locals: at each acquire's
   compare-and-swap `self` is `cpu + 1` and `l` is the section's
   lock, and at each release `l` is the section's lock. Then a
   CPU in a section owns that section's lock, and two CPUs in
   sections of one lock are one (page_alloc/frame_call.lean is
   the example, in thirty lines; concurrency/adaptive_nest.lean
   the nested one, the mm's lock around the space's). Where the
   check fails, a pc of a section has an edge the declaration
   does not allow: a jump no CPU takes (after an early return's
   release) is declared inside the section it leads to. A client
   whose holding is not a set of pcs (a lock taken only when a
   flag says so, or again in a loop) is outside this theorem and
   keeps its own `holds` clause.
   To give another callee a contract: a `Call.Spec` of its
   abstract body, its real body and a map from each instruction of
   the real body to one of the abstract (counted from each body's
   first; `#eval progEqSource (compile body 0)` shows the two), a
   `Call.Contract` with its own words and locals, and `K.ok = true
   := by decide`. Both bodies are closed (a `ret` only inside a
   `block`); a real instruction either is the abstract one it is
   sent to or writes only private state. A callee whose real body
   is the abstract one for some executions only (a compare-and-swap
   loop against one atomic step) is not of this form: 10, below.
   A callee with no contract yet, and the clients not yet moved
   (PLAN.md, "x-calls-by-contract", has the list): the form before
   it, an `RMap` whose pc map is a table built from the bodies'
   relative maps (`acquireMap`, `releaseMap`) shifted to where the
   bodies land, and `simOK rmap progC progA = true := by decide`,
   a check of the whole of progC in every client.
10. Or, where the specification keeps state the real body lacks (a
   membership word for a FIFO) or one real step stands for several
   abstract ones, prove a forward simulation (model/Sim.lean;
   scheduler/whole3_r.lean is the worked example). The relation is
   Refine.lean's equation of projections, a structural invariant of
   the real body's own words, and what the abstract program's own
   words say of them. Per real instruction: `stutter_rel` (no
   abstract step), `match_rel` (the same instruction), `invis_rel`
   (a real store to the structure against an abstract store to the
   specification's word: a linearization point), or the abstract
   steps computed outright (`stepsK`, proved equal to an explicit
   state by simp with the facts that decide its branches). Classify
   the pcs in lists and let `decide +kernel` run `stutterOK` and
   `matchOK` over each list; argue the rest by name. State what the
   body needs of its callers as a hypothesis of its invariant's
   step theorem and discharge it from the client's invariant across
   the relation. Two traps: `split` on a deeply nested `if` (a pc
   map) runs out of simp steps, so prove facts about the map by
   `decide +kernel` below the program's length and a tail lemma
   above it; and a closer built on `simp_all` mis-orients equations
   packed in one conjunction, so give each equation of an invariant
   its own field.
11. A bound on how long something takes (model/Progress.lean;
   scheduler/whole3_live.lean is the worked example). The model has
   no scheduler, so the bound is in steps of the CPU waited on:
   say who that is at every state (`Aw`: the CPU itself, or the
   one it spins behind, or the one whose store it polls for), and
   give a ranking no step raises and every awaited step lowers
   (`Ranked`); `Ranked.bound` is the theorem, `bound_above` the
   same for a stretch of the way, and `fair_exit` turns it into a
   bound on all steps under a scheduler once the awaited CPU is
   shown to exist and to stay awaited until it moves (`Waits`).
   Write the ranking as a sum: what the CPU has left by itself,
   with each wait ahead of it budgeted at its worst, plus the wait
   it is in; a wait behind several CPUs is a `cpuSum` compared term
   by term (`cpuSum_mono`, `cpuSum_lt`). Check the ranking on
   executions first (scheduler/whole3_sim.py, `mu`): a wrong
   constant fails in seconds there and in minutes here. A step of
   the CPU itself is a `step_simp` per pc; a step of another is a
   frame, so classify what it can touch by a table. Three traps:
   `omega` takes a product of two variables as an atom, so keep
   such products syntactically the same on both sides and hand it
   the one equation that relates them (`mul_pred`) after the
   `simp`, since `simp [*]` uses a hypothesis as a rewrite rule and
   leaves the others unrewritten; `repeat' split` gives up on a
   ranking's long `if` chain, so prove its bounds by `by_cases`
   down the chain; and a nested `split` may have decided the inner
   `if` already, so read a three-way definition through one lemma
   per case (`Aw_lock`, `Aw_pend`, `Aw_self`).

12. An interrupt on the CPU that is running the code
   (concurrency/xcall.lean and xcall_irq.lean are the worked
   example). The model has no interrupts, and an agent is not a
   CPU. For safety, write the test so that any agent may do the
   stub's work on any CPU's data at any time (there, drain any
   mailbox): a stub that interrupts its own CPU's code anywhere is
   then one interleaving of two agents, and every nesting is
   covered without a pc of instrumentation. For progress the
   interrupt's shape matters, since the code under a stub does not
   move: keep the program, take `n + n` agents (thread level and
   interrupt level of each CPU) and restrict the schedules
   (`Allowed`: a stub starts only at an unmasked pc of its thread
   level, the thread level steps only while its stub is idle,
   `IReach`). A disciplined run is a run, so the safety theorems
   carry over for nothing; what is new is one small invariant (a
   CPU under a stub is at an unmasked pc) and the theorem that
   whoever a waiter waits for is not under a stub. Prove the
   discipline's bite too: the same program with the mask set empty
   reaching the bad state (`lax_deadlock`, a schedule checked by
   `decide +kernel`) and never leaving it. Masking is a `prim` in
   the program and a set of pcs in the discipline; say in the
   docstring that the two agree. Under x86-TSO the two levels of a
   CPU share one store buffer, and a module's `*_tso.lean` is about
   agents with a buffer each. model/TSOIrq.lean is the shared
   machine (`ReachI`), and `share_view` carries every theorem of
   `ReachT` over `n + n` agents to it, given that no load is made
   with the other level's stores pending. Say why by pc sets and
   let `decide` check them (`Text.of_check`): the stub's pcs past
   its first locked instruction, where all its loads are (`SE`);
   its pcs with nothing of its own pending (`SQ`; with pc 0 in it a
   stub returns drained); the thread level's pcs entered by a
   locked instruction and masked, where its loads are if a stub may
   return with a store pending (`TQ`). concurrency/xcall_tso_irq.lean
   is the first shape, scheduler/wakebatch_tso_irq.lean the second;
   each is a page. Assume nothing of the hardware at an interrupt:
   the machine drains nothing there, and a CPU that does has only
   runs the machine already has. Run model/tso_irq_sim.py's machine
   first (it counts the loads made over the other level's stores). Where the stub's
   work is not code of the program and what it does is end a stay
   (the tick: it writes need-resched, which no proof reads, and the
   thread's run ends), there is no second agent to schedule: the
   interrupt is a condition on a choice the program already has,
   with a clock beside the system (model/Pace.lean: `Pace`, `Paced`,
   `PRanked`; scheduler/loop_irq3.lean is the worked example). Count
   the clock in the steps of the CPU waited on, as the bound is
   counted: a clock in the CPU's own steps does not see the steps of
   the holder it spins behind, and the waits then multiply the slice
   instead of adding to it. The bite is a schedule the discipline
   forbids on which the goal is pending for ever (`lax_runs_on`).

13. Sequential code under one lock (vm/kva_region_inv.lean and
   kva_region_step.lean are the worked example). Where every word a
   structure is made of is written only inside one lock's sections,
   and the sections hold no choice, do not write the invariant by pc
   inside them. Say instead what holds outside (`Stable`), and of a
   CPU inside: run alone from here by the section's own instructions
   it reaches the release in at most m steps and `Stable` holds
   there (`Wp m g c post`, a function of memory and that CPU). Three
   generic lemmas carry it: a step of the CPU is the run's first
   (`exec1_step`); the run reads and writes only the structure's
   words, so another CPU's step, which cannot write them, leaves it
   standing (`Wp.congr`); and the lock's two locals are not assigned
   (`exec1_frame`). What is left is one sequential theorem per
   section, from `Stable` at its entry: straight-line parts by one
   `simp` that runs the instructions to an explicit memory
   (`run_simp`, with the branch facts as simp arguments), loops by
   induction on the list from the cursor (`alloc_walk`), and one
   lemma about the data structure per outcome, stated on exactly the
   nested `Store.set` the run produces. The section bound is the m.
   Clients' state that the structure's invariant reads (who holds
   what) goes in a `view` of each CPU that no step outside a section
   changes, so nothing about another CPU needs re-proving when one
   moves. Traps: a branch fact that is a conjunction's negation must
   be given to `simp` as `(a ∧ b) = False` in simp's own normal form
   of the condition, or as its atoms; `rintro ⟨rfl, ...⟩` keeps the
   newer name; `omega` over multiples of 4096 needs
   `set_option maxRecDepth 20000`, and fails outright on a pair's
   projections left under many disjunctions, which is the same
   limit. A body that is inlined at more than one place is proved
   once as a statement, not once a place by pc: model/Run.lean's
   `evalS` is the statement's big step (memory, locals, whether it
   returned, the instructions executed) and `evalS_run` carries it
   to the compiled instructions at any base where the program holds
   them (`Emb`, a fact about the program's text); `run1_step` makes
   each of those instructions the system's step. Loops are an
   induction on the list with `evalS_while` unfolding one pass and
   `evalS_fuel` for the fuel (model/Seq.lean is the logic for bodies
   with no early return and no read-modify-write; Run.lean computes
   the ones that have them). Two more
   extensions (memory_management/slab_alloc/slab_inv.lean
   and slab_step.lean). A section that calls out in the middle (the
   slab's grow asks the frame allocator for a frame: a choice, and a
   word others write) is cut at the last test before the structure is
   written: the head by pc, with `Stable` holding and the CPU's view
   saying what it has read or claimed, the body a run; a step of the
   lock's owner in the head restates `Stable` under its new view, and
   mutual exclusion says no run is pending then. And where a word of
   the structure is also a client's (a free object's link is the
   first word of an object its holder writes), the run carries the
   set of things in other hands and proves at each step that it
   touches none (`Wp F`, `touched`): `Agree F` then lets a client's
   store through `Wp.congr`. A hypothesis `¬ F o` given to
   `run_simp` discharges that conjunct where the run touches `o`.

    A section that writes a word another CPU writes outside the lock
   (proc/proc_tree_frame.lean is the worked example: the exit frees a
   group record, `used`, and the clone makes a thread runnable, `trun`
   and `tgrp`, words other CPUs write outside the lock). `Wp.congr` does not apply, since the other CPU's step can
   change a word the run writes; the run is then a function of memory
   only while nobody else writes the cells it is about to write, which
   is a fact about each such write when it happens. Make it a guard:
   model/Run.lean's `Wp prog G m s post` is the run of exactly `m`
   instructions with each one allowed by `G` in the memory it executes
   in, and `Ev.wp` turns a statement's big step into one where no
   instruction needs a guard. Say what allows each blind write, over
   the memory and the other CPUs' views (`GU`: the group record is
   allocated and in no other hand; `GT`: the thread record is
   allocated, not marked, and no other CPU's), and show that a step of
   another CPU (`Env`) keeps the guard, leaves the guarded cell as it
   was and lets the write be made on both sides (`Env.gu`, `Env.gt`).
   Then `Wp.sim`, with the step as the relation between the two
   memories, is the frame (`frame`): the run from the one memory is a
   run from the other, to memories the same step apart. Two traps met
   there: a structure instance continued on a second line must start
   its fields at or right of the first field's column, or the parser
   stops at the line break; and a `by simp` argument given to an
   `Ev.ite_true` or `Ev.ite_false` before its implicit condition is
   known runs on metavariables and leaves them, so state the condition
   as a `have` first and pass its name.

14. Two proved modules that share a word (files/vcount.lean and
   vcount_step.lean are the worked example: a reference count two
   modules each proved a share of, each calling the other's share
   "references kept elsewhere"). Do not merge the programs and prove
   six hundred pcs again. Write the joined test as a choice between
   the two tests' own rounds (`bodyOf`), so each module's
   instructions are in the joined program at a constant offset, and
   check that by `decide` (`vAligned`). Give each module a view of a
   joined state: a CPU inside the other's round is parked at the
   loop's top holding what it holds for this module, and the shared
   word is seen with the other's share where this module's equation
   has room for it (`over`: added to vnode's `ext`; taken out of the
   count for fscontext, which has no such word). The joined invariant
   is the two invariants of the two views. A joined step by a CPU
   inside one round is then that module's own step on its view
   (`exec_shift`, `exec_over`: the instruction is the same one and
   does not touch the word the view changes) and leaves the other
   view as it was, because the instruction writes none of the other
   module's words or kept locals, which is a `decide` over the
   program (`vOK`, `fOK`). What is left is by instruction shape, not
   by pc: the few instructions that read or write the viewed word
   load values that differ between the state and the view, so prove
   that the module's invariant does not read those locals but through
   a predicate (`Eqv`: "the exchange succeeded", "it was not zero"),
   pick the view's locals so the instruction takes the same branch,
   and carry the invariant back (`regauge`: same up to `Eqv`, the
   module's own words equal, the equation holding); and a CPU moving
   between rounds changes its hand's side, which is a lemma about a
   CPU at the loop's top (`park`). Each module needs a small file of
   what its invariant does not read (`*_gauge.lean`); the invariant
   must mention the shared word in its equation only, which is worth
   arranging when the module is written. Check the views on
   executions first (files/vcount_sim.py runs both modules' clauses,
   read from their Lean text, through the views). Traps: a body
   inlined with the lock's real bodies may share a local's name with
   the other module (adaptive_release's `w` and `m`): the model has
   one namespace per CPU where C has scopes, so rename the callee's
   (`rnS`) and say so; `rfl` and `decide` on membership in a kept set
   of forty names time out in `whnf`, `by simp [rmap]` does not; and
   `congr 1` on a sum of counts unfolds the roles looking for a match,
   so state the one equation and `rw` it.

15. Sequential code, by its statement (model/Seq.lean;
   devices/tty/ldisc_input.lean and ldisc_take.lean are the worked
   example). Where a function runs from start to finish under a lock
   and what is wanted is its result as a function of its entry state,
   do not flatten it: prove triples on the `Stmt`. `Tr B id N P s Q`
   is "from `P`, `s` runs in at most `N` instructions, every index
   inside its array (`B`), to `Q`"; `Tr.flat` reads it of the
   compiled program. A loop-free statement is one `simp` (`wp`, the
   module's `wp_simp`), which leaves a tree of branch conditions and
   post-states; split it (`wp_leaves`) and close each leaf against
   the specification with that branch's facts. Cut at joins with
   `Tr.seq` so paths add instead of multiplying, a loop is `Tr.while`
   with an invariant and a variant, and a branch the specification
   decides is `by_cases` on the specification's condition outside,
   then `Tr.ite_true` or `Tr.ite_false`. Write the specification
   over lists and an abstraction from memory to it, with one lemma
   per thing a store does to a ring (ldisc_ring.lean). Traps: a
   mid-assertion that is a `def` of a conjunction is split by
   `apply And.intro` straight through the definition, so make it a
   `structure`; a structure's field named like a parameter (`n`)
   shadows it in the later fields; a `first | ... | simp` alternative
   succeeds when `simp` only makes progress, so write `(simp; done)`;
   and give `simp` a hypothesis `c = x ∧ c ≠ 0` as `eq_true h`, or it
   substitutes `c` everywhere. To put such a function under a lock
   on n CPUs (model/SeqRegion.lean; devices/tty/ldisc_lock.lean):
   the section is a region of pcs that `closed` checks on the
   program's text (it reads and writes none of the words CPUs
   outside it write), the invariant says of the holder "from here,
   alone, to the release with the structure well formed", a step of
   the holder is that run's first (`frun_succ`, `fstep_step`), a step
   of another leaves it standing (`frun_congr`), and the run at the
   entry is the triple through `Tr.flat`. Only the dozen pcs outside
   the section are argued one at a time. `follows` then says the run
   is what happens: give it the invariant and that no other CPU is at
   an instruction writing the structure's words, and every state
   reached from the entry has the holder at some step of its run
   alone. With the lock's real bodies (devices/tty/ldisc_real.lean)
   do not push the run through Refine.lean's projection, which drops
   locals and moves pcs: refine for the facts about words and places
   (mutual exclusion, well-formedness at the entry), and take the run
   again from the triple at the section's place in the concrete
   program, closed against every word the real bodies write; the pcs
   outside the section are then two checks of the text (what they
   write, where they go) and none is argued by name.

    Where the code is one CPU's, with nested loops and a ghost count
   (the boot allocator: memory_management/boot_alloc_inv.lean), an
   assertion at each pc is less to write than the triples: a
   structure `I pc l g` with one clause per fact, each guarded by the
   pcs it holds at. A step takes every clause in force at the old pc
   as a hypothesis (`pull`: one `have` per clause, `by omega` on the
   guard), runs the instruction, and closes each clause at the new
   pc: out of force (`omega` on the guard), unchanged (`simpa` from
   its hypothesis), or arithmetic from the hypotheses (`omega`); what
   is left is the new facts, by hand. Two traps. Run the closer once
   per step, by clause name (`case`), not once per goal after
   `constructor <;>`: seventy clauses squared per pc is gigabytes. And
   split a branch before `Expr.eval` is unfolded (a lemma `I_ite`
   and `Cond.eval` rewritten to a proposition in the hypothesis),
   or the test's `Decidable` instance keeps an unevaluated
   `Expr.eval` that no `decide_eq_true_eq` matches.

16. A function proved alone, used inside a program many CPUs run
   (files/alone.lean, with files/walk_inv.lean as its user). When a
   function reads only memory nobody writes and words that are its
   caller's own (a structure on the stack: one index, the caller's
   local `X`), prove it as a function of one CPU alone (`run`: its
   answer, the memory it leaves, the locals it does not touch) and do
   not write an invariant for its pcs. `Alone.enter`, `Alone.self`
   and `Alone.other` carry "this CPU is m instructions into the
   function, entered where the precondition held" across every step,
   from three checks that are each a `decide` over a listing (the
   function's instructions are `quietI`, the whole program's are
   `calmI`, the function sits at its address: `embOK`) and one fact of
   the states (no two CPUs have the same `X`, which nothing assigns);
   `Alone.exit` hands the function's theorem back at its last pc.
   The caller's invariant is then one predicate per pc outside the
   function. Three things cost time in walk_own.lean: `simp_all` on a
   predicate that holds `m = f x` and `m ≠ 0` rewrites the second and
   loses it, so close a frame step with `simpa ... using hJ` (both
   sides to the same normal form, no hypothesis used as a rule) and
   give the steps that add a fact by name; a doc comment goes after
   `set_option ... in`, not before it; and a `match` on the pc with a
   default arm takes minutes to refute at a pc that is in no arm, so
   the dispatcher over all pcs is cut into windows with the heartbeat
   limit raised. Better (X8a): state the definition at each pc once,
   `theorem jp19 : Jp ... 19 ... = (arm) := rfl` (files/walk_jp.lean),
   and rewrite with the pc's lemma; `simp only [Jp]` proves the
   default arm's side conditions at every use, about a second and a
   half a pc, and neither `unfold` nor `dsimp only [Jp]` reduces a
   match of a hundred numeral arms at every pc (242 was left whole).
   walk_own went from 224 s and 5.8 GB to 10 s and 0.9 GB so.

17. A counted object, by sums (proc/mm_inv.lean, mm_step.lean and
   its four windows are the worked example; PLAN.md, p7). Where the
   invariant is "a count is its holders" and its fellows, write no
   clause about a CPU's view of a shared word and none about two
   CPUs. Give each thing a CPU can have of the object a role, a
   number read off its pc and locals (a sum of `if condition then
   1 else 0`, a term a line), and write every clause as an
   equation or an implication between the object's words and the
   sums of the roles over the CPUs (`cpuSum`, model/Count.lean):
   the count is the words naming the object plus the references in
   hands; the allocator's word is the windows' sum while the count
   is zero; a word written under a hand-off (an mm's space, a
   group's mm) is counted where it is and in the hand that took
   it. One lemma is then the whole frame (`Inv.of_step`): a step
   moves each sum by the stepping CPU's two values (`cpuSum_upd`),
   so the goal at the object written is its clauses with each sum
   a number that differs from the old one by those two values, and
   `omega` closes it from the old clauses; the kinds the step does
   not touch are kept by a lemma that asks only that the roles are
   equal at the two pcs, which `simp` shows. What a CPU must know
   of a word across other CPUs' steps (a pointer read with no lock
   that stands for a call) stays a per-CPU clause, and its frame
   is proved from the sums at the few instructions that write the
   word. Write the clauses a line each and let the simulator read
   them from the Lean text (proc/mm_ref_sim.py), so a clause is
   run before it is proved; what the proof then asks for is
   inductive facts about stale locals, which the run never
   violates and does not suggest. Traps: `omega` does not split an
   `if`, so "1 if the count is not zero" is two implications; a
   `def` bound is an atom to it until unfolded; a store the model
   makes an exchange so that the reader takes the word and its
   reference in one instruction (the last put's
   `sp = exchange(&mm->space, NULL)`) saves a clause for the
   record half torn down; and with every shared write a
   read-modify-write the program is store-free and x86-TSO is one
   line (`ReachT_storeFree`), where a plain store into a fresh
   record costs a footprint proof (files/fscontext_tso.lean).
   A word added to such a model later is cheap for the same
   reason (the exec's mark, PLAN.md, x-exec-two-threads): a role,
   an equation, one more pair of arguments to `Inv.of_step` with
   its keep lemma, a case for each instruction that writes the
   word, and a renumbering of the pcs by script once every literal
   in the range is seen to be a pc; the old cases build as they
   were. Widen by hand the ranges that the new instructions sit
   in, and take the listing from `progEqSource` before anything.
   The second object by this recipe (files/tmpfs_held_inv.lean
   and its six windows; PLAN.md, x-tmpfs-held-emit) met four more
   traps. `omega` is exponential in the implications it is handed
   and does not need: sixty per-CPU clauses given whole to every
   step were minutes and 6 GB a window, so the clauses of a pc
   alone and the implications that link a local to a shared word
   are two structures (LocPc, LinkOK) and a step is handed the
   links only where it asks for them. A branch's condition goes
   to `omega` normalized (`simp only [Bool.and_eq_true,
   decide_eq_true_eq]` at it first), or it is an atom. A
   compare-and-swap's two outcomes are two lemmas of the step
   (cas_hit, cas_miss), not an `if` unfolded in each case, where
   the instance of its decision does not unify. And a macro whose
   list of lemmas may be empty takes the list last
   (`[a, b, $ls,*]`). An object with two counts (a vnode's and
   its storage node's) wants the link between them as its own
   clause in both directions ("in use, so a unit"; "a unit's
   worth above the names and hands, so in use or between"), a
   line each, or every step at either count argues about the
   other.

State every assumption the proof does not cover in the module's
docstring (wrap, SC versus acq/rel, one thread per CPU, the C
compiler). On memory ordering in particular, say which kind of module it is
(PLAN.md, "Memory model"). No plain store: prove `storeFree prog =
true` by `decide` and state the TSO theorem via
`Model.ReachT_storeFree`, as concurrency/corelock.lean, files/rw.lean
and syscall/dispatch.lean do. Plain stores only to words no
instruction reads (a result handed back through a pointer to the
caller's own word, sys_getcwd's `*len`): prove `deadStores W prog =
true` by `decide` and use `Model.ReachT_dead` (model/Erase.lean), as
files/calls_vn_sim.lean does; the SC state it gives has the TSO
state's CPUs and its memory off `W` only, so the TSO theorems are of
pcs, locals and the other words, each rewritten word by word, and
nothing is said of `W`. Plain
stores under a lock: a `*_tso.lean` beside the module applies
model/DRF.lean (`drf_tso`, or `drf_tso_foot` for a lock per object),
as vm/kva_tso.lean, memory_management/page_alloc/frame_tso.lean and
files/fdg_foot.lean do. Plain stores read remotely through RMWs (the
thread state word): model/Lag.lean (`lag_view`), with the windows by
`decide` and, where a window holds plain loads, the lock's words as
the stable set, as threads/thread_tso.lean and
scheduler/runqueue2_tso.lean do (and files/mem_tso.lean, the
degenerate case: stores, and no load at all). A plain load, inside a
window, of a word another CPU writes is neither, unless the reader
waits out the one value it can read stale (the wake list's link under
a pending state store, which reads PENDING until its pusher's store
lands, and the drainer spins on PENDING): model/Wait.lean
(`wait_view`), as scheduler/wakebatch_tso.lean does. The module gives
the sites, the stale value, the spin relation `Sp` with its closure
by cases on the spin's pcs (`Spin`), and a stable set that may grow
as the awaited stores are made; the view is then SC-reachable up to
`Sp`, so state the TSO theorems of what the spin does not move (a
chain's root, not a pc inside the spin). A store its readers wait
out can be made early in the SC state (`Tolerant`) where the storing
CPU must not lag behind it: concurrency/xcall_tso.lean's link, after
which the initiator reads a count that is not stable. Say what holds
while such a store is pending as `Late`, with "no reader has got past
this word" in it; it is the place for what the protocol's waiting
buys (there: the initiator cannot return with the link in its
buffer, `return_drained`). Where a load is stable on some paths
only, put the path in the window (`Win`: a local that is zero). A
stale read the protocol
does not wait out is still a port of its own. A program that switches
contexts with stores pending (the scheduler loop): model/Switch.lean
(`switch_view`), whose machine keeps the buffer with the CPU across a
switch and puts the switch's save in it, as scheduler/loop_tso3.lean
does. Beside model/Lag.lean's hypotheses the module gives the
contexts a windowed switch may resume (`CStab`: none another CPU
saves or prepares meanwhile) and where a switch resumes (`resume`),
both from its SC invariant; `no_stale_load` then says no context is
resumed while its save is in another CPU's buffer, and `pending_save`
lets the SC invariant speak of memory while a save is pending. A
per-CPU word indexed by a local (`me`) is stable only where the local
is the CPU's index: say where (`meB`), and check that nothing reads
it between a switch and its reload. If the
protocol needs a store visible before a later load elsewhere, put
`.fence` in the program and prove it against model/TSO.lean; the SC
proof is not evidence for it. List each new trusted primitive as an axiom line in
arch/x86_64/INVARIANTS.md.


Slow step theorems: the closer first, then the table
-----------------------------------------------------

A step theorem over a per-pc invariant is one case an instruction,
and the cases are tactics, so its build time is (instructions) x
(what the closer does at one). On 2026-11-14 a clean build spent 57%
of its module-seconds there (PLAN.md, X6). Two recipes took a third
of the whole build's seconds away; start a new step theorem with
both in hand. Before either, measure: `lean -Dprofiler=true
-Dprofiler.threshold=500 FILE` on one window (HACKING.md, "lean
prints nothing until the file is done", for how to run a window
alone) says whether the time is `simp`, the other tactics or the
kernel, and `trace_state` inside the closer shows what it is given.

A closer over a per-pc structure (model/Cut.lean).

The invariant's per-CPU part is a structure of N clauses, each `range of
the pc → fact` (recipe 5, `CpuOK`). The closers written first took the
old state's structure apart (`cases hk`), split the new state's
(`constructor`) and ran `simp only [hp, ...] at * <;> simp_all <;>
omega` on each of the N goals. Every goal then simplifies all N old
clauses, and unless the set has the numeral simprocs they are still
unreduced after it (`2 ≤ 5 ∧ 5 ≤ 5 → ...`, left for `simp_all` to decide
N times over): N squared simplifications a pc, four to eight seconds at
N = 57 whatever the instruction. The rule: reduce the old clauses once,
at the pc, before the split, and give each goal only itself.

    k_facts                       -- the old clauses, as hypotheses
    cut_clauses [$hp:ident, run, upd_apply, Store.set_def,
                 the role definitions, the constants] <;>
      simp_all <;> omega          -- the module's own last step

`cut_clauses` is one `simp only ... at *` with the pc's equation, the
module's lemmas, `Nat.reduceLeDiff`, `Nat.reduceEqDiff` and the
propositional units (a clause out of force becomes `True` and is
dropped, one in force its plain fact), then `constructor`, then the same
`simp only` on each goal alone with its antecedent introduced (a clause
out of force at the new pc is closed there). `cut_clauses2` introduces
two antecedents; `cut_simp` is the `simp only` for a closer with its own
shape (vm/space.lean's `sp_ok`: `try cut` on the goal, `intros`, then
`first | omega | assumption | ...`). The cases of the step theorem do
not change.

What it saved (seconds, each module alone on two threads on a four-core
cloud container, 2026-11-14; PLAN.md, X6, has the table with memory and
.olean sizes): scheduler/loop_w1..12, 801 to 146; vm/space_step_a..f,
969 to 88; vm/cow_step, 508 to 71; concurrency/turnstile2_step and
_step2, 511 to 45; turnstile_step, 137 to 17, and turnstile.lean with
its special steps, 85 to 23; scheduler/whole2_j and whole2_jf (the
second family's, deleted in X12g; their whole3 twins kept the cut), 183
to 70; page_alloc/frame, 104 to 26. An hour's work for the first five. A
variant that only adds the cut and keeps `(try intro hh) <;> simp only
... at *` after the split is half as good (loop_w9: 25 s against 14),
since each goal still visits every surviving clause.

Traps. `simp only [hp, ...] at *` rewrites `hp` itself to `True`: the
name stays and is useless, so the goal's pc must come from the new
record (it does, after `step_simp`), not from `hp`. A closer in a module
that must not be edited, or under much else (vm/space.lean's was, from
vm/space_step_tac.lean, until v7c2 edited the module), is replaced
from the step module by a new rule for the same syntax, `macro_rules |
`(tactic| sp_ok $hp:ident) => ...`: the later rule is tried first, so
every macro built on the closer takes it and no case is renamed. If two
imported modules define a macro of that name (`cpu_close` in
vm/cow_lem.lean and in page_alloc/share.lean) the pattern is ambiguous
and the rule is refused: name the kind, `macro_rules (kind :=
VM.Cow.tacticCpu_close_)`. And read the error list of a run that seems
no faster: the refused rule is one error among the old proof's success.

The same square in two other coats. A closer that searches: `all_goals
(first | (simp [...]; done) | (simp [...] <;> omega) | (have hf :=
hk.f1; simp [hp] at hf; simpa [...] using hf) | ... | skip)`, one
alternative a clause, tries the clauses in turn on every goal, two
`simp`s a try (three quarters of concurrency/lend_walk2_step.lean's
build). Read every clause at the pc once, before the split (`have hf_f
:= hk.f` for each, then one `simp [...] at hf_...`), close each goal by
`first | (simp [...] <;> first | omega | assumption) | assumption |
skip`, and clear the copies after, so that what is left to the case is
what was, in order. The closer then proves more (`omega` sees the old
clauses), and where a case went on to prove a clause the closer used to
leave, those lines are deleted: the compile names each ("No goals to be
solved"; nine cases of 259 there, 277 s to 80). And the hard cases: a
`simp only [J, hp, ...]` that opens a definition testing the pc,
followed by `repeat' split <;> simp_all`, splits on every undecided `92
= 92 ∨ ...`. Write `cut_simp [J, hp, ...]`, which decides them first
(concurrency/lend_walk2_count.lean: eleven such cases were nine tenths
of its build; 199 s to 20, the last third of that by taking its routine
cases to a table).

So profile before choosing. `lean -Dtrace.profiler=true
-Dtrace.profiler.threshold=2000 FILE` prints each slow tactic with its
text; total the seconds by the tactic's first line. In the loop's
windows every case cost alike; in lend_walk2_count 228 routine cases
cost fifteen seconds together and 31 special ones the rest.

A step theorem by table (model/Frame.lean).

Where a fact holds of most instructions for a reason in the program's
text (the instruction writes no word and no local the fact reads, and
goes only to pcs in the class it came from), do not evaluate the
instruction at each pc. Write the reason as a Bool of one instruction
and its pc, prove once that an instruction which passes keeps the fact,
and let the kernel run the check over the listing.
scheduler/whole3_dw.lean is the worked example (two facts of each of 249
instructions; of its twin before it, whole2_dw over 239, deleted in
X12g: 229 s as a `simp` an instruction, 4 s so, in a hundred lines,
and its .olean 79 MB where it was then 1.3); threads/life2_inv.lean
(`neutral2`), threads/life2_tok.lean and files/pipe2_lock.lean are the
earlier ones, over a whole invariant.

1. The classes. Each range the fact reads becomes an `abbrev` of the pc
alone, written so that the fact's own definition unfolds to it (`pvP p
:= p = 140 ∨ p = 141` for a role `c.l "nx" = b ∧ b ≠ 0 ∧ (c.pc = 140 ∨
c.pc = 141)`): the lemma then needs no rewriting, `exact` sees through
the definitions.
2. The check, `ok (p : Nat) (ins : Instr) : Bool`: `ins.plain` (no
switch, no context made), and for every `q` in `ins.nextPcs p`, for each
role, `decide (cls p → cls q ∧ ins.def? ≠ some "x")` for each local `x`
the role reads; for a word, `ins.keepsW "w"`. One `decide` a role,
joined by `&&`: one `decide` of the whole conjunction fails to find its
`Decidable` instance.
3. The lemma, once, at a symbolic pc: from `ok c.pc ins = true`, the
fact of `(execInstr g c v ins).2`. Its three inputs are in
model/Wait.lean: the new pc is in `ins.nextPcs c.pc` (`exec_pc_mem`),
the id is kept (`exec_id`), and so is every local the instruction does
not assign (`exec_keeps`). `step_cpu` turns the step's CPU into
`execInstr`'s, and `step_keepsW` is the whole argument for a word.
4. The table: `theorem tbl : allPcs progL N (fun p => decide (EX p)) ok
= true := by decide +kernel` under `set_option maxRecDepth 100000`, with
`EX` the pcs argued by name, and `allPcs_get` to use it at a pc. Before
proving it, `#eval` the pcs that fail (`(List.range N).filter fun p =>
!(...)`): they are the list of cases to write, and the old proof's
tactic for one pc usually still serves each (whole2_dw, whole3_dw's
twin before it: 2 of 239).

Which first. The cut costs an hour and needs nothing of the invariant;
do it wherever a closer has the square. The table needs the invariant's
dependence on the pc as data. For two facts about roles that was an
afternoon's hundred lines; for a per-CPU structure of fifty clauses it
is a second statement of every clause (its range and what it reads) and
a proof that the two agree, unless the invariant was written that way
from the start. So write a new invariant as threads/life2_inv.lean does:
the clauses read a CPU through a key (`key2`), the key reads the pc
through a record of classes (`pcc`), and "neutral" is then `pcc q = pcc
p` and no write to what the key reads, for free. The families whose
closers are already linear (the windows generated by files/fdg_regen.py
and scheduler/sleepq_regen.py, about a second a pc over three to four
hundred pcs; memory_management/boot_alloc_inv.lean) are where the
table is what is left to do.

The walk to the pc (syscall/dispatch.lean, 2026-11-15). A closer that
opens `prog_eq` at each pc has `simp` cross the whole listing and
then walk it to the pc, a rewrite an instruction: at a thousand
instructions that walk was a third of the module, and the kernel
checks it again. Cut the listing once a window instead: `def textN :
{ C : List Instr // (prog.drop lo).take 32 = C } := ⟨_, by simp only
[prog_eq, List.drop_succ_cons, ...]; rfl⟩` (the value is what `simp`
leaves, never written by hand), and read the instruction from it
(`window_get`), so the closer's walk is thirty-two long. Keep the
text a definition of its own: as a hypothesis of the window it is
copied into every auxiliary lemma `omega` makes. And where most pcs
lead only to pcs no clause holds at (the dispatcher: 568 of 1023),
say so by a Bool of the clauses' ranges (`quiet`, written by the
module's script from the invariant's text and proved to be those
ranges) and close those steps by `decide` on the window's text
(`step_quiet`), the old invariant unopened. 235 s to 110 in the
same `make`, statements as they were.

The clauses carried (model/Clause.lean).

Where the closer is linear already and the invariant is large (the
first descriptor table's: 140 clauses, three lists of what a CPU
holds, the stakes), a pc still costs seconds, and for no one reason: every pc takes every old
clause apart and proves every new one, though a dozen or two are in
force at a pc and one to five change (PLAN.md, X7's diagnosis: 2.3 s a
pc, of which the split of the new record 0.85, the opening of the old
0.6, the shared-word clauses 0.35, the held lists 0.3). A table of the
neutral instructions takes only the pcs where nothing changes, a third
of fd's. The same data serves every pc:

1. The invariant as data, generated. A script reads the roles, the
clauses and the held lists out of the module's own text (model/
clause_gen.py is the reader; files/fdg_regen.py a user) and
writes a `*_data.lean`: each role a formula (`Fm`: pc tests, tests of
locals, `and`, `or`), each clause a `Cl` (its range as a formula, the
locals and the shared words its fact reads, the fact, and the proof
that the fact reads no more), each held list its entries (`HE`). Lean
proves each is the definition it was read from, by `rfl` where it can
(`hCp_fm`, `L_me_at`, `heldF_flat`) and by one term a structure
(`LocOK.all`, `LocOK.of_all`), so the script is trusted for nothing: a
clause misread does not compile. An invariant can be read this way if
its clauses are `range → fact` with the pc in the range only, its roles
positive formulas, its lists `if role then [x] else []` appended; the
ones written since the first descriptor table are.
2. The check, by the kernel. `carryOK p q x w ex 0 locCl`: every clause
but those in `ex` is out of force at `q`, or was in force at `p` with
no local (`x`) or word (`w`) it reads written. `keepOK` is the same of
a held list's entries, `Fm.imp` of a role. Each is a Bool of numerals,
`by decide +kernel`, a few milliseconds.
3. One lemma (`AllCl.carry`; the module's `LocOK.carry`): the clauses
that pass are carried, and the excepted ones are the goals. For a held
list, `flat_split` and `hrest_keep`: a count in the list is the
excepted entries' and the others', and the others' is what it was, so
a step that drops one reference opens one entry and leaves the list
folded.
4. The window, generated. The script knows what the kernel will say (it
computes `may`, `must` and `imp` itself), so at each pc it writes the
`have`s of the old clauses in force there, by name; the checks, with
the excepted clauses listed by index; and the macro of the
instruction's kind, unchanged. The macros' closers (`loc_close`,
`glob_close`, `held_f`) look for the check by name (`hLC`, `hGC`,
`hHF`) and fall back on the old proof where there is none, so a pc the
method cannot reach keeps the proof it had. An instruction that
changes nothing and writes no word is one line, `exact neutral_pc h hp
(by decide +kernel)`.

What it gave (each module alone, two threads, a four-core cloud
container, 2026-11-14; PLAN.md, X7, has the table): the first
descriptor table's windows (fd_w1..9, deleted since), 1228 s to 315
and 4.9 GB resident to 1.2, the .olean 120 MB to 14;
files/vnode_w1..5 and files/fscontext_w1..2 by the same reader in an
hour each, 267 s to 89 and 98 to 50. The gain grows with the invariant:
fd's 140 clauses four times, the vnode's 52 three, fscontext's 57 two.

Traps met.
- A lemma offered to a goal of another shape. `refine heldF_cnt hHF0
  ...` in a `first` took ten seconds to fail on a goal that was not an
  equation of two counts, though `hHF0` was not even in scope: the
  elaborator unifies the lemma's statement with the goal before it
  looks at the arguments, and `count x (heldF c') + d = ...` against
  `count x (heldF c') = ...` unfolds `heldF` and `List.count` looking
  for a match. Look the hypothesis up first (`have hk0 := hHF0;
  refine ...`), and let the generator give `hHF0` only at the pcs
  whose goal has that shape.
- A check offered to the wrong step. A closer that tries a branch's
  two targets (`hLC`, `hLC2`) unifies `carryOK 36 37 ...` with
  `carryOK 36 39 ...`; the numerals differ at once, but two checks
  that differ in a list (`[12]` against `[]`) are compared by
  unfolding, and the elaborator then runs the check the kernel was
  meant to run, for minutes. The checks are `@[irreducible]` (the
  kernel does not care), and the lemmas take the check as their first
  argument, so that it fixes `p` and `q` before `rfl` is asked whether
  the new pc is `q`.
- A fallback hides a miss. With the old closer as the last
  alternative a wrong check costs nothing but time, and says nothing.
  Time each window against its neighbours, and trace the slow pc
  (`-Dtrace.profiler=true`): the alternative that was tried and
  failed is in the trace with its seconds.
- The kernel keeps what it has evaluated until the declaration is
  done: one `decide +kernel` of the check over all 806 pcs passed 6
  GB; a `decide` a pc is 45 ms and nothing is held. And a proof that
  is all `decide +kernel` is checked on one thread: the windows of a
  module no longer run side by side, which the seconds above include.
- `count a (heldF c') = count a (heldF c) + n - m` loses that `m ≤
  count`, and `omega` then cannot close the step's equation. State the
  count as a sum both ways (`hrest + hsum`, the same `hrest`), never
  as a difference.
- A sum the kernel unfolds nests to the right: `hsum` of three
  excepted entries is `a + (b + c)`, and `rfl` against `a + b + c`
  fails.
- A clause whose fact reads the pc (`range → c.pc ≠ 210 → fact`)
  cannot be given a frame proof; the reader folds a second pc test
  into the range, and the frame proof failing is how one finds out.
- An attribute cannot be used in the file that declares it, and a
  `register_simp_attr` would have made model/ import Lean; the
  generated module instead ends in a macro that names its own lemmas
  (`loc_open`: 109 names in one `simp only`, which is within what a
  macro can quote).

One CPU and an assertion at each pc (memory_management/
boot_alloc_inv.lean, `I pc l g`, 77 clauses; PLAN.md, X8b). The
lemma fits as stated: the CPU is `⟨pc, 0, l⟩`, and `I.carry` is
`AllCl.carry` between `I.all` and `I.of_all`, in the module itself.
Where every range is a test of the pc alone, model/clause_gen.py is
more than is needed: memory_management/boot_alloc_regen.py (300
lines) splits each field at its first `→`, writes each clause as a
`Cl` with an `ob_` lemma by `rfl`, and at each pc `have`s the
clauses in force by `decide` (only where the step excepts one), runs
the instruction as before and proves the excepted clauses one goal
at a time with the old closer's alternatives; the hand proofs are
kept in the script by (pc, branch side, clause). 115 of the 227
steps except nothing, 100 one, 12 two to four. 210 s to 33, 5.4 GB
to 1.2, the .olean 62 MB to 15. Cut before choosing: one window of
the old proof with `pull` alone, then without `closer`, put two
thirds of a pc in the two (0.23 s each), the rest in the run.
`hp ▸ h` fails to compute its motive at pc 0, where the numeral is
also the CPU's `Fin 1` index; `rw [hp] at h` does not.

Part of an invariant carried (scheduler/sleepq_data.lean; PLAN.md,
X8c). Beside LocOK and GlobOK the sleep queue has HoldOK over a
witness and the views' equation; those are proved as before and
only the two structures are data, which still halved the windows.
Three things outside the reader's fragment were brought in by the
generator, model/clause_gen.py untouched: a field that reads the pc
through a function (`lk1 c`: `lo` inside 163..281, `i` outside) is
two clauses, its range conjoined with the function's range and with
its negation, a pc test the reader takes, and three lemmas a field
(`GlobOK.tk1_lo`, `_i`, `_of`) give it back; a conjunction of two
clauses whose facts read the pc (`sqiZ`) is two clauses; and an
operator the tokenizer lacks (`%`) is added from the script, by
replacing `TOK` and `P.tmul` in the imported module. Two traps. The
checks must be theorems of their own ahead of the windows
(`ckL_p_q`, `ckG_p_q`), the windows citing them: a `decide +kernel`
inside a window adds a lemma to the environment and waits for the
window before it, so the module ran on one thread (w3: 48 s so, 108
s with the checks inline, of which "blocked" 110 in the profile; a
first try that is slower is this before anything else). And a step
module written by a script (scheduler/sleepq_mkstep.py) can have
drifted from its script by hand edits: run it first and diff.


A hand-written structure, its table and its cases (concurrency/
lendlock_inv.lean, lendlock_regen.py, lendlock_step.lean; PLAN.md,
G8a). A new invariant written as recipe 5's structure, every clause
`range of the pc → fact` or a fact alone, needs no reader of
model/clause_gen.py's size: a hundred lines of script split each
field at its first `→`, take the locals and words the fact names by
two regular expressions, and write the `Cl`s, the `ob_` lemmas, `all`
and `of_all`. The roles the global clauses read (who holds which
chain) are one `Fm` by hand, with `rfl` tying it to the definition.
Then one Bool of an instruction and its pc (`okN`: it writes none of
the words the invariant reads, and each step it can make passes
`carryOK` with nothing excepted and gains its CPU no role), one
lemma (`neutral_step`) and one `decide +kernel` over the listing
(`tbl`): 299 of 351 instructions. The other 52 are a case each, a
dozen lines at most: the script writes the check of each such step
with the excepted clauses listed by name in its docstring, which is
the list of what the case must prove, and `Inv.wr` takes the check
and leaves those as the goal. 27 clauses, 351 instructions, 1370
lines of which 270 are the chain lock's four lemmas; 14 s to build.
A clause added afterwards (`flagOuter`, a sixth word read) cost two
new cases, one argument more to the frame lemma and nothing else.
The same script hands the clauses to the simulator
(`lendlock_sim.py inv`), each fact a Python lambda beside the Lean
one, so a clause is run before it is proved and the two readings
are of one text. Traps. A clause with no range is `True → fact` in
its `ob_` lemma: the case's `fun` takes one binder more. A role
written as an `abbrev` of the pc must be named in the `simp` that
decides it at a numeral. `if_pos` and `ite_cond_eq_true` are
deprecated names: `simp only [eq_true h, ↓reduceIte]`. `simp only
[h]` with `h : ¬ (a ∧ b)` rewrites nothing under an `if` (the
hypothesis is taken apart first): give it `eq_false h`. A branch on
`<` leaves `decide (..) = true`, which `simpa` does not open here:
`of_decide_eq_true`. `step_simp` over 351 instructions needs
`maxRecDepth 100000` (the walk to the pc); at fifty cases that is
the whole module's time and not worth a window.

A layer on such a structure (concurrency/lendlock_cover.lean and
the four modules beside it; PLAN.md, G8f). What the layers after
the first taught. (1) The closer by position. `refine ⟨?_, ...⟩`
gives the goals in the order of the fields, so each goal is offered
its own clause and nothing else: `first | (focus (intro hq; dsimp
only at hq; omega)) | (focus (intro hq; have hf := (h.cpu k).X (by
dsimp only at hq; omega); simpa [upd_apply] using hf)) |
rotate_left`, once a field. A goal neither out of force nor carried
goes to the back, and after the last field the goals left are the
clauses the step brings into force, in order. Twenty clauses and
sixty cases build in twenty seconds so; the search by alternatives
tries every clause on every goal. A tactic block inside `(focus
(...))` starts on a new line, its tactics in one column, or the
parser stops at the second ("expected ')'"). (2) Its first
alternative proves more than "out of force": `omega` closes a
clause whose fact is arithmetic over what is in context, so a case
that goes on to prove that clause fails with "No goals"; delete the
line. (3) A range as a Bool is `a || b || c`, which associates to
the left, and the clause's range is `a ∨ b ∨ c`, to the right:
`simpa using` between the two fails on three disjuncts or more.
Go through `omega` both ways (`by simp only [rX, Bool.or_eq_true,
rg_iff, beq_iff_eq]; omega`). (4) The modules of one listing share
a namespace, and a case named for its pc (`v_62`), a check (`eOK`)
or a macro of two letters is taken sooner or later: the compile
says "already declared" far from the cause. Prefix with the layer.
(5) A hand-compiled module for iterating while a long build holds
lake's lock: `LEAN_PATH=$(lake env printenv LEAN_PATH) lean -o
.lake/build/lib/lean/DIR/M.olean DIR/M.lean` (an .olean in a tree
of its own is not found: the first path entry that has the
directory wins). Delete those .olean files before the gate's
`make`, which builds them again with their traces. (6) `git pull`
under a running `make` leaves it building half of each tree: stop
it, pull, start again. (7) An excuse in a checked statement (a
window, "a releaser is clearing") survives every mutant that
widens it; mutate it by narrowing, and say which widenings are not
evidence. (8) Two layers of one listing may not import together:
until 2026-11-16 lendlock_move.lean (through turnstile2_fifo.lean)
and lendlock_whole.lean (through turnstile2_tso.lean) each brought a
`Concurrency.Turnstile2.lts_keep`, and the compile of a module that
imports both stops at its import line ("environment already
contains"), at the first such name only: there were four
(`lts_keep`, `step_g_frame`, `Seen`, `tblW`; PLAN.md, G8m, renamed
the fifo side's). concurrency/lendlock_all.lean imports every layer
and is in the build, so the next clash stops there. Try the imports
in a three-line file before planning a proof on two sides. (9) A
macro's name is a keyword from its declaration on: a hypothesis of
that name later in the file no longer parses, and a script that
renames a macro renames the binder with it. Give macros a prefix no
binder has (`hq_`). (10) A ranking on such a listing
(concurrency/lendlock_rank.lean; PLAN.md, G8m): make the own rank a
table by pc plus terms each chosen by a code of the pc, so that one
Bool an instruction says "the table falls and every term is gone or
as it was" and the kernel takes most of the listing; let the
simulator compute the table (the longest way out, each loop cut at
one credited edge) and refuse another. A `decide +kernel` that
"failed to reduce" on such a table usually means the Bool is false
at some pc: `#eval` the failing pcs. After `split` on a branch the
hypothesis may be `decide (a < b) = true`, which `simp at` does not
always move: `of_decide_eq_true`.

A family's layer carried to such a listing by its text (concurrency/
lendlock_warr.lean and the four modules beside it; PLAN.md, G8h).
Where the family's invariant is of states and its frame lemmas take
a state, a CPU record and a store (lend_walk2_warr.lean: four hundred
lines that name pcs in their definitions only), do not restate them:
copy the lemmas by a script that maps each pc as a whole number
(`\b94\b` to `119`), rewrite the definitions by hand, and say the
pc map once in the header. They compiled as copied. The cases are
then the family's cases with its clauses' names exchanged for the
listing's layers', and a generator of a hundred lines (the frame
call, the closers and the per-CPU facts one token each) keeps thirty
of them alike. Run the clauses on the simulator at the new pcs
first; what the listing has and the family has not shows there (a
return inside the move, 192, that the walk's own test excludes; two
jumps no run reaches inside a class's range, 167 and 58, which go
into the class so that the table passes them). Four traps. (1) Two
modules of the tree could not be imported together: turnstile2_fifo.
lean and turnstile2_tso.lean each declared `Concurrency.Turnstile2.
lts_keep` ("environment already contains"), so nothing imported
lendlock_move, _fifo, _place, _wake or _trace beside lendlock_tso,
_level, _none, _busy or _whole, and a layer wanted from the other
side was proved again (lendlock_epoch.lean's `WMoveUp`). Mended
2026-11-16 (G8m: the fifo side's names renamed; lendlock_all.lean
keeps it so). (2) A macro is a name of the whole
build, not of a namespace: a module that imports a family's step
module has its tactics (`x_on`, `lent_c`), and a two-letter macro
(`ek`) was another module's with an argument; the symptom is a parse
error at the next line ("unexpected token '_'; expected command")
and the other macro's error at the call. Prefix a layer's macros,
and copy a small lemma sooner than import a module for it. (3) In a
`first` alternative, `have h := f (by simp [hp])` whose `simp` leaves
`False` does not fail: goals left at the end of a nested `by` are
logged and admitted, not thrown, the alternative counts as taken and
the build fails far from the cause. End such a block with `done`, or
close it with `omega`; both throw. (4) A parameter of the family
that its program fixed by a map (the enrolment count, `Fresh`,
`Live`) is a clause of the state where the listing has the
instruction itself: ask of the parameters only what holds across
that instruction too (the hop's condition of threads other than the
one stepping through its count; liveness only of a walker past its
read), and the count's step is a case like any other.

A program's part seen as a run of a proved program (concurrency/
lendlock_view.lean, lendlock_view_step.lean; PLAN.md, G8b). Where a
large listing contains a proved program's bodies renamed, and what
kept its invariant from being a map of pcs is one CPU playing two
of that program's roles at once, do not state the invariant again:
relate each state to a reachable state of the proved program with
more agents (there two to a CPU), and every theorem of that family
is had by reading it across the relation. The relation is data: a
pc map an agent, and which locals an agent has of its CPU at which
pcs (`trA`, `trM`), under a renaming. Three Bools of an instruction
and its pc, a lemma each, a `decide +kernel` each over the listing:
no step of the proved program (`sOK`); the agent's instruction at
the mapped pc is this one renamed, targets mapped (`aTab`: the
check computes the renaming and compares it with the other
listing's instruction, so nothing is written twice); the same of
the second agent. 298 of 351 there. The rest are cases, and each
kind is small because the agents' side is a lemma of the proved
program alone (`t2_enter`, `t2_bail`: `stepsK` run by one `simp`),
and the relation after a case is `CpuRel.stepA` with a Bool for
what is carried and a goal only for a local newly related. Run it
first on executions (concurrency/lendlock_view_sim.py: both
programs side by side, the plan by hand; an afternoon's proof was
preceded by ten minutes there that found three joins where an
agent's steps had to be taken a step earlier). What it costs: the
proved program's test must be able to make the moves (its sizes
were widened: locks, chains, threads; no proof read them but two
choices' bounds), a memory that differs is a named relation of its
own (`mask`: a thread state only one test writes), and a place
where the two programs read and decide in different orders needs a
fact kept beside the relation (`OnK`). Traps. A conclusion that is
a conjunction ending in equations of a record's fields loses its
last conjuncts to `simp` (`a.id = a.id` becomes `True` and is
dropped), and the anonymous constructor then has too many parts:
make the conclusion a structure (`ExecRel`). `rw` under an `if`
whose condition mentions the rewritten term fails on the motive
(the `Decidable` instance): `simp only`. `(by decide)` as an
argument whose type holds a metavariable the same application
fixes later ("must not contain free variables"): give the implicit
argument, or use a tactic on the hypothesis (`by simp [..] at hh`).
`split` did not find the ifs of a seventeen-deep chain under a
disjunction: a `decide +kernel` below the listing's length and a
`rw` chain above it. A patch script that searches for a line by a
substring finds the first: anchor on the newline.

A check the kernel runs, without the walk (model/Trie.lean).

A check of a program's text by `decide +kernel` in chunks (`simOK`
against a specification, a footprint's discipline: files/fdg_ctab.lean,
fdg_tso.lean) is written by index: `(List.range' lo n).all fun p =>
match progCL[p]? with ...`, with a table read inside it at `p`, `p + 1`
and a branch's target (`phiTable.getD p`). The kernel reaches the
element at `p` by `p` steps down the list, some dozens of reductions
each, so the check is quadratic: at pc 0 an instruction of the first
descriptor table's check (fd_inv, deleted since) costs 40 ms, at pc
2400 it costs 280, and its x86-TSO check's (fd_tso) is all walk
(time one chunk low and one high before believing a per-pc figure).
Two changes, the definitions and the statements left as they are:

- Run the chunk down the list. `all_range'_seq` turns `(List.range' lo
  n).all g` into `seqAll f lo ((L.drop lo).take n)`: one walk a chunk,
  then an instruction a step. The module proves it once for its check
  (`all_simAt`, `all_chkAt`: two `simp only` with the check's
  definition).
- Read the table from a trie. `Tr` is a binary trie indexed by the
  bits; `Tr.holds t 0 L` is one linear check that it has the list's
  elements, and `Tr.idx_eq` then gives every index. The module states
  that its map is the map with the trie in the table's place (`rmap_eq
  : rmap = rmapF`) and rewrites with it before the kernel evaluates
  (`simp only [rmap_eq]`, after `simp only` has opened the definitions
  that mention `rmap`; a definition applied to nothing, `seqAll
  insCheck`, does not open: write `fun p ins => insCheck p ins`).

fd_inv: 401 s and 5.3 GB resident to under a minute and under 1 GB;
fd_tso: 367 s and 5.0 GB likewise. The chunks' memory went
with the walk: what the kernel held was the listing's tails.

Two more walks of the same kind (PLAN.md, X14). `matchOK` reads the
abstract program at the mapped pc, `Pa[m.φ p]?`: a walk down the
other listing at every instruction that does not stutter (1477
steps at most in the first descriptor table's calls_fd_inv_tab.lean,
two thirds of its chunks). Copy `matchOK` with the lookup a function
(`matchG`), prove the two equal for a lookup that is `Pa[i]?`
(`matchOK_eq`: `unfold`, `rw`, `rfl`; `simp only` leaves two matchers unequal), and give it a
`Tr Instr`, printed from the listing's lines (one instruction a line,
so a script can lay them out as `Tr.ofList` does; break lines only
outside string literals). And a map already cut in rows
(`phiC.getD (p / 100) []`) is still two walks: one trie, checked a
row at a time at the row's offset (`Tr.holds t (100 * r) row`), and
`Tr.holds_get` gives it back at a pc.


Working in parallel
-------------------

The open work is in rows that can go side by side (PLAN.md, Status,
"In flight"; the plan board). One cloud session takes one row.

The environment. Sessions for this repository run in the cloud
environment `unix`, whose setup script installs what the section
above lists: Lean at the pinned version, QEMU 9.2.4 built from source
(apt's 8.2 has no x2APIC under TCG and the kernel panics on it), the
reference Linux image and musl. No step of it is fatal, so check
before relying on it: `~/.elan/bin/lean --version`,
`qemu-system-x86_64 --version` (9.x), `clang`, `ld.lld`,
`~/src/linux-images/alpine-3.21/vmlinuz-virt`,
`~/src/musl-src/prefix/lib/libc.a`; install what is missing as
above. Nothing is built in a fresh container: start one full `make`
in the background early (about an hour: it proves everything)
and meanwhile iterate with `lake build <module>`, which builds only
what the module imports. A background command is stopped at its time
limit, thirty minutes unless it is given more (2026-11-16: a first
`make` stopped two thirds of the way): give it two hours. What it
built is kept, so a second `make` goes on from there.

Landing.
- Develop on `main` and push to `origin/main`: the owner's standing
  instruction for this repository, over any default about feature
  branches. Push each whole proof as it lands, not half-proved work.
  No pull requests. Work that has passed the gate is committed and
  pushed without waiting for a further word (the owner, 2026-11-24:
  "Pushing gated work to main is ok"; the Linear project's rules
  had said to push only on his word, and say this now).
- Before every push, `git pull --rebase origin main`, and the gate
  again if the rebase brought changes under your modules.
- A session's checkout can be a shallow clone some commits behind:
  `git status` then says "ahead 50, behind 50" of origin/main with a
  clean tree, and the files a brief names are missing. Nothing has
  diverged: `git fetch --unshallow origin main`, see that HEAD is an
  ancestor (`git merge-base --is-ancestor HEAD origin/main`), and
  fast-forward. Do it before the first `make`: renaming or adding
  modules under a running `make` fails that run (lake has read the
  roots), and the hour is spent again.
- The gate: `make` with no warning and every "X.c matches X.lean"
  line; `test/boot/run.sh build/kernel.bin` ending in PASS, run
  alone; and, where emitted or trusted C changed,
  `test/diff/run.sh build/kernel.bin` ending in PASS.

Staying out of each other's way.
- Stay in your row's files, and put new theorems in new modules
  beside the slow ones.
- Do not edit `scheduler/loop.lean`, `concurrency/adaptive.lean`,
  `vm/tlb.lean`, `vm/space.lean`, `model/Lang.lean` or
  `model/Sem.lean`. An edit there, even to a comment, costs every
  session a rebuild of twenty minutes or more (adaptive.lean's
  docstring, 2026-11-11: twenty-two). If a row truly needs one, it
  stops and says so.
- Files everyone appends to (`lakefile.toml`, the root `Makefile`,
  `PLAN.md`, `README.md`, this file): the smallest edit in the
  natural place, and on a rebase conflict keep both sides. In
  `PLAN.md` a row touches its clause of "In flight" and its own item
  of the proof backlog.
- A row that is done, or blocked on a decision that is the owner's,
  says so plainly in its last message: what landed, what is proved
  and what is not, what comes next.

What the first two waves taught (2026-11-11).
- A brief can be wrong about the code or state a theorem that is
  false (the region allocator's count was: equal to the free list's
  sum only on the runs the C can make). The code, PLAN.md and a
  simulator are the authority. Try the statement on executions before
  proving it (the traps, below); if they refute it, prove the
  strongest true statement that serves the row's purpose, say what
  changed and why in the module's docstring and in PLAN.md, and go
  on.
- Stop and ask for three things only: a decision PLAN.md marks as the
  owner's or that changes what the system guarantees; an edit to one
  of the modules listed above; a new trusted line about hardware.
  Ask with the options and a recommendation, and carry on with
  whatever does not hang on the answer. A question the reference
  kernel, an existing decision or a simulator can answer is not asked.
- The gate is run whole once, on the tree the work was done on, its
  steps chained with `&&` and no status read through a pipe
  (`set -o pipefail`). After the rebase that precedes the push, run
  again only what the incoming commits can have changed, or nobody
  ever pushes: with a dozen sessions landing, a full `make` after
  every rebase re-proves the others' modules and is overtaken before
  it ends (2026-11-11: five sessions held finished work for an hour).
  So, after a rebase without conflicts:
  1. `lake build` of the modules you added or changed, by name. Lake
     rebuilds only what they import; this is the check that the
     incoming Lean did not break yours.
  2. If your commits change no C, assembly, header or linker script
     (emitted C included), push. The kernel's C is then what the
     incoming commits' own gates tested.
  3. If yours change C and the incoming commits change none, push:
     the C is what your gate tested.
  4. Only if both change C: `make NOCHECK=1` (the generated C
     compiled as it is checked in, no proof run again: seconds), the
     boot test and the differential test on the rebased tree, then
     push. NOCHECK is for this step alone; the gate itself is the
     plain `make`. (2026-11-12: with C landing every twenty minutes,
     a full `make` at this step was overtaken five times running.)
  The coordinating session runs the whole gate on main after every
  landing and says within the hour if main is red; whoever broke it
  mends it forward at once, ahead of other work.
- A file list in a brief is there to keep sessions apart, not to
  bound the row. A row that needs a file outside its list makes the
  smallest edit, of added lines where it can, and says so; a struct
  with fields at offsets that assembly or emitted C reads
  (`struct thread`, `struct proc`, the CCB) gains fields only where
  no offset moves.
- Containers are ephemeral, and "whole proofs" does not mean nothing
  until the headline. A module whose every statement is proved (a
  lock's invariant, a list's store lemmas, a program with its
  `prog_eq` and simulator) is a whole proof of what it states: push
  it at each such checkpoint, in the lakefile so every build checks
  it, with PLAN.md saying what is owed and the trusted C still the
  trusted C. What may not land is a `sorry`, a statement left open,
  or a document claiming more than is proved.
- No `sorry` and no new axiom lands. `#print axioms` of a headline
  theorem shows `propext` and `Quot.sound`, and `Classical.choice`
  only where the module already had it.


C conventions
-------------

- No semantic integers. A value that names a thing is a pointer to
  it: `struct thread *`, `struct ccb *`, `struct turnstile *`,
  `struct adaptive *`, never a `uint64_t` index into the thing's
  table. Indices survive only where arithmetic is the point (a queue
  number, the steal rotation, a chain hash) and are converted at the
  boundary (`ccb_index`, `ccb_at`; `thread_tid` for messages). The
  model keeps ids because its memory is arrays of `Nat`; the printer
  spells them as pointers (`Ctx.localType`, `wordType`, `indexType`),
  so a proof never sees the difference and the C compiler checks what
  the proof cannot: that a thread is not a CPU is not a count. There
  is no thread table: records come from the thread cache
  (threads/thread_alloc.c) and a CPU's idle thread lives in its CCB;
  the NTHREADS of a test program bounds the program, not the kernel.
- Creation never blocks. thread_create is called from idle at
  bring-up, so thread_alloc takes core locks only and refills the
  cache from the slab (an adaptive lock) only when its caller is a
  thread with preemption and interrupts on (`may_block`). A thread
  context that needs an adaptive lock from idle is a bug: idle
  would block, which the loop proof's `idle_honest` forbids.

Traps already fallen into
-------------------------

Lean
- A macro that mentions the theorem's own hypotheses (`k`, `h`, ...)
  must be defined under `set_option hygiene false in`, or Lean renames
  them to `k✝` and the macro fails with "unknown identifier".
- In macro bodies, an identifier spliced into a simp list must be
  written `$x:ident`; a bare `$x` is a type error.
- A macro argument of category `term` must come last: the term parser
  is greedy and swallows the following identifiers.
- Write post-states and lemma statements as `{ s with ... }`, never as
  a full `{ g := _, cpu := _ }` literal: a field added to `Sys` (as
  `ctx` was) breaks every full literal and none of the `with` forms.
- Imports go before the module docstring.
- Inside `theorem Reach.inv`, `step` resolves to the constructor
  `Reach.step`; the constructor is `next` and the function is written
  `Model.step` where ambiguous.
- A record literal spanning lines inside a tactic block must have its
  continuation fields aligned with the first field, else "expected
  '}'". Single lines are safer; `{ s with ... }` keeps literals short.
- `omega` does not use implication hypotheses. Instantiate them first
  (`have := h hh`) and give omega plain facts.
- `simp` cannot see that `"cur" ≠ "t"`; each module declares the
  string inequalities it needs as `@[simp] theorem x_y : ("x" = "y") = False := by decide`.
- With `set_option warningAsError true`, the unused-simp-argument
  linter is fatal; modules that use broad simp sets set
  `linter.unusedSimpArgs false`.
- `simp` can leave `a = a` open when the two sides carry different
  `Decidable` instances inside an `if`; `<;> rfl` after it closes it.
- Projections of a record literal (`{ g := g', ... }.g`) block `rw`;
  use `simp only [...]`.
- `Classical.choice` appears in the axiom list whenever `by_cases` is
  used; it is one of the three standard axioms and is fine.
- It also appears where nothing asks for it: `simp` proves `a == a`
  on `Nat` by `BEq.rfl`, and instance search finds its `ReflBEq Nat`
  through `Nat.instTransOrd`, which rests on `Classical.choice`.
  A module whose theorems are to stay on `propext` and `Quot.sound`
  (model/Call.lean, whose composition theorem every client's carry
  uses, and its guards say so) gives the instance by computation:
  `local instance (priority := high) : ReflBEq Nat :=
  ⟨decide_eq_true rfl⟩`. To find such a source, collect the
  constants a proof uses whose own axioms include it.
- `subst hck` with `hck : c = k` eliminates `k`, not `c`; name the
  survivor `c` afterwards.
- A linked structure is stated with an explicit list witness
  (`∃ L, Chain R head L`) and an inductive `Chain`; preservation
  constructs the new witness. `Chain.congr_on` carries a chain across
  a step that changes the successor relation only off its nodes, and
  `Chain.unique` (successor is a function) lets the exported theorems
  speak about any chain the reader names. See scheduler/wakelist.lean.
- `#eval (prog.zipIdx.map fun (ins, i) => s!"{i}: {repr ins}")` prints
  the numbered flat form to copy into `prog_eq`.
- After `subst hck` (with `hck : c = k`), every hypothesis that
  mentioned `k` is reverted and reintroduced, after the hypotheses
  that did not; a later binder with the same name (`fun c hc =>`
  under an outer `hc`) ends up shadowed. Give outer hypotheses
  distinct names (`hchain`, `hsucc`).
- A per-CPU invariant with many clauses (`CpuOK` in runqueue2.lean)
  is a conjunction, so `simp [CpuOK, hp]` evaluates it at a known pc,
  plus one accessor theorem per clause, generated from the same
  list, so lemmas can name a clause instead of counting `.2`s.
- A bound on a lock section is a ranking function over its pcs that
  every step inside the section decreases (`rank`, `rank_dec`), lifted
  to runs of one CPU by induction (`section_bounded`). The scan loop's
  rank counts the levels not yet visited, times the loop's length.
- A local that exists only for the proof (`lvl`) is listed in the
  `Fn`'s `ghost` so the C declares it unused; otherwise -Werror
  rejects the generated file.
- `#eval IO.println (progEqSource prog)` prints the whole `prog_eq`
  theorem for a long program (loop.lean's has 87 instructions).
- A docstring before `set_option ... in theorem` is a parse error
  that drops the option silently and reports at the docstring's end;
  put the `set_option` line first.
- `simp [...] at h; omega` fails with "no goals" when simp already
  closed the goal from `h`; write `simp [...] at h <;> omega`.
- `by_contra` is Mathlib; core has `Classical.byContradiction`.
- `have e : run _ = run (s.cpu k)` cannot infer the placeholder;
  spell the new record out or prove the fact about the old one and
  `simpa [run, hp, upd_apply] using it`.
- A step that changes one thread's state and one CPU (loop.lean's
  `Inv.change`) is one lemma with a hole per invariant clause; the
  "nothing else changed" case is its corollary (`Inv.local`), and the
  specials (CAS success, publish, switch) are `refine Inv.change ...
  ?_ ...` with each hole a few lines. `CpuOK.congr` (generated, one
  line per field) carries another CPU's clauses across a step that
  does not touch what they read.
- Debugging a per-pc theorem with dozens of cases: give every bullet
  `first | closer hp | skip`, run once, map the "unsolved goals"
  errors to pcs with a script, fix those, then remove the `skip`.
  Each run of loop.lean's step theorem is about seven minutes.
- Contexts: a saved continuation is `prepared` (at ENTRY, with the
  ghost locals that identify its thread); the switch lemma needs
  every local the resumed code reads to be in that predicate, so a
  clause the loop top relies on (`dosw` in {0,1}) is in `prepared`
  too, or the switch cannot re-establish it.
- No Mathlib: `interval_cases`, `by_contra`, `if_neg` are not there.
  A pc split is `have : pc = 0 ∨ ... ∨ pc = 10 := by omega` then
  `rcases`; `if` under a known condition is `simp only [h, ite_false]`.
- A `cases hs with | thread i hr hi` alternative names only the
  constructor's non-index arguments; an index already in scope (the
  `m` of `Step m m'`) is not rebound.
- The `call` text may name a C function whose effect on the modelled
  state is the body's and whose other effects are on state the module
  does not model (wakelist.lean's drain calls sched_enqueue_home for
  its RUNNABLE store; loop.lean's three calls to sched_pick,
  sched_enqueue_home and wakelist_drain have the phase 1 abstractions
  as bodies). Say so in the docstring, and name the proof that covers
  the rest (runqueue2.lean, wakelist.lean). The honest end state is a
  contract the real body is proved to meet and a simulation theorem
  that links the two (PLAN.md item 7b; the loop's three calls have
  it, scheduler/whole3_r.lean).
- A `call` body's locals are the callee's and are not declared in the
  caller's C; a result the caller reads (`next = sched_pick(q)`) must
  also be assigned by the caller's own text, or listed in the `Fn`'s
  `extraLocals`. A local read after a `switch` must be set again after
  it: the thread resumes on whatever CPU picked it, so `me` is reloaded
  in `finish`, and the store that ends schedule is inside `finish` for
  that reason.
- `cases hk` on a structure hypothesis leaves the fields inaccessible
  (daggered): `simp_all` and `omega` still use them, but a tactic that
  names one (`found (by omega)`) fails with an unknown identifier.
  Bind what a closer needs by name first (`have k_found := hk.found`)
  and `cases` afterwards.
- An alternative in `first | ... ` that errors is skipped silently, so a
  closer whose hand-written alternative is wrong falls through to the
  generic one and the error you see is the generic one's. To find out,
  run the alternative alone on the failing pc.
- A branch condition compiles to `decide (a.eval c < b.eval c)`;
  once `Expr.eval` is unfolded inside it the `Decidable` instance no
  longer matches the proposition at reducible transparency, and
  `decide_eq_true_eq`, `split` and `rw` all fail on it ("not
  type-correct under the implicit transparency level"). Rewrite the
  Bool to a Prop (`Cond.eval, Bool.and_eq_true, decide_eq_true_eq,
  beq_iff_eq, bne_iff_ne`) and `split` the branch before unfolding
  `Expr.eval` (syscall/dispatch.lean's closer), or `by_cases` the
  condition and pass it to the same `simp` that unfolds.
- A program with a parameter (vm/slot_arena.lean: an instance's base,
  size and count, `.sym "a->count" A.count`, so every theorem is of
  every count) cannot be checked by `decide`, which refuses a
  statement with a free variable ("Expected type must not contain
  free variables"), and `rfl` on its `prog_eq` timed out in the
  elaborator's `whnf` at 200000 heartbeats. `simp only` with
  `compileAt`'s equations, the statement's definitions,
  `List.length_cons`, `List.cons_append` and `Nat.reduceAdd`
  flattens 76 instructions in under a second; the per-pc lemmas are
  then `rw [prog_eq]; rfl`, and a check of the text that reads no
  value of the parameter (model/DRF.lean's `disciplineCheck`) is
  `rw [prog_eq]; rfl`, a second. A simulator reads the literal with
  the parameter's fields put in (vm/slot_arena_sim.py).
- A `prog_eq` over more than about a hundred instructions needs
  `set_option maxRecDepth 8000 in` for its `decide` (16000 at four
  hundred); a generic step closer over them needs the pc windows,
  `set_option maxHeartbeats` per window, and `maxRecDepth 100000`
  for the `simp` that walks `prog_eq` to the pc.
- A closer that hands every goal the whole invariant does not scale
  past a few dozen clauses: each of the clauses' goals re-simplifies
  every clause, and the cost is quadratic per pc (syscall/dispatch
  at 391 instructions and 50 clauses ran for a quarter of an hour
  and took the machine's memory). Cut the hypothesis and the goal
  down first: with the pc a numeral, `simp only [hp, Nat.reduceLeDiff,
  Nat.reduceEqDiff, true_and, and_true, false_and, and_false,
  true_implies, false_implies, implies_true, and_self]` reduces
  every clause whose range does not hold the pc to `True`, and what
  is left is a handful of facts for `omega` (dispatch.lean's
  `site_closer`; the same module now checks in 21 s). Split a
  branch's `if` before cutting the goal, so each arm has a numeral
  pc.
- `simp only` does not tell string literals apart by itself: name
  `String.reduceEq` (for `upd_apply`'s `if "p" = "left"`) rather
  than proving a lemma per pair of names; a macro quoting hundreds
  of lemma names hits the recursion limit when it is defined.
- `all_goals try (closer)` hides a pc the closer cannot prove until
  a later bullet fails on the wrong goal. Write `all_goals first |
  (exfalso; omega) | (closer)` so an unproved pc is the error, and
  close a window's edge cases before the invariant is in context.
- Generate the mechanical parts of a large module (the window
  theorems, the site list) with a script and paste them; edit the
  generator's inputs, not thirteen copies.
- `simp [...]; omega` fails with "no goals" whenever simp closes the
  goal; in a closer that serves many goals write `simp [...] <;> omega`.
  The same for `at h`.
- Relating a program to an abstract machine (vm/kva.lean against
  vm/tlb.lean): every `if` the lemma statements write must carry the
  machine's `Decidable` instance, or the post-states are not
  definitionally the machine's and `refine` reports a type mismatch
  on two terms that print the same. tlb.lean decides page equality
  classically, so the page type that instantiates it must not derive
  `DecidableEq` (and the module opens Classical). Nat equality keeps
  its own instance on both sides.
- A lemma with an implicit post-state (`{s' : Sys n}` fixed by a
  hypothesis `∀ v, s'.g "pte" v = ...`) cannot be applied as
  `exact (lemma (fun v => by simp ...)).symm`: the tactic block runs
  before `s'` is unified and simp sees a metavariable ("no
  progress"). Write `refine (lemma ?_).symm` and prove the hole next.
- `(if c then f else g) a`, an `if` in function position (a CAS's
  post-state store applied to a word), is seen by neither `simp
  [Store.set_def]` nor `split`; rewrite with a one-line lemma
  `(if P then f else g) a = if P then f a else g a` first, in its own
  `simp only`, or `by_cases` the condition.
- `omega` does not accept a goal with a `True ∧` left by
  `simp only [hp]`; put `true_and` in that simp set.
- The `if_pos`, `if_neg`, `if_true`, `if_false`, `ite_cond_eq_true`
  names are deprecated and so errors under warningAsError; `simp only
  [h, ite_true]` and `[h, ite_false]` with the condition's proof or
  refutation as `h` are the replacements.
- A branch instruction's post-state has an `if` in its pc; a closer
  that reasons about pc windows must `split` it before `omega`.
- `List.mem_cons_self` and friends changed arity across toolchains;
  `List.mem_cons.2 (Or.inl rfl)` and `List.mem_cons.2 (Or.inr h)` are
  stable spellings.
- `subst hck` with `hck : c = k` eliminates `k`; a macro that names `k`
  (`k_ok`, `cpuok_closer`) then fails with an unknown identifier. Use
  `rw [hck]` and keep `k`.
- A role or window defined by a pc range must be entered only by
  falling into it: a jump into the middle of a range (turnstile.lean's
  18 -> 23 skips the donation but lands in `donating`'s range, 27 -> 30
  lands at the tail store without a link) or a branch that closes a
  window (25 -> 28 leaves `emptyWin` on a non-empty FIFO) breaks the
  iff-shaped `rolesWithin` that the generic step lemma needs, and the
  pc gets a special lemma (skipDonate, notFirst) or a witness passed
  to the generic one (`h27`). Check every `br` and `jmp` target against
  the role table before the step theorem.
- The generic CpuOK closer ends in `simp_all`, which does not
  terminate on some pcs (turnstile.lean: 4, 5, 18, 19, 45, 46, 52, 63;
  the recursion-depth error is the symptom, raising the limit turns it
  into a heartbeat timeout). For those, `ts_local_man` / `ts_branch_man`
  discharge every obligation of `Inv.local` but CpuOK, `cpuok_ranges`
  closes the clauses whose pc range excludes the new pc, and the few
  live clauses are proved by name (`case wNone => ...`). A clause the
  range closer also discharges from context makes `case` fail with
  "tag not found": drop the line.
- A named synthetic hole (`refine f ?hok ...`) that a later tactic in
  the same proof fills, rather than a `case hok =>` block, clashes with
  the next `?hok` in that proof ("synthetic hole has already been
  defined"). Leave the goal a plain `?_` when the caller will close it.
- After `constructor` on a per-pc structure, model/Tactics.lean's
  `range_closer [roles...]` closes every clause whose pc range the new
  pc is outside of; the survivors are proved by `case name => ...`. A
  survivor the range closer also happens to discharge from context
  makes its `case` fail with "tag not found": drop the line.
- A term-mode `by` block inside `exact`/`refine` that fails is
  recovered with a logged error, not thrown, so `first | exact f (by
  simp) | ...` does not fall through on it. Write `refine f ?_ <;>
  (simp; done)` when the alternative must fail cleanly.
- A step theorem whose only message is "declaration uses `sorry`" at
  the theorem, with no error at any case: seen with vm/cow_lem.lean's
  `cpu_close` (a `constructor <;> ... <;> first | omega | ...` inside
  a macro) each time the invariant lacked a clause the new pc needed.
  The same closer written out at the pc reports the goal. Find the pc
  by compiling windows of a few pcs (`pc_cases e : lo .. hi`), then
  write the closer out there with `trace_state` as its last
  alternative; the goal it prints is the clause to add.
- A clause about another thread's word is only stable while that
  thread cannot run: after the wake CAS the popped thread may run and
  enrol on another lock before the waker's next instruction, so
  "its word is 0" holds at the CAS and nothing about it after
  (adaptive.lean, `cleared`).
- Write a protocol's words with exchanges and CASes even where a store
  would do: a program with no plain store gets its TSO theorems for
  free by `ReachT_storeFree`, and the release-then-read against
  set-then-retest shape of a lock is exactly where plain stores would
  be wrong (adaptive.lean).
- Lean heap. adaptive.lean's step theorem once passed 40 GB and
  swapped the machine. Resident size is not the number to watch: macOS
  compresses and swaps a growing process, so `ps` showed 5 GB while
  the compressor and swap held the rest, and lean sat at 0% CPU paging;
  read `footprint <pid>`. The cause was the model, not the tactics:
  the turnstile's pop was abstracted to a linear scan over thread ids,
  which put a dozen clauses about the scan's prefix on every pc, and
  one four-way branch pc cost 21 GB on its own. Abstracting the pop to
  what the queue does (`choose` a member, read the count) made the
  whole step theorem 600 MB and a minute. So when a step theorem is
  heavy, look for a data structure modelled as a loop before tuning
  closers. Keep a step theorem in pc windows (`pc_cases e : lo .. hi
  with hp`, one theorem each) so a window's proof is released when it
  is done, and leave `Elab.async` on (a window elaborated synchronously
  used twice the memory of the async task). turnstile.lean, with its
  FIFO witness and 68 pcs, builds in about 16 s and its step theorem in
  about 40 s.
- Changing a proved program renumbers every pc in its invariant. Align
  the old and new listings, map each clause's range by hand once
  (ranges keep their meaning across inserted instructions), name the
  special lemmas by role (`Inv.wakeCas`, `Inv.switch`), not by pc, and
  let `prog_landmarks` catch the rest. loop.lean's phase 2 did this
  for 87 -> 119 instructions in one scripted pass plus compile errors.
- To put a call into a proved program whose pcs many modules cite,
  do not renumber it. Write a second program that is the proved
  statement with the new instructions added by a function of the
  statement (arch/x86_64/hal/fpu_defer.lean's `withHook`: a forced
  save before the loop's switch), and prove that it simulates the
  proved one with the new instructions as stutters at the pc they
  stand before (model/Sim.lean; `stutterOK` over the text by
  `decide`). They may write no word and no local the proved program
  has. The proved program's theorems then hold of the new one, the
  new instructions' own invariant is proved of the new one directly,
  and the printer emits the call as part of the instruction it
  precedes (`Ctx.switchC` in scheduler/loop_gen.lean, which imports
  the simulation so the C is not emitted without it).
- The run queue's queue index is a parameter of the generated
  functions and a `choose` in the test program; the pinned queues
  cost no proof change, only RQ_HEAD/RQ_TAIL/RQ_LOCK in ccb.h.
- A thread that arms its own wakeup and then blocks does both under
  one mask on one CPU, with the waker pinned there (interrupt
  threads), or holding its sleep-queue lock across the switch, with
  the lock's index in ccb.block_lock for sched_finish to serve;
  otherwise the wake CAS can find it RUNNING and be lost (PLAN.md,
  "Blocking across CPUs").
- `decide` on a conjunction of fifty `prog[site]? = some ...` facts
  fails to synthesize its `Decidable` instance (the nested
  `instDecidableAnd` outgrows the synthesizer) where thirty-one
  worked; split the theorem in two (dispatch.lean's
  `sites_are_calls` and `sites_are_calls'`).
- When a program is renumbered (dispatch.lean's write and writev
  replaced, cases removed in the middle), shift the inherited
  clauses by the difference of the *pcs* of a landmark instruction
  in the old and new listings; `grep -n` on the printed program
  shows line numbers beside the pcs and the two are easy to confuse
  (one wrong shift put every inherited clause three pcs off and
  failed eleven windows at once).
- A site with a `def`, a line in `sites_are_calls` and its check in
  the program can still have no clause in the invariant: dispatch.lean's
  clock_nanosleep copy (pc 457) had none until a second module asked
  for every site's range by name (syscall/dispatch_copy.lean, `sites`
  and `range_checked`, which fails at a site the invariant says
  nothing of). List what a theorem is meant to cover and prove the
  list covered, in the module or beside it.
- A `choose x (k + 1)` models a primitive that returns at most k; the
  `if v < k + 1 then v else 0` it leaves in the local's value needs
  a `split` after the simp that opens `upd_apply`, before `omega`
  (files/rw.lean's closer; dispatch.lean's gained the same line).
- A sum or product of two large named constants in a program
  (`.add (.sym "F" 262144) (.sym "F" 262144)`) passes `simp` and
  fails in the kernel with "deep recursion detected": the proof
  term's definitional check meets `Expr.eval` of the sum against the
  literal and unfolds the addition in unary. Give the value its own
  symbol with its own text (`.sym "2 * F" 524288`;
  arch/x86_64/hal/sigreturn.lean's `keep`). Small constants never
  show it. And keep a local that is a long sum of remainders opaque
  in the invariant (sigreturn.lean's `k0` to `k11`, each one
  definition unfolded at the one pc that needs it): `omega` splits
  on every truncated subtraction it sees, and ten of them in one
  clause cost gigabytes.

- Open a program's expressions after its branch is split, not in the
  simp that rewrites the step: with `Expr.eval` in that first simp
  set, a `decide (a < b) = true` keeps an instance over the unopened
  comparison and `decide_eq_true_eq` no longer matches it, and with
  `Expr.eval` in a second simp before the split the `if` is the one
  of the next item (proc/sigtake_step.lean, `sstep` then `split`
  then `evals`).
- `.ret` jumps to the end of the innermost `.block` in the model and
  prints as `return` in the C (model/Print.lean prints a block as its
  body): a block nested inside a function's own is two different
  programs. A loop that leaves early inside a function is written as
  a `while` on a local instead (files/netdev.lean, `drain`: `r = 1`,
  then `while (r != 0)`). A `call`'s body may hold a block, since the
  call prints as its text.
- The printer parenthesises a disjunction under a conjunction and
  not the reverse, and the compiler's -Wlogical-op-parentheses is an
  error: write a condition as a conjunction of disjunctions
  (proc/sigtake.lean's test for an ignored signal).

- A `simp` that rewrites the condition of an `if` leaves the `Decidable`
  instance stated over the old condition, so the term prints right and
  matches nothing: `split` "could not split", `ite_false` and a lemma
  with an instance argument do not fire, two counts that print alike
  are two atoms to omega. It happens to a `choose`'s value, a branch's
  condition, a compare-and-swap's test (all opened by `Expr.eval`),
  and to `Store.set_def`'s test. Rewrite before the subterms open,
  with `↓` pre-lemmas (files/fdg_step.lean: `choose_eval`,
  `cond_lt_true` and the rest, `ite_eval_lit`); for a compare-and-
  swap, unfold only `step` and `execInstr`, lift the store's `if` out
  of the state (`sys_ite`) and split it, then open the expressions in
  each arm (`gopen_cas`); otherwise state the lemma with the instance
  as an ordinary implicit (`ite_false'`, `ite_le'`). Two records whose
  projections compute alike are equal by `rfl` (fdg_tso.lean's
  `heldF_proj`) where `simp` would leave such instances behind.
- `simp only [hp] at *` rewrites `hp` itself to `True`, so a later
  closer that names it fails. Destructure the clauses under fixed names
  and simp exactly those (scheduler/sleepq_step.lean's `open_k`).
- A reference count is an equation of sums (model/Count.lean): the
  CPUs' contributions as one list per CPU of what it names, so a step
  that moves a reference between two locals keeps the count with no
  case on which local; `cpuSum_upd` and `countBelow_set` are the only
  arithmetic a step needs.
- `decide +kernel` on `simOK` over a program of nine hundred
  instructions passes 6 GB: the kernel re-unfolds the compiled
  program at every pc. Give both programs as literals (proved equal
  to the compiled ones once) and check the pcs in chunks of a hundred,
  each its own theorem (files/fdg_cinv.lean).
- A function by recursion over two statements at once (fdg_cinv.lean's
  `phiOf`, the pc map) is not structural, and the kernel does not
  reduce it; print its value as a literal and tie the two with
  `#guard`.
- Many theorems in one file share the elaborator's memory: two
  hundred and seventy per-pc theorems passed 6 GB where twelve
  windows of thirty pcs in three modules peak under 4 GB.
- Clauses about other CPUs break on every step unless a CPU's part in
  them is fixed by its section, not its pc: give each CPU a view, the
  values other CPUs' clauses read of it, each masked to 0 outside the
  section that gives it meaning (scheduler/sleepq.lean's `View`), and
  state those clauses over the views. A step that moves a CPU within
  its section then proves `view c' = view c` by computation and every
  such clause carries over by one lemma (`Inv.step_local`); split the
  shared clauses by the words they read (`CL`, `CM`, `CT`), so a store
  to one group carries the others by congruence.
- Check an invariant on executions before proving it: transliterate
  the program (parse the `progL` literal) and the clauses into a short
  script, run it on random interleavings in which one CPU now and then
  stalls for hundreds of steps, and compare. Wrong pc ranges and
  missing clauses show in minutes; a race shows only with the stalls
  (the sleep queue's stale kick was unreachable without them).
  scheduler/sleepq_sim.py is the sleep queue's;
  scheduler/whole3_sim.py is the loop with the drain in batches
  (PLAN.md, X12b; the harness and checks of whole2_sim.py, the
  whole-list drain's, deleted in X12g, on that program with the
  batches' own: a remainder stored only into an empty word; a
  listed thread runnable within `PASSES_MAX` passes), about 10 min,
  last lines "40 runs, 249 instructions, ... every check held" and
  "batches of 2: ... a listed thread runnable within 5 passes
  (bound 8)"; it fails if no pass left a remainder.
  scheduler/whole3_d_sim.py is the loop's list facts (whole3_d's
  `JD`), about 35 s, last line "40 runs: mirror, ... held after
  every step"; scheduler/whole3_rq_sim.py is the requeue beside the
  loop (row B1b), about 8 min, last line "24 runs, 2 agents: ...
  every check held (...); the bounds at n + m, TS = 150: ...
  instants with a CPU waiting on a requeue" (2026-11-16, alone on
  the machine; it checks whole3_rf's relation at every instant and
  fails if no instant had a thread in mid-move; its runs are paced
  and it checks the loop's rankings with the agents' tenures
  counted, row B1b's G7, and with `--lax` or `--cpus` it must fail,
  and does within a second);
  loop_irq3_sim.py and loop_tso3_sim.py are the tick's ranking and
  the loop under x86-TSO on the same program.
  concurrency/xcall_sim.py is the cross-call's, and also runs the
  interrupt discipline with the push window masked and open;
  threads/thread_life_sim.py is the thread lifetime's, contexts and
  switches included, with and without its discipline on wakes. A
  discipline that stops a CPU (no wake's compare-and-swap on a
  zombie) froze every CPU within a few thousand steps there; one
  that constrains the choice (the wake names no zombie) and the
  other party (a thread a wake is aimed at does not exit) kept the
  run alive, and is the one proved.
  arch/x86_64/hal/fpu_defer_sim.py is the FPU save deferred to the
  switch (S4's grains (7) and (8)), on hal/fpu_defer.lean's program,
  every clause of `CpuF`, `FInv` and `Sched`, about two minutes, last
  line "200 runs: 0 failed; counts {...}"; with a mutation
  (`noswitch`, `nocopy`, `late`: one forced save dropped or
  misplaced) it must fail, and does within seconds.
  vm/space_evict_sim.py is the address-space switch's and the
  eviction's (PLAN.md, v7c), about 8 minutes for `all 2000`, last
  line PASS: every state of two CPUs within five harness steps,
  random runs on four, v7b's schedules by hand, and the mask-off
  program, which must reach the panic and the write after the free.
  memory_management/slab_alloc/slab_sim.py is the slab's, about 16 s,
  last line "slab_sim: 60 runs of 40000 steps, the invariant held";
  one run in ten is a crowd (eight CPUs, 1024-byte objects, holders
  parked) so several objects of a frame are out at once; with
  `--mutants` it reruns the same runs on five edits of the parsed
  program (the free's chain walk, remainder test and owner test each
  skipped, the frame's return made unconditional, the count test
  alone skipped) and exits nonzero unless all five fail, last line
  "slab_sim --mutants: 5 of 5 failed".
  devices/tty/tty_rw_sim.lean is the terminal's five entries and no
  lost wakeup, in Lean (the check is `Spec.ready`, the
  specification's own take, which a script would have to
  transliterate) and compiled: `lake build tty_rw_sim &&
  .lake/build/bin/tty_rw_sim`, under a second, last lines "cpus 3
  ... violations 0" and "cpus 4 ... violations 0". It is the one
  Lean simulator under tools/sim_mutate.py (`tty_rw`): the
  executable prints its program as `Instr.toLean` lines, the harness
  makes the mutants of that, and hands each back as edits on
  standard input, which the executable echoes as the instructions it
  made and the harness checks; `python3 tools/sim_mutate.py tty_rw
  --deep` takes about fifteen minutes on four cores.
  files/fdg_sim.py is the growing descriptor table's (PLAN.md, c26),
  about a minute for 150000 steps, last line "... steps on N CPUs,
  seed S: the invariant held, and the tables are the storages seen
  through them": two programs from one text on one schedule, the
  relation between their memories checked after every step, with
  the table's sizes made small by substitution in the text read
  (a pc that happens to be the constant is left alone: mark the
  pc tests before replacing, with markers that hold no digit, and
  `2 ^ 64` too); `--mutants` makes fifteen changes to the growth,
  each of which must fail.
  files/vnode_sim.py transliterates nothing: it parses the program
  literal, the role definitions and the fields of LocOK and GlobOK
  out of the Lean file and translates them (the clauses are written
  in a fragment a hundred lines of script can read), so the script
  checks the text the proof is about; 231 pcs went through the step
  theorem with two facts to add, and the walk's 172 more with
  one. A simulator finds a wrong clause and never a missing one (a
  fact the next step needs and no clause states): those the windows
  find.
- model/clause_gen.py reads a structure's fields up to the first
  blank line: clauses added after a blank line inside `LocOK` or
  `GlobOK` are in the Lean and in a simulator that reads to the next
  unindented line, and are not in the generated data, where every
  instruction that establishes one of them then counts as neutral
  (files/fdg.lean, 2026-11-16: 526 neutral pcs fell to 353 when the
  blank line went). And its fragment has no predicate in a clause's
  fact, only in its guard: write a fact's disjunction out.
- A window that fails: `python3 files/fdg_regen.py --one FILE pc...`
  writes each pc's closer as a theorem of its own (seconds with
  `lake env lean FILE`, where its window is a minute). "unsolved
  goals" at a closer whose alternatives should all have failed is
  the last one, `simp_all`, having made progress and stopped: add
  the goal's own alternative before it (files/fdg_step.lean,
  `glob_goal`: a loop's clause one index on, a store beside the
  word a clause reads). A guard of some thirty ranges is past the
  default sizes of instance synthesis: the generated data module
  raises them (files/fdg_regen.py), no clause was split for it. And
  omega does not come back from a hypothesis of seven cases against
  a guard of twenty: split the cases first (`rcases`, then
  `simp [hp]` a guard).
- A lemma carried to a text that moved an allocation inside a
  section: every "the CPU's only stake is X" in its hypotheses is
  now false where the CPU also holds the section's lock
  (files/fdg_lem.lean, `Inv.step_refs1`), and a store to the new
  object must be shown not to be to the locked one, a fact of two
  objects that no per-CPU clause states (`Inv.alloc_ne`, by the
  counts).
- Renumbering a proved program whose text gains instructions in many
  places: align the two listings (difflib on the instructions with
  their jump targets erased), map each pc, and let a range's lower
  bound that was the first pc after an acquire's loop start at the
  first inserted instruction; then list the clauses whose ranges
  begin or end at an insertion point and decide those by hand (a
  dozen of 140 in files/fdg.lean), and let the simulator find the
  ranges that now hold a path on which the fact is false (a failure
  path after a release inside a range that used to be all section).
  A new fact that holds from an instruction to another is a flow
  analysis of the listing, which also says where it would be
  entered from outside (a join that needs a guard on a local).
- A check that never fails is no evidence; whether a simulator's
  checks bite is measured. tools/sim_mutate.py makes mutants of a
  simulator's program, one change each (an instruction deleted, two
  swapped, a stored value replaced, a branch negated, a jump moved
  by one), and runs each under the simulator's own random runs at a
  fixed seed and budget: `python3 tools/sim_mutate.py --all` prints
  the counts and checks them against tools/sim_mutate_report.md,
  `python3 tools/sim_mutate.py NAME --mutant K --deep` runs one, and
  `--all --write` reruns everything and rewrites the report, which
  lists every survivor and its reading. A survivor is a question,
  not a finding: the change keeps what the invariant states, or the
  runs do not reach it (`--deep`, four times the budget on other
  seeds, often says so), or no clause states what it breaks, and
  only that is a gap. Mutant numbers move with the program, so a
  change to it means a rerun and a rereading.
- A simulator's check that every kind of event happened is a check
  of the workload, and at a budget where the rarest kind happens once
  or twice it kills mutants by chance: one added step moves the run
  past the event. vnode's first run on 598 instructions had 350 of its
  977 kills from that check alone, gaps among them (a file never
  freed, a mount made with no root). Count which check killed (each
  result's `clause` in `--json`) before believing the kills, and let
  the event check span seeds, the next run only while a kind is
  missing (tools/sim_mutate.py, `drive_vnode`).
- A rerun of a simulator's mutants takes hours, and a pull while it
  runs can change the program between its passes: the harness reads
  the .lean when it starts, so one pass reads the old program and
  the next the new. Run the passes in a worktree at one commit (`git
  worktree add W <commit>`, the tools copied in), merge the parts
  of `--only` runs by mutant, and write the section there with
  `--report-from` (X15: F4d moved vnode from 598 instructions to 698
  between two passes).
- Merging `--only` passes by hand: each pass's `base.cover` holds
  `differs` only for the value mutants in that pass, so take the
  union of every pass's, or the rule "the new value equals the old"
  reads as unsettled; and `--report-from NAME` rewrites that
  simulator's budget line, row and section but not "Gaps, most
  serious first", which is SUMMARY in tools/sim_mutate.py and is
  copied in by hand. The deeper run need not be run on a survivor
  whose pcs the unmutated program's deeper run never executes: its
  runs are the original's (X16).
- A definition that is one long `++` of twenty conditional lists
  (what a CPU holds, by pc) outgrows the generation of its unfolding
  lemma: `simp only [heldV]` timed out in `whnf` at the default
  heartbeats, and a `set_option maxHeartbeats` on the theorem that
  uses it does not reach the lemma's generation. Split the
  definition (files/vnode.lean, `heldW1`, `heldW2`) and unfold the
  parts.
- An entry of a held list is one `if` over a disjunction of pcs, and
  it has a size past which `simp only [hp]` no longer rewrites the pc
  inside it: the `Decidable` instance of the rewritten condition is
  not synthesized (each `putHeld` is six disjuncts; an entry of
  fifty-four failed where twenty-five work), `simp` leaves that `if`
  as it was and says nothing, and the closer's fallback then fails
  on the whole list, which is the error shown (files/vnode.lean,
  2026-11-15: the path operation's holds added to the walk's entries
  for the same locals). Give a new operation's holds a list of their
  own (`heldP`) and leave the old entries as they are; to see the
  real failure, run the pc alone with the first alternative written
  out and `trace_state` before its last step.
- A simulator's event table is pcs, and moves with the program like
  every other constant: files/vcount_sim.py counted "walk to its end"
  at a pc one renumbering old, an instruction the runs happen to
  reach, so the count was never zero and the check passed without
  saying anything. After a renumbering, read each event's instruction
  in the new listing.
- A stack on a function's stack, in a language that indexes no
  local (files/vnode.lean, 2026-11-16: the frames of the symbolic
  links a walk follows). The C keeps the array behind trusted calls
  (`walk_push`, `walk_pop`); the model keeps the stack in one local,
  its entries the digits of a number, the newest the lowest, and a
  function reads the list back (`stackList`). A push is one
  assignment (`stk * B + w`); there is no division, so a pop takes
  its two answers from the environment until they are the newest
  digit and the rest (a loop of two `choose`s on `sq * B + lnk =
  stk`), and the invariant has the equation at the one instruction
  that assigns the rest. The clauses then read nothing but
  arithmetic omega closes (`lnk ≤ NV`, `sq * 4 + lnk = stk`, `lnk ≠
  0 ∨ stk = 0`: a disjunction, not an implication, which omega does
  not use), and the list is one entry of the held lists whose value
  is no `[x]`: files/vnode_regen.py reads it as the local it is a
  function of and writes the function back, so only the three steps
  that assign the local, or cross its range, except it, and each has
  a macro of a few lines (`vn_push`, `vn_pop`: the count of the list
  before and after as an equation in the context, by cases on whether
  the vnode asked about is the one moved, then the family's own
  closer; give the lemma the equality as a hypothesis, `lnk = x`,
  and do not `subst` it: a count of `[x]` at `x` becomes `if True`,
  `split` makes its false arm a goal, and omega does not close a
  goal from `¬True`). Two things to decide before the windows. Make the list
  conditional on the pcs it means something at (`if 262 ≤ c.pc ∧
  c.pc ≤ 512 then stackList .. else []`), not "the local is zero
  elsewhere": a module that joins this program to another parks a
  CPU at the loop's top with locals of its own choosing
  (files/vcount.lean, `keepV`), and a clause about a local at pc 0
  is a clause its views must then keep. And say what the model
  leaves out: a push of a value that is no digit and a pop from a
  number no push made stall the CPU, so they are no behaviour of the
  test; the bound on the array is the trusted call's own check. A
  simulator gives a pop's `choose`s their answer most of the time,
  or every walk sits in the loop.
- A `ret` prints as `return` whatever block it is in, and compiles
  to a jump to the end of the innermost one: an emitted function
  cannot return early to its own clean-up. Where every early return
  needs the same unwinding, the loop is a function of its own and
  the caller unwinds after the call (files/vnode.lean: `vfs_walk`
  makes the frames, calls `vfs_walk_run` and closes what an error
  left open); in the model the callee's block ends at the call, as
  in the C.
- A new local's name is checked against every program the statement
  is inlined into, not only its module: files/vcount_c.lean renames
  the adaptive lock's `w` to `lw`, files/calls_vn_phi.py reads the
  ghost `lk`, and a walk's local of either name would have been
  dropped by one map and taken for a glue instruction by the other.
  List the locals of every program that embeds the round (a grep of
  `.assign "`, `.choose "`, `.var "` over the family) first.
- A statement another family's theorems are of, changed: keep the
  old statement under its name, emitted no longer and in no program,
  and give the new one a new name, so the family builds and its
  theorems say what they said (files/vnode.lean's `walkS`, kept for
  files/walk.lean's family when `vfs_walk` became `walkLS`, and
  removed with that family's restating, PLAN.md's F4e). Say in
  the statement's docstring, in the directory's INVARIANTS.md and in
  PLAN.md that the theorems are of a text the C no longer has, and
  what is owed.
- A body given to a call shares its caller's locals. The model
  inlines a call's body into one name space, where the C's two
  functions each have their own: files/ifs.lean's lookup has a local
  `nl` (a name's length) and vnode.lean's walk a local `nl` (its
  count of links), and files/walk.lean's program, which gives the
  lookup its body inside the walk, had the count overwritten by
  every lookup until the call saved it (`nl0`) and put it back.
  Nothing fails to compile: the program is only wrong. Before giving
  a body to a call, list the locals the body assigns against the
  locals live across the call (the same grep as above).
- A function defined by well-founded recursion (files/naming.lean's
  `walkL`, on the count of links left and the bytes left) does not
  unfold by `rw [walkL]`: use `rw [walkL.eq_def]`, which rewrites
  the one instance. And do not state its unfolding as one lemma with
  a `match` on the right: the lemma's `match` is another matcher
  than the definition's, the two sides print alike and no tactic
  closes the goal. State one lemma a case, each with the case's
  facts as hypotheses, proved by `rw [f.eq_def]; simp only [...]`
  (files/walk_text.lean, `walkZ_long` to `walkZ_push`). A binder the
  termination proof alone uses (`if hs : s = [] then`) is an unused
  variable to the linter: write `if _ : s = [] then` and take the
  fact back in `decreasing_by` with `by assumption`.
- `progEqSource` prints a reference as `Ref.at "w" (.var "x")`
  where the older listings have the structure written out. A closer
  copied from an older family leaves `match (Ref.at ..).idx with`
  in every goal that reads memory: add `Ref.at` and `Ref.scalar` to
  its `simp` sets (files/walk_facts.lean's `wclose'`).
- The joined count's family moves by files/vcount_regen.py when
  vnode.lean's program changes length (`a`, then `lake build
  files.vcount_inv`, then `c`); files/calls_vn_phi.py does the call
  layer's. What is left by hand each time: a new local in the kept
  lists (`keepL` in vcount_c.lean with its line in `held_proj`,
  `keptL` in calls_vn_tab.lean, `KEPT` in calls_vn_phi.py, a field
  of `Eqv` in vnode_gauge.lean), and the simulators' event pcs.
- A first full `make` that the work will overtake is stopped, not
  waited for: what it built is cached, and a baseline kernel for a
  before-and-after count is seconds in a `git worktree` with `make
  NOCHECK=1`. The same worktree, with the changed trusted C and the
  generator's output copied in, boots the new kernel while the
  proofs build (never the gate: the gate is the plain `make`).
- A `while (1)` compiles to `br .tt`, and a closer that splits the
  branch gets the arm that leaves the loop as a goal with `¬ true =
  true` among its hypotheses, which `simp_all` closes and `omega`
  does not. Reduce the `if` before the split (files/vnode_step.lean,
  `vn_tt`). A table over `ins.nextPcs` sees that arm too: a check
  that a window of pcs is not left fails at the loop's head, whose
  exit is never taken, and the head is a case by name (concurrency/
  lendlock_cand.lean, `c_13`).
- `omega` with a hypothesis in context that is a disjunction with an
  `∃` in one arm fails with an application type mismatch whose atoms
  name `Exists.choose`: `clear` the hypothesis once what it gives is
  had (concurrency/lendlock_cand.lean, `cand_slow`).
- A `simpa ... using hf` in a `first` alternative that meets a goal
  `simp` closes without `hf` does not fail: the linter's word ("simp
  already closes the goal", an error under warningAsError) is logged
  at the macro's call and the alternative counts as taken, so the
  build fails with nothing to say which alternative it was. Put the
  alternative that is `simp` alone, with `done`, ahead of every one
  that carries a hypothesis (concurrency/lendlock_level.lean, `lk`).
  And `lean FILE` refuses a file outside the package's directory
  ("must be contained in root directory"): a scratch copy of a
  module tried beside a running `make` is a file in the tree, or is
  compiled with `--root`.
- A clause that holds at every pc and is a disjunction (a permission
  code is "below five and not three, or eight") is in every goal's
  context, and each closer's `omega` cases on it: three such clauses
  turned vm/space.lean's step theorem from minutes into a build that
  ran out of memory. Keep the predicate folded behind a `def`
  (`VM.Prot.Code`): `omega` then sees an atom, `assumption` carries
  the clause across the pcs that do not touch it, and the few goals
  that need its content unfold it last (`simp only [Code] at * <;>
  omega`).
- One instruction inserted into a proved program, at one place: every
  numeral in the range of the pcs at or after it, outside the
  `prog_eq` literal, goes up by one, by script (in vm/space*.lean
  every numeral between 28 and 135 was a pc; check that first by
  listing the lines where one is not next to `pc` or `hp`), and what
  is left by hand is the window that gains a bullet, the refinement
  map's table and the clauses that must now hold at the new pc.
  Arrange the edit so there is one shift point: a test's new choice
  can often reuse a local the program already keeps (space.lean's
  maps take the `prot` its last protection left) rather than add
  instructions elsewhere.
- `lean` prints nothing until the file is done, and a cloud session's
  machine is several times slower than the table in "Build times"
  (vm/space: thirteen minutes on four cores). To find the slow or
  failing part of a long module without waiting for all of it, cut
  it: compile the lemmas to an olean of its own (`lake env lean
  --root=DIR -o DIR/Pre.olean DIR/Pre.lean`) and each window of the
  step theorem as a file that imports it (`LEAN_PATH=$(lake env
  printenv LEAN_PATH):DIR`).
- A theorem about a wait is a theorem about nothing if the test
  never waits. adaptive.lean's test never blocked until 2026-11-11: a
  holder was always RUNNING, so the spin never gave up, and every
  reachable state was on the fast paths (found when the bound's
  simulator counted no wake in two million steps, and proved, as
  `never_blocks`, since deleted). The invariants were still the right
  ones, since they admitted the slow paths and were inductive there:
  when the test was mended (a holder taken off its CPU inside its
  section, five instructions) the invariant gained one clause, the
  rankings one term, and every other proof went through on the new
  pcs. So: make a simulator count the events the theorem is about
  (blocks, wakes, switches) and fail on zero; state a progress theorem
  of every state the invariant admits (`Sound s0`, then `Reach prog s0
  s`), not only of the initial state's; until the test is mended,
  steer the simulator into the admitted states by overwriting a local
  the invariant leaves free; and once it is, prove that the test gets
  there, a schedule from the initial state whose end state's facts
  are `decide +kernel` (concurrency/adaptive_progress.lean,
  `block_reached`: forty steps, two seconds).
- Renumbering a proved program by a script: shift every integer in
  the pc range after the program's listing, then read the diff for
  the constants that were not pcs. adaptive.lean's five new
  instructions moved 33 pcs in five modules that way in one pass; the
  two that bit were a rank's offset over unmoved pcs (`S + 50 -
  c.pc` for pcs 26 to 29) and a simulator's `randrange(50, 600)`. A
  textual rename of a prefix (`rk S` to `rk S D`) also rewrites
  every name that ends in it (`ark_out S`): do the longer names
  first or check for the doubled argument.
- Two grains renumbering dispatch.lean at once (F4c beside n1e and
  n1g): `git merge-file` the three versions of each module (yours,
  the base you started from, the pulled one), take the pulled side
  in prog_eq, `quiet` and the windows, and run regen_proof.py on the
  merged program printed anew. The trap is the other side's clean
  hunks: its new clauses and sites merge without a conflict but
  carry its own pcs, unshifted by yours (n1e's affinity clause came
  through at 1007..1008 for 1051..1052). List the other side's
  changes outside the listing and shift each by hand, then check
  every `def site... : Nat` lands on a `.choose` in the printed
  program before the first build.
- A proved program many families are built on, changed: do not edit
  it in place. scheduler/whole2.lean's drain gained ten instructions
  (PLAN.md, X12b) and sixty modules in three directories name its
  pcs; an in-place edit has no state between "everything compiles"
  and the tree as it was, so nothing could land for days. Make the
  changed program a twin beside it (whole3.lean), port the modules
  one at a time by a script that maps the pcs and renames the family
  (scheduler/whole3_renum.py: `port SRC DST`), and switch the emitted
  C when every module that states a guarantee has its twin. Each twin
  is a whole proof of what it states and lands. Twenty-two modules
  went through in an afternoon, fourteen of them with no hand edit
  at all. What the script must be told, found by the first compile
  each time: the abstract program's own pcs beside the real ones
  (`EVERY`: anything compared with `phi`, the abstract CPU's pc);
  that a pc with two meanings splits (the old exchange at 70 was
  also the pass's entry: the modules about reaching the pass keep
  70, `ENTRY70`); lists of pcs by kind, which need the new ones
  added (the stutter list, the table of instructions that write no
  link); and the two windows of per-pc cases around the change
  (a helper that inserts the same bullets under each family's macro
  names). A second invariant the change needs is cheapest folded
  into a structure the family already threads (the remainder's
  empty word into the per-CPU `WC`, the ids into the callers'
  hypothesis `FreshW`), not added as a new hypothesis of the step
  theorem that every module downstream must then supply.
  Contract when the switch has landed, as its own grain (X12g): list
  every old module with what imports it, which theorems the
  Guarantees files and INVARIANTS.md cite, and the twin's theorem of
  each, compare the statements (the pcs and the namespace set
  aside), and delete only what nothing about the emitted kernel
  imports, with its lakefile roots, Makefile names and simulators in
  one commit. The second family was 31 modules, and a clean `make` 81 s
  shorter without it (5 010 s to 4 929 s wall, four cores,
  LEAN_THREADS=2; 9 851 to 9 641 module-seconds).
- A joined family's twin when the program under it is a twin whose
  round has the old shape (files/calls_fdg*.lean over files/fdg.lean,
  PLAN.md, c26b): two spaces of pcs, the table's and the joined
  program's, and they are told apart by where a number stands, not
  by its size. The table's map is difflib on the two literals with
  the jump targets erased (and the new words read as the old); the
  joined program's places are found again by aligning its new
  listing with the old. Every integer of a hand-argued module from
  17 up that is not a known constant is a table's pc; the glue
  lists' right-hand sides and the witnesses of the `_ok` theorems
  are the joined program's. The simulation of 1500 lines then
  compiled with three edits: a region with a new way in (list what
  jumps to each region's places in the new listing before the first
  build), the place the program is never at (the invariant's `dead`
  clause names the new one), and `set_option maxRecDepth` for the
  runs unified against a longer listing. State the family's
  theorems once over a structure (`CJ`) that any map onto the table
  gives, and the real-lock and TSO layers are instances.
- Do not alias a listing literal with `abbrev` to keep an old name
  compiling: the unifier unfolds it into the list at every defeq
  check and runs out of recursion depth. Rename in the text.
- A literal `List Nat` of five thousand entries needs `set_option
  maxRecDepth 100000 in` on its `def`, or the file fails there and
  everything after it is "noncomputable".
- A `decide` instance for a disjunction of forty ranges is not
  synthesized at the default `synthInstance.maxSize` (the generated
  data of files/fdg_tso_data.lean sets it), and `omega` over forty
  disjuncts times out where an explicit `Or.inr (... (Or.inl (by
  omega)))` to the one disjunct is instant: let the generator find
  the disjunct.
- A loop that does a fixed amount and leaves the rest must ask for
  the next pass itself, and when it asks is found on the simulator
  of what brings a pass, not of the program. The model's CPU passes
  for ever, so any drain that keeps its remainder is live in every
  model. In the kernel the scheduler clears need-resched after its
  drain: a pass that begins with a remainder never looks at its
  list, a push that came before it has had its one request spent,
  and if the remainder runs out exactly nothing asks again until
  the tick. scheduler/loop_irq3_sim.py's clock (a CPU with a thread
  listed has a pass coming, or is inside its drain and about to ask)
  refuted "ask when a remainder is left" in its first run; the test
  is "left, or found".
- A full `make` in the background owns .lake for hours on a cloud
  container, and two lake processes must not run at once. To iterate
  on new modules meanwhile, compile them with `lean -o` into a
  scratch directory that mirrors the package (`o/scheduler/X.olean`),
  the built oleans symlinked in beside them, and put that directory
  first in LEAN_PATH: Lean takes a package's modules from the first
  path entry that has the package's directory, so the scratch
  directory must hold all of them.
  And do not pull under the running make: it has read the old
  Makefile's list of objects, compiles the new sources, and its
  link fails on their symbols ("undefined symbol: strstr"); the
  proofs it built stand, and the next make links.
- A module that proves again, over a larger system, what a sibling
  proves (whole3_ql.lean's second copy of whole3_live.lean's
  ranking) is ported by a three-way merge, declaration by
  declaration: base the sibling's naive port, ours the sibling's
  repaired twin, theirs the module's naive port (`git merge-file`
  on each pair of same-named declarations). The repairs made once
  arrive where the text is parallel, and what is left is the
  conflicts: sixteen for 37 compile errors in X12b.
- A program built over another's by an offset (hal/fpu_loop.lean,
  fpu_defer.lean, threads/life2.lean over the scheduler's loop) has
  three kinds of number in its proofs: its own pcs, the inner
  program's, and the abstract loop's. scheduler/whole3_renum.py's
  `OUTER=1 OFF=n` tells them apart by what the line names (`a` the
  inner state, `b` the abstract, `phi`'s values inner, `lpc`'s
  abstract); the listing is printed again from the definition
  (`progEqSource`), never mapped; and a table of lemmas one a pc
  (life2_at.lean) is generated again from the listing. Eight
  hal modules and twenty-three of threads' moved that way in an
  afternoon, most with no hand edit. Port the simulators with the
  same map and run them: they read the listing from the .lean file
  and check the invariants' pcs on executions.
- A wake list holds more than a thread or two only when its CPU is
  kept from its scheduler: sched_wake sets need-resched and the
  preempt_enable after it enters the scheduler, which drains at
  once. To measure a drain of many, push from another CPU while the
  list's CPU is masked (boot/start.c's storm).
- A boot test that makes many threads takes the boot's cache of
  units (THREAD_CACHE_BOOT) to nothing, and a creator that is not
  a thread then panics ("no thread for net"): one boot in six, and
  v7's widened-switch judge (judge/v7), where everything is slower. Pay
  first: push a fresh unit (thread_unit_new, thread_cache_push)
  for each thread about to be made, so the cache is never lower
  than without the test. Making threads that only exit afterwards
  refills it too late.
- A test thread in the default boot is load on every other test of
  that boot. The storm's fifty threads and a waker that slept a
  tick at a time passed six boots and then failed the gate: in
  three boots of eighty init's exercise (eight processes of system
  calls) stayed on one CPU, eight times slower, past the boot
  test's wait, with the old drain as with the new. It looked like a
  lost wake (a grep for "round 1[0-9]" made the sleeper seem to
  stop) and was not: `info registers -a` at the QEMU monitor showed
  init at work, its pattern in the registers. A load test is a boot
  of its own (a word on the command line), and a count of boots
  that pass is a rate only at thirty or more.
- sleep_ticks wakes its thread on the CPU that armed the callout,
  so a thread that sleeps stays where it last ran. A test thread
  that must stay off a CPU is pinned there by thread_create_pinned
  from a thread running on the CPU wanted.
- A branch on a Bool `||` of two tests leaves `(a != 0 || b != 0) =
  true` after the step's simp, and `simp only [ha, hb, bne_iff_ne,
  ...]` makes no progress on it: give it `Bool.or_eq_true` (and
  `Bool.and_eq_true` for `&&`) first.
- A ranking for a goal several CPUs race to (a barging lock's wake)
  is the least rank among the candidates, and the least needs no
  computing: `M s m` is "some candidate's rank is within m", the
  awaited CPU is whom a candidate of least rank waits on, and the
  step lemma is of every candidate (after any step some candidate is
  at or below it, strictly below after a step of whom it waits on;
  adaptive_bound.lean, `cand_step`, `ranked`).
- An invariant with an existential witness (`∃ L, ListsOK s L`)
  says what the structure is in each state and not how it moves. If
  the structure is a function of the state (a chain from a head over
  a functional link, `Chain.unique`), follow it without touching the
  step theorem: show the expected next value is a chain of the next
  state from the old witness, instruction by instruction, and the
  invariant of the next state has no other
  (concurrency/turnstile_fifo.lean, `fifo_chain`, `fifo_step`). Facts
  the old proof established inside a case (the donated turnstile's
  head is 0) are read off the next state's invariant instead of
  proved again.
- Most instructions of a large program keep a per-pc invariant for a
  reason in the program's text: every role the next pc has, this pc
  has, and the instruction leaves the role's locals and words alone
  (or is the assignment that makes the role true). Write that as a
  Bool of one instruction and its successors, prove one lemma that a
  checked instruction keeps the invariant (from `exec_keeps`,
  `exec_g_frame` and `exec_pc_mem`, model/Wait.lean), and let
  `decide +kernel` run the check over the program; give only the
  instructions that fail it a case each. files/pipe2_lock.lean keeps
  two locks' invariant over 652 instructions so, all but the boot's
  and each lock's exchange, test and release by the table, with no pc
  window. A `while (true)`'s test has one
  successor, not `nextPcs`' two (`succs`); a pc after an early return
  is dead and the invariant must say no CPU is there (`deadPc`), or
  its step into live code is unprovable.
- That a property fails is a theorem too, and cheap: a schedule that
  returns to the facts it started from. State the facts as a
  structure (`Cyc`), the schedule as a list, and let one `simp` with
  `runTrace`, `step`, the program and the facts run it
  (concurrency/adaptive_progress.lean, `run_round`: twenty-five
  steps in seconds); the round then repeats by induction
  (`rounds_keep`), where equality of the two states would need
  `funext` over every word written.
- omega gives up on a goal with `True` among its disjuncts (a numeral
  test simp already decided); close it with `simp`. With many
  disjunctive hypotheses in context (one per pc site) omega's case
  split times out: prove a pc fact in a lemma with a small context
  (sleepq_list.lean's `mid_vac`). A record literal's `.pc` is opaque
  to omega until `simp` reduces the projection.
- A program with a parameter (devices/virtio/virtq.lean's `prog N`,
  the queue's size a `.sym "VIRTQ_N" N`) has no `prog_eq` by
  `decide`, the statement not being closed; `:= rfl` proves it for
  every `N`, under `set_option maxRecDepth 100000` and `maxHeartbeats
  4000000` at eighty instructions, in about fifteen seconds: keep it
  in the program's module, away from the proofs that are edited. A
  theorem a pc (`pc17 ... : CI N (gdrv N s val)`, generated) instead
  of one theorem of eighty-three cases keeps each inside the default
  heartbeats and makes an error name its instruction.
- A table over a listing with a parameter (devices/virtio/
  virtq_bound.lean's ranks): `decide` refuses a goal with `N` free
  ("Expected type must not contain free variables"), and so does a
  `by decide` for `(Ref.at "a_ring" (... N)).name ≠ "a_idx"` (use
  `simp`). Erase what the check does not read (`ctl`: a `br` keeps
  its target, a `jmp` its own, every other instruction becomes one
  that falls through), prove `(prog N).map ctl = (prog 0).map ctl`
  by `rw [prog_eq, prog_eq]; rfl`, and `decide +kernel` the table at
  `N = 0`: a second to check, and it holds for every `N`.
- A clause `pc = 55 ∨ pc = 57 → False` simplified at its own pc
  becomes `False` and closes the goal, and the closer's next tactic
  then fails with "no goals": give such a pc its own one-line case.
- To compile one module outside lake while a `make` holds the
  workspace: `lean -o DIR/a/b/M.olean a/b/M.lean` with LEAN_PATH a
  directory of your own. Lean resolves a module in the first path
  entry that has the module's top-level directory, so that
  directory must hold links to every top-level directory of
  .lake/build/lib/lean and, for the one you add to (devices/), a
  real directory of links to its subdirectories beside your own.
- `by_contra` and `tauto` are Mathlib's; this tree has core only:
  `Classical.byContradiction fun h => ...`, and the disjunction split
  by hand.
- Under x86-TSO a window does not end at a switch. `ctx_switch`
  drains nothing, and `sched_finish` switched to from the idle thread
  makes only plain stores, so the stores of the thread switched from,
  the save, the finish and whatever the resumed thread does up to its
  first read-modify-write can all be pending at once: in the lagging
  SC state the CPU is still the thread before the switch. A module
  that plainly loads a per-thread word soon after a resume (an area,
  a mark, any field of `current`) therefore needs it in the stable
  set (model/Switch.lean, `Stable`) of the CPU that has claimed the
  thread and is on its way to switch to it, keyed by `next`, as well
  as of the CPU that runs it, keyed by the running thread; `own`
  carries the second back over the switch into the first.
  `Stable.own` is closed backwards, so the claim reaches to wherever
  a window that holds the load can begin (in scheduler/whole3.lean's
  program, the decision to switch or to keep on). The stand-in
  scheduler of hal/fpu_tso.lean hid this by writing its words with
  exchanges; the real loop does not (arch/x86_64/hal/fpu_loop_tso.lean,
  `Stab`, `selfB`, `run_next`; the checker of `prog_check` found it,
  at the three instructions that jump from before the work's window
  into it).
- A model/Seq.lean frame over locals (`∀ y, y ∉ xs → l' y = l y`,
  time/epoch.lean's `Same`) through a chain of `upd`s closes by
  `simp (config := { contextual := true }) [Same, upd_apply]`, and a
  loop's step by `by_cases` on its tests then `simp_all` with the same
  set and `omega`; picking the frame apart by hand with `simp only`
  took ten times the text. Do not `simp only` a Bool function under
  an `if` it decides (`h12 r` unfolded to `decide (r % 4 < 2)`): the
  `if`'s instance stops matching and simp reports no progress; case
  on the Bool first (`cases hh : h12 (l "regb")`).
- A module tried while lake is busy. Two lake processes must not run
  at once, and the first full `make` holds lake for an hour or more.
  A new module that imports only modules already built can be
  checked meanwhile by `lean` alone, its .olean kept out of lake's
  tree: `mkdir -p $S/olean/DIR; ln -sf $PWD/.lake/build/lib/lean/DIR/
  *.olean $S/olean/DIR/; LEAN_PATH=.lake/build/lib/lean lean -j 2 -M
  6144 -o $S/olean/DIR/NEW.olean DIR/NEW.lean`, and a generator over
  it run by `LEAN_PATH=$S/olean:.lake/build/lib/lean lean --run
  DIR/NEW_gen.lean` (the links are needed: lean takes a package's
  directory from the first path that has it). With `#eval IO.println
  (progEqSource prog)` in a copy of the module that is also how a
  listing is had before `prog_eq` is written (concurrency/
  lendlock.lean, 2026-11-15). Lake builds it again later, from its
  own tree; nothing made this way is the gate's.
- A simulator that knows no pc. concurrency/lendlock_sim.py keeps a
  CPU's role beside the run, from the instructions it executes (a
  ticket drawn and served, an owner word taken and cleared, a walk
  begun and ended), and states every check of the store and those
  roles. It stood unchanged through three renumberings of its
  program; the families' simulators, whose checks are ranges of
  pcs, are the place to look for what a clause means, not what to
  copy for a joined program.
- A printer that spells an operator in infix without parentheses is
  right only while the operator is never nested. random_gen.lean
  printed `ge` bare while it was only ever a whole right-hand side;
  the request number's carry, a `ge` under a `+`, came out
  `hi + lo >= 0xffffffffu`, which C reads as `(hi + lo) >= ...`
  (2026-11-16, r1; seen reading the emitted C, which no theorem
  reads). Parenthesise what a printer spells in infix, and read the
  emitted C of every new expression shape.
- Emitted C run on host threads (random/random_smp.c, the generator
  under a stand-in of the core lock) must yield in its spin: a host
  thread holding the next ticket can be descheduled, which a CPU with
  preemption off cannot be, and eight threads on four cores spun for
  ten minutes over a run that, yielding, takes a second. Count the
  case the protocol is for (there, a take landing between another
  request's take and put) and fail on zero, and run it once under
  -fsanitize=thread, which names a word read outside the lock that
  no count shows.

Build and boot
- kmalloc's largest class is 2048 bytes (memory_management/
  slab_alloc/slab_prims.h, SLAB_NCLASSES): a larger request answers
  NULL, at run time and to no compiler's notice. A record that
  embeds a table past that (m6's struct mm with its 128
  reservations inline: "panic: init: no space" at the first boot)
  keeps the table in an allocation of its own.
- musl's brk() answers ENOMEM without asking the kernel, and its
  sbrk only reads; a test of the break calls SYS_brk bare
  (user/t_vmshare.c). The reference kernel shrinks the break only
  where it finds a mapping at or above the new one: a test that
  unmaps heap pages behind the break's back leaves the lowest alone.
- A second thread group on one space (clone with CLONE_VM and no
  CLONE_SETTLS) runs on its parent's thread pointer: it calls the
  kernel bare and prints nothing, musl's locks and errno being the
  parent's (user/t_vmshare.c).
- The reference kernel echoes typed input from its tty work queue,
  so when a whole session is typed at once its echo interleaves with
  the shell's output and a `t:` line can land mid-echo; ours echoes
  everything at the drain, before the shell runs. A differential
  session is a script in the archive run by one typed line
  (user/sh.stdin, user/sh.session), never a typed transcript.
  The same on a slower machine took `t:` lines out of t_tty's
  comparison (2026-11-10): a program that is typed at holds its
  results until its last input byte is read (user/t_tty.c, a fully
  buffered stdout after "t: ready").
- The reference kernel's own messages share the serial port too: a
  fault's "Code:" line landed inside one of t_abi's lines. The
  harness boots it with loglevel=1, which is not enough for that
  report: x86 prints an unhandled fault's "segfault at" line and its
  "Code:" line at KERN_EMERG when the task is pid 1, as the program
  is, so they reach the console at any loglevel, and landed inside
  t_abi's lines in two boots of four (2026-11-12). The command line
  also sets sysctl.debug.exception-trace=0 (show_unhandled_signals),
  which stops the report; no compared line comes from it. And a boot that printed nothing
  in DIFF_SETTLE seconds is run once more with twice the time
  before it counts (test/diff/run.sh, `lines_of`). When the harness
  fails, look at which side is short before looking at the kernel
  (DIFF_KEEP=dir keeps both serial logs).
- This kernel's own messages land inside a program's line too, and
  not only in its output's gaps: musl writes a line-buffered line as
  writev(the buffered text, the rest from the newline), our writev
  is a write an iovec, and a printk of another CPU, whole under the
  console lock, can come between (PLAN.md, x-gate-chance-failures:
  t_job, t_fusebad, t_unix, each once in a gate). test/diff/run.sh
  takes this kernel's messages out by their whole formats wherever
  they stand (`own_lines`) before it reads a line; a new printk that
  can run under init= gets its format there. Both harnesses read
  only whole lines: the line a quit or a kill cut is left out (the
  boot test's no_fault still reads it, `whole_lines`).
- A judge whose work can outlast test/diff's settle on a loaded
  machine gets user/NAME.settle (its most seconds, then the reason;
  user/t_vmshare.settle): the boot ends at its "t: done" line past
  the default, so it costs nothing when quick. Do not cut its rounds
  without measuring the fault it was made for on the kernel before
  its mend. test/diff/judge_time.sh times a program's boots on each
  side; test/boot/cut_rate.sh counts the storm case's cut logs.
- Agreeing lines are not enough. test/diff/run.sh compared only the
  "t: " lines, and a kernel panic after the last of them passed
  (2026-11-15: t_thread held every thread place and the boot
  exercise's spawner panicked, PLAN.md X13). Both harnesses now fail
  a boot whose serial log has "panic:", "unhandled" or "halt"
  anywhere in a line, and show it (`kfault`): the differential test
  every program, on this kernel's side only; the boot test every
  case but selftest=div0, stop and overrun, which provoke a panic
  and check it by name. A test that means to reach a limit holds it
  long enough for the kernel's own users of it to meet it too.
- A panic seen once in test/diff is looped on this kernel alone,
  not through run.sh (which boots the reference kernel too): QEMU as
  `boot_lines` runs it (-smp 4, the pipe chardev, the program's
  .stdin fed at its .ready pattern, `-append init=/bin/NAME`), the
  run ended at "t: done" or the first `kfault` match, each log with
  a panic kept, the runs and panics counted (PLAN.md, v7: sh takes
  about six seconds a run alone, twenty with three loops and the
  gate's `make` on a four-core container; allow a minute before a
  run counts as stuck). Build each kernel with `make NOCHECK=1` in
  a `git worktree` of its own, one per commit or scratch patch, and
  copy kernel.bin, kernel.elf and initramfs.cpio out before the
  next build: a loop that reads build/ while a build rewrites it
  boots a mixture. A loop stopped by killing its shell leaves its
  QEMU running, four TCG threads that hold the CPUs for good
  (2026-11-15: six such, and a load of fifty): stop the process
  group, or kill the QEMUs older than a run.
- A race too rare to count is made likelier, not waited for: a
  scratch patch that widens the suspected window (a spin where the
  schedule needs an interrupt to land) and records each CPU's last
  act in per-CPU words, printed in the panic's own path (the check
  that panics, before its call), return addresses resolved by
  `llvm-addr2line -f -e kernel.elf`. The same patch, whole, is then
  the comparison between commits and the mend's test. Kept, it is a
  commit of its own on the commit it judges, tagged judge/<grain>,
  never a flag or a second kernel in the tree (PLAN.md, Decisions,
  "One kernel"; judge/pw1 is the pattern: its run.sh case first,
  with an _ONLY variable that stops after it). v7's spin
  alone gave 0 in 130; with the words' stores it gave about one in
  thirty: the timing is the patch's, so change neither half between
  the runs compared. A record a later act overwrites (the CPU's
  last switch) is not the act the handler interrupted: copy what
  is wanted into the handler's own word when it runs. Lines of
  other CPUs land inside one another; give each a prefix to grep.
- A differential program needs an image the gate's is not (links,
  for one): test/diff/run.sh boots INITRD= when it is set, so a
  script beside the program builds the image and runs the harness
  on that program alone (test/link/run.sh did, until F4f; test/
  README.md). A
  script that imports tools/mkinitrd.py sets
  sys.dont_write_bytecode, or tools/ gains a __pycache__.
- A file's operation sees no system call: read and write reach it in
  chunks of at most SYS_WRITE_MAX (files/rw.lean), and readv and
  writev are a read and a write an iovec (syscall/dispatch.lean). A
  file whose unit is the call (a frame) learns where a call begins
  from thread.sys_serial, counted by the entry glue
  (files/netdev_glue.c), and takes a write of up to PIPE_BUF whole
  through the pipe's stage (FILE_RECORD). A writev to such a file is
  gathered by the dispatcher into one write (syscall/dispatch.lean,
  `gather`, PLAN.md n1j2); a readv needs nothing, its iovecs being
  one call's chunks.
- A program that needs a system call the kernel lacks says which:
  the dispatcher's ENOSYS arm prints the number once (sys_enosys),
  which is how busybox's `read` was found to want poll.
- The reference kernel's pid 1 is in process group 0 and session 0
  (it inherits the kernel's own), so it is not a session leader and
  the console is nobody's controlling terminal: a shell run as init
  says "can't access tty; job control turned off" on both kernels.
  Job control wants `setsid -c sh` (busybox's setsid takes the
  terminal with TIOCSCTTY); the differential session does that for
  its job-control part (user/jobs.session).
- Three tick counts, three clocks: time/tick.c's ticks_read is every
  CPU's ticks together (n times as fast), ccb[0].ticks the boot CPU's
  (clock_gettime), and a sleep's timeout the sleeping CPU's own,
  which under QEMU can run ahead of the boot CPU's. A deadline in
  one and a wait in another ended a poll at once after a stop and a
  nanosleep up to a second early under load (2026-11-12); keep a
  deadline in ccb[0].ticks and wait again until it is reached
  (proc/sys.c, sleep_for; files/calls.c, poll_block).
- A line that reads what a handler recorded waits for the handler
  first: block the signal, wait for the event, unblock it (a pending
  signal is delivered as rt_sigprocmask returns), or sigsuspend.
  Reading right after the call that caused it raced on the reference
  kernel about once in ten runs (user/t_job.c, taken_chld).
- A child that is to read the terminal as the foreground group is
  told when it is one: the parent's tcsetpgrp, then the end of file
  of a pipe the child reads first (user/t_job.c, interrupt_child).
  Init's descriptor 0 is /dev/console, which the reference kernel
  exempts from job control and this one does not (syscall/ABI.md,
  "Not yet"): a read that got ahead of the hand-over blocked there
  and was refused here with EIO, the child being init's child in a
  group of its own (orphaned), and it exited where the typed ^C was
  to kill it: "t: intr 1 0 0" for "1 1 1", seen once in 26 runs and
  then not at all on a quiet machine. The typed ^C then went to
  init's own group, and killed pid 1 here (the reference kernel's
  init takes no signal it has no handler for), so the program
  stopped. An order between two processes that no call fixes is
  found by a sleep in the one that should be second, on both
  kernels (PLAN.md, j1), not by counting runs: the reference kernel
  can agree by an exemption the test did not mean to use.
- A differential program that makes a raw call passes every
  argument of syscall() as a long (`0L`, not `0`): the sixth goes on
  the stack, where an int fills half a word and the other half is
  whatever the last call left, here the upper half of a stack
  address. user/t_poll.c's pselect6 with "no sixth argument" passed
  a pointer into nowhere, EFAULT on both kernels unless the reference
  kernel's randomized layout happened to map it (2026-11-12: seen as
  an intermittent difference and taken for a kernel's order of
  checks; a probe with the argument spelled out agreed on both).
- A differential program computes every fact of a line before the
  printf: C does not fix the order a call's arguments are evaluated
  in, so `printf("%d %d", setsid(), errno == EPERM)` compares
  different things on different compilers, or on the same one.
- A terminal sends its signals after releasing its lock: proc_lock
  ranks above tty (concurrency/LOCKORDER), and the discipline once
  called proc under the tty lock. The check for a background read is
  asked before the tty lock for the same reason.
- QEMU puts a multiboot module (the initramfs, `-initrd`) right after
  the kernel image, so the module cuts the usable region the bump
  allocator used to carve the frame table from down to one page;
  boot_alloc.c (boot_bump_init) starts the bump past the module when
  the kernel's region ends at it. A boot with no `-initrd` panics by design.
- The CCB's owner-written part was exactly one 128-byte line; a field
  added there moves every later line, and the `_Static_assert`s on
  the line offsets in scheduler/ccb.h say so. Renumber them (the
  emitted code reaches fields by name, never by offset).
- phys_to_virt is the direct map and is empty until mmu_init_boot has
  loaded the kernel tables; before that a read through it faults
  silently (no IDT, triple fault, QEMU reboots). Static data and
  linker symbols translate with kernel_virt_to_phys, not virt_to_phys.
- A boot-time wait in ticks_read runs faster as CPUs start: it counts
  every CPU's ticks, so smp_start's "four ticks" grew shorter with
  each AP that came up and ticked, against the last AP to come up
  (b1, 2026-11-16).
  Wait in the boot CPU's own ccb[0].ticks, or better for an event,
  wait for the event's own word, bounded in polls. Under QEMU TCG
  2^26 polls of a word with PAUSE took about half a minute.
- A cross-call target that has not enabled its APIC never sees the
  IPI and the initiator waits for ever: an AP joins kernel_cpus
  (space_switch, in mmu_init_cpu) only after cpu_init_percpu.
- `make test` through the token-saving shell hook writes a truncated
  log; run `test/boot/run.sh build/kernel.bin` directly (or through
  `rtk proxy`) to read every check.
- macOS has no `timeout`; background QEMU and `kill` it.
- A new core lock class is two edits: its row in
  concurrency/LOCKORDER and its instance in concurrency/lockorder.c
  (enum core_class, its name and key, and core_class's address test);
  a core lock at an address core_class does not know panics the
  run-time check at its first acquire (devices/pci's pci_cfg_lock).
- QEMU's -kernel boot runs SeaBIOS first, which assigns every PCI
  BAR and interrupt line, so a scan at boot sees the firmware's
  addresses (`info pci` in the monitor after a -S start shows them
  unassigned).
- A .c and a .S with the same stem collide on the pattern rules; the
  C half of the context switch is ctxinit.c for that reason.
- build/initramfs.cpio depends on the root Makefile's USER_PROGS, not
  on every program the manifest names: an edit to a program outside
  that list (t_mmap.c, t_bss.c and most later ones) rebuilds its ELF
  and leaves the image as it was, so a boot runs the old program
  (2026-11-16, m1: a scratch run judged a fixed program by its old
  text). Add a new program to USER_PROGS, or remove the image.
- Objects depend on headers through -MMD; a stale .o after a header
  change means the .d files were deleted. `make clean` fixes it.
- clang rewrites `1 / x` as a compare-and-select; a deliberate #DE
  needs both operands volatile.
- QEMU's multiboot loader reads load_end - load_addr bytes; with a
  flat image from objcopy, set load_end_addr = 0 ("whole file").
- The QEMU monitor parses `pmemsave 0xb8000 4000 /var/...` as a
  division; the harness runs QEMU with cwd in its temp dir and passes
  a bare filename.
- The UART sends CR LF; the harness strips CR before grepping.
- A line the boot harness greps must reach the console in one
  write. init's writev sent "init: writev " and "works" as two, and
  a kernel thread's printk landed between them once in twelve boots
  (2026-11-11), and the spawner's in a later boot: the check now
  takes the line whole or in its two halves with any line between.
  The kernel does not make a writev to a terminal one write against
  other writers, as Linux does; that is owed, and until it is in, a
  test prints a line it will be judged by with one write.
- The boot harness's plain case waits for init's last line
  ("init: done", up to settle_max seconds) and not for a fixed time.
  init's exercise ends between 2.3 and 3.8 seconds into a boot on a
  four-core host, most of it the eight-process FPU check, and the
  fixed four-second run cut it short in three boots of forty
  (2026-11-11: "item 12 calls" and "init finishes" failing together
  is that). A case whose work has no fixed length names the line
  that ends it: `boot <cmdline> <pattern>`.
- A line printed by a thread that is not pinned names whatever CPU
  the thread was on. The serial and keyboard interrupt threads'
  lines come from the vmtest thread, which other CPUs steal; the
  harness wanted "cpu 0" and failed in five boots of sixty
  (2026-11-11), each log showing both lines whole with "cpu 1" or
  "cpu 2". printk holds the console lock for one message and every
  kernel printk ends its own line, so a kernel line is never cut;
  a failing exact-line check is the pattern's first suspect. The
  check now takes cpu [0-3].
- A boot exercise that checks a global count across a window in
  which other CPUs run is checking theirs too. The user-half
  selftest compared frame_nfree before the space and after its
  destroy while the busy threads, the spawner and the interrupt
  threads allocated, and panicked one frame short on another
  session's container (2026-11-11). It now marks each frame the
  space holds (its free-list link, which only frame_free writes) and
  checks each mark was overwritten by the destroy.
- A count of free frames from user space moves with the counting.
  t_bigmem's probes fork; every thread the kernel has ever had alive
  at once keeps a unit made for good (threads/INVARIANTS.md, "Thread
  cache"), so n1k2's "608 pages fewer after" was units and slab, not
  a leak (PLAN.md, m2). Ask the kernel: /dev/null's MEM_GETFRAMES
  (files/mem.h; user/t_frames.c reads it) gives frame_nfree and a
  census by owner tag, which at a quiet moment accounts for every
  managed frame. Rounds run back to back also hold the zombies the
  reaper has not freed (REAP_TICKS): wait that long before a count
  that is compared.
- A program that holds every frame must not need one after: a page
  it shares copy-on-write (a forked child's stack, the parent's after
  the fork) or a .bss page still on the zero frame takes a frame at
  its first write, and with none to be had the write kills it, which
  gives the memory back. user/t_hold.c's holders are vfork and exec,
  each a process of its own, and touch nothing they map. The boot
  exercise's lines are quiet under "init="; "reports" beside it keeps
  them for a case judged by them (2026-11-16, m4).
- An `if` the model states on an abstract type is decided classically
  (`Classical.propDecidable`); the same `if` written in a client module
  on `Fin n` or `Nat` picks the decidable-equality instance and is not
  the model's term, so a lemma stated with it does not rewrite the
  goal. State such lemmas on the machine's own terms, or prove the
  field in place with `↓reduceIte`, which is instance-agnostic
  (vm/space.lean, the switch steps; the `KPage` type of vm/kva.lean
  derives no `DecidableEq` for the same reason).
- A post-state a client module writes itself (a `let st1 := { st with
  root := fun S' => if S' = S then ... }` to feed a machine step) has
  the same instance problem the other way: on `Nat` the `if` picks
  `instDecidableEqNat` and is not the step's term. Write the machine's
  instance out, `@ite _ (S' = S) (Classical.propDecidable _) a b`
  (vm/space.lean, `create_step`).
- An `exact lemma rfl rfl (by ...)` whose `rfl`s should be fixed by
  the expected type can be elaborated argument-first, so a `rfl` for
  `c'.id = (s.cpu k).id` assigns `c' := s.cpu k` before the goal is
  looked at and the next argument fails to unify. Use `refine lemma
  ?_ ?_ ?_` and close the holes afterwards, or state the lemma's
  conclusion on the record `{ s with cpu := upd s.cpu k c' }` so the
  goal fixes `c'` (vm/space.lean, `liveOf_upd`, `sp_hl`).
- `intro` unfolds a definition to find a binder, so a per-pc closer
  that `intro`s the clauses of a structure destroys any clause whose
  conclusion is a `def` of a `∀`; vm/kva.lean states its page
  predicates as one-field structures so the closer leaves them whole.
- Thirteen tick lines a second scroll the VGA banner off in three
  seconds; VGA checks that need the banner use the div0 boot.
- QEMU emulates x2APIC under TCG only from 9.0. On a Linux box with
  no /dev/kvm and a distribution QEMU 8.x (Ubuntu 24.04), the plain
  boot panics "no x2APIC" and only the div0 case of `make test`
  passes; the proofs and the build are unaffected.
- Renumbering a proof family by a script (threads/life2_renum.py,
  time/callout_renum.py; PLAN.md, X12a) maps every integer in the
  moved range, an identifier's digits included, and that is wanted
  (`st_42`) and is also the trap: a name that ends in a zero and a
  digit loses the zero (`armed01` to `armed1`, `ph01` to `ph1`,
  beside a role `ph1` that already exists), "x86" becomes "x92", and
  a ranking's constants are distances, not pcs (time/callout_bound's
  `rk`: `48 - c.pc` is the segment's end plus one). The file still
  compiles where a name is mangled the same everywhere in it and
  fails only in the file that generates or cites it. Protect the
  names before the map, read the diff for every changed line that
  names no pc, and write a ranking again by hand.
- Do the family's work in a copy when another landing's gate is
  running: `lean -o` into a scratch directory with `LEAN_PATH` set to
  it and then to .lake/build/lib/lean compiles a module against the
  tree's oleans without lake, so the gate's tree is not touched and
  no second lake runs (one heavy lean at a time still).
- A function named `Instr.f` defined inside a module's namespace
  (`Scheduler.Sleepq.Instr.f`) is not found by `ins.f`: dot notation
  looks in `Model.Instr`, the type's own namespace, and the error is
  "Invalid field". Name it plainly and apply it (`zeroW ins`,
  scheduler/sleepq_kick.lean). And `rw [lemma (by ...)]` with the
  lemma's record left implicit rewrites the first match, which may
  be the other side's record: name it, or state the lemma as the
  inequality wanted (`hOf_zz`, `stale_zz`).
- model/clause_gen.py's `read_prog` wants a space after an
  instruction's name, so a listing with `.fence` is not read:
  scheduler/sleepq_regen.py replaces the reader with one that takes
  an instruction of no argument.
- A wait for another thread to finish something is a wait for that
  thread to run. callout_cancel waits for the timer thread to clear
  its running word; the function's wake makes its thread runnable
  at once, the timer thread yielded to it at the wake's
  preempt_enable, and the woken thread, on the same CPU, spun in
  its cancel for a slice against a thread that could not run (sleeps
  of 50 ticks took 55; PLAN.md, X12a (i), mended the same day). The
  model has no scheduler, so no theorem and no simulator of the
  program sees it: the proofs said the cancel returns only when the
  function has, and were right. Where code waits by spinning for a
  thread, say why that thread is running (another CPU; or preemption
  off across what is waited for), and keep it so.
- A check that wants one good line of many passes a kernel that is
  wrong most of the time. The boot test's "sleeper wakes on time"
  took one on-time round of six and hid that regression for four
  gates, until a boot had none; "sleeper mostly on time" now wants
  half. When a line is about a rate, test the rate.
- Preemption off does not make a sequence one step to an interrupt
  handler on the same CPU. space_switch wrote ccb.space and, three
  instructions later, cleared the CPU's bit in the old space's mask,
  with interrupts on under uaccess_enter; the eviction's cross-call
  handler reads ccb.space to decide whether its CPU is in the mask,
  landed between the two, and a space was destroyed with a CPU in
  its set (PLAN.md, v7b). The model's `load` is one step, so no
  theorem saw it. Where a handler reads per-CPU words that code
  outside it writes in more than one instruction, the writer masks;
  where a model's step is several instructions of trusted C, ask
  what an interrupt between them sees.
- A window of a few instructions is found by widening it, not by
  looping the test: a scratch build with a pause loop at the window
  (never committed) panicked in most runs where a loop of
  seventy-five had not. Under QEMU a pending interrupt is taken
  where a translation block ends, and a root load ends one: the
  instruction after a MOV to CR3 is a likelier place for a handler
  than its neighbours.
- A late line seen once after a change is compared with the kernel
  before it, booted as many times and in turn. X12c's first boots
  showed sleeper rounds of 78 and 80 ticks for 50 and the old kernel's
  six boots none; sixteen boots of each, alternating, had a 70 and an
  80 on the old kernel and nothing over 55 on the new: the host, under
  QEMU's four vCPUs. Instrument before theorizing (was the callout's
  function late, or the thread's run after its wake? two words in the
  glue said, and were taken out again), and count rounds, not boots.
- A partial renumbering sends a pc with no counterpart to a number no
  listing has (time/callout_renum.py's third map: 9000 + pc), so every
  line that still names one fails to compile and none is silently
  right for the wrong instruction.
- `revert a b c` puts the binders in the context's order, not the
  order written: name the `intro`s after the context.
- Compiling against the tree's oleans without lake (above): Lean
  resolves a module in the first LEAN_PATH root that has its package
  directory, so a scratch root that holds time/foo.olean hides the
  tree's time/. Link the tree's oleans of that directory into the
  scratch one first.
- A bound whose ranking reads a shared structure (a list's length
  from a cursor) needs the structure framed against every other CPU's
  step; one that reads the section's own CPU alone needs nothing
  (time/callout_bound.lean after X12c: `step_other`, one line, where
  `list_other` and its lemmas were three hundred). When a section's
  length can be made a function of its own locals (a batch count), the
  bound's proof shrinks with the bound.
- A ranking that reads a list another CPU may shrink (a pass's walk
  that a cancel unlinks from, time/callout_pass.lean, PLAN.md t1):
  do not re-run the step theorem for the frame. The invariant's lists
  are memory's (`list_is`, by `Chain.unique`), so one lemma over the
  step says the list is as it was, or lost one callout to the holder
  of its lock (`list_step`: a check of the text that only six pcs
  write a head or a link, then those six by hand, the unlinks by the
  step module's own `at_gap` and `unlink_lists`), and the rank is
  monotone in what it reads between sections (`prk_mono`). And look
  at the words the loop's exit reads before stating "it ends": the
  pass leaves when the hint is above the tick count, which fails at
  CALLOUT_NEVER, so the true statement has `ticks < CALLOUT_NEVER`.
- A module checked beside a running `make` (n1d): a bare `lean -j1
  -o DIR/files/x.olean files/x.lean` with `LEAN_PATH=DIR:.lake/
  build/lib/lean` runs no lake, so the workspace is not shared. The
  scratch DIR goes first: lean takes the first path entry that has
  the module's top directory, so once lake has built any `files.*`
  the scratch `files/` behind it is never looked at ("object file
  ... does not exist"). The .olean is thrown away; the gate's
  `make` proves the module again.
- `omega` gives up on a goal with a conjunct `True` ("No usable
  constraints found"). A closer that ends `simp only [...] <;>
  omega` meets one when two clauses come into force at one pc and
  the instruction makes one of them an `x = x`, which `simp only`
  closes to `True` by itself while leaving the other. State the
  second as an inequality (`c * 12 ≤ n`, not `n = c * 12`), or put
  the two in one clause whose facts the step does not make trivial
  (syscall/dispatch.lean, epoll_pwait's count).
- A `decide (K - x < y) = true` with a large literal `K` left by a
  branch is not opened by `simp at h` or `decide_eq_true_eq`
  (files/eventfd_inv.lean, the write's room test): take it apart
  by the term, `of_decide_eq_true h`, and `fun hx => h
  (decide_eq_true hx)` for the false arm.
- A program whose every write under its lock is an exchange has no
  plain store, and `Model.ReachT_storeFree` is then its whole
  x86-TSO proof (files/epoll.lean: a locked instruction a word
  written, on a path that is not hot). Count the stores before
  choosing a footprint proof.
- A dispatcher case's condition is one `.br`, however compound
  (`.and (on sysWait4) (.eq (.var "a3") (.lit 0))`). So a call
  whose arm must change can keep its arm for the old shape of its
  arguments, its condition narrowed, and take a second case for the
  new shape at the end of `cases`: no pc before the end moves, only
  the jumps to the end (w1: wait4 with a rusage, 1122 instructions
  to 1165, regen_proof.py and four clauses; no clause shifted).
- A differential program that poisons a structure and checks every
  word was written counts the kernel's words, not the library's:
  musl's struct rusage has sixteen reserved longs after the
  kernel's 144 bytes, which no kernel writes (user/t_wait.c).
- A judge edited after its first build is not in the initramfs
  again unless it is in the root Makefile's USER_PROGS:
  build/initramfs.cpio depends on that list, not on user/Makefile's
  (n1d: user/t_epoll.c rebuilt, the old one run, one line "still"
  differing). Add a new user program to both lists.
- A cloud container's checkout can be a shallow clone hundreds of
  commits behind origin, and `git status` then says "up to date"
  (u1c, 2026-11-16: 638 behind; the first fetch showed a "forced
  update" and no common ancestor). `git fetch --unshallow origin
  main` and a fast-forward before anything is read or built.
- A module compiled by hand beside a running `make` (`lake env lean
  -o DIR/files/x.olean`): put DIR first on LEAN_PATH. Once lake's
  build directory has a `files/` of its own, a path that lists it
  first answers "object file ... does not exist" for a module only
  DIR has.
- omega does not read a hypothesis whose type is `P → False`, though
  it reads `¬ P`: a branch's negated condition made by `replace hc
  := fun hx => hc (decide_eq_true hx)` has the first type. Ascribe
  it: `replace hc : ¬ _ := fun hx => ...` (files/fuse_step.lean,
  `fsplit`; the symptom was a counterexample that satisfied the
  very test the branch had refuted).
- A lemma whose conclusion is `P ((s.cpu j).l "uq")` for an implicit
  `P` does not unify with a goal (the argument is not a bound
  variable, so it is no pattern): state the conclusion with the
  goal's own shape and explicit parameters, and give `False` its
  own lemma (files/fuse_inv.lean, `h2_none`, `h2_selfF`). And a
  `(by simp [Role, hp])` argument about `s.cpu k` is elaborated
  before an implicit `k` is fixed: write `(k := k)`.
- A lock-free object whose every move is one compare-and-swap of
  one word (files/fuse.lean: a request slot's phase and unique id
  in a word). The invariant is three kinds of clause and one lemma
  a kind of step: a CPU that has the object to itself knows the
  word exactly (`Hold`), and two holders of one object are one CPU;
  a CPU that only waits on it knows the word within a set that the
  others' moves stay in (`SOwn`, `InS`); and every sleeper's clause
  is "the wait word is still what I read → what I saw still holds,
  or a wake is owed". Then a write of the word is one lemma
  (`Inv.write`) whose conditions are about the old and new values
  alone (no other holder: the old word has no holder's phase, or
  the writer is the holder; the move stays within a waiter's set
  and the writer now owes its wake; the readers' and the abort's
  conditions likewise), each closed by `omega` on the phases. 219
  instructions, 40 clauses, 17 writes by hand and 5 other cases;
  the step theorem builds in a minute. The daemon's id being
  arbitrary bytes, the check that it has no phase in it was found
  by writing the simulator's adversary first (files/fuse_sim.py,
  `nocheck`): a compare-and-swap of `id + SENT` passes for the
  request in another phase when the id is a phase off.
- A file operation is not told its call's whole count, only a chunk
  (files/rw.lean): where a rule is about the call (FUSE's smallest
  read buffer), the count is in the thread's saved user frame
  (user_frame, thread.sys_nr), and a readv's is its iovecs' sum
  (files/fuse_glue.c, call_room).
- Timing a boot while Lean builds on the same machine misleads: a
  cross-call's initiator polls until each target has answered, and
  under QEMU a target vCPU answers when the host runs it, so
  whatever cross-calls often is slow beside a build and not alone.
  Between m5 and m5b (both 2026-11-16) a first write to an untouched
  anonymous page was such a call, and with two lean processes beside
  four vCPUs on four cores t_gotimers took from 3 to 37 s on the
  kernel that took 3 s alone; since m5b a first touch makes none and
  it takes 2 to 4 s there (PLAN.md, m5b, has the runs). What still
  cross-calls for user memory: the unmap or MADV_DONTNEED of written
  pages, a fork's write-protect, and the write of a page that was
  read first. Time the differential test on a quiet machine, as the
  gate runs it (after `make`, chained), before reading a slow boot
  as a kernel's fault.
- A judge that fills memory (m3). The boot exercise's kernel threads
  run on beside init, and its frame_round panics "frame_alloc: out
  of frames" (arch/x86_64/boot/start.c) the moment a program holds
  every frame, however it came by them: keep a differential program
  clear of exhaustion, and read the panic's text before blaming the
  path under test. A child that has taken every frame cannot report
  through a new pipe page, and its first write to a stack page it
  still shares with its parent kills it (the copy has no frame):
  have it touch its stack and print once before it starts.
- Free memory read from user space is the kernel's own count
  (/dev/null's MEM_GETFRAMES, m2), and since PLAN.md's m5 nothing
  else is: a mapping takes no frame, so a child that maps until it
  is refused (t_bigmem's old probe) counts nothing. user/t_range.c
  and user/t_anonmem.c read it when two reads agree; a test that
  wants memory short has a child write and hold all but a few
  hundred of the frames counted (user/t_oom.c's `hold`). Writing
  until the kernel kills the writer also counts (a second under QEMU
  for 128 MB, less USER_FRAME_RESERVE), and is what the reference
  kernel's OOM killer would answer too.
  A store a test means to fault must be
  to a volatile object: the compiler drops a dead store to a static
  array, and the failure armed for it then falls on the parent's next
  write to a page it shares with the child (seen in a scratch build).
  Scattered mappings are a reservation each (mmap PROT_NONE, mprotect
  a page, munmap): MAP_FIXED into one reservation splits it, and a
  group holds USER_RESERVE_MAX pieces.
- The `--memory=6144` cap is checked only at some allocations: a
  lean on files/epoll_wake_step.lean grew to 13.9 GB resident and
  was killed by the kernel (exit 137) without the "excessive
  memory" stop. The cause was one case: a generic closer's
  `simp_all`, tried first, over a context grown by six clauses
  (240 s and 5 GB at pc 208 alone). Find such a case in a scratch
  copy with every window but one, then every case but a range,
  replaced by `sorry`; then try the targeted closer first, guarded
  by its pc (`guard_hyp hp : (s.cpu k).pc = 208`), so the generic
  one is not run where it is slow (e2).
- A closer whose last resort is `simp_all` must not be given every
  clause. files/mtabd_inv.lean's count closer first took all 55 of
  the stepping CPU's clauses apart into the context (`kfacts`) and
  then ran `repeat' split` and `omega | simp_all` on an equation of
  counts: omega does not rewrite one atom by an equation between
  locals, so `simp_all` ran, over fifty implications with their pc
  ranges unreduced, and a window of twenty pcs passed 10 GB and did
  not end. Bring in by name the dozen clauses a count's step reads,
  cut them at the pc, and try `subst_vars; omega` before
  `simp_all`: a second a pc (u1b).
- A `.call "text" .skip` prints its text and compiles to no
  instruction, and a call's text can change while its body's
  instructions stay: files/vnode.lean's walk crosses a mount by
  other functions since u1b (`mount_up`, `mount_down`, under a
  lock in another module) with four instructions changed in kind
  and no pc moved, because the model's body for the new call (any
  vnode, its count incremented) has the old body's shape. Before
  renumbering a family for a changed call, ask what the caller's
  model needs of the callee, and whether a body of the old shape
  says it.
- `decide` on `∀ pc, pc < N → pc ≠ a → pc ≠ b → pc ≠ c → pc ≠ d →
  fact` fails to synthesize its `Decidable` instance where the same
  with two `≠` worked (files/epoll_wake.lean's `sgen_writers`): state
  it as `∀ pc, pc < N → (pc = a ∨ ... ∨ pc = d) ∨ fact` and derive
  the curried form by `omega` (files/epoll_keep.lean,
  `used_writers`) (e3).
- A differential judge of a race: keep the waiter scanning (an
  eventfd always ready, level-triggered, beside what is raced), or
  its scans seldom meet the other thread's steps; and wait for the
  other thread with `sched_yield()`, not `usleep(100)`, which sleeps
  a tick here: 2000 rounds of user/t_epoll.c's re-add took over a
  minute so, and the boot's 12 s were spent (e3).
- Instructions inserted into a program whose proofs name pcs: shift
  every pc literal past the insertion by a script (names that end in
  a pc too, `u139`, `w_a169`), insert the new cases, and take the
  new `prog_eq` listing from `progEqSource`, not from a rewrite of
  the old one: a regex that moved the jumps' targets missed
  `.br .tt N` (e2). The ranges then need reading where an endpoint
  sits at the insertion.
- An invariant with an equation in it that another program breaks
  (files/mtabd_inv.lean's `Inv`: the count's equation, and a walker
  on another CPU that takes and puts references of its own). Before
  proving the rest again without the equation, read whether the
  rest reads the equation's words at all. Where it does not, the
  step theorem serves as it is: take it of the same state with
  those words recomputed so that the equation holds, and show that
  the instruction does to the real state what it does to that one
  but for those words and the locals they are read into
  (files/mtabd_free.lean, `Inv0_step`: three hundred lines beside a
  step theorem of nine hundred, no instruction argued again; u1b3).
  What has to be decided of the program: which locals a read of
  those words lands in, and that no clause reads them at the pc
  after.
- A second program's CPUs in one `Sys` with a family whose clauses
  are by pc: show the family's invariant of a view in which those
  CPUs are halted past the family's last instruction (every guard
  false), not of the state (files/walk_run.lean, `mview`); a step
  of the family's own CPUs commutes with the view (`step_view`).
- Shifting pcs by a script: a field projection (`h.p303`) is not
  the token the field's declaration is; give the regex both.
