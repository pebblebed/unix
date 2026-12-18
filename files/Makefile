# Lockstep build for the files directory's proved modules: the user
# copies (rw.lean -> rw.c, with the proof-only rw_ledger.lean named in
# the lake build line), the memory devices (mem.lean -> mem.c, with
# the proof-only mem_tso.lean named in the lake build line) and
# the descriptor tables (fdg.lean, the table that grows on demand,
# -> fd.c; PLAN.md, c26 and c26b) are proved, emitted and checked.
# fdg.lean has the program and invariant, with fdg_lem.lean,
# fdg_data.lean, fdg_step.lean, fdg_w1..14.lean and fdg_inv.lean the
# step theorem and what is read off it; fdg_view.lean,
# fdg_vstep.lean, fdg_v1..7.lean and fdg_vinv.lean the simulation of
# the program with its slots in storages onto the one the invariant
# is over; fdg_cinv.lean the lock's real bodies under it
# (fdg_lend.lean, and beside their own files fscontext_lend.lean,
# tmpfs_held_lend.lean, calls_fdg_lend.lean,
# calls_fdg_inv_lend.lean, fdg_thm_lend.lean, vcount_lend.lean and
# unmasked_lend.lean: the same of the LENDING lock's bodies,
# PEB-1099, S4b, proof only, named on the lake build lines);
# fdg_foot.lean the footprint argument under x86-TSO, of any program
# with the table's text in it, over fdg_tso_data.lean and
# fdg_tso_chk.lean, and fdg_tso.lean that argument of the program
# with the lock's bodies, over fdg_tso_key.lean (the data and the
# key are written by fdg_tso_regen.py); fdg_thm.lean what
# Guarantees.lean cites; fd_gen.lean prints fd.c from fdg.lean's
# operations and imports fdg_tso.lean. files/fdg_sim.py is the
# simulator, run by hand.
# The filesystem contexts likewise (fscontext.lean with
# fscontext_data.lean, fscontext_step.lean, fscontext_w1..2.lean,
# fscontext_inv.lean and fscontext_tso.lean -> fscontext.c), and the
# references to vnodes and to open files (vnode.lean with
# vnode_data.lean, vnode_step.lean, vnode_w1..8.lean and
# vnode_inv.lean -> vnode.c). The two modules' shares of a vnode's
# count joined (vcount.lean with vcount_model.lean, vnode_gauge.lean,
# fscontext_gauge.lean, vcount_step.lean, vcount_inv.lean and
# vcount_c.lean) are proof only, named in vnode's lake build line,
# and so is vnode_path.lean (where vfs_path_of stops and what it
# answers, a mount's root, the walk up's end: more of the same
# program's locals by pc, beside vnode_inv.lean's invariant).
# What the walk reads of a path's text (path.lean -> path.c) is
# emitted and checked likewise.
# The pipe's operations (pipe2.lean with its proof modules -> pipe.c)
# likewise, and the descriptor calls' get, use, put (fdcall.lean ->
# fdcall.c: sys_read, sys_write, sys_getdents64, sys_lseek, sys_fstat,
# sys_ioctl; the proof-only calls_fdg.lean, calls_fdg_tab.lean and
# calls_fdg_sim.lean, those six, sys_close, sys_dup, sys_fcntl and
# sys_pipe2's three joined to fdg.lean's invariant, calls_fdg_ci.lean
# the same of the program with its slots in storages,
# calls_fdg_inv.lean with calls_fdg_inv_tab.lean the same over the
# lock's real bodies, and calls_fdg_tso.lean those under x86-TSO,
# named in its lake build line; calls_fdg_tab.lean's map's last part
# is printed by calls_fdg_phi.py), and the vnode
# calls' (vncall.lean -> vncall.c: sys_stat, sys_faccessat,
# sys_readlinkat; the proof-only calls_vn.lean, calls_vn_tab.lean
# and calls_vn_sim.lean, the calls that take a vnode joined to
# vnode.lean's invariant, and calls_vn_path.lean, vnode_path.lean's
# PathOK of the same program, named in its lake build line with
# model/Erase.lean, their bridge to x86-TSO, and with the proof-only
# unmasked.lean (PLAN.md, x-tmpfs-busy: no emitted program of this
# layer writes the interrupt flag, and no stub's names a lock or a
# file), which reads this directory's listings and the stubs'; the
# literals of calls_vn_tab.lean are written by calls_vn_phi.py),
# and the calls on
# the descriptor table (fdtab.lean -> fdtab.c: sys_close, sys_dup,
# sys_dup2, sys_dup3), the calls on the working directory
# (cwdcall.lean -> cwdcall.c: sys_getcwd, sys_chdir), sys_fcntl
# (fcntl.lean -> fcntl.c), sys_openat (opencall.lean -> opencall.c),
# sys_pipe2 (pipe2call.lean -> pipe2call.c), poll's and ppoll's
# scan of the caller's pollfds (pollscan.lean -> pollscan.c:
# poll_scan_user), and the path calls'
# get (resolve.lean -> resolve.c: start_dir, resolve), and the
# eventfd's operations (eventfd.lean with eventfd_inv.lean, its
# invariant, step theorem and x86-TSO form -> eventfd.c), and the
# epoll's (epoll.lean with epoll_inv.lean -> epoll.c: epoll_ctl_slot,
# epoll_wait_user), and the frame descriptor's (netdev.lean with
# netdev_inv.lean and netdev_step.lean, its invariant and step
# theorem -> netdev.c: /dev/net0's open count, wait and wake), and
# the FUSE connection's (fuse.lean with fuse_inv.lean and
# fuse_step.lean, its invariant and step theorem -> fuse.c: a
# request's send, a daemon's read and reply, the abort; the step
# theorem's windows are written by fuse_mkstep.py, and fuse_sim.py
# is the program on executions, run by hand), and mount's data string
# for the type "fuse" (fuse_opts.lean with fuse_opts_run.lean, the
# proof that it reads inside its length and ends -> fuse_opts.c),
# and for the type "tmpfs" (tmpfs_opts.lean with tmpfs_opts_run.lean,
# the same two theorems, plus tmpfs_opts_answer.lean for the result -> tmpfs_opts.c),
# and a FUSE daemon's replies read (fuse_reply.lean with
# fuse_reply_run.lean, the proofs that each reader stays inside the
# reply and the directory walk ends -> fuse_reply.c), and a FUSE
# mount's node table (fuse_node.lean with fuse_node_inv.lean,
# fuse_node_step.lean and fuse_node_thm.lean, its invariant, step
# theorem and what they say of a run -> fuse_node.c: fnode_get,
# fnode_evict).
# vfs.c, fd_alloc.c, pipe_alloc.c,
# eventfd_alloc.c, epoll_alloc.c, netdev_glue.c, fuse_glue.c,
# fuse_mount.c, fuse_vnops.c, mountcall.c,
# fscontext_alloc.c, initramfs.c, memdev.c and consdev.c are trusted C
# built by the root Makefile's pattern rule.
ROOT := ..
include $(ROOT)/mk/flags.mk

# One recipe at a time, under -j too: two lake processes must not run
# at once in one workspace (lake has no lock), and check reads the
# files the rules above write.
.NOTPARALLEL:

RWGEN  := $(ROOT)/.lake/build/bin/rw_gen
MEMGEN := $(ROOT)/.lake/build/bin/mem_gen
FDGEN  := $(ROOT)/.lake/build/bin/fd_gen
FSGEN  := $(ROOT)/.lake/build/bin/fscontext_gen
VNGEN  := $(ROOT)/.lake/build/bin/vnode_gen
PGEN   := $(ROOT)/.lake/build/bin/path_gen
KGEN   := $(ROOT)/.lake/build/bin/pack_gen
MTGEN  := $(ROOT)/.lake/build/bin/mtab_gen
MDGEN  := $(ROOT)/.lake/build/bin/mtabd_gen
TDGEN  := $(ROOT)/.lake/build/bin/tmpfs_dir_gen
THGEN  := $(ROOT)/.lake/build/bin/tmpfs_held_gen
TPGEN  := $(ROOT)/.lake/build/bin/tmpfs_pages_gen
RECLAIMGEN := $(ROOT)/.lake/build/bin/reclaim_gen
IGEN   := $(ROOT)/.lake/build/bin/ifs_gen
PIGEN  := $(ROOT)/.lake/build/bin/pipe2_gen
EFGEN  := $(ROOT)/.lake/build/bin/eventfd_gen
SKGEN  := $(ROOT)/.lake/build/bin/sock_gen
FLGEN  := $(ROOT)/.lake/build/bin/flight_gen
UNGEN  := $(ROOT)/.lake/build/bin/unixname_gen
EPGEN  := $(ROOT)/.lake/build/bin/epoll_gen
NDGEN  := $(ROOT)/.lake/build/bin/netdev_gen
FUGEN  := $(ROOT)/.lake/build/bin/fuse_gen
FOGEN  := $(ROOT)/.lake/build/bin/fuse_opts_gen
TOGEN  := $(ROOT)/.lake/build/bin/tmpfs_opts_gen
FRPGEN := $(ROOT)/.lake/build/bin/fuse_reply_gen
FNDGEN := $(ROOT)/.lake/build/bin/fuse_node_gen
FCGEN  := $(ROOT)/.lake/build/bin/fdcall_gen
VCGEN  := $(ROOT)/.lake/build/bin/vncall_gen
FTGEN  := $(ROOT)/.lake/build/bin/fdtab_gen
CWGEN  := $(ROOT)/.lake/build/bin/cwdcall_gen
FNGEN  := $(ROOT)/.lake/build/bin/fcntl_gen
OCGEN  := $(ROOT)/.lake/build/bin/opencall_gen
P2GEN  := $(ROOT)/.lake/build/bin/pipe2call_gen
PSGEN  := $(ROOT)/.lake/build/bin/pollscan_gen
RSGEN  := $(ROOT)/.lake/build/bin/resolve_gen
WDIFF  := $(ROOT)/.lake/build/bin/walk_diff
VDIFF  := $(ROOT)/.lake/build/bin/vnode_diff
MODEL  := $(ROOT)/model/Lang.lean $(ROOT)/model/Print.lean $(ROOT)/model/Sem.lean \
          $(ROOT)/model/Tactics.lean $(ROOT)/lakefile.toml $(ROOT)/lean-toolchain

FDLEAN := fdg.lean fdg_lem.lean fdg_data.lean fdg_step.lean fdg_w1.lean fdg_w2.lean fdg_w3.lean fdg_w4.lean fdg_w5.lean fdg_w6.lean fdg_w7.lean \
          fdg_w8.lean fdg_w9.lean fdg_w10.lean fdg_w11.lean fdg_w12.lean fdg_w13.lean fdg_w14.lean fdg_inv.lean \
          fdg_view.lean fdg_vstep.lean fdg_v1.lean fdg_v2.lean fdg_v3.lean fdg_v4.lean fdg_v5.lean fdg_v6.lean fdg_v7.lean fdg_vinv.lean fdg_cinv.lean fdg_ctab.lean \
          fdg_tso_data.lean fdg_tso_chk.lean fdg_tso_key.lean fdg_foot.lean fdg_tso.lean \
          fdg_thm.lean fdg_thm_lend.lean fd_gen.lean $(ROOT)/model/DRF.lean $(ROOT)/model/Lag.lean \
          $(ROOT)/model/Frame.lean $(ROOT)/model/Clause.lean $(ROOT)/model/Trie.lean \
          $(ROOT)/model/Count.lean $(ROOT)/model/Refine.lean $(ROOT)/model/Chain.lean \
          $(ROOT)/concurrency/adaptive.lean $(ROOT)/concurrency/adaptive_spec.lean

FSLEAN := fscontext.lean fscontext_data.lean fscontext_step.lean fscontext_w1.lean fscontext_w2.lean \
          fscontext_reach.lean fscontext_inv.lean fscontext_set.lean fscontext_lend.lean fscontext_tso.lean fscontext_umask.lean fscontext_gen.lean \
          $(ROOT)/model/Count.lean $(ROOT)/model/Refine.lean $(ROOT)/model/DRF.lean \
          $(ROOT)/model/Lag.lean $(ROOT)/model/Frame.lean $(ROOT)/model/Clause.lean \
          $(ROOT)/concurrency/adaptive.lean $(ROOT)/concurrency/adaptive_spec.lean

VNLEAN := wcount.lean vnode.lean vnode_data.lean vnode_step.lean vnode_w1.lean vnode_w2.lean vnode_w3.lean vnode_w4.lean \
          vnode_w5.lean vnode_w6.lean vnode_w7.lean vnode_w8.lean vnode_inv.lean vnode_path.lean vnode_gen.lean $(ROOT)/model/Count.lean $(ROOT)/model/TSO.lean \
          $(ROOT)/model/Frame.lean $(ROOT)/model/Clause.lean $(ROOT)/model/Progress.lean

VCLEAN := vcount_model.lean vnode_gauge.lean fscontext_gauge.lean vcount.lean vcount_step.lean \
          vcount_inv.lean vcount_c.lean vcount_lend.lean $(ROOT)/concurrency/adaptive_gate2.lean $(ROOT)/model/Sim.lean

PLEAN  := path.lean path_gen.lean path_run.lean naming.lean alone.lean walk_last.lean walk.lean walk_text.lean \
          walk_j.lean walk_jp.lean walk_facts.lean walk_own.lean walk_inv.lean walk_same.lean

PILEAN := pipe2.lean pipe2_lock.lean pipe2_life.lean pipe2_life_step.lean pipe2_safe.lean \
          pipe2_recs.lean pipe2_ring.lean pipe2_ring_step.lean pipe2_bytes.lean pipe2_wake.lean \
          pipe2_wake_step.lean pipe2_wakeup.lean pipe2_sleepq.lean \
          pipe2_tso.lean pipe2_bound.lean pipe2_gen.lean \
          pipe2_c_tso.lean pipe2_c.lean pipe2_c_lend.lean $(ROOT)/model/Call.lean \
          $(ROOT)/concurrency/adaptive_contract.lean $(ROOT)/concurrency/adaptive_gate2.lean \
          $(ROOT)/concurrency/lendlock2_apart.lean \
          $(ROOT)/model/Count.lean $(ROOT)/model/DRF.lean $(ROOT)/model/Refine.lean \
          $(ROOT)/concurrency/adaptive.lean $(ROOT)/concurrency/adaptive_spec.lean \
          $(ROOT)/concurrency/adaptive_outlive.lean

all: rw.o mem.o fd.o fscontext.o vnode.o path.o pack.o mtab.o mtabd.o tmpfs_dir.o tmpfs_held.o tmpfs_pages.o ifs.o reclaim.o pipe.o fdcall.o vncall.o fdtab.o cwdcall.o fcntl.o \
     opencall.o pipe2call.o resolve.o pollscan.o eventfd.o sock.o epoll.o netdev.o fuse.o fuse_opts.o tmpfs_opts.o \
     fuse_reply.o fuse_node.o flight.o unixname.o

$(RWGEN): rw.lean rw_gen.lean rw_ledger.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build rw_gen files.rw_ledger

# The pipe (pipe2.lean with its invariant's layers: pipe2_lock.lean,
# whose tables files/pipe2_roles.py computes; pipe2_life.lean and
# pipe2_life_step.lean, whose tables files/pipe2_life_tables.py computes
# and checks; pipe2_safe.lean, where concurrency/adaptive_outlive.lean,
# the lock's lifetime hypothesis, is proved of it; pipe2_recs.lean,
# pipe2_ring.lean, pipe2_ring_step.lean and pipe2_bytes.lean, whose
# clauses files/pipe2_ring_tables.py checks on executions and prints;
# pipe2_wake.lean, pipe2_wake_step.lean and pipe2_wakeup.lean, whose
# clauses files/pipe2_wake_tables.py checks and prints;
# pipe2_sleepq.lean, the join with the sleep queue;
# pipe2_tso.lean, the same under x86-TSO, which pipe2_gen imports;
# pipe2_bound.lean, the section's bound, and pipe2_c.lean with
# pipe2_c_tso.lean, the carry through the lock contract, and
# pipe2_c_lend.lean, the carry at the kernel's lock, named here)
# -> pipe.c; pipe_alloc.c and pipe_prims.h are trusted. The "2" is the
# second program's, which replaced the first (PLAN.md, p3, step 2c).
$(PIGEN): $(PILEAN) $(MODEL)
	cd $(ROOT) && $(LAKE) build pipe2_gen files.pipe2_bound files.pipe2_sleepq files.pipe2_c files.pipe2_c_lend

$(MEMGEN): mem.lean mem_tso.lean mem_gen.lean $(MODEL) $(ROOT)/model/Lag.lean
	cd $(ROOT) && $(LAKE) build mem_gen files.mem_tso

$(FDGEN): $(FDLEAN) $(MODEL)
	cd $(ROOT) && $(LAKE) build fd_gen files.fdg_cinv files.fdg_tso files.fdg_thm files.fdg_lend files.fdg_thm_lend

rw.c: $(RWGEN)
	$(RWGEN) > $@.tmp && mv $@.tmp $@

mem.c: $(MEMGEN)
	$(MEMGEN) > $@.tmp && mv $@.tmp $@

fd.c: $(FDGEN)
	$(FDGEN) > $@.tmp && mv $@.tmp $@

$(FSGEN): $(FSLEAN) $(MODEL)
	cd $(ROOT) && $(LAKE) build fscontext_gen files.fscontext_tso files.fscontext_lend

fscontext.c: $(FSGEN)
	$(FSGEN) > $@.tmp && mv $@.tmp $@

$(VNGEN): $(VNLEAN) $(VCLEAN) $(FSLEAN) $(MODEL)
	cd $(ROOT) && $(LAKE) build vnode_gen files.wcount files.vcount_c files.vnode_path files.vcount_lend

vnode.c: $(VNGEN)
	$(VNGEN) > $@.tmp && mv $@.tmp $@

$(PGEN): $(PLEAN) vnode.lean vcount_model.lean mtab.lean mtab_run.lean ifs.lean $(MODEL) $(ROOT)/model/Seq.lean
	cd $(ROOT) && $(LAKE) build path_gen files.path_run files.naming files.walk_inv files.walk_same

path.c: $(PGEN)
	$(PGEN) > $@.tmp && mv $@.tmp $@

# files/walk.lean's program against vnode.c (test/walk_diff/run.py,
# PLAN.md g6b): the model by its own step, the C built for the host.
$(WDIFF): walk.lean $(ROOT)/test/walk_diff/Model.lean $(PLEAN) $(MODEL)
	cd $(ROOT) && $(LAKE) build walk_diff

# files/vnode.lean's readings of vfs.c against vfs.c (test/vnode_diff/
# run.py, PLAN.md g6d): the terms by their own step, vfs.c's functions
# copied out and built for the host.
$(VDIFF): vnode.lean $(ROOT)/test/vnode_diff/Model.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build vnode_diff

$(KGEN): pack.lean pack_gen.lean $(MODEL) $(ROOT)/model/Seq.lean
	cd $(ROOT) && $(LAKE) build pack_gen

pack.c: $(KGEN)
	$(KGEN) > $@.tmp && mv $@.tmp $@

$(MTGEN): mtab.lean mtab_gen.lean mtab_boot.lean mtabd.lean mtabd_inv.lean mtabd_step.lean mtabd_thm.lean \
          mtabd_lin.lean mtabd_free.lean walk_env.lean walk_inst.lean walk_run.lean parent.lean parent_inv.lean $(PLEAN) $(MODEL) $(ROOT)/model/Seq.lean
	cd $(ROOT) && $(LAKE) build mtab_gen files.mtab_boot files.walk_env files.walk_inst files.parent files.parent_inv files.walk_run

mtab.c: $(MTGEN)
	$(MTGEN) > $@.tmp && mv $@.tmp $@

# The mount table after boot: its four operations under the mount
# lock, the invariant, its step theorem (mtabd_step.lean, written by
# mtabd_mkstep.py from mtabd_custom.py) and what they say of a run
# (mtabd_thm.lean, which mtabd_gen imports) -> mtabd.c; the lock, the
# records' pool, mount_busy and the callers (vfs_mount, vfs_umount)
# are vfs.c's, trusted. The proof-only mtabd_lin.lean, the unlocked
# reader's answer as the table's at one instant, is named in the lake
# build line.
$(MDGEN): mtabd.lean mtabd_inv.lean mtabd_step.lean mtabd_thm.lean mtabd_gen.lean mtabd_lin.lean mtabd_free.lean $(MODEL) \
          $(ROOT)/model/Cut.lean $(ROOT)/model/Count.lean $(ROOT)/model/TSO.lean $(ROOT)/model/Frame.lean \
          $(ROOT)/concurrency/adaptive_spec.lean
	cd $(ROOT) && $(LAKE) build mtabd_gen files.mtabd_lin files.mtabd_free

mtabd.c: $(MDGEN)
	$(MDGEN) > $@.tmp && mv $@.tmp $@

# The tmpfs's two programs (PLAN.md, w2b): a directory's list of
# names under the name lock (tmpfs_dir.lean), and a file's index of
# its frames under its node's lock (tmpfs_pages.lean), each with its
# invariant, its step theorem (_step.lean, written by its _mkstep.py
# from its _custom.py) and what they say of a run (_thm.lean, which
# the generator imports) -> tmpfs_dir.c, tmpfs_pages.c; the locks,
# the records, the frames and the vnode operations over the two are
# tmpfs.c's, trusted. The proof-only tmpfs_path.lean, a create and an
# unlink by path joined to the walk to the parent (parent_inv.lean's
# parent_arrives), is named in the directory's lake build line.
# The count of a tmpfs's nodes in use (PLAN.md, x-tmpfs-busy and
# x-tmpfs-held-emit): tmpfs_held.lean's three functions with the
# callers as their test, its invariant by sums (tmpfs_held_inv.lean),
# the step theorem (tmpfs_held_step.lean, tmpfs_held_w1.lean to
# _w6.lean), the theorems (tmpfs_held_thm.lean, which the generator
# imports) and the same at the lock's real bodies (the proof-only
# tmpfs_held_c.lean, named in the lake build line) -> tmpfs_held.c.
# tmpfs_held_sim.py reads the listing and the invariant's clauses
# from the Lean text; `check` runs its mutants and its two schedules
# by hand (two seconds), its random runs are by hand.
# tmpfs_remount_sim.py runs the writer-open protocol under x86-TSO
# (PEB-1109) and checks the page and name limits beside charges,
# returns, mixed remounts and statfs (PEB-1196). Run the directed
# and random schedules and require every mutant to fail.
TMPDEPS := $(MODEL) $(ROOT)/model/Cut.lean $(ROOT)/model/Count.lean $(ROOT)/model/TSO.lean \
           $(ROOT)/model/Chain.lean $(ROOT)/concurrency/adaptive_spec.lean
$(TDGEN): tmpfs_dir.lean tmpfs_dir_inv.lean tmpfs_dir_w1.lean tmpfs_dir_w2.lean tmpfs_dir_w3.lean tmpfs_dir_w4.lean \
          tmpfs_dir_step.lean tmpfs_dir_thm.lean tmpfs_dir_rename.lean tmpfs_dir_rename_thm.lean \
          tmpfs_dir_rename_check.lean tmpfs_dir_gen.lean \
          tmpfs_path.lean parent.lean parent_inv.lean $(TMPDEPS)
	cd $(ROOT) && $(LAKE) build tmpfs_dir_gen files.tmpfs_path

tmpfs_dir.c: $(TDGEN)
	$(TDGEN) > $@.tmp && mv $@.tmp $@

$(THGEN): tmpfs_held.lean tmpfs_held_inv.lean tmpfs_held_step.lean tmpfs_held_w1.lean tmpfs_held_w2.lean \
          tmpfs_held_w3.lean tmpfs_held_w4.lean tmpfs_held_w5.lean tmpfs_held_w6.lean tmpfs_held_thm.lean \
          tmpfs_held_c.lean tmpfs_held_lend.lean tmpfs_held_gen.lean $(TMPDEPS) $(ROOT)/model/Lag.lean $(ROOT)/model/Refine.lean
	cd $(ROOT) && $(LAKE) build tmpfs_held_gen files.tmpfs_held_c files.tmpfs_held_lend

tmpfs_held.c: $(THGEN)
	$(THGEN) > $@.tmp && mv $@.tmp $@

$(TPGEN): tmpfs_pages.lean tmpfs_pages_inv.lean tmpfs_pages_step.lean tmpfs_pages_step2.lean \
          tmpfs_pages_step3.lean tmpfs_pages_thm.lean page_cache.lean tmpfs_pages_gen.lean \
          $(TMPDEPS)
	cd $(ROOT) && $(LAKE) build tmpfs_pages_gen files.page_cache

tmpfs_pages.c: $(TPGEN)
	$(TPGEN) > $@.tmp && mv $@.tmp $@

$(RECLAIMGEN): reclaim.lean reclaim_gen.lean $(ROOT)/memory_management/page_alloc/share.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build reclaim_gen

reclaim.c: $(RECLAIMGEN)
	$(RECLAIMGEN) > $@.tmp && mv $@.tmp $@

reclaim.o: reclaim.c
	$(CC) $(CFLAGS) -c $< -o $@

$(IGEN): ifs.lean ifs_gen.lean path.lean path_run.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build ifs_gen

ifs.c: $(IGEN)
	$(IGEN) > $@.tmp && mv $@.tmp $@

pipe.c: $(PIGEN)
	$(PIGEN) > $@.tmp && mv $@.tmp $@

# Descriptors in flight: the three operations on a cell of a local
# socket's message, their invariant and step theorem (flight_inv.lean,
# which flight_gen imports) -> flight.c; unix_glue.c, their caller,
# is trusted.
$(FLGEN): flight.lean flight_inv.lean flight_gen.lean $(MODEL) $(ROOT)/model/Cut.lean $(ROOT)/model/TSO.lean $(ROOT)/model/Count.lean
	cd $(ROOT) && $(LAKE) build flight_gen

flight.c: $(FLGEN)
	$(FLGEN) > $@.tmp && mv $@.tmp $@

# The names of local sockets and their listeners' queues: the eight
# operations on the pool of name records under the name lock, the
# invariant, its step theorem (unixname_step.lean, written by
# unixname_mkstep.py from unixname_custom.py) and what they say of a
# run (unixname_thm.lean, which unixname_gen imports) -> unixname.c;
# the lock is the adaptive lock's by its specification; the
# pool's storage, the comparison of names and the wake are
# unix_glue.c's (unixname_prims.h), trusted.
$(UNGEN): unixname.lean unixname_inv.lean unixname_step.lean unixname_thm.lean unixname_gen.lean $(MODEL) \
          $(ROOT)/model/Cut.lean $(ROOT)/model/TSO.lean $(ROOT)/model/Count.lean $(ROOT)/model/Refine.lean \
          $(ROOT)/concurrency/adaptive.lean $(ROOT)/concurrency/adaptive_spec.lean
	cd $(ROOT) && $(LAKE) build unixname_gen

unixname.c: $(UNGEN)
	$(UNGEN) > $@.tmp && mv $@.tmp $@

# The eventfd: its operations, its invariant and step theorem
# (eventfd_inv.lean, which eventfd_gen imports) -> eventfd.c;
# eventfd_alloc.c and eventfd_prims.h are trusted.
$(EFGEN): eventfd.lean eventfd_inv.lean eventfd_gen.lean $(MODEL) $(ROOT)/model/Cut.lean $(ROOT)/model/TSO.lean
	cd $(ROOT) && $(LAKE) build eventfd_gen

eventfd.c: $(EFGEN)
	$(EFGEN) > $@.tmp && mv $@.tmp $@

# The socket table (PLAN.md, n2b): its operations and its three
# invariants with their step theorems (sock_wake.lean; sock_inv.lean
# and sock_step.lean; sock_cover.lean, all of which sock_gen imports)
# -> sock.c; sock_glue.c and sock_prims.h are trusted.
$(SKGEN): sock.lean sock_wake.lean sock_inv.lean sock_step.lean sock_cover.lean sock_gen.lean $(MODEL) $(ROOT)/model/Cut.lean $(ROOT)/model/TSO.lean $(ROOT)/model/Count.lean
	cd $(ROOT) && $(LAKE) build sock_gen

sock.c: $(SKGEN)
	$(SKGEN) > $@.tmp && mv $@.tmp $@

# The epoll: its operations, its invariant and step theorem
# (epoll_inv.lean, which epoll_gen imports) -> epoll.c; epoll_alloc.c,
# epoll_prims.h and the epoll part of calls.c are trusted. The
# proof-only epoll_wake.lean (with epoll_wake_step.lean), no lost
# wakeup for a waiter, and epoll_keep.lean, what removes a
# registration, are named in the lake build line.
$(EPGEN): epoll.lean epoll_inv.lean epoll_gen.lean epoll_wake_step.lean epoll_wake.lean \
          epoll_keep.lean $(MODEL) \
          $(ROOT)/model/Cut.lean $(ROOT)/model/TSO.lean $(ROOT)/model/Lag.lean \
          $(ROOT)/concurrency/adaptive_spec.lean
	cd $(ROOT) && $(LAKE) build epoll_gen files.epoll_wake files.epoll_keep

epoll.c: $(EPGEN)
	$(EPGEN) > $@.tmp && mv $@.tmp $@

# The frame descriptor: its operations, its invariant and step
# theorem (netdev_inv.lean, netdev_step.lean, which netdev_gen
# imports) -> netdev.c; netdev_glue.c and netdev_prims.h are trusted.
$(NDGEN): netdev.lean netdev_inv.lean netdev_step.lean netdev_gen.lean $(MODEL) $(ROOT)/model/Cut.lean $(ROOT)/model/TSO.lean
	cd $(ROOT) && $(LAKE) build netdev_gen

netdev.c: $(NDGEN)
	$(NDGEN) > $@.tmp && mv $@.tmp $@

# The FUSE connection: its operations, its invariant and step theorem
# (fuse_inv.lean, fuse_step.lean, which fuse_gen imports) -> fuse.c;
# fuse_glue.c and fuse_prims.h are trusted.
$(FUGEN): fuse.lean fuse_inv.lean fuse_step.lean fuse_gen.lean $(MODEL) $(ROOT)/model/Cut.lean $(ROOT)/model/TSO.lean $(ROOT)/model/Frame.lean
	cd $(ROOT) && $(LAKE) build fuse_gen

fuse.c: $(FUGEN)
	$(FUGEN) > $@.tmp && mv $@.tmp $@

# mount's data string for "fuse": the reader, and the proof that it
# reads inside its length and ends (fuse_opts_run.lean, named here)
# -> fuse_opts.c; fuse_opts.h is trusted.
$(FOGEN): fuse_opts.lean fuse_opts_run.lean fuse_opts_gen.lean path.lean path_run.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build fuse_opts_gen files.fuse_opts_run

fuse_opts.c: $(FOGEN)
	$(FOGEN) > $@.tmp && mv $@.tmp $@

# mount's data string for "tmpfs": the reader, and the proof that it
# reads inside its length, ends and answers tmpfs_opts_spec.lean
# -> tmpfs_opts.c; tmpfs_opts.h is trusted.
$(TOGEN): tmpfs_opts.lean tmpfs_opts_run.lean tmpfs_opts_gen.lean path.lean path_run.lean $(MODEL) \
          tmpfs_opts_spec.lean tmpfs_opts_proof.lean tmpfs_opts_answer.lean $(ROOT)/model/Seq.lean
	cd $(ROOT) && $(LAKE) build tmpfs_opts_gen files.tmpfs_opts_run files.tmpfs_opts_spec files.tmpfs_opts_proof files.tmpfs_opts_answer

tmpfs_opts.c: $(TOGEN)
	$(TOGEN) > $@.tmp && mv $@.tmp $@

# A FUSE daemon's replies: the readers, and the proofs that each
# reads inside the reply's length, refuses a reply of another length
# than its shape's, and that the directory walk ends
# (fuse_reply_run.lean, which fuse_reply_gen imports) -> fuse_reply.c;
# fuse_reply.h and fuse_reply_prims.h are trusted.
$(FRPGEN): fuse_reply.lean fuse_reply_run.lean fuse_reply_gen.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build fuse_reply_gen

fuse_reply.c: $(FRPGEN)
	$(FRPGEN) > $@.tmp && mv $@.tmp $@

# A FUSE mount's node table: its two operations, its invariant, its
# step theorem and what they say of a run (fuse_node_inv.lean,
# fuse_node_step.lean, fuse_node_thm.lean, which fuse_node_gen
# imports) -> fuse_node.c; the lock is the adaptive lock through its
# specification; fuse_fs.h is trusted.
$(FNDGEN): fuse_node.lean fuse_node_inv.lean fuse_node_step.lean fuse_node_thm.lean fuse_node_gen.lean $(MODEL) \
           $(ROOT)/model/Cut.lean $(ROOT)/model/Count.lean $(ROOT)/model/TSO.lean $(ROOT)/model/Refine.lean \
           $(ROOT)/concurrency/adaptive.lean $(ROOT)/concurrency/adaptive_spec.lean
	cd $(ROOT) && $(LAKE) build fuse_node_gen

fuse_node.c: $(FNDGEN)
	$(FNDGEN) > $@.tmp && mv $@.tmp $@

$(FCGEN): fdcall.lean fdcall_gen.lean \
          calls_fdg.lean calls_fdg_tab.lean calls_fdg_sim.lean calls_fdg_ci.lean \
          calls_fdg_inv_tab.lean calls_fdg_lend.lean calls_fdg_inv_lend.lean calls_fdg_ctab.lean calls_fdg_inv.lean calls_fdg_tso.lean \
          fdtab.lean fcntl.lean pipe2call.lean \
          $(FDLEAN) $(MODEL) $(ROOT)/model/Seq.lean $(ROOT)/model/Sim.lean
	cd $(ROOT) && $(LAKE) build fdcall_gen files.calls_fdg_tso files.calls_fdg_lend files.calls_fdg_inv_lend

fdcall.c: $(FCGEN)
	$(FCGEN) > $@.tmp && mv $@.tmp $@

$(VCGEN): vncall.lean vncall_gen.lean calls_vn.lean calls_vn_tab.lean calls_vn_sim.lean calls_vn_path.lean \
          unmasked.lean unmasked_lend.lean fscontext_lend.lean fdg_lend.lean resolve.lean cwdcall.lean opencall.lean fdcall.lean pack.lean $(VNLEAN) \
          $(MODEL) $(ROOT)/model/Seq.lean $(ROOT)/model/Sim.lean $(ROOT)/model/Trie.lean \
          $(ROOT)/model/TSO.lean $(ROOT)/model/Erase.lean
	cd $(ROOT) && $(LAKE) build vncall_gen files.calls_vn_sim files.calls_vn_path files.unmasked files.unmasked_lend model.Erase

vncall.c: $(VCGEN)
	$(VCGEN) > $@.tmp && mv $@.tmp $@

$(FTGEN): fdtab.lean fdtab_gen.lean fdcall.lean $(MODEL) $(ROOT)/model/Seq.lean
	cd $(ROOT) && $(LAKE) build fdtab_gen

fdtab.c: $(FTGEN)
	$(FTGEN) > $@.tmp && mv $@.tmp $@

$(CWGEN): cwdcall.lean cwdcall_gen.lean pack.lean $(MODEL) $(ROOT)/model/Seq.lean
	cd $(ROOT) && $(LAKE) build cwdcall_gen

cwdcall.c: $(CWGEN)
	$(CWGEN) > $@.tmp && mv $@.tmp $@

$(FNGEN): fcntl.lean fcntl_gen.lean fdtab.lean fdcall.lean $(MODEL) $(ROOT)/model/Seq.lean
	cd $(ROOT) && $(LAKE) build fcntl_gen

fcntl.c: $(FNGEN)
	$(FNGEN) > $@.tmp && mv $@.tmp $@

$(OCGEN): opencall.lean opencall_gen.lean fdcall.lean $(MODEL) $(ROOT)/model/Seq.lean
	cd $(ROOT) && $(LAKE) build opencall_gen

opencall.c: $(OCGEN)
	$(OCGEN) > $@.tmp && mv $@.tmp $@
$(P2GEN): pipe2call.lean pipe2call_gen.lean $(MODEL) $(ROOT)/model/Seq.lean
	cd $(ROOT) && $(LAKE) build pipe2call_gen

pipe2call.c: $(P2GEN)
	$(P2GEN) > $@.tmp && mv $@.tmp $@

$(PSGEN): pollscan.lean pollscan_gen.lean $(MODEL)
	cd $(ROOT) && $(LAKE) build pollscan_gen

pollscan.c: $(PSGEN)
	$(PSGEN) > $@.tmp && mv $@.tmp $@

$(RSGEN): resolve.lean resolve_gen.lean $(MODEL) $(ROOT)/model/Seq.lean
	cd $(ROOT) && $(LAKE) build resolve_gen

resolve.c: $(RSGEN)
	$(RSGEN) > $@.tmp && mv $@.tmp $@

rw.o: rw.c vfs.h rw_prims.h pipe_prims.h $(ROOT)/syscall/syscall.h \
      $(ROOT)/memory_management/page_alloc/frame.h
	$(CC) $(CFLAGS) -c $< -o $@

mem.o: mem.c mem.h
	$(CC) $(CFLAGS) -c $< -o $@

fd.o: fd.c fd.h vfs.h $(ROOT)/concurrency/adaptive.h $(ROOT)/syscall/syscall.h
	$(CC) $(CFLAGS) -c $< -o $@

fscontext.o: fscontext.c fd.h vfs.h $(ROOT)/concurrency/adaptive.h
	$(CC) $(CFLAGS) -c $< -o $@

vnode.o: vnode.c vfs.h vnode_prims.h wcount.h
	$(CC) $(CFLAGS) -c $< -o $@

path.o: path.c vfs.h vnode_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

pack.o: pack.c vfs.h pack_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

mtab.o: mtab.c vfs.h vnode_prims.h mtab_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

mtabd.o: mtabd.c vfs.h vnode_prims.h mtab_prims.h $(ROOT)/concurrency/adaptive.h $(ROOT)/syscall/syscall.h
	$(CC) $(CFLAGS) -c $< -o $@

tmpfs_dir.o: tmpfs_dir.c vfs.h tmpfs.h tmpfs_prims.h $(ROOT)/concurrency/adaptive.h $(ROOT)/syscall/syscall.h
	$(CC) $(CFLAGS) -c $< -o $@

tmpfs_held.o: tmpfs_held.c vfs.h tmpfs.h $(ROOT)/concurrency/adaptive.h
	$(CC) $(CFLAGS) -c $< -o $@

tmpfs_pages.o: tmpfs_pages.c vfs.h tmpfs.h tmpfs_prims.h $(ROOT)/concurrency/adaptive.h $(ROOT)/syscall/syscall.h
	$(CC) $(CFLAGS) -c $< -o $@

ifs.o: ifs.c vfs.h ifs_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

epoll.o: epoll.c epoll_prims.h $(ROOT)/concurrency/adaptive.h $(ROOT)/scheduler/sleepq.h $(ROOT)/scheduler/pollwait.h $(ROOT)/syscall/syscall.h $(ROOT)/syscall/dispatch_prims.h
netdev.o: netdev.c netdev_prims.h $(ROOT)/devices/virtio/virtio_net.h $(ROOT)/scheduler/sleepq.h $(ROOT)/scheduler/pollwait.h $(ROOT)/syscall/syscall.h
fuse.o: fuse.c fuse_prims.h fuse.h $(ROOT)/scheduler/sleepq.h $(ROOT)/scheduler/pollwait.h $(ROOT)/syscall/syscall.h
sock.o: sock.c sock_prims.h $(ROOT)/scheduler/sleepq.h $(ROOT)/scheduler/pollwait.h $(ROOT)/syscall/syscall.h
flight.o: flight.c unix.h vfs.h
unixname.o: unixname.c unix.h unixname_prims.h $(ROOT)/concurrency/adaptive.h $(ROOT)/syscall/syscall.h
fuse_reply.o: fuse_reply.c fuse_reply.h fuse_reply_prims.h vfs.h pack_prims.h
fuse_node.o: fuse_node.c fuse_fs.h fuse.h fuse_reply.h vfs.h $(ROOT)/concurrency/adaptive.h $(ROOT)/syscall/syscall.h
eventfd.o: eventfd.c eventfd_prims.h $(ROOT)/scheduler/sleepq.h $(ROOT)/scheduler/pollwait.h $(ROOT)/syscall/syscall.h
pipe.o: pipe.c pipe_prims.h $(ROOT)/concurrency/adaptive.h $(ROOT)/scheduler/sleepq.h $(ROOT)/syscall/syscall.h
	$(CC) $(CFLAGS) -c $< -o $@

fdcall.o: fdcall.c vfs.h fdcall_prims.h rw_prims.h $(ROOT)/syscall/syscall.h $(ROOT)/syscall/dispatch_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

opencall.o: opencall.c vfs.h fd.h fdtab_prims.h vncall_prims.h opencall_prims.h $(ROOT)/syscall/syscall.h $(ROOT)/syscall/dispatch_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

vncall.o: vncall.c vfs.h fdcall_prims.h vncall_prims.h resolve_prims.h $(ROOT)/syscall/syscall.h $(ROOT)/syscall/dispatch_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

fdtab.o: fdtab.c vfs.h fd.h fdtab_prims.h $(ROOT)/syscall/syscall.h $(ROOT)/syscall/dispatch_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

cwdcall.o: cwdcall.c vfs.h fd.h pack_prims.h cwdcall_prims.h $(ROOT)/syscall/syscall.h $(ROOT)/syscall/dispatch_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

fcntl.o: fcntl.c vfs.h fd.h fdtab_prims.h fdcall_prims.h fcntl_prims.h $(ROOT)/syscall/syscall.h $(ROOT)/syscall/dispatch_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

pipe2call.o: pipe2call.c vfs.h fd.h pipe.h fdtab_prims.h pipe2call_prims.h $(ROOT)/syscall/syscall.h $(ROOT)/syscall/dispatch_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

pollscan.o: pollscan.c pollscan_prims.h $(ROOT)/syscall/syscall.h $(ROOT)/syscall/dispatch_prims.h
	$(CC) $(CFLAGS) -c $< -o $@

resolve.o: resolve.c vfs.h resolve_prims.h fdcall_prims.h cwdcall_prims.h $(ROOT)/syscall/syscall.h
	$(CC) $(CFLAGS) -c $< -o $@

check: $(RWGEN) $(MEMGEN) $(FDGEN) $(FSGEN) $(VNGEN) $(PGEN) $(KGEN) $(MTGEN) $(IGEN) $(RECLAIMGEN) $(PIGEN) $(EFGEN) $(SKGEN) $(EPGEN) $(FCGEN) $(VCGEN) $(FTGEN) $(CWGEN) $(FNGEN) \
       $(OCGEN) $(P2GEN) $(RSGEN) $(PSGEN) $(FUGEN) $(FRPGEN) $(TDGEN) $(TPGEN) $(WDIFF) $(VDIFF)
	$(RWGEN) | diff -u rw.c -
	@echo "rw.c matches rw.lean"
	$(MEMGEN) | diff -u mem.c -
	@echo "mem.c matches mem.lean"
	$(FDGEN) | diff -u fd.c -
	@echo "fd.c matches fdg.lean"
	$(FSGEN) | diff -u fscontext.c -
	@echo "fscontext.c matches fscontext.lean"
	$(VNGEN) | diff -u vnode.c -
	@echo "vnode.c matches vnode.lean"
	$(PGEN) | diff -u path.c -
	@echo "path.c matches path.lean"
	$(KGEN) | diff -u pack.c -
	@echo "pack.c matches pack.lean"
	$(MTGEN) | diff -u mtab.c -
	@echo "mtab.c matches mtab.lean"
	$(MDGEN) | diff -u mtabd.c -
	@echo "mtabd.c matches mtabd.lean"
	$(TDGEN) | diff -u tmpfs_dir.c -
	@echo "tmpfs_dir.c matches tmpfs_dir.lean"
	python3 -I -B tmpfs_dir_sim.py directed
	python3 -I $(ROOT)/test/tmpfs_unlink/run.py
	$(THGEN) | diff -u tmpfs_held.c -
	@echo "tmpfs_held.c matches tmpfs_held.lean"
	python3 -I -B tmpfs_held_sim.py mutant
	python3 -I -B tmpfs_held_sim.py directed
	python3 -I -B tmpfs_remount_sim.py
	python3 -I -B tmpfs_remount_sim.py mutant
	$(TPGEN) | diff -u tmpfs_pages.c -
	@echo "tmpfs_pages.c matches tmpfs_pages.lean"
	$(RECLAIMGEN) | diff -u reclaim.c -
	python3 -I $(ROOT)/test/reclaim/run.py
	$(IGEN) | diff -u ifs.c -
	@echo "ifs.c matches ifs.lean"
	$(PIGEN) | diff -u pipe.c -
	@echo "pipe.c matches pipe2.lean"
	$(EFGEN) | diff -u eventfd.c -
	@echo "eventfd.c matches eventfd.lean"
	$(SKGEN) | diff -u sock.c -
	@echo "sock.c matches sock.lean"
	$(FLGEN) | diff -u flight.c -
	@echo "flight.c matches flight.lean"
	$(UNGEN) | diff -u unixname.c -
	@echo "unixname.c matches unixname.lean"
	$(EPGEN) | diff -u epoll.c -
	@echo "epoll.c matches epoll.lean"
	$(NDGEN) | diff -u netdev.c -
	@echo "netdev.c matches netdev.lean"
	$(FUGEN) | diff -u fuse.c -
	@echo "fuse.c matches fuse.lean"
	$(FOGEN) | diff -u fuse_opts.c -
	@echo "fuse_opts.c matches fuse_opts.lean"
	$(TOGEN) | diff -u tmpfs_opts.c -
	@echo "tmpfs_opts.c matches tmpfs_opts.lean"
	$(FRPGEN) | diff -u fuse_reply.c -
	@echo "fuse_reply.c matches fuse_reply.lean"
	$(FNDGEN) | diff -u fuse_node.c -
	@echo "fuse_node.c matches fuse_node.lean"
	$(FCGEN) | diff -u fdcall.c -
	@echo "fdcall.c matches fdcall.lean"
	$(VCGEN) | diff -u vncall.c -
	@echo "vncall.c matches vncall.lean"
	$(P2GEN) | diff -u pipe2call.c -
	@echo "pipe2call.c matches pipe2call.lean"

	$(FTGEN) | diff -u fdtab.c -
	@echo "fdtab.c matches fdtab.lean"
	$(RSGEN) | diff -u resolve.c -
	@echo "resolve.c matches resolve.lean"

	$(CWGEN) | diff -u cwdcall.c -
	@echo "cwdcall.c matches cwdcall.lean"

	$(FNGEN) | diff -u fcntl.c -
	@echo "fcntl.c matches fcntl.lean"

	$(OCGEN) | diff -u opencall.c -
	@echo "opencall.c matches opencall.lean"

	$(PSGEN) | diff -u pollscan.c -
	@echo "pollscan.c matches pollscan.lean"

	python3 -I $(ROOT)/test/walk_diff/run.py --model $(WDIFF)
	python3 -I $(ROOT)/test/vnode_diff/run.py --model $(VDIFF)
	mkdir -p $(ROOT)/build
	cc -std=c11 -Wall -Wextra -Werror -I$(ROOT) wcount_sim.c -o $(ROOT)/build/wcount_sim
	$(ROOT)/build/wcount_sim

clean:
	rm -f opencall.o opencall.c.tmp
	rm -f rw.o mem.o fd.o fscontext.o vnode.o path.o pack.o mtab.o ifs.o reclaim.o pipe.o fdcall.o fdcall.c.tmp vncall.o vncall.c.tmp fdtab.o fdtab.c.tmp cwdcall.o cwdcall.c.tmp fcntl.o fcntl.c.tmp pipe.c.tmp path.c.tmp pack.c.tmp mtab.c.tmp mtabd.o mtabd.c.tmp tmpfs_dir.o tmpfs_dir.c.tmp tmpfs_held.o tmpfs_held.c.tmp tmpfs_pages.o tmpfs_pages.c.tmp ifs.c.tmp rw.c.tmp mem.c.tmp fd.c.tmp fscontext.c.tmp vnode.c.tmp
	rm -f pipe2call.o pipe2call.c.tmp eventfd.o eventfd.c.tmp sock.o sock.c.tmp epoll.o epoll.c.tmp netdev.o netdev.c.tmp fuse.o fuse.c.tmp
	rm -f flight.o flight.c.tmp
	rm -f unixname.o unixname.c.tmp
	rm -f pipe2call.o pipe2call.c.tmp eventfd.o eventfd.c.tmp epoll.o epoll.c.tmp netdev.o netdev.c.tmp fuse.o fuse.c.tmp
	rm -f fuse_reply.o fuse_reply.c.tmp fuse_node.o fuse_node.c.tmp
	rm -f resolve.o resolve.c.tmp
	rm -f pollscan.o pollscan.c.tmp

.PHONY: all check clean
