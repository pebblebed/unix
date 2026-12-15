#!/usr/bin/env python3
# Copyright 2026 Pebblebed Management Company, LLC.
"""proc/mremap_sim.py

Host model simulator and mutant suite for proved-boundary mremap(2)
(PEB-1209; vm/mremap.lean, proc/mremap.lean, proc/sys.c).

Exercises:
  - shrink (single-VMA and multi-VMA)
  - grow in-place (with gap, blocked by neighbor, mid-VMA slice)
  - MREMAP_MAYMOVE (including partial-VMA slice and multi-batch > SPACE_RUN_MAX)
  - MREMAP_FIXED (into free range, overwriting existing mappings, fixed-shrink,
    two slices inside one VMA, overlap rejection)
  - MREMAP_DONTUNMAP (anonymous private move leaving fresh zero source)
  - old_size == 0 MAP_SHARED duplication
  - COW fork + mremap + write isolation
  - file-backed MAP_SHARED move + concurrent ftruncate rmap sweep
  - mid-move OOM rollback (both multi-batch move and MREMAP_FIXED overwrite)
  - PROT_NONE (PTE_KEPT) and untouched (PTE_LAZY) preservation and W^X

Checked at every step:
  1. Exact frame & refcount conservation (no leaks, no double-put, no negative).
  2. SMP TLB soundness (no stale TLB entries at old VA or aborted dst VA;
     no moved frame cached at old VA before destination publish).
  3. W^X and COW invariants (never W+X; shared private frames always COW+RO).
  4. VMA ordering, non-overlap, bounds, and zero orphan PTEs outside VMAs.
  5. Reverse-map sweep soundness (ftruncate leaves zero mappings past EOF).
  6. Exact pre-call state preservation on OOM rollback.

Usage:
    python3 -B proc/mremap_sim.py [runs] [steps] [seed]
    python3 -B proc/mremap_sim.py mutant
"""

import copy
import random
import sys
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Set, Tuple

PAGE_SIZE = 4096
SPACE_RUN_MAX = 4  # small batch size to hit multi-batch moves & mid-move OOM often
FLOOR_PG = 16
TOP_PG = 128

PROT_NONE = 0
PROT_READ = 1
PROT_WRITE = 2
PROT_EXEC = 4

MREMAP_MAYMOVE = 1
MREMAP_FIXED = 2
MREMAP_DONTUNMAP = 4

EINVAL = -22
EFAULT = -14
ENOMEM = -12


@dataclass
class PTE:
    kind: str  # "present", "kept", "lazy"
    frame: Optional[int] = None
    r: bool = False
    w: bool = False
    x: bool = False
    cow: bool = False

    def copy(self) -> "PTE":
        return PTE(self.kind, self.frame, self.r, self.w, self.x, self.cow)


@dataclass
class VMA:
    va: int       # page index
    end: int      # page index (exclusive)
    prot: int
    shared: bool = False
    file_id: Optional[int] = None
    file_off: int = 0  # in pages
    seen: int = 0      # rmap sweep epoch


@dataclass
class FileObj:
    fid: int
    size: int  # in pages
    pages: Dict[int, int] = field(default_factory=dict)  # page_off -> frame_id
    epoch: int = 0


@dataclass
class Proc:
    pid: int
    vmas: List[VMA] = field(default_factory=list)
    ptes: Dict[int, PTE] = field(default_factory=dict)          # va_pg -> PTE
    pt_tables: Set[int] = field(default_factory=set)            # leaf table id = va_pg // 4
    mmap_next: int = TOP_PG


class InvariantError(Exception):
    pass


class Sim:
    def __init__(self, seed: int, mutant: Optional[str] = None, ncpus: int = 3):
        self.rng = random.Random(seed)
        self.mutant = mutant
        self.ncpus = ncpus
        self.next_frame = 1
        # frame_id -> {"ref": int, "data": int, "owner": "user"|"pt"|"file"}
        self.frames: Dict[int, Dict] = {}
        self.pt_budget: Optional[int] = None  # None = unlimited, int = remaining PT allocs before OOM
        self.files: Dict[int, FileObj] = {
            0: FileObj(0, 8),
            1: FileObj(1, 8),
        }
        self.procs: Dict[int, Proc] = {0: Proc(0)}
        self.next_pid = 1
        # cpu -> (pid, Dict[va_pg, Tuple[int, bool, bool]])  (frame, w, x)
        self.tlbs: List[Tuple[int, Dict[int, Tuple[int, bool, bool]]]] = [
            (0, {}) for _ in range(ncpus)
        ]

    # --- Frame allocator ---

    def alloc_frame(self, data: int, owner: str = "user") -> int:
        fid = self.next_frame
        self.next_frame += 1
        self.frames[fid] = {"ref": 1, "data": data, "owner": owner}
        return fid

    def get_frame(self, fid: int) -> None:
        if fid not in self.frames or self.frames[fid]["ref"] <= 0:
            raise InvariantError(f"get_frame on dead/unknown frame {fid}")
        self.frames[fid]["ref"] += 1

    def put_frame(self, fid: int) -> None:
        if fid not in self.frames:
            raise InvariantError(f"double_put on already freed frame {fid}")
        self.frames[fid]["ref"] -= 1
        if self.frames[fid]["ref"] < 0:
            raise InvariantError(f"negative refcount on frame {fid}")
        if self.frames[fid]["ref"] == 0:
            # Ensure no CPU holds a TLB entry for a freed frame!
            for cpu, (pid, entries) in enumerate(self.tlbs):
                for va, (tf, _, _) in entries.items():
                    if tf == fid:
                        raise InvariantError(
                            f"free_uncached violated: cpu {cpu} pid {pid} va {va} caches freed frame {fid}"
                        )
            del self.frames[fid]

    # --- Page-table reservation / trim ---

    def reserve_tables(self, proc: Proc, va: int, n: int) -> bool:
        needed = []
        for p in range(va, va + n):
            tid = p // 4
            if tid not in proc.pt_tables and tid not in needed:
                needed.append(tid)
        if self.pt_budget is not None and len(needed) > self.pt_budget:
            return False
        for tid in needed:
            if self.pt_budget is not None:
                self.pt_budget -= 1
            proc.pt_tables.add(tid)
        return True

    def trim_tables(self, proc: Proc, va: int, n: int) -> None:
        tids = {p // 4 for p in range(va, va + n)}
        for tid in tids:
            if tid in proc.pt_tables:
                lo, hi = tid * 4, tid * 4 + 4
                if all(p not in proc.ptes for p in range(lo, hi)):
                    proc.pt_tables.remove(tid)

    # --- TLB model ---

    def tlb_fill_random(self) -> None:
        for cpu in range(self.ncpus):
            pid = self.rng.choice(list(self.procs.keys()))
            cur_pid, entries = self.tlbs[cpu]
            if pid != cur_pid:
                entries = {}
                self.tlbs[cpu] = (pid, entries)
            proc = self.procs[pid]
            present = [va for va, pte in proc.ptes.items() if pte.kind == "present"]
            if present:
                for va in self.rng.sample(present, min(len(present), 3)):
                    pte = proc.ptes[va]
                    entries[va] = (pte.frame, pte.w, pte.x)

    def tlb_flush_range(self, pid: int, va: int, n: int) -> None:
        for cpu, (cpid, entries) in enumerate(self.tlbs):
            if cpid == pid:
                for p in range(va, va + n):
                    entries.pop(p, None)

    # --- Proved-boundary VM primitives: space_move_run / space_move_pages ---

    def space_move_run(self, proc: Proc, old_va: int, new_va: int, n: int) -> None:
        assert n <= SPACE_RUN_MAX
        saved: List[Optional[PTE]] = [None] * n
        flush = False
        # Phase 1: detach source entries
        for i in range(n):
            pte = proc.ptes.get(old_va + i)
            if pte is not None:
                saved[i] = pte.copy()
                del proc.ptes[old_va + i]
                if pte.kind == "present":
                    flush = True
        # Phase 2: fence + SMP TLB shootdown BEFORE publish
        if flush:
            if self.mutant != "no_shootdown":
                self.tlb_flush_range(proc.pid, old_va, n)
        # Pre-publish cleanliness check (mirrors move_run_pre_publish_clean_lend)
        for i in range(n):
            sp = saved[i]
            if sp is not None and sp.kind == "present":
                for cpu, (cpid, entries) in enumerate(self.tlbs):
                    if cpid == proc.pid and (old_va + i) in entries:
                        raise InvariantError(
                            f"pre_publish_clean violated: cpu {cpu} still caches old_va {old_va + i}"
                        )
        # Phase 3: publish verbatim into empty destination
        for i in range(n):
            sp = saved[i]
            saved[i] = None
            if sp is not None:
                if (new_va + i) in proc.ptes:
                    raise InvariantError(f"space_bad_move_dst at {new_va + i}")
                if ((new_va + i) // 4) not in proc.pt_tables:
                    raise InvariantError(f"missing reserved table at {new_va + i}")
                out = sp.copy()
                if self.mutant == "double_put" and out.frame is not None:
                    self.put_frame(out.frame)
                if self.mutant == "lost_cow" and out.cow:
                    out.cow = False
                    out.w = True
                proc.ptes[new_va + i] = out

    def space_move_pages(self, proc: Proc, old_va: int, new_va: int, npages: int) -> bool:
        off = 0
        ok = True
        while off < npages and ok:
            while off < npages and (old_va + off) not in proc.ptes:
                off += 1
            if off < npages:
                k = min(SPACE_RUN_MAX, npages - off)
                ok = self.reserve_tables(proc, new_va + off, k)
                if ok:
                    self.space_move_run(proc, old_va + off, new_va + off, k)
                    off += k
        if not ok:
            if self.mutant != "bad_rollback":
                r = 0
                while r < off:
                    while r < off and (new_va + r) not in proc.ptes:
                        r += 1
                    if r < off:
                        rk = min(SPACE_RUN_MAX, off - r)
                        self.space_move_run(proc, new_va + r, old_va + r, rk)
                        r += rk
                self.trim_tables(proc, new_va, off)
        return ok

    # --- Helpers matching proc/sys.c ---

    def lookup(self, proc: Proc, va: int) -> Optional[VMA]:
        for v in proc.vmas:
            if v.va <= va < v.end:
                return v
            if v.va > va:
                return None
        return None

    def unmap_range_ptes(self, proc: Proc, va: int, n: int, trim: bool = True) -> None:
        if self.mutant == "leaked_frame":
            # Mutant: drops PTEs without putting frames!
            for p in range(va, va + n):
                proc.ptes.pop(p, None)
            self.tlb_flush_range(proc.pid, va, n)
            if trim:
                self.trim_tables(proc, va, n)
            return
        frames_to_put = []
        flush = False
        for p in range(va, va + n):
            pte = proc.ptes.pop(p, None)
            if pte is not None:
                if pte.kind == "present":
                    flush = True
                if pte.frame is not None:
                    frames_to_put.append(pte.frame)
        if flush:
            self.tlb_flush_range(proc.pid, va, n)
        for fid in frames_to_put:
            self.put_frame(fid)
        if trim:
            self.trim_tables(proc, va, n)

    def map_lazy_zero(self, proc: Proc, va: int, n: int, prot: int) -> None:
        if prot == PROT_NONE:
            return
        w = bool(prot & PROT_WRITE)
        x = bool(prot & PROT_EXEC)
        for p in range(va, va + n):
            if p in proc.ptes:
                raise InvariantError(f"map_lazy_zero over existing PTE at {p}")
            proc.ptes[p] = PTE("lazy", None, True, w, x, False)

    def fault_in(self, proc: Proc, va: int, write: bool) -> bool:
        v = self.lookup(proc, va)
        if v is None:
            return False
        if write and not (v.prot & PROT_WRITE):
            return False
        if not write and not (v.prot & (PROT_READ | PROT_WRITE | PROT_EXEC)):
            return False
        if not self.reserve_tables(proc, va, 1):
            return False
        pte = proc.ptes.get(va)
        if v.file_id is not None:
            fo = self.files[v.file_id]
            off = v.file_off + (va - v.va)
            if off >= fo.size:
                return False
            if pte is None:
                if off not in fo.pages:
                    fo.pages[off] = self.alloc_frame((v.file_id << 16) | off, "file")
                fid = fo.pages[off]
                if v.shared:
                    self.get_frame(fid)
                    w = bool(v.prot & PROT_WRITE)
                    x = bool(v.prot & PROT_EXEC)
                    proc.ptes[va] = PTE("present", fid, True, w, x, False)
                else:
                    if write:
                        nf = self.alloc_frame(self.frames[fid]["data"], "user")
                        proc.ptes[va] = PTE("present", nf, True, True, False, False)
                    else:
                        self.get_frame(fid)
                        x = bool(v.prot & PROT_EXEC)
                        proc.ptes[va] = PTE("present", fid, True, False, x, bool(v.prot & PROT_WRITE))
            elif pte.kind == "present" and write and pte.cow:
                old_f = pte.frame
                nf = self.alloc_frame(self.frames[old_f]["data"] + 1, "user")
                proc.ptes[va] = PTE("present", nf, True, True, False, False)
                self.tlb_flush_range(proc.pid, va, 1)
                self.put_frame(old_f)
            return True
        # Anonymous VMA
        if pte is None or pte.kind == "lazy":
            fid = self.alloc_frame(self.rng.randint(1, 100000), "user")
            w = bool(v.prot & PROT_WRITE)
            x = bool(v.prot & PROT_EXEC)
            proc.ptes[va] = PTE("present", fid, True, w, x, False)
        elif pte.kind == "present" and write and pte.cow:
            old_f = pte.frame
            nf = self.alloc_frame(self.frames[old_f]["data"] + 1, "user")
            proc.ptes[va] = PTE("present", nf, True, True, False, False)
            self.tlb_flush_range(proc.pid, va, 1)
            self.put_frame(old_f)
        return True

    def sys_mmap(self, proc: Proc, n: int, prot: int, shared: bool, file_id: Optional[int], file_off: int = 0) -> int:
        if (prot & PROT_WRITE) and (prot & PROT_EXEC):
            return -1
        if proc.mmap_next - n < FLOOR_PG:
            return ENOMEM
        va = proc.mmap_next - n
        if file_id is None and prot != PROT_NONE:
            if not self.reserve_tables(proc, va, n):
                return ENOMEM
            self.map_lazy_zero(proc, va, n, prot)
        seen = self.files[file_id].epoch if file_id is not None else 0
        v = VMA(va, va + n, prot, shared, file_id, file_off, seen)
        proc.vmas.append(v)
        proc.vmas.sort(key=lambda x: x.va)
        proc.mmap_next = va
        return va

    def sys_mprotect(self, proc: Proc, va: int, n: int, prot: int) -> bool:
        if (prot & PROT_WRITE) and (prot & PROT_EXEC):
            return False
        v = self.lookup(proc, va)
        if v is None or v.va != va or v.end != va + n:
            return False
        for p in range(va, va + n):
            pte = proc.ptes.get(p)
            if pte is None:
                continue
            if prot == PROT_NONE:
                if pte.kind == "present":
                    pte.kind = "kept"
                    pte.r = pte.w = pte.x = False
                    self.tlb_flush_range(proc.pid, p, 1)
                elif pte.kind == "lazy":
                    del proc.ptes[p]
            else:
                if pte.kind == "kept":
                    pte.kind = "present"
                    pte.r = True
                    if not v.shared and (prot & PROT_WRITE) and self.frames[pte.frame]["ref"] > 1:
                        pte.cow = True
                        pte.w = False
                    else:
                        pte.w = bool(prot & PROT_WRITE) and not pte.cow
                    pte.x = bool(prot & PROT_EXEC)
                elif pte.kind == "present":
                    if not v.shared and (prot & PROT_WRITE) and self.frames[pte.frame]["ref"] > 1:
                        pte.cow = True
                        pte.w = False
                    else:
                        pte.w = bool(prot & PROT_WRITE) and not pte.cow
                    pte.x = bool(prot & PROT_EXEC)
                    self.tlb_flush_range(proc.pid, p, 1)
                elif pte.kind == "lazy":
                    pte.w = bool(prot & PROT_WRITE)
                    pte.x = bool(prot & PROT_EXEC)
        v.prot = prot
        return True

    def fork_proc(self, parent: Proc) -> Proc:
        # Real kernel's reserve_builders waits for any active truncate sweep before forking.
        for v in parent.vmas:
            if v.file_id is not None:
                self.finish_truncate_sweep(v.file_id)
        child = Proc(self.next_pid, mmap_next=parent.mmap_next)
        self.next_pid += 1
        for v in parent.vmas:
            nv = copy.copy(v)
            if nv.file_id is not None:
                nv.seen = self.files[nv.file_id].epoch
            child.vmas.append(nv)
        child.pt_tables = set(parent.pt_tables)
        for va, pte in parent.ptes.items():
            v = self.lookup(parent, va)
            assert v is not None
            if pte.kind == "lazy":
                child.ptes[va] = pte.copy()
            else:
                self.get_frame(pte.frame)
                cpte = pte.copy()
                if not v.shared and pte.kind == "present" and pte.w:
                    pte.w = False
                    pte.cow = True
                    cpte.w = False
                    cpte.cow = True
                    self.tlb_flush_range(parent.pid, va, 1)
                child.ptes[va] = cpte
        self.procs[child.pid] = child
        return child

    def start_truncate_sweep(self, fid: int, new_size: int) -> None:
        """Model ftruncate: bump epoch (creating pending debt on existing VMAs)
        and drop cache pages >= new_size; sweep runs later (possibly after mremap!)."""
        fo = self.files[fid]
        if new_size < fo.size:
            fo.size = new_size
            fo.epoch += 1
            for off in [o for o in list(fo.pages.keys()) if o >= new_size]:
                f = fo.pages.pop(off)
                self.put_frame(f)

    def finish_truncate_sweep(self, fid: int) -> None:
        """Model cache_sweep: visits only VMAs whose seen < fo.epoch."""
        fo = self.files[fid]
        for proc in self.procs.values():
            has_pending = any(v.file_id == fid and v.seen < fo.epoch for v in proc.vmas)
            if not has_pending:
                continue
            for v in proc.vmas:
                if v.file_id != fid:
                    continue
                if v.seen >= fo.epoch:
                    continue
                if v.file_off < fo.size:
                    keep = fo.size - v.file_off
                else:
                    keep = 0
                if keep < (v.end - v.va):
                    self.unmap_range_ptes(proc, v.va + keep, (v.end - v.va) - keep)
                v.seen = fo.epoch

    def _split_vmas_at(self, proc: Proc, cuts: List[int]) -> None:
        for c in cuts:
            for idx, v in enumerate(proc.vmas):
                if v.va < c < v.end:
                    right = VMA(
                        c, v.end, v.prot, v.shared, v.file_id,
                        v.file_off + (c - v.va) if v.file_id is not None else 0,
                        v.seen,
                    )
                    v.end = c
                    proc.vmas.insert(idx + 1, right)
                    break

    def sys_mremap(self, proc: Proc, old_va: int, old_len: int, new_len: int,
                   flags: int, new_va: int = 0) -> int:
        # 1. mremap_validate
        if flags > 7 or flags in (2, 4, 6):
            return EINVAL
        if new_len <= 0:
            return EINVAL
        dontunmap = bool(flags & MREMAP_DONTUNMAP)
        fixed = bool(flags & MREMAP_FIXED)
        maymove = bool(flags & MREMAP_MAYMOVE)
        if dontunmap and old_len != new_len:
            return EINVAL
        if fixed:
            if new_va < FLOOR_PG or new_va + new_len > TOP_PG:
                return EINVAL
            if self.mutant != "overlap_allowed":
                if old_va < new_va + new_len and new_va < old_va + old_len:
                    return EINVAL

        # 2. mremap_plan
        v = self.lookup(proc, old_va)
        if v is None:
            return EFAULT
        if not fixed and not dontunmap and new_len <= old_len:
            if new_len == old_len:
                return old_va
            # SHRINK (possibly multi-VMA)
            self._split_vmas_at(proc, [old_va + new_len, old_va + old_len])
            self.unmap_range_ptes(proc, old_va + new_len, old_len - new_len)
            proc.vmas = [w for w in proc.vmas if not (old_va + new_len <= w.va and w.end <= old_va + old_len)]
            return old_va
        if old_len == 0 and not v.shared:
            return EINVAL
        move_len = min(old_len, new_len)
        if v.end - old_va < move_len:
            return EFAULT
        if dontunmap and (v.file_id is not None or v.shared):
            return EINVAL

        # Check in-place grow
        if not fixed and not dontunmap and old_len > 0 and old_va + old_len == v.end:
            idx = proc.vmas.index(v)
            nxt_va = proc.vmas[idx + 1].va if idx + 1 < len(proc.vmas) else TOP_PG
            if old_va + new_len <= nxt_va:
                ext_va = old_va + old_len
                ext_len = new_len - old_len
                if v.file_id is None and v.prot != PROT_NONE:
                    if not self.reserve_tables(proc, ext_va, ext_len):
                        return ENOMEM
                    self.map_lazy_zero(proc, ext_va, ext_len, v.prot)
                v.end = old_va + new_len
                return old_va

        if not fixed and not maymove:
            return ENOMEM

        # MOVE_AUTO or MOVE_FIXED
        if fixed:
            dst_va = new_va
        else:
            if proc.mmap_next - new_len < FLOOR_PG:
                return ENOMEM
            dst_va = proc.mmap_next - new_len

        zero_grow = v.file_id is None and v.prot != PROT_NONE and new_len > old_len and old_len > 0
        zero_dontunmap = dontunmap and v.prot != PROT_NONE
        rsv_grow = False
        rsv_dontunmap = False
        if zero_grow:
            if not self.reserve_tables(proc, dst_va + old_len, new_len - old_len):
                return ENOMEM
            rsv_grow = True
        if zero_dontunmap:
            if not self.reserve_tables(proc, old_va, old_len):
                if rsv_grow:
                    self.trim_tables(proc, dst_va + old_len, new_len - old_len)
                return ENOMEM
            rsv_dontunmap = True

        has_dst = fixed and any(w.va < dst_va + new_len and w.end > dst_va for w in proc.vmas)
        if move_len > 0:
            if has_dst:
                # Pre-reserve before unmapping overwritten dst VMAs
                off = 0
                ok = True
                while off < move_len:
                    while off < move_len and (old_va + off) not in proc.ptes:
                        off += 1
                    if off >= move_len:
                        break
                    k = min(SPACE_RUN_MAX, move_len - off)
                    if not self.reserve_tables(proc, dst_va + off, k):
                        ok = False
                        break
                    off += k
                if not ok:
                    self.trim_tables(proc, dst_va, move_len)
                    if rsv_grow:
                        self.trim_tables(proc, dst_va + old_len, new_len - old_len)
                    if rsv_dontunmap:
                        self.trim_tables(proc, old_va, old_len)
                    return ENOMEM
                self.unmap_range_ptes(proc, dst_va, new_len, trim=False)
                if not self.space_move_pages(proc, old_va, dst_va, move_len):
                    raise InvariantError("fixed move lost reserved tables")
            else:
                if not self.space_move_pages(proc, old_va, dst_va, move_len):
                    if rsv_grow:
                        self.trim_tables(proc, dst_va + old_len, new_len - old_len)
                    if rsv_dontunmap:
                        self.trim_tables(proc, old_va, old_len)
                    return ENOMEM
        elif has_dst:
            self.unmap_range_ptes(proc, dst_va, new_len, trim=True)

        # Commit VMA edits & rmap inheritance
        if not dontunmap and old_len > 0:
            cuts = sorted({old_va, old_va + old_len, dst_va, dst_va + new_len})
        else:
            cuts = sorted({dst_va, dst_va + new_len})
        self._split_vmas_at(proc, cuts)
        src_vma = self.lookup(proc, old_va)
        assert src_vma is not None
        if src_vma.file_id is not None:
            if move_len > 0 and self.mutant != "stale_rmap":
                dst_seen = src_vma.seen
            else:
                dst_seen = self.files[src_vma.file_id].epoch
            dst_foff = src_vma.file_off + (old_va - src_vma.va)
        else:
            dst_seen = 0
            dst_foff = 0
        dst_vma = VMA(dst_va, dst_va + new_len, src_vma.prot, src_vma.shared, src_vma.file_id, dst_foff, dst_seen)

        # Remove overwritten dst VMAs, insert dst_vma, remove src VMAs (unless dontunmap or old_len == 0)
        proc.vmas = [w for w in proc.vmas if not (dst_va <= w.va and w.end <= dst_va + new_len)]
        proc.vmas.append(dst_vma)
        if not dontunmap and old_len > 0:
            proc.vmas = [w for w in proc.vmas if not (old_va <= w.va and w.end <= old_va + old_len)]
        proc.vmas.sort(key=lambda x: x.va)

        if zero_grow:
            self.map_lazy_zero(proc, dst_va + old_len, new_len - old_len, dst_vma.prot)
        if zero_dontunmap:
            self.map_lazy_zero(proc, old_va, old_len, src_vma.prot)
        if not dontunmap and old_len > 0:
            if old_len > move_len:
                self.unmap_range_ptes(proc, old_va + move_len, old_len - move_len, trim=True)
            self.trim_tables(proc, old_va, move_len)
        if dst_va < proc.mmap_next:
            proc.mmap_next = dst_va
        return dst_va

    # --- Global Invariant Checker ---

    def check_invariants(self) -> None:
        # 1. Exact frame refcounts
        counts: Dict[int, int] = {fid: 0 for fid in self.frames}
        priv_holders: Dict[int, int] = {}
        for fo in self.files.values():
            for off, fid in fo.pages.items():
                if fid not in counts:
                    raise InvariantError(f"file {fo.fid} off {off} points to freed frame {fid}")
                counts[fid] += 1
        for proc in self.procs.values():
            # VMA sorted, disjoint, in bounds
            prev_end = FLOOR_PG
            for v in proc.vmas:
                if v.va < prev_end or v.end <= v.va or v.end > TOP_PG:
                    raise InvariantError(f"bad VMA list in pid {proc.pid}: {proc.vmas}")
                prev_end = v.end
            # Every PTE inside a VMA, W^X holds, frame live
            for va, pte in proc.ptes.items():
                v = self.lookup(proc, va)
                if v is None:
                    raise InvariantError(f"orphan PTE at pid {proc.pid} va {va}")
                if (va // 4) not in proc.pt_tables:
                    raise InvariantError(f"PTE without table at pid {proc.pid} va {va}")
                if pte.kind == "present":
                    if pte.w and pte.x:
                        raise InvariantError(f"W^X violated at pid {proc.pid} va {va}")
                if pte.frame is not None:
                    if pte.frame not in counts:
                        raise InvariantError(f"PTE references freed frame {pte.frame}")
                    counts[pte.frame] += 1
                    if not v.shared:
                        priv_holders[pte.frame] = priv_holders.get(pte.frame, 0) + 1
        for fid, info in self.frames.items():
            if info["ref"] != counts[fid]:
                raise InvariantError(
                    f"frame {fid} refcount mismatch: stored={info['ref']} actual={counts[fid]}"
                )
        # 2. COW invariant: any private mapping sharing a frame with refcount > 1 cannot be writable
        for proc in self.procs.values():
            for va, pte in proc.ptes.items():
                v = self.lookup(proc, va)
                if v and not v.shared and pte.kind == "present" and pte.w:
                    if self.frames[pte.frame]["ref"] > 1:
                        raise InvariantError(
                            f"COW violated: pid {proc.pid} va {va} writable on shared frame {pte.frame} (ref={self.frames[pte.frame]['ref']})"
                        )
        # 3. TLB soundness: every cached entry must still match a present PTE for the same frame!
        for cpu, (pid, entries) in enumerate(self.tlbs):
            if pid not in self.procs:
                continue
            proc = self.procs[pid]
            for va, (tf, tw, tx) in entries.items():
                pte = proc.ptes.get(va)
                if pte is None or pte.kind != "present" or pte.frame != tf:
                    raise InvariantError(
                        f"stale TLB entry: cpu {cpu} pid {pid} va {va} caches frame {tf}, pte={pte}"
                    )
                if (tw and not pte.w) or (tx and not pte.x):
                    raise InvariantError(
                        f"stale TLB perm: cpu {cpu} pid {pid} va {va} cached ({tw},{tx}), pte=({pte.w},{pte.x})"
                    )

    def check_truncate_clean(self, fid: int) -> None:
        fo = self.files[fid]
        for proc in self.procs.values():
            for v in proc.vmas:
                if v.file_id != fid:
                    continue
                for p in range(v.va, v.end):
                    off = v.file_off + (p - v.va)
                    if off >= fo.size and p in proc.ptes:
                        raise InvariantError(
                            f"stale rmap: pid {proc.pid} va {p} still mapped at file {fid} off {off} >= size {fo.size}"
                        )

    def check_teardown_zero_leaks(self) -> None:
        for proc in list(self.procs.values()):
            for v in list(proc.vmas):
                self.unmap_range_ptes(proc, v.va, v.end - v.va, trim=True)
            proc.vmas.clear()
            if proc.pt_tables:
                raise InvariantError(f"leaked page tables in pid {proc.pid}: {proc.pt_tables}")
        for fo in self.files.values():
            for off, fid in list(fo.pages.items()):
                del fo.pages[off]
                self.put_frame(fid)
        if self.frames:
            raise InvariantError(f"leaked frames at teardown: {self.frames}")


def run_directed_oom_and_rmap(mutant: Optional[str] = None) -> None:
    """Directed tests covering mid-move OOM rollback, COW fork+move, MREMAP_FIXED
    overwrite/overlap, and MAP_SHARED move during an in-flight ftruncate sweep."""
    # 1. Mid-move OOM rollback across multiple SPACE_RUN_MAX batches
    sim = Sim(seed=1, mutant=mutant)
    p = sim.procs[0]
    va = sim.sys_mmap(p, 10, PROT_READ | PROT_WRITE, False, None)
    assert va >= FLOOR_PG
    for i in range(10):
        assert sim.fault_in(p, va + i, True)
    sim.tlb_fill_random()
    snap_vmas = copy.deepcopy(p.vmas)
    snap_ptes = copy.deepcopy(p.ptes)
    snap_frames = copy.deepcopy(sim.frames)
    sim.pt_budget = 2  # 1 for zero_grow tail + 1 for batch 1, OOM on batch 2!
    r = sim.sys_mremap(p, va, 10, 12, MREMAP_MAYMOVE)
    sim.pt_budget = None
    if r != ENOMEM:
        raise InvariantError(f"expected ENOMEM on mid-move OOM, got {r}")
    if p.vmas != snap_vmas or p.ptes != snap_ptes or sim.frames != snap_frames:
        raise InvariantError("mid-move OOM did not roll back state exactly")
    sim.check_invariants()
    sim.check_teardown_zero_leaks()

    # 2. COW fork + move + write
    sim = Sim(seed=2, mutant=mutant)
    p0 = sim.procs[0]
    va = sim.sys_mmap(p0, 6, PROT_READ | PROT_WRITE, False, None)
    for i in range(6):
        assert sim.fault_in(p0, va + i, True)
    p1 = sim.fork_proc(p0)
    sim.tlb_fill_random()
    nv = sim.sys_mremap(p0, va, 6, 8, MREMAP_MAYMOVE)
    assert nv >= FLOOR_PG
    sim.check_invariants()
    assert sim.fault_in(p0, nv + 1, True)
    sim.check_invariants()
    sim.check_teardown_zero_leaks()

    # 3. MREMAP_FIXED overwrite + overlap rejection
    sim = Sim(seed=3, mutant=mutant)
    p0 = sim.procs[0]
    a = sim.sys_mmap(p0, 6, PROT_READ | PROT_WRITE, False, None)
    b = sim.sys_mmap(p0, 6, PROT_READ | PROT_WRITE, False, None)
    for i in range(6):
        assert sim.fault_in(p0, a + i, True)
        assert sim.fault_in(p0, b + i, True)
    sim.tlb_fill_random()
    # Overlap must fail with EINVAL (b = TOP_PG - 12, so b + 2 + 6 <= TOP_PG)
    ov = sim.sys_mremap(p0, b, 6, 6, MREMAP_MAYMOVE | MREMAP_FIXED, b + 2)
    if ov != EINVAL:
        raise InvariantError(f"MREMAP_FIXED overlap accepted: {ov}")
    # Valid overwrite
    r = sim.sys_mremap(p0, a, 6, 4, MREMAP_MAYMOVE | MREMAP_FIXED, b)
    assert r == b
    sim.check_invariants()
    sim.check_teardown_zero_leaks()

    # 4. MAP_SHARED move during an in-flight ftruncate sweep
    sim = Sim(seed=4, mutant=mutant)
    p0 = sim.procs[0]
    va = sim.sys_mmap(p0, 6, PROT_READ | PROT_WRITE, True, 0, 0)
    for i in range(6):
        assert sim.fault_in(p0, va + i, True)
    sim.tlb_fill_random()
    sim.start_truncate_sweep(0, 2)  # epoch bumped; VMA has pending debt
    nv = sim.sys_mremap(p0, va, 6, 6, MREMAP_MAYMOVE | MREMAP_FIXED, va - 12)
    assert nv == va - 12
    sim.finish_truncate_sweep(0)
    sim.check_truncate_clean(0)
    sim.check_invariants()
    sim.check_teardown_zero_leaks()


def run_fuzz(runs: int, steps: int, seed: int, mutant: Optional[str] = None) -> None:
    run_directed_oom_and_rmap(mutant=mutant)
    for r in range(runs):
        sim = Sim(seed=seed + r * 997, mutant=mutant)
        for _ in range(steps):
            pid = sim.rng.choice(list(sim.procs.keys()))
            proc = sim.procs[pid]
            op = sim.rng.choices(
                ["mmap", "fault", "mremap", "mprotect", "fork", "truncate", "tlb"],
                weights=[18, 22, 28, 6, 5, 6, 15],
            )[0]
            if op == "mmap":
                n = sim.rng.randint(1, 8)
                prot = sim.rng.choice([PROT_NONE, PROT_READ, PROT_READ | PROT_WRITE, PROT_READ | PROT_EXEC])
                if sim.rng.random() < 0.35:
                    fid = sim.rng.choice([0, 1])
                    shared = sim.rng.choice([True, False])
                    sim.sys_mmap(proc, n, prot, shared, fid, 0)
                else:
                    sim.sys_mmap(proc, n, prot, False, None, 0)
            elif op == "fault" and proc.vmas:
                v = sim.rng.choice(proc.vmas)
                va = sim.rng.randint(v.va, v.end - 1)
                sim.fault_in(proc, va, sim.rng.choice([True, False]))
            elif op == "mprotect" and proc.vmas:
                v = sim.rng.choice(proc.vmas)
                prot = sim.rng.choice([PROT_NONE, PROT_READ, PROT_READ | PROT_WRITE, PROT_READ | PROT_EXEC])
                sim.sys_mprotect(proc, v.va, v.end - v.va, prot)
            elif op == "fork" and len(sim.procs) < 3:
                sim.fork_proc(proc)
            elif op == "truncate":
                fid = sim.rng.choice([0, 1])
                fo = sim.files[fid]
                if fo.size > 1:
                    sim.start_truncate_sweep(fid, sim.rng.randint(1, fo.size - 1))
                    # Sometimes finish sweep later (after random mremaps!)
                    if sim.rng.random() < 0.5:
                        sim.finish_truncate_sweep(fid)
                        sim.check_truncate_clean(fid)
            elif op == "tlb":
                sim.tlb_fill_random()
            elif op == "mremap" and proc.vmas:
                v = sim.rng.choice(proc.vmas)
                old_va = sim.rng.randint(v.va, v.end - 1)
                max_old = v.end - old_va
                old_len = sim.rng.choice([0, max_old, sim.rng.randint(1, max_old)])
                new_len = sim.rng.randint(1, 10)
                flags = sim.rng.choice([
                    0,
                    MREMAP_MAYMOVE,
                    MREMAP_MAYMOVE | MREMAP_FIXED,
                    MREMAP_MAYMOVE | MREMAP_DONTUNMAP,
                ])
                new_va = sim.rng.randint(FLOOR_PG, TOP_PG - new_len) if (flags & MREMAP_FIXED) else 0
                if flags & MREMAP_DONTUNMAP:
                    old_len = max(1, min(max_old, 6))
                    new_len = old_len
                # Occasionally inject OOM budget
                inject_oom = sim.rng.random() < 0.15
                if inject_oom:
                    snap_vmas = copy.deepcopy(proc.vmas)
                    snap_ptes = copy.deepcopy(proc.ptes)
                    snap_frames = copy.deepcopy(sim.frames)
                    sim.pt_budget = sim.rng.randint(0, 2)
                res = sim.sys_mremap(proc, old_va, old_len, new_len, flags, new_va)
                if inject_oom:
                    sim.pt_budget = None
                    if res == ENOMEM:
                        if proc.vmas != snap_vmas or proc.ptes != snap_ptes or sim.frames != snap_frames:
                            raise InvariantError("fuzzed OOM rollback mismatch")
            sim.check_invariants()
        for fid in list(sim.files.keys()):
            sim.finish_truncate_sweep(fid)
            sim.check_truncate_clean(fid)
        sim.check_invariants()
        sim.check_teardown_zero_leaks()


MUTANTS = [
    "no_shootdown",
    "double_put",
    "leaked_frame",
    "lost_cow",
    "stale_rmap",
    "bad_rollback",
    "overlap_allowed",
]


def main() -> int:
    if len(sys.argv) >= 2 and sys.argv[1] == "mutant":
        for m in MUTANTS:
            caught = None
            try:
                run_fuzz(runs=40, steps=120, seed=17, mutant=m)
            except InvariantError as e:
                caught = str(e)
            if caught is None:
                print(f"FAIL: mutant {m} escaped!", file=sys.stderr)
                return 1
            print(f"mutant {m}: CAUGHT ({caught})")
        print(f"all {len(MUTANTS)} mutants caught")
        return 0
    runs = int(sys.argv[1]) if len(sys.argv) >= 2 else 150
    steps = int(sys.argv[2]) if len(sys.argv) >= 3 else 150
    seed = int(sys.argv[3]) if len(sys.argv) >= 4 else 42
    run_fuzz(runs=runs, steps=steps, seed=seed)
    print(f"mremap_sim: {runs} runs x {steps} steps (seed {seed}): PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
