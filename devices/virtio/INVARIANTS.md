virtio invariants.

This directory drives one network device and one disk. It holds
the PCI transport (virtio_pci.c, trusted), a split virtqueue's
driver side (virtq.c, emitted from virtq.lean and proved; virtq_glue.c
makes a queue, trusted), and the network device over two queues with
an interrupt thread (virtio_net.c). The disk uses queue zero
(virtio_blk.c). Both drivers are trusted. The device's side of
everything is hardware: assumed, quoted below, and summed up in one
axiom line (arch/x86_64/INVARIANTS.md, "devices/virtio/"). In the
three-part form of the root INVARIANTS.md. PLAN.md, n1i.


Definitions
-----------

Queue (struct virtq): VIRTQ_N descriptors, a power of two that
divides 65536, and three areas the device also reads and writes, a
frame each: the descriptor table, the available ring (the driver
writes it), the used ring (the device writes it). A descriptor has
one buffer for good, a frame of its own. The model has no chains.
The disk reserves two tail descriptors outside the ring protocol
as described below. Each descriptor index is below VIRTQ_N.

Mark: the driver's word for each descriptor: free (on the driver's
stack of free descriptors), held (a caller's: taken by virtq_alloc or
returned by virtq_reap, until it is offered or freed), or offered
(the device's, from virtq_offer to the virtq_reap that returns it).

The driver's own words: the marks, the free stack and its count, the
available index as last written, the used index reaped up to, the
last reaped length, the buffers' addresses. The device has no
business with them.

Totals: the number of descriptors ever offered and ever reaped on a
queue; the 16-bit indexes in the rings are the totals modulo 65536
and a ring's slot is a total modulo VIRTQ_N.

The queue's lock: virtq_lock[] (class virtq, concurrency/LOCKORDER),
one for each queue. The four operations on a queue (virtq_alloc,
virtq_free, virtq_offer, virtq_reap) are called with its lock held;
nothing is taken under it and no stub takes it.

The device's contract (virtq.lean, `Dev`): the moves a device may
make on a queue. It takes an available entry (the ring's slot and
that descriptor's three fields) only when its count of entries taken
differs from the available index; it writes a buffer only of an
entry it has taken and not returned, and only if the descriptor said
device-writable; it writes a used entry, once, for an entry it has
taken, with a length at most the descriptor's; it raises the used
index only over entries it has written; it may set the used ring's
flags to anything.

Frame: an Ethernet frame without its FCS, NET_FRAME_MIN (14) to
NET_FRAME_MAX (1514) bytes.


Relies
------

Assumed of the device (virtio 1.x; each is quoted from the
specification as this driver reads it, and each was observed on QEMU
9.2.4's virtio-net-pci in the boot test, which is evidence and not
proof):

 1. "The driver MUST ... use the first instance of each virtio
    structure type they can support" (4.1.4): a vendor capability
    (id 0x09) holds cfg_type at +3, bar at +4, offset at +8 and
    length at +12, the notify capability a notify_off_multiplier at
    +16; types 1 to 4 are the common, notify, ISR and device
    configuration structures. Observed: all four in BAR 4 (mem64,
    0x4000 bytes), multiplier 4.
 2. The common configuration structure's fields are at the offsets
    of devices/virtio/virtio.h (4.1.4.3), little-endian; a 64-bit
    field may be written as two 32-bit halves.
 3. "The driver MUST follow this sequence to initialize a device"
    (3.1.1): reset (status 0, read back 0), ACKNOWLEDGE, DRIVER,
    feature bits read and a subset written, FEATURES_OK, "re-read
    device status to ensure the FEATURES_OK bit is still set",
    queues set up, DRIVER_OK. Observed: the status read 0 at the
    first read after the reset and kept FEATURES_OK.
 4. Feature bit 32 (VERSION_1) says the modern interface; bit 5
    (VIRTIO_NET_F_MAC) that the device configuration's first six
    bytes are its MAC address (5.1.4). With only those two accepted
    the device uses neither offloads nor mergeable buffers nor a
    control queue, each frame is preceded by a 12-byte struct
    virtio_net_hdr (5.1.6) which the device ignores on transmit
    when it is zero, and a received frame is one buffer. Observed:
    features offered 0x10130bf8024 (QEMU 9.2.4's defaults behind a
    user network), accepted 0x100000020; three queues offered (the
    third the control queue, never enabled) and the device worked
    without it.
 5. Queue 0 is the receive queue and queue 1 the transmit queue
    (5.1.2). For a selected queue, queue_size reads the device's
    maximum and "the driver ... MAY write a smaller value"
    (4.1.5.1.3; a power of two); the three areas' physical addresses
    are written to queue_desc, queue_driver, queue_device, and
    queue_enable 1 enables it. Observed: 256 entries each, VIRTQ_N
    64 accepted.
 6. The split virtqueue's layout is devices/virtio/virtq.h's (2.7.5,
    2.7.6, 2.7.8): 16-byte descriptors; the available ring's flags,
    index and 16-bit entries; the used ring's flags, index and
    (32-bit id, 32-bit length) entries.
 7. The contract above, of each queue (2.7.13, 2.7.14 and 2.7.8: "the
    device ... writes ... only to the device-writable part" and "len
    is the total of bytes written to the buffer"). Under x86-TSO the
    driver's stores reach memory in program order (hal's line, "the
    store buffer"), so "the driver performs a suitable memory barrier
    to ensure the device sees the updated descriptor table and
    available ring before the next step" (2.7.13) is the order of
    virtq_offer's stores; the barrier before the notification
    decision is its fence.
 8. A write of a queue's index to the notify address (the notify
    structure's offset plus queue_notify_off times the multiplier)
    tells the device the queue has new buffers (4.1.4.4, 4.1.5.2);
    the driver sends none before DRIVER_OK.
 9. With MSI-X disabled the device signals by its INTx pin: it sets
    bit 0 of the ISR status and raises the line when it has added to
    a used ring (the driver's available flags being 0), and a read
    of the ISR status returns it, clears it and lowers the line
    (4.1.4.5). An entry used after the read raises it again.
    Observed: 124 interrupts for 124 frames out and 124 in, a
    transmit's return and its reply's arrival under one read.
10. A device that breaks 7 is outside every theorem about the areas;
    with no IOMMU a device given bus mastering can write any
    physical memory at all, and nothing here bounds it.

The frame allocator's one owner per frame
(memory_management/INVARIANTS.md): a queue's areas and buffers are
frames of owner FRAME_OWNER_VIRTIO, each handed out once and never
freed while the queue lives, so the buffers' addresses are distinct
and no one else has them (`Start.ba`).

The core lock's mutual exclusion (concurrency/INVARIANTS.md, "Core
lock"): the driver's side of a queue is sequential.

The handoff (time/handoff.lean) requires every worker to be pinned
to the CPU its stub is routed to. virtio_route keeps preemption off
across worker creation and routing.

PCI configuration access and the device's table entry
(devices/pci/INVARIANTS.md); the kernel virtual area's run
(vm/INVARIANTS.md, "The runs out at once": the BAR's run, taken once
and kept, is one of KVA_RUNS_BOOT).


Guarantees
----------

The queue's accounting, against any device that cannot write the
driver's own words (virtq_inv.lean, `pinv_reachH`; the device may
write anything else, anything at all): the free stack holds distinct
descriptors below VIRTQ_N, each marked free, and holds every
descriptor marked free (`PI`); every array the four functions index
is indexed below VIRTQ_N (`index_safe`), a descriptor a used entry
names included, since virtq_reap checks it before use and answers
VIRTQ_BAD; virtq_offer and virtq_free change the mark only of a
descriptor that was held and count a misuse otherwise, virtq_reap
only of one that was offered.

The queue, against a device within its contract (virtq_thm.lean,
`inv_greach`, from a queue as virtq_init leaves it, `Start`; for
every N that divides 65536):
- A descriptor is in one place: the driver's (free, held, or between
  two stores of an offer or a reap), the available ring's, the
  device's, or the used ring's (`CG.av`, `inf`, `us`;
  `avail_distinct`, `used_distinct`, `parts_disjoint`,
  `mine_nowhere`).
- What the device has in hand is marked offered and is that
  descriptor's buffer, no descriptor twice (`in_hand_offered`); a
  buffer whose descriptor is not marked offered is not written by
  any move of the device (`not_offered_stable`); the caller's write
  to a buffer it holds is to a buffer the device does not have
  (`touch_exclusive`); the driver writes a descriptor's fields only
  while the descriptor is not in the device's hands
  (`desc_write_mine`).
- The indexes wrap correctly: at most N descriptors are out, the
  16-bit indexes are the totals modulo 65536, and two live entries
  of a ring are in different slots (`wrap_ok`, `slot_ne`).
- virtq_reap never answers VIRTQ_BAD (`reap_never_bad`).
The proof's ghosts constrain nothing (`erase`).

Under x86-TSO (virtq_tso.lean; the driver with a store buffer, the
device reading and writing memory), against any device that cannot
write the driver's own words: seen through its buffer the driver's
run is a sequentially consistent one (`tso_reachH`), so the
accounting and the indexes above hold as stated (`tso_pinv`,
`tso_index_safe`); and the available index's store reaches memory
last (`idx_last`: when it is the next to leave the buffer, the
buffer holds nothing else), so memory never holds an available index
covering a descriptor whose stores, made before it in virtq_offer's
order, are still buffered.

Under x86-TSO with a device within its contract, reading and writing
memory (virtq_join.lean, `StepTC`; from `Start` with an empty buffer,
for N dividing 65536 and N < 65536): every state reached is related
to a state of the sequentially consistent machine with ghosts that
keeps `Inv`, whose driver is this one's view (`join_reach`), so every
guarantee of the paragraph above holds of the view (`tsoc_reach`);
the device never sees an available index covering a descriptor
whose stores are still buffered: memory's index counts the offers
whose index's store has left the buffer, and for each entry it covers
past the device's count the ring's slot and the descriptor's three
fields have no store waiting, the descriptor marked offered and its
address field its buffer's (`covered_flushed`); and a used entry the
driver reads is one the device has filled and published, read from
memory (`reap_reads_filled`). The words shared with the device and
who writes each, and the one fence (pc 31), are in the module's
docstring. virtq_sim.py checks the same on executions (mode tso: no
take over a pending store in 1.6 million steps; with the index's
store moved before the ring's, mode tso-swapped, 140 such takes). No
bound on a wait: a device may keep a buffer for ever.

A buffer is not freed while offered: a queue's frames are never
freed while the device runs (virtq_selftest frees its private
queue's after its last reap, its device being a C loop that has
returned).

The network device (virtio_net.c, trusted C over the queue).
- virtio_net_send(frame, len): one frame of NET_FRAME_MIN to
  NET_FRAME_MAX bytes, copied behind a zeroed 12-byte header into a
  transmit buffer the caller holds and offered; it never waits, and
  refuses NET_FULL when all VIRTQ_N transmit buffers are with the
  device.
- virtio_net_recv(buf, cap): the oldest received frame, header
  stripped, whole, to one caller; 0 if none. A used entry's length
  is checked against the header, NET_FRAME_MAX and the buffer
  before it is a frame; at most NET_RXQ_MAX frames wait for a
  reader, and one that arrives beyond them is dropped, counted
  (rx_dropped) and its buffer offered again, so the device is never
  short of receive buffers because nobody reads.
- virtio_net_seq, virtio_net_wait and virtio_net_readable: the wait
  of a reader, a sender or a poller; the sequence word counts up
  under its channel's sleep-queue lock, with a wake and poll_notify,
  after each frame queued and each transmit buffer returned, so a
  change between a test and the sleep is seen (the terminal's
  shape, devices/INVARIANTS.md).
- Every call of a queue's operations is under the queue's lock, with
  a descriptor the caller holds; a buffer is read or written only
  while its descriptor is held. By reading.

The interrupt. The device's INTx line (the firmware's interrupt
line register, level-triggered) is routed through the I/O APIC to
VECTOR_NET on the CPU that ran virtio_net_init. INTx and not MSI-X:
the line was there on the harness's machine and a level entry with
the acknowledgement at the device needs no message address, table
or mask, so less is trusted. The stub reads the ISR status (which
lowers the line), posts to the network thread and acknowledges:
STUB_NET_MAX = 26 steps (net_stub.lean, `net_stub_bounded`), no ring
read, no lock. The thread reaps both used rings an entry at a time,
unmasked and preemptible, each entry its own lock sections of at
most VIRTQ_SECTION_MAX; nothing masked and no lock section grows
with VIRTQ_N or with the backlog. Each of the four functions ends
within its constant of the driver's steps whatever the device does,
under x86-TSO too (virtq_bound.lean, `section_bounded`,
`section_bounded_tso`: alloc 7, offer 20, reap 15, free 10), so
VIRTQ_SECTION_MAX = max (7 + 20) (VIRTQ_REAP_BATCH * (15 + 10)) = 27
with the batch 1 (`section_max_eq`); which calls a section makes is
virtio_net.c's, by reading.

Refused, with a line: a device with no common configuration
capability (legacy-only); structures not all in one memory BAR of at
most VIRTIO_BAR_PAGES_MAX pages; no VERSION_1; no MAC; fewer than
two queues or a queue smaller than VIRTQ_N; an interrupt line that
is no I/O APIC input.

Not guaranteed: that a frame sent reaches anything; link state (the
status field is not read); more than one device; the device
surviving a reset after start (it is never reset again).


The block device (virtio_blk.c)
-------------------------------

The modern function 1af4:1042 uses the same capability, reset,
VERSION_1 and queue setup as the network device. The low word may
also include RO, BLK_SIZE and FLUSH. We assume virtio 1.x section
5.2 geometry, fixed after boot. Read capacity in 512-byte units
and the optional logical sector size under one config generation.
Reject an unstable snapshot after 1000 tries, capacities outside
signed byte offsets and sizes other than powers of two from 512
through 4096 dividing capacity.

The queue starts with all 64 slots free. Allocate three permanently
in sections of two calls and one call. Only the header is offered
and reaped. The proved free stack, index checks, release of avail
and acquire of used apply unchanged. The single-buffer Dev contract
does not describe chain DMA or its used length. We trust the driver
and device for the following extension.

* Before offer, NEXT links the 16-byte header to the data frame
  and then the status byte. FLUSH skips data. Only IN makes data
  writable. The status byte is always writable. Tail slots stay
  marked held and never enter either ring independently.
* The device follows the chain only after publication. It accesses
  each buffer within its length and direction, completes writes
  before publishing used and returns the head once. Success needs
  status zero and a used length of one plus the IN byte count.
  FLUSH success means prior writes reached stable storage.
* The adaptive disk lock serializes each kernel chunk or flush.
  The driver rounds to whole logical sectors within one bounce
  page and reads before modifying a partial sector. No CPU touches
  a live chain until reap. Each offer or reap has its own queue
  lock section. No core lock spans a copy, notification or sleep.

On a dedicated line VECTOR_BLK posts to a pinned worker. A line
shared with the network uses VECTOR_NET, reads both ISR bytes and
posts once to the network worker. Both paths fit 27 model steps
(net_stub.lean, block_stub_bounded). The worker advances a sequence
under the sleep queue lock. The submitter samples before reap and
sleeps only if unchanged. Spurious wakes cannot extend the 10000
tick deadline. A timeout or invalid head permanently stops I/O,
keeping the DMA frames pinned even if the device finishes late.
