PCI invariants.

This directory reads PCI configuration space by I/O ports 0xCF8 and
0xCFC (configuration mechanism 1) and knows what is on bus 0: the
address word, the data port and a base address register's decoding
are devices/pci/pci_cfg.c, emitted from devices/pci/pci.lean and
proved; the port traffic, its lock, the scan, the table and the boot
lines are devices/pci/pci.c, trusted (arch/x86_64/INVARIANTS.md,
"devices/pci/pci.c"). No device is driven here. In the three-part
form of the root INVARIANTS.md. PLAN.md, n1h.


Definitions
-----------

Function: one (bus, device, function) of configuration space, bus
below 256, device below 32, function below 8, with 256 bytes of
registers (the header and the capability list; no extended space is
read). Present when its vendor id is not 0xFFFF.

Address word (pci_cfg_addr): bit 31 set (enable), bits 30..24 clear,
the bus in bits 23..16, the device in 15..11, the function in 10..8,
the offset's dword in 7..2, bits 1..0 clear. Each argument is taken
modulo its field's width.

Data port (pci_cfg_port): for an access of 1, 2 or 4 bytes at an
offset aligned to its size, 0xCFC plus the offset's low two bits.

Configuration lock: pci_cfg_lock, a core lock (class pcicfg,
concurrency/LOCKORDER), held from an address write to the data
access it selects; nothing is taken under it.

BAR: a base address register, at 0x10 + 4i, six for header type 0
and two for type 1; none is read for type 2 (CardBus). Its kind
(pci_bar_kind): I/O (bit 0 set), 32-bit memory (bits 2..0 000),
64-bit memory (100; the next BAR is its high word), or reserved
(010, 110). Its base (pci_bar_base): bits 31..2 of an I/O BAR, bits
31..4 of a memory BAR, with a 64-bit one's high word above. Its size
(pci_bar_size): the lowest set bit, above the type bits, of what the
BAR (or the 64-bit pair) reads back after ones are written to it,
0 if none; a BAR of size 0 is PCI_BAR_NONE, not implemented.

The table: struct pci_func per present function of bus 0, at most
PCI_FUNCS_MAX, in the order of the scan (device, then function):
vendor, device, class, subclass, programming interface, header type,
the interrupt line and pin as the firmware left them, the BARs, and
the offsets of the MSI capability, the MSI-X capability and of the
first PCI_VCAPS_MAX vendor-specific capabilities (id 0x09; virtio's
structures are these), in list order.


Relies
------

Ports 0xCF8 and 0xCFC are configuration mechanism 1, a write-ones
probe reads back a BAR's size mask, and a capability list is as PCI
3.0 says: arch/x86_64/INVARIANTS.md, "devices/pci/pci.c" (trusted).
The 8-bit port instructions: arch/x86_64/INVARIANTS.md,
"hal/portio_prims.h"; the 16- and 32-bit ones are in the same line
as pci.c.

The core lock's mutual exclusion and its preemption count:
concurrency/INVARIANTS.md, "Core lock".


Guarantees
----------

Configuration access. pci_cfg_read8/16/32 and pci_cfg_write8/16/32
of (bus, dev, fn, off), for an offset aligned to the access's size,
read or write those bytes of that function's configuration space,
from any CPU, at most one access on the machine at a time. Proved of
the arithmetic (devices/pci/pci.lean): the address word is below
2^32 with bit 31 set and bits 30..24 and 1..0 clear (`addr_enable`,
`addr_reserved`, `addr_lt`), each field is recovered from it
(`addr_bus`, `addr_dev`, `addr_fn`, `addr_off`), so two different
(bus, device, function, dword offset) in range give two different
words (`addr_inj`); the data port of an access of 1, 2 or 4 bytes is
inside 0xCFC..0xCFF, aligned to the size (`port_window`), and is
0xCFC plus the offset's low bits when the offset is aligned
(`port_aligned`). The programs compute those functions from any
arguments and write no memory (`addr_tr`, `port_tr`).

The scan. pci_scan, once, from start_kernel on the boot CPU just
after smp_start and before any thread is created (the other CPUs
are in their idle loops and touch no PCI register; before
smp_start, the probes' remapping in QEMU slowed the APs past its
fixed wait), records every present function of
bus 0 in the table: function 0 of each device, and functions 1 to 7
where function 0's header type has bit 7 set. It prints one line per
function, built whole and written by one printk:

  pci: BB:DD.F VVVV:DDDD class CC.SS header HH irq N pin P
    [barI KIND BASE/SIZE]... [msi O] [msix O] [vendor O...]
    [caps cut] [bridge to bus N, not followed]

(hex but for irq, pin and the BAR's index), then "pci: bus 0
scanned, N functions". A function's BARs are probed with its command
register's I/O and memory bits clear, each BAR's value restored
after its probe and the command register after the last; its
other bits (bus master, interrupt disable) are written back as they
were read, and no device is enabled, configured or driven. Proved
of the decoding: the programs compute the kind and base (`kind_tr`,
`base_tr`; below 2^64 of 32-bit words, `base_lt`), the size is a
power of two that divides the stripped readback and whose double
does not (`size_tr`), and a BAR whose address bits k and up of W are
writable, which is what such a BAR's probe reads back, is decoded as
2^k whatever its type bits (`size_probe`; W = 32, 64 for a pair, 16
for an I/O BAR whose upper half reads zero).

The capability list. Where the status register's bit 4 is set and
the header type is 0 or 1, the list from the pointer at 0x34 is
walked, each entry's id and next pointer, the low two bits of a
pointer ignored, ending at a pointer below 0x40 or after
PCI_CAPS_MAX entries, so a list that loops or points into the
header ends ("caps cut" says the bound ended it).

Bridges and other buses: only bus 0 is scanned. A PCI-to-PCI bridge
(header type 1) is recorded and listed with its secondary bus and
"not followed"; a CardBus bridge (type 2) likewise; nothing behind
either is read. A host bridge (class 06.00) and an ISA bridge (06.01)
are header type 0 functions like any other.

Lookup. pci_find(vendor, device), after the scan, from any CPU,
returns the first table entry with those ids or NULL. The table is
written only by the scan, before any thread is created, so an entry
read by a thread is as the scan left it: the boot CPU's stores are
seen in program order (x86-TSO), and the scan's precede the stores
that create and publish the thread.

Not guaranteed: anything about a device beyond what its
configuration space said at boot; that the firmware's interrupt
line is routed anywhere (nothing here touches the I/O APIC); a BAR's
address mapped (nothing is mapped).
