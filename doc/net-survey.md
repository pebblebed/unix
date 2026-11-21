The network survey (PLAN.md, n1a).

The owner's question of 2026-11-15: how little must this kernel
implement for a user-space Go networking stack (Nebula, slackhq/
nebula, over gVisor's netstack as its `service` package uses it;
Tailscale's userspace-networking mode has the same shape) to be the
system's network, with the kernel giving user space only the means to
receive and transmit Ethernet frames. A survey, measured on
2026-11-15, with no kernel change.

How it was measured. Go came from the module proxy (proxy.golang.org,
reachable; go.dev and dl.google.com are refused by this session's
network policy, so not the release tarball): the container had Go
1.24.7, and Nebula v1.12.0's go.mod asks for Go 1.27.3, so every probe
is built by go1.27.4 (GOTOOLCHAIN), static, linux/amd64, CGO_ENABLED=0,
-trimpath. gVisor is the version Nebula pins,
v0.0.0-20261014193016-04d31b385980. The probes' sources are under
user/go (survey.sh builds, traces and packs them; syscalls.py turns
a trace into the call table); they are not in the gate.

    (a) hello      os.Stdout.WriteString, nothing else
    (b) timers     a timer, a goroutine parked on a pipe read, one on
                   a channel, crypto/rand, time.Now
    (c) netstack   two gVisor stacks over fdbased endpoints, each on
                   one end of socketpair(AF_UNIX, SOCK_SEQPACKET)
                   (one record one Ethernet frame), TCP between them
    (d) nebsvc     two Nebula `service` nodes in one process, a
                   lighthouse and a client, overlay in netstack,
                   outside on the loopback's UDP, TCP over the overlay
    (e) nebula     cmd/nebula as shipped, two nodes (one in a network
                   namespace over a veth pair), TUN inside, a ping
                   over the overlay
    (-) cpuid      RDRAND, RDSEED, OSXSAVE, AVX as Go reads them

Each ran under `strace -f -qq` on this machine (Linux 6.18; the
reference kernel's image has no strace), with an empty environment.
All of (a) to (d) also ran to the end on the reference kernel, Alpine
6.12.115 under QEMU -cpu max -m 512M, as rdinit; (e) needs a TUN
device and a peer and was run on this machine only. Every call each
made is in the tables below. One caution on reading them: on Linux
the runtime reads the clock through the vDSO, so clock_gettime is
absent from every trace; this kernel gives no vDSO (no
AT_SYSINFO_EHDR), and the runtime then makes the system call (present
here, below).


1. The calls
------------

Which program made each call (x), and the call's state against
syscall/ABI.md: P present, - absent (ENOSYS here).

| call              | ABI | a | b | c | d | e |
|-------------------|-----|---|---|---|---|---|
| arch_prctl        | P   | x | x | x | x | x |
| clone             | P   | x | x | x | x | x |
| close             | P   | x | x | x | x | x |
| execve            | P   | x | x | x | x | x |
| exit_group        | P   | x | x | x | x | x |
| fcntl             | P   | x | x | x | x | x |
| futex             | P   | x | x | x | x | x |
| gettid            | P   | x | x | x | x | x |
| madvise           | P   | x | x | x | x | x |
| mmap              | P   | x | x | x | x | x |
| nanosleep         | P   | x | x | x | x | x |
| openat            | P   | x | x | x | x | x |
| prlimit64         | P   | x | x | x | x | x |
| read              | P   | x | x | x | x | x |
| rt_sigaction      | P   | x | x | x | x | x |
| rt_sigprocmask    | P   | x | x | x | x | x |
| sigaltstack       | P   | x | x | x | x | x |
| write             | P   | x | x | x | x | x |
| sched_getaffinity | -   | x | x | x | x | x |
| pread64           | -   | x | x | x | x | x |
| getpid            | P   | . | x | x | x | x |
| getrandom         | P   | . | x | x | x | x |
| tgkill            | P   | . | x | . | x | x |
| rt_sigreturn      | P   | . | x | . | x | x |
| pipe2             | P   | . | x | . | . | . |
| epoll_create1     | -   | . | x | x | x | x |
| epoll_ctl         | -   | . | x | x | x | x |
| epoll_pwait       | -   | . | x | x | x | x |
| eventfd2          | -   | . | x | x | x | x |
| fstat             | P   | . | . | x | x | x |
| ppoll             | P   | . | . | x | . | x |
| readv             | P   | . | . | x | . | . |
| prctl             | -   | . | . | x | x | x |
| sendmmsg          | -   | . | . | x | x | x |
| getsockname       | -   | . | . | x | x | x |
| socketpair        | -   | . | . | x | . | . |
| newfstatat        | P   | . | . | . | x | x |
| readlinkat        | P   | . | . | . | x | x |
| sched_yield       | P   | . | . | . | x | x |
| ioctl             | P   | . | . | . | x | x |
| socket            | -   | . | . | . | x | x |
| bind              | -   | . | . | . | x | x |
| getsockopt        | -   | . | . | . | x | x |
| recvfrom          | -   | . | . | . | x | x |
| recvmmsg          | -   | . | . | . | x | x |
| sendto            | -   | . | . | . | x | x |
| shutdown          | -   | . | . | . | x | x |
| statfs            | -   | . | . | . | x | x |
| getcwd            | P   | . | . | . | . | x |
| geteuid           | P   | . | . | . | . | x |
| getegid           | P   | . | . | . | . | x |
| setsockopt        | -   | . | . | . | . | x |
| connect           | -   | . | . | . | . | x |
| listen            | -   | . | . | . | . | x |
| accept4           | -   | . | . | . | . | x |
| getpeername       | -   | . | . | . | . | x |
| mkdirat           | -   | . | . | . | . | x |
| unlinkat          | -   | . | . | . | . | x |
| umask             | -   | . | . | . | . | x |
| fchmodat          | -   | . | . | . | . | x |
| fchownat          | -   | . | . | . | . | x |

Absent: 28 calls in all; (a) makes 2 of them, (b) 6, (c) 10, (d) 17,
(e) 27. (d)'s one ioctl (SIOCSIFFLAGS) and one of its AF_INET sockets
are the probe's own, raising the loopback that a kernel booted
straight into the program leaves down; Nebula's code makes neither.

The arguments that matter, with what this kernel answers:

| call          | as the programs make it            | here                |
|---------------|------------------------------------|---------------------|
| clone         | VM FS FILES SIGHAND THREAD SYSVSEM | matches (SYSVSEM    |
|               | SETTLS, a stack, no tid words      | accepted, unused)   |
| mmap          | NULL, RW, PRIVATE ANON             | matches             |
| mmap          | NULL, PROT_NONE: 128K 1M 8M 64M    | ENOMEM from the     |
|               | 512M 512M (page summary, scavenge  | 512M: USER_MMAP_MAX |
|               | index), reserved, never touched    | is 256 MB ever      |
| mmap          | hint (randomized heap base, 1.27), | hint ignored; the   |
|               | PROT_NONE, 64M heap arena; the     | runtime then takes  |
|               | runtime checks p == hint           | any aligned address |
| mmap          | MAP_FIXED, RW, inside a PROT_NONE  | EINVAL: "cannot map |
|               | reservation: every commit (sysMap) | pages in arena"     |
| mmap          | flags 0x8 (MAP_DROPPABLE), RW: the | not made here: only |
|               | vgetrandom state                   | with a vDSO         |
| madvise       | MADV_NOHUGEPAGE (and, later in a   | EINVAL; the runtime |
|               | long run, MADV_FREE, DONTNEED)     | ignores the answer  |
| prctl         | PR_SET_VMA, PR_SET_VMA_ANON_NAME   | ENOSYS; ignored     |
| futex         | WAIT_PRIVATE (relative timeout),   | matches             |
|               | WAKE_PRIVATE                       |                     |
| rt_sigaction  | every signal: SA_SIGINFO ONSTACK   | matches             |
|               | RESTART RESTORER, mask all         |                     |
| sigaltstack   | get, then set 32K per thread       | matches             |
| tgkill        | SIGURG to a thread: preemption     | matches             |
| nanosleep     | 3 us and 20 us (osyield, usleep)   | a tick each: slow,  |
|               |                                    | not wrong           |
| clock_gettime | REALTIME and MONOTONIC (no vDSO)   | no epoch: 1970      |
| getrandom     | flags 0, 32-byte reads             | xorshift on the TSC |
| sched_getaff. | (0, 8192, buf)                     | ENOSYS: GOMAXPROCS  |
|               |                                    | becomes 1           |
| openat        | /sys/kernel/mm/transparent_hugepage| ENOENT; tolerated   |
|               | /hpage_pmd_size, /proc/self/cgroup,|                     |
|               | /proc/self/mountinfo, /sys/fs/     |                     |
|               | cgroup/cpu/cpu.cfs_*_us            |                     |
| pread64       | the cgroup files, once opened      | never reached here  |
| epoll_create1 | EPOLL_CLOEXEC, at the first        | ENOSYS: fatal       |
|               | pollable descriptor                |                     |
| eventfd2      | EFD_CLOEXEC NONBLOCK (the poller's | ENOSYS: fatal       |
|               | wake); NONBLOCK (gVisor's stop fd) |                     |
| epoll_ctl     | ADD (IN OUT RDHUP ET), DEL         | ENOSYS              |
| epoll_pwait   | the poller, a timeout or none      | ENOSYS              |
| fcntl         | F_GETFD 0..2, F_GETFL, F_SETFL     | matches             |
|               | O_NONBLOCK, F_SETFD                |                     |
| prlimit64     | RLIMIT_NOFILE, get (raised to the  | matches             |
|               | hard limit when they differ)       |                     |
| ppoll, readv  | gVisor's fd dispatcher: readv one  | present; a frame    |
|               | frame, EAGAIN, ppoll on {fd, stop} | device needs them   |
| sendmmsg      | gVisor's writes to a socket fd     | absent; to a non-   |
|               | (writev to any other fd)           | socket it is writev |
| readlinkat    | /proc/self/exe (os.Executable)     | EINVAL; tolerated   |
| ioctl         | Nebula: TUNSETIFF, SIOCGIFFLAGS,   | ENOTTY: console     |
|               | SIOCSIFFLAGS, SIOCSIFMTU,          | only                |
|               | SIOCSIFTXQLEN                      |                     |
| execve        | the image: .bss 32.3 MB in (b)-(e) | ENOMEM: 16 MB limit |

The calls the networking makes, all absent, in (d) and (e):

| call         | (d) service package         | (e) as shipped              |
|--------------|-----------------------------|-----------------------------|
| socket       | AF_INET DGRAM UDP x2;       | the same, AF_INET DGRAM x2  |
|              | AF_NETLINK RAW ROUTE x10    | (ioctls), AF_NETLINK x42,   |
|              |                             | AF_UNIX STREAM (control)    |
| bind         | UDP x2; netlink x10         | the same, AF_UNIX x1        |
| getsockopt   | SO_MARK, SO_MEMINFO,        | the same, SO_PEERCRED       |
|              | SO_PROTOCOL                 |                             |
| setsockopt   | none                        | SO_REUSEADDR (control);     |
|              |                             | SO_REUSEPORT, SO_RCVBUF(-   |
|              |                             | FORCE), SO_MARK if set      |
| recvmmsg     | UDP, 64, MSG_WAITFORONE     | the same                    |
| sendmmsg     | UDP, batches                | the same                    |
| sendto       | netlink RTM_GETADDR,        | RTM_GETLINK, GETADDR,       |
|              | RTM_GETLINK dumps           | NEWADDR, NEWROUTE, SETLINK  |
| recvfrom     | NEWLINK, NEWADDR, DONE      | the same, NLMSG_ERROR       |
| getsockname  | UDP's port; netlink         | the same                    |
| shutdown     | gonet's close (ENOTCONN)    | the same                    |
| open         | none                        | /dev/net/tun O_RDWR         |
| connect,     | none                        | the control socket          |
| listen,      |                             | /var/run/nebula/ctl.sock:   |
| accept4,     |                             | mkdirat, umask, fchmodat,   |
| getpeername  |                             | fchownat, unlinkat          |
| statfs       | (os, at start)              | the same                    |

What the runtime does where this kernel answers ENOSYS or refuses,
read in go1.27.4's source (src/runtime):

- sched_getaffinity (os_linux.go, getCPUCount): a negative answer is
  one CPU. GOMAXPROCS is 1; the program runs.
- epoll_create1, eventfd2, epoll_ctl (netpoll_epoll.go, netpollinit):
  each failure prints "runtime: epollcreate failed with 38" (or
  eventfd, epollctl) and throws. netpollinit runs at the first
  pollable descriptor: os.Pipe, any socket, an os.File in non-blocking
  mode. (a) never makes one; (b) through (e) all do. There is no
  fallback to poll.
- mmap PROT_NONE reservations (mpagealloc_64bit.go, sysInit): a nil
  answer throws "failed to reserve page summary memory"; the page
  summary is five reservations, the largest 512 MB, and the scavenge
  index another 512 MB. None is touched beyond what the heap uses, so
  they cost addresses, not frames; this kernel counts them in
  USER_MMAP_MAX (256 MB of mappings ever, proc/sys.c).
- mmap with a hint (malloc.go, sysAlloc): 128 hints are tried, each
  answer compared with the hint and unmapped if different; then
  sysReserveAligned(nil), which over-reserves and munmaps the head
  and tail. A kernel that ignores hints costs 128 calls and works,
  provided munmap trims a reservation.
- MAP_FIXED (mem_linux.go, sysMapOS): every commit of reserved heap
  is mmap(v, n, RW, MAP_FIXED); ENOMEM throws "out of memory", any
  other failure "cannot map pages in arena address space". mprotect
  of the reserved range would do the same work here but the runtime
  does not use it.
- AVX (internal/cpu/cpu_x86.go): AVX and AVX2 are used only when
  CPUID's OSXSAVE is set and XGETBV shows the YMM state enabled; with
  XSAVE off (this kernel) the runtime and the standard library take
  their SSE paths. The default GOAMD64=v1 is baseline. Measured: with
  -cpu max the reference kernel shows osxsave, avx and avx2 true; this
  kernel reports OSXSAVE clear (syscall/ABI.md), so nothing to mend.
- AT_RANDOM (os_linux.go): read for the runtime's startup seed; this
  kernel gives it (proc/exec.c). No vDSO: vgetrandom is not set up
  and getrandom is the system call.
- prctl PR_SET_VMA and MADV_NOHUGEPAGE: answers ignored.


2. On this kernel
-----------------

The kernel of main at 3ed9d0d (eaf6522 adds only PLAN's line), built
`make NOCHECK=1` in a separate tree while the gate's `make` ran,
booted with QEMU -cpu max -smp 4 -m 512M, the probes in an initramfs
of their own (user/go/survey.sh writes it), `-append init=/bin/NAME`.
Nothing was mended.

(a) hello stops in the runtime's first allocation, before main:

    syscall: 204 is not implemented (ENOSYS), from pid 1
    fatal error: failed to reserve page summary memory
    runtime.(*pageAlloc).sysInit  mpagealloc_64bit.go:81
    runtime.(*mheap).init / mallocinit / schedinit / rt0_go
    proc: pid 1 exited with status 200 and no parent

204 is sched_getaffinity (one CPU, harmless). Then, from the trace on
Linux and the source: mmap 256 KB RW, then the PROT_NONE
reservations of 128 KB, 1 MB, 8 MB and 64 MB (73 MB), then 512 MB,
which passes USER_MMAP_MAX (256 MB) and is ENOMEM. The runtime throws
and exits 2 (proc/proc.c prints the wait word with %lx: 0x200).

Past that stop, in the order the trace shows them, the next refusals
for (a) would be the second 512 MB reservation (the same limit), the
heap-base hints (ignored, survivable), and the first MAP_FIXED commit
(EINVAL, fatal: "cannot map pages in arena address space"). After
those (a)'s calls are all present.

(b) timers is refused by execve before any of its instructions:

    panic: init: exec of /bin/timers failed: 12

12 is ENOMEM: the image's writable segment has memsz 0x2043730 (32.3
MB) and proc/exec.c loads at most EXEC_MAX_PAGES (4096 pages, 16 MB).
The 32 MB is one array, crypto/internal/fips140/drbg.memory, the FIPS
module's CPU-jitter entropy buffer, in .bss of every program that
imports crypto/rand (directly or through crypto/tls, Nebula's noise
handshake, gVisor's TCP): (c) has 0x20595c8, (d) 0x20b93b8, (e)
0x20b7cb0; (a) 0x3da68. It is zero-filled and never touched unless
the FIPS entropy source is enabled. Past exec, (b) would stop as (a)
and then at the first pollable descriptor, its os.Pipe: epoll_create1
ENOSYS, "runtime: netpollinit failed".


3. Nebula's needs, and what replaces what
-----------------------------------------

As shipped (e), Nebula asks three things of a kernel's own network:

- Its outside: UDP sockets on the host's IP (socket, bind,
  getsockname, get/setsockopt, recvmmsg with MSG_WAITFORONE,
  sendmmsg), and so the kernel's UDP, IP, ARP, routing and a NIC
  driver. It enumerates the host's addresses by netlink
  (RTM_GETLINK, RTM_GETADDR dumps: Go's net.Interfaces, used by the
  lighthouse code, nicfinder/localaddrs.go) to advertise them.
- Its inside: a TUN device (/dev/net/tun, TUNSETIFF), the interface
  configured by ioctl on an AF_INET socket (SIOCSIFMTU, SIOCSIFTXQLEN,
  SIOCSIFFLAGS) and by netlink (RTM_NEWADDR, RTM_NEWROUTE,
  RTM_SETLINK).
- The applications' sockets through that device: every program on
  the host reaches the overlay with the kernel's own TCP and UDP.
- Besides: a control socket (AF_UNIX stream at a path: mkdirat,
  umask, fchmodat, fchownat, unlinkat, listen, accept4) that can be
  configured away, and the files of its configuration.

The `service` package (d) replaces the inside: the overlay is a
netstack on a channel endpoint in the process (overlay.UserDevice,
nebula.Main's deviceFactory), and the applications are the process's
own goroutines calling service.Dial and service.Listen. It does not
replace the outside: nebula.Main calls udp.NewListener (udp/
udp_linux.go), a kernel UDP socket, and there is no factory for it.
The netlink dumps stay (net.Interfaces).

So with the kernel giving only frames, what must be written in Go
that does not exist:

| piece                         | where                    | size   |
|-------------------------------|--------------------------|--------|
| a frame link endpoint         | gVisor's fdbased as is,  | 0      |
|                               | on a non-socket fd:      |        |
|                               | readv, writev, ppoll,    |        |
|                               | eventfd (stop), fstat    |        |
| the outer stack: one netstack | new, beside the service  | ~150   |
| on the frame device, static   |                          | lines  |
| address, gateway, ARP (gVisor |                          |        |
| has it)                       |                          |        |
| Nebula's outside on it: a     | new (udp.Conn over       | ~200,  |
| udp.Conn over gonet.UDPConn,  | gonet.UDPConn after udp/ | +20 in |
| and a listener factory in     | udp_generic.go's         | nebula |
| nebula.Main (or a fork)       | GenericConn)             |        |
| local addresses from the      | a patch: nicfinder over  | ~50    |
| outer stack, not netlink      | the stack's NICs         |        |
| DHCP, if not static           | new: gVisor has no DHCP  | ~400   |
|                               | client; a UDP client on  |        |
|                               | the outer stack, 0.0.0.0 |        |
|                               | and broadcast            |        |
| DNS                           | net.Resolver{PreferGo,   | ~30    |
|                               | Dial: the outer stack},  |        |
|                               | the stdlib's own client  |        |
| the system's sockets          | one of the options below | below  |

Two netstacks in the one process, then: the outer one on the wire
(the LAN's address), the inner one the overlay's (the service
package's), Nebula between them. This is Tailscale's userspace-
networking mode in shape, where tsnet sits on the kernel's UDP the
same way; that mode too would want the outside moved.

How other programs on the system (busybox, a C program calling
socket) would reach the network:

| option                  | the kernel's part             | size  |
|-------------------------|-------------------------------|-------|
| A. each program links   | nothing more than the frame   | 0     |
| the stack in            | device; but Go programs only, |       |
|                         | one stack per process, so one |       |
|                         | process owns the device (or a |       |
|                         | switch among processes)       |       |
| B. a socket layer that  | socket, bind, connect,        | large |
| forwards each call to   | listen, accept4, send/recv    |       |
| the stack's process     | (msg, mmsg, to, from),        |       |
| (Minix's inet, Fuchsia, | get/setsockopt, shutdown,     |       |
| gVisor's own netstack   | getsockname/peername as file  |       |
| behind its sentry)      | ops that block on an upcall   |       |
|                         | to the daemon, poll readiness |       |
|                         | from it, copies both ways;    |       |
|                         | Linux's numbers, so busybox   |       |
|                         | and musl unchanged            |       |
| C. a client library:    | AF_UNIX stream sockets (or a  | mid   |
| musl's socket calls     | pipe pair per connection and  |       |
| rebuilt to speak to the | a rendezvous), descriptor     |       |
| daemon (static binaries | passing (SCM_RIGHTS) to hand  |       |
| relinked; busybox       | a connection back; the daemon |       |
| rebuilt)                | answers epoll/poll for them   |       |
| D. the kernel's own     | Linux's: IP, UDP, TCP in the  | the   |
| stack (as shipped       | kernel, TUN, netlink          | most  |
| Nebula wants)           |                               |       |

The daemon of B and C is (d) plus the outer stack: one Go process
owning the frame device, Nebula and both netstacks in it.


4. The frame device under QEMU
------------------------------

| piece             | files (new)                 | proved / trusted       |
|-------------------|-----------------------------|------------------------|
| PCI configuration | arch/x86_64/hal/pci.c       | trusted: ports 0xCF8/  |
| by ports          | (mechanism #1)              | 0xCFC, a dword read of |
|                   |                             | an address; BAR sizing |
|                   |                             | by writing ones        |
| virtio-net (the   | devices/net/virtq.lean,     | proved: the rings      |
| recommendation),  | _gen, virtq.c emitted;      | (descriptor table,     |
| legacy or modern  | net.c trusted glue (feature | avail, used), indices  |
| PCI transport     | negotiation, the queues'    | mod size, a buffer out |
|                   | memory, the BAR)            | once; trusted: virtio  |
|                   |                             | 1.x's ring layout and  |
|                   |                             | its barriers, and that |
|                   |                             | the device writes only |
|                   |                             | buffers it was given   |
| e1000 (instead)   | devices/net/e1000.c and a   | the same split, more   |
|                   | descriptor ring module      | trusted registers      |
| the interrupt     | as hal/serial.c: the stub   | as the terminal's:     |
| thread            | handoff_post and EOI, the   | time/handoff.lean,     |
|                   | thread drains the used ring | trusted stub line      |
| the descriptor    | devices/net/netdev.c (open, | proved: a frame in or  |
|                   | read, write, poll, fstat as | out whole or not at    |
|                   | S_IFCHR), files/ wiring     | all, the queue bounded |
| eventfd2          | files/eventfd.lean          | proved, as the pipe's  |
| entropy           | RDRAND/RDSEED or virtio-rng | trusted: the source    |
| the clock         | s2a (CMOS epoch)            | s2a's line             |

PCI. Configuration mechanism #1 by I/O ports 0xCF8 (address) and
0xCFC (data) needs only hal/portio_prims.h, already trusted. A scan of
bus 0 (QEMU's i440FX or q35 put the NIC there) for the vendor and
device ids, the BARs read and sized, the command register's I/O,
memory and bus-master bits set, the interrupt line or an MSI
capability read. Trusted, an axiom line: the mechanism's layout and
that a BAR written all ones reads back its size mask. Smaller model.
Waits on nothing.

virtio-net against e1000. Both are DMA devices: the driver gives
physical addresses of frames and the device writes received frames
into them; with no IOMMU under QEMU's default machine, that the device
writes only the buffers it was given is an axiom either way. virtio's
interface is three rings in memory with indices and a notify register;
its driver is the smaller trusted surface (feature bits, the queue
addresses, one notify write), and the rings are data structures this
project proves well (an index ring mod a power of two, a descriptor
out at most once, as threads/thread_alloc's cache). e1000 is a
register-level NIC model: descriptor rings too, but with head and tail
registers, an EEPROM read for the MAC, link setup, and an interrupt
cause register to read and clear; more trusted lines for the same
frames. Both raise a level-triggered INTx (or MSI): the I/O APIC entry
today is edge (hal/ioapic.c's trusted line), so INTx wants a level
entry and the EOI after the drain, or MSI (a message address and data
in the capability, the vector delivered to the local APIC: no I/O APIC
line at all). Recommendation: virtio-net, modern (1.0) or legacy
transport by ports (legacy needs no memory BAR mapping), MSI if
offered else a level INTx. The memory the device writes into: frames
from the page allocator, owned by the driver (a new FRAME_OWNER),
physical address = frame's address (the kernel maps physical memory
at KERNEL_VMA), never freed while the device holds one; the ring
memory one contiguous run. Larger model for the ring proofs, smaller
for the trusted glue.

The interrupt thread. As the serial port's (devices/INVARIANTS.md,
"The interrupt side"; arch/x86_64/INVARIANTS.md, "hal/serial.c"):
the stub posts to a pinned thread and acknowledges, reading no
register; the thread drains the used ring, hands each frame to the
device's receive queue under its lock, refills the ring, and wakes
readers and the poll wait queue. time/handoff.lean's theorems (no
post lost, the handler outside the mask) carry over unchanged; one
trusted stub line. Smaller model.

The descriptor. A character device /dev/net0 (a node in the
initramfs, as /dev/console), open O_RDWR; read or readv returns one
whole frame (EAGAIN non-blocking, EINVAL or truncation if the buffer
is short: Linux's TAP answers with the frame cut; say which); write or
writev sends one frame (EINVAL above the MTU plus header); poll POLLIN
while a frame waits, POLLOUT while the transmit ring has room; fstat
S_IFCHR, which is what gVisor's fdbased reads to choose readv and
writev. A queue of NETDEV_RXQ frames; one dropped, counted, when full.
The proofs as the pipe's (files/pipe2.lean): a frame in or out whole,
the queue within its bound, no lost wake. eventfd2 is wanted too
(gVisor's stop descriptor, the runtime's poller): a counter file, a
smaller model. Smaller model for the descriptor, larger with the
queue's concurrency proofs.

Entropy. getrandom here is a xorshift stream seeded once from the TSC
(proc/sys.c): predictable from the boot time, not fit for keys, and
Nebula's keys, its handshake's ephemeral keys and gVisor's TCP
sequence numbers all come from it (crypto/rand on getrandom). Under
QEMU -cpu max (TCG), CPUID reports RDRAND and RDSEED (measured: the
cpuid probe on the reference kernel), backed by the host's getrandom.
Options: (i) RDSEED to seed a ChaCha20 DRBG in the kernel (Linux's
design), the DRBG emitted from Lean and proved to be the function its
specification says, RDSEED a trusted line (the instruction's output
is unpredictable; on real hardware a belief, not a fact); (ii)
virtio-rng, the same virtio transport as the NIC, the device's
entropy trusted the same way; (iii) both, mixed. Recommendation (i)
now, as it needs no device and no PCI, smaller model; (ii) once
virtio exists. Waits on nothing.

The clock. Certificates carry notBefore and notAfter; Nebula refuses
a certificate whose notBefore is after now (cert/cert_v2.go, Expired),
and with CLOCK_REALTIME at 1970 every certificate signed this decade
is not yet valid, so no handshake starts. s2a's epoch (the CMOS clock
read at boot, PLAN.md) is enough: a certificate's dates are in
seconds, the tick's resolution is far below that. Waits on s2a.
