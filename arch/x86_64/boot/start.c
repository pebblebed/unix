/* Copyright 2026 Pebblebed Management Company, LLC. */
/* First C on x86_64. Called by boot.S in long mode at the high address
 * with interrupts masked. Consoles, GDT and IDT, the optional
 * self-test, the scheduler with this context as idle, the timer
 * thread, the x2APIC timer calibrated against the PIT, the other
 * CPUs, the test threads (busy, sleeping, remotely created), and the
 * idle loop. */
#include <stdint.h>
#include "arch/x86_64/boot/layout.h"
#include "arch/x86_64/boot/multiboot.h"
#include "arch/x86_64/hal/keyboard.h"
#include "arch/x86_64/hal/serial.h"
#include "arch/x86_64/hal/vga.h"
#include "arch/x86_64/hal/intr.h"
#include "arch/x86_64/hal/trap.h"
#include "arch/x86_64/hal/cpu_prims.h"
#include "arch/x86_64/hal/apic.h"
#include "arch/x86_64/hal/mmu.h"
#include "concurrency/xcall.h"
#include "concurrency/corelock_prims.h"
#include "vm/space.h"
#include "vm/kva.h"
#include "vm/kva_region.h"
#include "vm/slot_arena.h"
#include "devices/console/console.h"
#include "lib/string.h"
#include "time/tick.h"
#include "scheduler/sched.h"
#include "scheduler/ccb.h"
#include "scheduler/runqueue.h"
#include "scheduler/lender_prims.h"
#include "concurrency/lend.h"
#include "scheduler/sleepq.h"
#include "concurrency/corelock.h"
#include "arch/x86_64/hal/smp.h"
#include "threads/thread_prims.h"
#include "threads/thread_alloc_prims.h"
#include "time/callout.h"
#include "concurrency/adaptive.h"
#include "concurrency/lockorder.h"
#include "concurrency/turnstile.h"
#include "memory_management/boot_alloc.h"
#include "memory_management/poison.h"
#include "memory_management/page_alloc/frame.h"
#include "memory_management/slab_alloc/slab.h"
#include "vm/kstack.h"
#include "files/fd.h"
#include "threads/thread.h"
#include "arch/x86_64/hal/user.h"
#include "proc/proc.h"
#include "files/vfs.h"
#include "files/fuse.h"
#include "files/tmpfs.h"
#include "files/mtab_prims.h"
#include "files/vnode_prims.h"
#include "devices/tty/tty.h"
#include "arch/x86_64/hal/ioapic.h"
#include "arch/x86_64/hal/rtc.h"
#include "devices/pci/pci.h"
#include "devices/virtio/virtio.h"
#include "devices/virtio/virtq.h"
#include "devices/virtio/virtio_net.h"
#include "devices/virtio/virtio_blk.h"
#include "time/epoch.h"
#include "random/random.h"
#include "syscall/syscall.h"
#include "lib/panic.h"

void start_kernel(uint32_t magic, uint32_t info_phys);

/* The adaptive lock, exercised: every busy thread takes it each round
 * and holds it long enough to be preempted while holding, so waiters
 * see the holder off CPU and block on the turnstile, and the release
 * wakes them. The inside flag catches two holders. */
static struct adaptive demo_lock = ADAPTIVE_INIT(ADAPTIVE_DEMO);
static volatile uint64_t demo_inside, demo_count;

static void demo_lock_round(void)
{
    adaptive_acquire(&demo_lock);
    if (demo_inside)
        panic("adaptive lock: two threads inside");
    demo_inside = 1;
    for (volatile uint64_t spin = 0; spin < 3000000; spin++)
        ;
    demo_count++;
    demo_inside = 0;
    adaptive_release(&demo_lock);
}

/* With "init=NAME" the console is the named program's: the exercise
 * threads still run and preempt it, and do not report, so no
 * line of theirs lands inside one of its (test/diff/run.sh compares
 * its lines with Linux's). "reports" beside it keeps the reports on,
 * for a program judged by the boot test with the exercise's lines
 * (user/t_hold.c). */
/* False until this CPU, the boot CPU, is about to unmask for the
 * first time (kmain, below); the lock order's check exempts a masked
 * adaptive acquire only while it is false (concurrency/lockorder.h). */
bool boot_cpu_unmasked;

static bool quiet_reports;

/* The frame allocator under contention: every busy thread takes a
 * frame and an object each round, writes them, and gives them back.
 * It runs while user programs do, and they can hold every frame
 * (PLAN.md, m4): a round that finds no frame, or no object, gives back
 * what it took and is skipped, and the next round tries again; the
 * first such round is reported, once. frame_rounds counts the whole
 * rounds. */
static volatile uint64_t frame_rounds;
static bool frame_short_said;

static void frame_round(const char *name, uint64_t round)
{
    struct frame *f = frame_alloc(FRAME_OWNER_TEST);
    void *o = f != FRAME_NONE ? kmalloc(200) : NULL;
    if (o == NULL) {
        if (f != FRAME_NONE)
            frame_free(f);
        if (!__atomic_exchange_n(&frame_short_said, true, __ATOMIC_RELAXED) && !quiet_reports)
            printk("kthread %s: round %lu found no %s; a short round is skipped, reported this once\n",
                   name, round, f == FRAME_NONE ? "frame" : "object");
        return;
    }
    uint64_t *w = frame_virt(f);
    w[0] = frame_phys(f);
    memset(o, 0x5a, 200);
    if (w[0] != frame_phys(f) || ((uint8_t *)o)[199] != 0x5a)
        panic("memory: frame or object did not hold its value");
    kfree(o);
    frame_free(f);
    frame_rounds++;
}

/* Before smp_start, no other CPU can reuse the freed storage. */
static void poison_expect(const uint8_t *p, uint64_t size, uint8_t value)
{
    for (uint64_t i = 0; i < size; i++)
        if (p[i] != value)
            panic("mem selftest: poison byte %lu got %x expected %x", i, p[i], value);
}

/* The allocators, once, on the boot CPU: frames are distinct and come
 * back, objects are distinct and come back. */
static void mem_selftest(void)
{
    enum { N = 64 };
    static struct frame *fr[N];
    static void *ob[N];
    uint64_t before = frame_nfree;
    for (int i = 0; i < N; i++) {
        fr[i] = frame_alloc(FRAME_OWNER_TEST);
        if (fr[i] == FRAME_NONE || fr[i]->owner != FRAME_OWNER_TEST || frame_phys(fr[i]) < 0x100000)
            panic("mem selftest: bad frame %d", i);
        for (int j = 0; j < i; j++)
            if (fr[j] == fr[i])
                panic("mem selftest: frame %d handed out twice", i);
    }
    if (frame_nfree != before - N)
        panic("mem selftest: count %lu after %d allocations from %lu", frame_nfree, N, before);
    for (int i = 0; i < N; i++) {
        if (mem_poison_on)
            poison_expect(frame_virt(fr[i]), FRAME_SIZE, MEM_POISON_ALLOC);
        frame_free(fr[i]);
        if (mem_poison_on)
            poison_expect(frame_virt(fr[i]), FRAME_SIZE, MEM_POISON_FREE);
    }
    if (frame_nfree != before)
        panic("mem selftest: count %lu after the frees, expected %lu", frame_nfree, before);
    for (int i = 0; i < N; i++) {
        ob[i] = kmalloc(16 + (40 * (uint64_t)i) % (KMALLOC_MAX - 16));
        if (!ob[i])
            panic("mem selftest: kmalloc %d failed", i);
        if (mem_poison_on && i == 1)   /* 56 bytes rounds up to 64 */
            poison_expect(ob[i], 64, MEM_POISON_ALLOC);
        memset(ob[i], i, 16);
        for (int j = 0; j < i; j++)
            if (ob[j] == ob[i])
                panic("mem selftest: object %d handed out twice", i);
    }
    for (int i = 0; i < N; i++) {
        if (((uint8_t *)ob[i])[15] != (uint8_t)i)
            panic("mem selftest: object %d overwritten", i);
        kfree(ob[i]);
        if (mem_poison_on && i == 1)
            poison_expect((uint8_t *)ob[i] + 8, 64 - 8, MEM_POISON_FREE);
    }
    /* A frame's return: one frame's worth of 16-byte objects and one
     * more span two frames; with all freed, the class keeps one and
     * gives the other back (INVARIANTS.md, "Slab": "A frame goes
     * back"). A deliberate bad free would stop the kernel by design,
     * so none is made here. */
    enum { M = FRAME_SIZE / 16 + 1 };
    static void *sm[M];
    for (int i = 0; i < M; i++) {
        sm[i] = kmalloc(16);
        if (!sm[i] || (uint64_t)sm[i] % 16 != 0)
            panic("mem selftest: kmalloc(16) %d failed or misaligned", i);
        for (int j = 0; j < i; j++)
            if (sm[j] == sm[i])
                panic("mem selftest: 16-byte object %d handed out twice", i);
    }
    uint64_t held = frame_nfree;
    for (int i = 0; i < M; i++)
        kfree(sm[i]);
    if (frame_nfree != held + 1)
        panic("mem selftest: count %lu after freeing two frames of objects, expected %lu", frame_nfree, held + 1);
    printk("mem: selftest ok, %lu frames free\n", frame_nfree);
}

/* Cross-calls under contention: every busy thread asks every CPU to
 * count, each round, so CPUs cross-call each other at once and the
 * waits still return (concurrency/INVARIANTS.md, "Cross-calls"). */
static volatile uint64_t xcall_rounds;

static void xcall_round(void)
{
    xcall(XCALL_TEST_COUNT, 0, kernel_cpus);
    __atomic_fetch_add(&xcall_rounds, 1, __ATOMIC_RELAXED);
}

/* The mount table after boot, exercised (PLAN.md, u1b; files/
 * INVARIANTS.md, "The mount table after boot"). A filesystem of one
 * directory with nothing in it is mounted on /etc and unmounted,
 * MT_ROUNDS times, while MT_WALKERS other kernel threads walk paths
 * through /etc without a pause. Every lookup is checked: before a
 * mount and after its unmount /etc is the initramfs's directory and
 * /etc/motd what the image has there (the gate's has a file; an
 * image may have none, and one with no directory /etc skips the test
 * with a line that says so); while mounted /etc is the mount's root,
 * /etc/motd is not there and /etc/.. is the namespace's root; a
 * walker, which may run at any instant of a mount or an unmount, sees
 * one or the other for each path and nothing else. A second mount on
 * the directory is refused both ways it can be asked (on the mount's
 * root, which is where a walk of /etc arrives; on the covered
 * directory itself); an unmount while a vnode of the mount is held is
 * refused, and after the reference is put it is done. At the end the
 * table is as it was: one record published, the root mount; nothing
 * covers /etc, its flag clear and its count what it was. */
/* Judged by the boot test's default case only, and long on a busy
 * host (the unmount waits for an instant with no walker inside): the
 * boots that judge something else on a budget of seconds, "selftest="
 * and "storm", skip it (the stop case's panic came too late in 5
 * boots of 12 beside a load with it, 2026-11-16). */
static bool mt_skip;
#define MT_ROUNDS  40
#define MT_WALKERS 3
#define MT_INST    2

static struct mt_inst {
    struct vnode root;
    uint64_t used;
} mt_inst[MT_INST];

static struct {
    struct vnode *under;                 /* the initramfs's /etc */
    struct vnode *top;                   /* the namespace's root */
    uint64_t stop, done, walks, saw_under, saw_mount, bad;
    uint64_t seen[MT_WALKERS][2];           /* walker i has seen the directory, the mount */
} mt_;

static bool mt_is_root(const struct vnode *v)
{
    return v == &mt_inst[0].root || v == &mt_inst[1].root;
}

static uint64_t mt_lookup(struct vnode *dir, const char *name, uint64_t len, struct vnode **out)
{
    if (len == 2 && name[0] == '.' && name[1] == '.') {  /* a root is its own "..": asked only when not mounted */
        *out = vnode_get(dir);
        return 0;
    }
    return ERR(ENOENT);
}

static void mt_release(struct vnode *v) { (void)v; }

static const struct vnode_ops mt_vops = { .lookup = mt_lookup, .release = mt_release };

static uint64_t mt_mount(struct mount *m, const void *source, uint64_t len, struct vnode **root)
{
    (void)source; (void)len;
    for (uint64_t i = 0; i < MT_INST; i++) {
        struct mt_inst *n = &mt_inst[i];
        if (__atomic_exchange_n(&n->used, 1, __ATOMIC_ACQ_REL) != 0)
            continue;
        memset(&n->root, 0, sizeof n->root);
        n->root.ops = &mt_vops;
        n->root.mnt = m;
        n->root.mode = S_IFDIR | 0755;
        n->root.ino = 1;
        n->root.nlink = 2;
        n->root.refs = 2;                /* the filesystem's own and the mount's */
        m->priv = n;
        *root = &n->root;
        return 0;
    }
    return ERR(ENOMEM);
}

/* Exact: the instance has one vnode, so "a vnode of the mount is
 * referenced" is one word, read under the mount lock; a lookup inside
 * finds only that vnode again. Three are not a holder's: the
 * filesystem's, the mount's, the unmounter's. */
static uint64_t mt_busy(struct mount *m)
{
    struct mt_inst *n = m->priv;
    return __atomic_load_n(&n->root.refs, __ATOMIC_ACQUIRE) != 3;
}

static void mt_unmount(struct mount *m)
{
    struct mt_inst *n = m->priv;
    if (__atomic_load_n(&n->root.refs, __ATOMIC_ACQUIRE) != 1)
        panic("mount selftest: an instance torn down with %lu references", n->root.refs);
    __atomic_store_n(&n->root.refs, 0, __ATOMIC_RELEASE);
    __atomic_store_n(&n->used, 0, __ATOMIC_RELEASE);
}

static const struct fs_ops mt_fsops = { .mount = mt_mount, .busy = mt_busy, .unmount = mt_unmount };
static struct fs_type mt_type = { .name = "mtest", .ops = &mt_fsops };

/* One path looked up: 0 the initramfs's side, 1 the mount's, 2 neither. */
static uint64_t mt_look(void)
{
    struct vnode *v = NULL;
    uint64_t side = 2;
    uint64_t r = vfs_lookup_root("/etc", true, &v);
    if (r == 0) {
        side = v == mt_.under ? 0 : mt_is_root(v) ? 1 : 2;
        vnode_put(v);
    }
    return side;
}

static bool mt_motd(bool *found)
{
    struct vnode *v = NULL;
    uint64_t r = vfs_lookup_root("/etc/../etc/motd", true, &v);
    if (r == 0) {
        bool ok = v->mnt == mt_.under->mnt;
        vnode_put(v);
        *found = true;
        return ok;
    }
    *found = false;
    return r == ERR(ENOENT);
}

static bool mt_up(void)
{
    struct vnode *v = NULL;
    uint64_t r = vfs_lookup_root("/etc/..", true, &v);
    if (r != 0)
        return false;
    bool ok = v == mt_.top;
    vnode_put(v);
    return ok;
}

static void mt_walker(void *arg)
{
    uint64_t me = (uint64_t)arg;
    while (__atomic_load_n(&mt_.stop, __ATOMIC_ACQUIRE) == 0) {
        bool found;
        uint64_t side = mt_look();
        if (side == 2 || !mt_motd(&found) || !mt_up())
            (void)__atomic_fetch_add(&mt_.bad, 1, __ATOMIC_ACQ_REL);
        (void)__atomic_fetch_add(side == 0 ? &mt_.saw_under : &mt_.saw_mount, 1, __ATOMIC_ACQ_REL);
        (void)__atomic_fetch_add(&mt_.walks, 1, __ATOMIC_ACQ_REL);
        if (side < 2)
            __atomic_store_n(&mt_.seen[me][side], 1, __ATOMIC_RELEASE);
    }
    (void)__atomic_fetch_add(&mt_.done, 1, __ATOMIC_ACQ_REL);
}

/* The selftest's line claims walks that saw the directory and walks
 * that saw the mount. A busy host can keep every walker off its cpu
 * for the whole of a short window (54 boots of 120 beside a load saw
 * 0 the mount, 2026-11-16), so the test waits for what it claims:
 * each walker to have seen side `side`, at most MT_WAIT ticks. */
#define MT_WAIT 2000
static bool mt_all_seen(uint64_t side)
{
    for (uint64_t i = 0; i < MT_WALKERS; i++)
        if (__atomic_load_n(&mt_.seen[i][side], __ATOMIC_ACQUIRE) == 0)
            return false;
    return true;
}

static void mt_await(uint64_t side)
{
    for (uint64_t t = 0; !mt_all_seen(side); t++) {
        if (t == MT_WAIT)
            panic("mount selftest: a walker did not see %s in %u ticks", side == 0 ? "the directory" : "the mount", MT_WAIT);
        if (mt_look() != side)
            panic("mount selftest: /etc changed sides with no mount or unmount");
        sleep_ticks(1);
    }
}

static uint64_t mt_published(void)
{
    uint64_t n = 0;
    for (struct mount *m = mounts; m != NULL; m = m->next)
        n += __atomic_load_n(&m->root, __ATOMIC_ACQUIRE) != NULL;
    return n;
}

static void mount_selftest(void)
{
    bool found;
    if (mt_skip) {
        printk("mount selftest: skipped, this boot judges something else\n");
        return;
    }
    fs_register(&mt_type);
    memset(&mt_, 0, sizeof mt_);
    mt_.top = vfs_root();
    /* What an image holds is not the kernel's to assume: with no
     * directory /etc there is nothing to mount on and the test says
     * so; /etc/motd is looked up as what it was before the first
     * mount, a file or a name that is not there. */
    if (vfs_lookup_root("/etc", true, &mt_.under) != 0) {
        printk("mount selftest: skipped, this image has no /etc to mount on\n");
        vnode_put(mt_.top);
        return;
    }
    if (!S_ISDIR(mt_.under->mode)) {
        printk("mount selftest: skipped, this image's /etc is not a directory\n");
        vnode_put(mt_.under);
        vnode_put(mt_.top);
        return;
    }
    uint64_t refs0 = __atomic_load_n(&mt_.under->refs, __ATOMIC_ACQUIRE);
    uint64_t pub0 = mt_published();
    bool motd;                                       /* the image has /etc/motd */
    if (mt_look() != 0 || !mt_motd(&motd) || !mt_up())
        panic("mount selftest: the lookups before a mount");
    for (uint64_t i = 0; i < MT_WALKERS; i++)
        thread_create("mntwalk", mt_walker, (void *)i, 1);

    uint64_t retried = 0;
    for (uint64_t round = 0; round < MT_ROUNDS; round++) {
        uint64_t r = vfs_mount("mtest", NULL, 0, mt_.under);
        if (r != 0)
            panic("mount selftest: round %lu: the mount answered %lx", round, r);
        struct vnode *held = NULL;
        if (vfs_lookup_root("/etc", true, &held) != 0 || !mt_is_root(held))
            panic("mount selftest: round %lu: /etc is not the mount's root", round);
        if (!mt_motd(&found) || found || !mt_up())
            panic("mount selftest: round %lu: the lookups while mounted", round);
        for (uint64_t i = 0; i < 64; i++)            /* and for a while, so the walkers meet the mount */
            if (mt_look() != 1)
                panic("mount selftest: round %lu: /etc left the mount with no unmount", round);
        mt_await(1);                                 /* until each walker has, once */
        /* A second mount on the directory, both ways. */
        if (vfs_mount("mtest", NULL, 0, held) != ERR(EBUSY))
            panic("mount selftest: a mount on a mount's root was not refused");
        if (vfs_mount("mtest", NULL, 0, mt_.under) != ERR(EBUSY))
            panic("mount selftest: a mount on a covered directory was not refused");
        /* An unmount while a vnode of the mount is held: `held` has two
         * references of this thread's, and each call consumes one. */
        (void)vnode_get(held);
        if (vfs_umount(held) != ERR(EBUSY))
            panic("mount selftest: an unmount with a vnode held was not refused");
        if (mt_look() != 1)
            panic("mount selftest: a refused unmount left /etc uncovered");
        /* After it is put: done, once no walker is passing through. */
        for (uint64_t tries = 0;; tries++) {
            r = vfs_umount(held);
            if (r == 0)
                break;
            /* A walker holds the mount's root for the length of a walk,
             * and a host that takes its cpu away mid-walk makes that long
             * (one boot of 120 beside a load refused 100000 tries on end,
             * 2026-11-16): the bound is in ticks, not tries. */
            if (r != ERR(EBUSY) || tries == 1000 * (uint64_t)MT_WAIT)
                panic("mount selftest: round %lu: the unmount answered %lx after %lu tries", round, r, tries);
            retried++;
            if (tries % 1000 == 999)
                sleep_ticks(1);
            if (vfs_lookup_root("/etc", true, &held) != 0 || !mt_is_root(held))
                panic("mount selftest: round %lu: the mount went away under a refused unmount", round);
        }
        if (mt_look() != 0 || !mt_motd(&found) || found != motd || !mt_up())
            panic("mount selftest: round %lu: the lookups after the unmount", round);
        if (round % 8 == 7)
            sleep_ticks(1);
    }

    mt_await(0);
    __atomic_store_n(&mt_.stop, 1, __ATOMIC_RELEASE);
    for (uint64_t i = 0; __atomic_load_n(&mt_.done, __ATOMIC_ACQUIRE) != MT_WALKERS; i++) {
        if (i == 2000)
            panic("mount selftest: the walkers did not end");
        sleep_ticks(1);
    }
    if (mt_.bad != 0)
        panic("mount selftest: %lu of %lu walks arrived where neither table names", mt_.bad, mt_.walks);
    if (mt_.walks == 0)
        panic("mount selftest: no walk ran beside the mounts");
    if (mt_published() != pub0 || mount_covering(mt_.under) != NULL ||
        __atomic_load_n(&mt_.under->mounted, __ATOMIC_ACQUIRE) != 0 ||
        __atomic_load_n(&mt_.under->refs, __ATOMIC_ACQUIRE) != refs0 || mt_inst[0].used != 0 || mt_inst[1].used != 0)
        panic("mount selftest: the table is not as it was");
    printk("mount selftest: ok, %lu mounts and unmounts of /etc beside %lu walks on %u threads "
           "(%lu saw the directory, %lu the mount, %lu unmounts retried past a walker); "
           "a second mount and an unmount with a vnode held refused; the table as it was%s\n",
           (uint64_t)MT_ROUNDS, mt_.walks, MT_WALKERS, mt_.saw_under, mt_.saw_mount, retried,
           motd ? "" : " (this image has no /etc/motd: looked up as absent throughout)");
    vnode_put(mt_.under);
    vnode_put(mt_.top);
}

/* A kernel thread that never yields: it runs until the tick preempts
 * it, so two of them at one priority alternate by timeslice. */
static void kthread_busy(void *arg)
{
    const char *name = arg;
    for (uint64_t round = 1;; round++) {
        demo_lock_round();
        frame_round(name, round);
        xcall_round();
        for (volatile uint64_t spin = 0; spin < 7000000; spin++)
            ;
        if (!quiet_reports)
            printk("kthread %s: round %lu, tick %lu, lock %lu/%lu, frames %lu, xcalls %lu, cpu %lu\n",
               name, round, ticks_read(), demo_count, turnstile_blocks, frame_rounds, xcall_rounds,
               cpu_id());
    }
}

/* "selftest=inversion": the judge of priority lending (PEB-1099), on
 * the fault of PEB-1157.
 *
 * A thread of a worse level (2) holds an adaptive lock and spins
 * until the waiter asks (inv_go). Threads of a better level (1) yield
 * for ever on every CPU, INV_PER of them a CPU, so that every pick
 * finds one queued and, by the pick's rule, the holder is preempted
 * and never given a CPU again at level 2. A thread of that better
 * level then sets inv_go and asks for the lock. The holder must run
 * to observe inv_go and release, which only lending it the waiter's
 * level does. The judge: the waiter has the lock within INV_BOUND
 * ticks. One line is printed either way, then the yielders are told
 * to stop, so the boot goes on.
 *
 * Three yielders a CPU, not one. That was needed until the pick was
 * limited by level (PEB-726, 2026-12-12): the pass picked before it
 * queued the yielding thread again, so a lone yielder alternated
 * with the worse level and the waiter would have had the lock by
 * that, with no lending. Since then a yielder's pass picks at its
 * own level or better and one yielder a CPU would starve the holder
 * as well; three are kept, and the VOID below for a CPU with fewer
 * than two, so that the case judges lending the same on a kernel
 * with the old pick. Not pinned: the pick takes the pinned queue
 * first among the levels within its limit, so pinned yielders would
 * keep the holder off the CPU with lending too (the holder, lent
 * level 1, stands on a stealable queue behind them), and the case
 * could never pass.
 *
 * Gated by inv_go rather than a fixed iteration count: a fixed spin
 * finished before the yielders were set up on real hardware (KVM),
 * releasing before the waiter asked. Holding until inv_go forms the
 * inversion at any CPU speed.
 *
 * VOID, not a verdict, in three cases, so that none can be read as a
 * pass or a fail. The holder had released before the waiter asked;
 * the holder still ran at level 2 during the starvation check before
 * the waiter asked; or some CPU was seen with fewer than two
 * yielders (they are placed a CPU on in turn as they are made,
 * scheduler/INVARIANTS.md, "A thread's home", which is measured and
 * no theorem, and a CPU with one or none would give the holder slices
 * there with no lending). Each yielder says which CPU it is on at
 * every yield, and the case counts them at every tick of its wait;
 * the line prints the fewest it saw on each CPU. VOID was chosen over
 * only printing the placement because a line that says "has the lock"
 * beside a thin CPU would be read as a pass. */
#define INV_PER 3
#define INV_YIELDERS (MAX_CPUS * INV_PER)
#define INV_BOUND 600
static bool inversion_wanted;
/* Set by the bring-up thread once the boot's last creator that may
 * not block has run. Such a creator has the boot's cache of thread
 * units alone (threads/thread_alloc_unit.c, THREAD_CACHE_BOOT;
 * threads/INVARIANTS.md, "Creation never blocks") and thread_new
 * panics when it finds the cache empty. They are: the boot CPU's
 * idle context in kmain (its timer thread, the reaper, the bring-up
 * thread and the exercise's own threads, "remote" the last), each
 * other CPU's idle context for its timer thread, before kmain makes
 * any, and the interrupt threads made with preemption off through
 * virtio_route, the last possible creators. A thread
 * that may block takes from the same cache while it has units, so
 * a case that makes threads of its own either pays for them or
 * waits here before it makes the first (PEB-1166). The storm and
 * the requeue case pay: storm_pay pushes a fresh unit for every
 * thread before the first is made, their pinners and wakers
 * included, so the cache is never lower than with neither, and
 * they run beside the whole bring-up. The inversion judge waits
 * (fifteen threads; made before, they drained the cache, and a
 * boot in which the judge ended early panicked making the net
 * thread: PEB-1099, S5's first gate). The spawner waits: its
 * threads exit, SPAWN_PER_ROUND a round, and how many are not yet
 * reaped when the next round is made is the reaper's timing, which
 * nothing bounds; what it is for, the cache turning over while
 * user programs run, begins after the bring-up. The rest of the
 * bring-up (the FUSE, mount, user and ring 3 selftests) still runs
 * beside both. */
static uint64_t boot_creators_done;

static void boot_creators_wait(void)
{
    while (__atomic_load_n(&boot_creators_done, __ATOMIC_ACQUIRE) == 0)
        sleep_ticks(1);
}
static struct adaptive inv_lock = ADAPTIVE_INIT(ADAPTIVE_DEMO);
static uint64_t inv_held, inv_go, inv_low_loops, inv_stop, inv_got, inv_released, inv_yields;
static uint64_t inv_on[INV_YIELDERS];   /* yielder i's CPU plus one, as it last said; 0 not yet */

static void kthread_inv_low(void *arg)
{
    (void)arg;
    adaptive_acquire(&inv_lock);
    __atomic_store_n(&inv_held, 1, __ATOMIC_RELEASE);
    uint64_t loops = 0;
    while (__atomic_load_n(&inv_go, __ATOMIC_ACQUIRE) == 0) {
        __atomic_store_n(&inv_low_loops, ++loops, __ATOMIC_RELAXED);
        __asm__ volatile ("pause" ::: "memory");
    }
    adaptive_release(&inv_lock);
    __atomic_store_n(&inv_released, ticks_read(), __ATOMIC_RELEASE);
    thread_exit();
}

static void kthread_inv_yield(void *arg)
{
    uint64_t i = (uint64_t)arg;
    while (__atomic_load_n(&inv_stop, __ATOMIC_ACQUIRE) == 0) {
        __atomic_store_n(&inv_on[i], cpu_id() + 1, __ATOMIC_RELEASE);   /* stale by one switch at most */
        __atomic_fetch_add(&inv_yields, 1, __ATOMIC_RELAXED);
        sched_yield();
    }
    thread_exit();
}

/* The yielders on each CPU now, by what each last said; least[c] is
 * lowered to the count where it is less. */
static void inv_count(uint64_t n, uint64_t nc, uint64_t *least)
{
    uint64_t now[MAX_CPUS] = { 0 };
    for (uint64_t i = 0; i < n; i++) {
        uint64_t c = __atomic_load_n(&inv_on[i], __ATOMIC_ACQUIRE);
        if (c != 0 && c <= nc)
            now[c - 1]++;
    }
    for (uint64_t c = 0; c < nc; c++)
        if (now[c] < least[c])
            least[c] = now[c];
}

static void kthread_inv_high(void *arg)
{
    (void)arg;
    __atomic_store_n(&inv_go, 1, __ATOMIC_RELEASE);
    adaptive_acquire(&inv_lock);
    __atomic_store_n(&inv_got, 1, __ATOMIC_RELEASE);
    adaptive_release(&inv_lock);
    thread_exit();
}

static void kthread_inversion(void *arg)
{
    (void)arg;
    boot_creators_wait();
    thread_create("inv-low", kthread_inv_low, NULL, 2);
    while (__atomic_load_n(&inv_held, __ATOMIC_ACQUIRE) == 0)
        sleep_ticks(1);
    uint64_t nc = smp_online(), n = nc * INV_PER;
    uint64_t least[MAX_CPUS];
    for (uint64_t c = 0; c < MAX_CPUS; c++)
        least[c] = n;
    for (uint64_t i = 0; i < n; i++)
        thread_create("inv-yield", kthread_inv_yield, (void *)i, 1);   /* placed a CPU on in turn (sched.c) */
    /* Every yielder has said where it is, and every CPU has ticked
     * since: the holder is off its CPU. A yielder that never says is
     * counted on no CPU and the line is VOID by the count below. */
    for (uint64_t w0 = 0, said = 0; w0 < 100 && said < n; w0++) {
        sleep_ticks(1);
        said = 0;
        for (uint64_t i = 0; i < n; i++)
            said += __atomic_load_n(&inv_on[i], __ATOMIC_ACQUIRE) != 0;
    }
    /* Two ticks guarantee every CPU has ticked and preempted the
     * holder behind the yielders; three more verify it gets no CPU at
     * level 2 before the waiter asks. */
    sleep_ticks(2);
    uint64_t l0 = __atomic_load_n(&inv_low_loops, __ATOMIC_ACQUIRE);
    sleep_ticks(3);
    bool early = __atomic_load_n(&inv_released, __ATOMIC_ACQUIRE) != 0;
    bool ran = __atomic_load_n(&inv_low_loops, __ATOMIC_ACQUIRE) != l0;
    thread_create("inv-high", kthread_inv_high, NULL, 1);
    uint64_t w = 0;
    inv_count(n, nc, least);
    while (w < INV_BOUND && __atomic_load_n(&inv_got, __ATOMIC_ACQUIRE) == 0) {
        sleep_ticks(1);
        w++;
        inv_count(n, nc, least);
    }
    bool got = __atomic_load_n(&inv_got, __ATOMIC_ACQUIRE) != 0;
    bool thin = false;
    for (uint64_t c = 0; c < nc; c++)
        thin = thin || least[c] < 2;
    _Static_assert(MAX_CPUS >= 4, "the line prints four CPUs' counts");
    printk("inversion: a level-2 holder with work under an adaptive lock, %lu level-1 yielders on %lu cpus "
           "(fewest seen on cpus 0 to 3: %lu %lu %lu %lu), a level-1 waiter: %s in %lu ticks of %u (%lu yields)\n",
           n, nc, least[0], nc > 1 ? least[1] : 0, nc > 2 ? least[2] : 0, nc > 3 ? least[3] : 0,
           early ? "VOID, the holder had released before the waiter asked"
           : ran ? "VOID, the holder still ran at level 2 before the waiter asked"
           : thin ? "VOID, a cpu had fewer than two yielders"
           : got ? "the waiter has the lock" : "the waiter does NOT have the lock",
           w, (unsigned)INV_BOUND, __atomic_load_n(&inv_yields, __ATOMIC_RELAXED));
    __atomic_store_n(&inv_go, 1, __ATOMIC_RELEASE);
    __atomic_store_n(&inv_stop, 1, __ATOMIC_RELEASE);
    thread_exit();
}

/* "selftest=stale": the judge of a borrower left running at a level
 * it no longer has (Linear PEB-1169). EXPECTED TO
 * FAIL until the tick judges the running thread by its level now:
 * no case of test/boot/run.sh boots it until then.
 *
 * The fault. A thread lent a better level is queued and picked at
 * it; its qlv is that level. If the loan is then taken back by
 * ANOTHER thread while the borrower runs (a blocker's walk that
 * waives the record, concurrency/gatelock2.c), lend_changed's
 * requeue finds the borrower on no queue and does nothing, and
 * nobody tells its CPU. The tick (scheduler/sched.c, sched_tick)
 * judges the runner by qlv: with only worse levels queued it never
 * asks for a pass. A borrower that never blocks or yields keeps its
 * CPU.
 *
 * The case makes that state by hand, as the requeue exercise makes
 * its loans: the walk's own path to it is a race of three threads
 * in a releaser's window and cannot be forced. On another CPU a
 * level-2 thread, pinned, computes and never yields. It is lent
 * level 0 and so runs; a level-1 thread, pinned to the same CPU,
 * is queued behind it, rightly. Then the loan is counted back and
 * sched_relevel called, from this thread on another CPU, as
 * lend_waive does. The judge: the borrower is queued again at its
 * own level within STALE_BOUND ticks, and in that time no tick on
 * its CPU counts in kept_ticks (sched_tick counts there a tick
 * that found the runner's slice spent and only a worse level
 * queued, and let it run on: after the loan is back the queued
 * level-1 thread is not worse than the borrower, so a count is the
 * tick judging by a level the thread no longer has). One line
 * either way; then the two threads are told to stop.
 *
 * TWO FORMS (Linear PEB-1169, (a) and (b)). As it boots, the
 * taking back is followed by the look (sched_mark_runner): the
 * judge of the look is that it sent exactly one reschedule
 * interrupt for it and the borrower was queued again before that
 * CPU's second tick. With "nolook" beside it the look does nothing
 * and the judge is of the tick's rule alone: no send, queued again
 * within the bound, no tick kept. The line's end says which.
 *
 * VOID if the borrower was not running at the lent level when the
 * loan was taken back, or if no maker ran on another CPU than the
 * judge's in eight tries. A pass that comes by another road within the
 * borrower's slice (any wake that lands on that CPU asks for one)
 * queues it again at its own level and mends the state by luck:
 * the case can pass on a kernel with the fault, and cannot fail on
 * one without it. */
#define STALE_BOUND 20
static bool stale_wanted;

/* "lendback" on the command line: the reporter of the requeue's
 * count (Linear PEB-1099, S6; threads/thread.h, qback). Each move of
 * a queued thread to a worse level, a loan taken back, puts it at
 * the tail of that level; the requeue counts them per stay on a run
 * queue and panics past LEND_BACK_MAX (scheduler/runqueue.h), and
 * each enqueue folds the stay's count into its CPU's high-water
 * mark. This thread prints the largest mark when it rises, so that
 * a boot's last such line is the most any ended stay held. NOT in
 * it: a thread still queued when the line is printed. On a boot with
 * "requeue" the loans are the exercise's, made by hand; on any other
 * they are the adaptive locks' own. */
static bool lendback_wanted;

static void kthread_lendback(void *arg)
{
    (void)arg;
    uint64_t said = UINT64_MAX;
    for (;;) {
        uint64_t hw = sched_qback_hw();
        if (hw != said) {
            printk("lendback: the most loans taken back from one thread in one stay on a run queue, "
                   "of the stays ended so far: %lu\n", hw);
            said = hw;
        }
        sleep_ticks(20);
    }
}
static uint64_t stale_stop, stale_ran, stale_spins;

static void kthread_stale_busy(void *arg)
{
    (void)arg;
    while (__atomic_load_n(&stale_stop, __ATOMIC_ACQUIRE) == 0)
        __atomic_fetch_add(&stale_spins, 1, __ATOMIC_RELAXED);
    thread_exit();
}

/* The level-1 thread queued on the borrower's CPU: it yields for
 * ever, so that a worse level than the lent one is always queued
 * there, and counts its turns. */
static void kthread_stale_witness(void *arg)
{
    (void)arg;
    while (__atomic_load_n(&stale_stop, __ATOMIC_ACQUIRE) == 0) {
        __atomic_fetch_add(&stale_ran, 1, __ATOMIC_RELAXED);
        sched_yield();
    }
    thread_exit();
}

/* The makers. Every thread of this case is made by a thread that
 * MAY BLOCK (preemption and interrupts on), so that a make which
 * finds the cache of units empty refills it from the slab
 * (threads/INVARIANTS.md, "Creation never blocks": only a creator
 * that may not block draws on the cache alone, and panics when it
 * is empty). Until Linear PEB-1169's mend of this case the borrower
 * and the witness were made under preempt_disable, after the judge
 * had paid two units into the cache: but the cache is everyone's,
 * the judge's own make of the maker drew one of the two (a creator
 * that may block takes from the cache while it has units), and so
 * did any other thread making one then; the witness's make, the
 * second, found none and panicked, about 1 boot in 15 on the
 * coordinating machine.
 *
 * A thread is pinned only to its creator's CPU, and a creator that
 * may block may move. So two steps: the maker, made on another CPU
 * than the judge's and not pinned, makes the pin thread PINNED,
 * wherever the maker then is; the pin thread cannot move, says
 * which CPU that is, and makes the two there. If it is the judge's
 * own CPU (the maker was stolen) it makes nothing and says so, and
 * the judge asks again.
 *
 * The pin thread's order: the witness (its peer, level 1); the
 * borrower at its base 2, which cannot take the CPU from a level-1
 * thread; what the judge reads; and LAST the loan by hand (counted,
 * then the requeue, lend_inherit's order), after which the borrower
 * outranks its maker and nothing more is owed by it. */
static struct thread *stale_b;
static uint64_t stale_made;                  /* 1 made; 2 the pin thread was on the judge's CPU */
static uint64_t stale_cpu;                   /* the CPU the two are pinned to, once made */

static void kthread_stale_pin(void *arg)
{
    if (cpu_id() == (uint64_t)arg) {
        __atomic_store_n(&stale_made, 2, __ATOMIC_RELEASE);
        thread_exit();
    }
    (void)thread_create_pinned("stale-witness", kthread_stale_witness, NULL, 1);
    struct thread *b = thread_create_pinned("stale-busy", kthread_stale_busy, NULL, 2);
    __atomic_store_n(&stale_b, b, __ATOMIC_RELEASE);
    __atomic_store_n(&stale_cpu, cpu_id(), __ATOMIC_RELEASE);
    __atomic_store_n(&stale_made, 1, __ATOMIC_RELEASE);
    preempt_disable();                       /* sched_relevel's contract: its caller holds a chain lock */
    __atomic_fetch_add(&b->lent[0], 1, __ATOMIC_ACQ_REL);
    sched_relevel(b, 0);
    preempt_enable();
    thread_exit();
}

static void kthread_stale_maker(void *arg)
{
    (void)thread_create_pinned("stale-pin", kthread_stale_pin, arg, 1);
    thread_exit();
}

static void kthread_stale(void *arg)
{
    (void)arg;
    boot_creators_wait();
    /* This thread is pinned (kmain makes it so): it must not come to
     * wait on the borrower's CPU, behind the thread it is to judge.
     * It waits for the boot's creators that may not block, above,
     * and every make of the case is by a thread that may block. */
    uint64_t me_cpu = cpu_id();
    if (smp_online() < 2) {
        printk("stale: VOID, one cpu\n");
        thread_exit();
    }
    uint64_t w = 0;
    for (unsigned tries = 0; tries < 8; tries++) {
        __atomic_store_n(&stale_made, 0, __ATOMIC_RELEASE);
        /* another CPU than this one, a different one each try */
        thread_create_on("stale-maker", kthread_stale_maker, (void *)me_cpu, 1,
                         ccb_at((me_cpu + 1 + tries % (smp_online() - 1)) % smp_online()));
        for (w = 0; w < 200 && __atomic_load_n(&stale_made, __ATOMIC_ACQUIRE) == 0; w++)
            sleep_ticks(1);
        if (__atomic_load_n(&stale_made, __ATOMIC_ACQUIRE) != 2)
            break;
    }
    if (__atomic_load_n(&stale_made, __ATOMIC_ACQUIRE) != 1) {
        printk("stale: VOID, no maker ran on another cpu than the judge's, %lu, in 8 tries\n", me_cpu);
        __atomic_store_n(&stale_stop, 1, __ATOMIC_RELEASE);
        thread_exit();
    }
    uint64_t x = __atomic_load_n(&stale_cpu, __ATOMIC_ACQUIRE);
    struct ccb *cx = ccb_at(x);
    struct thread *b = __atomic_load_n(&stale_b, __ATOMIC_ACQUIRE);
    for (w = 0; w < 100 && !(__atomic_load_n(&b->state, __ATOMIC_ACQUIRE) == THREAD_RUNNING &&
                             __atomic_load_n(&b->qlv, __ATOMIC_ACQUIRE) == 0); w++)
        sleep_ticks(1);
    sleep_ticks(3);                          /* the witness waits behind a thread that rightly outranks it */
    bool running = __atomic_load_n(&b->state, __ATOMIC_ACQUIRE) == THREAD_RUNNING &&
                   __atomic_load_n(&b->qof, __ATOMIC_ACQUIRE) == 0 &&
                   __atomic_load_n(&b->qlv, __ATOMIC_ACQUIRE) == 0;
    /* The loan taken back by another thread: counted back, then
     * lend_changed's call for a thread not the caller's own. */
    uint64_t kept0 = __atomic_load_n(&cx->kept_ticks, __ATOMIC_RELAXED);
    uint64_t ran0 = __atomic_load_n(&stale_ran, __ATOMIC_RELAXED);
    uint64_t sends0 = sched_look_sends();
    preempt_disable();                       /* sched_relevel's contract: its caller holds a chain lock */
    uint64_t t0 = __atomic_load_n(&cx->ticks, __ATOMIC_RELAXED);
    __atomic_fetch_add(&b->back[0], 1, __ATOMIC_ACQ_REL);
    sched_relevel(b, 0);
    preempt_enable();
    /* From here the borrower's level is 2 by its counts. Every tick
     * on its CPU that finds it running, its slice spent, and only
     * the witness's level queued, and lets it run on, counts in
     * kept_ticks: the tick judged it by the level it no longer has. */
    /* Watched without sleeping, by that CPU's own count of ticks:
     * the look (sched_mark_runner, called by the relevel above when
     * the requeue finds the borrower on no queue) asks for the pass
     * at once, the tick's rule at the next tick, and the line says
     * how many of that CPU's ticks came first. */
    uint64_t waited = 0;
    while (waited < STALE_BOUND &&
           __atomic_load_n(&b->state, __ATOMIC_ACQUIRE) == THREAD_RUNNING &&
           __atomic_load_n(&b->qlv, __ATOMIC_ACQUIRE) == 0) {
        pause();
        waited = __atomic_load_n(&cx->ticks, __ATOMIC_RELAXED) - t0;
    }
    uint64_t sends1 = sched_look_sends();
    uint64_t qlv = __atomic_load_n(&b->qlv, __ATOMIC_ACQUIRE);
    uint64_t now = lend_epri(b, b->prio);
    uint64_t kept1 = __atomic_load_n(&cx->kept_ticks, __ATOMIC_RELAXED);
    uint64_t ran1 = __atomic_load_n(&stale_ran, __ATOMIC_RELAXED);
    bool stale = waited == STALE_BOUND || kept1 != kept0;
    printk("stale: a level-2 borrower pinned on cpu %lu, lent level 0 and running at it, a level-1 yielder "
           "pinned there; the loan taken back by another thread: %s (%lu ticks of %u at the lent level after "
           "it; the cpu's kept ticks %lu more; the borrower's qlv %lu, its level by its counts %lu; the "
           "yielder's turns %lu before, %lu after; %lu spins; the look %s, %lu sent)\n",
           x,
           !running ? "VOID, the borrower was not running at the lent level when the loan was taken back"
           : stale ? "the borrower ran on at the level it no longer has"
           : "the borrower was queued again at its own level",
           waited, (unsigned)STALE_BOUND, kept1 - kept0, qlv, now, ran0, ran1 - ran0,
           __atomic_load_n(&stale_spins, __ATOMIC_RELAXED),
           __atomic_load_n(&sched_look_off, __ATOMIC_RELAXED) != 0 ? "off" : "on", sends1 - sends0);
    __atomic_store_n(&stale_stop, 1, __ATOMIC_RELEASE);
    thread_exit();
}

/* "selftest=wakepass": the judge of the pick limited by level
 * (Linear PEB-726), for the pass a wake enters.
 *
 * The fault. A pass picks before the thread it takes the CPU from
 * is queued again (scheduler/loop.c). So a pass entered while that
 * thread stays runnable, with nothing of its level or better
 * queued, handed its CPU to a worse level. The tick no longer asks
 * for such a pass (PEB-1137, sched_tick), but a wake does: the
 * reschedule interrupt of a wake pushed from another CPU marks the
 * CPU, the thread running there is preempted, the pass drains the
 * woken thread onto the queue and picks.
 *
 * The case. On another CPU than the judge's, all pinned there: a
 * level-1 runner that computes and never blocks or yields; a
 * level-2 thread that computes too and counts its turns, queued
 * behind it; and WAKEPASS_N level-2 threads parked BLOCKED. The
 * judge, from its own CPU, wakes the parked threads one at a time,
 * WAKEPASS_GAP ticks apart: each wake is a push on the runner's
 * CPU's wake list and a reschedule interrupt, so each enters a pass
 * there by its drain, the runner the outgoing thread. The judge:
 * from the first wake to the last gap's end no level-2 thread ran
 * (the computing one's turns stand, no woken one has run), and
 * every look found the runner its CPU's current thread. One line
 * either way; then all are told to stop.
 *
 * The controls, VOID if one fails: every wake was pushed, the
 * runner's CPU took as many reschedule interrupts as there were
 * wakes or more, every woken thread was drained to a run queue
 * (RUNNABLE, or has run, on a kernel with the fault), and the
 * runner computed meanwhile.
 *
 * The makers are selftest=stale's, for its reasons: a maker made
 * on another CPU and not pinned makes the pin thread PINNED where
 * it then is; the pin thread makes the level-2 threads, sleeps
 * until every parked one is BLOCKED (they run meanwhile, with the
 * computing one, as peers), and makes the runner last. */
#define WAKEPASS_N 12
#define WAKEPASS_GAP 3
static bool wakepass_wanted;
static uint64_t wp_stop, wp_spins, wp_worse_turns, wp_parked_ran;
static uint64_t wp_ran[WAKEPASS_N];          /* 1 once the parked thread of that index has run after its wake */
static uint64_t wp_made;                     /* 1 made; 2 the pin thread was on the judge's CPU */
static uint64_t wp_cpu;                      /* the CPU the case is pinned to, once made */
static struct thread *wp_runner, *wp_parked[WAKEPASS_N];

static void kthread_wp_runner(void *arg)
{
    (void)arg;
    while (__atomic_load_n(&wp_stop, __ATOMIC_ACQUIRE) == 0)
        __atomic_fetch_add(&wp_spins, 1, __ATOMIC_RELAXED);
    thread_exit();
}

static void kthread_wp_worse(void *arg)
{
    (void)arg;
    while (__atomic_load_n(&wp_stop, __ATOMIC_ACQUIRE) == 0)
        __atomic_fetch_add(&wp_worse_turns, 1, __ATOMIC_RELAXED);
    thread_exit();
}

static void kthread_wp_parked(void *arg)
{
    bool was = intr_disable();
    schedule(SCHED_BLOCK);                    /* parked: BLOCKED until the judge's push */
    intr_set(was);
    __atomic_store_n(&wp_ran[(uint64_t)arg], 1, __ATOMIC_RELEASE);
    __atomic_fetch_add(&wp_parked_ran, 1, __ATOMIC_ACQ_REL);
    thread_exit();
}

static void kthread_wp_pin(void *arg)
{
    if (cpu_id() == (uint64_t)arg) {
        __atomic_store_n(&wp_made, 2, __ATOMIC_RELEASE);
        thread_exit();
    }
    for (unsigned i = 0; i < WAKEPASS_N; i++)
        __atomic_store_n(&wp_parked[i], thread_create_pinned("wp-parked", kthread_wp_parked, (void *)(uint64_t)i, 2),
                         __ATOMIC_RELEASE);
    (void)thread_create_pinned("wp-worse", kthread_wp_worse, NULL, 2);
    for (unsigned w = 0; w < 400; w++) {
        unsigned parked = 0;
        for (unsigned i = 0; i < WAKEPASS_N; i++)
            parked += __atomic_load_n(&wp_parked[i]->state, __ATOMIC_ACQUIRE) == THREAD_BLOCKED;
        if (parked == WAKEPASS_N)
            break;
        sleep_ticks(1);
    }
    __atomic_store_n(&wp_runner, thread_create_pinned("wp-runner", kthread_wp_runner, NULL, 1),
                     __ATOMIC_RELEASE);
    __atomic_store_n(&wp_cpu, cpu_id(), __ATOMIC_RELEASE);
    __atomic_store_n(&wp_made, 1, __ATOMIC_RELEASE);
    thread_exit();
}

static void kthread_wp_maker(void *arg)
{
    (void)thread_create_pinned("wp-pin", kthread_wp_pin, arg, 1);
    thread_exit();
}

static void kthread_wakepass(void *arg)
{
    (void)arg;
    boot_creators_wait();
    uint64_t me_cpu = cpu_id();              /* pinned (kmain makes it so) */
    if (smp_online() < 2) {
        printk("wakepass: VOID, one cpu\n");
        thread_exit();
    }
    uint64_t w = 0;
    for (unsigned tries = 0; tries < 8; tries++) {
        __atomic_store_n(&wp_made, 0, __ATOMIC_RELEASE);
        thread_create_on("wp-maker", kthread_wp_maker, (void *)me_cpu, 1,
                         ccb_at((me_cpu + 1 + tries % (smp_online() - 1)) % smp_online()));
        for (w = 0; w < 600 && __atomic_load_n(&wp_made, __ATOMIC_ACQUIRE) == 0; w++)
            sleep_ticks(1);
        if (__atomic_load_n(&wp_made, __ATOMIC_ACQUIRE) != 2)
            break;
    }
    if (__atomic_load_n(&wp_made, __ATOMIC_ACQUIRE) != 1) {
        printk("wakepass: VOID, no maker ran on another cpu than the judge's, %lu, in 8 tries\n", me_cpu);
        __atomic_store_n(&wp_stop, 1, __ATOMIC_RELEASE);
        thread_exit();
    }
    uint64_t x = __atomic_load_n(&wp_cpu, __ATOMIC_ACQUIRE);
    struct ccb *cx = ccb_at(x);
    struct thread *r = __atomic_load_n(&wp_runner, __ATOMIC_ACQUIRE);
    unsigned parked = 0;
    for (unsigned i = 0; i < WAKEPASS_N; i++)
        parked += __atomic_load_n(&wp_parked[i]->state, __ATOMIC_ACQUIRE) == THREAD_BLOCKED;
    for (w = 0; w < 100 && __atomic_load_n(&cx->current, __ATOMIC_ACQUIRE) != r; w++)
        sleep_ticks(1);
    sleep_ticks(2);
    uint64_t worse0 = __atomic_load_n(&wp_worse_turns, __ATOMIC_RELAXED);
    uint64_t ran0 = __atomic_load_n(&wp_parked_ran, __ATOMIC_ACQUIRE);
    uint64_t spins0 = __atomic_load_n(&wp_spins, __ATOMIC_RELAXED);
    uint64_t ipis0 = __atomic_load_n(&cx->resched_ipis, __ATOMIC_RELAXED);
    uint64_t picks0 = __atomic_load_n(&cx->worse_picks, __ATOMIC_RELAXED);
    unsigned pushed = 0, looks = 0, away = 0, away_worse = 0;
    for (unsigned i = 0; i < WAKEPASS_N; i++) {
        preempt_disable();
        bool woke = sched_stub_wake(wp_parked[i], cx);
        preempt_enable();
        pushed += woke;
        for (unsigned g = 0; g < WAKEPASS_GAP; g++) {
            sleep_ticks(1);
            looks++;
            /* Another thread than the runner is no fault by itself: a
             * thread of the runner's level takes its turn at the
             * slice's end and a better one at once. The fault is a
             * thread of a worse level, by the level of the list it
             * was popped from (qlv), or the idle thread. A look, not
             * a state: the record may be another thread's by now. */
            struct thread *cu = __atomic_load_n(&cx->current, __ATOMIC_ACQUIRE);
            away += cu != r;
            away_worse += cu != r && (cu == __atomic_load_n(&cx->idle, __ATOMIC_ACQUIRE) ||
                                      __atomic_load_n(&cu->qlv, __ATOMIC_RELAXED) > 1);
        }
    }
    uint64_t worse1 = __atomic_load_n(&wp_worse_turns, __ATOMIC_RELAXED);
    uint64_t ran1 = __atomic_load_n(&wp_parked_ran, __ATOMIC_ACQUIRE);
    uint64_t spins1 = __atomic_load_n(&wp_spins, __ATOMIC_RELAXED);
    uint64_t ipis1 = __atomic_load_n(&cx->resched_ipis, __ATOMIC_RELAXED);
    uint64_t picks1 = __atomic_load_n(&cx->worse_picks, __ATOMIC_RELAXED);
    unsigned drained = 0;
    for (unsigned i = 0; i < WAKEPASS_N; i++) {
        /* Drained: on a run queue or beyond. One that has run may
         * have ended, its record another thread's by now. */
        uint64_t st = __atomic_load_n(&wp_parked[i]->state, __ATOMIC_ACQUIRE);
        drained += __atomic_load_n(&wp_ran[i], __ATOMIC_ACQUIRE) != 0 || st == THREAD_RUNNABLE ||
                   st == THREAD_RUNNING;
    }
    bool control = parked == WAKEPASS_N && pushed == WAKEPASS_N && ipis1 - ipis0 >= WAKEPASS_N &&
                   drained == WAKEPASS_N && spins1 != spins0;
    bool kept = worse1 == worse0 && ran1 == ran0 && away_worse == 0 && picks1 == picks0;
    printk("wakepass: a level-1 runner pinned on cpu %lu, a level-2 thread computing behind it, %u level-2 "
           "threads parked there and woken from cpu %lu, %u ticks apart: %s (%u parked, %u pushed, %lu "
           "reschedule interrupts taken there, %u drained; the level-2 thread's turns %lu more, %lu woken "
           "threads ran; %u of %u looks found a thread of a worse level or the idle thread current, %u "
           "another thread of the runner's level or a better one; the cpu's passes to a worse level %lu "
           "more; the runner's spins %lu more)\n",
           x, (unsigned)WAKEPASS_N, me_cpu, (unsigned)WAKEPASS_GAP,
           !control ? "VOID, the wakes did not enter passes beside a running runner"
           : kept ? "no worse-level thread ran"
           : "a worse-level thread ran",
           parked, pushed, ipis1 - ipis0, drained, worse1 - worse0, ran1 - ran0, away_worse, looks,
           away - away_worse, picks1 - picks0, spins1 - spins0);
    __atomic_store_n(&wp_stop, 1, __ATOMIC_RELEASE);
    thread_exit();
}

static bool stop_requested;
static bool stray_requested;
/* "selftest=untouched-protect" and "selftest=untouched-unmap": which of
 * the two emitted functions the exercise below runs on an untouched
 * entry; 0 for neither. */
enum { UNTOUCHED_NONE, UNTOUCHED_PROTECT, UNTOUCHED_UNMAP };
static int untouched_requested;
/* The image pid 1 execs: "init" unless the command line says
 * "init=NAME" (an embedded image, user/images.S). */
static char init_image[64] = "/bin/init";   /* the image init execs: a path in the initramfs; init=PATH on the command line */

/* The cross-call facility and the shootdown, once every CPU is up, in
 * a thread (the page tables below come from the frame allocator, whose
 * lock idle may not take). First the count: every CPU runs the handler
 * exactly once per call. Then the protocol of vm/tlb.lean on a page of
 * the kernel virtual area: map frame A, have every CPU translate it
 * (and so cache the translation), unmap it (clear the entry, fence,
 * read the kernel set, flush each member by cross-call), map frame B
 * at the same address, and check that every CPU now reads B. Without
 * the flush a CPU may still read A through its cached translation. */

/* The region allocator: runs come back and coalesce. Four runs of
 * different sizes, freed out of order; every page is free again at the
 * end and the free part (above the two arenas' stretches) is one
 * extent, which the next allocation of the full count shows. */
static void region_selftest(void)
{
    uint64_t total = kva_region_free_pages;
    uintptr_t r1 = kva_alloc(1), r2 = kva_alloc(3), r3 = kva_alloc(2), r4 = kva_alloc(5);
    if (r1 == 0 || r2 == 0 || r3 == 0 || r4 == 0)
        panic("kva region selftest: allocation failed");
    if (r2 != r1 + PAGE_SIZE || r3 != r2 + 3 * PAGE_SIZE || r4 != r3 + 2 * PAGE_SIZE)
        panic("kva region selftest: runs are not first fit");
    kva_free(r2, 3);
    kva_free(r4, 5);
    kva_free(r1, 1);
    if (kva_alloc(4) != r1)                       /* r1 and r2 merged: 4 pages at r1 */
        panic("kva region selftest: freed runs did not merge");
    kva_free(r1, 4);
    kva_free(r3, 2);
    if (kva_region_free_pages != total)
        panic("kva region selftest: %lu pages free, expected %lu", kva_region_free_pages, total);
    uintptr_t all = kva_alloc(total);              /* one extent again: it starts where r1 did */
    if (all != r1)
        panic("kva region selftest: the free part did not coalesce");
    kva_free(all, total);
    printk("vm: region selftest ok, %lu pages free in one extent\n", kva_region_free_pages);
}

/* The slot arena (vm/slot_arena.lean): a small instance over a stretch
 * of the area. Every slot is taken, each a slot of the arena at its
 * own address, until the arena says none is left; they are freed in
 * another order, interleaved from both ends, and taken again, which
 * gives back every slot, last freed first, and then none. The arena
 * hands out addresses only, so nothing is mapped. The kernel stacks'
 * and the descriptor tables' arenas are the others (vm/kstack.c,
 * files/fd_alloc.c). */
#define ARENA_TEST_SLOTS 8
#define ARENA_TEST_PAGES 2                     /* a slot, in pages */

static struct slot_arena arena_test;
static uint64_t arena_test_next[ARENA_TEST_SLOTS + 1], arena_test_in[ARENA_TEST_SLOTS + 1];

static void arena_selftest(void)
{
    uintptr_t base = kva_alloc(ARENA_TEST_SLOTS * ARENA_TEST_PAGES);
    if (base == 0)
        panic("slot arena selftest: no stretch in the area");
    uint64_t size = ARENA_TEST_PAGES * PAGE_SIZE;
    slot_arena_init(&arena_test, base, size, ARENA_TEST_SLOTS, arena_test_next, arena_test_in);
    uint64_t slot[ARENA_TEST_SLOTS], order[ARENA_TEST_SLOTS];
    uint64_t seen = 0;
    for (int k = 0; k < ARENA_TEST_SLOTS; k++) {
        uint64_t i = slot_arena_alloc(&arena_test);
        if (i == SLOT_NONE || i > ARENA_TEST_SLOTS || (seen & (1ul << i)))
            panic("slot arena selftest: take %d gave slot %lu", k, i);
        seen |= 1ul << i;
        if (slot_arena_va(&arena_test, i) != base + (i - 1) * size)
            panic("slot arena selftest: slot %lu at %lx", i, slot_arena_va(&arena_test, i));
        slot[k] = i;
    }
    if (slot_arena_alloc(&arena_test) != SLOT_NONE)
        panic("slot arena selftest: a slot past the count");
    for (int k = 0; k < ARENA_TEST_SLOTS; k++) {   /* 7, 0, 6, 1, 5, 2, 4, 3 */
        order[k] = slot[k % 2 ? k / 2 : ARENA_TEST_SLOTS - 1 - k / 2];
        slot_arena_free(&arena_test, order[k]);
    }
    for (int k = 0; k < ARENA_TEST_SLOTS; k++) {
        uint64_t i = slot_arena_alloc(&arena_test);
        if (i != order[ARENA_TEST_SLOTS - 1 - k])
            panic("slot arena selftest: take %d again gave slot %lu, not %lu", k, i,
                  order[ARENA_TEST_SLOTS - 1 - k]);
    }
    if (slot_arena_alloc(&arena_test) != SLOT_NONE)
        panic("slot arena selftest: a slot past the count, taken again");
    for (int k = 0; k < ARENA_TEST_SLOTS; k++)
        slot_arena_free(&arena_test, slot[k]);
    kva_free(base, ARENA_TEST_SLOTS * ARENA_TEST_PAGES);
    printk("vm: slot arena selftest ok, %d slots of %lu bytes taken, freed in another order "
           "and taken again\n", ARENA_TEST_SLOTS, size);
}

static bool overrun_requested;
static volatile uint64_t overrun_stop;       /* never set: the recursion ends in the guard page */

/* Recurse until the stack runs into its guard page: the page fault
 * there cannot push its frame, so the CPU double-faults onto its
 * reserved stack and the frame is printed (hal/gdt.c). */
static uint64_t __attribute__((noinline)) overrun(uint64_t depth)
{
    volatile uint8_t pad[256];
    pad[0] = (uint8_t)depth;
    if (overrun_stop)
        return depth;
    return overrun(depth + 1) + pad[0];
}

/* A stack from the cache has an unmapped page below it; a new one is
 * mapped and unmapped again, which is KSTACK_PAGES shootdowns. */
static void stack_selftest(void)
{
    void *s = kstack_alloc();
    if (s == NULL)
        panic("stack selftest: no stack");
    uintptr_t guard = (uintptr_t)s - PAGE_SIZE;
    if (guard < KVA_BASE)
        panic("stack selftest: stack %p is not in the area", s);
    uint64_t before = kstack_nfree;
    void *fresh = kstack_alloc();                /* the cache may be empty: this maps one */
    if (fresh == NULL)
        panic("stack selftest: no second stack");
    kstack_free(fresh);
    kstack_free(s);
    printk("vm: stack selftest ok, stack at %lx with its guard page at %lx, %lu cached before, %lu after\n",
           (uintptr_t)s, guard, before, kstack_nfree);
}

/* A space: made, loaded on this CPU with preemption off (the kernel
 * half is the same through every root, so the thread runs on), the
 * CPU sets followed, the kernel's stack, data and direct map reached
 * through the new root, the kernel space loaded again, the space
 * destroyed. Its user half stays empty until the emitted vm code maps
 * into it (PLAN.md, item 9, stage B). */
static void space_selftest(void)
{
    struct space *S = space_create();
    if (S == NULL)
        panic("vm selftest: no space");
    struct frame *f = frame_alloc(FRAME_OWNER_TEST);
    if (f == FRAME_NONE)
        panic("vm selftest: out of frames");
    *(volatile uint64_t *)frame_virt(f) = 0x5ACE0001;
    volatile uint64_t on_stack = 0x5ACE0002;
    preempt_disable();
    struct space *was = this_ccb()->space;
    uint64_t me = UINT64_C(1) << cpu_id();
    space_switch(S);
    if (read_cr3() != S->root)
        panic("vm selftest: cr3 %lx is not the new root %lx", read_cr3(), S->root);
    if ((S->cpus & me) == 0 || (was->cpus & me) != 0)
        panic("vm selftest: the cpu sets did not follow the switch");
    if (*(volatile uint64_t *)frame_virt(f) != 0x5ACE0001 || on_stack != 0x5ACE0002)
        panic("vm selftest: the kernel half differs through the new root");
    space_switch(was);
    if (S->cpus != 0 || (was->cpus & me) == 0)
        panic("vm selftest: the cpu sets did not follow the switch back");
    preempt_enable();
    uint64_t root = S->root;
    space_destroy(S);
    frame_free(f);
    printk("vm: space selftest ok, root %lx loaded on cpu %lu and destroyed\n", root, cpu_id());
}

/* A word of a user page, read from ring 0 through the copy primitive:
 * with SMAP on, a plain load from a user-accessible page faults
 * (arch/INVARIANTS.md, "User memory access"). Panics if the page is
 * not mapped: these are the exercise's own pages. */
static uint64_t user_word(uintptr_t va)
{
    uint64_t v;
    if (uaccess_copy_in(&v, (const void *)va, sizeof v) != 0)
        panic("vm selftest: user page %lx is not readable", va);
    return v;
}

/* A space's user half: map a run of user pages (vm/space_vm.c), load
 * the space on this CPU with preemption off, read the frames through
 * their user addresses so this CPU caches them, unmap the run as one
 * batch while the space is loaded (this CPU is a member of its set,
 * so the flush targets it), map new frames at the same pages and read
 * them through the same addresses: a stale translation would show the
 * old values. Then load the kernel space and destroy the space with
 * the run still mapped: its three tables, the three frames and the
 * root come back to the allocator, with no shootdown. */
#define USER_TEST_VA ((uintptr_t)0x400000)
#define USER_TEST_PAGES 3
/* CR0.WP is the kernel's setting (hal/mmu.c): ring 0 honours a
 * read-only mapping, which is how the exercise below probes write
 * permission from the kernel, through the user-access site. */

/* Whether the destroy gave back the space's own frames. Not the free
 * count: the busy threads, the spawner and the interrupt threads take
 * and return frames on the other CPUs throughout, so a count read
 * before the space and after the destroy differs by theirs (a boot of
 * 2026-11-11 panicked one frame short). Instead each frame the space
 * holds (the root, every table of the user half, every frame mapped)
 * has its free-list link set to a mark before the destroy. Only
 * frame_free writes that link (frame.c; frame_alloc reads the head's),
 * so a frame whose link is still the mark afterwards was not freed,
 * and one whose link is not was, whether or not another CPU has
 * allocated it since. */
#define USER_TEST_FRAMES_MAX 16u
static struct frame user_test_unfreed;
static struct frame *user_test_frame[USER_TEST_FRAMES_MAX];
static uint64_t user_test_nframes;

static void user_test_mark(struct frame *f)
{
    if (user_test_nframes == USER_TEST_FRAMES_MAX)
        panic("vm selftest: the space holds more than %u frames", USER_TEST_FRAMES_MAX);
    __atomic_store_n(&f->fnext, &user_test_unfreed, __ATOMIC_RELAXED);
    user_test_frame[user_test_nframes++] = f;
}

/* The tables below `table` (at `level`; 3 is the root, whose user half
 * alone is walked) and the frames their leaves name. */
static void user_test_mark_below(pte_t *table, unsigned level)
{
    uint64_t end = level == 3 ? pt_index(USER_TOP, 3) : PT_ENTRIES;
    for (uint64_t i = 0; i < end; i++) {
        pte_t v = pte_read(&table[i]);
        if (!(v & (level == 0 ? PTE_MAPPED : PTE_P)))
            continue;
        if (level > 0 && (v & PTE_PS))
            panic("vm selftest: a large page in the user half");
        struct frame *f = frame_at((v & PTE_ADDR) >> FRAME_SHIFT);
        if (level > 0)
            user_test_mark_below(frame_virt(f), level - 1);
        user_test_mark(f);
    }
}

static void user_selftest(void)
{
    struct space *S = space_create();
    if (S == NULL)
        panic("vm selftest: no space");
    uint64_t root = S->root;
    struct frame *old[USER_TEST_PAGES], *new[USER_TEST_PAGES];
    for (uint64_t i = 0; i < USER_TEST_PAGES; i++) {
        old[i] = frame_alloc(FRAME_OWNER_TEST);
        new[i] = frame_alloc(FRAME_OWNER_TEST);
        if (old[i] == FRAME_NONE || new[i] == FRAME_NONE)
            panic("vm selftest: out of frames");
        *(uint64_t *)frame_virt(old[i]) = 0x05E80000 + i;
        *(uint64_t *)frame_virt(new[i]) = 0x05E90000 + i;
        space_map(S, USER_TEST_VA + i * PAGE_SIZE, old[i], SPACE_PROT_W);
    }
    preempt_disable();
    struct space *was = this_ccb()->space;
    space_switch(S);
    for (uint64_t i = 0; i < USER_TEST_PAGES; i++)
        if (user_word(USER_TEST_VA + i * PAGE_SIZE) != 0x05E80000 + i)
            panic("vm selftest: user page %lu does not read its frame", i);
    struct frame *chain = space_unmap_run(S, USER_TEST_VA, USER_TEST_PAGES);
    for (uint64_t i = USER_TEST_PAGES; i-- > 0;) {
        if (chain != old[i])
            panic("vm selftest: the user chain is not the run's frames, last first");
        chain = chain->vnext;
    }
    if (chain != FRAME_NONE)
        panic("vm selftest: the user chain is longer than the run");
    for (uint64_t i = 0; i < USER_TEST_PAGES; i++)
        space_map(S, USER_TEST_VA + i * PAGE_SIZE, new[i], SPACE_PROT_W);
    for (uint64_t i = 0; i < USER_TEST_PAGES; i++)
        if (user_word(USER_TEST_VA + i * PAGE_SIZE) != 0x05E90000 + i)
            panic("vm selftest: user page %lu reads %lx after the batch's flush: stale", i,
                  user_word(USER_TEST_VA + i * PAGE_SIZE));
    /* space_protect (vm/space_vm.c; space.lean's narrow_clean_c): a
     * writable page this CPU has written through, and so caches as
     * writable, is narrowed to read-only: the batch protocol flushes
     * this CPU's translation before it returns, so the very next write
     * must be refused (a stale writable translation would let it
     * through). The page stays readable with its value; a neighbour is
     * untouched; a widening back to writable needs no flush (the CPU
     * refills) and the write goes through; read-only plus writable to
     * executable is a narrowing then a widening, and the page refuses
     * writes again and still reads. */
    uintptr_t va0 = USER_TEST_VA, va1 = USER_TEST_VA + PAGE_SIZE;
    uint64_t word = 0xA11CE;
    if (uaccess_copy_out((void *)va0, &word, sizeof word) != 0 || user_word(va0) != 0xA11CE)
        panic("vm selftest: the writable user page does not take a write");
    space_protect(S, va0, SPACE_PROT_R);
    word = 0xBAD;
    if (uaccess_copy_out((void *)va0, &word, sizeof word) == 0)
        panic("vm selftest: user page %lx took a write after space_protect to read-only: the narrowing was not flushed",
              va0);
    if (user_word(va0) != 0xA11CE)
        panic("vm selftest: the narrowed page changed or is unreadable");
    word = 0xB0B;
    if (uaccess_copy_out((void *)va1, &word, sizeof word) != 0 || user_word(va1) != 0xB0B)
        panic("vm selftest: the narrowing reached the neighbouring page");
    space_protect(S, va0, SPACE_PROT_W);
    word = 0xCAFE;
    if (uaccess_copy_out((void *)va0, &word, sizeof word) != 0 || user_word(va0) != 0xCAFE)
        panic("vm selftest: the widened page does not take a write");
    space_protect(S, va0, SPACE_PROT_X);
    word = 0xBAD;
    if (uaccess_copy_out((void *)va0, &word, sizeof word) == 0)
        panic("vm selftest: the executable page took a write");
    if (user_word(va0) != 0xCAFE)
        panic("vm selftest: the executable page changed or is unreadable");
    uint64_t prot;
    if (space_lookup(S, va0, &prot) != new[0] || prot != SPACE_PROT_X)
        panic("vm selftest: space_lookup says prot %lu after space_protect to executable", prot);
    printk("vm: protect selftest ok, a written page narrowed to read-only refused the next write, "
           "widened to writable took one, and made executable refused one and still read\n");
    space_switch(was);
    preempt_enable();
    for (uint64_t i = 0; i < USER_TEST_PAGES; i++) {
        memset(frame_virt(old[i]), 0, FRAME_SIZE);
        frame_free(old[i]);
    }
    user_test_nframes = 0;
    user_test_mark_below(frame_virt(S->root_frame), 3);
    user_test_mark(S->root_frame);
    space_destroy(S);                                  /* the run's new frames still mapped */
    for (uint64_t i = 0; i < user_test_nframes; i++)
        if (__atomic_load_n(&user_test_frame[i]->fnext, __ATOMIC_RELAXED) == &user_test_unfreed)
            panic("vm selftest: frame %lx of the space was not freed by its destroy",
                  frame_phys(user_test_frame[i]));
    printk("vm: user-half selftest ok, %lu pages mapped, unmapped as one shootdown and remapped in space %lx, "
           "destroyed populated with %lu frames back\n",
           (uint64_t)USER_TEST_PAGES, root, user_test_nframes);
}

/* An untouched entry handed to the emitted space_protect or
 * space_unmap_run (vm/space_vm.c; PLAN.md, x-space-entry-kinds, piece
 * (a)): the judge of their test of an entry's kind. No program can
 * reach this: every caller sorts an untouched entry out first, under
 * the space's one mm lock (vm/INVARIANTS.md, "Untouched pages"), so
 * the state is made here, in a scratch space no thread runs in. One
 * page is reserved and made untouched (space_map_zero: PTE_LAZY and
 * the permission, no frame), its word printed, and the emitted
 * function called on it. The function must panic, by name and kind;
 * the lines after the call are what a kernel that goes on shows: the
 * entry space_protect left (a frame that is nobody's, mapped for the
 * user) or the frame space_unmap_run handed back to be dropped. The
 * space is left as it is: its destroy would drop that frame. */
static pte_t untouched_word(struct space *S, uintptr_t va)
{
    adaptive_acquire(&S->lock);
    pte_t *e = mmu_upte_look(S, va);
    pte_t x = e != NULL ? pte_read(e) : 0;
    adaptive_release(&S->lock);
    return x;
}

static void untouched_selftest(void)
{
    if (untouched_requested == UNTOUCHED_NONE)
        return;
    struct space *S = space_create();
    if (S == NULL || !space_reserve(S, USER_TEST_VA, 1) || !space_map_zero(S, USER_TEST_VA, 1, SPACE_PROT_W))
        panic("selftest: no scratch space with an untouched page");
    pte_t x = untouched_word(S, USER_TEST_VA);
    if ((x & PTE_HELD) != PTE_LAZY)
        panic("selftest: the page's entry %lx is not an untouched one", x);
    printk("selftest: page %lx of a scratch space is untouched, its entry %lx names no frame\n", USER_TEST_VA, x);
    if (untouched_requested == UNTOUCHED_PROTECT) {
        printk("selftest: calling space_protect on it\n");
        space_protect(S, USER_TEST_VA, SPACE_PROT_W);
        pte_t y = untouched_word(S, USER_TEST_VA);
        printk("selftest: FAILED, space_protect returned: the entry is %lx, which maps the frame of physical %lx, "
               "nobody's, %s for the user\n",
               y, y & PTE_ADDR, (y & PTE_P) && (y & PTE_US) ? (y & PTE_RW ? "present and writable" : "present") : "not present");
    } else {
        printk("selftest: calling space_unmap_run on it\n");
        struct frame *chain = space_unmap_run(S, USER_TEST_VA, 1);
        printk("selftest: FAILED, space_unmap_run returned: its chain is the frame of physical %lx, nobody's, "
               "for its caller to drop; the entry is %lx\n",
               chain != FRAME_NONE ? frame_phys(chain) : 0, untouched_word(S, USER_TEST_VA));
    }
}

/* "selftest=stray" (PEB-1172): deliver an unregistered external vector
 * (40, class 2) to this CPU through the local APIC via self-IPI, with
 * interrupts unmasked and all registered handlers installed. Must take
 * intr_dispatch's stray-vector panic arm and never return. */
#define STRAY_VECTOR 40
static void stray_selftest(void)
{
    if (!stray_requested)
        return;
    printk("selftest: sending unregistered vector %u via self-IPI\n", STRAY_VECTOR);
    preempt_disable();
    apic_ipi_send((uint32_t)this_ccb()->apic_id, STRAY_VECTOR);
    preempt_enable();
    for (volatile uint64_t spin = 0; spin < 10000000; spin++)
        pause();
    printk("selftest: FAILED, unregistered vector %u returned\n", STRAY_VECTOR);
}

/* Ring 3 (PLAN.md, item 10): a space with the test program
 * (boot/user_test.S) in an executable page and a stack page per
 * thread, two user threads of it, one that exits and one that faults.
 * The threads print through write, whose pointer check the dispatcher
 * proves (syscall/dispatch.lean); one is refused a kernel pointer by
 * that check and an unmapped user pointer by the copy site's fix-up,
 * and the two end by exit and by the page fault. The space is then
 * taken back from every CPU that loaded it lazily and destroyed
 * populated. */
#define RING3_CODE_VA  ((uintptr_t)0x400000)
#define RING3_STACK_VA ((uintptr_t)0x7fff0000)
#define RING3_THREADS  2
#define RING3_WAIT_TICKS 500
extern const char user_test_start[], user_test_end[];
static void ring3_selftest(void)
{
    uint64_t len = (uint64_t)(user_test_end - user_test_start);
    if (len > PAGE_SIZE)
        panic("ring3 selftest: the program is %lu bytes, more than a page", len);
    struct space *S = space_create();
    if (S == NULL)
        panic("ring3 selftest: no space");
    uint64_t root = S->root;
    struct frame *code = frame_alloc(FRAME_OWNER_TEST);
    if (code == FRAME_NONE)
        panic("ring3 selftest: out of frames");
    memset(frame_virt(code), 0, FRAME_SIZE);
    memcpy(frame_virt(code), user_test_start, len);
    space_map(S, RING3_CODE_VA, code, SPACE_PROT_X);
    for (uint64_t i = 0; i < RING3_THREADS; i++) {
        struct frame *stack = frame_alloc(FRAME_OWNER_TEST);
        if (stack == FRAME_NONE)
            panic("ring3 selftest: out of frames");
        memset(frame_virt(stack), 0, FRAME_SIZE);
        space_map(S, RING3_STACK_VA + i * PAGE_SIZE, stack, SPACE_PROT_W);
    }
    __atomic_store_n(&user_exited, 0, __ATOMIC_RELEASE);
    __atomic_store_n(&user_killed, 0, __ATOMIC_RELEASE);
    for (uint64_t i = 0; i < RING3_THREADS; i++)
        thread_create_user(i == 0 ? "ring3-exit" : "ring3-fault", S, RING3_CODE_VA,
                           RING3_STACK_VA + (i + 1) * PAGE_SIZE, i, 1);
    uint64_t waited = 0;
    while (__atomic_load_n(&user_exited, __ATOMIC_ACQUIRE) +
           __atomic_load_n(&user_killed, __ATOMIC_ACQUIRE) < RING3_THREADS) {
        if (++waited > RING3_WAIT_TICKS)
            panic("ring3 selftest: %lu exited and %lu killed after %lu ticks",
                  user_exited, user_killed, waited);
        sleep_ticks(1);
    }
    if (user_exited != 1 || user_killed != 1 || user_exit_status != 0)
        panic("ring3 selftest: %lu exited (last status %lu), %lu killed",
              user_exited, user_exit_status, user_killed);
    space_evict(S);                                    /* the CPUs that ran the threads leave S */
    space_destroy(S);                                  /* populated: the code, the stacks, the tables */
    printk("user: selftest ok, %lu threads ran in ring 3 in space %lx; one exited with status 0, "
           "one was killed by its page fault; the space was evicted and destroyed\n",
           (uint64_t)RING3_THREADS, root);
}

/* A batch: map a run of pages, write each through its mapping, unmap
 * the run as one kva_unmap_run, and check the chain is the run's
 * frames last first and that every CPU reads the new frames after the
 * one flush. */
#define RUN_TEST_PAGES 3
static void run_selftest(void)
{
    uint64_t n = smp_online();
    uintptr_t run = kva_alloc(RUN_TEST_PAGES);
    if (run == 0)
        panic("vm selftest: no run in the area");
    struct frame *old[RUN_TEST_PAGES], *new[RUN_TEST_PAGES];
    for (uint64_t i = 0; i < RUN_TEST_PAGES; i++) {
        old[i] = frame_alloc(FRAME_OWNER_TEST);
        new[i] = frame_alloc(FRAME_OWNER_TEST);
        if (old[i] == FRAME_NONE || new[i] == FRAME_NONE)
            panic("vm selftest: out of frames");
        *(uint64_t *)frame_virt(old[i]) = 0x01D0000 + i;
        *(uint64_t *)frame_virt(new[i]) = 0x0E30000 + i;
        kva_map(run + i * PAGE_SIZE, old[i]);
    }
    for (uint64_t i = 0; i < RUN_TEST_PAGES; i++) {
        xcall(XCALL_TEST_READ, run + i * PAGE_SIZE, kernel_cpus);   /* every CPU caches the old pages */
        for (uint64_t c = 0; c < n; c++)
            if (xcall_test_slot[c] != 0x01D0000 + i)
                panic("vm selftest: cpu %lu read %lx through page %lu of the run", c, xcall_test_slot[c], i);
    }
    struct frame *chain = kva_unmap_run(run, RUN_TEST_PAGES);
    for (uint64_t i = RUN_TEST_PAGES; i-- > 0;) {
        if (chain != old[i])
            panic("vm selftest: the chain is not the run's frames, last first");
        chain = chain->vnext;
    }
    if (chain != FRAME_NONE)
        panic("vm selftest: the chain is longer than the run");
    for (uint64_t i = 0; i < RUN_TEST_PAGES; i++) {
        memset(frame_virt(old[i]), 0, FRAME_SIZE);
        frame_free(old[i]);
        kva_map(run + i * PAGE_SIZE, new[i]);
    }
    for (uint64_t i = 0; i < RUN_TEST_PAGES; i++) {
        xcall(XCALL_TEST_READ, run + i * PAGE_SIZE, kernel_cpus);
        for (uint64_t c = 0; c < n; c++)
            if (xcall_test_slot[c] != 0x0E30000 + i)
                panic("vm selftest: cpu %lu read %lx through page %lu after the batch's flush: stale",
                      c, xcall_test_slot[c], i);
    }
    chain = kva_unmap_run(run, RUN_TEST_PAGES);
    while (chain != FRAME_NONE) {
        struct frame *next = chain->vnext;
        memset(frame_virt(chain), 0, FRAME_SIZE);
        frame_free(chain);
        chain = next;
    }
    kva_free(run, RUN_TEST_PAGES);
    printk("vm: batch selftest ok, %lu pages unmapped as one shootdown, %lu cpus saw the new frames\n",
           (uint64_t)RUN_TEST_PAGES, n);
}

/* The region allocator's record pool once the stacks and the tables
 * are the arenas' (PLAN.md, v6b): its high-water mark, with the two
 * arenas' most slots out, printed after the boot exercise and again
 * whenever one of them has grown, checked every REGION_WATCH_TICKS
 * ticks, so a log shows the mark after whatever the user programs
 * did (user/t_region.c among them). Printed under init= too: it is
 * the judge's line. */
#define REGION_WATCH_TICKS 100
static void __attribute__((noreturn)) region_watch(void)
{
    uint64_t was_p = ~0ul, was_s = ~0ul, was_t = ~0ul;
    for (;;) {
        uint64_t p = kva_region_pool_high();
        uint64_t st = __atomic_load_n(&kstack_slots_high, __ATOMIC_RELAXED);
        uint64_t t = __atomic_load_n(&fdtable_slots_high, __ATOMIC_RELAXED);
        if (p != was_p || st != was_s || t != was_t)
            printk("vm: region pool high-water %lu of %lu records; most slots out: stacks %lu "
                   "of %lu, tables %lu of %lu\n",
                   p, (uint64_t)KVA_EXTENTS, st, kstack_slots, t, fdtable_slots);
        was_p = p;
        was_s = st;
        was_t = t;
        sleep_ticks(REGION_WATCH_TICKS);
    }
}

static void kthread_vmtest(void *arg)
{
    (void)arg;
    uint64_t n = smp_online();
    region_selftest();
    arena_selftest();
    stack_selftest();
    uintptr_t VM_TEST_VA = kva_alloc(1);
    if (VM_TEST_VA == 0)
        panic("vm selftest: no page in the area");

    /* The count words are also incremented by the busy threads' rounds
     * (xcall_round), so each must have grown by at least this call's
     * one; the read words below are this thread's alone. */
    uint64_t before[MAX_CPUS];
    for (uint64_t c = 0; c < n; c++)
        before[c] = __atomic_load_n(&xcall_count_slot[c], __ATOMIC_RELAXED);
    xcall(XCALL_TEST_COUNT, 0, kernel_cpus);
    for (uint64_t c = 0; c < n; c++)
        if (__atomic_load_n(&xcall_count_slot[c], __ATOMIC_RELAXED) < before[c] + 1)
            panic("xcall selftest: cpu %lu did not run the handler", c);
    printk("xcall: selftest ok, %lu cpus each ran the handler once\n", n);

    struct frame *a = frame_alloc(FRAME_OWNER_TEST), *b = frame_alloc(FRAME_OWNER_TEST);
    if (a == FRAME_NONE || b == FRAME_NONE)
        panic("vm selftest: out of frames");
    *(uint64_t *)frame_virt(a) = 0xA110CA7EDull;
    *(uint64_t *)frame_virt(b) = 0xB16B00B5ull;

    kva_map(VM_TEST_VA, a);                                   /* map A: no flush needed */
    xcall(XCALL_TEST_READ, VM_TEST_VA, kernel_cpus);
    for (uint64_t c = 0; c < n; c++)
        if (xcall_test_slot[c] != 0xA110CA7EDull)
            panic("vm selftest: cpu %lu read %lx through the new mapping", c, xcall_test_slot[c]);

    /* unmap by the protocol (vm/kva.c): write, fence, snapshot, flush
     * each member (acks), done; A comes back in no TLB and no table
     * (kva.lean, unmap_clean) */
    if (kva_unmap_run(VM_TEST_VA, 1) != a || a->vnext != FRAME_NONE)
        panic("vm selftest: kva_unmap_run returned another chain");
    memset(frame_virt(a), 0, FRAME_SIZE);
    frame_free(a);

    kva_map(VM_TEST_VA, b);                                   /* map B */
    xcall(XCALL_TEST_READ, VM_TEST_VA, kernel_cpus);
    uint64_t saw_b = 0;
    for (uint64_t c = 0; c < n; c++) {
        if (xcall_test_slot[c] == 0xB16B00B5ull)
            saw_b++;
        else
            printk("vm selftest: cpu %lu read %lx after the shootdown: stale\n", c, xcall_test_slot[c]);
    }
    if (saw_b != n)
        panic("vm selftest: %lu of %lu cpus saw the new mapping", saw_b, n);
    printk("vm: shootdown selftest ok, %lu cpus saw the new mapping after the flush\n", n);

    if (kva_unmap_run(VM_TEST_VA, 1) != b || b->vnext != FRAME_NONE)
        panic("vm selftest: kva_unmap_run returned another chain");
    memset(frame_virt(b), 0, FRAME_SIZE);
    frame_free(b);
    kva_free(VM_TEST_VA, 1);
    run_selftest();
    space_selftest();
    /* The initramfs, the boot loader's module, mounted as the root,
     * before the first ring-3 thread writes through a descriptor;
     * then the user exercises, then pid 1 over it. */
    tty_init();
    vfs_init();
    uint64_t mod_start, mod_end;
    if (!boot_module(&mod_start, &mod_end))
        panic("no initramfs: boot with -initrd build/initramfs.cpio");
    uint64_t r = vfs_mount("initramfs", (const void *)phys_to_virt(mod_start), mod_end - mod_start, NULL);
    if (IS_ERR(r))
        panic("initramfs: mount failed: %lu", (uint64_t)-r);
    /* A tmpfs on /tmp, the image's empty directory (files/tmpfs.c;
     * PLAN.md, w2b): no source, and no options, read by mount(2)'s
     * parser as an empty data string (w2g): half of memory's frames
     * for its pages and its nodes, its root 1777, relatime. */
    struct vnode *tmp = NULL;
    r = vfs_lookup_root("/tmp", true, &tmp);
    if (IS_ERR(r))
        panic("tmpfs: the initramfs has no /tmp: %lu", (uint64_t)-r);
    struct tmpfs_args targs;
    r = tmpfs_args_of("", 0, 0, ST_RELATIME, &targs);
    if (r == 0)
        r = vfs_mount("tmpfs", &targs, sizeof targs, tmp);
    if (IS_ERR(r))
        panic("tmpfs: mount on /tmp failed: %lu", (uint64_t)-r);
    vnode_put(tmp);
    struct vnode *proc = NULL;
    r = vfs_lookup_root("/proc", true, &proc);
    if (r == 0)
        r = vfs_mount("proc", NULL, 0, proc);
    if (IS_ERR(r))
        panic("procfs: mount on /proc failed: %lu", (uint64_t)-r);
    vnode_put(proc);
    vfs_bare_init();
    /* The console's input: the I/O APIC routes COM1's line to this
     * CPU and the serial interrupt thread feeds the terminal. */
    ioapic_init();
    serial_rx_init(tty_console_input);
    keyboard_init(tty_console_input);        /* the text-mode display's input, IRQ 1 */
    virtq_selftest();                        /* the proved queue against a loopback device (devices/virtio) */
    virtio_blk_probe();
    if (virtio_net_probe() && virtio_net_init())   /* the network device (devices/virtio; PLAN.md, n1i) */
        virtio_net_selftest();               /* the judge: ARP with the user network's gateway */
    virtio_blk_init();
    __atomic_store_n(&boot_creators_done, 1, __ATOMIC_RELEASE);   /* the cases that make threads may (boot_creators_wait) */
    fuse_selftest();                         /* a FUSE connection against an in-kernel daemon (files/fuse*) */
    mount_selftest();                        /* a mount and an unmount beside walks (files/mtabd*) */
    user_selftest();
    ring3_selftest();
    untouched_selftest();                    /* "selftest=untouched-*": ends in the emitted function's panic */
    stray_selftest();                        /* "selftest=stray": ends in intr_dispatch's stray-vector panic */
    proc_start_init(init_image);             /* pid 1: the processes exercise (user/init.c), or the
                                                image "init=" named (test/diff/run.sh) */

    /* "selftest=stop": panic with every CPU busy, so the stop IPI is
     * what silences the others. */
    if (overrun_requested) {
        printk("selftest: overrunning the stack of vmtest on cpu %lu\n", cpu_id());
        printk("selftest: FAILED, overrun returned %lu\n", overrun(0));
    }
    if (stop_requested) {
        sleep_ticks(100);
        panic("selftest: stopping every cpu from cpu %lu", cpu_id());
    }
    region_watch();
}

/* Sleeps through callouts on whichever CPU it is on: milestone 6's
 * timer thread, handoff and callouts, end to end. The elapsed time is
 * measured in the ticks of the CPU that armed the callout. */
#define SLEEP_TICKS 50
static void kthread_sleeper(void *arg)
{
    (void)arg;
    for (uint64_t round = 1;; round++) {
        bool was = intr_disable();            /* read cpu and its ticks together */
        uint64_t cpu = cpu_id(), t0 = ccb[cpu].ticks;
        intr_set(was);
        sleep_ticks(SLEEP_TICKS);
        uint64_t t1 = ccb[cpu].ticks;
        if (!quiet_reports)
            printk("sleeper: round %lu, asked %u ticks, slept %lu on cpu %lu, woke on cpu %lu\n",
               round, SLEEP_TICKS, t1 - t0, cpu, cpu_id());
    }
}

/* Many callouts due on one tick (PLAN.md, X12c): BURST callouts armed
 * under one mask, so on one CPU for one tick of its count, with a
 * function that counts itself and notes when it ran. The round's line
 * says how many ran, how many ticks after the deadline the last one
 * ran, and how long after the first (by the time-stamp counter,
 * scaled by the round's own sleep). The pass that runs them unmasks
 * between callouts, and since X12c between batches of its walk. */
#define BURST 64
#define BURST_TICKS 20
static struct callout burst_co[BURST];
static uint64_t burst_due, burst_ran, burst_late, burst_first, burst_last;
static void burst_fn(void *arg)
{
    (void)arg;
    uint64_t t = rdtsc(), late = ccb[cpu_id()].ticks - burst_due;
    if (burst_ran++ == 0)
        burst_first = t;
    burst_last = t;
    if (late > burst_late)
        burst_late = late;
}

static void kthread_burst(void *arg)
{
    (void)arg;
    for (uint64_t round = 1;; round++) {
        burst_ran = 0;
        burst_late = 0;
        bool was = intr_disable();            /* one CPU, one tick of its count */
        uint64_t cpu = cpu_id(), c0 = rdtsc();
        burst_due = ccb[cpu].ticks + BURST_TICKS;
        for (unsigned i = 0; i < BURST; i++)
            callout_set(&burst_co[i], BURST_TICKS, burst_fn, NULL);
        uint64_t t0 = ccb[cpu].ticks;
        intr_set(was);
        sleep_ticks(2 * BURST_TICKS);
        uint64_t per_tick = (rdtsc() - c0) / (ccb[cpu].ticks - t0 ? ccb[cpu].ticks - t0 : 1);
        for (unsigned i = 0; i < BURST; i++)
            (void)callout_cancel(&burst_co[i]);
        if (!quiet_reports)
            printk("burst: round %lu, %u callouts due at one tick on cpu %lu, %lu ran, "
                   "the last %lu ticks late, %lu us after the first\n",
                   round, BURST, cpu, burst_ran, burst_late,
                   per_tick ? (burst_last - burst_first) * 10000 / per_tick : 0);
    }
}

/* A storm of wakes onto one CPU's wake list (PLAN.md, X12b). STORM
 * parked threads are woken by one thread, pinned to another CPU, onto
 * the storm's CPU while that CPU holds interrupts masked, so they
 * stand on its wake list together. It unmasks, takes the reschedule
 * interrupt and drains them: DRAIN_BATCH a pass (scheduler/
 * wakelist.h), the drain's own reschedule interrupt between passes.
 * The round waits until every thread pushed has run, and its line
 * says how many were pushed before the unmask (a storm formed when
 * all were), how long the mask was held, how many ran, how long
 * after the unmask the last of them ran (by the time-stamp counter,
 * scaled by the round's own sleep; the time a thread waits behind
 * other work of its priority is in it), and the reschedule
 * interrupts the CPU took for it: the storm's own, merged into one
 * while the CPU was masked, and the drain's, at least one when the
 * storm is more than a batch. The masked wait is the test's own:
 * at most half a tick, and it ends when the last wake is pushed. The
 * waker spins for the storm's CPU to mask, three ticks at most.
 *
 * The threads would take the boot's cache of units (threads/
 * thread_alloc_unit.c) to nothing and leave a creator that is not a
 * thread with none, so the storm pays first: before it makes a
 * thread it pushes a fresh unit on the cache (storm_pay), and the
 * cache is never lower than it would be with no storm.
 *
 * Only on a boot with "storm" on the command line (the boot test's
 * case of that name): its fifty threads, and a waker that looks for
 * the round every tick, change which CPUs are idle and so how a
 * fork's children are spread, and init's exercise, eight processes
 * of system calls, ran eight times slower on one CPU in three boots
 * of eighty with the storm beside it (PLAN.md, X12b). */
#define STORM 48
#define STORM_TICKS 40
#define STORM_WAIT_TICKS 300
static bool storm_wanted;
static struct thread *storm_thread[STORM];
static uint64_t storm_prep, storm_fire, storm_scale, storm_pushed, storm_ran, storm_last;
static uint64_t storm_waker;                 /* 0 none yet, 1 pinned off the storm's CPU, 2 try again */
static uint64_t storm_formed;                /* rounds with all STORM pushed before the unmask */

static void kthread_stormed(void *arg)
{
    (void)arg;
    for (;;) {
        bool was = intr_disable();
        schedule(SCHED_BLOCK);                /* parked: BLOCKED until the waker's push */
        uint64_t t = rdtsc();
        intr_set(was);
        __atomic_fetch_add(&storm_ran, 1, __ATOMIC_ACQ_REL);
        uint64_t last = __atomic_load_n(&storm_last, __ATOMIC_ACQUIRE);
        while (t > last && !__atomic_compare_exchange_n(&storm_last, &last, t, false,
                                                        __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE))
            ;
    }
}

/* A fresh unit for the cache, for each of `n` threads about to be
 * made. Thread context (thread_unit_new). False if memory is short. */
static bool storm_pay(unsigned n)
{
    for (unsigned i = 0; i < n; i++) {
        struct thread *u = thread_unit_new();
        if (u == NULL)
            return false;
        thread_cache_push(u);
    }
    return true;
}

/* Pinned by its maker to the CPU that one ran on. */
static void kthread_stormer(void *arg)
{
    struct ccb *d = ccb_at((uint64_t)arg);
    uint64_t seen = 0;
    if (this_ccb() == d) {                    /* pinned to the storm's CPU: of no use there */
        __atomic_store_n(&storm_waker, 2, __ATOMIC_RELEASE);
        return;
    }
    __atomic_store_n(&storm_waker, 1, __ATOMIC_RELEASE);
    for (;;) {
        uint64_t round = __atomic_load_n(&storm_prep, __ATOMIC_ACQUIRE);
        if (round == seen) {
            sleep_ticks(1);
            continue;
        }
        seen = round;
        uint64_t per_tick = __atomic_load_n(&storm_scale, __ATOMIC_ACQUIRE);
        uint64_t t0 = rdtsc();
        while (__atomic_load_n(&storm_fire, __ATOMIC_ACQUIRE) != round && rdtsc() - t0 < 3 * per_tick)
            __asm__ volatile("pause");
        if (__atomic_load_n(&storm_fire, __ATOMIC_ACQUIRE) != round)
            continue;
        for (unsigned i = 0; i < STORM; i++) {
            preempt_disable();
            bool woke = sched_stub_wake(storm_thread[i], d);
            preempt_enable();
            if (woke)
                __atomic_fetch_add(&storm_pushed, 1, __ATOMIC_ACQ_REL);
        }
    }
}

/* Runs wherever it was woken, pins the waker there, and exits. */
static void kthread_stormpin(void *arg)
{
    (void)thread_create_pinned("stormer", kthread_stormer, arg, 1);
}

/* Pinned: the storm's CPU is the one this thread runs on. */
static void kthread_storm(void *arg)
{
    (void)arg;
    uint64_t cpu = cpu_id();
    if (smp_online() < 2 || !storm_pay(STORM))
        return;
    for (unsigned i = 0; i < STORM; i++)
        storm_thread[i] = thread_create("stormed", kthread_stormed, NULL, 1);
    for (uint64_t round = 1;; round++) {
        uint64_t c0 = rdtsc(), t0 = ccb[cpu].ticks;
        sleep_ticks(STORM_TICKS);
        uint64_t per_tick = (rdtsc() - c0) / (ccb[cpu].ticks - t0 ? ccb[cpu].ticks - t0 : 1);
        uint64_t waker = __atomic_load_n(&storm_waker, __ATOMIC_ACQUIRE);
        if (waker != 1) {                     /* no waker off this CPU yet: make one, next round */
            if ((waker == 2 || round == 1) && storm_pay(2)) {   /* the pinner and the waker */
                __atomic_store_n(&storm_waker, 0, __ATOMIC_RELEASE);
                thread_create_on("stormpin", kthread_stormpin, (void *)cpu, 1,
                                 ccb_at((cpu + 1 + round % (smp_online() - 1)) % smp_online()));
            }
            continue;
        }
        __atomic_store_n(&storm_pushed, 0, __ATOMIC_RELEASE);
        __atomic_store_n(&storm_ran, 0, __ATOMIC_RELEASE);
        __atomic_store_n(&storm_last, 0, __ATOMIC_RELEASE);
        __atomic_store_n(&storm_scale, per_tick, __ATOMIC_RELEASE);
        __atomic_store_n(&storm_prep, round, __ATOMIC_RELEASE);
        sleep_ticks(2);                       /* the waker sees the round and spins */
        bool was = intr_disable();
        uint64_t ipis = ccb[cpu].resched_ipis, m0 = rdtsc();
        __atomic_store_n(&storm_fire, round, __ATOMIC_RELEASE);
        while (__atomic_load_n(&storm_pushed, __ATOMIC_ACQUIRE) < STORM && rdtsc() - m0 < per_tick / 2)
            __asm__ volatile("pause");
        uint64_t pushed = __atomic_load_n(&storm_pushed, __ATOMIC_ACQUIRE), m1 = rdtsc();
        intr_set(was);
        /* Until every thread pushed has run, however busy the machine
         * is with other work of their priority; three seconds at most. */
        for (unsigned w = 0; w < STORM_WAIT_TICKS &&
                             __atomic_load_n(&storm_ran, __ATOMIC_ACQUIRE) < pushed; w++)
            sleep_ticks(1);
        uint64_t last = __atomic_load_n(&storm_last, __ATOMIC_ACQUIRE);
        if (pushed == STORM)
            storm_formed++;
        if (!quiet_reports)
            printk("storm: round %lu, %lu of %u wakes pushed onto cpu %lu masked %lu us, %lu ran, "
                   "the last %lu us after the unmask, %lu resched ipis, %lu storms formed\n",
                   round, pushed, STORM, cpu, per_tick ? (m1 - m0) * 10000 / per_tick : 0,
                   __atomic_load_n(&storm_ran, __ATOMIC_ACQUIRE),
                   per_tick && last > m1 ? (last - m1) * 10000 / per_tick : 0,
                   ccb[cpu].resched_ipis - ipis, storm_formed);
    }
}

/* The run queue's requeue and enqueue from several CPUs at once
 * (PLAN.md, G8p). RQX_THREADS threads of base level RQX_BASE do
 * nothing but yield, so each is for ever entering a run queue by the
 * switch's enqueue (sched_enqueue_lent since G8p) and leaving it by
 * a pick. Beside them a mover pinned on each CPU plays the lender
 * that the tree does not have yet: it counts a loan of level
 * RQX_LENT to a thread it draws (the lending record's lent[], as
 * lend_inherit would), calls sched_requeue_lent, counts the loan
 * back (back[], as lend_return would) and calls it again. So the
 * requeue's move, its two answers and the enqueue's read of the
 * level under the lock all run against each other and against the
 * picks, on every CPU. A round ends with the movers stopped and
 * every loan counted back; then each thread found on a queue, under
 * that queue's lock, must stand at its base (runqueue3_lent_step.
 * lean, lent_queued: a thread whose qof names a queue stands at the
 * level its counts say when no CPU is inside a requeue or an enqueue
 * of it). The line says how many CPUs had a mover, the requeues
 * that answered 1 and 0, how many of the threads ran beside the movers
 * and the most rounds any has now gone without running beside them,
 * a note and no judgment: a requeue that changes a queued thread's
 * level links it at the tail of the new one (runqueue3.c), so each
 * loan made and counted back sends a queued yielder behind every
 * thread of its base level on that queue, the boot's busy threads
 * among them, and it runs only when a pass there falls inside one
 * of its loans; rounds pass so, and no bound says how many (Linear
 * PEB-1143, measured). Then how many were looked at on a queue and
 * how many of those stood elsewhere.
 * What says that no yielder is lost (one dropped from every queue
 * never runs again) is the quiet stretch after it: the movers
 * stopped, every yielder must run within RQX_QUIET ticks. One that
 * has not is looked at twice (rqx_look_at): on no queue and running
 * on no CPU both times, it is LOST, and the line says so; still
 * queued, the line says where and behind what, and the boot test
 * calls that out of time.
 * The counts of the exercise's threads are written here, by test
 * code. Since the lending switch (PEB-1099) a lock lends too
 * (concurrency/lend.c): to a thread that holds it, which these
 * threads never do while a round is judged.
 *
 * Only on a boot with "requeue" on the command line (the boot
 * test's case of that name): the threads are load, as the storm's
 * are. The units are paid for first, as the storm pays. */
#define RQX_THREADS 8
#define RQX_BASE 2
#define RQX_LENT 1
#define RQX_TICKS 100
#define RQX_BURST 64
/* The quiet stretch's limit, in ticks. With no requeue a queued
 * yielder keeps its place, so what is ahead of it is the FIFO bound
 * (scheduler/INVARIANTS.md, "Fairness"): at most every other thread
 * of its level in the boot, the other yielders and the RQX_BUSY busy
 * threads, a slice (SLICE_TICKS) each at most. RQX_MARGIN times that
 * is for what the bound leaves out: work at levels 0 and 1 on that
 * CPU (the timer and interrupt threads, the movers' wake each tick,
 * the boot's level-1 threads), which a level-2 thread waits behind
 * for as long as it runs. */
#define RQX_BUSY 6
#define RQX_MARGIN 2
#define RQX_QUIET (RQX_MARGIN * SLICE_TICKS * (RQX_THREADS + RQX_BUSY))
#define RQX_LOOK 2
static bool rqx_wanted;
static struct thread *rqx_thread[RQX_THREADS];
static uint64_t rqx_runs[RQX_THREADS];
static uint64_t rqx_go, rqx_inside, rqx_cpus, rqx_one, rqx_zero, rqx_two;

static void kthread_rqx_yielder(void *arg)
{
    uint64_t i = (uint64_t)arg;
    for (;;) {
        __atomic_fetch_add(&rqx_runs[i], 1, __ATOMIC_ACQ_REL);
        sched_yield();
    }
}

static void rqx_requeue(struct thread *t)
{
    if (lender_requeue(t))
        __atomic_fetch_add(&rqx_one, 1, __ATOMIC_ACQ_REL);
    else
        __atomic_fetch_add(&rqx_zero, 1, __ATOMIC_ACQ_REL);
}

/* As a lender's walk requeues at a hop (concurrency/gatelock2.c,
 * lend_walk; PEB-1099): holding two sleep-queue chain locks, the
 * lower index first, it calls sched_relevel, which takes the
 * thread's run-queue lock under both. The lock-order checker judges
 * it here: a run-queue lock over RQ_UNDER_LENT sleep-queue locks,
 * inside the lender's bracket (scheduler/lender_prims.h, which
 * sched_relevel's call is; concurrency/lockorder.c). The two are
 * any two chains. */
static void rqx_relevel_as_lender(struct thread *t, uint64_t x)
{
    uint64_t a = 1 + (x >> 44) % (NSLEEPQ - 1), b = a + 1 + (x >> 52) % (NSLEEPQ - a);
    corelock_acquire(SQ_LOCK(a));
    corelock_acquire(SQ_LOCK(b));
    sched_relevel(t, 0);
    corelock_release(SQ_LOCK(b));
    corelock_release(SQ_LOCK(a));
    __atomic_fetch_add(&rqx_two, 1, __ATOMIC_ACQ_REL);
}

/* Pinned by its maker to the CPU that one ran on; one a CPU, a
 * second there exits. */
static void kthread_rqx_mover(void *arg)
{
    uint64_t cpu = cpu_id(), x = (cpu + 1) * 0x9e3779b97f4a7c15ull;
    (void)arg;
    if (__atomic_fetch_or(&rqx_cpus, 1ull << cpu, __ATOMIC_ACQ_REL) & (1ull << cpu))
        return;                               /* this CPU has its mover */
    for (;;) {
        __atomic_fetch_add(&rqx_inside, 1, __ATOMIC_ACQ_REL);
        if (__atomic_load_n(&rqx_go, __ATOMIC_ACQUIRE)) {
            for (unsigned k = 0; k < RQX_BURST; k++) {
                x = x * 6364136223846793005ull + 1442695040888963407ull;
                struct thread *t = rqx_thread[(x >> 33) % RQX_THREADS];
                __atomic_fetch_add(&t->lent[RQX_LENT], 1, __ATOMIC_ACQ_REL);
                rqx_requeue(t);
                for (unsigned w = (x >> 20) & 31; w != 0; w--)
                    __asm__ volatile("pause");
                __atomic_fetch_add(&t->back[RQX_LENT], 1, __ATOMIC_ACQ_REL);
                if (((x >> 40) & 7) == 0)
                    rqx_relevel_as_lender(t, x);
                rqx_requeue(t);
            }
        }
        __atomic_fetch_sub(&rqx_inside, 1, __ATOMIC_ACQ_REL);
        sleep_ticks(1);
    }
}

/* Runs wherever it was woken, pins a mover there, and exits. */
static void kthread_rqx_pin(void *arg)
{
    (void)thread_create_pinned("rqx-mover", kthread_rqx_mover, arg, 1);
}

/* What kthread_rqx reads of a yielder that has not run. Lost is the
 * property the exercise is for (scheduler/INVARIANTS.md: RUNNABLE
 * means on a list, popped or being moved): the thread is on no queue
 * and is the current thread of no CPU. One look can find a thread
 * between a pick's pop and its switch, or between a yield and the
 * enqueue that follows it, each a masked stretch of one CPU; two
 * looks RQX_LOOK ticks apart with its count of runs unchanged cannot.
 * qof is read with no lock when it is 0 (there is no lock to take)
 * and again under the queue's lock when it names one, as the level
 * check does; a CPU's current is one aligned load. Queued, the
 * thread's queue is walked under that lock for what the line says,
 * and nothing is printed until the lock is released (the console's
 * lock is not taken holding a queue's).
 * The other way to be lost needs one look only: qof names a queue,
 * read under that queue's lock, and none of the queue's lists holds
 * the thread (unlisted). qof is written under the lock of the queue
 * it names and nowhere else (the enqueue's exchange, the pop's
 * clear: both runqueue3.c), and inside one tenure of the lock
 * a thread whose qof names the queue is linked before the release
 * (the enqueue; the requeue's unlink and link), so a holder of the
 * lock never sees the two apart in a kernel that keeps the property.
 * A queue is q < MAX_CPUS, CPU q's stealable one, or MAX_CPUS + c,
 * CPU c's pinned one (ccb.h, rq_head_ptr); both are walked. A
 * yielder is not pinned, so its qof names a stealable queue of an
 * online CPU or is 0; any other value is kept as read (odd), called
 * neither queued nor lost, and printed. */
struct rqx_look {
    uint64_t state, on, lv, pos, others, yielders, n[NPRIO];
    uint64_t cur_prio, cur_lv, cur_idle, slice, below, kept, ticks;
    uint64_t running_on;                 /* a CPU's index plus one, 0 none */
    uint64_t unlisted;                   /* qof, under its lock, naming a queue no list of which holds the thread */
    uint64_t odd;                        /* qof naming no queue of an online CPU */
};

static void rqx_look_at(struct thread *t, struct rqx_look *k)
{
    memset(k, 0, sizeof *k);
    k->pos = ~0ull;
    k->state = __atomic_load_n(&t->state, __ATOMIC_ACQUIRE);
    for (uint64_t c = 0; c < smp_online(); c++)
        if (__atomic_load_n(&ccb_at(c)->current, __ATOMIC_ACQUIRE) == t)
            k->running_on = c + 1;
    uint64_t on = __atomic_load_n(&t->qof, __ATOMIC_ACQUIRE);
    if (on == 0)
        return;                          /* on no queue */
    uint64_t q = on - 1, cpu = q < MAX_CPUS ? q : q - MAX_CPUS;
    if (q >= 2 * MAX_CPUS || cpu >= smp_online()) {
        k->odd = on;
        return;
    }
    struct ccb *c = ccb_at(cpu);
    corelock_acquire(RQ_LOCK(q));
    if (__atomic_load_n(&t->qof, __ATOMIC_ACQUIRE) == on) {
        uint64_t at = 0;
        bool held = false;
        k->on = on;
        k->lv = __atomic_load_n(&t->qlv, __ATOMIC_ACQUIRE);
        for (unsigned p = 0; p < NPRIO; p++)
            for (struct thread *u = RQ_HEAD(q * NPRIO + p); u != THREAD_NONE; u = u->qnext) {
                k->n[p]++;
                held = held || u == t;
                if (p != k->lv)
                    continue;
                if (u == t) {
                    k->pos = at;
                } else if (k->pos == ~0ull) {
                    bool y = false;
                    for (unsigned j = 0; j < RQX_THREADS; j++)
                        y = y || rqx_thread[j] == u;
                    if (y)
                        k->yielders++;
                    else
                        k->others++;
                }
                at++;
            }
        if (!held)
            k->unlisted = on;
        struct thread *cur = c->current;
        k->cur_prio = cur->prio;
        k->cur_lv = cur->qlv;
        k->cur_idle = cur == c->idle;
        k->slice = c->slice;
        k->below = c->below_ticks;
        k->kept = c->kept_ticks;
        k->ticks = c->ticks;
    }
    corelock_release(RQ_LOCK(q));
}

static void kthread_rqx(void *arg)
{
    (void)arg;
    uint64_t several = 0, seen[RQX_THREADS] = {0}, idle[RQX_THREADS] = {0};
    if (!storm_pay(RQX_THREADS))
        return;
    for (uint64_t i = 0; i < RQX_THREADS; i++)
        rqx_thread[i] = thread_create("rqx-yielder", kthread_rqx_yielder, (void *)i, RQX_BASE);
    for (uint64_t round = 1;; round++) {
        uint64_t have = __atomic_load_n(&rqx_cpus, __ATOMIC_ACQUIRE);
        for (uint64_t c = 0; c < smp_online(); c++)
            if (!(have & (1ull << c)) && storm_pay(2))       /* the pinner and the mover */
                thread_create_on("rqx-pin", kthread_rqx_pin, NULL, 1, ccb_at(c));
        /* "Ran" below is beside the movers: from here to their stop. */
        for (unsigned i = 0; i < RQX_THREADS; i++)
            seen[i] = __atomic_load_n(&rqx_runs[i], __ATOMIC_ACQUIRE);
        __atomic_store_n(&rqx_go, 1, __ATOMIC_RELEASE);
        sleep_ticks(RQX_TICKS);
        __atomic_store_n(&rqx_go, 0, __ATOMIC_RELEASE);
        /* A mover reads rqx_go inside its count, so once the count
         * is seen 0 after this store no burst is running or begins. */
        while (__atomic_load_n(&rqx_inside, __ATOMIC_ACQUIRE) != 0)
            sleep_ticks(1);
        uint64_t looked = 0, stale = 0, ran = 0, movers = 0, waited = 0;
        for (unsigned i = 0; i < RQX_THREADS; i++) {
            struct thread *t = rqx_thread[i];
            uint64_t on = __atomic_load_n(&t->qof, __ATOMIC_ACQUIRE);
            if (on != 0) {
                corelock_acquire(RQ_LOCK(on - 1));
                if (__atomic_load_n(&t->qof, __ATOMIC_ACQUIRE) == on) {
                    looked++;
                    if (__atomic_load_n(&t->qlv, __ATOMIC_ACQUIRE) != RQX_BASE)
                        stale++;
                }
                corelock_release(RQ_LOCK(on - 1));
            }
            uint64_t r = __atomic_load_n(&rqx_runs[i], __ATOMIC_ACQUIRE);
            if (r != seen[i]) {
                ran++;
                idle[i] = 0;
            } else if (++idle[i] > waited) {
                waited = idle[i];
            }
            seen[i] = r;
        }
        /* The quiet stretch: no mover is in a burst and none begins
         * one (rqx_go is 0), every loan is counted back, so no
         * requeue moves a yielder and each keeps its place on its
         * FIFO. It ends when all have run, RQX_QUIET ticks at most. */
        uint64_t t0 = ticks_read(), took = 0, quiet = 0;
        for (;;) {
            quiet = 0;
            for (unsigned i = 0; i < RQX_THREADS; i++)
                if (__atomic_load_n(&rqx_runs[i], __ATOMIC_ACQUIRE) != seen[i])
                    quiet++;
            took = ticks_read() - t0;
            if (quiet == RQX_THREADS || took >= RQX_QUIET)
                break;
            sleep_ticks(1);
        }
        for (unsigned i = 0; quiet != RQX_THREADS && i < RQX_THREADS; i++) {
            struct thread *t = rqx_thread[i];
            struct rqx_look a, b;
            if (__atomic_load_n(&rqx_runs[i], __ATOMIC_ACQUIRE) != seen[i])
                continue;
            rqx_look_at(t, &a);
            sleep_ticks(RQX_LOOK);
            rqx_look_at(t, &b);
            if (__atomic_load_n(&rqx_runs[i], __ATOMIC_ACQUIRE) != seen[i]) {
                printk("requeue: round %lu, out of time: yielder %u ran only in the %lu ticks after the quiet stretch's limit\n",
                       round, i, (uint64_t)RQX_LOOK);
            } else if (a.unlisted != 0 || b.unlisted != 0) {
                uint64_t u = b.unlisted != 0 ? b.unlisted : a.unlisted;
                printk("requeue: round %lu, LOST: yielder %u: qof names queue %lu and none of its lists holds it, "
                       "read under that queue's lock (%s), and it has not run for %lu ticks without a requeue\n",
                       round, i, u - 1, a.unlisted != 0 && b.unlisted != 0 ? "at both looks" :
                       b.unlisted != 0 ? "at the second look" : "at the first look", took + RQX_LOOK);
            } else if (a.odd != 0 || b.odd != 0) {
                printk("requeue: round %lu, out of time: yielder %u has not run for %lu ticks without a requeue and its "
                       "qof names no queue of an online cpu: %lu then %lu (queue+1), state %lu then %lu\n",
                       round, i, took + RQX_LOOK, a.odd != 0 ? a.odd : a.on, b.odd != 0 ? b.odd : b.on,
                       a.state, b.state);
            } else if (a.on == 0 && b.on == 0 && a.running_on == 0 && b.running_on == 0) {
                printk("requeue: round %lu, LOST: yielder %u is on no queue and running on no cpu at two looks "
                       "%lu ticks apart, state %lu then %lu, and has not run for %lu ticks without a requeue\n",
                       round, i, (uint64_t)RQX_LOOK, a.state, b.state, took + RQX_LOOK);
            } else if (b.on != 0) {
                printk("requeue: round %lu, out of time: yielder %u still queued after %lu ticks without a requeue: "
                       "state %lu, queue %lu level %lu, place %lu behind %lu others and %lu yielders, "
                       "levels hold %lu/%lu/%lu/%lu; that cpu runs a thread of base %lu queued at %lu (idle %lu), "
                       "slice left %lu, ticks below %lu kept %lu of %lu\n",
                       round, i, took + RQX_LOOK, b.state, b.on - 1, b.lv, b.pos, b.others, b.yielders,
                       b.n[0], b.n[1], b.n[2], b.n[3], b.cur_prio, b.cur_lv, b.cur_idle, b.slice, b.below,
                       b.kept, b.ticks);
            } else {
                printk("requeue: round %lu, out of time: yielder %u has not run for %lu ticks without a requeue: "
                       "state %lu then %lu, running on cpu+1 %lu then %lu, queue+1 %lu then %lu\n",
                       round, i, took + RQX_LOOK, a.state, b.state, a.running_on, b.running_on, a.on, b.on);
            }
        }
        for (uint64_t m = __atomic_load_n(&rqx_cpus, __ATOMIC_ACQUIRE); m != 0; m &= m - 1)
            movers++;
        if (movers >= 2)
            several++;
        printk("requeue: round %lu, movers on %lu cpus, %lu requeues answered 1 and %lu answered 0, "
               "%lu of %u threads ran beside the movers and none has waited more than %lu rounds (a note), "
               "%lu looked at on a queue, %lu not at their level, %lu of %u ran in the quiet stretch, "
               "%lu of at most %lu ticks, %lu rounds from several cpus\n",
               round, movers, __atomic_exchange_n(&rqx_one, 0, __ATOMIC_ACQ_REL),
               __atomic_exchange_n(&rqx_zero, 0, __ATOMIC_ACQ_REL), ran, RQX_THREADS, waited, looked,
               stale, quiet, RQX_THREADS, took, (uint64_t)RQX_QUIET, several);
        printk("requeue: round %lu, %lu requeues as a lender's, under two sleep-queue locks\n", round,
               __atomic_exchange_n(&rqx_two, 0, __ATOMIC_ACQ_REL));
    }
}

/* Threads that exit: the spawner creates a batch each round, each
 * runs once and returns, and the reaper recycles them. The counts show
 * the cache turning over rather than growing. It runs while user
 * programs do, and one can hold every thread place (thread_cap):
 * a refused thread ends the round, which is skipped, and the next
 * round tries again; the first refusal is reported, once. */
#define SPAWN_PER_ROUND 8
#define SPAWN_SLEEP_TICKS 30
static volatile uint64_t ephemeral_ran;

static void kthread_ephemeral(void *arg)
{
    /* The seed is read once: the spawner moves it on for the next
     * thread while this one may already be running on another CPU. */
    uint64_t seed = *(volatile uint64_t *)arg;
    uint64_t local[64];
    for (unsigned i = 0; i < 64; i++)
        local[i] = i * (seed + 1);
    if (local[63] != 63 * (seed + 1))
        panic("ephemeral thread: stack did not hold its value");
    __atomic_fetch_add(&ephemeral_ran, 1, __ATOMIC_RELAXED);
}

static void kthread_spawner(void *arg)
{
    (void)arg;
    static volatile uint64_t seed;
    uint64_t spawned = 0;
    bool refused = false;
    boot_creators_wait();
    for (uint64_t round = 1;; round++) {
        for (unsigned i = 0; i < SPAWN_PER_ROUND; i++) {
            seed = round * SPAWN_PER_ROUND + i;
            if (thread_create_try("ephemeral", kthread_ephemeral, (void *)&seed, 1) == THREAD_NONE) {
                if (!refused && !quiet_reports)
                    printk("spawner: round %lu refused a thread (thread_cap alive, or no unit); "
                           "a refused round is skipped, reported this once\n", round);
                refused = true;
                break;
            }
            spawned++;
        }
        sleep_ticks(SPAWN_SLEEP_TICKS);
        if (!quiet_reports)
            printk("spawner: round %lu, spawned %lu, ran %lu, reaped %lu, cache %lu free, stacks %lu free\n",
               round, spawned, ephemeral_ran, thread_reaped,
               thread_cache_free, kstack_nfree);
    }
}

/* Created by the boot CPU onto another CPU's wake list: the remote
 * stub wake and the reschedule IPI, end to end. */
static void kthread_remote(void *arg)
{
    uint64_t target = (uint64_t)arg;
    printk("remote: created for cpu %lu, first ran on cpu %lu, cpu %lu took %lu resched ipis\n",
           target, cpu_id(), target, ccb[target].resched_ipis);
    for (;;)
        sleep_ticks(100);
}

static const char *boot_cmdline(uint32_t magic, uint32_t info_phys)
{
    if (magic != MULTIBOOT_BOOTLOADER_MAGIC)
        return "";
    const struct multiboot_info *mb =
        (const struct multiboot_info *)phys_to_virt(info_phys);
    if (!(mb->flags & MB_INFO_CMDLINE))
        return "";
    return (const char *)phys_to_virt(mb->cmdline);
}

static void init_option(const char *cmdline)
{
    const char *p = strstr(cmdline, "init=");
    if (p == NULL || (p != cmdline && p[-1] != ' '))
        return;
    p += sizeof "init=" - 1;
    const char *r = strstr(cmdline, " reports");
    quiet_reports = r == NULL || (r[sizeof " reports" - 1] != 0 && r[sizeof " reports" - 1] != ' ');
    unsigned i = 0;
    while (p[i] != 0 && p[i] != ' ' && i < sizeof init_image - 1) {
        init_image[i] = p[i];
        i++;
    }
    init_image[i] = 0;
}

bool mem_poison_on;

static bool poison_option(const char *cmdline)
{
    const char *p = cmdline;
    while ((p = strstr(p, "poison=1")) != NULL) {
        char end = p[sizeof "poison=1" - 1];
        if ((p == cmdline || p[-1] == ' ') && (end == 0 || end == ' '))
            return true;
        p++;
    }
    return false;
}

/* "threads=N": a cap on threads below the one the rule gives
 * (threads/thread.h, thread_cap_init), for a test or a small machine;
 * 0 when the command line has none or it is not a number. */
static uint64_t threads_option(const char *cmdline)
{
    const char *p = strstr(cmdline, "threads=");
    if (p == NULL || (p != cmdline && p[-1] != ' '))
        return 0;
    p += sizeof "threads=" - 1;
    uint64_t n = 0;
    while (*p >= '0' && *p <= '9' && n < (UINT64_C(1) << 32))
        n = n * 10 + (uint64_t)(*p++ - '0');
    return *p == 0 || *p == ' ' ? n : 0;
}

/* The keyboard's scan-code translation, driven headlessly: fixed
 * sequences of set-1 scan codes (make and break, with shift and caps
 * lock; the extended keys and the numeric keypad) through
 * keyboard_decode (hal/keyboard.c), the bytes printed for the boot
 * harness. The interrupt path is the serial port's, proved by the
 * handoff; this checks the decoder. */
static unsigned kbd_feed(const uint8_t *codes, unsigned ncodes, struct keyboard_state *st, uint8_t *out,
                         unsigned max)
{
    unsigned n = 0;
    for (unsigned i = 0; i < ncodes; i++) {
        uint8_t seq[KEYBOARD_SEQ_MAX];
        unsigned k = keyboard_decode(codes[i], st, seq);
        for (unsigned j = 0; j < k && n < max; j++)
            out[n++] = seq[j];
    }
    return n;
}

static void kbd_selftest(void)
{
    /* "HI!1 A": shift held over h and i (both upper), shift up, shift+1
     * (!), 1, space, caps lock on, a (an upper A). Printable codes
     * only, so the decoded string is the whole line the harness reads;
     * the control keys (backspace, enter, tab) are in the table and
     * the live keyboard case types them. */
    static const uint8_t codes[] = {
        0x2A, 0x23, 0x17, 0xAA,          /* LShift, h, i, LShift break -> "HI" */
        0x2A, 0x02, 0xAA, 0x02,          /* LShift, 1 (!), LShift break, 1 -> "!1" */
        0x39,                            /* space */
        0x3A, 0x1E, 0xBA,                /* CapsLock, a (A), CapsLock break -> "A" */
    };
    struct keyboard_state st = {0};
    uint8_t out[32];
    unsigned n = kbd_feed(codes, sizeof codes, &st, out, sizeof out - 1);
    out[n] = '\0';
    printk("kbd: decoded \"%s\" caps %d\n", (const char *)out, st.caps);

    /* The extended keys, each after 0xE0: the four arrows, the six
     * navigation keys, an arrow's break (nothing), keypad Enter and
     * slash, right Ctrl and right Alt (nothing, as the left ones).
     * The fake shifts: under a held shift, 0xE0 with each shift's
     * break leaves it held (A); after its release, 0xE0 with each
     * shift's make leaves it released (a). Then the numeric keypad,
     * NumLock off: 7 8 9 4 5 6 1 2 3 0 . with a break after the 8,
     * and * - +. A control byte c is printed as ^ and c + 0x40 (ESC
     * as ^[, newline as ^J). */
    static const uint8_t ext[] = {
        0xE0, 0x48, 0xE0, 0x50, 0xE0, 0x4D, 0xE0, 0x4B,   /* up down right left */
        0xE0, 0x47, 0xE0, 0x52, 0xE0, 0x53,               /* home insert delete */
        0xE0, 0x4F, 0xE0, 0x49, 0xE0, 0x51,               /* end page-up page-down */
        0xE0, 0xC8,                                       /* up's break: nothing */
        0xE0, 0x1C, 0xE0, 0x35,                           /* keypad Enter, slash */
        0xE0, 0x1D, 0xE0, 0x9D, 0xE0, 0x38, 0xE0, 0xB8,   /* right Ctrl, right Alt */
        0x2A, 0xE0, 0xAA, 0xE0, 0xB6, 0x1E,               /* shift held, fake breaks: A */
        0xAA, 0xE0, 0x2A, 0xE0, 0x36, 0x1E,               /* shift up, fake makes: a */
        0x47, 0x48, 0xC8, 0x49, 0x4B, 0x4C, 0x4D,         /* keypad 7 8 9 4 5 6 */
        0x4F, 0x50, 0x51, 0x52, 0x53,                     /* keypad 1 2 3 0 . */
        0x37, 0x4A, 0x4E,                                 /* keypad * - + */
    };
    st = (struct keyboard_state){0};
    uint8_t raw[96];
    unsigned m = kbd_feed(ext, sizeof ext, &st, raw, sizeof raw);
    char shown[2 * sizeof raw + 1];
    unsigned k = 0;
    for (unsigned i = 0; i < m; i++) {
        if (raw[i] < 0x20) {
            shown[k++] = '^';
            shown[k++] = (char)(raw[i] + 0x40);
        } else {
            shown[k++] = (char)raw[i];
        }
    }
    shown[k] = '\0';
    printk("kbd: extended \"%s\"\n", shown);
}

/* Self-tests requested on the command line, e.g. "selftest=div0". */
static void selftest(const char *cmdline)
{
    const char *p = strstr(cmdline, "selftest=");
    if (!p)
        return;
    mt_skip = true;                          /* the mount selftest is not this boot's (mt_skip) */
    p += sizeof "selftest=" - 1;
    if (strncmp(p, "inversion", 9) == 0) {
        inversion_wanted = true;             /* its thread is made in kmain, with the exercise's */
    } else if (strncmp(p, "stale", 5) == 0) {
        stale_wanted = true;                 /* likewise */
        /* Its witness and its busy thread are pinned at levels 1 and 2 (sched.h). */
        __atomic_store_n(&sched_pins_below_top, 1, __ATOMIC_RELEASE);
    } else if (strncmp(p, "wakepass", 8) == 0) {
        wakepass_wanted = true;              /* likewise */
        /* Its runner and its level-2 threads are pinned (sched.h). */
        __atomic_store_n(&sched_pins_below_top, 1, __ATOMIC_RELEASE);
    } else if (strncmp(p, "stop", 4) == 0) {
        stop_requested = true;               /* the vmtest thread panics later */
    } else if (strncmp(p, "overrun", 7) == 0) {
        overrun_requested = true;            /* the vmtest thread overruns its stack later */
    } else if (strncmp(p, "div0", 4) == 0) {
        /* Both operands volatile: with a constant dividend clang
         * rewrites 1 / x as a compare-and-select and emits no idiv. */
        volatile int one = 1, zero = 0;
        printk("selftest: dividing by zero\n");
        printk("selftest: %d\n", one / zero);   /* #DE */
        printk("selftest: FAILED, divide returned\n");
    } else if (strncmp(p, "untouched-protect", 17) == 0) {
        untouched_requested = UNTOUCHED_PROTECT;   /* the vmtest thread calls space_protect later */
    } else if (strncmp(p, "untouched-unmap", 15) == 0) {
        untouched_requested = UNTOUCHED_UNMAP;     /* the vmtest thread calls space_unmap_run later */
    } else if (strncmp(p, "stray", 5) == 0) {
        stray_requested = true;                  /* the vmtest thread sends a self-IPI later */
    } else if (strncmp(p, "kbd", 3) == 0) {
        kbd_selftest();
    } else {
        printk("selftest: unknown test\n");
    }
}

void start_kernel(uint32_t magic, uint32_t info_phys)
{
    /* Descriptor tables and the per-CPU base first: everything from
     * the console lock on reads cpu_id() through %gs. */
    cpu_init_percpu(0);

    serial_init();
    vga_init();
    console_register(serial_putc, NULL);
    console_register(vga_putc, vga_flush);

    printk("Hello from Punix\n");
    if (magic != MULTIBOOT_BOOTLOADER_MAGIC)
        printk("warning: multiboot magic %x, expected %x\n",
               magic, MULTIBOOT_BOOTLOADER_MAGIC);

    /* The kernel's own tables, before anything reads through the
     * direct map (the multiboot info is the first thing). */
    mmu_init_boot();
    kva_region_init();
    printk("vm: kernel tables loaded, root %lx, cpu set %lx\n", kernel_space.root, kernel_space.cpus);
    printk("cpu: smep %s, smap %s\n", smep_enabled ? "on" : "off", smap_enabled ? "on" : "off");

    const char *cmdline = boot_cmdline(magic, info_phys);
    printk("cmdline: \"%s\"\n", cmdline);
    init_option(cmdline);
    uint64_t threads_arg = threads_option(cmdline);
    mem_poison_on = poison_option(cmdline);
    if (mem_poison_on)
        printk("mem: poison on\n");
    selftest(cmdline);
    if (strstr(cmdline, "storm") != NULL) {
        storm_wanted = mt_skip = true;       /* the boot test's storm case */
        /* Its stormers are pinned at level 1 (sched.h). */
        __atomic_store_n(&sched_pins_below_top, 1, __ATOMIC_RELEASE);
    }
    if (strstr(cmdline, "nolook") != NULL)   /* selftest=stale's second form: the tick's rule alone */
        __atomic_store_n(&sched_look_off, 1, __ATOMIC_RELEASE);
    if (strstr(cmdline, "lendback") != NULL)
        lendback_wanted = true;              /* the reporter of the requeue's count */
    if (strstr(cmdline, "requeue") != NULL) {
        rqx_wanted = mt_skip = true;         /* the boot test's requeue case */
        /* Its loans are made by hand: not under the limit (sched.h). */
        __atomic_store_n(&sched_loans_by_hand, 1, __ATOMIC_RELEASE);
        /* And its movers are pinned at level 1. */
        __atomic_store_n(&sched_pins_below_top, 1, __ATOMIC_RELEASE);
    }
    if (strstr(cmdline, "fusetest") != NULL)
        fuse_test_enabled = 1;               /* /dev/fuse takes the boot test's ioctl (files/fuse.h) */
    boot_mem_init(magic, info_phys);
    mmu_physmap_extend(boot_mem_frames() << FRAME_SHIFT);

    sched_init();
    /* The frame table is the first dynamic allocation, from the boot
     * allocator; then every other usable page goes to the frame
     * allocator, under its lock, which needs the scheduler's idle
     * thread to be current (concurrency/INVARIANTS.md, "Adaptive lock"). */
    uint64_t nframes = boot_mem_frames();
    struct frame *table = boot_alloc_pages((nframes * sizeof(struct frame) + FRAME_SIZE - 1) / FRAME_SIZE);
    frame_init(table, nframes);
    slab_table_init();                       /* the slab's word per frame, sized as the frame table is */
    uint64_t freed = boot_mem_release();
    printk("mem: %lu frames freed to the allocator, %lu in the table\n", freed, nframes);
    /* The cap on threads, a number fixed here from the frames just
     * freed (threads/thread.h has the rule), before the two arenas
     * sized from it and before any thread is made; nothing writes it
     * after. */
    uint64_t cap = thread_cap_init(freed, threads_arg);
    printk("threads: cap %lu, from %lu frames free (%lu a place and %lu for the kernel's own, at most %lu)",
           cap, freed, (uint64_t)(THREADS_MEM_SHARE * THREAD_UNIT_FRAMES), (uint64_t)THREADS_KERNEL,
           (uint64_t)THREADS_MAX);
    if (threads_arg != 0)
        printk("; threads=%lu asked", threads_arg);
    printk("\n");
    mem_selftest();
    fdtable_init();                          /* the descriptor tables' slot arena, before vfs_bare_init */
    kstack_init();                           /* the stacks' slot arena and the stacks mapped into it,
                                                for the threads made from idle */
    thread_cache_init();                     /* records for the threads made from idle */
    callout_init_cpu();
    legacy_pic_mask_all();
    apic_init();
    unsigned runs;
    uint32_t count = apic_timer_calibrate(&runs);
    printk("timer: calibrated %u counts per %u ms against the PIT; T = %u ms (%u measurements)\n",
           count, TICK_MS, TICK_MS, runs);
    /* The epoch, read once here, on the boot CPU with interrupts
     * masked and the other CPUs not yet started, just before the
     * tick count's zero: CLOCK_REALTIME is it plus the ticks
     * (time/INVARIANTS.md, "Wall clock"). */
    boot_epoch = rtc_read_epoch();
    printk("rtc: epoch %lu s\n", boot_epoch);
    random_init();                           /* getrandom's key, from RDSEED, before any user program */
    apic_timer_start(count);
    printk("timer: x2APIC id %u, periodic, vector %u, count %u\n",
           apic_id(), VECTOR_TIMER, count);

    boot_cpu_unmasked = true;                /* the last masked instruction of the bring-up: from
                                                here an adaptive lock touched masked panics
                                                (concurrency/lockorder.h) */
    intr_set(true);
    /* What is on PCI bus 0, read once here on the boot CPU, before
     * the other CPUs start and before any thread is made that could
     * read the table; nothing is driven (devices/pci/INVARIANTS.md).
     * Its BAR probes slow the APs' start-up under QEMU, which
     * smp_start waits out (each CPU's own answer, not a fixed time). */
    pci_scan();
    smp_start();
    thread_reaper_start();
    thread_create("vmtest", kthread_vmtest, NULL, 1);

    static const char *const names[] = { "A", "B", "C", "D", "E", "F" };
    /* Busy threads below the sleepers, so a sleeper's wake is not
     * queued behind a timeslice and its lateness measures the callout
     * path alone. Priority 0 is the interrupt threads' (time/callout.c). */
    _Static_assert(sizeof names / sizeof names[0] == RQX_BUSY, "the requeue exercise counts the busy threads");
    _Static_assert(RQX_BASE == 2, "the busy threads are at the yielders' level");
    for (unsigned i = 0; i < sizeof names / sizeof names[0]; i++)
        thread_create(names[i], kthread_busy, (void *)names[i], 2);
    thread_create("sleeper", kthread_sleeper, NULL, 1);
    thread_create("burst", kthread_burst, NULL, 1);
    if (inversion_wanted)
        thread_create("inversion", kthread_inversion, NULL, 1);
    if (stale_wanted)
        thread_create_pinned("stale", kthread_stale, NULL, 1);
    if (wakepass_wanted)
        thread_create_pinned("wakepass", kthread_wakepass, NULL, 1);
    if (lendback_wanted)
        thread_create("lendback", kthread_lendback, NULL, 1);
    if (storm_wanted)
        thread_create_pinned("storm", kthread_storm, NULL, 1);
    if (rqx_wanted)
        thread_create("rqx", kthread_rqx, NULL, 1);
    thread_create("spawner", kthread_spawner, NULL, 1);
    uint64_t target = smp_online() > 1 ? 2 % smp_online() : 0;
    thread_create_on("remote", kthread_remote, (void *)target, 1, ccb_at(target));

    sched_idle_loop();
}
