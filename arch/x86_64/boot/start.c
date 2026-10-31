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
#include "arch/x86_64/hal/serial.h"
#include "arch/x86_64/hal/vga.h"
#include "arch/x86_64/hal/intr.h"
#include "arch/x86_64/hal/trap.h"
#include "arch/x86_64/hal/cpu_prims.h"
#include "arch/x86_64/hal/apic.h"
#include "devices/console/console.h"
#include "lib/string.h"
#include "time/tick.h"
#include "scheduler/sched.h"
#include "scheduler/ccb.h"
#include "arch/x86_64/hal/smp.h"
#include "threads/thread_prims.h"
#include "time/callout.h"
#include "concurrency/adaptive.h"
#include "concurrency/turnstile.h"
#include "lib/panic.h"

void start_kernel(uint32_t magic, uint32_t info_phys);

/* The adaptive lock, exercised: every busy thread takes it each round
 * and holds it long enough to be preempted while holding, so waiters
 * see the holder off CPU and block on the turnstile, and the release
 * wakes them. The inside flag catches two holders. */
static struct adaptive demo_lock = ADAPTIVE_INIT;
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

/* A kernel thread that never yields: it runs until the tick preempts
 * it, so two of them at one priority alternate by timeslice. */
static void kthread_busy(void *arg)
{
    const char *name = arg;
    for (uint64_t round = 1;; round++) {
        demo_lock_round();
        for (volatile uint64_t spin = 0; spin < 7000000; spin++)
            ;
        printk("kthread %s: round %lu, tick %lu, lock %lu/%lu, cpu %lu\n",
               name, round, ticks_read(), demo_count, turnstile_blocks, cpu_id());
    }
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
        printk("sleeper: round %lu, asked %u ticks, slept %lu on cpu %lu, woke on cpu %lu\n",
               round, SLEEP_TICKS, t1 - t0, cpu, cpu_id());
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

/* Self-tests requested on the command line, e.g. "selftest=div0". */
static void selftest(const char *cmdline)
{
    const char *p = strstr(cmdline, "selftest=");
    if (!p)
        return;
    p += sizeof "selftest=" - 1;
    if (strncmp(p, "div0", 4) == 0) {
        /* Both operands volatile: with a constant dividend clang
         * rewrites 1 / x as a compare-and-select and emits no idiv. */
        volatile int one = 1, zero = 0;
        printk("selftest: dividing by zero\n");
        printk("selftest: %d\n", one / zero);   /* #DE */
        printk("selftest: FAILED, divide returned\n");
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
    console_register(serial_putc);
    console_register(vga_putc);

    printk("Hello from Pebblebed UNIX\n");
    if (magic != MULTIBOOT_BOOTLOADER_MAGIC)
        printk("warning: multiboot magic %x, expected %x\n",
               magic, MULTIBOOT_BOOTLOADER_MAGIC);

    const char *cmdline = boot_cmdline(magic, info_phys);
    printk("cmdline: \"%s\"\n", cmdline);
    selftest(cmdline);

    sched_init();
    callout_init_cpu();
    legacy_pic_mask_all();
    apic_init();
    uint32_t count = apic_timer_calibrate();
    printk("timer: calibrated %u counts per %u ms against the PIT; T = %u ms\n",
           count, TICK_MS, TICK_MS);
    apic_timer_start(count);
    printk("timer: x2APIC id %u, periodic, vector %u, count %u\n",
           apic_id(), VECTOR_TIMER, count);

    intr_set(true);
    smp_start();

    static const char *const names[] = { "A", "B", "C", "D", "E", "F" };
    /* Busy threads below the sleepers, so a sleeper's wake is not
     * queued behind a timeslice and its lateness measures the callout
     * path alone. Priority 0 is the interrupt threads' (time/callout.c). */
    for (unsigned i = 0; i < sizeof names / sizeof names[0]; i++)
        thread_create(names[i], kthread_busy, (void *)names[i], 2);
    thread_create("sleeper", kthread_sleeper, NULL, 1);
    uint64_t target = smp_online() > 1 ? 2 % smp_online() : 0;
    thread_create_on("remote", kthread_remote, (void *)target, 1, ccb_at(target));

    sched_idle_loop();
}
