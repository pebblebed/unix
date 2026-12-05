/* Copyright 2026 Pebblebed Management Company, LLC. */
/* 16550 UART on COM1. Trusted; axiom in arch/x86_64/INVARIANTS.md
 * ("hal/serial.c"). Output is polled, from boot onward. Input is
 * the first device interrupt (root INVARIANTS.md, "Interrupts are
 * threads"): the UART's receive interrupt reaches the boot CPU
 * through the I/O APIC on VECTOR_SERIAL, whose stub does one thing,
 * handoff_post to the serial interrupt thread (time/handoff.c, the
 * proved stub-to-thread handoff), then acknowledges; it reads no
 * register of the device. The thread, pinned to that CPU as the
 * handoff requires, drains the receive FIFO into the terminal
 * (devices/tty/tty.c) and blocks on the handoff flag. The UART holds
 * its line while data waits, so a byte that arrives during the
 * drain is taken by the same drain or raises the line again after
 * it, and the handoff's theorem says the post is never lost. */
#include <stddef.h>
#include "arch/x86_64/hal/serial.h"
#include "arch/x86_64/hal/portio_prims.h"
#include "arch/x86_64/hal/cpu_prims.h"
#include "arch/x86_64/hal/apic.h"
#include "arch/x86_64/hal/ioapic.h"
#include "arch/x86_64/hal/trap.h"
#include "concurrency/corelock_prims.h"
#include "scheduler/sched.h"
#include "scheduler/ccb.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "time/handoff.h"
#include "devices/console/console.h"
#include "lib/panic.h"

#define COM1 0x3F8
#define COM1_IRQ 4
#define REG_DATA  0
#define REG_IER   1
#define REG_DLL   0
#define REG_DLM   1
#define REG_FCR   2
#define REG_LCR   3
#define REG_MCR   4
#define REG_LSR   5

#define LCR_DLAB  0x80
#define LCR_8N1   0x03
#define FCR_ENABLE_CLEAR_14 0xC7
#define MCR_DTR_RTS_OUT2 0x0B
#define LSR_DR    0x01
#define LSR_THRE  0x20
#define IER_RDA   0x01

void serial_init(void)
{
    outb(COM1 + REG_IER, 0x00);          /* no interrupts until serial_rx_init */
    outb(COM1 + REG_LCR, LCR_DLAB);
    outb(COM1 + REG_DLL, 0x01);          /* 115200 baud */
    outb(COM1 + REG_DLM, 0x00);
    outb(COM1 + REG_LCR, LCR_8N1);
    outb(COM1 + REG_FCR, FCR_ENABLE_CLEAR_14);
    outb(COM1 + REG_MCR, MCR_DTR_RTS_OUT2);
}

void serial_putc(char c)
{
    if (c == '\n')
        serial_putc('\r');
    while ((inb(COM1 + REG_LSR) & LSR_THRE) == 0)
        pause();
    outb(COM1 + REG_DATA, (uint8_t)c);
}

/* --- The receive side ----------------------------------------------- */

static uint64_t serial_pending;              /* the handoff flag */
static struct thread *serial_thread;
static void (*serial_deliver)(uint8_t c);

/* The stub: post to the thread, acknowledge. Nothing else. */
static void serial_stub(struct trap_frame *f)
{
    (void)f;
    if (serial_thread != THREAD_NONE)
        handoff_post(&serial_pending, serial_thread);
    apic_eoi();
}

/* The thread's work: every byte the FIFO holds, to the terminal. */
static void serial_drain(void *arg)
{
    (void)arg;
    while (inb(COM1 + REG_LSR) & LSR_DR)
        serial_deliver(inb(COM1 + REG_DATA));
}

static void serial_thread_main(void *arg)
{
    (void)arg;
    handoff_loop(&serial_pending, serial_drain, NULL);
}

void serial_rx_init(void (*deliver)(uint8_t c))
{
    serial_deliver = deliver;
    intr_register(VECTOR_SERIAL, serial_stub);
    /* The thread pinned to this CPU and the line routed to this CPU,
     * with no preemption between: the handoff's condition, as the
     * network device's thread is made (PEB-1167). */
    preempt_disable();
    serial_thread = thread_create_pinned("serial", serial_thread_main, NULL, SERIAL_PRIO);
    uint64_t cpu = cpu_id();
    ioapic_route(COM1_IRQ, VECTOR_SERIAL, (uint32_t)this_ccb()->apic_id);
    preempt_enable();
    outb(COM1 + REG_IER, IER_RDA);        /* data pending now raises the line at once */
    printk("serial: receive on irq %u, vector %u, cpu %lu, thread %lu\n", COM1_IRQ, VECTOR_SERIAL, cpu,
           thread_tid(serial_thread));
}
