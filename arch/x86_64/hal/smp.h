/* Copyright 2026 Pebblebed Management Company, LLC. */
#pragma once
#include <stdint.h>

/* Bring up every other CPU: copy the trampoline, broadcast INIT and
 * start-up IPIs, wait for arrivals. Boot CPU, with its timer running
 * and interrupts unmasked (the waits are in ticks). */
void smp_start(void);

/* CPUs that have reached ap_start (plus the boot CPU). */
uint64_t smp_online(void);

/* Per-CPU setup every CPU does before it schedules: per-CPU base,
 * descriptor tables, local APIC. */
void cpu_init_percpu(uint64_t idx);

/* Interrupt CPU cpu on the reschedule vector; its stub sets
 * need-resched. From a stub or with preemption disabled. */
struct ccb;
void smp_send_resched(struct ccb *cpu);

/* Interrupt CPU cpu on the cross-call vector; its stub drains the
 * mailbox (concurrency/xcall.c). After the push, from any context. */
void smp_send_xcall(struct ccb *cpu);

/* Stop every other CPU for good (panic): fire and forget, nothing is
 * waited for. Safe before the other CPUs exist. */
void smp_stop_others(void);
