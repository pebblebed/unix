/* Copyright 2026 Pebblebed Management Company, LLC. */
#pragma once
#include <stdint.h>

/* Bring up every other CPU: copy the trampoline, broadcast INIT and
 * start-up IPIs, wait the claim window, then wait for each claimed
 * CPU's own answer; panics naming a CPU that claimed and never
 * answered. Boot CPU, with its timer running and interrupts unmasked
 * (the sequence's delays are in its own ticks), holding no lock. */
void smp_start(void);

/* The CPUs online: 1 until smp_start publishes the count, once, when
 * every index below it has answered; constant from then on. */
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
