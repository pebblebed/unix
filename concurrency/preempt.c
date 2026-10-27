/* Preemption count. One global until the CPU control block exists;
 * see corelock_prims.h. Trusted. */
unsigned preempt_count;
