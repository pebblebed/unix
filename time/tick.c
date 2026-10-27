/* Tick: the arch-independent half of the timer interrupt. Per CPU
 * once there is more than one CPU. */
#include "time/tick.h"

static volatile uint64_t ticks;

void tick_stub(void)
{
    ticks++;
}

uint64_t ticks_read(void)
{
    return ticks;
}
