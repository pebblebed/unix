/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Trusted primitives for tick.c (generated from tick.lean): the
 * scheduler's tick entry (scheduler/sched.c) and the callouts' stub
 * (time/callout_glue.c), each a `prim` in the model, which changes no
 * modelled word. Both are called masked, from the arch timer stub. */
#pragma once
#include "scheduler/sched.h"

/* The tick stub's half of the callouts: hand off to the timer thread
 * if a callout is due (time/callout_glue.c). */
void callout_tick_stub(void);
