/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted side of the emitted hal/trap.c (hal/trap.lean names
 * each by the text of its call): the handler table, which
 * intr_register writes at bring-up and intr_dispatch reads, and the
 * page fault's vector. hal/trap_glue.c defines them. */
#pragma once
#include "arch/x86_64/hal/trap.h"

#define VECTOR_PF 14

extern intr_handler_fn intr_handlers[NVECTORS];
