/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Trusted primitives for runqueue3.c: the model's `Expr.cpu`, and the
 * `prim`s of the inlined core lock (preempt_disable, preempt_enable,
 * pause), which the lock calls carry. */
#pragma once
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "concurrency/corelock_prims.h"
