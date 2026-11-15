-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Chain
import concurrency.corelock

/-!
# vm/kva_region.lean

The kernel virtual area's region allocator (vm/INVARIANTS.md, "Region
allocator"; vm/kva_region.h): runs of pages of the area handed out
and taken back by address, from a list of free extents in address
order under a core lock. Written in `model/Lang.lean`; this module
is the program; vm/kva_region_list.lean the lists and intervals,
vm/kva_region_inv.lean the invariant and the sections as sequential
runs, vm/kva_region_step.lean the step theorem and the theorems,
vm/kva_region_pool.lean the pool never found empty,
vm/kva_region_tso.lean the same under x86-TSO and
vm/kva_region_gen.lean the printer of `kva_region.c`.

The structure. An extent record `e` (1 to KVA_EXTENTS; 0 is no
record, EXTENT_NONE) has three words: `base[e]`, an address,
`np[e]`, a count of pages, and `next[e]`. The free extents are the
chain from `head` through `next`, lowest address first; the unused
records are the chain from `pool`. `nfree` counts the free pages for
the boot harness. All of it is under the core lock
`(lk_next, lk_owner)`, the ticket lock of concurrency/corelock.lean
inlined by `call` (class kvaregion, concurrency/LOCKORDER).

    kva_alloc(npages)        first fit by address: the lowest extent
                             of at least npages pages gives its low
                             end; an extent used up is unlinked and
                             its record returned to the pool. 0 when
                             none fits.
    kva_free(va, npages)     find the neighbours by address; merge
                             with the one below, the one above, both
                             (the upper record returns to the pool)
                             or neither (a record from the pool).
    kva_region_donate(e)     give the pool a record (boot).

The bad paths are primitives that do not return in the C
(vm/kva_region_prims.h) and are no-ops in the model. Four of the five
are proved dead in the test below (`bad_dead`: a zero-page request,
a run that is not a run of the area, a run that meets a free extent
below or above). The fifth, a free that needs a record when the
pool is empty, is live in this test's runs at large: with more CPUs
than records, or with the area freed before the records are
donated. The model lets it fall through with the run dropped, in
neither the list nor anyone's hands, which no theorem here counts as
free; the C stops there, and every state the C reaches is one the
model reaches. It is dead on the runs with at most KVA_EXTENTS CPUs
in the boot's order (vm/kva_region_pool.lean, `pool_never_empty`),
which are the kernel's by the callers' count (vm/kva_region.h).

The test program. CPU 0 is the boot CPU: it alone donates records,
1 to KVA_EXTENTS in order, at most once each (`dn` counts them), and
the first time it takes the other arm it holds the whole area
[KVA_BASE, KVA_BASE + KVA_SIZE) as a run and frees it, which is what
kva_region_init does (vm/kva_region_table.c, trusted), so the
theorems are of states reached from `init n`, zeroed memory. Every
CPU, forever: allocate a run of a chosen size (1 to KVA_PAGES + 1
pages, so a request that cannot fit is tried) and, if it got one,
free exactly that run. A CPU holds at most one run at a time; with n
CPUs the list reaches every shape of up to n + 1 extents.

A `call`'s text names the function whose body is the inlined
statement (model/Lang.lean).

Assumptions beyond the model. Addresses and counts are natural
numbers; the C's are 64-bit. The area ends below 2^64
(arch/x86_64/boot/layout.h), every address the program computes is
at most its end (`RunOK` of each extent and each held run,
vm/kva_region_list.lean), and the subtractions the lists depend on
are of a smaller from a larger (the fit's `en - npages` under
`npages <= en`; the argument check's `va - KVA_BASE` and
`KVA_SIZE - len` after its first test has passed), so nothing wraps
there. The count's `fp - npages` is a natural-number subtraction in
the model and the C's wraps; no theorem reads the count. The
semantics is sequentially consistent; the x86-TSO form is
vm/kva_region_tso.lean. One thread per CPU, as for the core lock.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.KvaRegion
open Model

/-! ## Constants and the program -/

/-- No record (vm/kva_region_prims.h, EXTENT_NONE). -/
def cNONE : Expr := .sym "EXTENT_NONE" 0
/-- The base page's size in bytes (arch/x86_64/hal/page.h). -/
def cPAGE : Expr := .sym "PAGE_SIZE" 4096
/-- The area (arch/x86_64/boot/layout.h): its base, its size in bytes
and in pages. -/
def cBASE : Expr := .sym "KVA_BASE" 0xffff808000000000
def cSIZE : Expr := .sym "KVA_SIZE" 0x8000000000
def cPAGES : Expr := .sym "KVA_PAGES" 0x8000000
/-- The size of the record pool (vm/kva_region.h). -/
def cEXT : Expr := .sym "KVA_EXTENTS" 2098

def lkNext : Ref := Ref.scalar "lk_next"
def lkOwner : Ref := Ref.scalar "lk_owner"
def headR : Ref := Ref.scalar "head"
def poolR : Ref := Ref.scalar "pool"
def nfreeR : Ref := Ref.scalar "nfree"
def nextOf (e : Expr) : Ref := Ref.at "next" e
def baseOf (e : Expr) : Ref := Ref.at "base" e
def npOf (e : Expr) : Ref := Ref.at "np" e

def acquire : Stmt := Concurrency.CoreLock.acquire lkNext lkOwner "tk" "sv"
def release : Stmt := Concurrency.CoreLock.release lkOwner

/-- A sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [a] => a
  | a :: rest => .seq a (seqs rest)

/-- The section of `kva_alloc`: walk to the first extent of at least
`npages` pages (`hit`, with `prev` the extent before it), take its
low end, and shrink it or unlink it. -/
def allocCrit : Stmt := seqs
  [ .assign "va" (.lit 0),
    .assign "prev" cNONE,
    .assign "hit" cNONE,
    .load "e" headR,
    .«while» (.ne (.var "e") cNONE) (seqs
      [ .load "en" (npOf (.var "e")),
        .ite (.lt (.var "en") (.var "npages"))
          (seqs [ .assign "prev" (.var "e"), .load "e" (nextOf (.var "e")) ])
          (seqs [ .assign "hit" (.var "e"), .assign "e" cNONE ]) ]),
    .ite (.ne (.var "hit") cNONE) (seqs
      [ .load "va" (baseOf (.var "hit")),
        .ite (.eq (.var "en") (.var "npages"))
          (seqs
            [ .load "nx" (nextOf (.var "hit")),
              .ite (.eq (.var "prev") cNONE)
                (.store headR (.var "nx"))
                (.store (nextOf (.var "prev")) (.var "nx")),
              .load "pf" poolR,
              .store (nextOf (.var "hit")) (.var "pf"),
              .store poolR (.var "hit") ])
          (seqs
            [ .store (baseOf (.var "hit")) (.add (.var "va") (.mul (.var "npages") cPAGE)),
              .store (npOf (.var "hit")) (.sub (.var "en") (.var "npages")) ]),
        .load "fp" nfreeR,
        .store nfreeR (.sub (.var "fp") (.var "npages")) ])
      .skip ]

/-- `kva_alloc(npages)`; the run is `va`, 0 when none fits. -/
def alloc : Stmt := seqs
  [ .ite (.eq (.var "npages") (.lit 0)) (.prim "kva_alloc_bad") .skip,
    .call "corelock_acquire(&kva_region_lock)" acquire,
    allocCrit,
    .call "corelock_release(&kva_region_lock)" release ]

/-- The section of `kva_free`: walk to the neighbours by address
(`prev` the last extent below `va`, `nx` the first at or above it),
check that the run meets neither, and merge. -/
def freeCrit : Stmt := seqs
  [ .assign "prev" cNONE,
    .assign "nx" cNONE,
    .load "e" headR,
    .«while» (.ne (.var "e") cNONE) (seqs
      [ .load "eb" (baseOf (.var "e")),
        .ite (.lt (.var "eb") (.var "va"))
          (seqs [ .assign "prev" (.var "e"), .load "e" (nextOf (.var "e")) ])
          (seqs [ .assign "nx" (.var "e"), .assign "e" cNONE ]) ]),
    .assign "pe" (.lit 0),
    .ite (.ne (.var "prev") cNONE) (seqs
      [ .load "pb" (baseOf (.var "prev")),
        .load "pn" (npOf (.var "prev")),
        .assign "pe" (.add (.var "pb") (.mul (.var "pn") cPAGE)),
        .ite (.lt (.var "va") (.var "pe")) (.prim "kva_free_bad_below") .skip ])
      .skip,
    .assign "nb" (.lit 0),
    .ite (.ne (.var "nx") cNONE) (seqs
      [ .load "nb" (baseOf (.var "nx")),
        .ite (.lt (.var "nb") (.var "end")) (.prim "kva_free_bad_above") .skip ])
      .skip,
    .ite (.and (.ne (.var "prev") cNONE) (.eq (.var "pe") (.var "va")))
      (.ite (.and (.ne (.var "nx") cNONE) (.eq (.var "nb") (.var "end")))
        (seqs
          [ .load "nn" (npOf (.var "nx")),
            .load "nxn" (nextOf (.var "nx")),
            .store (npOf (.var "prev")) (.add (.add (.var "pn") (.var "npages")) (.var "nn")),
            .store (nextOf (.var "prev")) (.var "nxn"),
            .load "pf" poolR,
            .store (nextOf (.var "nx")) (.var "pf"),
            .store poolR (.var "nx") ])
        (.store (npOf (.var "prev")) (.add (.var "pn") (.var "npages"))))
      (.ite (.and (.ne (.var "nx") cNONE) (.eq (.var "nb") (.var "end")))
        (seqs
          [ .load "nn" (npOf (.var "nx")),
            .store (baseOf (.var "nx")) (.var "va"),
            .store (npOf (.var "nx")) (.add (.var "nn") (.var "npages")) ])
        (seqs
          [ .load "e" poolR,
            .ite (.eq (.var "e") cNONE)
              (.prim "kva_region_bad_pool")
              (seqs
                [ .load "pf" (nextOf (.var "e")),
                  .store poolR (.var "pf"),
                  .store (baseOf (.var "e")) (.var "va"),
                  .store (npOf (.var "e")) (.var "npages"),
                  .store (nextOf (.var "e")) (.var "nx"),
                  .ite (.eq (.var "prev") cNONE)
                    (.store headR (.var "e"))
                    (.store (nextOf (.var "prev")) (.var "e")) ]) ])),
    .load "fp" nfreeR,
    .store nfreeR (.add (.var "fp") (.var "npages")) ]

/-- `kva_free(va, npages)`. -/
def free : Stmt := seqs
  [ .ite (.or (.eq (.var "npages") (.lit 0))
         (.or (.lt cPAGES (.var "npages"))
         (.or (.lt (.var "va") cBASE)
              (.ne (.mod (.var "va") cPAGE) (.lit 0)))))
      (.prim "kva_free_bad_run") .skip,
    .assign "len" (.mul (.var "npages") cPAGE),
    .assign "off" (.sub (.var "va") cBASE),
    .assign "room" (.sub cSIZE (.var "len")),
    .ite (.lt (.var "room") (.var "off")) (.prim "kva_free_bad_run") .skip,
    .assign "end" (.add (.var "va") (.var "len")),
    .call "corelock_acquire(&kva_region_lock)" acquire,
    freeCrit,
    .call "corelock_release(&kva_region_lock)" release ]

/-- `kva_region_donate(e)`: record `e` joins the pool. -/
def donate : Stmt := seqs
  [ .call "corelock_acquire(&kva_region_lock)" acquire,
    .load "pf" poolR,
    .store (nextOf (.var "e")) (.var "pf"),
    .store poolR (.var "e"),
    .call "corelock_release(&kva_region_lock)" release ]

/-- What every CPU in the proof runs, forever. -/
def test : Stmt :=
  .«while» .tt (seqs
    [ .choose "op" (.lit 2),
      .ite (.eq (.var "op") (.lit 0))
        -- the boot CPU gives the pool its next record
        (.ite (.and (.eq .cpu (.lit 0)) (.lt (.var "dn") cEXT))
          (seqs
            [ .assign "e" (.add (.var "dn") (.lit 1)),
              donate,
              .assign "dn" (.add (.var "dn") (.lit 1)) ])
          .skip)
        (seqs
          [ .ite (.and (.eq .cpu (.lit 0)) (.eq (.var "bt") (.lit 0)))
              -- the boot CPU's first run is the whole area
              (seqs
                [ .assign "va" cBASE,
                  .assign "npages" cPAGES,
                  .assign "bt" (.lit 1) ])
              (seqs
                [ .choose "npages" (.add cPAGES (.lit 1)),
                  .assign "npages" (.add (.var "npages") (.lit 1)),
                  alloc ]),
            .ite (.ne (.var "va") (.lit 0))
              (seqs [ .label "held", free ])
              .skip ]) ])

def prog : List Instr := compile test 0

set_option maxRecDepth 8000 in
/-- The flat form, so pcs can be named. Donate's section is 12 to 15,
alloc's 37 to 67, free's 88 to 148, each through its release. -/
theorem prog_eq : prog =
    [
      .br .tt 152,   -- 0
      .choose "op" (.lit 2),   -- 1
      .br (.eq (.var "op") (.lit 0)) 20,   -- 2
      .br (.and (.eq .cpu (.lit 0)) (.lt (.var "dn") (.sym "KVA_EXTENTS" 2098))) 19,   -- 3
      .assign "e" (.add (.var "dn") (.lit 1)),   -- 4
      .prim "preempt_disable",   -- 5
      .fetchAdd "tk" (Ref.scalar "lk_next") (.lit 1),   -- 6
      .load "sv" (Ref.scalar "lk_owner"),   -- 7
      .br (.ne (.var "sv") (.var "tk")) 12,   -- 8
      .prim "pause",   -- 9
      .load "sv" (Ref.scalar "lk_owner"),   -- 10
      .jmp 8,   -- 11
      .load "pf" (Ref.scalar "pool"),   -- 12
      .store (Ref.at "next" (.var "e")) (.var "pf"),   -- 13
      .store (Ref.scalar "pool") (.var "e"),   -- 14
      .fetchAdd "_" (Ref.scalar "lk_owner") (.lit 1),   -- 15
      .prim "preempt_enable",   -- 16
      .assign "dn" (.add (.var "dn") (.lit 1)),   -- 17
      .jmp 19,   -- 18
      .jmp 151,   -- 19
      .br (.and (.eq .cpu (.lit 0)) (.eq (.var "bt") (.lit 0))) 25,   -- 20
      .assign "va" (.sym "KVA_BASE" 18446603885977010176),   -- 21
      .assign "npages" (.sym "KVA_PAGES" 134217728),   -- 22
      .assign "bt" (.lit 1),   -- 23
      .jmp 69,   -- 24
      .choose "npages" (.add (.sym "KVA_PAGES" 134217728) (.lit 1)),   -- 25
      .assign "npages" (.add (.var "npages") (.lit 1)),   -- 26
      .br (.eq (.var "npages") (.lit 0)) 30,   -- 27
      .prim "kva_alloc_bad",   -- 28
      .jmp 30,   -- 29
      .prim "preempt_disable",   -- 30
      .fetchAdd "tk" (Ref.scalar "lk_next") (.lit 1),   -- 31
      .load "sv" (Ref.scalar "lk_owner"),   -- 32
      .br (.ne (.var "sv") (.var "tk")) 37,   -- 33
      .prim "pause",   -- 34
      .load "sv" (Ref.scalar "lk_owner"),   -- 35
      .jmp 33,   -- 36
      .assign "va" (.lit 0),   -- 37
      .assign "prev" (.sym "EXTENT_NONE" 0),   -- 38
      .assign "hit" (.sym "EXTENT_NONE" 0),   -- 39
      .load "e" (Ref.scalar "head"),   -- 40
      .br (.ne (.var "e") (.sym "EXTENT_NONE" 0)) 50,   -- 41
      .load "en" (Ref.at "np" (.var "e")),   -- 42
      .br (.lt (.var "en") (.var "npages")) 47,   -- 43
      .assign "prev" (.var "e"),   -- 44
      .load "e" (Ref.at "next" (.var "e")),   -- 45
      .jmp 49,   -- 46
      .assign "hit" (.var "e"),   -- 47
      .assign "e" (.sym "EXTENT_NONE" 0),   -- 48
      .jmp 41,   -- 49
      .br (.ne (.var "hit") (.sym "EXTENT_NONE" 0)) 67,   -- 50
      .load "va" (Ref.at "base" (.var "hit")),   -- 51
      .br (.eq (.var "en") (.var "npages")) 62,   -- 52
      .load "nx" (Ref.at "next" (.var "hit")),   -- 53
      .br (.eq (.var "prev") (.sym "EXTENT_NONE" 0)) 57,   -- 54
      .store (Ref.scalar "head") (.var "nx"),   -- 55
      .jmp 58,   -- 56
      .store (Ref.at "next" (.var "prev")) (.var "nx"),   -- 57
      .load "pf" (Ref.scalar "pool"),   -- 58
      .store (Ref.at "next" (.var "hit")) (.var "pf"),   -- 59
      .store (Ref.scalar "pool") (.var "hit"),   -- 60
      .jmp 64,   -- 61
      .store (Ref.at "base" (.var "hit")) (.add (.var "va") (.mul (.var "npages") (.sym "PAGE_SIZE" 4096))),   -- 62
      .store (Ref.at "np" (.var "hit")) (.sub (.var "en") (.var "npages")),   -- 63
      .load "fp" (Ref.scalar "nfree"),   -- 64
      .store (Ref.scalar "nfree") (.sub (.var "fp") (.var "npages")),   -- 65
      .jmp 67,   -- 66
      .fetchAdd "_" (Ref.scalar "lk_owner") (.lit 1),   -- 67
      .prim "preempt_enable",   -- 68
      .br (.ne (.var "va") (.lit 0)) 151,   -- 69
      .label "held",   -- 70
      .br (.or (.eq (.var "npages") (.lit 0)) (.or (.lt (.sym "KVA_PAGES" 134217728) (.var "npages")) (.or (.lt (.var "va") (.sym "KVA_BASE" 18446603885977010176)) (.ne (.mod (.var "va") (.sym "PAGE_SIZE" 4096)) (.lit 0))))) 74,   -- 71
      .prim "kva_free_bad_run",   -- 72
      .jmp 74,   -- 73
      .assign "len" (.mul (.var "npages") (.sym "PAGE_SIZE" 4096)),   -- 74
      .assign "off" (.sub (.var "va") (.sym "KVA_BASE" 18446603885977010176)),   -- 75
      .assign "room" (.sub (.sym "KVA_SIZE" 549755813888) (.var "len")),   -- 76
      .br (.lt (.var "room") (.var "off")) 80,   -- 77
      .prim "kva_free_bad_run",   -- 78
      .jmp 80,   -- 79
      .assign "end" (.add (.var "va") (.var "len")),   -- 80
      .prim "preempt_disable",   -- 81
      .fetchAdd "tk" (Ref.scalar "lk_next") (.lit 1),   -- 82
      .load "sv" (Ref.scalar "lk_owner"),   -- 83
      .br (.ne (.var "sv") (.var "tk")) 88,   -- 84
      .prim "pause",   -- 85
      .load "sv" (Ref.scalar "lk_owner"),   -- 86
      .jmp 84,   -- 87
      .assign "prev" (.sym "EXTENT_NONE" 0),   -- 88
      .assign "nx" (.sym "EXTENT_NONE" 0),   -- 89
      .load "e" (Ref.scalar "head"),   -- 90
      .br (.ne (.var "e") (.sym "EXTENT_NONE" 0)) 100,   -- 91
      .load "eb" (Ref.at "base" (.var "e")),   -- 92
      .br (.lt (.var "eb") (.var "va")) 97,   -- 93
      .assign "prev" (.var "e"),   -- 94
      .load "e" (Ref.at "next" (.var "e")),   -- 95
      .jmp 99,   -- 96
      .assign "nx" (.var "e"),   -- 97
      .assign "e" (.sym "EXTENT_NONE" 0),   -- 98
      .jmp 91,   -- 99
      .assign "pe" (.lit 0),   -- 100
      .br (.ne (.var "prev") (.sym "EXTENT_NONE" 0)) 109,   -- 101
      .load "pb" (Ref.at "base" (.var "prev")),   -- 102
      .load "pn" (Ref.at "np" (.var "prev")),   -- 103
      .assign "pe" (.add (.var "pb") (.mul (.var "pn") (.sym "PAGE_SIZE" 4096))),   -- 104
      .br (.lt (.var "va") (.var "pe")) 108,   -- 105
      .prim "kva_free_bad_below",   -- 106
      .jmp 108,   -- 107
      .jmp 109,   -- 108
      .assign "nb" (.lit 0),   -- 109
      .br (.ne (.var "nx") (.sym "EXTENT_NONE" 0)) 116,   -- 110
      .load "nb" (Ref.at "base" (.var "nx")),   -- 111
      .br (.lt (.var "nb") (.var "end")) 115,   -- 112
      .prim "kva_free_bad_above",   -- 113
      .jmp 115,   -- 114
      .jmp 116,   -- 115
      .br (.and (.ne (.var "prev") (.sym "EXTENT_NONE" 0)) (.eq (.var "pe") (.var "va"))) 128,   -- 116
      .br (.and (.ne (.var "nx") (.sym "EXTENT_NONE" 0)) (.eq (.var "nb") (.var "end"))) 126,   -- 117
      .load "nn" (Ref.at "np" (.var "nx")),   -- 118
      .load "nxn" (Ref.at "next" (.var "nx")),   -- 119
      .store (Ref.at "np" (.var "prev")) (.add (.add (.var "pn") (.var "npages")) (.var "nn")),   -- 120
      .store (Ref.at "next" (.var "prev")) (.var "nxn"),   -- 121
      .load "pf" (Ref.scalar "pool"),   -- 122
      .store (Ref.at "next" (.var "nx")) (.var "pf"),   -- 123
      .store (Ref.scalar "pool") (.var "nx"),   -- 124
      .jmp 127,   -- 125
      .store (Ref.at "np" (.var "prev")) (.add (.var "pn") (.var "npages")),   -- 126
      .jmp 146,   -- 127
      .br (.and (.ne (.var "nx") (.sym "EXTENT_NONE" 0)) (.eq (.var "nb") (.var "end"))) 133,   -- 128
      .load "nn" (Ref.at "np" (.var "nx")),   -- 129
      .store (Ref.at "base" (.var "nx")) (.var "va"),   -- 130
      .store (Ref.at "np" (.var "nx")) (.add (.var "nn") (.var "npages")),   -- 131
      .jmp 146,   -- 132
      .load "e" (Ref.scalar "pool"),   -- 133
      .br (.eq (.var "e") (.sym "EXTENT_NONE" 0)) 137,   -- 134
      .prim "kva_region_bad_pool",   -- 135
      .jmp 146,   -- 136
      .load "pf" (Ref.at "next" (.var "e")),   -- 137
      .store (Ref.scalar "pool") (.var "pf"),   -- 138
      .store (Ref.at "base" (.var "e")) (.var "va"),   -- 139
      .store (Ref.at "np" (.var "e")) (.var "npages"),   -- 140
      .store (Ref.at "next" (.var "e")) (.var "nx"),   -- 141
      .br (.eq (.var "prev") (.sym "EXTENT_NONE" 0)) 145,   -- 142
      .store (Ref.scalar "head") (.var "e"),   -- 143
      .jmp 146,   -- 144
      .store (Ref.at "next" (.var "prev")) (.var "e"),   -- 145
      .load "fp" (Ref.scalar "nfree"),   -- 146
      .store (Ref.scalar "nfree") (.add (.var "fp") (.var "npages")),   -- 147
      .fetchAdd "_" (Ref.scalar "lk_owner") (.lit 1),   -- 148
      .prim "preempt_enable",   -- 149
      .jmp 151,   -- 150
      .jmp 0   -- 151
    ] := by
  decide

end VM.KvaRegion
