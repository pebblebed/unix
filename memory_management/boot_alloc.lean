-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem

/-!
# memory_management/boot_alloc.lean

The boot allocator (memory_management/INVARIANTS.md, "Boot
population"; boot_alloc.h): the usable regions of the boot loader's
memory map, a bump allocator over the region the kernel image ends
in for the few allocations made before the frame allocator exists,
and the hand-over of every other usable page to the frame allocator.
Written in `model/Lang.lean`; this module is the program,
boot_alloc_inv.lean the invariant and the theorems, boot_alloc_gen.lean
the printer of `boot_alloc.c`. Reading the multiboot structures and
the storage are boot_map.c, trusted.

One CPU. All of this runs on the boot CPU before smp_start, with no
lock; the theorems are of `Reach prog (init 1)`.

The words. `rs[i]`, `re[i]` for `i < nreg`: the usable regions,
`[rs, re)` in physical addresses. `ms`, `me`: the boot loader's first
module, page-aligned, none when `me ≤ ms`. `bnext`, `blimit`: the
bump, pages handed out lying below `bnext`. `total`, `maxend`: what
the kernel prints and the frame table's size. `freed[p]` is a ghost:
how many times page `p` has been given to the frame allocator.

    boot_module_set(s, e)   the module's range, rounded out to pages.
    boot_region_add(st, en) one entry of the map: rounded in to
                            pages, clamped to [BOOT_LOW_MEMORY,
                            BOOT_MAP_LIMIT), the module cut out of
                            it, and what is left recorded by
    boot_region_put(a, b)   which refuses a region that overlaps one
                            already recorded (`boot_region_overlap`)
                            and a thirty-third (`boot_region_full`).
    boot_bump_init(ke)      the bump starts at the image's end `ke`
                            in the region that holds the image, or
                            past the module when that region ends
                            where the module begins.
    boot_bump(np)           `np` pages from the bump: the physical
                            address of the first.
    boot_mem_release()      every page of every region that is not
                            in [KERNEL_LMA, bnext) is given to the
                            frame allocator (`boot_frame_release`),
                            and the bump is closed.

The overlap test is new with this module. The trusted C recorded
whatever the map said; two entries that overlap (a firmware fault)
would have put a frame on the free list twice, and frame_free cannot
see it, the frame being marked owned by boot just before each free.
Now such a map stops the kernel, and "freed exactly once" needs no
assumption about the map.

The primitives that do not return in the C (boot_alloc_prims.h:
`boot_region_overlap`, `boot_region_full`, `boot_out_of_pages`,
`boot_no_image_region`) are no-ops here and each is on a branch that
changes no word, so the model's caller goes on with the words as
they were; after `boot_no_image_region` the test stops, since the C
does and a release with no bump would free the image.

The test program. The module is set, to any range; any number of map
entries are added, each any pair of numbers; the bump is started at
an image end at or above KERNEL_LMA; any number of allocations; the
release; allocations for ever after, which get nothing unless they
ask for nothing.

Assumptions beyond the model. No wrap: the map's addresses and the
sums formed from them are below 2^64, and callers ask for pages
whose bytes are (the model's numbers are naturals). The order of the
calls is the test's, which is start_kernel's
(arch/x86_64/boot/start.c). One CPU, interrupts never entering this
code. What the multiboot structures say is read by trusted C
(boot_map.c), and `boot_frame_release` is `frame_free` of the page's
frame after marking it owned by boot (boot_alloc_prims.h): to this
proof a count.
-/

set_option warningAsError true

namespace MemoryManagement.Boot
open Model

/-! ## Constants and the program -/

def F : Expr := .sym "FRAME_SIZE" 4096
/-- `FRAME_SIZE - 1`, one token to the printer. -/
def FM : Expr := .sym "BOOT_FRAME_MASK" 4095
def LOW : Expr := .sym "BOOT_LOW_MEMORY" 1048576
def LIM : Expr := .sym "BOOT_MAP_LIMIT" 549755813888
def KL : Expr := .sym "KERNEL_LMA" 1048576
def MAXR : Expr := .sym "BOOT_MAX_REGIONS" 32
/-- The test's bound on a number of the map: no wrap. -/
def BIG : Nat := 18446744073709547520

def rsOf (i : Expr) : Ref := Ref.at "rs" i
def reOf (i : Expr) : Ref := Ref.at "re" i
def nregR : Ref := Ref.scalar "nreg"
def msR : Ref := Ref.scalar "ms"
def meR : Ref := Ref.scalar "me"
def bnextR : Ref := Ref.scalar "bnext"
def blimitR : Ref := Ref.scalar "blimit"
def totalR : Ref := Ref.scalar "total"
def maxendR : Ref := Ref.scalar "maxend"
def freedOf (p : Expr) : Ref := Ref.at "freed" p

/-- A sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [a] => a
  | a :: rest => .seq a (seqs rest)

def inc (x : String) : Stmt := .assign x (.add (.var x) (.lit 1))

/-- `boot_module_set(s, e)`: the module's pages. -/
def moduleSet : Stmt := seqs
  [ .assign "r" (.mod (.var "s") F),
    .store msR (.sub (.var "s") (.var "r")),
    .assign "e" (.add (.var "e") FM),
    .assign "r" (.mod (.var "e") F),
    .store meR (.sub (.var "e") (.var "r")) ]

/-- `boot_region_put(a, b)`: record `[a, b)` unless it is empty,
overlaps a recorded region or is one too many. -/
def put : Stmt :=
  .ite (.lt (.var "a") (.var "b")) (seqs
    [ .assign "ov" (.lit 0),
      .assign "i" (.lit 0),
      .load "n" nregR,
      .«while» (.lt (.var "i") (.var "n")) (seqs
        [ .load "s" (rsOf (.var "i")),
          .load "e" (reOf (.var "i")),
          .ite (.and (.lt (.var "a") (.var "e")) (.lt (.var "s") (.var "b")))
            (.assign "ov" (.lit 1)) .skip,
          inc "i" ]),
      .ite (.ne (.var "ov") (.lit 0)) (.prim "boot_region_overlap")
        (.ite (.eq (.var "n") MAXR) (.prim "boot_region_full") (seqs
          [ .store (rsOf (.var "n")) (.var "a"),
            .store (reOf (.var "n")) (.var "b"),
            .assign "d" (.sub (.var "b") (.var "a")),
            .load "tt" totalR,
            .store totalR (.add (.var "tt") (.var "d")),
            .load "mx" maxendR,
            .ite (.lt (.var "mx") (.var "b")) (.store maxendR (.var "b")) .skip,
            .store nregR (.add (.var "n") (.lit 1)) ])) ]) .skip

/-- `boot_region_add(st, en)`: one entry of the map. -/
def add : Stmt := seqs
  [ .assign "st" (.add (.var "st") FM),
    .assign "r" (.mod (.var "st") F),
    .assign "st" (.sub (.var "st") (.var "r")),
    .assign "r" (.mod (.var "en") F),
    .assign "en" (.sub (.var "en") (.var "r")),
    .ite (.lt (.var "st") LOW) (.assign "st" LOW) .skip,
    .ite (.lt LIM (.var "en")) (.assign "en" LIM) .skip,
    .load "m0" msR,
    .load "m1" meR,
    .ite (.and (.lt (.var "m0") (.var "m1"))
            (.and (.lt (.var "st") (.var "m1")) (.lt (.var "m0") (.var "en"))))
      (seqs
        [ .assign "a" (.var "st"), .assign "b" (.var "m0"),
          .call "boot_region_put(a, b)" put,
          .assign "a" (.var "m1"), .assign "b" (.var "en"),
          .call "boot_region_put(a, b)" put ])
      (seqs
        [ .assign "a" (.var "st"), .assign "b" (.var "en"),
          .call "boot_region_put(a, b)" put ]) ]

/-- `boot_bump_init(ke)`: where the bump starts and ends. -/
def bumpInit : Stmt := seqs
  [ .assign "i" (.lit 0),
    .load "n" nregR,
    .«while» (.lt (.var "i") (.var "n")) (seqs
      [ .load "s" (rsOf (.var "i")),
        .load "e" (reOf (.var "i")),
        .ite (.and (.or (.lt (.var "s") KL) (.eq (.var "s") KL))
                (.or (.lt (.var "ke") (.var "e")) (.eq (.var "ke") (.var "e"))))
          (seqs [ .store bnextR (.var "ke"), .store blimitR (.var "e") ]) .skip,
        inc "i" ]),
    .load "m0" msR,
    .load "m1" meR,
    .load "bl" blimitR,
    .ite (.and (.lt (.var "m0") (.var "m1")) (.eq (.var "bl") (.var "m0"))) (seqs
      [ .assign "i" (.lit 0),
        .«while» (.lt (.var "i") (.var "n")) (seqs
          [ .load "s" (rsOf (.var "i")),
            .ite (.eq (.var "s") (.var "m1")) (seqs
              [ .load "e" (reOf (.var "i")),
                .store bnextR (.var "m1"),
                .store blimitR (.var "e") ]) .skip,
            inc "i" ]) ]) .skip,
    .load "bl" blimitR,
    .ite (.eq (.var "bl") (.lit 0)) (.prim "boot_no_image_region") .skip ]

/-- `boot_bump(np)`: `np` pages; `p` is the first's address. -/
def bump : Stmt := seqs
  [ .load "bn" bnextR,
    .load "bl" blimitR,
    .assign "p" (.lit 0),
    .assign "w" (.mul (.var "np") F),
    .ite (.lt (.var "bl") (.add (.var "bn") (.var "w"))) (.prim "boot_out_of_pages") (seqs
      [ .store bnextR (.add (.var "bn") (.var "w")),
        .assign "p" (.var "bn") ]) ]

/-- `boot_frame_release(p)` to this proof: a count. -/
def frameRelease : Stmt := .fetchAdd "_" (freedOf (.var "p")) (.lit 1)

/-- `boot_mem_release()`: the hand-over; `fr` counts the frames. -/
def release : Stmt := seqs
  [ .assign "fr" (.lit 0),
    .assign "i" (.lit 0),
    .load "n" nregR,
    .load "bn" bnextR,
    .«while» (.lt (.var "i") (.var "n")) (seqs
      [ .load "p" (rsOf (.var "i")),
        .load "e" (reOf (.var "i")),
        .«while» (.lt (.var "p") (.var "e")) (seqs
          [ .ite (.or (.lt (.var "p") KL)
                    (.or (.lt (.var "bn") (.var "p")) (.eq (.var "bn") (.var "p"))))
              (seqs [ .call "boot_frame_release(p)" frameRelease, inc "fr" ]) .skip,
            .assign "p" (.add (.var "p") F) ]),
        inc "i" ]),
    .store blimitR (.var "bn") ]

/-- The test: start_kernel's order, every argument the environment's. -/
def test : Stmt := seqs
  [ .choose "s" (.lit BIG), .choose "e" (.lit BIG),
    .call "boot_module_set(s, e)" moduleSet,
    .choose "go" (.lit 2),
    .«while» (.ne (.var "go") (.lit 0)) (seqs
      [ .choose "st" (.lit BIG), .choose "en" (.lit BIG),
        .call "boot_region_add(st, en)" add,
        .choose "go" (.lit 2) ]),
    .choose "x" (.lit 4503599627370496),
    .assign "ke" (.add KL (.mul (.var "x") F)),
    .call "boot_bump_init(ke)" bumpInit,
    .load "bl" blimitR,
    .ite (.eq (.var "bl") (.lit 0)) (.«while» .tt .skip) (seqs
      [ .choose "go" (.lit 2),
        .«while» (.ne (.var "go") (.lit 0)) (seqs
          [ .choose "np" (.lit 4503599627370496),
            .call "p = boot_bump(np)" bump,
            .label "got",
            .choose "go" (.lit 2) ]),
        .call "fr = boot_mem_release()" release,
        .label "released",
        .«while» .tt (seqs
          [ .choose "np" (.lit 4503599627370496),
            .call "p = boot_bump(np)" bump,
            .label "late" ]) ]) ]

def prog : List Instr := compile test 0

set_option maxRecDepth 8000 in
/-- The flat form, so pcs can be named. The module is set at 2 to 6;
an entry is added at 11 to 118, its three calls of the put at 27 to
55, 58 to 86 and 90 to 118; the bump is started at 123 to 153; an
allocation is 161 to 169 and, after the release, 193 to 201; the
release is 173 to 189, its store to the frame allocator at 182. -/
theorem prog_eq : prog =
    [
      .choose "s" (.lit 18446744073709547520),   -- 0
      .choose "e" (.lit 18446744073709547520),   -- 1
      .assign "r" (.mod (.var "s") (.sym "FRAME_SIZE" 4096)),   -- 2
      .store (Ref.scalar "ms") (.sub (.var "s") (.var "r")),   -- 3
      .assign "e" (.add (.var "e") (.sym "BOOT_FRAME_MASK" 4095)),   -- 4
      .assign "r" (.mod (.var "e") (.sym "FRAME_SIZE" 4096)),   -- 5
      .store (Ref.scalar "me") (.sub (.var "e") (.var "r")),   -- 6
      .choose "go" (.lit 2),   -- 7
      .br (.ne (.var "go") (.lit 0)) 121,   -- 8
      .choose "st" (.lit 18446744073709547520),   -- 9
      .choose "en" (.lit 18446744073709547520),   -- 10
      .assign "st" (.add (.var "st") (.sym "BOOT_FRAME_MASK" 4095)),   -- 11
      .assign "r" (.mod (.var "st") (.sym "FRAME_SIZE" 4096)),   -- 12
      .assign "st" (.sub (.var "st") (.var "r")),   -- 13
      .assign "r" (.mod (.var "en") (.sym "FRAME_SIZE" 4096)),   -- 14
      .assign "en" (.sub (.var "en") (.var "r")),   -- 15
      .br (.lt (.var "st") (.sym "BOOT_LOW_MEMORY" 1048576)) 19,   -- 16
      .assign "st" (.sym "BOOT_LOW_MEMORY" 1048576),   -- 17
      .jmp 19,   -- 18
      .br (.lt (.sym "BOOT_MAP_LIMIT" 549755813888) (.var "en")) 22,   -- 19
      .assign "en" (.sym "BOOT_MAP_LIMIT" 549755813888),   -- 20
      .jmp 22,   -- 21
      .load "m0" (Ref.scalar "ms"),   -- 22
      .load "m1" (Ref.scalar "me"),   -- 23
      .br (.and (.lt (.var "m0") (.var "m1")) (.and (.lt (.var "st") (.var "m1")) (.lt (.var "m0") (.var "en")))) 88,   -- 24
      .assign "a" (.var "st"),   -- 25
      .assign "b" (.var "m0"),   -- 26
      .br (.lt (.var "a") (.var "b")) 56,   -- 27
      .assign "ov" (.lit 0),   -- 28
      .assign "i" (.lit 0),   -- 29
      .load "n" (Ref.scalar "nreg"),   -- 30
      .br (.lt (.var "i") (.var "n")) 39,   -- 31
      .load "s" (Ref.at "rs" (.var "i")),   -- 32
      .load "e" (Ref.at "re" (.var "i")),   -- 33
      .br (.and (.lt (.var "a") (.var "e")) (.lt (.var "s") (.var "b"))) 37,   -- 34
      .assign "ov" (.lit 1),   -- 35
      .jmp 37,   -- 36
      .assign "i" (.add (.var "i") (.lit 1)),   -- 37
      .jmp 31,   -- 38
      .br (.ne (.var "ov") (.lit 0)) 42,   -- 39
      .prim "boot_region_overlap",   -- 40
      .jmp 55,   -- 41
      .br (.eq (.var "n") (.sym "BOOT_MAX_REGIONS" 32)) 45,   -- 42
      .prim "boot_region_full",   -- 43
      .jmp 55,   -- 44
      .store (Ref.at "rs" (.var "n")) (.var "a"),   -- 45
      .store (Ref.at "re" (.var "n")) (.var "b"),   -- 46
      .assign "d" (.sub (.var "b") (.var "a")),   -- 47
      .load "tt" (Ref.scalar "total"),   -- 48
      .store (Ref.scalar "total") (.add (.var "tt") (.var "d")),   -- 49
      .load "mx" (Ref.scalar "maxend"),   -- 50
      .br (.lt (.var "mx") (.var "b")) 54,   -- 51
      .store (Ref.scalar "maxend") (.var "b"),   -- 52
      .jmp 54,   -- 53
      .store (Ref.scalar "nreg") (.add (.var "n") (.lit 1)),   -- 54
      .jmp 56,   -- 55
      .assign "a" (.var "m1"),   -- 56
      .assign "b" (.var "en"),   -- 57
      .br (.lt (.var "a") (.var "b")) 87,   -- 58
      .assign "ov" (.lit 0),   -- 59
      .assign "i" (.lit 0),   -- 60
      .load "n" (Ref.scalar "nreg"),   -- 61
      .br (.lt (.var "i") (.var "n")) 70,   -- 62
      .load "s" (Ref.at "rs" (.var "i")),   -- 63
      .load "e" (Ref.at "re" (.var "i")),   -- 64
      .br (.and (.lt (.var "a") (.var "e")) (.lt (.var "s") (.var "b"))) 68,   -- 65
      .assign "ov" (.lit 1),   -- 66
      .jmp 68,   -- 67
      .assign "i" (.add (.var "i") (.lit 1)),   -- 68
      .jmp 62,   -- 69
      .br (.ne (.var "ov") (.lit 0)) 73,   -- 70
      .prim "boot_region_overlap",   -- 71
      .jmp 86,   -- 72
      .br (.eq (.var "n") (.sym "BOOT_MAX_REGIONS" 32)) 76,   -- 73
      .prim "boot_region_full",   -- 74
      .jmp 86,   -- 75
      .store (Ref.at "rs" (.var "n")) (.var "a"),   -- 76
      .store (Ref.at "re" (.var "n")) (.var "b"),   -- 77
      .assign "d" (.sub (.var "b") (.var "a")),   -- 78
      .load "tt" (Ref.scalar "total"),   -- 79
      .store (Ref.scalar "total") (.add (.var "tt") (.var "d")),   -- 80
      .load "mx" (Ref.scalar "maxend"),   -- 81
      .br (.lt (.var "mx") (.var "b")) 85,   -- 82
      .store (Ref.scalar "maxend") (.var "b"),   -- 83
      .jmp 85,   -- 84
      .store (Ref.scalar "nreg") (.add (.var "n") (.lit 1)),   -- 85
      .jmp 87,   -- 86
      .jmp 119,   -- 87
      .assign "a" (.var "st"),   -- 88
      .assign "b" (.var "en"),   -- 89
      .br (.lt (.var "a") (.var "b")) 119,   -- 90
      .assign "ov" (.lit 0),   -- 91
      .assign "i" (.lit 0),   -- 92
      .load "n" (Ref.scalar "nreg"),   -- 93
      .br (.lt (.var "i") (.var "n")) 102,   -- 94
      .load "s" (Ref.at "rs" (.var "i")),   -- 95
      .load "e" (Ref.at "re" (.var "i")),   -- 96
      .br (.and (.lt (.var "a") (.var "e")) (.lt (.var "s") (.var "b"))) 100,   -- 97
      .assign "ov" (.lit 1),   -- 98
      .jmp 100,   -- 99
      .assign "i" (.add (.var "i") (.lit 1)),   -- 100
      .jmp 94,   -- 101
      .br (.ne (.var "ov") (.lit 0)) 105,   -- 102
      .prim "boot_region_overlap",   -- 103
      .jmp 118,   -- 104
      .br (.eq (.var "n") (.sym "BOOT_MAX_REGIONS" 32)) 108,   -- 105
      .prim "boot_region_full",   -- 106
      .jmp 118,   -- 107
      .store (Ref.at "rs" (.var "n")) (.var "a"),   -- 108
      .store (Ref.at "re" (.var "n")) (.var "b"),   -- 109
      .assign "d" (.sub (.var "b") (.var "a")),   -- 110
      .load "tt" (Ref.scalar "total"),   -- 111
      .store (Ref.scalar "total") (.add (.var "tt") (.var "d")),   -- 112
      .load "mx" (Ref.scalar "maxend"),   -- 113
      .br (.lt (.var "mx") (.var "b")) 117,   -- 114
      .store (Ref.scalar "maxend") (.var "b"),   -- 115
      .jmp 117,   -- 116
      .store (Ref.scalar "nreg") (.add (.var "n") (.lit 1)),   -- 117
      .jmp 119,   -- 118
      .choose "go" (.lit 2),   -- 119
      .jmp 8,   -- 120
      .choose "x" (.lit 4503599627370496),   -- 121
      .assign "ke" (.add (.sym "KERNEL_LMA" 1048576) (.mul (.var "x") (.sym "FRAME_SIZE" 4096))),   -- 122
      .assign "i" (.lit 0),   -- 123
      .load "n" (Ref.scalar "nreg"),   -- 124
      .br (.lt (.var "i") (.var "n")) 134,   -- 125
      .load "s" (Ref.at "rs" (.var "i")),   -- 126
      .load "e" (Ref.at "re" (.var "i")),   -- 127
      .br (.and (.or (.lt (.var "s") (.sym "KERNEL_LMA" 1048576)) (.eq (.var "s") (.sym "KERNEL_LMA" 1048576))) (.or (.lt (.var "ke") (.var "e")) (.eq (.var "ke") (.var "e")))) 132,   -- 128
      .store (Ref.scalar "bnext") (.var "ke"),   -- 129
      .store (Ref.scalar "blimit") (.var "e"),   -- 130
      .jmp 132,   -- 131
      .assign "i" (.add (.var "i") (.lit 1)),   -- 132
      .jmp 125,   -- 133
      .load "m0" (Ref.scalar "ms"),   -- 134
      .load "m1" (Ref.scalar "me"),   -- 135
      .load "bl" (Ref.scalar "blimit"),   -- 136
      .br (.and (.lt (.var "m0") (.var "m1")) (.eq (.var "bl") (.var "m0"))) 149,   -- 137
      .assign "i" (.lit 0),   -- 138
      .br (.lt (.var "i") (.var "n")) 148,   -- 139
      .load "s" (Ref.at "rs" (.var "i")),   -- 140
      .br (.eq (.var "s") (.var "m1")) 146,   -- 141
      .load "e" (Ref.at "re" (.var "i")),   -- 142
      .store (Ref.scalar "bnext") (.var "m1"),   -- 143
      .store (Ref.scalar "blimit") (.var "e"),   -- 144
      .jmp 146,   -- 145
      .assign "i" (.add (.var "i") (.lit 1)),   -- 146
      .jmp 139,   -- 147
      .jmp 149,   -- 148
      .load "bl" (Ref.scalar "blimit"),   -- 149
      .br (.eq (.var "bl") (.lit 0)) 153,   -- 150
      .prim "boot_no_image_region",   -- 151
      .jmp 153,   -- 152
      .load "bl" (Ref.scalar "blimit"),   -- 153
      .br (.eq (.var "bl") (.lit 0)) 158,   -- 154
      .br .tt 157,   -- 155
      .jmp 155,   -- 156
      .jmp 204,   -- 157
      .choose "go" (.lit 2),   -- 158
      .br (.ne (.var "go") (.lit 0)) 173,   -- 159
      .choose "np" (.lit 4503599627370496),   -- 160
      .load "bn" (Ref.scalar "bnext"),   -- 161
      .load "bl" (Ref.scalar "blimit"),   -- 162
      .assign "p" (.lit 0),   -- 163
      .assign "w" (.mul (.var "np") (.sym "FRAME_SIZE" 4096)),   -- 164
      .br (.lt (.var "bl") (.add (.var "bn") (.var "w"))) 168,   -- 165
      .prim "boot_out_of_pages",   -- 166
      .jmp 170,   -- 167
      .store (Ref.scalar "bnext") (.add (.var "bn") (.var "w")),   -- 168
      .assign "p" (.var "bn"),   -- 169
      .label "got",   -- 170
      .choose "go" (.lit 2),   -- 171
      .jmp 159,   -- 172
      .assign "fr" (.lit 0),   -- 173
      .assign "i" (.lit 0),   -- 174
      .load "n" (Ref.scalar "nreg"),   -- 175
      .load "bn" (Ref.scalar "bnext"),   -- 176
      .br (.lt (.var "i") (.var "n")) 189,   -- 177
      .load "p" (Ref.at "rs" (.var "i")),   -- 178
      .load "e" (Ref.at "re" (.var "i")),   -- 179
      .br (.lt (.var "p") (.var "e")) 187,   -- 180
      .br (.or (.lt (.var "p") (.sym "KERNEL_LMA" 1048576)) (.or (.lt (.var "bn") (.var "p")) (.eq (.var "bn") (.var "p")))) 185,   -- 181
      .fetchAdd "_" (Ref.at "freed" (.var "p")) (.lit 1),   -- 182
      .assign "fr" (.add (.var "fr") (.lit 1)),   -- 183
      .jmp 185,   -- 184
      .assign "p" (.add (.var "p") (.sym "FRAME_SIZE" 4096)),   -- 185
      .jmp 180,   -- 186
      .assign "i" (.add (.var "i") (.lit 1)),   -- 187
      .jmp 177,   -- 188
      .store (Ref.scalar "blimit") (.var "bn"),   -- 189
      .label "released",   -- 190
      .br .tt 204,   -- 191
      .choose "np" (.lit 4503599627370496),   -- 192
      .load "bn" (Ref.scalar "bnext"),   -- 193
      .load "bl" (Ref.scalar "blimit"),   -- 194
      .assign "p" (.lit 0),   -- 195
      .assign "w" (.mul (.var "np") (.sym "FRAME_SIZE" 4096)),   -- 196
      .br (.lt (.var "bl") (.add (.var "bn") (.var "w"))) 200,   -- 197
      .prim "boot_out_of_pages",   -- 198
      .jmp 202,   -- 199
      .store (Ref.scalar "bnext") (.add (.var "bn") (.var "w")),   -- 200
      .assign "p" (.var "bn"),   -- 201
      .label "late",   -- 202
      .jmp 191   -- 203
    ] := by
  decide

theorem prog_length : prog.length = 204 := by rw [prog_eq]; rfl


end MemoryManagement.Boot
