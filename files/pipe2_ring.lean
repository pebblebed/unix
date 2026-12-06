-- Copyright 2026 Pebblebed Management Company, LLC.
import files.pipe2_safe
import files.pipe2_recs

/-!
# files/pipe2_ring.lean

The pipe's second program (files/pipe2.lean): the third layer of its
invariant, its ring, its records and the history of its bytes, over
files/pipe2_lock.lean's, pipe2_life.lean's and pipe2_safe.lean's, as
files/pipe_ring.lean is the first program's (PLAN.md, p3, step 2b);
the pipe's words as a record (`ps`, `PSOK`) are files/pipe2_recs.lean's.
The invariant `RI`:

* a pipe is clean (`PSOK (ps g p)`) unless a CPU is in a window on it
  (`dirtyOn`): the maker between its stores (11 to 15), a taker between
  its store of head and its last (pipe_commit, 191 to 197; pipe_read,
  601 to 606), a writer between its store of len and its last (425 to
  429 for a merge, 431 to 435 for a new record);
* each CPU's facts at its pc (`SecOK`), its pipe's words read as
  `Q g c`, the made pipe's as `QN g c`, its own buffers as `B g c`; a
  window's fact is the pipe clean once the CPU's stores still to come
  have landed (`tkP1` ..., `wrP1` ...).

The clauses, the table of what each reads (`checks`) and the
instructions with a case of their own (`special3`) are printed by
files/pipe2_ring_tables.py, which checks the clauses on executions
first. Here: `RI_init`; `SecOK.words`, a step that writes none of the
ring's words keeps every CPU's facts; `SecOK.frame`, a step that writes
only cells outside a CPU's footprint keeps its facts, where a fact that
reads a pipe's words lies where its CPU acts on the pipe (`actPc`: a
section of its lock in a read or a write, the file reader's hold of its
call mutex; `act_rng`); `act_excl`, two CPUs never act on one pipe (two
sections by the pipe's lock; a section of pipe 1 and the file reader by
the call mutex, which every section of pipe 1 holds: a peek's and a
commit's inside the reader's call, a write's with `cm`, which a write
to pipe 1 sets; the maker by its being alone); `RI.quiet`, the
instructions `quiet3_table` covers; `RI.pure` and `RI.write`, which
files/pipe2_ring_step.lean's cases go through.
-/

set_option warningAsError true
namespace Files.Pipe2
open Model Model.Wait Concurrency.Adaptive Concurrency.Adaptive.Spec
variable {n : Nat} {s : Sys n}

/-! ## The facts -/

/-- Each CPU's facts at its pc (printed by files/pipe2_ring_tables.py). -/
structure SecOK (g : Store) (c : Cpu) : Prop where
  m1 : inR [(11, 15)] c.pc = true →
    (QN g c).head = 0
  m2 : inR [(12, 15)] c.pc = true →
    (QN g c).len = 0
  m3 : inR [(13, 15)] c.pc = true →
    (QN g c).rhead = 0
  m4 : inR [(14, 15)] c.pc = true →
    (QN g c).rcnt = 0
  m5 : inR [(15, 15)] c.pc = true →
    c.l "gt" = (QN g c).wtot
  fr : inR [(54, 54)] c.pc = true →
    c.l "re" = 1
  f0 : inR [(55, 211)] c.pc = true →
    c.l "p" = 1
  f1 : inR [(56, 56)] c.pc = true →
    c.l "n" ≤ 4096
  f2 : inR [(57, 211)] c.pc = true →
    (1 ≤ c.l "n") ∧ (c.l "n" ≤ (4096 + 1))
  f3 : inR [(59, 59)] c.pc = true →
    c.l "kx" ≤ 3
  f4 : inR [(60, 211)] c.pc = true →
    (1 ≤ c.l "kx") ∧ (c.l "kx" ≤ 4)
  f5 : inR [(71, 71)] c.pc = true →
    c.l "pos" = 0
  f6 : inR [(72, 211)] c.pc = true →
    (c.l "done" ≤ c.l "pos") ∧ (c.l "pos" ≤ c.l "n")
  f7 : inR [(74, 173)] c.pc = true →
    c.l "pos" < c.l "n"
  f8 : inR [(75, 75)] c.pc = true →
    c.l "k" = (c.l "n" - c.l "pos")
  f9 : inR [(76, 76)] c.pc = true →
    (c.l "kx" < c.l "k") ∧ (c.l "k" = (c.l "n" - c.l "pos"))
  f10 : inR [(77, 173)] c.pc = true →
    ((1 ≤ c.l "k") ∧ (c.l "k" ≤ c.l "kx")) ∧ ((c.l "k" + c.l "pos") ≤ c.l "n")
  f11 : inR [(79, 173)] c.pc = true →
    c.l "off" = (c.l "pos" - c.l "done")
  f12 : inR [(80, 173)] c.pc = true →
    c.l "want" = (c.l "n" - c.l "done")
  f13 : inR [(82, 82)] c.pc = true →
    c.l "pos" = 0
  f16 : inR [(81, 82)] c.pc = true →
    c.l "first" = 0
  f14 : inR [(83, 162)] c.pc = true →
    (c.l "first" ≠ 0) → (c.l "pos" = 0)
  f15 : inR [(129, 162)] c.pc = true →
    (c.l "pos" = 0) ∧ (c.l "done" = 0)
  pf1 : inR [(72, 137), (158, 173), (203, 211)] c.pc = true →
    (c.l "pos" ≠ c.l "done") → (((Q g c).rcnt ≠ 0) ∧ ((c.l "pos" - c.l "done") < (min (c.l "n" - c.l "done") ((Q g c).rlen ((Q g c).rhead)))))
  pf2 : inR [(72, 137), (158, 193), (203, 211)] c.pc = true →
    ∀ x, x < (c.l "pos" - c.l "done") → (B g c).ubuf (c.l "done" + x) = (Q g c).hist ((Q g c).rtot + x)
  k1 : inR [(95, 95)] c.pc = true →
    c.l "rc" = (Q g c).rcnt
  k2 : inR [(96, 119)] c.pc = true →
    (Q g c).rcnt ≠ 0
  k3 : inR [(97, 117)] c.pc = true →
    c.l "rh" = (Q g c).rhead
  k4 : inR [(98, 98)] c.pc = true →
    c.l "pz" = (Q g c).rlen ((Q g c).rhead)
  k5 : inR [(99, 99)] c.pc = true →
    (c.l "want" < c.l "pz") ∧ (c.l "pz" = (Q g c).rlen ((Q g c).rhead))
  k6 : inR [(100, 119)] c.pc = true →
    c.l "pz" = (min (c.l "want") ((Q g c).rlen ((Q g c).rhead)))
  k7 : inR [(102, 102)] c.pc = true →
    c.l "got" = (c.l "pz" - c.l "off")
  k8 : inR [(103, 103)] c.pc = true →
    (c.l "k" < c.l "got") ∧ (c.l "got" = (c.l "pz" - c.l "off"))
  k9 : inR [(104, 119)] c.pc = true →
    (c.l "got" ≤ c.l "k") ∧ ((c.l "off" + c.l "got") ≤ c.l "pz")
  k10 : inR [(106, 111)] c.pc = true →
    c.l "hd" = (Q g c).head
  k11 : inR [(107, 111)] c.pc = true →
    c.l "i" ≤ c.l "got"
  k12 : inR [(108, 110)] c.pc = true →
    c.l "i" < c.l "got"
  k13 : inR [(107, 118)] c.pc = true →
    ∀ x, x < c.l "i" → (B g c).rbuf x = (Q g c).hist (((Q g c).rtot + c.l "off") + x)
  k14 : inR [(109, 109)] c.pc = true →
    c.l "c" = (Q g c).hist (((Q g c).rtot + c.l "off") + c.l "i")
  k15 : inR [(110, 110)] c.pc = true →
    (B g c).rbuf (c.l "i") = (Q g c).hist (((Q g c).rtot + c.l "off") + c.l "i")
  k16 : inR [(112, 119)] c.pc = true →
    c.l "i" = c.l "got"
  k17 : inR [(113, 113)] c.pc = true →
    c.l "end" = 0
  k18 : inR [(114, 114)] c.pc = true →
    (c.l "end" = 0) ∧ ((c.l "off" + c.l "got") = c.l "pz")
  k19 : inR [(115, 119)] c.pc = true →
    ((c.l "end" ≠ 0) → ((c.l "off" + c.l "got") = c.l "pz")) ∧ ((c.l "end" = 0) → ((c.l "off" + c.l "got") ≠ c.l "pz"))
  k20 : inR [(119, 119)] c.pc = true →
    c.l "r" = c.l "got"
  k21 : inR [(122, 127)] c.pc = true →
    c.l "end" = 0
  k22 : inR [(127, 127)] c.pc = true →
    c.l "r" = 0
  a1 : inR [(119, 119), (127, 127), (133, 133), (160, 160), (163, 173)] c.pc = true →
    (c.l "r" < 18446744073709547521) → (c.l "r" ≤ c.l "k")
  a2 : inR [(119, 119), (127, 127), (133, 133), (160, 160), (163, 173)] c.pc = true →
    (c.l "r" < 18446744073709547521) → (∀ x, x < c.l "r" → (B g c).rbuf x = (Q g c).hist (((Q g c).rtot + c.l "off") + x))
  a3 : inR [(119, 119), (127, 127), (133, 133), (160, 160), (163, 173)] c.pc = true →
    (c.l "r" < 18446744073709547521) → ((c.l "end" ≠ 0) → (((Q g c).rcnt ≠ 0) ∧ ((c.l "off" + c.l "r") = (min (c.l "want") ((Q g c).rlen ((Q g c).rhead))))))
  a4 : inR [(119, 119), (127, 127), (133, 133), (160, 160), (163, 173)] c.pc = true →
    (c.l "r" < 18446744073709547521) → ((c.l "end" = 0) → ((c.l "r" ≠ 0) → (((Q g c).rcnt ≠ 0) ∧ ((c.l "off" + c.l "r") < (min (c.l "want") ((Q g c).rlen ((Q g c).rhead)))))))
  a5 : inR [(164, 173)] c.pc = true →
    c.l "r" < 18446744073709547521
  o1 : inR [(165, 173)] c.pc = true →
    c.l "j" ≤ c.l "r"
  o2 : inR [(166, 168)] c.pc = true →
    c.l "j" < c.l "r"
  o3 : inR [(165, 173)] c.pc = true →
    ∀ x, x < c.l "j" → (B g c).ubuf (c.l "pos" + x) = (Q g c).hist (((Q g c).rtot + c.l "off") + x)
  o4 : inR [(167, 167)] c.pc = true →
    c.l "c" = (Q g c).hist (((Q g c).rtot + c.l "off") + c.l "j")
  o5 : inR [(168, 168)] c.pc = true →
    (B g c).ubuf (c.l "pos" + c.l "j") = (Q g c).hist (((Q g c).rtot + c.l "off") + c.l "j")
  o6 : inR [(173, 173)] c.pc = true →
    c.l "r" ≤ c.l "j"
  e0 : inR [(174, 174)] c.pc = true →
    (c.l "end" = 0) → ((c.l "pos" ≠ c.l "done") → (((Q g c).rcnt ≠ 0) ∧ ((c.l "pos" - c.l "done") < (min (c.l "n" - c.l "done") ((Q g c).rlen ((Q g c).rhead))))))
  e1 : inR [(174, 174)] c.pc = true →
    (c.l "end" ≠ 0) → (((Q g c).rcnt ≠ 0) ∧ ((c.l "pos" - c.l "done") ≤ (Q g c).rlen ((Q g c).rhead)))
  e2 : inR [(175, 190)] c.pc = true →
    ((Q g c).rcnt ≠ 0) ∧ ((c.l "pos" - c.l "done") ≤ (Q g c).rlen ((Q g c).rhead))
  c0 : inR [(176, 202)] c.pc = true →
    c.l "m" = (c.l "pos" - c.l "done")
  c1 : inR [(186, 196)] c.pc = true →
    c.l "rh" = (Q g c).rhead
  c2 : inR [(187, 192)] c.pc = true →
    c.l "rl" = (Q g c).rlen ((Q g c).rhead)
  c15 : inR [(187, 192)] c.pc = true →
    c.l "rh" < 16
  c3 : inR [(187, 194)] c.pc = true →
    c.l "m" ≤ c.l "rl"
  c4 : inR [(188, 190)] c.pc = true →
    c.l "hd" = (Q g c).head
  c5 : inR [(189, 191)] c.pc = true →
    c.l "ln" = (Q g c).len
  c6 : inR [(190, 193)] c.pc = true →
    c.l "gt" = (Q g c).rtot
  c7 : inR [(191, 191)] c.pc = true →
    PSOK (tkP1 (Q g c) (c.l "rh") (c.l "rl") (c.l "ln") (c.l "gt") (c.l "m"))
  c8 : inR [(192, 192)] c.pc = true →
    PSOK (tkP2 (Q g c) (c.l "rh") (c.l "rl") (c.l "gt") (c.l "m"))
  c9 : inR [(193, 193)] c.pc = true →
    PSOK (tkP3 (Q g c) (c.l "rh") (c.l "rl") (c.l "gt") (c.l "m"))
  c10 : inR [(194, 194)] c.pc = true →
    PSOK (tkP4 (Q g c) (c.l "rh") (c.l "rl") (c.l "m"))
  c11 : inR [(195, 195)] c.pc = true →
    (c.l "rl" = c.l "m") ∧ (PSOK (tkP4 (Q g c) (c.l "rh") (c.l "rl") (c.l "m")))
  c12 : inR [(196, 197)] c.pc = true →
    c.l "rl" = c.l "m"
  c13 : inR [(196, 196)] c.pc = true →
    (c.l "rc" = (Q g c).rcnt) ∧ (PSOK (tkP4 (Q g c) (c.l "rh") (c.l "rl") (c.l "m")))
  c14 : inR [(197, 197)] c.pc = true →
    PSOK (tkP5 (Q g c) (c.l "rc"))
  sr : inR [(564, 564)] c.pc = true →
    c.l "re" = 2
  s0 : inR [(565, 650)] c.pc = true →
    c.l "p" = 2
  s1 : inR [(566, 650)] c.pc = true →
    c.l "n" ≤ (4096 + 1)
  s2 : inR [(582, 611)] c.pc = true →
    c.l "got" ≤ c.l "n"
  s3 : inR [(585, 609)] c.pc = true →
    c.l "got" < c.l "n"
  s4 : inR [(585, 606)] c.pc = true →
    c.l "rc" ≠ 0
  s5 : inR [(583, 606), (608, 610)] c.pc = true →
    c.l "rc" = (Q g c).rcnt
  s6 : inR [(607, 607)] c.pc = true →
    ((Q g c).rcnt + 1) = c.l "rc"
  s7 : inR [(582, 603), (610, 613)] c.pc = true →
    (c.l "got" ≤ (Q g c).rtot) ∧ (∀ x, x < c.l "got" → (B g c).rbuf x = (Q g c).hist (((Q g c).rtot - c.l "got") + x))
  s8 : inR [(604, 609)] c.pc = true →
    (c.l "got" ≤ c.l "gt") ∧ (∀ x, x < c.l "got" → (B g c).rbuf x = (Q g c).hist ((c.l "gt" - c.l "got") + x))
  s9 : inR [(586, 605)] c.pc = true →
    c.l "rh" = (Q g c).rhead
  s10 : inR [(587, 602)] c.pc = true →
    c.l "rl" = (Q g c).rlen (c.l "rh")
  s31 : inR [(587, 602)] c.pc = true →
    c.l "rh" < 16
  s11 : inR [(588, 588)] c.pc = true →
    c.l "t" = c.l "rl"
  s12 : inR [(589, 589)] c.pc = true →
    ((c.l "n" - c.l "got") < c.l "t") ∧ (c.l "t" = c.l "rl")
  s13 : inR [(590, 609)] c.pc = true →
    (c.l "t" ≤ c.l "rl") ∧ (c.l "t" ≤ (c.l "n" - c.l "got"))
  s14 : inR [(592, 600)] c.pc = true →
    c.l "hd" = (Q g c).head
  s15 : inR [(593, 601)] c.pc = true →
    c.l "ln" = (Q g c).len
  s16 : inR [(594, 603)] c.pc = true →
    c.l "gt" = (Q g c).rtot
  s17 : inR [(595, 599)] c.pc = true →
    c.l "i" ≤ c.l "t"
  s18 : inR [(596, 598)] c.pc = true →
    c.l "i" < c.l "t"
  s19 : inR [(600, 609)] c.pc = true →
    c.l "i" = c.l "t"
  s20 : inR [(595, 609)] c.pc = true →
    ∀ x, x < c.l "i" → (B g c).rbuf (c.l "got" + x) = (Q g c).hist (c.l "gt" + x)
  s21 : inR [(597, 597)] c.pc = true →
    c.l "c" = (Q g c).hist (c.l "gt" + c.l "i")
  s22 : inR [(598, 598)] c.pc = true →
    (B g c).rbuf (c.l "got" + c.l "i") = (Q g c).hist (c.l "gt" + c.l "i")
  s23 : inR [(601, 601)] c.pc = true →
    PSOK (tkP1 (Q g c) (c.l "rh") (c.l "rl") (c.l "ln") (c.l "gt") (c.l "t"))
  s24 : inR [(602, 602)] c.pc = true →
    PSOK (tkP2 (Q g c) (c.l "rh") (c.l "rl") (c.l "gt") (c.l "t"))
  s25 : inR [(603, 603)] c.pc = true →
    PSOK (tkP3 (Q g c) (c.l "rh") (c.l "rl") (c.l "gt") (c.l "t"))
  s26 : inR [(604, 604)] c.pc = true →
    PSOK (tkP4 (Q g c) (c.l "rh") (c.l "rl") (c.l "t"))
  s27 : inR [(604, 609)] c.pc = true →
    (Q g c).rtot = (c.l "gt" + c.l "t")
  s28 : inR [(605, 606)] c.pc = true →
    c.l "rl" = c.l "t"
  s29 : inR [(605, 605)] c.pc = true →
    PSOK (tkP4 (Q g c) (c.l "rh") (c.l "rl") (c.l "t"))
  s30 : inR [(606, 606)] c.pc = true →
    PSOK (tkP5 (Q g c) (c.l "rc"))
  w0 : inR [(218, 446)] c.pc = true →
    c.l "n" ≤ (4096 + 1)
  w1 : inR [(221, 222)] c.pc = true →
    c.l "i" < c.l "n"
  w2 : inR [(226, 226)] c.pc = true →
    c.l "cm" = 0
  w3 : inR [(227, 227)] c.pc = true →
    (c.l "cm" = 0) ∧ (c.l "p" = 1)
  w4 : inR [(228, 446)] c.pc = true →
    ((c.l "cm" = 1) ∧ (c.l "p" = 1)) ∨ ((c.l "cm" = 0) ∧ (c.l "p" ≠ 1))
  w5 : inR [(328, 440)] c.pc = true →
    (c.l "done" ≤ c.l "n") ∧ ((c.l "n" ≤ 4096) → ((c.l "done" = 0) ∨ (c.l "done" = c.l "n")))
  w6 : inR [(329, 436)] c.pc = true →
    c.l "done" < c.l "n"
  w7 : inR [(351, 366), (411, 424)] c.pc = true →
    c.l "ln" = (Q g c).len
  w8 : inR [(351, 366), (411, 436)] c.pc = true →
    c.l "ln" ≤ 4096
  w9 : inR [(352, 366), (411, 436)] c.pc = true →
    c.l "room" = (4096 - c.l "ln")
  w10 : inR [(353, 353)] c.pc = true →
    c.l "need" = 1
  w11 : inR [(354, 354)] c.pc = true →
    (c.l "n" ≤ 4096) ∧ (c.l "need" = 1)
  w12 : inR [(355, 366), (411, 436)] c.pc = true →
    (c.l "n" ≤ 4096) → (c.l "need" = c.l "n")
  w13 : inR [(357, 366), (411, 435)] c.pc = true →
    (c.l "rc" = (Q g c).rcnt) ∧ (c.l "rc" ≤ 16)
  w14 : inR [(358, 358)] c.pc = true →
    c.l "mg" = 0
  w15 : inR [(359, 363)] c.pc = true →
    ((c.l "n" < 4096) ∧ (c.l "rc" ≠ 0)) ∧ (c.l "mg" = 0)
  w16 : inR [(360, 363)] c.pc = true →
    c.l "rh" = (Q g c).rhead
  w17 : inR [(361, 363)] c.pc = true →
    c.l "lt" = ((c.l "rh" + (c.l "rc" - 1)) % 16)
  w18 : inR [(362, 363)] c.pc = true →
    c.l "lf" = (Q g c).rfill (c.l "lt")
  w19 : inR [(363, 363)] c.pc = true →
    (c.l "lf" + c.l "n") ≤ 4096
  w20 : inR [(364, 366), (411, 435)] c.pc = true →
    (c.l "mg" ≠ 0) → ((((c.l "n" < 4096) ∧ (c.l "rc" ≠ 0)) ∧ (c.l "lt" = (((Q g c).rhead + (c.l "rc" - 1)) % 16))) ∧ ((c.l "lf" + c.l "n") ≤ 4096))
  w21 : inR [(364, 366), (411, 429)] c.pc = true →
    (c.l "mg" ≠ 0) → (c.l "lf" = (Q g c).rfill (c.l "lt"))
  w22 : inR [(411, 436)] c.pc = true →
    (c.l "need" ≤ c.l "room") ∧ ((c.l "mg" = 0) → (c.l "rc" < 16))
  w23 : inR [(412, 412)] c.pc = true →
    c.l "k" = (c.l "n" - c.l "done")
  w24 : inR [(413, 413)] c.pc = true →
    (c.l "room" < (c.l "n" - c.l "done")) ∧ (c.l "k" = (c.l "n" - c.l "done"))
  w25 : inR [(414, 414)] c.pc = true →
    (c.l "k" = c.l "room") ∧ (c.l "room" < (c.l "n" - c.l "done"))
  w26 : inR [(415, 436)] c.pc = true →
    ((c.l "k" ≤ c.l "room") ∧ (c.l "k" ≤ (c.l "n" - c.l "done"))) ∧ ((c.l "n" ≤ 4096) → (c.l "k" = c.l "n"))
  w27 : inR [(416, 424)] c.pc = true →
    c.l "hd" = (Q g c).head
  w28 : inR [(417, 425)] c.pc = true →
    c.l "gt" = (Q g c).wtot
  w29 : inR [(418, 423)] c.pc = true →
    c.l "i" ≤ c.l "k"
  w30 : inR [(419, 422)] c.pc = true →
    c.l "i" < c.l "k"
  w31 : inR [(424, 436)] c.pc = true →
    c.l "i" = c.l "k"
  w32 : inR [(418, 424)] c.pc = true →
    ∀ x, x < c.l "i" → (Q g c).ring (((c.l "hd" + c.l "ln") + x) % 4096) = (Q g c).hist (c.l "gt" + x)
  w33 : inR [(418, 436)] c.pc = true →
    ∀ x, x < c.l "i" → (Q g c).hist (c.l "gt" + x) = (B g c).wbuf (c.l "done" + x)
  w34 : inR [(420, 420)] c.pc = true →
    c.l "c" = (B g c).wbuf (c.l "done" + c.l "i")
  w35 : inR [(421, 421)] c.pc = true →
    ((Q g c).ring (((c.l "hd" + c.l "ln") + c.l "i") % 4096) = c.l "c") ∧ (c.l "c" = (B g c).wbuf (c.l "done" + c.l "i"))
  w36 : inR [(422, 422)] c.pc = true →
    (((Q g c).ring (((c.l "hd" + c.l "ln") + c.l "i") % 4096) = c.l "c") ∧ ((Q g c).hist (c.l "gt" + c.l "i") = c.l "c")) ∧ (c.l "c" = (B g c).wbuf (c.l "done" + c.l "i"))
  w37 : inR [(425, 425)] c.pc = true →
    PSOK (wrP1 (Q g c) (c.l "mg") (c.l "rc") (c.l "k") (c.l "lt") (c.l "lf") (c.l "gt"))
  w38 : inR [(426, 436)] c.pc = true →
    (Q g c).wtot = (c.l "gt" + c.l "k")
  w39 : inR [(426, 426)] c.pc = true →
    PSOK (wrP2 (Q g c) (c.l "mg") (c.l "rc") (c.l "k") (c.l "lt") (c.l "lf"))
  w40 : inR [(427, 427)] c.pc = true →
    (c.l "mg" ≠ 0) ∧ (PSOK (wrP2 (Q g c) (c.l "mg") (c.l "rc") (c.l "k") (c.l "lt") (c.l "lf")))
  w41 : inR [(428, 428)] c.pc = true →
    ((c.l "mg" ≠ 0) ∧ (c.l "rl" = (Q g c).rlen (c.l "lt"))) ∧ (PSOK (wrP2 (Q g c) (c.l "mg") (c.l "rc") (c.l "k") (c.l "lt") (c.l "lf")))
  w42 : inR [(429, 429)] c.pc = true →
    (c.l "mg" ≠ 0) ∧ (PSOK (wrP3 (Q g c) (c.l "mg") (c.l "rc") (c.l "k") (c.l "lt") (c.l "lf")))
  w43 : inR [(431, 431)] c.pc = true →
    (c.l "mg" = 0) ∧ (PSOK (wrP2 (Q g c) (c.l "mg") (c.l "rc") (c.l "k") (c.l "lt") (c.l "lf")))
  w44 : inR [(432, 434)] c.pc = true →
    (c.l "mg" = 0) ∧ (c.l "rh" = (Q g c).rhead)
  w45 : inR [(432, 432)] c.pc = true →
    PSOK (wrP2 (Q g c) (c.l "mg") (c.l "rc") (c.l "k") (c.l "lt") (c.l "lf"))
  w46 : inR [(433, 434)] c.pc = true →
    c.l "ns" = ((c.l "rh" + c.l "rc") % 16)
  w47 : inR [(433, 433)] c.pc = true →
    PSOK (wrP2 (Q g c) (c.l "mg") (c.l "rc") (c.l "k") (c.l "lt") (c.l "lf"))
  w48 : inR [(434, 434)] c.pc = true →
    PSOK (wrP3 (Q g c) (c.l "mg") (c.l "rc") (c.l "k") (c.l "lt") (c.l "lf"))
  w49 : inR [(435, 435)] c.pc = true →
    (c.l "mg" = 0) ∧ (PSOK (wrP4 (Q g c) (c.l "rc")))
  v1 : inR [(261, 270), (276, 281)] c.pc = true →
    (c.l "rc" = (Q g c).rcnt) ∧ (c.l "rc" ≤ 16)
  v2 : inR [(277, 281)] c.pc = true →
    c.l "rc" < 16
  v3 : inR [(278, 281)] c.pc = true →
    c.l "rh" = (Q g c).rhead
  v4 : inR [(279, 281)] c.pc = true →
    c.l "ns" = ((c.l "rh" + c.l "rc") % 16)
  v5 : inR [(280, 281)] c.pc = true →
    (Q g c).rlen (c.l "ns") = 0
  v6 : inR [(281, 281)] c.pc = true →
    (Q g c).rfill (c.l "ns") = 0

/-- Where a pipe's words are mid-update. -/
def dirtyOn (c : Cpu) (p : Nat) : Prop :=
  (c.l "np" = p ∧ inR [(11, 15)] c.pc = true) ∨
  (c.l "p" = p ∧ inR [(191, 197), (425, 429), (431, 435), (601, 606)] c.pc = true)

/-- The ring's invariant: every CPU's facts, and every pipe outside the
windows clean. -/
structure RI (s : Sys n) : Prop where
  sec : ∀ c, SecOK s.g (s.cpu c)
  clean : ∀ p, p ≠ 0 → p ≤ NP → (∀ c, ¬ dirtyOn (s.cpu c) p) → PSOK (ps s.g p)

theorem RI_init : RI (init n) where
  sec := fun c => by constructor <;> simp [init, inR]
  clean := fun p _ _ _ => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [init, ps, recSum]

/-! ## A step that writes none of the ring's words -/

/-- The words the facts read: a pipe's, and the buffers. -/
def ringWord (w : String) : Bool := pipeW w || bufW w

theorem ps_words {g g' : Store} (P : Nat) (h : ∀ w i, ringWord w = true → g' w i = g w i) :
    ps g' P = ps g P := by
  unfold ps
  rw [h "head" P rfl, h "len" P rfl, h "rtot" P rfl, h "wtot" P rfl, h "rhead" P rfl,
    h "rcnt" P rfl]
  congr 1 <;> funext x <;> exact h _ _ rfl

theorem bf_words {g g' : Store} (id : Nat) (h : ∀ w i, ringWord w = true → g' w i = g w i) :
    bf g' id = bf g id := by
  unfold bf
  congr 1 <;> funext x <;> exact h _ _ rfl

theorem SecOK.words {g g' : Store} {c : Cpu} (h : SecOK g c)
    (hw : ∀ w i, ringWord w = true → g' w i = g w i) : SecOK g' c := by
  have hQ : Q g' c = Q g c := ps_words _ hw
  have hQN : QN g' c = QN g c := ps_words _ hw
  have hB : B g' c = B g c := bf_words _ hw
  exact {
    m1 := fun hr => by rw [hQN]; exact h.m1 hr,
    m2 := fun hr => by rw [hQN]; exact h.m2 hr,
    m3 := fun hr => by rw [hQN]; exact h.m3 hr,
    m4 := fun hr => by rw [hQN]; exact h.m4 hr,
    m5 := fun hr => by rw [hQN]; exact h.m5 hr,
    fr := h.fr,
    f0 := h.f0,
    f1 := h.f1,
    f2 := h.f2,
    f3 := h.f3,
    f4 := h.f4,
    f5 := h.f5,
    f6 := h.f6,
    f7 := h.f7,
    f8 := h.f8,
    f9 := h.f9,
    f10 := h.f10,
    f11 := h.f11,
    f12 := h.f12,
    f13 := h.f13,
    f16 := h.f16,
    f14 := h.f14,
    f15 := h.f15,
    pf1 := fun hr => by rw [hQ]; exact h.pf1 hr,
    pf2 := fun hr => by rw [hQ, hB]; exact h.pf2 hr,
    k1 := fun hr => by rw [hQ]; exact h.k1 hr,
    k2 := fun hr => by rw [hQ]; exact h.k2 hr,
    k3 := fun hr => by rw [hQ]; exact h.k3 hr,
    k4 := fun hr => by rw [hQ]; exact h.k4 hr,
    k5 := fun hr => by rw [hQ]; exact h.k5 hr,
    k6 := fun hr => by rw [hQ]; exact h.k6 hr,
    k7 := h.k7,
    k8 := h.k8,
    k9 := h.k9,
    k10 := fun hr => by rw [hQ]; exact h.k10 hr,
    k11 := h.k11,
    k12 := h.k12,
    k13 := fun hr => by rw [hQ, hB]; exact h.k13 hr,
    k14 := fun hr => by rw [hQ]; exact h.k14 hr,
    k15 := fun hr => by rw [hQ, hB]; exact h.k15 hr,
    k16 := h.k16,
    k17 := h.k17,
    k18 := h.k18,
    k19 := h.k19,
    k20 := h.k20,
    k21 := h.k21,
    k22 := h.k22,
    a1 := h.a1,
    a2 := fun hr => by rw [hQ, hB]; exact h.a2 hr,
    a3 := fun hr => by rw [hQ]; exact h.a3 hr,
    a4 := fun hr => by rw [hQ]; exact h.a4 hr,
    a5 := h.a5,
    o1 := h.o1,
    o2 := h.o2,
    o3 := fun hr => by rw [hQ, hB]; exact h.o3 hr,
    o4 := fun hr => by rw [hQ]; exact h.o4 hr,
    o5 := fun hr => by rw [hQ, hB]; exact h.o5 hr,
    o6 := h.o6,
    e0 := fun hr => by rw [hQ]; exact h.e0 hr,
    e1 := fun hr => by rw [hQ]; exact h.e1 hr,
    e2 := fun hr => by rw [hQ]; exact h.e2 hr,
    c0 := h.c0,
    c1 := fun hr => by rw [hQ]; exact h.c1 hr,
    c2 := fun hr => by rw [hQ]; exact h.c2 hr,
    c15 := h.c15,
    c3 := h.c3,
    c4 := fun hr => by rw [hQ]; exact h.c4 hr,
    c5 := fun hr => by rw [hQ]; exact h.c5 hr,
    c6 := fun hr => by rw [hQ]; exact h.c6 hr,
    c7 := fun hr => by rw [hQ]; exact h.c7 hr,
    c8 := fun hr => by rw [hQ]; exact h.c8 hr,
    c9 := fun hr => by rw [hQ]; exact h.c9 hr,
    c10 := fun hr => by rw [hQ]; exact h.c10 hr,
    c11 := fun hr => by rw [hQ]; exact h.c11 hr,
    c12 := h.c12,
    c13 := fun hr => by rw [hQ]; exact h.c13 hr,
    c14 := fun hr => by rw [hQ]; exact h.c14 hr,
    sr := h.sr,
    s0 := h.s0,
    s1 := h.s1,
    s2 := h.s2,
    s3 := h.s3,
    s4 := h.s4,
    s5 := fun hr => by rw [hQ]; exact h.s5 hr,
    s6 := fun hr => by rw [hQ]; exact h.s6 hr,
    s7 := fun hr => by rw [hQ, hB]; exact h.s7 hr,
    s8 := fun hr => by rw [hQ, hB]; exact h.s8 hr,
    s9 := fun hr => by rw [hQ]; exact h.s9 hr,
    s10 := fun hr => by rw [hQ]; exact h.s10 hr,
    s31 := h.s31,
    s11 := h.s11,
    s12 := h.s12,
    s13 := h.s13,
    s14 := fun hr => by rw [hQ]; exact h.s14 hr,
    s15 := fun hr => by rw [hQ]; exact h.s15 hr,
    s16 := fun hr => by rw [hQ]; exact h.s16 hr,
    s17 := h.s17,
    s18 := h.s18,
    s19 := h.s19,
    s20 := fun hr => by rw [hQ, hB]; exact h.s20 hr,
    s21 := fun hr => by rw [hQ]; exact h.s21 hr,
    s22 := fun hr => by rw [hQ, hB]; exact h.s22 hr,
    s23 := fun hr => by rw [hQ]; exact h.s23 hr,
    s24 := fun hr => by rw [hQ]; exact h.s24 hr,
    s25 := fun hr => by rw [hQ]; exact h.s25 hr,
    s26 := fun hr => by rw [hQ]; exact h.s26 hr,
    s27 := fun hr => by rw [hQ]; exact h.s27 hr,
    s28 := h.s28,
    s29 := fun hr => by rw [hQ]; exact h.s29 hr,
    s30 := fun hr => by rw [hQ]; exact h.s30 hr,
    w0 := h.w0,
    w1 := h.w1,
    w2 := h.w2,
    w3 := h.w3,
    w4 := h.w4,
    w5 := h.w5,
    w6 := h.w6,
    w7 := fun hr => by rw [hQ]; exact h.w7 hr,
    w8 := h.w8,
    w9 := h.w9,
    w10 := h.w10,
    w11 := h.w11,
    w12 := h.w12,
    w13 := fun hr => by rw [hQ]; exact h.w13 hr,
    w14 := h.w14,
    w15 := h.w15,
    w16 := fun hr => by rw [hQ]; exact h.w16 hr,
    w17 := h.w17,
    w18 := fun hr => by rw [hQ]; exact h.w18 hr,
    w19 := h.w19,
    w20 := fun hr => by rw [hQ]; exact h.w20 hr,
    w21 := fun hr => by rw [hQ]; exact h.w21 hr,
    w22 := h.w22,
    w23 := h.w23,
    w24 := h.w24,
    w25 := h.w25,
    w26 := h.w26,
    w27 := fun hr => by rw [hQ]; exact h.w27 hr,
    w28 := fun hr => by rw [hQ]; exact h.w28 hr,
    w29 := h.w29,
    w30 := h.w30,
    w31 := h.w31,
    w32 := fun hr => by rw [hQ]; exact h.w32 hr,
    w33 := fun hr => by rw [hQ, hB]; exact h.w33 hr,
    w34 := fun hr => by rw [hB]; exact h.w34 hr,
    w35 := fun hr => by rw [hQ, hB]; exact h.w35 hr,
    w36 := fun hr => by rw [hQ, hB]; exact h.w36 hr,
    w37 := fun hr => by rw [hQ]; exact h.w37 hr,
    w38 := fun hr => by rw [hQ]; exact h.w38 hr,
    w39 := fun hr => by rw [hQ]; exact h.w39 hr,
    w40 := fun hr => by rw [hQ]; exact h.w40 hr,
    w41 := fun hr => by rw [hQ]; exact h.w41 hr,
    w42 := fun hr => by rw [hQ]; exact h.w42 hr,
    w43 := fun hr => by rw [hQ]; exact h.w43 hr,
    w44 := fun hr => by rw [hQ]; exact h.w44 hr,
    w45 := fun hr => by rw [hQ]; exact h.w45 hr,
    w46 := h.w46,
    w47 := fun hr => by rw [hQ]; exact h.w47 hr,
    w48 := fun hr => by rw [hQ]; exact h.w48 hr,
    w49 := fun hr => by rw [hQ]; exact h.w49 hr,
    v1 := fun hr => by rw [hQ]; exact h.v1 hr,
    v2 := h.v2,
    v3 := fun hr => by rw [hQ]; exact h.v3 hr,
    v4 := h.v4,
    v5 := fun hr => by rw [hQ]; exact h.v5 hr,
    v6 := fun hr => by rw [hQ]; exact h.v6 hr
  }

/-! ## Where a CPU acts on a pipe -/

/-- A section of a pipe's lock in a read or a write (the file read, the
write, the socket's read), or the file reader's hold of its call
mutex. -/
def actPc (pc : Nat) : Bool :=
  (heldPc pc && inR [(54, 213), (216, 447), (564, 650)] pc) || (heldCPc pc && inR [(70, 211)] pc)

/-- A CPU that reads or writes pipe `P`'s words: the maker at its stores,
or by its pc with `p`. -/
def act (c : Cpu) (P : Nat) : Prop :=
  (inR [(10, 15)] c.pc = true ∧ c.l "np" = P) ∨ (actPc c.pc = true ∧ c.l "p" = P)

/-- The cells a CPU's facts read and its stores write. -/
def foot (c : Cpu) (w : String) (i : Nat) : Prop :=
  (∃ P, act c P ∧ pcell P w i) ∨ ((w = "rbuf" ∨ w = "ubuf" ∨ w = "wbuf") ∧ i / 8192 = c.id)

/-- Every pc of the ranges acts, or nothing reaches it. -/
def rngActs (R : List (Nat × Nat)) : Bool :=
  R.all fun r => (List.range (r.2 + 1 - r.1)).all fun d => deadPc (r.1 + d) || actPc (r.1 + d)

theorem act_rng {R : List (Nat × Nat)} {pc : Nat} (hR : rngActs R = true) (hr : inR R pc = true)
    (hal : deadPc pc = false) : actPc pc = true := by
  simp only [inR, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨r, hm, h1, h2⟩ := hr
  have := List.all_eq_true.1 (List.all_eq_true.1 hR r hm) (pc - r.1)
    (List.mem_range.2 (by omega))
  rw [show r.1 + (pc - r.1) = pc by omega, hal] at this
  simpa using this

macro "sub_rng" : tactic =>
  `(tactic| (simp only [inR, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at *; omega))

theorem SecOK.frame {g g' : Store} {c : Cpu} (h : SecOK g c) (hal : deadPc c.pc = false)
    (hp : c.l "p" ≤ NP) (hnp : c.l "np" ≤ NP)
    (hg : ∀ w i, foot c w i → g' w i = g w i) : SecOK g' c := by
  have hQ : actPc c.pc = true → Q g' c = Q g c := fun ha =>
    ps_congr (by unfold NP at hp; omega) (fun w i hc => hg w i (Or.inl ⟨_, Or.inr ⟨ha, rfl⟩, hc⟩))
  have hQN : inR [(10, 15)] c.pc = true → QN g' c = QN g c := fun hr =>
    ps_congr (by unfold NP at hnp; omega) (fun w i hc => hg w i (Or.inl ⟨_, Or.inl ⟨hr, rfl⟩, hc⟩))
  have hB : B g' c = B g c := bf_congr (fun w i hb => hg w i (Or.inr hb))
  exact {
    m1 := fun hr => by rw [hQN (by sub_rng)]; exact h.m1 hr,
    m2 := fun hr => by rw [hQN (by sub_rng)]; exact h.m2 hr,
    m3 := fun hr => by rw [hQN (by sub_rng)]; exact h.m3 hr,
    m4 := fun hr => by rw [hQN (by sub_rng)]; exact h.m4 hr,
    m5 := fun hr => by rw [hQN (by sub_rng)]; exact h.m5 hr,
    fr := h.fr,
    f0 := h.f0,
    f1 := h.f1,
    f2 := h.f2,
    f3 := h.f3,
    f4 := h.f4,
    f5 := h.f5,
    f6 := h.f6,
    f7 := h.f7,
    f8 := h.f8,
    f9 := h.f9,
    f10 := h.f10,
    f11 := h.f11,
    f12 := h.f12,
    f13 := h.f13,
    f16 := h.f16,
    f14 := h.f14,
    f15 := h.f15,
    pf1 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.pf1 hr,
    pf2 := fun hr => by rw [hQ (act_rng (by decide) hr hal), hB]; exact h.pf2 hr,
    k1 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.k1 hr,
    k2 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.k2 hr,
    k3 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.k3 hr,
    k4 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.k4 hr,
    k5 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.k5 hr,
    k6 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.k6 hr,
    k7 := h.k7,
    k8 := h.k8,
    k9 := h.k9,
    k10 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.k10 hr,
    k11 := h.k11,
    k12 := h.k12,
    k13 := fun hr => by rw [hQ (act_rng (by decide) hr hal), hB]; exact h.k13 hr,
    k14 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.k14 hr,
    k15 := fun hr => by rw [hQ (act_rng (by decide) hr hal), hB]; exact h.k15 hr,
    k16 := h.k16,
    k17 := h.k17,
    k18 := h.k18,
    k19 := h.k19,
    k20 := h.k20,
    k21 := h.k21,
    k22 := h.k22,
    a1 := h.a1,
    a2 := fun hr => by rw [hQ (act_rng (by decide) hr hal), hB]; exact h.a2 hr,
    a3 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.a3 hr,
    a4 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.a4 hr,
    a5 := h.a5,
    o1 := h.o1,
    o2 := h.o2,
    o3 := fun hr => by rw [hQ (act_rng (by decide) hr hal), hB]; exact h.o3 hr,
    o4 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.o4 hr,
    o5 := fun hr => by rw [hQ (act_rng (by decide) hr hal), hB]; exact h.o5 hr,
    o6 := h.o6,
    e0 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.e0 hr,
    e1 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.e1 hr,
    e2 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.e2 hr,
    c0 := h.c0,
    c1 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.c1 hr,
    c2 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.c2 hr,
    c15 := h.c15,
    c3 := h.c3,
    c4 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.c4 hr,
    c5 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.c5 hr,
    c6 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.c6 hr,
    c7 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.c7 hr,
    c8 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.c8 hr,
    c9 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.c9 hr,
    c10 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.c10 hr,
    c11 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.c11 hr,
    c12 := h.c12,
    c13 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.c13 hr,
    c14 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.c14 hr,
    sr := h.sr,
    s0 := h.s0,
    s1 := h.s1,
    s2 := h.s2,
    s3 := h.s3,
    s4 := h.s4,
    s5 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.s5 hr,
    s6 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.s6 hr,
    s7 := fun hr => by rw [hQ (act_rng (by decide) hr hal), hB]; exact h.s7 hr,
    s8 := fun hr => by rw [hQ (act_rng (by decide) hr hal), hB]; exact h.s8 hr,
    s9 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.s9 hr,
    s10 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.s10 hr,
    s31 := h.s31,
    s11 := h.s11,
    s12 := h.s12,
    s13 := h.s13,
    s14 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.s14 hr,
    s15 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.s15 hr,
    s16 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.s16 hr,
    s17 := h.s17,
    s18 := h.s18,
    s19 := h.s19,
    s20 := fun hr => by rw [hQ (act_rng (by decide) hr hal), hB]; exact h.s20 hr,
    s21 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.s21 hr,
    s22 := fun hr => by rw [hQ (act_rng (by decide) hr hal), hB]; exact h.s22 hr,
    s23 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.s23 hr,
    s24 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.s24 hr,
    s25 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.s25 hr,
    s26 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.s26 hr,
    s27 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.s27 hr,
    s28 := h.s28,
    s29 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.s29 hr,
    s30 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.s30 hr,
    w0 := h.w0,
    w1 := h.w1,
    w2 := h.w2,
    w3 := h.w3,
    w4 := h.w4,
    w5 := h.w5,
    w6 := h.w6,
    w7 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.w7 hr,
    w8 := h.w8,
    w9 := h.w9,
    w10 := h.w10,
    w11 := h.w11,
    w12 := h.w12,
    w13 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.w13 hr,
    w14 := h.w14,
    w15 := h.w15,
    w16 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.w16 hr,
    w17 := h.w17,
    w18 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.w18 hr,
    w19 := h.w19,
    w20 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.w20 hr,
    w21 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.w21 hr,
    w22 := h.w22,
    w23 := h.w23,
    w24 := h.w24,
    w25 := h.w25,
    w26 := h.w26,
    w27 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.w27 hr,
    w28 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.w28 hr,
    w29 := h.w29,
    w30 := h.w30,
    w31 := h.w31,
    w32 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.w32 hr,
    w33 := fun hr => by rw [hQ (act_rng (by decide) hr hal), hB]; exact h.w33 hr,
    w34 := fun hr => by rw [hB]; exact h.w34 hr,
    w35 := fun hr => by rw [hQ (act_rng (by decide) hr hal), hB]; exact h.w35 hr,
    w36 := fun hr => by rw [hQ (act_rng (by decide) hr hal), hB]; exact h.w36 hr,
    w37 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.w37 hr,
    w38 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.w38 hr,
    w39 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.w39 hr,
    w40 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.w40 hr,
    w41 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.w41 hr,
    w42 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.w42 hr,
    w43 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.w43 hr,
    w44 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.w44 hr,
    w45 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.w45 hr,
    w46 := h.w46,
    w47 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.w47 hr,
    w48 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.w48 hr,
    w49 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.w49 hr,
    v1 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.v1 hr,
    v2 := h.v2,
    v3 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.v3 hr,
    v4 := h.v4,
    v5 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.v5 hr,
    v6 := fun hr => by rw [hQ (act_rng (by decide) hr hal)]; exact h.v6 hr
  }

/-! ## The quiet instructions, by a table -/

/-- What each fact reads, by its range (printed by
files/pipe2_ring_tables.py). -/
def checks : List (List (Nat × Nat) × List String) :=
  [([(11, 15)], ["np"]),
   ([(12, 15)], ["np"]),
   ([(13, 15)], ["np"]),
   ([(14, 15)], ["np"]),
   ([(15, 15)], ["gt", "np"]),
   ([(54, 54)], ["re"]),
   ([(55, 211)], ["p"]),
   ([(56, 56)], ["n"]),
   ([(57, 211)], ["n"]),
   ([(59, 59)], ["kx"]),
   ([(60, 211)], ["kx"]),
   ([(71, 71)], ["pos"]),
   ([(72, 211)], ["done", "n", "pos"]),
   ([(74, 173)], ["n", "pos"]),
   ([(75, 75)], ["k", "n", "pos"]),
   ([(76, 76)], ["k", "kx", "n", "pos"]),
   ([(77, 173)], ["k", "kx", "n", "pos"]),
   ([(79, 173)], ["done", "off", "pos"]),
   ([(80, 173)], ["done", "n", "want"]),
   ([(82, 82)], ["pos"]),
   ([(81, 82)], ["first"]),
   ([(83, 162)], ["first", "pos"]),
   ([(129, 162)], ["done", "pos"]),
   ([(72, 137), (158, 173), (203, 211)], ["done", "n", "p", "pos"]),
   ([(72, 137), (158, 193), (203, 211)], ["done", "p", "pos"]),
   ([(95, 95)], ["p", "rc"]),
   ([(96, 119)], ["p"]),
   ([(97, 117)], ["p", "rh"]),
   ([(98, 98)], ["p", "pz"]),
   ([(99, 99)], ["p", "pz", "want"]),
   ([(100, 119)], ["p", "pz", "want"]),
   ([(102, 102)], ["got", "off", "pz"]),
   ([(103, 103)], ["got", "k", "off", "pz"]),
   ([(104, 119)], ["got", "k", "off", "pz"]),
   ([(106, 111)], ["hd", "p"]),
   ([(107, 111)], ["got", "i"]),
   ([(108, 110)], ["got", "i"]),
   ([(107, 118)], ["i", "off", "p"]),
   ([(109, 109)], ["c", "i", "off", "p"]),
   ([(110, 110)], ["i", "off", "p"]),
   ([(112, 119)], ["got", "i"]),
   ([(113, 113)], ["end"]),
   ([(114, 114)], ["end", "got", "off", "pz"]),
   ([(115, 119)], ["end", "got", "off", "pz"]),
   ([(119, 119)], ["got", "r"]),
   ([(122, 127)], ["end"]),
   ([(127, 127)], ["r"]),
   ([(119, 119), (127, 127), (133, 133), (160, 160), (163, 173)], ["k", "r"]),
   ([(119, 119), (127, 127), (133, 133), (160, 160), (163, 173)], ["off", "p", "r"]),
   ([(119, 119), (127, 127), (133, 133), (160, 160), (163, 173)], ["end", "off", "p", "r", "want"]),
   ([(119, 119), (127, 127), (133, 133), (160, 160), (163, 173)], ["end", "off", "p", "r", "want"]),
   ([(164, 173)], ["r"]),
   ([(165, 173)], ["j", "r"]),
   ([(166, 168)], ["j", "r"]),
   ([(165, 173)], ["j", "off", "p", "pos"]),
   ([(167, 167)], ["c", "j", "off", "p"]),
   ([(168, 168)], ["j", "off", "p", "pos"]),
   ([(173, 173)], ["j", "r"]),
   ([(174, 174)], ["done", "end", "n", "p", "pos"]),
   ([(174, 174)], ["done", "end", "p", "pos"]),
   ([(175, 190)], ["done", "p", "pos"]),
   ([(176, 202)], ["done", "m", "pos"]),
   ([(186, 196)], ["p", "rh"]),
   ([(187, 192)], ["p", "rl"]),
   ([(187, 192)], ["rh"]),
   ([(187, 194)], ["m", "rl"]),
   ([(188, 190)], ["hd", "p"]),
   ([(189, 191)], ["ln", "p"]),
   ([(190, 193)], ["gt", "p"]),
   ([(191, 191)], ["gt", "ln", "m", "p", "rh", "rl"]),
   ([(192, 192)], ["gt", "m", "p", "rh", "rl"]),
   ([(193, 193)], ["gt", "m", "p", "rh", "rl"]),
   ([(194, 194)], ["m", "p", "rh", "rl"]),
   ([(195, 195)], ["m", "p", "rh", "rl"]),
   ([(196, 197)], ["m", "rl"]),
   ([(196, 196)], ["m", "p", "rc", "rh", "rl"]),
   ([(197, 197)], ["p", "rc"]),
   ([(564, 564)], ["re"]),
   ([(565, 650)], ["p"]),
   ([(566, 650)], ["n"]),
   ([(582, 611)], ["got", "n"]),
   ([(585, 609)], ["got", "n"]),
   ([(585, 606)], ["rc"]),
   ([(583, 606), (608, 610)], ["p", "rc"]),
   ([(607, 607)], ["p", "rc"]),
   ([(582, 603), (610, 613)], ["got", "p"]),
   ([(604, 609)], ["got", "gt", "p"]),
   ([(586, 605)], ["p", "rh"]),
   ([(587, 602)], ["p", "rh", "rl"]),
   ([(587, 602)], ["rh"]),
   ([(588, 588)], ["rl", "t"]),
   ([(589, 589)], ["got", "n", "rl", "t"]),
   ([(590, 609)], ["got", "n", "rl", "t"]),
   ([(592, 600)], ["hd", "p"]),
   ([(593, 601)], ["ln", "p"]),
   ([(594, 603)], ["gt", "p"]),
   ([(595, 599)], ["i", "t"]),
   ([(596, 598)], ["i", "t"]),
   ([(600, 609)], ["i", "t"]),
   ([(595, 609)], ["got", "gt", "i", "p"]),
   ([(597, 597)], ["c", "gt", "i", "p"]),
   ([(598, 598)], ["got", "gt", "i", "p"]),
   ([(601, 601)], ["gt", "ln", "p", "rh", "rl", "t"]),
   ([(602, 602)], ["gt", "p", "rh", "rl", "t"]),
   ([(603, 603)], ["gt", "p", "rh", "rl", "t"]),
   ([(604, 604)], ["p", "rh", "rl", "t"]),
   ([(604, 609)], ["gt", "p", "t"]),
   ([(605, 606)], ["rl", "t"]),
   ([(605, 605)], ["p", "rh", "rl", "t"]),
   ([(606, 606)], ["p", "rc"]),
   ([(218, 446)], ["n"]),
   ([(221, 222)], ["i", "n"]),
   ([(226, 226)], ["cm"]),
   ([(227, 227)], ["cm", "p"]),
   ([(228, 446)], ["cm", "p"]),
   ([(328, 440)], ["done", "n"]),
   ([(329, 436)], ["done", "n"]),
   ([(351, 366), (411, 424)], ["ln", "p"]),
   ([(351, 366), (411, 436)], ["ln"]),
   ([(352, 366), (411, 436)], ["ln", "room"]),
   ([(353, 353)], ["need"]),
   ([(354, 354)], ["n", "need"]),
   ([(355, 366), (411, 436)], ["n", "need"]),
   ([(357, 366), (411, 435)], ["p", "rc"]),
   ([(358, 358)], ["mg"]),
   ([(359, 363)], ["mg", "n", "rc"]),
   ([(360, 363)], ["p", "rh"]),
   ([(361, 363)], ["lt", "rc", "rh"]),
   ([(362, 363)], ["lf", "lt", "p"]),
   ([(363, 363)], ["lf", "n"]),
   ([(364, 366), (411, 435)], ["lf", "lt", "mg", "n", "p", "rc"]),
   ([(364, 366), (411, 429)], ["lf", "lt", "mg", "p"]),
   ([(411, 436)], ["mg", "need", "rc", "room"]),
   ([(412, 412)], ["done", "k", "n"]),
   ([(413, 413)], ["done", "k", "n", "room"]),
   ([(414, 414)], ["done", "k", "n", "room"]),
   ([(415, 436)], ["done", "k", "n", "room"]),
   ([(416, 424)], ["hd", "p"]),
   ([(417, 425)], ["gt", "p"]),
   ([(418, 423)], ["i", "k"]),
   ([(419, 422)], ["i", "k"]),
   ([(424, 436)], ["i", "k"]),
   ([(418, 424)], ["gt", "hd", "i", "ln", "p"]),
   ([(418, 436)], ["done", "gt", "i", "p"]),
   ([(420, 420)], ["c", "done", "i"]),
   ([(421, 421)], ["c", "done", "hd", "i", "ln", "p"]),
   ([(422, 422)], ["c", "done", "gt", "hd", "i", "ln", "p"]),
   ([(425, 425)], ["gt", "k", "lf", "lt", "mg", "p", "rc"]),
   ([(426, 436)], ["gt", "k", "p"]),
   ([(426, 426)], ["k", "lf", "lt", "mg", "p", "rc"]),
   ([(427, 427)], ["k", "lf", "lt", "mg", "p", "rc"]),
   ([(428, 428)], ["k", "lf", "lt", "mg", "p", "rc", "rl"]),
   ([(429, 429)], ["k", "lf", "lt", "mg", "p", "rc"]),
   ([(431, 431)], ["k", "lf", "lt", "mg", "p", "rc"]),
   ([(432, 434)], ["mg", "p", "rh"]),
   ([(432, 432)], ["k", "lf", "lt", "mg", "p", "rc"]),
   ([(433, 434)], ["ns", "rc", "rh"]),
   ([(433, 433)], ["k", "lf", "lt", "mg", "p", "rc"]),
   ([(434, 434)], ["k", "lf", "lt", "mg", "p", "rc"]),
   ([(435, 435)], ["mg", "p", "rc"]),
   ([(261, 270), (276, 281)], ["p", "rc"]),
   ([(277, 281)], ["rc"]),
   ([(278, 281)], ["p", "rh"]),
   ([(279, 281)], ["ns", "rc", "rh"]),
   ([(280, 281)], ["ns", "p"]),
   ([(281, 281)], ["ns", "p"])]

/-- An instruction does not leave the range `R` and keeps `xs`. -/
def stayL (ins : Instr) (R : Nat → Bool) (xs : List String) (pc q : Nat) : Bool :=
  !R pc || (R q && xs.all fun x => ins.def? != some x)

theorem stayL_use {ins : Instr} {R : Nat → Bool} {xs : List String} {pc q : Nat}
    (h : stayL ins R xs pc q = true) (hp : R pc = true) (g : Store) (c : Cpu) (v : Nat) :
    R q = true ∧ ∀ x ∈ xs, (execInstr g c v ins).2.l x = c.l x := by
  simp only [stayL, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, List.all_eq_true,
    bne_iff_ne, ne_eq] at h
  rcases h with h | ⟨h1, h2⟩
  · rw [h] at hp; cases hp
  · exact ⟨h1, fun x hx => exec_keeps g c v (h2 x hx)⟩

/-- An instruction the ring's invariant does not see: it writes none of
its words, every fact that holds after it held before it, of locals it
does not assign, and it leaves no window. -/
def edge3 (pc : Nat) (ins : Instr) : Bool :=
  (match ins with
    | .switch _ _ => false
    | .ctxinit _ _ => false
    | _ => true) &&
  (match ins.wref? with
    | some r => !ringWord r.name
    | none => true) &&
  (succs pc ins).all fun q =>
    (checks.all fun t => keepL ins (inR t.1) t.2 pc q) &&
    stayL ins (inR [(11, 15)]) ["np"] pc q &&
    stayL ins (inR [(191, 197), (425, 429), (431, 435), (601, 606)]) ["p"] pc q

/-- The instructions with a case of their own (printed by
files/pipe2_ring_tables.py), in files/pipe2_ring_step.lean. -/
def special3 (pc : Nat) : Bool :=
  [10, 11, 12, 13, 14, 15, 53, 54, 55, 56, 58, 59, 70, 71, 73, 74, 75, 76, 78, 79, 80, 81, 82, 94,
   95, 96, 97, 98, 99, 101, 102, 103, 105, 106, 107, 108, 109, 110, 112, 113, 114, 118, 121, 123,
   126, 132, 155, 159, 163, 164, 165, 166, 167, 168, 170, 173, 174, 175, 185, 186, 187, 188, 189,
   190, 191, 192, 193, 194, 195, 196, 197, 202, 217, 220, 222, 225, 226, 227, 260, 276, 277, 278,
   279, 280, 281, 327, 328, 350, 351, 352, 353, 354, 356, 357, 358, 359, 360, 361, 362, 363, 366,
   411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 424, 425, 426, 427, 428, 429, 431,
   432, 433, 434, 435, 436, 563, 564, 565, 581, 582, 584, 585, 586, 587, 588, 589, 591, 592, 593,
   594, 595, 596, 597, 598, 600, 601, 602, 603, 604, 605, 606, 607, 609].contains pc

set_option maxRecDepth 100000 in
theorem quiet3_table :
    allPcs prog (fun pc ins => special3 pc || deadPc pc || edge3 pc ins) = true := by
  decide +kernel

/-- A step leaves the ring's words as they were, and no window. -/
theorem RI.pure (h : RI s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hw : ∀ w i, ringWord w = true → g' w i = s.g w i)
    (hd : ∀ q, dirtyOn (s.cpu k) q → dirtyOn c' q)
    (hown : SecOK g' c') : RI { s with g := g', cpu := upd s.cpu k c' } where
  sec := fun c => by
    by_cases hck : c = k
    · subst hck; simpa [upd_same] using hown
    · simp only [upd_ne _ _ _ _ hck]
      exact (h.sec c).words hw
  clean := fun p hp hp2 hnd => by
    have hpre : ∀ c, ¬ dirtyOn (s.cpu c) p := fun c hdc => by
      by_cases hck : c = k
      · rw [hck] at hdc
        refine hnd k ?_
        show dirtyOn (upd s.cpu k c' k) p
        rw [upd_same]; exact hd p hdc
      · exact hnd c (by simpa [upd_ne _ _ _ _ hck] using hdc)
    show PSOK (ps g' p)
    rw [ps_words p hw]
    exact h.clean p hp hp2 hpre

set_option linter.unusedSimpArgs false in
theorem RI.quiet (h : RI s) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : prog[(s.cpu k).pc]? = some ins) (he : edge3 (s.cpu k).pc ins = true) :
    RI (step prog s k v) := by
  have hnc : (∀ a b, ins ≠ Instr.switch a b) ∧ (∀ t p, ins ≠ Instr.ctxinit t p) := by
    constructor
    · rintro a b rfl; simp [edge3] at he
    · rintro t p rfl; simp [edge3] at he
  rw [Model.step_exec prog s k v hins hnc.1 hnc.2]
  simp only [edge3, Bool.and_eq_true] at he
  obtain ⟨⟨-, hwr⟩, hall⟩ := he
  have hall' := List.all_eq_true.1 hall _ (exec_pc_succs s.g (s.cpu k) v ins)
  simp only [Bool.and_eq_true] at hall'
  obtain ⟨⟨hall', hs1⟩, hs2⟩ := hall'
  have hch : ∀ t ∈ checks, keepL ins (inR t.1) t.2 (s.cpu k).pc
      (execInstr s.g (s.cpu k) v ins).2.pc = true := fun t ht => List.all_eq_true.1 hall' t ht
  have hw : ∀ w i, ringWord w = true → (execInstr s.g (s.cpu k) v ins).1 w i = s.g w i := by
    intro w i hlw
    refine exec_g_frame ins _ _ v (fun r hr e => ?_)
    rw [hr] at hwr
    simp only [Bool.not_eq_true'] at hwr
    rw [e.1, hwr] at hlw; cases hlw
  have hps : ∀ P, ps (execInstr s.g (s.cpu k) v ins).1 P = ps s.g P := fun P => ps_words P hw
  have hbf : ∀ id, bf (execInstr s.g (s.cpu k) v ins).1 id = bf s.g id := fun id => bf_words id hw
  have eid := Wait.exec_id s.g (s.cpu k) v ins
  have hk := h.sec k
  refine h.pure k _ _ hw (fun q hdq => ?_) ?_
  · rcases hdq with ⟨e, hr⟩ | ⟨e, hr⟩
    · obtain ⟨hp, hx⟩ := stayL_use hs1 hr s.g (s.cpu k) v
      exact Or.inl ⟨by rw [hx "np" (by simp)]; exact e, hp⟩
    · obtain ⟨hp, hx⟩ := stayL_use hs2 hr s.g (s.cpu k) v
      exact Or.inr ⟨by rw [hx "p" (by simp)]; exact e, hp⟩
  exact {
    m1 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(11, 15)], ["np"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.m1 hp
      simpa only [Q, QN, B, hx "np" (by simp), eid, hps, hbf] using this,
    m2 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(12, 15)], ["np"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.m2 hp
      simpa only [Q, QN, B, hx "np" (by simp), eid, hps, hbf] using this,
    m3 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(13, 15)], ["np"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.m3 hp
      simpa only [Q, QN, B, hx "np" (by simp), eid, hps, hbf] using this,
    m4 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(14, 15)], ["np"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.m4 hp
      simpa only [Q, QN, B, hx "np" (by simp), eid, hps, hbf] using this,
    m5 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(15, 15)], ["gt", "np"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.m5 hp
      simpa only [Q, QN, B, hx "gt" (by simp), hx "np" (by simp), eid, hps, hbf] using this,
    fr := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(54, 54)], ["re"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.fr hp
      simpa only [Q, QN, B, hx "re" (by simp), eid, hps, hbf] using this,
    f0 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(55, 211)], ["p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.f0 hp
      simpa only [Q, QN, B, hx "p" (by simp), eid, hps, hbf] using this,
    f1 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(56, 56)], ["n"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.f1 hp
      simpa only [Q, QN, B, hx "n" (by simp), eid, hps, hbf] using this,
    f2 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(57, 211)], ["n"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.f2 hp
      simpa only [Q, QN, B, hx "n" (by simp), eid, hps, hbf] using this,
    f3 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(59, 59)], ["kx"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.f3 hp
      simpa only [Q, QN, B, hx "kx" (by simp), eid, hps, hbf] using this,
    f4 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(60, 211)], ["kx"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.f4 hp
      simpa only [Q, QN, B, hx "kx" (by simp), eid, hps, hbf] using this,
    f5 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(71, 71)], ["pos"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.f5 hp
      simpa only [Q, QN, B, hx "pos" (by simp), eid, hps, hbf] using this,
    f6 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(72, 211)], ["done", "n", "pos"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.f6 hp
      simpa only [Q, QN, B, hx "done" (by simp), hx "n" (by simp), hx "pos" (by simp), eid, hps, hbf] using this,
    f7 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(74, 173)], ["n", "pos"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.f7 hp
      simpa only [Q, QN, B, hx "n" (by simp), hx "pos" (by simp), eid, hps, hbf] using this,
    f8 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(75, 75)], ["k", "n", "pos"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.f8 hp
      simpa only [Q, QN, B, hx "k" (by simp), hx "n" (by simp), hx "pos" (by simp), eid, hps, hbf] using this,
    f9 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(76, 76)], ["k", "kx", "n", "pos"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.f9 hp
      simpa only [Q, QN, B, hx "k" (by simp), hx "kx" (by simp), hx "n" (by simp), hx "pos" (by simp), eid, hps, hbf] using this,
    f10 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(77, 173)], ["k", "kx", "n", "pos"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.f10 hp
      simpa only [Q, QN, B, hx "k" (by simp), hx "kx" (by simp), hx "n" (by simp), hx "pos" (by simp), eid, hps, hbf] using this,
    f11 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(79, 173)], ["done", "off", "pos"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.f11 hp
      simpa only [Q, QN, B, hx "done" (by simp), hx "off" (by simp), hx "pos" (by simp), eid, hps, hbf] using this,
    f12 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(80, 173)], ["done", "n", "want"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.f12 hp
      simpa only [Q, QN, B, hx "done" (by simp), hx "n" (by simp), hx "want" (by simp), eid, hps, hbf] using this,
    f13 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(82, 82)], ["pos"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.f13 hp
      simpa only [Q, QN, B, hx "pos" (by simp), eid, hps, hbf] using this,
    f16 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(81, 82)], ["first"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.f16 hp
      simpa only [Q, QN, B, hx "first" (by simp), eid, hps, hbf] using this,
    f14 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(83, 162)], ["first", "pos"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.f14 hp
      simpa only [Q, QN, B, hx "first" (by simp), hx "pos" (by simp), eid, hps, hbf] using this,
    f15 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(129, 162)], ["done", "pos"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.f15 hp
      simpa only [Q, QN, B, hx "done" (by simp), hx "pos" (by simp), eid, hps, hbf] using this,
    pf1 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(72, 137), (158, 173), (203, 211)], ["done", "n", "p", "pos"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.pf1 hp
      simpa only [Q, QN, B, hx "done" (by simp), hx "n" (by simp), hx "p" (by simp), hx "pos" (by simp), eid, hps, hbf] using this,
    pf2 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(72, 137), (158, 193), (203, 211)], ["done", "p", "pos"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.pf2 hp
      simpa only [Q, QN, B, hx "done" (by simp), hx "p" (by simp), hx "pos" (by simp), eid, hps, hbf] using this,
    k1 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(95, 95)], ["p", "rc"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.k1 hp
      simpa only [Q, QN, B, hx "p" (by simp), hx "rc" (by simp), eid, hps, hbf] using this,
    k2 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(96, 119)], ["p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.k2 hp
      simpa only [Q, QN, B, hx "p" (by simp), eid, hps, hbf] using this,
    k3 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(97, 117)], ["p", "rh"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.k3 hp
      simpa only [Q, QN, B, hx "p" (by simp), hx "rh" (by simp), eid, hps, hbf] using this,
    k4 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(98, 98)], ["p", "pz"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.k4 hp
      simpa only [Q, QN, B, hx "p" (by simp), hx "pz" (by simp), eid, hps, hbf] using this,
    k5 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(99, 99)], ["p", "pz", "want"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.k5 hp
      simpa only [Q, QN, B, hx "p" (by simp), hx "pz" (by simp), hx "want" (by simp), eid, hps, hbf] using this,
    k6 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(100, 119)], ["p", "pz", "want"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.k6 hp
      simpa only [Q, QN, B, hx "p" (by simp), hx "pz" (by simp), hx "want" (by simp), eid, hps, hbf] using this,
    k7 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(102, 102)], ["got", "off", "pz"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.k7 hp
      simpa only [Q, QN, B, hx "got" (by simp), hx "off" (by simp), hx "pz" (by simp), eid, hps, hbf] using this,
    k8 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(103, 103)], ["got", "k", "off", "pz"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.k8 hp
      simpa only [Q, QN, B, hx "got" (by simp), hx "k" (by simp), hx "off" (by simp), hx "pz" (by simp), eid, hps, hbf] using this,
    k9 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(104, 119)], ["got", "k", "off", "pz"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.k9 hp
      simpa only [Q, QN, B, hx "got" (by simp), hx "k" (by simp), hx "off" (by simp), hx "pz" (by simp), eid, hps, hbf] using this,
    k10 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(106, 111)], ["hd", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.k10 hp
      simpa only [Q, QN, B, hx "hd" (by simp), hx "p" (by simp), eid, hps, hbf] using this,
    k11 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(107, 111)], ["got", "i"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.k11 hp
      simpa only [Q, QN, B, hx "got" (by simp), hx "i" (by simp), eid, hps, hbf] using this,
    k12 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(108, 110)], ["got", "i"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.k12 hp
      simpa only [Q, QN, B, hx "got" (by simp), hx "i" (by simp), eid, hps, hbf] using this,
    k13 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(107, 118)], ["i", "off", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.k13 hp
      simpa only [Q, QN, B, hx "i" (by simp), hx "off" (by simp), hx "p" (by simp), eid, hps, hbf] using this,
    k14 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(109, 109)], ["c", "i", "off", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.k14 hp
      simpa only [Q, QN, B, hx "c" (by simp), hx "i" (by simp), hx "off" (by simp), hx "p" (by simp), eid, hps, hbf] using this,
    k15 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(110, 110)], ["i", "off", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.k15 hp
      simpa only [Q, QN, B, hx "i" (by simp), hx "off" (by simp), hx "p" (by simp), eid, hps, hbf] using this,
    k16 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(112, 119)], ["got", "i"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.k16 hp
      simpa only [Q, QN, B, hx "got" (by simp), hx "i" (by simp), eid, hps, hbf] using this,
    k17 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(113, 113)], ["end"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.k17 hp
      simpa only [Q, QN, B, hx "end" (by simp), eid, hps, hbf] using this,
    k18 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(114, 114)], ["end", "got", "off", "pz"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.k18 hp
      simpa only [Q, QN, B, hx "end" (by simp), hx "got" (by simp), hx "off" (by simp), hx "pz" (by simp), eid, hps, hbf] using this,
    k19 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(115, 119)], ["end", "got", "off", "pz"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.k19 hp
      simpa only [Q, QN, B, hx "end" (by simp), hx "got" (by simp), hx "off" (by simp), hx "pz" (by simp), eid, hps, hbf] using this,
    k20 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(119, 119)], ["got", "r"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.k20 hp
      simpa only [Q, QN, B, hx "got" (by simp), hx "r" (by simp), eid, hps, hbf] using this,
    k21 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(122, 127)], ["end"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.k21 hp
      simpa only [Q, QN, B, hx "end" (by simp), eid, hps, hbf] using this,
    k22 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(127, 127)], ["r"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.k22 hp
      simpa only [Q, QN, B, hx "r" (by simp), eid, hps, hbf] using this,
    a1 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(119, 119), (127, 127), (133, 133), (160, 160), (163, 173)], ["k", "r"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.a1 hp
      simpa only [Q, QN, B, hx "k" (by simp), hx "r" (by simp), eid, hps, hbf] using this,
    a2 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(119, 119), (127, 127), (133, 133), (160, 160), (163, 173)], ["off", "p", "r"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.a2 hp
      simpa only [Q, QN, B, hx "off" (by simp), hx "p" (by simp), hx "r" (by simp), eid, hps, hbf] using this,
    a3 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(119, 119), (127, 127), (133, 133), (160, 160), (163, 173)], ["end", "off", "p", "r", "want"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.a3 hp
      simpa only [Q, QN, B, hx "end" (by simp), hx "off" (by simp), hx "p" (by simp), hx "r" (by simp), hx "want" (by simp), eid, hps, hbf] using this,
    a4 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(119, 119), (127, 127), (133, 133), (160, 160), (163, 173)], ["end", "off", "p", "r", "want"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.a4 hp
      simpa only [Q, QN, B, hx "end" (by simp), hx "off" (by simp), hx "p" (by simp), hx "r" (by simp), hx "want" (by simp), eid, hps, hbf] using this,
    a5 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(164, 173)], ["r"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.a5 hp
      simpa only [Q, QN, B, hx "r" (by simp), eid, hps, hbf] using this,
    o1 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(165, 173)], ["j", "r"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.o1 hp
      simpa only [Q, QN, B, hx "j" (by simp), hx "r" (by simp), eid, hps, hbf] using this,
    o2 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(166, 168)], ["j", "r"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.o2 hp
      simpa only [Q, QN, B, hx "j" (by simp), hx "r" (by simp), eid, hps, hbf] using this,
    o3 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(165, 173)], ["j", "off", "p", "pos"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.o3 hp
      simpa only [Q, QN, B, hx "j" (by simp), hx "off" (by simp), hx "p" (by simp), hx "pos" (by simp), eid, hps, hbf] using this,
    o4 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(167, 167)], ["c", "j", "off", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.o4 hp
      simpa only [Q, QN, B, hx "c" (by simp), hx "j" (by simp), hx "off" (by simp), hx "p" (by simp), eid, hps, hbf] using this,
    o5 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(168, 168)], ["j", "off", "p", "pos"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.o5 hp
      simpa only [Q, QN, B, hx "j" (by simp), hx "off" (by simp), hx "p" (by simp), hx "pos" (by simp), eid, hps, hbf] using this,
    o6 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(173, 173)], ["j", "r"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.o6 hp
      simpa only [Q, QN, B, hx "j" (by simp), hx "r" (by simp), eid, hps, hbf] using this,
    e0 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(174, 174)], ["done", "end", "n", "p", "pos"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.e0 hp
      simpa only [Q, QN, B, hx "done" (by simp), hx "end" (by simp), hx "n" (by simp), hx "p" (by simp), hx "pos" (by simp), eid, hps, hbf] using this,
    e1 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(174, 174)], ["done", "end", "p", "pos"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.e1 hp
      simpa only [Q, QN, B, hx "done" (by simp), hx "end" (by simp), hx "p" (by simp), hx "pos" (by simp), eid, hps, hbf] using this,
    e2 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(175, 190)], ["done", "p", "pos"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.e2 hp
      simpa only [Q, QN, B, hx "done" (by simp), hx "p" (by simp), hx "pos" (by simp), eid, hps, hbf] using this,
    c0 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(176, 202)], ["done", "m", "pos"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.c0 hp
      simpa only [Q, QN, B, hx "done" (by simp), hx "m" (by simp), hx "pos" (by simp), eid, hps, hbf] using this,
    c1 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(186, 196)], ["p", "rh"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.c1 hp
      simpa only [Q, QN, B, hx "p" (by simp), hx "rh" (by simp), eid, hps, hbf] using this,
    c2 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(187, 192)], ["p", "rl"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.c2 hp
      simpa only [Q, QN, B, hx "p" (by simp), hx "rl" (by simp), eid, hps, hbf] using this,
    c15 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(187, 192)], ["rh"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.c15 hp
      simpa only [Q, QN, B, hx "rh" (by simp), eid, hps, hbf] using this,
    c3 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(187, 194)], ["m", "rl"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.c3 hp
      simpa only [Q, QN, B, hx "m" (by simp), hx "rl" (by simp), eid, hps, hbf] using this,
    c4 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(188, 190)], ["hd", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.c4 hp
      simpa only [Q, QN, B, hx "hd" (by simp), hx "p" (by simp), eid, hps, hbf] using this,
    c5 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(189, 191)], ["ln", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.c5 hp
      simpa only [Q, QN, B, hx "ln" (by simp), hx "p" (by simp), eid, hps, hbf] using this,
    c6 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(190, 193)], ["gt", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.c6 hp
      simpa only [Q, QN, B, hx "gt" (by simp), hx "p" (by simp), eid, hps, hbf] using this,
    c7 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(191, 191)], ["gt", "ln", "m", "p", "rh", "rl"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.c7 hp
      simpa only [Q, QN, B, hx "gt" (by simp), hx "ln" (by simp), hx "m" (by simp), hx "p" (by simp), hx "rh" (by simp), hx "rl" (by simp), eid, hps, hbf] using this,
    c8 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(192, 192)], ["gt", "m", "p", "rh", "rl"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.c8 hp
      simpa only [Q, QN, B, hx "gt" (by simp), hx "m" (by simp), hx "p" (by simp), hx "rh" (by simp), hx "rl" (by simp), eid, hps, hbf] using this,
    c9 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(193, 193)], ["gt", "m", "p", "rh", "rl"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.c9 hp
      simpa only [Q, QN, B, hx "gt" (by simp), hx "m" (by simp), hx "p" (by simp), hx "rh" (by simp), hx "rl" (by simp), eid, hps, hbf] using this,
    c10 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(194, 194)], ["m", "p", "rh", "rl"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.c10 hp
      simpa only [Q, QN, B, hx "m" (by simp), hx "p" (by simp), hx "rh" (by simp), hx "rl" (by simp), eid, hps, hbf] using this,
    c11 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(195, 195)], ["m", "p", "rh", "rl"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.c11 hp
      simpa only [Q, QN, B, hx "m" (by simp), hx "p" (by simp), hx "rh" (by simp), hx "rl" (by simp), eid, hps, hbf] using this,
    c12 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(196, 197)], ["m", "rl"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.c12 hp
      simpa only [Q, QN, B, hx "m" (by simp), hx "rl" (by simp), eid, hps, hbf] using this,
    c13 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(196, 196)], ["m", "p", "rc", "rh", "rl"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.c13 hp
      simpa only [Q, QN, B, hx "m" (by simp), hx "p" (by simp), hx "rc" (by simp), hx "rh" (by simp), hx "rl" (by simp), eid, hps, hbf] using this,
    c14 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(197, 197)], ["p", "rc"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.c14 hp
      simpa only [Q, QN, B, hx "p" (by simp), hx "rc" (by simp), eid, hps, hbf] using this,
    sr := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(564, 564)], ["re"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.sr hp
      simpa only [Q, QN, B, hx "re" (by simp), eid, hps, hbf] using this,
    s0 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(565, 650)], ["p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s0 hp
      simpa only [Q, QN, B, hx "p" (by simp), eid, hps, hbf] using this,
    s1 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(566, 650)], ["n"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s1 hp
      simpa only [Q, QN, B, hx "n" (by simp), eid, hps, hbf] using this,
    s2 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(582, 611)], ["got", "n"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s2 hp
      simpa only [Q, QN, B, hx "got" (by simp), hx "n" (by simp), eid, hps, hbf] using this,
    s3 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(585, 609)], ["got", "n"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s3 hp
      simpa only [Q, QN, B, hx "got" (by simp), hx "n" (by simp), eid, hps, hbf] using this,
    s4 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(585, 606)], ["rc"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s4 hp
      simpa only [Q, QN, B, hx "rc" (by simp), eid, hps, hbf] using this,
    s5 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(583, 606), (608, 610)], ["p", "rc"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s5 hp
      simpa only [Q, QN, B, hx "p" (by simp), hx "rc" (by simp), eid, hps, hbf] using this,
    s6 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(607, 607)], ["p", "rc"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s6 hp
      simpa only [Q, QN, B, hx "p" (by simp), hx "rc" (by simp), eid, hps, hbf] using this,
    s7 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(582, 603), (610, 613)], ["got", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s7 hp
      simpa only [Q, QN, B, hx "got" (by simp), hx "p" (by simp), eid, hps, hbf] using this,
    s8 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(604, 609)], ["got", "gt", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s8 hp
      simpa only [Q, QN, B, hx "got" (by simp), hx "gt" (by simp), hx "p" (by simp), eid, hps, hbf] using this,
    s9 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(586, 605)], ["p", "rh"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s9 hp
      simpa only [Q, QN, B, hx "p" (by simp), hx "rh" (by simp), eid, hps, hbf] using this,
    s10 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(587, 602)], ["p", "rh", "rl"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s10 hp
      simpa only [Q, QN, B, hx "p" (by simp), hx "rh" (by simp), hx "rl" (by simp), eid, hps, hbf] using this,
    s31 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(587, 602)], ["rh"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s31 hp
      simpa only [Q, QN, B, hx "rh" (by simp), eid, hps, hbf] using this,
    s11 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(588, 588)], ["rl", "t"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s11 hp
      simpa only [Q, QN, B, hx "rl" (by simp), hx "t" (by simp), eid, hps, hbf] using this,
    s12 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(589, 589)], ["got", "n", "rl", "t"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s12 hp
      simpa only [Q, QN, B, hx "got" (by simp), hx "n" (by simp), hx "rl" (by simp), hx "t" (by simp), eid, hps, hbf] using this,
    s13 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(590, 609)], ["got", "n", "rl", "t"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s13 hp
      simpa only [Q, QN, B, hx "got" (by simp), hx "n" (by simp), hx "rl" (by simp), hx "t" (by simp), eid, hps, hbf] using this,
    s14 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(592, 600)], ["hd", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s14 hp
      simpa only [Q, QN, B, hx "hd" (by simp), hx "p" (by simp), eid, hps, hbf] using this,
    s15 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(593, 601)], ["ln", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s15 hp
      simpa only [Q, QN, B, hx "ln" (by simp), hx "p" (by simp), eid, hps, hbf] using this,
    s16 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(594, 603)], ["gt", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s16 hp
      simpa only [Q, QN, B, hx "gt" (by simp), hx "p" (by simp), eid, hps, hbf] using this,
    s17 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(595, 599)], ["i", "t"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s17 hp
      simpa only [Q, QN, B, hx "i" (by simp), hx "t" (by simp), eid, hps, hbf] using this,
    s18 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(596, 598)], ["i", "t"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s18 hp
      simpa only [Q, QN, B, hx "i" (by simp), hx "t" (by simp), eid, hps, hbf] using this,
    s19 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(600, 609)], ["i", "t"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s19 hp
      simpa only [Q, QN, B, hx "i" (by simp), hx "t" (by simp), eid, hps, hbf] using this,
    s20 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(595, 609)], ["got", "gt", "i", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s20 hp
      simpa only [Q, QN, B, hx "got" (by simp), hx "gt" (by simp), hx "i" (by simp), hx "p" (by simp), eid, hps, hbf] using this,
    s21 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(597, 597)], ["c", "gt", "i", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s21 hp
      simpa only [Q, QN, B, hx "c" (by simp), hx "gt" (by simp), hx "i" (by simp), hx "p" (by simp), eid, hps, hbf] using this,
    s22 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(598, 598)], ["got", "gt", "i", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s22 hp
      simpa only [Q, QN, B, hx "got" (by simp), hx "gt" (by simp), hx "i" (by simp), hx "p" (by simp), eid, hps, hbf] using this,
    s23 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(601, 601)], ["gt", "ln", "p", "rh", "rl", "t"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s23 hp
      simpa only [Q, QN, B, hx "gt" (by simp), hx "ln" (by simp), hx "p" (by simp), hx "rh" (by simp), hx "rl" (by simp), hx "t" (by simp), eid, hps, hbf] using this,
    s24 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(602, 602)], ["gt", "p", "rh", "rl", "t"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s24 hp
      simpa only [Q, QN, B, hx "gt" (by simp), hx "p" (by simp), hx "rh" (by simp), hx "rl" (by simp), hx "t" (by simp), eid, hps, hbf] using this,
    s25 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(603, 603)], ["gt", "p", "rh", "rl", "t"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s25 hp
      simpa only [Q, QN, B, hx "gt" (by simp), hx "p" (by simp), hx "rh" (by simp), hx "rl" (by simp), hx "t" (by simp), eid, hps, hbf] using this,
    s26 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(604, 604)], ["p", "rh", "rl", "t"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s26 hp
      simpa only [Q, QN, B, hx "p" (by simp), hx "rh" (by simp), hx "rl" (by simp), hx "t" (by simp), eid, hps, hbf] using this,
    s27 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(604, 609)], ["gt", "p", "t"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s27 hp
      simpa only [Q, QN, B, hx "gt" (by simp), hx "p" (by simp), hx "t" (by simp), eid, hps, hbf] using this,
    s28 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(605, 606)], ["rl", "t"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s28 hp
      simpa only [Q, QN, B, hx "rl" (by simp), hx "t" (by simp), eid, hps, hbf] using this,
    s29 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(605, 605)], ["p", "rh", "rl", "t"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s29 hp
      simpa only [Q, QN, B, hx "p" (by simp), hx "rh" (by simp), hx "rl" (by simp), hx "t" (by simp), eid, hps, hbf] using this,
    s30 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(606, 606)], ["p", "rc"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.s30 hp
      simpa only [Q, QN, B, hx "p" (by simp), hx "rc" (by simp), eid, hps, hbf] using this,
    w0 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(218, 446)], ["n"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w0 hp
      simpa only [Q, QN, B, hx "n" (by simp), eid, hps, hbf] using this,
    w1 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(221, 222)], ["i", "n"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w1 hp
      simpa only [Q, QN, B, hx "i" (by simp), hx "n" (by simp), eid, hps, hbf] using this,
    w2 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(226, 226)], ["cm"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w2 hp
      simpa only [Q, QN, B, hx "cm" (by simp), eid, hps, hbf] using this,
    w3 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(227, 227)], ["cm", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w3 hp
      simpa only [Q, QN, B, hx "cm" (by simp), hx "p" (by simp), eid, hps, hbf] using this,
    w4 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(228, 446)], ["cm", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w4 hp
      simpa only [Q, QN, B, hx "cm" (by simp), hx "p" (by simp), eid, hps, hbf] using this,
    w5 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(328, 440)], ["done", "n"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w5 hp
      simpa only [Q, QN, B, hx "done" (by simp), hx "n" (by simp), eid, hps, hbf] using this,
    w6 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(329, 436)], ["done", "n"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w6 hp
      simpa only [Q, QN, B, hx "done" (by simp), hx "n" (by simp), eid, hps, hbf] using this,
    w7 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(351, 366), (411, 424)], ["ln", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w7 hp
      simpa only [Q, QN, B, hx "ln" (by simp), hx "p" (by simp), eid, hps, hbf] using this,
    w8 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(351, 366), (411, 436)], ["ln"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w8 hp
      simpa only [Q, QN, B, hx "ln" (by simp), eid, hps, hbf] using this,
    w9 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(352, 366), (411, 436)], ["ln", "room"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w9 hp
      simpa only [Q, QN, B, hx "ln" (by simp), hx "room" (by simp), eid, hps, hbf] using this,
    w10 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(353, 353)], ["need"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w10 hp
      simpa only [Q, QN, B, hx "need" (by simp), eid, hps, hbf] using this,
    w11 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(354, 354)], ["n", "need"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w11 hp
      simpa only [Q, QN, B, hx "n" (by simp), hx "need" (by simp), eid, hps, hbf] using this,
    w12 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(355, 366), (411, 436)], ["n", "need"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w12 hp
      simpa only [Q, QN, B, hx "n" (by simp), hx "need" (by simp), eid, hps, hbf] using this,
    w13 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(357, 366), (411, 435)], ["p", "rc"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w13 hp
      simpa only [Q, QN, B, hx "p" (by simp), hx "rc" (by simp), eid, hps, hbf] using this,
    w14 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(358, 358)], ["mg"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w14 hp
      simpa only [Q, QN, B, hx "mg" (by simp), eid, hps, hbf] using this,
    w15 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(359, 363)], ["mg", "n", "rc"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w15 hp
      simpa only [Q, QN, B, hx "mg" (by simp), hx "n" (by simp), hx "rc" (by simp), eid, hps, hbf] using this,
    w16 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(360, 363)], ["p", "rh"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w16 hp
      simpa only [Q, QN, B, hx "p" (by simp), hx "rh" (by simp), eid, hps, hbf] using this,
    w17 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(361, 363)], ["lt", "rc", "rh"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w17 hp
      simpa only [Q, QN, B, hx "lt" (by simp), hx "rc" (by simp), hx "rh" (by simp), eid, hps, hbf] using this,
    w18 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(362, 363)], ["lf", "lt", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w18 hp
      simpa only [Q, QN, B, hx "lf" (by simp), hx "lt" (by simp), hx "p" (by simp), eid, hps, hbf] using this,
    w19 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(363, 363)], ["lf", "n"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w19 hp
      simpa only [Q, QN, B, hx "lf" (by simp), hx "n" (by simp), eid, hps, hbf] using this,
    w20 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(364, 366), (411, 435)], ["lf", "lt", "mg", "n", "p", "rc"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w20 hp
      simpa only [Q, QN, B, hx "lf" (by simp), hx "lt" (by simp), hx "mg" (by simp), hx "n" (by simp), hx "p" (by simp), hx "rc" (by simp), eid, hps, hbf] using this,
    w21 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(364, 366), (411, 429)], ["lf", "lt", "mg", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w21 hp
      simpa only [Q, QN, B, hx "lf" (by simp), hx "lt" (by simp), hx "mg" (by simp), hx "p" (by simp), eid, hps, hbf] using this,
    w22 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(411, 436)], ["mg", "need", "rc", "room"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w22 hp
      simpa only [Q, QN, B, hx "mg" (by simp), hx "need" (by simp), hx "rc" (by simp), hx "room" (by simp), eid, hps, hbf] using this,
    w23 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(412, 412)], ["done", "k", "n"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w23 hp
      simpa only [Q, QN, B, hx "done" (by simp), hx "k" (by simp), hx "n" (by simp), eid, hps, hbf] using this,
    w24 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(413, 413)], ["done", "k", "n", "room"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w24 hp
      simpa only [Q, QN, B, hx "done" (by simp), hx "k" (by simp), hx "n" (by simp), hx "room" (by simp), eid, hps, hbf] using this,
    w25 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(414, 414)], ["done", "k", "n", "room"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w25 hp
      simpa only [Q, QN, B, hx "done" (by simp), hx "k" (by simp), hx "n" (by simp), hx "room" (by simp), eid, hps, hbf] using this,
    w26 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(415, 436)], ["done", "k", "n", "room"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w26 hp
      simpa only [Q, QN, B, hx "done" (by simp), hx "k" (by simp), hx "n" (by simp), hx "room" (by simp), eid, hps, hbf] using this,
    w27 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(416, 424)], ["hd", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w27 hp
      simpa only [Q, QN, B, hx "hd" (by simp), hx "p" (by simp), eid, hps, hbf] using this,
    w28 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(417, 425)], ["gt", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w28 hp
      simpa only [Q, QN, B, hx "gt" (by simp), hx "p" (by simp), eid, hps, hbf] using this,
    w29 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(418, 423)], ["i", "k"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w29 hp
      simpa only [Q, QN, B, hx "i" (by simp), hx "k" (by simp), eid, hps, hbf] using this,
    w30 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(419, 422)], ["i", "k"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w30 hp
      simpa only [Q, QN, B, hx "i" (by simp), hx "k" (by simp), eid, hps, hbf] using this,
    w31 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(424, 436)], ["i", "k"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w31 hp
      simpa only [Q, QN, B, hx "i" (by simp), hx "k" (by simp), eid, hps, hbf] using this,
    w32 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(418, 424)], ["gt", "hd", "i", "ln", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w32 hp
      simpa only [Q, QN, B, hx "gt" (by simp), hx "hd" (by simp), hx "i" (by simp), hx "ln" (by simp), hx "p" (by simp), eid, hps, hbf] using this,
    w33 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(418, 436)], ["done", "gt", "i", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w33 hp
      simpa only [Q, QN, B, hx "done" (by simp), hx "gt" (by simp), hx "i" (by simp), hx "p" (by simp), eid, hps, hbf] using this,
    w34 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(420, 420)], ["c", "done", "i"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w34 hp
      simpa only [Q, QN, B, hx "c" (by simp), hx "done" (by simp), hx "i" (by simp), eid, hps, hbf] using this,
    w35 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(421, 421)], ["c", "done", "hd", "i", "ln", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w35 hp
      simpa only [Q, QN, B, hx "c" (by simp), hx "done" (by simp), hx "hd" (by simp), hx "i" (by simp), hx "ln" (by simp), hx "p" (by simp), eid, hps, hbf] using this,
    w36 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(422, 422)], ["c", "done", "gt", "hd", "i", "ln", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w36 hp
      simpa only [Q, QN, B, hx "c" (by simp), hx "done" (by simp), hx "gt" (by simp), hx "hd" (by simp), hx "i" (by simp), hx "ln" (by simp), hx "p" (by simp), eid, hps, hbf] using this,
    w37 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(425, 425)], ["gt", "k", "lf", "lt", "mg", "p", "rc"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w37 hp
      simpa only [Q, QN, B, hx "gt" (by simp), hx "k" (by simp), hx "lf" (by simp), hx "lt" (by simp), hx "mg" (by simp), hx "p" (by simp), hx "rc" (by simp), eid, hps, hbf] using this,
    w38 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(426, 436)], ["gt", "k", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w38 hp
      simpa only [Q, QN, B, hx "gt" (by simp), hx "k" (by simp), hx "p" (by simp), eid, hps, hbf] using this,
    w39 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(426, 426)], ["k", "lf", "lt", "mg", "p", "rc"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w39 hp
      simpa only [Q, QN, B, hx "k" (by simp), hx "lf" (by simp), hx "lt" (by simp), hx "mg" (by simp), hx "p" (by simp), hx "rc" (by simp), eid, hps, hbf] using this,
    w40 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(427, 427)], ["k", "lf", "lt", "mg", "p", "rc"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w40 hp
      simpa only [Q, QN, B, hx "k" (by simp), hx "lf" (by simp), hx "lt" (by simp), hx "mg" (by simp), hx "p" (by simp), hx "rc" (by simp), eid, hps, hbf] using this,
    w41 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(428, 428)], ["k", "lf", "lt", "mg", "p", "rc", "rl"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w41 hp
      simpa only [Q, QN, B, hx "k" (by simp), hx "lf" (by simp), hx "lt" (by simp), hx "mg" (by simp), hx "p" (by simp), hx "rc" (by simp), hx "rl" (by simp), eid, hps, hbf] using this,
    w42 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(429, 429)], ["k", "lf", "lt", "mg", "p", "rc"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w42 hp
      simpa only [Q, QN, B, hx "k" (by simp), hx "lf" (by simp), hx "lt" (by simp), hx "mg" (by simp), hx "p" (by simp), hx "rc" (by simp), eid, hps, hbf] using this,
    w43 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(431, 431)], ["k", "lf", "lt", "mg", "p", "rc"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w43 hp
      simpa only [Q, QN, B, hx "k" (by simp), hx "lf" (by simp), hx "lt" (by simp), hx "mg" (by simp), hx "p" (by simp), hx "rc" (by simp), eid, hps, hbf] using this,
    w44 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(432, 434)], ["mg", "p", "rh"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w44 hp
      simpa only [Q, QN, B, hx "mg" (by simp), hx "p" (by simp), hx "rh" (by simp), eid, hps, hbf] using this,
    w45 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(432, 432)], ["k", "lf", "lt", "mg", "p", "rc"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w45 hp
      simpa only [Q, QN, B, hx "k" (by simp), hx "lf" (by simp), hx "lt" (by simp), hx "mg" (by simp), hx "p" (by simp), hx "rc" (by simp), eid, hps, hbf] using this,
    w46 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(433, 434)], ["ns", "rc", "rh"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w46 hp
      simpa only [Q, QN, B, hx "ns" (by simp), hx "rc" (by simp), hx "rh" (by simp), eid, hps, hbf] using this,
    w47 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(433, 433)], ["k", "lf", "lt", "mg", "p", "rc"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w47 hp
      simpa only [Q, QN, B, hx "k" (by simp), hx "lf" (by simp), hx "lt" (by simp), hx "mg" (by simp), hx "p" (by simp), hx "rc" (by simp), eid, hps, hbf] using this,
    w48 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(434, 434)], ["k", "lf", "lt", "mg", "p", "rc"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w48 hp
      simpa only [Q, QN, B, hx "k" (by simp), hx "lf" (by simp), hx "lt" (by simp), hx "mg" (by simp), hx "p" (by simp), hx "rc" (by simp), eid, hps, hbf] using this,
    w49 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(435, 435)], ["mg", "p", "rc"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.w49 hp
      simpa only [Q, QN, B, hx "mg" (by simp), hx "p" (by simp), hx "rc" (by simp), eid, hps, hbf] using this,
    v1 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(261, 270), (276, 281)], ["p", "rc"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.v1 hp
      simpa only [Q, QN, B, hx "p" (by simp), hx "rc" (by simp), eid, hps, hbf] using this,
    v2 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(277, 281)], ["rc"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.v2 hp
      simpa only [Q, QN, B, hx "rc" (by simp), eid, hps, hbf] using this,
    v3 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(278, 281)], ["p", "rh"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.v3 hp
      simpa only [Q, QN, B, hx "p" (by simp), hx "rh" (by simp), eid, hps, hbf] using this,
    v4 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(279, 281)], ["ns", "rc", "rh"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.v4 hp
      simpa only [Q, QN, B, hx "ns" (by simp), hx "rc" (by simp), hx "rh" (by simp), eid, hps, hbf] using this,
    v5 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(280, 281)], ["ns", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.v5 hp
      simpa only [Q, QN, B, hx "ns" (by simp), hx "p" (by simp), eid, hps, hbf] using this,
    v6 := fun hr => by
      obtain ⟨hp, hx⟩ := keepL_use (hch ([(281, 281)], ["ns", "p"]) (by decide)) hr s.g (s.cpu k) v
      have := hk.v6 hp
      simpa only [Q, QN, B, hx "ns" (by simp), hx "p" (by simp), eid, hps, hbf] using this
  }

/-! ## Two CPUs on one pipe -/

/-- Of every pc where a CPU acts by its pc: a stake in its `p`; in a
section, `l` is `p`; a section of the file read holds the call mutex, a
write's holds it when `cm` does, where `cm` follows `p`; the socket's
read is of pipe 2; the file reader's hold of the call mutex is of pipe
1. -/
def actOK (pc : Nat) : Bool :=
  !actPc pc || deadPc pc ||
  (stkP pc &&
   (!heldPc pc || lpPc pc) &&
   (!heldPc pc || !inR [(54, 213)] pc || heldCPc pc) &&
   (!heldPc pc || !inR [(216, 447)] pc || (heldCmPc pc && inR [(228, 446)] pc)) &&
   (!heldPc pc || !inR [(564, 650)] pc || inR [(565, 650)] pc) &&
   (heldPc pc || inR [(55, 211)] pc))

set_option maxRecDepth 100000 in
theorem act_table : (List.range 660).all actOK = true := by decide +kernel

/-- The maker's stores: its stake in `np`, as its maker. -/
def mkOK (pc : Nat) : Bool := !inR [(10, 15)] pc || (stkN pc && mKd pc == .v "np")

set_option maxRecDepth 100000 in
theorem mk_table : (List.range 20).all mkOK = true := by decide +kernel

theorem act_ok {pc : Nat} (ha : actPc pc = true) (hal : deadPc pc = false) :
    stkP pc = true ∧ (heldPc pc = true → lpPc pc = true) ∧
    (heldPc pc = true → inR [(54, 213)] pc = true → heldCPc pc = true) ∧
    (heldPc pc = true → inR [(216, 447)] pc = true → heldCmPc pc = true ∧ inR [(228, 446)] pc = true) ∧
    (heldPc pc = true → inR [(564, 650)] pc = true → inR [(565, 650)] pc = true) ∧
    (heldPc pc = false → inR [(55, 211)] pc = true) := by
  have hlt : pc < 660 := by
    simp only [actPc, inR, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at ha
    omega
  have := List.all_eq_true.1 act_table pc (List.mem_range.2 hlt)
  simp only [actOK, ha, hal, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := this
  refine ⟨h1, fun hh => ?_, fun hh hr => ?_, fun hh hr => ?_, fun hh hr => ?_, fun hh => ?_⟩
  · simpa [hh] using h2
  · simpa [hh, hr] using h3
  · simpa [hh, hr] using h4
  · simpa [hh, hr] using h5
  · simpa [hh] using h6

theorem mk_ok' {pc : Nat} (h : inR [(10, 15)] pc = true) : stkN pc = true ∧ mKd pc = .v "np" := by
  have hlt : pc < 20 := by
    simp only [inR, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true,
      decide_eq_true_eq] at h
    omega
  have := List.all_eq_true.1 mk_table pc (List.mem_range.2 hlt)
  simp only [mkOK, h, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
  exact this

theorem act_stake {c : Cpu} (hl : LocOK c) (hal : deadPc c.pc = false) {P : Nat} (h : act c P) :
    (view c).stake P ∧ ((view c).mkr = P ∨ (actPc c.pc = true ∧ c.l "p" = P)) := by
  rcases h with ⟨hr, e⟩ | ⟨ha, e⟩
  · obtain ⟨hs, hm⟩ := mk_ok' hr
    rw [← e]
    exact ⟨stkN_stake hl hs, Or.inl (show (mKd c.pc).eval c = _ by rw [hm]; rfl)⟩
  · rw [← e]
    exact ⟨stkP_stake hl (act_ok ha hal).1, Or.inr ⟨ha, rfl⟩⟩

/-- A CPU acting by its pc on pipe 1 holds its call mutex. -/
theorem act_holdsC (hR : RI s) (x : Fin n) (ha : actPc (s.cpu x).pc = true)
    (hal : deadPc (s.cpu x).pc = false) (h1 : (s.cpu x).l "p" = 1) : holdingC (s.cpu x) := by
  obtain ⟨-, -, hF, hW, hS, hC⟩ := act_ok ha hal
  have hs := hR.sec x
  by_cases hh : heldPc (s.cpu x).pc = true
  · have hops : inR [(54, 213)] (s.cpu x).pc = true ∨ inR [(216, 447)] (s.cpu x).pc = true ∨
        inR [(564, 650)] (s.cpu x).pc = true := by
      simp only [actPc, hh, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true] at ha
      rcases ha with ha | ⟨-, ha⟩
      · sub_rng
      · sub_rng
    rcases hops with ho | ho | ho
    · exact Or.inl (hF hh ho)
    · obtain ⟨hcm, hr⟩ := hW hh ho
      rcases hs.w4 hr with ⟨e, -⟩ | ⟨-, e⟩
      · exact Or.inr (Or.inl ⟨hcm, by omega⟩)
      · exact absurd h1 e
    · exact absurd (hs.s0 (hS hh ho)) (by omega)
  · simp only [actPc, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true] at ha hh
    rcases ha with ⟨e, -⟩ | ⟨e, -⟩
    · rw [hh] at e; cases e
    · exact Or.inl e

/-- **Two CPUs never act on one pipe**: a maker is alone with its pipe;
two sections of one pipe's lock are one CPU's; the file reader holds
pipe 1's call mutex, and so does every section of pipe 1. -/
theorem act_excl (hI : Inv s) (hJ : J s) (hR : RI s) {c k : Fin n} (hck : c ≠ k) {P : Nat}
    (hc : act (s.cpu c) P) (hk : act (s.cpu k) P) : False := by
  obtain ⟨sc, kc⟩ := act_stake (hJ.loc c) (hI.cpu c).alive hc
  obtain ⟨sk, kk⟩ := act_stake (hJ.loc k) (hI.cpu k).alive hk
  rcases kc with e | ⟨ac, ec⟩
  · exact (hJ.alone c P sc.1 (Or.inr e)).1 k (Ne.symm hck) sk
  rcases kk with e | ⟨ak, ek⟩
  · exact (hJ.alone k P sk.1 (Or.inr e)).1 c hck sc
  have okc := act_ok ac (hI.cpu c).alive
  have okk := act_ok ak (hI.cpu k).alive
  by_cases hhc : heldPc (s.cpu c).pc = true <;> by_cases hhk : heldPc (s.cpu k).pc = true
  · exact hck (mutex_l hI c k (Or.inl hhc) (Or.inl hhk)
      (by rw [(hI.cpu c).lp (okc.2.1 hhc), (hI.cpu k).lp (okk.2.1 hhk), ec, ek]))
  all_goals
    have h1 : P = 1 := by
      first
        | (rw [← ec]; exact (hR.sec c).f0 (okc.2.2.2.2.2 (by simpa using hhc)))
        | (rw [← ek]; exact (hR.sec k).f0 (okk.2.2.2.2.2 (by simpa using hhk)))
    have hcC := act_holdsC hR c ac (hI.cpu c).alive (by rw [ec, h1])
    have hkC := act_holdsC hR k ak (hI.cpu k).alive (by rw [ek, h1])
    have e1 := (hI.cpu c).holdsC hcC
    have e2 := (hI.cpu k).holdsC hkC
    rw [ec] at e1; rw [ek] at e2
    exact hck (Fin.ext (by rw [← hI.ids c, ← hI.ids k]; omega))

theorem pcell_inj {P Q : Nat} {w : String} {i : Nat} (h1 : pcell P w i) (h2 : pcell Q w i) :
    P = Q := by
  unfold pcell at h1 h2
  rcases h1 with ⟨hw1, e1⟩ | ⟨hw1, e1⟩ | ⟨hw1, e1⟩ | ⟨hw1, e1⟩ <;>
    rcases h2 with ⟨hw2, e2⟩ | ⟨hw2, e2⟩ | ⟨hw2, e2⟩ | ⟨hw2, e2⟩ <;>
    first
      | omega
      | (exfalso; subst hw2; simp at hw1)
      | (exfalso; subst hw1; simp at hw2)
      | (exfalso; rcases hw1 with e | e | e | e | e | e <;> rcases hw2 with f | f | f | f | f | f <;>
          (subst e; simp at f))
      | (exfalso; rcases hw1 with e | e | e | e | e | e <;> rcases hw2 with f | f <;>
          (subst e; simp at f))
      | (exfalso; rcases hw2 with e | e | e | e | e | e <;> rcases hw1 with f | f <;>
          (subst e; simp at f))

theorem pcell_not_buf {P : Nat} {w : String} {i : Nat} (h : pcell P w i)
    (hb : w = "rbuf" ∨ w = "ubuf" ∨ w = "wbuf") : False := by
  unfold pcell at h
  rcases hb with e | e | e <;> subst e <;> simp at h

theorem foot_ringWord {c : Cpu} {w : String} {i : Nat} (h : foot c w i) : ringWord w = true := by
  rcases h with ⟨P, -, hc⟩ | ⟨hb, -⟩
  · unfold pcell at hc
    rcases hc with ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩
    · rcases hw with e | e | e | e | e | e <;> subst e <;> rfl
    · subst hw; rfl
    · subst hw; rfl
    · rcases hw with e | e <;> subst e <;> rfl
  · rcases hb with e | e | e <;> subst e <;> rfl

theorem foot_excl (hI : Inv s) (hJ : J s) (hR : RI s) {c k : Fin n} (hck : c ≠ k) {w : String}
    {i : Nat} (hk : foot (s.cpu k) w i) : ¬ foot (s.cpu c) w i := by
  intro hc
  rcases hk with ⟨P, ak, ck⟩ | ⟨bk, ik⟩
  · rcases hc with ⟨Q, ac, cc⟩ | ⟨bc, -⟩
    · rw [pcell_inj cc ck] at ac
      exact act_excl hI hJ hR hck ac ak
    · exact pcell_not_buf ck bc
  · rcases hc with ⟨Q, -, cc⟩ | ⟨-, ic⟩
    · exact pcell_not_buf cc bk
    · exact hck (Fin.ext (by have := hI.ids c; have := hI.ids k; omega))

/-- A CPU in a window acts on the pipe. -/
def dirtyOK (pc : Nat) : Bool :=
  !inR [(191, 197), (425, 429), (431, 435), (601, 606)] pc || actPc pc

set_option maxRecDepth 100000 in
theorem dirty_table : (List.range 660).all dirtyOK = true := by decide +kernel

theorem dirty_act {c : Cpu} {P : Nat} (h : dirtyOn c P) : act c P := by
  rcases h with ⟨e, hr⟩ | ⟨e, hr⟩
  · exact Or.inl ⟨by sub_rng, e⟩
  · have hlt : c.pc < 660 := by sub_rng
    have := List.all_eq_true.1 dirty_table c.pc (List.mem_range.2 hlt)
    simp only [dirtyOK, hr, Bool.not_true, Bool.false_or] at this
    exact Or.inr ⟨this, e⟩

/-- **A CPU acting on a pipe outside a window has it clean.** -/
theorem RI.clean_act (hI : Inv s) (hJ : J s) (hR : RI s) (hD : Ids s) (k : Fin n) {P : Nat}
    (ha : act (s.cpu k) P) (hnd : ¬ dirtyOn (s.cpu k) P) : PSOK (ps s.g P) := by
  have hz := (act_stake (hJ.loc k) (hI.cpu k).alive ha).1.1
  have hle : P ≤ NP := by
    rcases ha with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [← e] <;>
      exact hD.loc k _ (by simp [idLocals])
  refine hR.clean P hz hle (fun c hd => ?_)
  by_cases hck : c = k
  · rw [hck] at hd; exact hnd hd
  · exact act_excl hI hJ hR hck (dirty_act hd) ha

/-- **A step that writes cells of pipe `P`.** It keeps the invariant if
it writes only what its CPU's footprint has, leaves every other pipe's
cells and window as they were, keeps its CPU's facts, and leaves `P`
clean if it leaves it outside every window. -/
theorem RI.write (hI : Inv s) (hJ : J s) (hR : RI s) (hD : Ids s) (k : Fin n) (c' : Cpu)
    (g' : Store) (P : Nat)
    (hw : ∀ w i, ringWord w = true → ¬ foot (s.cpu k) w i → g' w i = s.g w i)
    (hq : ∀ q, q ≠ P → (∀ w i, pcell q w i → g' w i = s.g w i) ∧
      (dirtyOn (s.cpu k) q → dirtyOn c' q))
    (hown : SecOK g' c')
    (hP : P ≠ 0 → P ≤ NP → (∀ c, c ≠ k → ¬ dirtyOn (s.cpu c) P) → ¬ dirtyOn c' P →
      PSOK (ps g' P)) :
    RI { s with g := g', cpu := upd s.cpu k c' } where
  sec := fun c => by
    by_cases hck : c = k
    · subst hck; simpa [upd_same] using hown
    · simp only [upd_ne _ _ _ _ hck]
      exact (hR.sec c).frame (hI.cpu c).alive (hD.loc c _ (by simp [idLocals]))
        (hD.loc c _ (by simp [idLocals]))
        (fun w i hf => hw w i (foot_ringWord hf) (foot_excl hI hJ hR (Ne.symm hck) hf))
  clean := fun p hp hp2 hnd => by
    have hoth : ∀ c, c ≠ k → ¬ dirtyOn (s.cpu c) p := fun c hck hdc =>
      hnd c (by simpa [upd_ne _ _ _ _ hck] using hdc)
    have hk' : ¬ dirtyOn c' p := fun hdc => by
      refine hnd k ?_
      show dirtyOn (upd s.cpu k c' k) p
      rw [upd_same]; exact hdc
    by_cases hpP : p = P
    · subst hpP; exact hP hp hp2 hoth hk'
    · obtain ⟨hcells, hdk⟩ := hq p hpP
      have hpre : ∀ c, ¬ dirtyOn (s.cpu c) p := fun c hdc => by
        by_cases hck : c = k
        · rw [hck] at hdc; exact hk' (hdk hdc)
        · exact hoth c hck hdc
      show PSOK (ps g' p)
      rw [ps_congr (by unfold NP at hp2; omega) hcells]
      exact hR.clean p hp hp2 hpre

end Files.Pipe2
