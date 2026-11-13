-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Sem

/-!
# lib/string.lean

Five of lib/string.h's six routines, written in model/Lang.lean and
printed to lib/string.c by string_gen.lean: `memcpy`, `memset`,
`memcmp`, `strlen` and `strncmp`. They were lib/string.c's, trusted,
and run from the first lines of boot. The sixth, `strstr`, is
lib/strstr.c, trusted still: it returns a `char *` into a string it
is given as `const char *`, and the printer has no cast that drops a
qualifier (model/Print.lean's `Ctx.convert` is fixed, and `-Werror`
rejects the implicit conversion), so its signature cannot be printed
as the header declares it.

The model's word: `mbyte` at an address is the byte there. Every
routine reads and writes memory only through it, one byte an
instruction; an address is a number, and an address plus one is the
next byte in both the model and the C. Each routine's other words
are its locals.

The routines take no lock and run on whatever memory their caller
names; the caller owns it for the call (C's contract for these
functions). So their theorems are of one CPU running one of them
from its first instruction to its last (lib/string_run.lean): what
is written is exactly the range named, what is read lies inside the
ranges named (inside the string and its terminator, for the readers
of strings), and the value returned is the routine's of the bytes.

Two encodings. `memset`'s `c` is an `int` in the C and a number
here, and the byte stored is `c % 256` in both (the C's `(c) %
(256)` is negative for a negative `c`, and the conversion to
`uint8_t` takes it modulo 256 again). `memcmp` and `strncmp` return
an `int` that is zero, one or minus one; the model's value of an int
is its 32 bits read unsigned, so minus one is 2^32 - 1 (`NEG1`).
Only the sign is C's contract, and every caller in the tree tests
the result against zero.
-/

set_option warningAsError true

namespace Lib.Str
open Model

/-- A statement list as a sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

def v (x : String) : Expr := .var x

/-- The byte at an address. -/
def byteAt (a : Expr) : Ref := Ref.at "mbyte" a

/-- An int's minus one, as the model holds an int: its bits. -/
def NEG1 : Expr := .sym "-1" 4294967295

/-- `x = x + 1`. -/
def inc (x : String) : Stmt := .assign x (.add (v x) (.lit 1))

/-- `memcpy(dst, src, n)`: `n` bytes from `src` to `dst`, one at a
time from the first; returns `dst`. -/
def memcpyS : Stmt := seqs [
  .assign "d" (v "dst"),
  .assign "sp" (v "src"),
  .«while» (.ne (v "n") (.lit 0)) (seqs [
    .load "mb" (byteAt (v "sp")),
    .store (byteAt (v "d")) (v "mb"),
    inc "d", inc "sp",
    .assign "n" (.sub (v "n") (.lit 1))])]

/-- `memset(dst, c, n)`: `n` bytes of `c % 256` at `dst`; returns
`dst`. -/
def memsetS : Stmt := seqs [
  .assign "d" (v "dst"),
  .«while» (.ne (v "n") (.lit 0)) (seqs [
    .store (byteAt (v "d")) (.mod (v "c") (.lit 256)),
    inc "d",
    .assign "n" (.sub (v "n") (.lit 1))])]

/-- The sign of two differing bytes, as an int. -/
def signS (x y : String) : Stmt :=
  .ite (.lt (v x) (v y)) (.assign "r" NEG1) (.assign "r" (.lit 1))

/-- `r = memcmp(a, b, n)`: the first of `n` byte pairs that differ
decides, by which byte is the smaller; zero if none does. -/
def memcmpS : Stmt := .block (seqs [
  .assign "x" (v "a"),
  .assign "y" (v "b"),
  .assign "r" (.lit 0),
  .«while» (.ne (v "n") (.lit 0)) (seqs [
    .load "xb" (byteAt (v "x")),
    .load "yb" (byteAt (v "y")),
    .ite (.ne (v "xb") (v "yb")) (seqs [signS "xb" "yb", .ret]) .skip,
    inc "x", inc "y",
    .assign "n" (.sub (v "n") (.lit 1))])])

/-- `n = strlen(str)`: the bytes before the first NUL. -/
def strlenS : Stmt := seqs [
  .assign "p" (v "str"),
  .load "pb" (byteAt (v "p")),
  .«while» (.ne (v "pb") (.lit 0)) (seqs [
    inc "p",
    .load "pb" (byteAt (v "p"))]),
  .assign "n" (.sub (v "p") (v "str"))]

/-- `r = strncmp(a, b, n)`: as `memcmp`, ending also after a NUL
both strings have at the same place. -/
def strncmpS : Stmt := .block (seqs [
  .assign "sx" (v "a"),
  .assign "sy" (v "b"),
  .assign "r" (.lit 0),
  .«while» (.ne (v "n") (.lit 0)) (seqs [
    .load "xb" (byteAt (v "sx")),
    .load "yb" (byteAt (v "sy")),
    .ite (.ne (v "xb") (v "yb")) (seqs [signS "xb" "yb", .ret]) .skip,
    .ite (.eq (v "xb") (.lit 0)) .ret .skip,
    inc "sx", inc "sy",
    .assign "n" (.sub (v "n") (.lit 1))])])

end Lib.Str
