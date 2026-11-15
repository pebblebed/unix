-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Seq

/-!
# devices/pci/pci.lean

The arithmetic of PCI configuration access by ports (mechanism 1) and
of a base address register's decoding, emitted as devices/pci/pci_cfg.c
(devices/pci/pci_gen.lean). The port traffic, the lock around it and
the scan of bus 0 are devices/pci/pci.c, trusted, with its axiom line
in arch/x86_64/INVARIANTS.md; devices/pci/INVARIANTS.md has what is
built on this.

Five functions, each a statement over locals that writes no memory:

* `pci_cfg_addr(bus, dev, fn, off)`: the word written to the address
  port 0xCF8: the enable bit 31, the bus in bits 16..23, the device in
  11..15, the function in 8..10 and the offset's dword in 2..7. Each
  field is taken modulo its width first, so the word of any arguments
  has its reserved bits clear.
* `pci_cfg_port(off, size)`: the data port of an access of `size`
  bytes (1, 2 or 4) at `off`: 0xCFC plus the offset's low two bits,
  rounded down to `size`.
* `pci_bar_kind(lo)`: a BAR's low word to its kind: 0 a 32-bit memory
  BAR, 1 an I/O BAR, 2 a 64-bit memory BAR (whose high word is the
  next BAR), 3 a memory BAR of a reserved type (bits 2..1 01 or 11).
* `pci_bar_base(lo, hi, kind)`: the address it decodes: bits 31..2 of
  an I/O BAR, bits 31..4 of a memory BAR, and for a 64-bit one the
  high word above them.
* `pci_bar_size(m, kind)`: the size of the region from `m`, what the
  BAR (for a 64-bit BAR, the pair, high word above) read back after
  ones were written to it: the lowest set bit of `m` above its type
  bits, 0 if none is set (the BAR is not implemented). Linux's
  pci_size computes the same.

What is proved:

* `addr_tr`, `port_tr`, `kind_tr`, `base_tr`, `size_tr`: from any
  locals each statement ends, writes no memory, and its result is the
  Lean function's (`addrOf`, `portOf`, `kindOf`, `baseOf`), or for the
  size, `Low`: a power of two that divides the stripped readback and
  whose double does not.
* Of the address word: below 2^32 with bit 31 set (`addr_enable`),
  bits 24..30 and 0..1 clear (`addr_reserved`), each field recovered
  from it (`addr_bus`, `addr_dev`, `addr_fn`, `addr_off`), and so two
  different (bus, device, function, dword offset), in range, give two
  different words (`addr_inj`).
* Of the port: for sizes 1, 2 and 4 the access is inside the data
  window 0xCFC..0xCFF and aligned to its size (`port_window`), and is
  at 0xCFC plus the offset's low bits when the offset is aligned
  (`port_aligned`).
* Of the size: a BAR whose writable address bits are bits k and up of
  a W-bit register (k at least the type bits' width, k < W), which is
  what the write-ones probe of such a BAR reads back, is decoded as
  2^k (`size_probe`), whatever the type bits read.

A value is a natural number in the model and 64 bits in the C. The
callers pass words read from 32-bit registers (devices/pci/pci.c), so
`lo` and `hi` are below 2^32 and `m` below 2^64; every sum and
product the programs form is then below 2^64 (`addr_lt`, `base_lt`,
and in the size's loop `s * 2` is formed only while `s < x` with `s`
dividing `x`, so it is at most `x`: the C's `&&` does not evaluate
it otherwise, where the model, whose conditions read only locals,
evaluates both sides harmlessly). Each subtraction takes off a
remainder of the value it is taken from, so none wraps.
-/

set_option warningAsError true

namespace Devices.Pci
open Model Model.Seq

def v (x : String) : Expr := .var x

/-! ## The programs -/

/-- `a = pci_cfg_addr(bus, dev, fn, off)`. -/
def addrS : Stmt :=
  .seq (.assign "b" (.mod (v "bus") (.lit 256)))
  (.seq (.assign "d" (.mod (v "dev") (.lit 32)))
  (.seq (.assign "f" (.mod (v "fn") (.lit 8)))
  (.seq (.assign "r" (.sub (.mod (v "off") (.lit 256)) (.mod (v "off") (.lit 4))))
  (.seq (.assign "a" (.sym "PCI_CFG_ENABLE" 2147483648))
  (.seq (.assign "a" (.add (v "a") (.mul (v "b") (.lit 65536))))
  (.seq (.assign "a" (.add (v "a") (.mul (v "d") (.lit 2048))))
  (.seq (.assign "a" (.add (v "a") (.mul (v "f") (.lit 256))))
        (.assign "a" (.add (v "a") (v "r"))))))))))

/-- `p = pci_cfg_port(off, size)`. -/
def portS : Stmt :=
  .seq (.assign "p" (.sub (.mod (v "off") (.lit 4)) (.mod (v "off") (v "size"))))
       (.assign "p" (.add (.sym "PCI_CFG_DATA" 3324) (v "p")))

/-- `k = pci_bar_kind(lo)`. -/
def kindS : Stmt :=
  .seq (.assign "t" (.mod (v "lo") (.lit 8)))
  (.seq (.assign "k" (.sym "PCI_BAR_RESERVED" 3))
    (.ite (.eq (.mod (v "lo") (.lit 2)) (.lit 1)) (.assign "k" (.sym "PCI_BAR_IO" 1))
      (.ite (.eq (v "t") (.lit 0)) (.assign "k" (.sym "PCI_BAR_MEM32" 0))
        (.ite (.eq (v "t") (.lit 4)) (.assign "k" (.sym "PCI_BAR_MEM64" 2)) .skip))))

/-- `base = pci_bar_base(lo, hi, kind)`. -/
def baseS : Stmt :=
  .ite (.eq (v "kind") (.sym "PCI_BAR_IO" 1))
    (.assign "base" (.sub (v "lo") (.mod (v "lo") (.lit 4))))
    (.seq (.assign "base" (.sub (v "lo") (.mod (v "lo") (.lit 16))))
      (.ite (.eq (v "kind") (.sym "PCI_BAR_MEM64" 2))
        (.seq (.assign "r" (.mul (v "hi") (.lit 4294967296)))
              (.assign "base" (.add (v "base") (v "r"))))
        .skip))

/-- The loop's test: `s < x && x % (s * 2) == 0`. -/
def lowC : Cond := .and (.lt (v "s") (v "x")) (.eq (.mod (v "x") (.mul (v "s") (.lit 2))) (.lit 0))

def lowLoop : Stmt := .«while» lowC (.assign "s" (.mul (v "s") (.lit 2)))

/-- `s = pci_bar_size(m, kind)`. -/
def sizePre : Stmt :=
  .seq (.assign "al" (.lit 16))
  (.seq (.ite (.eq (v "kind") (.sym "PCI_BAR_IO" 1)) (.assign "al" (.lit 4)) .skip)
  (.seq (.assign "x" (.sub (v "m") (.mod (v "m") (v "al"))))
        (.assign "s" (.lit 0))))

def sizeS : Stmt :=
  .seq sizePre (.ite (.ne (v "x") (.lit 0)) (.seq (.assign "s" (v "al")) lowLoop) .skip)

/-! ## The functions, in Lean -/

def addrOf (bus dev fn off : Nat) : Nat :=
  2147483648 + bus % 256 * 65536 + dev % 32 * 2048 + fn % 8 * 256 + (off % 256 - off % 4)

def portOf (off size : Nat) : Nat := 3324 + (off % 4 - off % size)

def kindOf (lo : Nat) : Nat :=
  if lo % 2 = 1 then 1 else if lo % 8 = 0 then 0 else if lo % 8 = 4 then 2 else 3

def baseOf (lo hi kind : Nat) : Nat :=
  if kind = 1 then lo - lo % 4
  else if kind = 2 then lo - lo % 16 + hi * 4294967296 else lo - lo % 16

def alignOf (kind : Nat) : Nat := if kind = 1 then 4 else 16

/-- The readback with its type bits taken off. -/
def strip (m kind : Nat) : Nat := m - m % alignOf kind

/-- `s` is the lowest set bit of `x`: a power of two dividing it whose
double does not. -/
def Low (x s : Nat) : Prop := (∃ j, s = 2 ^ j) ∧ s ∣ x ∧ ¬ (2 * s ∣ x)

/-! ## The programs compute them -/

/-- No arrays: locals only. -/
def B : Bounds := fun _ _ => none

variable {id : Nat}

theorem addr_tr (g : Store) (l : Loc) :
    Tr B id addrS.size (fun g' l' => g' = g ∧ l' = l) addrS (fun g' l' => g' = g ∧
      l' "a" = addrOf (l "bus") (l "dev") (l "fn") (l "off")) := by
  apply Tr.wp
  rintro g' l' ⟨hg, hl⟩
  rw [hl]
  simp [addrS, wp, v, Expr.eval, addrOf, hg]

theorem port_tr (g : Store) (l : Loc) :
    Tr B id portS.size (fun g' l' => g' = g ∧ l' = l) portS (fun g' l' => g' = g ∧
      l' "p" = portOf (l "off") (l "size")) := by
  apply Tr.wp
  rintro g' l' ⟨hg, hl⟩
  rw [hl]
  simp [portS, wp, v, Expr.eval, portOf, hg]

theorem kind_tr (g : Store) (l : Loc) :
    Tr B id kindS.size (fun g' l' => g' = g ∧ l' = l) kindS (fun g' l' => g' = g ∧
      l' "k" = kindOf (l "lo")) := by
  apply Tr.wp
  rintro g' l' ⟨hg, hl⟩
  rw [hl]
  simp only [hg, kindS, wp, v, Expr.eval, Cond.eval, upd_apply, kindOf]
  by_cases h1 : l "lo" % 2 = 1 <;> by_cases h2 : l "lo" % 8 = 0 <;>
    by_cases h3 : l "lo" % 8 = 4 <;> simp [h1, h2, h3] <;> omega

theorem base_tr (g : Store) (l : Loc) :
    Tr B id baseS.size (fun g' l' => g' = g ∧ l' = l) baseS (fun g' l' => g' = g ∧
      l' "base" = baseOf (l "lo") (l "hi") (l "kind")) := by
  apply Tr.wp
  rintro g' l' ⟨hg, hl⟩
  rw [hl]
  simp only [hg, baseS, wp, v, Expr.eval, Cond.eval, upd_apply, baseOf]
  by_cases h1 : l "kind" = 1 <;> by_cases h2 : l "kind" = 2 <;> simp [h1, h2] <;> omega

/-- What the loop keeps: `s` a power of two dividing `x`, which is
not zero. -/
def LowI (g : Store) (x : Nat) (g' : Store) (l' : Loc) : Prop :=
  g' = g ∧ l' "x" = x ∧ x ≠ 0 ∧ (∃ j, l' "s" = 2 ^ j) ∧ l' "s" ∣ x

theorem pow_pos' (j : Nat) : 0 < 2 ^ j := Nat.two_pow_pos j

theorem low_loop (g : Store) (x V0 : Nat) :
    Tr B id (3 * V0 + 1) (fun g' l' => LowI g x g' l' ∧ x - l' "s" ≤ V0) lowLoop
      (fun g' l' => g' = g ∧ Low x (l' "s") ∧ l' "s" ≤ x) := by
  have hw := Tr.while (B := B) (id := id) (Nb := 1) (I := LowI g x)
    (V := fun _ l' => x - l' "s") (c := lowC) (body := .assign "s" (.mul (v "s") (.lit 2)))
    (fun vv => (Tr.wp (by
      rintro g' l' ⟨⟨h1, h2, h3, ⟨j, hj⟩, h5⟩, hc, hv⟩
      simp only [lowC, Cond.eval, v, Expr.eval, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq, h2] at hc
      obtain ⟨hlt, hmod⟩ := hc
      have hd : l' "s" * 2 ∣ x := Nat.dvd_of_mod_eq_zero hmod
      have hp := pow_pos' j
      simp only [wp, v, Expr.eval, upd_apply, LowI, String.reduceEq, ↓reduceIte, h1, h2, true_and]
      refine ⟨⟨h3, ⟨j + 1, by rw [hj, Nat.pow_succ]⟩, hd⟩, ?_⟩
      have := Nat.le_of_dvd (by omega) hd
      omega)).mono (by simp [Stmt.size])) V0
  refine hw.post ?_
  rintro g' l' ⟨⟨h1, h2, h3, ⟨j, hj⟩, h5⟩, hc⟩
  simp only [lowC, Cond.eval, v, Expr.eval, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    beq_eq_false_iff_ne, h2] at hc
  have hle := Nat.le_of_dvd (by omega) h5
  refine ⟨h1, ⟨⟨j, hj⟩, h5, ?_⟩, hle⟩
  intro hd
  rcases hc with hc | hc
  · have hs : l' "s" = x := by omega
    have := Nat.le_of_dvd (by omega) hd
    have hp := pow_pos' j
    omega
  · exact hc (Nat.mod_eq_zero_of_dvd (by rw [Nat.mul_comm]; exact hd))

theorem size_tr (g : Store) (l : Loc) :
    ∃ N, Tr B id N (fun g' l' => g' = g ∧ l' = l) sizeS (fun g' l' => g' = g ∧
      (strip (l "m") (l "kind") = 0 → l' "s" = 0) ∧
      (strip (l "m") (l "kind") ≠ 0 → Low (strip (l "m") (l "kind")) (l' "s")) ∧
      l' "s" ≤ strip (l "m") (l "kind")) := by
  let x := strip (l "m") (l "kind")
  let al := alignOf (l "kind")
  have hpre : Tr B id sizePre.size (fun g' l' => g' = g ∧ l' = l) sizePre
      (fun g' l' => g' = g ∧ l' "x" = x ∧ l' "al" = al ∧ l' "s" = 0) := by
    apply Tr.wp
    rintro g' l' ⟨hg, hl⟩
    rw [hl]
    simp only [hg, sizePre, wp, v, Expr.eval, Cond.eval, upd_apply, x, al, strip, alignOf]
    by_cases h1 : l "kind" = 1 <;> simp [h1]
  have hal : al ∣ x := by
    simp only [x, al, strip]
    exact Nat.dvd_sub_mod (l "m")
  have hal' : ∃ j, al = 2 ^ j := by
    simp only [al, alignOf]; split
    · exact ⟨2, rfl⟩
    · exact ⟨4, rfl⟩
  refine ⟨sizePre.size + (1 + (3 * x + 1) + 2), Tr.seq hpre (Tr.ite ?_ ?_)⟩
  · refine Tr.seq (Tr.wp (Q := fun g' l' => LowI g x g' l' ∧ x - l' "s" ≤ x) ?_)
      ((low_loop (id := id) g x x).post ?_)
    · rintro g' l' ⟨⟨h1, h2, h3, h4⟩, hc⟩
      simp only [Cond.eval, v, Expr.eval, bne_iff_ne, ne_eq, h2] at hc
      simp only [wp, v, Expr.eval, upd_apply, LowI, String.reduceEq, ↓reduceIte, h1, h3, h2]
      exact ⟨⟨trivial, trivial, hc, hal', hal⟩, by omega⟩
    · rintro g' l' ⟨h1, h2, h3⟩
      obtain ⟨j, hj⟩ := h2.1
      have := pow_pos' j
      exact ⟨h1, fun h => by omega, fun _ => h2, h3⟩
  · refine (Tr.skip (B := B) (id := id)).conseq (by omega) (fun _ _ hp => hp) ?_
    rintro g' l' ⟨⟨h1, h2, h3, h4⟩, hc⟩
    simp only [Cond.eval, v, Expr.eval, bne_eq_false_iff_eq, h2] at hc
    exact ⟨h1, fun _ => h4, fun h => absurd hc h, by omega⟩

/-! ## The address word -/

theorem addr_lt (bus dev fn off : Nat) : addrOf bus dev fn off < 4294967296 := by
  unfold addrOf; omega

/-- Bit 31, the enable bit, is set. -/
theorem addr_enable (bus dev fn off : Nat) : addrOf bus dev fn off / 2147483648 = 1 := by
  unfold addrOf; omega

/-- Bits 24..30 and 0..1 are clear. -/
theorem addr_reserved (bus dev fn off : Nat) :
    addrOf bus dev fn off / 16777216 % 128 = 0 ∧ addrOf bus dev fn off % 4 = 0 := by
  unfold addrOf; omega

theorem addr_bus (bus dev fn off : Nat) : addrOf bus dev fn off / 65536 % 256 = bus % 256 := by
  unfold addrOf; omega

theorem addr_dev (bus dev fn off : Nat) : addrOf bus dev fn off / 2048 % 32 = dev % 32 := by
  unfold addrOf; omega

theorem addr_fn (bus dev fn off : Nat) : addrOf bus dev fn off / 256 % 8 = fn % 8 := by
  unfold addrOf; omega

/-- The offset's dword: the offset with its low two bits clear. -/
theorem addr_off (bus dev fn off : Nat) :
    addrOf bus dev fn off % 256 = off % 256 - off % 4 := by
  unfold addrOf; omega

/-- Distinct (bus, device, function, dword offset), in range, give
distinct words. -/
theorem addr_inj (bus dev fn off bus' dev' fn' off' : Nat)
    (hb : bus < 256) (hd : dev < 32) (hf : fn < 8) (ho : off < 256) (ha : off % 4 = 0)
    (hb' : bus' < 256) (hd' : dev' < 32) (hf' : fn' < 8) (ho' : off' < 256) (ha' : off' % 4 = 0)
    (h : addrOf bus dev fn off = addrOf bus' dev' fn' off') :
    bus = bus' ∧ dev = dev' ∧ fn = fn' ∧ off = off' := by
  have e1 := addr_bus bus dev fn off
  have e2 := addr_dev bus dev fn off
  have e3 := addr_fn bus dev fn off
  have e4 := addr_off bus dev fn off
  rw [h, addr_bus] at e1
  rw [h, addr_dev] at e2
  rw [h, addr_fn] at e3
  rw [h, addr_off] at e4
  omega

/-! ## The data port -/

theorem port_window (off size : Nat) (hs : size = 1 ∨ size = 2 ∨ size = 4) :
    3324 ≤ portOf off size ∧ portOf off size + size ≤ 3328 ∧ portOf off size % size = 0 := by
  unfold portOf
  rcases hs with rfl | rfl | rfl <;> omega

theorem port_aligned (off size : Nat) (hs : size = 1 ∨ size = 2 ∨ size = 4)
    (ha : off % size = 0) : portOf off size = 3324 + off % 4 := by
  unfold portOf
  rcases hs with rfl | rfl | rfl <;> omega

/-! ## The base -/

theorem base_lt (lo hi kind : Nat) (hl : lo < 4294967296) (hh : hi < 4294967296) :
    baseOf lo hi kind < 18446744073709551616 := by
  unfold baseOf
  split
  · omega
  · split <;> omega

/-! ## The size: what the write-ones probe reads back -/

/-- The lowest set bit is unique: of `2^k * o`, `o` odd, `2^k`. -/
theorem low_unique (k o s : Nat) (ho : o % 2 = 1) (h : Low (2 ^ k * o) s) : s = 2 ^ k := by
  obtain ⟨⟨j, rfl⟩, hd, hn⟩ := h
  have hk := pow_pos' k
  rcases Nat.lt_trichotomy j k with hjk | rfl | hjk
  · exfalso
    apply hn
    have : 2 * 2 ^ j ∣ 2 ^ k := by
      rw [← Nat.pow_succ']
      exact Nat.pow_dvd_pow 2 hjk
    exact Nat.dvd_trans this (Nat.dvd_mul_right _ _)
  · rfl
  · exfalso
    have h1 : 2 ^ (k + 1) ∣ 2 ^ k * o := Nat.dvd_trans (Nat.pow_dvd_pow 2 hjk) hd
    rw [Nat.pow_succ] at h1
    have h2 : 2 ∣ o := Nat.dvd_of_mul_dvd_mul_left hk h1
    omega

/-- A W-bit register whose bits k and up are writable reads back
`2^W - 2^k` above its type bits: `2^k` times an odd number. -/
theorem probe_form (W k : Nat) (hk : k < W) :
    2 ^ W - 2 ^ k = 2 ^ k * (2 ^ (W - k) - 1) ∧ (2 ^ (W - k) - 1) % 2 = 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, W = k + (d + 1) := ⟨W - k - 1, by omega⟩
  have hp := pow_pos' d
  have hq := pow_pos' k
  rw [show k + (d + 1) - k = d + 1 by omega, Nat.pow_add, Nat.mul_sub_one]
  refine ⟨rfl, ?_⟩
  rw [Nat.pow_succ]
  omega

theorem align_dvd (kind k : Nat) (hk : (if kind = 1 then 2 else 4) ≤ k) :
    alignOf kind ∣ 2 ^ k := by
  unfold alignOf
  split
  · simp only [show (if kind = 1 then 2 else 4) = 2 by simp [*]] at hk
    exact Nat.dvd_trans (by decide : 4 ∣ 2 ^ 2) (Nat.pow_dvd_pow 2 hk)
  · simp only [show (if kind = 1 then 2 else 4) = 4 by simp [*]] at hk
    exact Nat.dvd_trans (by decide : 16 ∣ 2 ^ 4) (Nat.pow_dvd_pow 2 hk)

/-- The probe of a BAR whose address bits k and up, of W, are
writable, with any type bits `t` below the alignment: the program's
size is `2^k`. W is 32 for a 32-bit BAR, 64 for a 64-bit pair (high
word above), and 16 for an I/O BAR whose upper half reads zero. -/
theorem size_probe (W k t : Nat) (g : Store) (l : Loc) (hk : k < W)
    (hal : (if l "kind" = 1 then 2 else 4) ≤ k) (ht : t < alignOf (l "kind"))
    (hm : l "m" = 2 ^ W - 2 ^ k + t) :
    ∃ N, Tr B id N (fun g' l' => g' = g ∧ l' = l) sizeS (fun g' l' => g' = g ∧
      l' "s" = 2 ^ k) := by
  obtain ⟨N, h⟩ := size_tr (id := id) g l
  refine ⟨N, h.post ?_⟩
  rintro g' l' ⟨h1, -, h3, -⟩
  obtain ⟨hf, ho⟩ := probe_form W k hk
  have hd := align_dvd (l "kind") k hal
  have hdW : alignOf (l "kind") ∣ 2 ^ W - 2 ^ k :=
    hf ▸ Nat.dvd_trans hd (Nat.dvd_mul_right _ _)
  have hs : strip (l "m") (l "kind") = 2 ^ W - 2 ^ k := by
    unfold strip
    rw [hm]
    obtain ⟨c, hc⟩ := hdW
    rw [hc, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt ht]
    omega
  have hne : 2 ^ W - 2 ^ k ≠ 0 := by
    rw [hf]
    exact Nat.mul_ne_zero (Nat.ne_of_gt (pow_pos' k)) (by omega)
  rw [hs] at h3
  refine ⟨h1, low_unique k _ _ ho ?_⟩
  rw [← hf]
  exact h3 hne

/-! ## Axioms -/

/-- info: 'Devices.Pci.size_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms size_probe

/-- info: 'Devices.Pci.addr_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms addr_inj

end Devices.Pci
