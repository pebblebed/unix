-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Seq

/-!
# time/epoch.lean

The epoch: the CMOS real-time clock's reading turned into seconds
since 1970-01-01 00:00:00 UTC, emitted as `epoch_seconds` in
time/epoch.c (time/epoch_gen.lean). arch/x86_64/hal/rtc.c, trusted,
reads the registers once at boot on the boot CPU, before the other
CPUs start, with the update-in-progress wait, and hands the raw bytes
here; time/INVARIANTS.md, "Wall clock", has what is built on it.

The input is the raw bytes of the clock's registers: seconds,
minutes, hours, day of the month, month, year of the century (`sec`,
`mnt`, `hr`, `mday`, `mon`, `yr`) and status register B (`regb`).
Register B says the form: bit 2 clear, the six fields are BCD (two
decimal digits, a nibble each); bit 1 clear, the hours are 12-hour,
1 to 12 with bit 7 of the hours byte set after noon. The program
decodes each field to binary (`dec`), the hours to 0..23
(`hourOf`), then counts the days from 1970 to the date, a year and a
month at a time (`ydays`, `msum`), and forms the seconds. The century
is taken to be 2000: no register of the clock holds it in a form this
kernel reads (ACPI's FADT names one; it is not read).

What is proved:

* `epoch_tr`: from any locals, the program ends, and its result `t`
  is `implT` of the seven bytes, the decoding and the day count
  written as Lean functions. It writes no memory.
* `implT_calendar`: for every date of the years 2000 to 2099 that is
  a date (month 1 to 12, day 1 to the month's length, hours below 24,
  minutes and seconds below 60), the day count is the calendar's:
  `implT` of the fields is `posixSeconds`, POSIX's own definition of
  seconds since the Epoch (XBD 4.16) over the Gregorian `monthLen`.
* `epoch_calendar`: the two together for the program: bytes that
  decode to such a date give POSIX's seconds of that date.
* `implT_lt`: of any bytes, the result is below 2^40.

The proof of the day count is by evaluation over the range (`decide`
over the hundred years and the twelve months), the rest by triples
of model/Seq.lean along the statement.

A value is a natural number in the model and 64 bits in the C. The
bytes are below 256 (the trusted reader passes `uint8_t`s), so a
decoded field is at most 255, the day count below 10957 + 366 * 255 +
31 * 255 + 255, and the result, of which every product and sum the
program forms is a part, below 2^40 (`implT_lt`);
the one subtraction, the day of the month's `- 1`, is taken of a sum
at least 10957 (`ydays` starts there), and the BCD loop's `- 16` only
of a positive multiple of 16 (`q % 16 = 0` and `0 < q` in the
loop's invariant). So the model's numbers are the C's.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Time.Epoch
open Model Model.Seq

def v (x : String) : Expr := .var x
def inc (x : String) (k : Nat) : Stmt := .assign x (.add (v x) (.lit k))

/-- Register B, bit 2 clear: the fields are BCD. -/
def bcdC : Cond := .lt (.mod (v "regb") (.lit 8)) (.lit 4)
/-- Register B, bit 1 clear: the hours are 12-hour. -/
def h12C : Cond := .lt (.mod (v "regb") (.lit 4)) (.lit 2)

/-- A field, BCD to binary, in place: the low nibble, then ten for
each sixteen of the rest. -/
def decS (x : String) : Stmt :=
  .ite bcdC
    (.seq (.seq (.assign "r" (.mod (v x) (.lit 16)))
            (.seq (.assign "q" (.sub (v x) (v "r"))) (.assign x (v "r"))))
      (.«while» (.lt (.lit 0) (v "q"))
        (.seq (.assign "q" (.sub (v "q") (.lit 16))) (inc x 10))))
    .skip

/-- The afternoon bit of a 12-hour clock, kept as twelve hours in
`pm`, and taken off the byte. -/
def pmS : Stmt :=
  .seq (.assign "pm" (.lit 0))
    (.ite h12C
      (.seq (.ite (.lt (.lit 127) (v "hr")) (.assign "pm" (.lit 12)) .skip)
            (.assign "hr" (.mod (v "hr") (.lit 128))))
      .skip)

/-- 12 o'clock is 0, then the afternoon added. -/
def h24S : Stmt :=
  .ite h12C (.assign "hr" (.add (.mod (v "hr") (.lit 12)) (v "pm"))) .skip

def decodeS : Stmt :=
  .seq pmS (.seq (decS "sec") (.seq (decS "mnt") (.seq (decS "hr")
    (.seq (decS "mday") (.seq (decS "mon") (.seq (decS "yr") h24S))))))

/-- The days from 1970 to the first of January of 2000 + `yr`. -/
def yearBody : Stmt :=
  .seq (inc "d" 365)
    (.seq (.ite (.eq (.mod (v "i") (.lit 4)) (.lit 0)) (inc "d" 1) .skip) (inc "i" 1))

def yearsS : Stmt :=
  .seq (.assign "d" (.lit 10957))
    (.seq (.assign "i" (.lit 0)) (.«while» (.lt (v "i") (v "yr")) yearBody))

/-- The days of month `m` of the year. -/
def mlenS : Stmt :=
  .ite (.eq (v "m") (.lit 2))
    (.seq (inc "d" 28) (.ite (.eq (.mod (v "yr") (.lit 4)) (.lit 0)) (inc "d" 1) .skip))
    (.ite (.or (.or (.eq (v "m") (.lit 4)) (.eq (v "m") (.lit 6)))
               (.or (.eq (v "m") (.lit 9)) (.eq (v "m") (.lit 11))))
      (inc "d" 30) (inc "d" 31))

def monthsS : Stmt :=
  .seq (.assign "m" (.lit 1)) (.«while» (.lt (v "m") (v "mon")) (.seq mlenS (inc "m" 1)))

/-- The seconds: days, hours, minutes, seconds. -/
def secondsS : Stmt :=
  .seq (.assign "d" (.sub (.add (v "d") (v "mday")) (.lit 1)))
  (.seq (.assign "t" (.mul (v "d") (.lit 24)))
  (.seq (.assign "t" (.add (v "t") (v "hr")))
  (.seq (.assign "t" (.mul (v "t") (.lit 60)))
  (.seq (.assign "t" (.add (v "t") (v "mnt")))
  (.seq (.assign "t" (.mul (v "t") (.lit 60)))
        (.assign "t" (.add (v "t") (v "sec"))))))))

/-- `t = epoch_seconds(sec, mnt, hr, mday, mon, yr, regb)`. -/
def epochS : Stmt := .seq decodeS (.seq yearsS (.seq monthsS secondsS))

/-! ## The program's function, in Lean -/

def bcd (regb : Nat) : Bool := decide (regb % 8 < 4)
def h12 (regb : Nat) : Bool := decide (regb % 4 < 2)

/-- A field's value: BCD's two digits, or the byte. -/
def dec (b : Bool) (x : Nat) : Nat := if b then x % 16 + 10 * (x / 16) else x

/-- The hours, 0 to 23. -/
def hourOf (regb hb : Nat) : Nat :=
  if h12 regb then dec (bcd regb) (hb % 128) % 12 + (if 127 < hb then 12 else 0)
  else dec (bcd regb) hb

/-- The days from 1970 to the first of January of 2000 + `i`: 10957
to 2000, then each year's, a leap year every fourth from 2000. -/
def ydays : Nat → Nat
  | 0 => 10957
  | i + 1 => ydays i + 365 + (if i % 4 = 0 then 1 else 0)

/-- The program's month lengths. -/
def mlen (leap : Bool) (m : Nat) : Nat :=
  if m = 2 then 28 + (if leap then 1 else 0)
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

/-- The days of the months before month `m`. -/
def msum (leap : Bool) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | k + 2 => msum leap (k + 1) + mlen leap (k + 1)

/-- The seconds from the decoded fields: year `y` of the century,
month, day, hours, minutes, seconds. -/
def secondsOf (y mo dy h mi s : Nat) : Nat :=
  (((ydays y + msum (decide (y % 4 = 0)) mo + dy - 1) * 24 + h) * 60 + mi) * 60 + s

/-- The program's result from the raw bytes. -/
def implT (sec mnt hr mday mon yr regb : Nat) : Nat :=
  let b := bcd regb
  secondsOf (dec b yr) (dec b mon) (dec b mday) (hourOf regb hr) (dec b mnt) (dec b sec)

/-! ## The calendar, as stated -/

/-- The Gregorian leap year. -/
def isLeap (y : Nat) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

/-- The length of month `m` (1 to 12) of year `y`. -/
def monthLen (y m : Nat) : Nat :=
  ([31, if isLeap y then 29 else 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31].getD (m - 1) 0)

/-- The day of the year, from 0: the months before, then the day. -/
def yday (y m d : Nat) : Nat := ((List.range (m - 1)).map (fun k => monthLen y (k + 1))).sum + d - 1

/-- POSIX's seconds since the Epoch (XBD 4.16), `tm_year` being
`y - 1900`: tm_sec + tm_min*60 + tm_hour*3600 + tm_yday*86400 +
(tm_year-70)*31536000 + ((tm_year-69)/4)*86400 -
((tm_year-1)/100)*86400 + ((tm_year+299)/400)*86400. -/
def posixSeconds (y m d h mi s : Nat) : Nat :=
  s + mi * 60 + h * 3600 + yday y m d * 86400 + (y - 1970) * 31536000 + ((y - 1969) / 4) * 86400
    - ((y - 1901) / 100) * 86400 + ((y - 1601) / 400) * 86400

/-- A date of this century as the clock can hold it. -/
def Valid (y m d h mi s : Nat) : Prop :=
  2000 ≤ y ∧ y ≤ 2099 ∧ 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ monthLen y m ∧ h < 24 ∧ mi < 60 ∧ s < 60

/-! ## The day count is the calendar's -/

theorem ydays_posix : ∀ y, y < 100 →
    ydays y * 86400 + ((2000 + y - 1901) / 100) * 86400 =
      (2000 + y - 1970) * 31536000 + ((2000 + y - 1969) / 4) * 86400 + ((2000 + y - 1601) / 400) * 86400 := by
  decide

theorem leap_iff : ∀ y, y < 100 → isLeap (2000 + y) = decide (y % 4 = 0) := by
  decide

theorem msum_yday : ∀ (leap : Bool) (m : Nat), m ≤ 12 →
    msum leap m = ((List.range (m - 1)).map (fun k =>
      [31, if leap then 29 else 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31].getD k 0)).sum := by
  decide

theorem implT_calendar' (y m d h mi s : Nat) (hy : y < 100) (hm' : m ≤ 12) (hd : 1 ≤ d) :
    secondsOf y m d h mi s = posixSeconds (2000 + y) m d h mi s := by
  have h1 := ydays_posix y hy
  have h2 := msum_yday (decide (y % 4 = 0)) m hm'
  have h3 : yday (2000 + y) m d = msum (decide (y % 4 = 0)) m + d - 1 := by
    rw [yday, h2]
    simp only [monthLen, leap_iff y hy, Nat.add_sub_cancel]
  unfold secondsOf posixSeconds
  rw [h3]
  have : 10957 ≤ ydays y := by
    clear h1 h2 h3; induction y with
    | zero => simp [ydays]
    | succ k ih => simp only [ydays]; have := ih (by omega); omega
  have h4 : (2000 + y - 1901) / 100 ≤ 1 := by omega
  generalize ydays y = Y at *
  generalize msum (decide (y % 4 = 0)) m = M at *
  omega

/-- The program's day count, on a valid date, is the calendar's. -/
theorem implT_calendar (y m d h mi s : Nat) (hv : Valid y m d h mi s) :
    secondsOf (y - 2000) m d h mi s = posixSeconds y m d h mi s := by
  obtain ⟨hy, hy', -, hm', hd, -⟩ := hv
  have := implT_calendar' (y - 2000) m d h mi s (by omega) hm' hd
  rwa [show 2000 + (y - 2000) = y by omega] at this

/-! ## The program computes `implT` -/

/-- No arrays: the program reads and writes locals only. -/
def B : Bounds := fun _ _ => none

variable {id : Nat}

/-- The locals a step leaves alone. -/
def Same (l l' : Loc) (xs : List String) : Prop := ∀ y, y ∉ xs → l' y = l y

theorem Same.trans {l1 l2 l3 : Loc} {xs : List String} (h1 : Same l1 l2 xs) (h2 : Same l2 l3 xs) :
    Same l1 l3 xs := fun y hy => (h2 y hy).trans (h1 y hy)

theorem Same.mono {l l' : Loc} {xs ys : List String} (h : Same l l' xs) (hs : ∀ y, y ∈ xs → y ∈ ys) :
    Same l l' ys := fun y hy => h y (fun hx => hy (hs y hx))

/-- A run of `s` from `l` ends in `Q`; no memory is written. -/
def Runs (s : Stmt) (g : Store) (l : Loc) (Q : Loc → Prop) : Prop :=
  ∃ l' m, Exec B id s g l g l' m ∧ Q l'

theorem Runs.seq {a b : Stmt} {g : Store} {l : Loc} {Q : Loc → Prop}
    (h : Runs (id := id) a g l (fun l1 => Runs (id := id) b g l1 Q)) : Runs (id := id) (.seq a b) g l Q := by
  obtain ⟨l1, m1, e1, l2, m2, e2, hq⟩ := h
  exact ⟨l2, m1 + m2, .seq e1 e2, hq⟩

theorem Runs.mono {s : Stmt} {g : Store} {l : Loc} {Q Q' : Loc → Prop}
    (h : Runs (id := id) s g l Q) (hq : ∀ l', Q l' → Q' l') : Runs (id := id) s g l Q' := by
  obtain ⟨l', m, e, h⟩ := h
  exact ⟨l', m, e, hq _ h⟩

theorem Runs.of_tr {N : Nat} {s : Stmt} {g : Store} {l : Loc} {P : Store → Loc → Prop}
    {Q : Loc → Prop} (h : Tr B id N P s (fun g' l' => g' = g ∧ Q l')) (hp : P g l) :
    Runs (id := id) s g l Q := by
  obtain ⟨g', l', m, e, -, rfl, hq⟩ := h g l hp
  exact ⟨l', m, e, hq⟩

theorem Runs.wp {s : Stmt} {g : Store} {l : Loc} {Q : Loc → Prop}
    (h : Model.Seq.wp B id s (fun g' l' => g' = g ∧ Q l') g l) : Runs (id := id) s g l Q :=
  Runs.of_tr (P := fun g' l' => g' = g ∧ l' = l) (Tr.wp (by rintro _ _ ⟨rfl, rfl⟩; exact h)) ⟨rfl, rfl⟩

/-- A field decoded, in place; `q` and `r` are scratch. -/
theorem dec_runs (x : String) (hq : x ≠ "q") (hr : x ≠ "r") (g : Store) (l : Loc) :
    Runs (id := id) (decS x) g l (fun l' =>
      l' x = dec (bcd (l "regb")) (l x) ∧ Same l l' [x, "q", "r"]) := by
  unfold decS
  cases hc : bcdC.eval ⟨0, id, l⟩ with
  | false =>
    have hb' : bcd (l "regb") = false := hc
    exact ⟨l, 1, .iteF hc .skip, by simp [dec, hb'], fun _ _ => rfl⟩
  | true =>
    have hb' : bcd (l "regb") = true := hc
    let I : Store → Loc → Prop := fun g' l' => g' = g ∧ l' "q" % 16 = 0 ∧
      l' x + 10 * (l' "q" / 16) = l x % 16 + 10 * (l x / 16) ∧ Same l l' [x, "q", "r"]
    have hw := Tr.while (B := B) (id := id) (Nb := 2) (I := I) (V := fun _ l' => l' "q")
      (c := .lt (.lit 0) (v "q"))
      (body := .seq (.assign "q" (.sub (v "q") (.lit 16))) (inc x 10))
      (fun vv => (Tr.wp (by
        rintro g' l' ⟨⟨h1, h2, h3, h4⟩, hc', hv⟩
        simp only [Cond.eval, v, Expr.eval, decide_eq_true_eq] at hc'
        simp only [wp, inc, v, Expr.eval, upd_apply, I, hq, hq.symm, ↓reduceIte]
        refine ⟨⟨h1, by omega, ?_, ?_⟩, by omega⟩
        · have : (l' "q" - 16) / 16 + 1 = l' "q" / 16 := by omega
          omega
        · intro y hy
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
          simp [hy.1, hy.2.1, h4 y (by simp [hy.1, hy.2.1, hy.2.2])])).mono (by simp [Stmt.size, inc]))
      (l x)
    have hpre : wp B id (.seq (.assign "r" (.mod (v x) (.lit 16)))
        (.seq (.assign "q" (.sub (v x) (v "r"))) (.assign x (v "r"))))
        (fun g' l' => I g' l' ∧ l' "q" ≤ l x) g l := by
      simp only [wp, v, Expr.eval, upd_apply, I, hr, hq, hr.symm, hq.symm, ↓reduceIte,
        show ("r" = "q") = False by decide]
      refine ⟨⟨trivial, by omega, by omega, ?_⟩, by omega⟩
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      simp [hy.1, hy.2.1, hy.2.2]
    obtain ⟨g1, l1, m1, e1, -, hI⟩ := wp_sound _ _ g l hpre
    obtain ⟨g2, l2, m2, e2, -, ⟨⟨h1, h2, h3, h4⟩, hc2⟩⟩ := hw g1 l1 hI
    obtain rfl : g1 = g := hI.1.1
    subst h1
    refine ⟨l2, 1 + (m1 + m2) + 1, .iteT hc (.seq e1 e2), ?_, h4⟩
    simp only [Cond.eval, v, Expr.eval, decide_eq_false_iff_not] at hc2
    have : l2 "q" = 0 := by omega
    simp only [this, dec, hb', ↓reduceIte, Nat.zero_div, Nat.mul_zero, Nat.add_zero] at h3 ⊢
    exact h3

theorem h12C_eval (l : Loc) : h12C.eval ⟨0, id, l⟩ = h12 (l "regb") := rfl

theorem same_upd {l l' : Loc} {xs : List String} {x : String} {k : Nat} (h : Same l l' xs) (hx : x ∈ xs) :
    Same l (upd l' x k) xs := by
  intro y hy
  have : y ≠ x := fun e => hy (e ▸ hx)
  simp [upd_apply, this, h y hy]

/-- The afternoon taken off the hours byte. -/
theorem pm_runs (g : Store) (l : Loc) :
    Runs (id := id) pmS g l (fun l' =>
      l' "pm" = (if h12 (l "regb") = true ∧ 127 < l "hr" then 12 else 0) ∧
      l' "hr" = (if h12 (l "regb") = true then l "hr" % 128 else l "hr") ∧ Same l l' ["pm", "hr"]) := by
  apply Runs.wp
  simp only [pmS, wp, h12C_eval, Cond.eval, v, Expr.eval]
  cases hh : h12 (l "regb") <;> by_cases h : 127 < l "hr" <;>
    simp (config := { contextual := true }) [h, hh, Same, upd_apply]

/-- Twelve o'clock is 0; the afternoon is added. -/
theorem h24_runs (g : Store) (l : Loc) :
    Runs (id := id) h24S g l (fun l' =>
      l' "hr" = (if h12 (l "regb") = true then l "hr" % 12 + l "pm" else l "hr") ∧ Same l l' ["hr"]) := by
  apply Runs.wp
  simp only [h24S, wp, h12C_eval, Cond.eval, v, Expr.eval]
  cases hh : h12 (l "regb") <;> simp (config := { contextual := true }) [hh, Same, upd_apply]

theorem same_get {l l' : Loc} {xs : List String} (h : Same l l' xs) (y : String) (hy : y ∉ xs) :
    l' y = l y := h y hy

/-- The decoding: every field to binary, the hours to 0..23. -/
theorem decode_runs (g : Store) (l : Loc) :
    Runs (id := id) decodeS g l (fun l' =>
      l' "sec" = dec (bcd (l "regb")) (l "sec") ∧ l' "mnt" = dec (bcd (l "regb")) (l "mnt") ∧
      l' "hr" = hourOf (l "regb") (l "hr") ∧ l' "mday" = dec (bcd (l "regb")) (l "mday") ∧
      l' "mon" = dec (bcd (l "regb")) (l "mon") ∧ l' "yr" = dec (bcd (l "regb")) (l "yr")) := by
  obtain ⟨l1, m1, e1, p1, p1', s1⟩ := pm_runs (id := id) g l
  obtain ⟨l2, m2, e2, p2, s2⟩ := dec_runs (id := id) "sec" (by decide) (by decide) g l1
  obtain ⟨l3, m3, e3, p3, s3⟩ := dec_runs (id := id) "mnt" (by decide) (by decide) g l2
  obtain ⟨l4, m4, e4, p4, s4⟩ := dec_runs (id := id) "hr" (by decide) (by decide) g l3
  obtain ⟨l5, m5, e5, p5, s5⟩ := dec_runs (id := id) "mday" (by decide) (by decide) g l4
  obtain ⟨l6, m6, e6, p6, s6⟩ := dec_runs (id := id) "mon" (by decide) (by decide) g l5
  obtain ⟨l7, m7, e7, p7, s7⟩ := dec_runs (id := id) "yr" (by decide) (by decide) g l6
  obtain ⟨l8, m8, e8, p8, s8⟩ := h24_runs (id := id) g l7
  refine ⟨l8, _, .seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 (.seq e6 (.seq e7 e8)))))), ?_⟩
  have rb1 := same_get s1 "regb" (by decide)
  have rb2 := same_get s2 "regb" (by decide)
  have rb3 := same_get s3 "regb" (by decide)
  have rb4 := same_get s4 "regb" (by decide)
  have rb5 := same_get s5 "regb" (by decide)
  have rb6 := same_get s6 "regb" (by decide)
  have rb7 := same_get s7 "regb" (by decide)
  simp only [rb1, rb2, rb3, rb4, rb5, rb6, rb7] at p2 p3 p4 p5 p6 p7 p8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [same_get s8 "sec" (by decide), same_get s7 "sec" (by decide), same_get s6 "sec" (by decide),
      same_get s5 "sec" (by decide), same_get s4 "sec" (by decide), same_get s3 "sec" (by decide), p2,
      same_get s1 "sec" (by decide)]
  · rw [same_get s8 "mnt" (by decide), same_get s7 "mnt" (by decide), same_get s6 "mnt" (by decide),
      same_get s5 "mnt" (by decide), same_get s4 "mnt" (by decide), p3, same_get s2 "mnt" (by decide),
      same_get s1 "mnt" (by decide)]
  · rw [p8, same_get s7 "hr" (by decide), same_get s6 "hr" (by decide), same_get s5 "hr" (by decide),
      p4, same_get s3 "hr" (by decide), same_get s2 "hr" (by decide), p1',
      same_get s7 "pm" (by decide), same_get s6 "pm" (by decide), same_get s5 "pm" (by decide),
      same_get s4 "pm" (by decide), same_get s3 "pm" (by decide), same_get s2 "pm" (by decide), p1]
    unfold hourOf
    by_cases h : h12 (l "regb") = true <;> simp [h]
  · rw [same_get s8 "mday" (by decide), same_get s7 "mday" (by decide), same_get s6 "mday" (by decide),
      p5, same_get s4 "mday" (by decide), same_get s3 "mday" (by decide), same_get s2 "mday" (by decide),
      same_get s1 "mday" (by decide)]
  · rw [same_get s8 "mon" (by decide), same_get s7 "mon" (by decide), p6, same_get s5 "mon" (by decide),
      same_get s4 "mon" (by decide), same_get s3 "mon" (by decide), same_get s2 "mon" (by decide),
      same_get s1 "mon" (by decide)]
  · rw [same_get s8 "yr" (by decide), p7, same_get s6 "yr" (by decide), same_get s5 "yr" (by decide),
      same_get s4 "yr" (by decide), same_get s3 "yr" (by decide), same_get s2 "yr" (by decide),
      same_get s1 "yr" (by decide)]

/-- The days to the year. -/
theorem years_runs (g : Store) (l : Loc) :
    Runs (id := id) yearsS g l (fun l' => l' "d" = ydays (l "yr") ∧ Same l l' ["d", "i"]) := by
  let I : Store → Loc → Prop := fun g' l' => g' = g ∧ l' "d" = ydays (l' "i") ∧ l' "i" ≤ l "yr" ∧
    Same l l' ["d", "i"]
  have hw := Tr.while (B := B) (id := id) (Nb := 6) (I := I) (V := fun _ l' => l "yr" - l' "i")
    (c := .lt (v "i") (v "yr")) (body := yearBody)
    (fun vv => (Tr.wp (by
      rintro g' l' ⟨⟨h1, h2, h3, h4⟩, hc, hv⟩
      have hy := same_get h4 "yr" (by decide)
      simp only [Cond.eval, v, Expr.eval, decide_eq_true_eq, hy] at hc
      simp only [yearBody, wp, inc, v, Expr.eval, Cond.eval, I]
      by_cases he : l' "i" % 4 = 0 <;>
        simp_all (config := { contextual := true }) [ydays, Same, upd_apply] <;> omega)).mono
      (by simp [Stmt.size, yearBody, inc]))
    (l "yr")
  have hpre : wp B id (.seq (.assign "d" (.lit 10957)) (.assign "i" (.lit 0)))
      (fun g' l' => I g' l' ∧ l "yr" - l' "i" ≤ l "yr") g l := by
    simp (config := { contextual := true }) [wp, Expr.eval, upd_apply, I, ydays, Same]
  obtain ⟨g1, l1, m1, e1, -, hI⟩ := wp_sound _ _ g l hpre
  obtain ⟨g2, l2, m2, e2, -, ⟨⟨h1, h2, h3, h4⟩, hc2⟩⟩ := hw g1 l1 hI
  obtain rfl : g1 = g := hI.1.1
  subst h1
  cases e1 with
  | seq ea eb =>
    refine ⟨l2, _, .seq ea (.seq eb e2), ?_, h4⟩
    have hy := same_get h4 "yr" (by decide)
    simp only [Cond.eval, v, Expr.eval, decide_eq_false_iff_not, hy] at hc2
    rw [h2, show l2 "i" = l "yr" by omega]

theorem msum_succ (leap : Bool) (k : Nat) (hk : 1 ≤ k) :
    msum leap (k + 1) = msum leap k + mlen leap k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rfl

/-- The days of the months before the month. -/
theorem months_runs (g : Store) (l : Loc) :
    Runs (id := id) monthsS g l (fun l' =>
      l' "d" = l "d" + msum (decide (l "yr" % 4 = 0)) (l "mon") ∧ Same l l' ["d", "m"]) := by
  let lp := decide (l "yr" % 4 = 0)
  let I : Store → Loc → Prop := fun g' l' => g' = g ∧ l' "d" = l "d" + msum lp (l' "m") ∧
    1 ≤ l' "m" ∧ (l' "m" ≤ l "mon" ∨ l' "m" = 1) ∧ Same l l' ["d", "m"]
  have hw := Tr.while (B := B) (id := id) (Nb := 12) (I := I) (V := fun _ l' => l "mon" - l' "m")
    (c := .lt (v "m") (v "mon")) (body := .seq mlenS (inc "m" 1))
    (fun vv => (Tr.wp (by
      rintro g' l' ⟨⟨h1, h2, h3, h4, h5⟩, hc, hv⟩
      have hmo := same_get h5 "mon" (by decide)
      have hyr := same_get h5 "yr" (by decide)
      simp only [Cond.eval, v, Expr.eval, decide_eq_true_eq, hmo] at hc
      have hs := msum_succ lp (l' "m") h3
      simp only [mlenS, wp, inc, v, Expr.eval, Cond.eval, I]
      by_cases e2 : l' "m" = 2 <;> by_cases e4 : l' "m" = 4 <;> by_cases e6 : l' "m" = 6 <;>
        by_cases e9 : l' "m" = 9 <;> by_cases e11 : l' "m" = 11 <;>
        by_cases hl : l "yr" % 4 = 0 <;>
        simp_all (config := { contextual := true }) [mlen, lp, Same, upd_apply] <;> omega)).mono
      (by simp [Stmt.size, mlenS, inc]))
    (l "mon")
  have hpre : wp B id (.assign "m" (.lit 1)) (fun g' l' => I g' l' ∧ l "mon" - l' "m" ≤ l "mon") g l := by
    simp (config := { contextual := true }) [wp, Expr.eval, upd_apply, I, msum, Same]
  obtain ⟨g1, l1, m1, e1, -, hI⟩ := wp_sound _ _ g l hpre
  obtain ⟨g2, l2, m2, e2, -, ⟨⟨h1, h2, h3, h4, h5⟩, hc2⟩⟩ := hw g1 l1 hI
  obtain rfl : g1 = g := hI.1.1
  subst h1
  refine ⟨l2, _, .seq e1 e2, ?_, h5⟩
  have hmo := same_get h5 "mon" (by decide)
  simp only [Cond.eval, v, Expr.eval, decide_eq_false_iff_not, hmo] at hc2
  rcases Nat.eq_zero_or_pos (l "mon") with h0 | hpos
  · rw [h2, show l2 "m" = 1 by omega, h0]; rfl
  · rw [h2, show l2 "m" = l "mon" by omega]

/-- The seconds of the day count and the time. -/
theorem seconds_runs (g : Store) (l : Loc) :
    Runs (id := id) secondsS g l (fun l' =>
      l' "t" = (((l "d" + l "mday" - 1) * 24 + l "hr") * 60 + l "mnt") * 60 + l "sec") := by
  apply Runs.wp
  simp [secondsS, wp, v, Expr.eval, upd_apply]

theorem epoch_runs (g : Store) (l : Loc) :
    Runs (id := id) epochS g l (fun l' =>
      l' "t" = implT (l "sec") (l "mnt") (l "hr") (l "mday") (l "mon") (l "yr") (l "regb")) := by
  obtain ⟨l1, m1, e1, d1, d2, d3, d4, d5, d6⟩ := decode_runs (id := id) g l
  obtain ⟨l2, m2, e2, q2, s2⟩ := years_runs (id := id) g l1
  obtain ⟨l3, m3, e3, q3, s3⟩ := months_runs (id := id) g l2
  obtain ⟨l4, m4, e4, q4⟩ := seconds_runs (id := id) g l3
  refine ⟨l4, _, .seq e1 (.seq e2 (.seq e3 e4)), ?_⟩
  show l4 "t" = _
  rw [q4, q3, q2, same_get s3 "mday" (by decide), same_get s3 "hr" (by decide),
    same_get s3 "mnt" (by decide), same_get s3 "sec" (by decide), same_get s2 "mday" (by decide),
    same_get s2 "hr" (by decide), same_get s2 "mnt" (by decide), same_get s2 "sec" (by decide),
    same_get s2 "yr" (by decide), same_get s2 "mon" (by decide), d1, d2, d3, d4, d5, d6]
  rfl

/-- The program: from any locals it ends, writes no memory, and its
result is `implT` of the bytes. -/
theorem epoch_tr (g : Store) (l : Loc) :
    ∃ N, Tr B id N (fun g' l' => g' = g ∧ l' = l) epochS (fun g' l' => g' = g ∧
      l' "t" = implT (l "sec") (l "mnt") (l "hr") (l "mday") (l "mon") (l "yr") (l "regb")) := by
  obtain ⟨l', m, e, h⟩ := epoch_runs (id := id) g l
  refine ⟨m, ?_⟩
  rintro g' l'' ⟨rfl, rfl⟩
  exact ⟨g', l', m, e, Nat.le_refl _, rfl, h⟩

/-- The program, on bytes that decode to a valid date of 2000 to
2099: POSIX's seconds since the Epoch of that date. -/
theorem epoch_calendar (g : Store) (l : Loc)
    (hv : Valid (2000 + dec (bcd (l "regb")) (l "yr")) (dec (bcd (l "regb")) (l "mon"))
      (dec (bcd (l "regb")) (l "mday")) (hourOf (l "regb") (l "hr")) (dec (bcd (l "regb")) (l "mnt"))
      (dec (bcd (l "regb")) (l "sec"))) :
    ∃ N, Tr B id N (fun g' l' => g' = g ∧ l' = l) epochS (fun g' l' => g' = g ∧
      l' "t" = posixSeconds (2000 + dec (bcd (l "regb")) (l "yr")) (dec (bcd (l "regb")) (l "mon"))
        (dec (bcd (l "regb")) (l "mday")) (hourOf (l "regb") (l "hr")) (dec (bcd (l "regb")) (l "mnt"))
        (dec (bcd (l "regb")) (l "sec"))) := by
  obtain ⟨N, h⟩ := epoch_tr (id := id) g l
  refine ⟨N, h.post ?_⟩
  rintro g' l' ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  rw [h2, ← implT_calendar _ _ _ _ _ _ hv, Nat.add_sub_cancel_left]
  rfl

/-! ## No value wraps in the C -/

theorem dec_le (b : Bool) (x : Nat) (hx : x < 256) : dec b x ≤ 255 := by
  unfold dec; split <;> omega

theorem ydays_le (i : Nat) : ydays i ≤ 10957 + 366 * i := by
  induction i with
  | zero => simp [ydays]
  | succ k ih => simp only [ydays]; split <;> omega

theorem msum_le (leap : Bool) (m : Nat) : msum leap m ≤ 31 * m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => simp [msum]
    | 1 => simp [msum]
    | k + 2 =>
      have := ih (k + 1) (by omega)
      have : mlen leap (k + 1) ≤ 31 := by unfold mlen; split <;> (try split) <;> (try split) <;> omega
      simp only [msum]; omega

/-- Of any bytes, the result is below 2^40, and so is every value the
program forms on the way (each a part of this sum, or a byte's
decoding, or a count of days below the sum's day count). -/
theorem implT_lt (sec mnt hr mday mon yr regb : Nat) (h1 : sec < 256) (h2 : mnt < 256)
    (h3 : hr < 256) (h4 : mday < 256) (h5 : mon < 256) (h6 : yr < 256) :
    implT sec mnt hr mday mon yr regb < 2 ^ 40 := by
  have hs := dec_le (bcd regb) sec h1
  have hm := dec_le (bcd regb) mnt h2
  have hd := dec_le (bcd regb) mday h4
  have hmo := dec_le (bcd regb) mon h5
  have hy := dec_le (bcd regb) yr h6
  have hh : hourOf regb hr ≤ 267 := by
    unfold hourOf; split
    · have := Nat.mod_lt (dec (bcd regb) (hr % 128)) (show 12 > 0 by omega); split <;> omega
    · exact Nat.le_trans (dec_le _ _ h3) (by omega)
  have hY := ydays_le (dec (bcd regb) yr)
  have hM := msum_le (decide (dec (bcd regb) yr % 4 = 0)) (dec (bcd regb) mon)
  show secondsOf (dec (bcd regb) yr) (dec (bcd regb) mon) (dec (bcd regb) mday) (hourOf regb hr)
    (dec (bcd regb) mnt) (dec (bcd regb) sec) < 2 ^ 40
  unfold secondsOf
  generalize ydays (dec (bcd regb) yr) = Y at *
  generalize msum (decide (dec (bcd regb) yr % 4 = 0)) (dec (bcd regb) mon) = M at *
  generalize dec (bcd regb) yr = y at *
  generalize dec (bcd regb) mon = mo at *
  generalize dec (bcd regb) mday = dy at *
  generalize hourOf regb hr = h at *
  generalize dec (bcd regb) mnt = mi at *
  generalize dec (bcd regb) sec = s at *
  omega

end Time.Epoch
