-- Copyright 2026 Pebblebed Management Company, LLC.
import files.netdev_inv

/-!
# files/netdev_step.lean

The frame descriptor's step theorem over files/netdev_inv.lean's
invariant, one case a pc of files/netdev.lean's listing, and what the
invariant says of a run (the theorems netdev_inv.lean's docstring
lists). Apart from the lemmas so that an edit here re-checks this
file alone (HACKING.md, "Build times").
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Netdev
open Model

variable {n : Nat}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem Inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 187 with hp
  · ebr hp   -- 0
  · eloc hp   -- 1
  · ebr hp   -- 2
  · ebr hp   -- 3
  · eownc hp   -- 4
  · ebr hp   -- 5
  · eloc hp   -- 6
  · eloc hp   -- 7
  · edead hp   -- 8
  · eloc hp   -- 9
  · eloc hp   -- 10
  · ebr hp   -- 11
  · ebr hp   -- 12
  · eloc hp   -- 13
  · ebr hp   -- 14
  · eloc hp   -- 15
  · eloc hp   -- 16
  · edead hp   -- 17
  · edec hp "rxq"   -- 18
  · ebr hp   -- 19
  · eloc hp   -- 20
  · eloc hp   -- 21
  · eloc hp   -- 22
  · edead hp   -- 23
  · eloc hp   -- 24
  · eloc hp   -- 25
  · eloc hp   -- 26
  · eloc hp   -- 27
  · eloc hp   -- 28
  · ebr hp   -- 29
  · ebr hp   -- 30
  · eloc hp   -- 31
  · ebr hp   -- 32
  · ebr hp   -- 33
  · eloc hp   -- 34
  · ebr hp   -- 35
  · eloc hp   -- 36
  · eloc hp   -- 37
  · edead hp   -- 38
  · edec hp "rxq"   -- 39
  · ebr hp   -- 40
  · eloc hp   -- 41
  · eloc hp   -- 42
  · eloc hp   -- 43
  · edead hp   -- 44
  · eloc hp   -- 45
  · eloc hp   -- 46
  · edrop hp   -- 47
  · eloc hp   -- 48
  · eloc hp   -- 49
  · eloc hp   -- 50
  · ebr hp   -- 51
  · eloc hp   -- 52
  · ebr hp   -- 53
  · ebr hp   -- 54
  · eloc hp   -- 55
  · ebr hp   -- 56
  · eloc hp   -- 57
  · eloc hp   -- 58
  · edead hp   -- 59
  · edec hp "rxq"   -- 60
  · ebr hp   -- 61
  · eloc hp   -- 62
  · eloc hp   -- 63
  · eloc hp   -- 64
  · edead hp   -- 65
  · eloc hp   -- 66
  · ebr hp   -- 67
  · eloc hp   -- 68
  · edead hp   -- 69
  · ebr hp   -- 70
  · eloc hp   -- 71
  · edead hp   -- 72
  · eloc hp   -- 73
  · ebr hp   -- 74
  · eloc hp   -- 75
  · ebr hp   -- 76
  · eloc hp   -- 77
  · eloc hp   -- 78
  · edead hp   -- 79
  · edec hp "rxq"   -- 80
  · ebr hp   -- 81
  · eloc hp   -- 82
  · eloc hp   -- 83
  · eloc hp   -- 84
  · edead hp   -- 85
  · eloc hp   -- 86
  · ebr hp   -- 87
  · eloc hp   -- 88
  · edead hp   -- 89
  · eloc hp   -- 90
  · eloc hp   -- 91
  · ebr hp   -- 92
  · eloc hp   -- 93
  · ebr hp   -- 94
  · eloc hp   -- 95
  · eloc hp   -- 96
  · eloc hp   -- 97
  · eloc hp   -- 98
  · ebr hp   -- 99
  · eloc hp   -- 100
  · eloc hp   -- 101
  · edead hp   -- 102
  · eloc hp   -- 103
  · eloc hp   -- 104
  · ebr hp   -- 105
  · eloc hp   -- 106
  · eloc hp   -- 107
  · ebr hp   -- 108
  · eloc hp   -- 109
  · eloc hp   -- 110
  · edead hp   -- 111
  · ebr hp   -- 112
  · eloc hp   -- 113
  · eloc hp   -- 114
  · edead hp   -- 115
  · ebr hp   -- 116
  · ebr hp   -- 117
  · eloc hp   -- 118
  · ebr hp   -- 119
  · eloc hp   -- 120
  · eloc hp   -- 121
  · edead hp   -- 122
  · edec hp "txq"   -- 123
  · ebr hp   -- 124
  · eloc hp   -- 125
  · eloc hp   -- 126
  · edead hp   -- 127
  · eloc hp   -- 128
  · ebr hp   -- 129
  · eloc hp   -- 130
  · eloc hp   -- 131
  · edead hp   -- 132
  · ebr hp   -- 133
  · eloc hp   -- 134
  · eloc hp   -- 135
  · edead hp   -- 136
  · eloc hp   -- 137
  · ebr hp   -- 138
  · eloc hp   -- 139
  · ebr hp   -- 140
  · eloc hp   -- 141
  · eloc hp   -- 142
  · edead hp   -- 143
  · edec hp "txq"   -- 144
  · ebr hp   -- 145
  · eloc hp   -- 146
  · eloc hp   -- 147
  · edead hp   -- 148
  · eloc hp   -- 149
  · ebr hp   -- 150
  · eloc hp   -- 151
  · eloc hp   -- 152
  · edead hp   -- 153
  · eloc hp   -- 154
  · eloc hp   -- 155
  · ebr hp   -- 156
  · eloc hp   -- 157
  · ebr hp   -- 158
  · eloc hp   -- 159
  · eloc hp   -- 160
  · eloc hp   -- 161
  · eloc hp   -- 162
  · ebr hp   -- 163
  · eloc hp   -- 164
  · eloc hp   -- 165
  · edead hp   -- 166
  · eloc hp   -- 167
  · eloc hp   -- 168
  · ebr hp   -- 169
  · eloc hp   -- 170
  · eloc hp   -- 171
  · ebr hp   -- 172
  · eloc hp   -- 173
  · eloc hp   -- 174
  · eloc hp   -- 175
  · ebr hp   -- 176
  · eloc hp   -- 177
  · eloc hp   -- 178
  · eloc hp   -- 179
  · ebr hp   -- 180
  · einc hp "rxq"   -- 181
  · ebump hp   -- 182
  · eloc hp   -- 183
  · einc hp "txq"   -- 184
  · ebump hp   -- 185
  · eloc hp   -- 186
  · step_halted prog prog_eq h (s.cpu k).pc

theorem Inv_reach {s : Sys n} (hr : Reach prog (init n) s) : Inv s :=
  Reach.inv Inv_init (fun s i v h => Inv_step s i v h) hr

/-! ## What the invariant says of a run -/

/-- One owner: no two CPUs hold the device at once, and a holder
sees the open count 1, so another open's exchange of 0 for 1 fails
(EBUSY) while it holds. -/
theorem open_exclusive {s : Sys n} (hr : Reach prog (init n) s) :
    (∀ j k, held (s.cpu j) → held (s.cpu k) → j = k) ∧
      (∀ k, held (s.cpu k) → s.g "owner" 0 = 1) :=
  ⟨(Inv_reach hr).excl, (Inv_reach hr).own⟩

/-- A reader in the wait whose sequence word is still what it read,
with a frame held by the driver, has a wake on its way. -/
theorem no_lost_wakeup_reader {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n)
    (hp : 90 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 98)
    (hq : s.g "seq" 0 = (s.cpu k).l "sq") (hc : s.g "rxq" 0 ≠ 0) :
    ∃ j, Owes (s.cpu j) := by
  have hk := (Inv_reach hr).cpu k
  rcases hk.slr (by omega) (hk.czr (by omega)) hq with h1 | h1
  · exact absurd h1 hc
  · exact h1

/-- A writer in the wait whose sequence word is still what it read,
with a transmit buffer free, has a wake on its way. -/
theorem no_lost_wakeup_writer {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n)
    (hp : 154 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 162)
    (hq : s.g "seq" 0 = (s.cpu k).l "sq") (hc : s.g "txq" 0 ≠ 0) :
    ∃ j, Owes (s.cpu j) := by
  have hk := (Inv_reach hr).cpu k
  rcases hk.slw (by omega) (hk.czw (by omega)) hq with h1 | h1
  · exact absurd h1 hc
  · exact h1

set_option maxRecDepth 20000 in
/-- The debt is paid: a CPU that owes a wake counts the sequence word
up at its next step. -/
theorem owe_paid (s : Sys n) (j : Fin n) (v : Nat) (ho : Owes (s.cpu j)) :
    (step prog s j v).g "seq" 0 = s.g "seq" 0 + 1 := by
  rcases ho with hp | hp
  · step_simp hp prog_eq; simp [Store.set_def]
  · step_simp hp prog_eq; simp [Store.set_def]

/-- What reaches the driver's send is a frame's length: NET_FRAME_MIN
to NET_FRAME_MAX bytes. -/
theorem send_len {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n)
    (hp : (117 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 128) ∨ (138 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 149)) :
    14 ≤ (s.cpu k).l "len" ∧ (s.cpu k).l "len" ≤ 1514 :=
  ⟨((Inv_reach hr).cpu k).slo (by omega), ((Inv_reach hr).cpu k).shi (by omega)⟩

/-! ## x86-TSO -/

/-- The program has no plain store. -/
theorem prog_storeFree : storeFree prog = true := by
  rw [prog_eq]; decide

/-- Every state an x86-TSO run reaches is one a sequentially
consistent run reaches, with every store buffer empty. -/
theorem netdev_tso {T : SysT n} (h : ReachT prog (initT n) T) :
    Reach prog (init n) T.toSC ∧ ∀ j, T.buf j = [] :=
  ReachT_storeFree prog_storeFree h

theorem open_exclusive_tso {T : SysT n} (h : ReachT prog (initT n) T) :
    (∀ j k, held (T.cpu j) → held (T.cpu k) → j = k) ∧
      (∀ k, held (T.cpu k) → T.g "owner" 0 = 1) :=
  open_exclusive (netdev_tso h).1

theorem no_lost_wakeup_reader_tso {T : SysT n} (h : ReachT prog (initT n) T) (k : Fin n)
    (hp : 90 ≤ (T.cpu k).pc ∧ (T.cpu k).pc ≤ 98)
    (hq : T.g "seq" 0 = (T.cpu k).l "sq") (hc : T.g "rxq" 0 ≠ 0) :
    ∃ j, Owes (T.cpu j) :=
  no_lost_wakeup_reader (netdev_tso h).1 k hp hq hc

theorem no_lost_wakeup_writer_tso {T : SysT n} (h : ReachT prog (initT n) T) (k : Fin n)
    (hp : 154 ≤ (T.cpu k).pc ∧ (T.cpu k).pc ≤ 162)
    (hq : T.g "seq" 0 = (T.cpu k).l "sq") (hc : T.g "txq" 0 ≠ 0) :
    ∃ j, Owes (T.cpu j) :=
  no_lost_wakeup_writer (netdev_tso h).1 k hp hq hc

/-- info: 'Files.Netdev.Inv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Inv_reach
/-- info: 'Files.Netdev.netdev_tso' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms netdev_tso

end Files.Netdev
