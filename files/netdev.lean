-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Sem
import model.Tactics

/-!
# files/netdev.lean

The frame descriptor /dev/net0 (files/INVARIANTS.md, "file_ops",
netdev; PLAN.md, n1j): the program. What is the file's own: the open
count (one owner of the device: the survey's option (A)), the
readiness test, and the wait and wake against the driver's queue.
The driver is devices/virtio/virtio_net.c, trusted, through the
interface n1i declared (devices/virtio/virtio_net.h); the bytes of a
frame are the trusted glue's (files/netdev_glue.c), copied to and
from user memory by the file layer's proved paths (files/rw.lean,
syscall/ucopy.lean).

The model's words, all scalars: `owner`, the open count (the C's
`netdev_owner`, the one word of memory this program writes); `rxq`,
the frames the driver holds for a reader; `txq`, the transmit buffers
not with the device; `seq`, the driver's sequence word. The last
three are the driver's, read and changed here only through its calls,
each of which the program names by the text of its C call and models
by a body:

* `r = virtio_net_recv(buf, cap)`: one frame taken, its length
  (NET_FRAME_MIN..NET_FRAME_MAX) returned, or 0 when none waits
  (`recvBody`: the count decremented by an exchange, atomically, as
  the driver's lock makes it);
* `s = virtio_net_send(buf, len)`: a transmit buffer taken (NET_OK),
  or NET_FULL when none is free (`sendBody`), for a length the
  caller has checked;
* `virtio_net_readable()`, `netdev_tx_room()`: a load of the count;
* `sq = virtio_net_seq()`: a load of the sequence word;
* `ws = virtio_net_wait(sq, 0)`: SLEEPQ_INTR, or back once the word
  is no longer `sq` (`waitBody`, as the eventfd's).

The driver's own moves are two rounds of the test, by any CPU at any
time, as often as it likes: a frame queued (`rxq` counted up, then the
sequence word: net_wake after rx_one's queueing) and a transmit buffer
returned (`txq` counted up, then the sequence word: tx_one's free,
then net_wake). That is the order n1i's contract states ("it counts
up, with a wake and poll_notify, after each frame queued and each
transmit buffer returned"); the model asks nothing else of the device,
so its bounds (NET_RXQ_MAX, VIRTQ_N) are not assumed: more runs, the
same theorems.

## What a call answers

`r = netdev_open()`: 0, the caller now the device's one owner, any
frames the driver held dropped; or ERR(EBUSY) while another open is
live. `netdev_release()`: the frames held dropped, then the device
free. `r = netdev_take(nb)`: a frame's length (the frame in the
caller's stage, netdev_glue.c's), 0 on a non-blocking file with none
(the caller's EAGAIN), or NETDEV_INTR (2^64 - 1) when a signal ends
the sleep. `r = netdev_send(buf, len, nb)`: 0, the frame the device's;
ERR(EINVAL) below an Ethernet header; ERR(EMSGSIZE) above the MTU and
the header (NET_FRAME_MAX); ERR(EAGAIN) with every transmit buffer
out on a non-blocking file; ERR(ERESTARTSYS). `ev = netdev_poll()`:
POLLIN with a frame held, POLLOUT with a transmit buffer free.

## The test

Every CPU, forever: opens (if it holds no open), releases (if it
does), takes, sends with any length, polls, or plays the driver.
-/

set_option warningAsError true

namespace Files.Netdev
open Model

def frameMin : Expr := .sym "NET_FRAME_MIN" 14
def frameMax : Expr := .sym "NET_FRAME_MAX" 1514
def netOK : Expr := .sym "NET_OK" 0
def netFULL : Expr := .sym "(uint64_t)NET_FULL" (2 ^ 64 - 3)
def ndIntr : Expr := .sym "NETDEV_INTR" (2 ^ 64 - 1)
def errEAGAIN : Expr := .sym "ERR(EAGAIN)" (2 ^ 64 - 11)
def errEBUSY : Expr := .sym "ERR(EBUSY)" (2 ^ 64 - 16)
def errEINVAL : Expr := .sym "ERR(EINVAL)" (2 ^ 64 - 22)
def errEMSGSIZE : Expr := .sym "ERR(EMSGSIZE)" (2 ^ 64 - 90)
def errRESTART : Expr := .sym "ERR(ERESTARTSYS)" (2 ^ 64 - 512)
def sqWOKEN : Expr := .sym "SLEEPQ_WOKEN" 1
def sqINTR : Expr := .sym "SLEEPQ_INTR" 3
def pollIN : Expr := .sym "POLLIN" 1
def pollOUT : Expr := .sym "POLLOUT" 4

def v (x : String) : Expr := .var x

def ownerR : Ref := Ref.scalar "owner"
def rxqR : Ref := Ref.scalar "rxq"
def txqR : Ref := Ref.scalar "txq"
def seqR : Ref := Ref.scalar "seq"

/-- A statement list as a sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

/-- The driver's take of one frame: 0, or a length. -/
def recvBody : Stmt := .block (.«while» .tt (seqs [
  .load "c" rxqR,
  .ite (.eq (v "c") (.lit 0)) (seqs [.assign "r" (.lit 0), .ret]) .skip,
  .cas "old" rxqR (v "c") (.sub (v "c") (.lit 1)),
  .ite (.eq (v "old") (v "c"))
    (seqs [.choose "x" (.lit 1501), .assign "r" (.add frameMin (v "x")), .ret]) .skip]))

/-- The driver's take of a transmit buffer: NET_OK, or NET_FULL. -/
def sendBody : Stmt := .block (.«while» .tt (seqs [
  .load "c" txqR,
  .ite (.eq (v "c") (.lit 0)) (seqs [.assign "s" netFULL, .ret]) .skip,
  .cas "old" txqR (v "c") (.sub (v "c") (.lit 1)),
  .ite (.eq (v "old") (v "c")) (seqs [.assign "s" netOK, .ret]) .skip]))

def recvT : Stmt := .call "r = virtio_net_recv(netdev_stage(), NET_FRAME_MAX)" recvBody
def recvD : Stmt := .call "r = virtio_net_recv(netdev_sink, 0)" recvBody
def sendC : Stmt := .call "s = (uint64_t)virtio_net_send(buf, len)" sendBody
def seqLoad : Stmt := .call "sq = virtio_net_seq()" (.load "sq" seqR)

/-- `ws = virtio_net_wait(sq, 0)`: interrupted, or back once the word
is no longer `sq`. -/
def waitBody : Stmt := seqs [
  .assign "ws" sqWOKEN,
  .load "cs" seqR,
  .«while» (.and (.eq (v "cs") (v "sq")) (.ne (v "ws") sqINTR)) (seqs [
    .choose "sg" (.lit 2),
    .ite (.ne (v "sg") (.lit 0)) (.assign "ws" sqINTR) .skip,
    .load "cs" seqR])]

def wait : Stmt := .call "ws = virtio_net_wait(sq, 0)" waitBody

/-- The frames the driver holds, dropped: taken until none is. -/
def drain : Stmt := seqs [
  .assign "r" (.lit 1),
  .«while» (.ne (v "r") (.lit 0)) recvD]

/-- `r = netdev_open()`: the open count from 0 to 1 by one exchange,
or EBUSY; then the frames held from before dropped. -/
def openS : Stmt := .block (seqs [
  .cas "old" ownerR (.lit 0) (.lit 1),
  .ite (.ne (v "old") (.lit 0)) (seqs [.assign "r" errEBUSY, .ret]) .skip,
  .ghost (.assign "mine" (.lit 1)),
  drain,
  .assign "r" (.lit 0)])

/-- `netdev_release()`: the frames held dropped, then the count 0. -/
def releaseS : Stmt := seqs [
  drain,
  .xchg "_" ownerR (.lit 0),
  .ghost (.assign "mine" (.lit 0))]

/-- `r = netdev_take(nb)`: a frame, or 0 when non-blocking, or a
sleep: the sequence word loaded before the second try. -/
def take : Stmt := .block (.«while» .tt (seqs [
  recvT,
  .ite (.ne (v "r") (.lit 0)) .ret .skip,
  .ite (.ne (v "nb") (.lit 0)) .ret .skip,
  seqLoad,
  recvT,
  .ite (.ne (v "r") (.lit 0)) .ret .skip,
  wait,
  .ite (.eq (v "ws") sqINTR) (seqs [.assign "r" ndIntr, .ret]) .skip]))

/-- `r = netdev_send(buf, len, nb)`: the length checked, then a
transmit buffer, or EAGAIN when non-blocking, or a sleep: the
sequence word loaded before the second try. -/
def send : Stmt := .block (seqs [
  .ite (.lt (v "len") frameMin) (seqs [.assign "r" errEINVAL, .ret]) .skip,
  .ite (.lt frameMax (v "len")) (seqs [.assign "r" errEMSGSIZE, .ret]) .skip,
  .«while» .tt (seqs [
    sendC,
    .ite (.eq (v "s") netOK) (seqs [.assign "r" (.lit 0), .ret]) .skip,
    .ite (.ne (v "nb") (.lit 0)) (seqs [.assign "r" errEAGAIN, .ret]) .skip,
    seqLoad,
    sendC,
    .ite (.eq (v "s") netOK) (seqs [.assign "r" (.lit 0), .ret]) .skip,
    wait,
    .ite (.eq (v "ws") sqINTR) (seqs [.assign "r" errRESTART, .ret]) .skip])])

/-- `ev = netdev_poll()`: readable with a frame held, writable with a
transmit buffer free. -/
def poll : Stmt := seqs [
  .assign "ev" (.lit 0),
  .call "rd = virtio_net_readable()" (.load "rd" rxqR),
  .ite (.ne (v "rd") (.lit 0)) (.assign "ev" (.add (v "ev") pollIN)) .skip,
  .call "wr = netdev_tx_room()" (.load "wr" txqR),
  .ite (.ne (v "wr") (.lit 0)) (.assign "ev" (.add (v "ev") pollOUT)) .skip]

/-- The driver: a frame queued, or a transmit buffer back; each then
the wake. -/
def drvRx : Stmt := seqs [.fetchAdd "_" rxqR (.lit 1), .fetchAdd "_" seqR (.lit 1)]
def drvTx : Stmt := seqs [.fetchAdd "_" txqR (.lit 1), .fetchAdd "_" seqR (.lit 1)]

/-- What every CPU in the proof runs, forever. -/
def test : Stmt :=
  .«while» .tt (seqs [
    .choose "op" (.lit 7),
    .ite (.eq (v "op") (.lit 0))
      (.ite (.eq (v "mine") (.lit 0)) (.call "r = netdev_open()" openS) .skip)
      (.ite (.eq (v "op") (.lit 1))
        (.ite (.eq (v "mine") (.lit 1)) (.call "netdev_release()" releaseS) .skip)
        (.ite (.eq (v "op") (.lit 2))
          (seqs [.choose "nb" (.lit 2), .call "r = netdev_take(nb)" take])
          (.ite (.eq (v "op") (.lit 3))
            (seqs [.choose "len" (.lit (2 ^ 64)), .choose "nb" (.lit 2),
                   .call "r = netdev_send(buf, len, nb)" send])
            (.ite (.eq (v "op") (.lit 4))
              (.call "ev = netdev_poll()" poll)
              (.ite (.eq (v "op") (.lit 5)) drvRx drvTx)))))])

def prog : List Instr := compile test 0

set_option maxRecDepth 16000 in
/-- The flat form, so pcs can be named in the invariant
(`#eval IO.println (progEqSource prog)` prints it). -/
theorem prog_eq : prog =
    [
      .br .tt 187,   -- 0
      .choose "op" (.lit 7),   -- 1
      .br (.eq (.var "op") (.lit 0)) 29,   -- 2
      .br (.eq (.var "mine") (.lit 0)) 28,   -- 3
      .cas "old" (Ref.scalar "owner") (.lit 0) (.lit 1),   -- 4
      .br (.ne (.var "old") (.lit 0)) 9,   -- 5
      .assign "r" (.sym "ERR(EBUSY)" 18446744073709551600),   -- 6
      .jmp 27,   -- 7
      .jmp 9,   -- 8
      .assign "mine" (.lit 1),   -- 9
      .assign "r" (.lit 1),   -- 10
      .br (.ne (.var "r") (.lit 0)) 26,   -- 11
      .br .tt 25,   -- 12
      .load "c" (Ref.scalar "rxq"),   -- 13
      .br (.eq (.var "c") (.lit 0)) 18,   -- 14
      .assign "r" (.lit 0),   -- 15
      .jmp 25,   -- 16
      .jmp 18,   -- 17
      .cas "old" (Ref.scalar "rxq") (.var "c") (.sub (.var "c") (.lit 1)),   -- 18
      .br (.eq (.var "old") (.var "c")) 24,   -- 19
      .choose "x" (.lit 1501),   -- 20
      .assign "r" (.add (.sym "NET_FRAME_MIN" 14) (.var "x")),   -- 21
      .jmp 25,   -- 22
      .jmp 24,   -- 23
      .jmp 12,   -- 24
      .jmp 11,   -- 25
      .assign "r" (.lit 0),   -- 26
      .jmp 28,   -- 27
      .jmp 186,   -- 28
      .br (.eq (.var "op") (.lit 1)) 51,   -- 29
      .br (.eq (.var "mine") (.lit 1)) 50,   -- 30
      .assign "r" (.lit 1),   -- 31
      .br (.ne (.var "r") (.lit 0)) 47,   -- 32
      .br .tt 46,   -- 33
      .load "c" (Ref.scalar "rxq"),   -- 34
      .br (.eq (.var "c") (.lit 0)) 39,   -- 35
      .assign "r" (.lit 0),   -- 36
      .jmp 46,   -- 37
      .jmp 39,   -- 38
      .cas "old" (Ref.scalar "rxq") (.var "c") (.sub (.var "c") (.lit 1)),   -- 39
      .br (.eq (.var "old") (.var "c")) 45,   -- 40
      .choose "x" (.lit 1501),   -- 41
      .assign "r" (.add (.sym "NET_FRAME_MIN" 14) (.var "x")),   -- 42
      .jmp 46,   -- 43
      .jmp 45,   -- 44
      .jmp 33,   -- 45
      .jmp 32,   -- 46
      .xchg "_" (Ref.scalar "owner") (.lit 0),   -- 47
      .assign "mine" (.lit 0),   -- 48
      .jmp 50,   -- 49
      .jmp 186,   -- 50
      .br (.eq (.var "op") (.lit 2)) 105,   -- 51
      .choose "nb" (.lit 2),   -- 52
      .br .tt 104,   -- 53
      .br .tt 67,   -- 54
      .load "c" (Ref.scalar "rxq"),   -- 55
      .br (.eq (.var "c") (.lit 0)) 60,   -- 56
      .assign "r" (.lit 0),   -- 57
      .jmp 67,   -- 58
      .jmp 60,   -- 59
      .cas "old" (Ref.scalar "rxq") (.var "c") (.sub (.var "c") (.lit 1)),   -- 60
      .br (.eq (.var "old") (.var "c")) 66,   -- 61
      .choose "x" (.lit 1501),   -- 62
      .assign "r" (.add (.sym "NET_FRAME_MIN" 14) (.var "x")),   -- 63
      .jmp 67,   -- 64
      .jmp 66,   -- 65
      .jmp 54,   -- 66
      .br (.ne (.var "r") (.lit 0)) 70,   -- 67
      .jmp 104,   -- 68
      .jmp 70,   -- 69
      .br (.ne (.var "nb") (.lit 0)) 73,   -- 70
      .jmp 104,   -- 71
      .jmp 73,   -- 72
      .load "sq" (Ref.scalar "seq"),   -- 73
      .br .tt 87,   -- 74
      .load "c" (Ref.scalar "rxq"),   -- 75
      .br (.eq (.var "c") (.lit 0)) 80,   -- 76
      .assign "r" (.lit 0),   -- 77
      .jmp 87,   -- 78
      .jmp 80,   -- 79
      .cas "old" (Ref.scalar "rxq") (.var "c") (.sub (.var "c") (.lit 1)),   -- 80
      .br (.eq (.var "old") (.var "c")) 86,   -- 81
      .choose "x" (.lit 1501),   -- 82
      .assign "r" (.add (.sym "NET_FRAME_MIN" 14) (.var "x")),   -- 83
      .jmp 87,   -- 84
      .jmp 86,   -- 85
      .jmp 74,   -- 86
      .br (.ne (.var "r") (.lit 0)) 90,   -- 87
      .jmp 104,   -- 88
      .jmp 90,   -- 89
      .assign "ws" (.sym "SLEEPQ_WOKEN" 1),   -- 90
      .load "cs" (Ref.scalar "seq"),   -- 91
      .br (.and (.eq (.var "cs") (.var "sq")) (.ne (.var "ws") (.sym "SLEEPQ_INTR" 3))) 99,   -- 92
      .choose "sg" (.lit 2),   -- 93
      .br (.ne (.var "sg") (.lit 0)) 97,   -- 94
      .assign "ws" (.sym "SLEEPQ_INTR" 3),   -- 95
      .jmp 97,   -- 96
      .load "cs" (Ref.scalar "seq"),   -- 97
      .jmp 92,   -- 98
      .br (.eq (.var "ws") (.sym "SLEEPQ_INTR" 3)) 103,   -- 99
      .assign "r" (.sym "NETDEV_INTR" 18446744073709551615),   -- 100
      .jmp 104,   -- 101
      .jmp 103,   -- 102
      .jmp 53,   -- 103
      .jmp 186,   -- 104
      .br (.eq (.var "op") (.lit 3)) 169,   -- 105
      .choose "len" (.lit 18446744073709551616),   -- 106
      .choose "nb" (.lit 2),   -- 107
      .br (.lt (.var "len") (.sym "NET_FRAME_MIN" 14)) 112,   -- 108
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 109
      .jmp 168,   -- 110
      .jmp 112,   -- 111
      .br (.lt (.sym "NET_FRAME_MAX" 1514) (.var "len")) 116,   -- 112
      .assign "r" (.sym "ERR(EMSGSIZE)" 18446744073709551526),   -- 113
      .jmp 168,   -- 114
      .jmp 116,   -- 115
      .br .tt 168,   -- 116
      .br .tt 129,   -- 117
      .load "c" (Ref.scalar "txq"),   -- 118
      .br (.eq (.var "c") (.lit 0)) 123,   -- 119
      .assign "s" (.sym "(uint64_t)NET_FULL" 18446744073709551613),   -- 120
      .jmp 129,   -- 121
      .jmp 123,   -- 122
      .cas "old" (Ref.scalar "txq") (.var "c") (.sub (.var "c") (.lit 1)),   -- 123
      .br (.eq (.var "old") (.var "c")) 128,   -- 124
      .assign "s" (.sym "NET_OK" 0),   -- 125
      .jmp 129,   -- 126
      .jmp 128,   -- 127
      .jmp 117,   -- 128
      .br (.eq (.var "s") (.sym "NET_OK" 0)) 133,   -- 129
      .assign "r" (.lit 0),   -- 130
      .jmp 168,   -- 131
      .jmp 133,   -- 132
      .br (.ne (.var "nb") (.lit 0)) 137,   -- 133
      .assign "r" (.sym "ERR(EAGAIN)" 18446744073709551605),   -- 134
      .jmp 168,   -- 135
      .jmp 137,   -- 136
      .load "sq" (Ref.scalar "seq"),   -- 137
      .br .tt 150,   -- 138
      .load "c" (Ref.scalar "txq"),   -- 139
      .br (.eq (.var "c") (.lit 0)) 144,   -- 140
      .assign "s" (.sym "(uint64_t)NET_FULL" 18446744073709551613),   -- 141
      .jmp 150,   -- 142
      .jmp 144,   -- 143
      .cas "old" (Ref.scalar "txq") (.var "c") (.sub (.var "c") (.lit 1)),   -- 144
      .br (.eq (.var "old") (.var "c")) 149,   -- 145
      .assign "s" (.sym "NET_OK" 0),   -- 146
      .jmp 150,   -- 147
      .jmp 149,   -- 148
      .jmp 138,   -- 149
      .br (.eq (.var "s") (.sym "NET_OK" 0)) 154,   -- 150
      .assign "r" (.lit 0),   -- 151
      .jmp 168,   -- 152
      .jmp 154,   -- 153
      .assign "ws" (.sym "SLEEPQ_WOKEN" 1),   -- 154
      .load "cs" (Ref.scalar "seq"),   -- 155
      .br (.and (.eq (.var "cs") (.var "sq")) (.ne (.var "ws") (.sym "SLEEPQ_INTR" 3))) 163,   -- 156
      .choose "sg" (.lit 2),   -- 157
      .br (.ne (.var "sg") (.lit 0)) 161,   -- 158
      .assign "ws" (.sym "SLEEPQ_INTR" 3),   -- 159
      .jmp 161,   -- 160
      .load "cs" (Ref.scalar "seq"),   -- 161
      .jmp 156,   -- 162
      .br (.eq (.var "ws") (.sym "SLEEPQ_INTR" 3)) 167,   -- 163
      .assign "r" (.sym "ERR(ERESTARTSYS)" 18446744073709551104),   -- 164
      .jmp 168,   -- 165
      .jmp 167,   -- 166
      .jmp 116,   -- 167
      .jmp 186,   -- 168
      .br (.eq (.var "op") (.lit 4)) 180,   -- 169
      .assign "ev" (.lit 0),   -- 170
      .load "rd" (Ref.scalar "rxq"),   -- 171
      .br (.ne (.var "rd") (.lit 0)) 175,   -- 172
      .assign "ev" (.add (.var "ev") (.sym "POLLIN" 1)),   -- 173
      .jmp 175,   -- 174
      .load "wr" (Ref.scalar "txq"),   -- 175
      .br (.ne (.var "wr") (.lit 0)) 179,   -- 176
      .assign "ev" (.add (.var "ev") (.sym "POLLOUT" 4)),   -- 177
      .jmp 179,   -- 178
      .jmp 186,   -- 179
      .br (.eq (.var "op") (.lit 5)) 184,   -- 180
      .fetchAdd "_" (Ref.scalar "rxq") (.lit 1),   -- 181
      .fetchAdd "_" (Ref.scalar "seq") (.lit 1),   -- 182
      .jmp 186,   -- 183
      .fetchAdd "_" (Ref.scalar "txq") (.lit 1),   -- 184
      .fetchAdd "_" (Ref.scalar "seq") (.lit 1),   -- 185
      .jmp 0   -- 186
    ] := by
  decide

end Files.Netdev
