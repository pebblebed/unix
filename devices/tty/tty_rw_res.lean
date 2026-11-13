-- Copyright 2026 Pebblebed Management Company, LLC.
import devices.tty.tty_rw
import devices.tty.ldisc_set

/-!
# devices/tty/tty_rw_res.lean

What the terminal's calls return and leave. Proof only; beside
devices/tty/tty_rw.lean, whose theorems state a byte's call, a read's
take and a poll's call of the discipline (`run_spec1`, `run_spec2`,
`PollRes`) and nothing of what the calls do with those results, and
devices/tty/ldisc_set.lean, which states new settings (`run_spec5`).
PLAN.md's G9: the results that tools/sim_mutate.py's run of
tty_rw_sim.lean found stated by no clause.

Each theorem is of a call's run in tty_rw.lean's program `progR`, by
one CPU alone (`xrun`: `n` steps of `execInstr`, the environment
answering `v` at each choose), entered at the call's first pc or at
the acquire's return and left at its last; `xrun_step` makes such a
run one of the system's (`step`, `Reach`), and `frun_xrun` makes a
region's run (`frun` of the program cut at the region's end) one of
the whole program's, so the triples the regions were proved with are
used as they are. That other CPUs move no word a run under the lock
reads is tty_rw.lean's (`closed`, `tbl_ok`, `follows` in
ldisc_set.lean's `section_set`); outside the lock a run alone is what
the call does when nothing else moves the terminal.

What is proved:

* (a) tty_ioctl. `dispatch`: from the acquire's return (446) to the
  release (513) each request reaches its arm, and the terminal and
  `r` are `DispPost`'s (`dispTio`, `dispSt`, `dispR`): new settings as
  ldisc_set.lean's `SetPost` (after TCSETSF's flush), TCFLSH's flush
  with TCIFLUSH or TCIOFLUSH, nothing for TCOFLUSH, EINVAL for any
  other argument, nothing for TCGETS, the window size's two and
  FIONREAD, ENOTTY for any other request. `ioctl_run`, `ioctl_sys`:
  the whole call, 426 to 518, the lock free: it returns `ioctlRet`
  (proc's answer for proc's five requests and for a change proc
  refused, else the dispatch's) and leaves `IoctlPost`.
* (b) The flushes: `run_flush4` (TCSETSF's, 451 to 456) and
  `run_flush6` (TCFLSH's, 502 to 507) leave `Spec.flush`'s input, the
  settings and the echo as they were; `dispatch` uses both.
* (c) `poll_run`: tty_poll, 374 to 401, the lock free, returns
  POLLOUT with POLLIN exactly when `Spec.readable` (`pollRet`), and
  leaves the terminal as it was.
* (d) `write_run`: tty_write, 519 to 528, returns proc's error when
  TOSTOP's word is set and proc answers one, else the count
  (`writeRet`); it writes no word.
* (e) tty_read. `read_run`: from its take (283), memory is the take's
  (`TakePostL`) and the call returns the count taken when the take
  answered, EAGAIN when not and O_NONBLOCK was loaded set, and is past
  the release with the sequence word read (360) when not and it was
  not. `read_woken`: after the wait, SLEEPQ_INTR ends it with
  ERESTARTSYS, anything else is another turn (259). `read_checked`:
  proc's error for a background reader is returned at once. A read
  answered with no bytes returns 0, the count taken.
* (f) `byte_run`: a byte's call, 16 to the signal's test (244),
  leaves `InPost`'s memory with the signal `Spec.input` gives in `sg`
  and the foreground group's word in `pg`; `byte_signal`:
  `proc_send_pgrp` (245) runs exactly when both are nonzero (`sends`).

The checks of these on executions are devices/tty/tty_rw_sim.lean's
`dispPostB`, `ioctlRetB` and the poll's, write's, read's and signal's
beside them.

What it does not say: proc's answers, the clock and the five copies
are primitives (tty_rw.lean) and any value here; TOSTOP, O_NONBLOCK
and the foreground group are words the program only reads, written
by the settings' trusted copy, files/ and proc/ (to the model none
of the twenty-one words the copy stores is TOSTOP); the wake after new
settings and after a byte is tty_rw.lean's `wake_called` and
tty_rw_wait.lean's. Sequentially consistent; one thread per CPU.
-/

set_option warningAsError true

namespace Devices.Tty.Res
open Model Model.Seq Devices.Tty Devices.Tty.RW

/-! ## One CPU's steps, alone -/

/-- `n` steps of one CPU alone, the environment handing it `v` at
each: `execInstr`, which is `step`'s for every instruction of `progR`
(`xrun_step`). Unlike `frun` it takes chooses and exchanges. -/
def xrun (prog : List Instr) (v : Nat) : Nat → Store → Cpu → Option (Store × Cpu)
  | 0, g, c => some (g, c)
  | n + 1, g, c =>
    match prog[c.pc]? with
    | some ins => xrun prog v n (execInstr g c v ins).1 (execInstr g c v ins).2
    | none => none

theorem xrun_one {prog : List Instr} {v n : Nat} {g : Store} {c : Cpu} {ins : Instr}
    (h : prog[c.pc]? = some ins) :
    xrun prog v (n + 1) g c = xrun prog v n (execInstr g c v ins).1 (execInstr g c v ins).2 := by
  simp [xrun, h]

theorem xrun_add {prog : List Instr} {v : Nat} :
    ∀ {a b : Nat} {g : Store} {c : Cpu} {g1 : Store} {c1 : Cpu},
      xrun prog v a g c = some (g1, c1) → xrun prog v (a + b) g c = xrun prog v b g1 c1
  | 0, b, g, c, g1, c1, h => by
    simp only [xrun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | a + 1, b, g, c, g1, c1, h => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    unfold xrun at h
    cases hi : prog[c.pc]? with
    | none => simp [hi] at h
    | some ins => simp only [hi] at h; rw [xrun_one hi]; exact xrun_add h

theorem xrun_trans {prog : List Instr} {v a b : Nat} {g : Store} {c : Cpu} {g1 : Store}
    {c1 : Cpu} {r : Store × Cpu} (h1 : xrun prog v a g c = some (g1, c1))
    (h2 : xrun prog v b g1 c1 = some r) : xrun prog v (a + b) g c = some r := by
  rw [xrun_add h1, h2]

theorem exec_id (g : Store) (c : Cpu) (v : Nat) (ins : Instr) : (execInstr g c v ins).2.id = c.id := by
  cases ins <;> rfl

/-- A run keeps the CPU's index. -/
theorem xrun_id {prog : List Instr} {v : Nat} :
    ∀ {n : Nat} {g : Store} {c : Cpu} {r : Store × Cpu}, xrun prog v n g c = some r → r.2.id = c.id
  | 0, g, c, r, h => by simp only [xrun, Option.some.injEq] at h; rw [← h]
  | n + 1, g, c, r, h => by
    unfold xrun at h
    cases hi : prog[c.pc]? with
    | none => simp [hi] at h
    | some ins => simp only [hi] at h; rw [xrun_id h, exec_id]

/-- An instruction `frun` takes does not read the environment. -/
theorem exec_ok {B : Bounds} {g : Store} {c : Cpu} {ins : Instr} (h : okInstr B c ins = true)
    (v : Nat) : execInstr g c v ins = execInstr g c 0 ins := by
  cases ins <;> simp [okInstr] at h <;> rfl

/-- A run of a region (`frun` of the program cut at its end) is a run
of the whole program. -/
theorem frun_xrun {B : Bounds} {prog : List Instr} {N v : Nat} :
    ∀ {m : Nat} {g : Store} {c : Cpu} {r : Store × Cpu},
      frun B (prog.take N) m g c = some r → xrun prog v m g c = some r
  | 0, g, c, r, h => by simpa [frun, xrun] using h
  | m + 1, g, c, r, h => by
    obtain ⟨r1, hs, hr⟩ := frun_succ h
    have hs' := fstep_take hs
    unfold fstep at hs'
    cases hi : prog[c.pc]? with
    | none => simp [hi] at hs'
    | some ins =>
      simp only [hi] at hs'
      by_cases hok : okInstr B c ins = true
      · simp only [hok, ite_true, Option.some.injEq] at hs'
        rw [xrun_one hi, exec_ok hok v, hs']
        exact frun_xrun hr
      · simp [hok] at hs'

/-- Not a context switch, which `step` treats apart. -/
def plainI : Instr → Bool
  | .switch _ _ | .ctxinit _ _ => false
  | _ => true

/-- `progR` has no context switch: `step` is `execInstr` everywhere. -/
theorem progR_plain : progR.all plainI = true := by decide +kernel

theorem step_plain {N : Nat} {prog : List Instr} {s : Sys N} {k : Fin N} {v : Nat} {ins : Instr}
    (hi : prog[(s.cpu k).pc]? = some ins) (hp : plainI ins = true) :
    (step prog s k v).g = (execInstr s.g (s.cpu k) v ins).1 ∧
      (step prog s k v).cpu k = (execInstr s.g (s.cpu k) v ins).2 := by
  unfold step; rw [hi]; cases ins <;> simp [plainI] at hp <;> simp [upd]

theorem reach_pre {N : Nat} {prog : List Instr} {s t : Sys N} {k : Fin N} {v : Nat}
    (h : Reach prog (step prog s k v) t) : Reach prog s t := by
  induction h with
  | refl => exact .next k v .refl
  | next j w _ ih => exact .next j w ih

/-- A run alone is the system's: CPU `k` taking `n` steps with `v`
from `s` reaches a state whose memory and CPU `k` are the run's. -/
theorem xrun_step {N : Nat} {v : Nat} (k : Fin N) :
    ∀ {n : Nat} {s : Sys N} {r : Store × Cpu}, xrun progR v n s.g (s.cpu k) = some r →
      ∃ s', Reach progR s s' ∧ s'.g = r.1 ∧ s'.cpu k = r.2
  | 0, s, r, h => by
    simp only [xrun, Option.some.injEq] at h
    exact ⟨s, .refl, by rw [← h], by rw [← h]⟩
  | n + 1, s, r, h => by
    unfold xrun at h
    cases hi : progR[(s.cpu k).pc]? with
    | none => simp [hi] at h
    | some ins =>
      simp only [hi] at h
      have hpl : plainI ins = true := List.all_eq_true.mp progR_plain ins (List.mem_of_getElem? hi)
      obtain ⟨hg1, hc1⟩ := step_plain (v := v) hi hpl
      have h' : xrun progR v n (step progR s k v).g ((step progR s k v).cpu k) = some r := by
        rw [hg1, hc1]; exact h
      obtain ⟨s', hr, hg, hc⟩ := xrun_step k h'
      exact ⟨s', reach_pre hr, hg, hc⟩

/-! ## The instructions read by name -/

theorem at374 : progR[374]? = some (.assign "l" (.lit 1)) := by decide +kernel
theorem at375 : progR[375]? = some (.assign "me" .cpu) := by decide +kernel
theorem at376 : progR[376]? = some (.load "self" (Ref.at "current" (.var "me"))) := by decide +kernel
theorem at377 : progR[377]? = some (.br .tt 383) := by decide +kernel
theorem at378 : progR[378]? = some (.cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self")) := by decide +kernel
theorem at379 : progR[379]? = some (.br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 382) := by decide +kernel
theorem at380 : progR[380]? = some (.jmp 383) := by decide +kernel
theorem at248 : progR[248]? = some (.br (.eq (.var "f") (.lit 1)) 373) := by decide +kernel
theorem at249 : progR[249]? = some (.choose "r" (.lit 18446744073709551616)) := by decide +kernel
theorem at250 : progR[250]? = some (.br (.ne (.var "r") (.lit 0)) 253) := by decide +kernel
theorem at251 : progR[251]? = some (.jmp 372) := by decide +kernel
theorem at252 : progR[252]? = some (.jmp 253) := by decide +kernel
theorem at253 : progR[253]? = some (.choose "start" (.lit 18446744073709551616)) := by decide +kernel
theorem at260 : progR[260]? = some (.assign "l" (.lit 1)) := by decide +kernel
theorem at261 : progR[261]? = some (.assign "me" .cpu) := by decide +kernel
theorem at262 : progR[262]? = some (.load "self" (Ref.at "current" (.var "me"))) := by decide +kernel
theorem at263 : progR[263]? = some (.br .tt 269) := by decide +kernel
theorem at264 : progR[264]? = some (.cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self")) := by decide +kernel
theorem at265 : progR[265]? = some (.br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 268) := by decide +kernel
theorem at266 : progR[266]? = some (.jmp 269) := by decide +kernel
theorem at238 : progR[238]? = some (.load "sg" (Ref.scalar "sigout")) := by decide +kernel
theorem at239 : progR[239]? = some (.load "pg" (Ref.scalar "pgrp")) := by decide +kernel
theorem at240 : progR[240]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by decide +kernel
theorem at241 : progR[241]? = some (.br (.ne (.var "wake") (.lit 0)) 244) := by decide +kernel
theorem at242 : progR[242]? = some (.fetchAdd "_" (Ref.at "seq" (.lit 0)) (.lit 1)) := by decide +kernel
theorem at243 : progR[243]? = some (.jmp 244) := by decide +kernel
theorem at244 : progR[244]? = some (.br (.and (.ne (.var "sg") (.lit 0)) (.ne (.var "pg") (.lit 0))) 247) := by decide +kernel
theorem at245 : progR[245]? = some (.prim "proc_send_pgrp") := by decide +kernel
theorem at246 : progR[246]? = some (.jmp 247) := by decide +kernel
theorem at247 : progR[247]? = some (.jmp 528) := by decide +kernel
theorem at347 : progR[347]? = some (.br (.ne (.var "rdo") (.lit 0)) 352) := by decide +kernel
theorem at348 : progR[348]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by decide +kernel
theorem at349 : progR[349]? = some (.assign "r" (.var "got")) := by decide +kernel
theorem at350 : progR[350]? = some (.jmp 372) := by decide +kernel
theorem at351 : progR[351]? = some (.jmp 352) := by decide +kernel
theorem at352 : progR[352]? = some (.load "nb" (Ref.at "ffl" (.sym "O_NONBLOCK" 2048))) := by decide +kernel
theorem at353 : progR[353]? = some (.br (.ne (.var "nb") (.lit 0)) 358) := by decide +kernel
theorem at354 : progR[354]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by decide +kernel
theorem at355 : progR[355]? = some (.assign "r" (.sym "ERR(EAGAIN)" 18446744073709551605)) := by decide +kernel
theorem at356 : progR[356]? = some (.jmp 372) := by decide +kernel
theorem at357 : progR[357]? = some (.jmp 358) := by decide +kernel
theorem at358 : progR[358]? = some (.load "sq" (Ref.scalar "seq")) := by decide +kernel
theorem at359 : progR[359]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by decide +kernel
theorem at360 : progR[360]? = some (.load "cur" (Ref.scalar "seq")) := by decide +kernel
theorem at361 : progR[361]? = some (.choose "to" (.lit 2)) := by decide +kernel
theorem at362 : progR[362]? = some (.br (.and (.eq (.var "cur") (.var "sq")) (.eq (.var "to") (.lit 0))) 366) := by decide +kernel
theorem at363 : progR[363]? = some (.load "cur" (Ref.scalar "seq")) := by decide +kernel
theorem at364 : progR[364]? = some (.choose "to" (.lit 2)) := by decide +kernel
theorem at365 : progR[365]? = some (.jmp 362) := by decide +kernel
theorem at366 : progR[366]? = some (.choose "w" (.lit 4)) := by decide +kernel
theorem at367 : progR[367]? = some (.br (.eq (.var "w") (.sym "SLEEPQ_INTR" 3)) 371) := by decide +kernel
theorem at368 : progR[368]? = some (.assign "r" (.sym "ERR(ERESTARTSYS)" 18446744073709551104)) := by decide +kernel
theorem at369 : progR[369]? = some (.jmp 372) := by decide +kernel
theorem at370 : progR[370]? = some (.jmp 371) := by decide +kernel
theorem at371 : progR[371]? = some (.jmp 259) := by decide +kernel
theorem at372 : progR[372]? = some (.jmp 528) := by decide +kernel
theorem at396 : progR[396]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by decide +kernel
theorem at397 : progR[397]? = some (.assign "ev" (.sym "POLLOUT" 4)) := by decide +kernel
theorem at398 : progR[398]? = some (.br (.ne (.var "rd") (.lit 0)) 401) := by decide +kernel
theorem at399 : progR[399]? = some (.assign "ev" (.sym "POLLIN | POLLOUT" 5)) := by decide +kernel
theorem at400 : progR[400]? = some (.jmp 401) := by decide +kernel
theorem at401 : progR[401]? = some (.jmp 528) := by decide +kernel
theorem at426 : progR[426]? = some (.assign "r" (.lit 0)) := by decide +kernel
theorem at427 : progR[427]? = some (.br (.or (.eq (.var "req") (.sym "TIOCGPGRP" 21519)) (.or (.eq (.var "req") (.sym "TIOCSPGRP" 21520)) (.or (.eq (.var "req") (.sym "TIOCGSID" 21545)) (.or (.eq (.var "req") (.sym "TIOCSCTTY" 21518)) (.eq (.var "req") (.sym "TIOCNOTTY" 21538)))))) 431) := by decide +kernel
theorem at428 : progR[428]? = some (.choose "r" (.lit 18446744073709551616)) := by decide +kernel
theorem at429 : progR[429]? = some (.jmp 518) := by decide +kernel
theorem at430 : progR[430]? = some (.jmp 431) := by decide +kernel
theorem at431 : progR[431]? = some (.br (.or (.or (.eq (.var "req") (.sym "TCSETS" 21506)) (.or (.eq (.var "req") (.sym "TCSETSW" 21507)) (.eq (.var "req") (.sym "TCSETSF" 21508)))) (.eq (.var "req") (.sym "TCFLSH" 21515))) 437) := by decide +kernel
theorem at432 : progR[432]? = some (.choose "r" (.lit 18446744073709551616)) := by decide +kernel
theorem at433 : progR[433]? = some (.br (.ne (.var "r") (.lit 0)) 436) := by decide +kernel
theorem at434 : progR[434]? = some (.jmp 518) := by decide +kernel
theorem at435 : progR[435]? = some (.jmp 436) := by decide +kernel
theorem at436 : progR[436]? = some (.jmp 437) := by decide +kernel
theorem at437 : progR[437]? = some (.assign "l" (.lit 1)) := by decide +kernel
theorem at438 : progR[438]? = some (.assign "me" .cpu) := by decide +kernel
theorem at439 : progR[439]? = some (.load "self" (Ref.at "current" (.var "me"))) := by decide +kernel
theorem at440 : progR[440]? = some (.br .tt 446) := by decide +kernel
theorem at441 : progR[441]? = some (.cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self")) := by decide +kernel
theorem at442 : progR[442]? = some (.br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 445) := by decide +kernel
theorem at443 : progR[443]? = some (.jmp 446) := by decide +kernel
theorem at444 : progR[444]? = some (.jmp 445) := by decide +kernel
theorem at445 : progR[445]? = some (.jmp 440) := by decide +kernel
theorem at446 : progR[446]? = some (.br (.eq (.var "req") (.sym "TCGETS" 21505)) 449) := by decide +kernel
theorem at447 : progR[447]? = some (.prim "tty_get_termios") := by decide +kernel
theorem at448 : progR[448]? = some (.jmp 513) := by decide +kernel
theorem at449 : progR[449]? = some (.br (.or (.eq (.var "req") (.sym "TCSETS" 21506)) (.or (.eq (.var "req") (.sym "TCSETSW" 21507)) (.eq (.var "req") (.sym "TCSETSF" 21508)))) 491) := by decide +kernel
theorem at450 : progR[450]? = some (.br (.eq (.var "req") (.sym "TCSETSF" 21508)) 457) := by decide +kernel
theorem at451 : progR[451]? = some (.store (Ref.scalar "head") (.lit 0)) := by decide +kernel
theorem at456 : progR[456]? = some (.jmp 457) := by decide +kernel
theorem at457 : progR[457]? = some (.load "was" (Ref.at "lfl" (.sym "ICANON" 2))) := by decide +kernel
theorem at490 : progR[490]? = some (.jmp 513) := by decide +kernel
theorem at491 : progR[491]? = some (.br (.eq (.var "req") (.sym "TIOCGWINSZ" 21523)) 494) := by decide +kernel
theorem at492 : progR[492]? = some (.prim "tty_get_winsize") := by decide +kernel
theorem at493 : progR[493]? = some (.jmp 513) := by decide +kernel
theorem at494 : progR[494]? = some (.br (.eq (.var "req") (.sym "TIOCSWINSZ" 21524)) 497) := by decide +kernel
theorem at495 : progR[495]? = some (.prim "tty_set_winsize") := by decide +kernel
theorem at496 : progR[496]? = some (.jmp 513) := by decide +kernel
theorem at497 : progR[497]? = some (.br (.eq (.var "req") (.sym "FIONREAD" 21531)) 500) := by decide +kernel
theorem at498 : progR[498]? = some (.prim "tty_fionread") := by decide +kernel
theorem at499 : progR[499]? = some (.jmp 513) := by decide +kernel
theorem at500 : progR[500]? = some (.br (.eq (.var "req") (.sym "TCFLSH" 21515)) 512) := by decide +kernel
theorem at501 : progR[501]? = some (.br (.or (.eq (.var "arg") (.sym "TCIFLUSH" 0)) (.eq (.var "arg") (.sym "TCIOFLUSH" 2))) 508) := by decide +kernel
theorem at502 : progR[502]? = some (.store (Ref.scalar "head") (.lit 0)) := by decide +kernel
theorem at503 : progR[503]? = some (.store (Ref.scalar "len") (.lit 0)) := by decide +kernel
theorem at504 : progR[504]? = some (.store (Ref.scalar "edit") (.lit 0)) := by decide +kernel
theorem at505 : progR[505]? = some (.store (Ref.scalar "lh") (.lit 0)) := by decide +kernel
theorem at506 : progR[506]? = some (.store (Ref.scalar "nl") (.lit 0)) := by decide +kernel
theorem at507 : progR[507]? = some (.jmp 511) := by decide +kernel
theorem at508 : progR[508]? = some (.br (.ne (.var "arg") (.sym "TCOFLUSH" 1)) 511) := by decide +kernel
theorem at509 : progR[509]? = some (.assign "r" (.sym "ERR(EINVAL)" 18446744073709551594)) := by decide +kernel
theorem at510 : progR[510]? = some (.jmp 511) := by decide +kernel
theorem at511 : progR[511]? = some (.jmp 513) := by decide +kernel
theorem at512 : progR[512]? = some (.assign "r" (.sym "ERR(ENOTTY)" 18446744073709551591)) := by decide +kernel
theorem at513 : progR[513]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by decide +kernel
theorem at514 : progR[514]? = some (.br (.or (.eq (.var "req") (.sym "TCSETS" 21506)) (.or (.eq (.var "req") (.sym "TCSETSW" 21507)) (.eq (.var "req") (.sym "TCSETSF" 21508)))) 517) := by decide +kernel
theorem at515 : progR[515]? = some (.fetchAdd "_" (Ref.at "seq" (.lit 0)) (.lit 1)) := by decide +kernel
theorem at516 : progR[516]? = some (.jmp 517) := by decide +kernel
theorem at517 : progR[517]? = some (.jmp 518) := by decide +kernel
theorem at518 : progR[518]? = some (.jmp 528) := by decide +kernel
theorem at519 : progR[519]? = some (.load "stop" (Ref.at "lfl" (.sym "TOSTOP" 256))) := by decide +kernel
theorem at520 : progR[520]? = some (.br (.ne (.var "stop") (.lit 0)) 526) := by decide +kernel
theorem at521 : progR[521]? = some (.choose "r" (.lit 18446744073709551616)) := by decide +kernel
theorem at522 : progR[522]? = some (.br (.ne (.var "r") (.lit 0)) 525) := by decide +kernel
theorem at523 : progR[523]? = some (.jmp 528) := by decide +kernel
theorem at524 : progR[524]? = some (.jmp 525) := by decide +kernel
theorem at525 : progR[525]? = some (.jmp 526) := by decide +kernel
theorem at526 : progR[526]? = some (.prim "tty_out") := by decide +kernel
theorem at527 : progR[527]? = some (.assign "r" (.var "n")) := by decide +kernel
theorem at528 : progR[528]? = some (.jmp 2) := by decide +kernel

/-! ## (a) tty_ioctl's dispatch -/

/-- One step, by the instruction's lemma. -/
theorem xone {v : Nat} {g : Store} {c : Cpu} {ins : Instr} (h : progR[c.pc]? = some ins) :
    xrun progR v 1 g c = some (execInstr g c v ins) := by
  simp [xrun, h]

/-! ### The flushes, and new settings, as runs of the whole program -/

/-- A flush assigns no local; new settings assign three. -/
def K5 (x : String) : Bool := !(x == "was" || x == "now" || x == "ln")
theorem closed4a : closed progP4 DW (fun _ => true) inR4 456 = true := by decide +kernel
theorem closed6a : closed progP6 DW (fun _ => true) inR6 507 = true := by decide +kernel
theorem closed5a : closed progP5 DW K5 inR5 490 = true := by decide +kernel

/-- tty_ioctl's flush before new settings (TCSETSF), pcs 451 to 456:
the input `Spec.flush`'s, the settings and the echo as they were. -/
theorem run_flush4 {g : Store} {c : Cpu} (hp : c.pc = 451) (hg : Good g) :
    ∃ m g', m ≤ flush.size ∧ frun bounds progP4 m g c = some (g', ⟨456, c.id, c.l⟩) ∧
      Mem (absTio g) (Spec.flush (absSt g)) (logOf g) g' := by
  obtain ⟨pc, idn, l⟩ := c
  simp only at hp
  subst hp
  obtain ⟨g', l', m, hm, hr, hq⟩ :=
    (flush_tr (id := idn) (t := absTio g) (s := absSt g) (log := logOf g)).flat
      451 0 call4_emb g l (Mem.ofGood hg)
  rw [call4_len] at hr
  have hk := frun_keep closed4a (fun g c hp => fstep_cut g c hp)
    (Or.inl (show inR4 451 = true from rfl)) hr
  have hl : l' = l := funext fun x => hk x rfl
  subst hl
  exact ⟨m, g', hm, hr, hq⟩

/-- TCFLSH's flush, pcs 502 to 507: the same. -/
theorem exit6 (g : Store) (c : Cpu) (hp : c.pc = 507) : fstep bounds progP6 g c = none := by
  unfold progP6; exact fstep_cut g c hp

theorem run_flush6 {g : Store} {c : Cpu} (hp : c.pc = 502) (hg : Good g) :
    ∃ m g', m ≤ flush.size ∧ frun bounds progP6 m g c = some (g', ⟨507, c.id, c.l⟩) ∧
      Mem (absTio g) (Spec.flush (absSt g)) (logOf g) g' := by
  obtain ⟨pc, idn, l⟩ := c
  simp only at hp
  subst hp
  obtain ⟨g', l', m, hm, hr, hq⟩ :=
    (flush_tr (id := idn) (t := absTio g) (s := absSt g) (log := logOf g)).flat
      502 0 call6_emb g l (Mem.ofGood hg)
  rw [call6_len] at hr
  have hk := frun_keep closed6a exit6 (c := ⟨502, idn, l⟩) (Or.inl (by simp [inR6])) hr
  have hl : l' = l := funext fun x => hk x rfl
  subst hl
  exact ⟨m, g', hm, hr, hq⟩

/-- ldisc_set.lean's `run_spec5`, with the locals it keeps. -/
theorem run_set5 {g : Store} {c : Cpu} (hp : c.pc = 457) (hg : Good g) :
    ∃ m g' c', frun bounds progP5 m g c = some (g', c') ∧ c'.pc = 490 ∧
      (∀ x, K5 x = true → c'.l x = c.l x) ∧ Set.SetPost g c.l g' := by
  obtain ⟨m, g', c', _, hr, hpc, hq⟩ := Set.run_spec5 hp hg
  have hk := frun_keep closed5a (fun g c hp => fstep_cut g c hp)
    (Or.inl (show inR5 c.pc = true by rw [hp]; decide)) hr
  exact ⟨m, g', c', hr, hpc, hk, hq⟩

/-! ### The dispatch -/

/-- The three forms of TCSETS. -/
def setReq (q : Nat) : Bool := q == 0x5402 || q == 0x5403 || q == 0x5404
/-- TCFLSH's arguments that flush the input: TCIFLUSH and TCIOFLUSH. -/
def flushArg (a : Nat) : Bool := a == 0 || a == 2

/-- What the dispatch leaves in `r`, which held `r0`: nothing new for
TCGETS, new settings, the window size's two and FIONREAD, and TCFLSH
with TCIFLUSH, TCOFLUSH or TCIOFLUSH; EINVAL for TCFLSH with any other
argument; ENOTTY for any other request. -/
def dispR (q a r0 : Nat) : Nat :=
  if q == 0x5401 || setReq q || q == 0x5413 || q == 0x5414 || q == 0x541B then r0
  else if q == 0x540B then (if flushArg a || a == 1 then r0 else 2 ^ 64 - 22)
  else 2 ^ 64 - 25

/-- The settings after the dispatch: those asked for, for new settings. -/
def dispTio (q : Nat) (t : Tio) (l : Loc) : Tio := if setReq q then Set.tioOf l else t

/-- The input after the dispatch: for new settings `Spec.mode` between
ICANON as it was and as asked, of the input flushed first for
TCSETSF; `Spec.flush`'s for TCFLSH that flushes the input; else as it
was. -/
def dispSt (q a : Nat) (t : Tio) (s : St) (l : Loc) : St :=
  if setReq q then
    Spec.mode (if q == 0x5404 then Spec.flush s else s) t.icanon (Set.tioOf l).icanon
  else if q == 0x540B && flushArg a then Spec.flush s else s

/-- What the dispatch leaves, of the memory `g0` and the locals `l0`
it was entered with: the terminal in `Spec`'s terms, the echo as it
was, for new settings each word as its local, the result in `r`, and
the request kept for the release's test. -/
def DispPost (g0 : Store) (l0 : Loc) (g : Store) (l : Loc) : Prop :=
  Good g ∧
    Mem (dispTio (l0 "req") (absTio g0) l0) (dispSt (l0 "req") (l0 "arg") (absTio g0) (absSt g0) l0)
      (logOf g0) g ∧
    (setReq (l0 "req") = true → Set.Words g l0) ∧
    l "r" = dispR (l0 "req") (l0 "arg") (l0 "r") ∧ l "req" = l0 "req"

theorem dispTio_set {q : Nat} {t : Tio} {l : Loc} (h : setReq q = true) :
    dispTio q t l = Set.tioOf l := by simp [dispTio, h]

/-- New settings' run, from 449 with the lock held to 513. -/
theorem disp_set {v : Nat} {g : Store} {idn : Nat} {l : Loc} (hg : Good g)
    (hq : setReq (l "req") = true) :
    ∃ n g' c', xrun progR v n g ⟨449, idn, l⟩ = some (g', c') ∧ c'.pc = 513 ∧
      DispPost g l g' c'.l := by
  have hq' : l "req" = 0x5402 ∨ l "req" = 0x5403 ∨ l "req" = 0x5404 := by
    simpa [setReq, or_assoc] using hq
  -- to 457, through TCSETSF's flush or not
  obtain ⟨n1, g1, h1, hm1⟩ : ∃ n1 g1, xrun progR v n1 g ⟨449, idn, l⟩ =
      some (g1, ⟨457, idn, l⟩) ∧
      Mem (absTio g) (if l "req" == 0x5404 then Spec.flush (absSt g) else absSt g) (logOf g) g1 := by
    by_cases hf : l "req" = 0x5404
    · have h2 : xrun progR v 2 g ⟨449, idn, l⟩ = some (g, ⟨451, idn, l⟩) := by
        simp [xrun, at449, at450, execInstr, Cond.eval, Expr.eval, hf]
      obtain ⟨m, g1, _, hr, hm⟩ := run_flush4 (c := ⟨451, idn, l⟩) rfl hg
      have h3 : xrun progR v 1 g1 ⟨456, idn, l⟩ = some (g1, ⟨457, idn, l⟩) := by
        simp [xrun, at456, execInstr]
      exact ⟨2 + m + 1, g1, xrun_trans (xrun_trans h2 (frun_xrun hr)) h3,
        by simpa [hf] using hm⟩
    · have h2 : xrun progR v 2 g ⟨449, idn, l⟩ = some (g, ⟨457, idn, l⟩) := by
        rcases hq' with h | h | h <;> simp [xrun, at449, at450, execInstr, Cond.eval, Expr.eval, h]
        exact hf h
      exact ⟨2, g, h2, by simpa [hf] using Mem.ofGood hg⟩
  have hg1 : Good g1 := by
    refine Mem.good hm1 ?_
    split
    · exact flush_wf
    · exact hg.wf
  obtain ⟨m, g2, c2, hr, hpc, hk, hs⟩ := run_set5 (c := ⟨457, idn, l⟩) rfl hg1
  obtain ⟨p2, i2, l2⟩ := c2
  simp only at hpc hk hs
  subst hpc
  have hid : i2 = idn := by
    have := xrun_id (frun_xrun (v := v) hr); simpa using this
  subst hid
  have h4 : xrun progR v 1 g2 ⟨490, i2, l2⟩ = some (g2, ⟨513, i2, l2⟩) := by
    simp [xrun, at490, execInstr]
  refine ⟨n1 + m + 1, g2, ⟨513, i2, l2⟩, xrun_trans (xrun_trans h1 (frun_xrun hr)) h4, rfl,
    hs.1, ?_, fun _ => hs.2.1, ?_, hk "req" rfl⟩
  · have hm := hs.2.2
    rw [Mem.absSt hm1, hm1.tio, hm1.log] at hm
    simpa [dispTio, dispSt, hq] using hm
  · show l2 "r" = _
    rw [hk "r" rfl]; simp [dispR, hq]

/-- A request that changes nothing of the terminal: the terminal as it
was, `r` as the dispatch says. -/
theorem disp_same {g : Store} {l l' : Loc} (hg : Good g) (hs : setReq (l "req") = false)
    (hf : (l "req" == 0x540B && flushArg (l "arg")) = false)
    (hr : l' "r" = dispR (l "req") (l "arg") (l "r")) (hq : l' "req" = l "req") :
    DispPost g l g l' :=
  ⟨hg, by simpa [dispTio, dispSt, hs, hf] using Mem.ofGood hg, by simp [hs], hr, hq⟩

/-- tty_ioctl's dispatch, from the acquire's return (pc 446, the lock
held) to the release (513), run alone: each request reaches its arm,
which leaves the terminal and `r` as `DispPost` says; a request that
is none of them leaves ENOTTY. -/
theorem dispatch (v : Nat) {g : Store} {c : Cpu} (hp : c.pc = 446) (hg : Good g) :
    ∃ n g' c', xrun progR v n g c = some (g', c') ∧ c'.pc = 513 ∧ DispPost g c.l g' c'.l := by
  obtain ⟨pc, idn, l⟩ := c
  simp only at hp
  subst hp
  simp only
  by_cases h1 : l "req" = 0x5401
  · refine ⟨3, g, ⟨513, idn, l⟩, ?_, rfl, disp_same hg ?_ ?_ ?_ rfl⟩
    · simp [xrun, at446, at447, at448, execInstr, Cond.eval, Expr.eval, h1]
    all_goals simp [setReq, dispR, h1]
  have h0 : xrun progR v 1 g ⟨446, idn, l⟩ = some (g, ⟨449, idn, l⟩) := by
    simp [xrun, at446, execInstr, Cond.eval, Expr.eval, h1]
  by_cases hs : setReq (l "req") = true
  · obtain ⟨n, g', c', hr, hpc, hq⟩ := disp_set (v := v) (idn := idn) hg hs
    exact ⟨1 + n, g', c', xrun_trans h0 hr, hpc, hq⟩
  have hs' : l "req" ≠ 0x5402 ∧ l "req" ≠ 0x5403 ∧ l "req" ≠ 0x5404 := by
    simpa [setReq, or_assoc] using hs
  obtain ⟨h2, h3, h4⟩ := hs'
  simp only [Bool.not_eq_true] at hs
  by_cases h5 : l "req" = 0x5413
  · refine ⟨5, g, ⟨513, idn, l⟩, ?_, rfl, disp_same hg hs ?_ ?_ rfl⟩
    · simp [xrun, at446, at449, at491, at492, at493, execInstr, Cond.eval, Expr.eval, h5]
    all_goals simp [dispR, h5]
  by_cases h6 : l "req" = 0x5414
  · refine ⟨6, g, ⟨513, idn, l⟩, ?_, rfl, disp_same hg hs ?_ ?_ rfl⟩
    · simp [xrun, at446, at449, at491, at494, at495, at496, execInstr, Cond.eval, Expr.eval, h6]
    all_goals simp [dispR, h6]
  by_cases h7 : l "req" = 0x541B
  · refine ⟨7, g, ⟨513, idn, l⟩, ?_, rfl, disp_same hg hs ?_ ?_ rfl⟩
    · simp [xrun, at446, at449, at491, at494, at497, at498, at499, execInstr, Cond.eval, Expr.eval,
        h7]
    all_goals simp [dispR, h7]
  by_cases h8 : l "req" = 0x540B
  · have h0'' : xrun progR v 6 g ⟨446, idn, l⟩ = some (g, ⟨501, idn, l⟩) := by
      simp [xrun, at446, at449, at491, at494, at497, at500, execInstr, Cond.eval, Expr.eval, h8]
    by_cases ha : flushArg (l "arg") = true
    · have ha' : l "arg" = 0 ∨ l "arg" = 2 := by simpa [flushArg] using ha
      have hb : xrun progR v 1 g ⟨501, idn, l⟩ = some (g, ⟨502, idn, l⟩) := by
        rcases ha' with h | h <;> simp [xrun, at501, execInstr, Cond.eval, Expr.eval, h]
      obtain ⟨m, g1, _, hr, hm⟩ := run_flush6 (c := ⟨502, idn, l⟩) rfl hg
      have he : xrun progR v 2 g1 ⟨507, idn, l⟩ = some (g1, ⟨513, idn, l⟩) := by
        simp [xrun, at507, at511, execInstr]
      refine ⟨6 + 1 + m + 2, g1, ⟨513, idn, l⟩,
        xrun_trans (xrun_trans (xrun_trans h0'' hb) (frun_xrun hr)) he, rfl,
        Mem.good hm flush_wf, ?_, by simp [hs], by simp [dispR, h8, ha], rfl⟩
      simpa [dispTio, dispSt, setReq, h8, ha] using hm
    · have ha' : l "arg" ≠ 0 ∧ l "arg" ≠ 2 := by simpa [flushArg] using ha
      simp only [Bool.not_eq_true] at ha
      by_cases h9 : l "arg" = 1
      · refine ⟨6 + 3, g, ⟨513, idn, l⟩, ?_, rfl, disp_same hg hs ?_ ?_ rfl⟩
        · refine xrun_trans h0'' ?_
          simp [xrun, at501, at508, at511, execInstr, Cond.eval, Expr.eval, h9]
        · simp [ha]
        · simp [dispR, h8, h9]
      · refine ⟨6 + 5, g, ⟨513, idn, upd l "r" (2 ^ 64 - 22)⟩, ?_, rfl,
          disp_same hg hs ?_ ?_ ?_⟩
        · refine xrun_trans h0'' ?_
          simp [xrun, at501, at508, at509, at510, at511, execInstr, Cond.eval, Expr.eval, ha'.1,
            ha'.2, h9]
        · simp [ha]
        · simp [dispR, setReq, h8, h9, ha, upd]
        · simp [upd]
  · refine ⟨7, g, ⟨513, idn, upd l "r" (2 ^ 64 - 25)⟩, ?_, rfl, disp_same hg hs ?_ ?_ ?_⟩
    · simp [xrun, at446, at449, at491, at494, at497, at500, at512, execInstr, Cond.eval, Expr.eval,
        h1, h2, h3, h4, h5, h6, h7, h8]
    · simp [h8]
    · simp [dispR, h1, h5, h6, h7, h8, hs, upd]
    · simp [upd]

/-! ### The call, entered and left -/

/-- The words outside the calls (the lock's and the sequence word)
are none of the terminal's. -/
theorem mem_agree {t : Tio} {s : St} {log : List Nat} {g g2 : Store} (ha : AgreeOff DW g g2)
    (h : Mem t s log g) : Mem t s log g2 := by
  have e : ∀ x, DW x = false → g2 x = g x := fun x hx => funext fun i => ha x i hx
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hT : absTio g2 = absTio g := by
    simp only [absTio, e "ifl" rfl, e "lfl" rfl, e "cc" rfl]
  have hL : logOf g2 = logOf g := by
    simp only [logOf, e "on" rfl, e "olog" rfl]
  refine ⟨hT.trans h1, ?_, ?_, ?_, hL.trans h5, ?_, ?_⟩ <;>
    simp only [e "in" rfl, e "head" rfl, e "len" rfl, e "edit" rfl, e "ll" rfl, e "lh" rfl,
      e "nl" rfl] <;> assumption

theorem agree_set {g : Store} {x : String} {i y : Nat} (hx : DW x = true) :
    AgreeOff DW g (g.set x i y) := by
  intro x' i' hx'
  have : x' ≠ x := by rintro rfl; rw [hx] at hx'; cases hx'
  simp [Store.set_def, this]

theorem agree_trans {g1 g2 g3 : Store} (h1 : AgreeOff DW g1 g2) (h2 : AgreeOff DW g2 g3) :
    AgreeOff DW g1 g3 := fun x i hx => (h2 x i hx).trans (h1 x i hx)

/-- The requests that are proc's (`isJob`). -/
def jobReq (q : Nat) : Bool :=
  q == 0x540F || q == 0x5410 || q == 0x5429 || q == 0x540E || q == 0x5422

/-- What a choose of a 64-bit word takes from the environment's `v`. -/
def chk (v : Nat) : Nat := if v < 2 ^ 64 then v else 0

theorem upd_upd {f : String → Nat} {a : String} {b c : Nat} : upd (upd f a b) a c = upd f a c := by
  funext x; simp only [upd]; split <;> rfl

/-- The call takes the terminal's lock: the request is not proc's, and
proc's check before a change (new settings, TCFLSH) let it through. -/
def took (q v : Nat) : Bool := !jobReq q && !((setReq q || q == 0x540B) && chk v != 0)

/-- What tty_ioctl returns, of the request, its argument, and what
proc answered (`chk v`): proc's answer for proc's requests and for a
change it refused, else the dispatch's (`dispR` from 0). -/
def ioctlRet (q a v : Nat) : Nat :=
  if jobReq q then chk v
  else if (setReq q || q == 0x540B) && chk v != 0 then chk v
  else dispR q a 0

/-- What tty_ioctl leaves, of the memory and the locals it was entered
with and proc's answer: the terminal well formed; the result
`ioctlRet`; if the call took the lock, the terminal the dispatch's
(`DispPost`'s); if not, memory as it was. -/
def IoctlPost (g0 : Store) (l0 : Loc) (v : Nat) (g : Store) (l : Loc) : Prop :=
  Good g ∧ l "r" = ioctlRet (l0 "req") (l0 "arg") v ∧
    (took (l0 "req") v = true →
      Mem (dispTio (l0 "req") (absTio g0) l0)
        (dispSt (l0 "req") (l0 "arg") (absTio g0) (absSt g0) l0) (logOf g0) g) ∧
    (took (l0 "req") v = false → g = g0)

/-- From the release (513) to the call's end (518): the lock given
back, readers woken after new settings, `r` and the terminal kept. -/
theorem ioctl_tail (v : Nat) (g : Store) (idn : Nat) (l : Loc) :
    ∃ n g' l', xrun progR v n g ⟨513, idn, l⟩ = some (g', ⟨518, idn, l'⟩) ∧
      AgreeOff DW g g' ∧ l' "r" = l "r" := by
  by_cases hs : setReq (l "req") = true
  · have hq : l "req" = 0x5402 ∨ l "req" = 0x5403 ∨ l "req" = 0x5404 := by
      simpa [setReq, or_assoc] using hs
    let g1 := g.set "owner" (l "l") 0
    refine ⟨5, g1.set "seq" 0 (g1 "seq" 0 + 1), upd (upd l "_" (g "owner" (l "l"))) "_" (g1 "seq" 0),
      ?_, agree_trans (agree_set rfl) (agree_set rfl), by simp [upd]⟩
    rcases hq with h | h | h <;>
      simp [xrun, at513, at514, at515, at516, at517, execInstr, Cond.eval, Expr.eval, h, g1]
  · have hq : l "req" ≠ 0x5402 ∧ l "req" ≠ 0x5403 ∧ l "req" ≠ 0x5404 := by
      simpa [setReq, or_assoc] using hs
    refine ⟨3, g.set "owner" (l "l") 0, upd l "_" (g "owner" (l "l")), ?_, agree_set rfl,
      by simp [upd]⟩
    simp [xrun, at513, at514, at517, execInstr, Cond.eval, Expr.eval, hq.1, hq.2.1, hq.2.2]

/-- tty_ioctl, entered at 426 (its request, argument and settings
chosen) and left at 518, run alone with the terminal's lock free and
the environment answering `v`: it returns `ioctlRet` and leaves the
terminal as `IoctlPost` says. -/
theorem ioctl_run (v : Nat) {g : Store} {c : Cpu} (hp : c.pc = 426) (hg : Good g)
    (hfree : g "owner" 1 = 0) :
    ∃ n g' c', xrun progR v n g c = some (g', c') ∧ c'.pc = 518 ∧ IoctlPost g c.l v g' c'.l := by
  obtain ⟨pc, idn, l⟩ := c
  simp only at hp
  subst hp
  simp only
  by_cases hj : jobReq (l "req") = true
  · refine ⟨4, g, ⟨518, idn, upd (upd l "r" 0) "r" (chk v)⟩, ?_, rfl, hg, ?_, ?_, fun _ => rfl⟩
    · have hq : l "req" = 0x540F ∨ l "req" = 0x5410 ∨ l "req" = 0x5429 ∨ l "req" = 0x540E ∨
          l "req" = 0x5422 := by simpa [jobReq, or_assoc] using hj
      by_cases hb : v < 18446744073709551616 <;>
      rcases hq with h | h | h | h | h <;>
        simp [xrun, at426, at427, at428, at429, execInstr, Cond.eval, Expr.eval, h, chk, hb]
    · simp [ioctlRet, hj, upd]
    · simp [took, hj]
  have hj' : l "req" ≠ 0x540F ∧ l "req" ≠ 0x5410 ∧ l "req" ≠ 0x5429 ∧ l "req" ≠ 0x540E ∧
      l "req" ≠ 0x5422 := by simpa [jobReq, or_assoc] using hj
  simp only [Bool.not_eq_true] at hj
  -- to the acquire (437), with `r` 0, or out at once refused
  have hpre : (∃ n, xrun progR v n g ⟨426, idn, l⟩ = some (g, ⟨437, idn, upd l "r" 0⟩) ∧
      took (l "req") v = true) ∨
      (xrun progR v 6 g ⟨426, idn, l⟩ = some (g, ⟨518, idn, upd l "r" (chk v)⟩) ∧
        took (l "req") v = false ∧ ioctlRet (l "req") (l "arg") v = chk v) := by
    by_cases hc : (setReq (l "req") || l "req" == 0x540B) = true
    · have hq : l "req" = 0x5402 ∨ l "req" = 0x5403 ∨ l "req" = 0x5404 ∨ l "req" = 0x540B := by
        simpa [setReq, or_assoc] using hc
      by_cases hv : chk v = 0
      · left
        refine ⟨6, ?_, by simp [took, hj, hv]⟩
        unfold chk at hv
        by_cases hb : v < 18446744073709551616 <;> simp only [hb, ite_true, ite_false] at hv <;>
        rcases hq with h | h | h | h <;>
          simp [xrun, at426, at427, at431, at432, at433, at436, execInstr, Cond.eval, Expr.eval, h,
            hb, hv, upd_upd]
      · right
        refine ⟨?_, by simp [took, hj, hc, hv], by simp [ioctlRet, hj, hc, hv]⟩
        have hb : v < 18446744073709551616 := by
          unfold chk at hv
          by_cases hb : v < 18446744073709551616
          · exact hb
          · simp [hb] at hv
        have hv0 : v ≠ 0 := by intro h; apply hv; simp [chk, h]
        rcases hq with h | h | h | h <;>
          simp [xrun, at426, at427, at431, at432, at433, at434, execInstr, Cond.eval, Expr.eval, h,
            hb, hv0, chk, upd_upd]
    · have hq : l "req" ≠ 0x5402 ∧ l "req" ≠ 0x5403 ∧ l "req" ≠ 0x5404 ∧ l "req" ≠ 0x540B := by
        simpa [setReq, or_assoc] using hc
      left
      refine ⟨3, ?_, by simp only [Bool.not_eq_true] at hc; simp [took, hj, hc]⟩
      simp [xrun, at426, at427, at431, execInstr, Cond.eval, Expr.eval, hj'.1, hj'.2.1, hj'.2.2.1,
        hj'.2.2.2.1, hj'.2.2.2.2, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2, upd]
  rcases hpre with ⟨n0, h0, ht⟩ | ⟨h0, ht, hr⟩
  · -- the acquire, the lock free
    let l1 := upd l "r" 0
    let self := g "current" idn
    let g1 := g.set "owner" 1 self
    let l2 := upd (upd (upd (upd l1 "l" 1) "me" idn) "self" self) "old" 0
    have h1 : xrun progR v 7 g ⟨437, idn, l1⟩ = some (g1, ⟨446, idn, l2⟩) := by
      simp [xrun, at437, at438, at439, at440, at441, at442, at443, execInstr, Cond.eval, Expr.eval,
        upd, hfree, g1, l2, self, l1]
    have hg1 : Good g1 := good_agree (agree_set rfl) hg
    obtain ⟨n2, g2, c2, h2, hpc2, hd⟩ := dispatch v (c := ⟨446, idn, l2⟩) rfl hg1
    obtain ⟨p2, i2, l3⟩ := c2
    simp only at hpc2 hd
    subst hpc2
    have hid : i2 = idn := by have := xrun_id h2; simpa using this
    subst hid
    obtain ⟨n3, g3, l4, h3, ha3, hr4⟩ := ioctl_tail v g2 i2 l3
    have e1 : absTio g1 = absTio g := (mem_agree (agree_set rfl) (Mem.ofGood hg)).tio
    have e2 : absSt g1 = absSt g := Mem.absSt (mem_agree (agree_set rfl) (Mem.ofGood hg))
    have e3 : logOf g1 = logOf g := (mem_agree (agree_set rfl) (Mem.ofGood hg)).log
    have hreq : l2 "req" = l "req" := by simp [l2, l1, upd]
    have harg : l2 "arg" = l "arg" := by simp [l2, l1, upd]
    have hr2 : l2 "r" = 0 := by simp [l2, l1, upd]
    have et : Set.tioOf l2 = Set.tioOf l := by simp [Set.tioOf, l2, l1, upd]
    obtain ⟨hgd, hm, _, hres, _⟩ := hd
    rw [hreq, harg, e1, e2, e3] at hm
    simp only [dispTio, dispSt, et] at hm
    refine ⟨n0 + 7 + n2 + n3, g3, ⟨518, i2, l4⟩,
      xrun_trans (xrun_trans (xrun_trans h0 h1) h2) h3, rfl,
      ⟨good_agree ha3 hgd, ?_, fun _ => mem_agree ha3 hm, fun h => by rw [ht] at h; cases h⟩⟩
    have hnc : ((setReq (l "req") || l "req" == 0x540B) && chk v != 0) = false := by
      cases h : ((setReq (l "req") || l "req" == 0x540B) && chk v != 0)
      · rfl
      · simp [took, hj, h] at ht
    show l4 "r" = _
    rw [hr4, hres, hreq, harg, hr2]
    simp [ioctlRet, hj, hnc]
  · refine ⟨6, g, _, h0, rfl, hg, ?_, ?_, fun _ => rfl⟩
    · show upd l "r" (chk v) "r" = _
      rw [hr]; simp [upd]
    · intro h; rw [ht] at h; cases h

/-- The same, of the system: a CPU at tty_ioctl's entry, the lock free,
alone from there with the environment answering `v`, reaches the
call's end in a state reachable from it, with `IoctlPost`. -/
theorem ioctl_sys {N : Nat} {s : Sys N} (k : Fin N) (v : Nat) (hp : (s.cpu k).pc = 426)
    (hg : Good s.g) (hfree : s.g "owner" 1 = 0) :
    ∃ s', Reach progR s s' ∧ (s'.cpu k).pc = 518 ∧ IoctlPost s.g (s.cpu k).l v s'.g (s'.cpu k).l := by
  obtain ⟨n, g', c', hr, hpc, hq⟩ := ioctl_run v hp hg hfree
  obtain ⟨s', hs, hg', hc'⟩ := xrun_step k hr
  exact ⟨s', hs, by rw [hc']; exact hpc, by rw [hg', hc']; exact hq⟩

/-- info: 'Devices.Tty.Res.ioctl_sys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ioctl_sys

/-! ## (c) tty_poll -/

/-- What tty_poll returns of the terminal it found: POLLOUT, with
POLLIN when a read would not wait (`Spec.readable`). -/
def pollRet (t : Tio) (s : St) : Nat := if Spec.readable t s then 5 else 4

/-- tty_poll, entered at 374 and left at 401, run alone with the
terminal's lock free: it returns `pollRet` of the terminal and leaves
the terminal as it was. -/
theorem poll_run (v : Nat) {g : Store} {c : Cpu} (hp : c.pc = 374) (hg : Good g)
    (hfree : g "owner" 1 = 0) :
    ∃ n g' c', xrun progR v n g c = some (g', c') ∧ c'.pc = 401 ∧
      Mem (absTio g) (absSt g) (logOf g) g' ∧ c'.l "ev" = pollRet (absTio g) (absSt g) := by
  obtain ⟨pc, idn, l⟩ := c
  simp only at hp
  subst hp
  let self := g "current" idn
  let g1 := g.set "owner" 1 self
  let l1 := upd (upd (upd (upd l "l" 1) "me" idn) "self" self) "old" 0
  have h1 : xrun progR v 7 g ⟨374, idn, l⟩ = some (g1, ⟨383, idn, l1⟩) := by
    simp [xrun, at374, at375, at376, at377, at378, at379, at380, execInstr, Cond.eval, Expr.eval,
      upd, hfree, g1, l1, self]
  have hm1 : Mem (absTio g) (absSt g) (logOf g) g1 := mem_agree (agree_set rfl) (Mem.ofGood hg)
  obtain ⟨g2, l2, m, _, hr, hm2, hrd⟩ :=
    (readable_tr (id := idn) (t := absTio g) (s := absSt g) (log := logOf g)).flat
      383 0 call3_emb g1 l1 hm1
  rw [call3_len] at hr
  obtain ⟨n3, l3, h3, he⟩ : ∃ n3 l3, xrun progR v n3 g2 ⟨396, idn, l2⟩ =
      some (g2.set "owner" (l2 "l") 0, ⟨401, idn, l3⟩) ∧
      l3 "ev" = if l2 "rd" != 0 then 5 else 4 := by
    by_cases hz : l2 "rd" = 0
    · exact ⟨3, upd (upd l2 "_" (g2 "owner" (l2 "l"))) "ev" 4, by simp [xrun, at396, at397, at398, execInstr, Cond.eval, Expr.eval, hz],
        by simp [upd, hz]⟩
    · exact ⟨5, upd (upd (upd l2 "_" (g2 "owner" (l2 "l"))) "ev" 4) "ev" 5, by simp [xrun, at396, at397, at398, at399, at400, execInstr, Cond.eval,
        Expr.eval, hz], by simp [upd, hz]⟩
  refine ⟨7 + m + n3, _, _, xrun_trans (xrun_trans h1 (frun_xrun hr)) h3, rfl,
    mem_agree (agree_set rfl) hm2, ?_⟩
  simp only [he, pollRet, ← hrd]

/-- info: 'Devices.Tty.Res.poll_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms poll_run

/-! ## (d) tty_write -/

/-- What tty_write returns: with TOSTOP set (`stop`) and proc's check
answering an error, that error; else the count it was given. -/
def writeRet (stop n v : Nat) : Nat := if stop ≠ 0 ∧ chk v ≠ 0 then chk v else n

/-- tty_write, entered at 519 and left at 528, alone, the environment
answering `v`: it returns `writeRet` of TOSTOP's word and the count,
and changes no word of memory. -/
theorem write_run (v : Nat) {g : Store} {c : Cpu} (hp : c.pc = 519) :
    ∃ n c', xrun progR v n g c = some (g, c') ∧ c'.pc = 528 ∧
      c'.l "r" = writeRet (g "lfl" 256) (c.l "n") v := by
  obtain ⟨pc, idn, l⟩ := c
  simp only at hp
  subst hp
  by_cases hs : g "lfl" 256 = 0
  · exact ⟨4, ⟨528, idn, upd (upd l "stop" (g "lfl" 256)) "r" (l "n")⟩, by simp [xrun, at519, at520, at526, at527, execInstr, Cond.eval, Expr.eval, hs],
      rfl, by simp [writeRet, hs, upd]⟩
  by_cases hv : chk v = 0
  · refine ⟨7, ⟨528, idn, upd (upd (upd l "stop" (g "lfl" 256)) "r" 0) "r" (l "n")⟩, ?_, rfl,
      by simp [writeRet, hv, upd]⟩
    by_cases hb : v < 18446744073709551616
    · have h0 : v = 0 := by simpa [chk, hb] using hv
      simp [xrun, at519, at520, at521, at522, at525, at526, at527, execInstr, Cond.eval, Expr.eval,
        hs, h0]
    · simp [xrun, at519, at520, at521, at522, at525, at526, at527, execInstr, Cond.eval, Expr.eval,
        hs, hb]
  · have hb : v < 18446744073709551616 := by
      unfold chk at hv
      by_cases hb : v < 18446744073709551616
      · exact hb
      · simp [hb] at hv
    have hv0 : v ≠ 0 := by intro h; apply hv; simp [chk, h]
    refine ⟨5, ⟨528, idn, upd (upd l "stop" (g "lfl" 256)) "r" v⟩, ?_, rfl, ?_⟩
    · simp [xrun, at519, at520, at521, at522, at523, execInstr, Cond.eval, Expr.eval, hs, hb, hv0]
    · simp [writeRet, hs, chk, hb, hv0, upd]

/-- info: 'Devices.Tty.Res.write_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms write_run

/-! ## (e) tty_read -/

/-- What a read's take leaves holds still when only the lock's words
and the sequence word have moved, and the count is kept. -/
theorem takePost_agree {t : Tio} {s : St} {log : List Nat} {n ex vm vt : Nat} {g g2 : Store}
    {l l2 : Loc} (ha : AgreeOff DW g g2) (hl : l2 "got" = l "got")
    (h : TakePostL t s log n ex vm vt g l) : TakePostL t s log n ex vm vt g2 l2 := by
  have e : ∀ x, DW x = false → g2 x = g x := fun x hx => funext fun i => ha x i hx
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨good_agree ha h1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h2]; simp only [absTio, e "ifl" rfl, e "lfl" rfl, e "cc" rfl]
  · rw [← h3]; simp only [absSt, e "in" rfl, e "head" rfl, e "len" rfl, e "edit" rfl,
      e "ll" rfl, e "lh" rfl, e "nl" rfl]
  · rw [← h4]; simp only [logOf, e "on" rfl, e "olog" rfl]
  · rw [hl, e "buf" rfl]; exact h5
  · rw [e "readyout" rfl]; exact h6

/-- The read's take, at the VMIN and VTIME of its call. -/
def readTake (g : Store) (l : Loc) : St × List Nat × Bool :=
  Spec.take ((absTio g).read (l "vmin") (l "vtime")) (absSt g) (l "n") (l "expired" != 0)

/-- EAGAIN, as tty_read returns it. -/
def EAGAIN : Nat := 2 ^ 64 - 11
/-- ERESTARTSYS. -/
def ERESTARTSYS : Nat := 2 ^ 64 - 512

/-- tty_read's take entered (283, the lock held) and run alone to the
release and on: if the take answered the read, the call ends (372)
returning the count taken; if not and the file is O_NONBLOCK (as
loaded, `nb`), it ends returning EAGAIN; if not and it is not, the
CPU is past the release with the sequence word read under the lock
(360), to wait. Memory is the take's (`TakePostL`) throughout. -/
theorem read_run (v : Nat) {g : Store} {c : Cpu} (hp : c.pc = 283) (hg : Good g) :
    ∃ n g' c', xrun progR v n g c = some (g', c') ∧
      TakePostL (absTio g) (absSt g) (logOf g) (c.l "n") (c.l "expired") (c.l "vmin")
        (c.l "vtime") g' c'.l ∧
      ((readTake g c.l).2.2 = true → c'.pc = 372 ∧ c'.l "r" = (readTake g c.l).2.1.length) ∧
      ((readTake g c.l).2.2 = false → c'.l "nb" ≠ 0 → c'.pc = 372 ∧ c'.l "r" = EAGAIN) ∧
      ((readTake g c.l).2.2 = false → c'.l "nb" = 0 → c'.pc = 360 ∧ c'.l "sq" = g' "seq" 0) := by
  obtain ⟨m, g1, c1, _, hr, hpc, hq, hrdo, _⟩ := run_spec2 hp hg
  obtain ⟨p1, i1, l1⟩ := c1
  simp only at hpc hq hrdo
  subst hpc
  have hx := frun_xrun (v := v) hr
  have hlen : l1 "got" = (readTake g c.l).2.1.length := by
    have := congrArg List.length hq.2.2.2.2.1
    simpa [readTake] using this
  have hans : (l1 "rdo" != 0) = (readTake g c.l).2.2 := by rw [hrdo]; exact hq.2.2.2.2.2
  by_cases ha : (readTake g c.l).2.2 = true
  · have hz : l1 "rdo" ≠ 0 := by intro h; rw [h] at hans; rw [← hans] at ha; simp at ha
    refine ⟨m + 4, g1.set "owner" (l1 "l") 0,
      ⟨372, i1, upd (upd l1 "_" (g1 "owner" (l1 "l"))) "r" (l1 "got")⟩,
      xrun_trans hx ?_, takePost_agree (agree_set rfl) (by simp [upd]) hq,
      fun _ => ⟨rfl, by simp [upd, hlen]⟩, fun h => Bool.noConfusion (ha.symm.trans h),
      fun h => Bool.noConfusion (ha.symm.trans h)⟩
    simp [xrun, at347, at348, at349, at350, execInstr, Cond.eval, Expr.eval, hz]
  · have ha' : (readTake g c.l).2.2 = false := by simpa using ha
    have hz : l1 "rdo" = 0 := by
      cases h : l1 "rdo" with
      | zero => rfl
      | succ k => rw [h] at hans; rw [ha'] at hans; simp at hans
    let nb := g1 "ffl" 2048
    let l2 := upd l1 "nb" nb
    by_cases hn : nb = 0
    · refine ⟨m + 5, g1.set "owner" (l1 "l") 0,
        ⟨360, i1, upd (upd l2 "sq" (g1 "seq" 0)) "_" (g1 "owner" (l1 "l"))⟩,
        xrun_trans hx ?_, takePost_agree (agree_set rfl) (by simp [upd, l2]) hq,
        fun h => Bool.noConfusion (h.symm.trans ha'), fun _ h => by simp [upd, l2, hn] at h,
        fun _ _ => ⟨rfl, ?_⟩⟩
      · simp [xrun, at347, at352, at353, at358, at359, execInstr, Cond.eval, Expr.eval, hz, hn, l2,
          nb]
      · simp [upd, Store.set_def]
    · refine ⟨m + 6, g1.set "owner" (l1 "l") 0,
        ⟨372, i1, upd (upd l2 "_" (g1 "owner" (l1 "l"))) "r" EAGAIN⟩,
        xrun_trans hx ?_, takePost_agree (agree_set rfl) (by simp [upd, l2]) hq,
        fun h => Bool.noConfusion (h.symm.trans ha'), fun _ _ => ⟨rfl, by simp [upd]⟩,
        fun _ h => by simp [upd, l2] at h; exact absurd h hn⟩
      simp [xrun, at347, at352, at353, at354, at355, at356, execInstr, Cond.eval, Expr.eval, hz, hn,
        l2, nb, EAGAIN]

/-- tty_read's end of a wait (366, the wait's reason chosen from `v`):
SLEEPQ_INTR (3) ends the call returning ERESTARTSYS; any other reason
is another turn of the loop (259). -/
theorem read_woken (v : Nat) (g : Store) (idn : Nat) (l : Loc) :
    ∃ n c', xrun progR v n g ⟨366, idn, l⟩ = some (g, c') ∧
      (v = 3 → c'.pc = 372 ∧ c'.l "r" = ERESTARTSYS) ∧ (v ≠ 3 → c'.pc = 259) := by
  by_cases h3 : v = 3
  · subst h3
    exact ⟨4, ⟨372, idn, upd (upd l "w" 3) "r" ERESTARTSYS⟩,
      by simp [xrun, at366, at367, at368, at369, execInstr, Cond.eval, Expr.eval, ERESTARTSYS],
      fun _ => ⟨rfl, by simp [upd]⟩, fun h => absurd rfl h⟩
  · have hw : (if v < 4 then v else 0) ≠ 3 := by split <;> omega
    exact ⟨3, ⟨259, idn, upd l "w" (if v < 4 then v else 0)⟩, by
      by_cases hb : v < 4
      · simp [xrun, at366, at367, at371, execInstr, Cond.eval, Expr.eval, hb, h3]
      · simp [xrun, at366, at367, at371, execInstr, Cond.eval, Expr.eval, hb],
      fun h => absurd h h3, fun _ => rfl⟩

/-- tty_read's first lines (249, proc's check answering from `v`): a
background reader's error ends the call (372) returning it; else the
call goes on (253). -/
theorem read_checked (v : Nat) (g : Store) (idn : Nat) (l : Loc) :
    ∃ n c', xrun progR v n g ⟨249, idn, l⟩ = some (g, c') ∧
      (chk v ≠ 0 → c'.pc = 372 ∧ c'.l "r" = chk v) ∧ (chk v = 0 → c'.pc = 253) := by
  by_cases hb : v < 18446744073709551616
  · by_cases h0 : v = 0
    · subst h0
      exact ⟨2, ⟨253, idn, upd l "r" 0⟩,
        by simp [xrun, at249, at250, execInstr, Cond.eval, Expr.eval],
        fun h => absurd (by simp [chk]) h, fun _ => rfl⟩
    · exact ⟨3, ⟨372, idn, upd l "r" v⟩,
        by simp [xrun, at249, at250, at251, execInstr, Cond.eval, Expr.eval, hb, h0],
        fun _ => ⟨rfl, by simp [upd, chk, hb]⟩, fun h => by simp [chk, hb, h0] at h⟩
  · exact ⟨2, ⟨253, idn, upd l "r" 0⟩,
      by simp [xrun, at249, at250, execInstr, Cond.eval, Expr.eval, hb],
      fun h => absurd (by simp [chk, hb]) h, fun _ => rfl⟩

/-- info: 'Devices.Tty.Res.read_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read_run

/-! ## (f) The signal after a byte -/

/-- What a byte's call leaves holds still when only the lock's words
and the sequence word have moved, and the wake is kept. -/
theorem inPost_agree {t : Tio} {s : St} {log : List Nat} {c0 : Nat} {g g2 : Store} {l l2 : Loc}
    (ha : AgreeOff DW g g2) (hl : l2 "wake" = l "wake") (h : InPost t s log c0 g l) :
    InPost t s log c0 g2 l2 := by
  have e : ∀ x, DW x = false → g2 x = g x := fun x hx => funext fun i => ha x i hx
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨good_agree ha h1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h2]; simp only [absTio, e "ifl" rfl, e "lfl" rfl, e "cc" rfl]
  · rw [← h3]; simp only [absSt, e "in" rfl, e "head" rfl, e "len" rfl, e "edit" rfl,
      e "ll" rfl, e "lh" rfl, e "nl" rfl]
  · rw [← h4]; simp only [logOf, e "on" rfl, e "olog" rfl]
  · rw [hl]; exact h5
  · rw [e "sigout" rfl]; exact h6

/-- Whether tty_input sends a signal: a signal, and a foreground
group to send it to. -/
def sends (l : Loc) : Prop := l "sg" ≠ 0 ∧ l "pg" ≠ 0

instance (l : Loc) : Decidable (sends l) := by unfold sends; infer_instance

/-- A byte's call entered (16, the lock held) and run alone to the
signal's test (244): memory is `InPost`'s, the signal in `sg` is the
one `Spec.input` gives, and `pg` is the foreground group's word. -/
theorem byte_run (v : Nat) {g : Store} {c : Cpu} (hp : c.pc = 16) (hg : Good g) :
    ∃ n g' c', xrun progR v n g c = some (g', c') ∧ c'.pc = 244 ∧
      InPost (absTio g) (absSt g) (logOf g) (c.l "c") g' c'.l ∧
      c'.l "sg" = (Spec.input (absTio g) (absSt g) (c.l "c")).2.sig ∧ c'.l "pg" = g' "pgrp" 0 := by
  obtain ⟨m, g1, c1, _, hr, hpc, hq, hsg, _⟩ := run_spec1 hp hg
  obtain ⟨p1, i1, l1⟩ := c1
  simp only at hpc hq hsg
  subst hpc
  have hx := frun_xrun (v := v) hr
  have hs : l1 "sg" = (Spec.input (absTio g) (absSt g) (c.l "c")).2.sig := hsg.trans hq.2.2.2.2.2
  let l2 := upd l1 "pg" (g1 "pgrp" 0)
  let g2 := g1.set "owner" (l1 "l") 0
  let l3 := upd l2 "_" (g1 "owner" (l1 "l"))
  by_cases hw : l1 "wake" = 0
  · refine ⟨m + 3, g2, ⟨244, i1, l3⟩, xrun_trans hx ?_, rfl,
      inPost_agree (agree_set rfl) (by simp [l3, l2, upd]) hq, by simp [l3, l2, upd, hs],
      by simp [l3, l2, g2, upd]⟩
    simp [xrun, at239, at240, at241, execInstr, Cond.eval, Expr.eval, hw, l2, l3, g2]
  · refine ⟨m + 5, g2.set "seq" 0 (g2 "seq" 0 + 1), ⟨244, i1, upd l3 "_" (g2 "seq" 0)⟩,
      xrun_trans hx ?_, rfl,
      inPost_agree (agree_trans (agree_set rfl) (agree_set rfl)) (by simp [l3, l2, upd]) hq,
      by simp [l3, l2, upd, hs], by simp [l3, l2, g2, upd]⟩
    simp [xrun, at239, at240, at241, at242, at243, execInstr, Cond.eval, Expr.eval, hw, l2, l3,
      g2]

/-- The signal's test (244): `proc_send_pgrp` (245) runs exactly when
`sends`, and the call ends at 247 either way. -/
theorem byte_signal (v : Nat) (g : Store) (idn : Nat) (l : Loc) :
    xrun progR v 1 g ⟨244, idn, l⟩ = some (g, ⟨if sends l then 245 else 247, idn, l⟩) ∧
      xrun progR v 2 g ⟨245, idn, l⟩ = some (g, ⟨247, idn, l⟩) := by
  refine ⟨?_, by simp [xrun, at245, at246, execInstr]⟩
  by_cases h : sends l
  · have h' := h
    unfold sends at h'
    simp [xrun, at244, execInstr, Cond.eval, Expr.eval, h, h'.1, h'.2]
  · have h' : l "sg" = 0 ∨ l "pg" = 0 := by
      by_cases hs : l "sg" = 0
      · exact Or.inl hs
      · exact Or.inr (by
          by_cases hp : l "pg" = 0
          · exact hp
          · exact absurd ⟨hs, hp⟩ h)
    simp only [h, ite_false]
    rcases h' with h' | h' <;> simp [xrun, at244, execInstr, Cond.eval, Expr.eval, h']

/-- info: 'Devices.Tty.Res.byte_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms byte_run

end Devices.Tty.Res
