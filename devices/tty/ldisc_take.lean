-- Copyright 2026 Pebblebed Management Company, LLC.
import devices.tty.ldisc
import devices.tty.ldisc_ring
import devices.tty.ldisc_input

/-!
# devices/tty/ldisc_take.lean

`tty_ldisc_take` is `Spec.take`, and the three small functions their
specifications (devices/tty/ldisc.lean); the triples read of the
compiled program.

`copyOut_tr`: the copy to the caller's buffer, by its loop's
invariant from the state it was entered in (`CI`); what it leaves is
`CopyRel`: the first `got` bytes of the ring in the buffer, no other
word of memory moved, and no index past the buffer's `n` bytes, since
`got` is at most `n`. `takeCanon_tr`: a completed line's first bytes,
the line leaving the queue when taken whole and keeping its remainder
first when not. `takeRaw_tr`: VMIN and VTIME's cases, `expired` given.
`take_tr` is the function; `take_wf` that the state stays well formed.
`flush_tr`, `mode_tr`, `readable_tr` and `mode_wf` (the mode's fix-up
makes the state well formed for the new settings whatever the old
were). `input_flat`: `input_tr` as a run of the flat program
(model/Seq.lean, `Tr.flat`), which is how every triple here is a
theorem about the instructions that are compiled and printed.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Devices.Tty
open Model Model.Seq

variable {id : Nat}

/-- Memory holds settings `t`, state `s` and log `log`. -/
structure Mem (t : Tio) (s : St) (log : List Nat) (g : Store) : Prop where
  tio : absTio g = t
  ring : ringOf (g "in") 4096 (g "head" 0) (g "len" 0) = s.ring
  edit : g "edit" 0 = s.edit
  lines : ringOf (g "ll") 256 (g "lh" 0) (g "nl" 0) = s.lines
  log : logOf g = log
  head : g "head" 0 < 4096
  lh : g "lh" 0 < 256

theorem Mem.to {t : Tio} {s s' : St} {log log' : List Nat} {g g' : Store}
    (hm : Mem t s log g) (htio : absTio g' = absTio g)
    (hring : ringOf (g' "in") 4096 (g' "head" 0) (g' "len" 0) = s'.ring)
    (hedit : g' "edit" 0 = s'.edit)
    (hlines : ringOf (g' "ll") 256 (g' "lh" 0) (g' "nl" 0) = s'.lines)
    (hlog : logOf g' = log') (hhead : g' "head" 0 < 4096) (hlh : g' "lh" 0 < 256) :
    Mem t s' log' g' :=
  ⟨htio.trans hm.tio, hring, hedit, hlines, hlog, hhead, hlh⟩

theorem Mem.absSt {t : Tio} {s : St} {log : List Nat} {g : Store} (hm : Mem t s log g) :
    Devices.Tty.absSt g = s := by
  show St.mk _ _ _ = _
  rw [hm.ring, hm.edit, hm.lines]

theorem Mem.good {t : Tio} {s : St} {log : List Nat} {g : Store} (hm : Mem t s log g)
    (hwf : WF t s) : Good g :=
  ⟨hm.head, hm.lh, by rw [hm.tio, Mem.absSt hm]; exact hwf⟩

theorem Mem.ofGood {g : Store} (hg : Good g) :
    Mem (absTio g) (Devices.Tty.absSt g) (logOf g) g :=
  ⟨rfl, rfl, rfl, rfl, rfl, hg.head, hg.lh⟩

/-- Memories that differ only in the caller's buffer hold the same
settings and the same log. -/
theorem absTio_congr {g g' : Store} (h : ∀ x, x ≠ "buf" → g' x = g x) : absTio g' = absTio g := by
  simp [absTio, h "ifl" (by decide), h "lfl" (by decide), h "cc" (by decide)]

theorem logOf_congr {g g' : Store} (h : ∀ x, x ≠ "buf" → g' x = g x) : logOf g' = logOf g := by
  simp [logOf, h "on" (by decide), h "olog" (by decide)]

macro "mem_to " hm:ident : tactic =>
  `(tactic| (refine Mem.to $hm ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (try simp [absTio_set, logOf_set, set_other, set_same, Store.set_def, upd_apply,
        ($hm).ring, ($hm).edit, ($hm).lines, ($hm).log, ($hm).head, ($hm).lh])))

/-! ## The copy to the caller's buffer -/

/-- What `copyOut` does: the first `got` bytes of the ring are in the
buffer, nothing else in memory moved, and three locals did. -/
def CopyRel (g : Store) (l : Loc) (g' : Store) (l' : Loc) : Prop :=
  (∀ x, x ≠ "buf" → g' x = g x) ∧
  (∀ j, j < l "got" → g' "buf" j = g "in" ((g "head" 0 + j) % 4096)) ∧
  l' "hd" = g "head" 0 ∧ (∀ x, x ≠ "hd" → x ≠ "i" → x ≠ "ch" → l' x = l x)

/-- The loop's invariant, from the state `(g0, l0)` it was entered in. -/
def CI (g0 : Store) (l0 : Loc) (g : Store) (l : Loc) : Prop :=
  (∀ x, x ≠ "buf" → g x = g0 x) ∧
  (∀ j, j < l "i" → g "buf" j = g0 "in" ((g0 "head" 0 + j) % 4096)) ∧
  l "i" ≤ l0 "got" ∧ l "hd" = g0 "head" 0 ∧
  (∀ x, x ≠ "hd" → x ≠ "i" → x ≠ "ch" → l x = l0 x)

theorem copy_step (g0 : Store) (l0 : Loc) (hn : l0 "got" ≤ l0 "n") (vv : Nat) :
    Tr bounds id copyStep.size
      (fun g l => CI g0 l0 g l ∧ (Cond.lt (v "i") (v "got")).eval ⟨0, id, l⟩ = true ∧
        l0 "got" - l "i" = vv) copyStep
      (fun g l => CI g0 l0 g l ∧ l0 "got" - l "i" < vv) := by
  apply Tr.wp
  intro g l ⟨⟨hfr, hbuf, hile, hhd, hloc⟩, hc, hv⟩
  have hgot : l "got" = l0 "got" := hloc "got" (by decide) (by decide) (by decide)
  have hnn : l "n" = l0 "n" := hloc "n" (by decide) (by decide) (by decide)
  simp [Cond.eval, Expr.eval, v] at hc
  wp_simp [copyStep, hhd]
  refine ⟨by omega, by omega, ⟨?_, ?_, ?_, ?_, ?_⟩, by omega⟩
  · intro x hx; rw [set_other hx]; exact hfr x hx
  · intro j hj
    simp [upd_apply] at hj
    by_cases hji : j = l "i"
    · simp [hji, hfr "in" (by decide)]
    · simp [hji]; exact hbuf j (by omega)
  · simp [upd_apply]; omega
  · simp [upd_apply, hhd]
  · intro x h1 h2 h3; simp [upd_apply, h2, h3]; exact hloc x h1 h2 h3

/-- A bound on the copy's instructions. -/
def COPY : Nat := (copyStep.size + 2) * 4096 + 8

theorem copyOut_tr {P : Store → Loc → Prop}
    (hP : ∀ g l, P g l → l "got" ≤ l "n" ∧ l "got" ≤ 4096) :
    Tr bounds id COPY P copyOut (fun g' l' => ∃ g l, P g l ∧ CopyRel g l g' l') := by
  intro g l hp
  have ⟨hn, h4⟩ := hP g l hp
  have T : Tr bounds id (copyInit.size + ((copyStep.size + 2) * 4096 + 1))
      (fun g1 l1 => g1 = g ∧ l1 = l) copyOut
      (fun g' l' => CI g l g' l' ∧ (Cond.lt (v "i") (v "got")).eval ⟨0, id, l'⟩ = false) := by
    refine Tr.seq (R := fun g1 l1 => CI g l g1 l1 ∧ l "got" - l1 "i" ≤ 4096) (Tr.wp ?_)
      (Tr.«while» (I := CI g l) (V := fun _ l1 => l "got" - l1 "i") (fun vv => copy_step g l hn vv)
        4096)
    intro g1 l1 ⟨hg, hl⟩
    subst hg hl
    wp_simp [copyInit]
    refine ⟨⟨fun _ _ => rfl, ?_, ?_, ?_, ?_⟩, by omega⟩
    · intro j hj; simp [upd_apply] at hj
    · simp [upd_apply]
    · simp [upd_apply]
    · intro x h1 h2 _; simp [upd_apply, h1, h2]
  obtain ⟨g', l', m, ex, hm, ⟨hfr, hbuf, hile, hhd, hloc⟩, hc⟩ := T g l ⟨rfl, rfl⟩
  have hgot : l' "got" = l "got" := hloc "got" (by decide) (by decide) (by decide)
  simp [Cond.eval, Expr.eval, v, hgot] at hc
  refine ⟨g', l', m, ex, Nat.le_trans hm (by decide), g, l, hp, hfr, ?_, hhd, hloc⟩
  intro j hj
  exact hbuf j (by omega)

/-! ## A read -/

theorem ring_taken {g : Store} {s : St} {hd k : Nat}
    (hring : ringOf (g "in") 4096 hd (g "len" 0) = s.ring) (hk : k ≤ s.ring.length) :
    ringOf (g "in") 4096 ((hd + k) % 4096) (s.ring.length - k) = s.ring.drop k := by
  have hlen : g "len" 0 = s.ring.length := by rw [← hring]; simp
  rw [hlen] at hring
  have := ringOf_drop (f := g "in") (N := 4096) (h := hd) (n := s.ring.length) hk
  rw [hring] at this
  exact this.symm

theorem buf_taken {g g' : Store} {s : St} {hd k : Nat}
    (hring : ringOf (g "in") 4096 hd (g "len" 0) = s.ring) (hk : k ≤ s.ring.length)
    (hbuf : ∀ j, j < k → g' "buf" j = g "in" ((hd + j) % 4096)) :
    (List.range k).map (g' "buf") = s.ring.take k := by
  have hlen : g "len" 0 = s.ring.length := by rw [← hring]; simp
  rw [hlen] at hring
  have := ringOf_take (f := g "in") (N := 4096) (h := hd) (n := s.ring.length) hk
  rw [hring] at this
  rw [this]
  unfold ringOf
  apply List.map_congr_left
  intro j hj
  exact hbuf j (List.mem_range.1 hj)

/-- After `takeInit`. -/
structure TA (t : Tio) (s : St) (log : List Nat) (n ex : Nat) (g : Store) (l : Loc) : Prop where
  mem : Mem t s log g
  n : l "n" = n
  ex : l "expired" = ex
  got : l "got" = 0
  rd : g "readyout" 0 = 1
  canon : t.icanon = (l "icanon" != 0)
  vm : l "vmin" = t.vmin
  vt : l "vtime" = t.vtime

/-- What `take` ends with, before `WF` is asked of it. -/
structure TP (t : Tio) (s : St) (log : List Nat) (n ex : Nat) (g : Store) (l : Loc) : Prop where
  mem : Mem t (Spec.take t s n (ex != 0)).1 log g
  bytes : (List.range (l "got")).map (g "buf") = (Spec.take t s n (ex != 0)).2.1
  ready : (g "readyout" 0 != 0) = (Spec.take t s n (ex != 0)).2.2

theorem takeInit_tr {t : Tio} {s : St} {log : List Nat} {n ex : Nat} :
    Tr bounds id takeInit.size (fun g l => Mem t s log g ∧ l "n" = n ∧ l "expired" = ex ∧
      l "vmin" = t.vmin ∧ l "vtime" = t.vtime) takeInit
      (TA t s log n ex) := by
  apply Tr.wp
  intro g l ⟨hm, hn, hex, hvm, hvt⟩
  wp_simp [takeInit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by simp [upd_apply, hvm], by simp [upd_apply, hvt]⟩
  · mem_to hm
  · simp [upd_apply, hn]
  · simp [upd_apply, hex]
  · simp [upd_apply]
  · simp [Store.set_def]
  · rw [← hm.tio]; simp [absTio, upd_apply, Store.set_def]

/-- After `canonPick`. -/
structure CB (t : Tio) (s : St) (log : List Nat) (n L k : Nat) (g : Store) (l : Loc) : Prop where
  mem : Mem t s log g
  rd : g "readyout" 0 = 1
  nn : l "nn" = k + 1
  lhh : l "lhh" = g "lh" 0
  ll0 : l "ll0" = L
  got : l "got" = min n L
  n : l "n" = n

theorem takeCanon_tr {t : Tio} {s : St} {log : List Nat} {n ex : Nat} (hwf : WF t s)
    (hcan : t.icanon = true) :
    Tr bounds id (COPY + 40) (TA t s log n ex) takeCanon (TP t s log n ex) := by
  cases hl : s.lines with
  | nil =>
    have hsp : Spec.take t s n (ex != 0) = (s, [], false) := by simp [Spec.take, hcan, hl]
    refine (Tr.seq (R := fun g l => TA t s log n ex g l ∧ l "nn" = 0) (Tr.wp ?_)
      (Tr.ite_true (fun g l h => by simp [z, Cond.eval, Expr.eval, h.2]) (Tr.wp ?_))).mono
      (by decide)
    · intro g l ⟨hm, hn, hex, hgot, hrd, hc, hvm, hvt⟩
      have hnn : g "nl" 0 = 0 := by
        have := congrArg List.length hm.lines; simpa [hl] using this
      wp_simp [hnn]
      exact ⟨hm, by simp [upd_apply, hn], by simp [upd_apply, hex], by simp [upd_apply, hgot], hrd,
        by simpa [upd_apply] using hc, by simpa [upd_apply] using hvm,
        by simpa [upd_apply] using hvt⟩
    · intro g l ⟨⟨hm, hn, hex, hgot, hrd, hc, hvm, hvt⟩, _⟩
      wp_simp []
      refine ⟨?_, ?_, ?_⟩ <;> rw [hsp]
      · mem_to hm
      · simp [hgot]
      · simp [Store.set_def]
  | cons L rest =>
    have hsp : Spec.take t s n (ex != 0) =
        ({ s with ring := s.ring.drop (min n L),
                  lines := if min n L = L then rest else (L - min n L) :: rest },
         s.ring.take (min n L), true) := by simp [Spec.take, hcan, hl]
    have hLle : L ≤ s.ring.length := by
      have := hwf.canon hcan; simp [hl] at this; omega
    have hr4 := hwf.ring
    have hl256 : rest.length + 1 ≤ 256 := by have := hwf.lines; simpa [hl] using this
    refine (Tr.seq (R := fun g l => TA t s log n ex g l ∧ l "nn" = rest.length + 1) (Tr.wp ?_)
      (Tr.ite_false (N := COPY + 30) (fun g l h => by simp [z, Cond.eval, Expr.eval, h.2])
        ((Tr.seq (R := CB t s log n L rest.length) (Tr.wp ?_)
          (Tr.seq (copyOut_tr (P := CB t s log n L rest.length) ?_) (Tr.wp ?_))).mono
            (by decide)))).mono (by decide)
    · intro g l ⟨hm, hn, hex, hgot, hrd, hc, hvm, hvt⟩
      have hnn : g "nl" 0 = rest.length + 1 := by
        have := congrArg List.length hm.lines; simpa [hl] using this
      wp_simp [hnn]
      exact ⟨hm, by simp [upd_apply, hn], by simp [upd_apply, hex], by simp [upd_apply, hgot], hrd,
        by simpa [upd_apply] using hc, by simpa [upd_apply] using hvm,
        by simpa [upd_apply] using hvt⟩
    · intro g l ⟨⟨hm, hn, hex, hgot, hrd, hc, hvm, hvt⟩, hnn⟩
      have hnl : g "nl" 0 = rest.length + 1 := by
        have := congrArg List.length hm.lines; simpa [hl] using this
      have hcons := ringOf_cons (f := g "ll") (N := 256) (h := g "lh" 0) (n := g "nl" 0) (by omega)
        hm.lh
      rw [hm.lines, hl] at hcons
      have hL : g "ll" (g "lh" 0) = L := by injection hcons with h1 _; exact h1.symm
      have hlh := hm.lh
      wp_simp [canonPick, hn, hL]
      wp_leaves
      all_goals first
        | omega
        | (refine ⟨hm, hrd, by simp [upd_apply, hnn], by simp [upd_apply], by simp [upd_apply],
          by simp [upd_apply, Nat.min_def]; omega, by simp [upd_apply, hn]⟩)
    · intro g l ⟨_, _, _, _, _, hgot, hn⟩
      rw [hgot, hn]; exact ⟨Nat.min_le_left _ _, by have := Nat.min_le_right n L; omega⟩
    · intro g' l' ⟨g, l, ⟨hm, hrd, hnn, hlhh, hll0, hgot, hn⟩, hfr, hbuf, hhd, hloc⟩
      have e1 : l' "got" = min n L := (hloc "got" (by decide) (by decide) (by decide)).trans hgot
      have e2 : l' "ll0" = L := (hloc "ll0" (by decide) (by decide) (by decide)).trans hll0
      have e3 : l' "lhh" = g "lh" 0 := (hloc "lhh" (by decide) (by decide) (by decide)).trans hlhh
      have e4 : l' "nn" = rest.length + 1 :=
        (hloc "nn" (by decide) (by decide) (by decide)).trans hnn
      have hlen : g "len" 0 = s.ring.length := by rw [← hm.ring]; simp
      have hnl : g "nl" 0 = rest.length + 1 := by
        have := congrArg List.length hm.lines; simpa [hl] using this
      have hcons := ringOf_cons (f := g "ll") (N := 256) (h := g "lh" 0) (n := g "nl" 0) (by omega)
        hm.lh
      rw [hm.lines, hl] at hcons
      have hrest : ringOf (g "ll") 256 ((g "lh" 0 + 1) % 256) rest.length = rest := by
        injection hcons with _ h2; rw [hnl] at h2; simpa using h2.symm
      have hmin : min n L ≤ s.ring.length := by have := Nat.min_le_right n L; omega
      have hlh := hm.lh
      have hbytes : (List.range (min n L)).map (g' "buf") = s.ring.take (min n L) :=
        buf_taken hm.ring hmin (by rw [← hgot]; exact hbuf)
      wp_simp [canonDone, e1, e2, e3, e4, hhd, hfr "len" (by decide), hfr "head" (by decide),
        hfr "lh" (by decide), hfr "nl" (by decide), hlen]
      wp_leaves
      all_goals first
        | omega
        | (refine ⟨Mem.to hm ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_⟩
           all_goals (try simp only [hsp])
           all_goals
             (try simp [absTio_set, logOf_set, set_other, set_same, Store.set_def, upd_apply, e1,
               absTio_congr hfr, logOf_congr hfr, hfr "in" (by decide), hfr "ll" (by decide),
               hfr "head" (by decide), hfr "len" (by decide), hfr "edit" (by decide),
               hfr "lh" (by decide), hfr "nl" (by decide), hfr "readyout" (by decide), hlen, hnl,
               hm.edit, hm.log, hm.head, hm.lh, hrd, hbytes, *])
           all_goals first
             | omega
             | exact ring_taken hm.ring hmin
             | exact ring_taken hm.ring hLle
             | exact hrest
             | (rename_i a; rw [a] at hbytes; exact hbytes)
             | (rw [ringOf_set_head (f := g "ll") (v := L - min n L) (by omega) (by omega) hm.lh (by simp)
                  (fun i hi => by simp [hi])]
                simp [hrest]))

/-- After `rawTest`. -/
structure RB (t : Tio) (s : St) (log : List Nat) (n ex : Nat) (g : Store) (l : Loc) : Prop where
  mem : Mem t s log g
  hn : l "n" = n
  hex : l "expired" = ex
  got : l "got" = 0
  rd : g "readyout" 0 = 1
  avail : l "avail" = s.ring.length
  mn : l "min" = min t.vmin n
  enough : l "enough" ≠ 0 ↔ (s.ring.length ≠ 0 ∧ (min t.vmin n ≤ s.ring.length ∨ ex ≠ 0))
  vt : l "vtime" = t.vtime

/-- After `rawPick`. -/
structure RC (t : Tio) (s : St) (log : List Nat) (n : Nat) (g : Store) (l : Loc) : Prop where
  mem : Mem t s log g
  rd : g "readyout" 0 = 1
  avail : l "avail" = s.ring.length
  got : l "got" = min n s.ring.length
  n : l "n" = n

theorem rawTest_tr {t : Tio} {s : St} {log : List Nat} {n ex : Nat} :
    Tr bounds id rawTest.size (TA t s log n ex) rawTest (RB t s log n ex) := by
  apply Tr.wp
  intro g l ⟨hm, hn, hex, hgot, hrd, _, hvmin, hvt⟩
  have hlen : g "len" 0 = s.ring.length := by rw [← hm.ring]; simp
  wp_simp [rawTest, hn, hex, hlen, hvmin]
  wp_leaves
  all_goals
    (refine ⟨hm, by simp [upd_apply, hn], by simp [upd_apply, hex], by simp [upd_apply, hgot], hrd,
      by simp [upd_apply], ?_, ?_, by simp [upd_apply, hvt]⟩ <;> simp [upd_apply] <;>
        first | omega | exact ⟨‹_›, by omega⟩ | (intro h; exact absurd ‹s.ring = []› h))

theorem takeRaw_tr {t : Tio} {s : St} {log : List Nat} {n ex : Nat} (hwf : WF t s)
    (hraw : t.icanon = false) :
    Tr bounds id (COPY + 40) (TA t s log n ex) takeRaw (TP t s log n ex) := by
  have hr4 := hwf.ring
  by_cases hen : s.ring.length ≠ 0 ∧ (min t.vmin n ≤ s.ring.length ∨ (ex != 0) = true)
  · have hsp : Spec.take t s n (ex != 0) =
        ({ s with ring := s.ring.drop (min n s.ring.length),
                  edit := s.ring.length - min n s.ring.length },
         s.ring.take (min n s.ring.length), true) := by
      unfold Spec.take
      simp only [hraw, Bool.false_eq_true, ↓reduceIte]
      split
      · rfl
      · rename_i h; exact absurd hen h
    have hen' : s.ring.length ≠ 0 ∧ (min t.vmin n ≤ s.ring.length ∨ ex ≠ 0) := by simpa using hen
    refine (Tr.seq rawTest_tr (Tr.ite_true
      (fun g l h => by simpa [Cond.eval, Expr.eval, nz] using h.enough.2 hen')
      ((Tr.seq (R := RC t s log n) (Tr.wp ?_)
        (Tr.seq (copyOut_tr (P := RC t s log n) ?_) (Tr.wp ?_))).mono
          (N' := COPY + 20) (by decide)))).mono (by decide)
    · intro g l ⟨hm, hn, _, _, hrd, hav, _, _, _⟩
      wp_simp [rawPick, hn, hav]
      wp_leaves
      all_goals
        (refine ⟨hm, hrd, by simp [upd_apply, hav], ?_, by simp [upd_apply, hn]⟩
         simp [upd_apply]; omega)
    · intro g l ⟨_, _, _, hgot, hn⟩
      rw [hgot, hn]; exact ⟨Nat.min_le_left _ _, by have := Nat.min_le_right n s.ring.length; omega⟩
    · intro g' l' ⟨g, l, ⟨hm, hrd, hav, hgot, hn⟩, hfr, hbuf, hhd, hloc⟩
      have e1 : l' "got" = min n s.ring.length :=
        (hloc "got" (by decide) (by decide) (by decide)).trans hgot
      have e2 : l' "avail" = s.ring.length :=
        (hloc "avail" (by decide) (by decide) (by decide)).trans hav
      have hmin : min n s.ring.length ≤ s.ring.length := Nat.min_le_right _ _
      have hbytes : (List.range (min n s.ring.length)).map (g' "buf")
          = s.ring.take (min n s.ring.length) :=
        buf_taken hm.ring hmin (by rw [← hgot]; exact hbuf)
      wp_simp [rawDone, e1, e2, hhd]
      refine ⟨Mem.to hm ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_⟩
      all_goals (try simp only [hsp])
      all_goals
        (try simp [absTio_set, logOf_set, set_other, set_same, Store.set_def, upd_apply, e1,
          absTio_congr hfr, logOf_congr hfr, hfr "in" (by decide), hfr "ll" (by decide),
          hfr "head" (by decide), hfr "len" (by decide), hfr "edit" (by decide),
          hfr "lh" (by decide), hfr "nl" (by decide), hfr "readyout" (by decide),
          hm.lines, hm.log, hm.head, hm.lh, hrd, hbytes])
      all_goals first
        | omega
        | exact ring_taken hm.ring hmin
  · have hsp : Spec.take t s n (ex != 0) =
        (s, [], decide (min t.vmin n = 0 ∧ (t.vtime = 0 ∨ (ex != 0) = true))) := by
      unfold Spec.take
      simp only [hraw, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i h; exact absurd h hen
      · rfl
    have hen' : ¬ (s.ring.length ≠ 0 ∧ (min t.vmin n ≤ s.ring.length ∨ ex ≠ 0)) := by
      simpa using hen
    refine (Tr.seq rawTest_tr (Tr.ite_false
      (fun g l h => by simpa [Cond.eval, Expr.eval, nz] using mt h.enough.1 hen')
      ((Tr.wp ?_ : Tr bounds id rawWait.size (RB t s log n ex) rawWait (TP t s log n ex)).mono
        (N' := COPY + 20) (by decide)))).mono (by decide)
    intro g l ⟨hm, _, hex, hgot, hrd, _, hmn, _, hvtime⟩
    wp_simp [rawWait, hmn, hvtime, hex]
    wp_leaves
    all_goals
      (refine ⟨?_, ?_, ?_⟩ <;> simp only [hsp]
       · mem_to hm
       · simp [upd_apply, hgot]
       · simp [Store.set_def, upd_apply, hrd, *] <;> omega)

/-! ## The read's theorem -/

theorem take_wf {t : Tio} {s : St} {n : Nat} {e : Bool} (hwf : WF t s) :
    WF t (Spec.take t s n e).1 := by
  have ⟨h1, h2, h3, h4, h5⟩ := hwf
  by_cases hcan : t.icanon = true
  · have h4' := h4 hcan
    cases hl : s.lines with
    | nil => simpa [Spec.take, hcan, hl] using hwf
    | cons L rest =>
      rw [hl] at h2 h4'
      simp at h2 h4'
      have hm : min n L ≤ L := Nat.min_le_right _ _
      by_cases hg : min n L = L
      · simp only [Spec.take, hcan, hl, ite_true, hg]
        constructor <;> simp [hcan] <;> omega
      · simp only [Spec.take, hcan, hl, ite_true, hg, ite_false]
        constructor <;> simp [hcan] <;> omega
  · have hraw : t.icanon = false := by simpa using hcan
    have h5' := h5 hraw
    unfold Spec.take
    simp only [hraw, Bool.false_eq_true, ↓reduceIte]
    split
    · constructor <;> simp [hraw, h5'] <;> omega
    · exact hwf

/-- What `take` is entered with: memory holding a well-formed state,
the count asked and whether VTIME has run out. -/
def TakePre (t : Tio) (s : St) (log : List Nat) (n ex : Nat) (g : Store) (l : Loc) : Prop :=
  Good g ∧ absTio g = t ∧ absSt g = s ∧ logOf g = log ∧ l "n" = n ∧ l "expired" = ex ∧
    l "vmin" = t.vmin ∧ l "vtime" = t.vtime

/-- What it ends with: the specification's state, well formed; the
bytes in the caller's buffer and their count the specification's; and
whether the read is answered. Nothing is echoed. -/
def TakePost (t : Tio) (s : St) (log : List Nat) (n ex : Nat) (g : Store) (l : Loc) : Prop :=
  Good g ∧ absTio g = t ∧ absSt g = (Spec.take t s n (ex != 0)).1 ∧ logOf g = log ∧
    (List.range (l "got")).map (g "buf") = (Spec.take t s n (ex != 0)).2.1 ∧
    (g "readyout" 0 != 0) = (Spec.take t s n (ex != 0)).2.2

/-- A bound on `tty_ldisc_take`'s instructions: a copy of a full ring. -/
def TAKE_MAX : Nat := COPY + 64

/-- `tty_ldisc_take`, run alone from a well-formed state, is
`Spec.take`: the bytes of at most one completed line (canonical), or
of what is queued under VMIN and VTIME's rules (raw), in the caller's
buffer and nowhere past its `n` bytes. -/
theorem take_tr {t : Tio} {s : St} {log : List Nat} {n ex : Nat} :
    Tr bounds id TAKE_MAX (TakePre t s log n ex) take (TakePost t s log n ex) := by
  by_cases hwf : WF t s
  case neg =>
    intro g l ⟨hg, ht, hs, _⟩
    subst ht hs
    exact absurd hg.wf hwf
  have hpost : ∀ g l, TP t s log n ex g l → TakePost t s log n ex g l := fun g l h =>
    ⟨h.mem.good (take_wf hwf), h.mem.tio, Mem.absSt h.mem, h.mem.log, h.bytes, h.ready⟩
  have hpre : ∀ g l, TakePre t s log n ex g l → Mem t s log g ∧ l "n" = n ∧ l "expired" = ex ∧
      l "vmin" = t.vmin ∧ l "vtime" = t.vtime := by
    intro g l ⟨hg, ht, hs, hlog, hn, hex, hvm, hvt⟩
    subst ht hs hlog
    exact ⟨Mem.ofGood hg, hn, hex, hvm, hvt⟩
  by_cases hcan : t.icanon = true
  · exact ((Tr.seq (takeInit_tr.pre hpre) (Tr.ite_true
      (fun g l h => by simpa [Cond.eval, Expr.eval, nz, h.canon] using hcan)
      (takeCanon_tr hwf hcan))).mono (by decide)).post hpost
  · exact ((Tr.seq (takeInit_tr.pre hpre) (Tr.ite_false
      (fun g l h => by simpa [Cond.eval, Expr.eval, nz, h.canon] using hcan)
      (takeRaw_tr hwf (by simpa using hcan)))).mono (by decide)).post hpost

/-! ## Flush, the mode, readable -/

theorem flush_tr {t : Tio} {s : St} {log : List Nat} :
    Tr bounds id flush.size (fun g _ => Mem t s log g) flush
      (fun g _ => Mem t (Spec.flush s) log g) := by
  apply Tr.wp
  intro g l hm
  wp_simp [flush, flushBody]
  mem_to hm
  all_goals simp [Spec.flush]

/-- `tty_ldisc_mode` is `Spec.mode`. `t` is the settings already in
memory, the new ones; `was` and `now` say what ICANON was and is. -/
theorem mode_tr {t : Tio} {s : St} {log : List Nat} {was now : Bool} :
    Tr bounds id mode.size
      (fun g l => Mem t s log g ∧ (l "was" != 0) = was ∧ (l "now" != 0) = now) mode
      (fun g _ => Mem t (Spec.mode s was now) log g) := by
  apply Tr.wp
  intro g l ⟨hm, hw, hn⟩
  have hlen : g "len" 0 = s.ring.length := by rw [← hm.ring]; simp
  subst hw hn
  by_cases hw0 : l "was" = 0 <;> by_cases hn0 : l "now" = 0 <;>
    (wp_simp [mode, hlen, hw0, hn0]
     simp [Spec.mode, hw0, hn0]
     first
       | exact hm
       | (mem_to hm
          all_goals first
            | (simp [*]; done)
            | omega))

/-- `tty_ldisc_readable` is `Spec.readable`, and changes nothing. -/
theorem readable_tr {t : Tio} {s : St} {log : List Nat} :
    Tr bounds id readable.size (fun g _ => Mem t s log g) readable
      (fun g l => Mem t s log g ∧ (l "rd" != 0) = Spec.readable t s) := by
  apply Tr.wp
  intro g l hm
  have hlen : g "len" 0 = s.ring.length := by rw [← hm.ring]; simp
  have hnn : g "nl" 0 = s.lines.length := by rw [← hm.lines]; simp
  have hvmin : g "cc" 6 = t.vmin := by rw [← hm.tio]; rfl
  have hcan : t.icanon = (g "lfl" 2 != 0) := by rw [← hm.tio]; rfl
  by_cases hc0 : g "lfl" 2 = 0
  · by_cases h1 : s.ring.length = 0 <;> by_cases h2 : t.vmin < s.ring.length + 1 <;>
      (wp_simp [readable, hlen, hnn, hvmin, hc0, h1, h2]
       refine ⟨hm, ?_⟩
       simp [Spec.readable, hcan, hc0, h1] <;> omega)
  · by_cases h1 : s.lines.length = 0 <;>
      (wp_simp [readable, hlen, hnn, hvmin, hc0, h1]
       refine ⟨hm, ?_⟩
       simp [Spec.readable, hcan, hc0, h1])

theorem flush_wf {t : Tio} {s : St} : WF t (Spec.flush s) := by
  constructor <;> simp [Spec.flush]

/-- The mode's fix-up makes the state well formed for the new
settings, whatever it was for the old. -/
theorem mode_wf {t0 t : Tio} {s : St} (hwf : WF t0 s) :
    WF t (Spec.mode s t0.icanon t.icanon) := by
  have ⟨h1, h2, h3, h4, h5⟩ := hwf
  cases h0 : t0.icanon <;> cases ht : t.icanon <;> simp [Spec.mode]
  · exact ⟨h1, h2, h3, by simp [ht], fun _ => h5 h0⟩
  · constructor <;> simp [h5 h0, ht] <;> omega
  · constructor <;> simp [ht] <;> omega
  · exact ⟨h1, h2, h3, fun _ => h4 h0, by simp [ht]⟩

/-! ## The triples, of the program that is compiled -/

/-- `input`'s code is the program's first instructions. -/
theorem input_emb : Emb prog 0 (compileAt input 0 0) := by
  have h : Emb prog 0 (compileAt input 0 0 ++
      compileAt (seqs [take, flush, mode, readable]) (0 + (compileAt input 0 0).length) 0) :=
    Emb.self prog
  exact h.left

/-- `tty_ldisc_input` as the flat program runs it: from its first
instruction with `InPre`, a CPU alone reaches its last in at most
INPUT_MAX steps of model/Sem.lean's `step` (`Seq.fstep_step`), no
index out of its array, with `InPost`. -/
theorem input_flat {t : Tio} {s : St} {log : List Nat} {c0 : Nat} (g : Store) (l : Loc)
    (hp : InPre t s log c0 g l) :
    ∃ g' l' m, m ≤ INPUT_MAX ∧
      frun bounds prog m g ⟨0, id, l⟩ = some (g', ⟨0 + (compileAt input 0 0).length, id, l'⟩) ∧
      InPost t s log c0 g' l' :=
  input_tr.flat 0 0 input_emb g l hp

/-- info: 'Devices.Tty.take_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms take_tr

/-- info: 'Devices.Tty.input_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms input_flat

end Devices.Tty
