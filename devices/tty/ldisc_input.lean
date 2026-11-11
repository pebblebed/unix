-- Copyright 2026 Pebblebed Management Company, LLC.
import devices.tty.ldisc
import devices.tty.ldisc_ring

/-!
# devices/tty/ldisc_input.lean

`tty_ldisc_input` is `Spec.input` (devices/tty/ldisc.lean): the proof,
on the statement (model/Seq.lean; HACKING.md, recipe 15).

`M t s log r g l` says where the function is between its phases:
memory holds settings `t`, state `s` and echo `log`, the locals hold
the settings (`Loaded`), the byte and the results so far (`Rs`). Each
branch of the discipline is one triple from `M` to `D`, the
post-state `Spec.disc` names: the loop-free ones (`sig_tr`,
`erase_tr`, `eof_tr`, `nl_tr`, `ord_tr`, `raw_tr`) by computing the
weakest precondition and closing each leaf with the branch's facts,
the kill character (`kill_tr`) by its loop's invariant `KI`: the
bytes dropped so far, last first, and what remains. `canon_tr` and
`disc_tr` choose the branch by cases on the specification's own
conditions; `input_tr` puts the phases in sequence and reads the
result as `InPost`. `disc_wf` and `input_wf` are the specification's
own: a well-formed state stays one, which is why no count wraps.

The theorem is of the function run alone. Its composition with the
terminal's lock is owed (PLAN.md, the proof backlog).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Devices.Tty
open Model Model.Seq

variable {id : Nat}

/-- The settings' locals hold the settings (devices/tty/ldisc.lean,
`loadTio`). -/
structure Loaded (t : Tio) (l : Loc) : Prop where
  igncr : t.igncr = (l "igncr" != 0)
  icrnl : t.icrnl = (l "icrnl" != 0)
  inlcr : t.inlcr = (l "inlcr" != 0)
  isig : t.isig = (l "isig" != 0)
  icanon : t.icanon = (l "icanon" != 0)
  echo : t.echo = (l "echo" != 0)
  echoe : t.echoe = (l "echoe" != 0)
  echok : t.echok = (l "echok" != 0)
  echonl : t.echonl = (l "echonl" != 0)
  noflsh : t.noflsh = (l "noflsh" != 0)
  echoctl : t.echoctl = (l "echoctl" != 0)
  echoke : t.echoke = (l "echoke" != 0)
  vintr : t.vintr = l "vintr"
  vquit : t.vquit = l "vquit"
  verase : t.verase = l "verase"
  vkill : t.vkill = l "vkill"
  veof : t.veof = l "veof"
  vsusp : t.vsusp = l "vsusp"
  veol : t.veol = l "veol"

/-- The locals `Loaded` reads. -/
def ldNames : List String :=
  ["igncr", "icrnl", "inlcr", "isig", "icanon", "echo", "echoe", "echok", "echonl", "noflsh",
   "echoctl", "echoke", "vintr", "vquit", "verase", "vkill", "veof", "vsusp", "veol"]

theorem Loaded.congr {t : Tio} {l l' : Loc} (h : Loaded t l) (hl : ∀ y ∈ ldNames, l' y = l y) :
    Loaded t l' := by
  simp only [ldNames, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := hl
  constructor
  · rw [h1]; exact h.igncr
  · rw [h2]; exact h.icrnl
  · rw [h3]; exact h.inlcr
  · rw [h4]; exact h.isig
  · rw [h5]; exact h.icanon
  · rw [h6]; exact h.echo
  · rw [h7]; exact h.echoe
  · rw [h8]; exact h.echok
  · rw [h9]; exact h.echonl
  · rw [h10]; exact h.noflsh
  · rw [h11]; exact h.echoctl
  · rw [h12]; exact h.echoke
  · rw [h13]; exact h.vintr
  · rw [h14]; exact h.vquit
  · rw [h15]; exact h.verase
  · rw [h16]; exact h.vkill
  · rw [h17]; exact h.veof
  · rw [h18]; exact h.vsusp
  · rw [h19]; exact h.veol

/-- The byte and the results so far, as the locals and the caller's
word hold them: `c`, `wake`, `eb`, `nlo` and `*sig`. -/
structure Rs where
  c : Nat
  w : Nat
  e : Nat
  n : Nat
  sg : Nat

/-- Between the phases of `input`: memory holds settings `t`, state
`s` and log `log`; the locals hold the settings, the byte and the
results so far. -/
structure M (t : Tio) (s : St) (log : List Nat) (r : Rs) (g : Store) (l : Loc) : Prop where
  tio : absTio g = t
  ring : ringOf (g "in") 4096 (g "head" 0) (g "len" 0) = s.ring
  edit : g "edit" 0 = s.edit
  lines : ringOf (g "ll") 256 (g "lh" 0) (g "nl" 0) = s.lines
  log : logOf g = log
  head : g "head" 0 < 4096
  lh : g "lh" 0 < 256
  ld : Loaded t l
  c : l "c" = r.c
  wake : l "wake" = r.w
  eb : l "eb" = r.e
  nlo : l "nlo" = r.n
  sig : g "sigout" 0 = r.sg

theorem absTio_set {g : Store} {name : String} {i x : Nat} (h1 : name ≠ "ifl") (h2 : name ≠ "lfl")
    (h3 : name ≠ "cc") : absTio (g.set name i x) = absTio g := by
  simp [absTio, Store.set_def, h1.symm, h2.symm, h3.symm]

theorem logOf_set {g : Store} {name : String} {i x : Nat} (h1 : name ≠ "on") (h2 : name ≠ "olog") :
    logOf (g.set name i x) = logOf g := by
  simp [logOf, Store.set_def, h1.symm, set_other h2.symm]

/-- An output's two ghost stores append its token to the log. -/
theorem logOf_emit {G : Store} {m x : Nat} (hm : G "on" 0 = m) :
    logOf ((G.set "olog" m x).set "on" 0 (m + 1)) = logOf G ++ [x] := by
  subst hm
  simp only [logOf, Store.set_def, set_other (show "olog" ≠ "on" by decide), set_same, and_self,
    ite_true]
  exact log_push (by simp) (fun i hi => by simp [hi])

/-- From one such state to another: what memory holds now, and the
locals that changed. -/
theorem M.to {t : Tio} {s s' : St} {log log' : List Nat} {r r' : Rs} {g g' : Store} {l l' : Loc}
    (hm : M t s log r g l) (htio : absTio g' = absTio g)
    (hring : ringOf (g' "in") 4096 (g' "head" 0) (g' "len" 0) = s'.ring)
    (hedit : g' "edit" 0 = s'.edit)
    (hlines : ringOf (g' "ll") 256 (g' "lh" 0) (g' "nl" 0) = s'.lines)
    (hlog : logOf g' = log') (hhead : g' "head" 0 < 4096) (hlh : g' "lh" 0 < 256)
    (hld : ∀ y ∈ ldNames, l' y = l y) (hc : l' "c" = r'.c) (hw : l' "wake" = r'.w)
    (he : l' "eb" = r'.e) (hn : l' "nlo" = r'.n) (hsg : g' "sigout" 0 = r'.sg) :
    M t s' log' r' g' l' :=
  ⟨htio.trans hm.tio, hring, hedit, hlines, hlog, hhead, hlh, hm.ld.congr hld, hc, hw, he, hn, hsg⟩

/-- Open a goal `M ..` of a state reached from `hm`'s into its parts
and close those that are computation. -/
macro "m_to " hm:ident : tactic =>
  `(tactic| (refine M.to $hm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (try simp [absTio_set, logOf_emit, logOf_set, set_other, set_same, Store.set_def, upd_apply, ldNames,
        ($hm).ring, ($hm).edit, ($hm).lines, ($hm).log, ($hm).head, ($hm).lh, ($hm).c, ($hm).wake,
        ($hm).eb, ($hm).nlo, ($hm).sig])))

/-- Run a loop-free statement by computation. -/
macro "wp_simp" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [wp, seqs, v, nz, z, cINPUT, cLINES, cERASE, cCARET, headR, lenR, editR, lhR, nlR,
      onR, sigR, readyR, inAt, llAt, bufAt, iflag, lflag, ccAt, Expr.eval, Cond.eval, Ref.eval,
      Ref.scalar, Ref.at, upd_apply, inB, bounds, $ls,*])

def b2n (b : Bool) : Nat := if b then 1 else 0
@[simp] theorem b2n_true : b2n true = 1 := rfl
@[simp] theorem b2n_false : b2n false = 0 := rfl
@[simp] theorem b2n_ne_zero (b : Bool) : (b2n b ≠ 0) ↔ b = true := by cases b <;> simp [b2n]
@[simp] theorem b2n_bne (b : Bool) : (b2n b != 0) = b := by cases b <;> simp [b2n]

/-- The discipline's post-state, from `Spec.disc`. -/
def D (t : Tio) (s : St) (log : List Nat) (c : Nat) (g : Store) (l : Loc) : Prop :=
  M t (Spec.disc t s c).1 (log ++ (Spec.disc t s c).2.1.out)
    ⟨c, b2n (Spec.disc t s c).2.1.wake, b2n (Spec.disc t s c).2.2.1, b2n (Spec.disc t s c).2.2.2,
     (Spec.disc t s c).2.1.sig⟩ g l

theorem ring_pushed {g : Store} {s : St} {c hd : Nat}
    (hring : ringOf (g "in") 4096 hd (g "len" 0) = s.ring) (hne : ¬ s.ring.length = 4096)
    (hr : s.ring.length ≤ 4096) :
    ringOf (fun i => if i = (hd + s.ring.length) % 4096 then c else g "in" i) 4096 hd
      (s.ring.length + 1) = s.ring ++ [c] := by
  have hlen : g "len" 0 = s.ring.length := by rw [← hring]; simp
  rw [hlen] at hring
  conv => rhs; rw [← hring]
  exact ringOf_push (by omega) (by simp) (fun i hi => by simp [hi])

theorem lines_pushed {g : Store} {s : St} {x lh : Nat}
    (hlines : ringOf (g "ll") 256 lh (g "nl" 0) = s.lines) (hne : ¬ s.lines.length = 256)
    (hr : s.lines.length ≤ 256) :
    ringOf (fun i => if i = (lh + s.lines.length) % 256 then x else g "ll" i) 256 lh
      (s.lines.length + 1) = s.lines ++ [x] := by
  have hlen : g "nl" 0 = s.lines.length := by rw [← hlines]; simp
  rw [hlen] at hlines
  conv => rhs; rw [← hlines]
  exact ringOf_push (by omega) (by simp) (fun i hi => by simp [hi])

theorem log_one {g : Store} {log : List Nat} {x : Nat} (hlog : logOf g = log) :
    (List.range (g "on" 0 + 1)).map (fun i => if i = g "on" 0 then x else g "olog" i)
      = log ++ [x] := by
  rw [← hlog]
  exact log_push (by simp) (fun i hi => by simp [hi])

/-- Split what `wp_simp` leaves into its leaves. -/
macro "wp_leaves" : tactic => `(tactic| repeat' (first | apply And.intro | intro _))

theorem disc_sig {t : Tio} {s : St} {c : Nat} (hs : Spec.isSig t c) :
    Spec.disc t s c = (if t.noflsh then s else ⟨[], 0, []⟩,
      ⟨false, if c = t.vintr then 2 else if c = t.vquit then 3 else 20, []⟩, t.echo, false) := by
  simp [Spec.disc, eq_true hs]

theorem disc_erase {t : Tio} {s : St} {c : Nat} (hns : ¬ Spec.isSig t c) (hcan : t.icanon = true)
    (he : c = t.verase ∧ c ≠ 0) :
    Spec.disc t s c =
      if s.edit = 0 then (s, ⟨false, 0, []⟩, false, false)
      else ({ s with ring := s.ring.dropLast, edit := s.edit - 1 },
            ⟨false, 0, if t.echo ∧ t.echoe then Spec.rub t (s.ring.getLastD 0) else []⟩,
            t.echo && !t.echoe, false) := by
  simp [Spec.disc, eq_false hns, hcan, eq_true he]

theorem disc_kill {t : Tio} {s : St} {c : Nat} (hns : ¬ Spec.isSig t c) (hcan : t.icanon = true)
    (he : ¬ (c = t.verase ∧ c ≠ 0)) (hk : c = t.vkill ∧ c ≠ 0) :
    Spec.disc t s c =
      ({ s with ring := s.ring.take (s.ring.length - s.edit), edit := 0 },
       ⟨false, 0, if t.echo ∧ t.echoke then (Spec.editRev s).flatMap (Spec.rub t) else []⟩,
       t.echo && !t.echoke, t.echo && !t.echoke && t.echok) := by
  simp [Spec.disc, eq_false hns, hcan, eq_false he, eq_true hk]

theorem disc_eof {t : Tio} {s : St} {c : Nat} (hns : ¬ Spec.isSig t c) (hcan : t.icanon = true)
    (he : ¬ (c = t.verase ∧ c ≠ 0)) (hk : ¬ (c = t.vkill ∧ c ≠ 0)) (hf : c = t.veof ∧ c ≠ 0) :
    Spec.disc t s c = ((Spec.complete s).1, ⟨(Spec.complete s).2, 0, []⟩, false, false) := by
  simp [Spec.disc, eq_false hns, hcan, eq_false he, eq_false hk, eq_true hf]

theorem raw_tr {t : Tio} {s : St} {log : List Nat} {c : Nat} (hr : s.ring.length ≤ 4096)
    (hns : ¬ Spec.isSig t c) (hraw : t.icanon = false) :
    Tr bounds id rawBody.size (M t s log ⟨c, 0, 0, 0, 0⟩) rawBody (D t s log c) := by
  apply Tr.wp
  intro g l hm
  have hlen : g "len" 0 = s.ring.length := by rw [← hm.ring]; simp
  have hecho := hm.ld.echo
  wp_simp [rawBody, push, hlen]
  wp_leaves
  all_goals first
    | omega
    | (simp [D, Spec.disc, hns, hraw, Spec.push, hecho, *]
       m_to hm
       all_goals first
         | exact ring_pushed hm.ring ‹_› hr
         | (simp [b2n, *]; done))

theorem ord_tr {t : Tio} {s : St} {log : List Nat} {c : Nat} (hr : s.ring.length ≤ 4096)
    (hns : ¬ Spec.isSig t c) (hcan : t.icanon = true) (he : ¬ (c = t.verase ∧ c ≠ 0))
    (hk : ¬ (c = t.vkill ∧ c ≠ 0)) (hf : ¬ (c = t.veof ∧ c ≠ 0))
    (hnl : ¬ (c = 10 ∨ (c = t.veol ∧ c ≠ 0))) :
    Tr bounds id ordBody.size (M t s log ⟨c, 0, 0, 0, 0⟩) ordBody (D t s log c) := by
  apply Tr.wp
  intro g l hm
  have hlen : g "len" 0 = s.ring.length := by rw [← hm.ring]; simp
  have hecho := hm.ld.echo
  wp_simp [ordBody, push, hlen]
  wp_leaves
  all_goals first
    | omega
    | (simp [D, Spec.disc, hns, hcan, he, hk, hf, hnl, Spec.push, hecho, *]
       m_to hm
       all_goals first
         | exact ring_pushed hm.ring ‹_› hr
         | (simp [b2n, *]; done))

theorem nl_tr {t : Tio} {s : St} {log : List Nat} {c : Nat} (hr : s.ring.length ≤ 4096)
    (hl : s.lines.length ≤ 256)
    (hns : ¬ Spec.isSig t c) (hcan : t.icanon = true) (he : ¬ (c = t.verase ∧ c ≠ 0))
    (hk : ¬ (c = t.vkill ∧ c ≠ 0)) (hf : ¬ (c = t.veof ∧ c ≠ 0))
    (hnl : c = 10 ∨ (c = t.veol ∧ c ≠ 0)) :
    Tr bounds id nlBody.size (M t s log ⟨c, 0, 0, 0, 0⟩) nlBody (D t s log c) := by
  apply Tr.wp
  intro g l hm
  have hlen : g "len" 0 = s.ring.length := by rw [← hm.ring]; simp
  have hnn : g "nl" 0 = s.lines.length := by rw [← hm.lines]; simp
  have hecho := hm.ld.echo
  have hechonl := hm.ld.echonl
  wp_simp [nlBody, push, emit, complete, hlen, hnn]
  wp_leaves
  all_goals first
    | omega
    | (simp [D, Spec.disc, hns, hcan, he, hk, hf, hnl, Spec.push, Spec.complete, hecho, hechonl, *]
       m_to hm
       all_goals first
         | exact ring_pushed hm.ring ‹_› hr
         | exact lines_pushed hm.lines ‹_› hl
         | (simp [b2n, *]; done))

theorem eof_tr {t : Tio} {s : St} {log : List Nat} {c : Nat} (hl : s.lines.length ≤ 256)
    (hns : ¬ Spec.isSig t c) (hcan : t.icanon = true) (he : ¬ (c = t.verase ∧ c ≠ 0))
    (hk : ¬ (c = t.vkill ∧ c ≠ 0)) (hf : c = t.veof ∧ c ≠ 0) :
    Tr bounds id complete.size (M t s log ⟨c, 0, 0, 0, 0⟩) complete (D t s log c) := by
  apply Tr.wp
  intro g l hm
  have hnn : g "nl" 0 = s.lines.length := by rw [← hm.lines]; simp
  wp_simp [complete, hnn]
  wp_leaves
  all_goals first
    | omega
    | (rw [D, disc_eof hns hcan he hk hf]
       simp [Spec.complete, *]
       m_to hm
       all_goals first
         | exact lines_pushed hm.lines ‹_› hl
         | (simp [b2n, *]; done)
         | omega)

theorem sig_tr {t : Tio} {s : St} {log : List Nat} {c : Nat} (hs : Spec.isSig t c) :
    Tr bounds id sigBody.size (M t s log ⟨c, 0, 0, 0, 0⟩) sigBody (D t s log c) := by
  apply Tr.wp
  intro g l hm
  have hc : l "c" = c := hm.c
  have h1 := hm.ld.vintr
  have h2 := hm.ld.vquit
  have h3 := hm.ld.echo
  have h4 := hm.ld.noflsh
  wp_simp [sigBody, flushBody, hc]
  wp_leaves
  all_goals first
    | omega
    | (rw [D, disc_sig hs]
       simp [h1, h2, h3, h4, *]
       m_to hm
       all_goals first
         | (simp [b2n, *]; done)
         | omega)

theorem ring_dropped {g : Store} {s : St} {hd : Nat}
    (hring : ringOf (g "in") 4096 hd (g "len" 0) = s.ring) :
    ringOf (g "in") 4096 hd (s.ring.length - 1) = s.ring.dropLast := by
  have hlen : g "len" 0 = s.ring.length := by rw [← hring]; simp
  rw [hlen] at hring
  have := ringOf_dropLast (f := g "in") (N := 4096) (h := hd) (n := s.ring.length)
  rw [hring] at this
  exact this.symm

theorem ring_last {g : Store} {s : St} {hd : Nat}
    (hring : ringOf (g "in") 4096 hd (g "len" 0) = s.ring) (hpos : 0 < s.ring.length) :
    s.ring.getLastD 0 = g "in" ((hd + s.ring.length - 1) % 4096) := by
  have hlen : g "len" 0 = s.ring.length := by rw [← hring]; simp
  rw [hlen] at hring
  have := ringOf_getLastD (f := g "in") (N := 4096) (h := hd) (d := 0) hpos
  rw [hring] at this
  exact this

theorem erase_tr {t : Tio} {s : St} {log : List Nat} {c : Nat} (hed : s.edit ≤ s.ring.length)
    (hns : ¬ Spec.isSig t c) (hcan : t.icanon = true) (he : c = t.verase ∧ c ≠ 0) :
    Tr bounds id eraseBody.size (M t s log ⟨c, 0, 0, 0, 0⟩) eraseBody (D t s log c) := by
  apply Tr.wp
  intro g l hm
  have hlen : g "len" 0 = s.ring.length := by rw [← hm.ring]; simp
  have hedit : g "edit" 0 = s.edit := hm.edit
  have h1 := hm.ld.echo
  have h2 := hm.ld.echoe
  have h3 := hm.ld.echoctl
  have hlast : ¬ s.edit = 0 →
      s.ring.getLast?.getD 0 = g "in" ((g "head" 0 + s.ring.length - 1) % 4096) :=
    fun h => by rw [← List.getLastD_eq_getLast?]; exact ring_last hm.ring (by omega)
  wp_simp [eraseBody, dropTail, rubOut, emit, hlen, hedit]
  wp_leaves
  all_goals first
    | omega
    | (rw [D, disc_erase hns hcan he]
       simp [Spec.rub, h1, h2, h3, *]
       m_to hm
       all_goals first
         | exact ring_dropped hm.ring
         | (simp [b2n, *]; done)
         | omega)

/-! ## The kill character: the one loop -/

theorem dropLast_concat_last {l : List Nat} (h : l ≠ []) : l.dropLast ++ [l.getLastD 0] = l := by
  induction l with
  | nil => exact absurd rfl h
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' => simpa using ih (by simp)

/-- The kill loop's invariant: the bytes dropped so far are `dr`, last
first, `R` remains, and `ed` of `R` are still the edited line. -/
def KI (t : Tio) (s : St) (log : List Nat) (c : Nat) (g : Store) (l : Loc) : Prop :=
  ∃ (R dr : List Nat), s.ring = R ++ dr.reverse ∧ dr.length + l "ed" = s.edit ∧ l "ed" ≤ R.length ∧
    M t ⟨R, l "ed", s.lines⟩
      (log ++ if t.echo = true ∧ t.echoke = true then dr.flatMap (Spec.rub t) else [])
      ⟨c, 0, 0, 0, 0⟩ g l

theorem kill_step {t : Tio} {s : St} {log : List Nat} {c : Nat} (vv : Nat) :
    Tr bounds id killStep.size
      (fun g l => KI t s log c g l ∧ (nz "ed").eval ⟨0, id, l⟩ = true ∧ l "ed" = vv) killStep
      (fun g l => KI t s log c g l ∧ l "ed" < vv) := by
  apply Tr.wp
  intro g l ⟨⟨R, dr, hs, hdl, hle, hm⟩, hc, hv⟩
  simp [nz, Cond.eval, Expr.eval] at hc
  have hlen : g "len" 0 = R.length := by simpa using congrArg List.length hm.ring
  have hedit : g "edit" 0 = l "ed" := hm.edit
  have h1 := hm.ld.echo
  have h2 := hm.ld.echoke
  have h3 := hm.ld.echoctl
  have hR : R ≠ [] := by intro h; subst h; simp at hle; omega
  have hlast : R.getLast?.getD 0 = g "in" ((g "head" 0 + R.length - 1) % 4096) := by
    rw [← List.getLastD_eq_getLast?]
    exact ring_last (s := ⟨R, l "ed", s.lines⟩) hm.ring (by cases R <;> simp_all)
  have hsplit : s.ring = R.dropLast ++ (dr ++ [R.getLastD 0]).reverse := by
    rw [List.reverse_append, ← List.append_assoc]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append]
    rw [dropLast_concat_last hR]; exact hs
  have hRl : 0 < R.length := by cases R <;> simp_all
  wp_simp [killStep, dropTail, rubOut, emit, hlen, hedit]
  wp_leaves
  all_goals first
    | omega
    | (refine ⟨R.dropLast, dr ++ [R.getLastD 0], hsplit, by simp; omega, by simp; omega, ?_⟩
       simp [List.flatMap_append, Spec.rub, h1, h2, h3, hlast, *]
       m_to hm
       all_goals first
         | exact ring_dropped (s := ⟨R, l "ed", s.lines⟩) hm.ring
         | assumption
         | (simp [b2n, *]; done)
         | omega
         | (simp [b2n, *]; assumption)
         | (by_cases hx : l "echo" = 0 <;> by_cases hy : l "echoke" = 0 <;> simp_all; done))

/-- A bound on the instructions of any one loop-free branch. -/
def LEAF : Nat := 64
/-- A bound on the kill character's: a pass for each byte of a full
ring. -/
def KILL : Nat := (killStep.size + 2) * 4096 + 40

theorem kill_tr {t : Tio} {s : St} {log : List Nat} {c : Nat} (hed : s.edit ≤ s.ring.length)
    (hr : s.ring.length ≤ 4096)
    (hns : ¬ Spec.isSig t c) (hcan : t.icanon = true) (he : ¬ (c = t.verase ∧ c ≠ 0))
    (hk : c = t.vkill ∧ c ≠ 0) :
    Tr bounds id KILL (M t s log ⟨c, 0, 0, 0, 0⟩) killBody (D t s log c) := by
  refine (Tr.seq (R := fun g l => KI t s log c g l ∧ l "ed" ≤ 4096) (Tr.wp ?_)
    (Tr.seq (Tr.«while» (V := fun _ l => l "ed") (I := KI t s log c) (fun vv => kill_step vv) 4096)
      (Tr.wp ?_))).mono (by decide)
  · intro g l hm
    wp_simp []
    refine ⟨⟨s.ring, [], by simp, by simp [hm.edit], by simp [hm.edit]; omega, ?_⟩, by rw [hm.edit]; omega⟩
    simp
    m_to hm
  · intro g l ⟨⟨R, dr, hs, hdl, hle, hm⟩, hc⟩
    simp [nz, Cond.eval, Expr.eval] at hc
    have hRl : R.length = s.ring.length - s.edit := by
      have := congrArg List.length hs
      simp at this; omega
    have hR : s.ring.take (s.ring.length - s.edit) = R := by
      rw [← hRl, hs]; exact List.take_left' rfl
    have hdr : Spec.editRev s = dr := by
      unfold Spec.editRev
      rw [← hRl, hs, List.drop_left' rfl, List.reverse_reverse]
    have h1 := hm.ld.echo
    have h2 := hm.ld.echoke
    have h3 := hm.ld.echok
    have hedit : g "edit" 0 = l "ed" := hm.edit
    wp_simp [killTail]
    wp_leaves
    all_goals
      (rw [D, disc_kill hns hcan he hk, hR, hdr]
       simp [h1, h2, h3, *]
       m_to hm
       all_goals first
         | assumption
         | omega
         | (simp [b2n, *]; done)
         | (rename_i a
            by_cases hx : l "echo" = 0 <;>
              first | (simp [b2n, hx]; done) | (simp [b2n, hx, a hx]; done)))

/-! ## The discipline, by its branches -/

theorem isNl_tr {t : Tio} {s : St} {log : List Nat} {c : Nat} :
    Tr bounds id isNl.size (M t s log ⟨c, 0, 0, 0, 0⟩) isNl
      (fun g l => M t s log ⟨c, 0, 0, 0, 0⟩ g l ∧
        (l "isnl" ≠ 0 ↔ (c = 10 ∨ (c = t.veol ∧ c ≠ 0)))) := by
  apply Tr.wp
  intro g l hm
  have hc : l "c" = c := hm.c
  have h1 := hm.ld.veol
  wp_simp [isNl, hc]
  wp_leaves
  all_goals first
    | omega
    | (m_to hm; done)
    | (simp [h1, *]; done)
    | (simp [h1, *]; omega)

theorem canon_tr {t : Tio} {s : St} {log : List Nat} {c : Nat} (hwf : WF t s)
    (hns : ¬ Spec.isSig t c) (hcan : t.icanon = true) :
    Tr bounds id (KILL + 8) (M t s log ⟨c, 0, 0, 0, 0⟩) canonBody (D t s log c) := by
  by_cases he : c = t.verase ∧ c ≠ 0
  · exact (Tr.ite_true
      (fun g l hm => by simpa [Cond.eval, Expr.eval, v, hm.c, ← hm.ld.verase] using he)
      (erase_tr hwf.edit hns hcan he)).mono (by decide)
  refine (Tr.ite_false (N := KILL + 6)
    (fun g l hm => by simpa [Cond.eval, Expr.eval, v, hm.c, ← hm.ld.verase] using he) ?_).mono
    (by decide)
  by_cases hk : c = t.vkill ∧ c ≠ 0
  · exact (Tr.ite_true
      (fun g l hm => by simpa [Cond.eval, Expr.eval, v, hm.c, ← hm.ld.vkill] using hk)
      (kill_tr hwf.edit hwf.ring hns hcan he hk)).mono (by decide)
  refine (Tr.ite_false (N := KILL + 4)
    (fun g l hm => by simpa [Cond.eval, Expr.eval, v, hm.c, ← hm.ld.vkill] using hk) ?_).mono
    (by decide)
  by_cases hf : c = t.veof ∧ c ≠ 0
  · exact (Tr.ite_true
      (fun g l hm => by simpa [Cond.eval, Expr.eval, v, hm.c, ← hm.ld.veof] using hf)
      (eof_tr hwf.lines hns hcan he hk hf)).mono (by decide)
  refine (Tr.ite_false (N := KILL + 2)
    (fun g l hm => by simpa [Cond.eval, Expr.eval, v, hm.c, ← hm.ld.veof] using hf) ?_).mono
    (by decide)
  refine (Tr.seq isNl_tr ?_).mono (N := isNl.size + (LEAF + 2)) (by decide)
  by_cases hnl : c = 10 ∨ (c = t.veol ∧ c ≠ 0)
  · exact Tr.ite_true
      (fun g l h => by simpa [Cond.eval, Expr.eval, nz] using h.2.2 hnl)
      (((nl_tr hwf.ring hwf.lines hns hcan he hk hf hnl).pre (fun g l h => h.1)).mono (by decide))
  · exact Tr.ite_false
      (fun g l h => by simpa [Cond.eval, Expr.eval, nz] using mt h.2.1 hnl)
      (((ord_tr hwf.ring hns hcan he hk hf hnl).pre (fun g l h => h.1)).mono (by decide))

theorem disc_tr {t : Tio} {s : St} {log : List Nat} {c : Nat} (hwf : WF t s) :
    Tr bounds id (KILL + 12) (M t s log ⟨c, 0, 0, 0, 0⟩) discBody (D t s log c) := by
  by_cases hs : Spec.isSig t c
  · exact (Tr.ite_true
      (fun g l hm => by
        simpa [Cond.eval, Expr.eval, v, nz, hm.c, Spec.isSig, hm.ld.isig, hm.ld.vintr, hm.ld.vquit,
          hm.ld.vsusp] using hs)
      (sig_tr hs)).mono (by decide)
  refine (Tr.ite_false (N := KILL + 10)
    (fun g l hm => by
      simpa [Cond.eval, Expr.eval, v, nz, hm.c, Spec.isSig, hm.ld.isig, hm.ld.vintr, hm.ld.vquit,
        hm.ld.vsusp] using hs) ?_).mono (by decide)
  by_cases hcan : t.icanon = true
  · exact Tr.ite_true
      (fun g l hm => by simpa [Cond.eval, Expr.eval, v, nz, hm.ld.icanon] using hcan)
      (canon_tr hwf hs hcan)
  · exact Tr.ite_false
      (fun g l hm => by simpa [Cond.eval, Expr.eval, v, nz, hm.ld.icanon] using hcan)
      ((raw_tr hwf.ring hs (by simpa using hcan)).mono (by decide))

/-! ## Entry and exit -/

theorem M.absSt {t : Tio} {s : St} {log : List Nat} {r : Rs} {g : Store} {l : Loc}
    (hm : M t s log r g l) : absSt g = s := by
  show St.mk _ _ _ = _
  rw [hm.ring, hm.edit, hm.lines]

/-- What `input` is entered with: memory holding a well-formed state,
and the byte. -/
def InPre (t : Tio) (s : St) (log : List Nat) (c0 : Nat) (g : Store) (l : Loc) : Prop :=
  Good g ∧ absTio g = t ∧ absSt g = s ∧ logOf g = log ∧ l "c" = c0

theorem loadTio_tr {t : Tio} {s : St} {log : List Nat} {c0 : Nat} :
    Tr bounds id loadTio.size (InPre t s log c0) loadTio
      (fun g l => ∃ r : Rs, r.c = c0 ∧ M t s log r g l) := by
  apply Tr.wp
  intro g l ⟨hg, ht, hs, hlog, hc⟩
  subst ht hs hlog
  wp_simp [loadTio]
  refine ⟨⟨c0, l "wake", l "eb", l "nlo", g "sigout" 0⟩, rfl,
    rfl, rfl, rfl, rfl, rfl, hg.head, hg.lh, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · constructor <;> simp [absTio, upd_apply]
  all_goals simp [upd_apply, hc]

theorem mapCr_tr {t : Tio} {s : St} {log : List Nat} {c0 : Nat} :
    Tr bounds id mapCr.size (fun g l => ∃ r : Rs, r.c = c0 ∧ M t s log r g l) mapCr
      (fun g l => match Spec.mapc t c0 with
        | none => M t s log ⟨c0, 0, 0, 0, 0⟩ g l ∧ l "go" = 0
        | some c => M t s log ⟨c, 0, 0, 0, 0⟩ g l ∧ l "go" ≠ 0) := by
  apply Tr.wp
  intro g l ⟨r, hr, hm⟩
  have hc : l "c" = c0 := by rw [hm.c, hr]
  have h1 := hm.ld.igncr
  have h2 := hm.ld.icrnl
  have h3 := hm.ld.inlcr
  wp_simp [mapCr, hc]
  wp_leaves
  all_goals first
    | (rename_i a
       have hneg : ¬ (c0 = 10 ∧ ¬ l "inlcr" = 0) := fun ⟨x, y⟩ => y (a x)
       simp [Spec.mapc, h1, h2, h3, hneg, *]
       m_to hm
       all_goals first
         | omega
         | (simp [*]; done))
    | (simp [Spec.mapc, h1, h2, h3, *]
       m_to hm
       all_goals first
         | omega
         | (simp [*]; done))

theorem echoTail_tr {t : Tio} {s : St} {log : List Nat} {r : Rs} :
    Tr bounds id echoTail.size (M t s log r) echoTail
      (M t s (log ++ (if r.e ≠ 0 then [Spec.echoTok t r.c] else [])
                  ++ (if r.n ≠ 0 then [10] else [])) r) := by
  apply Tr.wp
  intro g l hm
  have hc : l "c" = r.c := hm.c
  have he : l "eb" = r.e := hm.eb
  have hn : l "nlo" = r.n := hm.nlo
  have h1 := hm.ld.echoctl
  wp_simp [echoTail, emit, hc, he, hn]
  wp_leaves
  all_goals
    (m_to hm
     all_goals first
       | omega
       | (simp [Spec.echoTok, h1, *]; done)
       | (simp [Spec.echoTok, h1, *]; omega))

/-! ## The state stays well formed -/

theorem wf_pushed {t : Tio} {s : St} {c : Nat} (hwf : WF t s) (hne : ¬ s.ring.length = 4096) :
    WF t { ring := s.ring ++ [c], edit := s.edit + 1, lines := s.lines } := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hwf
  constructor <;> simp
  · omega
  · exact h2
  · omega
  · intro hc; have := h4 hc; omega
  · exact h5

theorem complete_wf {t : Tio} {s : St} (hwf : WF t s) (hcan : t.icanon = true) :
    WF t (Spec.complete s).1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hwf
  unfold Spec.complete
  split
  · exact ⟨h1, h2, h3, h4, h5⟩
  · constructor <;> simp [hcan]
    · exact h1
    · omega
    · have := h4 hcan; omega

theorem disc_wf {t : Tio} {s : St} {c : Nat} (hwf : WF t s) : WF t (Spec.disc t s c).1 := by
  have ⟨h1, h2, h3, h4, h5⟩ := hwf
  by_cases hs : Spec.isSig t c
  · rw [disc_sig hs]
    by_cases hn : t.noflsh = true
    · simpa [hn] using hwf
    · simp only [hn]
      constructor <;> simp
  by_cases hcan : t.icanon = true
  · have h4' := h4 hcan
    by_cases he : c = t.verase ∧ c ≠ 0
    · rw [disc_erase hs hcan he]
      by_cases h0 : s.edit = 0
      · simpa [h0] using hwf
      · simp only [h0, ite_false]
        constructor <;> simp [hcan] <;> omega
    by_cases hk : c = t.vkill ∧ c ≠ 0
    · rw [disc_kill hs hcan he hk]
      constructor <;> simp [hcan] <;> omega
    by_cases hf : c = t.veof ∧ c ≠ 0
    · rw [disc_eof hs hcan he hk hf]
      exact complete_wf hwf hcan
    by_cases hfull : s.ring.length = 4096
    · by_cases hnl : c = 10 ∨ (c = t.veol ∧ c ≠ 0) <;>
        simpa [Spec.disc, eq_false hs, hcan, eq_false he, eq_false hk, eq_false hf, hnl, Spec.push,
          hfull] using hwf
    · by_cases hnl : c = 10 ∨ (c = t.veol ∧ c ≠ 0)
      · have := complete_wf (wf_pushed (c := c) hwf hfull) hcan
        simpa [Spec.disc, eq_false hs, hcan, eq_false he, eq_false hk, eq_false hf, hnl, Spec.push,
          hfull] using this
      · have := wf_pushed (c := c) hwf hfull
        simpa [Spec.disc, eq_false hs, hcan, eq_false he, eq_false hk, eq_false hf, hnl, Spec.push,
          hfull] using this
  · have hraw : t.icanon = false := by simpa using hcan
    by_cases hfull : s.ring.length = 4096
    · simpa [Spec.disc, eq_false hs, hraw, Spec.push, hfull] using hwf
    · simp only [Spec.disc, eq_false hs, hraw, Spec.push, hfull, ite_false, Bool.false_eq_true]
      constructor <;> simp [hraw]
      · omega
      · exact h2
      · omega
      · exact h5 hraw

theorem input_wf {t : Tio} {s : St} {c : Nat} (hwf : WF t s) : WF t (Spec.input t s c).1 := by
  unfold Spec.input
  split
  · exact hwf
  · exact disc_wf hwf

/-! ## The theorem -/

/-- A bound on `tty_ldisc_input`'s instructions: the kill character
on a full ring. TTY_INPUT_MAX. -/
def INPUT_MAX : Nat := KILL + 96

/-- What `input` ends with: memory holding the specification's state
and echo, well formed, and the two results the specification's. -/
def InPost (t : Tio) (s : St) (log : List Nat) (c0 : Nat) (g : Store) (l : Loc) : Prop :=
  Good g ∧ absTio g = t ∧ absSt g = (Spec.input t s c0).1 ∧
    logOf g = log ++ (Spec.input t s c0).2.out ∧
    (l "wake" != 0) = (Spec.input t s c0).2.wake ∧ g "sigout" 0 = (Spec.input t s c0).2.sig

/-- `tty_ldisc_input`, run alone from a well-formed state, is
`Spec.input`: in at most INPUT_MAX instructions and with every index
inside its array, it ends with memory holding the specification's
state, the echo the specification's tokens after those already
there, and the wake and the signal the specification's. -/
theorem input_tr {t : Tio} {s : St} {log : List Nat} {c0 : Nat} :
    Tr bounds id INPUT_MAX (InPre t s log c0) input (InPost t s log c0) := by
  by_cases hwf : WF t s
  case neg =>
    intro g l ⟨hg, ht, hs, _⟩
    subst ht hs
    exact absurd hg.wf hwf
  cases hmap : Spec.mapc t c0 with
  | none =>
    have hin : Spec.input t s c0 = (s, ⟨false, 0, []⟩) := by simp [Spec.input, hmap]
    refine ((Tr.seq loadTio_tr (Tr.seq mapCr_tr (Tr.seq
      (Tr.ite_false (N := 0) (Q := M t s log ⟨c0, 0, 0, 0, 0⟩)
        (fun g l h => by simp only [hmap] at h; simp [Cond.eval, Expr.eval, nz, h.2])
        (Tr.skip.post (fun g l h => by simp only [hmap] at h; exact h.1)))
      echoTail_tr))).mono (by decide)).post ?_
    intro g l hm
    simp only [InPost, hin]
    refine ⟨⟨hm.head, hm.lh, by rw [hm.tio, hm.absSt]; exact hwf⟩, hm.tio, hm.absSt,
      by simpa using hm.log, by simp [hm.wake], by simp [hm.sig]⟩
  | some c =>
    have hin : Spec.input t s c0 = ((Spec.disc t s c).1,
        { (Spec.disc t s c).2.1 with
          out := (Spec.disc t s c).2.1.out ++ (if (Spec.disc t s c).2.2.1 then [Spec.echoTok t c] else [])
                  ++ (if (Spec.disc t s c).2.2.2 then [10] else []) }) := by
      simp [Spec.input, hmap]
    refine ((Tr.seq loadTio_tr (Tr.seq mapCr_tr (Tr.seq
      (Tr.ite_true
        (fun g l h => by simp only [hmap] at h; simpa [Cond.eval, Expr.eval, nz] using h.2)
        (((disc_tr hwf).pre (fun g l h => by simp only [hmap] at h; exact h.1)).post
          (fun g l (h : D t s log c g l) => h)))
      (echoTail_tr (t := t) (s := (Spec.disc t s c).1)
        (log := log ++ (Spec.disc t s c).2.1.out)
        (r := ⟨c, b2n (Spec.disc t s c).2.1.wake, b2n (Spec.disc t s c).2.2.1,
               b2n (Spec.disc t s c).2.2.2, (Spec.disc t s c).2.1.sig⟩))))).mono (by decide)).post ?_
    intro g l hm
    simp only [InPost, hin]
    refine ⟨⟨hm.head, hm.lh, by rw [hm.tio, hm.absSt]; exact disc_wf hwf⟩, hm.tio, hm.absSt,
      by simpa [List.append_assoc] using hm.log, by simp [hm.wake], by simp [hm.sig]⟩

/-- info: 'Devices.Tty.input_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms input_tr

end Devices.Tty
