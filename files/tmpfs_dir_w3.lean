-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_dir_inv

/-!
# files/tmpfs_dir_w3.lean

The step theorem of files/tmpfs_dir.lean's program, instructions 200
to 299: `Inv` (files/tmpfs_dir_inv.lean) is kept by each of them, of
any CPU. Written by files/tmpfs_dir_mkstep.py: a case an instruction,
by the macro of the instruction's kind, and by hand (the script's
CUSTOM, files/tmpfs_dir_custom.py) where a word of a directory, of a
record, of a link count, of a state or of a parent word is written or
a fact of a list is first had. files/tmpfs_dir_step.lean joins the
windows.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.TmpfsDir
open Model

variable {n : Nat}


set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_200 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 200 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 220) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 200 .. 220 with hp
  · omega
  · mloc hp      -- 200
  · mbr hp      -- 201
  · mloc hp      -- 202
  · mloc hp      -- 203
  · mbr hp      -- 204
  · mloc hp      -- 205
  · mbr hp      -- 206
  · step_simp hp prog_eq
    obtain ⟨L, hT, hC⟩ := h.lst
    have hS := (hC k).rmC (by omega)
    have hY := (h.cpu k).rmY (by omega)
    have hX := (h.cpu k).rmX (by omega)
    have hV := (h.cpu k).rmV hp
    obtain ⟨L', hT', hcL, hfree, hsub, hcm, hoth, _⟩ := hT.unlink hS.1 hS.2 hY "dhead" ((s.cpu k).l "d") (Or.inl ⟨hV, rfl, rfl⟩)
    have hst := (hT.lok _).st _ hcm
    have hrg := (hT.lok _).rng _ hcm
    have hlv := (hT.lok _).live _ hcm
    rw [hX]
    refine Inv.dirw h k _ "dhead" _ _ (by simp) rfl (by simp [heldP, hp]) (fun e => absurd e (by decide)) ?_ ?_ ?_
      (fun c hck _ h2 e => (hC c).hasL h2 _ (by rw [← e]; simpa [has, hasE, hasC] using hcm))
      ⟨L', hT', CurOK.atU (by simp) hcL hfree, fun c hck hne d hm => (hC c).hasL hne d (hsub _ _ hm)⟩
    · (ecl hp) <;> (first
        | (refine ⟨c_rmOk.1, fun hw => ⟨(c_rmOk.2 hw).1, ?_⟩⟩
           have hne : (s.cpu k).l "vx" ≠ (s.cpu k).l "d" := fun e => by
             have hz := (c_rmOk.2 hw).2
             rw [e] at hz
             have hnil := (hT.lok _).empty hz
             rw [hnil] at hcm; exact absurd hcm List.not_mem_nil
           simp [hne, (c_rmOk.2 hw).2])
        | skip)
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hvq hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hcore hp      -- 207
  · mloc hp      -- 208
  · step_simp hp prog_eq
    obtain ⟨L, hT, hC⟩ := h.lst
    have hS := (hC k).rmC (by omega)
    have hY := (h.cpu k).rmY (by omega)
    have hX := (h.cpu k).rmX (by omega)
    have hV := (h.cpu k).rmW hp
    obtain ⟨L', hT', hcL, hfree, hsub, hcm, hoth, _⟩ := hT.unlink hS.1 hS.2 hY "enext" ((s.cpu k).l "prev") (Or.inr ⟨hV, rfl, rfl⟩)
    have hst := (hT.lok _).st _ hcm
    have hrg := (hT.lok _).rng _ hcm
    have hlv := (hT.lok _).live _ hcm
    rw [hX]
    refine Inv.dirw h k _ "enext" _ _ (by simp) rfl (by simp [heldP, hp]) (fun e => absurd e (by decide)) ?_ ?_ ?_
      (fun c hck _ h2 e => (hC c).hasL h2 _ (by rw [← e]; simpa [has, hasE, hasC] using hcm))
      ⟨L', hT', CurOK.atU (by simp) hcL hfree, fun c hck hne d hm => (hC c).hasL hne d (hsub _ _ hm)⟩
    · (ecl hp) <;> (first
        | (refine ⟨c_rmOk.1, fun hw => ⟨(c_rmOk.2 hw).1, ?_⟩⟩
           have hne : (s.cpu k).l "vx" ≠ (s.cpu k).l "d" := fun e => by
             have hz := (c_rmOk.2 hw).2
             rw [e] at hz
             have hnil := (hT.lok _).empty hz
             rw [hnil] at hcm; exact absurd hcm List.not_mem_nil
           simp [hne, (c_rmOk.2 hw).2])
        | skip)
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hvq hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hcore hp      -- 209
  · step_simp hp prog_eq
    obtain ⟨L, hT, hC⟩ := h.lst
    have hhas : has (s.cpu k) = (s.cpu k).l "cur" := by simp [has, hasE, hasC, hp]
    have hcn := (h.cpu k).cnz (by omega)
    have hc3 := ((h.cpu k).hasS (by rw [hhas]; exact hcn)).2
    rw [hhas] at hc3
    have hn0 := (h.cpu k).rm0 (by omega)
    have hr3 := h.rng ((s.cpu k).l "cur")
    have hvx := (h.cpu k).rmVx (by omega)
    have hok := (h.cpu k).rmOk (by omega)
    rw [hvx] at hok
    have heL : ∀ d, (s.cpu k).l "cur" ∉ L d := by rw [← hhas]; exact (hC k).hasL (by rw [hhas]; exact hcn)
    obtain ⟨hT', hfr⟩ := hT.off "enode" ((s.cpu k).l "cur") 0 (fun _ => heL) (by decide) (by decide)
    refine Inv.dirw h k _ "enode" _ _ (by simp) rfl (by simp [heldP, hp])
      (fun _ => ⟨hhas.symm, by rw [hhas]; exact hcn, by omega⟩)
      ?_ ?_ ?_ (h.ox_mono k _ (by ehas hp)) ⟨L, hT', ?_, fun c _ => (hC c).hasL⟩
    · (ecl hp) <;> (first | exact hok.2 (by assumption) | exact hok.1 (by assumption) | skip)
    · intro x hx
      have cs := countBelow_set s.g "enode" x ((s.cpu k).l "cur") 0 4 (by omega)
      have hx0 : ¬ 0 = x := by omega
      by_cases hX : s.g "enode" ((s.cpu k).l "cur") = x <;>
        simp only [hX, hx0, ite_true, ite_false, Nat.add_zero] at cs <;> hvq hp
    · intro x hx
      have cs := countBelow_set s.g "enode" x ((s.cpu k).l "cur") 0 4 (by omega)
      have hx0 : ¬ 0 = x := by omega
      by_cases hX : s.g "enode" ((s.cpu k).l "cur") = x <;>
        simp only [hX, hx0, ite_true, ite_false, Nat.add_zero] at cs <;> hcore hp
    · have hCk := hfr _ (hC k)
      ecurg hp      -- 210
  · mloc hp      -- 211
  · step_simp hp prog_eq
    obtain ⟨L, hT, hC⟩ := h.lst
    obtain ⟨hT', hfr⟩ := hT.off "nlink" ((s.cpu k).l "nd") ((s.cpu k).l "c" - 1) (fun hw => absurd hw (by decide)) (by decide) (by decide)
    refine Inv.dirw h k _ "nlink" _ _ (by simp) rfl (by simp [heldP, hp]) (fun e => absurd e (by decide)) ?_ ?_ ?_
      (h.ox_mono k _ (by ehas hp)) ⟨L, hT', ?_, fun c _ => (hC c).hasL⟩
    · ecl hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hvq hp
    · intro x hx
      have hnd := (h.cpu k).ndnz (by omega)
      have c1 := (h.cpu k).rmL (by omega)
      have hpos : 1 ≤ s.g "nlink" ((s.cpu k).l "nd") := by
        have e1 := h.nl _ (Nat.pos_of_ne_zero hnd)
        have e2 := cpuSum_ge s.cpu (fun c => (heldN c).count ((s.cpu k).l "nd")) k
        have e3 : 1 ≤ (heldN (s.cpu k)).count ((s.cpu k).l "nd") := count_pos_of_mem (by simp [heldN, hp])
        omega
      rw [countBelow_set_other _ _ _ (by decide)]
      hcore hp
    · have hCk := hfr _ (hC k)
      ecurg hp      -- 212
  · mbr hp      -- 213
  · mloc hp      -- 214
  · step_simp hp prog_eq
    have hwd := (h.cpu k).rmB (by omega)
    have hnd := (h.cpu k).rmNd (by omega) hwd
    have hb := (h.cpu k).ndb (by omega)
    have hnz := (h.cpu k).ndnz (by omega)
    have hpp := (h.cpu k).rmPp hp
    refine Inv.dstw h k _ "dstate" _ _ (by simp) rfl (by simp [heldP, hp]) ?_ ?_ ?_ (by ehas hp) ?_ ?_ (by omega) ?_ ?_
    · ecl hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hvq hp
    · intro X hX
      have e1 := subs_set_dstate s.g X ((s.cpu k).l "nd") 2 4 (by omega)
      rw [hnd.1, ← hpp] at e1
      simp only [and_true, Nat.reduceEqDiff, and_false, ite_false, Nat.add_zero] at e1
      rw [← e1, live_set]
      by_cases hxX : X = (s.cpu k).l "nd"
      · subst hxX
        by_cases hpX : (s.cpu k).l "p" = (s.cpu k).l "nd" <;> simp [live, hnd.1, heldN, hp, upd_apply, hpX] <;> omega
      · have hxX' : ¬ ((s.cpu k).l "nd" = X) := fun e => hxX e.symm
        by_cases hpX : (s.cpu k).l "p" = X <;> simp [hxX, hxX', heldN, hp, upd_apply, hpX] <;> omega
    · exact h.k0.set_dstate _ _ (fun e => absurd e (by decide))
    · exact h.rk.congr (fun i => by simp [Store.set_def])
    · exact fun _ _ L hT => (hT.lok _).empty hnd.2
    · ecur0 hp      -- 215
  · mloc hp      -- 216
  · step_simp hp prog_eq
    obtain ⟨L, hT, hC⟩ := h.lst
    obtain ⟨hT', hfr⟩ := hT.off "nlink" ((s.cpu k).l "nd") ((s.cpu k).l "c" - 1) (fun hw => absurd hw (by decide)) (by decide) (by decide)
    refine Inv.dirw h k _ "nlink" _ _ (by simp) rfl (by simp [heldP, hp]) (fun e => absurd e (by decide)) ?_ ?_ ?_
      (h.ox_mono k _ (by ehas hp)) ⟨L, hT', ?_, fun c _ => (hC c).hasL⟩
    · ecl hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hvq hp
    · intro x hx
      have hnd := (h.cpu k).ndnz (by omega)
      have c1 := (h.cpu k).rmL (by omega)
      have hpos : 1 ≤ s.g "nlink" ((s.cpu k).l "nd") := by
        have e1 := h.nl _ (Nat.pos_of_ne_zero hnd)
        have e2 := cpuSum_ge s.cpu (fun c => (heldN c).count ((s.cpu k).l "nd")) k
        have e3 : 1 ≤ (heldN (s.cpu k)).count ((s.cpu k).l "nd") := count_pos_of_mem (by simp [heldN, hp])
        omega
      rw [countBelow_set_other _ _ _ (by decide)]
      hcore hp
    · have hCk := hfr _ (hC k)
      ecurg hp      -- 217
  · mbr hp      -- 218
  · mloc hp      -- 219
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_220 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 220 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 240) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 220 .. 240 with hp
  · omega
  · step_simp hp prog_eq
    obtain ⟨L, hT, hC⟩ := h.lst
    obtain ⟨hT', hfr⟩ := hT.off "nlink" ((s.cpu k).l "p") ((s.cpu k).l "c" - 1) (fun hw => absurd hw (by decide)) (by decide) (by decide)
    refine Inv.dirw h k _ "nlink" _ _ (by simp) rfl (by simp [heldP, hp]) (fun e => absurd e (by decide)) ?_ ?_ ?_
      (h.ox_mono k _ (by ehas hp)) ⟨L, hT', ?_, fun c _ => (hC c).hasL⟩
    · ecl hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hvq hp
    · intro x hx
      have hnd := (h.cpu k).pnz (by omega)
      have c1 := (h.cpu k).rmL3 (by omega)
      have hpos : 1 ≤ s.g "nlink" ((s.cpu k).l "p") := by
        have e1 := h.nl _ (Nat.pos_of_ne_zero hnd)
        have e2 := cpuSum_ge s.cpu (fun c => (heldN c).count ((s.cpu k).l "p")) k
        have e3 : 1 ≤ (heldN (s.cpu k)).count ((s.cpu k).l "p") := count_pos_of_mem (by simp [heldN, hp])
        omega
      rw [countBelow_set_other _ _ _ (by decide)]
      hcore hp
    · have hCk := hfr _ (hC k)
      ecurg hp      -- 220
  · mloc hp      -- 221
  · mloc hp      -- 222
  · mloc hp      -- 223
  · mloc hp      -- 224
  · mlocw hp (exact ⟨q_rmC.1.scan, q_rmC.2⟩)      -- 225
  · mlocw hp (rw [q_rmT.2.2]; exact q_rmT.1.nextP q_rmT.2.1 c_rmN)      -- 226
  · mloc hp      -- 227
  · mrel hp skip      -- 228
  · mbr hp      -- 229
  · mloc hp      -- 230
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "nd") :=
      h.held_pos k (by have := (h.cpu k).ndp (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, putP, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "nd") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 231
  · mbr hp      -- 232
  · mloc hp      -- 233
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "nd") :=
      h.held_pos k (by have := (h.cpu k).ndp (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, putP, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "nd") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 234
  · mloc hp      -- 235
  · mbr hp      -- 236
  · mloc hp      -- 237
  · mloc hp      -- 238
  · mloc hp      -- 239
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_240 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 240 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 260) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 240 .. 260 with hp
  · omega
  · mloc hp      -- 240
  · mbr hp      -- 241
  · step_simp hp prog_eq
    have hhas : has (s.cpu k) = (s.cpu k).l "cur" := by simp [has, hasE, hasC, hp]
    have hnz : has (s.cpu k) ≠ 0 := by rw [hhas]; have := (h.cpu k).cnz (by omega); omega
    have hb : blank (s.cpu k) := ⟨hnz, by omega, by omega, by omega⟩
    have he0 := (h.cpu k).blankW hb
    rw [hhas] at he0
    refine Inv.esw h k _ _ _ rfl (Or.inr ⟨hhas.symm, hnz⟩) ?_ (fun _ => he0) ?_ ?_ (h.ox_mono k _ (by ehas hp)) ?_
    · ecl hp
    · intro x hx
      hvq hp
    · intro x hx
      hcore hp
    · ecur0 hp      -- 242
  · mloc hp      -- 243
  · mloc hp      -- 244
  · mbr hp      -- 245
  · mloc hp      -- 246
  · mloc hp      -- 247
  · mloc hp      -- 248
  · mloc hp      -- 249
  · mloc hp      -- 250
  · mbr hp      -- 251
  · macq hp      -- 252
  · mbr hp      -- 253
  · mloc hp      -- 254
  · mloc hp      -- 255
  · mloc hp      -- 256
  · mloc hp      -- 257
  · mlocw hp (exact Or.inl c_nx0)      -- 258
  · mlocw hp (exact hL.ch.head_cases)      -- 259
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_260 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 260 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 280) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 260 .. 280 with hp
  · omega
  · mbr hp      -- 260
  · mloc hp      -- 261
  · mbr hp      -- 262
  · mloc hp      -- 263
  · mloc hp      -- 264
  · mloc hp      -- 265
  · mlocw hp (exact hL.next_cases (q_nxC.resolve_left c_nxN))      -- 266
  · mloc hp      -- 267
  · mbr hp      -- 268
  · mloc hp      -- 269
  · mloc hp      -- 270
  · mrel hp skip      -- 271
  · mloc hp      -- 272
  · mbr hp      -- 273
  · mbr hp      -- 274
  · mloc hp      -- 275
  · mloc hp      -- 276
  · mloc hp      -- 277
  · mloc hp      -- 278
  · mbr hp      -- 279
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_280 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 280 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 300) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 280 .. 300 with hp
  · omega
  · mbr hp      -- 280
  · mloc hp      -- 281
  · mloc hp      -- 282
  · mloc hp      -- 283
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "x") :=
      h.held_pos k (by have := (h.cpu k).xnz (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, putP, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "x") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 284
  · mbr hp      -- 285
  · mloc hp      -- 286
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "x") :=
      h.held_pos k (by have := (h.cpu k).xnz (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, putP, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "x") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 287
  · mloc hp      -- 288
  · mbr hp      -- 289
  · mloc hp      -- 290
  · mloc hp      -- 291
  · mloc hp      -- 292
  · mloc hp      -- 293
  · mbr hp      -- 294
  · mbr hp      -- 295
  · mloc hp      -- 296
  · mloc hp      -- 297
  · mloc hp      -- 298
  · mloc hp      -- 299
  · omega

end Files.TmpfsDir
