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
  · mbr hp      -- 200
  · mloc hp      -- 201
  · mbr hp      -- 202
  · step_simp hp prog_eq
    obtain ⟨L, hT, hC⟩ := h.lst
    have hS := (hC k).rmC (by omega)
    have hY := (h.cpu k).rmY (by omega)
    have hX := (h.cpu k).rmX (by omega)
    have hV := (h.cpu k).rmV hp
    obtain ⟨L', hT', hcL, hfree, hsub, hcm, hoth⟩ := hT.unlink hS.1 hS.2 hY "dhead" ((s.cpu k).l "d") (Or.inl ⟨hV, rfl, rfl⟩)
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
      hcore hp      -- 203
  · mloc hp      -- 204
  · step_simp hp prog_eq
    obtain ⟨L, hT, hC⟩ := h.lst
    have hS := (hC k).rmC (by omega)
    have hY := (h.cpu k).rmY (by omega)
    have hX := (h.cpu k).rmX (by omega)
    have hV := (h.cpu k).rmW hp
    obtain ⟨L', hT', hcL, hfree, hsub, hcm, hoth⟩ := hT.unlink hS.1 hS.2 hY "enext" ((s.cpu k).l "prev") (Or.inr ⟨hV, rfl, rfl⟩)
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
      hcore hp      -- 205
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
      ecurg hp      -- 206
  · mloc hp      -- 207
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
      ecurg hp      -- 208
  · mbr hp      -- 209
  · mloc hp      -- 210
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
    · ecur0 hp      -- 211
  · mloc hp      -- 212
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
      ecurg hp      -- 213
  · mbr hp      -- 214
  · mloc hp      -- 215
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
      ecurg hp      -- 216
  · mloc hp      -- 217
  · mloc hp      -- 218
  · mloc hp      -- 219
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_220 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 220 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 240) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 220 .. 240 with hp
  · omega
  · mloc hp      -- 220
  · mlocw hp (exact ⟨q_rmC.1.scan, q_rmC.2⟩)      -- 221
  · mlocw hp (rw [q_rmT.2.2]; exact q_rmT.1.nextP q_rmT.2.1 c_rmN)      -- 222
  · mloc hp      -- 223
  · mrel hp skip      -- 224
  · mbr hp      -- 225
  · mloc hp      -- 226
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "nd") :=
      h.held_pos k (by have := (h.cpu k).ndp (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, putP, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "nd") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 227
  · mbr hp      -- 228
  · mloc hp      -- 229
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "nd") :=
      h.held_pos k (by have := (h.cpu k).ndp (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, putP, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "nd") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 230
  · mloc hp      -- 231
  · mbr hp      -- 232
  · mloc hp      -- 233
  · mloc hp      -- 234
  · mloc hp      -- 235
  · mloc hp      -- 236
  · mbr hp      -- 237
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
    · ecur0 hp      -- 238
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
  · mloc hp      -- 242
  · mloc hp      -- 243
  · mloc hp      -- 244
  · mloc hp      -- 245
  · mloc hp      -- 246
  · mbr hp      -- 247
  · macq hp      -- 248
  · mbr hp      -- 249
  · mloc hp      -- 250
  · mloc hp      -- 251
  · mloc hp      -- 252
  · mloc hp      -- 253
  · mlocw hp (exact Or.inl c_nx0)      -- 254
  · mlocw hp (exact hL.ch.head_cases)      -- 255
  · mbr hp      -- 256
  · mloc hp      -- 257
  · mbr hp      -- 258
  · mloc hp      -- 259
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_260 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 260 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 280) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 260 .. 280 with hp
  · omega
  · mloc hp      -- 260
  · mloc hp      -- 261
  · mlocw hp (exact hL.next_cases (q_nxC.resolve_left c_nxN))      -- 262
  · mloc hp      -- 263
  · mbr hp      -- 264
  · mloc hp      -- 265
  · mloc hp      -- 266
  · mrel hp skip      -- 267
  · mloc hp      -- 268
  · mbr hp      -- 269
  · mbr hp      -- 270
  · mloc hp      -- 271
  · mloc hp      -- 272
  · mloc hp      -- 273
  · mloc hp      -- 274
  · mbr hp      -- 275
  · mbr hp      -- 276
  · mloc hp      -- 277
  · mloc hp      -- 278
  · mloc hp      -- 279
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_280 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 280 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 300) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 280 .. 300 with hp
  · omega
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "x") :=
      h.held_pos k (by have := (h.cpu k).xnz (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, putP, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "x") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 280
  · mbr hp      -- 281
  · mloc hp      -- 282
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "x") :=
      h.held_pos k (by have := (h.cpu k).xnz (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, putP, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "x") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 283
  · mloc hp      -- 284
  · mbr hp      -- 285
  · mloc hp      -- 286
  · mloc hp      -- 287
  · mloc hp      -- 288
  · mloc hp      -- 289
  · mbr hp      -- 290
  · mbr hp      -- 291
  · mloc hp      -- 292
  · mloc hp      -- 293
  · mloc hp      -- 294
  · mloc hp      -- 295
  · mbr hp      -- 296
  · macq hp      -- 297
  · mbr hp      -- 298
  · mloc hp      -- 299
  · omega

end Files.TmpfsDir
