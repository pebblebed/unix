-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_dir_inv

/-!
# files/tmpfs_dir_w4.lean

The step theorem of files/tmpfs_dir.lean's program, instructions 300
to 380: `Inv` (files/tmpfs_dir_inv.lean) is kept by each of them, of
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
theorem step_300 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 300 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 320) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 300 .. 320 with hp
  · omega
  · mbr hp      -- 300
  · macq hp      -- 301
  · mbr hp      -- 302
  · mloc hp      -- 303
  · mloc hp      -- 304
  · mloc hp      -- 305
  · mloc hp      -- 306
  · mbrc hp (exact h.k0 _ c_xb.1 (by omega)); skip      -- 307
  · mloc hp      -- 308
  · step_simp hp prog_eq
    obtain ⟨L, hT, hC⟩ := h.lst
    obtain ⟨hT', hfr⟩ := hT.off "nlink" ((s.cpu k).l "x") ((s.cpu k).l "c" + 1) (fun hw => absurd hw (by decide)) (by decide) (by decide)
    refine Inv.dirw h k _ "nlink" _ _ (by simp) rfl (by simp [heldP, hp]) (fun e => absurd e (by decide)) ?_ ?_ ?_
      (h.ox_mono k _ (by ehas hp)) ⟨L, hT', ?_, fun c _ => (hC c).hasL⟩
    · ecl hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hvq hp
    · intro x hx
      have c1 := (h.cpu k).cx (by omega)
      rw [countBelow_set_other _ _ _ (by decide)]
      hcore hp
    · have hCk := hfr _ (hC k)
      ecurg hp      -- 309
  · step_simp hp prog_eq
    have hx3 := (h.cpu k).xb (by omega)
    refine Inv.dstw h k _ "dstate" _ _ (by simp) rfl (by simp [heldP, hp]) ?_ ?_ ?_ (by ehas hp) ?_ ?_ (by omega) ?_ ?_
    · ecl hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hvq hp
    · intro X hX
      have hfr := (h.cpu k).fr (by omega)
      have hs0 := (h.cpu k).s0 (by omega)
      have e1 := subs_set_dstate s.g X ((s.cpu k).l "x") 1 4 (by omega)
      have hp0 : ¬ (s.g "parent" ((s.cpu k).l "x") = X) := by rw [hfr.1]; omega
      simp only [hp0, false_and, ite_false, Nat.add_zero] at e1
      rw [e1, live_set]
      by_cases hxX : X = (s.cpu k).l "x"
      · subst hxX; simp [live, hs0, heldN, hp, upd_apply]
      · have hxX' : ¬ ((s.cpu k).l "x" = X) := fun e => hxX e.symm
        simp [hxX, hxX', heldN, hp, upd_apply]
    · exact h.k0.set_dstate _ _ (fun e => absurd e (by decide))
    · exact h.rk.congr (fun i => by simp [Store.set_def])
    · exact fun _ hu => absurd rfl hu
    · ecur0 hp      -- 310
  · mloc hp      -- 311
  · mloc hp      -- 312
  · step_simp hp prog_eq
    obtain ⟨L, hT, hC⟩ := h.lst
    obtain ⟨hT', hfr⟩ := hT.off "nlink" ((s.cpu k).l "x") ((s.cpu k).l "c" + 1) (fun hw => absurd hw (by decide)) (by decide) (by decide)
    refine Inv.dirw h k _ "nlink" _ _ (by simp) rfl (by simp [heldP, hp]) (fun e => absurd e (by decide)) ?_ ?_ ?_
      (h.ox_mono k _ (by ehas hp)) ⟨L, hT', ?_, fun c _ => (hC c).hasL⟩
    · ecl hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hvq hp
    · intro x hx
      have c1 := (h.cpu k).cx (by omega)
      rw [countBelow_set_other _ _ _ (by decide)]
      hcore hp
    · have hCk := hfr _ (hC k)
      ecurg hp      -- 313
  · step_simp hp prog_eq
    have hx3 := (h.cpu k).xb (by omega)
    refine Inv.dstw h k _ "parent" _ _ (by simp) rfl (by simp [heldP, hp]) ?_ ?_ ?_ (by ehas hp) ?_ ?_ (by omega) ?_ ?_
    · ecl hp
    · intro X hX
      have hfr := (h.cpu k).fr (by omega)
      have cs := countBelow_set s.g "parent" X ((s.cpu k).l "x") ((s.cpu k).l "x") 4 (by omega)
      rw [hfr.1] at cs
      have hX0 : ¬ 0 = X := by omega
      by_cases hdX : ((s.cpu k).l "x") = X <;> simp only [hdX, hX0, ite_true, ite_false, Nat.add_zero] at cs <;> hvq hp
    · intro X hX
      have hfr := (h.cpu k).fr (by omega)
      have hs1 := (h.cpu k).s1 (by omega)
      have e1 := subs_set_parent s.g X ((s.cpu k).l "x") ((s.cpu k).l "x") 4 (by omega)
      rw [hfr.1, hs1] at e1
      have hX0 : ¬ 0 = X := by omega
      rw [live_set_other _ _ (by decide)]
      by_cases hdX : ((s.cpu k).l "x") = X <;>
        simp only [hdX, hX0, ite_true, ite_false, Nat.add_zero, and_true, false_and, true_and] at e1 <;> hcore hp
    · have hs1 := (h.cpu k).s1 (by omega)
      exact h.k0.set_parent _ _ (by rw [hs1]; decide) (Or.inr (by rw [hs1]; decide))
    · exact h.rk.set_parent _ _ ((h.cpu k).fr (by omega)).2
    · exact fun e => absurd e (by decide)
    · ecur0 hp      -- 314
  · mloc hp      -- 315
  · mrel hp skip      -- 316
  · mloc hp      -- 317
  · mloc hp      -- 318
  · mbr hp      -- 319
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_320 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 320 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 340) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 320 .. 340 with hp
  · omega
  · mbr hp      -- 320
  · mloc hp      -- 321
  · mloc hp      -- 322
  · mloc hp      -- 323
  · mloc hp      -- 324
  · mbr hp      -- 325
  · macq hp      -- 326
  · mbr hp      -- 327
  · mloc hp      -- 328
  · mloc hp      -- 329
  · mloc hp      -- 330
  · mloc hp      -- 331
  · mbr hp      -- 332
  · mloc hp      -- 333
  · mloc hp      -- 334
  · mrel hp skip      -- 335
  · mbr hp      -- 336
  · mloc hp      -- 337
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "p") :=
      h.held_pos k (by have := (h.cpu k).ppz (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, putP, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "p") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 338
  · mbr hp      -- 339
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_340 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 340 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 360) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 340 .. 360 with hp
  · omega
  · mloc hp      -- 340
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "p") :=
      h.held_pos k (by have := (h.cpu k).ppz (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, putP, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "p") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 341
  · mloc hp      -- 342
  · mbr hp      -- 343
  · mloc hp      -- 344
  · mloc hp      -- 345
  · mloc hp      -- 346
  · mloc hp      -- 347
  · mloc hp      -- 348
  · mloc hp      -- 349
  · mbr hp      -- 350
  · mloc hp      -- 351
  · mloc hp      -- 352
  · mloc hp      -- 353
  · mbr hp      -- 354
  · macq hp      -- 355
  · mbr hp      -- 356
  · mloc hp      -- 357
  · mloc hp      -- 358
  · mloc hp      -- 359
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_360 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 360 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 380) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 360 .. 380 with hp
  · omega
  · mloc hp      -- 360
  · mloc hp      -- 361
  · mlocc hp (first
      | (intro hy; exact h.zero_childless c_xb.1 (by assumption) _ hy)
      | (intro y hy; exact h.zero_childless c_xb.1 (by assumption) y hy)
      | exact h.zero_childless c_xb.1 (by assumption)); skip      -- 362
  · mbrc hp (exact ⟨by omega, c_orK hc.2⟩); skip      -- 363
  · step_simp hp prog_eq
    have hx3 := (h.cpu k).xb (by omega)
    have hA := (h.cpu k).orA (by omega)
    refine Inv.dstw h k _ "parent" _ _ (by simp) rfl (by simp [heldP, hp]) ?_ ?_ ?_ (by ehas hp) ?_ ?_ (by omega) ?_ ?_
    · (ecl hp) <;> (first
        | (refine ⟨hA.1, fun y hy => ?_⟩
           by_cases hyx : y = (s.cpu k).l "x"
           · simp [hyx]; omega
           · simpa [hyx] using hA.2 y hy)
        | skip)
    · intro X hX
      have cs := countBelow_set s.g "parent" X ((s.cpu k).l "x") 0 4 (by omega)
      have hX0 : ¬ 0 = X := by omega
      by_cases hdX : s.g "parent" ((s.cpu k).l "x") = X <;>
        simp only [hdX, hX0, ite_true, ite_false, Nat.add_zero] at cs <;> hvq hp
    · intro X hX
      have e1 := subs_set_parent s.g X ((s.cpu k).l "x") 0 4 (by omega)
      rw [hA.1] at e1
      simp only [Nat.reduceEqDiff, and_false, ite_false, Nat.add_zero] at e1
      rw [e1, live_set_other _ _ (by decide)]
      hcore hp
    · exact h.k0.set_parent _ _ (by rw [hA.1]; decide) (Or.inl rfl)
    · exact h.rk.set_parent _ _ hA.2
    · exact fun e => absurd e (by decide)
    · ecur0 hp      -- 364
  · step_simp hp prog_eq
    have hx3 := (h.cpu k).xb (by omega)
    have hA := (h.cpu k).orA (by omega)
    have hB := (h.cpu k).orB hp
    refine Inv.dstw h k _ "dstate" _ _ (by simp) rfl (by simp [heldP, hp]) ?_ ?_ ?_ (by ehas hp) ?_ ?_ (by omega) ?_ ?_
    · ecl hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hvq hp
    · intro X hX
      have e1 := subs_set_dstate s.g X ((s.cpu k).l "x") 0 4 (by omega)
      rw [hA.1] at e1
      simp only [Nat.reduceEqDiff, and_false, ite_false, Nat.add_zero] at e1
      rw [e1, live_set]
      by_cases hxX : X = (s.cpu k).l "x"
      · subst hxX; simp [live, hA.1, heldN, hp, upd_apply]
      · simp [hxX, heldN, hp, upd_apply]
    · exact h.k0.set_dstate _ _ (fun _ => ⟨hB, hA.2⟩)
    · exact h.rk.congr (fun i => by simp [Store.set_def])
    · exact fun _ _ L hT => hT.dd _ (by rw [hA.1]; decide)
    · ecur0 hp      -- 365
  · mloc hp      -- 366
  · mrel hp skip      -- 367
  · mbr hp      -- 368
  · mloc hp      -- 369
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "p") :=
      h.held_pos k (by have := (h.cpu k).ppz (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, putP, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "p") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 370
  · mbr hp      -- 371
  · mloc hp      -- 372
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "p") :=
      h.held_pos k (by have := (h.cpu k).ppz (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, putP, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "p") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 373
  · mloc hp      -- 374
  · mbr hp      -- 375
  · mloc hp      -- 376
  · mloc hp      -- 377
  · mloc hp      -- 378
  · mloc hp      -- 379
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_380 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 380 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 381) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 380 .. 381 with hp
  · omega
  · mloc hp      -- 380
  · omega

end Files.TmpfsDir
