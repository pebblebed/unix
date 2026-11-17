-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_dir_inv

/-!
# files/tmpfs_dir_w4.lean

The step theorem of files/tmpfs_dir.lean's program, instructions 300
to 376: `Inv` (files/tmpfs_dir_inv.lean) is kept by each of them, of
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
  · mloc hp      -- 300
  · mloc hp      -- 301
  · mloc hp      -- 302
  · mbrc hp (exact h.k0 _ c_xb.1 (by omega)); skip      -- 303
  · mloc hp      -- 304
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
      ecurg hp      -- 305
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
    · ecur0 hp      -- 306
  · mloc hp      -- 307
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
    · ecur0 hp      -- 310
  · mloc hp      -- 311
  · mrel hp skip      -- 312
  · mloc hp      -- 313
  · mloc hp      -- 314
  · mbr hp      -- 315
  · mbr hp      -- 316
  · mloc hp      -- 317
  · mloc hp      -- 318
  · mloc hp      -- 319
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_320 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 320 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 340) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 320 .. 340 with hp
  · omega
  · mloc hp      -- 320
  · mbr hp      -- 321
  · macq hp      -- 322
  · mbr hp      -- 323
  · mloc hp      -- 324
  · mloc hp      -- 325
  · mloc hp      -- 326
  · mloc hp      -- 327
  · mbr hp      -- 328
  · mloc hp      -- 329
  · mloc hp      -- 330
  · mrel hp skip      -- 331
  · mbr hp      -- 332
  · mloc hp      -- 333
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "p") :=
      h.held_pos k (by have := (h.cpu k).ppz (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, putP, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "p") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 334
  · mbr hp      -- 335
  · mloc hp      -- 336
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "p") :=
      h.held_pos k (by have := (h.cpu k).ppz (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, putP, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "p") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 337
  · mloc hp      -- 338
  · mbr hp      -- 339
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_340 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 340 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 360) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 340 .. 360 with hp
  · omega
  · mloc hp      -- 340
  · mloc hp      -- 341
  · mloc hp      -- 342
  · mloc hp      -- 343
  · mloc hp      -- 344
  · mloc hp      -- 345
  · mbr hp      -- 346
  · mloc hp      -- 347
  · mloc hp      -- 348
  · mloc hp      -- 349
  · mbr hp      -- 350
  · macq hp      -- 351
  · mbr hp      -- 352
  · mloc hp      -- 353
  · mloc hp      -- 354
  · mloc hp      -- 355
  · mloc hp      -- 356
  · mloc hp      -- 357
  · mlocc hp (first
      | (intro hy; exact h.zero_childless c_xb.1 (by assumption) _ hy)
      | (intro y hy; exact h.zero_childless c_xb.1 (by assumption) y hy)
      | exact h.zero_childless c_xb.1 (by assumption)); skip      -- 358
  · mbrc hp (exact ⟨by omega, c_orK hc.2⟩); skip      -- 359
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_360 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 360 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 377) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 360 .. 377 with hp
  · omega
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
    · ecur0 hp      -- 360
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
    · ecur0 hp      -- 361
  · mloc hp      -- 362
  · mrel hp skip      -- 363
  · mbr hp      -- 364
  · mloc hp      -- 365
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "p") :=
      h.held_pos k (by have := (h.cpu k).ppz (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, putP, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "p") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 366
  · mbr hp      -- 367
  · mloc hp      -- 368
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "p") :=
      h.held_pos k (by have := (h.cpu k).ppz (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, putP, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "p") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 369
  · mloc hp      -- 370
  · mbr hp      -- 371
  · mloc hp      -- 372
  · mloc hp      -- 373
  · mloc hp      -- 374
  · mloc hp      -- 375
  · mloc hp      -- 376
  · omega

end Files.TmpfsDir
