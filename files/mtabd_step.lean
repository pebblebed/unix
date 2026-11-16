-- Copyright 2026 Pebblebed Management Company, LLC.
import files.mtabd_inv

/-!
# files/mtabd_step.lean

The step theorem of files/mtabd.lean's program: `Inv` (files/
mtabd_inv.lean) is kept by every instruction of every CPU, and so
holds of every state reached. Written by files/mtabd_mkstep.py: a
case an instruction, by the macro of the instruction's kind, and by
hand (the script's CUSTOM) where a record's word, a flag or a claim
is written or a fact of the table is first had.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Mtabd
open Model

variable {n : Nat}


set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_0 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 0 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 20) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 0 .. 20 with hp
  · omega
  · mboot hp      -- 0
  · mloc hp      -- 1
  · mbr hp      -- 2
  · mloc hp      -- 3
  · mbr hp      -- 4
  · mbr hp      -- 5
  · mloc hp      -- 6
  · mbr hp      -- 7
  · mcas hp (s.g "vcnt" ((s.cpu k).l "x") = 0)      -- 8
  · mbr hp      -- 9
  · mloc hp      -- 10
  · mloc hp      -- 11
  · mloc hp      -- 12
  · mloc hp      -- 13
  · mloc hp      -- 14
  · mbr hp      -- 15
  · mbr hp      -- 16
  · mloc hp      -- 17
  · mloc hp      -- 18
  · mloc hp      -- 19
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_20 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 20 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 40) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 20 .. 40 with hp
  · omega
  · mloc hp      -- 20
  · mloc hp      -- 21
  · mbr hp      -- 22
  · mbr hp      -- 23
  · mloc hp      -- 24
  · mloc hp      -- 25
  · mbr hp      -- 26
  · mcas hp (s.g "ext" ((s.cpu k).l "x") = (s.cpu k).l "e")      -- 27
  · mbr hp      -- 28
  · mloc hp      -- 29
  · mloc hp      -- 30
  · mloc hp      -- 31
  · mloc hp      -- 32
  · mloc hp      -- 33
  · mbr hp      -- 34
  · mbr hp      -- 35
  · mloc hp      -- 36
  · mloc hp      -- 37
  · mloc hp      -- 38
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "x") :=
      h.held_pos k (by have := (h.cpu k).xnz (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, heldA, heldB, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "x") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 39
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_40 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 40 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 60) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 40 .. 60 with hp
  · omega
  · mbr hp      -- 40
  · mloc hp      -- 41
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "x") :=
      h.held_pos k (by have := (h.cpu k).xnz (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, heldA, heldB, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "x") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 42
  · mloc hp      -- 43
  · mbr hp      -- 44
  · mloc hp      -- 45
  · mloc hp      -- 46
  · mloc hp      -- 47
  · mloc hp      -- 48
  · mbr hp      -- 49
  · mbr hp      -- 50
  · mloc hp      -- 51
  · mloc hp      -- 52
  · mloc hp      -- 53
  · mloc hp      -- 54
  · mloc hp      -- 55
  · mbr hp      -- 56
  · macq hp      -- 57
  · mbr hp      -- 58
  · mloc hp      -- 59
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_60 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 60 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 80) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 60 .. 80 with hp
  · omega
  · mloc hp      -- 60
  · mloc hp      -- 61
  · mloc hp      -- 62
  · mloc hp      -- 63
  · mbr hp      -- 64
  · mloc hp      -- 65
  · mbr hp      -- 66
  · mloc hp      -- 67
  · mloc hp      -- 68
  · mloc hp      -- 69
  · mrel hp      -- 70
  · mbr hp      -- 71
  · mloc hp      -- 72
  · mloc hp      -- 73
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "w") :=
      h.held_pos k (by have := (h.cpu k).wnz (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, heldA, heldB, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "w") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 74
  · mbr hp      -- 75
  · mloc hp      -- 76
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "w") :=
      h.held_pos k (by have := (h.cpu k).wnz (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, heldA, heldB, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "w") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 77
  · mloc hp      -- 78
  · mbr hp      -- 79
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_80 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 80 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 100) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 80 .. 100 with hp
  · omega
  · mloc hp      -- 80
  · mloc hp      -- 81
  · mloc hp      -- 82
  · mloc hp      -- 83
  · mloc hp      -- 84
  · mbr hp      -- 85
  · mbr hp      -- 86
  · mloc hp      -- 87
  · mloc hp      -- 88
  · mloc hp      -- 89
  · mloc hp      -- 90
  · mloc hp      -- 91
  · mbr hp      -- 92
  · macq hp      -- 93
  · mbr hp      -- 94
  · mloc hp      -- 95
  · mloc hp      -- 96
  · mloc hp      -- 97
  · mloc hp      -- 98
  · mloc hp      -- 99
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_100 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 100 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 120) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 100 .. 120 with hp
  · omega
  · mbr hp      -- 100
  · mloc hp      -- 101
  · mbr hp      -- 102
  · mloc hp      -- 103
  · mloc hp      -- 104
  · mloc hp      -- 105
  · mrel hp      -- 106
  · mbr hp      -- 107
  · mloc hp      -- 108
  · mloc hp      -- 109
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "dir") :=
      h.held_pos k (by have := (h.cpu k).dnz (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, heldA, heldB, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "dir") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 110
  · mbr hp      -- 111
  · mloc hp      -- 112
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "dir") :=
      h.held_pos k (by have := (h.cpu k).dnz (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, heldA, heldB, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "dir") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 113
  · mloc hp      -- 114
  · mbr hp      -- 115
  · mloc hp      -- 116
  · mloc hp      -- 117
  · mloc hp      -- 118
  · mloc hp      -- 119
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_120 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 120 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 140) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 120 .. 140 with hp
  · omega
  · mloc hp      -- 120
  · mbr hp      -- 121
  · mbr hp      -- 122
  · mloc hp      -- 123
  · mloc hp      -- 124
  · step_simp hp prog_eq
    by_cases hc : s.g "mstate" ((s.cpu k).l "m") = 0
    · simp only [hc, ite_true]
      have hd := h.tab.dead _ hc
      refine Inv.msw h k _ _ _ rfl (Or.inl hc) ?_ (fun e => absurd e (by decide)) ?_ ?_ ?_
      · ecl hp
      · heq0 hp
      · intro c _ _ ho e
        have := ((h.cpu c).ownW ho).1
        rw [← e] at this
        simp only [upd_apply, String.reduceEq, ite_false] at this
        exact this hc
      · intro m' hm hr
        by_cases e : m' = (s.cpu k).l "m"
        · exact .inl ⟨by simp [own, hc], by simp [upd_apply, e]⟩
        · obtain ⟨c, hc', e'⟩ := h.leak m' (by simpa [Store.set_def, e] using hm) hr
          refine .inr ⟨c, fun e2 => ?_, hc', e'⟩
          rw [e2] at hc'
          simp [own, hp] at hc'
    · simp only [hc, ite_false]
      mq hp      -- 125
  · mbr hp      -- 126
  · mloc hp      -- 127
  · mbr hp      -- 128
  · mcas hp (s.g "vcnt" ((s.cpu k).l "root") = 0)      -- 129
  · mbr hp      -- 130
  · mloc hp      -- 131
  · mloc hp      -- 132
  · mloc hp      -- 133
  · mloc hp      -- 134
  · mbr hp      -- 135
  · macq hp      -- 136
  · mbr hp      -- 137
  · mloc hp      -- 138
  · mloc hp      -- 139
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_140 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 140 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 160) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 140 .. 160 with hp
  · omega
  · mloc hp      -- 140
  · mloc hp      -- 141
  · mloc hp      -- 142
  · mbrw hp (have hz := h.tab.z)      -- 143
  · mloc hp      -- 144
  · mloc hp      -- 145
  · have key : (s.cpu k).l "r0" ≠ (s.cpu k).l "at" → ∀ m2, s.g "mroot" m2 ≠ (s.cpu k).l "at" := fun hne m2 e => by
      have h1 := (h.cpu k).aR (by omega)
      have h2 := h.tab.rm m2 (by rw [e]; exact (h.cpu k).atnz (by omega))
      rw [e] at h2
      rw [h2] at h1
      exact hne (by rw [h1, e])
    mbrw hp (first | (have a1' := key hc) | skip)      -- 146
  · mloc hp      -- 147
  · mloc hp      -- 148
  · mloc hp      -- 149
  · mbr hp      -- 150
  · mloc hp      -- 151
  · mloc hp      -- 152
  · mloc hp      -- 153
  · mbr hp      -- 154
  · mloc hp      -- 155
  · mloc hp      -- 156
  · step_simp hp prog_eq
    have hk0 := h.cpu k
    have a2 := hk0.a2 (by omega)
    have a3 := hk0.a3 (by omega)
    have anz := hk0.atnz (by omega)
    have hfl : s.g "vcovd" ((s.cpu k).l "at") = 0 → ∀ m2, s.g "mcov" m2 ≠ (s.cpu k).l "at" := fun hz m2 e =>
      h.tab.fl m2 (by rw [e]; exact anz) (by rw [e]; exact hz)
    have hs : ∀ w', w' ≠ "vcovd" → ∀ j, (s.g.set "vcovd" ((s.cpu k).l "at") 1) w' j = s.g w' j :=
      fun w' hw' j => by simp [Store.set_def, hw']
    refine Inv.tabw h k _ "vcovd" _ _ (Or.inr (Or.inr rfl)) rfl (by simp [heldP, hp]) (Or.inl rfl) ?_ ?_ ?_
      (h.ox_mono k _ ?_) (fun m hm hr => h.leak_mono k _ (g' := s.g) (fun _ => rfl) (fun _ => rfl) ?_ m hm
        (by rw [← hs "mroot" (by decide) m]; exact hr))
    · ecl hp
    · exact
        { z := by rw [hs "mroot" (by decide)]; exact h.tab.z
          dead := fun m => by rw [hs "mstate" (by decide), hs "mroot" (by decide), hs "mcov" (by decide)]; exact h.tab.dead m
          cr := fun m => by rw [hs "mcov" (by decide), hs "mroot" (by decide)]; exact h.tab.cr m
          rm := fun m => by rw [hs "mroot" (by decide), hs "vmnt" (by decide)]; exact h.tab.rm m
          fl := fun m hm => by
            rw [hs "mcov" (by decide)] at hm ⊢
            by_cases e : s.g "mcov" m = (s.cpu k).l "at"
            · simp [Store.set_def, e]
            · simpa [Store.set_def, e] using h.tab.fl m hm
          uq := fun m1 m2 => by rw [hs "mcov" (by decide)]; exact h.tab.uq m1 m2
          flat := fun m m2 => by rw [hs "mroot" (by decide), hs "mcov" (by decide)]; exact h.tab.flat m m2 }
    · intro x hx
      rw [countBelow_set_other s.g "mroot" "vcovd" (by decide), countBelow_set_other s.g "mcov" "vcovd" (by decide)]
      have e : ∀ x, 1 ≤ x → (heldV (s.cpu k)).count x =
          (heldV { pc := 157 + 1, id := (s.cpu k).id,
                   l := upd (s.cpu k).l "f" (s.g "vcovd" ((s.cpu k).l "at")) }).count x := by
        heq0 hp
      have := e x hx
      omega
    · eown hp
    · eown hp      -- 157
  · mbr hp      -- 158
  · mloc hp      -- 159
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_160 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 160 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 180) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 160 .. 180 with hp
  · omega
  · mloc hp      -- 160
  · mloc hp      -- 161
  · step_simp hp prog_eq
    have hk0 := h.cpu k
    have ho : own (s.cpu k) := by simp [own, hp]
    obtain ⟨o1, o2, o3⟩ := hk0.ownW ho
    have a1 := hk0.a1 (by omega)
    have a2 := hk0.a2 (by omega)
    have a3 := hk0.a3 (by omega)
    have rnz := hk0.rnz (by omega)
    have m6 := hk0.m6 (by omega)
    have hs : ∀ w', w' ≠ "mroot" → ∀ j,
        (s.g.set "mroot" ((s.cpu k).l "m") ((s.cpu k).l "root")) w' j = s.g w' j :=
      fun w' hw' j => by simp [Store.set_def, hw']
    have hr : ∀ j, (s.g.set "mroot" ((s.cpu k).l "m") ((s.cpu k).l "root")) "mroot" j =
        if j = (s.cpu k).l "m" then (s.cpu k).l "root" else s.g "mroot" j := fun j => by simp [Store.set_def]
    refine Inv.tabw h k _ "mroot" _ _ (Or.inl rfl) rfl (by simp [heldP, hp]) (Or.inr (Or.inl ⟨ho, rfl⟩)) ?_ ?_ ?_ ?_ ?_
    · kfacts
      cut_clauses [hp, upd_apply, Store.set_def, heldP, testP, meP, selfP, lpP, own, Nat.reduceAdd, Nat.reduceMul,
        String.reduceEq] <;>
        (first | assumption | omega | (simp_all; done) | skip)
      · intro m2
        by_cases e : m2 = (s.cpu k).l "m"
        · simp only [e, ite_true]; exact fun e2 => a2.2 e2.symm
        · simp only [e, ite_false]; exact a1 m2
    · exact
        { z := by
            rw [hr]
            have : ¬ (0 = (s.cpu k).l "m") := by omega
            simp only [this, ite_false]; exact h.tab.z
          dead := fun m hm => by
            rw [hs "mstate" (by decide)] at hm
            rw [hr, hs "mcov" (by decide)]
            have e : m ≠ (s.cpu k).l "m" := fun e => o1 (e ▸ hm)
            simp only [e, ite_false]; exact h.tab.dead m hm
          cr := fun m hm => by
            rw [hs "mcov" (by decide)] at hm
            rw [hr]
            have e : m ≠ (s.cpu k).l "m" := fun e => hm (e ▸ o3)
            simp only [e, ite_false]; exact h.tab.cr m hm
          rm := fun m hm => by
            rw [hr] at hm ⊢
            rw [hs "vmnt" (by decide)]
            by_cases e : m = (s.cpu k).l "m"
            · simp only [e, ite_true]; exact a2.1
            · simp only [e, ite_false] at hm ⊢; exact h.tab.rm m hm
          fl := fun m => by rw [hs "mcov" (by decide), hs "vcovd" (by decide)]; exact h.tab.fl m
          uq := fun m1 m2 => by rw [hs "mcov" (by decide)]; exact h.tab.uq m1 m2
          flat := fun m m2 hm => by
            rw [hs "mcov" (by decide)] at hm ⊢
            rw [hr]
            by_cases e : m2 = (s.cpu k).l "m"
            · simp only [e, ite_true]
              intro e2
              exact h.tab.fl m hm (by rw [← e2]; exact a3)
            · simp only [e, ite_false]; exact h.tab.flat m m2 hm }
    · intro x hx
      have e1 := countBelow_set s.g "mroot" x ((s.cpu k).l "m") ((s.cpu k).l "root") 3 (by omega)
      rw [o2] at e1
      rw [countBelow_set_other s.g "mcov" "mroot" (by decide)]
      have z : ¬ (0 = x) := by omega
      simp only [z, ite_false, Nat.add_zero] at e1
      have e : ∀ x, 1 ≤ x → (heldV (s.cpu k)).count x =
          (heldV { pc := 162 + 1, id := (s.cpu k).id,
                   l := upd (s.cpu k).l "_" (s.g "mroot" ((s.cpu k).l "m")) }).count x +
          (if (s.cpu k).l "root" = x then 1 else 0) := by
        heq0 hp
      have := e x hx
      omega
    · intro c _ ho'
      simp [own] at ho'
    · intro m' hm hr'
      rw [hr] at hr'
      by_cases e : m' = (s.cpu k).l "m"
      · simp only [e, ite_true] at hr'; exact absurd hr' rnz
      · simp only [e, ite_false] at hr'
        obtain ⟨c, hc, e'⟩ := h.leak m' hm hr'
        exact .inr ⟨c, fun e2 => e (by rw [← e', e2]), hc, e'⟩      -- 162
  · step_simp hp prog_eq
    have hk0 := h.cpu k
    have a1 := hk0.a1 (by omega)
    have a4 := hk0.a4 (by omega)
    have a4f := hk0.a4f (by omega)
    have a5 := hk0.a5 hp
    have rnz := hk0.rnz (by omega)
    have anz := hk0.atnz (by omega)
    have m6 := hk0.m6 (by omega)
    have hnown : ¬ own (s.cpu k) := by simp [own, hp]
    have hs : ∀ w', w' ≠ "mcov" → ∀ j,
        (s.g.set "mcov" ((s.cpu k).l "m") ((s.cpu k).l "at")) w' j = s.g w' j :=
      fun w' hw' j => by simp [Store.set_def, hw']
    have hr : ∀ j, (s.g.set "mcov" ((s.cpu k).l "m") ((s.cpu k).l "at")) "mcov" j =
        if j = (s.cpu k).l "m" then (s.cpu k).l "at" else s.g "mcov" j := fun j => by simp [Store.set_def]
    refine Inv.tabw h k _ "mcov" _ _ (Or.inr (Or.inl rfl)) rfl (by simp [heldP, hp])
      (Or.inr (Or.inr (by rw [a5.1]; exact rnz))) ?_ ?_ ?_ ?_ ?_
    · ecl hp
    · exact
        { z := by rw [hs "mroot" (by decide)]; exact h.tab.z
          dead := fun m hm => by
            rw [hs "mstate" (by decide)] at hm
            rw [hr, hs "mroot" (by decide)]
            have e : m ≠ (s.cpu k).l "m" := fun e => rnz (by rw [← a5.1, ← e]; exact (h.tab.dead m hm).1)
            simp only [e, ite_false]; exact h.tab.dead m hm
          cr := fun m hm => by
            rw [hr] at hm
            rw [hs "mroot" (by decide)]
            by_cases e : m = (s.cpu k).l "m"
            · rw [e, a5.1]; exact rnz
            · simp only [e, ite_false] at hm; exact h.tab.cr m hm
          rm := fun m => by rw [hs "mroot" (by decide), hs "vmnt" (by decide)]; exact h.tab.rm m
          fl := fun m hm => by
            rw [hr] at hm ⊢
            rw [hs "vcovd" (by decide)]
            by_cases e : m = (s.cpu k).l "m"
            · simp only [e, ite_true]; exact a4f
            · simp only [e, ite_false] at hm ⊢; exact h.tab.fl m hm
          uq := fun m1 m2 he hm => by
            rw [hr] at hm
            rw [hr, hr] at he
            by_cases e1 : m1 = (s.cpu k).l "m"
            · by_cases e2 : m2 = (s.cpu k).l "m"
              · rw [e1, e2]
              · simp only [e1, e2, ite_true, ite_false] at he; exact absurd he.symm (a4 m2)
            · by_cases e2 : m2 = (s.cpu k).l "m"
              · simp only [e1, e2, ite_true, ite_false] at he; exact absurd he (a4 m1)
              · simp only [e1, e2, ite_false] at he hm; exact h.tab.uq m1 m2 he hm
          flat := fun m m2 hm => by
            rw [hr] at hm ⊢
            rw [hs "mroot" (by decide)]
            by_cases e : m = (s.cpu k).l "m"
            · simp only [e, ite_true]; exact a1 m2
            · simp only [e, ite_false] at hm ⊢; exact h.tab.flat m m2 hm }
    · intro x hx
      have e1 := countBelow_set s.g "mcov" x ((s.cpu k).l "m") ((s.cpu k).l "at") 3 (by omega)
      rw [a5.2] at e1
      rw [countBelow_set_other s.g "mroot" "mcov" (by decide)]
      have z : ¬ (0 = x) := by omega
      simp only [z, ite_false, Nat.add_zero] at e1
      have e : ∀ x, 1 ≤ x → (heldV (s.cpu k)).count x =
          (heldV { pc := 163 + 1, id := (s.cpu k).id,
                   l := upd (s.cpu k).l "_" (s.g "mcov" ((s.cpu k).l "m")) }).count x +
          (if (s.cpu k).l "at" = x then 1 else 0) := by
        heq0 hp
      have := e x hx
      omega
    · intro c _ ho'
      simp [own] at ho'
    · intro m' hm hr'
      rw [hs "mroot" (by decide)] at hr'
      obtain ⟨c, hc, e'⟩ := h.leak m' hm hr'
      exact .inr ⟨c, fun e2 => hnown (e2 ▸ hc), hc, e'⟩      -- 163
  · mloc hp      -- 164
  · mrel hp      -- 165
  · mbr hp      -- 166
  · mloc hp      -- 167
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "root") :=
      h.held_pos k (by have := (h.cpu k).rnz (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, heldA, heldB, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "root") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 168
  · mbr hp      -- 169
  · mloc hp      -- 170
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "root") :=
      h.held_pos k (by have := (h.cpu k).rnz (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, heldA, heldB, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "root") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 171
  · mloc hp      -- 172
  · mbr hp      -- 173
  · mloc hp      -- 174
  · mloc hp      -- 175
  · step_simp hp prog_eq
    have ho : own (s.cpu k) := by simp [own, hp]
    obtain ⟨o1, o2, o3⟩ := (h.cpu k).ownW ho
    refine Inv.msw h k _ _ _ rfl (Or.inr ⟨ho, rfl⟩) ?_ (fun _ => ⟨o2, o3⟩) ?_ ?_ ?_
    · ecl hp
    · heq0 hp
    · intro c _ ho'
      simp [own] at ho'
    · intro m' hm hr
      have hne : m' ≠ (s.cpu k).l "m" := by
        intro e; subst e; simp [Store.set_def] at hm
      obtain ⟨c, hc, e⟩ := h.leak m' (by simpa [Store.set_def, hne] using hm) hr
      exact .inr ⟨c, fun e2 => hne (by rw [← e, e2]), hc, e⟩      -- 176
  · mloc hp      -- 177
  · mloc hp      -- 178
  · step_simp hp prog_eq
    have ho : own (s.cpu k) := by simp [own, hp]
    obtain ⟨o1, o2, o3⟩ := (h.cpu k).ownW ho
    refine Inv.msw h k _ _ _ rfl (Or.inr ⟨ho, rfl⟩) ?_ (fun _ => ⟨o2, o3⟩) ?_ ?_ ?_
    · ecl hp
    · heq0 hp
    · intro c _ ho'
      simp [own] at ho'
    · intro m' hm hr
      have hne : m' ≠ (s.cpu k).l "m" := by
        intro e; subst e; simp [Store.set_def] at hm
      obtain ⟨c, hc, e⟩ := h.leak m' (by simpa [Store.set_def, hne] using hm) hr
      exact .inr ⟨c, fun e2 => hne (by rw [← e, e2]), hc, e⟩      -- 179
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_180 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 180 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 200) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 180 .. 200 with hp
  · omega
  · mloc hp      -- 180
  · step_simp hp prog_eq
    have ho : own (s.cpu k) := by simp [own, hp]
    obtain ⟨o1, o2, o3⟩ := (h.cpu k).ownW ho
    refine Inv.msw h k _ _ _ rfl (Or.inr ⟨ho, rfl⟩) ?_ (fun _ => ⟨o2, o3⟩) ?_ ?_ ?_
    · ecl hp
    · heq0 hp
    · intro c _ ho'
      simp [own] at ho'
    · intro m' hm hr
      have hne : m' ≠ (s.cpu k).l "m" := by
        intro e; subst e; simp [Store.set_def] at hm
      obtain ⟨c, hc, e⟩ := h.leak m' (by simpa [Store.set_def, hne] using hm) hr
      exact .inr ⟨c, fun e2 => hne (by rw [← e, e2]), hc, e⟩      -- 181
  · mloc hp      -- 182
  · mloc hp      -- 183
  · mloc hp      -- 184
  · mbr hp      -- 185
  · mloc hp      -- 186
  · mloc hp      -- 187
  · mloc hp      -- 188
  · mloc hp      -- 189
  · mloc hp      -- 190
  · mbr hp      -- 191
  · macq hp      -- 192
  · mbr hp      -- 193
  · mloc hp      -- 194
  · mloc hp      -- 195
  · mloc hp      -- 196
  · mloc hp      -- 197
  · mloc hp      -- 198
  · mbr hp      -- 199
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_200 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 200 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 220) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 200 .. 220 with hp
  · omega
  · mloc hp      -- 200
  · mloc hp      -- 201
  · mbr hp      -- 202
  · mloc hp      -- 203
  · mloc hp      -- 204
  · mloc hp      -- 205
  · mbr hp      -- 206
  · mloc hp      -- 207
  · mloc hp      -- 208
  · step_simp hp prog_eq
    have hk0 := h.cpu k
    have r2 := hk0.r2 (by omega)
    have r4 := hk0.r4 (by omega)
    have cnz := hk0.cnz (by simp [hp])
    have rv := hk0.rv (by omega)
    have mb := hk0.mb (by omega)
    have hnown : ¬ own (s.cpu k) := by simp [own, hp]
    have hs : ∀ w', w' ≠ "mcov" → ∀ j, (s.g.set "mcov" ((s.cpu k).l "m") 0) w' j = s.g w' j :=
      fun w' hw' j => by simp [Store.set_def, hw']
    have hr : ∀ j, (s.g.set "mcov" ((s.cpu k).l "m") 0) "mcov" j =
        if j = (s.cpu k).l "m" then 0 else s.g "mcov" j := fun j => by simp [Store.set_def]
    refine Inv.tabw h k _ "mcov" _ _ (Or.inr (Or.inl rfl)) rfl (by simp [heldP, hp])
      (Or.inr (Or.inr (by rw [r2]; exact rv))) ?_ ?_ ?_ ?_ ?_
    · kfacts
      cut_clauses [hp, upd_apply, Store.set_def, heldP, testP, meP, selfP, lpP, own, Nat.reduceAdd, Nat.reduceMul,
        String.reduceEq] <;>
        (first | assumption | omega | (simp_all; done) | skip)
      · intro m2
        by_cases e : m2 = (s.cpu k).l "m"
        · simp only [e, ite_true]; exact fun e2 => cnz e2.symm
        · simp only [e, ite_false]
          intro e2
          exact e (h.tab.uq m2 _ (by rw [e2, r4]) (by rw [e2]; exact cnz))
    · exact
        { z := by rw [hs "mroot" (by decide)]; exact h.tab.z
          dead := fun m hm => by
            rw [hs "mstate" (by decide)] at hm
            rw [hr, hs "mroot" (by decide)]
            by_cases e : m = (s.cpu k).l "m"
            · simp only [e, ite_true, and_true]; exact e ▸ (h.tab.dead m hm).1
            · simp only [e, ite_false]; exact h.tab.dead m hm
          cr := fun m hm => by
            rw [hr] at hm
            rw [hs "mroot" (by decide)]
            by_cases e : m = (s.cpu k).l "m"
            · simp only [e, ite_true] at hm; exact absurd rfl hm
            · simp only [e, ite_false] at hm; exact h.tab.cr m hm
          rm := fun m => by rw [hs "mroot" (by decide), hs "vmnt" (by decide)]; exact h.tab.rm m
          fl := fun m hm => by
            rw [hr] at hm ⊢
            rw [hs "vcovd" (by decide)]
            by_cases e : m = (s.cpu k).l "m"
            · simp only [e, ite_true] at hm; exact absurd rfl hm
            · simp only [e, ite_false] at hm ⊢; exact h.tab.fl m hm
          uq := fun m1 m2 he hm => by
            rw [hr] at hm
            rw [hr, hr] at he
            by_cases e1 : m1 = (s.cpu k).l "m"
            · simp only [e1, ite_true] at hm; exact absurd rfl hm
            · by_cases e2 : m2 = (s.cpu k).l "m"
              · simp only [e1, e2, ite_true, ite_false] at he hm; exact absurd he hm
              · simp only [e1, e2, ite_false] at he hm; exact h.tab.uq m1 m2 he hm
          flat := fun m m2 hm => by
            rw [hr] at hm ⊢
            rw [hs "mroot" (by decide)]
            by_cases e : m = (s.cpu k).l "m"
            · simp only [e, ite_true] at hm; exact absurd rfl hm
            · simp only [e, ite_false] at hm ⊢; exact h.tab.flat m m2 hm }
    · intro x hx
      have e1 := countBelow_set s.g "mcov" x ((s.cpu k).l "m") 0 3 mb
      rw [r4] at e1
      rw [countBelow_set_other s.g "mroot" "mcov" (by decide)]
      have z : ¬ (0 = x) := by omega
      simp only [z, ite_false, Nat.add_zero] at e1
      have e : ∀ x, 1 ≤ x → (heldV (s.cpu k)).count x + (if (s.cpu k).l "c" = x then 1 else 0) =
          (heldV { pc := 209 + 1, id := (s.cpu k).id,
                   l := upd (s.cpu k).l "_" (s.g "mcov" ((s.cpu k).l "m")) }).count x := by
        heq0 hp
      have := e x hx
      omega
    · intro c _ ho'
      simp [own] at ho'
    · intro m' hm hr'
      rw [hs "mroot" (by decide)] at hr'
      obtain ⟨c, hc, e'⟩ := h.leak m' hm hr'
      exact .inr ⟨c, fun e2 => hnown (e2 ▸ hc), hc, e'⟩      -- 209
  · step_simp hp prog_eq
    have hk0 := h.cpu k
    have r5 := hk0.r5 hp
    have hnown : ¬ own (s.cpu k) := by simp [own, hp]
    have hs : ∀ w', w' ≠ "vcovd" → ∀ j, (s.g.set "vcovd" ((s.cpu k).l "c") 0) w' j = s.g w' j :=
      fun w' hw' j => by simp [Store.set_def, hw']
    refine Inv.tabw h k _ "vcovd" _ _ (Or.inr (Or.inr rfl)) rfl (by simp [heldP, hp]) (Or.inl rfl) ?_ ?_ ?_
      (h.ox_mono k _ ?_) (fun m hm hr => h.leak_mono k _ (g' := s.g) (fun _ => rfl) (fun _ => rfl) ?_ m hm
        (by rw [← hs "mroot" (by decide) m]; exact hr))
    · ecl hp
    · exact
        { z := by rw [hs "mroot" (by decide)]; exact h.tab.z
          dead := fun m => by rw [hs "mstate" (by decide), hs "mroot" (by decide), hs "mcov" (by decide)]; exact h.tab.dead m
          cr := fun m => by rw [hs "mcov" (by decide), hs "mroot" (by decide)]; exact h.tab.cr m
          rm := fun m => by rw [hs "mroot" (by decide), hs "vmnt" (by decide)]; exact h.tab.rm m
          fl := fun m hm => by
            rw [hs "mcov" (by decide)] at hm ⊢
            have e : s.g "mcov" m ≠ (s.cpu k).l "c" := r5 m
            simpa [Store.set_def, e] using h.tab.fl m hm
          uq := fun m1 m2 => by rw [hs "mcov" (by decide)]; exact h.tab.uq m1 m2
          flat := fun m m2 => by rw [hs "mroot" (by decide), hs "mcov" (by decide)]; exact h.tab.flat m m2 }
    · intro x hx
      rw [countBelow_set_other s.g "mroot" "vcovd" (by decide), countBelow_set_other s.g "mcov" "vcovd" (by decide)]
      have e : ∀ x, 1 ≤ x → (heldV (s.cpu k)).count x =
          (heldV { pc := 210 + 1, id := (s.cpu k).id,
                   l := upd (s.cpu k).l "_" (s.g "vcovd" ((s.cpu k).l "c")) }).count x := by
        heq0 hp
      have := e x hx
      omega
    · eown hp
    · eown hp      -- 210
  · step_simp hp prog_eq
    have hk0 := h.cpu k
    have r2 := hk0.r2 (by omega)
    have r7 := hk0.r7 (by omega)
    have rv := hk0.rv (by omega)
    have mb := hk0.mb (by omega)
    have hnown : ¬ own (s.cpu k) := by simp [own, hp]
    have hms : s.g "mstate" ((s.cpu k).l "m") ≠ 0 := fun e => rv (by rw [← r2]; exact (h.tab.dead _ e).1)
    have hs : ∀ w', w' ≠ "mroot" → ∀ j, (s.g.set "mroot" ((s.cpu k).l "m") 0) w' j = s.g w' j :=
      fun w' hw' j => by simp [Store.set_def, hw']
    have hr : ∀ j, (s.g.set "mroot" ((s.cpu k).l "m") 0) "mroot" j =
        if j = (s.cpu k).l "m" then 0 else s.g "mroot" j := fun j => by simp [Store.set_def]
    refine Inv.tabw h k _ "mroot" _ _ (Or.inl rfl) rfl (by simp [heldP, hp])
      (Or.inr (Or.inr (by rw [r2]; exact rv))) ?_ ?_ ?_ ?_ ?_
    · ecl hp
    · exact
        { z := by
            rw [hr]
            by_cases e : 0 = (s.cpu k).l "m"
            · simp only [e, ite_true]
            · simp only [e, ite_false]; exact h.tab.z
          dead := fun m hm => by
            rw [hs "mstate" (by decide)] at hm
            rw [hr, hs "mcov" (by decide)]
            by_cases e : m = (s.cpu k).l "m"
            · simp only [e, ite_true, true_and]; exact e ▸ (h.tab.dead m hm).2
            · simp only [e, ite_false]; exact h.tab.dead m hm
          cr := fun m hm => by
            rw [hs "mcov" (by decide)] at hm
            rw [hr]
            have e : m ≠ (s.cpu k).l "m" := fun e => hm (e ▸ r7)
            simp only [e, ite_false]; exact h.tab.cr m hm
          rm := fun m hm => by
            rw [hr] at hm ⊢
            rw [hs "vmnt" (by decide)]
            by_cases e : m = (s.cpu k).l "m"
            · simp only [e, ite_true] at hm; exact absurd rfl hm
            · simp only [e, ite_false] at hm ⊢; exact h.tab.rm m hm
          fl := fun m => by rw [hs "mcov" (by decide), hs "vcovd" (by decide)]; exact h.tab.fl m
          uq := fun m1 m2 => by rw [hs "mcov" (by decide)]; exact h.tab.uq m1 m2
          flat := fun m m2 hm => by
            rw [hs "mcov" (by decide)] at hm ⊢
            rw [hr]
            by_cases e : m2 = (s.cpu k).l "m"
            · simp only [e, ite_true]; exact fun e2 => hm e2.symm
            · simp only [e, ite_false]; exact h.tab.flat m m2 hm }
    · intro x hx
      have e1 := countBelow_set s.g "mroot" x ((s.cpu k).l "m") 0 3 mb
      rw [r2] at e1
      rw [countBelow_set_other s.g "mcov" "mroot" (by decide)]
      have z : ¬ (0 = x) := by omega
      simp only [z, ite_false, Nat.add_zero] at e1
      have e : ∀ x, 1 ≤ x → (heldV (s.cpu k)).count x + (if (s.cpu k).l "root" = x then 1 else 0) =
          (heldV { pc := 211 + 1, id := (s.cpu k).id,
                   l := upd (s.cpu k).l "_" (s.g "mroot" ((s.cpu k).l "m")) }).count x := by
        heq0 hp
      have := e x hx
      omega
    · intro c hck _ ho' e
      have := ((h.cpu c).ownW ho').2.1
      simp only [upd_apply, String.reduceEq, ite_false] at e
      rw [← e, r2] at this
      exact rv this
    · intro m' hm hr'
      rw [hr] at hr'
      by_cases e : m' = (s.cpu k).l "m"
      · exact .inl ⟨by simp [own], by simp [upd_apply, e]⟩
      · simp only [e, ite_false] at hr'
        obtain ⟨c, hc, e'⟩ := h.leak m' hm hr'
        exact .inr ⟨c, fun e2 => hnown (e2 ▸ hc), hc, e'⟩      -- 211
  · mloc hp      -- 212
  · mrel hp      -- 213
  · mbr hp      -- 214
  · mloc hp      -- 215
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "c") :=
      h.held_pos k (by have := (h.cpu k).cnz (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, heldA, heldB, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "c") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 216
  · mbr hp      -- 217
  · mloc hp      -- 218
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "c") :=
      h.held_pos k (by have := (h.cpu k).cnz (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, heldA, heldB, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "c") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 219
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_220 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 220 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 239) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 220 .. 239 with hp
  · omega
  · mloc hp      -- 220
  · mbr hp      -- 221
  · mloc hp      -- 222
  · mloc hp      -- 223
  · mloc hp      -- 224
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "root") :=
      h.held_pos k (by have := (h.cpu k).rv (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, heldA, heldB, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "root") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 225
  · mbr hp      -- 226
  · mloc hp      -- 227
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "root") :=
      h.held_pos k (by have := (h.cpu k).rv (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, heldA, heldB, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "root") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 228
  · mloc hp      -- 229
  · mbr hp      -- 230
  · mloc hp      -- 231
  · mloc hp      -- 232
  · mloc hp      -- 233
  · mbr hp      -- 234
  · step_simp hp prog_eq
    have ho : own (s.cpu k) := by simp [own, hp]
    obtain ⟨o1, o2, o3⟩ := (h.cpu k).ownW ho
    refine Inv.msw h k _ _ _ rfl (Or.inr ⟨ho, rfl⟩) ?_ (fun _ => ⟨o2, o3⟩) ?_ ?_ ?_
    · ecl hp
    · heq0 hp
    · intro c _ ho'
      simp [own] at ho'
    · intro m' hm hr
      have hne : m' ≠ (s.cpu k).l "m" := by
        intro e; subst e; simp [Store.set_def] at hm
      obtain ⟨c, hc, e⟩ := h.leak m' (by simpa [Store.set_def, hne] using hm) hr
      exact .inr ⟨c, fun e2 => hne (by rw [← e, e2]), hc, e⟩      -- 235
  · mloc hp      -- 236
  · mloc hp      -- 237
  · mloc hp      -- 238
  · omega

set_option maxRecDepth 100000 in
/-- Every instruction keeps the invariant. -/
theorem Inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  by_cases hend : 239 ≤ (s.cpu k).pc
  · step_halted prog prog_eq h (s.cpu k).pc
  by_cases h20 : (s.cpu k).pc < 20
  · exact step_0 s k v h (by omega) h20
  by_cases h40 : (s.cpu k).pc < 40
  · exact step_20 s k v h (by omega) h40
  by_cases h60 : (s.cpu k).pc < 60
  · exact step_40 s k v h (by omega) h60
  by_cases h80 : (s.cpu k).pc < 80
  · exact step_60 s k v h (by omega) h80
  by_cases h100 : (s.cpu k).pc < 100
  · exact step_80 s k v h (by omega) h100
  by_cases h120 : (s.cpu k).pc < 120
  · exact step_100 s k v h (by omega) h120
  by_cases h140 : (s.cpu k).pc < 140
  · exact step_120 s k v h (by omega) h140
  by_cases h160 : (s.cpu k).pc < 160
  · exact step_140 s k v h (by omega) h160
  by_cases h180 : (s.cpu k).pc < 180
  · exact step_160 s k v h (by omega) h180
  by_cases h200 : (s.cpu k).pc < 200
  · exact step_180 s k v h (by omega) h200
  by_cases h220 : (s.cpu k).pc < 220
  · exact step_200 s k v h (by omega) h220
  by_cases h239 : (s.cpu k).pc < 239
  · exact step_220 s k v h (by omega) h239
  omega

end Files.Mtabd
