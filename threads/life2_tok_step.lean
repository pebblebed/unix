-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.life2_tok_w1
import threads.life2_tok_w2

/-!
# threads/life2_tok_step.lean

The token's step theorem (threads/life2_tok.lean): `T_step`, of every
step of threads/life2.lean's program, given of the state it leaves
the scheduler's facts (threads/life2_sched.lean), the lifetime
invariant (threads/life2_inv.lean) and the cache's lock (threads/
life2_cache.lean). Of the 400 instructions 311 write no word and no
local the token reads and stay in their pc's classes (`tTbl`, a check
of the program's text); the other 89 are a theorem each (threads/
life2_tok_w1.lean, threads/life2_tok_w2.lean).

The token is not proved alone: it takes from the lifetime invariant
that the record thread_free resets has exited and is published
BLOCKED, and that a running thread that is not exiting has not
exited; and the lifetime invariant's step theorem takes from the
token that no arrival is aimed at an exited thread and that an
exiting thread's CPU is armed. threads/life2_thm.lean proves the two
together.
-/

set_option warningAsError true

namespace Threads.Life2
open Model

variable {n : Nat} {s : Sys n} {k : Fin n} {v : Nat}

/-- The pcs argued by name. -/
def tX : List Nat :=
  [1, 3, 7, 8, 9, 10, 20, 27, 29, 38, 42, 50, 51, 52, 58, 68, 76, 77, 78, 79, 80, 90, 91, 92,
   93, 94, 101, 107, 108, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 150, 153, 155,
   159, 162, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 181, 182, 183, 184, 185,
   186, 189, 220, 229, 230, 264, 307, 320, 321, 322, 323, 324, 325, 326, 327, 331, 332, 334,
   336, 337, 338, 339, 343, 345, 352, 353, 356, 385, 390]

def tN : List Nat := (List.range 400).filter (fun p => !tX.contains p)

set_option maxRecDepth 100000 in
/-- The list is exactly what evaluation leaves: 89 pcs. -/
theorem t_left : tLeft = tX := by decide +kernel

set_option maxRecDepth 100000 in
theorem tTbl : allAtG (neutralG tcls tW tL) tN = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem tCover : ∀ p, p < 400 → p ∈ tN ∨ p ∈ tX := by decide +kernel

/-- **The token's invariant is kept by every step.** -/
theorem T_step (hF : Sch2 s) (hL : L2 s) (hC : CL s) (h : T s) : T (step prog s k v) := by
  by_cases hlt : (s.cpu k).pc < 400
  · rcases tCover _ hlt with hN | hX
    · obtain ⟨ins, hins, hn⟩ := allAtG_mem tTbl hN
      obtain ⟨hg, hk⟩ := neutralG_frame (s := s) (k := k) (v := v) hins hn
      unfold T at h ⊢
      rw [hg, funext hk]; exact h
    simp only [tX, List.mem_cons, List.mem_nil_iff, or_false] at hX
    rcases hX with
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
      | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
      | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · exact t1 h hp
    · exact t3 hF h hp
    · exact t7 h hp
    · exact t8 h hp
    · exact t9 h hp
    · exact t10 h hp
    · exact t20 h hp
    · exact t27 h hp
    · exact t29 h hp
    · exact t38 h hp
    · exact t42 hL h hp
    · exact t50 h hp
    · exact t51 hC h hp
    · exact t52 hC h hp
    · exact t58 h hp
    · exact t68 h hp
    · exact t76 h hp
    · exact t77 h hp
    · exact t78 h hp
    · exact t79 hC h hp
    · exact t80 hC h hp
    · exact t90 h hp
    · exact t91 h hp
    · exact t92 h hp
    · exact t93 h hp
    · exact t94 h hp
    · exact t101 h hp
    · exact t107 h hp
    · exact t108 h hp
    · exact t112 h hp
    · exact t113 h hp
    · exact t114 h hp
    · exact t115 h hp
    · exact t116 h hp
    · exact t117 h hp
    · exact t118 h hp
    · exact t119 h hp
    · exact t120 h hp
    · exact t121 h hp
    · exact t150 h hp
    · exact t153 hF hL h hp
    · exact t155 hF hL h hp
    · exact t159 hF hL h hp
    · exact t162 h hp
    · exact t164 h hp
    · exact t165 h hp
    · exact t166 hF hL h hp
    · exact t167 h hp
    · exact t168 h hp
    · exact t169 h hp
    · exact t170 h hp
    · exact t171 hF h hp
    · exact t172 hF h hp
    · exact t173 h hp
    · exact t174 h hp
    · exact t181 h hp
    · exact t182 h hp
    · exact t183 h hp
    · exact t184 h hp
    · exact t185 h hp
    · exact t186 h hp
    · exact t189 h hp
    · exact t220 hF h hp
    · exact t229 h hp
    · exact t230 h hp
    · exact t264 hF h hp
    · exact t307 h hp
    · exact t320 h hp
    · exact t321 hF h hp
    · exact t322 h hp
    · exact t323 h hp
    · exact t324 h hp
    · exact t325 h hp
    · exact t326 h hp
    · exact t327 h hp
    · exact t331 h hp
    · exact t332 h hp
    · exact t334 h hp
    · exact t336 h hp
    · exact t337 h hp
    · exact t338 hF h hp
    · exact t339 hF h hp
    · exact t343 hF h hp
    · exact t345 h hp
    · exact t352 h hp
    · exact t353 hF h hp
    · exact t356 hF h hp
    · exact t385 hF h hp
    · exact t390 hF h hp
  · have hnone : prog[(s.cpu k).pc]? = none := prog_none (by omega)
    rw [step_none hnone]; exact h

theorem T_init : T (init n) := by
  refine ⟨fun c => ?_, [], ?_, ?_, ?_, ?_, List.nodup_nil, ?_, ?_⟩
  · constructor <;> simp [keyG, tcls, awOf, init]
  · intro τ hb; simp [gM, init] at hb
  · intro τ; simp [gM, init]
  · intro τ; simp [gM, init]
  · simpa [gM, init] using (Chain.nil : Chain (Threads.Life.nx (gM tW (init n).g)) 0 [])
  · intro τ hτ; simp at hτ
  · intro τ _
    have hno : ∀ c : Fin n, ¬ heldK (tkey ((init n).cpu c)) τ := by
      intro c hc
      simp [heldK, firmK, tentK, keyG, tcls, init] at hc
    exact ⟨fun _ => by simp [quiet, gM, init], fun c hc => absurd (Or.inl hc) (hno c),
      fun c _ hc _ => absurd hc (hno c), fun hx => by simp at hx,
      fun c hc => absurd (Or.inr hc) (hno c),
      fun ha => by
        rcases ha with ha | ⟨c, hc⟩
        · simp [gM, init] at ha
        · exact absurd (Or.inr hc) (hno c)⟩

end Threads.Life2
