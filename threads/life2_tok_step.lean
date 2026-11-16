-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.life2_tok_w1
import threads.life2_tok_w2

/-!
# threads/life2_tok_step.lean

The token's step theorem (threads/life2_tok.lean): `T_step`, of every
step of threads/life2.lean's program, given of the state it leaves
the scheduler's facts (threads/life2_sched.lean), the lifetime
invariant (threads/life2_inv.lean) and the cache's lock (threads/
life2_cache.lean). Of the 449 instructions 359 write no word and no
local the token reads and stay in their pc's classes (`tTbl`, a check
of the program's text); the other 90 are a theorem each (threads/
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
  [1, 3, 7, 8, 9, 10, 20, 27, 29, 38, 42, 50, 51, 52, 69, 79, 101, 102, 103, 104, 105, 115, 116,
   117, 118, 119, 137, 140, 146, 147, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 189, 192,
   194, 198, 201, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 220, 221, 222, 223, 224,
   225, 228, 259, 268, 269, 308, 356, 369, 370, 371, 372, 373, 374, 375, 376, 380, 381, 383, 385,
   386, 387, 388, 392, 394, 401, 402, 405, 434, 439]

def tN : List Nat := (List.range 449).filter (fun p => !tX.contains p)

set_option maxRecDepth 100000 in
/-- The list is exactly what evaluation leaves: 90 pcs. -/
theorem t_left : tLeft = tX := by decide +kernel

set_option maxRecDepth 100000 in
theorem tTbl : allAtG (neutralG tcls tW tL) tN = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem tCover : ∀ p, p < 449 → p ∈ tN ∨ p ∈ tX := by decide +kernel

/-- **The token's invariant is kept by every step.** -/
theorem T_step (hF : Sch2 s) (hL : L2 s) (hC : CL s) (h : T s) : T (step prog s k v) := by
  by_cases hlt : (s.cpu k).pc < 449
  · rcases tCover _ hlt with hN | hX
    · obtain ⟨ins, hins, hn⟩ := allAtG_mem tTbl hN
      obtain ⟨hg, hk⟩ := neutralG_frame (s := s) (k := k) (v := v) hins hn
      unfold T at h ⊢
      rw [hg, funext hk]; exact h
    simp only [tX, List.mem_cons, List.mem_nil_iff, or_false] at hX
    rcases hX with
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
      | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
      | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
      | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
      | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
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
    · exact t69 h hp
    · exact t79 h hp
    · exact t101 h hp
    · exact t102 h hp
    · exact t103 h hp
    · exact t104 hC h hp
    · exact t105 hC h hp
    · exact t115 h hp
    · exact t116 h hp
    · exact t117 h hp
    · exact t118 h hp
    · exact t119 h hp
    · exact t137 h hp
    · exact t140 h hp
    · exact t146 h hp
    · exact t147 h hp
    · exact t151 h hp
    · exact t152 h hp
    · exact t153 h hp
    · exact t154 h hp
    · exact t155 h hp
    · exact t156 h hp
    · exact t157 h hp
    · exact t158 h hp
    · exact t159 h hp
    · exact t160 h hp
    · exact t189 h hp
    · exact t192 hF hL h hp
    · exact t194 hF hL h hp
    · exact t198 hF hL h hp
    · exact t201 h hp
    · exact t203 h hp
    · exact t204 h hp
    · exact t205 hF hL h hp
    · exact t206 h hp
    · exact t207 h hp
    · exact t208 h hp
    · exact t209 h hp
    · exact t210 hF h hp
    · exact t211 hF h hp
    · exact t212 h hp
    · exact t213 h hp
    · exact t220 h hp
    · exact t221 h hp
    · exact t222 h hp
    · exact t223 h hp
    · exact t224 h hp
    · exact t225 h hp
    · exact t228 h hp
    · exact t259 hF h hp
    · exact t268 h hp
    · exact t269 h hp
    · exact t308 hF h hp
    · exact t356 h hp
    · exact t369 h hp
    · exact t370 hF h hp
    · exact t371 h hp
    · exact t372 h hp
    · exact t373 h hp
    · exact t374 h hp
    · exact t375 h hp
    · exact t376 h hp
    · exact t380 h hp
    · exact t381 h hp
    · exact t383 h hp
    · exact t385 h hp
    · exact t386 h hp
    · exact t387 hF h hp
    · exact t388 hF h hp
    · exact t392 hF h hp
    · exact t394 h hp
    · exact t401 h hp
    · exact t402 hF h hp
    · exact t405 hF h hp
    · exact t434 hF h hp
    · exact t439 hF h hp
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
