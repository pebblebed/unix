-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.life2_step_w1
import threads.life2_step_w2

/-!
# threads/life2_step.lean

The lifetime invariant's step theorem on threads/life2.lean's
program: `L2_step`, of every step, given of the state it leaves the
scheduler's facts (threads/life2_sched.lean) and the token (threads/
life2_tok.lean). No discipline is assumed of the step: where threads/
thread_life_step.lean's `L_step` takes `Allowed`, the cases take the
token. Of the 400 instructions 332 are threads/life2_inv.lean's
frame (`neutral_pc2`); the other 68 are a theorem each (threads/
life2_step_w1.lean, threads/life2_step_w2.lean).
-/

set_option warningAsError true

namespace Threads.Life2
open Model

variable {n : Nat} {s : Sys n} {k : Fin n} {v : Nat}

/-- **The lifetime invariant is kept by every step.** -/
theorem L2_step (hF : Sch2 s) (hT : T s) (h : L2 s) : L2 (step prog s k v) := by
  by_cases hlt : (s.cpu k).pc < 400
  · rcases coverN2 _ hlt with hN | hX
    · exact neutral_pc2 hN h
    simp only [Xpcs2, List.mem_cons, List.mem_nil_iff, or_false] at hX
    rcases hX with
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
      | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
      | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · exact s1 h hp
    · exact s3 hF h hp
    · exact s7 h hp
    · exact s20 h hp
    · exact s22 h hp
    · exact s23 h hp
    · exact s24 h hp
    · exact s25 h hp
    · exact s26 h hp
    · exact s27 h hp
    · exact s28 h hp
    · exact s29 h hp
    · exact s30 h hp
    · exact s31 h hp
    · exact s32 h hp
    · exact s33 h hp
    · exact s34 h hp
    · exact s35 h hp
    · exact s36 h hp
    · exact s37 h hp
    · exact s42 hF hT h hp
    · exact s51 hT h hp
    · exact s58 h hp
    · exact s59 h hp
    · exact s60 h hp
    · exact s61 h hp
    · exact s62 h hp
    · exact s63 h hp
    · exact s64 h hp
    · exact s65 h hp
    · exact s66 h hp
    · exact s67 h hp
    · exact s80 hT h hp
    · exact s150 h hp
    · exact s151 h hp
    · exact s152 hF h hp
    · exact s153 hF hT h hp
    · exact s154 h hp
    · exact s155 hF h hp
    · exact s156 hF h hp
    · exact s157 h hp
    · exact s158 h hp
    · exact s159 hF h hp
    · exact s160 hF h hp
    · exact s161 h hp
    · exact s164 hT h hp
    · exact s165 h hp
    · exact s167 h hp
    · exact s169 h hp
    · exact s170 hT h hp
    · exact s173 hT h hp
    · exact s174 h hp
    · exact s184 hT h hp
    · exact s185 h hp
    · exact s186 h hp
    · exact s189 h hp
    · exact s220 hF h hp
    · exact s264 hF h hp
    · exact s307 h hp
    · exact s337 hT h hp
    · exact s338 hF h hp
    · exact s339 hF h hp
    · exact s343 hF h hp
    · exact s345 h hp
    · exact s353 hF h hp
    · exact s356 hF h hp
    · exact s385 hF h hp
    · exact s390 hF h hp
  · have hnone : prog[(s.cpu k).pc]? = none := prog_none (by omega)
    rw [step_none hnone]; exact h

theorem L2_init : L2 (init n) := by
  unfold L2
  have hg : Threads.Life.gR (init n).g = fun _ _ => 0 := by
    funext w i; simp [Threads.Life.gR, init]
  rw [hg]
  refine ⟨fun c => ?_, Or.inl rfl, ?_, ?_, ⟨[], [], [], ?_⟩, ?_, ?_⟩
  · constructor <;> simp [key2, kpc2, pcc, rp2, Threads.Life.seenK, init]
  · simp [Threads.Life.holdK, key2, kpc2, pcc, rp2, init]
  · intro c c' hc; simp [Threads.Life.holdK, key2, kpc2, pcc, rp2, init] at hc
  · refine ⟨Chain.nil, Chain.nil, by simp, ?_, ?_, fun _ => rfl, ?_, ?_⟩
    · intro τ hτ; simp at hτ
    · intro c hc; simp [Threads.Life.takeK, key2, kpc2, pcc, rp2, init] at hc
    · intro c hc; simp [Threads.Life.preK, key2, kpc2, pcc, rp2, init] at hc
    · intro c hc; simp [Threads.Life.detK, key2, kpc2, pcc, rp2, init] at hc
  · intro τ hτ; simp at hτ
  · intro c; simp [key2, kpc2, pcc, lpc, phi, Scheduler.Whole2.phi, init]

end Threads.Life2
