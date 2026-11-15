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
token. Of the 439 instructions 371 are threads/life2_inv.lean's
frame (`neutral_pc2`); the other 68 are a theorem each (threads/
life2_step_w1.lean, threads/life2_step_w2.lean).
-/

set_option warningAsError true

namespace Threads.Life2
open Model

variable {n : Nat} {s : Sys n} {k : Fin n} {v : Nat}

/-- **The lifetime invariant is kept by every step.** -/
theorem L2_step (hF : Sch2 s) (hT : T s) (h : L2 s) : L2 (step prog s k v) := by
  by_cases hlt : (s.cpu k).pc < 439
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
    · exact s69 h hp
    · exact s70 h hp
    · exact s71 h hp
    · exact s72 h hp
    · exact s73 h hp
    · exact s74 h hp
    · exact s75 h hp
    · exact s76 h hp
    · exact s77 h hp
    · exact s78 h hp
    · exact s105 hT h hp
    · exact s189 h hp
    · exact s190 h hp
    · exact s191 hF h hp
    · exact s192 hF hT h hp
    · exact s193 h hp
    · exact s194 hF h hp
    · exact s195 hF h hp
    · exact s196 h hp
    · exact s197 h hp
    · exact s198 hF h hp
    · exact s199 hF h hp
    · exact s200 h hp
    · exact s203 hT h hp
    · exact s204 h hp
    · exact s206 h hp
    · exact s208 h hp
    · exact s209 hT h hp
    · exact s212 hT h hp
    · exact s213 h hp
    · exact s223 hT h hp
    · exact s224 h hp
    · exact s225 h hp
    · exact s228 h hp
    · exact s259 hF h hp
    · exact s303 hF h hp
    · exact s346 h hp
    · exact s376 hT h hp
    · exact s377 hF h hp
    · exact s378 hF h hp
    · exact s382 hF h hp
    · exact s384 h hp
    · exact s392 hF h hp
    · exact s395 hF h hp
    · exact s424 hF h hp
    · exact s429 hF h hp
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
