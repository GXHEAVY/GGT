/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.Fibres
public import GGT.Metric.QuasiIsometry

/-!
# Counting points under a quasi-isometric embedding

**Source.** Clara Löh, *Geometric Group Theory*,
[Prop. 5.2.4](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=139).
We isolate the metric argument. It only uses uniform bounds on fixed-radius balls
in the source and finiteness of the target balls being counted.
-/

@[expose] public section

namespace Metric.QuasiIsometricEmbedding

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y}

/-- The same constant controls image balls and diameters of fibres. -/
theorem ball_bounds (hf : QuasiIsometricEmbedding f) :
    ∃ C : ℕ, 0 < C ∧ (∀ x (r : ℕ), Set.MapsTo f (closedBall x r)
      (closedBall (f x) (↑(C * r + C : ℕ)))) ∧
      ∀ x y, f x = f y → dist x y ≤ C := by
  obtain ⟨C, hC, h⟩ := hf.nat_bounds
  refine ⟨C, hC, fun x r y hy ↦ ?_, fun x y he ↦ ?_⟩
  · rw [mem_closedBall, Nat.cast_add, Nat.cast_mul]
    exact (h y x).1.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) (Nat.cast_nonneg _)) _)
  · simpa [he] using (h x y).2

/-- A quasi-isometric embedding gives a uniform comparison of ball counts,
centred at a point and its actual image. -/
theorem ncard_closedBall_le (hf : QuasiIsometricEmbedding f)
    (fin : ∀ (x : X) (r : ℕ), (closedBall x r).Finite)
    (bound : ∀ r : ℕ, ∃ M : ℕ, ∀ x : X, (closedBall x r).ncard ≤ M)
    (target : ∀ (y : Y) (r : ℕ), (closedBall y r).Finite) :
    ∃ C M : ℕ, 0 < C ∧ 0 < M ∧ ∀ (x : X) (r : ℕ),
      (closedBall x r).ncard ≤ M * (closedBall (f x) (↑(C * r + C : ℕ))).ncard := by
  obtain ⟨C, hC, him, hdiam⟩ := hf.ball_bounds
  obtain ⟨M, hM⟩ := bound C
  refine ⟨C, M + 1, hC, Nat.succ_pos _, fun x r ↦
    (him x r).ncard_le_mul_of_fibres (fin x r) (target _ _) ?_⟩
  intro y _
  by_cases hy : ∃ z, f z = y
  · obtain ⟨z, rfl⟩ := hy
    refine (Set.ncard_le_ncard ?_
      (fin z C)).trans (Nat.le_succ_of_le (hM z))
    exact fun w hw ↦ mem_closedBall.mpr (hdiam w z hw.2)
  · push Not at hy
    simp [hy]

end Metric.QuasiIsometricEmbedding
