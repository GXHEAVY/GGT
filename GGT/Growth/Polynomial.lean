/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.FiniteIndex

/-!
# Polynomial growth of a specified degree

**Source.** Clara Löh, *Geometric Group Theory*,
§5.2, Examples 5.2.2
and [5.2.7](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=140).
For the polynomial case we give two-sided bounds at every positive integer radius.
The lower constant is the reciprocal of a positive integer.
-/

@[expose] public section

open Filter

/-- The count lies between `r ^ d / a` and `b * r ^ d` for all positive radii.
The lower bound is written without division, so rounding does not weaken it. -/
def HasPolynomialGrowthOfDegree (v : ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ∀ r : ℕ, 0 < r → r ^ d ≤ a * v r ∧ v r ≤ b * r ^ d

namespace HasPolynomialGrowthOfDegree

variable {v w : ℕ → ℕ} {d : ℕ}

theorem subexponential (h : HasPolynomialGrowthOfDegree v d) :
    HasSubexponentialGrowth v := by
  obtain ⟨_, b, _, _, hb⟩ := h
  exact .of_polynomial_bound b d ((eventually_ge_atTop 1).mono fun n hn ↦ (hb n hn).2)

/-- Transfer the degree through two comparisons with rescaled radii.
Positivity handles small radii where integer division would give zero. -/
theorem of_comparison (hv : HasPolynomialGrowthOfDegree v d)
    (hmono : Monotone w) (hpos : ∀ n, 0 < w n)
    {A B C D : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (lower : ∀ r, v r ≤ A * w (B * r)) (upper : ∀ r, w r ≤ C * v (D * r)) :
    HasPolynomialGrowthOfDegree w d := by
  obtain ⟨a, b, ha, hb, h⟩ := hv
  refine ⟨(2 * B) ^ d * (a * A), C * (b * D ^ d), by positivity, by positivity, ?_⟩
  intro r hr
  constructor
  · rw [Nat.mul_assoc]
    by_cases hBr : B ≤ r
    · have hm := Nat.div_pos hBr hB
      have hscale : r ≤ 2 * B * (r / B) := by
        rw [Nat.mul_assoc, two_mul]
        have := Nat.mod_add_div r B
        have := Nat.mod_lt r hB
        have := Nat.le_mul_of_pos_right B hm
        omega
      have hvw := (lower (r / B)).trans (Nat.mul_le_mul_left A
        (hmono (Nat.mul_div_le r B)))
      refine (Nat.pow_le_pow_left hscale d).trans ?_
      rw [mul_pow, Nat.mul_assoc a]
      exact Nat.mul_le_mul_left _ ((h _ hm).1.trans (Nat.mul_le_mul_left a hvw))
    · exact (Nat.pow_le_pow_left (show r ≤ 2 * B by omega) d).trans
        (Nat.le_mul_of_pos_right _ (by have := hpos r; positivity))
  · have hu := (upper r).trans (Nat.mul_le_mul_left C (h _ (Nat.mul_pos hD hr)).2)
    simpa only [mul_pow, Nat.mul_assoc] using hu

end HasPolynomialGrowthOfDegree

namespace Group.Generators

variable {G H ι κ : Type*} [Group G] [Group H] [Finite ι] [Finite κ]
  (P : Generators G ι) (Q : Generators H κ)

/-- Passing to a finite-index subgroup preserves both bounds with the same degree. -/
theorem polynomialGrowth_iff_of_finiteIndex (f : H →* G) (hf : Function.Injective f)
    [f.range.FiniteIndex] (d : ℕ) :
    HasPolynomialGrowthOfDegree P.wordGrowth d ↔ HasPolynomialGrowthOfDegree Q.wordGrowth d := by
  obtain ⟨a, ha, h⟩ := P.wordGrowth_le_of_injective Q f hf
  obtain ⟨b, hb, k⟩ := P.wordGrowth_le_of_finiteIndex Q f hf
  have h' : ∀ r, Q.wordGrowth r ≤ 1 * P.wordGrowth (a * r) := by simpa using h
  have hi := f.range.index_pos
  exact ⟨fun hv ↦ hv.of_comparison Q.wordGrowth_mono Q.wordGrowth_pos hi hb Nat.one_pos ha k h',
    fun hv ↦ hv.of_comparison P.wordGrowth_mono P.wordGrowth_pos Nat.one_pos ha hi hb h' k⟩

end Group.Generators
