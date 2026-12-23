/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.QuasiIsometry
public import GGT.Metric.BoundedMatching
public import GGT.Growth.FiniteIndexMetric

/-!
# Bi-Lipschitz bijections for nonamenable groups

**Source.** Kevin Whyte, [Theorem 2](https://arxiv.org/pdf/math/9704202#page=2).
Word metrics are uniformly discrete with separation one. We express both
inequalities using natural numbers, with no additive error.
-/

@[expose] public section

namespace Group.Generators

open MulAction

variable {G H ι κ : Type*} [Group G] [Group H] (P : Generators G ι) (Q : Generators H κ)

/-- The two chosen word metrics are bi-Lipschitz equivalent via this bijection. -/
def IsBilipschitz (e : G ≃ H) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ x y,
    Q.wordLength ((e x)⁻¹ * e y) ≤ C * P.wordLength (x⁻¹ * y) ∧
    P.wordLength (x⁻¹ * y) ≤ C * Q.wordLength ((e x)⁻¹ * e y)

theorem one_le_dist_of_ne :
    let := P.normedGroup
    ∀ x y : G, x ≠ y → 1 ≤ dist x y := by
  let := P.normedGroup
  dsimp only
  intro x y h
  have hp : (0 : ℝ) < P.wordLength (x⁻¹ * y) := dist_pos.mpr h
  have hp' : 0 < P.wordLength (x⁻¹ * y) := by exact_mod_cast hp
  change (1 : ℝ) ≤ P.wordLength (x⁻¹ * y)
  exact_mod_cast Nat.succ_le_of_lt hp'

variable [Finite ι] [Finite κ]

theorem IsQuasiIsometry.exists_bilipschitz_near {P : Generators G ι} {Q : Generators H κ}
    {f : G → H} (hf : P.IsQuasiIsometry Q f) (h : ¬ HasInvariantProbability G G) :
    ∃ (e : G ≃ H) (r : ℕ), P.IsBilipschitz Q e ∧
      ∀ x, Q.wordLength ((f x)⁻¹ * e x) ≤ r := by
  let := P.normedGroup
  let := Q.normedGroup
  have hd := Q.not_amenable_iff_metric_doubling.mp (mt hf.amenable_iff.mpr h)
  obtain ⟨e, K, L, r, hk, hl, he⟩ := Metric.QuasiIsometry.exists_bilipschitz_near (f := f)
    hf P.uniformlyLocallyFinite Q.uniformlyLocallyFinite hd zero_lt_one zero_lt_one
    P.one_le_dist_of_ne Q.one_le_dist_of_ne
  obtain ⟨C, hc⟩ := exists_nat_gt (max (K : ℝ) (L : ℝ))
  obtain ⟨R, hr⟩ := exists_nat_gt r
  have hK := (le_max_left _ _).trans_lt hc
  have hL := (le_max_right _ _).trans_lt hc
  have hC : 0 < (C : ℝ) := K.coe_nonneg.trans_lt hK
  refine ⟨e, R, ⟨C, by exact_mod_cast hC, fun x y ↦ ?_⟩, fun x ↦ ?_⟩
  · have hu : (Q.wordLength ((e x)⁻¹ * e y) : ℝ) ≤ C * (P.wordLength (x⁻¹ * y) : ℝ) :=
      (hk.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right hK.le dist_nonneg)
    have hv : (P.wordLength (x⁻¹ * y) : ℝ) ≤ C * (Q.wordLength ((e x)⁻¹ * e y) : ℝ) :=
      (hl.le_mul_dist x y).trans (mul_le_mul_of_nonneg_right hL.le dist_nonneg)
    exact_mod_cast And.intro hu hv
  · have hw : (Q.wordLength ((f x)⁻¹ * e x) : ℝ) ≤ R := (he x).trans hr.le
    exact_mod_cast hw

/-- In particular, a finite-index embedding of a nonamenable group can be
perturbed to hit every point exactly once. -/
theorem exists_bilipschitz_of_finiteIndex (f : G →* H) (hf : Function.Injective f)
    [f.range.FiniteIndex] (h : ¬ HasInvariantProbability G G) :
    ∃ (e : G ≃ H) (r : ℕ), P.IsBilipschitz Q e ∧
      ∀ x, Q.wordLength ((f x)⁻¹ * e x) ≤ r :=
  (P.isQuasiIsometry_of_finiteIndex Q f hf).exists_bilipschitz_near h

end Group.Generators
