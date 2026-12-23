/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.Degree
public import GGT.Metric.BallGrowth

/-!
# Growth of quasi-isometric groups

**Source.** Clara Löh, *Geometric Group Theory*,
[Prop. 5.2.4](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=139)
and [Cor. 5.2.6](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=140).
We apply the metric comparison at the identity and translate the image ball back
to the identity in the target. The map may be arbitrary on the identity.
-/

@[expose] public section

namespace Group.Generators

open Metric Set

variable {G H ι κ : Type*} [Group G] [Group H] (P : Generators G ι) (Q : Generators H κ)

/-- The two word metrics are determined by the generating families, including when
the domain and codomain have the same underlying group. -/
def IsQuasiIsometricEmbedding (f : G → H) : Prop :=
  let := P.normedGroup
  let := Q.normedGroup
  Metric.QuasiIsometricEmbedding f

/-- A quasi-isometry for the specified word metrics. -/
def IsQuasiIsometry (f : G → H) : Prop :=
  let := P.normedGroup
  let := Q.normedGroup
  Metric.QuasiIsometry f

/-- Natural-number bounds with the chosen word metrics made explicit. -/
theorem IsQuasiIsometricEmbedding.wordLength_bounds {P : Generators G ι} {Q : Generators H κ}
    {f : G → H} (hf : P.IsQuasiIsometricEmbedding Q f) :
    ∃ C : ℕ, 0 < C ∧ ∀ x y,
      Q.wordLength ((f x)⁻¹ * f y) ≤ C * P.wordLength (x⁻¹ * y) + C ∧
      P.wordLength (x⁻¹ * y) ≤ C * Q.wordLength ((f x)⁻¹ * f y) + C := by
  let := P.normedGroup
  let := Q.normedGroup
  obtain ⟨C, hc, h⟩ := Metric.QuasiIsometricEmbedding.nat_bounds (f := f) hf
  refine ⟨C, hc, fun x y ↦ ?_⟩
  have he : (Q.wordLength ((f x)⁻¹ * f y) : ℝ) ≤ C * (P.wordLength (x⁻¹ * y) : ℝ) + C ∧
      (P.wordLength (x⁻¹ * y) : ℝ) ≤ C * (Q.wordLength ((f x)⁻¹ * f y) : ℝ) + C := h x y
  exact_mod_cast he

variable {K τ : Type*} [Group K] {S : Generators K τ}

theorem IsQuasiIsometry.embedding {P : Generators G ι} {Q : Generators H κ}
    {f : G → H} (hf : P.IsQuasiIsometry Q f) : P.IsQuasiIsometricEmbedding Q f := hf.1

theorem IsQuasiIsometricEmbedding.comp {P : Generators G ι} {Q : Generators H κ}
    {f : G → H} {g : H → K} (hg : Q.IsQuasiIsometricEmbedding S g)
    (hf : P.IsQuasiIsometricEmbedding Q f) : P.IsQuasiIsometricEmbedding S (g ∘ f) := by
  let := P.normedGroup
  let := Q.normedGroup
  let := S.normedGroup
  exact Metric.QuasiIsometricEmbedding.comp (g := g) (f := f) hg hf

theorem IsQuasiIsometry.comp {P : Generators G ι} {Q : Generators H κ}
    {f : G → H} {g : H → K} (hg : Q.IsQuasiIsometry S g)
    (hf : P.IsQuasiIsometry Q f) : P.IsQuasiIsometry S (g ∘ f) := by
  let := P.normedGroup
  let := Q.normedGroup
  let := S.normedGroup
  exact Metric.QuasiIsometry.comp (g := g) (f := f) hg hf

theorem IsQuasiIsometry.exists_inverse {P : Generators G ι} {Q : Generators H κ}
    {f : G → H} (hf : P.IsQuasiIsometry Q f) : ∃ u, Q.IsQuasiIsometry P u := by
  let := P.normedGroup
  let := Q.normedGroup
  obtain ⟨u, hu, _⟩ := Metric.QuasiIsometry.exists_quasiInverse (f := f) hf
  exact ⟨u, hu⟩

/-- An elementary criterion that only involves integer word lengths. -/
theorem isQuasiIsometry_of_bounds (f : G → H) {C R : ℕ} (hC : 0 < C)
    (h : ∀ x y, Q.wordLength ((f x)⁻¹ * f y) ≤ C * P.wordLength (x⁻¹ * y) + R ∧
      P.wordLength (x⁻¹ * y) ≤ C * Q.wordLength ((f x)⁻¹ * f y) + R)
    (hd : ∀ y, ∃ x, Q.wordLength ((f x)⁻¹ * y) ≤ R) : P.IsQuasiIsometry Q f := by
  let := P.normedGroup
  let := Q.normedGroup
  refine ⟨⟨C, R, by exact_mod_cast (show 1 ≤ C from hC), by positivity, fun x y ↦ ?_⟩,
    R, by positivity, fun y ↦ ?_⟩
  · change (Q.wordLength ((f x)⁻¹ * f y) : ℝ) ≤ C * (P.wordLength (x⁻¹ * y) : ℝ) + R ∧
      (P.wordLength (x⁻¹ * y) : ℝ) ≤ C * (Q.wordLength ((f x)⁻¹ * f y) : ℝ) + R
    exact_mod_cast h x y
  · obtain ⟨x, hx⟩ := hd y
    exact ⟨x, Nat.cast_le.mpr hx⟩

/-- Any map between finite groups has bounded distortion and coarsely dense image. -/
theorem isQuasiIsometry_of_finite [Finite G] [Finite H] (f : G → H) :
    P.IsQuasiIsometry Q f := by
  obtain ⟨a, ha⟩ := (Set.finite_range P.wordLength).bddAbove
  obtain ⟨b, hb⟩ := (Set.finite_range Q.wordLength).bddAbove
  have hp (x : G) : P.wordLength x ≤ max a b := (ha (Set.mem_range_self x)).trans (le_max_left _ _)
  have hq (y : H) : Q.wordLength y ≤ max a b := (hb (Set.mem_range_self y)).trans (le_max_right _ _)
  exact P.isQuasiIsometry_of_bounds Q f (R := max a b) Nat.one_pos
    (fun _ _ ↦ ⟨Nat.le_add_left_of_le (hq _), Nat.le_add_left_of_le (hp _)⟩)
    (fun _ ↦ ⟨1, hq _⟩)

theorem word_closedBall_eq_image (x : G) (r : ℕ) :
    let := P.normedGroup
    closedBall x r = (x * ·) '' {g | P.wordLength g ≤ r} := by
  let := P.normedGroup
  ext y
  rw [mem_closedBall, dist_comm]
  change (P.wordLength (x⁻¹ * y) : ℝ) ≤ r ↔ _
  rw [Nat.cast_le]
  constructor
  · exact fun h ↦ ⟨_, h, mul_inv_cancel_left x y⟩
  · rintro ⟨z, hz, rfl⟩
    rwa [inv_mul_cancel_left]

theorem ncard_word_closedBall (x : G) (r : ℕ) :
    let := P.normedGroup
    (closedBall x r).ncard = P.wordGrowth r := by
  dsimp only
  rw [P.word_closedBall_eq_image]
  exact ncard_image_of_injective _ (Equiv.mulLeft x).injective

variable [Finite ι] [Finite κ]

theorem finite_word_closedBall (x : G) (r : ℕ) :
    let := P.normedGroup
    (closedBall x r).Finite := by
  dsimp only
  rw [P.word_closedBall_eq_image]
  exact (P.finite_wordBall _).image _

/-- A quasi-isometric embedding suffices for the one-sided growth comparison. -/
theorem growthLE_of_quasiIsometricEmbedding {f : G → H} (hf : P.IsQuasiIsometricEmbedding Q f) :
    GrowthLE P.wordGrowth Q.wordGrowth := by
  let := P.normedGroup
  let := Q.normedGroup
  obtain ⟨C, M, hC, _, h⟩ := Metric.QuasiIsometricEmbedding.ncard_closedBall_le
    (f := f) hf P.finite_word_closedBall
    (fun r ↦ ⟨P.wordGrowth r, fun x ↦ (P.ncard_word_closedBall x r).le⟩)
    Q.finite_word_closedBall
  refine GrowthLE.of_bound Q.wordGrowth_mono (M := M) (B := C) hC fun r ↦ ?_
  simpa only [P.ncard_word_closedBall, Q.ncard_word_closedBall] using h 1 r

theorem growthEquiv_of_quasiIsometry {f : G → H} (hf : P.IsQuasiIsometry Q f) :
    GrowthEquiv P.wordGrowth Q.wordGrowth := by
  let := P.normedGroup
  let := Q.normedGroup
  obtain ⟨u, hu, _⟩ := Metric.QuasiIsometry.exists_quasiInverse (f := f) hf
  exact ⟨P.growthLE_of_quasiIsometricEmbedding Q (f := f) hf.1,
    Q.growthLE_of_quasiIsometricEmbedding P (f := u) hu.1⟩

theorem polynomialGrowth_iff_of_quasiIsometry {f : G → H} (hf : P.IsQuasiIsometry Q f) (d : ℕ) :
    HasPolynomialGrowthOfDegree P.wordGrowth d ↔ HasPolynomialGrowthOfDegree Q.wordGrowth d := by
  have h := P.growthEquiv_of_quasiIsometry Q hf
  exact ⟨h.polynomialGrowth P.wordGrowth_mono P.wordGrowth_pos Q.wordGrowth_mono Q.wordGrowth_pos,
    h.symm.polynomialGrowth Q.wordGrowth_mono Q.wordGrowth_pos P.wordGrowth_mono P.wordGrowth_pos⟩

theorem subexponential_iff_of_quasiIsometry {f : G → H} (hf : P.IsQuasiIsometry Q f) :
    HasSubexponentialGrowth P.wordGrowth ↔ HasSubexponentialGrowth Q.wordGrowth := by
  have h := P.growthEquiv_of_quasiIsometry Q hf
  exact ⟨h.2.subexponential P.wordGrowth_mono P.wordGrowth_pos,
    h.1.subexponential Q.wordGrowth_mono Q.wordGrowth_pos⟩

theorem isQuasiIsometry_id (S : Generators G κ) : P.IsQuasiIsometry S id := by
  obtain ⟨C, hC, h⟩ := P.exists_wordLength_comparison S
  apply P.isQuasiIsometry_of_bounds S id (R := 0) hC
  · exact fun x y ↦ h (x⁻¹ * y)
  · exact fun y ↦ ⟨y, by simp⟩

end Group.Generators
