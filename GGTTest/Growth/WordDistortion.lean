/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Examples.HeisenbergDistortion

/-!
# Testing subgroup distortion

**Sources.** [Druţu and Kapovich, Proposition 8.98](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=306)
and [Davis and Olshanskii, p. 239](https://ems.press/content/serial-article-files/29732#page=3).
We test the lower bound on the trivial group and the maximum on the centre.
-/

open Group.Generators IntegralHeisenberg

example : Int.unitStep.wordDistortion generators central central_injective 10 = 6 := by
  rw [central_wordDistortion]

example (r : ℕ) :
    letI : PseudoMetricSpace (Multiplicative ℤ) :=
      Int.unitStep.normedGroup.toSeminormedGroup.toPseudoMetricSpace
    let := generators.normedGroup
    Metric.distortion central r = ENNReal.ofReal ((r / 4 * ((r + 2) / 4) : ℕ) : ℝ) := by
  simpa only [central_wordDistortion] using
    Int.unitStep.distortion_eq_wordDistortion generators central central_injective r

section
variable {G H K ι κ τ : Type*} [Group G] [Group H] [Group K]
  [Finite ι] [Finite κ] [Finite τ]
  (P : Group.Generators G ι) (Q : Group.Generators H κ) (S : Group.Generators K τ)

example (f : G →* H) (hf : Function.Injective f) (g : H →* K) (hg : Function.Injective g)
    (r : ℕ) :
    P.wordDistortion S (g.comp f) (hg.comp hf) r ≤
      P.wordDistortion Q f hf (Q.wordDistortion S g hg r) :=
  P.wordDistortion_comp_le Q f hf S g hg r

example [Infinite G] (f : G →* H) (hf : Function.Injective f) [f.range.FiniteIndex] :
    ∃ c : ℕ, 0 < c ∧ ∀ r, r ≤ P.wordDistortion Q f hf (c * r) :=
  (P.wordDistortion_finiteIndex Q f hf).2

example [Finite G] (f : G →* H) (hf : Function.Injective f) :
    ¬ ∃ c : ℕ, 0 < c ∧ ∀ r, r ≤ c * P.wordDistortion Q f hf (c * r) := by
  rw [P.wordDistortion_lower_iff Q f hf]
  exact not_infinite_iff_finite.mpr inferInstance

example [Subsingleton G] :
    P.IsQuasiIsometricEmbedding P (MonoidHom.id G) ∧
    ∀ r, P.wordDistortion P (MonoidHom.id G) Function.injective_id r = 0 := by
  refine ⟨(P.isQuasiIsometry_id P).embedding, fun r ↦ ?_⟩
  obtain ⟨x, _, h⟩ := P.wordDistortion_max P (MonoidHom.id G) Function.injective_id r
  rw [← h, Subsingleton.elim x 1, wordLength_one]

end
