/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


public import GGT.Degree.Growth
public import GGT.Manifold.HyperbolicGrowth

/-!
# Maps to hyperbolic manifolds

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Corollary 5.2.16](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=145).
The exponential growth argument requires dimension at least two.
We state that hypothesis explicitly.
-/

public section

open GrowthFunction Metric Group

/-- The exponential class is excluded by every polynomial upper bound. -/
theorem GrowthType.IsPolynomial.not_isExponential {t : GrowthType} (hp : t.IsPolynomial) :
    ¬ t.IsExponential := by
  obtain ⟨d, hd⟩ := (GrowthType.isPolynomial_iff t).mp hp
  intro he
  let P := IntLattice.cube d
  have h := IntLattice.cube_polynomialGrowth d
  rw [show t = exponential.type from he, ← h.growthType P.wordGrowth_mono] at hd
  exact h.subexponential.not_isExponential P.wordGrowth_mono P.wordGrowth_pos
    (le_antisymm (type_le_iff.mpr P.step_le_exponential) hd)

namespace AlexanderSpanier.Orientation

variable {M N : Type*} [MetricSpace M] [MetricSpace N] [CompactSpace M] [CompactSpace N]
  [LocallyPathConnectedSpace M] [PathConnectedSpace M] {n : ℕ}
  (A : Orientation M n) (B : Orientation N n)
  (U : RiemannianCover n M) (V : RiemannianCover n N)

theorem degree_zero_of_hyperbolic (hn : 2 ≤ n) (hv : V.IsHyperbolic) (x : U.space)
    (hx : ¬ (U.ballVolumes x).type.IsExponential) (f : C(M, N)) : A.degree B f = 0 := by
  by_contra h
  apply hx
  obtain ⟨y, _⟩ := V.cover.onto (f (U.proj x))
  apply le_antisymm (type_le_iff.mpr (U.ballVolumes_le_exponential x))
  exact (V.hyperbolic_exponential hn hv y).symm.le.trans
    (type_le_iff.mpr (A.ballVolumesLE B f h U V x y))

theorem no_nonzero_degree (hn : 2 ≤ n) (hv : V.IsHyperbolic) (x : U.space)
    (hx : (U.ballVolumes x).type.IsPolynomial ∨ (U.ballVolumes x).type.IsIntermediate) :
    ¬ ∃ f : C(M, N), A.degree B f ≠ 0 := by
  rintro ⟨f, hf⟩
  exact hf (A.degree_zero_of_hyperbolic B U V hn hv x
    (hx.elim (fun h ↦ h.not_isExponential) (fun h ↦ h.1)) f)

end AlexanderSpanier.Orientation
