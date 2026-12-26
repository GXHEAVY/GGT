/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


public import GGT.Degree.FiniteIndex
public import GGT.Manifold.VolumeGrowth

/-!
# Growth under maps of nonzero degree

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Corollary 5.2.15](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=144).
Lift words to compare a group with its quotient, then apply the finite-index
estimate and the volume comparison. Orientations use top integral cohomology.
-/

public section

open Group Set Metric GrowthFunction

namespace Group.Generators

variable {G H ι κ : Type*} [Group G] [Group H] (P : Generators G ι) (Q : Generators H κ)
  [Finite ι] [Finite κ]

theorem wordGrowth_map_le (f : G →* H) (hf : Function.Surjective f) (r : ℕ) :
    (P.map f hf).wordGrowth r ≤ P.wordGrowth r := by
  have h : {y | (P.map f hf).wordLength y ≤ r} ⊆ f '' {x | P.wordLength x ≤ r} := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := ((P.map f hf).wordLength_le_iff y).mp hy
    refine ⟨P.wordProd w, (P.wordLength_wordProd_le w).trans hw, ?_⟩
    clear hw hy
    induction w with
    | nil => simp
    | cons a w ih =>
      obtain ⟨i, b⟩ := a
      cases b <;> simp [wordProd_cons, ih, map_val]
  exact (ncard_le_ncard h ((P.finite_wordBall _).image f)).trans
    (ncard_image_le (P.finite_wordBall _))

theorem growthLE_of_finiteIndex_range (f : G →* H) [f.range.FiniteIndex] :
    GrowthLE Q.wordGrowth P.wordGrowth := by
  let R := P.map f.rangeRestrict f.rangeRestrict_surjective
  have : f.range.subtype.range.FiniteIndex := by rw [Subgroup.range_subtype]; infer_instance
  obtain ⟨C, hc, h⟩ := Q.wordGrowth_le_of_finiteIndex R f.range.subtype Subtype.val_injective
  exact GrowthLE.of_bound (B := 0) P.wordGrowth_mono hc fun r ↦
    (h r).trans (Nat.mul_le_mul_left _ (P.wordGrowth_map_le _ f.rangeRestrict_surjective _))

end Group.Generators

namespace AlexanderSpanier.Orientation

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
  (A : Orientation X n) (B : Orientation Y n) (f : C(X, Y))
  [CompactSpace X] [LocallyPathConnectedSpace X] [PathConnectedSpace X] [T2Space Y]

theorem wordGrowthLE [PathConnectedSpace Y] (h : A.degree B f ≠ 0) {b : X} {c : Y}
    {ι κ : Type*} [Finite ι] [Finite κ] (P : Generators (FundamentalGroup X b) ι)
    (Q : Generators (FundamentalGroup Y c) κ) : GrowthLE Q.wordGrowth P.wordGrowth := by
  have := A.finiteIndex B f b h
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected c (f b)
  let R := Q.map e.toMonoidHom e.surjective
  obtain ⟨C, hc, ht⟩ := R.wordGrowth_le_of_injective Q e.toMonoidHom e.injective
  have hq : GrowthLE Q.wordGrowth R.wordGrowth :=
    GrowthLE.of_bound (B := 0) (M := 1) R.wordGrowth_mono hc (by simpa using ht)
  exact hq.trans (P.growthLE_of_finiteIndex_range R (FundamentalGroup.map f b)) P.wordGrowth_mono

variable {M N : Type*} [MetricSpace M] [MetricSpace N] [CompactSpace M] [CompactSpace N]
  [LocallyPathConnectedSpace M] [PathConnectedSpace M]

theorem ballVolumesLE (A : Orientation M n) (B : Orientation N n) (f : C(M, N))
    (h : A.degree B f ≠ 0) (U : RiemannianCover n M) (V : RiemannianCover n N)
    (x : U.space) (y : V.space) : V.ballVolumes y ≤ U.ballVolumes x := by
  let b := U.proj x
  obtain ⟨_, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.mp (U.fundamental_fg b)
  obtain ⟨_, ⟨Q⟩⟩ := fg_iff_nonempty_finite_generators.mp (V.fundamental_fg (f b))
  rw [← type_le_iff, V.ballVolumes_type y (f b) Q, U.ballVolumes_type x b P, type_le_iff,
    step_le_step]
  have := A.finiteIndex B f b h
  exact P.growthLE_of_finiteIndex_range Q (FundamentalGroup.map f b)

end AlexanderSpanier.Orientation
