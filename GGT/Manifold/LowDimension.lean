/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


public import GGT.Manifold.VolumeGrowth

/-!
# The hyperbolic point and line

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Definition 4.4.11](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=119)
and [Corollary 5.2.16](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=145).
Under the universal-cover definition the two lowest dimensions are also
flat. On the vertical line logarithmic height is a Euclidean coordinate.
-/

@[expose] public section

noncomputable section

namespace Metric

open Group Real Bundle

def hyperbolicPoint : HyperbolicSpace 0 ≃ᵢ EuclideanSpace ℝ (Fin 0) := by
  let e := Equiv.ofUnique Unit (EuclideanSpace ℝ (Fin 0))
  refine ⟨e, Isometry.of_dist_eq fun x y ↦ ?_⟩
  have : Subsingleton (HyperbolicSpace 0) := inferInstanceAs (Subsingleton Unit)
  rw [Subsingleton.elim x y, dist_self, dist_self]

def logHeight : HalfSpace (EuclideanSpace ℝ (Fin 0)) ≃ᵢ ℝ where
  toFun x := log x.height
  invFun t := ⟨0, exp t, exp_pos _⟩
  left_inv x := HalfSpace.ext (Subsingleton.elim _ _) (exp_log x.pos)
  right_inv := log_exp
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    have h : (HalfSpace.project x.base x).re = (HalfSpace.project x.base y).re := by
      change dist x.base x.base = dist y.base x.base
      rw [Subsingleton.elim x.base y.base]
    exact (UpperHalfPlane.dist_of_re_eq h).symm

def euclideanLine : ℝ ≃ᵢ EuclideanSpace ℝ (Fin 1) where
  toFun := fun x ↦ (PiLp.single 2 (0 : Fin 1) x : EuclideanSpace ℝ (Fin 1))
  invFun x := x 0
  left_inv t := by simp
  right_inv x := by
    ext i
    rw [Subsingleton.elim i 0]
    simp
  isometry_toFun := by
    change Isometry (fun x : ℝ ↦ (PiLp.single 2 (0 : Fin 1) x : EuclideanSpace ℝ (Fin 1)))
    apply Isometry.of_dist_eq
    intro x y
    simp

def hyperbolicLine : HyperbolicSpace 1 ≃ᵢ EuclideanSpace ℝ (Fin 1) :=
  logHeight.trans euclideanLine

namespace RiemannianCover

variable {M : Type*} [MetricSpace M] {n : ℕ} (C : RiemannianCover n M)

theorem flat_of_hyperbolic_low (hn : n ≤ 1) (h : C.IsHyperbolic) : C.IsFlat := by
  obtain ⟨e⟩ := h
  interval_cases n
  · exact ⟨e.trans hyperbolicPoint⟩
  · exact ⟨e.trans hyperbolicLine⟩

theorem flat_growth [CompactSpace M] (h : C.IsFlat) (x : C.space) :
    (C.ballVolumes x).type = (GrowthFunction.monomial n).type := by
  let b := C.proj x
  obtain ⟨_, _, P, Q, _, hq⟩ := (C.flat_comparison h b).2
  let := (IntLattice.cube n).fg
  rw [C.ballVolumes_type x b P]
  exact ((GrowthFunction.step_type_eq_iff _ _).mpr (P.growthEquiv_of_quasiIsometry Q hq)).trans
    (Q.growthType_eq.symm.trans ((IntLattice.cube n).growthType_eq.trans
      ((IntLattice.cube_polynomialGrowth n).growthType (IntLattice.cube n).wordGrowth_mono)))

/-- The identity projection in dimension zero. -/
def point : RiemannianCover.{0, 0} 0 (EuclideanSpace ℝ (Fin 0)) where
  space := EuclideanSpace ℝ (Fin 0)
  continuousBundle := by
    let g := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 0))).toContinuousRiemannianMetric
    exact ⟨⟨g.inner, g.continuous, fun _ _ _ ↦ rfl⟩⟩
  proj := id
  cover := ⟨IsCoveringMap.of_discreteTopology _, Function.surjective_id, inferInstance,
    fun _ ↦ ⟨Set.univ, isOpen_univ, trivial, fun _ _ _ _ ↦ rfl⟩⟩

theorem point_hyperbolic : point.IsHyperbolic := ⟨hyperbolicPoint.symm⟩

end RiemannianCover

end Metric
