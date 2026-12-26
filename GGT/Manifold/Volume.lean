/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Manifold.InverseChart
public import GGT.Manifold.ForwardChart
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Metric volume on a Riemannian manifold

**Sources.** Dong-Pyo Chi and Gabjin Yun, *Gromov-Hausdorff Topology and Its
Applications to Riemannian Manifolds*,
[§2.3, p. 42](https://rim.math.snu.ac.kr/data/file/Rim_LectureNotes/0f4265f3cb3b7b8d16f15702948b40ae_tAyf10Wb_067c3b7e61973929e5c733012226942fa36a340d.pdf#page=48)
identify Riemannian volume with normalised Hausdorff measure. We take this
metric definition for [Löh, Proposition 5.2.14](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=143).
We verify normalisation, local finiteness and positivity on open sets.
-/

@[expose] public section

noncomputable section

open Metric Manifold Bundle Set Module MeasureTheory
open scoped NNReal ENNReal Topology

namespace Metric

/-- The positive factor making the n-dimensional Hausdorff measure agree
with Lebesgue volume on Euclidean n-space. -/
def volumeFactor (n : ℕ) : ℝ≥0 :=
  Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n)))
    μH[finrank ℝ (EuclideanSpace ℝ (Fin n))]

theorem volumeFactor_pos (n : ℕ) : 0 < volumeFactor n :=
  Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _

/-- The metric definition of n-dimensional volume. -/
def riemannianVolume (n : ℕ) (M : Type*) [MetricSpace M] [MeasurableSpace M] [BorelSpace M] :
    Measure M := volumeFactor n • μH[(n : ℝ)]

theorem riemannianVolume_euclidean (n : ℕ) :
    riemannianVolume n (EuclideanSpace ℝ (Fin n)) = volume := by
  have h := Measure.isAddLeftInvariant_eq_smul (volume : Measure (EuclideanSpace ℝ (Fin n)))
    μH[finrank ℝ (EuclideanSpace ℝ (Fin n))]
  simpa [riemannianVolume, volumeFactor] using h.symm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 1 M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

include I in
theorem hausdorff_locallyFinite : IsLocallyFiniteMeasure (μH[finrank ℝ E] : Measure M) := by
  let := borel E
  let : BorelSpace E := ⟨rfl⟩
  constructor
  intro x
  obtain ⟨r, C, hr, hC⟩ := inverseChart_lipschitz I x
  let U := ball (extChartAt I x x) r ∩ range I
  have hu : (extChartAt I x).symm '' U ∈ 𝓝 x := by
    have ht : (extChartAt I x) ⁻¹' U ∈ 𝓝 x := by
      apply extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (by simp)
      unfold U
      rw [inter_comm]
      exact inter_mem_nhdsWithin _ (ball_mem_nhds _ hr)
    exact Filter.mem_of_superset (Filter.inter_mem ht (extChartAt_source_mem_nhds (I := I) x))
      fun y hy ↦ ⟨_, hy.1, (extChartAt I x).left_inv hy.2⟩
  have hf : (μH[finrank ℝ E] : Measure E) U < ∞ :=
    (measure_mono (inter_subset_left.trans ball_subset_closedBall)).trans_lt
      (isCompact_closedBall _ _).measure_lt_top
  refine ⟨_, hu, (hC.hausdorffMeasure_image_le (d := finrank ℝ E) (by positivity)).trans_lt ?_⟩
  rw [ENNReal.rpow_natCast]
  exact ENNReal.mul_lt_top (by finiteness) hf

include I in
theorem hausdorff_openPos [I.Boundaryless] :
    Measure.IsOpenPosMeasure (μH[finrank ℝ E] : Measure M) := by
  let := borel E
  let : BorelSpace E := ⟨rfl⟩
  constructor
  rintro U ho ⟨x, hx⟩ he
  obtain ⟨r, K, hr, hk⟩ := forwardChart_lipschitz I x
  have ht : ball x r ∩ U ∈ 𝓝 x := Filter.inter_mem (ball_mem_nhds _ hr) (ho.mem_nhds hx)
  have hn := extChartAt_image_nhds_mem_nhds_of_boundaryless (I := I) ht
  have hp := Measure.measure_pos_of_mem_nhds (μH[finrank ℝ E] : Measure E) hn
  have hm := (hk.mono (inter_subset_left (t := U))).hausdorffMeasure_image_le
    (d := finrank ℝ E) (by positivity)
  rw [measure_mono_null inter_subset_right he, mul_zero] at hm
  exact hp.not_ge hm

include I in
theorem riemannianVolume_locallyFinite_openPos [I.Boundaryless] :
    IsLocallyFiniteMeasure (riemannianVolume (finrank ℝ E) M) ∧
      Measure.IsOpenPosMeasure (riemannianVolume (finrank ℝ E) M) := by
  have := hausdorff_locallyFinite I M
  have := hausdorff_openPos I M
  unfold riemannianVolume
  exact ⟨inferInstance, Measure.isOpenPosMeasure_smul _ (ENNReal.coe_ne_zero.mpr
    (volumeFactor_pos _).ne')⟩

end Metric
