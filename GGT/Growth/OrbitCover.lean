/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.General
public import GGT.GroupAction.TopologicalCoupling
public import GGT.GroupAction.MetricSvarcMilnor
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Covering metric balls by translates

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Proposition 5.2.14](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=143).
Use a compact set of orbit representatives in the covering estimate. This
proves compactness of closed balls at the same time.
-/

@[expose] public section

noncomputable section

open Group Set Metric MeasureTheory
open scoped NNReal ENNReal Pointwise

namespace GrowthFunction

/-- Allow independent real constants for rescaling radii and volumes. -/
theorem of_affine_bound {f g : GrowthFunction} (A B C : ℝ)
    (h : ∀ r s : ℝ≥0, A * r + B ≤ (s : ℝ) → (f r : ℝ) ≤ C * g s) : f ≤ g := by
  let a : ℝ≥0 := ⟨max 1 (max A C), by positivity⟩
  let b : ℝ≥0 := ⟨max 1 B, by positivity⟩
  have hA : A ≤ a := (le_max_left _ _).trans (le_max_right _ _)
  have hC : C ≤ a := (le_max_right _ _).trans (le_max_right _ _)
  have hB : B ≤ b := le_max_right _ _
  refine ⟨a, b, show (0 : ℝ) < a from lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    show (0 : ℝ) < b from lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun r ↦ ?_⟩
  apply NNReal.coe_le_coe.mp
  refine (h r (a * r + b) (add_le_add (mul_le_mul_of_nonneg_right hA r.coe_nonneg) hB)).trans ?_
  exact (mul_le_mul_of_nonneg_right hC (g _).coe_nonneg).trans (le_add_of_nonneg_right b.coe_nonneg)

end GrowthFunction

namespace Metric

variable {X G ι : Type*} [MetricSpace X] [Group G] [MulAction G X] [IsIsometricSMul G X]
  (P : Generators G ι) [Finite ι] (x : X)

/-- A word ball with real radius. -/
def wordFinset (r : ℝ≥0) : Finset G := (P.finite_wordBall ⌊(r : ℝ)⌋₊).toFinset

theorem mem_wordFinset (r : ℝ≥0) (g : G) :
    g ∈ wordFinset P r ↔ (P.wordLength g : ℝ) ≤ r := by
  rw [wordFinset, Set.Finite.mem_toFinset, mem_ofPred, Nat.le_floor_iff r.coe_nonneg]

theorem card_wordFinset (r : ℝ≥0) :
    ((wordFinset P r).card : ℝ) = GrowthFunction.step P.wordGrowth_mono r := by
  simp [GrowthFunction.step, Generators.wordGrowth, ncard_eq_toFinset_card _ (P.finite_wordBall _),
    wordFinset]

/-- A quasi-isometric orbit map and a compact domain control the translating elements. -/
theorem orbit_cover [LocallyCompactSpace X] [CompactSpace (MulAction.orbitRel.Quotient G X)]
    (h : P.QuasiIsometryTo (fun g : G ↦ g • x)) :
    ∃ (K : Set X) (A B : ℝ), IsCompact K ∧ ∀ r s : ℝ≥0, A * r + B ≤ (s : ℝ) →
      closedBall x r ⊆ ⋃ g ∈ wordFinset P s, g • K := by
  obtain ⟨K, hk, hm⟩ := MulAction.exists_compact_meeting_orbits G X
  obtain ⟨D, hd⟩ := hk.isBounded.subset_closedBall x
  obtain ⟨⟨A, B, ha, _, he⟩, _⟩ := h
  refine ⟨K, A, A * D + B, hk, fun r s hs y hy ↦ ?_⟩
  obtain ⟨g, hg⟩ := hm y
  have ht : dist x (g⁻¹ • x) ≤ r + D := by
    refine (dist_triangle _ y _).trans (add_le_add ((dist_comm _ _).trans_le hy) ?_)
    rw [← dist_smul g, smul_inv_smul]
    exact hd hg
  refine mem_iUnion₂.mpr ⟨g⁻¹, (mem_wordFinset P _ _).mpr ?_, g • y, hg, inv_smul_smul _ _⟩
  have hi := (he 1 g⁻¹).2
  change (P.wordLength ((1 : G)⁻¹ * g⁻¹) : ℝ) ≤ A * dist ((1 : G) • x) (g⁻¹ • x) + B at hi
  rw [one_smul, inv_one, one_mul] at hi
  linarith only [hi, hs, mul_le_mul_of_nonneg_left ht (show 0 ≤ A by linarith)]

theorem proper_of_orbit [LocallyCompactSpace X] [CompactSpace (MulAction.orbitRel.Quotient G X)]
    (h : P.QuasiIsometryTo (fun g : G ↦ g • x)) : ProperSpace X := by
  obtain ⟨K, A, B, hk, hc⟩ := orbit_cover P x h
  constructor
  intro y r
  let t := (r + dist y x).toNNReal
  have hsub : closedBall y r ⊆ closedBall x t := fun z hz ↦
    (dist_triangle z y x).trans ((add_le_add_left (mem_closedBall.mp hz) _).trans
      (Real.le_coe_toNNReal _))
  have ht := hc t (A * t + B).toNNReal (Real.le_coe_toNNReal _)
  exact IsCompact.of_isClosed_subset (Finset.finite_toSet _ |>.isCompact_biUnion
    (fun g _ ↦ hk.image (continuous_const_smul g))) isClosed_closedBall (hsub.trans ht)

variable [MeasurableSpace X] (μ : Measure X) [ProperSpace X] [IsFiniteMeasureOnCompacts μ]

/-- Volumes of closed balls at all nonnegative real radii. -/
def volumeGrowth (x : X) : GrowthFunction where
  val r := (μ (closedBall x r)).toNNReal
  mono := fun _ _ h ↦ ENNReal.toNNReal_mono (isCompact_closedBall _ _).measure_lt_top.ne
    (measure_mono (closedBall_subset_closedBall (NNReal.coe_le_coe.mpr h)))

theorem volumeGrowth_apply (r : ℝ≥0) :
    (volumeGrowth μ x r : ℝ) = μ.real (closedBall x r) := rfl

theorem volume_le_word [CompactSpace (MulAction.orbitRel.Quotient G X)] [SMulInvariantMeasure G X μ]
    (h : P.QuasiIsometryTo (fun g : G ↦ g • x)) :
    volumeGrowth μ x ≤ GrowthFunction.step P.wordGrowth_mono := by
  obtain ⟨K, A, B, hk, hc⟩ := orbit_cover P x h
  refine GrowthFunction.of_affine_bound A B (μ.real K) fun r s hs ↦ ?_
  rw [volumeGrowth_apply, ← card_wordFinset]
  refine (measureReal_mono (hc r s hs) ?_).trans ?_
  · exact measure_biUnion_ne_top (f := fun g : G ↦ g • K) (wordFinset P s).finite_toSet
      (fun g _ ↦ (hk.image (continuous_const_smul g)).measure_lt_top.ne)
  · refine (measureReal_biUnion_finset_le (wordFinset P s) (fun g ↦ g • K)).trans ?_
    simp [measureReal_def, mul_comm]

end Metric
