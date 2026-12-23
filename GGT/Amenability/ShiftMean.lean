/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.MeasureTheory.Group.FoelnerFilter

/-!
# Averaging a sequence of probabilities

**Source.** Löh, *Ergodic Theory of Groups*,
[§4.1](https://loeh.app.uni-regensburg.de/teaching/erg_ss2020/lecture_notes.pdf#page=151).
To average translates by a single element we use a one-sided version of
the ultrafilter limit in Mathlib's `IsFoelner.mean`. We only need additivity,
normalisation and shift invariance on sequences bounded by one.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace ENNReal

noncomputable def initialAverage (f : ℕ → ℝ≥0∞) (n : ℕ) :=
  (∑ i ∈ Finset.range n, f i) / (n : ℝ≥0∞)

/-- An ultralimit of initial-segment averages. -/
noncomputable def shiftMean (f : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  limUnder (Ultrafilter.of (atTop : Filter ℕ)) (initialAverage f)

private theorem tends (f : ℕ → ℝ≥0∞) :
    Tendsto (initialAverage f) (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 (shiftMean f)) := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.ultrafilter_le_nhds'
    ((Ultrafilter.of (atTop : Filter ℕ)).map (initialAverage f)) Filter.univ_mem
  exact tendsto_nhds_limUnder ⟨x, hx⟩

theorem shiftMean_one : shiftMean (fun _ ↦ 1) = 1 := by
  refine tendsto_nhds_unique_of_eventuallyEq (tends _) tendsto_const_nhds ?_
  apply (Ultrafilter.of_le atTop)
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [initialAverage, ENNReal.div_self (Nat.cast_ne_zero.mpr hn.ne') (natCast_ne_top _)]

theorem shiftMean_add (f g : ℕ → ℝ≥0∞) :
    shiftMean (fun n ↦ f n + g n) = shiftMean f + shiftMean g := by
  refine tendsto_nhds_unique_of_eventuallyEq (tends _) ((tends f).add (tends g)) ?_
  exact Eventually.of_forall fun _ ↦ by
    simp only [initialAverage, Finset.sum_add_distrib, ENNReal.add_div]

private theorem endpoint (f : ℕ → ℝ≥0∞) (hf : ∀ n, f n ≤ 1) :
    Tendsto (fun n : ℕ ↦ f n / n) (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 0) := by
  apply Tendsto.mono_left _ (Ultrafilter.of_le atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ENNReal.tendsto_inv_nat_nhds_zero (fun _ ↦ zero_le) ?_
  exact fun n ↦ by simpa using ENNReal.div_le_div_right (hf n) (n : ℝ≥0∞)

/-- A shift changes at most the two endpoints in each average. -/
theorem shiftMean_succ {f : ℕ → ℝ≥0∞} (hf : ∀ n, f n ≤ 1) :
    shiftMean (fun n ↦ f (n + 1)) = shiftMean f := by
  have he := (tends (fun n ↦ f (n + 1))).add (endpoint (fun _ ↦ f 0) (fun _ ↦ hf 0))
  have he' := (tends f).add (endpoint f hf)
  rw [add_zero] at he he'
  refine tendsto_nhds_unique_of_eventuallyEq he he' (Eventually.of_forall fun n ↦ ?_)
  simp only [initialAverage, ← ENNReal.add_div, ← Finset.sum_range_succ', ← Finset.sum_range_succ]

end ENNReal
