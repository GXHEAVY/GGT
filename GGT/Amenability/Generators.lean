/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.GroupTheory.Generators
public import Mathlib.MeasureTheory.Group.FoelnerFilter

/-!
# Testing the Følner condition on generators

**Source.** Tim Riley, *What is amenability?* (2009),
[“Amenability and growth”](https://pi.math.cornell.edu/~riley/Talks/What_is_amenability.pdf#page=8),
passes from generators to all elements for word balls.
Here we prove that step for arbitrary filters and invariant measures.

For a measure-preserving action, the elements for which the relative symmetric
difference tends to zero form a subgroup. No finiteness or symmetry assumption
on the generating family is needed.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Pointwise symmDiff Topology

namespace Group.Generators

variable {G ι X J : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  {μ : Measure X} [SMulInvariantMeasure G X μ] {l : Filter J} {F : J → Set X}

/-- To establish the Følner condition it suffices to check the given generators. -/
theorem isFoelner_of_generators (P : Generators G ι)
    (hm : ∀ᶠ j in l, MeasurableSet (F j)) (h0 : ∀ᶠ j in l, μ (F j) ≠ 0)
    (hfin : ∀ᶠ j in l, μ (F j) ≠ ∞)
    (h : ∀ i, Tendsto (fun j ↦ μ ((P.val i • F j) ∆ F j) / μ (F j)) l (𝓝 0)) :
    IsFoelner G μ l F where
  eventually_measurableSet := hm
  eventually_meas_ne_zero := h0
  eventually_meas_ne_top := hfin
  tendsto_meas_smul_symmDiff g := by
    have hg : g ∈ Subgroup.closure (range P.val) := by rw [P.closure_eq_top]; trivial
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨i, rfl⟩ := hg
      exact h i
    | one => simp [tendsto_const_nhds]
    | inv g _ ih =>
      simpa only [measure_inv_smul_symmDiff, symmDiff_comm (F _)] using ih
    | mul a b _ _ ha hb =>
      have ht := hb.add ha
      rw [add_zero] at ht
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun _ ↦ zero_le) ?_
      intro j
      have hd := measure_symmDiff_le (μ := μ) ((a * b) • F j) (a • F j) (F j)
      rw [mul_smul, ← smul_set_symmDiff, measure_smul] at hd
      simpa only [ENNReal.add_div, mul_smul] using ENNReal.div_le_div_right hd (μ (F j))

end Group.Generators
