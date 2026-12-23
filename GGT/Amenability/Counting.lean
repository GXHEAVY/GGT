/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.MeasureTheory.Group.FoelnerFilter
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Counting measure for discrete Følner sets

**Source.** Ceccherini-Silberstein, Grigorchuk and de la Harpe,
[Definition 23](https://people.tamu.edu/~grigorch/publications/zCGH.pdf).
Use counting measure to interpret finite set sizes in Mathlib's Følner condition.
-/

public section

namespace MeasureTheory.Measure

open Set
open scoped ENNReal

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

theorem count_invariant [DiscreteMeasurableSpace X] : SMulInvariantMeasure G X count where
  measure_preimage_smul g s _ := by
    rw [count_apply MeasurableSet.of_discrete, count_apply MeasurableSet.of_discrete,
      encard_preimage_of_bijective (MulAction.bijective g)]

theorem count_eq_cast [MeasurableSingletonClass X] {s : Set X} (hs : s.Finite) :
    count s = (s.ncard : ℝ≥0∞) := by
  rw [count_apply_finite _ hs, ncard_eq_toFinset_card _ hs]

end MeasureTheory.Measure
