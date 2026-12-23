/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.Extensions
public import GGT.Amenability.Integers
public import GGT.Examples.HeisenbergCentre

/-!
# Amenability of the integral Heisenberg group

**Source.** Löh, *Ergodic Theory of Groups*,
[Proposition 4.1.5](https://loeh.app.uni-regensburg.de/teaching/erg_ss2020/lecture_notes.pdf#page=151).
The projection to the plane has infinite cyclic kernel. We use no estimate
of growth in the ambient group.
-/

public section

open MulAction Multiplicative

namespace IntegralHeisenberg

theorem amenable : HasInvariantProbability IntegralHeisenberg IntegralHeisenberg := by
  have hz : HasInvariantProbability (Multiplicative ℤ) (Multiplicative ℤ) := by
    have ht : HasInvariantProbability (Multiplicative ℤ) ℤ :=
      Int.unitStep.amenableAction_of_subexponential_growth 0 Int.unitStep_subexponential
    exact ht.of_free fun _ _ _ h ↦ toAdd.injective (add_right_cancel h)
  apply (HasInvariantProbability.extension_iff projection_surjective).mpr
  rw [ker_projection, HasInvariantProbability.range_iff central_injective,
    HasInvariantProbability.prod_iff]
  exact ⟨hz, hz, hz⟩

end IntegralHeisenberg
