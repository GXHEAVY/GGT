/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Grigorchuk.SectionLifts
public import GGT.Grigorchuk.Subexponential
public import GGT.Growth.Intermediate

/-!
# Intermediate growth of the first Grigorchuk group

**Source.** Avinoam Mann, [*How Groups Grow*,
Chapter 10](https://doi.org/10.1017/CBO9781139095129.011). We combine the lower bound
from lifting pairs with the upper bound from weighted section lengths.
-/

public section

namespace Grigorchuk

theorem intermediate_letterGenerators : HasIntermediateGrowth letterGenerators.wordGrowth := by
  refine ⟨.of_square letterGenerators.wordGrowth_mono letterGenerators.radius_lt_wordGrowth ?_,
    subexponential letterGenerators⟩
  apply GrowthLE.of_bound letterGenerators.wordGrowth_mono (M := 64) (A := 6) (B := 0) (by decide)
  exact square_wordGrowth_le

theorem intermediate {ι : Type*} [Finite ι] (P : Group.Generators G ι) :
    HasIntermediateGrowth P.wordGrowth :=
  (letterGenerators.intermediate_iff_of_quasiIsometry P (f := id)
    (letterGenerators.isQuasiIsometry_id P)).mp intermediate_letterGenerators

end Grigorchuk
