/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.Intermediate
public import GGT.Growth.Linear

/-!
# Groups of intermediate growth have one end

**Source.** Tointon and Yadin, [*Horofunctions on graphs of linear growth*,
Theorem 1.2](https://arxiv.org/pdf/1608.03727#page=1). We use the linear
growth classification together with the amenability criterion for groups
with multiple ends.
-/

public section

namespace Group.Generators

variable {G ι : Type*} [Group G] (P : Generators G ι) [Finite ι]

theorem infinite_of_superpolynomial (h : HasSuperpolynomialGrowth P.wordGrowth) :
    Infinite G :=
  ⟨fun hf ↦ h.not_polynomial 0 (P.degree_zero_iff_finite.mpr hf)⟩

theorem oneEnded_of_intermediate (h : HasIntermediateGrowth P.wordGrowth) : OneEnded G := by
  have := P.infinite_of_superpolynomial h.1
  let := P.mulCayley_locallyFinite
  rcases subsingleton_or_nontrivial (SimpleGraph.mulCayley (Set.range P.val)).end with he | he
  · exact P.oneEnded_iff.mpr (Nat.card_eq_one_iff_unique.mpr
      ⟨he, P.mulCayley_connected.exists_end⟩)
  have ha := P.amenable_of_subexponential_growth h.2
  have ht := (P.amenable_iff_two_ends he).mp ha
  exact (h.1.not_polynomial 1 (P.linear_iff_two_ends.mpr ht)).elim

end Group.Generators
