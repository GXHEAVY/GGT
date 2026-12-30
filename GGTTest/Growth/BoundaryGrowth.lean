/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Growth.BoundaryGrowth
import GGT.Examples.HeisenbergGrowth
import GGT.Growth.RestrictedWreath

/-!
# Testing the power and logarithmic boundary bounds

**Source.** [Druţu and Kapovich, Corollary 8.93](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=304).
We use the existing growth computations for the integral Heisenberg group
and a restricted wreath product.
-/

open Group

section
open IntegralHeisenberg

example : ∃ K : ℕ, 0 < K ∧ ∀ {s B : Set IntegralHeisenberg}, s.Finite → s.Nonempty →
    generators.IsVertexBoundary s B → s.ncard ^ 3 ≤ K * B.ncard ^ 4 :=
  generators.exists_power_boundary (d := 4) (by decide)
    (generators_growth.growthType generators.wordGrowth_mono).ge

end

section
open RestrictedWreath

example {D Q ι κ : Type*} [Group D] [Group Q] [Nontrivial D] [Infinite Q]
    [Finite ι] [Finite κ] (A : Generators D ι) (P : Generators Q κ)
    {s B : Set (RestrictedWreath D Q)} (hs : s.Finite) (hn : 2 ≤ s.ncard)
    (hB : (generators A P).IsVertexBoundary s B) :
    (s.ncard : ℝ) / Real.log s.ncard ≤ 16 / Real.log 2 * B.ncard := by
  have h (n : ℕ) : 2 ^ n ≤ 1 * (generators A P).wordGrowth (2 * n) := by
    simpa using pow_le_wordGrowth A P n
  simpa using (generators A P).log_boundary_of_two_pow (by decide) h hs hn hB

end

example {G ι : Type*} [Group G] [Infinite G] [Finite ι] (P : Generators G ι)
    {x : G} {B : Set G} (hB : P.IsVertexBoundary {x} B) : 1 ≤ 8 * B.ncard := by
  have h (n : ℕ) : n ^ 1 ≤ 1 * P.wordGrowth (1 * n) := by
    simpa using (P.radius_lt_wordGrowth n).le
  simpa using P.boundary_of_power_bound (by decide) (by decide) h
    (Set.finite_singleton x) (Set.singleton_nonempty _) hB
