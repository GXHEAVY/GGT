/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Grigorchuk.FiniteQuotients
public import GGT.Grigorchuk.Intermediate

/-!
# Detecting the radius-eight ball in a finite 2-group

**Source.** Bou-Rabee and Cornulier, [§1](https://arxiv.org/pdf/1408.5837#page=1).
We distinguish detection from injectivity on a ball.
-/

open Grigorchuk

example : Group.ResiduallyFinite G := inferInstance

example : Finite (G ⧸ st 7) ∧ IsPGroup 2 (G ⧸ st 7) ∧
    Set.InjOn (QuotientGroup.mk' (st 7)) {g | letterGenerators.wordLength g ≤ 8} :=
  ⟨inferInstance, st_quotient_two_group 7, injOn_level_quotient (k := 4) (by decide)⟩

example (r : ℕ) (hr : 0 < r) :
    letterGenerators.wordGrowth r ≤ 2 ^ (16 * (2 * r)) :=
  (letterGenerators.wordGrowth_le_residualGirth r).trans (residualGirth_le_exp (by omega))

example : HasSuperpolynomialGrowth letterGenerators.residualGirth := by
  have hg : GrowthLE letterGenerators.wordGrowth letterGenerators.residualGirth := by
    apply GrowthLE.of_bound letterGenerators.residualGirth_mono (M := 1) (A := 2) (B := 0)
      (by decide)
    simpa using letterGenerators.wordGrowth_le_residualGirth
  have hp (n : ℕ) : 0 < letterGenerators.residualGirth n := by
    obtain ⟨H, he, _⟩ := letterGenerators.exists_residualGirth n
    rw [← he]
    exact Subgroup.index_pos
  exact hg.superpolynomial letterGenerators.residualGirth_mono hp intermediate_letterGenerators.1
