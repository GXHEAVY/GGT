/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Grigorchuk.Torsion
public import GGT.Grigorchuk.Intermediate
public import GGT.Ends.IntermediateGrowth

/-!
# Subexponential growth, amenability and torsion together

**Sources.** Mann, [*How Groups Grow*,
Chapter 10](https://doi.org/10.1017/CBO9781139095129.011),
and Bartholdi, [*The growth of Grigorchuk's torsion group*,
§4](https://arxiv.org/pdf/math/0012108#page=3).
-/

open Grigorchuk

example : HasSubexponentialGrowth letterGenerators.wordGrowth :=
  subexponential letterGenerators

example : Infinite G ∧ Group.FG G ∧ IsPGroup 2 G ∧ MulAction.HasInvariantProbability G G :=
  ⟨inferInstance, letterGenerators.fg, Grigorchuk.isPGroup, Grigorchuk.amenable⟩

example : weightedGrowth 105 ≤ ∑ i ∈ Finset.range 91,
    2 * (weightedGrowth i * weightedGrowth (90 - i)) :=
  weightedGrowth_sections 105 90 (by decide)

example : Group.OneEnded G :=
  letterGenerators.oneEnded_of_intermediate intermediate_letterGenerators

example {ι : Type*} [Finite ι] (P : Group.Generators G ι) (d C : ℕ) :
    ∀ᶠ n in Filter.atTop, C * n ^ d < P.wordGrowth n :=
  (intermediate P).1 d C

example (d : ℕ) : ¬HasPolynomialGrowthOfDegree letterGenerators.wordGrowth d :=
  intermediate_letterGenerators.1.not_polynomial d

example {H ι : Type*} [Group H] [Finite ι] (Q : Group.Generators H ι) {d : ℕ}
    (h : HasPolynomialGrowthOfDegree Q.wordGrowth d) (f : G → H) :
    ¬letterGenerators.IsQuasiIsometricEmbedding Q f := by
  intro he
  have hg := letterGenerators.growthLE_of_quasiIsometricEmbedding Q (f := f) he
  have hs := hg.superpolynomial Q.wordGrowth_mono Q.wordGrowth_pos intermediate_letterGenerators.1
  exact hs.not_polynomial d h
