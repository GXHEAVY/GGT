/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.Linear
public import GGT.Examples.HeisenbergGrowth

/-!
# Growth degree and end counts

**Source.** Tointon and Yadin,
[Theorem 1.2](https://arxiv.org/pdf/1608.03727#page=1).
-/

open Group SimpleGraph

variable {G ι : Type*} [Group G] [Finite ι] (P : Generators G ι)

example [Finite G] : HasPolynomialGrowthOfDegree P.wordGrowth 0 :=
  P.degree_zero_iff_finite.mpr inferInstance

example [Infinite G] (C : ℕ) (h : ∀ n, ∃ r ≥ n, P.wordGrowth r ≤ C * r) :
    ∃ f : Multiplicative ℤ →* G, Function.Injective f ∧ f.range.FiniteIndex := by
  have := P.virtuallyCyclic_of_linear h
  exact IsVirtuallyCyclic.exists_int_embedding

example : HasPolynomialGrowthOfDegree Int.unitStep.wordGrowth 1 :=
  Int.unitStep.linear_of_virtuallyCyclic

example : OneEnded IntegralHeisenberg :=
  IntegralHeisenberg.generators.oneEnded_of_polynomialGrowth (by decide : 1 < 4)
    IntegralHeisenberg.generators_growth

example (Q : Generators IntegralHeisenberg ι) :
    Nat.card (mulCayley (Set.range Q.val)).end = 1 :=
  Q.oneEnded_iff.mp (Q.oneEnded_of_polynomialGrowth (by decide : 1 < 4)
    (IntegralHeisenberg.polynomialGrowth Q))

example (Q : Generators IntegralHeisenberg ι) :
    Filter.Tendsto (fun n ↦ (Q.wordSphere n).ncard) Filter.atTop Filter.atTop := by
  have hg := IntegralHeisenberg.polynomialGrowth Q
  have := Q.infinite_of_positive_degree (by decide : 0 < 4) hg
  apply Q.tendsto_wordSphere_of_not_virtuallyCyclic
  intro hc
  have he := hg.unique Q.linear_of_virtuallyCyclic Q.wordGrowth_mono Q.wordGrowth_pos
  omega
