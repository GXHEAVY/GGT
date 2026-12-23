/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.SchreierBall
public import GGT.Growth.AbelianSubgroup

/-!
# Amenability from a finite-index lattice

**Source.** Tim Riley, *What is amenability?*,
[“Amenability and growth”](https://pi.math.cornell.edu/~riley/Talks/What_is_amenability.pdf#page=8).
Here the finite-index lattice supplies the polynomial bound needed for the argument.
-/

@[expose] public section

open Set
open scoped ENNReal Pointwise

/-- An invariant finitely additive probability for a group with a finite-index lattice. -/
theorem Group.Generators.amenable_of_finiteIndex_lattice
    {G ι : Type*} [Group G] [Finite ι] {d : ℕ} (P : Group.Generators G ι)
    (f : IntLattice.Lattice d →* G) (hf : Function.Injective f) [f.range.FiniteIndex] :
    ∃ m : Set G → ℝ≥0∞, m univ = 1 ∧
      (∀ s t, Disjoint s t → m (s ∪ t) = m s + m t) ∧
      ∀ (g : G) (s : Set G), m (g • s) = m s :=
  P.amenable_of_subexponential_growth
    (P.polynomialGrowth_of_finiteIndex_lattice f hf).subexponential

/-- The abelian subgroup version does not require an explicit choice of lattice. -/
theorem Group.Generators.amenable_of_abelian_subgroup
    {G ι : Type*} [Group G] [Finite ι] (P : Group.Generators G ι)
    (H : Subgroup G) [H.FiniteIndex] [IsMulCommutative H] :
    ∃ m : Set G → ℝ≥0∞, m univ = 1 ∧
      (∀ s t, Disjoint s t → m (s ∪ t) = m s + m t) ∧
      ∀ (g : G) (s : Set G), m (g • s) = m s := by
  obtain ⟨_, h⟩ := P.exists_polynomialGrowth_of_abelian_subgroup H
  exact P.amenable_of_subexponential_growth h.subexponential
