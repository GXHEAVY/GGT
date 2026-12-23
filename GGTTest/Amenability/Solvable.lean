/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.Solvable
public import GGT.Examples.HeisenbergNilpotent

/-!
# Tests of amenability beyond finitely generated groups

**Source.** Juschenko,
[Theorem 0.0.2](https://web.ma.utexas.edu/users/juschenko/files/Lecture3.pdf#page=2).
-/

open MulAction

example : HasInvariantProbability (Multiplicative ℚ) (Multiplicative ℚ) :=
  HasInvariantProbability.of_commutative

example : Group.nilpotencyClass IntegralHeisenberg = 2 :=
  IntegralHeisenberg.nilpotencyClass_eq

example : HasInvariantProbability IntegralHeisenberg IntegralHeisenberg :=
  HasInvariantProbability.of_nilpotent

example {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex] [Group.IsSolvable H] :
    ¬IsParadoxical G G :=
  (HasInvariantProbability.of_virtually_solvable H).not_isParadoxical
