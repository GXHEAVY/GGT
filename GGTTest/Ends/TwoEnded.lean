/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.TwoEnded
public import GGT.BassSerre.Ends
public import Mathlib.Data.ZMod.Basic

/-!
# Detecting the virtually cyclic case

**Source.** Behrstock, *Geometric Group Theory: An Introduction*,
[Theorem 4.9](https://people.math.osu.edu/davis.12/courses/8800/Behrstock.pdf#page=8).
Recover a cyclic subgroup of finite index from the dihedral splitting.
-/

public section

namespace TwoEndChecks

open Monoid.Coprod SimpleGraph

abbrev C := Multiplicative (ZMod 2)

example {ι : Type*} [Finite ι] (P : Group.Generators (C ∗ C) ι) :
    Infinite (C ∗ C) ∧ Group.IsVirtuallyCyclic (C ∗ C) := by
  have h : Nat.card C = 2 := by
    change Nat.card (ZMod 2) = 2
    simp
  exact P.card_ends_eq_two_iff.mp (BassSerre.FreeProduct.card_ends P h h)

example {ι : Type*} [Finite ι] (P : Group.Generators C ι) :
    Nat.card (mulCayley (Set.range P.val)).end ≠ 2 :=
  fun h ↦ (P.card_ends_eq_two_iff.mp h).1.not_finite inferInstance

end TwoEndChecks
