/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.Hopf
public import GGT.BassSerre.Splitting

/-!
# Possible end counts for free products

**Source.** Woess, *Random Walks on Infinite Graphs and Groups*,
[§21.A](https://math.bme.hu/~gabor/oktatas/SztoM/Woess.RWonInfinGrGp.pdf#page=246).
Apply the trichotomy after using the splitting to rule out one end.
-/

public section

open SimpleGraph Monoid.Coprod

example {A B ι : Type*} [Group A] [Group B] [Nontrivial A] [Nontrivial B] [Finite ι]
    (P : Group.Generators (A ∗ B) ι) :
    Nat.card (mulCayley (Set.range P.val)).end = 2 ∨
      Uncountable (mulCayley (Set.range P.val)).end :=
  P.two_or_uncountable_ends (BassSerre.FreeProduct.nontrivial_ends P)
