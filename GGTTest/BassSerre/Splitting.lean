/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.BassSerre.Splitting
public import GGT.BassSerre.HNNOneEnd
public import GGT.Growth.Integers
public import Mathlib.Data.ZMod.Basic

/-!
# Splittings with infinite vertex groups and finite edge groups

**Source.** Calegari,
[Thm. 2.1](https://math.uchicago.edu/~dannyc/courses/3manifolds_2014/3_manifolds_notes.pdf#page=7).
The common involution is a proper subgroup of both infinite vertex groups.
-/

public section

namespace FiniteEdgeChecks

open SimpleGraph Monoid Monoid.Coprod BassSerre

abbrev Z := Multiplicative ℤ
abbrev C := Multiplicative (ZMod 2)
abbrev attach (_ : Bool) := MonoidHom.inl C Z

example {ι : Type*} [Finite ι] (P : Group.Generators (Z ∗ Z) ι) :
    Nontrivial (mulCayley (Set.range P.val)).end :=
  BassSerre.FreeProduct.nontrivial_ends P

example {ι : Type*} [Finite ι]
    (P : Group.Generators (PushoutI (G := fun _ ↦ C × Z) attach) ι) :
    Nontrivial (mulCayley (Set.range P.val)).end := by
  apply Amalgam.nontrivial_ends (F := fun _ ↦ C × Z) attach _ _ P
  · exact fun _ _ _ he ↦ congrArg Prod.fst he
  · intro i hs
    have := Finite.of_surjective _ hs
    exact not_finite (C × Z)

abbrev trivial := MulEquiv.refl (⊥ : Subgroup Z)

example :
    let P := HNN.generators trivial Int.unitStep
    Nontrivial (mulCayley (Set.range P.val)).end :=
  HNN.nontrivial_ends trivial _

end FiniteEdgeChecks
