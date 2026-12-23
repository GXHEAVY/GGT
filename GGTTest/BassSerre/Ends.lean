/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.BassSerre.Hyperbolicity
public import GGT.BassSerre.Ends
public import GGT.BassSerre.HNNEnds
public import Mathlib.Data.ZMod.Basic

/-!
# Finite vertex groups and their ends

**Sources.** *Groups acting on trees*,
[Theorems 4.3, 4.7 and 4.10](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf)
and Druţu and Kapovich, [Exercise 9.4](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=308).
The index-two example has a nontrivial common subgroup.
-/

public section

namespace SplittingChecks

open SimpleGraph HNNExtension Monoid Monoid.Coprod BassSerre

abbrev C := Multiplicative (ZMod 2)

theorem card_C : Nat.card C = 2 := by
  change Nat.card (ZMod 2) = 2
  simp

example {ι : Type*} (P : Group.Generators (Unit ∗ C) ι) :
    IsEmpty (mulCayley (Set.range P.val)).end :=
  BassSerre.FreeProduct.isEmpty_ends P (Or.inl (by simp))

variable {ι : Type*} [Finite ι]

example (P : Group.Generators (C ∗ C) ι) :
    Nat.card (mulCayley (Set.range P.val)).end = 2 :=
  BassSerre.FreeProduct.card_ends P card_C card_C

abbrev attach (_ : Bool) := MonoidHom.inl C C

theorem faithful (i : Bool) : Function.Injective (attach i) :=
  fun _ _ he ↦ congrArg Prod.fst he

example (P : Group.Generators (PushoutI (G := fun _ ↦ C × C) attach) ι) :
    Nat.card (mulCayley (Set.range P.val)).end = 2 := by
  apply Amalgam.card_ends (F := fun _ ↦ C × C) attach faithful P
  intro i
  have he := (attach i).range.index_mul_card
  rw [← Nat.card_congr (MonoidHom.ofInjective (faithful i)).toEquiv,
    Nat.card_prod, card_C] at he
  omega

abbrev full := MulEquiv.refl (⊤ : Subgroup C)
abbrev trivial := MulEquiv.refl (⊥ : Subgroup C)

example (P : Group.Generators (HNNExtension C ⊤ ⊤ full) ι) :
    Nat.card (mulCayley (Set.range P.val)).end = 2 :=
  HNN.card_ends full P rfl rfl

example (P : Group.Generators (HNNExtension C ⊥ ⊥ trivial) ι) :
    Uncountable (mulCayley (Set.range P.val)).end :=
  HNN.uncountable_ends trivial P (.inl bot_ne_top)

example : Group.WordHyperbolic (C ∗ Multiplicative (ZMod 3)) :=
  BassSerre.FreeProduct.wordHyperbolic _ _

example : Group.WordHyperbolic (PushoutI (G := fun _ ↦ C × C) attach) :=
  Amalgam.wordHyperbolic (F := fun _ ↦ C × C) attach

example : Group.WordHyperbolic (HNNExtension C ⊥ ⊥ trivial) :=
  HNN.wordHyperbolic trivial

end SplittingChecks
