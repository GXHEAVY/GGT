/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.BassSerre.FiniteEdge
public import GGT.BassSerre.HNNOneEnd
public import GGT.Growth.Integers
public import Mathlib.Data.ZMod.Basic

/-!
# End counts with infinite indices and the dihedral exception

**Source.** Löh, *Geometric Group Theory*, [Theorem 8.2.14][loh].
Use the nontrivial finite edge group of order two in the amalgam.

[loh]: https://www.math.uni.wroc.pl/~swiatkow/_dydaktyka/ggt/ggt_book_draft_clara_loh.pdf#page=278
-/

public section

namespace EndCountChecks

open SimpleGraph Monoid Monoid.Coprod BassSerre

abbrev C := Multiplicative (ZMod 2)
abbrev Z := Multiplicative ℤ
abbrev attach (_ : Bool) := MonoidHom.inl C Z

variable {ι : Type*} [Finite ι]

example (P : Group.Generators (Z ∗ C) ι) :
    Uncountable (mulCayley (Set.range P.val)).end := by
  apply (BassSerre.FreeProduct.uncountable_ends_iff P).mpr
  left
  rw [Nat.card_eq_zero_of_infinite]
  decide

example (P : Group.Generators (C ∗ C) ι) :
    Nat.card (mulCayley (Set.range P.val)).end = 2 := by
  have h : Nat.card C = 2 := by
    change Nat.card (ZMod 2) = 2
    simp
  exact (BassSerre.FreeProduct.card_ends_eq_two_iff P).mpr ⟨h, h⟩

example (P : Group.Generators (PushoutI (G := fun _ ↦ C × Z) attach) ι) :
    Uncountable (mulCayley (Set.range P.val)).end := by
  have hi (i : Bool) : Function.Injective (attach i) := fun _ _ he ↦ congrArg Prod.fst he
  have hp (i : Bool) : ¬Function.Surjective (attach i) := by
    intro h
    have := Finite.of_surjective _ h
    exact not_finite (C × Z)
  apply (Amalgam.uncountable_ends_iff (F := fun _ ↦ C × Z) attach hi hp P).mpr
  refine ⟨false, fun h ↦ ?_⟩
  have := (Subgroup.finite_iff_finite_and_finiteIndex (attach false).range).mpr
    ⟨(Set.finite_range _).to_subtype, Subgroup.finiteIndex_iff.mpr (by omega)⟩
  exact not_finite (C × Z)

abbrev trivial := MulEquiv.refl (⊥ : Subgroup Z)
abbrev full := MulEquiv.refl (⊤ : Subgroup C)

example :
    let P := HNN.generators trivial Int.unitStep
    Uncountable (mulCayley (Set.range P.val)).end :=
  (HNN.uncountable_ends_iff trivial _).mpr (.inl bot_ne_top)

example (P : Group.Generators (HNNExtension C ⊤ ⊤ full) ι) :
    Nat.card (mulCayley (Set.range P.val)).end = 2 :=
  (HNN.card_ends_eq_two_iff full P).mpr ⟨rfl, rfl⟩

end EndCountChecks
