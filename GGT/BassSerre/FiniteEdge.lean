/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.Ends
public import GGT.BassSerre.Ends
public import GGT.BassSerre.HNNEnds
public import GGT.BassSerre.HNNAmenable
public import GGT.BassSerre.ProductAmenability
public import GGT.BassSerre.Splitting

/-!
# Counting ends of splittings over finite groups

**Source.** Löh, *Geometric Group Theory*, [Definition 8.2.13 and Theorem 8.2.14][loh].
We count ends of a given splitting including the two-ended exceptions.
The vertex groups may be infinite.

[loh]: https://www.math.uni.wroc.pl/~swiatkow/_dydaktyka/ggt/ggt_book_draft_clara_loh.pdf#page=278
-/

public section

open SimpleGraph Set Subgroup

variable {ι : Type*} [Finite ι]

namespace BassSerre.FreeProduct

open Monoid.Coprod

variable {A B : Type*} [Group A] [Group B] [Nontrivial A] [Nontrivial B]
  (P : Group.Generators (A ∗ B) ι)

theorem card_ends_eq_two_iff :
    Nat.card (mulCayley (range P.val)).end = 2 ↔ Nat.card A = 2 ∧ Nat.card B = 2 := by
  refine ⟨fun h ↦ (amenable_iff A B).mp (P.amenable_of_two_ends h), ?_⟩
  rintro ⟨ha, hb⟩
  have := Nat.finite_of_card_ne_zero (ha.trans_ne (by decide : 2 ≠ 0))
  have := Nat.finite_of_card_ne_zero (hb.trans_ne (by decide : 2 ≠ 0))
  exact card_ends P ha hb

theorem uncountable_ends_iff :
    Uncountable (mulCayley (range P.val)).end ↔ Nat.card A ≠ 2 ∨ Nat.card B ≠ 2 := by
  rw [P.uncountable_ends_iff_of_nontrivial (nontrivial_ends P), Ne, card_ends_eq_two_iff]
  exact not_and_or

end BassSerre.FreeProduct

namespace BassSerre.Amalgam

open Monoid

variable {F : Bool → Type*} [∀ i, Group (F i)] {H : Type*} [Group H] [Finite H]
    (φ : ∀ i, H →* F i) (hi : ∀ i, Function.Injective (φ i))
    (hp : ∀ i, ¬ Function.Surjective (φ i)) (P : Group.Generators (PushoutI φ) ι)

include hi hp

/-- Equality to two excludes infinite index, recorded by Mathlib as zero. -/
theorem card_ends_eq_two_iff :
    Nat.card (mulCayley (range P.val)).end = 2 ↔ ∀ i, (φ i).range.index = 2 := by
  constructor
  · intro he
    have h (i : Bool) : (φ i).range.index ≠ 1 := by
      rw [Ne, index_eq_one, MonoidHom.range_eq_top]
      exact hp i
    have h₂ := ((((amenable_iff φ hi).mp (P.amenable_of_two_ends he)).2.2).resolve_left
      (h false)).resolve_left (h true)
    rintro (_ | _)
    · exact h₂.1
    · exact h₂.2
  · intro h
    have (i : Bool) : Finite (F i) :=
      (finite_iff_finite_and_finiteIndex (φ i).range).mpr
        ⟨(Set.finite_range (φ i)).to_subtype,
          finiteIndex_iff.mpr ((h i).trans_ne (by decide : 2 ≠ 0))⟩
    exact card_ends φ hi P h

theorem uncountable_ends_iff :
    Uncountable (mulCayley (range P.val)).end ↔ ∃ i, (φ i).range.index ≠ 2 := by
  rw [P.uncountable_ends_iff_of_nontrivial (nontrivial_ends φ hi hp P),
    Ne, card_ends_eq_two_iff φ hi hp]
  exact not_forall

end BassSerre.Amalgam

namespace BassSerre.HNN

variable {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B) [Finite A]
    (P : Group.Generators (HNNExtension G A B φ) ι)

theorem card_ends_eq_two_iff :
    Nat.card (mulCayley (range P.val)).end = 2 ↔ A = ⊤ ∧ B = ⊤ := by
  have : Finite B := Finite.of_equiv _ φ.toEquiv
  constructor
  · intro h
    have he := Nat.card_congr φ.toEquiv
    rcases ((amenable_iff φ).mp (P.amenable_of_two_ends h)).2 with ha | hb
    · exact ⟨ha, B.eq_top_of_card_eq (he.symm.trans (by rw [ha, card_top]))⟩
    · exact ⟨A.eq_top_of_card_eq (he.trans (by rw [hb, card_top])), hb⟩
  · rintro ⟨ha, hb⟩
    have : Finite G := Finite.of_equiv _ (show A ≃ G by rw [ha]; exact topEquiv.toEquiv)
    exact card_ends φ P ha hb

theorem uncountable_ends_iff :
    Uncountable (mulCayley (range P.val)).end ↔ A ≠ ⊤ ∨ B ≠ ⊤ := by
  rw [P.uncountable_ends_iff_of_nontrivial (nontrivial_ends φ P), Ne, card_ends_eq_two_iff φ]
  exact not_and_or

end BassSerre.HNN
