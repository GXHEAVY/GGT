/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.BassSerre.Amalgam
public import GGT.BassSerre.FreeProduct
public import Mathlib.GroupTheory.Index

/-!
# Edge indices in terms of the original factors

**Source.** *Groups acting on trees*,
[Theorems 4.3 and 4.7](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf).
The indices in the coset tree agree with the indices in the factors
when both attaching maps are injective.
-/

public section

open Subgroup

namespace BassSerre.Amalgam

open Monoid Monoid.PushoutI

variable {F : Bool → Type*} [∀ i, Group (F i)] {H : Type*} [Group H]
    (φ : ∀ i, H →* F i) (hi : ∀ i, Function.Injective (φ i))

include hi

theorem base_relIndex (i : Bool) :
    (base φ).range.relIndex (factor φ i) = (φ i).range.index := by
  have he : (base φ).range = (φ i).range.map (of i : F i →* PushoutI φ) := by
    ext g
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨x, rfl⟩, of_apply_eq_base φ i x⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, (of_apply_eq_base φ i x).symm⟩
  rw [factor, ← index_comap, he, comap_map_eq_self_of_injective (of_injective hi i)]

theorem factor_relIndex {i j : Bool} (hne : i ≠ j) :
    (factor φ j).relIndex (factor φ i) = (φ i).range.index := by
  rw [← inf_relIndex_right, factor, factor,
    inf_of_range_eq_base_range hi hne.symm]
  exact base_relIndex φ hi i

end BassSerre.Amalgam

namespace BassSerre.FreeProduct

open Monoid.Coprod

variable (A B : Type*) [Group A] [Group B]

theorem first_relIndex : (second A B).relIndex (first A B) = Nat.card A := by
  rw [← inf_relIndex_left (first A B), inf_eq_bot, relIndex_bot_left]
  exact (Nat.card_congr (MonoidHom.ofInjective inl_injective).toEquiv).symm

theorem second_relIndex : (first A B).relIndex (second A B) = Nat.card B := by
  rw [← inf_relIndex_right (first A B), inf_eq_bot, relIndex_bot_left]
  exact (Nat.card_congr (MonoidHom.ofInjective inr_injective).toEquiv).symm

end BassSerre.FreeProduct
