/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.BassSerre.CosetEnds
public import GGT.BassSerre.ProductIndex

/-!
# Ends of free products and amalgams

**Sources.** *Groups acting on trees*,
[Theorems 4.3 and 4.7](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf)
and Druţu and Kapovich, [Exercise 9.4](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=308).
We express the degree conditions in the original groups. For infinite factors use
[Conner and Mihalik, Theorem 1.2](https://msp.org/agt/2014/14-6/agt-v14-n6-p12-p.pdf#page=3).
-/

public section

namespace BassSerre.FreeProduct

open Monoid.Coprod SimpleGraph

variable {A B : Type*} [Group A] [Group B]

theorem neighbor_card (x : Vertex (first A B) (second A B)) :
    ((tree A B).neighborSet x).ncard = Nat.card A ∨
      ((tree A B).neighborSet x).ncard = Nat.card B := by
  simpa only [first_relIndex, second_relIndex] using neighbor_relIndex (first A B) (second A B) x

variable [Finite A] [Finite B] {ι : Type*} [Finite ι] (P : Group.Generators (A ∗ B) ι)

local instance : Finite (first A B) := (Set.finite_range (inl : A →* A ∗ B)).to_subtype
local instance : Finite (second A B) := (Set.finite_range (inr : B →* A ∗ B)).to_subtype

/-- The action has finite stabilisers and exactly two vertex orbits. -/
theorem exists_ends_equiv :
    Nonempty ((mulCayley (Set.range P.val)).end ≃ (tree A B).end) :=
  BassSerre.exists_ends_equiv _ _ (isTree A B) P

omit [Finite ι] in
theorem isEmpty_ends (h : Nat.card A = 1 ∨ Nat.card B = 1) :
    IsEmpty (mulCayley (Set.range P.val)).end := by
  apply BassSerre.isEmpty_ends (first A B) (second A B) P range_inl_sup_range_inr
  rwa [first_relIndex, second_relIndex]

/-- The infinite dihedral case. -/
theorem card_ends (ha : Nat.card A = 2) (hb : Nat.card B = 2) :
    Nat.card (mulCayley (Set.range P.val)).end = 2 := by
  apply BassSerre.card_ends _ _ (isTree A B) P
  · rwa [first_relIndex]
  · rwa [second_relIndex]

/-- This conclusion is independent of the finite generators used for the free product. -/
theorem uncountable_ends (ha : 2 ≤ Nat.card A) (hb : 2 ≤ Nat.card B)
    (h : 3 ≤ Nat.card A ∨ 3 ≤ Nat.card B) :
    Uncountable (mulCayley (Set.range P.val)).end := by
  apply BassSerre.uncountable_ends _ _ (isTree A B) P
  · rwa [first_relIndex]
  · rwa [second_relIndex]
  · rwa [first_relIndex, second_relIndex]

end BassSerre.FreeProduct

namespace BassSerre.Amalgam

open Monoid Monoid.PushoutI SimpleGraph

variable {F : Bool → Type*} [∀ i, Group (F i)] {H : Type*} [Group H]
    (φ : ∀ i, H →* F i) (hi : ∀ i, Function.Injective (φ i))
    {ι : Type*} [Finite ι] (P : Group.Generators (PushoutI φ) ι)

omit [Finite ι] in
include hi in
/-- Both inclusions are proper and of finite index. It suffices to assume
infinitude and finite generation on the first side. -/
theorem one_end [Infinite (F false)] [Group.FG (F false)]
    (h : ∀ i, 2 ≤ (φ i).range.index) :
    Nat.card (mulCayley (Set.range P.val)).end = 1 := by
  have : Infinite (factor φ false) :=
    Infinite.of_injective _ (MonoidHom.ofInjective (of_injective hi false)).injective
  have hfg : (factor φ false).FG :=
    Group.fg_of_surjective (of false : F false →* PushoutI φ).rangeRestrict_surjective
  apply BassSerre.one_end _ _ (isTree φ) _ _ hfg P
  · rw [factor_relIndex φ hi (by decide : false ≠ true)]
    exact h false
  · rw [factor_relIndex φ hi (by decide : true ≠ false)]
    exact h true

variable [∀ i, Finite (F i)]

local instance (i : Bool) : Finite (factor φ i) :=
  (Set.finite_range (of i : F i →* PushoutI φ)).to_subtype

include hi

omit [Finite ι] in
theorem isEmpty_ends (h : ∃ i, (φ i).range.index = 1) :
    IsEmpty (mulCayley (Set.range P.val)).end := by
  apply BassSerre.isEmpty_ends _ _ P (sup_eq_top φ)
  rw [factor_relIndex φ hi (by decide : false ≠ true),
    factor_relIndex φ hi (by decide : true ≠ false)]
  rcases h with ⟨_ | _, he⟩
  · exact Or.inl he
  · exact Or.inr he

theorem card_ends (h : ∀ i, (φ i).range.index = 2) :
    Nat.card (mulCayley (Set.range P.val)).end = 2 := by
  apply BassSerre.card_ends _ _ (isTree φ) P
  · exact (factor_relIndex φ hi (by decide : false ≠ true)).trans (h false)
  · exact (factor_relIndex φ hi (by decide : true ≠ false)).trans (h true)

theorem uncountable_ends (h : ∀ i, 2 ≤ (φ i).range.index) (k : ∃ i, 3 ≤ (φ i).range.index) :
    Uncountable (mulCayley (Set.range P.val)).end := by
  have ha := factor_relIndex φ hi (by decide : false ≠ true)
  have hb := factor_relIndex φ hi (by decide : true ≠ false)
  apply BassSerre.uncountable_ends _ _ (isTree φ) P
  · rw [ha]; exact h false
  · rw [hb]; exact h true
  · rw [ha, hb]
    rcases k with ⟨_ | _, hi⟩
    · exact Or.inl hi
    · exact Or.inr hi

end BassSerre.Amalgam
