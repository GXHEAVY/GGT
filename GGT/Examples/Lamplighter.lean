/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.RestrictedWreath
public import GGT.Amenability.Solvable
public import GGT.Growth.RestrictedWreath
public import GGT.Growth.Integers
public import GGT.Growth.Linear
public import GGT.GroupAction.FiniteSubgroups
public import Mathlib.Data.ZMod.Basic

/-!
# The two-state lamplighter group

**Sources.** [*Amenability 2*, Exercise 0.2](https://www.ias.edu/sites/default/files/math/wam/TNEx02.pdf#page=1)
and [Meintrup and Schick, Corollary 8](https://arxiv.org/pdf/math/0209163#page=6).
The finite subgroups have unbounded orders although every nontrivial torsion
element is an involution.
-/

@[expose] public section

open Group MulAction Multiplicative

theorem RestrictedWreath.not_wordHyperbolic (D Q : Type*) [Group D] [Group Q]
    [Nontrivial D] [Finite D] [Infinite Q] : ¬WordHyperbolic (RestrictedWreath D Q) := by
  intro h
  obtain ⟨N, hN⟩ := h.bounded_finite_subgroups
  obtain ⟨H, hf, hc⟩ := exists_subgroup_card_pow D Q N
  have he := hN H hf
  rw [hc] at he
  exact Nat.lt_two_pow_self.not_ge
    ((Nat.pow_le_pow_left (Finite.one_lt_card (α := D)) N).trans he)

namespace Lamplighter

abbrev Lamp := Multiplicative (ZMod 2)
abbrev Line := Multiplicative ℤ
abbrev L := RestrictedWreath Lamp Line

private theorem lamp_cases (d : Lamp) : d = 1 ∨ d = ofAdd 1 := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  obtain ⟨z, rfl⟩ := ofAdd.surjective d
  rcases h z with rfl | rfl <;> simp

def switch : Generators Lamp Unit where
  val _ := ofAdd 1
  closure_eq_top := by
    rw [Subgroup.eq_top_iff']
    intro g
    rcases lamp_cases g with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure ⟨(), rfl⟩

/-- Change the lamp at the current position, or move one step to the right. -/
noncomputable def generators : Generators L (Unit ⊕ Unit) :=
  RestrictedWreath.generators switch Int.unitStep

theorem amenable : HasInvariantProbability L L :=
  RestrictedWreath.amenable_iff.mpr
    ⟨HasInvariantProbability.of_finite, HasInvariantProbability.of_commutative⟩

theorem pow_le_wordGrowth (n : ℕ) : 2 ^ n ≤ generators.wordGrowth (2 * n) :=
  RestrictedWreath.pow_le_wordGrowth switch Int.unitStep n

theorem not_subexponential {ι : Type*} [Finite ι] (P : Generators L ι) :
    ¬ HasSubexponentialGrowth P.wordGrowth :=
  RestrictedWreath.not_subexponential switch Int.unitStep P

theorem finite_subgroups (n : ℕ) :
    ∃ H : Subgroup L, Finite H ∧ Nat.card H = 2 ^ n := by
  have hc : Nat.card Lamp = 2 := by
    change Nat.card (ZMod 2) = 2
    rw [Nat.card_eq_fintype_card, ZMod.card]
  simpa only [hc] using RestrictedWreath.exists_subgroup_card_pow Lamp Line n

theorem not_wordHyperbolic : ¬ WordHyperbolic L :=
  RestrictedWreath.not_wordHyperbolic Lamp Line

theorem square_of_position_one {x : L} (hx : x.val.right = 1) : x ^ 2 = 1 := by
  rw [pow_two]
  apply Subtype.ext
  apply RegularWreathProduct.ext
  · funext i
    change x.val.left i * x.val.left (x.val.right⁻¹ * i) = 1
    rw [hx, inv_one, one_mul]
    rcases lamp_cases (x.val.left i) with h | h <;> rw [h] <;> decide
  · simp [hx]

theorem torsion_iff (x : L) : IsOfFinOrder x ↔ x.val.right = 1 := by
  constructor
  · intro hx
    have he : IsOfFinOrder (RestrictedWreath.position Lamp Line x) := by
      obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, h, map_one]⟩
    exact he.eq_one'
  · exact fun hx ↦ isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, square_of_position_one hx⟩

theorem torsion_square {x : L} (hx : IsOfFinOrder x) : x ^ 2 = 1 :=
  square_of_position_one ((torsion_iff x).mp hx)

theorem oneEnded : OneEnded L := by
  have : Infinite L := Infinite.of_injective (RestrictedWreath.move Lamp Line)
    RestrictedWreath.move_injective
  let := generators.mulCayley_locallyFinite
  rcases subsingleton_or_nontrivial (SimpleGraph.mulCayley (Set.range generators.val)).end
      with h | h
  · exact generators.oneEnded_iff.mpr (Nat.card_eq_one_iff_unique.mpr
      ⟨h, generators.mulCayley_connected.exists_end⟩)
  have he := (generators.amenable_iff_two_ends h).mp amenable
  exact (not_subexponential generators (generators.linear_iff_two_ends.mpr he).subexponential).elim

end Lamplighter
