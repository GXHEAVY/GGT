/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Data.Set.Card
import Mathlib.Order.Int.LeastGreatest

/-!
# A cyclic subgroup from a nested translate

**Source.** Behrstock, *Geometric Group Theory: An Introduction*,
[Theorem 4.9](https://people.math.osu.edu/davis.12/courses/8800/Behrstock.pdf#page=8).
We use a finite difference as a transversal in place of the counting homomorphism.
-/

public section

open Filter Set

namespace Subgroup

variable {G : Type*} [Group G] {S : Set G} {g : G}

/-- The orbit of a point in the difference enters the set precisely at time zero. -/
theorem zpow_mul_mem_iff_nonneg (hs : ∀ x ∈ S, g * x ∈ S)
    {y : G} (hy : y ∈ S) (ho : g⁻¹ * y ∉ S) (n : ℤ) : g ^ n * y ∈ S ↔ 0 ≤ n := by
  have step (k : ℤ) (hk : g ^ k * y ∈ S) : g ^ (k + 1) * y ∈ S := by
    rw [add_comm, zpow_add, zpow_one, mul_assoc]
    exact hs _ hk
  induction n using Int.induction_on with
  | zero => simp [hy]
  | succ i ih => exact iff_of_true (step _ (ih.mpr (by omega))) (by omega)
  | pred i ih =>
    refine iff_of_false (fun h ↦ ?_) (by omega)
    cases i with
    | zero => exact ho (by simpa using h)
    | succ j =>
      have h' := step _ h
      rw [sub_add_cancel] at h'
      have := ih.mp h'
      omega

/-- If a left translate is strictly nested in a right almost invariant set,
each right coset of the cyclic subgroup meets the difference. -/
theorem exists_zpow_mul_mem_diff (hs : ∀ x ∈ S, g * x ∈ S)
    (ha : ∀ u, ∀ᶠ x in cofinite, x * u ∈ S ↔ x ∈ S)
    (hne : ∃ y ∈ S, g⁻¹ * y ∉ S) (x : G) :
    ∃ n : ℤ, g ^ n * x ∈ S ∧ g⁻¹ * (g ^ n * x) ∉ S := by
  obtain ⟨y, hy, ho⟩ := hne
  have mem := zpow_mul_mem_iff_nonneg hs hy ho
  have hg : orderOf g = 0 := by
    apply orderOf_eq_zero_iff'.mpr
    intro n hn he
    have hn' := (mem (-n)).mp (by simpa [zpow_neg, he] using hy)
    omega
  have hi : Function.Injective (fun n : ℤ ↦ g ^ n * y) :=
    (mul_left_injective y).comp
      (injective_zpow_iff_not_isOfFinOrder.mpr (orderOf_eq_zero_iff.mp hg))
  have he : ∀ᶠ n : ℤ in cofinite, g ^ n * x ∈ S ↔ 0 ≤ n := by
    filter_upwards [hi.tendsto_cofinite.eventually (ha (y⁻¹ * x))] with n h
    simpa only [mul_assoc, mul_inv_cancel_left] using h.trans (mem n)
  obtain ⟨l, hl⟩ := (eventually_cofinite.mp he).bddBelow
  obtain ⟨r, hr⟩ := (eventually_cofinite.mp he).bddAbove
  have low : ∃ b : ℤ, ∀ n : ℤ, g ^ n * x ∈ S → b ≤ n := by
    refine ⟨min l 0, fun n hn ↦ ?_⟩
    by_cases h : 0 ≤ n
    · exact (min_le_right ..).trans h
    exact (min_le_left ..).trans (hl (show ¬(g ^ n * x ∈ S ↔ 0 ≤ n) from fun e ↦ h (e.mp hn)))
  have high : ∃ n : ℤ, g ^ n * x ∈ S := by
    let n := max r 0 + 1
    have he' : g ^ n * x ∈ S ↔ 0 ≤ n := by
      by_contra h
      have : n ≤ r := hr h
      omega
    exact ⟨n, he'.mpr (by omega)⟩
  obtain ⟨n, hn, hmin⟩ := Int.exists_least_of_bdd low high
  refine ⟨n, hn, fun h ↦ ?_⟩
  have : n ≤ n - 1 := hmin _ (by
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, mul_assoc]
    exact h)
  omega

/-- The gap is a transversal for right cosets. Inversion converts these to
the left cosets used by the quotient in Mathlib. -/
theorem index_zpowers_of_nested (hs : ∀ x ∈ S, g * x ∈ S)
    (ha : ∀ u, ∀ᶠ x in cofinite, x * u ∈ S ↔ x ∈ S)
    (hne : ∃ y ∈ S, g⁻¹ * y ∉ S) :
    (zpowers g).index = {y ∈ S | g⁻¹ * y ∉ S}.ncard := by
  let T := {y ∈ S | g⁻¹ * y ∉ S}
  let f := fun x : T ↦ (↑(x.val⁻¹) : G ⧸ zpowers g)
  have hi : Function.Injective f := by
    intro x y h
    have hm : (x.val⁻¹)⁻¹ * y.val⁻¹ ∈ zpowers g := QuotientGroup.eq.mp h
    rw [inv_inv] at hm
    obtain ⟨n, hn⟩ := mem_zpowers_iff.mp hm
    have he : g ^ n * y.val = x.val := by rw [hn, inv_mul_cancel_right]
    have h₁ := (zpow_mul_mem_iff_nonneg hs y.property.1 y.property.2 n).mp
      (he.symm ▸ x.property.1)
    have h₂ : ¬0 ≤ n - 1 := by
      intro hle
      have hy := (zpow_mul_mem_iff_nonneg hs y.property.1 y.property.2 _).mpr hle
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, mul_assoc, he] at hy
      exact x.property.2 hy
    rw [show n = 0 by omega, zpow_zero, one_mul] at he
    exact Subtype.ext he.symm
  have hu : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨n, hn, ho⟩ := exists_zpow_mul_mem_diff hs ha hne x⁻¹
    refine ⟨⟨_, hn, ho⟩, QuotientGroup.eq.mpr ?_⟩
    simp only [inv_inv, inv_mul_cancel_right]
    exact zpow_mem (mem_zpowers g) _
  rw [index_eq_card, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective f ⟨hi, hu⟩).symm

/-- A finite nonempty gap between nested translates gives finite index. -/
theorem finiteIndex_zpowers_of_nested (hs : ∀ x ∈ S, g * x ∈ S)
    (ha : ∀ u, ∀ᶠ x in cofinite, x * u ∈ S ↔ x ∈ S)
    (hne : ∃ y ∈ S, g⁻¹ * y ∉ S) (hf : {y ∈ S | g⁻¹ * y ∉ S}.Finite) :
    (zpowers g).FiniteIndex := by
  rw [finiteIndex_iff, index_zpowers_of_nested hs ha hne]
  exact ((Set.ncard_pos hf).mpr hne).ne'

end Subgroup
