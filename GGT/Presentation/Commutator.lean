/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Presentation.Filling
public import Mathlib.GroupTheory.Commutator.Basic

/-!
# Filling commutators of powers

**Source.** Timothy Riley, *What is a Dehn function?*,
[Proposition 2.11](https://pi.math.cornell.edu/~riley/papers/What_is_a_Dehn_function/What_is_a_Dehn_function.pdf#page=7).
The cost of commuting a pair of letters gives an upper bound for the cost
of commuting their powers. Mathlib uses the commutator x y x⁻¹ y⁻¹.
-/

public section

namespace Group.HasAreaLE

open scoped commutatorElement

variable {F : Type*} [Group F] {S : Set F} {x y : F} {n : ℕ}

theorem relator (hx : x ∈ S) : HasAreaLE S x 1 := by
  simpa using conjugate_relator hx 1

theorem inv (h : HasAreaLE S x n) : HasAreaLE S x⁻¹ n := by
  obtain ⟨l, hl, rfl, ha⟩ := h
  refine ⟨(l.map fun a ↦ a⁻¹).reverse, by simpa, (List.prod_inv_reverse l).symm, ?_⟩
  intro t ht
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ht)
  obtain ⟨a, r, hr, rfl⟩ := ha p hp
  exact ⟨a, r⁻¹, by simpa only [inv_inv] using hr.symm, by simp [mul_assoc]⟩

theorem conj (h : HasAreaLE S x n) (g : F) : HasAreaLE S (g * x * g⁻¹) n := by
  obtain ⟨l, hl, rfl, ha⟩ := h
  refine ⟨l.map (MulAut.conj g), by simpa, (map_list_prod (MulAut.conj g) l).symm, ?_⟩
  intro t ht
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
  obtain ⟨a, r, hr, rfl⟩ := ha p hp
  exact ⟨g * a, r, hr, by simp [MulAut.conj_apply, mul_assoc]⟩

theorem swap (h : HasAreaLE S ⁅x, y⁆ n) : HasAreaLE S ⁅y, x⁆ n := by
  simpa only [commutatorElement_inv] using h.inv

theorem inv_left (h : HasAreaLE S ⁅x, y⁆ n) : HasAreaLE S ⁅x⁻¹, y⁆ n := by
  rw [commutatorElement_inv_left]
  simpa only [inv_inv] using h.swap.conj x⁻¹

theorem pow_left (h : HasAreaLE S ⁅x, y⁆ n) (k : ℕ) : HasAreaLE S ⁅x ^ k, y⁆ (k * n) := by
  induction k with
  | zero => simpa using one S
  | succ k ih =>
    rw [pow_succ', commutatorElement_mul_left_eq_conj_mul, Nat.succ_mul]
    exact (ih.conj x).mul h

theorem zpow_left (h : HasAreaLE S ⁅x, y⁆ n) (k : ℤ) :
    HasAreaLE S ⁅x ^ k, y⁆ (k.natAbs * n) := by
  rcases k with k | k
  · simpa using h.pow_left k
  · simpa [zpow_negSucc] using (h.pow_left (k + 1)).inv_left

/-- Commuting two blocks of signed letters costs at most the product of their
lengths times the cost of commuting one pair. -/
theorem rectangle (h : HasAreaLE S ⁅x, y⁆ n) (k l : ℤ) :
    HasAreaLE S ⁅x ^ k, y ^ l⁆ (k.natAbs * l.natAbs * n) := by
  rw [Nat.mul_assoc]
  exact (h.swap.zpow_left l).swap.zpow_left k

end Group.HasAreaLE
