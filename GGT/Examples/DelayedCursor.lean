/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.RestrictedWreath
public import GGT.Growth.PowerConjugation
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Prescribing short elements of given orders

**Source.** Brieussel and Zheng,
[§2.1, pp. 11–14](https://archive.ymsc.tsinghua.edu.cn/pacm_download/21/12007-annals.2021.193.1.1_Radom_walks.pdf#page=11)
use diagonal products of wreath products, including dihedral lamps. Here we
choose every nonnegative separation exactly once and prescribe the rotation
orders. Squaring two aligned reflections isolates a single coordinate.
-/

@[expose] public section

namespace DelayedCursor

open RestrictedWreath DihedralGroup Multiplicative

variable (p : ℕ → ℕ)

abbrev Factor (n : ℕ) := RestrictedWreath (DihedralGroup (2 * p n)) (Multiplicative ℤ)

/-- One shift, one reflection at the origin, one at the prescribed separation. -/
noncomputable def letter : Fin 3 → ∀ n, Factor p n
  | 0 => fun _ ↦ move _ _ (ofAdd 1)
  | 1 => fun _ ↦ lamp _ _ 1 (sr 1)
  | 2 => fun n ↦ lamp _ _ (ofAdd (n : ℤ)) (sr 0)

noncomputable def group : Subgroup (∀ n, Factor p n) := Subgroup.closure (Set.range (letter p))

noncomputable def generators : Group.Generators (group p) (Fin 3) where
  val b := ⟨letter p b, Subgroup.subset_closure ⟨b, rfl⟩⟩
  closure_eq_top := by
    rw [Subgroup.eq_top_iff']
    rintro ⟨x, hx⟩
    change x ∈ Subgroup.closure (Set.range (letter p)) at hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      exact Subgroup.subset_closure ⟨b, rfl⟩
    | one => exact Subgroup.one_mem _
    | mul x y hx hy h₁ h₂ => exact Subgroup.mul_mem _ h₁ h₂
    | inv x hx h => exact Subgroup.inv_mem _ h

local notation "C" => generators p

/-- At factor n the two switches now occupy the same site. Elsewhere they commute. -/
noncomputable def pulse (n : ℕ) : group p :=
  let t := (C).val 0 ^ n
  ((C).val 2 * (t * (C).val 1 * t⁻¹)) ^ 2

theorem pulse_length (n : ℕ) : (C).wordLength (pulse p n) ≤ 4 * n + 4 := by
  have hg (i : Fin 3) : (C).wordLength ((C).val i) ≤ 1 := by
    simpa using (C).wordLength_wordProd_le [(i, true)]
  let t := (C).val 0 ^ n
  have ht : (C).wordLength t ≤ n :=
    ((C).wordLength_pow_le _ n).trans (by simpa using Nat.mul_le_mul_left n (hg 0))
  have hi : (C).wordLength t⁻¹ ≤ n := by rwa [Group.Generators.wordLength_inv]
  apply ((C).wordLength_pow_le _ 2).trans
  apply (Nat.mul_le_mul_left _ ((C).wordLength_mul_le _ _)).trans
  apply (Nat.mul_le_mul_left _ (Nat.add_le_add (hg 2) ((C).wordLength_mul_le _ _))).trans
  have hs := ((C).wordLength_mul_le t ((C).val 1)).trans (Nat.add_le_add ht (hg 1))
  change 2 * (1 + ((C).wordLength (t * (C).val 1) + (C).wordLength t⁻¹)) ≤ _
  omega

private theorem pulse_coord (n k : ℕ) :
    (pulse p n).val k = (lamp _ _ (ofAdd (k : ℤ)) (sr 0) *
      lamp _ _ (ofAdd (n : ℤ)) (sr 1) : Factor p k) ^ 2 := by
  change ((letter p 2 k) * ((letter p 0 k) ^ n * letter p 1 k *
    ((letter p 0 k) ^ n)⁻¹)) ^ 2 = _
  simp only [letter, ← map_pow, move_lamp, mul_one]
  simp [← ofAdd_nsmul]

theorem pulse_eq_single (n : ℕ) :
    (pulse p n).val = Pi.mulSingle n
      (lamp _ _ (ofAdd (n : ℤ)) ((r 1 : DihedralGroup (2 * p n)) ^ 2)) := by
  classical
  funext k
  rw [pulse_coord]
  by_cases hk : k = n
  · subst k
    rw [Pi.mulSingle_eq_same, ← map_mul, sr_mul_sr, sub_zero, map_pow]
  · rw [Pi.mulSingle_eq_of_ne hk]
    have hn : ofAdd (k : ℤ) ≠ ofAdd (n : ℤ) := by simpa
    apply Subtype.ext
    ext j
    · by_cases hj : j = ofAdd (k : ℤ)
      · subst j
        simp [pow_two, hn]
      · by_cases ht : j = ofAdd (n : ℤ) <;> simp [pow_two, hj, ht, hn.symm]
    · simp [pow_two]

private theorem order_of_rotation (d : ℕ) :
    orderOf ((r 1 : DihedralGroup (2 * d)) ^ 2) = d := by
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, orderOf_r_one]
  · have h := pow_orderOf_eq_one ((r 1 : DihedralGroup (2 * d)) ^ 2)
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, orderOf_r_one] at h
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h

/-- The prescribed order, including zero for infinite order. -/
theorem orderOf_pulse (n : ℕ) : orderOf (pulse p n) = p n := by
  rw [← orderOf_injective (group p).subtype Subtype.coe_injective]
  change orderOf (pulse p n).val = _
  rw [pulse_eq_single, orderOf_piMulSingle, orderOf_injective _ (lamp_injective _),
    order_of_rotation]

theorem prescribed (n : ℕ) :
    ∃ g : group p, orderOf g = p n ∧ (C).wordLength g ≤ 4 * n + 4 :=
  ⟨pulse p n, orderOf_pulse p n, pulse_length p n⟩

end DelayedCursor
