/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Coxeter.StableDihedral
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# A late first shortening and a nonconstant periodic error

**Source.** Mathlib's [Coxeter matrix of type I](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/GroupTheory/Coxeter/Matrix.lean#L154-L167)
uses exponent m + 2. We choose it even, then give a separate infinite
example with a commuting involution.
-/

set_option linter.privateModule false

namespace StableLengthTests

variable {W : Type*} [Group W]

example (cs : CoxeterSystem (CoxeterMatrix.A 2) W) :
    cs.generators.stableWordLength (cs.simple 0 * cs.simple 1) = 0 := by
  rw [cs.stableWordLength_pair, ite_eq_right (by decide)]

/-- The rank and the length are fixed at two. The first failure can be arbitrarily late. -/
example (k : ℕ) (cs : CoxeterSystem (CoxeterMatrix.I (2 * k)) W) :
    (∀ n ≤ k + 1, cs.length ((cs.simple 0 * cs.simple 1) ^ n) = 2 * n) ∧
      cs.length ((cs.simple 0 * cs.simple 1) ^ (k + 2)) ≠ 2 * (k + 2) := by
  have h : (CoxeterMatrix.I (2 * k)) 0 1 = 2 * k + 2 := rfl
  constructor
  · intro n hn
    rw [cs.length_pow_pair_iff, h]
    omega
  · rw [ne_eq, cs.length_pow_pair_iff, h]
    omega

private def diagram : CoxeterMatrix (Fin 3) where
  M := !![1, 0, 2; 0, 1, 2; 2, 2, 1]
  off_diagonal i j h := by fin_cases i <;> fin_cases j <;> first | contradiction | decide

open DihedralGroup

private def project : Fin 3 → DihedralGroup 0 := ![sr 0, sr 1, 1]

private theorem liftable : diagram.IsLiftable project := by
  unfold CoxeterMatrix.IsLiftable
  decide

variable (cs : CoxeterSystem diagram W)

private theorem translate (n : ℕ) :
    cs.length ((cs.simple 0 * cs.simple 1) ^ n) = 2 * n := by
  apply (cs.length_pow_simple_mul_simple_iff 0 1 n).mpr
  left
  have h := orderOf_map_dvd (cs.lift ⟨project, liftable⟩) (cs.simple 0 * cs.simple 1)
  rw [map_mul, cs.lift_apply_simple, cs.lift_apply_simple] at h
  change orderOf (sr 0 * sr 1 : DihedralGroup 0) ∣ _ at h
  simpa [orderOf_r_one] using h

private theorem commutes : Commute (cs.simple 0 * cs.simple 1) (cs.simple 2) := by
  have h (i : Fin 3) (hi : diagram i 2 = 2) : Commute (cs.simple i) (cs.simple 2) := by
    have e := cs.simple_mul_simple_pow i 2
    rw [hi, sq, mul_eq_one_iff_eq_inv] at e
    simpa [Commute, SemiconjBy] using e
  exact (h 0 rfl).mul_left (h 1 rfl)

/-- Translation times a commuting simple reflection has speed two and error n mod two. -/
private theorem length_with_flip (n : ℕ) :
    cs.length ((cs.simple 0 * cs.simple 1 * cs.simple 2) ^ n) = 2 * n + n % 2 := by
  let g := cs.simple 0 * cs.simple 1 * cs.simple 2
  have hle := cs.length_mul_le (g ^ n) (g ^ n)
  rw [← pow_add, show n + n = 2 * n by omega] at hle
  change cs.length ((cs.simple 0 * cs.simple 1 * cs.simple 2) ^ (2 * n)) ≤
    cs.length (g ^ n) + cs.length (g ^ n) at hle
  rw [(commutes cs).mul_pow, pow_mul (cs.simple 2), cs.simple_sq, one_pow, mul_one,
    translate] at hle
  change cs.length (g ^ n) = _
  have he : g ^ n = (cs.simple 0 * cs.simple 1) ^ n * cs.simple 2 ^ (n % 2) := by
    have hs : cs.simple 2 ^ n = cs.simple 2 ^ (n % 2) := by
      calc
        _ = cs.simple 2 ^ (n % 2 + 2 * (n / 2)) := by rw [Nat.mod_add_div]
        _ = _ := by rw [pow_add, pow_mul, cs.simple_sq, one_pow, mul_one]
    exact ((commutes cs).mul_pow n).trans (by rw [hs])
  rw [he] at hle ⊢
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with hz | hz
  · rw [hz, pow_zero, mul_one, translate, add_zero]
  · rw [hz, pow_one] at hle ⊢
    have h := cs.length_mul_simple ((cs.simple 0 * cs.simple 1) ^ n) 2
    rw [translate] at h
    omega

example : cs.generators.stableWordLength (cs.simple 0 * cs.simple 1 * cs.simple 2) = 2 := by
  apply le_antisymm
  · apply cs.generators.stableWordLength_le _ (B := 1)
    intro n
    rw [cs.generators_wordLength, length_with_flip]
    exact_mod_cast (show 2 * n + n % 2 ≤ 2 * n + 1 by omega)
  · apply cs.generators.le_stableWordLength
    intro n
    rw [cs.generators_wordLength, length_with_flip]
    exact_mod_cast Nat.le_add_right (2 * n) (n % 2)


end StableLengthTests
