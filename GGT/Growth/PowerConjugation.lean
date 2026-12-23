/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.QuasiIsometry
public import GGT.Growth.Integers
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Short words from conjugation to a power

**Source.** Cyr, Franks, Kra and Petite,
[Examples 3.7](https://sites.math.northwestern.edu/~kra/papers/distortion.pdf#page=6).
Their base expansion argument in BS(1,q) uses just one relation. We retain
the word lengths of the two elements to allow any generating family.
-/

public section

namespace Group.Generators

open Multiplicative Set

variable {G ι : Type*} [Group G] (P : Generators G ι) {a t : G} {q : ℕ}

theorem wordLength_pow_le (a : G) (n : ℕ) :
    P.wordLength (a ^ n) ≤ n * P.wordLength a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (P.wordLength_mul_le _ _).trans (Nat.add_le_add ih le_rfl)

variable (h : t * a * t⁻¹ = a ^ q) (hq : 1 < q)

include h hq

/-- Each additional base-q digit costs one conjugation and at most q - 1 copies of a. -/
theorem wordLength_pow_lt_base {r k : ℕ} (hk : k < q ^ r) :
    P.wordLength (a ^ k) ≤ ((q - 1) * P.wordLength a + 2 * P.wordLength t) * r := by
  induction r generalizing k with
  | zero =>
    rw [pow_zero] at hk
    simp [show k = 0 by omega]
  | succ r ih =>
    have hd : k / q < q ^ r := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
      rwa [← pow_succ])
    have he : a ^ k = t * a ^ (k / q) * t⁻¹ * a ^ (k % q) := by
      have hc : t * a ^ (k / q) * t⁻¹ = (a ^ q) ^ (k / q) :=
        (map_pow (MulAut.conj t) a (k / q)).trans (congrArg (· ^ (k / q)) h)
      rw [hc, ← pow_mul, ← pow_add, Nat.div_add_mod]
    have hm := (P.wordLength_pow_le a (k % q)).trans
      (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (Nat.mod_lt k (by omega : 0 < q))))
    rw [he, Nat.mul_succ]
    refine (P.wordLength_mul_le _ _).trans ?_
    have hc := P.wordLength_mul_le (t * a ^ (k / q)) t⁻¹
    rw [wordLength_inv] at hc
    have := P.wordLength_mul_le t (a ^ (k / q))
    have := ih hd
    omega

/-- Counting distinct powers yields a quantitative exponential lower bound. -/
theorem pow_le_wordGrowth_of_conjugation [Finite ι] (ha : ¬ IsOfFinOrder a) (r : ℕ) :
    q ^ r ≤ P.wordGrowth (((q - 1) * P.wordLength a + 2 * P.wordLength t) * r) := by
  have hi := injective_pow_iff_not_isOfFinOrder.mpr ha
  rw [← Finset.card_range (q ^ r), ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard_of_injOn (a ^ ·)
    (fun _ hk ↦ P.wordLength_pow_lt_base h hq (Finset.mem_range.mp hk)) hi.injOn
    (P.finite_wordBall _)

theorem not_subexponential_of_conjugation [Finite ι] (ha : ¬ IsOfFinOrder a) :
    ¬ HasSubexponentialGrowth P.wordGrowth := by
  intro hp
  let C := (q - 1) * P.wordLength a + 2 * P.wordLength t
  have hs := hp.comp_mul (Nat.succ_pos C)
  obtain ⟨r, hr⟩ := (HasSubexponentialGrowth.iff_eventually_lt_pow.mp hs q
    (by exact_mod_cast hq)).exists
  have he := (P.pow_le_wordGrowth_of_conjugation h hq ha r).trans
    (P.wordGrowth_mono (Nat.mul_le_mul_right r (Nat.le_succ C)))
  exact he.not_gt (by exact_mod_cast hr)

/-- No affine function of the ambient word length bounds all exponents. -/
theorem exists_short_power (C : ℕ) : ∃ k : ℕ, C * P.wordLength (a ^ k) + C < k := by
  let D := (q - 1) * P.wordLength a + 2 * P.wordLength t
  have hs : HasSubexponentialGrowth (fun r ↦ C * (D * (r + 1)) + C) := by
    apply HasSubexponentialGrowth.of_polynomial_bound (C * D + C * D + C) 1
    filter_upwards [Filter.eventually_ge_atTop 1] with r hr
    rw [pow_one, Nat.mul_succ, Nat.mul_add, ← Nat.mul_assoc, Nat.add_mul, Nat.add_mul]
    have := Nat.le_mul_of_pos_right (C * D) hr
    have := Nat.le_mul_of_pos_right C hr
    omega
  obtain ⟨r, hr⟩ := (HasSubexponentialGrowth.iff_eventually_lt_pow.mp hs q
    (by exact_mod_cast hq)).exists
  have he : q ^ r < q ^ (r + 1) := pow_lt_pow_right₀ hq (Nat.lt_succ_self r)
  refine ⟨q ^ r, lt_of_le_of_lt
    (Nat.add_le_add (Nat.mul_le_mul_left C (P.wordLength_pow_lt_base h hq he))
      (le_refl C)) ?_⟩
  exact_mod_cast hr

/-- Even for arbitrary finite generators on the integers, the cyclic map
cannot be a quasi-isometric embedding. -/
theorem not_quasiIsometricEmbedding_of_conjugation {κ : Type*} [Finite κ]
    (Q : Generators (Multiplicative ℤ) κ) :
    ¬ Q.IsQuasiIsometricEmbedding P (zpowersHom G a) := by
  intro hf
  have hu : Int.unitStep.IsQuasiIsometricEmbedding P (zpowersHom G a) :=
    hf.comp (Int.unitStep.isQuasiIsometry_id Q).embedding
  obtain ⟨C, _, hc⟩ := hu.wordLength_bounds
  obtain ⟨k, hk⟩ := P.exists_short_power h hq C
  let z := ofAdd (k : ℤ)
  have h₁ : k ≤ Int.unitStep.wordLength z := by
    have hz : (k : ℤ) ∈ Int.unitStep.schreierBall (0 : ℤ) (Int.unitStep.wordLength z) :=
      Int.unitStep.mem_schreierBall_iff.mpr ⟨z, le_rfl, show (k : ℤ) + 0 = k from add_zero _⟩
    rw [Int.unitStep_schreierBall, Set.mem_Icc] at hz
    omega
  have h₂ := (hc 1 z).2
  simp only [map_one, inv_one, one_mul, z, zpowersHom_apply, toAdd_ofAdd, zpow_natCast] at h₂
  exact hk.not_ge (h₁.trans h₂)

end Group.Generators
