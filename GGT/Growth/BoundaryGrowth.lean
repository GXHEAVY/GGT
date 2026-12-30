/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.Isoperimetry
public import GGT.Growth.Type
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Boundary estimates from word growth

**Sources.** [Druţu and Kapovich, Corollary 8.93, p. 284](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=304)
give the polynomial and logarithmic bounds. Compare
[Correia and Troyanov, Corollaries 3.7–8, p. 10](https://arxiv.org/pdf/2308.15376#page=10).
We use the ball count for either vertex boundary of a finite set. Only
a lower growth comparison is required.
-/

@[expose] public section

open GrowthFunction

namespace Group.Generators

variable {G ι : Type*} [Group G] (P : Generators G ι) [Finite ι]

/-- Round the d-th root of N up. The d-th power increases by at most a factor 2^d. -/
private theorem root_bounds {d N : ℕ} (hd : 0 < d) (hN : 1 < N) :
    ∃ k : ℕ, N ≤ k ^ d ∧ k ^ d ≤ 2 ^ d * N := by
  have hex : ∃ k : ℕ, N ≤ k ^ d := ⟨N, Nat.le_self_pow hd.ne' _⟩
  let k := Nat.find hex
  have hk : N ≤ k ^ d := Nat.find_spec hex
  have hk' : 1 < k := by
    by_contra! h
    have := Nat.pow_le_pow_left h d
    rw [one_pow] at this
    omega
  have hp := Nat.find_min hex (show k - 1 < k by omega)
  refine ⟨k, hk, (Nat.pow_le_pow_left (show k ≤ 2 * (k - 1) by omega) d).trans ?_⟩
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (le_of_not_ge hp)

/-- The power form also makes sense in degree one for a nonempty set. -/
theorem boundary_of_power_bound {d a b : ℕ} (hd : 0 < d) (ha : 0 < a)
    (h : ∀ n : ℕ, n ^ d ≤ a * P.wordGrowth (b * n))
    {s B : Set G} (hs : s.Finite) (hne : s.Nonempty) (hB : P.IsVertexBoundary s B) :
    s.ncard ^ (d - 1) ≤ (2 * b) ^ d * (2 ^ d * (a * 2)) * B.ncard ^ d := by
  have hpos := (Set.ncard_pos hs).mpr hne
  obtain ⟨k, hk, hk'⟩ := root_bounds hd (N := a * (2 * s.ncard))
    (lt_of_lt_of_le (by omega : 1 < 2 * s.ncard) (Nat.le_mul_of_pos_left _ ha))
  have hv := Nat.le_of_mul_le_mul_left (hk.trans (h k)) ha
  have hu := P.ncard_le_growth_boundary hs hB hv
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    _ = s.ncard ^ d := by rw [← pow_succ, Nat.sub_add_cancel hd]
    _ ≤ (2 * (b * k) * B.ncard) ^ d := Nat.pow_le_pow_left hu d
    _ = (2 * b) ^ d * k ^ d * B.ncard ^ d := by rw [← mul_assoc 2 b, mul_pow, mul_pow]
    _ ≤ (2 * b) ^ d * (2 ^ d * (a * (2 * s.ncard))) * B.ncard ^ d :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk')
    _ = _ := by ac_rfl

theorem exists_power_boundary {d : ℕ} (hd : 0 < d)
    (h : (monomial d).type ≤ (step P.wordGrowth_mono).type) :
    ∃ K : ℕ, 0 < K ∧ ∀ {s B : Set G}, s.Finite → s.Nonempty → P.IsVertexBoundary s B →
      s.ncard ^ (d - 1) ≤ K * B.ncard ^ d := by
  rw [← step_pow_type, type_le_iff, step_le_step] at h
  obtain ⟨a, b, ha, hb, hv⟩ := h.exists_mul_bound P.wordGrowth_mono P.wordGrowth_pos
  exact ⟨(2 * b) ^ d * (2 ^ d * (a * 2)), by positivity,
    fun hs hne hB ↦ P.boundary_of_power_bound hd ha hv hs hne hB⟩

/-- An integer form of the logarithmic bound. It includes singleton sets. -/
theorem boundary_of_two_pow {a b : ℕ} (ha : 0 < a)
    (h : ∀ n : ℕ, 2 ^ n ≤ a * P.wordGrowth (b * n))
    {s B : Set G} (hs : s.Finite) (hB : P.IsVertexBoundary s B) :
    s.ncard ≤ 2 * (b * (a + (Nat.log 2 s.ncard + 2))) * B.ncard := by
  apply P.ncard_le_growth_boundary hs hB
  apply Nat.le_of_mul_le_mul_left _ ha
  refine le_trans ?_ (h _)
  rw [pow_add, pow_succ (2 : ℕ) (Nat.log 2 s.ncard + 1), mul_comm 2 s.ncard]
  exact Nat.mul_le_mul a.lt_two_pow_self.le
    (Nat.mul_le_mul_right _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le)

theorem log_boundary_of_two_pow {a b : ℕ} (ha : 0 < a)
    (h : ∀ n : ℕ, 2 ^ n ≤ a * P.wordGrowth (b * n))
    {s B : Set G} (hs : s.Finite) (hsize : 2 ≤ s.ncard) (hB : P.IsVertexBoundary s B) :
    (s.ncard : ℝ) / Real.log s.ncard ≤
      ((2 * (b * (a + 3)) : ℕ) : ℝ) / Real.log 2 * B.ncard := by
  have hp := Nat.log_pos (by decide : 1 < 2) hsize
  have he : a + (Nat.log 2 s.ncard + 2) ≤ (a + 3) * Nat.log 2 s.ncard := by
    rw [add_mul]
    have := Nat.le_mul_of_pos_right a hp
    omega
  have hcard : s.ncard ≤ 2 * (b * (a + 3)) * B.ncard * Nat.log 2 s.ncard := by
    refine (P.boundary_of_two_pow ha h hs hB).trans ?_
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul_left b he))).trans_eq (by ac_rfl)
  apply (div_le_iff₀ (Real.log_pos (by exact_mod_cast (show 1 < s.ncard by omega)))).mpr
  have hl : (Nat.log 2 s.ncard : ℝ) ≤ Real.log s.ncard / Real.log 2 := by
    simpa [Real.logb] using Real.natLog_le_logb s.ncard 2
  calc
    _ ≤ ((2 * (b * (a + 3)) : ℕ) : ℝ) * B.ncard * (Nat.log 2 s.ncard : ℝ) := by
      exact_mod_cast hcard
    _ ≤ _ := (mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq (by ring)

private theorem two_pow_step :
    ∃ h : Monotone (fun n : ℕ ↦ (2 : ℕ) ^ n), step h ≤ exponential := by
  refine ⟨fun _ _ he ↦ Nat.pow_le_pow_right (by decide) he,
    1, 1, zero_lt_one, zero_lt_one, fun r ↦ ?_⟩
  simp only [one_mul]
  apply NNReal.coe_le_coe.mp
  simp only [step, exponential, NNReal.coe_add, NNReal.coe_one,
    Nat.cast_pow, Nat.cast_ofNat]
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
  refine (pow_le_pow_left₀ (by norm_num) he _).trans ?_
  rw [← Real.exp_natCast_mul, mul_one]
  exact (Real.exp_le_exp.mpr ((Nat.floor_le r.coe_nonneg).trans
    (le_add_of_nonneg_right zero_le_one))).trans (le_add_of_nonneg_right zero_le_one)

/-- The constant is uniform over finite sets for a fixed growth comparison. -/
theorem exists_log_boundary (h : exponential.type ≤ (step P.wordGrowth_mono).type) :
    ∃ K : ℝ, 0 < K ∧ ∀ {s B : Set G}, s.Finite → 2 ≤ s.ncard → P.IsVertexBoundary s B →
      (s.ncard : ℝ) / Real.log s.ncard ≤ K * B.ncard := by
  obtain ⟨hm, he⟩ := two_pow_step
  have hc := (step_le_step hm P.wordGrowth_mono).mp (he.trans (type_le_iff.mp h))
  obtain ⟨a, b, ha, hb, hv⟩ := hc.exists_mul_bound P.wordGrowth_mono P.wordGrowth_pos
  exact ⟨((2 * (b * (a + 3)) : ℕ) : ℝ) / Real.log 2,
    div_pos (by positivity) (Real.log_pos (by norm_num)),
    fun hs hsize hB ↦ P.log_boundary_of_two_pow ha hv hs hsize hB⟩

end Group.Generators
