/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.FiniteIndex
import Mathlib.Tactic.Ring

/-!
# Subexponential growth by contraction into two smaller balls

**Source.** Bartholdi, [*The growth of Grigorchuk's torsion group*,
Propositions 4.2–4.3](https://arxiv.org/pdf/math/0012108#page=3).
We isolate the qualitative consequence of the section count. We allow
a subexponential factor and avoid estimating the optimal growth exponent.
-/

public section

open Filter Topology

namespace HasSubexponentialGrowth

variable {v f : ℕ → ℕ} {q : ℕ} {b : ℝ}

private theorem bound_all (hb : 1 < b) {k : ℕ}
    (h : ∀ᶠ n in atTop, (v n : ℝ) ≤ b ^ (k * n)) :
    ∃ C : ℕ, ∀ n, (v n : ℝ) ≤ C * b ^ (k * n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  obtain ⟨C, hC⟩ := ((Set.finite_Iio N).image v).bddAbove
  refine ⟨C + 1, fun n ↦ ?_⟩
  rcases lt_or_ge n N with hn | hn
  · have hc : v n ≤ C := hC ⟨n, hn, rfl⟩
    exact (Nat.cast_le.mpr (Nat.le_succ_of_le hc)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb.le))
  exact (hN n hn).trans (le_mul_of_one_le_left (by positivity) (by simp))

/-- Once the exponent is at least 2q, contraction saves two powers of
b per unit radius. One absorbs the overhead and we retain the other. -/
private theorem lower_exponent (hb : 1 < b) (hf : HasSubexponentialGrowth f)
    (h : ∀ᶠ n in atTop, ∃ a d, q * (a + d) + n ≤ q * n ∧
      v n ≤ f n * (v a * v d))
    {k : ℕ} (hk : 2 * q ≤ k) (hv : ∀ᶠ n in atTop, (v n : ℝ) ≤ b ^ (k * n)) :
    ∀ᶠ n in atTop, (v n : ℝ) ≤ b ^ ((k - 1) * n) := by
  obtain ⟨C, hC⟩ := bound_all hb hv
  have he := iff_eventually_lt_pow.mp (hf.const_mul (C * C)) b hb
  filter_upwards [h, he, eventually_ge_atTop 1] with n hn hen hnpos
  obtain ⟨a, d, had, ha⟩ := hn
  have hm : n + (k * a + k * d) ≤ (k - 1) * n := by
    have ht := Nat.mul_le_mul_right (n - (a + d)) hk
    rw [Nat.mul_assoc, Nat.mul_sub q, Nat.mul_sub k, Nat.mul_add k] at ht
    rw [Nat.sub_mul, one_mul]
    omega
  have hb' : 0 < b := zero_lt_one.trans hb
  push_cast at hen
  calc
    (v n : ℝ) ≤ f n * ((v a : ℝ) * v d) := by exact_mod_cast ha
    _ ≤ f n * ((C * b ^ (k * a)) * (C * b ^ (k * d))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hC a) (hC d) (by positivity) (by positivity))
        (by positivity)
    _ = (C * C * (f n : ℝ)) * b ^ (k * a + k * d) := by rw [pow_add]; ring
    _ ≤ b ^ n * b ^ (k * a + k * d) := mul_le_mul_of_nonneg_right hen.le (by positivity)
    _ ≤ b ^ ((k - 1) * n) := by rw [← pow_add]; exact pow_le_pow_right₀ hb.le hm

/-- An exponential upper bound can be improved to subexponential growth
if two subproblems have total size at most a fixed fraction of the input. -/
theorem of_contracting_pair (hq : 0 < q) (hf : HasSubexponentialGrowth f)
    (hv : ∃ A : ℕ, ∀ n, v n ≤ A ^ n)
    (h : ∀ᶠ n in atTop, ∃ a d, q * (a + d) + n ≤ q * n ∧
      v n ≤ f n * (v a * v d)) : HasSubexponentialGrowth v := by
  classical
  apply iff_eventually_lt_pow.mpr
  intro c hc
  have ht : Tendsto (fun b : ℝ ↦ b ^ (2 * q)) (𝓝[>] 1) (𝓝 1) := by
    have hp : Continuous (fun b : ℝ ↦ b ^ (2 * q)) := continuous_id.pow _
    simpa only [one_pow] using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 1)
      (hp.tendsto 1)
  obtain ⟨b, hb, hbc⟩ := ((show ∀ᶠ b : ℝ in 𝓝[>] 1, 1 < b from self_mem_nhdsWithin).and
    (ht.eventually_lt_const hc)).exists
  have he : ∃ k : ℕ, ∀ᶠ n in atTop, (v n : ℝ) ≤ b ^ (k * n) := by
    obtain ⟨A, hA⟩ := hv
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (A : ℝ) hb
    refine ⟨k, Eventually.of_forall fun n ↦ ?_⟩
    rw [pow_mul]
    exact (show (v n : ℝ) ≤ (A : ℝ) ^ n by exact_mod_cast hA n).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hk.le n)
  have hk : Nat.find he < 2 * q := by
    by_contra! hn
    exact Nat.find_min he (show Nat.find he - 1 < Nat.find he by omega)
      (lower_exponent hb hf h hn (Nat.find_spec he))
  filter_upwards [Nat.find_spec he, eventually_ge_atTop 1] with n hn hpos
  rw [pow_mul] at hn
  exact hn.trans_lt (pow_lt_pow_left₀
    ((pow_le_pow_right₀ hb.le hk.le).trans_lt hbc) (by positivity) (by omega))

end HasSubexponentialGrowth
