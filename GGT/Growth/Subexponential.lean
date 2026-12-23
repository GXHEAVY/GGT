/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Subexponential growth of counting functions

**Source.** Tim Riley, *What is amenability?* (2009),
[“Amenability and growth”](https://pi.math.cornell.edu/~riley/Talks/What_is_amenability.pdf#page=8),
selects radii with small relative increases in ball size.
We isolate the argument for counting functions independently of any group action.

A positive sequence growing slower than every exponential has arbitrarily late steps
with relative increase as small as desired. For a nondecreasing sequence we extract
a subsequence along which the relative increase tends to zero.
-/

@[expose] public section

open Filter Topology

/-- A counting function grows subexponentially if it is little-o of every exponential
with real base strictly greater than one. -/
def HasSubexponentialGrowth (v : ℕ → ℕ) : Prop :=
  ∀ c : ℝ, 1 < c → Tendsto (fun n ↦ (v n : ℝ) / c ^ n) atTop (𝓝 0)

namespace HasSubexponentialGrowth

variable {v w : ℕ → ℕ}

/-- Equivalently, each exponential with base greater than one eventually dominates
the counting function. -/
theorem iff_eventually_lt_pow :
    HasSubexponentialGrowth v ↔ ∀ c : ℝ, 1 < c → ∀ᶠ n in atTop, (v n : ℝ) < c ^ n := by
  constructor
  · intro h c hc
    filter_upwards [(h c hc).eventually_lt_const zero_lt_one] with n hn
    exact (div_lt_one (pow_pos (zero_lt_one.trans hc) n)).mp hn
  · intro h c hc
    obtain ⟨b, hb, hbc⟩ := exists_between hc
    have hc' := zero_lt_one.trans hc
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (zero_lt_one.trans hb).le hc'.le) ((div_lt_one hc').mpr hbc)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg hc'.le _)) ?_
    filter_upwards [h b hb] with n hn
    rw [div_pow]
    exact div_le_div_of_nonneg_right hn.le (pow_nonneg hc'.le _)

theorem mono (hw : HasSubexponentialGrowth w) (hle : ∀ n, v n ≤ w n) :
    HasSubexponentialGrowth v := by
  intro c hc
  have hc' : 0 < c := zero_lt_one.trans hc
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hw c hc)
    (fun n ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg hc'.le _))
    (fun n ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr (hle n)) (pow_nonneg hc'.le _))

/-- Sampling at positive integral multiples preserves subexponential growth. -/
theorem comp_mul (h : HasSubexponentialGrowth v)
    {C : ℕ} (hC : 0 < C) : HasSubexponentialGrowth (fun n ↦ v (C * n)) := by
  apply iff_eventually_lt_pow.mpr
  intro c hc
  have ht : Tendsto (fun b : ℝ ↦ b ^ C) (𝓝[>] 1) (𝓝 1) := by
    have hp : Continuous (fun b : ℝ ↦ b ^ C) := continuous_id.pow C
    simpa only [one_pow] using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 1)
      (hp.tendsto 1)
  obtain ⟨b, hb, hbc⟩ := ((show ∀ᶠ b : ℝ in 𝓝[>] 1, 1 < b from self_mem_nhdsWithin).and
    (ht.eventually_lt_const hc)).exists
  have htop : Tendsto (fun n ↦ C * n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n hC) tendsto_id
  filter_upwards [htop.eventually (iff_eventually_lt_pow.mp h b hb)] with n hn
  rw [pow_mul] at hn
  exact hn.trans_le (pow_le_pow_left₀ (pow_nonneg (zero_lt_one.trans hb).le C) hbc.le n)

/-- An eventual polynomial upper bound implies subexponential growth. -/
theorem of_polynomial_bound (C d : ℕ) (h : ∀ᶠ n in atTop, v n ≤ C * n ^ d) :
    HasSubexponentialGrowth v := by
  intro c hc
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt d hc).const_mul (C : ℝ)
  rw [mul_zero] at ht
  have hc' : 0 < c := zero_lt_one.trans hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg hc'.le _)) ?_
  filter_upwards [h] with n hn
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hn) (pow_nonneg hc'.le _)

/-- A uniform lower bound greater than one on all later growth factors would force
exponential growth. -/
theorem exists_succ_lt_mul (hv : HasSubexponentialGrowth v) (hpos : ∀ n, 0 < v n)
    {c : ℝ} (hc : 1 < c) (N : ℕ) :
    ∃ n ≥ N, (v (n + 1) : ℝ) < c * v n := by
  have hc' : 0 < c := zero_lt_one.trans hc
  by_contra! h
  have hmono : MonotoneOn (fun n ↦ (v n : ℝ) / c ^ n) {n | N ≤ n} := by
    apply monotoneOn_nat_Ici_of_le_succ
    intro n hn
    rw [pow_succ, ← div_div, div_right_comm]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ hc').mpr
      (by rw [mul_comm]; exact h n hn)) (pow_nonneg hc'.le _)
  have hN : 0 < (v N : ℝ) / c ^ N := div_pos (Nat.cast_pos.mpr (hpos N)) (pow_pos hc' _)
  obtain ⟨n, hn, hlt⟩ :=
    ((eventually_ge_atTop N).and ((hv c hc).eventually_lt_const hN)).exists
  exact hlt.not_ge (hmono (show N ≤ N from le_rfl) hn hn)

/-- Along some strictly increasing sequence of radii the number of new points divided
by the current ball size tends to zero. -/
theorem exists_strictMono_tendsto_boundary (hv : HasSubexponentialGrowth v)
    (hpos : ∀ n, 0 < v n) :
    ∃ r : ℕ → ℕ, StrictMono r ∧
      Tendsto (fun n ↦ ((v (r n + 1) - v (r n) : ℕ) : ℝ) / v (r n)) atTop (𝓝 0) := by
  have step (n : ℕ) : ∃ k ≥ n,
      ((v (k + 1) - v k : ℕ) : ℝ) / v k ≤ 1 / (n + 1 : ℝ) := by
    have he : 0 < 1 / (n + 1 : ℝ) := by positivity
    obtain ⟨k, hk, h⟩ := hv.exists_succ_lt_mul hpos (lt_add_of_pos_right 1 he) n
    refine ⟨k, hk, ?_⟩
    by_cases hm : v k ≤ v (k + 1)
    · rw [Nat.cast_sub hm, div_le_iff₀ (Nat.cast_pos.mpr (hpos k))]
      rw [add_mul, one_mul] at h
      rw [sub_le_iff_le_add, add_comm (_ * _ : ℝ)]
      exact h.le
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hm), Nat.cast_zero, zero_div]
      exact he.le
  choose r hr h using step
  obtain ⟨φ, hφ, hstrict⟩ := strictMono_subseq_of_id_le hr
  refine ⟨r ∘ φ, hstrict, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    (fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun n ↦ h (φ n))

end HasSubexponentialGrowth
