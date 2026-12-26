/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.QuasiIsometry
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Analysis.Subadditive
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith

/-!
# Stable translation length

**Source.** Michigan Math 636, *Outer automorphism groups of free groups*,
[§22, Exercise 36](https://public.websites.umich.edu/~alexmw/Math636Notes.pdf#page=71)
asks for existence of the limit and independence of the initial point. Here
we use a group acting by isometries of a symmetric pseudometric space.
We also characterise positivity by the orbit map on the integers.
-/

@[expose] public section

namespace MulAction

open Filter Topology

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  (g : G) (x : X)

/-- Splitting an orbit segment into two pieces gives subadditive displacements. -/
theorem subadditive_dist_pow_smul : Subadditive (fun n : ℕ ↦ dist x (g ^ n • x)) := by
  intro m n
  calc
    _ ≤ _ := dist_triangle x (g ^ m • x) (g ^ (m + n) • x)
    _ = _ := by rw [pow_add, mul_smul, dist_smul]

/-- Average progress per step in the limit. The value is independent of `x`. -/
noncomputable def stableLength : ℝ := (subadditive_dist_pow_smul g x).lim

omit [IsIsometricSMul G X] in
private theorem bddBelow_dist_pow_smul :
    BddBelow (Set.range fun n : ℕ ↦ dist x (g ^ n • x) / n) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact div_nonneg dist_nonneg (Nat.cast_nonneg _)

/-- Fekete's lemma applied to displacement along the positive orbit. -/
theorem tendsto_stableLength :
    Tendsto (fun n : ℕ ↦ dist x (g ^ n • x) / n) atTop (𝓝 (stableLength g x)) :=
  (subadditive_dist_pow_smul g x).tendsto_lim (bddBelow_dist_pow_smul g x)

theorem stableLength_nonneg : 0 ≤ stableLength g x :=
  ge_of_tendsto (tendsto_stableLength g x)
    (Eventually.of_forall fun n ↦ div_nonneg dist_nonneg (Nat.cast_nonneg n))

/-- Every normalised positive displacement bounds the limit from above. -/
theorem stableLength_le_div {n : ℕ} (hn : n ≠ 0) :
    stableLength g x ≤ dist x (g ^ n • x) / n :=
  (subadditive_dist_pow_smul g x).lim_le_div (bddBelow_dist_pow_smul g x) hn

theorem stableLength_le_dist : stableLength g x ≤ dist x (g • x) := by
  simpa using stableLength_le_div g x one_ne_zero

/-- An affine upper bound for an orbit compared to another controls stable lengths.
The acting groups, spaces and basepoints may differ. -/
theorem stableLength_le_mul_of_dist_le
    {H Y : Type*} [Group H] [PseudoMetricSpace Y] [MulAction H Y] [IsIsometricSMul H Y]
    (h : H) (y : Y) {A B : ℝ}
    (hd : ∀ n : ℕ, dist x (g ^ n • x) ≤ A * dist y (h ^ n • y) + B) :
    stableLength g x ≤ A * stableLength h y := by
  have hb : Tendsto (fun n : ℕ ↦ B / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := ((tendsto_stableLength h y).const_mul A).add hb
  rw [add_zero] at ht
  apply le_of_tendsto_of_tendsto' (tendsto_stableLength g x) ht
  intro n
  simpa only [add_div, mul_div_assoc] using
    div_le_div_of_nonneg_right (hd n) (Nat.cast_nonneg n : 0 ≤ (n : ℝ))

private theorem stableLength_le_basepoint (y : X) : stableLength g x ≤ stableLength g y := by
  simpa using stableLength_le_mul_of_dist_le g x g y (A := 1) (B := 2 * dist x y) (fun n ↦ by
    have h := dist_triangle4 x y (g ^ n • y) (g ^ n • x)
    rw [dist_smul, dist_comm y x] at h
    linarith)

/-- Changing the basepoint costs at most twice the distance between the basepoints
before normalisation, so has no effect on the limit. -/
theorem stableLength_eq (y : X) : stableLength g x = stableLength g y :=
  le_antisymm (stableLength_le_basepoint g x y) (stableLength_le_basepoint g y x)

theorem stableLength_eq_zero_of_fixed (hx : g • x = x) : stableLength g x = 0 :=
  le_antisymm (by simpa [hx] using stableLength_le_dist g x) (stableLength_nonneg g x)

@[simp]
theorem stableLength_one : stableLength (1 : G) x = 0 :=
  stableLength_eq_zero_of_fixed _ _ (one_smul _ _)

/-- Taking a positive stride samples a subsequence with a different normalisation. -/
theorem stableLength_pow (n : ℕ) :
    stableLength (g ^ n) x = (n : ℝ) * stableLength g x := by
  by_cases hn : n = 0
  · simp [hn]
  have htop : Tendsto (fun m : ℕ ↦ n * m) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hn)) tendsto_id
  apply tendsto_nhds_unique (tendsto_stableLength (g ^ n) x)
  refine (((tendsto_stableLength g x).comp htop).const_mul (n : ℝ)).congr ?_
  intro m
  simp only [Function.comp_apply, pow_mul, Nat.cast_mul, ← mul_div_assoc]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hn)

@[simp]
theorem stableLength_inv : stableLength g⁻¹ x = stableLength g x := by
  apply tendsto_nhds_unique (tendsto_stableLength g⁻¹ x)
  refine (tendsto_stableLength g x).congr fun n ↦ ?_
  rw [inv_pow, ← dist_smul (g ^ n) x ((g ^ n)⁻¹ • x), smul_inv_smul, dist_comm]

theorem stableLength_conj (g h : G) (x : X) :
    stableLength (h * g * h⁻¹) x = stableLength g x := by
  rw [stableLength_eq (h * g * h⁻¹) x (h • x)]
  apply tendsto_nhds_unique (tendsto_stableLength _ _)
  refine (tendsto_stableLength g x).congr fun n ↦ ?_
  rw [conj_pow, mul_smul, inv_smul_smul, mul_smul, dist_smul]

theorem stableLength_eq_zero_of_isOfFinOrder (hg : IsOfFinOrder g) :
    stableLength g x = 0 := by
  obtain ⟨n, hn, he⟩ := hg.exists_pow_eq_one
  have h := stableLength_pow g x n
  rw [he, stableLength_one] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

/-- Any affine lower bound on displacement gives a lower bound on stable length. -/
theorem le_mul_stableLength_of_le_dist {A B L : ℝ}
    (hd : ∀ n : ℕ, L * n ≤ A * dist x (g ^ n • x) + B) :
    L ≤ A * stableLength g x := by
  have hb : Tendsto (fun n : ℕ ↦ B / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := ((tendsto_stableLength g x).const_mul A).add hb
  rw [add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← mul_div_assoc, ← add_div]
  exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr (hd n)

/-- Linear progress gives an exact stable length. -/
theorem stableLength_eq_of_dist_pow_smul {L : ℝ}
    (hd : ∀ n : ℕ, dist x (g ^ n • x) = n * L) :
    stableLength g x = L := by
  apply le_antisymm
  · have h := hd 1
    simp only [pow_one, Nat.cast_one, one_mul] at h
    exact (stableLength_le_dist g x).trans_eq h
  · simpa using le_mul_stableLength_of_le_dist g x (A := 1) (B := 0) (L := L)
      (fun n ↦ by simp [hd, mul_comm])

theorem stableLength_zpow (n : ℤ) :
    stableLength (g ^ n) x = |(n : ℝ)| * stableLength g x := by
  cases n with
  | ofNat n => simp [stableLength_pow]
  | negSucc n =>
    rw [Int.negSucc_eq, ← Nat.cast_succ, zpow_neg, zpow_natCast, stableLength_inv,
      stableLength_pow, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

theorem dist_pow_smul_le (n : ℕ) :
    dist x (g ^ n • x) ≤ (n : ℝ) * dist x (g • x) := by
  simpa using (subadditive_dist_pow_smul g x).apply_mul_add_le n 1 0

theorem dist_zpow_smul_le (n : ℤ) :
    dist x (g ^ n • x) ≤ |(n : ℝ)| * dist x (g • x) := by
  cases n with
  | ofNat n => simpa using dist_pow_smul_le g x n
  | negSucc n =>
    rw [Int.negSucc_eq, ← Nat.cast_succ, zpow_neg, zpow_natCast,
      ← dist_smul (g ^ (n + 1)) x ((g ^ (n + 1))⁻¹ • x), smul_inv_smul,
      dist_comm, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    exact dist_pow_smul_le g x _

/-- On the entire integer orbit the lower constant is the stable length and
the upper constant is the one-step displacement. -/
theorem dist_zpow_smul_bounds (m n : ℤ) :
    dist m n * stableLength g x ≤ dist (g ^ m • x) (g ^ n • x) ∧
      dist (g ^ m • x) (g ^ n • x) ≤ dist m n * dist x (g • x) := by
  have he : dist (g ^ m • x) (g ^ n • x) = dist x (g ^ (m - n) • x) := by
    rw [← dist_smul (g ^ n) x (g ^ (m - n) • x), ← mul_smul, ← zpow_add,
      add_sub_cancel, dist_comm]
  have hl := stableLength_le_dist (g ^ (m - n)) x
  rw [stableLength_zpow] at hl
  rw [he, Int.dist_eq, ← Int.cast_sub]
  exact ⟨hl, dist_zpow_smul_le g x _⟩

/-- The cyclic orbit map is quasi-isometrically embedded precisely when the
stable length is positive. In this case no additive error is needed. -/
theorem stableLength_pos_iff :
    0 < stableLength g x ↔ Metric.QuasiIsometricEmbedding (fun n : ℤ ↦ g ^ n • x) := by
  constructor
  · intro hp
    let A := max (max 1 (dist x (g • x))) (stableLength g x)⁻¹
    have ha : 1 ≤ A := (le_max_left _ _).trans (le_max_left _ _)
    refine ⟨A, 0, ha, le_rfl, fun m n ↦ ?_⟩
    simp only [add_zero]
    obtain ⟨h₁, h₂⟩ := dist_zpow_smul_bounds g x m n
    constructor
    · rw [mul_comm A]
      exact h₂.trans (mul_le_mul_of_nonneg_left
        ((le_max_right _ _).trans (le_max_left _ _)) dist_nonneg)
    · calc
        _ ≤ (stableLength g x)⁻¹ * dist (g ^ m • x) (g ^ n • x) := by
          rw [inv_mul_eq_div]
          exact (le_div_iff₀ hp).mpr h₁
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  · rintro ⟨A, B, hA, _, h⟩
    have hu : 1 ≤ A * stableLength g x := by
      apply le_mul_stableLength_of_le_dist g x (B := B)
      intro n
      simpa [Int.dist_eq] using (h 0 n).2
    by_contra! hn
    exact one_ne_zero ((hu.trans (mul_nonpos_of_nonneg_of_nonpos
      (zero_le_one.trans hA) hn)).antisymm zero_le_one)

end MulAction
