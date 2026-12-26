/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.StableLength
public import GGT.Growth.WordLength

/-!
# Stable word length

**Source.** Genevois,
[Introduction, p. 344](https://content.ems.press/assets/public/full-texts/serials/ggd/19/1/14298220/online/10.4171-ggd-822.pdf#page=2)
considers stable translation lengths for word metrics. We use a generating family
of any cardinality, requiring finiteness only for uniform comparison.
-/

@[expose] public section

namespace Group.Generators

open Filter Topology

variable {G H ι κ : Type*} [Group G] [Group H] (P : Generators G ι)

/-- The limiting length per copy of an element, for the specified generators. -/
noncomputable def stableWordLength (g : G) : ℝ :=
  let := P.normedGroup
  MulAction.stableLength g (1 : G)

private theorem dist_one_pow (g : G) (n : ℕ) :
    let := P.normedGroup
    dist (1 : G) (g ^ n • (1 : G)) = (P.wordLength (g ^ n) : ℝ) := by
  change (P.wordLength (1⁻¹ * (g ^ n * 1)) : ℝ) = _
  rw [inv_one, one_mul, mul_one]

theorem tendsto_stableWordLength (g : G) :
    Tendsto (fun n : ℕ ↦ (P.wordLength (g ^ n) : ℝ) / n) atTop (𝓝 (P.stableWordLength g)) := by
  let := P.normedGroup
  simpa only [P.dist_one_pow, stableWordLength] using MulAction.tendsto_stableLength g (1 : G)

theorem stableWordLength_nonneg (g : G) : 0 ≤ P.stableWordLength g := by
  let := P.normedGroup
  exact MulAction.stableLength_nonneg g (1 : G)

theorem stableWordLength_le_div (g : G) {n : ℕ} (hn : n ≠ 0) :
    P.stableWordLength g ≤ (P.wordLength (g ^ n) : ℝ) / n := by
  let := P.normedGroup
  rw [← P.dist_one_pow]
  exact MulAction.stableLength_le_div g _ hn

theorem le_stableWordLength (g : G) {L : ℝ}
    (h : ∀ n : ℕ, L * n ≤ (P.wordLength (g ^ n) : ℝ)) : L ≤ P.stableWordLength g := by
  apply ge_of_tendsto (P.tendsto_stableWordLength g)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr (h n)

theorem stableWordLength_le (g : G) {L B : ℝ}
    (h : ∀ n : ℕ, (P.wordLength (g ^ n) : ℝ) ≤ L * n + B) : P.stableWordLength g ≤ L := by
  have hb : Tendsto (fun n : ℕ ↦ B / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := hb.const_add L
  rw [add_zero] at ht
  apply le_of_tendsto_of_tendsto (P.tendsto_stableWordLength g) ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  simpa only [add_div, mul_div_cancel_right₀ L hn'.ne'] using
    div_le_div_of_nonneg_right (h n) hn'.le

theorem stableWordLength_pow (g : G) (n : ℕ) :
    P.stableWordLength (g ^ n) = n * P.stableWordLength g := by
  let := P.normedGroup
  exact MulAction.stableLength_pow g (1 : G) n

theorem stableWordLength_conj (g h : G) :
    P.stableWordLength (h * g * h⁻¹) = P.stableWordLength g := by
  let := P.normedGroup
  exact MulAction.stableLength_conj g h (1 : G)

theorem stableWordLength_le_length (g : G) :
    P.stableWordLength g ≤ (P.wordLength g : ℝ) := by
  simpa using P.stableWordLength_le_div g (n := 1) one_ne_zero

/-- An affine bound on the lengths of powers compares speeds without additive loss. -/
theorem stableWordLength_le_mul_of_pow_le (Q : Generators H κ) (g : G) (h : H) {A B : ℝ}
    (hd : ∀ n : ℕ, (P.wordLength (g ^ n) : ℝ) ≤ A * Q.wordLength (h ^ n) + B) :
    P.stableWordLength g ≤ A * Q.stableWordLength h := by
  let := P.normedGroup
  let := Q.normedGroup
  exact MulAction.stableLength_le_mul_of_dist_le g (1 : G) h (1 : H)
    (A := A) (B := B) (fun n ↦ by rw [P.dist_one_pow, Q.dist_one_pow]; exact hd n)

/-- A uniform bound on the image of each generator bounds stable word lengths. -/
theorem stableWordLength_map_le (Q : Generators H κ) (f : G →* H) {C : ℕ}
    (hf : ∀ i, Q.wordLength (f (P.val i)) ≤ C) (g : G) :
    Q.stableWordLength (f g) ≤ C * P.stableWordLength g := by
  apply Q.stableWordLength_le_mul_of_pow_le P _ _ (B := 0)
  intro n
  rw [← map_pow, add_zero]
  exact_mod_cast P.wordLength_map_le Q f hf (g ^ n)

/-- Although the speed depends on the finite family, vanishing is intrinsic. -/
theorem stableWordLength_eq_zero_iff [Finite ι] [Finite κ] (Q : Generators G κ) (g : G) :
    P.stableWordLength g = 0 ↔ Q.stableWordLength g = 0 := by
  obtain ⟨C, _, h⟩ := P.exists_wordLength_comparison Q
  have h₁ : Q.stableWordLength g ≤ C * P.stableWordLength g := by
    apply Q.stableWordLength_le_mul_of_pow_le P _ _ (B := 0)
    intro n
    rw [add_zero]
    exact_mod_cast (h (g ^ n)).1
  have h₂ : P.stableWordLength g ≤ C * Q.stableWordLength g := by
    apply P.stableWordLength_le_mul_of_pow_le Q _ _ (B := 0)
    intro n
    rw [add_zero]
    exact_mod_cast (h (g ^ n)).2
  constructor
  · intro he
    rw [he, mul_zero] at h₁
    exact le_antisymm h₁ (Q.stableWordLength_nonneg g)
  · intro he
    rw [he, mul_zero] at h₂
    exact le_antisymm h₂ (P.stableWordLength_nonneg g)

/-- An element conjugate to a proper power has zero speed for every generating family. -/
theorem stableWordLength_eq_zero_of_conjugation {g t : G} {q : ℕ} (he : t * g * t⁻¹ = g ^ q)
    (hq : 1 < q) : P.stableWordLength g = 0 := by
  have h := P.stableWordLength_conj g t
  rw [he, stableWordLength_pow] at h
  exact (mul_eq_zero.mp (show ((q : ℝ) - 1) * P.stableWordLength g = 0 by
    rw [sub_mul, h, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hq.ne'))

end Group.Generators
