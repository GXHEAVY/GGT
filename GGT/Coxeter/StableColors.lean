/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Coxeter.WallColors

/-!
# Stable word length from two powers with fixed colors

**Source.** [Januszkiewicz, Lemmas 1–3](https://www.impan.pl/shop/publication/transaction/download/product/88898#page=3)
partitions mirrors into orbits for a torsion-free subgroup and embeds the
chambers in a product of trees. We work with a homomorphism realising the
finite exponents instead. Each color separately satisfies a four-point
inequality. This computes speed for an element in the kernel from the
inversions of the element and its square.
-/

@[expose] public section

namespace CoxeterSystem

open Set
open scoped symmDiff

variable {B W H : Type*} [Group W] [Group H] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (f : W →* H)

/-- Left inversions of w whose color is c. -/
def inversionsOfColor (c : H) (w : W) : Set W := cs.leftInversions w ∩ {t | f t = c}

/-- Length counted only in color c. -/
noncomputable def colorLength (c : H) (w : W) : ℕ := (cs.inversionsOfColor f c w).ncard

theorem finite_inversionsOfColor (c : H) (w : W) : (cs.inversionsOfColor f c w).Finite :=
  (cs.finite_leftInversions w).inter_of_left _

theorem sum_colorLength_of_mem (w : W) {C : Finset H}
    (hm : ∀ t ∈ cs.leftInversions w, f t ∈ C) :
    ∑ c ∈ C, cs.colorLength f c w = cs.length w := by
  classical
  let T := (cs.finite_leftInversions w).toFinset
  have h : T.card = ∑ c ∈ C, (T.filter fun t ↦ f t = c).card :=
    Finset.card_eq_sum_card_fiberwise (by simpa [T] using hm : ∀ t ∈ T, f t ∈ C)
  have e : (↑T : Set W) = cs.leftInversions w := by simp [T]
  rw [← cs.ncard_leftInversions, ← e, ncard_coe_finset, h]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← ncard_coe_finset, colorLength, inversionsOfColor]
  congr 1
  ext t
  simp [T]

theorem sum_colorLength [Fintype H] (w : W) :
    ∑ c : H, cs.colorLength f c w = cs.length w :=
  cs.sum_colorLength_of_mem f w fun _ _ ↦ Finset.mem_univ _

variable {cs f} (hf : cs.PreservesFiniteExponents f)

include hf in
private theorem color_four_point (c : H) (x y z : W) :
    let X := cs.inversionsOfColor f c x
    let Y := cs.inversionsOfColor f c y
    let Z := cs.inversionsOfColor f c z
    Y.ncard + (X ∆ Z).ncard ≤ max (X.ncard + (Y ∆ Z).ncard) (Z.ncard + (X ∆ Y).ncard) := by
  intro X Y Z
  have hx : X.Finite := cs.finite_inversionsOfColor f c x
  have hy : Y.Finite := cs.finite_inversionsOfColor f c y
  have hz : Z.Finite := cs.finite_inversionsOfColor f c z
  have nested : X ∩ Y ⊆ Z ∨ Y ∩ Z ⊆ X := by
    by_contra! hn
    obtain ⟨t, ⟨htx, hty⟩, htz⟩ := Set.not_subset.mp hn.1
    obtain ⟨u, ⟨huy, huz⟩, hux⟩ := Set.not_subset.mp hn.2
    have h : cs.WallsCross t u :=
      ⟨⟨x, htx.1, fun hu ↦ hux ⟨hu, huy.2⟩⟩, ⟨z, huz.1, fun ht ↦ htz ⟨ht, hty.2⟩⟩,
        y, hty.1, huy.1⟩
    exact hf.ne_of_cross h ((show f t = c from htx.2).trans (show f u = c from huy.2).symm)
  have := ncard_symmDiff_add_twice hx hy
  have := ncard_symmDiff_add_twice hy hz
  have := ncard_symmDiff_add_twice hx hz
  rcases nested with h | h
  · have he := ncard_le_ncard (show X ∩ Y ⊆ X ∩ Z from
      fun _ hh ↦ ⟨hh.1, h hh⟩) (hx.inter_of_left Z)
    omega
  · have he := ncard_le_ncard (show Y ∩ Z ⊆ X ∩ Z from
      fun _ hh ↦ ⟨h hh, hh.2⟩) (hx.inter_of_left Z)
    omega

private theorem color_dist (c : H) {x : W} (h : ∀ t, Commute (f x) (f t)) (n m : ℕ) :
    (cs.inversionsOfColor f c (x ^ n) ∆ cs.inversionsOfColor f c (x ^ (n + m))).ncard =
      cs.colorLength f c (x ^ m) := by
  let σ : Equiv.Perm W := (MulAut.conj x).toEquiv
  have hc : σ '' {t | f t = c} = {t | f t = c} := by
    ext t
    obtain ⟨t, rfl⟩ := σ.surjective t
    simp only [mem_image, σ.injective.eq_iff, exists_eq_right]
    change f t = c ↔ f (x * t * x⁻¹) = c
    rw [map_mul, map_mul, (h t).eq, map_inv, mul_inv_cancel_right]
  have ha : σ.IsWallCocycle (cs.inversionsOfColor f c x)
      (fun k ↦ cs.inversionsOfColor f c (x ^ k)) :=
    (cs.isWallCocycle_leftInversions x).restrict hc
  rw [ha.add n m, symmDiff_symmDiff_cancel_left, ncard_image_of_injective _ (σ ^ n).injective]
  rfl

include hf in
private theorem color_recurrence (c : H) {x : W} (h : ∀ t, Commute (f x) (f t)) (n : ℕ) :
    let d (i : ℕ) := cs.colorLength f c (x ^ i)
    d (n + 2) + d 1 ≤ max (d n + d 1) (d (n + 1) + d 2) ∧
    d (n + 1) + d 2 ≤ max (d n + d 1) (d (n + 2) + d 1) := by
  have hl := color_four_point hf c (x ^ n) (x ^ (n + 2)) (x ^ (n + 1))
  have hr := color_four_point hf c (x ^ n) (x ^ (n + 1)) (x ^ (n + 2))
  dsimp only at hl hr
  rw [symmDiff_comm (cs.inversionsOfColor f c (x ^ (n + 2)))] at hl
  rw [color_dist (cs := cs) c h n 1, color_dist (cs := cs) c h n 2,
    color_dist (cs := cs) c h (n + 1) 1] at hl hr
  exact ⟨hl, hr⟩

/-- For a tree displacement sequence the second displacement already
determines its slope, including the case when it has decreased. -/
private theorem growth_of_recurrence (d : ℕ → ℕ) (hz : d 0 = 0)
    (h : ∀ n, d (n + 2) + d 1 ≤ max (d n + d 1) (d (n + 1) + d 2) ∧
            d (n + 1) + d 2 ≤ max (d n + d 1) (d (n + 2) + d 1))
    (hb : d 2 ≤ 2 * d 1) (n : ℕ) :
    n * (d 2 - d 1) ≤ d n ∧ d n ≤ n * (d 2 - d 1) + d 1 := by
  by_cases hd : d 2 ≤ d 1
  · rw [Nat.sub_eq_zero_of_le hd, Nat.mul_zero, zero_add]
    refine ⟨Nat.zero_le _, ?_⟩
    suffices d n ≤ d 1 ∧ d (n + 1) ≤ d 1 from this.1
    induction n with
    | zero => simp [hz]
    | succ n ih =>
      have := le_max_iff.mp (h n).1
      change d (n + 1) ≤ d 1 ∧ d (n + 2) ≤ d 1
      omega
  · have he (m : ℕ) : d m ≤ d (m + 1) ∧ d (m + 1) = d 1 + m * (d 2 - d 1) := by
      induction m with
      | zero => simp [hz]
      | succ m ih =>
        have h₁ := le_max_iff.mp (h m).1
        have h₂ := le_max_iff.mp (h m).2
        rw [Nat.succ_mul]
        change d (m + 1) ≤ d (m + 2) ∧ d (m + 2) = _
        omega
    cases n with
    | zero => simp [hz]
    | succ n =>
      have := he n
      rw [Nat.succ_mul]
      omega

include hf

/-- If x acts trivially on all colors, the positive part of the change
from x to x² gives the growth rate of each color. -/
theorem PreservesFiniteExponents.bounds_of_color (c : H) {x : W}
    (h : ∀ t, Commute (f x) (f t)) (n : ℕ) :
    let k := cs.colorLength f c (x ^ 2) - cs.colorLength f c x
    n * k ≤ cs.colorLength f c (x ^ n) ∧
      cs.colorLength f c (x ^ n) ≤ n * k + cs.colorLength f c x := by
  let d (i : ℕ) := cs.colorLength f c (x ^ i)
  have hz : d 0 = 0 := by simp [d, colorLength, inversionsOfColor]
  have hb : d 2 ≤ 2 * d 1 := by
    have e := ncard_symmDiff_add_twice (cs.finite_inversionsOfColor f c (x ^ 1))
      (cs.finite_inversionsOfColor f c (x ^ (1 + 1)))
    rw [color_dist (cs := cs) c h 1 1] at e
    have he := ncard_le_ncard (inter_subset_left (s := cs.inversionsOfColor f c (x ^ 1))
      (t := cs.inversionsOfColor f c (x ^ (1 + 1))))
      (cs.finite_inversionsOfColor f c (x ^ 1))
    simp only [d, colorLength, Nat.reduceAdd] at e he ⊢
    omega
  simpa only [d, pow_one] using growth_of_recurrence d hz (color_recurrence hf c h) hb n

omit hf in
theorem mem_colors_pow {x : W} (h : ∀ t, Commute (f x) (f t)) {C : Finset H}
    (hm : ∀ t ∈ cs.leftInversions x, f t ∈ C) (n : ℕ) :
    ∀ t ∈ cs.leftInversions (x ^ n), f t ∈ C := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', cs.leftInversions_mul]
    intro t ht
    rcases symmDiff_subset_union ht with ha | ⟨u, he, rfl⟩
    · exact hm _ ha
    · rw [MulAut.conj_apply, map_mul, map_mul, map_inv, (h u).eq, mul_inv_cancel_right]
      exact ih _ he

/-- The total error at any power is bounded by the original length. -/
theorem PreservesFiniteExponents.bounds_of_central {x : W} (h : ∀ t, Commute (f x) (f t))
    {C : Finset H} (hm : ∀ t ∈ cs.leftInversions x, f t ∈ C) (n : ℕ) :
    let k := ∑ c ∈ C, (cs.colorLength f c (x ^ 2) - cs.colorLength f c x)
    n * k ≤ cs.length (x ^ n) ∧ cs.length (x ^ n) ≤ n * k + cs.length x := by
  dsimp only
  rw [Finset.mul_sum, ← cs.sum_colorLength_of_mem f (x ^ n) (mem_colors_pow h hm n),
    ← cs.sum_colorLength_of_mem f x hm,
    ← Finset.sum_add_distrib]
  exact ⟨Finset.sum_le_sum fun c _ ↦ (hf.bounds_of_color c h n).1,
    Finset.sum_le_sum fun c _ ↦ (hf.bounds_of_color c h n).2⟩

/-- If the image of x commutes with every color, only x and x² are needed.
The subtraction in each summand is truncated separately in ℕ. -/
theorem PreservesFiniteExponents.stableWordLength_of_colors {x : W}
    (h : ∀ t, Commute (f x) (f t)) {C : Finset H}
    (hm : ∀ t ∈ cs.leftInversions x, f t ∈ C) :
    cs.generators.stableWordLength x =
      (↑(∑ c ∈ C, (cs.colorLength f c (x ^ 2) - cs.colorLength f c x)) : ℝ) := by
  apply le_antisymm
  · apply cs.generators.stableWordLength_le _ (B := cs.length x)
    intro n
    rw [cs.generators_wordLength, mul_comm]
    exact_mod_cast (hf.bounds_of_central h hm n).2
  · apply cs.generators.le_stableWordLength
    intro n
    rw [cs.generators_wordLength, mul_comm]
    exact_mod_cast (hf.bounds_of_central h hm n).1

variable [Fintype H]

theorem PreservesFiniteExponents.stableWordLength_of_central {x : W}
    (h : ∀ t, Commute (f x) (f t)) :
    cs.generators.stableWordLength x =
      (↑(∑ c : H, (cs.colorLength f c (x ^ 2) - cs.colorLength f c x)) : ℝ) :=
  hf.stableWordLength_of_colors h fun _ _ ↦ Finset.mem_univ _

/-- For a finite target, take d to be the order of the image of w.
Then the speed is determined by the colors of the inversions at d and 2d. -/
theorem PreservesFiniteExponents.stableWordLength_eq (w : W) :
    let d := orderOf (f w)
    cs.generators.stableWordLength w =
      (↑(∑ c : H, (cs.colorLength f c (w ^ (2 * d)) - cs.colorLength f c (w ^ d))) : ℝ) / d := by
  intro d
  have h : f (w ^ d) = 1 := by rw [map_pow, pow_orderOf_eq_one]
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (orderOf_pos (f w)).ne'
  rw [eq_div_iff hd, mul_comm, ← cs.generators.stableWordLength_pow,
    hf.stableWordLength_of_central (x := w ^ d) (by simp [h, Commute, SemiconjBy]),
    Nat.mul_comm 2 d, pow_mul]


end CoxeterSystem
