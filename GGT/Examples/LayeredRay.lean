/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.QuasiIsometryDoubling
public import Mathlib.Topology.Instances.Nat
import Mathlib.Data.Set.Finite.List
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Finite balls do not suffice for invariance of doubling

**Source.** Ceccherini-Silberstein, Grigorchuk and de la Harpe,
[Proposition 38, footnote 4](https://arxiv.org/pdf/1603.04212#page=22).
Our example illustrates the uniformity hypothesis with a ray whose layers
are the sets of binary words of each length.
-/

@[expose] public section

namespace LayeredRay

open Metric Set

abbrev Word := List Bool

/-- Distinct words pay one plus their length difference. -/
noncomputable scoped instance wordMetric : MetricSpace Word where
  dist x y := dist x.length y.length + if x = y then 0 else 1
  dist_self x := by simp
  dist_comm x y := by
    rw [dist_comm x.length]
    split_ifs <;> grind
  dist_triangle x y z := by
    have h := dist_triangle x.length y.length z.length
    split_ifs <;> grind
  eq_of_dist_eq_zero := by
    intro x y h
    by_contra he
    simp only [he, ↓reduceIte] at h
    linarith [dist_nonneg (x := x.length) (y := y.length)]

theorem dist_word (x y : Word) :
    dist x y = dist x.length y.length + if x = y then 0 else 1 := rfl

theorem length_quasiIsometry : QuasiIsometry (List.length : Word → ℕ) := by
  refine ⟨⟨1, 1, le_rfl, zero_le_one, fun x y ↦ ?_⟩, 0, le_rfl, fun n ↦ ?_⟩
  · rw [dist_word]
    split_ifs <;> constructor <;> linarith
  · exact ⟨List.replicate n false, by simp⟩

private theorem le_add_of_dist {x y r : ℕ} (h : dist x y ≤ r) : x ≤ y + r := by
  rw [Nat.dist_eq] at h
  have := sub_le_iff_le_add'.mp (le_trans (le_abs_self _) h)
  exact_mod_cast this

theorem finite_closedBall (x : Word) (r : ℕ) : (closedBall x r).Finite := by
  refine (List.finite_length_le Bool (x.length + r)).subset fun y hy ↦ ?_
  have h := mem_closedBall.mp hy
  rw [dist_word] at h
  apply le_add_of_dist
  split_ifs at h <;> linarith

/-- Prepending one bit embeds two copies at distance two. -/
theorem doubling : HasDoublingCondition Word := by
  let f := fun p : Bool × Word ↦ p.1 :: p.2
  have hi : Function.Injective f := by
    rintro ⟨b, x⟩ ⟨c, y⟩ h
    simpa [f] using h
  refine ⟨2, fun s ↦ ⟨(Finset.univ ×ˢ s).image f, ?_, fun y hy ↦ ?_⟩⟩
  · simp [Finset.card_image_of_injective _ hi]
  · obtain ⟨⟨b, x⟩, hx, rfl⟩ := Finset.mem_image.mp hy
    refine ⟨x, (Finset.mem_product.mp hx).2, ?_⟩
    rw [dist_word, Nat.dist_eq]
    simp [f]
    linarith

theorem not_doubling_nat : ¬ HasDoublingCondition ℕ := by
  rintro ⟨r, hr⟩
  obtain ⟨t, ht, hd⟩ := hr (Finset.range (r + 1))
  have hsub : t ⊆ Finset.range (r + r + 1) := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hd y hy
    rw [dist_comm] at hxy
    have := le_add_of_dist hxy
    rw [Finset.mem_range] at hx ⊢
    omega
  have := Finset.card_le_card hsub
  rw [Finset.card_range] at ht this
  omega

theorem uniformlyLocallyFinite_nat : UniformlyLocallyFinite ℕ := by
  intro r
  refine ⟨2 * r + 1, fun x ↦ ?_⟩
  have hsub : closedBall x (r : ℝ) ⊆ (↑(Finset.Icc (x - r) (x + r)) : Set ℕ) := by
    intro y hy
    have h := mem_closedBall.mp hy
    have h₁ := le_add_of_dist h
    rw [dist_comm] at h
    have h₂ := le_add_of_dist h
    exact Finset.mem_Icc.mpr ⟨by omega, h₁⟩
  refine ⟨(Finset.finite_toSet _).subset hsub,
    (ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_⟩
  rw [ncard_coe_finset, Nat.card_Icc]
  omega

theorem not_uniformlyLocallyFinite : ¬ UniformlyLocallyFinite Word :=
  fun h ↦ not_doubling_nat ((length_quasiIsometry.doubling_iff h uniformlyLocallyFinite_nat).mp
    doubling)

end LayeredRay
