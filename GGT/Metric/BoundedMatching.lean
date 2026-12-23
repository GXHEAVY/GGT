/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.QuasiIsometryDoubling
public import Mathlib.Topology.MetricSpace.Antilipschitz
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bounded perturbations to bi-Lipschitz equivalences

**Source.** Kevin Whyte, [Theorem 2](https://arxiv.org/pdf/math/9704202#page=2).
We give a direct matching proof using the doubling condition for nonamenability.
Uniform separation enters only after constructing the bijection.
-/

public section

namespace Metric

open NNReal

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y}

/-- A quasi-isometric embedding into a space satisfying the doubling condition
can be made injective by a bounded perturbation. -/
theorem QuasiIsometricEmbedding.exists_injective_near (hf : QuasiIsometricEmbedding f)
    (hx : UniformlyLocallyFinite X) (hy : UniformlyLocallyFinite Y)
    (h : HasDoublingCondition Y) :
    ∃ r : ℕ, ∃ p : X → Y, Function.Injective p ∧ ∀ x, dist (f x) (p x) ≤ r := by
  classical
  obtain ⟨M, _, hm⟩ := hf.card_le_mul_image hx
  obtain ⟨r, hr⟩ := h.amplify M
  obtain ⟨_, hb⟩ := hy r
  let B (x : X) := (hb (f x)).1.toFinset
  have hall (s : Finset X) : s.card ≤ (s.biUnion B).card := by
    obtain ⟨t, ht, hd⟩ := hr (s.image f)
    refine ((hm s).trans ht).trans (Finset.card_le_card ?_)
    intro y hy'
    obtain ⟨w, hw, hwy⟩ := hd y hy'
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hw
    rw [dist_comm] at hwy
    exact Finset.mem_biUnion.mpr ⟨x, hx', (hb _).1.mem_toFinset.mpr (mem_closedBall.mpr hwy)⟩
  obtain ⟨p, hi, hp⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective B).mp hall
  refine ⟨r, p, hi, fun x ↦ ?_⟩
  rw [dist_comm]
  exact mem_closedBall.mp ((hb _).1.mem_toFinset.mp (hp x))

/-- Match in both directions while keeping every pair close to the graph of the map. -/
theorem QuasiIsometry.exists_equiv_near (hf : QuasiIsometry f)
    (hx : UniformlyLocallyFinite X) (hy : UniformlyLocallyFinite Y)
    (h : HasDoublingCondition Y) :
    ∃ r : ℝ, 0 ≤ r ∧ ∃ e : X ≃ Y, ∀ x, dist (f x) (e x) ≤ r := by
  obtain ⟨u, hu, R, hR⟩ := hf.exists_quasiInverse
  obtain ⟨r, p, hp, hpr⟩ := hf.1.exists_injective_near hx hy h
  obtain ⟨s, q, hq, hqs⟩ := hu.1.exists_injective_near hy hx (hf.doubling_of_target hx hy h)
  obtain ⟨A, B, ha, _, hd⟩ := hf.1
  let D := max (r : ℝ) (A * s + B + R)
  have hrev (y : Y) : dist (f (q y)) y ≤ D := by
    refine (dist_triangle _ (f (u y)) _).trans (le_trans ?_ (le_max_right _ _))
    rw [dist_comm (f (q y))]
    exact add_le_add ((hd _ _).1.trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (hqs y) (zero_le_one.trans ha)) _))
      (hR (q y) y).2
  obtain ⟨v, hv, hdv⟩ := Function.Embedding.schroeder_bernstein_of_rel hp hq
    (fun x y ↦ dist (f x) y ≤ D) (fun x ↦ (hpr x).trans (le_max_left _ _)) hrev
  exact ⟨D, (Nat.cast_nonneg r).trans (le_max_left _ _), Equiv.ofBijective v hv, hdv⟩

/-- Moving every image point a bounded distance preserves quasi-isometric embeddings. -/
theorem QuasiIsometricEmbedding.of_dist_le (hf : QuasiIsometricEmbedding f)
    {g : X → Y} {r : ℝ} (hr : 0 ≤ r) (h : ∀ x, dist (f x) (g x) ≤ r) :
    QuasiIsometricEmbedding g := by
  obtain ⟨A, B, ha, hb, hd⟩ := hf
  have ha' := zero_le_one.trans ha
  refine ⟨A, B + (r + r) + A * (r + r), ha, by positivity, fun x y ↦ ?_⟩
  have hxy := add_le_add (h x) (h y)
  constructor
  · refine (dist_triangle4_left (f x) (f y) _ _).trans ?_
    linarith only [hxy, (hd x y).1, mul_nonneg ha' (add_nonneg hr hr)]
  · have hfg := (dist_triangle4_right (f x) (f y) (g x) (g y)).trans
      (add_le_add_left hxy _)
    linarith only [(hd x y).2, mul_le_mul_of_nonneg_left hfg ha', hr]

private lemma absorb_additive {A B a d : ℝ} (hb : 0 ≤ B) (ha : 0 < a) (hd : a ≤ d) :
    A * d + B ≤ (A + B / a) * d := by
  rw [add_mul]
  exact add_le_add le_rfl (by
    calc
      B = B / a * a := (div_mul_cancel₀ _ ha.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (div_nonneg hb ha.le))

/-- On uniformly discrete spaces the additive errors can be absorbed into the
multiplicative constants as soon as the map is injective. -/
theorem QuasiIsometricEmbedding.bilipschitz_of_injective (hf : QuasiIsometricEmbedding f)
    (hi : Function.Injective f) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ x y : X, x ≠ y → a ≤ dist x y) (hy : ∀ x y : Y, x ≠ y → b ≤ dist x y) :
    ∃ K L : ℝ≥0, LipschitzWith K f ∧ AntilipschitzWith L f := by
  obtain ⟨A, B, hA, hB, hd⟩ := hf
  have hA' := zero_le_one.trans hA
  refine ⟨⟨A + B / a, by positivity⟩, ⟨A + B / b, by positivity⟩,
    LipschitzWith.of_dist_le_mul fun x y ↦ ?_, antilipschitzWith_iff_le_mul_dist.mpr fun x y ↦ ?_⟩
  · by_cases h : x = y
    · simp [h]
    exact (hd x y).1.trans (absorb_additive hB ha (hx x y h))
  · by_cases h : x = y
    · simp [h]
    exact (hd x y).2.trans (absorb_additive hB hb (hy _ _ (hi.ne h)))

/-- Whyte's theorem. Doubling on the target alone suffices by quasi-isometry invariance. -/
theorem QuasiIsometry.exists_bilipschitz_near (hf : QuasiIsometry f)
    (hx : UniformlyLocallyFinite X) (hy : UniformlyLocallyFinite Y)
    (h : HasDoublingCondition Y) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (sx : ∀ x y : X, x ≠ y → a ≤ dist x y) (sy : ∀ x y : Y, x ≠ y → b ≤ dist x y) :
    ∃ (e : X ≃ Y) (K L : ℝ≥0) (r : ℝ), LipschitzWith K e ∧ AntilipschitzWith L e ∧
      ∀ x, dist (f x) (e x) ≤ r := by
  obtain ⟨r, hr, e, he⟩ := hf.exists_equiv_near hx hy h
  obtain ⟨K, L, hk, hl⟩ :=
    (hf.1.of_dist_le hr he).bilipschitz_of_injective e.injective ha hb sx sy
  exact ⟨e, K, L, r, hk, hl, he⟩

end Metric
