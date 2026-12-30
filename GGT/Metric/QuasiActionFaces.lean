/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.QuasiActionClass
public import GGT.Metric.RipsComplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A Rips face test for quasi-actions

**Sources.** Druţu and Kapovich,
[Definition 8.58 and Example 8.59](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=293) and
[Lemma 9.28](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=318).
For contiguity after a scale increase compare Cencelj, Dydak, Vavpetič and Virk,
[Definitions 4.8–4.9 and Example 4.10](https://arxiv.org/pdf/0906.1372#page=11).
We use one affine change of scale for the identity and all products.
-/

public section

namespace Metric

open NNReal

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [DecidableEq X] {p : G → X → X}

/-- A face and its image under a bounded displacement fit in a uniformly enlarged face. -/
theorem finiteDistance_id_iff_rips_union {f : X → X} :
    FiniteDistance f id ↔ ∃ b : ℝ≥0, ∀ r : ℝ≥0, ∀ s ∈ ripsComplex X r,
      s ∪ s.image f ∈ ripsComplex X (r + b) := by
  constructor
  · rintro ⟨c, hc, h⟩
    let t : ℝ≥0 := ⟨c, hc⟩
    refine ⟨t + t, fun r s hs ↦ ?_⟩
    rw [← add_assoc]
    exact ripsComplex_union_self (c := t) h hs
  · rintro ⟨b, h⟩
    refine ⟨b, b.coe_nonneg, fun x ↦ ?_⟩
    have hx := h 0 {x} ((ripsComplex X 0).singleton_mem x)
    rw [zero_add] at hx
    exact (mem_ripsComplex.mp hx).2 (f x) (by simp) x (by simp)

/-- Quasi-action laws as unions of faces. The scale constants are independent of
both group elements. No map for the identity is assumed to fix points. -/
theorem quasiAction_iff_rips_union :
    QuasiAction p ↔ ∃ a b : ℝ≥0, 1 ≤ a ∧ ∀ r : ℝ≥0, ∀ s ∈ ripsComplex X r,
      s ∪ s.image (p 1) ∈ ripsComplex X (a * r + b) ∧
      ∀ g h : G, s.image (p (g * h)) ∪ s.image (p g ∘ p h) ∈ ripsComplex X (a * r + b) := by
  constructor
  · intro hp
    obtain ⟨a, b, ha, hb, hu⟩ := hp.upper
    obtain ⟨c, hc, hm⟩ := hp.mul
    obtain ⟨d, hd⟩ := finiteDistance_id_iff_rips_union.mp hp.one
    let A : ℝ≥0 := ⟨a, zero_le_one.trans ha⟩
    let B : ℝ≥0 := ⟨b + c + c, by positivity⟩
    have hA : 1 ≤ A := ha
    refine ⟨A, max d B, hA, fun r s hs ↦ ⟨?_, fun g h ↦ ?_⟩⟩
    · have hle : r + d ≤ A * r + max d B :=
        add_le_add (le_mul_of_one_le_left (by positivity) hA) (le_max_left _ _)
      exact monotone_ripsComplex X hle (hd r s hs)
    · apply monotone_ripsComplex X (add_le_add_right (le_max_right d B) (A * r))
      have near (y : X) (hy : y ∈ s.image (p (g * h)) ∪ s.image (p g ∘ p h)) :
          ∃ x ∈ s, dist (p (g * h) x) y ≤ c := by
        rcases Finset.mem_union.mp hy with h₁ | h₂
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h₁
          exact ⟨x, hx, by simpa only [dist_self] using hc⟩
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h₂
          exact ⟨x, hx, hm g h x⟩
      refine ⟨(hs.1.image _).mono Finset.subset_union_left, fun u u' v v' ↦ ?_⟩
      obtain ⟨x, hx, hxu⟩ := near u u'
      obtain ⟨y, hy, hyv⟩ := near v v'
      have hxy := mul_le_mul_of_nonneg_left (hs.2 x hx y hy) (zero_le_one.trans ha)
      change dist u v ≤ a * (r : ℝ) + (b + c + c)
      linarith only [hu (g * h) x y, hxy, hxu, hyv, dist_comm u (p (g * h) x),
        dist_triangle u (p (g * h) x) (p (g * h) y), dist_triangle u (p (g * h) y) v]
  · rintro ⟨a, b, ha, h⟩
    have single (x : X) := h 0 {x} ((ripsComplex X 0).singleton_mem x)
    simp only [mul_zero, zero_add] at single
    refine ⟨⟨a, b, ha, b.coe_nonneg, fun g x y ↦ ?_⟩,
      ⟨b, b.coe_nonneg, fun x ↦ ?_⟩, ⟨b, b.coe_nonneg, fun g k x ↦ ?_⟩⟩
    · have pair : ({x, y} : Finset X) ∈ ripsComplex X (nnDist x y) := by
        simp [mem_ripsComplex, dist_comm y x]
      have H := (h _ _ pair).2 g 1
      rw [mul_one] at H
      exact (mem_ripsComplex.mp H).2
        _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp)))
        _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp)))
    · exact (mem_ripsComplex.mp (single x).1).2 _ (by simp) _ (by simp)
    · exact (mem_ripsComplex.mp ((single x).2 g k)).2 _ (by simp) _ (by simp)

/-- Kernel membership only calls for one bound per element. -/
theorem QuasiAction.mem_ker_iff_rips_union {Y : Type*} [MetricSpace Y] [DecidableEq Y]
    {q : G → Y → Y} (hq : QuasiAction q) (g : G) :
    g ∈ hq.toQI.ker ↔ ∃ b : ℝ≥0, ∀ r : ℝ≥0, ∀ s ∈ ripsComplex Y r,
      s ∪ s.image (q g) ∈ ripsComplex Y (r + b) :=
  (hq.mem_ker_toQI g).trans finiteDistance_id_iff_rips_union

/-- Translation by a real parameter defines a quasi-action exactly when the
parameter function has uniformly bounded additive defect. -/
theorem quasiAction_translation_iff (φ : G → ℝ) :
    QuasiAction (fun g (x : ℝ) ↦ φ g + x) ↔
      ∃ b : ℝ, 0 ≤ b ∧ ∀ g h, |φ (g * h) - φ g - φ h| ≤ b := by
  constructor
  · intro hp
    obtain ⟨b, hb, h⟩ := hp.mul
    exact ⟨b, hb, fun g k ↦ by simpa [Real.dist_eq, sub_sub] using h g k 0⟩
  · rintro ⟨b, hb, h⟩
    refine ⟨⟨1, 0, le_rfl, le_rfl, ?_⟩, ⟨b, hb, ?_⟩, ⟨b, hb, ?_⟩⟩
    · intro g x y
      simp [Real.dist_eq]
    · intro x
      simpa [Real.dist_eq] using h 1 1
    · intro g k x
      simpa [Real.dist_eq, ← add_assoc, sub_sub] using h g k

end Metric
