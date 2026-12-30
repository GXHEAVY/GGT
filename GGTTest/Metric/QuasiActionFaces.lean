/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.QuasiActionFaces
public import GGT.Examples.IntegerTranslations
public import Mathlib.Topology.MetricSpace.Isometry
import GGTTest.Metric.QuasiAction
import Mathlib.Tactic.Linarith

/-!
# Testing uniformity on translations

**Source.** Druţu and Kapovich,
[Example 8.59](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=293)
describe the defect of real translations. We square the index and compare
the result with the rounded quasi-action.
-/

public section

namespace TranslationFaces

open Metric NNReal

example {G : Type*} [Group G] : QuasiAction (fun (_ : G) (x : ℝ) ↦ 1 + x) :=
  (quasiAction_translation_iff (fun _ : G ↦ 1)).mpr ⟨1, zero_le_one, by simp⟩

/-- Translate the line by the square of the index. -/
noncomputable def square (g : Multiplicative ℤ) (x : ℝ) := (g.toAdd : ℝ) ^ 2 + x

theorem isometry_square (g : Multiplicative ℤ) : Isometry (square g) := by
  exact Isometry.of_dist_eq fun x y ↦ by simp [square, Real.dist_eq]

theorem finite_square (g : Multiplicative ℤ) : FiniteDistance (square g) id := by
  refine ⟨(g.toAdd : ℝ) ^ 2, sq_nonneg _, fun x ↦ ?_⟩
  simp [square, Real.dist_eq]

example (g h : Multiplicative ℤ) : FiniteDistance (square (g * h)) (square g ∘ square h) :=
  (finite_square _).trans ((finite_square h).symm.trans
    ((finite_square g).symm.precomp (square h)))

theorem not_quasiAction_square : ¬ QuasiAction square := by
  intro h
  obtain ⟨b, hb, hu⟩ := (quasiAction_translation_iff
    (fun g : Multiplicative ℤ ↦ (g.toAdd : ℝ) ^ 2)).mp h
  obtain ⟨n, hn⟩ := exists_nat_gt b
  have hh : |((n : ℝ) + 1) ^ 2 - (n : ℝ) ^ 2 - 1| ≤ b := by
    simpa using hu (Multiplicative.ofAdd (n : ℤ)) (Multiplicative.ofAdd 1)
  have hl := (le_abs_self _).trans hh
  nlinarith

example : ¬ ∃ a b : ℝ≥0, 1 ≤ a ∧ ∀ r : ℝ≥0, ∀ s ∈ ripsComplex ℝ r,
    s ∪ s.image (square 1) ∈ ripsComplex ℝ (a * r + b) ∧
    ∀ g h, s.image (square (g * h)) ∪ s.image (square g ∘ square h) ∈
      ripsComplex ℝ (a * r + b) :=
  fun h ↦ not_quasiAction_square (quasiAction_iff_rips_union.mpr h)

example (g : Multiplicative ℤ) :
    ∃ b : ℝ≥0, ∀ r : ℝ≥0, ∀ s ∈ ripsComplex ℝ r,
      s ∪ s.image (IntegerTranslations.shift g) ∈ ripsComplex ℝ (r + b) :=
  (IntegerTranslations.action.mem_ker_iff_rips_union g).mp
    (by rw [IntegerTranslations.full_kernel]; exact Subgroup.mem_top g)

open RoundedTranslation in
example : ∃ a b : ℝ≥0, 1 ≤ a ∧ ∀ r : ℝ≥0, ∀ s ∈ ripsComplex ℤ r,
    s ∪ s.image (step 1) ∈ ripsComplex ℤ (a * r + b) ∧
    ∀ g h, s.image (step (g * h)) ∪ s.image (step g ∘ step h) ∈
      ripsComplex ℤ (a * r + b) :=
  quasiAction_iff_rips_union.mp step_action

end TranslationFaces
