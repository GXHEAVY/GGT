/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.RipsComplex
import Mathlib.Tactic.NormNum

/-!
# Sharp image bounds for Rips complexes

**Source.** Druţu and Kapovich,
[Lemma 9.28](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=318) and
[Proposition 9.32](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=319).
Check a collapsed edge and two ways to move its vertices one unit.
-/

open Metric NNReal

namespace RipsTest

public theorem edge : ({0, 1} : Finset ℝ) ∈ ripsComplex ℝ 1 := by
  norm_num [mem_ripsComplex, Real.dist_eq]

example : (ripsComplex ℝ 1).toPreAbstractSimplicialComplex.map (fun _ ↦ (0 : ℝ)) ≤
    (ripsComplex ℝ 0).toPreAbstractSimplicialComplex := by
  simpa using ripsComplex_map_le (L := 0) (A := 0) (f := fun _ : ℝ ↦ (0 : ℝ)) (by simp) 1

example : let s : Finset ℝ := {0, 1}
    let t := s.image id ∪ s.image (fun x ↦ x + 1)
    t ∈ ripsComplex ℝ 2 ∧ ∀ r : ℝ≥0, t ∈ ripsComplex ℝ r → 2 ≤ r := by
  have hf := ripsComplex_map_le (L := 1) (A := 0) (f := @id ℝ) (by simp) 1
  have hg := ripsComplex_map_le (L := 1) (A := 0) (f := fun x : ℝ ↦ x + 1)
    (by simp [Real.dist_eq]) 1
  constructor
  · have h := ripsComplex_union_image (c := 1) hf hg (by simp [Real.dist_eq]) edge
    norm_num at h ⊢
    exact h
  · intro r h
    have := (mem_ripsComplex.mp h).2 0 (by simp) 2 (by
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨1, by simp, by norm_num⟩)
    norm_num [Real.dist_eq] at this
    exact_mod_cast this

private noncomputable def spread (x : ℝ) := if x = 0 then x - 1 else x + 1

example : let s : Finset ℝ := {0, 1}
    let t := s ∪ s.image spread
    t ∈ ripsComplex ℝ 3 ∧ ∀ r : ℝ≥0, t ∈ ripsComplex ℝ r → 3 ≤ r := by
  constructor
  · have h := ripsComplex_union_self (c := 1) (u := spread) (by
      intro x
      unfold spread
      split <;> simp [Real.dist_eq]) edge
    norm_num at h ⊢
    exact h
  · intro r h
    have := (mem_ripsComplex.mp h).2 (-1) (by
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨0, by simp, by norm_num [spread]⟩) 2 (by
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨1, by simp, by norm_num [spread]⟩)
    norm_num [Real.dist_eq] at this
    exact_mod_cast this

example {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [DecidableEq X] [DecidableEq Y] {f : X → Y} (hf : QuasiIsometry f) :
    ∃ u : Y → X, QuasiIsometry u ∧ ∃ c : ℝ≥0, ∀ r : ℝ≥0,
      (∀ s ∈ ripsComplex X r, s ∪ s.image (u ∘ f) ∈ ripsComplex X (r + c + c)) ∧
      (∀ s ∈ ripsComplex Y r, s ∪ s.image (f ∘ u) ∈ ripsComplex Y (r + c + c)) := by
  obtain ⟨u, hu, h⟩ := hf.exists_quasiInverse
  exact ⟨u, hu, h.ripsComplex⟩

end RipsTest
