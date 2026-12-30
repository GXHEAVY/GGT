/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


import GGT.GroupAction.HeightIndex
import GGT.Ends.HeightComparison
import GGT.Growth.Integers
import GGT.Metric.Prod
import Mathlib.Data.ZMod.QuotientGroup

/-!
# A plane, its even columns and its horizontal axis

**Source.**
[Hruska and Wise, Definition 4.1](https://msp.org/gt/2009/13-4/gt-v13-n4-p03-s.pdf#page=16).
Compare [Abbott and Martínez-Pedroza, §5.1](https://arxiv.org/pdf/2404.16628#page=21).
We check zero, exact finite scaling, the identity matching even columns to the
whole plane and the absence of a finite bound.
-/

open Subgroup

set_option linter.privateModule false

namespace HeightChecks

abbrev Z := Multiplicative ℤ
abbrev Plane := Z × Z
abbrev even := (AddSubgroup.zmultiples (2 : ℤ)).toSubgroup.prod (⊤ : Subgroup Z)

local instance : Infinite (⊤ : Subgroup Plane) :=
  Infinite.of_injective _ (Subgroup.topEquiv (G := Plane)).symm.injective

theorem even_index : even.index = 2 := by
  unfold even
  rw [index_prod, AddSubgroup.index_toSubgroup,
    Int.index_zmultiples, index_top]
  rfl

example (n : ℕ) : even.HeightLE n ↔ 2 ≤ n := by
  have : even.IsFiniteRelIndex ⊤ := by
    rw [isFiniteRelIndex_top_iff, finiteIndex_iff, even_index]
    decide
  rw [heightLE_iff_div (show even ≤ ⊤ from le_top), heightLE_of_normal_iff,
    relIndex_top_right, even_index, index_top, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  simp [finiteIndex_iff]

example (n : ℕ) : even.WidthLE n ↔ 2 ≤ n := by
  have : even.IsFiniteRelIndex ⊤ := by
    rw [isFiniteRelIndex_top_iff, finiteIndex_iff, even_index]
    decide
  rw [widthLE_iff_div (show even ≤ ⊤ from le_top), widthLE_of_normal_iff,
    relIndex_top_right, even_index, index_top, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  simp [finiteIndex_iff]

example : (⊥ : Subgroup Plane).WidthLE 0 := widthLE_of_finite _
example : (⊥ : Subgroup Plane).HeightLE 0 := (widthLE_of_finite _).heightLE

/-- Testing only distinct pairs would let a singleton through for the trivial subgroup. -/
example : ∃ s : Set (Plane ⧸ (⊥ : Subgroup Plane)), s.Finite ∧ s.ncard = 1 ∧
    s.Pairwise (fun x y ↦ Infinite (fixingSubgroup Plane {x, y})) := by
  exact ⟨{↑(1 : Plane)}, Set.finite_singleton _, Set.ncard_singleton _, Set.pairwise_singleton _ _⟩

abbrev axis := (⊤ : Subgroup Z).prod (⊥ : Subgroup Z)

theorem axis_unbounded (n : ℕ) : ¬axis.HeightLE n := by
  have : Infinite axis :=
    Infinite.of_injective (fun z : Z ↦ (⟨(z, 1), trivial, one_mem _⟩ : axis))
      (fun _ _ h ↦ congrArg Prod.fst (congrArg Subtype.val h))
  have : Infinite (Plane ⧸ axis) := by
    apply Infinite.of_injective (fun z : Z ↦ (↑((1, z) : Plane) : Plane ⧸ axis))
    intro x y h
    exact inv_mul_eq_one.mp (show x⁻¹ * y = 1 from (QuotientGroup.eq.mp h).2)
  intro h
  have := (heightLE_of_normal_iff axis).mp h
  exact @_root_.not_finite _ inferInstance (finiteIndex_iff_finite_quotient.mp this.1)

example (n : ℕ) : ¬axis.WidthLE n := fun h ↦ axis_unbounded n h.heightLE

open Commensurable
open scoped Pointwise

theorem normal_commensurator {G : Type*} [Group G] (A : Subgroup G) [A.Normal] :
    commensurator A = ⊤ := by
  apply top_unique
  intro g _
  rw [commensurator_mem_iff, Normal.conj_smul_eq_self]

example (n : ℕ) (h : even.HeightLE n) : 2 ≤ n := by
  have : Infinite even :=
    Infinite.of_injective (fun z : Z ↦ (⟨(1, z), one_mem _, trivial⟩ : even))
      (fun _ _ e ↦ congrArg Prod.snd (congrArg Subtype.val e))
  simpa only [normal_commensurator, relIndex_top_right, even_index] using h.commensurator_index.2

theorem identity_matches {G ι : Type*} [Group G] [Finite ι] (P : Group.Generators G ι)
    (A : Subgroup G) [A.Normal] [A.FiniteIndex] (n : ℕ) :
    (A.HeightLE (n * A.index) ↔ (⊤ : Subgroup G).HeightLE n) ∧
    (A.WidthLE (n * A.index) ↔ (⊤ : Subgroup G).WidthLE n) := by
  have h (x y : G) : P.MatchesCosets id A ⊤ x y := by
    unfold Group.Generators.MatchesCosets
    rw [Set.image_id]
    have hx := (P.coarselyEqual_coset_iff A x).mpr (by rw [normal_commensurator]; trivial)
    have hy := (P.coarselyEqual_coset_iff ⊤ y).mpr (by rw [normal_commensurator]; trivial)
    have ht := (P.coarselyEqual_iff_commensurable A ⊤).mpr
      (Commensurable.top_right_iff.mpr inferInstance)
    exact (hx.trans ht P.mulCayley_connected).trans hy.symm P.mulCayley_connected
  have hf : let := P.mulCayley_connected.vertexMetric
            Metric.QuasiIsometricEmbedding (id : G → G) := by
    let := P.mulCayley_connected.vertexMetric
    exact (Metric.QuasiIsometry.id _).1
  have : A.IsFiniteRelIndex (commensurator A) := by
    rw [normal_commensurator, isFiniteRelIndex_top_iff]
    infer_instance
  have : (⊤ : Subgroup G).IsFiniteRelIndex (commensurator ⊤) := by
    rw [normal_commensurator, isFiniteRelIndex_top_iff]
    infer_instance
  simpa only [normal_commensurator, relIndex_top_right, index_top, mul_one] using
    P.height_width_iff_of_matches P hf (fun x ↦ ⟨1, h x 1⟩) (fun y ↦ ⟨1, h 1 y⟩) n

example (n : ℕ) :
    (even.HeightLE (n * 2) ↔ (⊤ : Subgroup Plane).HeightLE n) ∧
    (even.WidthLE (n * 2) ↔ (⊤ : Subgroup Plane).WidthLE n) := by
  have : even.FiniteIndex := finiteIndex_iff.mpr (by rw [even_index]; decide)
  simpa only [even_index] using identity_matches (Int.unitStep.prod Int.unitStep) even n

end HeightChecks
