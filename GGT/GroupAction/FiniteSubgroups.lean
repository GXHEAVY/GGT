/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.OrbitCentre
public import GGT.Metric.WordHyperbolic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Conjugacy classes of finite subgroups in word-hyperbolic groups

**Source.** Meintrup and Schick,
[Lemma 6(a) and Corollary 8](https://arxiv.org/pdf/math/0209163#page=3).
A centre of a finite orbit gives a single conjugator for every element of
the subgroup. The resulting ball bounds subgroup orders and torsion orders.
-/

public section

namespace Group

open SimpleGraph Set Metric MulAction
open scoped Pointwise

variable {G ι : Type*} [Group G]

namespace Generators

variable (P : Generators G ι)

/-- A single conjugator puts the entire subgroup within distance 4δ + 1
of the identity. No finiteness assumption on the alphabet is needed here. -/
theorem conjugate_finite_subgroup {δ : ℝ}
    (h : let := P.normedGroup; HasGromovProductBound G δ) (H : Subgroup G) [Finite H] :
    ∃ g : G, ∀ x ∈ H, (P.wordLength (g * x * g⁻¹) : ℝ) ≤ 4 * δ + 1 := by
  let D := mulCayley (range P.val)
  have ha : D.InvariantUnder H := fun _ _ _ ↦ mulCayley_adj_mul_iff_right
  have hd : let := P.mulCayley_connected.vertexMetric; HasGromovProductBound G δ := by
    rw [P.mulCayley_vertexMetric]
    exact h
  obtain ⟨R, hR⟩ := (finite_range fun g : H ↦ D.dist 1 (g • (1 : G))).bddAbove
  obtain ⟨y, hy⟩ := ha.exists_small_orbit P.mulCayley_connected hd 1
    ⟨R, fun g ↦ hR (mem_range_self g)⟩
  refine ⟨y⁻¹, fun x hx ↦ ?_⟩
  have he := hy ⟨x, hx⟩
  change ((mulCayley (range P.val)).dist y (x * y) : ℝ) ≤ _ at he
  rw [inv_inv]
  rwa [P.mulCayley_dist, ← mul_assoc] at he

variable [Finite ι]

theorem exists_conjugacy_radius (h : WordHyperbolic G) :
    ∃ R : ℕ, ∀ H : Subgroup G, Finite H →
      ∃ g : G, ∀ x ∈ H, P.wordLength (g * x * g⁻¹) ≤ R := by
  obtain ⟨δ, hδ⟩ := P.wordHyperbolic_iff.mp h
  refine ⟨⌈4 * δ + 1⌉₊, fun H hH ↦ ?_⟩
  obtain ⟨g, hg⟩ := P.conjugate_finite_subgroup hδ H
  exact ⟨g, fun x hx ↦ by exact_mod_cast (hg x hx).trans (Nat.le_ceil _)⟩

end Generators

namespace WordHyperbolic

/-- The image of all finite subgroups in the orbit space for conjugation
is finite. No representatives need be chosen in the statement. -/
theorem finite_subgroup_classes (h : WordHyperbolic G) :
    (Quotient.mk (orbitRel (ConjAct G) (Subgroup G)) '' {H : Subgroup G | Finite H}).Finite := by
  obtain ⟨_, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.mp h.fg
  obtain ⟨R, hR⟩ := P.exists_conjugacy_radius h
  let F : Set (Subgroup G) := {H | (H : Set G) ⊆ {x | P.wordLength x ≤ R}}
  have hf : F.Finite := (P.finite_wordBall R).powerset.preimage
    (SetLike.coe_injective (A := Subgroup G)).injOn
  apply (hf.image (Quotient.mk (orbitRel (ConjAct G) (Subgroup G)))).subset
  rintro _ ⟨H, hH, rfl⟩
  obtain ⟨g, hg⟩ := hR H hH
  let a := ConjAct.toConjAct g
  refine ⟨a • H, ?_, Quotient.sound (orbitRel_apply.mpr ⟨a, rfl⟩)⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (Subgroup.mem_smul_pointwise_iff_exists y a H).mp hy
  exact hg x hx

theorem bounded_finite_subgroups (h : WordHyperbolic G) :
    ∃ N : ℕ, ∀ H : Subgroup G, Finite H → Nat.card H ≤ N := by
  obtain ⟨_, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.mp h.fg
  obtain ⟨R, hR⟩ := P.exists_conjugacy_radius h
  refine ⟨P.wordGrowth R, fun H hH ↦ ?_⟩
  obtain ⟨g, hg⟩ := hR H hH
  change Nat.card (H : Set G) ≤ _
  rw [Nat.card_coe_set_eq]
  exact ncard_le_ncard_of_injOn (MulAut.conj g) hg (MulAut.conj g).injective.injOn
    (P.finite_wordBall R)

theorem bounded_torsion (h : WordHyperbolic G) :
    ∃ N : ℕ, ∀ g : G, IsOfFinOrder g → orderOf g ≤ N := by
  obtain ⟨N, hN⟩ := h.bounded_finite_subgroups
  exact ⟨N, fun g hg ↦ by rw [← Nat.card_zpowers]; exact hN _ hg.finite_zpowers⟩

theorem finite_torsion_classes (h : WordHyperbolic G) :
    (ConjClasses.mk '' {g : G | IsOfFinOrder g}).Finite := by
  obtain ⟨_, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.mp h.fg
  obtain ⟨R, hR⟩ := P.exists_conjugacy_radius h
  apply ((P.finite_wordBall R).image ConjClasses.mk).subset
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨g, hg⟩ := hR (Subgroup.zpowers x) (show IsOfFinOrder x from hx).finite_zpowers
  exact ⟨_, hg x (Subgroup.mem_zpowers x), (ConjClasses.mk_eq_mk_iff_isConj.mpr
    (isConj_iff.mpr ⟨g, rfl⟩)).symm⟩

end WordHyperbolic
end Group
